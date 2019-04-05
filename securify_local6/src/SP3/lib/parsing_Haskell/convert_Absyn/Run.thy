(******************************************************************************
 * Copyright (c) 2016-2017 Nanyang Technological University, Singapore
 * 
 * All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are
 * met:
 *
 *     * Redistributions of source code must retain the above copyright
 *       notice, this list of conditions and the following disclaimer.
 *
 *     * Redistributions in binary form must reproduce the above
 *       copyright notice, this list of conditions and the following
 *       disclaimer in the documentation and/or other materials provided
 *       with the distribution.
 *
 *     * Neither the name of the copyright holders nor the names of its
 *       contributors may be used to endorse or promote products derived
 *       from this software without specific prior written permission.
 *
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
 * "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
 * LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
 * A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
 * OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
 * SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
 * LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
 * DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
 * THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
 * (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
 * OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 ******************************************************************************)

theory Run
imports Convert
        "~~/src/HOL/Library/Code_Target_Numeral"
        "~~/src/HOL/Library/Code_Char"
        "../../../../compiler_generic/isabelle_home/src/Tools/Code/Isabelle_code_runtime"
begin

section\<open>\<close>

code_printing constant error0 \<rightharpoonup> (SML) "error"
code_printing constant not_yet_supported0 \<rightharpoonup> (SML) "warning" (*(*antiquotations would fail in code_reflect*)"(fn s => warning (s ^ Position.here @{here}))"*)

code_printing constant fresh_ident0 \<rightharpoonup> (SML) "fresh'_ident0"
ML\<open>
val fresh_ident0 =
  let val i = Synchronized.var "counter for new identifier" 38 in
    fn () => Int.toString (Synchronized.change_result i (fn i => (i, i + 1)))
  end
\<close>

section\<open>\<close>

definition "main = translation_unit"

declare [[default_code_width = 236]]

code_reserved SML Ident error

meta_command'\<open>
let
  open META
  fun meta_command {shallow, deep = _, syntax_print = _} =
    [(META_semi_theories o Theories_one o Theory_code_reflect)
      (Code_reflect
        ( true
        , From.string "C_ast_xtratum"
        , map From.string [ "main"
                          (* *)
                          , "map_prod"
                          (* *)
                          , "rec_StringCvt_radix"
                          , "rec_Unsynchronized_ref"
                          , "rec_SourcePos"
                          , "rec_Region"
                          , "rec_Region_Wrap"
                          , "rec_base_inttype"
                          , "rec_ctype"
                          , "rec_more_info"
                          , "rec_literalconstant_node"
                          , "rec_binoptype"
                          , "rec_unoptype"
                          , "rec_expr"
                          , "rec_initializer"
                          , "rec_gcc_attribute"
                          , "rec_fnspec"
                          , "rec_storage_class"
                          , "rec_declaration"
                          (* *) , "head", "mod1", "mod2", "mod3"
                          , "rec_trappable"
                          , "rec_block_item"
                          , "rec_ext_decl" ]
         @ (shallow
            |> hd
            |> fst
            |> d_hsk_constr
            |> map (flattenb (From.string "C_Model_core.") o to_String))))]
in meta_command
end
\<close>

ML\<open>
structure C_ast_xtratum = struct
  open C_ast_xtratum
  val _     = Identa
  val Ident = Ident0
end
\<close>

section\<open>\<close>

ML\<open>
structure C11_Data = Theory_Data
  (open C_ast_xtratum
   type T = nodeInfo cTranslationUnit * (comment list * int list)
   val empty = (CTranslUnit0 ([], OnlyPos0 (NoPosition0, (NoPosition0, 0))), ([], []))
   val extend = I
   val merge = #2)

signature C11 = sig
  val last_parsed : (Path.T * Path.T * (C_ast_xtratum.nodeInfo C_ast_xtratum.cTranslationUnit * (C_ast_xtratum.comment list * int list))) Synchronized.var
  val explode_check : string -> Path.T
  val parse : Path.T -> Path.T -> theory -> C_ast_xtratum.ext_decl list
end

structure C11 : C11 = struct
local
  val cmd = "ML_file"
  fun command SML debug files = (*Toplevel.generic_theory*) (fn gthy =>
    let
      val [{src_path, lines, digest, pos}: Token.file] = files (Context.theory_of gthy);
      val provide = Resources.provide (src_path, digest);
      val source = Input.source true (cat_lines lines) (pos, pos);
      val flags =
        {SML = SML, exchange = false, redirect = true, verbose = false,
          debug = debug, writeln = writeln, warning = warning};
    in
      gthy
      |> ML_Context.exec (fn () => ML_Context.eval_source flags source)
      |> Local_Theory.propagate_ml_env
      |> Context.mapping provide (Local_Theory.background_theory provide)
    end);
  fun parse_files name thy =
        let
          val keywords = Thy_Header.get_keywords thy;
          val master_dir = Resources.master_directory thy;
          val pos = Position.none;
          val src_paths = Keyword.command_files keywords cmd name;
        in map (Command.read_file master_dir pos) src_paths end
in
  val ML_file = command false NONE o parse_files
end

val last_parsed = 
  let open C_ast_xtratum in
    Synchronized.var "last parsed"
      (Path.current, Path.current, (CTranslUnit0 ([], OnlyPos0 (NoPosition0, (NoPosition0, 0))), ([], [])))
  end

fun check_ex s = let val _ = File.exists s orelse error "non existent file" in s end
fun explode_check s = s |> Path.explode |> check_ex

local
  fun check_thy dir thy_name = 
    let
      val thy_path = Path.ext "thy"
      fun check_file dir file = File.check_file (File.full_path dir file)
      val path = thy_path (Path.basic thy_name);
      val master_file = check_file dir path;
    in master_file end
  fun parent x = Path.append x Path.parent
  val haskell_compil_dir = 
       check_thy (Resources.master_directory @{theory}) (Context.theory_name @{theory})
    |> parent
    |> parent
  val haskell_main = Path.append haskell_compil_dir (Path.explode "Extract_C_program/SML.hs") |> check_ex
  val entity_name = "program"
in
  fun parse orig_c_file c_file thy =
    let val ml_file = Isabelle_System.create_tmp_path "parsed_program" "ML"
        val st =
          Bash.process
           (space_implode " "
             ["runghc",
               "-main-is",
               "--ghc-arg=export_file_sml_main",
               "-i" ^ File.bash_path haskell_compil_dir,
               File.bash_path haskell_main,
               "Opt_none",
               File.bash_path ml_file,
               File.bash_path orig_c_file,
               File.bash_path c_file,
               entity_name,
               Bash_Syntax.string ("val _ = Context.>> (Context.map_theory (C11_Data.put " ^ entity_name ^ "))")])
    in
      if #rc st = 0 then
           thy
        |> Context.theory_map (ML_file ml_file)
        |> C11_Data.get
        |> (fn v => Synchronized.change_result last_parsed (K (v, (orig_c_file, c_file, v))))
        |> C_ast_xtratum.main
      else
        let val _ = #terminate st ()
        in error (#err st) end
    end
end

end

\<close>

end
