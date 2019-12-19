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

theory CTranslation_debug_example
imports CTranslation
begin

ML\<open>
local
  val rm = StmtDecl.rm_region_ext_decl_list
in
  fun print l =
    (*File.write (Path.make ["test"])*)
    (String.concatWith "\n\n"
      ((fn l => rev (fst (fold (fn e => fn (l, n) => ("(* " ^ Int.toString n ^ " *)\n" ^ YXML.content_of (@{make_string} e) :: l, n + 1)) l ([], 1))))
       (StmtDecl.rm_region_ext_decl_list l)))
  fun show_diff () =
    let
      val c1 = Synchronized.value StrictCParser.last_parsed |> #2 |> rm
      val c2 = Synchronized.value C11.last_parsed |> (fn (_,_,l) => l |> C_ast_xtratum.main |> IsarPreInstall.of_c_ast |> rm)
    in fold2 (fn c1 => fn c2 => fn acc => if @{make_string} c1 = @{make_string} c2 then acc else (c1, c2) :: acc) c1 c2 []
       |> rev end
end
\<close>

end