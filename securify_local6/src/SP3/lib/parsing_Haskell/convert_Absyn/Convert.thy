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

theory Convert
imports "~~/src/HOL/Word/Word"
        "~~/src/HOL/Library/Product_Lexorder"
        "~~/src/HOL/Library/RBT"
        "../../../../../examples/C_Model_core"
        C_Absyn
        Parser_Monad_Extended
begin

hide_const (open) Parser_Monad.error
hide_const (open) Error_Monad.error
hide_const (open) Prelude.error

consts(*to be replaced by monadic errors*) error0 :: "String.literal \<Rightarrow> 'a"
consts(*to be replaced by monadic errors*) not_yet_supported0 :: "String.literal \<Rightarrow> unit"
consts(*to add*) fresh_ident0 :: "unit \<Rightarrow> String.literal"

definition "error = error0 o String.implode o String.to_list"
definition "not_yet_supported = not_yet_supported0 o String.implode o String.to_list"
definition "fresh_ident = SS_base o ST o fresh_ident0"

(**)

definition "String_implode x = \<lless>x\<ggreater>"
lemmas [simp, code_unfold] = String_implode_def

definition "not_yet_supported' s v = (let _ = not_yet_supported s in v)"
lemmas [simp, code_unfold] = not_yet_supported'_def

(**************************************************************************************************)
section \<open>Resolving Conflict Names\<close>

hide_const (open) C_Absyn.Ident

meta_command'\<open>
let
  open Generation_mode
  open META
  fun b s = Term_basic [s]
  fun meta_command {shallow, deep = _, syntax_print = _} =
    shallow
    |> hd
    |> fst
    |> d_hsk_constr
    |> map
       ((fn s =>
         map (META_semi_theories o Theories_one)
               [ Theory_hide_const (Hide_const (true, [s]))
               , Theory_abbreviation (Abbreviation (Term_rewrite (b s, From.string "\<equiv>", b (gen_zero s)))) ])
       o to_String)
    |> concat
in meta_command
end
\<close>

(**************************************************************************************************)
section \<open>Resolving Conflict Names\<close>

hide_const (open) Parser_Monad.return
hide_const (open) Error_Monad.return
hide_const (open) Printer_init.return

hide_const (open) Parser_Monad.bind
hide_const (open) Error_Monad.bind

hide_const (open) Error_Monad.foldM

hide_const (open) Ident

hide_const (open) Prelude.Either.Left
hide_const (open) Extraction.Left

hide_const (open) Prelude.Either.Right
hide_const (open) Extraction.Right

hide_const (open) Prelude.length

hide_const (open) UML_PropertyProfiles.bin

(**)

no_notation (ASCII) inter (infixl "Int" 70)
no_notation Meta_Pure.App (infixl "$" 200)
no_notation Prelude.rapp (infixr "$" 60)
no_notation Some ("Just")
no_notation None ("Nothing")

(**)

no_syntax "_rbt_fold" :: "_ \<Rightarrow> _" ("fold")

(**)

notation C_Model_core.Ident0 ("Ident0")
notation C_Absyn.Ident ("Ident1")

notation C_Model_init.Some ("Just")
notation C_Model_init.None ("Nothing")

notation C_Model_init.Left ("Left")
notation C_Model_init.Right ("Right")

(**************************************************************************************************)
section \<open>\<close>

definition APP (infixr "$" 900) where [simp, code_unfold]: "f $ a \<equiv> f a"

definition comp2 :: "('c \<Rightarrow> 'd) \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> 'c) \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'd"  (infixl "\<circ>\<circ>" 55)
  where "f \<circ>\<circ> g = (\<lambda>x y. f (g x y))"

notation (ASCII)
  comp2  (infixl "oo" 55)

definition comp3 :: "('d \<Rightarrow> 'e) \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd) \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'e"  (infixl "\<circ>\<circ>\<circ>" 55)
  where "f \<circ>\<circ>\<circ> g = (\<lambda>x y z. f (g x y z))"

notation (ASCII)
  comp3  (infixl "ooo" 55)

definition "map_option' f = (\<lambda> Just x \<Rightarrow> Some (f x) | Nothing \<Rightarrow> None)"

(**************************************************************************************************)
section \<open>\<close>

definition "bogus = SourcePos.T (-1) \<open><bogus>\<close> (-1)"

definition "wrap x = T x oo Region.T"
definition "bogwrap x = wrap x bogus bogus"

definition "swrap = Stmt ooo wrap"

definition sbogwrap ("\<downharpoonright>\<^sub>s") where
          "sbogwrap = Stmt o bogwrap"
hide_const sbogwrap

definition "ewrap = E ooo wrap"

definition ebogwrap ("\<downharpoonright>\<^sub>e") where
          "ebogwrap = E o bogwrap"
hide_const ebogwrap

(**************************************************************************************************)

section \<open>Extraction of Positions\<close>

datatype parsing_style = Style_Haskell
                       | Style_ML

definition "current_parsing_style = Style_ML"

definition p_first_of_NodeInfo :: "_ \<Rightarrow> _ \<times> integer" where
          "p_first_of_NodeInfo =
 (\<lambda> OnlyPos pos _ \<Rightarrow> (pos, 1)
  | NodeInfo pos _ _ \<Rightarrow> (pos, 1))"

definition "p_last_of_NodeInfo =
 (\<lambda> OnlyPos _ len \<Rightarrow> len
  | NodeInfo _ len _ \<Rightarrow> len)"

definition "get_column rbt pos =
 fold (\<lambda> (c', len') c. if c > c' then c + len' else c)
      (case RBT.lookup rbt pos of Some l_comm \<Rightarrow> l_comm
                                | None \<Rightarrow> [])"

definition "pos_in_interval_haskell rbt =
 (\<lambda> ((Position _ f1 l1 c1, p1), (Position _ f2 l2 c2, p2)) \<Rightarrow>
   (\<lambda> Position _ ff ll cc \<Rightarrow>
        let b1 = ff = f1
          ; b2 = ff = f2 in
        (b1 \<or> b2)
        \<and> (if b1 then l1 < ll \<or> l1 = ll \<and> get_column rbt (f1, l1) c1 + p1 \<le> cc + 1 else True)
        \<and> (if b2 then ll < l2 \<or> ll = l2 \<and> cc + 1 \<le> get_column rbt (f2, l2) c2 + p2 else True)
    | _ \<Rightarrow> False)
  | _ \<Rightarrow> \<lambda> _. False)"

definition "pos_in_interval_ml _ =
 (\<lambda> ((Position off1 _ _ _, p1), (Position off2 _ _ _, p2)) \<Rightarrow>
   (\<lambda> Position off _ _ _ \<Rightarrow> off1 + p1 \<le> off \<and> off \<le> off2 + p2
    | _ \<Rightarrow> False)
  | _ \<Rightarrow> \<lambda> _. False)"

definition "pos_in_interval = (case current_parsing_style of Style_Haskell \<Rightarrow> pos_in_interval_haskell
                                                           | Style_ML \<Rightarrow> pos_in_interval_ml)"

definition "comment_interval = (\<lambda>(l, rbt) interv. l
  |> partition (\<lambda> Comment pos _ _ \<Rightarrow> pos_in_interval rbt interv pos)
  |> fst)"

definition \<open>parse_comment' =
 (\<lambda> Comment _ s MultiLine \<Rightarrow>
    (case parse_comment (String.to_list s) of
      Inr (l, []) \<Rightarrow> map (map_comment_type String_implode) l
    | Inr _ \<Rightarrow> error \<open>the remaining stream is not empty\<close>
    | Inl s \<Rightarrow> error \<lless>s\<ggreater>)
  | Comment _ s _ \<Rightarrow> [OTHER s])\<close>

definition "filter_gen f1 f2 l = 
 (case concat $ map (List.map_filter (Option.map_option String_implode o f1) o parse_comment') l
  of [] \<Rightarrow> None
   | [x] \<Rightarrow> Some (f2 x))"

definition "filter_invariant = filter_gen (\<lambda> Invariant s \<Rightarrow> Some s | _ \<Rightarrow> None) bogwrap"
definition "filter_owned_by = filter_gen (\<lambda> Owned_by s \<Rightarrow> Some s | _ \<Rightarrow> None) OWNED_BY"

definition \<open>filter_fnspec = 
  concat o map
    (List.map_filter
      (\<lambda> Fnspec l \<Rightarrow> l
         |> map (\<lambda> (s1, s2).
                   let (s1, s2) = map_prod String_implode String_implode (s1, s2) in
                   S.flatten [s1, \<open>: "\<close>, s2, \<open>"\<close>])
         |> String_concatWith \<open>
\<close>
         |> bogwrap |> fnspec |> Some
       | Relspec s \<Rightarrow> 
            S.flatten [\<open>"\<close>, \<lless>s\<ggreater>, \<open>"\<close>]
         |> bogwrap |> relspec |> Some
       | Modifies l \<Rightarrow> l
         |> map (\<lambda> None \<Rightarrow> \<open>phantom_machine_state\<close> | Some s \<Rightarrow> \<lless>s\<ggreater>)
         |> fn_modifies |> Some
       | Dont_translate \<Rightarrow> didnt_translate |> Some
       | _ \<Rightarrow> None)
     o parse_comment')\<close>

definition "filter_auxupd = filter_gen (\<lambda> Auxupd s \<Rightarrow> Some s | _ \<Rightarrow> None) C_Absyn.Auxupd"

definition \<open>filter_statement l = l
  |> map
      (List.map_filter
        (let inl = \<lambda>s f. f \<lless>s\<ggreater> |> BI_Stmt o \<downharpoonright>\<^sub>s |> Inl |> Some
           ; inr = \<lambda>s. s |> Inr |> Some in
         \<lambda> Auxupd s \<Rightarrow> inl s C_Absyn.Auxupd
         | Ghostupd s \<Rightarrow> inl s C_Absyn.Ghostupd
         | Spec (s1, s2) \<Rightarrow> inr (Inl (\<lless>s1\<ggreater>, \<lless>s2\<ggreater>))
         | End_spec s \<Rightarrow> inr (Inr \<lless>s\<ggreater>)
         | _ \<Rightarrow> None)
       o parse_comment')
   |> concat
\<close>

subsection\<open>\<close>

definition "pos_of_CDecl = (\<lambda> CDecl _ _ pos \<Rightarrow> pos
                            (*| CStaticAssert _ _ pos \<Rightarrow> pos*))"

definition "pos_of_CConst =
 (\<lambda> CIntConst _ pos \<Rightarrow> pos
  | CCharConst _ pos \<Rightarrow> pos
  | CFloatConst _ pos \<Rightarrow> pos
  | CStrConst _ pos \<Rightarrow> pos)"

definition "pos_of_CBuiltin =
 (\<lambda> CBuiltinVaArg _ _ pos \<Rightarrow> pos
  | CBuiltinOffsetOf _ _ pos \<Rightarrow> pos)"

definition "pos_of_CExpr =
 (\<lambda> CComma _ pos \<Rightarrow> pos
  | CAssign _ _ _ pos \<Rightarrow> pos
  | CCond _ _ _ pos \<Rightarrow> pos
  | CBinary _ _ _ pos \<Rightarrow> pos
  | CCast _ _ pos \<Rightarrow> pos
  | CUnary _ _ pos \<Rightarrow> pos
  | CSizeofExpr _ pos \<Rightarrow> pos
  | CSizeofType _ pos \<Rightarrow> pos
  | CAlignofType _ pos \<Rightarrow> pos
  | CIndex _ _ pos \<Rightarrow> pos
  | CCall _ _ pos \<Rightarrow> pos
  | CMember _ _ _ pos \<Rightarrow> pos
  | CVar _ pos \<Rightarrow> pos
  | CConst c \<Rightarrow> pos_of_CConst c
  | CCompoundLit _ _ pos \<Rightarrow> pos
  | CStatExpr _ pos \<Rightarrow> pos
  | CBuiltinExpr b \<Rightarrow> pos_of_CBuiltin b)"

definition "pos_of_CStat =
 (\<lambda> CLabel _ _ _ pos \<Rightarrow> pos
  | CCase _ _ pos \<Rightarrow> pos
  | CDefault _ pos \<Rightarrow> pos
  | CExpr _ pos \<Rightarrow> pos
  | CCompound _ _ pos \<Rightarrow> pos
  | CIf _ _ _ pos \<Rightarrow> pos
  | CSwitch _ _ pos \<Rightarrow> pos
  | CWhile _ _ _ pos \<Rightarrow> pos
  | CFor _ _ _ _ pos \<Rightarrow> pos
  | CGoto _ pos \<Rightarrow> pos
  | CCont pos \<Rightarrow> pos
  | CBreak pos \<Rightarrow> pos
  | CReturn _ pos \<Rightarrow> pos
  | CAsm _ pos \<Rightarrow> pos)"

definition "pos_of_CFunDef =
 (\<lambda> CFunDef _ _ _ _ pos \<Rightarrow> pos)"

definition "pos_of_CExtDecl =
 (\<lambda> CDeclExt d \<Rightarrow> pos_of_CDecl d
  | CFDefExt f \<Rightarrow> pos_of_CFunDef f
  | CAsmExt _ pos \<Rightarrow> pos)"

definition "pos_of_CBlockItem =
 (\<lambda> CBlockStmt s \<Rightarrow> pos_of_CStat s
  | CBlockDecl d \<Rightarrow> pos_of_CDecl d
  | CNestedFunDef f \<Rightarrow> pos_of_CFunDef f)"

(**************************************************************************************************)

definition pref_ident ("\<langle>_\<rangle>\<^sub>s") where
          "pref_ident s = (if String.length s \<ge> 1 & String.to_list s ! 0 = CHR 0x5F then
                             S.flatten [\<open>StrictC'\<close>, s]
                           else
                             s)"
hide_const pref_ident

definition ident ("\<langle>_\<rangle>\<^sub>i") where
          "ident = (\<lambda> Ident0 s _ _ \<Rightarrow> \<langle>s\<rangle>\<^sub>s)"
hide_const ident

definition ident' ("\<langle>_\<rangle>\<^sub>i\<^sub>'") where
          "ident' = (\<lambda> Ident0 s _ _ \<Rightarrow> \<langle>if s = \<open>const\<close> then S.flatten [\<open>__\<close>, s, \<open>__\<close>] else s\<rangle>\<^sub>s)"
hide_const ident'

definition ident'' ("\<langle>_\<rangle>\<^sub>f") where
          "ident'' = (\<lambda> Ident0 s _ _ \<Rightarrow> Ident1 \<langle>s\<rangle>\<^sub>s)"
hide_const ident''

definition ident_struct_const ("\<langle>_\<rangle>\<^sub>s\<^sub>c") where
          "ident_struct_const = (\<lambda> Ident0 s _ _ \<Rightarrow> \<langle>S.flatten [s, \<open>_C\<close>]\<rangle>\<^sub>s)"
hide_const ident_struct_const

definition "ident_struct_type0 s = S.flatten [s, \<open>_C\<close>]"

definition ident_struct_type ("\<langle>_\<rangle>\<^sub>s\<^sub>t") where
          "ident_struct_type = (\<lambda> Ident0 s _ _ \<Rightarrow> \<langle>ident_struct_type0 s\<rangle>\<^sub>s)"
hide_const ident_struct_type

definition ident_option ("\<langle>_\<rangle>\<^sub>o") where
          "ident_option = map_option' (\<lambda>i. \<langle>i\<rangle>\<^sub>i)"
hide_const ident_option

definition "concat_map = concat oo map"

function (sequential) groupBy where
   "groupBy cmp l =
 (\<lambda> [] \<Rightarrow> []
  | x # xs \<Rightarrow> let cmp_x = cmp x in
              (x # takeWhile cmp_x xs) # groupBy cmp (dropWhile cmp_x xs)) l"
by pat_completeness auto

termination 
 apply(relation "measure (length o snd)", simp+)
by (simp add: le_imp_less_Suc length_dropWhile_le)

definition "decl_spec_ty_tag = (\<lambda> CStructTag \<Rightarrow> StructTy
                                | CUnionTag \<Rightarrow> UnionTy)"

definition "decl_spec_ty l_decl_spec =
 (case List.map_filter (\<lambda> CTypeSpec a \<Rightarrow> Some a | _ \<Rightarrow> None) l_decl_spec of
      [CEnumType (CEnum ide _ _ _) _] \<Rightarrow> EnumTy \<langle>ide\<rangle>\<^sub>o
    | [CSUType (CStruct tag ide _ _ _) _] \<Rightarrow> 
        decl_spec_ty_tag 
          tag
          (case ide of Just i \<Rightarrow> \<langle>i\<rangle>\<^sub>s\<^sub>t)
    | [CTypeDef i _] \<Rightarrow> \<langle>i\<rangle>\<^sub>f
    | [CVoidType _] \<Rightarrow> Void
    | [CBoolType _] \<Rightarrow> Bool
    (* *)
    | [CShortType _, CUnsigType _, CIntType _] \<Rightarrow> Unsigned Short
    | [CLongType _, CUnsigType _, CIntType _] \<Rightarrow> Unsigned Long
    | [CLongType _, CLongType _, CUnsigType _, CIntType _] \<Rightarrow> Unsigned LongLong
    (* *)
    | l \<Rightarrow> 
      let (sig, l) =
        case hd l of 
            CSignedType _ \<Rightarrow> (Some Signed, tl l)
          | CUnsigType _ \<Rightarrow> (Some Unsigned, tl l)
          | _ \<Rightarrow> (None, l) in
      (case
         ( sig
         , case
             map (\<lambda> [CCharType _] \<Rightarrow> Char
                  | [CDoubleType _] \<Rightarrow> Double
                  | [CFloatType _] \<Rightarrow> Float
                  | [CIntType _] \<Rightarrow> Int
                  | [CLongType _] \<Rightarrow> Long
                  | [CLongType _, CLongType _] \<Rightarrow> LongLong
                  | [CShortType _] \<Rightarrow> Short)
                 (groupBy (\<lambda> a b. case (a, b) of (CLongType _, CLongType _) \<Rightarrow> True | _ \<Rightarrow> False) l)
           of [Long, Double] \<Rightarrow> Double
            | [Long, Int] \<Rightarrow> Long
            | [LongLong, Int] \<Rightarrow> LongLong
            | [Short, Int] \<Rightarrow> Short
            | [x] \<Rightarrow> x
            | [] \<Rightarrow> Int)
       of
         (None, Char) \<Rightarrow> PlainChar
       | (None, ty) \<Rightarrow> Signed ty
       | (Some sig, ty) \<Rightarrow> sig ty))"

datatype ('a, 'b, 'c, 'd, 'e, 'f) declaration0 = VarDecl0 'a
                                               | StructDecl0_root 'b
                                               | StructDecl0_child 'c
                                               | TypeDecl0 'd
                                               | ExtFnDecl0 'e
                                               | EnumDecl0 'f

definition "binaryOp =
 (\<lambda> CMulOp \<Rightarrow> Times
  | CDivOp \<Rightarrow> Divides
  | CRmdOp \<Rightarrow> Modulus
  | CAddOp \<Rightarrow> Plus
  | CSubOp \<Rightarrow> Minus
  | CShlOp \<Rightarrow> LShift
  | CShrOp \<Rightarrow> RShift
  | CLeOp \<Rightarrow> Lt
  | CGrOp \<Rightarrow> Gt
  | CLeqOp \<Rightarrow> Leq
  | CGeqOp \<Rightarrow> Geq
  | CEqOp \<Rightarrow> Equals
  | CNeqOp \<Rightarrow> NotEquals
  | CAndOp \<Rightarrow> BitwiseAnd
  | CXorOp \<Rightarrow> BitwiseXOr
  | COrOp \<Rightarrow> BitwiseOr
  | CLndOp \<Rightarrow> LogAnd
  | CLorOp \<Rightarrow> LogOr)"

definition "binoptype_of_CAssignOp =
 (\<lambda> CAssignOp \<Rightarrow> None
  | CMulAssOp \<Rightarrow> Some Times
  | CDivAssOp \<Rightarrow> Some Divides
  | CRmdAssOp \<Rightarrow> Some Modulus
  | CAddAssOp \<Rightarrow> Some Plus
  | CSubAssOp \<Rightarrow> Some Minus
  | CShlAssOp \<Rightarrow> Some LShift
  | CShrAssOp \<Rightarrow> Some RShift
  | CAndAssOp \<Rightarrow> Some BitwiseAnd
  | CXorAssOp \<Rightarrow> Some BitwiseXOr
  | COrAssOp \<Rightarrow> Some BitwiseOr)"

definition "unaryOp =
 (\<lambda> (*CPreIncOp \<Rightarrow> 
  | CPreDecOp \<Rightarrow> 
  | CPostIncOp \<Rightarrow> 
  | CPostDecOp \<Rightarrow> 
  |*) CAdrOp \<Rightarrow> Addr
  (*| CIndOp \<Rightarrow> *)
  | CMinOp \<Rightarrow> Negate
  | CCompOp \<Rightarrow> BitNegate
  | CNegOp \<Rightarrow> Not)"

definition "show_intFlag =
 (\<lambda> FlagUnsigned \<Rightarrow> \<open>u\<close>
  | FlagLong \<Rightarrow> \<open>l\<close>
  | FlagLongLong \<Rightarrow> \<open>ll\<close>
  | FlagImag \<Rightarrow> \<open>i\<close>)"

definition "constant = 
 bogwrap o
 (\<lambda> CIntConst (CInteger i repr (Flags flags)) _ \<Rightarrow>
      NUMCONST i
               (S.flatten (concat (rev $ map2 (\<lambda>flag. \<lambda>True \<Rightarrow> [show_intFlag flag] | _ \<Rightarrow> [])
                                                  [FlagImag, FlagLongLong, FlagLong, FlagUnsigned]
                                                  (to_bl (word_of_int (int_of_integer flags) :: 4 word)))))
               (case repr of DecRepr \<Rightarrow> DEC | HexRepr \<Rightarrow> HEX | OctalRepr \<Rightarrow> OCT)
  | CCharConst (CChar c _) _ \<Rightarrow> NUMCONST (integer_of_char c) \<open>\<close> DEC
  | CFloatConst _ _ \<Rightarrow> not_yet_supported' (S.flatten [\<open>Float not yet supported (String returned)\<close>]) (STRING_LIT \<open>\<close>)
  | CStrConst (CString str _) _ \<Rightarrow> STRING_LIT str)"

definition "function_definition_params0 f = (\<lambda> [CDecl [CTypeSpec (CVoidType _)] [] _] \<Rightarrow> []
                                             | arg \<Rightarrow> map f arg)"

function (sequential)
    expression0 and
    expression and
    initializerList and
    partDesignator and
    initializer0 and
    initializer and
    deriv_decl_spec0 and
    deriv_decl_spec :: "'a CDerivedDeclarator list \<Rightarrow> 'a CDeclarationSpecifier list \<Rightarrow> _" where
   \<open>expression0 e =
 (\<lambda> (*CComma l _ \<Rightarrow> ()*) (* used, to be covered by CStatement *)
  (*| CAssign assignOp "'a CExpression" "'a CExpression" 'a*) (* used, to be covered by CStatement *)
  (*| CCond e1 None e3 _ \<Rightarrow>*) (* not used at all *)
    CCond e1 (Just e2) e3 _ \<Rightarrow> CondExp (expression e1) (expression e2) (expression e3)
  | CBinary bino e1 e2 _ \<Rightarrow> BinOp (binaryOp bino) (expression e1) (expression e2)
  | CCast (CDecl l l_arg _) e _ \<Rightarrow>
      TypeCast (bogwrap (deriv_decl_spec (case l_arg of [((Just (CDeclr _ DDs _ _ _), _), _)] \<Rightarrow> DDs
                                                      | _ \<Rightarrow> [])
                                         l))
               (expression e)
  | CUnary CIndOp e _ \<Rightarrow> Deref (expression e)
  | CUnary una e _ \<Rightarrow> UnOp (unaryOp una) (expression e)
  | CSizeofExpr e _ \<Rightarrow> Sizeof (expression e)
  | CSizeofType (CDecl l _ _) _ \<Rightarrow> SizeofTy (bogwrap (decl_spec_ty l))
  (*| CAlignofType "'a CDeclaration" _*) (* not used in seL4 but used in XtratuM *)
  | CIndex e1 e2 _ \<Rightarrow> ArrayDeref (expression e1) (expression e2)
  | CCall e l _ \<Rightarrow>
      (case
        case e of CVar (Ident0 s _ _) _ \<Rightarrow>
          if s = \<open>__builtin_expect\<close> then
            Some (case l of [x, _] \<Rightarrow> x)
          else
            None
        | _ \<Rightarrow> None
      of
        Some x \<Rightarrow> expression0 x
      | None \<Rightarrow> EFnCall (expression e) (map expression l))
  | CMember e i deref _ \<Rightarrow> StructDot ((if deref then \<downharpoonright>\<^sub>e o Deref else id) $ expression e) \<langle>i\<rangle>\<^sub>s\<^sub>c
  | CVar i _ \<Rightarrow> Var \<langle>i\<rangle>\<^sub>i (Unsynchronized_ref None)
  | CConst c \<Rightarrow> Constant (constant c)
  | CCompoundLit (CDecl l1 _ _) l2 _ \<Rightarrow> CompLiteral (decl_spec_ty l1) (initializerList l2)
  (*| CStatExpr "'a CStatement" _*) (* not used in seL4 but used in XtratuM, for instance in user/tools/xmcparser/rsvmem.host.SECURIFY_preprocessed *)
  (*| CBuiltinExpr "'a CBuiltinThing"*) (* not used in seL4 but used in XtratuM, for instance in user/bootloaders/rsw/common/stdc.SECURIFY_preprocessed *)) e\<close>

 | \<open>expression x = (\<downharpoonright>\<^sub>e o expression0) x\<close>

 | \<open>initializerList l = map (map_prod (map partDesignator) initializer) l\<close>

 | \<open>partDesignator e =
 (\<lambda> CArrDesig e _ \<Rightarrow> DesignE (expression e)
  | CMemberDesig i _ \<Rightarrow> DesignFld \<langle>i\<rangle>\<^sub>s\<^sub>c
  | CRangeDesig _ _ _ \<Rightarrow> not_yet_supported' \<open>CRangeDesig not yet supported (DesignFld returned)\<close> (DesignFld \<open>\<close>)) e\<close>

 | \<open>initializer0 f e =
 (\<lambda> CInitExpr e _ \<Rightarrow> InitE (expression $ f e)
  | CInitList l _ \<Rightarrow> InitList (initializerList l)) e\<close>

 | \<open>initializer e = initializer0 id e\<close>

 | \<open>deriv_decl_spec0 DDs =
 fold (\<lambda> CArrDeclr [] sz _ \<Rightarrow> \<lambda>t. Array
                                    t
                                    (case sz of CNoArrSize False \<Rightarrow> None
                                              | CArrSize False expr \<Rightarrow> Some (expression expr))
       | CPtrDeclr _ _ \<Rightarrow> Ptr
       | CFunDeclr (Right (arg, _)) _ _ \<Rightarrow>
           \<lambda>t. Function t (function_definition_params0
                            (\<lambda> CDecl l_decl_spec _ _ \<Rightarrow> decl_spec_ty l_decl_spec)
                            arg))
      (rev DDs)\<close>

 | \<open>deriv_decl_spec DDs = deriv_decl_spec0 DDs o decl_spec_ty\<close>

by pat_completeness auto

termination
(* apply(relation "case_sum (case_sum size (size_list (size o snd)))
                          (case_sum size size)
                 <*mlex*>
                 {}")
 apply (simp add: wf_mlex)
 apply(simp+)*)
sorry

subsection\<open>\<close>

definition "return x acc = (acc, x)"
definition bind where
          "bind m f acc = (let (acc, x) = m acc in f x acc)"

adhoc_overloading Monad_Syntax.bind bind

definition "unsupported s =
 (let p = OnlyPos NoPosition (NoPosition, 0) in
  return $ not_yet_supported' (S.flatten [\<open>Statements in expression not yet supported \<close>, s, \<open> (empty variable returned)\<close>])
                              (CVar (Ident0 \<open>\<close> 0 p) p))"

fun foldM where 
   "foldM f [] = return []" |
   "foldM f (x # xs) = do { x \<leftarrow> f x;
                            xs \<leftarrow> foldM f xs;
                            return (x # xs) }"

definition "foldM\<^sub>o f =
 (\<lambda> Nothing \<Rightarrow> return Nothing
  | Just e \<Rightarrow> do { e \<leftarrow> f e;
                   return (Just e) })"

function (sequential)
    stmt_out_of_expr where
   \<open>stmt_out_of_expr e =
 (\<lambda> CComma l pos \<Rightarrow>
    do { l \<leftarrow> foldM stmt_out_of_expr l;
         unsupported \<open>CComma\<close> }
  | CAssign ass_op e1 e2 pos \<Rightarrow> 
    do { stmt_out_of_expr e1;
         stmt_out_of_expr e2;
         unsupported \<open>CAssign\<close> }
  | CCond e1 o_e2 e3 pos \<Rightarrow>
    do { e1 \<leftarrow> stmt_out_of_expr e1;
         o_e2 \<leftarrow> foldM\<^sub>o stmt_out_of_expr o_e2;
         e3 \<leftarrow> stmt_out_of_expr e3;
         return $ CCond e1 o_e2 e3 pos }
  | CBinary bin e1 e2 pos \<Rightarrow>
    do { e1 \<leftarrow> stmt_out_of_expr e1;
         e2 \<leftarrow> stmt_out_of_expr e2;
         return $ CBinary bin e1 e2 pos }
  | CCast d e pos \<Rightarrow>
    do { e \<leftarrow>  stmt_out_of_expr e;
         return $ CCast d e pos }
  | CUnary una e pos \<Rightarrow>
    do { e \<leftarrow> stmt_out_of_expr e;
         case
           case una of CPreIncOp \<Rightarrow> Some \<open>CPreIncOp\<close>
                     | CPreDecOp \<Rightarrow> Some \<open>CPreDecOp\<close>
                     | CPostIncOp \<Rightarrow> Some \<open>CPostIncOp\<close>
                     | CPostDecOp \<Rightarrow> Some \<open>CPostDecOp\<close>
                     | _ \<Rightarrow> None
         of
           None \<Rightarrow> return $ CUnary una e pos 
         | Some s \<Rightarrow> unsupported (S.flatten [s, \<open> |> CUnary\<close>]) }
  | CAlignofType _ _ \<Rightarrow> unsupported \<open>CAlignofType\<close>
  | CIndex e1 e2 pos \<Rightarrow>
    do { e2 \<leftarrow> stmt_out_of_expr e2;
         e1 \<leftarrow> stmt_out_of_expr e1;
         return $ CIndex e1 e2 pos }
  | CCall e l pos \<Rightarrow>
    do { e \<leftarrow> stmt_out_of_expr e;
         l \<leftarrow> foldM stmt_out_of_expr l;
         return $ CCall e l pos }
  | CStatExpr _ _ \<Rightarrow> unsupported \<open>CStatExpr\<close>
  | CBuiltinExpr _ \<Rightarrow> unsupported \<open>CBuiltinExpr\<close>
  | x \<Rightarrow>
    (* FIXME: not yet supported: in principle, the treatment must continue to treat all constructors
                                 and not immediately return *)
    return x) e\<close>
by pat_completeness auto

termination sorry

definition "stmt_out_of_expr' x = stmt_out_of_expr x () |> snd"

subsection\<open>\<close>

datatype ('id, 'node1, 'node2, 'other) struct_tree =
    Struct_tree "'id option" 'node1 "((('id, 'node1, 'node2, 'other) struct_tree \<times> 'node2) + 'other) list"
datatype ('id, 'node1, 'node2, 'other) struct_flat =
    Struct_root 'id 'node1 "('id \<times> 'node2 + 'other) list"
  | Struct_leaf "('id \<times> 'node1) + 'other"

function (sequential)
    struct_conv where
   "struct_conv a = 
 (\<lambda> Struct_tree n n' child \<Rightarrow>
      let n = case n of None \<Rightarrow> S.flatten [\<open>ISA_anon_struct|\<close>, fresh_ident ()]
                      | Some n \<Rightarrow> ident_struct_type0 n in
      (n, case child of
            [] \<Rightarrow> [Struct_leaf (Inl (n, n'))]
          | _ \<Rightarrow> let l = map (map_sum (map_prod struct_conv id) id) child in
                 Struct_root n n' (map (\<lambda> Inl ((x, _), n') \<Rightarrow> Inl (x, n') | Inr x \<Rightarrow> Inr x) l)
                  # concat_map (\<lambda> Inl ((_, l), _) \<Rightarrow> l | Inr b \<Rightarrow> [Struct_leaf (Inr b)]) l)) a"
by pat_completeness auto

termination
 apply(relation "size <*mlex*> {}", simp add: wf_mlex, clarsimp, rule mlex_less)
 subgoal for x1 x2 x21 x22 xa aa b
  apply(case_tac xa, clarsimp, auto)
  apply(simp add: size_prod_def)
  by (metis (no_types, lifting) add.commute add_Suc case_prod_conv not_less_eq size_list_estimation sum.size_gen(1) trans_less_add2)
done

subsection\<open>\<close>

function (sequential)
    tree_of_decl_spec where 
   "tree_of_decl_spec s =
 (\<lambda> CStruct tag n opt l a \<Rightarrow> 
      let l_opt = case opt of Nothing \<Rightarrow> [] | Just l \<Rightarrow> l in
      Struct_tree
        \<langle>n\<rangle>\<^sub>o
        (tag, l_opt, l, a)
        (map (\<lambda> CDecl l1 l2 _ \<Rightarrow>
                  (case List.map_filter (\<lambda> CTypeSpec (CSUType (CStruct tag n (Just l0) l a) _) \<Rightarrow>
                                             Some (CStruct tag n (Just l0) l a, (tag, l2))
                                         | _ \<Rightarrow> None)
                                        l1
                   of [x] \<Rightarrow> Inl $ map_prod tree_of_decl_spec id x
                    | _ \<Rightarrow> Inr (l1, l2)))
             l_opt)) s"
by pat_completeness auto

termination sorry

definition "decl_spec0 l_decl_spec = (\<lambda> (l_arg, pos_arg).
  (case List.map_filter (\<lambda> CTypeSpec (CEnumType (CEnum n (Just (x # xs)) _ _) _) \<Rightarrow>
                             Some (EnumDecl0 (bogwrap \<langle>n\<rangle>\<^sub>o, map (\<lambda>(i,e). (\<langle>i\<rangle>\<^sub>i, map_option' expression e)) (x # xs)))
                         | _ \<Rightarrow> None) l_decl_spec
   of x # _ \<Rightarrow> [x]
    | [] \<Rightarrow> [])
  @
 (let (struct_name, l_last) =
    case List.map_filter (\<lambda> CTypeSpec (CSUType (CStruct tag n opt l a) _) \<Rightarrow> map_option' (\<lambda>_. (CStruct tag n opt l a, tag)) opt
                          | _ \<Rightarrow> None)
                         l_decl_spec
    of [] \<Rightarrow> (None, [])
     | (s, tag) # _ (* in XtratuM and seL4, the remaining does not contain other CTypeSpec *) \<Rightarrow>
         map_prod
           (Some o decl_spec_ty_tag tag)
           (List.map_filter (\<lambda> Struct_root s n l \<Rightarrow> Some (StructDecl0_root (s, n, l))
                             | Struct_leaf (Inl d) \<Rightarrow> Some (StructDecl0_child d)
                             | Struct_leaf (Inr _) \<Rightarrow> None))
           (struct_conv $ tree_of_decl_spec s) in
  (if list_ex (\<lambda> CStorageSpec (CTypedef _) \<Rightarrow> True | _ \<Rightarrow> False) l_decl_spec then
     map (\<lambda> ((Just (CDeclr n DDs _ _ _), _), _) \<Rightarrow> TypeDecl0 (n, struct_name, DDs)) l_arg
   else
     fold
       (\<lambda> ((Just (CDeclr n DDs _ gcc_attr pos), init), _) \<Rightarrow> \<lambda> (acc, pos2).
         let pos1 = p_first_of_NodeInfo pos in
         ( (case List.extract (\<lambda> CFunDeclr _ _ _ \<Rightarrow> True | _ \<Rightarrow> False) DDs (* in seL4 and XtratuM, there is at most only one CFunDeclr *) of
              Some (DDs0, CFunDeclr l_arg l_attr a, DDs1) \<Rightarrow> ExtFnDecl0 (n, DDs0, (l_arg, l_attr, a), DDs1, gcc_attr)
            | None \<Rightarrow> VarDecl0 (n, struct_name, DDs, init, pos1, pos2, gcc_attr))
           # acc
         , pos1))
       (rev l_arg)
       ([], pos_arg)
     |> fst)
  @ l_last))"

definition attrs0 :: "CAttr \<Rightarrow> _" where
          "attrs0 =
 (\<lambda> CAttr i [] _ \<Rightarrow> GCC_AttribID \<langle>i\<rangle>\<^sub>i\<^sub>' (* example seL4: 569 *)
  | CAttr i l _ \<Rightarrow> GCC_AttribFn \<langle>i\<rangle>\<^sub>i (map expression l) (* example seL4: 873 *))"

context begin

private definition "union_load l = map_prod (\<lambda>_. False) (RBT.union (RBT.bulkload (map (\<lambda>x. (x, ())) l)))"
private definition "keys_empty f = (\<lambda> (b, rbt). if b & RBT.is_empty rbt then [] else [f (RBT.keys rbt)])"
private definition "union_load' =
  fold (\<lambda>x (b, acc, rbt). (False, case RBT.lookup rbt x of None \<Rightarrow> (x # acc, RBT.insert x () rbt)
                                                         | Some _ \<Rightarrow> (acc, rbt)))"
private definition "keys_empty' f = (\<lambda> (b, acc, rbt). if b & RBT.is_empty rbt then [] else [f (rev acc)])"

definition "collapse_mod_attribs l =
 (let (mods, attribs, specs) =
    fold (\<lambda> x (mods, attribs, specs).
           case x of fn_modifies l \<Rightarrow> (union_load l mods, attribs, specs)
           | gcc_attribs l \<Rightarrow> (mods, union_load' l attribs, specs)
           | _ \<Rightarrow> (mods, attribs, x # specs))
         l
         ((True, RBT.empty), (True, [], RBT.empty), []) in
  keys_empty fn_modifies mods @ keys_empty' gcc_attribs attribs @ specs)"

end

definition "attrs' l_decl_spec DDs gcc_attr pos_rbt =
 (let l = concat
            [ List.map_filter (\<lambda> CTypeQual (CAttrQual x) \<Rightarrow> Some (attrs0 x)
                               | CFunSpec (CNoreturnQual _) \<Rightarrow> Some (GCC_AttribID \<open>noreturn\<close>)
                               | _ \<Rightarrow> None)
                              (rev l_decl_spec)
            , map attrs0 ( concat_map (let f_attr = List.map_filter (\<lambda>CAttrQual x \<Rightarrow> Some x | _ \<Rightarrow> None) in
                                       \<lambda> CPtrDeclr l _ \<Rightarrow> f_attr l
                                       | CArrDeclr l _ _ \<Rightarrow> f_attr l
                                       | CFunDeclr _ l _ \<Rightarrow> l)
                                      DDs
                          @ gcc_attr)]
    ; fnspec = case pos_rbt of ((rbt, Some pos1), pos2) \<Rightarrow> filter_fnspec (comment_interval rbt (pos1, pos2))
                             | _ \<Rightarrow> [] in
  collapse_mod_attribs
    (if l = [] then
       fnspec
     else
       gcc_attribs l # fnspec))"

definition 
 decl_spec :: "NodeInfo CDeclarationSpecifier list \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> declaration list"
where
"decl_spec l_decl_spec l_arg pos_rbt = 
  map (let mk_id = \<lambda> Just i \<Rightarrow> bogwrap \<langle>i\<rangle>\<^sub>i
         ; f_struct_ty = \<lambda>DDs. \<lambda> None \<Rightarrow> deriv_decl_spec DDs l_decl_spec
                               | Some ty \<Rightarrow> deriv_decl_spec0 DDs ty in
       \<lambda> VarDecl0 (n, struct_name, DDs, init, pos1, pos2, gcc_attr) \<Rightarrow> 
           VarDecl ( f_struct_ty DDs struct_name
                   , mk_id n
                   , List.map_filter (\<lambda> CStorageSpec (CRegister _) \<Rightarrow> Some SC_REGISTER
                                      | CStorageSpec (CStatic _) \<Rightarrow> Some SC_STATIC
                                      | CStorageSpec (CExtern _) \<Rightarrow> Some SC_EXTERN
                                      | _ \<Rightarrow> None) l_decl_spec
                   , map_option' (initializer0 stmt_out_of_expr') init
                   , let l = rev $ map attrs0 gcc_attr in
                     case filter_owned_by (comment_interval (case pos_rbt of ((rbt, _), _) \<Rightarrow> rbt) (pos1, pos2)) of
                       None \<Rightarrow> l
                     | Some x \<Rightarrow> x # l)
       | StructDecl0_root (n, _, l) \<Rightarrow>
           StructDecl
             (bogwrap n)
             (concat $ map
               (\<lambda> Inl (s, tag, l_prod) \<Rightarrow>
                    map (\<lambda> ((Just (CDeclr (Just i) DDs _ _ _), _), _) \<Rightarrow>
                           (deriv_decl_spec0 DDs (decl_spec_ty_tag tag s), bogwrap \<langle>i\<rangle>\<^sub>s\<^sub>c))
                        l_prod
                | Inr (l_decl_spec, l_prod) \<Rightarrow>
                    map (\<lambda> ((Just (CDeclr (Just i) DDs _ _ _), _), _) \<Rightarrow>
                           (deriv_decl_spec DDs l_decl_spec, bogwrap \<langle>i\<rangle>\<^sub>s\<^sub>c)
                         | ((Nothing, Nothing), Just e) \<Rightarrow>
                           let (b, msg) = case decl_spec_ty l_decl_spec :: expr ctype
                                                                        of Signed _ \<Rightarrow> (True, \<open>Signed\<close>)
                                                                         | Unsigned _ \<Rightarrow> (False, \<open>Unsigned\<close>)
                                                                         | _ \<Rightarrow> (False, \<open>Unsigned (default)\<close>) in
                           not_yet_supported' (S.flatten [\<open>Anonymous bitfield (\<close>, msg, \<open> returned) not yet supported\<close>])
                             (Bitfield b (expression e), bogwrap \<open>\<close>))
                        l_prod)
               l)
       | StructDecl0_child (n, _, l_child, _, _) \<Rightarrow>
           StructDecl
             (bogwrap n)
             (concat $ map
               (\<lambda> CDecl l_decl_spec l_prod _ \<Rightarrow>
                 map (\<lambda> ((Just (CDeclr (Just i) DDs _ _ _), _), _) \<Rightarrow>
                        (deriv_decl_spec DDs l_decl_spec, bogwrap \<langle>i\<rangle>\<^sub>i))
                     l_prod)
               l_child)
       | TypeDecl0 (n, struct_name, DDs) \<Rightarrow> TypeDecl [(f_struct_ty DDs struct_name, mk_id n)]
       | ExtFnDecl0 (Just i, DDs0, (l_arg, l_attr, a), DDs1, gcc_attr) \<Rightarrow>
           ExtFnDecl (deriv_decl_spec DDs1 l_decl_spec)
                     (bogwrap \<langle>i\<rangle>\<^sub>i)
                     (case l_arg of
                        Left l \<Rightarrow> map (\<lambda> i \<Rightarrow> (\<langle>i\<rangle>\<^sub>f, None)) l
                      | Right ([CDecl [CTypeSpec (CVoidType _)] [] _], False) \<Rightarrow> []
                      | Right (l, False) \<Rightarrow>
                          map (\<lambda> CDecl l_decl_spec l_name _ \<Rightarrow>
                                let (n, DDs) = 
                                  case l_name of [((Just (CDeclr n DDs _ _ _), _), _)] \<Rightarrow> (\<langle>n\<rangle>\<^sub>o, DDs)
                                               | _ \<Rightarrow> (None, []) in
                                (deriv_decl_spec DDs l_decl_spec, n))
                              l
                      | Right (l, True) \<Rightarrow>
                          not_yet_supported' (S.flatten [\<open>Variadic function not yet supported in \<close>, \<langle>i\<rangle>\<^sub>i, \<open> (empty list returned)\<close>]) [])
                     (attrs' l_decl_spec (DDs0 @ CFunDeclr l_arg l_attr a # DDs1) gcc_attr pos_rbt)
       | EnumDecl0 (n, l) \<Rightarrow> EnumDecl n (map (map_prod bogwrap id) l))
   $ decl_spec0 l_decl_spec l_arg"

(**************************************************************************************************)

section \<open>\<close>

definition "declaration" :: "_ \<Rightarrow> _ \<Rightarrow> CDecl \<Rightarrow> _ list" where
           "declaration pos_rbt f_decl =
 (\<lambda> CDecl l_decl_spec l_arg pos \<Rightarrow>
  map (f_decl o bogwrap)
      (decl_spec l_decl_spec (l_arg, p_last_of_NodeInfo pos) (pos_rbt, p_first_of_NodeInfo pos)))"

fun statement0_case where
   \<open>statement0_case l s =
 (\<lambda> CCase e s _ \<Rightarrow> statement0_case (e # l) s
  | CDefault s _ \<Rightarrow> (True, rev l, s)
  | _ \<Rightarrow> (False, rev l, s)) s\<close>

function (sequential)
    remove_last_break where
   \<open>remove_last_break s = 
 (\<lambda> CCompound l0 (x # xs) a \<Rightarrow>
     (case
       (case rev (x # xs) of
          CBlockStmt (CCompound l0 l'' a) # l' \<Rightarrow> 
           (case remove_last_break (CCompound l0 l'' a) of None \<Rightarrow> l'
                                                         | Some x \<Rightarrow> CBlockStmt x # l')
        | l \<Rightarrow> dropWhile (\<lambda> CBlockStmt (CBreak _) \<Rightarrow> True | _ \<Rightarrow> False) l)
     of [] \<Rightarrow> None
      | l \<Rightarrow> Some (CCompound l0 (rev l) a))
  | CCompound _ [] _ \<Rightarrow> None
  | CBreak _ \<Rightarrow> None) s\<close>
by pat_completeness auto

termination sorry

definition "statement_While expr = (\<lambda> (stat, pos_stat) is_do (pos, rbt).
  Trap BreakT $ \<downharpoonright>\<^sub>s
    (let body = \<downharpoonright>\<^sub>s $ Trap ContinueT stat
       ; loop =
           While
             (expression $ stmt_out_of_expr' expr)
             (filter_invariant
               (comment_interval rbt
                                 ( if is_do then
                                     p_first_of_NodeInfo pos
                                   else
                                     p_last_of_NodeInfo (pos_of_CExpr expr)
                                 , p_first_of_NodeInfo pos_stat)))
             body in
     if is_do then
       Block (map BI_Stmt [body, \<downharpoonright>\<^sub>s loop])
     else loop))"

fun statement_of_expression_CAssign_fun where
   "statement_of_expression_CAssign_fun e =
 (\<lambda> CVar _ _ \<Rightarrow> True
  | CMember e _ False _ \<Rightarrow> statement_of_expression_CAssign_fun e
  | _ \<Rightarrow> False) e"

definition "statement_of_expression_CAssign ass_op e1 e2 =
 (let e1 = stmt_out_of_expr' e1
    ; e2 = stmt_out_of_expr' e2 in
  case
    case e2 of
      CCall f l_arg _ \<Rightarrow> 
        if statement_of_expression_CAssign_fun e1 \<and> ass_op = CAssignOp then
          Some $ AssignFnCall (Some (expression e1)) (expression f) (map expression l_arg)
        else
          None
    | _ \<Rightarrow> None
  of
    Some s \<Rightarrow> s
  | _ \<Rightarrow>
        let e1 = expression e1
          ; e2 = expression e2 in
        Assign e1 (case binoptype_of_CAssignOp ass_op of None \<Rightarrow> e2
                                                       | Some ass_op \<Rightarrow> \<downharpoonright>\<^sub>e $ BinOp ass_op e1 e2))"

definition "expr_int i = \<downharpoonright>\<^sub>e $ Constant (bogwrap (NUMCONST i \<open>\<close> DEC))"

function (sequential)
    statement_node_of_expression where
   "statement_node_of_expression e =
 (let var_const = \<lambda> l. if list_all (\<lambda> CConst _ \<Rightarrow> True | CVar _ _ \<Rightarrow> True | _ \<Rightarrow> False) l then
                         EmptyStmt
                       else error \<open>not yet supported\<close> in
  \<lambda> CAssign ass_op e1 e2 _ \<Rightarrow> statement_of_expression_CAssign ass_op e1 e2
  | CComma l _ \<Rightarrow> Block $ map (BI_Stmt o \<downharpoonright>\<^sub>s o statement_node_of_expression) l
  | CUnary ass_op expr _ \<Rightarrow>
      let (pre_post, oper) = case ass_op of
                              CPreIncOp \<Rightarrow> (False, Plus)
                            | CPreDecOp \<Rightarrow> (False, Minus)
                            | CPostIncOp \<Rightarrow> (True, Plus)
                            | CPostDecOp \<Rightarrow> (True, Minus)
         ; expr = expression expr in
      if pre_post (* the result would be different in case we have: CAssign _ _ (CUnary _ _ _) *) then
        Assign expr (\<downharpoonright>\<^sub>e $ BinOp oper expr (expr_int 1)) 
      else
        Assign expr (\<downharpoonright>\<^sub>e $ BinOp oper expr (expr_int 1))
  | CCall f l_arg _ \<Rightarrow> AssignFnCall None (expression $ stmt_out_of_expr' f) (map (expression o stmt_out_of_expr') l_arg)
  | CCast _ (CCall f l_arg _) _ \<Rightarrow> AssignFnCall None (expression $ stmt_out_of_expr' f) (map (expression o stmt_out_of_expr') l_arg)
  | CCast _ e _ \<Rightarrow> var_const [e]
  | CBinary _ e1 e2 _ \<Rightarrow> var_const [e1, e2]) e"
by pat_completeness auto

termination sorry

definition "statement_node_of_expression' =
 (\<lambda> Nothing \<Rightarrow> \<lambda>_. EmptyStmt
  | Just e \<Rightarrow>
      let stmt = statement_node_of_expression e in
      (\<lambda> None \<Rightarrow> stmt
       | Some (pos_stat, rbt) \<Rightarrow> 
           (case filter_auxupd (comment_interval rbt
                                                 ( p_last_of_NodeInfo (pos_of_CExpr e)
                                                 , p_first_of_NodeInfo pos_stat)) of
              None \<Rightarrow> stmt
            | Some s2 \<Rightarrow>
                let f = \<lambda> l1 l2. Block (l1 @ map (BI_Stmt o \<downharpoonright>\<^sub>s) l2) in
                (case stmt of Block l \<Rightarrow> f l [s2]
                            | s1 \<Rightarrow> f [] [s1, s2]))))"

definition "statement_For exp_decl o_expr2 o_expr3 = (\<lambda> (stat, pos_stat) (pos, rbt).
  let of_expr = \<lambda>f o_expr. map (BI_Stmt o \<downharpoonright>\<^sub>s)
                             $ f [ statement_node_of_expression' o_expr (Some (pos_stat, rbt)) ] in
  Block ( (case exp_decl of Left o_expr1 \<Rightarrow> of_expr id o_expr1
                          | Right decl \<Rightarrow> declaration (rbt, None) BI_Decl decl)
        @ [BI_Stmt $ \<downharpoonright>\<^sub>s $
             Trap BreakT $ \<downharpoonright>\<^sub>s $
               While (case o_expr2 of Nothing \<Rightarrow> expr_int 1
                                    | Just expr \<Rightarrow> expression $ stmt_out_of_expr' expr)
                     (filter_invariant
                       (comment_interval 
                         rbt
                         ( let p_last = p_last_of_NodeInfo o pos_of_CExpr in
                           case o_expr3 of Nothing \<Rightarrow>
                             (case o_expr2 of Nothing \<Rightarrow>
                                (case exp_decl of Left Nothing \<Rightarrow> p_first_of_NodeInfo pos
                                                | Left (Just e) \<Rightarrow> p_last e
                                                | Right d \<Rightarrow> p_last_of_NodeInfo (pos_of_CDecl d))
                              | Just e \<Rightarrow> p_last e)
                           | Just e \<Rightarrow> p_last e
                         , p_first_of_NodeInfo pos_stat)))
                     (\<downharpoonright>\<^sub>s $ Block (of_expr (Cons $ Trap ContinueT stat) o_expr3))]))"

definition "statement_Switch statement0 block_item_list0 expr l n_info =
     (Trap BreakT $ \<downharpoonright>\<^sub>s $
        Switch (expression expr)
               (case l
                  |> map (\<lambda> CBlockStmt s \<Rightarrow> s)
                  |> groupBy (\<lambda> _. \<lambda> CDefault _ _ \<Rightarrow> False
                                   | CCase _ _ _ \<Rightarrow> False
                                   | _ \<Rightarrow> True)
                  |> (\<lambda>l.
                      foldr
                        (\<lambda> x # xs \<Rightarrow> \<lambda>(acc, pos2).
                          let pos1 = p_first_of_NodeInfo (pos_of_CStat x) in
                          (map_prod
                            (\<lambda> [] \<Rightarrow> [None] | l \<Rightarrow> map (Some o expression) l)
                            (\<lambda>x. case remove_last_break (CCompound [] (map CBlockStmt (x # xs)) n_info) of
                                   None \<Rightarrow> []
                                 | Some (CCompound _ l _) \<Rightarrow> block_item_list0 l (pos1, pos2))
                            (let (b, l, s) = statement0_case [] x in
                             if b then ([], s) else (l, s)) # acc, pos1))
                        l
                        ([], p_last_of_NodeInfo n_info))
                  |> fst
                  |> partition (\<lambda> ([None], _) \<Rightarrow> True | _ \<Rightarrow> False)
                of (l_def, l_case) \<Rightarrow>
                     l_case @ (if l_def = [] then [([None], [BI_Stmt (\<downharpoonright>\<^sub>s EmptyStmt)])] else l_def)))"

definition "statement_If statement0 expr stat1 o_stat2 =
                                IfStmt (expression expr)
                                       (statement0 stat1)
                                       (case o_stat2 of Nothing \<Rightarrow> \<downharpoonright>\<^sub>s EmptyStmt
                                                      | Just stat2 \<Rightarrow> statement0 stat2)"

definition \<open>stringLiteral = (\<lambda> CStrLit (CString s _) _ \<Rightarrow> String.replace_chars (\<lambda> x \<Rightarrow> if x = CHR 10 then \<open>\n\<close> else \<degree>x\<degree>) s)\<close>
text \<open>@{const stringLiteral} is mimicking how newline characters are parsed in the original ML parser.\<close>
definition "assemblyOperand = map (\<lambda> CAsmOperand o_i s e _ \<Rightarrow> (\<langle>o_i\<rangle>\<^sub>o, stringLiteral s, expression e))"

fun group_spec_aux1 and
    group_spec_aux2 where
   "group_spec_aux1 l x =
   (\<lambda> [] \<Rightarrow> concat $ rev l
    | Inl x # xs \<Rightarrow> group_spec_aux1 (x # l) xs
    | Inr [Inl x1] # Inl l_body # Inr [Inr x2] # xs \<Rightarrow> group_spec_aux2 l x1 l_body x2 xs
    | Inr [Inl x1, Inr x2] # xs \<Rightarrow> group_spec_aux2 l x1 [] x2 xs) x"
 | "group_spec_aux2 l x1 l_body x2 xs =
      group_spec_aux1 ([BI_Stmt (\<downharpoonright>\<^sub>s (C_Absyn.Spec (x1, map (\<lambda> BI_Stmt s \<Rightarrow> s) l_body, x2)))] # l) xs"

definition "group_spec l = l
  |> groupBy (\<lambda> a b. case (a, b) of (Inl _, Inl _) \<Rightarrow> True
                                  | (Inr _, Inr _) \<Rightarrow> True
                                  | _ \<Rightarrow> False)
  |> map (\<lambda> Inl x # xs \<Rightarrow> Inl (x # map (\<lambda> Inl x \<Rightarrow> x) xs)
          | Inr x # xs \<Rightarrow> Inr (x # map (\<lambda> Inr x \<Rightarrow> x) xs))
  |> group_spec_aux1 []"

function (sequential)
    statement0 :: "_ \<Rightarrow> CStat \<Rightarrow> _" and
    block_item_list0 :: "_ \<Rightarrow> CBlockItem list \<Rightarrow> _ \<Rightarrow> block_item list" and
    block_item_list0' where
   \<open>statement0 rbt s = (\<downharpoonright>\<^sub>s o
 (\<lambda> CLabel n stat l_attr _ \<Rightarrow> (* used *) not_yet_supported' \<open>CLabel not yet supported (Break returned)\<close> Break
  (*| CCase expr stat _ \<Rightarrow> (* used, to be covered by CSwitch *)
  | CDefault stat _ \<Rightarrow> (* used, to be covered by CSwitch *)
  *)| CExpr e _ \<Rightarrow> statement_node_of_expression' e None
  | CCompound [] l pos \<Rightarrow> Block (block_item_list0' rbt l pos)
  (*| CCompound _ _ _ \<Rightarrow> error \<open>The following token has not yet been detected in the source code of XtratuM: __label__\<close>
  *)
  | CIf expr stat1 o_stat2 _ \<Rightarrow> statement_If (statement0 rbt) (stmt_out_of_expr' expr) stat1 o_stat2
  | CSwitch expr (CCompound [] l n_info) _ \<Rightarrow> statement_Switch (statement0 rbt) (block_item_list0 rbt) expr l n_info
  | CWhile expr stat is_do pos \<Rightarrow> statement_While expr (statement0 rbt stat, pos_of_CStat stat) is_do (pos, rbt)

  | CFor exp_decl o_expr2 o_expr3 stat pos \<Rightarrow>
      statement_For exp_decl o_expr2 o_expr3 (statement0 rbt stat, pos_of_CStat stat) (pos, rbt)
  | CGoto Ident _ \<Rightarrow> (* not used in l4v *) not_yet_supported' \<open>CGoto not yet supported (Break returned)\<close> Break
  | CCont _ \<Rightarrow> Continue
  | CBreak _ \<Rightarrow> Break
  | CReturn (Just (CCall f l_arg _)) _ \<Rightarrow> ReturnFnCall (expression f) (map expression l_arg)
  | CReturn o_expr _ \<Rightarrow> Return $ map_option' (expression o stmt_out_of_expr') o_expr
  | CAsm (CAsmStmt (Just (CVolatQual _)) s l1 l2 l3 _) _ \<Rightarrow> AsmStmt True (Asmblock
                                                                           (stringLiteral s)
                                                                           (assemblyOperand l1)
                                                                           (assemblyOperand l2)
                                                                           (map stringLiteral l3)))) s\<close>
|  "block_item_list0 rbt l = (\<lambda>(pos1, pos2).
 (if l = [] then
    [filter_statement (comment_interval rbt (pos1, pos2))]
  else
    fold
      (\<lambda>x (acc, pos1).
        let n = pos_of_CBlockItem x in
        (   map Inl (case x of CBlockStmt s \<Rightarrow> [BI_Stmt (statement0 rbt s)]
                             | CBlockDecl d \<Rightarrow> declaration (rbt, None) BI_Decl d
                             | CNestedFunDef _ \<Rightarrow> (* not used in seL4, but used in XtratuM *)
                                 not_yet_supported' \<open>CNestedFunDef not yet supported (empty list returned)\<close> [])
          # filter_statement (comment_interval rbt (pos1, p_first_of_NodeInfo n))
          # acc
        , p_last_of_NodeInfo n))
      l
      ([], pos1)
    |> fst |> rev)
  |> concat |> group_spec)"
|  "block_item_list0' rbt l pos = block_item_list0 rbt l (p_first_of_NodeInfo pos, p_last_of_NodeInfo pos)"
by pat_completeness auto

termination sorry

definition block_item_list :: "_ \<Rightarrow> CBlockItem list \<Rightarrow> _ \<Rightarrow> body" where
          "block_item_list = bogwrap ooo block_item_list0'"

definition "function_definition_params f_name =
  function_definition_params0 (\<lambda> CDecl l_decl_spec [((Just (CDeclr (Just i) DDs _ _ _), _), _)] _ \<Rightarrow>
                                   (deriv_decl_spec DDs l_decl_spec, f_name \<langle>i\<rangle>\<^sub>i))"

definition function_definition :: "_ \<Rightarrow> CFunDef \<Rightarrow> ext_decl" where
          "function_definition =
 (\<lambda> (rbt, pos_init).
  \<lambda> CFunDef l_decl_spec (CDeclr (Just i) DDs_root asmname cattrs _(*at*)) [] (CCompound [] l_stmt pos_stmt) pos \<Rightarrow> 
      (case DDs_root of CFunDeclr (Right (arg, _)) _ _ # DDs \<Rightarrow>
       let l_fnspec = attrs' l_decl_spec DDs_root [] ((rbt, pos_init), p_first_of_NodeInfo pos)
         ; rettype = let ret_ty = decl_spec_ty l_decl_spec in
                     case DDs of [] \<Rightarrow> ret_ty | [CPtrDeclr _ _] \<Rightarrow> Ptr ret_ty
         ; name = bogwrap \<langle>i\<rangle>\<^sub>i in
       if list_ex (\<lambda> didnt_translate \<Rightarrow> True | _ \<Rightarrow> False) l_fnspec then
         Decl (bogwrap (ExtFnDecl rettype name (function_definition_params Some arg) l_fnspec))
       else
         FnDefn
           (rettype, name)
           (function_definition_params bogwrap arg)
           l_fnspec
           (block_item_list rbt l_stmt pos_stmt))
  | CFunDef _ _ _ _ _ \<Rightarrow> error \<open>Not yet covered: This case means the parsing has actually visited the 'function_declarator_old' branch, see Parser.y .\<close>)"

definition external_declaration :: "_ \<Rightarrow> CExtDecl \<Rightarrow> ext_decl list" where
          "external_declaration pos_init =
 (\<lambda> CFDefExt f \<Rightarrow> [function_definition pos_init f]
  | CDeclExt d \<Rightarrow> declaration pos_init Decl d
  | CAsmExt _ _ \<Rightarrow> not_yet_supported' \<open>Assembly declaration not yet supported (empty list returned)\<close> [])"

definition translation_unit :: "CTranslUnit \<times> Comment list \<times> integer list \<Rightarrow> c_ast" where
          "translation_unit =
 (\<lambda> (CTranslUnit l pos, l_comm, _) \<Rightarrow>
  let (l_comm, rbt) =
      case current_parsing_style of
        Style_Haskell \<Rightarrow>
        ( map (\<lambda> Comment (Position pp ff ll cc) ss fmt \<Rightarrow> 
                 Comment (Position pp (if ff = \<open>\<close> then
                                         case p_first_of_NodeInfo pos of (Position _ ff _ _, _) \<Rightarrow> ff
                                       else ff) ll cc) ss fmt) l_comm
        , fold (\<lambda> Comment (Position _ ff ll cc) ss _ \<Rightarrow> \<lambda>rbt.
                 let k = (ff, ll) in
                 RBT.insert
                   k
                   (let rbt = case RBT.lookup rbt k of None \<Rightarrow> RBT.empty
                                                     | Some rbt \<Rightarrow> rbt in
                    case RBT.lookup rbt cc of None \<Rightarrow> RBT.insert cc ss rbt
                                            | Some ss' \<Rightarrow> if ss = ss' then rbt
                                                          else error \<open>encountered different comments\<close>)
                   rbt)
               l_comm
               RBT.empty
           |> RBT.map (\<lambda>_. map (map_prod id (integer_of_nat o String.length)) o RBT.entries))
      | Style_ML \<Rightarrow> (l_comm, RBT.empty)
    ; (_, _, l) =
      fold
        (\<lambda> fn (pos1, l_comm, acc).
          let pos2 = p_last_of_NodeInfo (pos_of_CExtDecl fn)
            ; f_take = \<lambda> Comment pos _ _ \<Rightarrow> pos_in_interval rbt (pos1, pos2) pos
            ; (l_take, l_drop) = partition f_take l_comm in
          ( pos2
          , l_drop
          , external_declaration ((l_take, rbt), Some pos1) fn # acc))
        l
        ((Position 0 \<open>\<close> 1 1, 1), l_comm, []) in
  concat $ rev l)"

end
