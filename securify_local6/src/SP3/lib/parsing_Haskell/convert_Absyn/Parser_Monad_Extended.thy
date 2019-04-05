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

theory Parser_Monad_Extended
imports "../../../../compiler_generic/Init"
        "Certification_Monads.Parser_Monad"
begin

section \<open>Garbage Collection of Notations (from \<^file>\<open>../../../../compiler_generic/Init.thy\<close>)\<close>

text \<open>This part is mimicking the end of
\<^file>\<open>../../../../compiler_generic/toy_example/embedding/Printer.thy\<close> (but an importation would import too
many definitions and theorems to check).\<close>

no_type_notation natural ("nat")
no_type_notation abr_string ("string")

section \<open>\<close>

declare [[cartouche_type = "char list"]]

context
begin
private definition app_rev (infixl "|>" 54) where "app_rev x f = f x"
private definition bind2 (infixl "|>>" 54) where "bind2 m f = map_sum id (map_prod f id) m"
private definition bind3 (infixl "\<ggreater>" 54) where "bind3 scan f xs = scan xs |>> f"
private definition bind\<^sub>k (infixl "\<ggreater>\<^sub>k" 54) where "bind\<^sub>k scan f = scan \<ggreater> (\<lambda>_. f)"
private definition or (infixr "||" 30) where "or f1 f2 ts = (try f1 ts catch (\<lambda>_. f2 ts))"
private definition in_safe_monad ("\<langle>\<langle>_\<rangle>\<rangle>") where \<open>in_safe_monad f s = (case f s of Inr s \<Rightarrow> s)\<close>
end

section \<open>\<close>

definition \<open>oneof\<^sub>b\<^sub>i\<^sub>n\<^sub>d =
 (\<lambda> [] \<Rightarrow> Parser_Monad.error \<open>did not find a matching element\<close>
  | x # xs \<Rightarrow> fold (\<lambda>x2 x1. x1 || x2) xs x)\<close>

function (sequential)
    scan_upto\<^sub>b\<^sub>i\<^sub>n\<^sub>d where
   \<open>scan_upto\<^sub>b\<^sub>i\<^sub>n\<^sub>d end (*TODO: eta-reduce the body*) ts =
 (   end \<ggreater> Pair []
  || (\<lambda> t # ts \<Rightarrow> (do { (res1, res2) \<leftarrow> scan_upto\<^sub>b\<^sub>i\<^sub>n\<^sub>d end;
                        return (t # res1, res2) }) ts
      | [] \<Rightarrow> Error_Monad.error \<open>did not find the end-marker\<close>)) ts\<close>
by pat_completeness auto termination sorry

context begin

private fun
    exactly_aux where
   \<open>exactly_aux s i (x # xs) (y # ys) =
     (if x = y then exactly_aux s i xs ys
     else err_expecting (\<open>"\<close> @ s @ \<open>"\<close>) i)\<close> |
   \<open>exactly_aux s i [] xs = Error_Monad.return (s, xs)\<close> |
   \<open>exactly_aux s i (x # xs) [] = err_expecting (\<open>"\<close> @ s @ \<open>"\<close>) i\<close>

definition "exactly' s x = exactly_aux s x s x"

definition \<open>many1 P =
 (\<lambda> (t # ts) \<Rightarrow>
    if P t then do { (rs, ts') \<leftarrow> many P ts
                   ; Error_Monad.return (t # rs, ts') }
    else Error_Monad.error \<open>did not find a first matching element\<close>
  | [] \<Rightarrow> Error_Monad.error \<open>did not find an element\<close>)\<close>

definition "manyof1 cs = many1 (\<lambda>c. c \<in> set cs)"

private function (sequential)
    many\<^sub>m\<^sub>a\<^sub>x_aux where
   \<open>many\<^sub>m\<^sub>a\<^sub>x_aux l f = 
 (do { v \<leftarrow> f;
       let l = v # l in
       many\<^sub>m\<^sub>a\<^sub>x_aux l f || return (rev l) })\<close>
by pat_completeness auto termination sorry

definition "many\<^sub>m\<^sub>a\<^sub>x = many\<^sub>m\<^sub>a\<^sub>x_aux []"

private function (sequential)
    many\<^sub>c\<^sub>a\<^sub>t\<^sub>c\<^sub>h_\<^sub>a\<^sub>l\<^sub>l_aux where
   \<open>many\<^sub>c\<^sub>a\<^sub>t\<^sub>c\<^sub>h_\<^sub>a\<^sub>l\<^sub>l_aux l f = 
 (do { v \<leftarrow> f;
      many\<^sub>c\<^sub>a\<^sub>t\<^sub>c\<^sub>h_\<^sub>a\<^sub>l\<^sub>l_aux (v # l) f }
  || return (rev l))\<close>
by pat_completeness auto termination sorry

definition "many\<^sub>c\<^sub>a\<^sub>t\<^sub>c\<^sub>h_\<^sub>a\<^sub>l\<^sub>l = many\<^sub>c\<^sub>a\<^sub>t\<^sub>c\<^sub>h_\<^sub>a\<^sub>l\<^sub>l_aux []"

end

section\<open>\<close>

type_synonym string' = "char list"

datatype 'a comment_type = Invariant string'
                         | Fnspec "(string' \<times> string') list"
                         | Relspec string'
                         | Modifies "string' option list"
                         | Dont_translate
                         | Auxupd string'
                         | Ghostupd string'
                         | Spec "string' \<times> string'"
                         | End_spec string'
                         | Calls "string' option list"
                         | Owned_by string'
                         | OTHER 'a

context
begin

private definition \<open>stars1 = manyof1 \<open>*\<close>\<close>
private definition \<open>end_comment = do { stars1; exactly' \<open>/\<close> }\<close>

definition \<open>parse_id\<^sub>m\<^sub>a\<^sub>y\<^sub>b\<^sub>e l_token =
  scan_upto\<^sub>b\<^sub>i\<^sub>n\<^sub>d (oneof\<^sub>b\<^sub>i\<^sub>n\<^sub>d (concat (  (  (end_comment \<ggreater>\<^sub>k Some \<open>end of comment\<close>)
                                     # map (\<lambda>s. exactly' s \<ggreater>\<^sub>k Some \<open>encountering next token\<close>) l_token)
                                  # [[manyof1 wspace \<ggreater>\<^sub>k None]])))\<close>
definition \<open>parse_id\<^sub>o\<^sub>n\<^sub>e l_token = parse_id\<^sub>m\<^sub>a\<^sub>y\<^sub>b\<^sub>e l_token \<bind> (\<lambda> ([], Some s) \<Rightarrow> error s | (s, _) \<Rightarrow> return s)\<close>

private function (sequential)
    parse_str_aux where
   \<open>parse_str_aux l =
 do { (s, f) \<leftarrow> scan_upto\<^sub>b\<^sub>i\<^sub>n\<^sub>d (  exactly' \<open>\"\<close> \<ggreater>\<^sub>k (\<lambda>s. parse_str_aux (\<open>"\<close> # s # l))
                             || exactly' \<open>"\<close> \<ggreater>\<^sub>k (\<lambda>s. return (concat (rev (s # l)))));
      f s }\<close>
by pat_completeness auto termination sorry

definition \<open>parse_str = do { exactly' \<open>"\<close>; parse_str_aux [] }\<close>

definition "parse_id_list l_token =
  many\<^sub>c\<^sub>a\<^sub>t\<^sub>c\<^sub>h_\<^sub>a\<^sub>l\<^sub>l (do { spaces; exactly' \<open>[*]\<close> \<ggreater>\<^sub>k None || parse_id\<^sub>o\<^sub>n\<^sub>e l_token \<ggreater> Some })"

definition \<open>parse_comment =
 do { exactly' \<open>/\<close>; stars1; 
      cmd \<leftarrow> many\<^sub>c\<^sub>a\<^sub>t\<^sub>c\<^sub>h_\<^sub>a\<^sub>l\<^sub>l
       (let colon = \<lambda>f. do { f; spaces; exactly' \<open>:\<close> }
          ; colon\<^sub>s = colon o exactly'
          ; str = \<lambda>f. do { f; spaces; parse_str } in 
        do { spaces;
                oneof [\<open>INVARIANT\<close>, \<open>INV\<close>] |> colon |> str \<ggreater> Invariant
             || oneof\<^sub>b\<^sub>i\<^sub>n\<^sub>d (let FNSPEC = \<open>FNSPEC\<close>
                            ; RELSPEC = \<open>RELSPEC\<close>
                            ; MODIFIES = \<open>MODIFIES\<close>
                            ; DONT_TRANSLATE = \<open>DONT_TRANSLATE\<close> in
                          [ do { exactly' FNSPEC; many\<^sub>m\<^sub>a\<^sub>x (do { spaces;
                                                               (s1, _) \<leftarrow> scan_upto\<^sub>b\<^sub>i\<^sub>n\<^sub>d (do { spaces; exactly' \<open>:\<close> });
                                                               spaces; 
                                                               s2 \<leftarrow> parse_str;
                                                               return (s1, s2) }) } \<ggreater> Fnspec
                          , exactly' RELSPEC |> str \<ggreater> Relspec
                          , do { colon\<^sub>s MODIFIES; parse_id_list [FNSPEC, RELSPEC, MODIFIES, DONT_TRANSLATE] } \<ggreater> Modifies
                          , exactly' DONT_TRANSLATE \<ggreater>\<^sub>k Dont_translate ])
             || colon\<^sub>s \<open>AUXUPD\<close> |> str \<ggreater> Auxupd
             || colon\<^sub>s \<open>GHOSTUPD\<close> |> str \<ggreater> Ghostupd
             || colon\<^sub>s \<open>SPEC\<close> |> str \<ggreater> \<langle>\<langle>scan_upto\<^sub>b\<^sub>i\<^sub>n\<^sub>d (exactly' \<open>.\<close>) \<bind> return o fst || (\<lambda>ts. return ts \<open>\<close>)\<rangle>\<rangle>
                                    \<ggreater> Spec
             || colon\<^sub>s \<open>END-SPEC\<close> |> str \<ggreater> End_spec
             || do { exactly' \<open>CALLS\<close>; parse_id_list [] } \<ggreater> Calls
             || do { exactly' \<open>OWNED_BY\<close>; spaces; parse_id\<^sub>o\<^sub>n\<^sub>e [] } \<ggreater> Owned_by });
      (remain, _) \<leftarrow> scan_upto\<^sub>b\<^sub>i\<^sub>n\<^sub>d (do { spaces; end_comment });
      eoi;
      return (if remain = [] then cmd else cmd @ [OTHER remain]) }
\<close>

end

end
