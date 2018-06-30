(*
 * Copyright 2016, NTU
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * Author: Zhe Hou.
 *)

theory separata
imports Main "../lib/sep_algebra/Separation_Algebra" "~~/src/HOL/Eisbach/Eisbach_Tools"
"../lib/sep_algebra/Sep_Tactics"
begin

text {* We define a class which is equivalent to heap_sep_algebra in order
to develop a sequent calculus for it. *}

class heap_sep_algebra_labelled_sequents = heap_sep_algebra
begin

text {* We define the syntax for the sequent calculus below. *}

text {* The following lemmas corresponds to inference rules in LS_PASL. 
Thus these lemmas prove the soundness of LS_PASL. 
We also show the invertibility of those rules. *}

lemma lspasl_id: 
"Gamma \<and> (A h) \<Longrightarrow> (A h) \<or> Delta"
by simp

lemma lspasl_botl: 
"Gamma \<and> (sep_false h) \<Longrightarrow> Delta"
by simp

lemma lspasl_topr: 
"gamma \<Longrightarrow> (sep_true h) \<or> Delta"
by simp

lemma lspasl_empl: 
"Gamma \<and> (h = 0) \<longrightarrow> Delta \<Longrightarrow> 
 Gamma \<and> (sep_empty h) \<longrightarrow> Delta"
by (simp add: local.sep_empty_def)

lemma lspasl_empl_inv:
"Gamma \<and> (sep_empty h) \<longrightarrow> Delta \<Longrightarrow>  
 Gamma \<and> (h = 0) \<longrightarrow> Delta"
by simp

text {* The following two lemmas are the same as applying 
simp add: sep_empty_def. *}

lemma lspasl_empl_der: "sep_empty h \<Longrightarrow> h = 0"
by (simp add: local.sep_empty_def)

lemma lspasl_empl_eq: "(sep_empty h) = (h = 0)"
by (simp add: local.sep_empty_def)

lemma lspasl_empr: 
"Gamma \<longrightarrow> (sep_empty 0) \<or> Delta"
by simp

lemma lspasl_notl: 
"Gamma \<longrightarrow> (A h) \<or> Delta \<Longrightarrow> 
 Gamma \<and> ((not A) h) \<longrightarrow> Delta"
by auto

lemma lspasl_notl_inv:
"Gamma \<and> ((not A) h) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<longrightarrow> (A h) \<or> Delta"
by auto

lemma lspasl_notr: 
"Gamma \<and> (A h) \<longrightarrow> Delta \<Longrightarrow> 
 Gamma \<longrightarrow> ((not A) h) \<or> Delta"
by simp

lemma lspasl_notr_inv:
"Gamma \<longrightarrow> ((not A) h) \<or> Delta \<Longrightarrow>
 Gamma \<and> (A h) \<longrightarrow> Delta"
by simp

lemma lspasl_andl: 
"Gamma \<and> (A h) \<and> (B h) \<longrightarrow> Delta \<Longrightarrow> 
 Gamma \<and> ((A and B) h) \<longrightarrow> Delta"
by simp

lemma lspasl_andl_inv:
"Gamma \<and> ((A and B) h) \<longrightarrow> Delta \<Longrightarrow> 
 Gamma \<and> (A h) \<and> (B h) \<longrightarrow> Delta"
by simp

lemma lspasl_andr: 
"\<lbrakk>Gamma \<longrightarrow> (A h) \<or> Delta; Gamma \<longrightarrow> (B h) \<or> Delta\<rbrakk> \<Longrightarrow>
 Gamma \<longrightarrow> ((A and B) h) \<or> Delta"
by auto

lemma lspasl_andr_inv:
"Gamma \<longrightarrow> ((A and B) h) \<or> Delta \<Longrightarrow>
 (Gamma \<longrightarrow> (A h) \<or> Delta) \<and> (Gamma \<longrightarrow> (B h) \<or> Delta)"
by auto

lemma lspasl_orl:
"\<lbrakk>Gamma \<and> (A h) \<longrightarrow> Delta; Gamma \<and> (B h) \<longrightarrow> Delta\<rbrakk> \<Longrightarrow>
 Gamma \<and> (A or B) h \<longrightarrow> Delta"
by auto

lemma lspasl_orl_inv:
"Gamma \<and> (A or B) h \<longrightarrow> Delta \<Longrightarrow>
 (Gamma \<and> (A h) \<longrightarrow> Delta) \<and> (Gamma \<and> (B h) \<longrightarrow> Delta)"
by simp

lemma lspasl_orr:
"Gamma \<longrightarrow> (A h) \<or> (B h) \<or> Delta \<Longrightarrow>
 Gamma \<longrightarrow> ((A or B) h) \<or> Delta"
by simp

lemma lspasl_orr_inv:
"Gamma \<longrightarrow> ((A or B) h) \<or> Delta \<Longrightarrow>
 Gamma \<longrightarrow> (A h) \<or> (B h) \<or> Delta"
by simp

lemma lspasl_impl:
"\<lbrakk>Gamma \<longrightarrow> (A h) \<or> Delta; Gamma \<and> (B h) \<longrightarrow> Delta\<rbrakk> \<Longrightarrow>
 Gamma \<and> ((A imp B) h) \<longrightarrow> Delta"
by auto

lemma lspasl_impl_inv:
"Gamma \<and> ((A imp B) h) \<longrightarrow> Delta \<Longrightarrow>
 (Gamma \<longrightarrow> (A h) \<or> Delta) \<and> (Gamma \<and> (B h) \<longrightarrow> Delta)"    
by auto

lemma lspasl_impr:
"Gamma \<and> (A h) \<longrightarrow> (B h) \<or> Delta \<Longrightarrow>
 Gamma \<longrightarrow> ((A imp B) h) \<or> Delta"
by simp

lemma lspasl_impr_inv:
"Gamma \<longrightarrow> ((A imp B) h) \<or> Delta \<Longrightarrow>
 Gamma \<and> (A h) \<longrightarrow> (B h) \<or> Delta"
by simp

text {* We don't provide lemmas for derivations for the classical connectives,
as Isabelle proof methods can easily deal with them. *}

lemma lspasl_starl:
"(\<exists>h1 h2. (Gamma \<and> (h1,h2\<triangleright>h0) \<and> (A h1) \<and> (B h2))) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> ((A ** B) h0) \<longrightarrow> Delta"
using local.sep_conj_def sep_split_def by auto

lemma lspasl_starl_inv:
"Gamma \<and> ((A ** B) h0) \<longrightarrow> Delta \<Longrightarrow>
 (\<exists>h1 h2. (Gamma \<and> (h1,h2\<triangleright>h0) \<and> (A h1) \<and> (B h2))) \<longrightarrow> Delta"
using local.sep_conjI sep_split_def by auto

lemma lspasl_starl_der:
"((A ** B) h0) \<Longrightarrow> (\<exists>h1 h2. (h1,h2\<triangleright>h0) \<and> (A h1) \<and> (B h2))"
by (metis lspasl_starl)

lemma lspasl_starl_eq:
"((A ** B) h0) = (\<exists>h1 h2. (h1,h2\<triangleright>h0) \<and> (A h1) \<and> (B h2))"
by (metis lspasl_starl lspasl_starl_inv)

lemma lspasl_starr:
"\<lbrakk>Gamma \<and> (h1,h2\<triangleright>h0) \<longrightarrow> (A h1) \<or> ((A ** B) h0) \<or> Delta; 
  Gamma \<and> (h1,h2\<triangleright>h0) \<longrightarrow> (B h2) \<or> ((A ** B) h0) \<or> Delta\<rbrakk> \<Longrightarrow>
 Gamma \<and> (h1,h2\<triangleright>h0) \<longrightarrow> ((A ** B) h0) \<or> Delta"
using local.sep_conjI sep_split_def by auto

lemma lspasl_starr_inv:
"Gamma \<and> (h1,h2\<triangleright>h0) \<longrightarrow> ((A ** B) h0) \<or> Delta \<Longrightarrow> 
 (Gamma \<and> (h1,h2\<triangleright>h0) \<longrightarrow> (A h1) \<or> ((A ** B) h0) \<or> Delta) \<and> 
 (Gamma \<and> (h1,h2\<triangleright>h0) \<longrightarrow> (B h2) \<or> ((A ** B) h0) \<or> Delta)"
by simp

text {* For efficiency we only apply *R on a pair of a ternary relational atom
and a formula ONCE. To achieve this, we create a special predicate to indicate that
a pair of a ternary relational atom and a formula has already been used in
a *R application. 
Note that the predicate is true even if the *R rule hasn't been applied. 
We will not infer the truth of this predicate in proof search, but only
check its syntactical appearance, which is only generated by the lemma lspasl\_starr\_der. 
We need to ensure that in the proof search of Separata, this predicate is 
not generated elsewhere. *}

definition starr_applied:: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool" where
"starr_applied h1 h2 h0 F \<equiv> (h1,h2\<triangleright>h0) \<and> \<not>(F h0)"

lemma lspasl_starr_der:
"(h1,h2\<triangleright>h0) \<Longrightarrow> \<not> ((A ** B) h0) \<Longrightarrow> 
  ((h1,h2\<triangleright>h0) \<and> \<not> ((A h1) \<or> ((A ** B) h0)) \<and> (starr_applied h1 h2 h0 (A ** B))) \<or> 
  ((h1,h2\<triangleright>h0) \<and> \<not> ((B h2) \<or> ((A ** B) h0)) \<and> (starr_applied h1 h2 h0 (A ** B)))"
by (simp add: lspasl_starl_eq starr_applied_def)


lemma lspasl_starr_eq: 
"((h1,h2\<triangleright>h0) \<and> \<not> ((A ** B) h0)) = 
  (((h1,h2\<triangleright>h0) \<and> \<not> ((A h1) \<or> ((A ** B) h0))) \<or> ((h1,h2\<triangleright>h0) \<and> \<not> ((B h2) \<or> ((A ** B) h0))))"
using lspasl_starr_der by blast

lemma lspasl_magicl:
"\<lbrakk>Gamma \<and> (h1,h2\<triangleright>h0) \<and> ((A \<longrightarrow>* B) h2) \<longrightarrow> (A h1) \<or> Delta;
  Gamma \<and> (h1,h2\<triangleright>h0) \<and> ((A \<longrightarrow>* B) h2) \<and> (B h0) \<longrightarrow> Delta\<rbrakk> \<Longrightarrow>
 Gamma \<and> (h1,h2\<triangleright>h0) \<and> ((A \<longrightarrow>* B) h2) \<longrightarrow> Delta"
using local.sep_add_commute local.sep_disj_commuteI local.sep_implD sep_split_def 
by fastforce

lemma lspasl_magicl_inv:
"Gamma \<and> (h1,h2\<triangleright>h0) \<and> ((A \<longrightarrow>* B) h2) \<longrightarrow> Delta \<Longrightarrow>
 (Gamma \<and> (h1,h2\<triangleright>h0) \<and> ((A \<longrightarrow>* B) h2) \<longrightarrow> (A h1) \<or> Delta) \<and> 
 (Gamma \<and> (h1,h2\<triangleright>h0) \<and> ((A \<longrightarrow>* B) h2) \<and> (B h0) \<longrightarrow> Delta)"
by simp

text {* For efficiency we only apply -*L on a pair of a ternary relational atom
and a formula ONCE. To achieve this, we create a special predicate to indicate that
a pair of a ternary relational atom and a formula has already been used in
a *R application. 
Note that the predicate is true even if the *R rule hasn't been applied. 
We will not infer the truth of this predicate in proof search, but only
check its syntactical appearance, which is only generated by the lemma lspasl\_magicl\_der.
We need to ensure that in the proof search of Separata, this predicate is 
not generated elsewhere.*}

definition magicl_applied:: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool" where
"magicl_applied h1 h2 h0 F \<equiv> (h1,h2\<triangleright>h0) \<and> (F h2)"

lemma lspasl_magicl_der:
"(h1,h2\<triangleright>h0) \<Longrightarrow> ((A \<longrightarrow>* B) h2) \<Longrightarrow>
  ((h1,h2\<triangleright>h0) \<and> \<not>(A h1) \<and> ((A \<longrightarrow>* B) h2) \<and> (magicl_applied h1 h2 h0 (A \<longrightarrow>* B))) \<or> 
  ((h1,h2\<triangleright>h0) \<and> (B h0) \<and> ((A \<longrightarrow>* B) h2) \<and> (magicl_applied h1 h2 h0 (A \<longrightarrow>* B)))"
by (metis lspasl_magicl magicl_applied_def)

lemma lspasl_magicl_eq:
"((h1,h2\<triangleright>h0) \<and> ((A \<longrightarrow>* B) h2)) =
  (((h1,h2\<triangleright>h0) \<and> \<not>(A h1) \<and> ((A \<longrightarrow>* B) h2)) \<or> ((h1,h2\<triangleright>h0) \<and> (B h0) \<and> ((A \<longrightarrow>* B) h2)))"
using lspasl_magicl_der by blast

lemma lspasl_magicr:
"(\<exists>h1 h0. Gamma \<and> (h1,h2\<triangleright>h0) \<and> (A h1) \<and> ((not B) h0)) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<longrightarrow> ((A \<longrightarrow>* B) h2) \<or> Delta"
using local.sep_add_commute local.sep_disj_commute local.sep_impl_def sep_split_def 
by auto

lemma lspasl_magicr_inv:
"Gamma \<longrightarrow> ((A \<longrightarrow>* B) h2) \<or> Delta \<Longrightarrow>
 (\<exists>h1 h0. Gamma \<and> (h1,h2\<triangleright>h0) \<and> (A h1) \<and> ((not B) h0)) \<longrightarrow> Delta"
by (metis lspasl_magicl)

lemma lspasl_magicr_der:
"\<not> ((A \<longrightarrow>* B) h2) \<Longrightarrow> 
 (\<exists>h1 h0. (h1,h2\<triangleright>h0) \<and> (A h1) \<and> ((not B) h0))"
by (metis lspasl_magicr)

lemma lspasl_magicr_eq:
"(\<not> ((A \<longrightarrow>* B) h2)) = 
 ((\<exists>h1 h0. (h1,h2\<triangleright>h0) \<and> (A h1) \<and> ((not B) h0)))"
by (metis lspasl_magicl lspasl_magicr)

lemma lspasl_eq: 
"Gamma \<and> (0,h2\<triangleright>h2) \<and> h1 = h2 \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (0,h1\<triangleright>h2) \<longrightarrow> Delta"
by (simp add: sep_split_def)

lemma lspasl_eq_inv:
"Gamma \<and> (0,h1\<triangleright>h2) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (0,h2\<triangleright>h2) \<and> h1 = h2 \<longrightarrow> Delta"
by simp

lemma lspasl_eq_der: "(0,h1\<triangleright>h2) \<Longrightarrow> ((0,h1\<triangleright>h1) \<and> h1 = h2)"
using lspasl_eq by auto

lemma lspasl_eq_eq: "(0,h1\<triangleright>h2) = ((0,h1\<triangleright>h1) \<and> (h1 = h2))"
by (auto simp add: sep_split_def)

lemma lspasl_u:
"Gamma \<and> (h,0\<triangleright>h) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<longrightarrow> Delta"
by (simp add: sep_split_def)

lemma lspasl_u_inv:
"Gamma \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (h,0\<triangleright>h) \<longrightarrow> Delta"
by simp

lemma lspasl_u_der: "(h,0\<triangleright>h)"
using lspasl_u by auto

lemma lspasl_e:
"Gamma \<and> (h1,h2\<triangleright>h0) \<and> (h2,h1\<triangleright>h0) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (h1,h2\<triangleright>h0) \<longrightarrow> Delta"
by (simp add: local.sep_add_commute local.sep_disj_commute sep_split_def)

lemma lspasl_e_inv:
"Gamma \<and> (h1,h2\<triangleright>h0) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (h1,h2\<triangleright>h0) \<and> (h2,h1\<triangleright>h0) \<longrightarrow> Delta"
by simp

lemma lspasl_e_der: "(h1,h2\<triangleright>h0) \<Longrightarrow> (h1,h2\<triangleright>h0) \<and> (h2,h1\<triangleright>h0)"
using lspasl_e by blast           

lemma lspasl_e_eq: "(h1,h2\<triangleright>h0) = ((h1,h2\<triangleright>h0) \<and> (h2,h1\<triangleright>h0))"
using lspasl_e by blast

lemma lspasl_a_der: 
assumes a1: "(h1,h2\<triangleright>h0)"
    and a2: "(h3,h4\<triangleright>h1)"
shows "(\<exists>h5. (h3,h5\<triangleright>h0) \<and> (h2,h4\<triangleright>h5) \<and> (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h1))"
proof -
  have f1: "h1 ## h2"
    using a1 sep_split_def by auto    
  have f2: "h3 ## h4"
    using a2 sep_split_def by auto    
  have f3: "h3 + h4 = h1"
    using a2 local.sep_split_def by auto    
  then have "h3 ## h2"
    using f2 f1 by (metis local.sep_disj_addD1 local.sep_disj_commute)
  then have f4: "h2 ## h3"
    by (metis local.sep_disj_commute)
  then have f5: "h2 + h4 ## h3"
    using f3 f2 f1 by (metis (no_types) local.sep_add_commute local.sep_add_disjI1)
  have "h4 ## h2"
    using f3 f2 f1 by (metis local.sep_add_commute local.sep_disj_addD1 local.sep_disj_commute)
  then show ?thesis
    using f5 f4 by (metis (no_types) assms local.sep_add_assoc local.sep_add_commute local.sep_disj_commute sep_split_def)
qed

lemma lspasl_a:
"(\<exists>h5. Gamma \<and> (h3,h5\<triangleright>h0) \<and> (h2,h4\<triangleright>h5) \<and> (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h1)) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h1) \<longrightarrow> Delta"
using lspasl_a_der by blast

lemma lspasl_a_inv:
"Gamma \<and> (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h1) \<longrightarrow> Delta \<Longrightarrow>
 (\<exists>h5. Gamma \<and> (h3,h5\<triangleright>h0) \<and> (h2,h4\<triangleright>h5) \<and> (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h1)) \<longrightarrow> Delta"
by auto

lemma lspasl_a_eq: 
"((h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h1)) = 
 (\<exists>h5. (h3,h5\<triangleright>h0) \<and> (h2,h4\<triangleright>h5) \<and> (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h1))"
using lspasl_a_der by blast

lemma lspasl_p:
"Gamma \<and> (h1,h2\<triangleright>h0) \<and> h0 = h3 \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (h1,h2\<triangleright>h0) \<and> (h1,h2\<triangleright>h3) \<longrightarrow> Delta"
using sep_split_def by auto

lemma lspasl_p_inv:
"Gamma \<and> (h1,h2\<triangleright>h0) \<and> (h1,h2\<triangleright>h3) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (h1,h2\<triangleright>h0) \<and> h0 = h3 \<longrightarrow> Delta"
by auto

lemma lspasl_p_der:
"(h1,h2\<triangleright>h0) \<Longrightarrow> (h1,h2\<triangleright>h3) \<Longrightarrow> (h1,h2\<triangleright>h0) \<and> h0 = h3"
using sep_split_def by auto

lemma lspasl_p_eq: 
"((h1,h2\<triangleright>h0) \<and> (h1,h2\<triangleright>h3)) = ((h1,h2\<triangleright>h0) \<and> h0 = h3)"
using lspasl_p_der by auto

lemma lspasl_c:
"Gamma \<and> (h1,h2\<triangleright>h0) \<and> h2 = h3 \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (h1,h2\<triangleright>h0) \<and> (h1,h3\<triangleright>h0) \<longrightarrow> Delta"
by (metis local.sep_add_cancelD local.sep_add_commute 
local.sep_disj_commuteI sep_split_def)

lemma lspasl_c_inv:
"Gamma \<and> (h1,h2\<triangleright>h0) \<and> (h1,h3\<triangleright>h0) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (h1,h2\<triangleright>h0) \<and> h2 = h3 \<longrightarrow> Delta"
by auto

lemma lspasl_c_der:
"(h1,h2\<triangleright>h0) \<Longrightarrow> (h1,h3\<triangleright>h0) \<Longrightarrow> (h1,h2\<triangleright>h0) \<and> h2 = h3"
using lspasl_c by blast

lemma lspasl_c_eq:
"((h1,h2\<triangleright>h0) \<and> (h1,h3\<triangleright>h0)) = ((h1,h2\<triangleright>h0) \<and> h2 = h3)"
using lspasl_c_der by auto

lemma lspasl_iu:
"Gamma \<and> (0,h2\<triangleright>0) \<and> h1 = 0 \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (h1,h2\<triangleright>0) \<longrightarrow> Delta"
using local.sep_add_ind_unit sep_split_def by fastforce

lemma lspasl_iu_inv:
"Gamma \<and> (h1,h2\<triangleright>0) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (0,h2\<triangleright>0) \<and> h1 = 0 \<longrightarrow> Delta"
by simp

lemma lspasl_iu_der:
"(h1,h2\<triangleright>0) \<Longrightarrow> ((0,0\<triangleright>0) \<and> h1 = 0 \<and> h2 = 0)"
using lspasl_eq_der lspasl_iu by blast

lemma lspasl_iu_eq:
"(h1,h2\<triangleright>0) = ((0,0\<triangleright>0) \<and> h1 = 0 \<and> h2 = 0)"
using lspasl_iu_der by auto

lemma lspasl_d:
"Gamma \<and> (0,0\<triangleright>h2) \<and> h1 = 0 \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (h1,h1\<triangleright>h2) \<longrightarrow> Delta"
using local.sep_add_disj sep_split_def by fastforce

lemma lspasl_d_inv:
"Gamma \<and> (h1,h1\<triangleright>h2) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (0,0\<triangleright>h2) \<and> h1 = 0 \<longrightarrow> Delta"
by simp

lemma lspasl_d_der:
"(h1,h1\<triangleright>h2) \<Longrightarrow> (0,0\<triangleright>0) \<and> h1 = 0 \<and> h2 = 0"
using lspasl_d lspasl_eq_der by blast

lemma lspasl_d_eq:
"(h1,h1\<triangleright>h2) = ((0,0\<triangleright>0) \<and> h1 = 0 \<and> h2 = 0)"
using lspasl_d_der by blast

lemma lspasl_cs_der: 
assumes a1: "(h1,h2\<triangleright>h0)" 
    and a2: "(h3,h4\<triangleright>h0)" 
shows "(\<exists>h5 h6 h7 h8. (h5,h6\<triangleright>h1) \<and> (h7,h8\<triangleright>h2) \<and>(h5,h7\<triangleright>h3) \<and> (h6,h8\<triangleright>h4)
        \<and> (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h0))"
proof -
  from a1 a2 have "h1 + h2 = h0 \<and> h3 + h4 = h0 \<and> h1 ## h2 \<and> h3 ## h4"
  by (simp add: sep_split_def)
  then have "\<exists>h5 h6 h7 h8. h5 + h6 = h1 \<and> h7 + h8 = h2 \<and>
    h5 + h7 = h3 \<and> h6 + h8 = h4 \<and> h5 ## h6 \<and> h7 ## h8 \<and>
    h5 ## h7 \<and> h6 ## h8"
  using local.sep_add_cross_split by auto
  then have "\<exists>h5 h6 h7 h8. (h5,h6\<triangleright>h1) \<and> h7 + h8 = h2 \<and>
    h5 + h7 = h3 \<and> h6 + h8 = h4 \<and> h7 ## h8 \<and>
    h5 ## h7 \<and> h6 ## h8"
  using sep_split_def by auto
  then have "\<exists>h5 h6 h7 h8. (h5,h6\<triangleright>h1) \<and> (h7,h8\<triangleright>h2) \<and>
    h5 + h7 = h3 \<and> h6 + h8 = h4 \<and> h5 ## h7 \<and> h6 ## h8"
  using sep_split_def by auto
  then have "\<exists>h5 h6 h7 h8. (h5,h6\<triangleright>h1) \<and> (h7,h8\<triangleright>h2) \<and>
    (h5,h7\<triangleright>h3) \<and> h6 + h8 = h4 \<and> h6 ## h8"
  using sep_split_def by auto
  then show ?thesis using sep_split_def a1 a2 by fastforce 
qed

lemma lspasl_cs:
"(\<exists>h5 h6 h7 h8. Gamma \<and> (h5,h6\<triangleright>h1) \<and> (h7,h8\<triangleright>h2) \<and>(h5,h7\<triangleright>h3) \<and> (h6,h8\<triangleright>h4) \<and> (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h0)) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h0) \<longrightarrow> Delta"
using lspasl_cs_der by auto

lemma lspasl_cs_inv:
"Gamma \<and> (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h0) \<longrightarrow> Delta \<Longrightarrow>
 (\<exists>h5 h6 h7 h8. Gamma \<and> (h5,h6\<triangleright>h1) \<and> (h7,h8\<triangleright>h2) \<and>(h5,h7\<triangleright>h3) \<and> (h6,h8\<triangleright>h4) \<and> (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h0)) \<longrightarrow> Delta"
by auto

lemma lspasl_cs_eq: 
"((h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h0)) =
 (\<exists>h5 h6 h7 h8. (h5,h6\<triangleright>h1) \<and> (h7,h8\<triangleright>h2) \<and>(h5,h7\<triangleright>h3) \<and> (h6,h8\<triangleright>h4) \<and> 
  (h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h0))"
using lspasl_cs_der by auto 

end

text {* The above proves the soundness and invertibility of LS_PASL. *}

method try_lspasl_empl = (
match premises in P[thin]:"sep_empty ?h" \<Rightarrow> 
  \<open>insert lspasl_empl_der[OF P]\<close>,
simp?
)

method try_lspasl_starl = (
match premises in P[thin]:"(?A ** ?B) ?h" \<Rightarrow> 
  \<open>insert lspasl_starl_der[OF P], auto\<close>,
simp?
)

method try_lspasl_magicr = (
match premises in P[thin]:"\<not>(?A \<longrightarrow>* ?B) ?h" \<Rightarrow> 
  \<open>insert lspasl_magicr_der[OF P], auto\<close>,
simp?
)

text {* Only apply the rule Eq on (0,h1,h2) where h1 and h2
are not syntactically the same. *}

method try_lspasl_eq = (
match premises in P[thin]:"(0,?h1\<triangleright>?h2)" \<Rightarrow> 
  \<open>match P in 
    "(0,h\<triangleright>h)" for h \<Rightarrow> \<open>fail\<close>     
    \<bar>_ \<Rightarrow> \<open>insert lspasl_eq_der[OF P], auto\<close>\<close>,
simp?
)

text {* We restrict that the rule IU can't be applied 
on (0,0,0). *}

method try_lspasl_iu = (
match premises in P[thin]:"(?h1,?h2\<triangleright>0)" \<Rightarrow> 
  \<open>match P in
    "(0,0\<triangleright>0)" \<Rightarrow> \<open>fail\<close>
    \<bar>_ \<Rightarrow> \<open>insert lspasl_iu_der[OF P], auto\<close>\<close>,
simp?
)

text {* We restrict that the rule D can't be applied 
on (0,0,0). *}

method try_lspasl_d = (
match premises in P[thin]:"(h1,h1\<triangleright>h2)" for h1 h2 \<Rightarrow> 
  \<open>match P in 
    "(0,0\<triangleright>0)" \<Rightarrow> \<open>fail\<close>
    \<bar>_ \<Rightarrow> \<open>insert lspasl_d_der[OF P], auto\<close>\<close>,
simp?
)

text {* We restrict that the rule P can't be applied to
two syntactically identical ternary relational atoms. *}

method try_lspasl_p = (
match premises in P[thin]:"(h1,h2\<triangleright>h0)" for h0 h1 h2 \<Rightarrow> 
  \<open>match premises in "(h1,h2\<triangleright>h0)" \<Rightarrow> \<open>fail\<close>
  \<bar>P'[thin]:"(h1,h2\<triangleright>?h3)" \<Rightarrow> \<open>insert lspasl_p_der[OF P P'], auto\<close>\<close>,
simp?
)

text {* We restrict that the rule C can't be applied to
two syntactically identical ternary relational atoms. *}

method try_lspasl_c = (
match premises in P[thin]:"(h1,h2\<triangleright>h0)" for h0 h1 h2 \<Rightarrow> 
  \<open>match premises in "(h1,h2\<triangleright>h0)" \<Rightarrow> \<open>fail\<close>
  \<bar>P'[thin]:"(h1,?h3\<triangleright>h0)" \<Rightarrow> \<open>insert lspasl_c_der[OF P P'], auto\<close>\<close>,
simp?
)

text {* We restrict that *R only applies to a pair of 
a ternary relational and a formula once. 
Here, we need to first try simp to simplify situations such as
(h1,h2,h0) and \<not>((A ** B) h3) and (h3 = h0). 
In the end, we try simp_all to simplify all branches. 
A similar strategy is used in -*L. *}

method try_lspasl_starr = (
simp?,
match premises in P:"(h1,h2\<triangleright>h)" and P':"\<not>(A ** B) (h::'a::heap_sep_algebra_labelled_sequents)" for h1 h2 h A B \<Rightarrow> 
  \<open>match premises in "starr_applied h1 h2 h (A ** B)" \<Rightarrow> \<open>fail\<close> 
   \<bar>_ \<Rightarrow> \<open>insert lspasl_starr_der[OF P P'], auto\<close>\<close>,
simp_all?
)

text {* We restrict that -*L only applies to a pair of 
a ternary relational and a formula once. *}

method try_lspasl_magicl = (
simp?,
match premises in P: "(h1,h\<triangleright>h2)" and P':"(A \<longrightarrow>* B) (h::'a::heap_sep_algebra_labelled_sequents)" for h1 h2 h A B \<Rightarrow> 
  \<open>match premises in "magicl_applied h1 h h2 (A \<longrightarrow>* B)" \<Rightarrow> \<open>fail\<close> 
   \<bar>_ \<Rightarrow> \<open>insert lspasl_magicl_der[OF P P'], auto\<close>\<close>,
simp_all?
)

text {* We restrict that the U rule is only applicable to a world h
when (h,0,h) is not in the premises. 
We pick a ternary relational atom (h1,h2,h0),
and check if (h1,0,h1) occurs in the premises, if not, 
apply U on h1. Otherwise, check (h2,0,h2), etc... *}

method try_lspasl_u = (
match premises in 
  P:"(h1,h2\<triangleright>(h0::'a::heap_sep_algebra_labelled_sequents))" for h1 h2 h0 \<Rightarrow>
  \<open>match premises in 
    "(h1,0\<triangleright>h1)" \<Rightarrow> \<open>match premises in 
      "(h2,0\<triangleright>h2)" \<Rightarrow> \<open>match premises in 
        I1:"(h0,0\<triangleright>h0)" \<Rightarrow> \<open>fail\<close>
        \<bar>_ \<Rightarrow> \<open>insert lspasl_u_der[of h0]\<close>\<close>
      \<bar>_ \<Rightarrow> \<open>insert lspasl_u_der[of h2]\<close>\<close>
    \<bar>_ \<Rightarrow> \<open>insert lspasl_u_der[of h1]\<close>
  \<close>
  \<bar>P':"_ (h::'a::heap_sep_algebra_labelled_sequents)" for h \<Rightarrow>
  \<open>match premises in "(h,0\<triangleright>h)" \<Rightarrow> \<open>fail\<close>
   \<bar>_ \<Rightarrow> \<open>insert lspasl_u_der[of h]\<close>\<close>,
simp?
)

text {* We restrict that the E rule is only applicable to
(h1,h2,h0) when (h2,h1,h0) is not in the premises. *}

method try_lspasl_e = (
match premises in P:"(h1,h2\<triangleright>h0)" for h1 h2 h0 \<Rightarrow> 
  \<open>match premises in "(h2,h1\<triangleright>h0)" \<Rightarrow> \<open>fail\<close>
   \<bar>_ \<Rightarrow> \<open>insert lspasl_e_der[OF P], auto\<close>\<close>,
simp?
)

text {* We restrict that the A rule is only applicable to 
(h1,h2,h0) and (h3,h4,h1) when (h3,h,h0) and (h2,h4,h) 
or any commutative variants of the two 
do not occur in the premises, for some h. 
Additionally, we do not allow A to be applied to two identical 
ternary relational atoms. 
We further restrict that the leaves must not be 0, 
because otherwise this application does not gain anything. *}

method try_lspasl_a = (
match premises in "(h1,h2\<triangleright>h0)" for h0 h1 h2 \<Rightarrow> 
  \<open>match premises in 
    "(0,h2\<triangleright>h0)" \<Rightarrow> \<open>fail\<close>
   \<bar>"(h1,0\<triangleright>h0)" \<Rightarrow> \<open>fail\<close>
   \<bar>"(h1,h2\<triangleright>0)" \<Rightarrow> \<open>fail\<close>
   \<bar>P[thin]:"(h1,h2\<triangleright>h0)" \<Rightarrow> 
    \<open>match premises in
      P':"(h3,h4\<triangleright>h1)" for h3 h4 \<Rightarrow> \<open>match premises in
        "(0,h4\<triangleright>h1)" \<Rightarrow> \<open>fail\<close>
       \<bar>"(h3,0\<triangleright>h1)" \<Rightarrow> \<open>fail\<close>
       \<bar>"(_,h3\<triangleright>h0)" \<Rightarrow> \<open>fail\<close>
       \<bar>"(h3,_\<triangleright>h0)" \<Rightarrow> \<open>fail\<close>
       \<bar>"(h2,h4\<triangleright>_)" \<Rightarrow> \<open>fail\<close>
       \<bar>"(h4,h2\<triangleright>_)" \<Rightarrow> \<open>fail\<close>       
       \<bar>_ \<Rightarrow> \<open>insert P P', drule lspasl_a_der, auto\<close>\<close>\<close>\<close>,
simp?
)

text {* I don't have a good heuristics for CS right now. 
I simply forbid CS to be applied on the same pair twice. 
***** May need to be optimised. ****** *}

method try_lspasl_cs = (
match premises in P[thin]:"(h1,h2\<triangleright>h0)" for h0 h1 h2 \<Rightarrow> 
  \<open>match premises in "(h1,h2\<triangleright>h0)" \<Rightarrow> \<open>fail\<close> 
   \<bar>"(h2,h1\<triangleright>h0)" \<Rightarrow> \<open>fail\<close>
   \<bar>P':"(h3,h4\<triangleright>h0)" for h3 h4 \<Rightarrow> \<open>match premises in 
      "(h5,h6\<triangleright>h1)" and "(h7,h8\<triangleright>h2)" and "(h5,h7\<triangleright>h3)" and "(h6,h8\<triangleright>h4)" for h5 h6 h7 h8 \<Rightarrow> \<open>fail\<close>
     \<bar>"(i5,i6\<triangleright>h2)" and "(i7,i8\<triangleright>h1)" and "(i5,i7\<triangleright>h3)" and "(i6,i8\<triangleright>h4)" for i5 i6 i7 i8 \<Rightarrow> \<open>fail\<close>
     \<bar>"(j5,j6\<triangleright>h1)" and "(j7,j8\<triangleright>h2)" and "(j5,j7\<triangleright>h4)" and "(j6,j8\<triangleright>h3)" for j5 j6 j7 j8 \<Rightarrow> \<open>fail\<close>
     \<bar>"(k5,k6\<triangleright>h2)" and "(k7,k8\<triangleright>h1)" and "(k5,k7\<triangleright>h4)" and "(k6,k8\<triangleright>h3)" for k5 k6 k7 k8 \<Rightarrow> \<open>fail\<close>
     \<bar>_ \<Rightarrow> \<open>insert lspasl_cs_der[OF P P'], auto\<close>\<close>\<close>,
simp
)

method try_lspasl_starr_guided = (
simp?,
match premises in P:"(h1,h2\<triangleright>h)" and P':"\<not>(A ** B) (h::'a::heap_sep_algebra_labelled_sequents)" for h1 h2 h A B \<Rightarrow> 
  \<open>match premises in "starr_applied h1 h2 h (A ** B)" \<Rightarrow> \<open>fail\<close> 
   \<bar>"A h1" \<Rightarrow> \<open>insert lspasl_starr_der[OF P P'], auto\<close>
   \<bar>"B h2" \<Rightarrow> \<open>insert lspasl_starr_der[OF P P'], auto\<close>\<close>,
simp_all?
)

method try_lspasl_magicl_guided = (
simp?,
match premises in P: "(h1,h\<triangleright>h2)" and P':"(A \<longrightarrow>* B) (h::'a::heap_sep_algebra_labelled_sequents)" for h1 h2 h A B \<Rightarrow> 
  \<open>match premises in "magicl_applied h1 h h2 (A \<longrightarrow>* B)" \<Rightarrow> \<open>fail\<close> 
   \<bar>"A h1" \<Rightarrow> \<open>insert lspasl_magicl_der[OF P P'], auto\<close>
   \<bar>"\<not>(B h2)" \<Rightarrow> \<open>insert lspasl_magicl_der[OF P P'], auto\<close>\<close>,
simp_all?
)

text {* In case the conclusion is not False, we normalise the goal as below. *}

method norm_goal = (
match conclusion in "False" \<Rightarrow> \<open>fail\<close>
\<bar>_ \<Rightarrow> \<open>rule ccontr\<close>,
simp?
)

text {* The tactic for separata. We first try to simplify the problem
with auto simp add: sep_conj_ac, which ought to solve many problems.
Then we apply the "true" invertible rules and structural rules 
which unify worlds as much as possible, followed by auto to simplify the goals. 
Then we apply *R and -*L and other structural rules.
The rule CS is only applied when nothing else is applicable. We try not
to use it. *}

text {*
*****
Note, (try_lspasl_u
     |try_lspasl_e)
     |try_lspasl_a)+
may cause infinite loop.
*****
*}

method separata =
((auto simp add: sep_conj_ac)
 |(norm_goal?,
 ((try_lspasl_empl
    |try_lspasl_starl
    |try_lspasl_magicr
    |try_lspasl_iu
    |try_lspasl_d
    |try_lspasl_eq     
    |try_lspasl_p
    |try_lspasl_c
    |try_lspasl_starr_guided
    |try_lspasl_magicl_guided)+,
   auto?)
   |(try_lspasl_u
     |try_lspasl_e
     |try_lspasl_a)+
   |(try_lspasl_starr
     |try_lspasl_magicl)
 )+
 |try_lspasl_cs
)+

text {* Let's prove something that abstract separation logic provers struggle to prove. 
This can be proved easily in Isabelle, proof found by Sledgehammer. *}
lemma fm_hard: "((sep_empty imp (p0 \<longrightarrow>* (((p0 ** (p0 \<longrightarrow>* p1)) ** (not p1)) \<longrightarrow>* 
 (p0 ** (p0 ** ((p0 \<longrightarrow>* p1) ** (not p1))))))) imp ((((sep_empty ** p0) ** 
 (p0 ** ((p0 \<longrightarrow>* p1) ** (not p1)))) imp (((p0 ** p0) ** (p0 \<longrightarrow>* p1)) ** 
 (not p1))) ** sep_empty)) h"
by separata

text {* The following formula can only be proved in partial-deterministic 
separation algebras. 
Sledgehammer took a rather long time to find a proof. *}
lemma fm_partial: "(((not (sep_true \<longrightarrow>* (not sep_empty))) ** 
 (not (sep_true \<longrightarrow>* (not sep_empty)))) imp 
 (not (sep_true \<longrightarrow>* (not sep_empty)))) 
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* The following is the axiom of indivisible unit. 
Sledgehammer finds a proof easily. *}
lemma ax_iu: "((sep_empty and (A ** B)) imp A) 
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer fails to find a proof in 300s for this one. *}
lemma "(not (((A ** (C \<longrightarrow>* (not ((not (A \<longrightarrow>* B)) ** C)))) and (not B)) ** C)) 
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata 

text {* Sledgehammer finds a proof easily. *}
lemma "((sep_empty \<longrightarrow>* (not ((not A) ** sep_empty))) imp A) 
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof in 46 seconds. *}
lemma "(A imp (not ((not (A ** B)) and (not (A ** (not B)))))) 
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer easily finds a proof. *}
lemma "((sep_empty and A) imp (A ** A)) 
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer fails to find a proof in 300s. *}
lemma "(not (((A ** (C \<longrightarrow>* (not ((not (A \<longrightarrow>* B)) ** C)))) and (not B)) ** C)) 
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof easily. *}
lemma "((sep_empty \<longrightarrow>* (not ((not A) ** sep_empty))) imp A) 
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof easily. *}
lemma "(sep_empty imp ((A ** B) \<longrightarrow>* (B ** A))) 
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer takes a while to find a proof, although the proof is by smt and is fast. *}
lemma "(sep_empty imp ((A ** (B and C)) \<longrightarrow>* ((A ** B) and (A ** C)))) 
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer takes a long time to find a smt proof, but the smt proves it quickly. *}
lemma "(sep_empty imp ((A \<longrightarrow>* (B imp C)) \<longrightarrow>* ((A \<longrightarrow>* B) imp (A \<longrightarrow>* C))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof quickly. *}
lemma "(sep_empty imp (((A imp B) \<longrightarrow>* ((A \<longrightarrow>* A) imp A)) imp (A \<longrightarrow>* A)))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds proofs in a while. *}
lemma "((A \<longrightarrow>* B) and (sep_true ** (sep_empty and A)) imp B)
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds proofs easily. *}
lemma "((sep_empty \<longrightarrow>* (not ((not A) ** sep_true))) imp A)
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer takes a while to find a proof. *}
lemma "(not ((A \<longrightarrow>* (not (A ** B))) and (((not A) \<longrightarrow>* (not B)) and B)))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer takes a long time to find a smt proof, although smt proves it quickly. *}
lemma "(sep_empty imp ((A \<longrightarrow>* (B \<longrightarrow>* C)) \<longrightarrow>* ((A ** B) \<longrightarrow>* C)))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds proofs easily. *}
lemma "(sep_empty imp ((A  **  (B ** C)) \<longrightarrow>* ((A ** B) ** C)))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds proofs in a few seconds. *}
lemma "(sep_empty imp ((A ** ((B \<longrightarrow>* D) ** C)) \<longrightarrow>* ((A ** (B \<longrightarrow>* D)) ** C)))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer fails to find a proof in 300s. *}
lemma "(not (((A \<longrightarrow>* (not ((not (D \<longrightarrow>* (not (A ** (C ** B))))) ** A))) and C) ** (D and (A ** B))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer fails to find a proof in 300s. *}
lemma "(not (((A \<longrightarrow>* (not ((not (D \<longrightarrow>* (not ((C ** E) ** (B ** A))))) ** A))) and C) ** (D and (A ** (B ** E)))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof easily. *}
lemma "((A ** (B ** (C ** (D ** E)))) imp (E ** (B ** (A ** (C ** D)))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof in a few seconds. *}
lemma "(sep_empty imp ((A ** ((B \<longrightarrow>* E) ** (C ** D))) \<longrightarrow>* ((A ** D) ** (C ** (B \<longrightarrow>* E)))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer takes a while to find a proof. *}
lemma "(not (sep_empty and A and (B ** (not (C \<longrightarrow>* (sep_empty imp A))))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof easily. *}
lemma "((((sep_true imp p0) imp ((p0 ** p0) \<longrightarrow>* ((sep_true imp p0) ** (p0 ** p0)))) imp 
(p1 \<longrightarrow>* (((sep_true imp p0) imp ((p0 ** p0) \<longrightarrow>* (((sep_true imp p0) ** p0) ** p0))) ** p1))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* The following are some randomly generated BBI formulae. *}

text {* Sledgehammer finds a proof easily. *}
lemma "((((p1 \<longrightarrow>*   p3) \<longrightarrow>*   (p5 \<longrightarrow>*   p2)) imp   ((((p7 **   p4) and   (p3 \<longrightarrow>*   p2)) imp   
((p7 **   p4) and   (p3 \<longrightarrow>*   p2))) \<longrightarrow>*   (((p1 \<longrightarrow>*   p3) \<longrightarrow>*   (p5 \<longrightarrow>*   p2)) **   
(((p4 **   p7) and   (p3 \<longrightarrow>*   p2)) imp   ((p4 **   p7) and   (p3 \<longrightarrow>*   p2)))))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof easily. *}
lemma "(((((p1 \<longrightarrow>*   (p0 imp   sep_false )) imp   sep_false ) imp   (((p1 imp   sep_false ) imp   
((p0 **   ((p1 imp   sep_false ) \<longrightarrow>*   (p4 \<longrightarrow>*   p1))) \<longrightarrow>*   ((p1 imp   sep_false ) **   
(p0 **   ((p1 imp   sep_false ) \<longrightarrow>*   (p4 \<longrightarrow>*   p1)))))) imp   sep_false )) imp   
(((p1 imp   sep_false ) imp   ((p0 **   ((p1 imp   sep_false ) \<longrightarrow>*   (p4 \<longrightarrow>*   p1))) \<longrightarrow>*   
((p0 **   (p1 imp   sep_false )) **   ((p1 imp   sep_false ) \<longrightarrow>*   (p4 \<longrightarrow>*   p1))))) imp   
(p1 \<longrightarrow>*   (p0 imp   sep_false )))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof in a few seconds. *}
lemma "(((p4 imp   (p2 \<longrightarrow>*   ((p3 **   (p0 **   (((p0 imp   sep_false ) \<longrightarrow>*   p3) imp   
p0))) \<longrightarrow>*   (sep_empty  **   ((p4 **   (p2 **   ((((p0 imp   sep_false ) \<longrightarrow>*   p3) imp   
p0) **   p0))) **   p3))))) imp   (((p1 **   p2) \<longrightarrow>*   (p0 imp   sep_false )) imp   (p1 \<longrightarrow>*   
(p4 **   p3)))) imp   (((p4 imp   (((p2 **   p0) **   (p3 **   (((p0 imp   sep_false ) \<longrightarrow>*   
p3) imp   p0))) \<longrightarrow>*   ((p2 **   (sep_empty  **   (p4 **   (p0 **   (((p0 imp   sep_false ) \<longrightarrow>*   
p3) imp   p0))))) **   p3))) imp   ((p1 **   p2) \<longrightarrow>*   (p0 imp   sep_false ))) imp   
((p4 imp   (p2 \<longrightarrow>*   ((p3 **   ((((p0 imp   sep_false ) \<longrightarrow>*   p3) imp   p0) **   p0)) \<longrightarrow>*   
(p4 **   (sep_empty  **   ((p2 **   ((((p0 imp   sep_false ) \<longrightarrow>*   p3) imp   p0) **   p0)) **   
p3)))))) imp   (p1 \<longrightarrow>*   (p3 **   p4)))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof easily. *}
lemma "(((p0 imp   sep_false ) imp   ((p1 **   p0) \<longrightarrow>*   (p1 **   ((p0 imp   sep_false ) **   
p0)))) imp   ((p0 imp   sep_false ) imp   ((p1 **   p0) \<longrightarrow>*   ((p1 **   p0) **   (p0 imp   
sep_false )))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof in a while. *}
lemma "(sep_empty  imp   ((((p4 **   p1) \<longrightarrow>*   ((p8 **   sep_empty ) \<longrightarrow>*   p0)) imp   
(p1 \<longrightarrow>*   (p1 **   ((p4 **   p1) \<longrightarrow>*   ((p8 **   sep_empty ) \<longrightarrow>*   p0))))) \<longrightarrow>*   
(((p4 **   p1) \<longrightarrow>*   ((p8 **   sep_empty ) \<longrightarrow>*   p0)) imp   (p1 \<longrightarrow>*   (((p1 **   p4) \<longrightarrow>*   
((p8 **   sep_empty ) \<longrightarrow>*   p0)) **   p1)))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof easily. *}
lemma "((((p3 imp   (p0 \<longrightarrow>*   (p3 **   p0))) imp   sep_false ) imp   (p1 imp   sep_false )) imp   
(p1 imp   (p3 imp   (p0 \<longrightarrow>*   (p0 **   p3)))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof in a few seconds. *}
lemma "((p7 \<longrightarrow>*   (p4 **   (p6 \<longrightarrow>*   p1))) imp   ((p4 imp   (p1 \<longrightarrow>*   ((sep_empty  **   
p1) **   p4))) \<longrightarrow>*   ((p1 imp   (p4 \<longrightarrow>*   (p4 **   (sep_empty  **   p1)))) **   (p7 \<longrightarrow>*   
((p6 \<longrightarrow>*   p1) **   p4)))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof easily. *}
lemma "(((p2 imp   p0) imp   ((p0 **   sep_true ) \<longrightarrow>*   (p0 **   (sep_true  **   
(p2 imp   p0))))) imp   ((p2 imp   p0) imp   ((sep_true  **   p0) \<longrightarrow>*   
(p0 **   ((p2 imp   p0) **   sep_true )))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof easily. *}
lemma "((sep_empty  imp   ((p1 \<longrightarrow>*   (((p2 imp   sep_false ) **   p0) **   p8)) \<longrightarrow>*   
(p1 \<longrightarrow>*   ((p2 imp   sep_false ) **   (p0 **   p8))))) imp   ((p0 **   sep_empty ) \<longrightarrow>*   
((sep_empty  imp   ((p1 \<longrightarrow>*   ((p0 **   (p2 imp   sep_false )) **   p8)) \<longrightarrow>*   (p1 \<longrightarrow>*   
((p2 imp   sep_false ) **   (p0 **   p8))))) **   (p0 **   sep_empty ))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer finds a proof in a while. *}
lemma "((p0 \<longrightarrow>*   sep_empty ) imp   ((sep_empty  imp   ((sep_empty  **   ((((p8 **   p7) **   
(p8 imp   p4)) \<longrightarrow>*   p8) **   (p2 **   p1))) \<longrightarrow>*   (p2 **   (((p7 **   ((p8 imp   p4) **   
p8)) \<longrightarrow>*   p8) **   p1)))) \<longrightarrow>*   ((sep_empty  imp   (((((p7 **   (p8 **   (p8 imp   p4))) \<longrightarrow>*   
p8) **   sep_empty ) **   (p1 **   p2)) \<longrightarrow>*   (((p7 **   ((p8 imp   p4) **   p8)) \<longrightarrow>*   p8) **   
(p1 **   p2)))) **   (p0 \<longrightarrow>*   sep_empty ))))
(h::'a::heap_sep_algebra_labelled_sequents)"
by separata

text {* Sledgehammer takes a long time to find a proof. Although the proof itself is fast. *}
lemma "((sep_empty  imp   ((((p5 imp   sep_false ) \<longrightarrow>*   p0) \<longrightarrow>*   p5) \<longrightarrow>*   
(((p5 imp   sep_false ) \<longrightarrow>*   p0) \<longrightarrow>*   p5))) imp   ((p3 **   (p3 imp   ((p7 imp   p1) \<longrightarrow>*   
p8))) \<longrightarrow>*   (((p7 \<longrightarrow>*   p4) \<longrightarrow>*   ((p3 \<longrightarrow>*   p9) \<longrightarrow>*   p8)) \<longrightarrow>*   ((sep_empty  imp   
((((p5 imp   sep_false ) \<longrightarrow>*   p0) \<longrightarrow>*   p5) \<longrightarrow>*   (((p5 imp   sep_false ) \<longrightarrow>*   p0) \<longrightarrow>*   
p5))) **   ((p3 imp   ((p7 imp   p1) \<longrightarrow>*   p8)) **   (((p7 \<longrightarrow>*   p4) \<longrightarrow>*   ((p3 \<longrightarrow>*   p9) \<longrightarrow>*   
p8)) **   p3))))))
(h::'a::heap_sep_algebra_labelled_sequents)"
sorry

text {* None of the provers can prove this... *}
lemma "((p3 and   (p1 \<longrightarrow>*   p4)) imp   ((((((p2 imp   (p1 \<longrightarrow>*   ((p4 imp   sep_false ) \<longrightarrow>*   
p0))) imp   sep_false ) imp   (p1 imp   (p0 \<longrightarrow>*   sep_false ))) imp   ((p2 \<longrightarrow>*   p2) \<longrightarrow>*   
((p2 \<longrightarrow>*   p2) **   (p1 imp   (p0 \<longrightarrow>*   (p2 imp   (p1 \<longrightarrow>*   ((p4 imp   sep_false ) \<longrightarrow>*   
p0)))))))) **   sep_true ) \<longrightarrow>*   ((((((p2 imp   (p1 \<longrightarrow>*   ((p4 imp   sep_false ) \<longrightarrow>*   
p0))) imp   sep_false ) imp   (p1 imp   (p0 \<longrightarrow>*   sep_false ))) imp   ((p2 \<longrightarrow>*   p2) \<longrightarrow>*   
((p2 \<longrightarrow>*   p2) **   (p1 imp   (p0 \<longrightarrow>*   ((p1 **   p2) imp   ((p4 imp   sep_false ) \<longrightarrow>*   
p0))))))) **   (p3 and   (p1 \<longrightarrow>*   p4))) **   sep_true )))
(h::'a::heap_sep_algebra_labelled_sequents)"
sorry

text {* None of the provers can prove this... *}
lemma "((((not (((not (((p6 **   p5) and   p1) \<longrightarrow>*   p1)) imp   ((p1 imp   p6) imp   
((p4 \<longrightarrow>*   p3) \<longrightarrow>*   sep_false ))) imp   ((p1 imp   p6) imp   ((p4 \<longrightarrow>*   p3) \<longrightarrow>*   
(((p5 **   p6) and   p1) \<longrightarrow>*   p1))))) imp   (not p2)) imp   (p2 imp   
(((not (((p6 **   p5) and   p1) \<longrightarrow>*   p1)) imp   
((p4 \<longrightarrow>*   p3) imp   ((p1 imp   p6) \<longrightarrow>*   sep_false ))) imp   ((p1 imp   p6) imp   
((p4 \<longrightarrow>*   p3) \<longrightarrow>*   (((p6 **   p5) and   p1) \<longrightarrow>*   p1)))))))
(h::'a::heap_sep_algebra_labelled_sequents)"
sorry

text {* None of the provers can prove this... *}
lemma "((((p5 and   p2) \<longrightarrow>*   p5) imp   (((p3 \<longrightarrow>*   ((p5 \<longrightarrow>*   p5) \<longrightarrow>*   p1)) imp   ((p2 imp   (p2 \<longrightarrow>*   
(((not p4) \<longrightarrow>*   (not p3)) imp   ((p7 **   (p9 **   p7)) **   p5)))) \<longrightarrow>*   (((p2 imp   
(p2 \<longrightarrow>*   ((not p4) \<longrightarrow>*   (not p3)))) imp   (p2 imp   (p2 \<longrightarrow>*   ((p7 **   p7) **   
(p9 **   p5))))) **   (p1 imp   (p3 \<longrightarrow>*   ((p5 \<longrightarrow>*   p5) \<longrightarrow>*   p1)))))) \<longrightarrow>*   (((p2 imp   (p2 \<longrightarrow>*   
(((not p4) \<longrightarrow>*   (not p3)) imp   (p7 **   ((p7 **   p9) **   p5))))) imp   
((p3 \<longrightarrow>*   ((p5 \<longrightarrow>*   p5) \<longrightarrow>*   p1)) \<longrightarrow>*   ((p1 imp   (p3 \<longrightarrow>*   ((p5 \<longrightarrow>*   p5) \<longrightarrow>*   p1))) **   
(((p2 **   p2) imp   ((not p4) \<longrightarrow>*   (not p3))) imp   (p2 imp   (p2 \<longrightarrow>*   
((p7 **   (p7 **   p9)) **   p5))))))) **   ((p5 and   p2) \<longrightarrow>*   p5)))))
(h::'a::heap_sep_algebra_labelled_sequents)"
sorry

end