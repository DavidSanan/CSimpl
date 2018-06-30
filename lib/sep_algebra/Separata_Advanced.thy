(*
 * Copyright 2016, NTU
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * Author: Zhe Hou, David Sanan.
 *)

theory Separata_Advanced
imports Main Separata
begin

declare [[ML_print_depth=1000]] 

text {* A label h is a leaf if h is not 0 and there aren't h1, h2 
such that h1 /= 0 and h2 /= 0 and (h1,h|>h2) or (h,h1|>h2). 
h represents a minimal unit of non-empty resource, e.g., 
a singleton heap in the memory model. *}

definition is_leaf:: "'a::heap_sep_algebra \<Rightarrow> bool" where
"is_leaf h \<equiv> h \<noteq> 0 \<and> \<not> (\<exists>h1 h2. h1 \<noteq> 0 \<and> h2 \<noteq> 0 \<and> (h1,h2\<triangleright>h))"

text{* A label h has a leaf h' if there is some h'' s.t. (h',h''|>h). 
Note that h'' could be 0 but h' can't be 0. *}

definition is_leaf_of:: "'a::heap_sep_algebra \<Rightarrow> 'a \<Rightarrow> bool" (infixr "\<euro>" 60) where 
"h' \<euro> h \<equiv> is_leaf h' \<and> (\<exists>h''. (h',h''\<triangleright>h))"

text {* A set of leaves L forms a label h if every leaf of h is in L. *}

definition forms:: "'a::heap_sep_algebra set \<Rightarrow> 'a \<Rightarrow> bool" (infixr "\<Rrightarrow>" 60) where
"L \<Rrightarrow> h \<equiv> finite L \<and> (\<forall>h'. h' \<euro> h \<longleftrightarrow> h' \<in> L)"

text{* A label h has a subtree h' if there is some h'' s.t. (h',h''|>h). *}

definition is_subtree_of:: "'a::heap_sep_algebra \<Rightarrow> 'a \<Rightarrow> bool" (infixr "\<cent>" 60) where 
"h' \<cent> h \<equiv> \<exists>h''. (h',h''\<triangleright>h)"

(*
inductive "subtree_forms":: "['a set, 'a] \<Rightarrow>bool" (infixr "\<leadsto>" 60) where 
one_tree: "{h} \<leadsto> h"
|step_tree: "\<lbrakk>(h',h''\<triangleright>h) ; s1 \<leadsto> h' ; s2 \<leadsto> h''\<rbrakk> \<Longrightarrow> (s1 \<union> s2)\<leadsto> h"
*)

inductive "subtree_forms":: "['a::heap_sep_algebra multiset, 'a] \<Rightarrow>bool" (infixr "\<leadsto>" 60) where 
one_tree: "{#h#} \<leadsto> h"
|step_tree: "\<lbrakk>(h',h''\<triangleright>h''') ; S \<leadsto> h ; h''' \<in># S\<rbrakk> \<Longrightarrow> ((S - {#h'''#}) + {#h',h''#}) \<leadsto> h"

lemma subtree_forms_l1: "{#h#} \<leadsto> h"
by (simp add: one_tree)

lemma subtree_forms_l2: 
assumes a1: "(h1,h2\<triangleright>h0)" 
shows "{#h1,h2#} \<leadsto> h0"
proof -
  from subtree_forms_l1 have f1: "{#h0#} \<leadsto> h0" 
    by auto
  have f2: "h0 \<in># {#h0#}" 
    by auto  
  from a1 f1 f2 have "(({#h0#} - {#h0#}) + {#h1,h2#}) \<leadsto> h0"
    using step_tree by blast
  then show ?thesis 
    by auto
qed

lemma subtree_forms_l3: 
assumes a1: "(h1,h2\<triangleright>h0)"
assumes a2: "(h3,h4\<triangleright>h1)"
shows "{#h2,h3,h4#} \<leadsto> h0"
proof -
  from a1 subtree_forms_l2 have f1: "{#h1,h2#} \<leadsto> h0"
    by auto
  have f2: "h1 \<in># {#h1,h2#}" 
    by auto
  from a2 f1 f2 have "(({#h1,h2#} - {#h1#}) + {#h3,h4#}) \<leadsto> h0"
    using step_tree by blast
  then show ?thesis 
    by auto
qed

section {* Below we prove some lemmas for the ternary relational atoms. *}

lemma emp_forms: "{} \<Rrightarrow> 0"
unfolding forms_def is_leaf_of_def is_leaf_def
using lspasl_iu_der by auto

lemma emp_no_leaves: "\<not> (\<exists>a. a \<euro> 0)"
unfolding is_leaf_of_def is_leaf_def
using lspasl_iu_der by auto

lemma leaves_of_leaf: "is_leaf h0 \<and> (h1,h2\<triangleright>h0) \<Longrightarrow> h1 = 0 \<or> h2 = 0"
unfolding is_leaf_def
by auto

lemma singleton_forms: "is_leaf x \<Longrightarrow> {x} \<Rrightarrow> x"
unfolding forms_def is_leaf_of_def 
apply auto
 prefer 2 
 using lspasl_u_der apply blast
using leaves_of_leaf
proof -
  fix h' :: 'a and h'' :: 'a
  assume a1: "h',h''\<triangleright>x"
  assume a2: "is_leaf x"
  assume a3: "is_leaf h'"
  have "h' = 0 \<or> h'' = 0"
    using a2 a1 by (metis leaves_of_leaf)
  then have "h'' = 0"
    using a3 by (meson is_leaf_def)
  then have "h', 0 \<triangleright> x"
    using a1 by metis
  then show "h' = x" 
    by (metis lspasl_p_der lspasl_u_der)
qed 


lemma leaf_belong: "a \<euro> h \<and> L \<Rrightarrow> h \<Longrightarrow> a \<in> L"
unfolding is_leaf_of_def is_leaf_def forms_def
by auto

lemma leaf_belong2: "a \<in> L \<and> L \<Rrightarrow> h \<Longrightarrow> a \<euro> h"
unfolding is_leaf_of_def is_leaf_def forms_def
by auto

lemma leaf_belong_root: "a \<euro> h1 \<and> (h1,h2\<triangleright>h0) \<Longrightarrow> a \<euro> h0"
unfolding is_leaf_of_def is_leaf_def forms_def
apply clarsimp
using lspasl_a_der lspasl_e_der
by blast

lemma leaf_belong_root2: "a \<euro> h2 \<and> (h1,h2\<triangleright>h0) \<Longrightarrow> a \<euro> h0"
using leaf_belong_root lspasl_e_der
by blast

lemma leaf_belong_children: "a \<euro> h0 \<and> (h1,h2\<triangleright>h0) \<Longrightarrow> a \<euro> h1 \<or> a \<euro> h2"
unfolding is_leaf_of_def is_leaf_def forms_def
proof auto
fix h''
assume a1: "a \<noteq> 0"  
assume a2: "\<forall>h1. h1 = 0 \<or> (\<forall>h2. h2 = 0 \<or> \<not> (h1,h2\<triangleright>a))"
assume a3: "h1,h2\<triangleright>h0"
assume a4: "a,h''\<triangleright>h0"
assume a5: " \<forall>h'''. \<not> (a,h'''\<triangleright>h2)"
show "\<exists>h. (a,h\<triangleright>h1)"
  proof -
    from a3 a4 have "\<exists>h5 h6 h7 h8. (h5,h6\<triangleright>h1) \<and> (h7,h8\<triangleright>h2) \<and>
        (h5,h7\<triangleright>a) \<and> (h6,h8\<triangleright>h'') \<and> (h1,h2\<triangleright>h0) \<and> (a,h''\<triangleright>h0)"
      using lspasl_cs_der by blast
    then have f1: "\<exists>h5 h6 h7 h8. (h5,h6\<triangleright>h1) \<and> (h7,h8\<triangleright>h2) \<and>
        (h5,h7\<triangleright>a) \<and> (h6,h8\<triangleright>h'') \<and> (h1,h2\<triangleright>h0) \<and> (a,h''\<triangleright>h0) \<and> 
        (h5 = 0 \<or> h7 = 0)"
      using a2 by blast 
    then have "\<exists>h5 h6 h7 h8. (h5,h6\<triangleright>h1) \<and> (h7,h8\<triangleright>h2) \<and>
        (h5,h7\<triangleright>a) \<and> (h6,h8\<triangleright>h'') \<and> (h1,h2\<triangleright>h0) \<and> (a,h''\<triangleright>h0) \<and> 
        ((h5 = 0 \<and> h7 = a \<and> (a,h8\<triangleright>h2)) \<or> (h7 = 0 \<and> h5 = a \<and> (a,h6\<triangleright>h1)))"
      using lspasl_eq_der lspasl_e_der by blast
    then have "\<exists>h5 h6 h7 h8. (h5,h6\<triangleright>h1) \<and> (h7,h8\<triangleright>h2) \<and>
        (h5,h7\<triangleright>a) \<and> (h6,h8\<triangleright>h'') \<and> (h1,h2\<triangleright>h0) \<and> (a,h''\<triangleright>h0) \<and> 
        (h7 = 0 \<and> h5 = a \<and> (a,h6\<triangleright>h1))"
      using a5 by auto
    then show ?thesis by auto
  qed
qed

lemma leaf_belong_forms: "a \<in> L1 \<and> L0 \<Rrightarrow> h0 \<and> L1 \<Rrightarrow> h1 \<and> (h1,h2\<triangleright>h0) \<Longrightarrow> a \<in> L0"
using leaf_belong leaf_belong_root forms_def 
by blast

lemma forms_unique: "L1 \<Rrightarrow> h \<and> L2 \<Rrightarrow> h \<Longrightarrow> L1 = L2"
unfolding is_leaf_of_def is_leaf_def forms_def
by fastforce

(*
lemma forms_exist: "\<exists>L. L \<Rrightarrow> h"
unfolding is_leaf_of_def is_leaf_def forms_def
sorry
*)

lemma leaves_combine: "(h1,h2\<triangleright>h0) \<and> L0 \<Rrightarrow> h0 \<and> L1 \<Rrightarrow> h1 \<and> L2 \<Rrightarrow> h2 \<Longrightarrow> 
  L1 \<union> L2 = L0"
apply auto
  using leaf_belong_forms apply blast
 using leaf_belong_forms lspasl_e_der apply blast
by (meson forms_def leaf_belong_children)

lemma leaves_combine2: "(h1,h2\<triangleright>h0) \<and> L1 \<Rrightarrow> h1 \<and> L2 \<Rrightarrow> h2 \<Longrightarrow> L1 \<union> L2 \<Rrightarrow> h0"
unfolding forms_def
apply clarsimp
using leaf_belong_children leaf_belong_root lspasl_e
by blast

lemma leaves_subset: "(h1,h2\<triangleright>h0) \<and> L1 \<Rrightarrow> h1 \<and> L0 \<Rrightarrow> h0 \<Longrightarrow> L1 \<subseteq> L0"
using leaf_belong_forms
by blast

lemma leaves_disjoint: "(h1,h2\<triangleright>h0) \<and> x \<euro> h1 \<Longrightarrow> \<not> (x \<euro> h2)"
unfolding is_leaf_of_def
proof auto
fix h''a 
fix h''
assume a1: "h1,h2\<triangleright>h0"
assume a2: "is_leaf x"
assume a3: "x,h''a\<triangleright>h1"
assume a4: "x,h''\<triangleright>h2"
show "False"
  proof -
    from a1 a3 a4 have "\<exists>h3 h4. (h''a,h3\<triangleright>h0) \<and> (h'',h4\<triangleright>h3) \<and> (x,x\<triangleright>h4)"
      using lspasl_e_der lspasl_a_der by metis
    then have "\<exists>h3 h4. (h''a,h3\<triangleright>h0) \<and> (h'',h4\<triangleright>h3) \<and> (x,x\<triangleright>h4) \<and> x = 0" 
      using lspasl_d_der by auto
    then show ?thesis 
      using a2 unfolding is_leaf_def by auto
  qed
qed

lemma leaves_minus: "(h1,h2\<triangleright>h0) \<and> L1 \<Rrightarrow> h1 \<and> L0 \<Rrightarrow> h0 \<Longrightarrow> (L0 - L1) \<Rrightarrow> h2"
unfolding forms_def
apply clarsimp
using leaves_disjoint
using leaf_belong_children leaf_belong_root2 by blast

lemma exist_children: "L0 \<Rrightarrow> h0 \<and> L1 \<subseteq> L0 \<Longrightarrow> (\<exists>h1 h2. (h1,h2\<triangleright>h0) \<and> L1 \<Rrightarrow> h1)"
proof (auto)
assume a1: "L0 \<Rrightarrow> h0"
assume a2: "L1 \<subseteq> L0"
show "\<exists>h1. (\<exists>h2. (h1,h2\<triangleright>h0)) \<and> L1 \<Rrightarrow> h1"
  proof -
    let "?P" = "\<lambda>x. (L0 \<Rrightarrow> h0 \<and> x \<subseteq> L0 \<longrightarrow> (\<exists>h1 h2. (h1,h2\<triangleright>h0) \<and> x \<Rrightarrow> h1))"
    from a1 have "finite L0" unfolding forms_def 
      by auto
    then have f1: "finite L1" using a2 finite_subset
      by auto
    have f2: "?P {}"
      using emp_forms lspasl_u_der lspasl_e_der 
      by blast
    have f3: "\<And>x L. finite L \<Longrightarrow> x \<notin> L \<Longrightarrow> ?P L \<Longrightarrow> ?P (insert x L)"
      proof -
        fix x
        fix L::"('a set)"
        assume a3: "finite L"
        assume a4: "x \<notin> L"
        assume a5: "?P L"
        show "?P (insert x L)"
        proof (cases "L \<subseteq> L0")
          case True
          then have "\<exists>h h'. (h,h'\<triangleright>h0) \<and> L \<Rrightarrow> h"
            using a1 a5 by auto
          then have f4: "\<exists>h h'. (h,h'\<triangleright>h0) \<and> L \<Rrightarrow> h \<and> \<not>(x \<euro> h)"
            using leaf_belong a4 by auto            
          show ?thesis 
          proof 
            assume a6: "L0 \<Rrightarrow> h0 \<and> (insert x L) \<subseteq> L0"
            show "\<exists>h1 h2. (h1,h2\<triangleright>h0) \<and> (insert x L) \<Rrightarrow> h1"
            proof -
              from a6 have "x \<in> L0"
                unfolding insert_def by auto
              then have f5: "x \<euro> h0" 
                using leaf_belong2 a6 by auto
              then have "\<exists>h h'. (h,h'\<triangleright>h0) \<and> L \<Rrightarrow> h \<and> x \<euro> h'"
                using f4 leaf_belong_children by blast
              then have "\<exists>h h' h''. (h,h'\<triangleright>h0) \<and> L \<Rrightarrow> h \<and> x \<euro> h' \<and> (x,h''\<triangleright>h')"
                unfolding is_leaf_of_def by auto
              then have "\<exists>h h' h'' h'''. (h,h'\<triangleright>h0) \<and> L \<Rrightarrow> h \<and> x \<euro> h' \<and> (x,h''\<triangleright>h') \<and> 
                (h''',h''\<triangleright>h0) \<and> (h,x\<triangleright>h''')"
                using lspasl_a_der lspasl_e_der by metis
              then have "\<exists>h h' h'' h'''. (h,h'\<triangleright>h0) \<and> L \<Rrightarrow> h \<and> x \<euro> h' \<and> (x,h''\<triangleright>h') \<and> 
                (h''',h''\<triangleright>h0) \<and> (h,x\<triangleright>h''') \<and> {x} \<Rrightarrow> x"
                using f5 singleton_forms unfolding is_leaf_of_def by blast
              then have "\<exists>h h' h'' h'''. (h,h'\<triangleright>h0) \<and> L \<Rrightarrow> h \<and> x \<euro> h' \<and> (x,h''\<triangleright>h') \<and> 
                (h''',h''\<triangleright>h0) \<and> (h,x\<triangleright>h''') \<and> (insert x L) \<Rrightarrow> h'''"
                unfolding insert_def using leaves_combine2 
                by fastforce
              then show ?thesis
                by auto
            qed          
          qed
        next
          case False
          then show ?thesis 
            unfolding insert_def by auto
        qed
      qed
    have f4: "?P L1"
      using f1 f2 f3 
      apply (induct rule: finite_induct)
      by auto                  
    then show ?thesis using a1 a2 by auto
  qed   
qed

(*

lemma form_heap_breakdown: "(h1,h2\<triangleright>h3) \<and> A (h3 \<uplus> h4) \<Longrightarrow> A ((h1 \<uplus> h2) \<uplus> h4)"
by (metis sep_disj_union_def sep_splitD)

lemma form_heap_com: "A (h1 \<uplus> h2) \<Longrightarrow> A (h2 \<uplus> h1)"
by (metis sep_add_commute sep_disj_commuteI sep_disj_union_def)
          
lemma form_heap_assoc: "(h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h1) \<and> A (h2 \<uplus> (h3 \<uplus> h4)) \<Longrightarrow> A ((h2 \<uplus> h3) \<uplus> h4)"
by (metis (no_types, hide_lams) lspasl_a_eq lspasl_e_der sep_add_assoc sep_disj_union_def sep_splitD)

lemma "(h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h2) \<and> (h5,h6\<triangleright>h3) \<and> A (h1 \<uplus> ((h5 \<uplus> h6) \<uplus> h4)) \<Longrightarrow> A ((h1 \<uplus> h5) \<uplus> h4 \<uplus> h6)"
sorry

lemma "undefined \<Longrightarrow> undefined"
by auto

lemma "A (x \<uplus> undefined) \<Longrightarrow> A undefined"
sorry

lemma form_heap_assoc: "A (h1 \<uplus> (h2 \<uplus> h3)) \<Longrightarrow> A ((h1 \<uplus> h2) \<uplus> h3)"
sorry

lemma heap_ac: "A (h1+h2+h3+h4+h5) \<Longrightarrow> A (h2+h4+h3+h1+h5)"

lemma form_heap_breakdown: "(h1,h2\<triangleright>h0) \<Longrightarrow> A (h0\<uplus>h3) \<Longrightarrow> A (h1\<uplus>h2\<uplus>h3)"
*)

ML {*

val h_typ = @{typ "'a::heap_sep_algebra"};;
val sep_typ = @{typ "'a::heap_sep_algebra \<Rightarrow> bool"};;
val tern_typ = @{typ "'a::heap_sep_algebra \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"};;
val quant_typ = @{typ "('a::heap_sep_algebra \<Rightarrow> bool) \<Rightarrow> bool"};;
val bin_bool_typ = @{typ "bool \<Rightarrow> bool \<Rightarrow> bool"};;
val prop_typ = @{typ "bool \<Rightarrow> prop"};;
val pureimp_typ = @{typ "prop \<Rightarrow> prop \<Rightarrow> prop"};;

val true_term = @{term "True"};;
val emp_heap = @{term "0"};;
val null_heap = @{term "hnull"};;

(* Break the goal as a term of "Pure.imp" props into a list of terms. 
   That is, assume the goal is of the form A \<Longrightarrow> B \<Longrightarrow> ... \<Longrightarrow> C,
   break it into a list of terms [A,B,...,C]. *)
fun terms_of_prem (Const ("Pure.imp", _) $ t1 $ t2) = (terms_of_prem t1)@(terms_of_prem t2)
|terms_of_prem (Const ("HOL.Trueprop", _) $ t) = terms_of_prem t
|terms_of_prem t = [t];; 

(* Print a list of terms. *)
fun print_term_list (t::tx) = (writeln (@{make_string} t);writeln "\n";print_term_list tx)
|print_term_list [] = writeln "";

(* Test if a term is a ternary relational atom. *)
fun is_tern (Const ("Separata.heap_sep_algebra_class.tern_rel", 
  _) $ _ $ _ $ _) = true
|is_tern _ = false;;

(* Get the root of a ternary relational atom. *)
fun root_of_tern (Const ("Separata.heap_sep_algebra_class.tern_rel", 
  _) $ _ $ _ $ r) = r
| root_of_tern _ = null_heap;;

(* Get the left child of a ternary relational atom. *)
fun lchd_of_tern (Const ("Separata.heap_sep_algebra_class.tern_rel", 
  _) $ c $ _ $ _) = c
| lchd_of_tern _ = null_heap;;

(* Get the right child of a ternary relational atom. *)
fun rchd_of_tern (Const ("Separata.heap_sep_algebra_class.tern_rel", 
  _) $ _ $ c $ _) = c
| rchd_of_tern _ = null_heap;;

(* Test if a ternary relational atom has the specified root. *)
fun root_tern root tern = 
  case tern of (Const ("Separata.heap_sep_algebra_class.tern_rel", 
  _) $ _ $ _ $ r) => (
    case (r,root) of ((Free (str1,_)),(Free (str2,_))) => if str1 = str2 then true else false
    |((Const (str1,_)),(Free (str2,_))) => if str1 = str2 then true else false
    |((Free (str1,_)),(Const (str2,_))) => if str1 = str2 then true else false
    |((Const (str1,_)),(Const (str2,_))) => if str1 = str2 then true else false
    |_ => false) 
  |_ => false;;

(* Given three heaps (terms of type "'a"), return a ternary relational atom. *)
fun mk_tern h1 h2 h0 = (Const ("Separata.heap_sep_algebra_class.tern_rel", 
  tern_typ) $ h1 $ h2 $ h0)

(* Get the children of a ternary relational atom. *)
fun get_chd tern = 
  case tern of (Const ("Separata.heap_sep_algebra_class.tern_rel", 
  _) $ c1 $ c2 $ _) => [c1,c2]
  |_ => [];;

(* Get the root of the ternary relational atom if it has the specified children. 
If this relational atom doesn't have the specified children, return null_heap. 
Note that we take commutativity into consideration there. *)
fun root_of_children (Free (str1', _)) (Free (str2', _)) 
  (Const ("Separata.heap_sep_algebra_class.tern_rel", 
  _) $ Free (str1, _) $ Free (str2, _) $ hp) = 
  if str1 = str1' andalso str2 = str2' then hp
  else if str1 = str2' andalso str2 = str1' then hp
  else null_heap
|root_of_children _ _ _ = null_heap;;

(* Given a root and a list of terms (the assumptions), find the maximal
list of leaves of the specified root. *)
fun get_maximal_leaves root terms = 
  let fun get_maximal_leaves_internal root terms all_terms =
    case terms of (t::ts) => (
      if root_tern root t then 
        let val children = get_chd t in
        (* The if part shouldn't happen because root_tern is true means 
           t is proper a ternary relational atom and children should be 
           a list of length 2. *)
        if List.length children = 0 then [] 
        else (get_maximal_leaves_internal (List.hd children) all_terms all_terms)@
             (get_maximal_leaves_internal (List.hd (List.tl children)) all_terms all_terms)
        end    
      else get_maximal_leaves_internal root ts all_terms
    )
    |_ => [root]
  in
  get_maximal_leaves_internal root terms terms
  end;;

(* Given a root and a list of terms (the assumptions), find the maximal tree
of the specified root. *)
fun get_maximal_tree root terms = 
  let fun get_maximal_tree_internal root terms all_terms =
    case terms of (t::ts) => (
      if root_tern root t then 
        let val children = get_chd t in
        (* The if part shouldn't happen because root_tern is true means 
           t is proper a ternary relational atom and children should be 
           a list of length 2. *)
        if List.length children = 0 then []
        else [t]@(get_maximal_tree_internal (List.hd children) all_terms all_terms)@
             (get_maximal_tree_internal (List.hd (List.tl children)) all_terms all_terms)
        end
      else get_maximal_tree_internal root ts all_terms 
    )
    |_ => []
  in
  get_maximal_tree_internal root terms terms
  end;;

(* Delete the Bound 0 at the end of abstractions. *)
fun del_bound tm =
  case tm of t1 $ t2 => (
    case t2 of (Bound _) => del_bound t1
    |_ => (del_bound t1) $ (del_bound t2)
  )
  |_ => tm;;

(* Delete the free variables of type "'a" in a term. 
This variable only occurs at the end of a composed term. *)
fun del_heaps tm =
  case tm of t1 $ t2 => (
    case t2 of Free (_,(TFree ("'a",_))) => del_heaps t1
    |Free (_,(TFree ("'b",_))) => del_heaps t1 (* This case is not needed if the formula is well formed. *)
    |_ => (del_heaps t1) $ (del_heaps t2)      
  )    
  |_ => tm;;

(* Delete the abstractions in a term. *)
fun del_abs tm = 
  case tm of t1 $ t2 =>
    (del_abs t1) $ (del_abs t2)
  |Abs (_,_,t) => (del_abs t)
  |_ => tm;;

(* Test if two formulae are a match. 
Note that the two input formulae should already been processed 
by del_abs -> del_bound -> del_heaps. *)
fun match_form lform form = 
  case (lform,form) of 
   (Const ("HOL.True", _),Const ("HOL.True", _)) => true
  |(Const ("HOL.False", _),Const ("HOL.False", _)) => true
  |(Const ("Separation_Algebra.sep_algebra_class.sep_empty", _),
    Const ("Separation_Algebra.sep_algebra_class.sep_empty", _)) => true
  |(Free (str1, _), Free (str2, _)) => 
    if str1 = str2 then true else false
  |(Const ("HOL.Not", _) $ lf, Const ("HOL.Not", _) $ f) =>
    match_form lf f
  |(Const ("HOL.conj", _) $ lf1 $ lf2, Const ("HOL.conj", _) $ f1 $ f2) =>
    (match_form lf1 f1) andalso (match_form lf2 f2)
  |(Const ("HOL.disj", _) $ lf1 $ lf2, Const ("HOL.disj", _) $ f1 $ f2) =>
    (match_form lf1 f1) andalso (match_form lf2 f2)
  |(Const ("HOL.implies", _) $ lf1 $ lf2, Const ("HOL.implies", _) $ f1 $ f2) =>
    (match_form lf1 f1) andalso (match_form lf2 f2)
  |(Const ("HOL.Ex", _) $ lf, Const ("HOL.Ex", _) $ f) =>
    (match_form lf f)
  |(Const ("HOL.All", _) $ lf, Const ("HOL.All", _) $ f) =>
    (match_form lf f)
  |(Const ("Separation_Algebra.sep_algebra_class.sep_conj", _) $ f1 $ f2,
    Const ("Separation_Algebra.sep_algebra_class.sep_conj", _) $ f3 $ f4) =>
    (match_form f1 f3) andalso (match_form f2 f4)
  |(Const ("Separation_Algebra.sep_algebra_class.sep_impl", _) $ f1 $ f2,
    Const ("Separation_Algebra.sep_algebra_class.sep_impl", _) $ f3 $ f4) =>
    (match_form f1 f3) andalso (match_form f2 f4)
  |_ => false;;

(* Normalise a formula by removing abstractions, bounds, and heaps. 
Note that applying norm_form a second time on a term doesn't change anything. *)
fun norm_form form = del_heaps (del_bound (del_abs form));;

(* Given a labelled formula (F l) and a formula F' (both as terms, the former
is of type bool, the latter is of type 'a \<Rightarrow> bool), check if F = F'. *)
fun is_form lform form = match_form (del_heaps (del_bound (del_abs lform))) 
  (del_bound (del_abs form));;

(* Given a formula and a list of assumptions (labelled formula), return
a labelled formula if it's a match of the input formula.*)
fun has_form (t::tx) form = if is_form t form then t else has_form tx form
|has_form [] _ = null_heap;;

(* Given a term of free variable that represents a label/heap, return the 
corresponding string. *)
fun str_of_fvar (Free (str, _)) = str
|str_of_fvar _ = "";; 

(* Given two labels (terms) for children, generate a ternary relational
atom with the root numbered with n. The root will be called evn 
where n is the number input. *)
fun gen_tern_root c1 c2 n = Const ("HOL.Ex", quant_typ) $
  Abs (("ev"^(string_of_int n)), h_typ,
    Const ("Separata.heap_sep_algebra_class.tern_rel", tern_typ) $
      Free ((str_of_fvar c1), h_typ) $ Free ((str_of_fvar c2), h_typ) $ Bound 0);;

(* Given two heaps (terms of type "'a"), and a list a assumptions (terms of type "bool"),
find the parent of the two heaps. Return null_heap if can't find any. *)
fun get_root_tl c1 c2 (t::tx) =
  let val h = root_of_children c1 c2 t in
  if h = null_heap then get_root_tl c1 c2 tx
  else h
  end
|get_root_tl _ _ [] = null_heap;;

(* Given a term representing a labelled formula (A h), return the
label. If fails, return null_heap. 
Note that we assume this formula is not negated. That is, it's not 
of the form (\<not> A h). *)
fun heap_of_lform lf = 
  case lf of _ $ t2 => heap_of_lform t2
  |Abs (_, _, t) => heap_of_lform t
  |Free (_,(TFree ("'a",_))) => lf
  |Free (_,(TFree ("'b",_))) => lf (* This case is not needed if the formula is well formed. *)
  |_ => null_heap;;

(* Given a formula (as a term) and a list of terms (assumptions)
find the heap where the formula is true. Also return the involved 
ternary relational atoms. Return (h,terns,n) if h is the heap, terns
is the list of relational atoms, and n is the number of created 
quantified variables. When fail, return (null_heap,[],0). 
The last parameter n is the number of previsouly generated 
quantified variables. 
Note that form should already been processed 
by del_abs -> del_bound -> del_heaps.
Also note that this algorithm doesn't consider magic wand and truth. *)
fun findheap form terms n = 
  let val lf = has_form terms form in (* form is in terms. *)
  if lf <> null_heap then ((heap_of_lform lf),[],n)
  else (* form isn't in terms. Break form down. *)
    case form of 
      Const ("Separation_Algebra.sep_algebra_class.sep_empty", _) => (emp_heap,[],0)
    |Const ("HOL.Not", _) $ f => findheap f terms n
    |Const ("HOL.Ex", _) $ f => findheap f terms n
    |Const ("HOL.All", _) $ f => findheap f terms n
    |Const ("HOL.conj", _) $ f1 $ f2 => 
      let val (h,tl,n) = findheap f1 terms n in
      if h = null_heap then findheap f2 terms n 
      else (h,tl,n)
      end
    |Const ("HOL.disj", _) $ f1 $ f2 => 
      let val (h,tl,n) = findheap f1 terms n in
      if h = null_heap then findheap f2 terms n 
      else (h,tl,n)
      end
    |Const ("HOL.implies", _) $ f1 $ f2 => 
      let val (h,tl,n) = findheap f1 terms n in
      if h = null_heap then findheap f2 terms n  
      else (h,tl,n)
      end
    |Const ("Separation_Algebra.sep_algebra_class.sep_conj", _) $ f1 $ f2 =>
      let val (h1,tl1,n1) = findheap f1 terms n in
      if h1 <> null_heap then
        let val (h2,tl2,n2) = findheap f2 terms n1 in
        if h2 <> null_heap then
          let val hp = get_root_tl h1 h2 terms in
          if hp <> null_heap then (hp,tl1@tl2@[mk_tern h1 h2 hp],n2+1)
          else (Bound n2,tl1@tl2@[Const ("Separata.heap_sep_algebra_class.tern_rel", 
            tern_typ) $ h1 $ h2 $ Bound n2],n2+1)  
          end
        else (null_heap,[],0)
        end
      else (null_heap,[],0) 
      end
    |_ => (null_heap,[],0)
  end;;

(* Given a list of terms, make conjunctions of them. 
Return null_heap if the list is empty. *)
fun mk_conj terms = 
  let fun mk_conj_internal terms = 
    if (List.tl terms) = [] then List.hd terms
    else Const ("HOL.conj", bin_bool_typ) $ (List.hd terms) $
     (mk_conj_internal (List.tl terms))
  in
  if (List.length terms) = 0 then null_heap
  else mk_conj_internal terms
  end;;

(* Given a term, and a number of quantifiers to be generated,
return a term with the specified quantifiers around the term. 
The term should already contain the Bound n sub-terms. *)
fun mk_quant term n = 
  if n > 1 then Const ("HOL.Ex", quant_typ) $
     Abs ("ev"^(string_of_int n), h_typ, (mk_quant term (n-1)))
  else if n = 1 then Const ("HOL.Ex", quant_typ) $
     Abs ("ev"^(string_of_int 1), h_typ, term)
  else term;;

(* Given a term representing a labelled negated star formula (\<not>(A ** B) h0)
and a list of terms as assumptions, return a term that represents the ternary 
relational atoms that are required to prove the labelled negated star formula. 
If the algorithm fails, return terms. *)
fun starr_interm_gen fm terms = (
  case fm of Const ("HOL.Not", _) $
    (Const ("Separation_Algebra.sep_algebra_class.sep_conj", _) $
    f1 $ f2 $ h) => 
    let val (h1,tl1,n1) = findheap (del_heaps (del_bound (del_abs f1))) terms 0;
        val (h2,tl2,n2) = findheap (del_heaps (del_bound (del_abs f2))) terms n1
    in
    if h1 <> null_heap andalso h2 <> null_heap then   
      (mk_quant (mk_conj (tl1@tl2@[Const ("Separata.heap_sep_algebra_class.tern_rel", 
      tern_typ) $ h1 $ h2 $ h])) n2)
    else null_heap
    end
  |_ => null_heap);;        

(* Given a string representing a term 
   and a list of terms. Return a term that matches the string. *)
fun match_term_str str ctxt (t::tx) = 
  if Syntax.string_of_term ctxt t = str then t
  else match_term_str str ctxt tx
|match_term_str _ _ [] = @{term False};;

fun string_of_term_conv (Const (s,_)) _ = s
|string_of_term_conv (Free (s,_)) _ = s
|string_of_term_conv (Var ((s,_),_)) _ = s (* We don't use Var *)
|string_of_term_conv (Bound i) fvl = List.nth (fvl,((List.length fvl) - i - 1))
|string_of_term_conv (Abs (s,_,t)) fvl = "(\<lambda> "^s^". ("^(string_of_term_conv t fvl)^"))"
|string_of_term_conv (t1 $ t2) fvl = case (t1,t2) of 
   ((Const ("HOL.Ex",_)),_) => (string_of_term_conv t1 fvl)^" "^(string_of_term_conv t2 fvl)^""
  |((Const ("HOL.All",_)),_) => (string_of_term_conv t1 fvl)^" "^(string_of_term_conv t2 fvl)^""
  |_ => 
    let val str1 = case t1 of (Const _) => (string_of_term_conv t1 fvl)
                          |(Free _) => (string_of_term_conv t1 fvl)
                          |(Bound _) => (string_of_term_conv t1 fvl)
                          |_ => "("^(string_of_term_conv t1 fvl)^")";
        val str2 = case t2 of (Const _) => (string_of_term_conv t2 fvl)
                          |(Free _) => (string_of_term_conv t2 fvl)
                          |(Bound _) => (string_of_term_conv t2 fvl)
                          |_ => "("^(string_of_term_conv t2 fvl)^")"
    in
    str1^" "^str2
    end;;

fun get_fvl (Const _) = []
|get_fvl (Free _) = []
|get_fvl (Var ((s,_),_)) = [s]
|get_fvl (Bound _) = []
|get_fvl (Abs (s,_,t)) = s::(get_fvl t)
|get_fvl (t1 $ t2) = (get_fvl t1)@(get_fvl t2);;

fun str_of_term t = string_of_term_conv t (get_fvl t);;

(* A tactic for *R. 
  The inputs are a term representing a *R formula and 
  a thm representing the current subgoal. 
  Return a tactic. *)
fun starr_interm_tac fm ctxt sg = 
  let val prems = Thm.prems_of sg;
      val ts = if prems = [] then [] else terms_of_prem (List.hd prems)
  in
  if fm = @{term False} then no_tac sg
  else     
    let val interm = starr_interm_gen fm ts; 
        val interm_str = str_of_term interm
    in
    if interm = null_heap then no_tac sg
    else (Rule_Insts.subgoal_tac ctxt interm_str [] 1) sg
    end
  end;;

(* Take a subgoal of type term as input, find a *R formula (F h) for the 
starr_interm_tac. We require that starr_int_applied h F doesn't 
occur in the premises. Return the labelled formula as a term. 
Return null_heap if can't find any. *)
fun find_starr_int_fm sg = 
  let val ts = terms_of_prem sg; 
      fun has_not_applied f (t::tx) = (
        case f of (Const ("HOL.Not", _) $
          (Const ("Separation_Algebra.sep_algebra_class.sep_conj",_) $
          a1 $ b1 $ h1)) => (case t of (Free ("starr_int_applied",_) $ h2 $
            (Const ("Separation_Algebra.sep_algebra_class.sep_conj",_) $
            a2 $ b2)) => if a1 = a2 andalso b1 = b2 andalso h1 = h2 then false 
                         else has_not_applied f tx
            |_ => has_not_applied f tx)
        |_ => false)
      |has_not_applied _ [] = true;
      fun find_fm (t::tx) ts = if has_not_applied t ts then t else find_fm tx ts
      |find_fm [] _ = null_heap;               
  in
  if sg = null_heap then null_heap
  else find_fm ts ts
  end;;

(* Wrapping things up. *)
fun starr_interm_tac_wrapper ctxt sg = 
  let val prems = Thm.prems_of sg;
      val this_goal = if prems = [] then null_heap else List.hd (Thm.prems_of sg);      
      val f = find_starr_int_fm this_goal in
  if f = null_heap then no_tac sg
  else starr_interm_tac f ctxt sg
  end;;


*}

method_setup starr_interm = {*
  (*concrete syntax like "clarsimp", "auto" etc.*)
  Method.sections Clasimp.clasimp_modifiers >>
    (*Isar method boilerplate*)
    (fn _ => fn ctxt => SIMPLE_METHOD (CHANGED (starr_interm_tac_wrapper ctxt))) 
*}


definition starr_int_applied:: "'a \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool" where
"starr_int_applied h F \<equiv> \<not>(F h)"

lemma starr_int_der: "\<not>((A ** B) h) \<Longrightarrow> \<not>((A ** B) h) \<and> starr_int_applied h (A ** B)"
unfolding starr_int_applied_def by auto


lemma "(A\<Longrightarrow>B\<Longrightarrow>C\<Longrightarrow>D) \<Longrightarrow> (A\<Longrightarrow>B \<Longrightarrow> C) \<Longrightarrow> (A\<Longrightarrow>B\<Longrightarrow>D)"
by auto

lemma "\<not>((A ** B) h0) \<Longrightarrow> A h1 \<Longrightarrow> B h2 \<Longrightarrow> (h2,h1\<triangleright>h0) \<Longrightarrow> False"
apply starr_interm
apply separata
done

lemma "\<not>(((A ** C) ** (B ** (E ** D))) h0) \<Longrightarrow> (h5,h4\<triangleright>h9) \<Longrightarrow> E h5 \<Longrightarrow> A h1 \<Longrightarrow> B h2 \<Longrightarrow> C h3 \<Longrightarrow> D h4 \<Longrightarrow> (h3,h4\<triangleright>h0)"
apply starr_interm
apply auto

sorry


lemma "(h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h1) \<and> (h5,h6\<triangleright>h4) \<and> (h7,h8\<triangleright>h5) \<and> (h9,h10\<triangleright>h2) \<and> (h11,h12\<triangleright>h10) \<and> (h13,h14\<triangleright>h12) \<Longrightarrow> 
h8 ## h14"
unfolding tern_rel_def
using sep_add_disjD sep_disj_addD sep_disj_addD1 sep_disj_addD2 
sep_add_commute sep_disj_commuteI by metis

(*
lemma "(h1,h2\<triangleright>h0) \<and> (h3,h4\<triangleright>h1) \<and> (h5,h6\<triangleright>h4) \<and> (h7,h8\<triangleright>h2) \<and> (h9,h10\<triangleright>h8) \<and> (h11,h12\<triangleright>h10) \<and> (h13,h14\<triangleright>h9) \<and>
(A h0) \<Longrightarrow> A (h3+h11+h5+h13+h6+h14+h7+h12)"
by (smt lspasl_a_der lspasl_e_der sep_splitD)*)

(*
section {* Below are some lemmas inspired by the free variable system for BBI. *}

lemma fv_id: "A h1 \<Longrightarrow> \<not>(A h2) \<Longrightarrow> (h1 = h2 \<Longrightarrow> False)"
by auto

lemma fv_empr: "\<not>(sep_empty h) \<Longrightarrow> (h = 0 \<Longrightarrow> False)"
by auto

ML {*

val h_typ = @{typ "'a"};;
val sep_typ = @{typ "'a \<Rightarrow> bool"};;
val sep_bop_typ = @{typ "'a \<Rightarrow> 'a \<Rightarrow> bool"}
val tern_typ = @{typ "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"};;
val quant_typ = @{typ "('a \<Rightarrow> bool) \<Rightarrow> bool"};;
val bin_bool_typ = @{typ "bool \<Rightarrow> bool \<Rightarrow> bool"};;

val emp_heap = @{term "0"};;
val null_heap = @{term "hnull"};;

val this_term = @{term "h1 = h2"};;

fun mk_eq_term t1 t2 = Const ("HOL.eq", sep_bop_typ) $ t1 $ t2;;

*}

method try_fv_id = (
simp?,
match premises in P:"A h1" and P':"\<not>(A h2)" for A h1 h2 \<Rightarrow>
  \<open>subgoal_tac "h1 = h2"\<close>,
simp_all?
)

method try_fv_empr = (
simp?,
match premises in P:"\<not>(sep_empty h)" for h \<Rightarrow>
  \<open>cases "h = 0"\<close>,
simp_all?
)
*)

end