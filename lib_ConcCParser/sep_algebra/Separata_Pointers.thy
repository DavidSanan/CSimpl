(*
 * Copyright 2017, NTU
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * Author: Zhe Hou.
 *)

theory Separata_Pointers
imports Main Separata_Advanced
begin

locale pointsto_algebra = heap_sep_algebra +
  fixes pointsto :: "'b \<Rightarrow> 'c list \<Rightarrow> 'a \<Rightarrow> bool" (infix "\<mapsto>" 40)
    
  assumes pointsto_inject: "\<lbrakk>(n \<mapsto> l) h1; (n \<mapsto> l) h2\<rbrakk> \<Longrightarrow> h1 = h2"  
begin

lemma lssl_l5: 
"Gamma \<and> h1 = h2 \<and> (n \<mapsto> l) h1 \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (n \<mapsto> l) h1 \<and> (n \<mapsto> l) h2 \<longrightarrow> Delta"
using local.pointsto_inject by blast

lemma lssl_l5_inv: 
"Gamma \<and> (n \<mapsto> l) h1 \<and> (n \<mapsto> l) h2 \<longrightarrow> Delta \<Longrightarrow> 
 Gamma \<and> h1 = h2 \<and> (n \<mapsto> l) h1 \<longrightarrow> Delta"
by auto
  
lemma lssl_l5_der: "(n \<mapsto> l) h1 \<Longrightarrow> (n \<mapsto> l) h2 \<Longrightarrow> h1 = h2"
by (simp add: local.pointsto_inject)  
  
end                                         
  
locale reynolds_algebra = pointsto_algebra +    
  assumes pointsto_no_emp: "\<not>((n \<mapsto> l) 0)" 
  assumes pointsto_no_larger_than_one: "\<lbrakk>(n \<mapsto> l) h; (h1,h2\<triangleright>h)\<rbrakk> \<Longrightarrow> (h1 = 0) \<or> (h2 = 0)"  
  assumes pointsto_addr_disj: "\<lbrakk>(n1 \<mapsto> l1) h1; (n2 \<mapsto> l2) h2; (h1,h2\<triangleright>h)\<rbrakk> \<Longrightarrow> \<not> (n1 = n2)"  
  assumes pointsto_unique: "\<lbrakk>(n1 \<mapsto> l1) h; (n2 \<mapsto> l2) h\<rbrakk> \<Longrightarrow> n1 = n2 \<and> l1 = l2"
    
  assumes pointsto_extend: "\<exists>n h1 h2. (h1,h\<triangleright>h2) \<and> (n \<mapsto> l) h1"  
begin

lemma lssl_l1: "Gamma \<and> (n \<mapsto> l) 0 \<longrightarrow> Delta"
by (simp add: local.pointsto_no_emp)

lemma lssl_l2: 
"\<lbrakk>Gamma \<and> (0,h0\<triangleright>h0) \<and> (n \<mapsto> l) h0 \<and> h1 = 0 \<and> h2 = h0 \<longrightarrow> Delta;
  Gamma \<and> (h0,0\<triangleright>h0) \<and> (n \<mapsto> l) h0 \<and> h2 = 0 \<and> h1 = h0 \<longrightarrow> Delta\<rbrakk> \<Longrightarrow>
  Gamma \<and> (h1,h2\<triangleright>h0) \<and> (n \<mapsto> l) h0 \<longrightarrow> Delta"
by (metis heap_sep_algebra_class.lspasl_eq_der2 heap_sep_algebra_class.lspasl_eq_eq pointsto_no_larger_than_one)

lemma lssl_l2_inv:
"Gamma \<and> (h1,h2\<triangleright>h0) \<and> (n \<mapsto> l) h0 \<longrightarrow> Delta \<Longrightarrow>
(Gamma \<and> (0,h0\<triangleright>h0) \<and> (n \<mapsto> l) h0 \<and> h1 = 0 \<and> h0 = h2 \<longrightarrow> Delta) \<or> 
(Gamma \<and> (h0,0\<triangleright>h0) \<and> (n \<mapsto> l) h0 \<and> h2 = 0 \<and> h0 = h1 \<longrightarrow> Delta)"
by blast

lemma lssl_l2_der: 
"(h1,h2\<triangleright>h0) \<Longrightarrow> (n \<mapsto> l) h0 \<Longrightarrow> (h1 = 0 \<and> h0 = h2) \<or> (h2 = 0 \<and> h0 = h1)"
by (metis lssl_l2)  
  
lemma lssl_l3: "Gamma \<and> (h1,h2\<triangleright>h0) \<and> (n\<mapsto>l1) h1 \<and> (n\<mapsto>l2) h2 \<longrightarrow> Delta"
using local.pointsto_addr_disj by blast

lemma lssl_l3_der:
"(h1,h2\<triangleright>h0) \<Longrightarrow> (n\<mapsto>l1) h1 \<Longrightarrow> (n\<mapsto>l2) h2 \<Longrightarrow> False"
using local.pointsto_addr_disj by blast
  
lemma lssl_l4: 
"Gamma \<and> (n1\<mapsto>l1) h \<and> n1 = n2 \<and> l1 = l2 \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (n1\<mapsto>l1) h \<and> (n2\<mapsto>l2) h \<longrightarrow> Delta"
using local.pointsto_unique by blast  

lemma lssl_l4_inv: 
"Gamma \<and> (n1\<mapsto>l1) h \<and> (n2\<mapsto>l2) h \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<and> (n1\<mapsto>l1) h \<and> n1 = n2 \<and> l1 = l2 \<longrightarrow> Delta"
by auto  

lemma lssl_l4_der:
"(n1\<mapsto>l1) h \<Longrightarrow> (n2\<mapsto>l2) h \<Longrightarrow> n1 = n2 \<and> l1 = l2"
by (simp add: local.pointsto_unique)     
  
lemma lssl_l6: 
"(\<exists>h1 h2 n. (Gamma \<and> (h1,h0\<triangleright>h2) \<and> (n\<mapsto>l) h1)) \<longrightarrow> Delta \<Longrightarrow>
 Gamma \<longrightarrow> Delta"
using local.pointsto_extend by blast  

lemma lssl_l6_inv: 
"Gamma \<longrightarrow> Delta \<Longrightarrow>
 (\<exists>h1 h2 n. (Gamma \<and> (h1,h0\<triangleright>h2) \<and> (n\<mapsto>l) h1)) \<longrightarrow> Delta"
by simp  

lemma lssl_l6_der: "\<exists>h1 h2 n. (h1,h0\<triangleright>h2) \<and> (n\<mapsto>l) h1"
using local.pointsto_extend by blast
  
end   
  
context reynolds_algebra  
begin  
text {* The following rule applications are for the |-> predicate. *}
  
method try_lssl_l1 = (
match premises in P[thin]:"(?n \<mapsto> ?l) (0)" \<Rightarrow>
  \<open>insert P, auto simp add: pointsto_no_emp\<close>  
)  

method try_lssl_l2 = (
match premises in P:"(h1,h2\<triangleright>h0)" and P':"(n \<mapsto> l) (h0)" for h1 h2 h0 n l \<Rightarrow>
  \<open>insert lssl_l2_der[OF P P'],auto\<close>,
simp_all?
)  

method try_lssl_l3 = (
match premises in P:"(h1,h2\<triangleright>?h0)" and P':"(n \<mapsto> ?l1) (h1)"
  and P'':"(n \<mapsto> ?l2) (h2)" for h1 h2 n \<Rightarrow>
  \<open>insert lssl_l3_der[OF P P' P'']\<close>,
auto?  
)

method try_lssl_l4 = (
match premises in P[thin]:"(n1\<mapsto>l1) (h)" for n1 l1 h \<Rightarrow>
  \<open>match premises in "(n1\<mapsto>l1) h" \<Rightarrow> \<open>fail\<close>
  \<bar>P':"(?n2\<mapsto>?l2) h" \<Rightarrow> \<open>insert lssl_l4_der[OF P P']\<close>\<close>,
simp?  
)

method try_lssl_l5 = (
match premises in P[thin]: "(n\<mapsto>l) (h1)" for n l h1 \<Rightarrow>
  \<open>match premises in "(n\<mapsto>l) h1" \<Rightarrow> \<open>fail\<close>
  \<bar>P':"(n\<mapsto>l) ?h" \<Rightarrow> \<open>insert lssl_l5_der[OF P P']\<close>\<close>,
simp?
)

text {* We don't implement the application of HE because it's too expensive. *}  
  
text {* The following is an alternative for reasoning about pointers. *}

method invert_pointer = (
(try_lssl_l1
|try_lssl_l3
|try_lssl_l4 
|try_lssl_l5  
|try_lspasl_empl 
|try_lspasl_iu
|try_lspasl_d
|try_lspasl_eq     
|try_lspasl_p
|try_lspasl_c
|try_lssl_l2  
|(magic_mp_tac,(drule magic_mp),auto?,prep?)    
|try_lspasl_starl
|try_lspasl_magicr  
|try_lspasl_starr_guided
|try_lspasl_magicl_guided)+,
auto?)    
  
method sepointer = 
(prep
 |(invert_pointer
  |try_lsfasl_boxl         
  |struct  
  |noninvert   
 )+
 |rare
)+  

method starpointer =
(prep
 |(invert_pointer            
  |(try_lspasl_starr_smart,(try_lspasl_starr,starr_solve_terns?)+) (* Tactics for solving *R formulae. *)   
  |try_lsfasl_boxl
  |struct
  |noninvert          
 )+ 
 |rare
)+

end
  
end  