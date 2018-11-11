theory Sep_Domains
imports Main Separation_Algebra_Base
begin
locale dom_sep_algebra =  
  fixes domain::"'a::sep_algebra \<Rightarrow> string set"  
  fixes vals :: "'a \<Rightarrow> (string \<Rightarrow> 'b option)"
  fixes empty:: "'a \<Rightarrow> (string \<Rightarrow> bool option)"
  fixes set :: "'a \<Rightarrow> string \<Rightarrow> 'b option  \<Rightarrow> 'a"
  fixes state :: "(string \<Rightarrow> 'b option) \<Rightarrow> 'a"
   
  (* assumes sep_domain_in_universe:"sep_domain s \<subseteq> sep_universe s"
     assumes sep_domain_iff:"\<forall>x. x\<in>sep_domain s \<longleftrightarrow> (sep_in_dom s x)"
     assumes sep_domain_sep:"(sep_domain s \<inter> sep_domain s' = bot) \<longleftrightarrow> s##s'"
     assumes sep_domain_union: "(s' \<uplus>\<^sub>s s'') \<longleftrightarrow> (sep_domain s' \<union> sep_domain s'' = domain s)" *)
  assumes state_val: "state (vals s) = s" and
          mod_vals:"(vals a)(x :=  Some y) = vals (set a x (Some y))" and
          (* mod_vals_empty:"\<forall>x. (vals a)(x:= Some 0) = vals a" and
          mod_vals_none:"\<forall>x. (vals a)(x:= None) = vals a" and *)
          sep_domain_not_none: "(x \<in> domain a) = (vals a x \<noteq> None)" and
          vals_empty_some: "(vals s x = Some v) \<longleftrightarrow> (empty s x = Some b)"
begin
 (* definition sep_dom::"'a \<Rightarrow> string set"
  where "sep_dom a \<equiv> {s. s\<in>domain a \<and> (\<exists>y. vals a s =Some y \<and> y\<noteq>0)}"
                              
  lemma dom_not_empty:"(x \<in> sep_dom a) = (\<exists>y. vals a x =Some y \<and> y\<noteq>0)"
    unfolding  sep_dom_def using domI domIff mem_Collect_eq sep_domain_not_none by auto 
  
  lemma dom_not_none:"(x \<in> sep_dom a) \<Longrightarrow> (vals a x \<noteq> None)"
    using dom_not_empty by auto

  lemma dom_in_sep_domain:"sep_dom a \<subseteq> domain a"
    unfolding sep_dom_def by auto

  lemma not_in_dom_empty:"\<forall>x\<in>domain a. (x\<notin>sep_dom a) = (vals a x = Some 0)"
    unfolding  sep_dom_def using domI domIff mem_Collect_eq sep_domain_not_none by auto *)

definition sep_dom::"'a \<Rightarrow> string set"
  where "sep_dom a \<equiv> {s. s\<in>domain a \<and>  empty a s = (Some False)}"
                              
  lemma dom_not_empty:"(x \<in> sep_dom a) = (\<exists>y. vals a x =Some y \<and> empty a x = (Some False))"
    unfolding  sep_dom_def using domI domIff mem_Collect_eq sep_domain_not_none by auto 
  
  lemma dom_not_none:"(x \<in> sep_dom a) \<Longrightarrow> (vals a x \<noteq> None)"
    using dom_not_empty by auto

  lemma dom_in_sep_domain:"sep_dom a \<subseteq> domain a"
    unfolding sep_dom_def by auto
  
  lemma empty_vals1:"(empty s x = Some y) \<Longrightarrow> \<exists>y. vals s x = Some y"
  using vals_empty_some by fastforce
  
  lemma vals_empty1: "vals s x = Some y \<Longrightarrow> \<exists>y. empty s x = Some y"
  using vals_empty_some by fastforce

  lemma empty_vals2:"(empty s x = None) \<Longrightarrow> vals s x = None"
  using vals_empty_some empty_vals1 by fastforce
  
  lemma vals_empty2: "vals s x = None \<Longrightarrow> empty s x = None"
  using empty_vals1 by fastforce

  lemma not_empty: "(vals s x = None) = (empty s x = None)"
  proof auto
  {assume a0:"vals s x = None"
   show "empty s x = None" 
   using a0 empty_vals1 by fastforce
  }
  next
  {assume a0: "empty s x = None"
   show "vals s x = None"
   using a0 vals_empty1 by fastforce
  } 
  qed
   
  lemma not_in_dom_empty:"\<forall>x\<in>domain a. (x\<notin>sep_dom a) = ((\<exists>y. vals a x = Some y) \<and> empty a x = (Some True))"
  unfolding  sep_dom_def using domI domIff mem_Collect_eq sep_domain_not_none  not_empty empty_vals1
  by auto 
    
end
end


