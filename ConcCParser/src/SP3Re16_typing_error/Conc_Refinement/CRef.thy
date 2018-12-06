theory CRef
imports Main "../ConCSimpl/LocalRG_HoareDef"
begin
  
abbreviation \<tau>  where "\<tau> \<equiv> None"
  
inductive       
      "stepce"::"[('s,'p,'f,'e) body,'e option,('s,'p,'f,'e) config,('s,'p,'f,'e) config] \<Rightarrow> bool"
                                ("_\<turnstile>\<^sub>_ (_ \<rightarrow>/ _)" [81,81,81,81] 100)  
  for \<Gamma>::"('s,'p,'f,'e) body"
where

  Basicc: "\<Gamma>\<turnstile>\<^sub>e(Basic f e,Normal s) \<rightarrow> (Skip,Normal (f s))"

| Specc: "(s,t) \<in> r \<Longrightarrow> \<Gamma>\<turnstile>\<^sub>e(Spec r e,Normal s) \<rightarrow> (Skip,Normal t)"
| SpecStuckc: "\<forall>t. (s,t) \<notin> r \<Longrightarrow> \<Gamma>\<turnstile>\<^sub>e(Spec r e,Normal s) \<rightarrow> (Skip,Stuck)"

| Guardc: "s\<in>g \<Longrightarrow> \<Gamma>\<turnstile>\<^sub>\<tau>(Guard f g c,Normal s) \<rightarrow> (c,Normal s)"
  
| GuardFaultc: "s\<notin>g \<Longrightarrow> \<Gamma>\<turnstile>\<^sub>\<tau>(Guard f g c,Normal s) \<rightarrow> (Skip,Fault f)"


| Seqc: "\<Gamma>\<turnstile>\<^sub>e(c\<^sub>1,s) \<rightarrow> (c\<^sub>1',s')
        \<Longrightarrow> 
        \<Gamma>\<turnstile>\<^sub>e(Seq c\<^sub>1 c\<^sub>2,s) \<rightarrow> (Seq c\<^sub>1' c\<^sub>2, s')"
| SeqSkipc: "\<Gamma>\<turnstile>\<^sub>\<tau>(Seq Skip c\<^sub>2,s) \<rightarrow> (c\<^sub>2, s)"
| SeqThrowc: "\<Gamma>\<turnstile>\<^sub>\<tau>(Seq Throw c\<^sub>2,Normal s) \<rightarrow> (Throw, Normal s)"

| CondTruec:  "s\<in>b \<Longrightarrow> \<Gamma>\<turnstile>\<^sub>\<tau>(Cond b c\<^sub>1 c\<^sub>2,Normal s) \<rightarrow> (c\<^sub>1,Normal s)"
| CondFalsec: "s\<notin>b \<Longrightarrow> \<Gamma>\<turnstile>\<^sub>\<tau>(Cond b c\<^sub>1 c\<^sub>2,Normal s) \<rightarrow> (c\<^sub>2,Normal s)"

| WhileTruec: "\<lbrakk>s\<in>b\<rbrakk> 
              \<Longrightarrow> 
              \<Gamma>\<turnstile>\<^sub>\<tau>(While b c,Normal s) \<rightarrow> (Seq c (While b c),Normal s)"

| WhileFalsec: "\<lbrakk>s\<notin>b\<rbrakk> 
               \<Longrightarrow> 
               \<Gamma>\<turnstile>\<^sub>\<tau>(While b c,Normal s) \<rightarrow> (Skip,Normal s)"


| Awaitc:  "\<lbrakk>s\<in>b; \<Gamma>1=\<Gamma>\<^sub>\<not>\<^sub>a ; \<Gamma>1\<turnstile>\<langle>ca1,Normal s\<rangle> \<Rightarrow> t; 
             \<not>(\<exists>t'. t = Abrupt t')\<rbrakk> \<Longrightarrow> 
            \<Gamma>\<turnstile>\<^sub>e(Await b ca1 e,Normal s) \<rightarrow> (Skip,t)"

| AwaitAbruptc: "\<lbrakk>s\<in>b; \<Gamma>1=\<Gamma>\<^sub>\<not>\<^sub>a ; \<Gamma>1\<turnstile>\<langle>ca1,Normal s\<rangle> \<Rightarrow> t; 
                  t = Abrupt t'\<rbrakk> \<Longrightarrow> 
                 \<Gamma>\<turnstile>\<^sub>e(Await b ca1 e,Normal s) \<rightarrow> (Throw,Normal t')"

| Callc: "\<Gamma> p = Some bdy \<Longrightarrow>
         \<Gamma>\<turnstile>\<^sub>\<tau>(Call p,Normal s) \<rightarrow> (bdy,Normal s)"

| CallUndefinedc: "\<Gamma> p=None \<Longrightarrow>
         \<Gamma>\<turnstile>\<^sub>\<tau>(Call p,Normal s) \<rightarrow> (Skip,Stuck)"

| DynComc: "\<Gamma>\<turnstile>\<^sub>\<tau>(DynCom c,Normal s) \<rightarrow> (c s,Normal s)"

| Catchc: "\<lbrakk>\<Gamma>\<turnstile>\<^sub>e(c\<^sub>1,s) \<rightarrow> (c\<^sub>1',s')\<rbrakk>
          \<Longrightarrow>
          \<Gamma>\<turnstile>\<^sub>e(Catch c\<^sub>1 c\<^sub>2,s) \<rightarrow> (Catch c\<^sub>1' c\<^sub>2,s')"

| CatchThrowc: "\<Gamma>\<turnstile>\<^sub>\<tau>(Catch Throw c\<^sub>2,Normal s) \<rightarrow> (c\<^sub>2,Normal s)"
| CatchSkipc: "\<Gamma>\<turnstile>\<^sub>\<tau>(Catch Skip c\<^sub>2,s) \<rightarrow> (Skip,s)"

| FaultPropc:  "\<lbrakk>c\<noteq>Skip; redex c = c\<rbrakk> \<Longrightarrow> \<Gamma>\<turnstile>\<^sub>\<tau>(c,Fault f) \<rightarrow> (Skip,Fault f)"
| StuckPropc:  "\<lbrakk>c\<noteq>Skip; redex c = c\<rbrakk> \<Longrightarrow> \<Gamma>\<turnstile>\<^sub>\<tau>(c,Stuck) \<rightarrow> (Skip,Stuck)"
| AbruptPropc: "\<lbrakk>c\<noteq>Skip; redex c = c\<rbrakk> \<Longrightarrow> \<Gamma>\<turnstile>\<^sub>\<tau>(c,Abrupt f) \<rightarrow> (Skip,Abrupt f)"
  
          
  
lemmas stepce_induct = stepce.induct [of _ _ "(c,s)" "(c',s')", split_format (complete), case_names
Basicc Specc SpecStuckc Guardc GuardFaultc Seqc SeqSkipc SeqThrowc CondTruec CondFalsec
WhileTruec WhileFalsec Awaitc AwaitAbruptc Callc CallUndefinedc DynComc Catchc CatchThrowc CatchSkipc
FaultPropc StuckPropc AbruptPropc, induct set]  

inductive_cases stepc_elim_cases:
"\<Gamma>\<turnstile>\<^sub>a(Basic f e,Normal s) \<rightarrow> (Skip,Normal (f s))"
"\<Gamma>\<turnstile>\<^sub>a(Spec r e,Normal s) \<rightarrow> (Skip,Normal t)"
"\<Gamma>\<turnstile>\<^sub>a(Spec r e,Normal s) \<rightarrow> (Skip,Stuck)"
"\<Gamma>\<turnstile>\<^sub>e(Guard f g c,Normal s) \<rightarrow> (c,Normal s)"
"\<Gamma>\<turnstile>\<^sub>e(Guard f g c,Normal s) \<rightarrow> (Skip,Fault f)"
"\<Gamma>\<turnstile>\<^sub>a(Seq c\<^sub>1 c\<^sub>2,s) \<rightarrow> (Seq c\<^sub>1' c\<^sub>2, s')"
"\<Gamma>\<turnstile>\<^sub>e(Seq Skip c\<^sub>2,s) \<rightarrow> (c\<^sub>2, s)"
"\<Gamma>\<turnstile>\<^sub>e(Seq Throw c\<^sub>2,Normal s) \<rightarrow> (Throw, Normal s)"
"\<Gamma>\<turnstile>\<^sub>e(Cond b c\<^sub>1 c\<^sub>2,Normal s) \<rightarrow> (c\<^sub>1,Normal s)"
"\<Gamma>\<turnstile>\<^sub>e(Cond b c\<^sub>1 c\<^sub>2,Normal s) \<rightarrow> (c\<^sub>2,Normal s)"
"\<Gamma>\<turnstile>\<^sub>e(While b c,Normal s) \<rightarrow> (Seq c (While b c),Normal s)"
"\<Gamma>\<turnstile>\<^sub>e(While b c,Normal s) \<rightarrow> (Skip,Normal s)"
"\<Gamma>\<turnstile>\<^sub>a(Await b ca1 e,Normal s) \<rightarrow> (Skip,t)"
"\<Gamma>\<turnstile>\<^sub>a(Await b ca1 e,Normal s) \<rightarrow> (Throw,Normal t')"
"\<Gamma>\<turnstile>\<^sub>e(Call p,Normal s) \<rightarrow> (bdy,Normal s)"
"\<Gamma>\<turnstile>\<^sub>e(Call p,Normal s) \<rightarrow> (Skip,Stuck)"
"\<Gamma>\<turnstile>\<^sub>e(DynCom c,Normal s) \<rightarrow> (c s,Normal s)"
"\<Gamma>\<turnstile>\<^sub>a(Catch c\<^sub>1 c\<^sub>2,s) \<rightarrow> (Catch c\<^sub>1' c\<^sub>2,s')"
"\<Gamma>\<turnstile>\<^sub>e(Catch Throw c\<^sub>2,Normal s) \<rightarrow> (c\<^sub>2,Normal s)"
"\<Gamma>\<turnstile>\<^sub>e(Catch Skip c\<^sub>2,s) \<rightarrow> (Skip,s)"
"\<Gamma>\<turnstile>\<^sub>e(c,Fault f) \<rightarrow> (Skip,Fault f)"
"\<Gamma>\<turnstile>\<^sub>e(c,Stuck) \<rightarrow> (Skip,Stuck)"
"\<Gamma>\<turnstile>\<^sub>e(c,Abrupt f) \<rightarrow> (Skip,Abrupt f)"

lemma stepce_stepc:
  "\<Gamma>\<turnstile>\<^sub>e (c,s) \<rightarrow> (c',s') \<Longrightarrow> \<Gamma>\<turnstile>\<^sub>c (c,s) \<rightarrow> (c',s')"
proof (induct rule: stepce_induct) 
qed (fastforce intro:stepc.intros)+
  
lemma stepc_stepce:
  "\<Gamma>\<turnstile>\<^sub>c (c,s) \<rightarrow> (c',s') \<Longrightarrow>  \<exists>e. \<Gamma>\<turnstile>\<^sub>e (c,s) \<rightarrow> (c',s')"
proof (induct rule: stepc_induct)  
qed(fastforce intro:stepce.intros)+
  
lemma stepc_stepce_unique:
  "\<Gamma>\<turnstile>\<^sub>c (c,s) \<rightarrow> (c',s') \<Longrightarrow>  \<exists>!e. \<Gamma>\<turnstile>\<^sub>e (c,s) \<rightarrow> (c',s')"
proof (induct rule: stepc_induct)
qed (fastforce intro: stepce.intros elim: stepc_elim_cases)+
    
  
abbreviation 
 "stepce_rtrancl" :: "[('s,'p,'f,'e) body,'e option,('s,'p,'f,'e) config,('s,'p,'f,'e) config] \<Rightarrow> bool"
                                ("_\<turnstile>\<^sub>_ (_ \<rightarrow>\<^sup>*/ _)" [81,81,81,81] 100)
 where                                
  "\<Gamma>\<turnstile>\<^sub>e cf0 \<rightarrow>\<^sup>* cf1 \<equiv> ((CONST stepce \<Gamma> e))\<^sup>*\<^sup>*  cf0 cf1" 
  
abbreviation 
 "stepce_tau_rtrancl" :: "[('s,'p,'f,'e) body,('s,'p,'f,'e) config,('s,'p,'f,'e) config] \<Rightarrow> bool"
                                ("_\<turnstile>\<^sub>\<tau> (_ \<rightarrow>\<^sup>*/ _)" [81,81,81] 100)
where                                
  "\<Gamma>\<turnstile>\<^sub>\<tau> cf0 \<rightarrow>\<^sup>* cf1 \<equiv> ((CONST stepce \<Gamma> None))\<^sup>*\<^sup>*  cf0 cf1"
  
  abbreviation 
 "stepce_ev_rtrancl" :: "[('s,'p,'f,'e) body,'e, ('s,'p,'f,'e) config,('s,'p,'f,'e) config] \<Rightarrow> bool"
                                ("_\<turnstile>\<^sub>_ (_ \<rightarrow>\<^sup>+/ _)" [81,81,81,81] 100)
where                                
  "\<Gamma>\<turnstile>\<^sub>e cf0 \<rightarrow>\<^sup>+ cf1 \<equiv> \<exists>cf' cf''. \<Gamma>\<turnstile>\<^sub>\<tau> cf0 \<rightarrow>\<^sup>* cf' \<and>  
                               (\<exists>a. a = Some e \<and> \<Gamma>\<turnstile>\<^sub>a cf' \<rightarrow> cf'') \<and> 
                                \<Gamma>\<turnstile>\<^sub>\<tau> cf' \<rightarrow>\<^sup>* cf''"
  (* "\<Gamma>\<turnstile>\<^sub>c cf0 \<rightarrow>\<^sup>* cf1 \<equiv> (CONST ((stepc \<Gamma>) \<union> (step_e \<Gamma>)))\<^sup>*\<^sup>* cf0 cf1" *)

  
type_synonym ('s,'f,'s1,'f1) inv = "('s,'f) xstate \<times> ('s1,'f1) xstate"

definition related_transitions::"('s,'f) tran set \<Rightarrow> ('s1,'f1) tran set \<Rightarrow> 
                                 (('s,'f,'s1,'f1) inv) set \<Rightarrow> (('s,'f) tran \<times> ('s1,'f1) tran) set"
 ("(_, _)\<^sub>_")
where
"related_transitions R R' \<alpha> \<equiv> {((\<sigma>,\<sigma>'),(\<Sigma>,\<Sigma>')). (\<sigma>,\<sigma>')\<in>R \<and> (\<Sigma>,\<Sigma>')\<in>R' \<and> (\<sigma>,\<Sigma>)\<in>\<alpha> \<and> (\<sigma>',\<Sigma>')\<in>\<alpha>}"

definition cons :: 
  "(('s,'f) tran set) \<Rightarrow>   
     (('s,'p,'f,'e) confs) set" where
  "cons \<equiv> \<lambda>(rely). 
             {c. (\<forall>i. Suc i<length (snd c) \<longrightarrow> 
                 (fst c)\<turnstile>\<^sub>c((snd c)!i)  \<rightarrow>\<^sub>e ((snd c)!(Suc i)) \<longrightarrow>                  
                   (snd((snd c)!i), snd((snd c)!(Suc i))) \<in>  rely)}"

definition comp :: 
  "(('s,'f) tran set) \<Rightarrow>   
     (('s,'p,'f,'e) confs) set" where
  "comp \<equiv> \<lambda>(guard). 
             {c. (\<forall>i. Suc i<length (snd c) \<longrightarrow> 
                 (fst c)\<turnstile>\<^sub>c((snd c)!i)  \<rightarrow> ((snd c)!(Suc i)) \<longrightarrow>                  
                   (snd((snd c)!i), snd((snd c)!(Suc i))) \<in>  guard)}"

definition state_list :: " (('s,'p,'f,'e) confs) set \<Rightarrow> (('s,'f) xstate list) set"
where
"state_list s \<equiv> (\<lambda>s. (map (\<lambda>i. snd i)) (snd s)) ` s"

definition change_list:: "(('s,'f,'s1,'f1) inv) set => (('s,'f) xstate list)  \<Rightarrow> (('s1,'f1) xstate list) set"
where
"change_list \<alpha> l \<equiv> {l1. length l1 = length l \<and> (\<forall>i<length l1. l1!i \<in>(\<alpha> `` {l!i}))}
"

(* definition change_list1:: "(('s,'f,'s1,'f1) inv) set => (('s,'f) xstate list)  \<Rightarrow> (('s1,'f1) xstate list) set"
where
"change_list1 \<alpha> l \<equiv> {l1. (\<forall>i< length l1. (l1!i \<in> (map (\<lambda>s. \<alpha> `` {s}) l)!i))}
" *)

definition image_l :: "(('s,'f,'s1,'f1) inv) set => (('s,'f) xstate list) set \<Rightarrow> (('s1,'f1) xstate list) set"
where
"image_l \<alpha> s \<equiv> \<Union> ((\<lambda>s. change_list \<alpha> s)  ` s)"

definition CompRef::"('s,'p,'f,'e) body \<Rightarrow> ('s,'p,'f,'e) com \<Rightarrow> ('s,'f) tran set \<Rightarrow> (('s,'f,'s1,'f1) inv) set \<Rightarrow>
                      ('s1,'p1,'f1,'e) body \<Rightarrow> ('s1,'p1,'f1,'e) com \<Rightarrow> ('s1,'f1) tran set \<Rightarrow> bool"
                    (" '(_,_') _ \<sqsubseteq>\<^sub>_ '(_,_') _" [81,81,81,81,81,81,81] 100)
where
" CompRef \<Gamma>\<^sub>A A  R\<^sub>A \<alpha> \<Gamma>\<^sub>B B R\<^sub>B \<equiv> 
  \<forall>s. state_list ((\<Union> ((cp \<Gamma>\<^sub>B B) ` (\<alpha> `` {s}))) \<inter> cons R\<^sub>B) \<subseteq> image_l \<alpha> (state_list (cp \<Gamma>\<^sub>A A s \<inter> cons R\<^sub>A))
"


lemma "(\<Gamma>\<^sub>A,A) R\<^sub>A \<sqsubseteq>\<^sub>\<alpha> (\<Gamma>\<^sub>B,B) R\<^sub>B =(\<Gamma>\<^sub>A,A) R\<^sub>A  \<sqsubseteq>\<^sub>\<alpha> (\<Gamma>\<^sub>B,B) R\<^sub>B"
by auto
end
