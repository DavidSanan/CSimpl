(*
Created by Yongwang Zhao (zhaoyw@buaa.edu.cn)
and School of Computer Science & Engineering, Beihang University, China
*)

section \<open>Integrating the CSimpl language into Picore\<close>

theory picore_CSimpl
imports "CSimpl.LocalRG_HoareDef" "PiCore.PiCore_RG_Invariant"
begin

type_synonym ('s,'p,'f,'e) configI = "('s,'p,'f,'e)com \<times> ('s,'f) xstate"

type_synonym ('s,'p,'f,'e) confsI = "(('s,'p,'f,'e) configI) list"

type_synonym ('s,'p,'f,'e) Env = "('s,'p,'f,'e) body \<times> ('s,'p,'f,'e) sextuple set"

type_synonym ('s,'p,'f,'e) confs' =  "('s,'p,'f,'e) Env \<times>(('s,'p,'f,'e) config) list"

(*
locale PicoreCSimpl = 
fixes Env :: "('s,'p,'f,'e) Env"
assumes proc_sat: "\<forall>(c,p,R,G,q,a)\<in> snd Env. fst Env \<Turnstile>\<^bsub>/{}\<^esub> (Call c) sat [p, R, G, q,a]"
begin
*)

definition ptranI :: "('s,'p,'f,'e) Env \<Rightarrow> (('s,'p,'f,'e) configI \<times> ('s,'p,'f,'e) configI) set"
where "ptranI \<Psi> \<equiv> {(P,Q). fst \<Psi> \<turnstile>\<^sub>c P \<rightarrow> Q}"

definition ptranI' :: "('s,'p,'f,'e) Env \<Rightarrow> ('s,'p,'f,'e) configI \<Rightarrow> ('s,'p,'f,'e) configI \<Rightarrow> bool"   
("_ \<turnstile>\<^sub>c\<^sub>I _ \<rightarrow> _" [81,81] 80)
where "\<Psi> \<turnstile>\<^sub>c\<^sub>I P \<rightarrow> Q \<equiv> (P,Q) \<in> ptranI \<Psi>"

lemma none_no_tranI': "((Q, s),(P,t)) \<in> ptranI \<Psi> \<Longrightarrow> Q \<noteq> Skip"
  apply (simp add:ptranI_def) apply(rule stepc.cases)
  by simp+

lemma none_no_tranI: "((Skip, s),(P,t)) \<notin> ptranI \<Psi>" 
  using none_no_tranI' by fast

lemma ptran_neq': "((P, s),(Q,t)) \<in> ptranI \<Psi> \<Longrightarrow> P \<noteq> Q"
  apply (simp add:ptranI_def) 
  apply(rule stepc.cases) apply simp
    apply(rule stepc.cases) apply simp+
      using mod_env_not_component apply blast 
      apply simp+
      using step_change_p_or_eq_s apply blast
      apply (simp add: step_change_p_or_eq_s) 
      apply simp+
done

lemma ptran_neqI: "((P, s),(P,t)) \<notin> ptranI \<Psi>"
  using ptran_neq' by fast

inductive petranI :: "('s,'p,'f,'e) Env \<Rightarrow> ('s,'p,'f,'e) configI \<Rightarrow> ('s,'p,'f,'e) configI \<Rightarrow> bool"
          ("_\<turnstile>\<^sub>c\<^sub>I (_ \<rightarrow>\<^sub>e/ _)" [81,81,81] 100)  
for \<Psi> :: "('s,'p,'f,'e) Env"
where petranI_nor: "\<Psi> \<turnstile>\<^sub>c\<^sub>I (P,s) \<rightarrow>\<^sub>e (P,t)"

lemma petran_simpsI:
    "\<Psi> \<turnstile>\<^sub>c\<^sub>I (a, b) \<rightarrow>\<^sub>e (c, d) \<Longrightarrow> a = c"
apply(rule petranI.cases) apply simp+
(*apply(rule step_e.cases) apply simp+*)
done

(* inductive_set cpts_p :: "'s imp_pconfs set"
where
  CptsPOne: "[(P,s)] \<in> cpts_p"
| CptsPEnv: "(P, t)#xs \<in> cpts_p \<Longrightarrow> (P,s)#(P,t)#xs \<in> cpts_p"
| CptsPComp: "\<lbrakk>(P,s) -impc\<rightarrow> (Q,t); (Q, t)#xs \<in> cpts_p\<rbrakk> \<Longrightarrow> (P,s)#(Q,t)#xs \<in> cpts_p" *)
(* inductive_set cptn :: "(('s,'p,'f,'e) confs) set"
where
  CptnOne: " (\<Psi>, [(P,s)]) \<in> cptn"
| CptnEnv: "\<lbrakk>\<Psi>\<turnstile>\<^sub>c(P,s) \<rightarrow>\<^sub>e (P,t); (\<Psi>,(P, t)#xs) \<in> cptn \<rbrakk> \<Longrightarrow>
             (\<Psi>,(P,s)#(P,t)#xs) \<in> cptn"
| CptnComp: "\<lbrakk>\<Psi>\<turnstile>\<^sub>c(P,s) \<rightarrow> (Q,t); (\<Psi>,(Q, t)#xs) \<in> cptn \<rbrakk> \<Longrightarrow> 
              (\<Psi>,(P,s)#(Q,t)#xs) \<in> cptn" *)
inductive_set cptn' :: "(('s,'p,'f,'e) confs') set"
where
  CptnOne': " (\<Psi>, [(P,s)]) \<in> cptn'"
| CptnEnv': "(\<Psi>,(P, t)#xs) \<in> cptn' \<Longrightarrow> (\<Psi>,(P,s)#(P,t)#xs) \<in> cptn'"
| CptnComp': "\<lbrakk>\<Psi>\<turnstile>\<^sub>c\<^sub>I(P,s) \<rightarrow> (Q,t); (\<Psi>,(Q, t)#xs) \<in> cptn' \<rbrakk> \<Longrightarrow> 
              (\<Psi>,(P,s)#(Q,t)#xs) \<in> cptn'"

lemma tl_in_cptn': "\<lbrakk> (\<Psi>,a#xs) \<in>cptn'; xs\<noteq>[] \<rbrakk> \<Longrightarrow> (\<Psi>,xs)\<in>cptn'"
  by (force elim: cptn'.cases)

lemma ab_cptn'_c_or_eq: "(\<Psi>,a#b#l) \<in> cptn' \<Longrightarrow> \<Psi>\<turnstile>\<^sub>c\<^sub>I a \<rightarrow> b \<or> fst a = fst b"
  by (force elim: cptn'.cases)

lemma cptn_not_empty': "(\<Psi>,l) \<in> cptn \<Longrightarrow> l \<noteq> []"
  by(force elim:cptn.cases)

lemma cptn'_not_empty': "(\<Psi>,l) \<in> cptn' \<Longrightarrow> l \<noteq> []"
  by(force elim:cptn'.cases)


lemma cptn_in_cptn'_h: "((fst \<Psi>, l) \<in> cptn \<Longrightarrow> (\<Psi>, l) \<in> cptn') \<Longrightarrow> (fst \<Psi>, a # l) \<in> cptn \<Longrightarrow> (\<Psi>, a # l) \<in> cptn'"
apply(rule cptn.cases[of "fst \<Psi>" "a#l"])
  apply simp
  using CptnOne' apply fast
  using CptnEnv' apply fast
  using CptnComp' apply(simp add:ptranI'_def ptranI_def) apply fast
done

lemma cptn_in_cptn': "(fst \<Psi>,l) \<in> cptn \<Longrightarrow> (\<Psi>,l) \<in> cptn'"
apply(induct l) using cptn_not_empty' apply fast
using cptn_in_cptn'_h apply fast
done

definition cpts_pI :: "('s,'p,'f,'e) Env \<Rightarrow> (('s,'p,'f,'e) confsI) set"
where "cpts_pI \<Psi> \<equiv> {l. \<exists>l'. (\<Psi>,l') \<in> cptn' \<and> l = l'}"

(* assumes cpts_of_p_def: "cpts_of_p \<Psi> P s \<equiv> {l. l!0=(P,s) \<and> l \<in> cpts_p \<Psi>}"  *)
(* definition cp :: "('s,'p,'f,'e) body \<Rightarrow> ('s,'p,'f,'e) com \<Rightarrow> 
                  ('s,'f) xstate \<Rightarrow> (('s,'p,'f,'e) confs) set" where
  "cp \<Psi> P s \<equiv> {(\<Psi>1,l). l!0=(P,s) \<and> (\<Psi>,l) \<in> cptn \<and> \<Psi>1=\<Psi>}"  *)
definition cpts_of_pI :: "('s,'p,'f,'e) Env \<Rightarrow> (('s,'p,'f,'e) com) \<Rightarrow> ('s,'f) xstate \<Rightarrow> (('s,'p,'f,'e) confsI) set" where
  "cpts_of_pI \<Psi> P s \<equiv>  {l. l!0=(P,s) \<and> l \<in> cpts_pI \<Psi>}" 

lemma cptn_in_cpts_pI: "(\<Psi>,l') \<in> cptn' \<and> l = l'
      \<Longrightarrow> l \<in> cpts_pI \<Psi>"
by (simp add:cpts_pI_def)


lemma cptn_not_emptyI:"[] \<notin> cpts_pI \<Psi>" 
  apply(simp add:cpts_pI_def) apply(force elim:cptn'.cases)
done

lemma cpts_of_pI_emptyI: "l \<in> cpts_of_pI \<Psi> P s \<Longrightarrow> l \<noteq> []"
  apply(simp add:cpts_of_pI_def) using cptn_not_emptyI by fast

(*
lemma cpts_of_p_defI: "cpts_of_pI \<Psi> P s \<equiv> {l. l!0=(P,s) \<and> l \<in> cpts_pI \<Psi>}" 
  by(simp add:cpts_of_pI_def)
*)
lemma cpts_of_p_defI: "l!0=(P,s) \<and> l \<in> cpts_pI \<Psi> \<Longrightarrow> l \<in> cpts_of_pI \<Psi> P s" 
  by(simp add:cpts_of_pI_def)

lemma cpts_p_simpsI:
    "((\<exists>P s. aa = [(P, s)]) \<or>
     (\<exists>P t xs s. aa = (P, s) # (P, t) # xs \<and> (P, t) # xs \<in> cpts_pI \<Psi>) \<or>
     (\<exists>P s Q t xs. aa = (P, s) # (Q, t) # xs \<and> \<Psi> \<turnstile>\<^sub>c\<^sub>I (P, s) \<rightarrow> (Q, t) \<and> (Q, t) # xs \<in> cpts_pI \<Psi>)) \<Longrightarrow> (aa \<in> cpts_pI \<Psi>)"
apply(simp add:cpts_pI_def)
using cptn'.simps by fast


(* inductive
lrghoare :: "[('s,'p,'f,'e) body,
             ('s,'p,'f,'e) sextuple set,
              'f set,
              ('s,'p,'f,'e) com,  
              ('s set),  
              (('s,'f) tran) set, (('s,'f) tran) set,
              's set,
               's set] \<Rightarrow> bool"
    ("_,_ \<turnstile>\<^bsub>'/_\<^esub> _ sat [_, _, _, _,_]" [61,61,60,60,0,0,0,0] 45) *)
(* \<Psi> \<Turnstile>\<^bsub>/F\<^esub> Pr sat [p, R, G, q,a] *)
(* lemma localRG_sound: "\<Psi>,\<Theta> \<turnstile>\<^bsub>/F\<^esub> c sat [p, R, G, q,a] \<Longrightarrow> \<Psi>,\<Theta> \<Turnstile>\<^bsub>/F\<^esub> c sat [p, R, G, q,a]" *)
definition rghoare_pI :: "('s,'p,'f,'e) Env \<Rightarrow> [('s,'p,'f,'e)com, ('s,'f) xstate set, (('s,'f) xstate \<times> ('s,'f) xstate) set, 
                            (('s,'f) xstate \<times> ('s,'f) xstate) set, ('s,'f) xstate set] \<Rightarrow> bool"
("_ \<turnstile>\<^sub>I _ sat\<^sub>p [_, _, _, _]" [60,0,0,0,0] 45)
where "rghoare_pI \<Psi> c p R G q 
  \<equiv> (p \<subseteq> Normal ` UNIV) \<and> (q \<subseteq> Normal ` UNIV) 
    \<and> (\<forall>(c,p,R,G,q,a)\<in> snd \<Psi>. fst \<Psi> \<Turnstile>\<^bsub>/{}\<^esub> (Call c) sat [p, R, G, q,a])
    \<and> (fst \<Psi>,snd \<Psi> \<turnstile>\<^bsub>/{}\<^esub> c sat [{s. Normal s \<in> p}, R, G, {s. Normal s \<in> q}, UNIV]) (* this is the hoare rule in CSimpl *)
    \<and> (\<forall>(s,t)\<in>R. s \<notin> Normal ` UNIV \<longrightarrow> s = t)"

(* definition assum :: 
  "('s set \<times> ('s,'f) tran set) \<Rightarrow> (('s,'p,'f,'e) confs) set" where
  "assum \<equiv> \<lambda>(pre, rely). 
             {c. snd((snd c)!0) \<in> Normal ` pre \<and> 
                 (\<forall>i. Suc i<length (snd c) \<longrightarrow> 
                 (fst c)\<turnstile>\<^sub>c((snd c)!i)  \<rightarrow>\<^sub>e ((snd c)!(Suc i)) \<longrightarrow>                  
                   (snd((snd c)!i), snd((snd c)!(Suc i))) \<in>  rely)}" *)
(* assume_p_def: "assume_p \<Psi> \<equiv> \<lambda>(pre, rely). {c. gets_p (c!0) \<in> pre \<and> (\<forall>i. Suc i<length c \<longrightarrow> 
               \<Psi> \<turnstile> c!i -pe\<rightarrow> c!(Suc i) \<longrightarrow> (gets_p (c!i), gets_p (c!Suc i)) \<in> rely)}" *)
definition assume_pI :: "('s,'p,'f,'e) Env \<Rightarrow> (('s,'f) xstate set \<times> (('s,'f) xstate \<times> ('s,'f) xstate) set)
                           \<Rightarrow> (('s,'p,'f,'e) confsI) set" 
where "assume_pI \<Psi> \<equiv> 
  \<lambda>(pre, rely). {c. snd (c!0) \<in> pre \<and> (\<forall>i. Suc i<length c \<longrightarrow> \<Psi> \<turnstile>\<^sub>c\<^sub>I c!i \<rightarrow>\<^sub>e c!(Suc i)
                                             \<longrightarrow> (gets_p (c!i), gets_p (c!Suc i)) \<in> rely)}"

(* definition comm :: 
  "(('s,'f) tran) set \<times> 
   ('s set \<times> 's set) \<Rightarrow>
   'f set \<Rightarrow> 
     (('s,'p,'f,'e) confs) set" where
  "comm \<equiv> \<lambda>(guar, (q,a)) F. 
            {c. snd (last (snd c)) \<notin> Fault ` F  \<longrightarrow> 
                (\<forall>i. 
                 Suc i<length (snd c) \<longrightarrow> 
                 (fst c)\<turnstile>\<^sub>c((snd c)!i)  \<rightarrow> ((snd c)!(Suc i)) \<longrightarrow>                                        
                   (snd((snd c)!i), snd((snd c)!(Suc i))) \<in> guar) \<and> 
                 (final (last (snd c))  \<longrightarrow>                   
                    ((fst (last (snd c)) = Skip \<and> 
                      snd (last (snd c)) \<in> Normal ` q)) \<or>
                    (fst (last (snd c)) = Throw \<and> 
                      snd (last (snd c)) \<in> Normal ` a))}" *)
(* commit_p_def: "commit_p \<Psi> \<equiv> \<lambda>(guar, post). {c. (\<forall>i. Suc i<length c \<longrightarrow> 
               \<Psi> \<turnstile> c!i -c\<rightarrow> c!(Suc i) \<longrightarrow> (gets_p (c!i), gets_p (c!Suc i)) \<in> guar) \<and> 
               (getspc_p (last c) = None \<longrightarrow> gets_p (last c) \<in> post)}" *)
definition commit_pI :: "('s,'p,'f,'e) Env \<Rightarrow> ((('s,'f) xstate \<times> ('s,'f) xstate) set \<times> ('s,'f) xstate set) 
                            \<Rightarrow> (('s,'p,'f,'e) confsI) set" 
where "commit_pI \<Psi> \<equiv> 
  \<lambda>(guar, post). {c. (\<forall>i. Suc i<length c \<longrightarrow> fst \<Psi> \<turnstile>\<^sub>c c!i \<rightarrow> c!(Suc i) \<longrightarrow> (snd (c!i), snd (c!Suc i)) \<in> guar) 
                    \<and> (fst (last c) = Skip \<longrightarrow> snd (last c) \<in> post)}"

definition prog_validityI :: "('s,'p,'f,'e) Env \<Rightarrow> ('s,'p,'f,'e)com \<Rightarrow> ('s,'f) xstate set 
    \<Rightarrow> (('s,'f) xstate \<times> ('s,'f) xstate) set
    \<Rightarrow> (('s,'f) xstate \<times> ('s,'f) xstate) set \<Rightarrow> ('s,'f) xstate set \<Rightarrow> bool" 
("_ \<Turnstile>\<^sub>I _ sat\<^sub>p [_, _, _, _]" [60,60,0,0,0,0] 45)
where "prog_validityI \<Psi> P pre rely guar post \<equiv> 
   \<forall>s. cpts_of_pI \<Psi> P s \<inter> assume_pI \<Psi> (pre, rely) \<subseteq> commit_pI \<Psi> (guar, post)"

(*
lemma prog_validity_defI: "prog_validityI \<Psi> P pre rely guar post \<equiv> 
   \<forall>s. cpts_of_pI \<Psi> P s \<inter> assume_pI \<Psi> (pre, rely) \<subseteq> commit_pI \<Psi> (guar, post)"
  by(simp add:prog_validityI_def)
*)
lemma prog_validity_defI: "prog_validityI \<Psi> P pre rely guar post \<Longrightarrow>
   \<forall>s. cpts_of_pI \<Psi> P s \<inter> assume_pI \<Psi> (pre, rely) \<subseteq> commit_pI \<Psi> (guar, post)"
  by(simp add:prog_validityI_def)

lemma assume_p_defI: "gets_p (c!0) \<in> pre \<and> (\<forall>i. Suc i<length c \<longrightarrow> 
               \<Psi> \<turnstile>\<^sub>c\<^sub>I c!i \<rightarrow>\<^sub>e c!(Suc i) \<longrightarrow> (gets_p (c!i), gets_p (c!Suc i)) \<in> rely) \<Longrightarrow> c \<in> assume_pI \<Psi> (pre, rely)"
  by (simp add:assume_pI_def gets_p_def)

lemma commit_p_defI: "commit_pI \<Psi> \<equiv> \<lambda>(guar, post). {c. (\<forall>i. Suc i<length c \<longrightarrow> 
               \<Psi> \<turnstile>\<^sub>c\<^sub>I c!i \<rightarrow> c!(Suc i) \<longrightarrow> (gets_p (c!i), gets_p (c!Suc i)) \<in> guar) \<and> 
               (getspc_p (last c) = Skip \<longrightarrow> gets_p (last c) \<in> post)}"
  by (simp add:commit_pI_def getspc_p_def gets_p_def ptranI'_def ptranI_def)

lemma assume_p_defI2: "gets_p (c!0) \<in> pre \<and> (\<forall>i. Suc i<length c \<longrightarrow> 
               \<Psi> \<turnstile>\<^sub>c\<^sub>I c!i \<rightarrow>\<^sub>e c!(Suc i) \<longrightarrow> (gets_p (c!i), gets_p (c!Suc i)) \<in> rely) 
                \<Longrightarrow> c \<in> assume_pI \<Psi> (pre, rely)"
  by (simp add: assume_p_defI)

lemma commit_p_defI2: "c \<in> commit_pI \<Psi> (guar, post) \<Longrightarrow> (\<forall>i. Suc i<length c \<longrightarrow> 
               \<Psi> \<turnstile>\<^sub>c\<^sub>I c!i \<rightarrow> c!(Suc i) \<longrightarrow> (gets_p (c!i), gets_p (c!Suc i)) \<in> guar) \<and> 
               (getspc_p (last c) = Skip \<longrightarrow> gets_p (last c) \<in> post)"
using commit_p_defI[of \<Psi>] by simp

lemma stepe_imp_petranI: "Suc i < length l \<Longrightarrow>  fst \<Psi> \<turnstile>\<^sub>c (l ! i) \<rightarrow>\<^sub>e (l ! Suc i) \<Longrightarrow> \<Psi> \<turnstile>\<^sub>c\<^sub>I (l!i) \<rightarrow>\<^sub>e (l!(Suc i))"
  by (metis etranE petranI_nor)

lemma CptnComp_h: "\<lbrakk>\<Psi>\<turnstile>\<^sub>ca \<rightarrow> b; (\<Psi>,b#xs) \<in> cptn \<rbrakk> \<Longrightarrow> (\<Psi>,a#b#xs) \<in> cptn"
  using CptnComp by (metis prod.collapse) 

lemma rgsound_pI_h: 
  "(\<Psi>, l) \<in> cptn' \<Longrightarrow>
    \<forall>(s, t)\<in>rely. s \<notin> range Normal \<longrightarrow> s = t \<Longrightarrow>
    x = l \<Longrightarrow>
    \<forall>i. Suc i < length x \<longrightarrow> (\<Psi>\<turnstile>\<^sub>c\<^sub>I x ! i \<rightarrow>\<^sub>e x ! Suc i) \<longrightarrow> (gets_p (x ! i), gets_p (x ! Suc i)) \<in> rely \<Longrightarrow>
    (*\<forall>i. Suc i < length l \<longrightarrow> \<Psi>\<turnstile>\<^sub>c (l ! i) \<rightarrow>\<^sub>e (l ! Suc i) \<longrightarrow> (snd (l ! i), snd (l ! Suc i)) \<in> rely \<Longrightarrow>*)
    (fst \<Psi>, l) \<in> cptn"
proof(induct l arbitrary: x)
  case Nil
  then show ?case using cptn'_not_empty' by fast
next
  case (Cons a l)
  assume p0: "\<And>x. (\<Psi>, l) \<in> cptn' \<Longrightarrow>
                  \<forall>(s, t)\<in>rely. s \<notin> range Normal \<longrightarrow> s = t \<Longrightarrow>
                  x = l \<Longrightarrow>
                  \<forall>i. Suc i < length x \<longrightarrow> \<Psi>\<turnstile>\<^sub>c\<^sub>I x ! i \<rightarrow>\<^sub>e x ! Suc i \<longrightarrow> (gets_p (x ! i), gets_p (x ! Suc i)) \<in> rely \<Longrightarrow> (fst \<Psi>, l) \<in> cptn"
    and p1: "(\<Psi>, a # l) \<in> cptn'"
    and p2: "\<forall>(s, t)\<in>rely. s \<notin> range Normal \<longrightarrow> s = t"
    and p4: "x = (a # l)"
    and p3: "\<forall>i. Suc i < length x \<longrightarrow> \<Psi>\<turnstile>\<^sub>c\<^sub>I x ! i \<rightarrow>\<^sub>e x ! Suc i \<longrightarrow> (gets_p (x ! i), gets_p (x ! Suc i)) \<in> rely"
  show ?case 
    proof(cases "l = []")
      assume l: "l = []"
      thus ?thesis using CptnOne by (metis prod.collapse) 
    next
      assume l_ne_empty: "l \<noteq> []"
      then obtain b and l' where l: "l = b # l'"
        using list.exhaust by blast 

      with p1 have l_in_cptn': "(\<Psi>, l) \<in> cptn'" using tl_in_cptn' by blast
      from p4 have len_x_l: "length x = length (a # l)"  by simp

      from p4 len_x_l obtain y where y: "y = tl x \<and> y = l"
        by simp
        
      from p3 y have y_pe_rely: "\<forall>i. Suc i < length y \<longrightarrow> \<Psi>\<turnstile>\<^sub>c\<^sub>I y ! i \<rightarrow>\<^sub>e y ! Suc i \<longrightarrow> (gets_p (y ! i), gets_p (y ! Suc i)) \<in> rely"
        by (metis (no_types, lifting) List.nth_tl Suc_lessD Suc_mono len_x_l length_Cons)
        

      from y_pe_rely y l_in_cptn' p0[of y] p2 have l_in_cptn: "(fst \<Psi>, l) \<in> cptn" by fast

      from p1 l have "\<Psi>\<turnstile>\<^sub>c\<^sub>I a \<rightarrow> b \<or> fst a = fst b" using ab_cptn'_c_or_eq by simp
      (*with l p1 have "\<Psi>\<turnstile>\<^sub>c a \<rightarrow>\<^sub>e b \<or> \<Psi>\<turnstile>\<^sub>c a \<rightarrow> b" sorry*)
      thus ?thesis
        proof
          assume "\<Psi>\<turnstile>\<^sub>c\<^sub>I a \<rightarrow> b"
          with l_in_cptn l show ?thesis using CptnComp_h[of "fst \<Psi>" a b l'] ptranI'_def[of \<Psi> a b] ptranI_def[of \<Psi>] by simp
        next
          assume ab_spec: "fst a = fst b"
          with l p4 len_x_l have "fst (x ! 0) = fst (x ! Suc 0)" by simp
          hence "\<Psi>\<turnstile>\<^sub>c\<^sub>I x ! 0 \<rightarrow>\<^sub>e x ! Suc 0" using petranI_nor by (metis prod.collapse) 
          with p3 len_x_l l have "(gets_p (x ! 0), gets_p (x ! Suc 0)) \<in> rely" by simp
          moreover
          from p4 len_x_l have "gets_p (x ! 0) = snd a"
            by (simp add: gets_p_def)
          moreover
          from l_ne_empty p4 l len_x_l have "gets_p (x ! Suc 0) = snd b"
            by (simp add: gets_p_def)
          ultimately have "fst \<Psi>\<turnstile>\<^sub>c a \<rightarrow>\<^sub>e b"
            apply(case_tac "\<forall>t'. snd a \<noteq> Normal t'")
              using Env_n[of "snd a" "fst \<Psi>" "fst a"] p2 ab_spec surjective_pairing[of a] surjective_pairing[of b] apply auto[1]
              using Env[of "fst \<Psi>" "fst a" _ "snd b"] p2 ab_spec surjective_pairing[of a] surjective_pairing[of b] apply auto[1]
            done
          thus ?thesis using CptnEnv[of "fst \<Psi>" "fst a" "snd a" "snd b" l'] l l_in_cptn ab_spec surjective_pairing[of a] surjective_pairing[of b]
            by auto
        qed
    qed
qed


lemma rgsound_pI: "rghoare_pI \<Psi> P pre rely guar post \<longrightarrow> prog_validityI \<Psi> P pre rely guar post"
proof
  assume "rghoare_pI \<Psi> P pre rely guar post"
  hence a10: "pre \<subseteq> range Normal \<and> post \<subseteq> range Normal"
    and a11: "fst \<Psi>,snd \<Psi> \<turnstile>\<^bsub>/{}\<^esub> P sat [{s. Normal s \<in> pre}, rely, guar, {s. Normal s \<in> post},UNIV]"
    and a12: "(\<forall>(s,t)\<in>rely. s \<notin> Normal ` UNIV \<longrightarrow> s = t)"
    and a13: "\<forall>(c,p,R,G,q,a)\<in> snd \<Psi>. fst \<Psi> \<Turnstile>\<^bsub>/{}\<^esub> (Call c) sat [p, R, G, q,a]" apply auto
    apply (simp add:rghoare_pI_def, fast)+ apply (simp add:rghoare_pI_def) 
    apply (simp add:rghoare_pI_def) apply auto[1] apply (simp add:rghoare_pI_def) by auto

  hence "fst \<Psi>,snd \<Psi> \<Turnstile>\<^bsub>/{}\<^esub> P sat [{s. Normal s \<in> pre},rely, guar, {s. Normal s \<in> post},UNIV]" 
    using localRG_sound by fast
  with a13 have "\<forall>s. cp (fst \<Psi>) P s \<inter> assum ({s. Normal s \<in> pre}, rely) \<subseteq> comm (guar, {s. Normal s \<in> post}, UNIV) {}"
    by (simp add:com_cvalidity_def com_validity_def)
  hence a2: "\<forall>s. {(\<Psi>1, l). l ! 0 = (P, s) \<and> (fst \<Psi>, l) \<in> cptn \<and> \<Psi>1 = fst \<Psi>} \<inter>
               {c. snd (snd c ! 0) \<in> Normal ` {s. Normal s \<in> pre} \<and>
                   (\<forall>i. Suc i < length (snd c) \<longrightarrow>
                        fst c\<turnstile>\<^sub>c snd c ! i \<rightarrow>\<^sub>e snd c ! Suc i \<longrightarrow> (snd (snd c ! i), snd (snd c ! Suc i)) \<in> rely)}
               \<subseteq> {c. (\<forall>i. Suc i < length (snd c) \<longrightarrow>
                           fst c\<turnstile>\<^sub>c snd c ! i \<rightarrow> snd c ! Suc i \<longrightarrow> (snd (snd c ! i), snd (snd c ! Suc i)) \<in> guar) \<and>
                      (final (last (snd c)) \<longrightarrow>
                       fst (last (snd c)) = Skip \<and> snd (last (snd c)) \<in> Normal ` {s. Normal s \<in> post} \<or>
                       fst (last (snd c)) = Throw \<and> snd (last (snd c)) \<in> range Normal)}"
    by (simp add: assum_def comm_def cp_def)

  {
    fix s x
    assume b0: "x \<in> cpts_of_pI \<Psi> P s \<inter> assume_pI \<Psi> (pre, rely)"
    hence b1: "x ! 0 = (P, s) \<and>
               (\<exists>l'. (\<Psi>, l') \<in> cptn' \<and> x = l')"
      by(simp add:cpts_of_pI_def cpts_pI_def)
    then obtain l where b2: 
        "(\<Psi>, l) \<in> cptn' \<and>  x = l"
      by auto
    from b0 have x_not_empty: "x \<noteq> []" using cpts_of_pI_emptyI  by fast
    from x_not_empty b2 have l_not_empty: "l \<noteq> []" by fast
    from b0 have b3: "snd(x!0) \<in> pre \<and> (\<forall>i. Suc i < length x \<longrightarrow> \<Psi>\<turnstile>\<^sub>c\<^sub>I x ! i \<rightarrow>\<^sub>e x ! Suc i 
                        \<longrightarrow> (gets_p (x ! i), gets_p (x ! Suc i)) \<in> rely)"
      by(simp add:assume_pI_def assum_def)
    
    from b1 b2 l_not_empty x_not_empty have l0: "l ! 0 = (P, s)" by fast 
    from x_not_empty b2 l0 have x0_s: "snd (x!0) = s" by simp 
    
    from l0 a10 b3 x0_s have l0_s: "snd (l ! 0) \<in> Normal ` {s. Normal s \<in> pre}" by auto
    
    from b2 have len_x_l: "length x = length l" by simp

    have l_rely: "\<forall>i. Suc i < length l \<longrightarrow>
                        (fst \<Psi> \<turnstile>\<^sub>c l ! i \<rightarrow>\<^sub>e l ! Suc i) \<longrightarrow> (snd (l ! i), snd (l ! Suc i)) \<in> rely"
    proof -
    {
      fix i
      assume c0: "Suc i < length l"
        and  c1: "fst \<Psi> \<turnstile>\<^sub>c l ! i \<rightarrow>\<^sub>e l ! Suc i"
      with b2 have "\<Psi>\<turnstile>\<^sub>c\<^sub>I x ! i \<rightarrow>\<^sub>e x ! Suc i" using stepe_imp_petranI by fast
      
      with b2 c0 b3 have "(gets_p (x ! i), gets_p (x ! Suc i)) \<in> rely" 
         by auto
      moreover
      have "snd (l ! i) = gets_p (x ! i)" using b2 c0  gets_p_def by metis
        
      moreover 
      have "snd (l ! Suc i) = gets_p (x ! Suc i)" using b2 c0 gets_p_def
        by (metis (mono_tags, lifting) length_map)
      ultimately have "(snd (l ! i), snd (l ! Suc i)) \<in> rely" by simp
    }
    then show ?thesis by auto qed
    
    (*from b2 b3 have "\<forall>i. Suc i < length l \<longrightarrow> \<Psi>\<turnstile>\<^sub>c (l ! i) \<rightarrow>\<^sub>e (l ! Suc i) \<longrightarrow> (snd (l ! i), snd (l ! Suc i)) \<in> rely"
      using stepe_imp_petranI[of x l] len_x_l using l_rely by blast *)
    from a12 b2 b3 have l_in_cptn: "(fst \<Psi>, l) \<in> cptn" using rgsound_pI_h by blast

    from a11 b2 b3 l0 a2[rule_format, of s] l0_s l_rely have g0: "(\<forall>i. Suc i < length (l) \<longrightarrow>
                           fst \<Psi>\<turnstile>\<^sub>c l ! i \<rightarrow> l ! Suc i \<longrightarrow> (snd (l ! i), snd (l ! Suc i)) \<in> guar) \<and>
                      (SmallStepCon.final (last l) \<longrightarrow>
                       fst (last l) = Skip \<and> snd (last l) \<in> Normal ` {s. Normal s \<in> post} \<or>
                       fst (last l) = Throw \<and> snd (last l) \<in> range Normal)" using l_in_cptn by auto

    {
      fix i
      assume c0: "Suc i < length x"
        and  c1: "fst \<Psi> \<turnstile>\<^sub>c x!i \<rightarrow> x!(Suc i)"
      with b2 have "fst \<Psi> \<turnstile>\<^sub>c l ! i \<rightarrow> l ! Suc i" by simp
      moreover have "snd (l ! i) = snd (x ! i)" using b2 c0 by metis
      moreover 
      have "snd (l ! Suc i) = snd (x ! Suc i)" using b2 c0 by metis
      ultimately  have "(snd (x!i), snd (x!Suc i)) \<in> guar" using g0 c0 len_x_l by auto
    }
    moreover
    {
      assume "fst (last x) = Skip"
      with b2 have c1: "fst (last l) = Skip" using cptn'_not_empty'[of \<Psi> l] len_x_l by fast
      moreover
      from c1 have "final (last l)" by (simp add:final_def)
      moreover
      have "snd (last l) = snd (last x)" using b2 gets_p_def
        by (simp add: case_prod_unfold l_not_empty last_map)
      ultimately have "snd (last x) \<in> post" using cptn_not_empty'[of "fst \<Psi>" l] using b2 g0 by auto
    }
    ultimately have "x \<in> commit_pI \<Psi> (guar, post)" by (simp add:commit_pI_def)
  }
  hence "\<forall>s. cpts_of_pI \<Psi> P s \<inter> assume_pI \<Psi> (pre, rely) \<subseteq> commit_pI \<Psi> (guar, post)" by auto

  thus "prog_validityI \<Psi> P pre rely guar post" by (simp add:prog_validityI_def)
qed

interpretation event ptranI petranI Skip
  using petran_simpsI none_no_tranI ptran_neqI 
        event.intro[of petranI Skip ptranI] by blast

interpretation event_comp ptranI petranI Skip cpts_pI cpts_of_pI
  using cpts_p_simpsI cpts_of_p_defI petran_simpsI none_no_tranI ptran_neqI cptn_not_emptyI
        event_comp.intro[of ptranI petranI Skip cpts_pI cpts_of_pI] event.intro[of petranI Skip ptranI] 
        event_comp_axioms.intro[of cpts_pI ptranI cpts_of_pI] 
  apply(simp add:ptranI_def ptranI'_def ptran'_def) by blast

interpretation event_hoare ptranI petranI Skip cpts_pI cpts_of_pI prog_validityI assume_pI commit_pI rghoare_pI
  using cpts_p_simpsI cpts_of_p_defI none_no_tranI ptran_neqI cptn_not_emptyI petran_simpsI
        prog_validity_defI assume_p_defI2 commit_p_defI2 rgsound_pI
        event_comp_axioms.intro[of cpts_pI ptranI cpts_of_pI]
        event_comp.intro[of ptranI petranI Skip cpts_pI cpts_of_pI] event.intro[of petranI Skip ptranI] 
        event_validity_axioms.intro[of prog_validityI cpts_of_pI assume_pI commit_pI petranI ptranI Skip] 
        event_validity.intro[of ptranI petranI Skip cpts_pI cpts_of_pI prog_validityI assume_pI commit_pI]
        event_hoare.intro[of ptranI petranI Skip cpts_pI cpts_of_pI prog_validityI assume_pI commit_pI rghoare_pI]
        event_hoare_axioms.intro[of rghoare_pI prog_validityI] 
  apply(simp add:ptranI_def ptranI'_def ptran'_def) by blast

end

