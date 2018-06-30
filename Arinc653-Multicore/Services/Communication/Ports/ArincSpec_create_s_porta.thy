(*
    Author:      David Sanan
    Maintainer:  David Sanan, sanan at ntu edu sg          
    License:     LGPL
*)

(*  Title:      ArincMultiCoreServices.thy
    Author:     David Sanan, NTU

Copyright (C) 2015-2016 David Sanan 
Some rights reserved, NTU
This library is free software; you can redistribute it and/or modify
it under the terms of the GNU Lesser General Public License as
published by the Free Software Foundation; either version 2.1 of the
License, or (at your option) any later version.

This library is distributed in the hope that it will be useful, but
WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU
Lesser General Public License for more details.

You should have received a copy of the GNU Lesser General Public
License along with this library; if not, write to the Free Software
Foundation, Inc., 59 Temple Place, Suite 330, Boston, MA 02111-1307
USA
*)
theory ArincSpec_create_s_port

imports "ArincPort" 
begin 
  
section {* tests *}
 
     

 
(*declare[[ML_print_depth = 50000]]*)
(* setup{*
  Config.put_global Proof_Context.debug true *}
ML\<open>
local 
fun sleep b m t = Method.RUNTIME (fn ctxt_st =>
let val _ = writeln (m ^ (if b then " " ^ (@{make_string} ((#1 ctxt_st) |> Proof_Display.pp_context )) else "")) in
 (OS.Process.sleep t; Seq.single (Seq.Result ctxt_st)) end)
in
fun g b m = 
Method.NO_CONTEXT_TACTIC @{context} (sleep b m (Time.fromSeconds 0))
end

\<close>
  
ML{*
val _ = CONTEXT_METHOD
val _ = METHOD
val _ = Seq.succeed
val _ = Theory.setup
 ( Method.setup @{binding succeed2} (Scan.succeed (fn ctxt => 
K (CONTEXT_METHOD (fn using => fn ccc => Method.RUNTIME (fn (goal_ctxt, st) =>
let val _ = writeln ("qqqq" ^ @{make_string} (using, ccc)) in
 (goal_ctxt, st) |> Seq.Result |>   Seq.succeed end) ccc)) ctxt)) "succeed")*}
   *) 
section {* Event Specification *}

subsection {* receive queuing message param *}



definition create_port::"nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults,Events) com"
where
"create_port i \<equiv>
   IF (\<not> (snd (msg (\<acute>locals!i)) > 0) \<or> 
          \<not> port_in_part conf (schedule (\<acute>locals!i)) (port_name_' (\<acute>locals!i))) THEN
        \<acute>locals :==\<^sub>E\<^sub>V \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 0\<rparr>)]
   ELSE       
     (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (ports_mut \<acute>communication = 0)
        (\<acute>communication :==\<^sub>s \<acute>communication\<lparr>ports_mut:= i+1\<rparr>));;            
     AWAIT True
     (IF\<^sub>s (portid (the ((ports (\<acute>communication)) (port_name_' (\<acute>locals!i)))) = None) THEN
      \<acute>communication :==\<^sub>s 
            \<acute>communication\<lparr>ports := (ports (\<acute>communication))(port_name_' (\<acute>locals!i) :=
                                       Some \<lparr>portid= Some (fresh_port_id \<acute>communication),  
                                            timer = snd (msg (\<acute>locals!i))\<rparr>)\<rparr>     
             
     FI;;\<^sub>s
     \<acute>locals :==\<^sub>s \<acute>locals[i:=((\<acute>locals!i) \<lparr>ret_n := 1  \<rparr>)];;\<^sub>s 
    \<acute>communication :==\<^sub>s \<acute>communication\<lparr>ports_mut:= 0\<rparr>)
   FI                   
"

lemma create_port_i:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> create_port i sat [
                          Invariant_port i p \<inter> \<lbrace>evnt (\<acute>locals ! i) = Create_Port\<rbrace>,  
                          Rely_port i, 
                          Guarantee_port  i, Invariant_port i p,UNIV]"   
apply (simp add: Norm_def create_port_def reflexive_Guarantee_Port)
  apply (rule If,(auto simp add: reflexive_Guarantee_Port))
    apply (simp add: Sta_inv_ev)                          
    apply (rule Basic)
       apply (simp add: Sta_inv_cond)
     apply (simp add: sta_invariant_rely_port)
     apply (auto simp add:   Invariant_port_def state_conf_def Guarantee_port_def)[1]
         apply (auto simp add: state_conf_def Invariant_port_def)[1]      
apply (rule Seq[where q="Invariant_port i p \<inter> \<lbrace>evnt (\<acute>locals ! i) = Create_Port\<rbrace> \<inter>
                              - \<lbrace>snd (msg (\<acute>locals ! i)) = 0 \<or>
                                 \<not> port_in_part conf (schedule (\<acute>locals ! i))
                                     (port_name_'
                                       (\<acute>locals ! i))\<rbrace>  \<inter> 
                                      \<lbrace>ports_mut \<acute>communication = (Suc i)\<rbrace> "], 
            (auto simp add: reflexive_Guarantee_Port))
     apply (rule sta_uni, assumption?)
    apply (simp add: Sta_inv_not_cond)
   apply (rule Await)           
       apply (simp add: sta_uni Sta_inv_not_cond Sta_inv_cond_inv_mut  Sta_inv_ev)+
   apply vcg                                          
   apply (auto simp add: Guarantee_port_def Invariant_port_def state_conf_def 
         port_exists_def port_in_part_def)[1]        
  apply (rule Await)    
     apply (simp add:  sta_invariant_rely_port sta_uni  Sta_inv_cond_inv_mut )+      
  apply vcg            
    apply auto
  by (auto simp add: Guarantee_port_def state_conf_def port_exists_def Invariant_port_def)                 

lemma "i< length (locals_' x) \<Longrightarrow>
       ja < length (locals_' x) \<Longrightarrow>
       port_name_' (locals_' x[i := (locals_' x ! i)\<lparr>ret_n := 0\<rparr>] ! ja) = 
       port_name_' (locals_' x! ja)"
  apply (cases "i=ja") by auto 
    
lemma "\<exists>x. y x \<Longrightarrow>
       a = Some (SOME x. y x) \<Longrightarrow>
       y (the a)"
  by (simp add: someI_ex)
 
lemma fresh_element:" state_conf s \<Longrightarrow>
        \<exists>p_id. (\<nexists>p. port_exists (communication_' s) p \<and> 
           (\<exists>pid. portid (the ((ports (communication_' s)) p)) = Some pid) \<and> 
            portid (the ((ports (communication_' s)) p)) = Some p_id)"  
proof-
  assume cnf:"state_conf s"
  then obtain p_id where "p_id\<notin>{pid. (port_open (communication_' s) pid)}"
    using fresh_port_pids by auto
  thus ?thesis unfolding port_open_def by auto
qed


lemma exec_sysconf:
  assumes 
 a0:"i < Sys_Config.procs conf " and
 a1:"V \<in> Invariant_port_not_i p_n p " and
 a2:"port_in_part conf (schedule (locals_' V ! i))
          (port_name_' (locals_' V ! i))" and
 a3:"V' = V\<lparr>locals_' := locals_' V[i := (locals_' V ! i)\<lparr>ret_n := Suc 0\<rparr>],
             communication_' := communication_' V
               \<lparr>ports := (ports (communication_' V))
                  (port_name_' (locals_' V ! i) :=
                     Some \<lparr>portid = Some (fresh_port_id (communication_' V)),
                        timer = snd (msg (locals_' V ! i))\<rparr>),
                  ports_mut := 0\<rparr>\<rparr>"
shows "state_conf V'"
proof-
  have state:"state_conf V" using a1 unfolding Invariant_port_not_i_def by auto
  have "(\<forall>ch\<in>(channels_conf (commconf conf)). 
     \<exists>ch_s. chans (communication_' V') (channel_id ch) = Some ch_s \<and>                               
                  channel_queuing ch = chan_queuing  ch_s)"
    using state a3 unfolding state_conf_def by auto
   moreover have " 
    (\<forall>p \<in> (ports_conf (commconf conf)). port_exists (communication_' V') (port_name p))"
     using state a3 unfolding state_conf_def port_exists_def fresh_port_id_def
     by auto
   moreover have
    len:"procs conf = length (locals_' V')"
    using state a3 unfolding state_conf_def by auto 
   moreover have"
    (\<forall>p_n. port_exists (communication_' V') p_n \<longrightarrow> (\<exists>p. p\<in>(ports_conf (commconf conf)) \<and> port_name p = p_n ))"     
   proof-
     {fix p_n
       assume p0:"port_exists (communication_' V') p_n"
       have eq_ports_no_p_name:
            "\<forall>p. port_exists (communication_' V) p = port_exists (communication_' V') p"
         using a3 a2  state  port_in_part_port_exists 
         unfolding port_exists_def
         by auto 
       then have "(\<exists>p. p\<in>(ports_conf (commconf conf)) \<and> port_name p = p_n )"
         using  p0 a0  len state unfolding  state_conf_def
         by auto
     } thus ?thesis by auto
   qed
  moreover have "(\<forall>p_id p1 p2.
        port_exists (communication_' V') p1 \<and> port_exists (communication_' V') p2 \<and>  
        portid (the (ports (communication_' V') p1)) = Some p_id \<and>
        portid (the (ports (communication_' V') p2)) = Some p_id \<longrightarrow>  
        p1=p2)"
  proof-
    {let ?pid = "the(portid (the (ports (communication_' V') (port_name_' (locals_' V' ! i)))))"
    fix p_id p1 p2
    assume p0:"port_exists (communication_' V') p1" and
           p1:"port_exists (communication_' V') p2" and
           p2:"portid (the (ports (communication_' V') p1)) = Some p_id" and
           p3:"portid (the (ports (communication_' V') p2)) = Some p_id"
    have eq_name:"port_name_' (locals_' V ! i) = port_name_' (locals_' V' ! i)"
      using a0 len a3 by auto
    have "\<forall>p_id p1 p2.
        port_exists (communication_' V) p1 \<and> port_exists (communication_' V) p2 \<and>  
        portid (the (ports (communication_' V) p1)) = Some p_id \<and>
        portid (the (ports (communication_' V) p2)) = Some p_id \<longrightarrow>  
        p1=p2"
      using state unfolding state_conf_def by auto 
    moreover have eq_ports_no_p_name:"\<forall>p. p\<noteq>port_name_' (locals_' V ! i) \<longrightarrow>
            ports (communication_' V) p = ports (communication_' V') p"
      using a3 by auto
    moreover have p_exists:"port_exists (communication_' V) (port_name_' (locals_' V ! i))"                  
      using a2  state  port_in_part_port_exists 
        by blast
    moreover have "port_exists (communication_' V') (port_name_' (locals_' V' ! i))"
      using a0 a3 state unfolding port_exists_def state_conf_def
      by auto
    have "?pid = fresh_port_id (communication_' V)"
      using len a3 eq_name unfolding fresh_port_id_def 
      apply clarify by auto 
    then have "(\<nexists>p. port_exists (communication_' V) p \<and> 
               (\<exists>pid. portid (the ((ports (communication_' V)) p)) = Some pid) \<and> 
                 portid (the ((ports (communication_' V)) p)) = Some ?pid)"
      using someI_ex[OF fresh_element[OF state]] unfolding fresh_port_id_def
      by auto
    then have "(\<nexists>p. p\<noteq>port_name_' (locals_' V' ! i) \<and> port_exists (communication_' V') p \<and> 
               (\<exists>pid. portid (the ((ports (communication_' V')) p)) = Some pid) \<and> 
                 portid (the ((ports (communication_' V')) p)) = Some ?pid)"
    using someI_ex[OF fresh_element[OF state]] eq_ports_no_p_name eq_name unfolding port_exists_def
    by (metis option.sel)
  ultimately have "p1 = p2" using p0 p1 p2 p3  eq_ports_no_p_name eq_name 
    unfolding port_exists_def
    by (metis option.sel)
  } then show ?thesis by auto
      
  qed
  
  ultimately show ?thesis unfolding state_conf_def by auto
qed
          

lemma Invariant_port_not_i_step:
assumes 
 a0:"i < Sys_Config.procs conf " and
 a1:"V \<in> Invariant_port_not_i p p_n " and
 a2:"ports_mut (communication_' V) = Suc i" and
 a3:"evnt (locals_' V ! i) = Create_Port" and
 a4:"0 < snd (msg (locals_' V ! i))" and
 a5:"port_in_part conf (schedule (locals_' V ! i))
          (port_name_' (locals_' V ! i))" and
 a6:"portid (the (ports (communication_' V) (port_name_' (locals_' V ! i)))) = None"
 shows"V\<lparr>locals_' := locals_' V[i := (locals_' V ! i)\<lparr>ret_n := Suc 0\<rparr>],
             communication_' := communication_' V
               \<lparr>ports := (ports (communication_' V))
                  (port_name_' (locals_' V ! i) :=
                     Some \<lparr>portid = Some (fresh_port_id (communication_' V)),
                        timer = snd (msg (locals_' V ! i))\<rparr>),
                  ports_mut := 0\<rparr>\<rparr>
         \<in> Invariant_port_not_i p p_n"  
   unfolding Invariant_port_not_i_def
 proof-
   let ?v = " V\<lparr>locals_' := locals_' V[i := (locals_' V ! i)\<lparr>ret_n := Suc 0\<rparr>],
        communication_' := communication_' V
          \<lparr>ports := (ports (communication_' V))
             (port_name_' (locals_' V ! i) :=
               Some \<lparr>portid = Some (fresh_port_id (communication_' V)),
                   timer = snd (msg (locals_' V ! i))\<rparr>),
             ports_mut := 0\<rparr>\<rparr>"
   have len:"procs conf = length (locals_' V)"     
    using a1 unfolding Invariant_port_not_i_def state_conf_def by auto 
   have "state_conf ?v" using exec_sysconf[OF a0 a1 a5] by auto
       
   moreover {
     assume b0:"\<not> (\<exists>j<Sys_Config.procs conf. p_n = port_name_' (locals_' ?v ! j))"     
     have "\<forall>i. port_name_' (locals_' V ! i) = port_name_' (locals_' ?v ! i)"
       using a0  len apply auto apply (case_tac "ia=i") by auto     
     then have pre_v:"(\<exists>v. portid (the (ports (communication_' V) p_n)) = Some v \<and>
                     ports  (communication_' V) p_n = Some p)"
       using a1 b0 unfolding Invariant_port_not_i_def by auto     
     then have "(\<exists>v. portid (the (ports (communication_' ?v) p_n)) = Some v \<and>
                     ports  (communication_' ?v) p_n = Some p)"
       using  a6 by auto     
      
     }
   ultimately show "?v\<in> {s. state_conf s} \<inter>
       \<lbrace>\<not> (\<exists>j<Sys_Config.procs conf. p_n = port_name_' (\<acute>locals ! j)) \<longrightarrow>
        (\<exists>v. portid (the (ports \<acute>communication p_n)) = Some v \<and>
             ports \<acute>communication p_n = Some p)\<rbrace>" by auto
 qed  
      
 lemma Invariant_port_not_i_step1:
  "i < Sys_Config.procs conf \<Longrightarrow>
   V \<in> Invariant_port_not_i p p_n \<Longrightarrow>   
  V\<lparr>locals_' := locals_' V[i := (locals_' V ! i)\<lparr>ret_n := Suc 0\<rparr>],
               communication_' := communication_' V\<lparr>ports_mut := 0\<rparr>\<rparr>
         \<in> Invariant_port_not_i p p_n"
   apply (auto simp add: Invariant_port_not_i_def)
     apply (simp add: state_conf_def port_exists_def)
    apply (auto simp add: state_conf_def)[1]
    apply (case_tac "i=j") apply auto
    apply (auto simp add: state_conf_def)[1]
    apply (case_tac "i=j") apply auto
    by (simp add: state_conf_def port_exists_def)
   
    
lemma inv_not_i:"i < Sys_Config.procs conf \<Longrightarrow>
    s\<in>Invariant_port_not_i p p_n \<Longrightarrow>
    (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := 0\<rparr>]\<rparr>)
           \<in> Invariant_port_not_i p p_n"
  apply (auto simp add: Invariant_port_not_i_def)
     apply (simp add: state_conf_def)
    apply (auto simp add: state_conf_def)[1]
    apply (case_tac "i=j") apply auto
    apply (auto simp add: state_conf_def)[1]
    apply (case_tac "i=j") apply auto
    by (simp add: state_conf_def)
  
lemma create_port_not_i:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> create_port i sat [
                          Invariant_port_not_i p p_n \<inter> \<lbrace>evnt (\<acute>locals ! i) = Create_Port\<rbrace>,  
                          Rely_port i, 
                          Guarantee_port  i, Invariant_port_not_i p p_n,UNIV]"   
apply (simp add: Norm_def create_port_def reflexive_Guarantee_Port)
  apply (rule If,(auto simp add: reflexive_Guarantee_Port))
    apply (simp add: Sta_inv_ev_not_i)                          
    apply (rule Basic)
       apply (simp add: Sta_inv_cond_not_i)
     apply (simp add: sta_invariant_rely_port_not_i)
    apply (auto simp add:  Invariant_port_not_i_def state_conf_def Guarantee_port_def)[1]
    apply (auto simp add: inv_not_i)               
apply (rule Seq[where q="Invariant_port_not_i p p_n \<inter> \<lbrace>evnt (\<acute>locals ! i) = Create_Port\<rbrace> \<inter>
                              - \<lbrace>snd (msg (\<acute>locals ! i)) = 0 \<or>
                                 \<not> port_in_part conf (schedule (\<acute>locals ! i))
                                     (port_name_'
                                       (\<acute>locals ! i))\<rbrace>  \<inter> 
                                      \<lbrace>ports_mut \<acute>communication = (Suc i)\<rbrace> "], 
            (auto simp add: reflexive_Guarantee_Port))
     apply (rule sta_uni, assumption?)
    apply (simp add: Sta_inv_not_cond_not_i)
   apply (rule Await)           
       apply (simp add: sta_uni Sta_inv_not_cond_not_i Sta_inv_cond_inv_mut_not_i  Sta_inv_ev_not_i)+
   apply vcg                                          
   apply (auto simp add: Guarantee_port_def Invariant_port_not_i_def state_conf_def 
         port_exists_def port_in_part_def)[1]        
  apply (rule Await)    
     apply (simp add:  sta_invariant_rely_port_not_i sta_uni  Sta_inv_cond_inv_mut_not_i )+      
  apply vcg            
  apply (auto simp add: Invariant_port_not_i_step Invariant_port_not_i_step1)       
  by (auto simp add: Guarantee_port_def  exec_sysconf, 
        auto simp add: state_conf_def port_exists_def Invariant_port_not_i_def)
      
primrec events::"Evnt \<Rightarrow> nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults,Events) com"
where 
"events Create_Port m = (create_port m)"

definition execute_service :: "nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults,Events) com"
where
"execute_service i \<equiv> 
  IF evnt ((\<acute>locals)!i) = Create_Port  THEN    
     Call (Create_Port,i)  
  FI
"  

definition \<Gamma> :: " (Evnt\<times>nat) \<Rightarrow> ((vars,(Evnt\<times>nat),Faults,Events) com) option"
where
"
\<Gamma> \<equiv> (\<lambda> (s,m). if (m<procs conf) then Some (events s m) else None)
"

lemma body_create:"i < procs conf \<Longrightarrow>  \<Gamma> (Create_Port,i) = Some (create_port i)"
  unfolding \<Gamma>_def by auto
    
subsection {* correctness on the call for each event based on the correctness of the body 
             of the functions*}
lemma call_create_port_correct:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
      (Create_Port,i) sat [Invariant_port i p  \<inter>
                          \<lbrace>evnt (\<acute>locals ! i) = Create_Port\<rbrace>, Rely_port i, 
                          Guarantee_port  i, Invariant_port  i p,UNIV]"      
apply (rule Call,(auto simp add: body_create reflexive_Guarantee_Port 
                                 create_port_i))
  by (simp add: Sta_inv_ev)    
    
lemma call_create_port_correct':
 "i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call (Create_Port,i)  sat [
                          Invariant_port_not_i p p_n \<inter> \<lbrace>evnt (\<acute>locals ! i) = Create_Port\<rbrace>,  
                          Rely_port i, 
                          Guarantee_port  i, Invariant_port_not_i p p_n,UNIV]" 
apply (rule Call,(auto simp add: body_create reflexive_Guarantee_Port 
                                 create_port_not_i))
  by (simp add: Sta_inv_ev_not_i)
 
lemma execute'':
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub>  execute_service i sat [Invariant_port i p , Rely_port i, 
                          Guarantee_port  i, Invariant_port  i p,UNIV]"   
  unfolding execute_service_def
  apply (rule If, auto simp add: sta_invariant_rely_port reflexive_Guarantee_Port,
                  auto dest: call_create_port_correct)
                apply (rule conseqPre, auto)    
  by  (rule Skip, auto simp add: sta_invariant_rely_port reflexive_Guarantee_Port)
 
lemma execute':
   "i < procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [
                          Invariant_port_not_i p p_n,  
                          Rely_port i, 
                          Guarantee_port  i, Invariant_port_not_i p p_n,UNIV]" 
 unfolding execute_service_def
  apply (rule If, auto simp add: sta_invariant_rely_port_not_i reflexive_Guarantee_Port,
                  auto dest: call_create_port_correct')
   apply (rule conseqPre, auto)    
  by  (rule Skip, auto simp add: sta_invariant_rely_port_not_i reflexive_Guarantee_Port) 
  
lemma execute'_all:
   "i < procs conf \<Longrightarrow>
    \<forall>p_n. \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [
                          Invariant_port_not_i p p_n,  
                          Rely_port i, 
                          Guarantee_port  i, Invariant_port_not_i p p_n,UNIV]" 
using execute' by auto
    
lemma execute_p:
  assumes a0:"\<forall>p_n::nat. \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [P p_n, R, G, Q p_n, Qa]" 
  shows"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [{s. \<forall>p_n. s\<in>P p_n}, R, G,{s. \<forall>p_n. s\<in>Q p_n},Qa]"    
proof-
  {fix p_n
     
    have "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [{s. \<forall>p_n. s\<in>P p_n}, R, G,Q p_n,Qa]" 
    proof-
      have "{v. \<forall>n. v \<in> P n} \<subseteq> P p_n" by force
      then show ?thesis by (meson a0 LocalRG_HoareDef.conseqPrePost subset_eq)
    qed
  }
  then have f3:"\<forall>p_n. \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [{s. \<forall>p_n. s\<in>P p_n}, R, G,Q p_n,Qa]"
    by auto
  have s1:"\<forall>P. {s. \<forall>p_n. s\<in>P p_n} = (\<Inter>p_n. P p_n)"
    by auto  
  have "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [{s. \<forall>p_n. s\<in>P p_n}, R, G,(\<Inter>p_n. Q p_n),Qa]"
    using Conj_Inter[of UNIV] f3 by auto
  then show ?thesis
   by (simp add: s1)
qed
 

lemma conj_inter_countable:
  assumes a0:"\<forall>p_n::('a::countable). \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [P p_n, R, G, Q p_n, Qa]" 
  shows"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [{s. \<forall>p_n. s\<in>P p_n}, R, G,{s. \<forall>p_n. s\<in>Q p_n},Qa]"    
proof-
  {fix p_n
     
    have "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [{s. \<forall>p_n. s\<in>P p_n}, R, G,Q p_n,Qa]" 
    proof-
      have "{v. \<forall>n. v \<in> P n} \<subseteq> P p_n" by force
      then show ?thesis by (meson a0 LocalRG_HoareDef.conseqPrePost subset_eq)
    qed
  }
  then have f3:"\<forall>p_n. \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [{s. \<forall>p_n. s\<in>P p_n}, R, G,Q p_n,Qa]"
    by auto
  then have "\<forall>p_n. \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [{s. \<forall>p_n. s\<in>P p_n}, R, G,(Q o from_nat) p_n,Qa]"    
    by auto
  then have "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [{s. \<forall>p_n. s\<in>P p_n}, R, G,(\<Inter>p_n. (Q o from_nat) p_n),Qa]"
    using Conj_Inter[of UNIV]  by auto    
  then have "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [{s. \<forall>p_n. s\<in>P p_n}, R, G,(\<Inter>p_n. Q  p_n),Qa]"
    by (auto simp add: INT_extend_simps(10))        
  moreover have s1:"\<forall>P. {s. \<forall>p_n. s\<in>P p_n} = (\<Inter>p_n. P p_n)"
    by auto   
  ultimately show ?thesis
   by (simp add: s1)
qed
  

lemma execute_p':
  assumes a0:"\<forall>p_n::nat. \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [P p_n, R, G, Q p_n, Qa]" 
  shows"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> C sat [{s. \<forall>p_n. s\<in>P p_n}, R, G,{s. \<forall>p_n. s\<in>Q p_n},Qa]"   
    
sorry

lemma execute:
"i < procs conf \<Longrightarrow>
\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{s. \<forall>p_n. s\<in>Invariant_port_not_i p p_n} \<inter> Invariant_port i p, 
                                   Rely_port i, 
                                   Guarantee_port i,
                                   {s. \<forall>p_n. s\<in>Invariant_port_not_i p p_n}\<inter> Invariant_port i p,UNIV]"       

  apply (rule Conj_post[of _ _ _ _ _ _ _ _ UNIV _ UNIV, simplified])      
   apply (frule execute'_all[of _ p])
    
    apply (frule execute_p'[of "execute_service i"  ])
   apply (rule conseqPrePost,auto)     
   by (frule execute'',rule conseqPrePost,auto) 
    
end      
  