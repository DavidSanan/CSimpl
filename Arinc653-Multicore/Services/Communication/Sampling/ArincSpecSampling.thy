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
theory ArincSpecSampling
imports ArincSpec_com_sampling_read ArincSpec_com_sampling_write
begin 
  
section {* tests *}
 
primrec events::"Evnt \<Rightarrow> nat \<Rightarrow> (vars_commu,(Evnt\<times>nat),Faults,Events) com"
where 
"events Read_Message_S m = (read_s_message_i m)"
|"events Write_Message_S m = (write_s_message_i m)"


subsection {* mapping from parameterized event to list *}


definition execute_service :: "nat \<Rightarrow> (vars_commu,(Evnt\<times>nat),Faults,Events) com"
where
"execute_service i \<equiv> 
  IF evnt ((\<acute>locals)!i) = Read_Message_S  THEN    
     Call (Read_Message_S,i)
  ELSE IF evnt ((\<acute>locals)!i) = Write_Message_S  THEN    
     Call (Write_Message_S,i)
  FI
FI
"  
  
definition \<Gamma> :: " (Evnt\<times>nat) \<Rightarrow> ((vars_commu,(Evnt\<times>nat),Faults,Events) com) option"
where
"
\<Gamma> \<equiv> (\<lambda> (s,m). if (m<procs conf) then Some (events s m) else None)
"

lemma body_read:"i < procs conf \<Longrightarrow>  \<Gamma> (Read_Message_S,i) = Some (read_s_message_i i)"
  unfolding \<Gamma>_def by auto
    
lemma body_write:"i < procs conf \<Longrightarrow>  \<Gamma> (Write_Message_S,i) = Some (write_s_message_i i)"
  unfolding \<Gamma>_def by auto

subsection {* correctness on the call for each event based on the correctness of the body 
             of the functions*}
lemma call_write_correct:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
      (Write_Message_S,i) sat [
                           Invariant_samp_spec i \<inter> \<lbrace>evnt (\<acute>locals ! i) = Write_Message_S\<rbrace>,  
                          Rely_sampling i, 
                          Guarantee_sampling  i, Invariant_samp_spec i,UNIV]"      
apply (rule Call,(auto simp add: body_write reflexive_Guarantee_Send 
                                 write_not_empty_port_i 
                                 ))
  by (simp add: Sta_inv_ev)  

     
 lemma call_write_correct':
  " i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                  (Write_Message_S,
                   i) sat [
                           Invariant_samp_spec_not_i ch_id \<inter> \<lbrace>evnt (\<acute>locals ! i) = Write_Message_S\<rbrace>,  
                          Rely_sampling i, 
                          Guarantee_sampling  i, Invariant_samp_spec_not_i ch_id,UNIV]"
apply (rule Call,(auto simp add: body_write reflexive_Guarantee_Send 
                                 write_not_empty_port_not_i 
                                 ))  
   by (simp add:Sta_inv_not_i_ev) 
     
     
lemma call_read_correct:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
      (Read_Message_S,i) sat  [
                          Invariant_samp_spec i \<inter> \<lbrace>evnt (\<acute>locals ! i) = Read_Message_S\<rbrace> ,  
                          Rely_sampling i, 
                          Guarantee_sampling  i, Invariant_samp_spec i,UNIV]"      
apply (rule Call,(auto simp add: body_read reflexive_Guarantee_Send 
                                 read_not_empty_port_i 
                                 ))  
 by (simp add: Sta_inv_ev)  
     
 lemma call_read_correct':
  " i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                  (Read_Message_S,
                   i) sat  [                                      
                          (Invariant_samp_spec_not_i  ch_id) \<inter> \<lbrace>evnt (\<acute>locals ! i) = Read_Message_S\<rbrace>,  
                          Rely_sampling i, 
                          Guarantee_sampling  i, Invariant_samp_spec_not_i ch_id,UNIV]"   
apply (rule Call,(auto simp add: body_read reflexive_Guarantee_Send 
                                 read_not_empty_port_not_i
                                 ))  
  by (simp add:Sta_inv_not_i_ev)     
     

lemma execute'':
   "i < procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [
                          Invariant_samp_spec i,  
                          Rely_sampling i, 
                          Guarantee_sampling  i, Invariant_samp_spec i,UNIV]"   
unfolding execute_service_def  
  apply (rule If) 
  apply (auto simp add: sta_invariant_rely_send reflexive_Guarantee_Send dest: call_read_correct)
        
 apply (rule If, auto simp add:   reflexive_Guarantee_Send sta_not_event_inv, 
         auto dest: call_read_correct call_write_correct  intro:conseqPre) 
  apply (rule conseqPre, auto)             
  by  (rule Skip, auto simp add: sta_invariant_rely_send reflexive_Guarantee_Send)
  

               
lemma execute''':
   "i < procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [(Invariant_samp_spec_not_i  ch_id),  
                          Rely_sampling i, 
                          Guarantee_sampling  i, Invariant_samp_spec_not_i ch_id,UNIV]"   
  unfolding execute_service_def  
     apply (rule If, auto simp add:  reflexive_Guarantee_Send sta_invariant_samp_spec_not_i,         
         auto dest: call_read_correct'  intro:conseqPre) 
 apply (rule If, auto simp add:  reflexive_Guarantee_Send Sta_intro sta_invariant_samp_spec_not_i sta_not_event,         
         auto dest: call_read_correct' call_write_correct'  intro:conseqPre)  
 apply (rule conseqPre, auto)             
  by  (rule Skip, auto simp add: sta_invariant_samp_spec_not_i reflexive_Guarantee_Send)
 declare [[show_types]]
lemma execute':
   "i < procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{s. \<forall>ch_id. s\<in>Invariant_samp_spec_not_i  ch_id}, 
                                       Rely_sampling i, 
                                       Guarantee_sampling i,{s. \<forall>ch_id. s\<in>Invariant_samp_spec_not_i ch_id},UNIV]"       
proof-
  assume a0:"i < procs conf"  
  {fix ch_id  
   have f1:"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [(Invariant_samp_spec_not_i  ch_id),  
                          Rely_sampling i, 
                          Guarantee_sampling  i, Invariant_samp_spec_not_i ch_id,UNIV]"
     using execute''' a0  by auto
   then have f2:"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{s. \<forall>ch_id. s\<in>Invariant_samp_spec_not_i  ch_id}, 
                                       Rely_sampling i, 
                                       Guarantee_sampling i, Invariant_samp_spec_not_i ch_id,UNIV]"
    proof -
      have "{v. \<forall>n. (v::vars_commu) \<in> Invariant_samp_spec_not_i  n} \<subseteq> Invariant_samp_spec_not_i ch_id"
        by force
      then show ?thesis
        by (meson f1 LocalRG_HoareDef.conseqPrePost subset_eq)
    qed 
  } 
  then have f3:"\<forall>ch_id. \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{s. \<forall>ch_id. s\<in>Invariant_samp_spec_not_i ch_id}, 
                     Rely_sampling i, Guarantee_sampling i, Invariant_samp_spec_not_i ch_id,UNIV]" 
    by auto
  have s1:"{s. \<forall>ch_id. s\<in>Invariant_samp_spec_not_i  ch_id} = (\<Inter>ch_id. Invariant_samp_spec_not_i ch_id)"    
    by auto
  then have "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{s. \<forall>ch_id. s\<in>Invariant_samp_spec_not_i  ch_id}, 
                                       Rely_sampling i, 
                                       Guarantee_sampling i, (\<Inter>ch_id. Invariant_samp_spec_not_i ch_id),UNIV]"    
    using Conj_Inter[of UNIV] f3 by auto      
 then show ?thesis
   by (simp add: s1)
qed
  
        
 lemma execute:
   "i < procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{s. \<forall>ch_id. s\<in>Invariant_samp_spec_not_i  ch_id} \<inter> 
                                           Invariant_samp_spec  i, 
                                       Rely_sampling i, 
                                       Guarantee_sampling i, 
                                       {s. \<forall>ch_id. s\<in>Invariant_samp_spec_not_i  ch_id} \<inter> 
                                          Invariant_samp_spec i, UNIV]"   
  apply (rule Conj_post[of _ _ _ _ _ _ _ _ UNIV _ UNIV, simplified])      
   apply (frule execute',rule conseqPrePost,auto)    
   by (frule execute'',rule conseqPrePost,auto) 
     
 

      
lemma Send_Receive_Correct:
 "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
    (COBEGIN SCHEME [0 \<le> i < procs conf]
      (execute_service i, {s. \<forall>ch_id. s\<in>Invariant_samp_spec_not_i ch_id} \<inter> Invariant_samp_spec i,
      Rely_sampling i, Guarantee_sampling i,
     {s. \<forall>ch_id. s\<in>Invariant_samp_spec_not_i  ch_id} \<inter> Invariant_samp_spec i, \<lbrace> True \<rbrace>)
     COEND)
  SAT [Inv_QueCom, Id,
  {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, Inv_QueCom , \<lbrace> True \<rbrace>]"
apply (subgoal_tac "procs conf>0")                  
   apply (rule Parallel)              
        apply (auto simp add:   LocalRG_HoareDef.Pre_def LocalRG_HoareDef.Rely_def 
                                Com_def Guar_def Post_def Abr_def execute,
            (auto simp add: Id_def Rely_sampling_def Rely_sampling_com_def state_conf_def )[1])
        apply (simp add: Guarantee_samplingQ)         
        apply (auto simp add: Guarantee_sampling_def  intro: n_n)
    apply (auto simp add:Inv_QueCom_def  Invariant_samp_spec_not_i_def  Invariant_samp_spec_def)[2]    
  unfolding Invariant_samp_spec_not_i_def Inv_QueCom_def  Invariant_samp_spec_def 
 by force
end      
  