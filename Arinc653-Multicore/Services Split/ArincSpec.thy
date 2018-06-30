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
theory ArincSpec
imports "ArincMultiCoreState" ArincSpec_com_queue_insert ArincSpec_com_queue_clear ArincSpec_com_queue_remove
begin 
  
section {* tests *}
 
primrec events::"Evnt \<Rightarrow> nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults,Events) com"
where 
"events Send_Message_Q m = (send_q_message_i m)"
|"events Receive_Message_Q  m = (receive_q_message_i m)"
|"events Clear_Message_Q m = (clear_q_message_i m)"


subsection {* mapping from parameterized event to list *}


definition execute_service :: "nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults,Events) com"
where
"execute_service i \<equiv> 
  IF evnt ((\<acute>locals)!i) = Send_Message_Q  THEN    
     Call (Send_Message_Q,i)
  ELSE IF evnt ((\<acute>locals)!i) = Receive_Message_Q  THEN    
     Call (Receive_Message_Q,i)
  ELSE IF evnt ((\<acute>locals)!i) = Clear_Message_Q  THEN    
     Call (Clear_Message_Q,i)
  FI
  FI
FI
"  
  
definition \<Gamma> :: " (Evnt\<times>nat) \<Rightarrow> ((vars,(Evnt\<times>nat),Faults,Events) com) option"
where
"
\<Gamma> \<equiv> (\<lambda> (s,m). if (m<procs conf) then Some (events s m) else None)
"

lemma body_send:"i < procs conf \<Longrightarrow>  \<Gamma> (Send_Message_Q,i) = Some (send_q_message_i i)"
  unfolding \<Gamma>_def by auto
    
lemma body_receive:"i < procs conf \<Longrightarrow>  \<Gamma> (Receive_Message_Q,i) = Some (receive_q_message_i i)"
  unfolding \<Gamma>_def by auto
    
 lemma body_clear:"i < procs conf \<Longrightarrow>  \<Gamma> (Clear_Message_Q,i) = Some (clear_q_message_i i)"
  unfolding \<Gamma>_def by auto

subsection {* correctness on the call for each event based on the correctness of the body 
             of the functions*}
lemma call_send_correct:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
      (Send_Message_Q,i) sat [ab1 B adds rems i  \<inter>
                          \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace>, Rely i, 
                          Guarantee  i, Post_Arinc_i B adds rems i,UNIV]"      
apply (rule Call,(auto simp add: body_send reflexive_Guarantee_Send 
                                 send_correct reflexive_Guarantee_Send'
                                 ))  
 by (solve_sta_rec_send "ab1 B adds rems i") 
     
 lemma call_send_correct':
  " i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                  (Send_Message_Q,
                   i) sat [Pre_QueCom_ch B adds rems ch_id \<inter>
                           \<lbrace>evnt (\<acute>locals ! i) =
                            Send_Message_Q\<rbrace>, ArincMultiCoreState.Rely
                                              i, Guarantee i, Pre_QueCom_ch B adds rems ch_id,UNIV]"
apply (rule Call,(auto simp add: body_send reflexive_Guarantee_Send 
                                 send_correct' reflexive_Guarantee_Send'
                                 ))  
   by (solve_sta_rec_send "Pre_QueCom_ch B adds rems ch_id") 
     
     
lemma call_receive_correct:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
      (Receive_Message_Q,i) sat [ab1 B adds rems i  \<inter>
                          \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>, Rely i, 
                          Guarantee  i, Post_Arinc_i B adds rems i,UNIV]"      
apply (rule Call,(auto simp add: body_receive reflexive_Guarantee_Send 
                                 receive_correct reflexive_Guarantee_Send'
                                 ))  
 by (solve_sta_rec_send "ab1 B adds rems i") 
     
 lemma call_receive_correct':
  " i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                  (Receive_Message_Q,
                   i) sat [Pre_QueCom_ch B adds rems ch_id \<inter>
                           \<lbrace>evnt (\<acute>locals ! i) =
                            Receive_Message_Q\<rbrace>, ArincMultiCoreState.Rely
                                              i, Guarantee i, Pre_QueCom_ch B adds rems ch_id,UNIV]"
apply (rule Call,(auto simp add: body_receive reflexive_Guarantee_Send 
                                 receive_correct' reflexive_Guarantee_Send'
                                 ))  
   by (solve_sta_rec_send "Pre_QueCom_ch B adds rems ch_id")    
     
lemma call_clear_correct:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
      (Clear_Message_Q,i) sat [ab1 B adds rems i  \<inter>
                          \<lbrace>evnt (\<acute>locals ! i) = Clear_Message_Q\<rbrace>, Rely i, 
                          Guarantee  i, Post_Arinc_i B adds rems i,UNIV]"      
apply (rule Call,(auto simp add: body_clear reflexive_Guarantee_Send 
                                 clear_correct reflexive_Guarantee_Send'
                                 ))  
 by (solve_sta_rec_send "ab1 B adds rems i") 
     
 lemma call_clear_correct':
  " i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                  (Clear_Message_Q,
                   i) sat [Pre_QueCom_ch B adds rems ch_id \<inter>
                           \<lbrace>evnt (\<acute>locals ! i) =
                            Clear_Message_Q\<rbrace>, ArincMultiCoreState.Rely
                                              i, Guarantee i, Pre_QueCom_ch B adds rems ch_id,UNIV]"
apply (rule Call,(auto simp add: body_clear reflexive_Guarantee_Send 
                                 clear_correct' reflexive_Guarantee_Send'
                                 ))  
   by (solve_sta_rec_send "Pre_QueCom_ch B adds rems ch_id")         
     
lemma execute'':
   "i < procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [ab1 B adds rems i, 
                                       Rely i, 
                                       Guarantee i, Post_Arinc_i B adds rems i,UNIV]"   
unfolding execute_service_def  
  apply (rule If, auto simp add:  reflexive_Guarantee_Send',
         solve_sta_rec_send "ab1 B adds rems i", 
         auto dest: call_send_correct call_receive_correct call_clear_correct intro:conseqPre) 
 apply (rule If, auto simp add:  reflexive_Guarantee_Send',
         solve_sta_rec_send "ab1 B adds rems i", 
         auto dest: call_send_correct call_receive_correct call_clear_correct intro:conseqPre)
 apply (rule If, auto simp add:  reflexive_Guarantee_Send',
         solve_sta_rec_send "ab1 B adds rems i", 
         auto dest: call_send_correct call_receive_correct call_clear_correct intro:conseqPre) 
        apply (rule Conseq, clarify)
  by (meson Evnt.exhaust)  

               
lemma execute''':
   "i < procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [Pre_QueCom_ch B adds rems ch_id, 
                                       Rely i, 
                                       Guarantee i, Pre_QueCom_ch B adds rems ch_id,UNIV]"   
  unfolding execute_service_def  
     apply (rule If, auto simp add:  reflexive_Guarantee_Send',
         solve_sta_rec_send  "Pre_QueCom_ch B adds rems ch_id", 
         auto dest: call_send_correct' call_receive_correct' call_clear_correct' intro:conseqPre)
 apply (rule If, auto simp add:  reflexive_Guarantee_Send',
         solve_sta_rec_send "Pre_QueCom_ch B adds rems ch_id", 
         auto dest: call_send_correct' call_receive_correct' call_clear_correct' intro:conseqPre)
 apply (rule If, auto simp add:  reflexive_Guarantee_Send',
         solve_sta_rec_send "Pre_QueCom_ch B adds rems ch_id", 
         auto dest: call_send_correct' call_receive_correct' call_clear_correct' intro:conseqPre)   
  apply (rule Conseq, clarify)
  by (meson Evnt.exhaust)

 
      
lemma execute':
   "i < procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{s. \<forall>ch_id. s\<in>Pre_QueCom_ch B adds rems ch_id}, 
                                       Rely i, 
                                       Guarantee i,{s. \<forall>ch_id. s\<in>Pre_QueCom_ch B adds rems ch_id},UNIV]"       
proof-
  assume a0:"i < procs conf"  
  {fix ch_id  
   have f1:"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [Pre_QueCom_ch B adds rems ch_id, 
                                       Rely i, 
                                       Guarantee i, Pre_QueCom_ch B adds rems ch_id,UNIV]"
     using execute''' a0  by auto
   then have f2:"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{s. \<forall>ch_id. s\<in>Pre_QueCom_ch B adds rems ch_id}, 
                                       Rely i, 
                                       Guarantee i, Pre_QueCom_ch B adds rems ch_id,UNIV]"
    proof -
      have "{v. \<forall>n. (v::vars) \<in> Pre_QueCom_ch B adds rems n} \<subseteq> Pre_QueCom_ch B adds rems ch_id"
        by force
      then show ?thesis
        by (meson f1 LocalRG_HoareDef.conseqPrePost subset_eq)
    qed 
  } 
  then have f3:"\<forall>ch_id. \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{s. \<forall>ch_id. s\<in>Pre_QueCom_ch B adds rems ch_id}, 
                     Rely i, Guarantee i, Pre_QueCom_ch B adds rems ch_id,UNIV]" 
    by auto
  have s1:"{s. \<forall>ch_id. s\<in>Pre_QueCom_ch B adds rems ch_id} = (\<Inter>ch_id. Pre_QueCom_ch B adds rems ch_id)"    
    by auto
  then have "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{s. \<forall>ch_id. s\<in>Pre_QueCom_ch B adds rems ch_id}, 
                                       Rely i, 
                                       Guarantee i, (\<Inter>ch_id. Pre_QueCom_ch B adds rems ch_id),UNIV]"    
    using Conj_Inter[of UNIV] f3 by auto      
 then show ?thesis
   by (simp add: s1)
qed
  
        
 lemma execute:
   "i < procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{s. \<forall>ch_id. s\<in>Pre_QueCom_ch B adds rems ch_id} \<inter> ab1 B adds rems i, 
                                       Rely i, 
                                       Guarantee i, 
                                       {s. \<forall>ch_id. s\<in>Pre_QueCom_ch B adds rems ch_id} \<inter> Post_Arinc_i B adds rems i, UNIV]"   
  apply (rule Conj_post[of _ _ _ _ _ _ _ _ UNIV _ UNIV, simplified])      
   apply (frule execute',rule conseqPrePost,auto)    
   by (frule execute'',rule conseqPrePost,auto) 
     
 

      
lemma Send_Receive_Correct:
 "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
    (COBEGIN SCHEME [0 \<le> i < procs conf]
      (execute_service i, {s. \<forall>ch_id. s\<in>Pre_QueCom_ch B adds rems ch_id} \<inter> ab1 B adds rems i,
      Rely i, Guarantee i,
     {s. \<forall>ch_id. s\<in>Pre_QueCom_ch B adds rems ch_id} \<inter> Post_Arinc_i B adds rems i, \<lbrace> True \<rbrace>)
     COEND)
  SAT [Inv_QueCom  B adds rems, Id,
  {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, Inv_QueCom  B adds rems, \<lbrace> True \<rbrace>]"
apply (subgoal_tac "procs conf>0")                  
   apply (rule Parallel)              
        apply (auto simp add:   LocalRG_HoareDef.Pre_def LocalRG_HoareDef.Rely_def 
                                Com_def Guar_def Post_def Abr_def execute,
            (auto simp add: Id_def Rely_def Rely_Send_Receive_def state_conf_def )[1])
         apply (auto simp add: Guar_in_Rely_i)
        apply (auto simp add: Guarantee_def  intro: n_n)
    apply (auto simp add:Inv_QueCom_def Pre_QueCom_ch_def Inv_QueCom_ch_def  Invariant_def)[2]    
  unfolding Pre_QueCom_ch_def Inv_QueCom_ch_def Inv_QueCom_def Post_Arinc_i_def Invariant_def
 by force
end      
  