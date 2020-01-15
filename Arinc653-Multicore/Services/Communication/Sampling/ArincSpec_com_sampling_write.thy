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
theory ArincSpec_com_sampling_write
imports "ArincSampling" 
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

subsection {* send queuing message param *}

definition write_s_message_i::"nat \<Rightarrow> (vars_commu,(Evnt\<times>nat),Faults,Events) com"
where
"write_s_message_i i \<equiv>
   IF (\<not> (p_sampling conf \<acute>communication (pt (\<acute>locals!i)))) \<or>  
       (\<not> (p_source conf \<acute>communication (pt (\<acute>locals!i)))) \<or>
       (\<not> port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals!i))) (pt (\<acute>locals!i))) \<or> 
       ( \<not> port_open \<acute>communication (pt (\<acute>locals!i))) \<or>
       ( \<not> (snd (msg (\<acute>locals!i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals!i)))) \<or>   
       ( \<not> (snd (msg (\<acute>locals!i)) > 0)) 
    THEN
        \<acute>locals :==\<^sub>E\<^sub>V \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 0\<rparr>)]
   ELSE       
     (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (port_get_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) = 0)
        (\<acute>communication :==\<^sub>s (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) (i+1))));;
     AWAIT True      
       (\<acute>communication :==\<^sub>s 
          port_insert_message conf \<acute>communication (pt (\<acute>locals!i)) (msg (\<acute>locals!i)) (msg_t (\<acute>locals!i))  ;;\<^sub>s       
       \<acute>communication :==\<^sub>s (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) 0);;\<^sub>s
       \<acute>locals :==\<^sub>s \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 1\<rparr>)])            
   FI                  
"


lemma modify_mutex_send_guarantee: 
   "i < procs conf \<Longrightarrow> state_conf s  \<Longrightarrow>   
   p_sampling conf (communication_' s) (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = 0 \<Longrightarrow>   
   (Normal s, Normal (s\<lparr>communication_' := 
          port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>))
      \<in> Guarantee_sampling i "
  unfolding state_conf_def Guarantee_sampling_def Guarantee_sampling_com_def Guarantee_sampling_chan_def  
               port_set_mutex_def 
                port_get_mutex_def channel_get_mutex_def chan_queuing_def channel_get_messages_def
              channel_set_mutex_def ch_id_sampling_def p_sampling_def chan_sampling_def
              Let_def port_exists_def    
  by auto

lemma modify_mut_inv:
   "i< procs conf \<Longrightarrow> 
    port_open (communication_' x) (pt (locals_' x ! i))  \<Longrightarrow>
   x\<in> Invariant_samp_spec  i \<Longrightarrow> 
   x' = x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) m\<rparr> \<Longrightarrow>
   x' \<in> Invariant_samp_spec i"
 by (auto simp add: Invariant_samp_spec_def state_conf_def port_exists_def
    port_set_mutex_def channel_set_mutex_def Let_def chan_queuing_def chan_sampling_def    
    samp_spec_def channel_empty_def channel_get_bufsize_def channel_get_messages_def port_channel_def
    port_in_channel_def port_id_name_def)    
      
lemma Invariant_samp_spec:
 assumes a0:" i < Sys_Config.procs conf" and
         a1:"V \<in> Invariant_samp_spec i" and
         a2:"port_get_mutex conf (communication_' V) (pt (locals_' V ! i)) = Suc i" and
         a3:"evnt (locals_' V ! i) = Write_Message_S" and
         a4:"snd (msg (locals_' V ! i)) \<le> port_max_size conf (communication_' V) (pt (locals_' V ! i))" and
         a5:"port_open (communication_' V) (pt (locals_' V ! i))" and
         a6:"port_id_in_part conf (communication_' V) (current i (schedule ((locals_' V) ! i))) (pt ((locals_' V) ! i))" and
         a7:"p_source conf (communication_' V) (pt ((locals_' V) ! i))" and
         a8:"p_sampling conf (communication_' V) (pt ((locals_' V) ! i))" and
         a9:"0 < snd (msg ((locals_' V) ! i))"
   shows "V\<lparr>communication_' :=
             port_set_mutex conf
              (port_insert_message conf (communication_' V) (pt ((locals_' V) ! i)) (msg ((locals_' V) ! i))
                (msg_t ((locals_' V) ! i)))
              (pt ((locals_' V) ! i)) 0,
             locals_' := (locals_' V)[i := ((locals_' V) ! i)\<lparr>ret_n := Suc 0\<rparr>]\<rparr>
         \<in> Invariant_samp_spec i"
  using a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    unfolding Invariant_samp_spec_def state_conf_def channel_set_messages_def 
      channel_insert_message_def Let_def port_insert_message_def channel_set_mutex_def 
          port_set_mutex_def   chan_queuing_def chan_sampling_def port_exists_def
          samp_spec_def ch_id_sampling_def channel_empty_def channel_get_bufsize_def 
      channel_get_messages_def port_exists_def
     apply (case_tac "data (the (chans (communication_' V)
             (port_channel conf  (communication_' V) (pt (locals_' V! i)))))")
   unfolding port_channel_def port_in_channel_def  port_id_name_def port_exists_def
   by auto  
     
lemma Sta_inv_ev:"i < Sys_Config.procs conf \<Longrightarrow> 
  Sta (Invariant_samp_spec i \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace>) (Rely_sampling i)"
using sta_ev sta_invariant_rely_send by (fastforce intro: Sta_intro)  

lemma sta_cond: "LocalRG_HoareDef.Sta
     (- \<lbrace>snd (msg (\<acute>locals ! i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_open \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals ! i))) (pt (\<acute>locals ! i)) \<longrightarrow>
         p_source conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         p_sampling conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow> snd (msg (\<acute>locals ! i)) = 0\<rbrace>)
     (Rely_sampling i)"  
  unfolding  Rely_sampling_def Sta_def  port_id_in_part_def port_open_def 
    Let_def port_channel_def port_in_channel_def port_id_name_def port_max_size_def
    p_source_def p_sampling_def port_exists_def
   apply auto
  unfolding  Rely_sampling_com_def Let_def by auto
    
lemma Sta_inv_cond:"i < Sys_Config.procs conf \<Longrightarrow> 
  Sta ( Invariant_samp_spec i \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace> \<inter>
        - \<lbrace>snd (msg (\<acute>locals ! i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_open \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals ! i))) (pt (\<acute>locals ! i)) \<longrightarrow>
         p_source conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         p_sampling conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow> snd (msg (\<acute>locals ! i)) = 0\<rbrace>) (Rely_sampling i)"
  using sta_cond Sta_inv_ev by (fastforce intro: Sta_intro)    
    
 lemma sta_not_cond_inv_mut:
 "LocalRG_HoareDef.Sta
     (\<lbrace>port_open \<acute>communication (pt (\<acute>locals ! i))  \<rbrace> \<inter>
      \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace>)
     (Rely_sampling i)"     
  unfolding  Rely_sampling_def  Sta_def Rely_sampling_com_def 
      port_get_mutex_def channel_get_mutex_def port_exists_def
   Let_def port_channel_def port_in_channel_def port_id_name_def port_open_def 
  apply auto 
  by auto
  
    
lemma Sta_inv_cond_inv_mut:
  "i < Sys_Config.procs conf \<Longrightarrow>
    LocalRG_HoareDef.Sta
     ( Invariant_samp_spec i \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace> \<inter>
      - \<lbrace>snd (msg (\<acute>locals ! i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_open \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals ! i))) (pt (\<acute>locals ! i)) \<longrightarrow>
         p_source conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         p_sampling conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow> snd (msg (\<acute>locals ! i)) = 0\<rbrace> \<inter>
      \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace>)
     (Rely_sampling i)"
   by (auto intro: subst[of "Invariant_samp_spec i \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace> \<inter>
      - \<lbrace>snd (msg (\<acute>locals ! i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_open \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals ! i))) (pt (\<acute>locals ! i)) \<longrightarrow>
         p_source conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         p_sampling conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow> snd (msg (\<acute>locals ! i)) = 0\<rbrace> \<inter>      
      (\<lbrace>port_open \<acute>communication (pt (\<acute>locals ! i))\<rbrace>  \<inter> 
        \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace>)"]
       dest:  Sta_intro[OF Sta_inv_cond sta_not_cond_inv_mut])
                     
lemma Guarantee_read:
  " i < Sys_Config.procs conf \<Longrightarrow>
         V \<in> Invariant_samp_spec i \<Longrightarrow>
         port_get_mutex conf (communication_' V) (pt ((locals_' V) ! i)) = Suc i \<Longrightarrow>         
         snd (msg ((locals_' V) ! i)) \<le> port_max_size conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         port_open (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         p_source conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         p_sampling conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         0 < snd (msg ((locals_' V) ! i)) \<Longrightarrow>
         (Normal V,
          Normal
           (V\<lparr>communication_' :=
                port_set_mutex conf
                 (port_insert_message conf (communication_' V) (pt ((locals_' V) ! i)) (msg ((locals_' V) ! i))
                   (msg_t ((locals_' V) ! i)))
                 (pt ((locals_' V) ! i)) 0,
                locals_' := (locals_' V)[i := ((locals_' V) ! i)\<lparr>ret_n := Suc 0\<rparr>]\<rparr>))
         \<in> Guarantee_sampling i"
 unfolding Guarantee_sampling_def Guarantee_sampling_com_def Guarantee_sampling_chan_def
             port_get_mutex_def channel_get_mutex_def   
           Let_def state_conf_def  port_exists_def Invariant_samp_spec_def samp_spec_def
             channel_set_messages_def  ch_id_sampling_def
          channel_insert_message_def port_insert_message_def channel_set_mutex_def 
          port_set_mutex_def chan_queuing_def chan_sampling_def port_max_size_def
              channel_get_messages_def port_exists_def
        apply (case_tac "data (the (chans (communication_' V)
             (port_channel conf  (communication_' V) (pt (locals_' V ! i)))))")   
       unfolding port_exists_def port_channel_def port_in_channel_def  port_id_name_def
    apply auto      
   using  no_c_sampling_queuing by fastforce 
     
     
lemma write_not_empty_port_i:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> write_s_message_i i sat [
                           Invariant_samp_spec i \<inter>\<lbrace>evnt (\<acute>locals ! i) = Write_Message_S\<rbrace>,  
                          Rely_sampling i, 
                          Guarantee_sampling  i, Invariant_samp_spec i,UNIV]"   
apply (simp add: Norm_def write_s_message_i_def reflexive_Guarantee_Send)
  apply (rule If,(auto simp add: reflexive_Guarantee_Send))
    apply (simp add: Sta_inv_ev)                         
    apply (rule conseqPre[where p'="Invariant_samp_spec i \<inter> \<lbrace>evnt (\<acute>locals ! i) = Write_Message_S\<rbrace>"]) 
    apply (rule Basic)
       apply (simp add: Sta_inv_ev)
      apply (simp add: sta_invariant_rely_send)
     apply (auto simp add:  Invariant_samp_spec_def state_conf_def  
             Guarantee_sampling_def Guarantee_sampling_com_def Guarantee_sampling_chan_def)[1]
         apply (auto simp add: state_conf_def Invariant_samp_spec_def samp_spec_def)[2]  
  apply (rule conseqPre[where p'=" Invariant_samp_spec i  \<inter> \<lbrace>evnt (\<acute>locals ! i) = Write_Message_S\<rbrace>\<inter>
                                    - \<lbrace>snd (msg (\<acute>locals ! i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       port_open \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals ! i)))
                                         (pt (\<acute>locals ! i)) \<longrightarrow>
                                       p_source conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       p_sampling conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       snd (msg (\<acute>locals ! i)) = 0\<rbrace>"]) 
   apply auto
apply (rule Seq[where q=" Invariant_samp_spec i \<inter> \<lbrace>evnt (\<acute>locals ! i) = Write_Message_S\<rbrace> \<inter>
                                    -\<lbrace>snd (msg (\<acute>locals ! i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       port_open \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals ! i)))
                                         (pt (\<acute>locals ! i)) \<longrightarrow>
                                       p_source conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       p_sampling conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       snd (msg (\<acute>locals ! i)) = 0\<rbrace>  \<inter> 
                                      \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = (Suc i)\<rbrace> "], 
            (auto simp add: reflexive_Guarantee_Send))
     apply (rule sta_uni, assumption?)
    apply (simp add: Sta_inv_cond)
   apply (rule Await)           
       apply (simp add: sta_uni Sta_inv_cond Sta_inv_cond_inv_mut pre_s_ev_read_def Sta_inv_ev)+
   apply vcg                                      
    apply (auto intro: port_get_set_mutex)[1]
    apply (simp add: modify_mutex_send_guarantee Invariant_samp_spec_def)
       apply (simp add: modify_mut_inv) 
    apply (auto simp add:   
        port_id_in_part_def p_source_def channel_id_get_source_def port_name_in_channel_def
        port_channel_def port_in_channel_def
        port_id_name_def port_exists_def Let_def port_set_mutex_def p_sampling_def 
        port_open_def port_max_size_def)[5]  
  apply (rule Await)
     apply (simp add: pre_s_ev_read_def sta_uni Sta_inv_ev Sta_inv_cond_inv_mut sta_invariant_rely_send)+  
  apply vcg            
  apply auto
  by (auto simp add: Guarantee_read Invariant_samp_spec)
    
lemma invariant_samp_spec_not_i_guar:
     "i < Sys_Config.procs conf \<Longrightarrow>
         V \<in> Invariant_samp_spec_not_i ch_id \<Longrightarrow>
         port_get_mutex conf (communication_' V) (pt ((locals_' V) ! i)) = Suc i \<Longrightarrow>
         evnt ((locals_' V) ! i) = Write_Message_S \<Longrightarrow>
         snd (msg ((locals_' V) ! i)) \<le> port_max_size conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         port_open (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         port_id_in_part conf (communication_' V) (current i (schedule ((locals_' V) ! i))) (pt ((locals_' V) ! i)) \<Longrightarrow>
         p_source conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         p_sampling conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         0 < snd (msg ((locals_' V) ! i)) \<Longrightarrow>
         (Normal V,
          Normal
           (V\<lparr>communication_' :=
                port_set_mutex conf
                 (port_insert_message conf (communication_' V) (pt ((locals_' V) ! i)) (msg ((locals_' V) ! i))
                   (msg_t ((locals_' V) ! i)))
                 (pt ((locals_' V) ! i)) 0,
                locals_' := (locals_' V)[i := ((locals_' V) ! i)\<lparr>ret_n := Suc 0\<rparr>]\<rparr>))
         \<in> Guarantee_sampling i"    
       unfolding Guarantee_sampling_def Guarantee_sampling_com_def Guarantee_sampling_chan_def
             port_get_mutex_def channel_get_mutex_def   
           Let_def state_conf_def  port_exists_def Invariant_samp_spec_not_i_def samp_spec_def
             channel_set_messages_def  ch_id_sampling_def
          channel_insert_message_def port_insert_message_def channel_set_mutex_def 
          port_set_mutex_def chan_queuing_def chan_sampling_def port_max_size_def
              channel_get_messages_def p_sampling_def
        apply (case_tac "data (the (chans (communication_' V)
             (port_channel conf  (communication_' V) (pt ((locals_' V) ! i)))))")   
       unfolding port_exists_def port_channel_def port_in_channel_def  port_id_name_def
    apply auto
       using no_c_sampling_queuing by fastforce+ 
        
 lemma state_conf_samp_spec:
 "i < Sys_Config.procs conf \<Longrightarrow>
         V \<in> Invariant_samp_spec_not_i ch_id \<Longrightarrow>
         port_get_mutex conf (communication_' V) (pt ((locals_' V) ! i)) = Suc i \<Longrightarrow>
         evnt ((locals_' V) ! i) = Write_Message_S \<Longrightarrow>
         snd (msg ((locals_' V) ! i)) \<le> port_max_size conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         port_open (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         port_id_in_part conf (communication_' V) (current i (schedule ((locals_' V) ! i))) (pt ((locals_' V) ! i)) \<Longrightarrow>
         p_source conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         p_sampling conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         0 < snd (msg ((locals_' V) ! i)) \<Longrightarrow>
         state_conf (V\<lparr>communication_' :=
             port_set_mutex conf
              (port_insert_message conf (communication_' V) (pt ((locals_' V) ! i)) (msg ((locals_' V) ! i))
                (msg_t ((locals_' V) ! i)))
              (pt ((locals_' V) ! i)) 0,
             locals_' := (locals_' V)[i := ((locals_' V) ! i)\<lparr>ret_n := Suc 0\<rparr>]\<rparr>)"
 unfolding Invariant_samp_spec_not_i_def state_conf_def channel_set_messages_def 
      channel_insert_message_def Let_def port_insert_message_def channel_set_mutex_def 
          port_set_mutex_def   chan_queuing_def chan_sampling_def port_exists_def
          samp_spec_def ch_id_sampling_def channel_empty_def channel_get_bufsize_def 
      channel_get_messages_def p_sampling_def ch_id_sampling_def port_max_size_def
     apply (case_tac "data (the (chans (communication_' V)
             (port_channel conf  (communication_' V) (pt (locals_' V! i)))))")
    unfolding port_exists_def port_channel_def port_in_channel_def  port_id_name_def
    by auto
  
 lemma state_conf_samp_spec1:
 assumes a0:"i < Sys_Config.procs conf" and
         a1:"V \<in> Invariant_samp_spec_not_i ch_id" and
         a2:"port_get_mutex conf (communication_' V) (pt (locals_' V ! i)) = Suc i" and
         a3:"evnt (locals_' V ! i) = Write_Message_S" and
         a4:"snd (msg (locals_' V ! i)) \<le> port_max_size conf (communication_' V) (pt (locals_' V ! i))" and
         a5:"port_open (communication_' V) (pt (locals_' V ! i))" and
         a6:"port_id_in_part conf (communication_' V) (current i (schedule (locals_' V ! i))) (pt (locals_' V ! i))" and
         a7:"p_source conf (communication_' V) (pt ((locals_' V) ! i))" and
         a8:"p_sampling conf (communication_' V) (pt ((locals_' V) ! i))" and
         a9:"0 < snd (msg ((locals_' V) ! i))" and
        a10:"V'= (V\<lparr>communication_' :=
             port_set_mutex conf
              (port_insert_message conf (communication_' V) (pt ((locals_' V) ! i)) (msg ((locals_' V) ! i))
                (msg_t ((locals_' V) ! i)))
              (pt ((locals_' V) ! i)) 0,
             locals_' := (locals_' V)[i := ((locals_' V) ! i)\<lparr>ret_n := Suc 0\<rparr>]\<rparr>)" 
        shows "
       (\<nexists>j. j<procs conf \<and> 
              ch_id = port_channel conf (communication_' V') (pt (locals_' V' !j))) \<longrightarrow>
         samp_spec ch_id V' "
  proof-
    have state: "state_conf V" using a1 unfolding Invariant_samp_spec_not_i_def 
      by auto
    have state_v':"state_conf V'"
      using a0 a1 a10 a2 a3 a4 a5 a6 a7 a8 a9 state_conf_samp_spec by blast
    have procs_len:"procs conf = length (locals_' V)" using a1 
      unfolding Invariant_samp_spec_not_i_def state_conf_def
        by auto
    then have i_len:"i < length (locals_' V)" using a0 a1 
      by auto
    {assume b0:"(\<nexists>j. j<procs conf \<and> 
              ch_id = port_channel conf (communication_' V') (pt (locals_' V' !j)))"
      then have "samp_spec ch_id V"
        using i_len a1 a10 procs_len
        unfolding Invariant_samp_spec_not_i_def port_set_mutex_def Let_def port_insert_message_def
        apply (auto simp add: port_exists_def port_channel_def port_in_channel_def port_id_name_def port_insert_message_def )
        apply (case_tac "i=j") by auto
      then obtain ch where 
        spec:"chans (communication_' V) ch_id = Some ch \<and> 
         ch_id_sampling conf ch_id \<and> (\<not> channel_empty (communication_' V) ch_id)"  
        unfolding  samp_spec_def by auto
      then have "\<exists>ch. chans (communication_' V') ch_id = Some ch"
        using spec state_v'
        unfolding ch_id_sampling_def  state_conf_def
        by auto
     moreover have "(\<not> channel_empty (communication_' V') ch_id)"
       using b0 a10 procs_len i_len spec
         unfolding Let_def port_insert_message_def  channel_empty_def channel_get_bufsize_def
          port_set_mutex_def port_exists_def port_channel_def port_in_channel_def  port_id_name_def
         by auto
      ultimately have "samp_spec ch_id V'" 
          using spec unfolding samp_spec_def by auto
      } thus ?thesis by auto
  qed
      
 lemma Invariant_not_i_samp_spec:
   "i < Sys_Config.procs conf \<Longrightarrow>
         V \<in> Invariant_samp_spec_not_i ch_id \<Longrightarrow>
         port_get_mutex conf (communication_' V) (pt ((locals_' V) ! i)) = Suc i \<Longrightarrow>
         evnt ((locals_' V) ! i) = Write_Message_S \<Longrightarrow>
         snd (msg ((locals_' V) ! i)) \<le> port_max_size conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         port_open (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         port_id_in_part conf (communication_' V) (current i (schedule ((locals_' V) ! i))) (pt ((locals_' V) ! i)) \<Longrightarrow>
         p_source conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         p_sampling conf (communication_' V) (pt ((locals_' V) ! i)) \<Longrightarrow>
         0 < snd (msg ((locals_' V) ! i)) \<Longrightarrow>
         V\<lparr>communication_' :=
             port_set_mutex conf
              (port_insert_message conf (communication_' V) (pt ((locals_' V) ! i)) (msg ((locals_' V) ! i))
                (msg_t ((locals_' V) ! i)))
              (pt ((locals_' V) ! i)) 0,
             locals_' := (locals_' V)[i := ((locals_' V) ! i)\<lparr>ret_n := Suc 0\<rparr>]\<rparr>
         \<in> Invariant_samp_spec_not_i ch_id"   
  apply (frule state_conf_samp_spec1, assumption+, simp) 
   apply (frule  state_conf_samp_spec,assumption+)
   unfolding Invariant_samp_spec_not_i_def 
     by auto
    
         
lemma Sta_inv_not_i_ev:"i < Sys_Config.procs conf \<Longrightarrow> 
  Sta ( Invariant_samp_spec_not_i ch_id \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace>) (Rely_sampling i)"
using sta_ev sta_invariant_samp_spec_not_i by (fastforce intro: Sta_intro) 

lemma Sta_inv_not_i_cond: "i < Sys_Config.procs conf \<Longrightarrow>
    LocalRG_HoareDef.Sta
     ( Invariant_samp_spec_not_i ch_id \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace> \<inter>
     - \<lbrace>snd (msg (\<acute>locals ! i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_open \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals ! i))) (pt (\<acute>locals ! i)) \<longrightarrow>
         p_source conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         p_sampling conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow> snd (msg (\<acute>locals ! i)) = 0\<rbrace>)
     (Rely_sampling i)"
  using sta_cond Sta_inv_not_i_ev by (fastforce intro: Sta_intro)
  
lemma  invariant_samp_spec_not_i_ret_upd: 
       "i < Sys_Config.procs conf \<Longrightarrow>
        x \<in> Invariant_samp_spec_not_i ch_id \<Longrightarrow>
        evnt ((locals_' x) ! i) = ev \<Longrightarrow>
        x\<lparr>locals_' := (locals_' x)[i := ((locals_' x) ! i)\<lparr>ret_n := 0\<rparr>]\<rparr> \<in> Invariant_samp_spec_not_i ch_id"
  unfolding state_conf_def Invariant_samp_spec_not_i_def samp_spec_def     
    apply clarsimp
    apply (case_tac "i=j")
  by auto
    
lemma modify_mut_inv_not_i:
   "i< procs conf \<Longrightarrow> 
    port_open (communication_' x) (pt (locals_' x ! i))  \<Longrightarrow>
   x\<in>  Invariant_samp_spec_not_i ch_id  \<Longrightarrow> 
   x' = x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) m\<rparr> \<Longrightarrow>
   x' \<in> Invariant_samp_spec_not_i ch_id"
 by (auto simp add: Invariant_samp_spec_not_i_def state_conf_def  port_exists_def
    port_set_mutex_def channel_set_mutex_def Let_def chan_queuing_def chan_sampling_def    
    samp_spec_def channel_empty_def  port_channel_def port_in_channel_def port_id_name_def)       
    
lemma Sta_inv_not_i_cond_inv_mut:"i < Sys_Config.procs conf \<Longrightarrow>
    LocalRG_HoareDef.Sta
     ( Invariant_samp_spec_not_i ch_id \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace> \<inter>
      - \<lbrace>snd (msg (\<acute>locals ! i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_open \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals ! i))) (pt (\<acute>locals ! i)) \<longrightarrow>
         p_source conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         p_sampling conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow> snd (msg (\<acute>locals ! i)) = 0\<rbrace> \<inter>
      \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace>)
     (Rely_sampling i) "
 by (auto intro: subst[of " Invariant_samp_spec_not_i ch_id \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace> \<inter>
      - \<lbrace>snd (msg (\<acute>locals ! i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_open \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals ! i))) (pt (\<acute>locals ! i)) \<longrightarrow>
         p_source conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
         p_sampling conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow> snd (msg (\<acute>locals ! i)) = 0\<rbrace> \<inter>      
      (\<lbrace>port_open \<acute>communication (pt (\<acute>locals ! i))\<rbrace>  \<inter> 
        \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace>)"]
       dest:  Sta_intro[OF Sta_inv_not_i_cond sta_not_cond_inv_mut])
 
lemma write_not_empty_port_not_i:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> write_s_message_i i sat [
                          Invariant_samp_spec_not_i ch_id \<inter>  \<lbrace>evnt (\<acute>locals ! i) = Write_Message_S\<rbrace>,  
                          Rely_sampling i, 
                          Guarantee_sampling  i, Invariant_samp_spec_not_i ch_id,UNIV]"   
apply (simp add: Norm_def write_s_message_i_def reflexive_Guarantee_Send)
  apply (rule If,(auto simp add: reflexive_Guarantee_Send))
    apply (simp add: Sta_inv_not_i_ev)                         
    apply (rule conseqPre[where p'=" Invariant_samp_spec_not_i ch_id \<inter> \<lbrace>evnt (\<acute>locals ! i) = Write_Message_S\<rbrace>"]) 
    apply (rule Basic)
       apply (simp add: Sta_inv_not_i_ev)
      apply (simp add: sta_invariant_samp_spec_not_i)
     apply (auto simp add:  Invariant_samp_spec_not_i_def state_conf_def  
             Guarantee_sampling_def Guarantee_sampling_com_def Guarantee_sampling_chan_def)[1]
    apply (auto simp add: state_conf_def Invariant_samp_spec_def samp_spec_def 
                          invariant_samp_spec_not_i_ret_upd)[2]  
  apply (rule conseqPre[where p'="Invariant_samp_spec_not_i ch_id  \<inter> \<lbrace>evnt (\<acute>locals ! i) = Write_Message_S\<rbrace> \<inter> 
                                    - \<lbrace>snd (msg (\<acute>locals ! i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       port_open \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals ! i)))
                                         (pt (\<acute>locals ! i)) \<longrightarrow>
                                       p_source conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       p_sampling conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       snd (msg (\<acute>locals ! i)) = 0\<rbrace>"]) 
   apply auto
apply (rule Seq[where q="Invariant_samp_spec_not_i ch_id \<inter> \<lbrace>evnt (\<acute>locals ! i) = Write_Message_S\<rbrace> \<inter> 
                                    -\<lbrace>snd (msg (\<acute>locals ! i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       port_open \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       port_id_in_part conf \<acute>communication (current i (schedule (\<acute>locals ! i)))
                                         (pt (\<acute>locals ! i)) \<longrightarrow>
                                       p_source conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       p_sampling conf \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       snd (msg (\<acute>locals ! i)) = 0\<rbrace>  \<inter> 
                                      \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = (Suc i)\<rbrace> "], 
            (auto simp add: reflexive_Guarantee_Send))
     apply (rule sta_uni, assumption?)
    apply (simp add: Sta_inv_not_i_cond)
   apply (rule Await)           
       apply (simp add: sta_uni Sta_inv_not_i_cond Sta_inv_not_i_cond_inv_mut  Sta_inv_ev)+
   apply vcg                                      
    apply (auto intro: port_get_set_mutex)[1]                 
    apply (simp add: modify_mutex_send_guarantee Invariant_samp_spec_not_i_def)
       apply (simp add: modify_mut_inv_not_i) 
    apply (auto simp add:   
        port_id_in_part_def p_source_def channel_id_get_source_def port_name_in_channel_def
        port_channel_def port_in_channel_def
        port_id_name_def port_exists_def Let_def port_set_mutex_def p_sampling_def 
        port_open_def port_max_size_def)[5]  
  apply (rule Await)
     apply (simp add:  sta_uni Sta_inv_not_i_ev Sta_inv_not_i_cond_inv_mut sta_invariant_samp_spec_not_i)+  
  apply vcg            
  by (auto simp add: invariant_samp_spec_not_i_guar Invariant_not_i_samp_spec)
     
end      
  