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
theory ArincSpec_com_queue_remove
imports "ArincMultiCoreState" myeisbach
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



definition receive_q_message_i::"nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults,Events) com"
where
"receive_q_message_i i \<equiv>
    IF (\<not> (comm_ex_port_id \<acute>communication ((pt ((\<acute>locals)!i))))) \<or>
       (\<not> (p_queuing conf (pt (\<acute>locals!i)))) \<or>  
       (\<not> (p_destination conf (pt (\<acute>locals!i)))) \<or>
       (\<not> port_in_part conf (current (schedule (\<acute>locals!i))) (pt (\<acute>locals!i)))
   THEN
        \<acute>locals :==\<^sub>E\<^sub>V \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_msg := None\<rparr>)]
   ELSE       
     (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (port_get_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) = 0)
        (\<acute>communication :==\<^sub>s (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) (i+1))));;            
      AWAIT True
      (IF\<^sub>s port_empty conf \<acute>communication (pt ((\<acute>locals)!i))   THEN            
        \<acute>locals :==\<^sub>s \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_msg := None\<rparr>)];;\<^sub>s
        \<acute>communication :==\<^sub>s (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) 0)
      ELSE 
        \<acute>locals :==\<^sub>s
          \<acute>locals[i:=((\<acute>locals!i)
                       \<lparr>ret_msg := port_get_message conf \<acute>communication (pt (\<acute>locals!i))  \<rparr>)];;\<^sub>s          
        \<acute>communication :==\<^sub>s 
            port_remove_message conf \<acute>communication (pt (\<acute>locals!i))  (the (ret_msg (\<acute>locals!i)));;\<^sub>s
        \<acute>locals :==\<^sub>s 
            \<acute>locals[i:=((\<acute>locals!i)
               \<lparr>r_que_aux := set_que_aux conf (pt ((\<acute>locals)!i)) (r_que_aux (\<acute>locals ! i)) 
                              (get_que_aux conf (pt ((\<acute>locals)!i)) (r_que_aux (\<acute>locals ! i)) + 
                                 {# the (ret_msg (\<acute>locals!i)) #})  \<rparr>)];;\<^sub>s
         \<acute>communication :==\<^sub>s port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) 0
      FI)
   FI                   
"
definition 
"a1 i s \<equiv> s \<lparr> locals_' :=
               locals_' s[i:=(locals_' s!i)
                          \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s!i))  \<rparr>] \<rparr> "
    
  
subsection {* instructions preserving locals  *}
  
lemma ret_msg_preserves_locals:
  "i< length (locals_' x) \<Longrightarrow>
   x' =  x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr> \<Longrightarrow>
   (x,x',i) \<in> preserves_locals_constr \<and>
   a_que_aux ((locals_' x)!i) = a_que_aux ((locals_' x')!i) \<and>
   r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i) \<and>
   chans (communication_' x) =chans(communication_' x') \<and>
   ports (communication_' x) = ports(communication_' x')"
 unfolding preserves_locals_constr_def by auto

lemma modify_mutex_preserves_locals: 
  "port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>       
   s' = s\<lparr>communication_' := 
          port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) m\<rparr> \<Longrightarrow>     
     (s,s', i) \<in> preserves_locals_constr \<and>
     (s,s',ch_id) \<in> preserves_comm_constr \<and>
     channel_get_messages (the (chans (communication_' s) ch_id)) = 
     channel_get_messages (the (chans (communication_' s') ch_id)) \<and> 
     channel_get_mutex (the (chans (communication_' s') ch_id)) = m \<and>
     a_que_aux ((locals_' s)!i) = a_que_aux ((locals_' s')!i) \<and>
     r_que_aux ((locals_' s)!i) = r_que_aux ((locals_' s')!i)"      
   using port_channel
  unfolding  Invariant_def  preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def  
              port_in_channel_def port_channel_def channel_set_mutex_def channel_get_messages_def
              channel_get_mutex_def
  by (cases "data (the (chans (communication_' s) ch_id))",auto)
 
 
  definition 
  "update_vars s i\<equiv> s\<lparr>locals_' := locals_' s
             [i := (locals_' s
                    [i := (locals_' s ! i)
                       \<lparr>ret_msg :=
                          port_get_message conf (communication_' s)
                           (pt (locals_' s ! i))\<rparr>] !
                    i)
                \<lparr>r_que_aux :=
                   set_que_aux conf
                    (pt (locals_' s
                         [i := (locals_' s ! i)
                            \<lparr>ret_msg :=
                               port_get_message conf (communication_' s)
                                (pt (locals_' s ! i))\<rparr>] !
                         i))
                    (r_que_aux
                      (locals_' s
                       [i := (locals_' s ! i)
                          \<lparr>ret_msg :=
                             port_get_message conf (communication_' s)
                              (pt (locals_' s ! i))\<rparr>] !
                       i))
                    (add_mset
                      (the (ret_msg
                             (locals_' s
                              [i := (locals_' s ! i)
                                 \<lparr>ret_msg :=
                                    port_get_message conf (communication_' s)
                                     (pt (locals_' s ! i))\<rparr>] !
                              i)))
                      (get_que_aux conf
                        (pt (locals_' s
                             [i := (locals_' s ! i)
                                \<lparr>ret_msg :=
                                   port_get_message conf (communication_' s)
                                    (pt (locals_' s ! i))\<rparr>] !
                             i))
                        (r_que_aux
                          (locals_' s
                           [i := (locals_' s ! i)
                              \<lparr>ret_msg :=
                                 port_get_message conf (communication_' s)
                                  (pt (locals_' s ! i))\<rparr>] !
                           i))))\<rparr>],
             communication_' :=
               port_set_mutex conf
                (port_remove_message conf (communication_' s)
                  (pt (locals_' s
                       [i := (locals_' s ! i)
                          \<lparr>ret_msg :=
                             port_get_message conf (communication_' s)
                              (pt (locals_' s ! i))\<rparr>] !
                       i))
                  (the (ret_msg
                         (locals_' s
                          [i := (locals_' s ! i)
                             \<lparr>ret_msg :=
                                port_get_message conf (communication_' s)
                                 (pt (locals_' s ! i))\<rparr>] !
                          i))))
                (pt (locals_' s
                     [i := (locals_' s
                            [i := (locals_' s ! i)
                               \<lparr>ret_msg :=
                                  port_get_message conf (communication_' s)
                                   (pt (locals_' s ! i))\<rparr>] !
                            i)
                        \<lparr>r_que_aux :=
                           set_que_aux conf
                            (pt (locals_' s
                                 [i := (locals_' s ! i)
                                    \<lparr>ret_msg :=
                                       port_get_message conf (communication_' s)
                                        (pt (locals_' s ! i))\<rparr>] !
                                 i))
                            (r_que_aux
                              (locals_' s
                               [i := (locals_' s ! i)
                                  \<lparr>ret_msg :=
                                     port_get_message conf (communication_' s)
                                      (pt (locals_' s ! i))\<rparr>] !
                               i))
                            (add_mset
                              (the (ret_msg
                                     (locals_' s
                                      [i := (locals_' s ! i)
\<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                                      i)))
                              (get_que_aux conf
                                (pt (locals_' s
                                     [i := (locals_' s ! i)
                                        \<lparr>ret_msg :=
  port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                                     i))
                                (r_que_aux
                                  (locals_' s
                                   [i := (locals_' s ! i)
                                      \<lparr>ret_msg :=
port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                                   i))))\<rparr>] !
                     i))
                0\<rparr>"
  
  definition 
  "update_vars1 s i\<equiv> s\<lparr>locals_' := locals_' s
             [i := (locals_' s
                    [i := (locals_' s ! i)
                       \<lparr>ret_msg :=
                          port_get_message conf (communication_' s)
                           (pt (locals_' s ! i))\<rparr>] ! i)
                \<lparr>r_que_aux := set_que_aux conf (pt (locals_' s ! i))
                    (r_que_aux (locals_' s ! i))
                    (add_mset (the (port_get_message conf (communication_' s) (pt (locals_' s ! i))))                      
                      (get_que_aux conf (pt (locals_' s !i)) (r_que_aux (locals_' s  !i))))\<rparr>],
             communication_' :=
               port_set_mutex conf
                (port_remove_message conf (communication_' s)
                  (pt (locals_' s ! i))
                  (the  (port_get_message conf (communication_' s) (pt (locals_' s ! i)))))
                (pt (locals_' s!i)) 0\<rparr>"
  
lemma update_vars:"i<length (locals_' s) \<Longrightarrow>
                  update_vars s i = update_vars1 s i"  
  unfolding update_vars_def update_vars1_def
 by auto
    
 lemma transit_rec_que_preserve_locals:
  "i< length (locals_' s) \<Longrightarrow>
  state_conf  s \<Longrightarrow>
  port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>
  p_queuing conf  (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
   s' = update_vars1 s i \<Longrightarrow>
   (s,s',i) \<in> preserves_locals_constr \<and> 
   (s,s', ch_id) \<in> preserves_comm_constr \<and>    
    msg ((locals_' s)!i) = msg ((locals_' s')!i) \<and> 
    r_que_aux ((locals_' s')!i) ch_id = r_que_aux ((locals_' s)!i) ch_id + 
               ({# the (port_get_message conf (communication_' s) (pt (locals_' s ! i))) #}) \<and>
    (\<forall>j. j\<noteq>ch_id \<longrightarrow> r_que_aux ((locals_' s')!i) j = r_que_aux ((locals_' s)!i) j) \<and>
    a_que_aux ((locals_' s)!i) = a_que_aux ((locals_' s')!i)  \<and>
    channel_get_mutex (the (chans (communication_' s) ch_id))  \<noteq> 0 \<and>    
    channel_get_mutex (the (chans (communication_' s') ch_id)) = 0 \<and>
     channel_get_messages (the (chans (communication_' s) ch_id)) - 
        {#the (port_get_message conf (communication_' s) (pt (locals_' s ! i))) #} =  
          channel_get_messages (the (chans (communication_' s') ch_id))"
 using port_channel p_queuing_chan_queuing
  unfolding  Invariant_def  preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def  port_get_mutex_def
                port_insert_message_def 
             channel_get_mutex_def chan_queuing_def chan_sampling_def channel_insert_message_def
             channel_set_messages_def channel_get_messages_def port_set_mutex_def set_que_aux_def get_que_aux_def
             channel_set_mutex_def  update_vars1_def If_def channel_set_mutex_def 
             channel_remove_message_def port_get_message_def port_remove_message_def 
  by (cases "data (the (chans (communication_' s) ch_id))",auto, fastforce)  

lemma transit_rec_que_preserve_locals':
  "i< length (locals_' s) \<Longrightarrow>
  port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>
   s' = update_vars1 s i \<Longrightarrow>
   (s,s',i) \<in> preserves_locals_constr \<and> 
   (s,s', ch_id) \<in> preserves_comm_constr \<and>            
    (\<forall>j. j\<noteq>ch_id \<longrightarrow> r_que_aux ((locals_' s')!i) j = r_que_aux ((locals_' s)!i) j) \<and>
    a_que_aux ((locals_' s)!i) = a_que_aux ((locals_' s')!i)"
 using port_channel p_queuing_chan_queuing
 unfolding  Invariant_def  preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def  port_get_mutex_def
                port_insert_message_def 
             channel_get_mutex_def chan_queuing_def chan_sampling_def channel_insert_message_def
             channel_set_messages_def channel_get_messages_def port_set_mutex_def set_que_aux_def get_que_aux_def
             channel_set_mutex_def  update_vars1_def If_def channel_set_mutex_def 
             channel_remove_message_def port_get_message_def port_remove_message_def 
  by (cases "data (the (chans (communication_' s) ch_id))", auto)
    
subsection {* instructions preserving Invariant  *}

lemma modify_mut_chan:
  "state_conf  x \<Longrightarrow>
   i<length (locals_' x) \<Longrightarrow>
   channel_spec B adds rems ch_id x \<Longrightarrow> 
  (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow> 
   port_in_channel conf (pt (locals_' x ! i)) ch_id \<Longrightarrow>    
   x' = 
   x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) m\<rparr> \<Longrightarrow>
   channel_spec B adds rems ch_id x'"
  apply (frule modify_mutex_preserves_locals,auto)
  apply (rule local_constr_ch_spec_channel_spec)
  using p_chan by auto
  
  lemma modify_ret_msg_inv:"
  i< procs conf \<Longrightarrow>
  x \<in> Invariant B adds rems i \<Longrightarrow>
   x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr>
   \<in> Invariant B adds rems i"
    by (fast dest:Invariant_eq ret_msg_preserves_locals procs_len_locals)
      
  
lemma modify_mut_inv':
   "i< length (locals_' x) \<Longrightarrow> 
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<in> Invariant B adds rems i \<Longrightarrow> 
   x' = x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) (Suc i)\<rparr> \<Longrightarrow>  
   channel_spec B adds rems (port_channel conf (pt (locals_' x !i))) x'"
  unfolding Invariant_def          
  apply auto
  using  modify_mut_chan port_unique_channel by metis
  
lemma modify_mut_inv'':
   " 
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<in>  Invariant B adds rems i\<Longrightarrow> 
   x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) m\<rparr> \<in>
      {s. state_conf  s}
   "                                  
  using port_exist_unique_channel port_channel
  unfolding Invariant_def state_conf_def
           Let_def  port_set_mutex_def 
         chan_queuing_def chan_sampling_def channel_set_mutex_def
 by(cases "data (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! i)))))",auto)
 

lemma modify_mut_inv:
   "i< procs conf \<Longrightarrow> 
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<in> Invariant B adds rems i \<Longrightarrow> 
   x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) (Suc i)\<rparr> \<in> Invariant B adds rems i"
apply (drule procs_len_locals,assumption)
using  modify_mut_inv'  modify_mut_inv'' 
  unfolding Invariant_def 
by fastforce
  
 lemma modify_mutex_ret_msg_preserves_locals: 
  " i<length (locals_' s) \<Longrightarrow> 
    port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>       
   s' = s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := m\<rparr>],
     communication_' :=
           port_set_mutex conf (communication_' s) (pt (locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := m\<rparr>] ! i)) v\<rparr> \<Longrightarrow>     
     (s,s', i) \<in> preserves_locals_constr \<and>
     (s,s',ch_id) \<in> preserves_comm_constr \<and>
     channel_get_messages (the (chans (communication_' s) ch_id)) = 
     channel_get_messages (the (chans (communication_' s') ch_id)) \<and> 
     channel_get_mutex (the (chans (communication_' s') ch_id)) = v \<and>
     a_que_aux ((locals_' s)!i) = a_que_aux ((locals_' s')!i) \<and>
     r_que_aux ((locals_' s)!i) = r_que_aux ((locals_' s')!i)"      
   using port_channel
  unfolding  Invariant_def  preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def  
              port_in_channel_def port_channel_def channel_set_mutex_def channel_get_messages_def
              channel_get_mutex_def
  by (cases "data (the (chans (communication_' s) ch_id))",auto)   
     
 (* by (cases "data (the (chans (communication_' s) ch_id))",auto)   *)
    
    
 lemma modify_mut_zero_ret_msg_chan:
   "state_conf  s \<Longrightarrow>
   i<length (locals_' s) \<Longrightarrow>
   channel_spec B adds rems ch_id s \<Longrightarrow> 
  (pt (locals_' s ! i)) \<in>  ports (communication_' s) \<Longrightarrow> 
   port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>
   s' = s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := m\<rparr>],
     communication_' :=
           port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) v\<rparr> \<Longrightarrow>
    channel_spec B adds rems ch_id s'"  
   apply (frule modify_mutex_ret_msg_preserves_locals,auto)
  apply (rule local_constr_ch_spec_channel_spec)
  using p_chan by auto
    
lemma modify_mut_zero_ret_msg_inv':
   "i < length (locals_' x) \<Longrightarrow>
   x \<in> Invariant B adds rems i \<Longrightarrow>   
   port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x' = x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := m\<rparr>],
     communication_' :=
           port_set_mutex conf (communication_' x) (pt (locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := m\<rparr>] ! i)) 0\<rparr> \<Longrightarrow>
   channel_spec B adds rems (port_channel conf (pt (locals_' x' !i))) x'"
  unfolding Invariant_def       
by (auto, metis port_exist_unique_channel modify_mut_zero_ret_msg_chan port_channel)    

lemma modify_mut_ret_msg_inv'':
   " i< length (locals_' x) \<Longrightarrow>
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<in>  Invariant B adds rems i \<Longrightarrow> 
  x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := m\<rparr>],
     communication_' :=
           port_set_mutex conf (communication_' x) (pt (locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := m\<rparr>] ! i)) 0\<rparr> \<in>
      {s. state_conf s}
   "
  using port_exist_unique_channel port_channel
  unfolding Invariant_def state_conf_def
            Let_def  port_set_mutex_def 
         chan_queuing_def chan_sampling_def channel_set_mutex_def
 by(cases "data (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! i)))))",auto)
 
lemma modify_mut_ret_msg_inv''':
assumes  a0: " i< length (locals_' x)" and
   a1:"(pt (locals_' x ! i)) \<in>  ports (communication_' x)" and
  a2:"x\<in>  Invariant B adds rems i" 
  shows "x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := m\<rparr>],
     communication_' :=
           port_set_mutex conf (communication_' x) (pt (locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := m\<rparr>] ! i)) 0\<rparr> \<in>
      \<lbrace>channel_messages (port_channel conf (pt (\<acute>locals ! i))) rems [0..<length \<acute>locals] \<subseteq>#
        channel_messages (port_channel conf (pt (\<acute>locals ! i))) r_que_aux \<acute>locals \<and>
        channel_messages (port_channel conf (pt (\<acute>locals ! i))) adds [0..<length \<acute>locals] \<subseteq>#
        channel_messages (port_channel conf (pt (\<acute>locals ! i))) a_que_aux \<acute>locals\<rbrace>
   "
proof-
  let ?x' = "x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := m\<rparr>],
     communication_' :=
           port_set_mutex conf (communication_' x) (pt (locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := m\<rparr>] ! i)) 0\<rparr>"
  let ?p = "(port_channel conf (pt (locals_' x ! i)))"
  have "port_in_channel conf (pt (locals_' x ! i)) ?p"
    using port_exist_unique_channel port_channel a2 a1 unfolding Invariant_def by fastforce
  then have "(x,?x', i) \<in> preserves_locals_constr \<and>
     (x,?x',?p) \<in> preserves_comm_constr \<and>
     channel_get_messages (the (chans (communication_' x) ?p)) = 
     channel_get_messages (the (chans (communication_' ?x') ?p)) \<and> 
     a_que_aux ((locals_' x)!i) = a_que_aux ((locals_' ?x')!i) \<and>
     r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' ?x')!i)"  
    using modify_mutex_ret_msg_preserves_locals[OF a0 ] by auto
  thus ?thesis using local_constr_subset_aux 
    by (metis (no_types, lifting) IntE Invariant_def a2 mem_Collect_eq preserves_locals_D3)
qed     
  
  
lemma modify_mut_zero_ret_msg_inv:
   "i<procs conf \<Longrightarrow>
   x \<in> Invariant B adds rems i\<Longrightarrow>   
   port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
   comm_ex_port_id (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow>
   x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := m\<rparr>],
     communication_' :=
           port_set_mutex conf (communication_' x) (pt (locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := m\<rparr>] ! i)) 0\<rparr>
       \<in> Invariant B adds rems i"
   apply (drule procs_len_locals,assumption)
using modify_mut_zero_ret_msg_inv' modify_mut_ret_msg_inv'' modify_mut_ret_msg_inv'''
unfolding Invariant_def comm_ex_port_id_def by fast      


    
lemma modify_ret_msg_guarantee: "i < procs conf \<Longrightarrow>
       state_conf s \<Longrightarrow>     
       (Normal s, Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := u\<rparr>]\<rparr>))
       \<in> Guarantee_Send_Receive i "
  unfolding Guarantee_Send_Receive_def Guarantee_Send_Receive'_def state_conf_def    
     Guarantee_mod_chan_def
  by auto
    
lemma modify_mutex_send_guarantee: 
   "i < procs conf \<Longrightarrow> state_conf s  \<Longrightarrow> 
   p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = 0 \<Longrightarrow>   
   (Normal s, Normal (s\<lparr>communication_' := 
          port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>))
      \<in> Guarantee_Send_Receive i "
unfolding state_conf_def Invariant_def Guarantee_Send_Receive'_def Guarantee_Send_Receive_def  port_set_mutex_def 
                port_get_mutex_def channel_get_mutex_def chan_queuing_def channel_get_messages_def
              channel_set_mutex_def ch_id_queuing_def Let_def p_queuing_def chan_sampling_def
            Guarantee_mod_chan_def   
  by auto
  


(* lemmas For the atomic version *)
     
lemma modify_ret_msg_mutex_zero_guarantee:" i < procs conf \<Longrightarrow>
         state_conf s   \<Longrightarrow>         
         port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>      
         comm_ex_port_id (communication_' s) (pt (locals_' s ! i)) \<Longrightarrow>   
         p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
         (Normal s,
          Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := m\<rparr>],
                      communication_' :=
                        port_set_mutex conf (communication_' s)
                         (pt (locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := m\<rparr>] ! i)) 0\<rparr>))
         \<in> Guarantee_Send_Receive i"
   unfolding state_conf_def Guarantee_Send_Receive'_def Guarantee_Send_Receive_def  port_set_mutex_def 
                port_get_mutex_def channel_get_mutex_def chan_queuing_def channel_get_messages_def
              channel_set_mutex_def ch_id_queuing_def Let_def p_queuing_def chan_sampling_def
            Guarantee_mod_chan_def   
   by auto  
lemma "x\<noteq>{#} \<Longrightarrow> \<exists>x1. x1\<in>#x"
  by (auto simp add: multiset_nonemptyE)
lemma  x1:"\<exists>x. P x \<Longrightarrow> P (SOME x1. P x1) " 
  by (auto simp add: someI_ex)
         
lemma rec_queue_preserves_ch_spec:
assumes a0:"i < length (locals_' s)" and
        a1:"s \<in> Invariant B adds rems i" and        
        a3:"port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i" and
        a4:"evnt (locals_' s ! i) = ev" and
        a5:"p_destination conf (pt (locals_' s ! i))" and
        a6:"p_queuing conf (pt (locals_' s ! i))" and
        a7:"comm_ex_port_id (communication_' s) (pt (locals_' s ! i))" and
        a8:"port_in_part conf (schedule (locals_' s ! i)) (pt (locals_' s ! i))" and
        a9:"\<not> port_empty conf (communication_' s) (pt (locals_' s ! i))" and
        a10:"t=update_vars s i" 
 shows "channel_spec B adds rems (port_channel conf (pt (locals_' s !i))) t"  
proof-  
  have a10'[simplified update_vars1_def]:
      "t=update_vars1 s i"    
    using a10 update_vars[OF a0] by fastforce
  then have pt:"pt (locals_' s ! i) = pt (locals_' t ! i)" 
    using a0 by auto
  let ?ch = "port_channel conf (pt (locals_' s!i))"
  let ?msg = "the (port_get_message conf (communication_' s) (pt (locals_' s ! i)))"
  have port_in_channel:
   "port_in_channel conf (pt (locals_' s ! i)) ?ch "
     using a0 a1 a7  port_exist_unique_channel port_channel 
     unfolding Invariant_def comm_ex_port_id_def by fast
  then obtain chan where chan:"chans (communication_' s) ?ch = Some chan"
    using a0 a1  unfolding Invariant_def state_conf_def port_in_channel_def
    by fastforce
  then obtain chan' where chan':"chans (communication_' t) ?ch = Some chan'"
      using a0 a1  a3 a4 a5 a6 a7 a8 a9 a10'
      unfolding Invariant_def state_conf_def port_in_channel_def port_insert_message_def Let_def
                 port_set_mutex_def
      by auto
   have state:
     "state_conf s" using a0 a1 unfolding Invariant_def by auto   
   have r_aux_sub:
         "channel_messages (port_channel conf (pt (locals_' s ! i))) rems [0..<length (locals_' s)] \<subseteq>#
          channel_messages (port_channel conf (pt (locals_' s ! i))) r_que_aux (locals_' s)"
     using a1 unfolding Invariant_def by auto
   have m_subset:"{#the (port_get_message conf (communication_' s) (pt (locals_' s ! i)))#} \<subseteq>#
    channel_get_messages
     (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i)))))"
     using not_port_empty_get_some_message [OF a9] unfolding port_get_message_def
       unfolding channel_get_messages_def Let_def
     apply (cases "data (the (chans (communication_' s)
                      (port_channel conf (pt (locals_' s ! i)))))")
        apply (case_tac x11)
         apply auto
         using someI_ex multiset_nonemptyE
         by (metis (full_types))      
   have 
     channel_spec:"channel_spec B adds rems (port_channel conf (pt (locals_' s !i))) s"  and
     a0':"(s,t,i) \<in> preserves_locals_constr" and 
      a1:"(s,t, ?ch) \<in> preserves_comm_constr" and      
     a3:"msg ((locals_' s)!i) = msg ((locals_' t)!i)" and
     a4:"r_que_aux ((locals_' t)!i) ?ch = r_que_aux ((locals_' s)!i) ?ch + ({# ?msg #}) \<and> 
         (\<forall>j. j\<noteq>?ch \<longrightarrow> a_que_aux ((locals_' t)!i) j = a_que_aux ((locals_' s)!i) j) \<and>
         a_que_aux ((locals_' s)!i) = a_que_aux ((locals_' t)!i)" and
     qmut_not_zero: "channel_get_mutex (the (chans (communication_' s) ?ch)) \<noteq> 0" and
     eq_qmut : "channel_get_mutex (the (chans (communication_' t) ?ch)) = 0" and     
     a6: "i< length (locals_' s)" and 
     a7: "p_queuing conf (pt (locals_' s !i))" and
     a8: "\<not> port_empty conf (communication_' s) (pt(locals_' s!i))" and
     a9: "channel_get_messages chan - {# ?msg #} = channel_get_messages chan'" and
     a10:"channel_get_messages (the (chans (communication_' s) ?ch)) - {# ?msg #} =  
            channel_get_messages (the (chans (communication_' t) ?ch))" 
     using a0 a1  a3 a4 a5 a6 a7 a8 a9 a10' chan chan' 
           transit_rec_que_preserve_locals [OF a0 state port_in_channel _ _, simplified update_vars1_def] a10'  state  
     unfolding Invariant_def  by auto
   also have a5:"ch_spec B adds rems ?ch s" 
     using channel_spec_dest2[OF channel_spec] a7[simplified p_queuing_def]
     using chan by auto
   then have "ch_spec B adds rems ?ch t"
      using atomic_tran_rem_channel_ch_spec[OF a0 state a0' m_subset a10 _ _ a1 port_in_channel a7 a5] 
            a4 a9 chan chan' a5 a0 
            by (simp add: r_aux_sub ch_spec_def channel_received_messages_def channel_sent_messages_def)      
     then show ?thesis
       by (simp add: channel_spec_intro pt)            
   qed
     
lemma rec_queue_preserves_aux_subset1:
assumes a0:"i < length (locals_' s)" and
        a1:"s \<in> Invariant B adds rems i" and        
        a3:"port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i" and         
        a6:"p_queuing conf (pt (locals_' s ! i))" and
        a7:"comm_ex_port_id (communication_' s) (pt (locals_' s ! i))" and
        a9:"\<not> port_empty conf (communication_' s) (pt (locals_' s ! i))" and
        a10:"t=update_vars s i" 
 shows "channel_messages (port_channel conf (pt (locals_' t !i))) rems [0..<length (locals_' t)] \<subseteq># 
          channel_messages  (port_channel conf (pt (locals_' t !i))) r_que_aux (locals_' t)"  
proof-  
  have a10'[simplified update_vars1_def]:
      "t=update_vars1 s i"    
    using a10 update_vars[OF a0] by auto
  then have pt:"pt (locals_' s ! i) = pt (locals_' t ! i)" 
    using a0 by auto
  let ?ch = "port_channel conf (pt (locals_' s!i))"
  let ?msg = "the (port_get_message conf (communication_' s) (pt (locals_' s ! i)))"
  have port_in_channel:
   "port_in_channel conf (pt (locals_' s ! i)) ?ch "
     using a0 a1 a7  port_exist_unique_channel port_channel 
     unfolding Invariant_def comm_ex_port_id_def by fast  
   have state:
     "state_conf s" using a0 a1 unfolding Invariant_def by auto   
   have r_aux_sub:" channel_messages (port_channel conf (pt (locals_' s ! i))) rems [0..<length (locals_' s)] \<subseteq>#
          channel_messages (port_channel conf (pt (locals_' s ! i))) r_que_aux (locals_' s)"
     using a1 unfolding Invariant_def by auto
   have m_subset:"{#the (port_get_message conf (communication_' s) (pt (locals_' s ! i)))#} \<subseteq>#
    channel_get_messages
     (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i)))))"
     using not_port_empty_get_some_message [OF a9] unfolding port_get_message_def
       unfolding channel_get_messages_def Let_def
     apply (cases "data (the (chans (communication_' s)
                      (port_channel conf (pt (locals_' s ! i)))))")
        apply (case_tac x11)
         apply auto
         using someI_ex multiset_nonemptyE
         by (metis (full_types))
   have 
     channel_spec:"channel_spec B adds rems (port_channel conf (pt (locals_' s !i))) s"  and
     a0':"(s,t,i) \<in> preserves_locals_constr" and       
     a4:"r_que_aux ((locals_' t)!i) ?ch = r_que_aux ((locals_' s)!i) ?ch + ({# ?msg #}) \<and> 
         (\<forall>j. j\<noteq>?ch \<longrightarrow> a_que_aux ((locals_' t)!i) j = a_que_aux ((locals_' s)!i) j) \<and>
         a_que_aux ((locals_' s)!i) = a_que_aux ((locals_' t)!i)"  
     using  a1  a3  a6   
           transit_rec_que_preserve_locals [OF a0 state port_in_channel _ _, simplified update_vars1_def]    
           a10' state
     unfolding Invariant_def by auto
    show ?thesis
      using a0' a4  preserves_locals_D1 pt r_aux_sub
      by (metis a0 add_channel_message_evnt mset_subset_eq_add_left 
                subset_mset.add_increasing2 subset_mset.le_add_same_cancel1) 
        
  qed     
    
lemma rec_queue_preserves_aux_subset2:
assumes a0:"i < length (locals_' s)" and
        a1:"s \<in> Invariant B adds rems i" and        
        a3:"port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i" and         
        a6:"p_queuing conf (pt (locals_' s ! i))" and
        a7:"comm_ex_port_id (communication_' s) (pt (locals_' s ! i))" and
        a9:"\<not> port_empty conf (communication_' s) (pt (locals_' s ! i))" and
        a10:"t=update_vars s i" 
 shows "channel_messages (port_channel conf (pt (locals_' t !i))) adds [0..<length (locals_' t)] \<subseteq># 
          channel_messages  (port_channel conf (pt (locals_' t !i))) a_que_aux (locals_' t)"  
proof-  
  have a10'[simplified update_vars1_def]:
      "t=update_vars1 s i"    
    using a10 update_vars[OF a0] by auto
  then have pt:"pt (locals_' s ! i) = pt (locals_' t ! i)" 
    using a0 by auto
  let ?ch = "port_channel conf (pt (locals_' s!i))"
  let ?msg = "the (port_get_message conf (communication_' s) (pt (locals_' s ! i)))"
  have port_in_channel:
   "port_in_channel conf (pt (locals_' s ! i)) ?ch "
     using a0 a1 a7  port_exist_unique_channel port_channel 
     unfolding Invariant_def comm_ex_port_id_def by fast  
   have state:
     "state_conf s" using a0 a1 unfolding Invariant_def by auto   
   have r_aux_sub:" channel_messages (port_channel conf (pt (locals_' s ! i))) rems [0..<length (locals_' s)] \<subseteq>#
          channel_messages (port_channel conf (pt (locals_' s ! i))) r_que_aux (locals_' s)"
     using a1 unfolding Invariant_def by auto
   have a_aux_sub:" channel_messages (port_channel conf (pt (locals_' s ! i))) adds [0..<length (locals_' s)] \<subseteq>#
          channel_messages (port_channel conf (pt (locals_' s ! i))) a_que_aux (locals_' s)"
     using a1 unfolding Invariant_def by auto
   have m_subset:"{# ?msg #} \<subseteq># channel_get_messages
     (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i)))))"
     using not_port_empty_get_some_message [OF a9] unfolding port_get_message_def
       unfolding channel_get_messages_def Let_def
     apply (cases "data (the (chans (communication_' s)
                      (port_channel conf (pt (locals_' s ! i)))))")
        apply (case_tac x11)
         apply auto
         using someI_ex multiset_nonemptyE
         by (metis (full_types))
   have 
     channel_spec:"channel_spec B adds rems (port_channel conf (pt (locals_' s !i))) s"  and
     a0':"(s,t,i) \<in> preserves_locals_constr" and       
     a4:"r_que_aux ((locals_' t)!i) ?ch = r_que_aux ((locals_' s)!i) ?ch + ({# ?msg #})" and 
     a5:"(\<forall>j. j\<noteq>?ch \<longrightarrow> a_que_aux ((locals_' t)!i) j = a_que_aux ((locals_' s)!i) j) \<and>
         a_que_aux ((locals_' s)!i) = a_que_aux ((locals_' t)!i)"  
     using  a1  a3  a6   
           transit_rec_que_preserve_locals [OF a0 state port_in_channel _ _ ,simplified update_vars1_def]    
           a10' state
     unfolding Invariant_def by auto
    show ?thesis
      using add_channel_message_evnt[OF a0 a0',of r_que_aux,OF a4] 
       a0'  preserves_locals_D1 pt a_aux_sub
      using a5 add_channel_message_not_evnt by fastforce
   qed    
 
lemma insert_queue_preserves_aux_subset:
assumes a0:"i < length (locals_' s)" and
        a1:"s \<in> Invariant B adds rems i" and        
        a3:"port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i" and         
        a6:"p_queuing conf (pt (locals_' s ! i))" and
        a7:"comm_ex_port_id (communication_' s) (pt (locals_' s ! i))" and
        a9:"\<not> port_empty conf (communication_' s) (pt (locals_' s ! i))" and
        a10:"t=update_vars s i" 
 shows "t\<in>\<lbrace>channel_messages (port_channel conf (pt (\<acute>locals ! i))) rems [0..<length \<acute>locals] \<subseteq>#
        channel_messages (port_channel conf (pt (\<acute>locals ! i))) r_que_aux \<acute>locals \<and>
        channel_messages (port_channel conf (pt (\<acute>locals ! i))) adds [0..<length \<acute>locals] \<subseteq>#
        channel_messages (port_channel conf (pt (\<acute>locals ! i))) a_que_aux \<acute>locals\<rbrace>"  
  using rec_queue_preserves_aux_subset1[OF a0 a1 a3 a6 a7 a9 a10] 
        rec_queue_preserves_aux_subset2[OF a0 a1 a3 a6 a7 a9 a10]
        by auto
     
lemma tran_insert_state_conf: 
      "i<length (locals_' s) \<Longrightarrow>
        state_conf  s \<Longrightarrow>              
       t=update_vars s i \<Longrightarrow>
       state_conf  t"       
  unfolding update_vars_def 
  unfolding port_get_message_def channel_get_messages_def port_remove_message_def 
           channel_remove_message_def  Let_def port_set_mutex_def  channel_set_messages_def           
           channel_set_mutex_def get_que_aux_def set_que_aux_def If_def state_conf_def chan_queuing_def chan_sampling_def
  apply (cases "data (the (chans (communication_' s)
                                                 (port_channel conf (pt (locals_' s ! i)))))")
      apply (case_tac x11)
  by auto
    
lemma rec_queue_preserves_inv:
        " i < Sys_Config.procs conf \<Longrightarrow>
         s \<in> ab1 B adds rems i \<Longrightarrow>
         port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) =
         Suc i \<Longrightarrow>
         evnt (locals_' s ! i) = Receive_Message_Q \<Longrightarrow>
         p_destination conf (pt (locals_' s ! i)) \<Longrightarrow>
         p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
         comm_ex_port_id (communication_' s) (pt (locals_' s ! i)) \<Longrightarrow>
         port_in_part conf (schedule (locals_' s ! i)) (pt (locals_' s ! i)) \<Longrightarrow>
         \<not> port_empty conf (communication_' s) (pt (locals_' s ! i)) \<Longrightarrow>
         update_vars s i \<in> ab1 B adds rems i" 
  apply (drule procs_len_locals,assumption)
  unfolding Invariant_def     
    apply rule
  using tran_insert_state_conf[of i s "update_vars s i"]  
    apply auto[1]
  using rec_queue_preserves_ch_spec[of i s B adds rems Receive_Message_Q "update_vars s i"]     
  unfolding Invariant_def 
   apply (auto simp add: update_vars_def)[1]     
  using insert_queue_preserves_aux_subset[of i s B adds rems  "update_vars s i"]
      unfolding Invariant_def  by fastforce       
     
(* lemma send_message_clear_mutex_temp_msg_guar:
    "i < procs conf \<Longrightarrow>
          state_conf s \<Longrightarrow>
          port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
          evnt (locals_' s ! i) = ev \<Longrightarrow>
          p_source conf (pt (locals_' s ! i)) \<Longrightarrow>
          p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
         comm_ex_port_id (communication_' s) (pt (locals_' s ! i)) \<Longrightarrow>
         port_in_part conf (schedule (locals_' s ! i)) (pt (locals_' s ! i)) \<Longrightarrow>
         \<not> port_full conf (communication_' s) (pt (locals_' s ! i)) \<Longrightarrow>
         t= s\<lparr>communication_' :=
                    port_set_mutex conf
                     (port_insert_message conf (communication_' s) (pt (locals_' s ! i)) (msg (locals_' s ! i)))
                     (pt (locals_' s
                          [i := (locals_' s ! i)
                             \<lparr>a_que_aux :=
                                set_que_aux conf (pt (locals_' s ! i)) (a_que_aux (locals_' s ! i))
                                 (add_mset (msg (locals_' s ! i))
                                   (get_que_aux conf (pt (locals_' s ! i)) (a_que_aux (locals_' s ! i))))\<rparr>] !
                          i))
                     0,
                    locals_' := locals_' s
                      [i := (locals_' s
                             [i := (locals_' s ! i)
                                \<lparr>a_que_aux :=
                                   set_que_aux conf (pt (locals_' s ! i)) (a_que_aux (locals_' s ! i))
                                    (add_mset (msg (locals_' s ! i))
                                      (get_que_aux conf (pt (locals_' s ! i)) (a_que_aux (locals_' s ! i))))\<rparr>] !
                             i)
                         \<lparr>ret_n := Suc 0\<rparr>]\<rparr> \<Longrightarrow>
    (Normal s, Normal t) \<in> Guarantee_Send_Receive i" 
   unfolding Guarantee_Send_Receive_def p_queuing_def ch_id_queuing_def  Guarantee_Send_Receive'_def
             port_get_mutex_def channel_get_mutex_def set_que_aux_def get_que_aux_def channel_set_messages_def 
          channel_insert_message_def Let_def port_insert_message_def channel_set_mutex_def 
          port_set_mutex_def state_conf_def Invariant_def chan_queuing_def chan_sampling_def
          channel_get_messages_def port_full_def channel_full_def
             channel_get_bufsize_def comm_ex_port_id_def Guarantee_mod_chan_def  
             p_queuing_def   ch_id_queuing_def                       
        apply (case_tac "data (the (chans (communication_' s)
             (port_channel conf (pt (locals_' s ! i)))))")   
    apply auto      
   using port_channel_get_channel 
   unfolding state_conf_def chan_queuing_def  chan_sampling_def not_less_eq_eq 
   by blast
 *)
     
lemma rec_message_clear_mutex_temp_msg_guar:
    " i < Sys_Config.procs conf \<Longrightarrow>
         state_conf s \<Longrightarrow>       
         port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
         evnt (locals_' s ! i) = Receive_Message_Q \<Longrightarrow>
         p_destination conf (pt (locals_' s ! i)) \<Longrightarrow>
         p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
         comm_ex_port_id (communication_' s) (pt (locals_' s ! i)) \<Longrightarrow>
         port_in_part conf (schedule (locals_' s ! i)) (pt (locals_' s ! i)) \<Longrightarrow>
         \<not> port_empty conf (communication_' s) (pt (locals_' s ! i)) \<Longrightarrow>
       t= s\<lparr>locals_' := locals_' s
                [i := (locals_' s
                       [i := (locals_' s ! i)
                          \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                       i)
                   \<lparr>r_que_aux :=
                      set_que_aux conf
                       (pt (locals_' s
                            [i := (locals_' s ! i)
                               \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                            i))
                       (r_que_aux
                         (locals_' s
                          [i := (locals_' s ! i)
                             \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                          i))
                       (add_mset
                         (the (ret_msg
                                (locals_' s
                                 [i := (locals_' s ! i)
                                    \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                                 i)))
                         (get_que_aux conf
                           (pt (locals_' s
                                [i := (locals_' s ! i)
                                   \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                                i))
                           (r_que_aux
                             (locals_' s
                              [i := (locals_' s ! i)
                                 \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                              i))))\<rparr>],
                communication_' :=
                  port_set_mutex conf
                   (port_remove_message conf (communication_' s)
                     (pt (locals_' s
                          [i := (locals_' s ! i)
                             \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                          i))
                     (the (ret_msg
                            (locals_' s
                             [i := (locals_' s ! i)
                                \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                             i))))
                   (pt (locals_' s
                        [i := (locals_' s
                               [i := (locals_' s ! i)
                                  \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                               i)
                           \<lparr>r_que_aux :=
                              set_que_aux conf
                               (pt (locals_' s
                                    [i := (locals_' s ! i)
                                       \<lparr>ret_msg :=
                                          port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                                    i))
                               (r_que_aux
                                 (locals_' s
                                  [i := (locals_' s ! i)
                                     \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                                  i))
                               (add_mset
                                 (the (ret_msg
                                        (locals_' s
                                         [i := (locals_' s ! i)
                                            \<lparr>ret_msg :=
                                               port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                                         i)))
                                 (get_que_aux conf
                                   (pt (locals_' s
                                        [i := (locals_' s ! i)
                                           \<lparr>ret_msg :=
                                              port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                                        i))
                                   (r_que_aux
                                     (locals_' s
                                      [i := (locals_' s ! i)
                                         \<lparr>ret_msg :=
                                            port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>] !
                                      i))))\<rparr>] !
                        i))
                   0\<rparr> \<Longrightarrow>
         (Normal s, Normal t) \<in> Guarantee_Send_Receive i"         
   unfolding Guarantee_Send_Receive_def p_queuing_def ch_id_queuing_def  Guarantee_Send_Receive'_def
             port_get_mutex_def channel_get_mutex_def set_que_aux_def get_que_aux_def channel_set_messages_def 
           Let_def port_remove_message_def channel_remove_message_def channel_set_mutex_def 
          port_set_mutex_def state_conf_def Invariant_def chan_queuing_def chan_sampling_def
          channel_get_messages_def 
             channel_get_bufsize_def comm_ex_port_id_def Guarantee_mod_chan_def  
             p_queuing_def   ch_id_queuing_def  port_get_message_def  channel_empty_def   port_empty_def               
        apply (case_tac "data (the (chans (communication_' s)            
             (port_channel conf (pt (locals_' s ! i)))))")   
    apply auto
    apply (metis diff_single_trivial)
       using multi_drop_mem_not_eq some_in_eq
  by (metis multiset_nonemptyE someI_ex)

definition post_1_i
where                
"post_1_i B adds rems \<equiv> 
    \<lbrace>\<forall>ch_id. 
      (\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (pt (\<acute>locals !j))) \<longrightarrow> 
      chans (\<acute>communication) ch_id = B ch_id \<and> 
     (\<forall>i.(a_que_aux (\<acute>locals !i) ch_id = adds i ch_id) \<and> 
         (r_que_aux (\<acute>locals !i) ch_id = rems i ch_id) )\<rbrace>"    

definition post_1_i_s
where                
"post_1_i_s s B adds rems \<equiv> 
    \<forall>ch_id. 
      (\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (pt (locals_' s !j))) \<longrightarrow> 
      chans (communication_' s) ch_id = B ch_id \<and> 
     (\<forall>i.(a_que_aux (locals_' s !i) ch_id = adds i ch_id) \<and> 
         (r_que_aux (locals_' s !i) ch_id = rems i ch_id))"

lemma stable_state_conf:"i < Sys_Config.procs conf \<Longrightarrow>      
      LocalRG_HoareDef.Sta {s. state_conf s}  (ArincMultiCoreState.Rely i)"
  unfolding state_conf_def Rely_def Rely_Send_Receive_def Sta_def
  by fastforce
  
lemma stable_post:"i < Sys_Config.procs conf \<Longrightarrow>      
      LocalRG_HoareDef.Sta {s. post_1_i_s s B adds rems}  (ArincMultiCoreState.Rely i)"
    unfolding post_1_i_s_def Rely_def Rely_Send_Receive_def Sta_def
    by fastforce
      
lemma stable_state:"i < Sys_Config.procs conf \<Longrightarrow>      
      LocalRG_HoareDef.Sta ({s. state_conf s} \<inter> {s. post_1_i_s s B adds rems}) (ArincMultiCoreState.Rely i)"
  using stable_state_conf stable_post by (fastforce intro:Sta_intro)
   
lemma receive_correct:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> receive_q_message_i i sat [ab1 B adds rems i  \<inter>
                          \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>, Rely i, 
                          Guarantee  i, Post_Arinc_i B adds rems i,UNIV]"
  apply (simp add:Guarantee_Send_Receive_eq_Guarantee )    
apply (simp add: Norm_def receive_q_message_i_def reflexive_Guarantee_Send)
apply (rule If,(auto simp add: reflexive_Guarantee_Send))
  apply (solve_sta_rec_send "ab1 B adds rems i")
 apply (rule Basic)
    apply (auto simp add: Post_Arinc_i_def modify_ret_msg_inv )
        apply (solve_sta_rec_send "ab1 B adds rems i")+                 
      apply(auto simp add: modify_ret_msg_guarantee Invariant_def)[4]     
apply (rule Seq[where q="Invariant B adds rems i \<inter>
                                    (\<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
                                    - \<lbrace>p_destination conf (pt (\<acute>locals ! i)) \<longrightarrow>
                                       p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow>
                                       comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       \<not> port_in_part conf (schedule (\<acute>locals ! i))
                                           (pt (\<acute>locals !
                                                i))\<rbrace>  \<inter> 
                                      \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = (Suc i)\<rbrace>"], 
            (auto simp add: reflexive_Guarantee_Send))
   apply (solve_sta_rec_send "ab1 B adds rems i")+
 apply (rule Await)           
    apply (solve_sta_rec_send "ab1 B adds rems i")+
   apply vcg                                      
    apply (auto simp add: comm_ex_port_id_def current_def  
                        modify_mut_inv  port_get_set_mutex)[1]
    apply (simp add: modify_mutex_send_guarantee Invariant_def)
 apply ( auto simp add: Let_def port_set_mutex_def )[1]         
  apply (rule Await)
     apply (solve_sta_rec_send "ab1 B adds rems i")+
  apply vcg
  apply auto
     apply (simp add: modify_ret_msg_mutex_zero_guarantee Invariant_def)
  apply (auto simp add: modify_mut_zero_ret_msg_inv, 
         simp add: rec_message_clear_mutex_temp_msg_guar Invariant_def)   
  by (auto simp add: modify_ret_msg_mutex_zero_guarantee 
                        modify_mut_zero_ret_msg_inv 
                         rec_queue_preserves_inv[simplified update_vars_def])
                         
    
lemma pre_state_com:
   "\<forall>ch_id. ch_id\<noteq> ch \<longrightarrow>
      chans (communication_' s) ch_id  = chans (communication_' s') ch_id  \<Longrightarrow> 
    (chans (communication_' s) ch \<noteq> chans (communication_' s') ch) \<longrightarrow>
     (\<forall>chs. chans (communication_' s) ch = Some chs \<longrightarrow>
       (\<exists>chs'. chans (communication_' s') ch = Some chs' \<and> chan_queuing chs = chan_queuing chs')) \<Longrightarrow>
    ports (communication_' s) = ports (communication_' s')  \<Longrightarrow>
   length (locals_' s) =  length (locals_' s') \<Longrightarrow>   
    state_conf s \<Longrightarrow>
    state_conf  s'"    
  unfolding  state_conf_def
  apply auto
     apply metis
    apply(case_tac "(channel_id cha) = ch")
    by auto
    
    
lemma pre_quecom_ch:
  assumes 
  a0:"i< procs conf" and
  a1:"ch = port_channel conf (pt(locals_' s!i))" and
  a2:"\<forall>ch_id. ch_id\<noteq> ch \<longrightarrow>
      chans (communication_' s) ch_id  = chans (communication_' s') ch_id" and
  a3:"(chans (communication_' s) ch \<noteq> chans (communication_' s') ch) \<longrightarrow>
     (\<forall>chs. chans (communication_' s) ch = Some chs \<longrightarrow>
       (\<exists>chs'. chans (communication_' s') ch = Some chs' \<and> chan_queuing chs = chan_queuing chs'))" and
  a4:"ports (communication_' s) = ports (communication_' s') " and
  a5:"length (locals_' s) =  length (locals_' s')" and
  a6:"\<forall>i. pt (locals_' s ! i) = pt (locals_' s' ! i)" and
  a7:"(\<forall>i.(a_que_aux (locals_' s !i) ch_id = a_que_aux (locals_' s' !i) ch_id) \<and> 
       (r_que_aux (locals_' s !i) ch_id = r_que_aux (locals_' s' !i) ch_id) )" and
  a8:"s\<in>Pre_QueCom_ch B adds rems ch_id"
  shows"s'\<in>Pre_QueCom_ch B adds rems ch_id"    
proof-
  have "state_conf s'" 
    using a8 pre_state_com[OF a2 a3 a4 a5] unfolding Pre_QueCom_ch_def by auto
  moreover 
  {assume 
     b0:"(\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (pt (locals_' s' !j)))"
    then have "s\<in>Inv_QueCom_ch B adds rems ch_id" using a8 a6 unfolding Pre_QueCom_ch_def
      by auto
    then have "s'\<in>Inv_QueCom_ch B adds rems ch_id"       
      unfolding Inv_QueCom_ch_def
      by (metis (lifting)  a0 a1 a2 a5 a6 a7 b0 calculation ch_spec_def channel_received_messages_def 
         channel_sent_messages_def channel_spec_dest2 
        channel_spec_intro mem_Collect_eq same_message_channel) 
   } ultimately show ?thesis unfolding Pre_QueCom_ch_def by auto
 qed
   
lemma pre_quecom_ch':
  assumes 
  a0:"i< procs conf" and
  a1:"ch = port_channel conf (pt(locals_' s!i))" and
  a2:"\<forall>ch_id. ch_id\<noteq> ch \<longrightarrow>
      chans (communication_' s) ch_id  = chans (communication_' s') ch_id" and
  a3:"(chans (communication_' s) ch \<noteq> chans (communication_' s') ch) \<longrightarrow>
     (\<forall>chs. chans (communication_' s) ch = Some chs \<longrightarrow>
       (\<exists>chs'. chans (communication_' s') ch = Some chs' \<and> chan_queuing chs = chan_queuing chs'))" and
  a4:"ports (communication_' s) = ports (communication_' s') " and
  a5:"length (locals_' s) =  length (locals_' s')" and
  a6:"\<forall>i. pt (locals_' s ! i) = pt (locals_' s' ! i)" and
  a7:"(\<forall>j. j\<noteq>i \<longrightarrow> (a_que_aux (locals_' s !j)  = a_que_aux (locals_' s' !j)) \<and> 
                    (r_que_aux (locals_' s !j)  = r_que_aux (locals_' s' !j) ) )" and   
  a7':"(\<forall>j. j\<noteq> port_channel conf (pt (locals_' s ! i)) \<longrightarrow> 
            a_que_aux ((locals_' s)!i) j = a_que_aux ((locals_' s')!i) j \<and>
            r_que_aux ((locals_' s)!i) j = r_que_aux ((locals_' s')!i) j)" and
  a8:"s\<in>Pre_QueCom_ch B adds rems ch_id"
  shows"s'\<in>Pre_QueCom_ch B adds rems ch_id"    
proof-
  have state:"state_conf s'" 
    using a8 pre_state_com[OF a2 a3 a4 a5] unfolding Pre_QueCom_ch_def by auto
  moreover 
  {assume 
     b0:"(\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (pt (locals_' s' !j)))"
    then have b0':"\<forall>j. j\<ge>procs conf \<or> ch_id\<noteq>port_channel conf (pt (locals_' s' !j))"
      using leI by auto 
        then have a7:"\<forall>i. (a_que_aux (locals_' s' !i) ch_id = a_que_aux (locals_' s !i) ch_id) \<and>
                         (r_que_aux (locals_' s' !i) ch_id = r_que_aux (locals_' s !i) ch_id)"
          using a7 a7' a6 by (metis a0 b0) 
            then have "s\<in>Inv_QueCom_ch B adds rems ch_id" using a8 a6 b0 unfolding Pre_QueCom_ch_def
        by auto     
        then have "s'\<in>Inv_QueCom_ch B adds rems ch_id"       
          unfolding Inv_QueCom_ch_def 
        by (metis (lifting)  a0 a1 a2 a5 a6 a7  b0 state ch_spec_def channel_received_messages_def 
           channel_sent_messages_def channel_spec_dest2 
          channel_spec_intro mem_Collect_eq same_message_channel)
   } ultimately show ?thesis unfolding Pre_QueCom_ch_def by auto
 qed   
   
lemma sta_no_channel_rely_send:
  " i < procs conf \<Longrightarrow>
    Sta (Pre_QueCom_ch B adds rems ch_id) (ArincMultiCoreState.Rely i)"  
  unfolding Sta_def 
proof clarsimp   
   fix x'::"'a vars_scheme" and y::"('a vars_scheme, 'b) xstate"
   assume a0:"i < Sys_Config.procs conf" and
           a1:"x' \<in> Pre_QueCom_ch B adds rems ch_id" and
           a2:"(Normal x', y) \<in> ArincMultiCoreState.Rely i"
   then obtain y' where y:"y = Normal y'" unfolding Rely_def by auto
   have "state_conf y'" 
   proof-{
       show ?thesis using a2 a1 y unfolding Pre_QueCom_ch_def 
           by (fastforce simp: rely_state_conf)
   } qed
   moreover{
     assume a3:"(\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (pt (locals_' y' !j)))"  
     then have "(\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (pt (locals_' x' !j)))" 
       using y a2 unfolding Rely_def by auto
     then have eq_vars:"
      chans (communication_' x') ch_id = chans (communication_' y') ch_id \<and>
       (\<forall>i.(a_que_aux (locals_' x' !i) ch_id = a_que_aux (locals_' y' !i) ch_id) \<and> 
           (r_que_aux (locals_' x' !i) ch_id = r_que_aux (locals_' y' !i) ch_id) )"
       using a2 y unfolding Rely_def Rely_Send_Receive_def by blast    
     moreover have x_inv:"x'\<in> Inv_QueCom_ch B adds rems ch_id" 
       using a1 a2 y a3 unfolding Pre_QueCom_ch_def Rely_def by fastforce
     moreover have "length (locals_' y') = length (locals_' x')"
       using  a2 rely_state_conf state_conf_def y calculation 
       unfolding Inv_QueCom_ch_def by (metis (no_types, lifting) mem_Collect_eq)      
     ultimately have "y'\<in>Inv_QueCom_ch B adds rems ch_id"        
       using  same_message_channel unfolding Inv_QueCom_ch_def
          by (metis (no_types, lifting) a2 ch_spec_def 
                    channel_received_messages_def channel_sent_messages_def 
                    channel_spec_def eq_vars mem_Collect_eq rely_state_conf y)
   }
   ultimately show "\<exists>y'. y = Normal y' \<and> y' \<in> Pre_QueCom_ch B adds rems ch_id" 
     unfolding Pre_QueCom_ch_def
     using y by auto 
 qed
   
declare sta_no_channel_rely_send[execs]

  
lemma modify_ret_m_QueCom:"i< procs conf \<Longrightarrow> 
      x \<in> Pre_QueCom_ch B adds rems ch_id \<Longrightarrow> 
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr> \<in>  Pre_QueCom_ch B adds rems ch_id" 
proof-
  let ?x' = "x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr>"
    let ?ch_id = "port_channel conf (pt(locals_' x!i))"
   assume a0:"i< procs conf" and
         a1:"x\<in>Pre_QueCom_ch B adds rems ch_id"
   then have a0':"i<length (locals_' x)" unfolding Pre_QueCom_ch_def state_conf_def by auto
   have b0:"(x, ?x', i) \<in> preserves_locals_constr" and
        b1:"a_que_aux (locals_' x ! i) = a_que_aux (locals_' ?x' ! i)" and
        b2:"r_que_aux (locals_' x ! i) = r_que_aux (locals_' ?x' ! i)" and
        b3:"chans (communication_' x) = chans (communication_' ?x')" and
        b4:"ports (communication_' x) = ports (communication_' ?x')"         
     using ret_msg_preserves_locals[OF a0'] by auto       
   have pts:"\<forall>i. pt (locals_' x ! i) = pt (locals_' ?x' ! i)" using b0
     using preserves_locals_D2 preserves_locals_D3 by fastforce
   have auxs:"(\<forall>i.(a_que_aux (locals_' x !i) ch_id = a_que_aux (locals_' ?x' !i) ch_id) \<and> 
       (r_que_aux (locals_' x !i) ch_id = r_que_aux (locals_' ?x' !i) ch_id) )"
     by (metis aux_eq b0 b1 b2) 
   thus ?thesis     
     using  pre_quecom_ch[OF a0 _ _ _ b4 preserves_locals_D1[OF b0] pts auxs a1]          
     by auto
 qed
   
lemma modify_mut_QueCom:
   "i< procs conf \<Longrightarrow> 
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>   
    x \<in> Pre_QueCom_ch B adds rems ch_id \<Longrightarrow>  
   x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) (Suc i)\<rparr> \<in> Pre_QueCom_ch B adds rems ch_id"
   proof-
  let ?x' = "x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) (Suc i)\<rparr>"
    let ?ch_id = "port_channel conf (pt(locals_' x!i))"
    assume a0:"i< procs conf" and
           a1':"(pt (locals_' x ! i)) \<in>  ports (communication_' x)" and
         a1:"x\<in>Pre_QueCom_ch B adds rems ch_id"
   then have a0':"i<length (locals_' x)" unfolding Pre_QueCom_ch_def state_conf_def by auto
   have p:"port_in_channel conf (pt (locals_' x ! i)) ?ch_id" 
     using a1 port_unique_channel[OF _ a1'] unfolding Pre_QueCom_ch_def  by auto
   have b0:"(x, ?x', i) \<in> preserves_locals_constr" and
        b0':"(x, ?x', port_channel conf (pt (locals_' x ! i))) \<in> preserves_comm_constr" and
        b1:"a_que_aux (locals_' x ! i) = a_que_aux (locals_' ?x' ! i)" and
        b2:"r_que_aux (locals_' x ! i) = r_que_aux (locals_' ?x' ! i)"   
     using modify_mutex_preserves_locals[OF p] by auto               
   have pts:"\<forall>i. pt (locals_' x ! i) = pt (locals_' ?x' ! i)" using b0
     using preserves_locals_D2 preserves_locals_D3 by fastforce
   have auxs:"(\<forall>i.(a_que_aux (locals_' x !i) ch_id = a_que_aux (locals_' ?x' !i) ch_id) \<and> 
       (r_que_aux (locals_' x !i) ch_id = r_que_aux (locals_' ?x' !i) ch_id) )"
     by (metis aux_eq b0 b1 b2)        
   thus ?thesis     
     using  pre_quecom_ch[OF a0 _ _ _  _ preserves_locals_D1[OF b0] pts auxs a1]  b0'
     unfolding port_set_mutex_def Let_def channel_set_mutex_def chan_queuing_def chan_sampling_def     
       preserves_comm_constr_def
     by auto
 qed
   
lemma modify_mut_zero_ret_QueCom:
   "i<procs conf \<Longrightarrow>
   x \<in> Pre_QueCom_ch B adds rems ch_id \<Longrightarrow>   
   port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
   comm_ex_port_id (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow>
   x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>],
     communication_' :=
           port_set_mutex conf (communication_' x) (pt (locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>] ! i)) 0\<rparr>
       \<in> Pre_QueCom_ch B adds rems ch_id"
   proof-
  let ?x' = "x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>],
     communication_' :=
           port_set_mutex conf (communication_' x) (pt (locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>] ! i)) 0\<rparr>"
    let ?ch_id = "port_channel conf (pt(locals_' x!i))"
    assume a0:"i< procs conf" and
           a1':"comm_ex_port_id (communication_' x) (pt (locals_' x ! i))" and
         a1:"x\<in>Pre_QueCom_ch B adds rems ch_id"
    then have a0':"i<length (locals_' x)" unfolding Pre_QueCom_ch_def state_conf_def by auto
    have a1':"(pt (locals_' x ! i)) \<in>  ports (communication_' x)" 
      using a1' unfolding comm_ex_port_id_def by auto 
   have p:"port_in_channel conf (pt (locals_' x ! i)) ?ch_id" 
     using a1 port_unique_channel[OF _ a1'] unfolding Pre_QueCom_ch_def  by auto
   have b0:"(x, ?x', i) \<in> preserves_locals_constr" and
        b0':"(x, ?x', port_channel conf (pt (locals_' x ! i))) \<in> preserves_comm_constr" and
        b1:"a_que_aux (locals_' x ! i) = a_que_aux (locals_' ?x' ! i)" and
        b2:"r_que_aux (locals_' x ! i) = r_que_aux (locals_' ?x' ! i)"   
     using modify_mutex_ret_msg_preserves_locals[OF a0' p, of ?x'] by auto
   have pts:"\<forall>i. pt (locals_' x ! i) = pt (locals_' ?x' ! i)" using b0
     using preserves_locals_D2 preserves_locals_D3 by fastforce
   have auxs:"(\<forall>i.(a_que_aux (locals_' x !i) ch_id = a_que_aux (locals_' ?x' !i) ch_id) \<and> 
       (r_que_aux (locals_' x !i) ch_id = r_que_aux (locals_' ?x' !i) ch_id) )"
     by (metis aux_eq b0 b1 b2)        
   thus ?thesis     
     using  pre_quecom_ch[OF a0 _ _ _  _ preserves_locals_D1[OF b0] pts auxs a1]  b0'
     unfolding port_set_mutex_def Let_def channel_set_mutex_def chan_queuing_def chan_sampling_def     
       preserves_comm_constr_def
     by auto
 qed
    
lemma remove_queue_preserves_QueCom:
  assumes a0:"i < procs conf" and
         a1:"x \<in> Pre_QueCom_ch B adds rems ch_id" and
         a2:"comm_ex_port_id (communication_' x) (pt (locals_' x ! i))" and
         a3:"x' = update_vars x i"          
   shows  "x' \<in> Pre_QueCom_ch B adds rems ch_id"  
proof-   
    let ?ch_id = "port_channel conf (pt(locals_' x!i))"    
    have a0':"i<length (locals_' x)" using a0 a1 unfolding Pre_QueCom_ch_def state_conf_def by auto
    then have eq_s':"x' = update_vars1 x i" using a3 update_vars by auto 
    have a1':"(pt (locals_' x ! i)) \<in>  ports (communication_' x)" 
      using a2 unfolding comm_ex_port_id_def by auto 
   have p:"port_in_channel conf (pt (locals_' x ! i)) ?ch_id" 
     using a1 port_unique_channel[OF _ a1'] unfolding Pre_QueCom_ch_def  by auto
   have b0:"(x, x', i) \<in> preserves_locals_constr" and
        b0':"(x, x', port_channel conf (pt (locals_' x ! i))) \<in> preserves_comm_constr" and
        b1:"(\<forall>j. j\<noteq> port_channel conf (pt (locals_' x ! i)) \<longrightarrow> r_que_aux ((locals_' x')!i) j = r_que_aux ((locals_' x)!i) j)" and
        b2:"a_que_aux (locals_' x ! i) = a_que_aux (locals_' x' ! i)"   
     using transit_rec_que_preserve_locals'[OF a0' p eq_s'] by auto              
   have pts:"\<forall>i. pt (locals_' x ! i) = pt (locals_' x' ! i)" using b0
     using preserves_locals_D2 preserves_locals_D3 by fastforce
             
   have chans:" chans (communication_' x) ?ch_id \<noteq> chans (communication_' x') ?ch_id \<longrightarrow>
    (\<forall>chs. chans (communication_' x) ?ch_id = Some chs \<longrightarrow>
           (\<exists>chs'. chans (communication_' x') ?ch_id = Some chs' \<and> chan_queuing chs = chan_queuing chs'))"
     using eq_s' unfolding port_set_mutex_def port_insert_message_def Let_def channel_insert_message_def
       channel_set_messages_def channel_get_messages_def channel_set_mutex_def chan_queuing_def chan_sampling_def 
       port_get_message_def port_remove_message_def channel_remove_message_def If_def
       update_vars1_def
     apply auto  
        apply (case_tac "data (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! i)))))")
       apply (case_tac x11) apply auto
       apply (case_tac "data chs") by auto     
   show ?thesis     
     using  pre_quecom_ch'[OF a0 _ _ chans  _ preserves_locals_D1[OF b0] pts _]  b0'
     unfolding port_set_mutex_def Let_def channel_set_mutex_def chan_queuing_def chan_sampling_def     
       preserves_comm_constr_def port_insert_message_def channel_insert_message_def
     using a1 b0 b1 b2 preserves_locals_D2 by fastforce     
 qed
    
lemma receive_correct':
  " i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> receive_q_message_i i sat [Pre_QueCom_ch B adds rems ch_id \<inter>
                           \<lbrace>evnt (\<acute>locals ! i) =
                            Receive_Message_Q\<rbrace>, ArincMultiCoreState.Rely
                                              i, Guarantee i, Pre_QueCom_ch B adds rems ch_id,UNIV]"
 apply (simp add:Guarantee_Send_Receive_eq_Guarantee )    
 apply (auto simp add: Norm_def receive_q_message_i_def reflexive_Guarantee_Send)
apply (rule If,(auto simp add: reflexive_Guarantee_Send))
   apply  (solve_sta_rec_send "Pre_QueCom_ch B adds rems ch_id")
 apply (rule Basic)
    apply (auto simp add: modify_ret_m_QueCom )
        apply  (solve_sta_rec_send "Pre_QueCom_ch B adds rems ch_id")+    
    apply(auto simp add: modify_ret_msg_guarantee  Pre_QueCom_ch_def)[4] 
apply (rule Seq[where q="Pre_QueCom_ch B adds rems ch_id \<inter>
                                    (\<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
                                    - \<lbrace>p_destination conf (pt (\<acute>locals ! i)) \<longrightarrow>
                                       p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow>
                                       comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       \<not> port_in_part conf (schedule (\<acute>locals ! i))
                                           (pt (\<acute>locals !
                                                i))\<rbrace>  \<inter> 
                                      \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = (Suc i)\<rbrace>"], 
            (auto simp add: reflexive_Guarantee_Send))
   apply (solve_sta_rec_send "Pre_QueCom_ch B adds rems ch_id")+
 apply (rule Await)           
    apply (solve_sta_rec_send "Pre_QueCom_ch B adds rems ch_id")+
 apply vcg                        
 apply (auto simp add: comm_ex_port_id_def current_def  modify_mut_QueCom
                          port_get_set_mutex)[1]
    apply (simp add: modify_mutex_send_guarantee Pre_QueCom_ch_def)
    apply ( auto simp add: Let_def port_set_mutex_def )[1]   
  apply (rule Await)
     apply (solve_sta_rec_send "Pre_QueCom_ch B adds rems ch_id")+
  apply vcg
  apply auto
    apply (simp add: modify_ret_msg_mutex_zero_guarantee Pre_QueCom_ch_def)
    apply (auto simp add: modify_mut_zero_ret_QueCom)     
  apply (auto simp add: remove_queue_preserves_QueCom[simplified update_vars_def])
  by (simp add: rec_message_clear_mutex_temp_msg_guar Pre_QueCom_ch_def)
 
end      
  