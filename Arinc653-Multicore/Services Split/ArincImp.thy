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
theory ArincImp
imports "ArincMultiCoreState" 
begin 

  

section {* Event Specification *}

subsection {* send queuing message param *}

definition send_q_message_i1::"(vars,(Evnt\<times>nat),Faults,Events) com"
where
"send_q_message_i1 \<equiv>                       
                     \<acute>communication :==\<^sub>E\<^sub>V \<acute>communication;;
                     (IF True THEN 
                       \<acute>communication :==\<^sub>g\<^sub>E\<^sub>V \<acute>communication                       
                     ELSE
                      \<acute>communication :==\<^sub>g\<^sub>E\<^sub>V \<acute>communication
                     FI)
                   
 "
definition send_q_message_i::"nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults,Events) com"
where
"send_q_message_i i \<equiv>
   IF (\<not> (comm_ex_port_id \<acute>communication (pt (\<acute>locals !i)))) \<or>
       (\<not> (p_queuing conf (pt (\<acute>locals!i)))) \<or>  
       (\<not> (p_source conf (pt (\<acute>locals!i)))) \<or>
       (\<not> port_in_part conf (current (schedule (\<acute>locals!i))) (pt (\<acute>locals!i)))  
    THEN
        \<acute>locals :==\<^sub>E\<^sub>V \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 0\<rparr>)]
   ELSE       
     (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (port_get_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) = 0)
        (\<acute>communication :==\<^sub>s (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) (i+1))));;
     IF port_full conf \<acute>communication (pt ((\<acute>locals)!i))  THEN          
       (\<acute>locals :==\<^sub>E\<^sub>V \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 1\<rparr>)];;
       \<acute>communication :==\<^sub>E\<^sub>V (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) 0))
     ELSE
       (\<acute>communication :==\<^sub>E\<^sub>V 
          port_insert_message conf \<acute>communication
            (pt (\<acute>locals!i)) (msg (\<acute>locals!i))  ;;
       \<acute>locals :==\<^sub>E\<^sub>V 
          \<acute>locals[i:=((\<acute>locals!i)
             \<lparr>a_que_aux := set_que_aux conf (pt ((\<acute>locals)!i)) (a_que_aux (\<acute>locals ! i)) 
                            (get_que_aux conf (pt ((\<acute>locals)!i)) (a_que_aux (\<acute>locals ! i)) + 
                              {# (msg (\<acute>locals!i)) #})
             \<rparr>)];;                  
       \<acute>communication :==\<^sub>E\<^sub>V (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) 0);;
       \<acute>locals :==\<^sub>E\<^sub>V \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 1\<rparr>)])        
     FI
   FI                  
"


primrec events::"Evnt \<Rightarrow> nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults,Events) com"
where 
"events Send_Message_Q m = (send_q_message_i m)"


subsection {* mapping from paraeterized event to list *}


definition execute_service :: "nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults,Events) com"
where
"execute_service i \<equiv> 
  IF evnt ((\<acute>locals)!i) = Send_Message_Q  THEN    
     Call (Send_Message_Q,i)
FI
"  
   

  
definition \<Gamma> :: "(Evnt\<times>nat) \<Rightarrow> ((vars,(Evnt\<times>nat),Faults,Events) com) option"
where
"
\<Gamma> \<equiv> (\<lambda> (s,m). if (m<procs conf) then Some (events s m) else None)
"

lemma body_send:"i<procs conf \<Longrightarrow>  \<Gamma> (Send_Message_Q,i) = Some (send_q_message_i i)"
unfolding \<Gamma>_def by auto


text {*modification of non-relevant vars (communication and local\_constrains)
       preserves channel spec*}



subsection {* instructions preserving locals  *}

lemma ret_chan_preserves_locals:
  "i< length (locals_' x) \<Longrightarrow>
   x' =  x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<Longrightarrow>
   (x,x',i) \<in> preserves_locals_constr \<and>
   a_que_aux ((locals_' x)!i) = a_que_aux ((locals_' x')!i) \<and>
   r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i) \<and>
   chans (communication_' x) = chans(communication_' x') \<and>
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
 
  

lemma modify_a_aux_msg_preserve_locals:
  "i< length (locals_' s) \<Longrightarrow>
   port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
   s' = s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)
         \<lparr>a_que_aux := set_que_aux conf (pt (locals_' s!i)) (a_que_aux (locals_' s ! i)) 
                      (get_que_aux conf (pt (locals_' s!i)) (a_que_aux (locals_' s ! i)) + 
                      {# m #})\<rparr>]\<rparr> \<Longrightarrow>
   (s,s',i) \<in> preserves_locals_constr \<and> 
   (s,s', ch_id) \<in> preserves_comm_constr \<and>
    channel_get_messages (the (chans (communication_' s) ch_id)) = 
     channel_get_messages (the (chans (communication_' s') ch_id)) \<and>
    msg ((locals_' s)!i) = msg ((locals_' s')!i) \<and> 
    a_que_aux ((locals_' s')!i) ch_id = a_que_aux ((locals_' s)!i) ch_id + {# m #} \<and>     
    (\<forall>ch_id'. ch_id'\<noteq>ch_id \<longrightarrow> a_que_aux ((locals_' s')!i) ch_id' = a_que_aux ((locals_' s)!i) ch_id') \<and>
    r_que_aux ((locals_' s)!i) = r_que_aux ((locals_' s')!i) \<and>
   channel_get_mutex (the (chans (communication_' s) ch_id))  \<noteq> 0 \<and>
    channel_get_mutex (the (chans (communication_' s) ch_id))  =
   channel_get_mutex (the (chans (communication_' s') ch_id)) "
 using port_channel
  unfolding  Invariant_def  preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def  port_get_mutex_def
              port_in_channel_def port_channel_def set_que_aux_def get_que_aux_def
  by (cases "(the (chans (communication_' s) ch_id))",auto)


lemma modify_que_preserve_locals:
  "
  state_conf s \<Longrightarrow>
  port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>
  p_queuing conf  (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
   s' = s\<lparr>communication_' :=
                    port_insert_message conf (communication_' s) (pt (locals_' s ! i)) (msg (locals_' s ! i))\<rparr> \<Longrightarrow>
   (s,s',i) \<in> preserves_locals_constr \<and> 
   (s,s', ch_id) \<in> preserves_comm_constr \<and>    
    msg ((locals_' s)!i) = msg ((locals_' s')!i) \<and> 
    a_que_aux ((locals_' s)!i) = a_que_aux ((locals_' s')!i) \<and>
    r_que_aux ((locals_' s)!i) = r_que_aux ((locals_' s')!i)  \<and>
    channel_get_mutex (the (chans (communication_' s) ch_id))  \<noteq> 0 \<and>
    channel_get_mutex (the (chans (communication_' s) ch_id))  =
    channel_get_mutex (the (chans (communication_' s') ch_id)) \<and>
     channel_get_messages (the (chans (communication_' s) ch_id)) + 
             {# msg ((locals_' s')!i) #} =  
          channel_get_messages (the (chans (communication_' s') ch_id))"
 using port_channel p_queuing_chan_queuing
  unfolding  Invariant_def  preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def  port_get_mutex_def
              port_in_channel_def port_channel_def  port_insert_message_def 
             channel_get_mutex_def chan_queuing_def chan_sampling_def channel_insert_message_def
             channel_set_messages_def channel_get_messages_def
  by (cases "data (the (chans (communication_' s) ch_id))",auto,fastforce)
 

subsection {* instructions preserving Invariant  *}

  
lemma modify_mut_chan:
  "i<length (locals_' x) \<Longrightarrow>
   x\<in> channel_spec B \<Longrightarrow>  
   port_in_channel conf (pt (locals_' x ! i)) ch_id \<Longrightarrow>    
   x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) (Suc i)\<rparr> \<in> channel_spec B"
using modify_mutex_preserves_locals local_constr_mut_to_i_chan_spec
by fastforce

lemma modify_mut_zero_chan:
   "i<length (locals_' x) \<Longrightarrow>
   x\<in> channel_spec B \<Longrightarrow> 
   ch_spec B ch_id x \<Longrightarrow>
   port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
   port_in_channel conf (pt (locals_' x ! i)) ch_id \<Longrightarrow>
   x\<lparr>communication_' :=
       port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) 0\<rparr>
       \<in> channel_spec B"
using modify_mutex_preserves_locals local_constr_ch_spec_channel_spec
by fastforce

lemma modify_ret_inv:"i< procs conf \<Longrightarrow> 
      x\<in> Invariant B \<Longrightarrow> 
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> Invariant B"
apply(drule procs_len_locals,assumption)
using Invariant_eq ret_chan_preserves_locals
unfolding Invariant_def 
             state_conf_def
by blast


lemma modify_ret_inva':"i< length (locals_' x) \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>     
      ch_spec B (port_channel conf (pt (locals_' x ! i))) x \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> 
        {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x}"
using ch_spec_eq[of x "x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr>" i "(port_channel conf (pt (locals_' x ! i)))" B]
     ret_chan_preserves_locals
unfolding Invariant_def 
             
by (auto)


lemma modify_ret_inv'':"i< length (locals_' x) \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>
      port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
      p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> 
        \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
        \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace>"
using ret_chan_preserves_locals
unfolding preserves_locals_constr_def Invariant_def 
            
by auto

lemma modify_ret_inv_ch_spec:"i< procs conf \<Longrightarrow> 
      x\<in> Invariant B \<Longrightarrow> 
      ch_spec B (port_channel conf (pt (locals_' x ! i))) x \<Longrightarrow>
      port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
      comm_ex_port_id (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow>
      p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> 
       (Invariant B \<inter> {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x}) \<inter>
       \<lbrace> comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
       \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
       \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace>"
  apply(frule procs_len_locals, assumption)
  using modify_ret_inv modify_ret_inv''  modify_ret_inva'[of i x B]
  unfolding   comm_ex_port_id_def       
  by (auto simp add: Invariant_def)


lemma modify_mut_inv':
   "i< length (locals_' x) \<Longrightarrow> 
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<in> Invariant B \<Longrightarrow> 
   x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) (Suc i)\<rparr> \<in> (channel_spec B)"
unfolding Invariant_def 
            
by (auto,metis modify_mut_chan port_exist_unique_channel)

lemma modify_mut_inv'':
   " 
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<in>  Invariant B \<Longrightarrow> 
   x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) m\<rparr> \<in>
      {s. state_conf s}
   "
  using port_exist_unique_channel port_channel
  unfolding Invariant_def state_conf_def
            Let_def  port_set_mutex_def 
         chan_queuing_def chan_sampling_def channel_set_mutex_def
 by(cases "data (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! i)))))",auto)
 

lemma modify_mut_inv:
   "i< procs conf \<Longrightarrow> 
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<in> Invariant B \<Longrightarrow> 
   x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) (Suc i)\<rparr> \<in> Invariant B"
apply (drule procs_len_locals,assumption)
using  modify_mut_inv'  modify_mut_inv''
unfolding Invariant_def
by fast
  

lemma modify_mut_zero_inv':
   "i < length (locals_' x) \<Longrightarrow>
   x \<in> Invariant B \<Longrightarrow>
   ch_spec B (port_channel conf (pt (locals_' x ! i))) x \<Longrightarrow>
   port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<lparr>communication_' :=
       port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) 0\<rparr>
       \<in> (channel_spec B)"
unfolding Invariant_def 
          
by (auto, metis port_exist_unique_channel modify_mut_zero_chan port_channel)

lemma modify_mut_zero_inv:
   "i < procs conf \<Longrightarrow>
   x \<in> Invariant B \<Longrightarrow>
   ch_spec B (port_channel conf (pt (locals_' x ! i))) x \<Longrightarrow>
   port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
   comm_ex_port_id (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow>
   x\<lparr>communication_' :=
       port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) 0\<rparr>
       \<in> Invariant B"
   apply (drule procs_len_locals,assumption)
using modify_mut_zero_inv' modify_mut_inv''
unfolding Invariant_def comm_ex_port_id_def by fast

lemma modify_aux_msg_send_post:
assumes as0:"i<procs conf" and
        as1:"s \<in>( Invariant B \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                 \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>
                 \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
          \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
          add_mset m
           (B (port_channel conf (pt (\<acute>locals ! i))) + 
            channel_sent_messages (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
           channel_received_messages (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<and>
          channel_received_messages  (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages  (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (channel_get_messages ((the (chans \<acute>communication  (port_channel conf (pt (\<acute>locals ! i)))))))
          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>)"
shows "s\<lparr>locals_' := locals_' s
               [i := (locals_' s ! i)
                  \<lparr>a_que_aux :=
                     set_que_aux conf (pt (locals_' s ! i)) (a_que_aux (locals_' s ! i))
                      (add_mset m (get_que_aux conf (pt (locals_' s ! i)) (a_que_aux (locals_' s ! i))))\<rparr>]\<rparr>\<in>
           (Invariant B \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<rbrace> \<inter> 
                   \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>
                   \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x})"
proof-
let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)
                  \<lparr>a_que_aux := set_que_aux conf (pt (locals_' s!i)) (a_que_aux (locals_' s ! i)) 
                      (get_que_aux conf (pt (locals_' s!i)) (a_que_aux (locals_' s ! i)) + 
                      {# m #})\<rparr>]\<rparr>"
  let ?ch = "port_channel conf (pt (locals_' s ! i))"
 have eq_s:"?s' = s\<lparr>locals_' := locals_' s
               [i := (locals_' s ! i)
                  \<lparr>a_que_aux :=
                     set_que_aux conf (pt (locals_' s ! i)) (a_que_aux (locals_' s ! i))
                      (add_mset m (get_que_aux conf (pt (locals_' s ! i)) (a_que_aux (locals_' s ! i))))\<rparr>]\<rparr>"
   by auto
 have d:"?s' = ?s'" by auto 
 have a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" 
     using as0 as1 unfolding Invariant_def state_conf_def
      by auto  
 have port_in_channel:
   "port_in_channel conf (pt (locals_' s ! i)) (port_channel conf (pt (locals_' s ! i))) "
   using as0 as1 port_exist_unique_channel port_channel unfolding comm_ex_port_id_def Invariant_def by fast
 have a5:"i< length (locals_' s)" using as0 as1  
     unfolding Invariant_def state_conf_def
      by auto
 moreover have a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', port_channel conf (pt (locals_' s ! i))) \<in> preserves_comm_constr" and
      a2:"channel_get_messages (the (chans (communication_' s)  ?ch)) = 
          channel_get_messages (the (chans (communication_' ?s')  ?ch))" and
     a3:"msg ((locals_' s)!i) = msg ((locals_' ?s')!i)" and
     a4:"a_que_aux ((locals_' ?s')!i) ?ch = a_que_aux ((locals_' s)!i) ?ch + {# m #}" and
     a4':"\<forall>ch'. ch'\<noteq>?ch \<longrightarrow> a_que_aux ((locals_' ?s')!i) ch' = a_que_aux ((locals_' s)!i) ch'" and
     a6:"r_que_aux ((locals_' s)!i) = r_que_aux ((locals_' ?s')!i)" and
     qmut_not_zero: "channel_get_mutex (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i))))) \<noteq> 0" and
     eq_qmut : "channel_get_mutex (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i))))) = 
                channel_get_mutex (the (chans (communication_' ?s') (port_channel conf (pt (locals_' s ! i)))))" and
     state:  "state_conf s"   
     using as1 as0 modify_a_aux_msg_preserve_locals[OF a5  port_in_channel _ d] 
     unfolding  port_get_mutex_def Let_def Invariant_def
     by auto   
  moreover have
    a8:"p_queuing conf (pt (locals_' s ! i))" and 
    a9:" channel_get_messages (the (chans (communication_' s)  ?ch)) = 
            (B ?ch + channel_sent_messages  ?ch  (locals_' s)) -
                 channel_received_messages  ?ch (locals_' s) + {# m #} \<and>
            channel_received_messages  ?ch (locals_' s) \<subseteq>#
             (B ?ch + channel_sent_messages  ?ch (locals_' s)) \<and>
          size (channel_get_messages ((the (chans (communication_' s)  ?ch)))) \<le> 
            channel_size (get_channel conf ?ch)" and 
    a10:"?ch = ?ch" using as1 by auto      
  have "ch_spec B ?ch ?s'"  
    using a0' a3 a9 modify_que_channel_ch_spec[OF a5 state a0 a2 a4 a6 a1 port_in_channel a8, of B]    
    by metis
  moreover have "?s' \<in> Invariant B"
    using as1 modify_que_channel_spec[OF _ a0 qmut_not_zero eq_qmut a1] a4' a6  
    unfolding Invariant_def  state_conf_def
    by auto
  ultimately show ?thesis using as1 by fastforce
qed  

lemma modify_que_post: 
assumes as0:"i < procs conf" and
        as1:"s\<in>(Invariant B \<inter> (\<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<rbrace> \<inter>             
            \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace>) \<inter>
            \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>
         \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x} \<inter>
         - \<lbrace>port_full conf \<acute>communication (pt (\<acute>locals ! i))\<rbrace>)"
shows " 
          s\<lparr>communication_' := 
            port_insert_message conf (communication_' s) 
                               (pt (locals_' s ! i)) (msg (locals_' s ! i))\<rparr>
                \<in>Invariant B \<inter> 
               \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                   \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>                    
                   \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace> \<inter>
                   \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   \<lbrace>channel_get_messages (the (chans \<acute>communication  (port_channel conf (pt (locals_' s ! i))))) =
          B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages  (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
           channel_received_messages  (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals  +
             {#msg (\<acute>locals ! i)#} \<and>
          channel_received_messages  (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages  (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (channel_get_messages ((the (chans \<acute>communication  (port_channel conf (pt (locals_' s ! i)))))))
          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"
proof -
  let ?s' = " s\<lparr>communication_' :=
                    port_insert_message conf (communication_' s) 
                      (pt (locals_' s ! i)) (msg (locals_' s ! i))\<rparr>"
  let ?ch = "port_channel conf (pt (locals_' s ! i))"
  have s:"?s' = ?s'" by auto
  have as0:"i < length (locals_' s)" using as0 as1 procs_len_locals by auto
  have port_in_channel:
   "port_in_channel conf (pt (locals_' s ! i)) ?ch "
   using as0 as1 port_exist_unique_channel port_channel unfolding Invariant_def comm_ex_port_id_def by fast
  then obtain chan where chan:"chans (communication_' s) ?ch = Some chan"
    using as0 as1 unfolding Invariant_def state_conf_def port_in_channel_def
    by fastforce
  then obtain chan' where chan':"chans (communication_' ?s') ?ch = Some chan'"
      using as0 as1 
      unfolding Invariant_def state_conf_def port_in_channel_def port_insert_message_def
      by fastforce
  have state:
   "state_conf s" using as1 unfolding Invariant_def by auto
  have 
     a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" and 
     a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', ?ch) \<in> preserves_comm_constr" and      
     a3:"msg ((locals_' s)!i) = msg ((locals_' ?s')!i)" and
     a4:"a_que_aux ((locals_' s)!i) = a_que_aux ((locals_' ?s')!i) \<and> 
         r_que_aux ((locals_' s)!i) = r_que_aux ((locals_' ?s')!i)" and
     qmut_not_zero: "channel_get_mutex (the (chans (communication_' s) ?ch)) \<noteq> 0" and
     eq_qmut : "channel_get_mutex (the (chans (communication_' s) ?ch)) = 
                channel_get_mutex (the (chans (communication_' ?s') ?ch))" and
     a5:"ch_spec B ?ch s" and
     a6: "i< length (locals_' s)" and 
     a7: "p_queuing conf (pt (locals_' s !i))" and
     a8: "\<not> port_full conf (communication_' s) (pt(locals_' s!i))" and
     a9: "channel_get_messages chan + {# msg ((locals_' ?s')!i) #} =  
            channel_get_messages chan'"
     using as0 as1 chan chan' modify_que_preserve_locals [OF state port_in_channel _ _ s]  state
     unfolding Invariant_def 
         by auto
 moreover have "?s'\<in>\<lbrace>channel_get_messages chan' =
          B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages  (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
          channel_received_messages  (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals  +
            {#msg (\<acute>locals ! i)#} \<and>
           channel_received_messages  (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals  \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages  (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (channel_get_messages chan')
          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"
    using chan chan' modify_que_channel_ch_spec1[OF state a5 a0 chan chan' a9 a4 port_in_channel a8 a7] 
       by fastforce
  moreover have "?s' \<in> Invariant B"
    using as1 modify_que_channel_spec[OF  _ a0 qmut_not_zero eq_qmut a1]
    unfolding Invariant_def  state_conf_def  Let_def  port_insert_message_def chan_queuing_def chan_sampling_def    
     ch_id_queuing_def p_queuing_def channel_insert_message_def channel_get_messages_def  channel_set_messages_def    
    by(cases "data (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i)))))",auto)        
  ultimately show ?thesis 
    using as1  eq_qmut chan chan' 
    unfolding port_get_mutex_def port_insert_message_def comm_ex_port_id_def
    by auto
qed



lemma modify_ret_n_guarantee: "i < procs conf \<Longrightarrow>
       s \<in> Invariant B \<Longrightarrow>     
       (Normal s, Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := u\<rparr>]\<rparr>))
       \<in> Guarantee_Send_Receive B i"
proof -
let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := u\<rparr>]\<rparr>" and
     ?p = "(port_channel conf (pt (locals_' s !i)))"
  assume a0: "i < procs conf" and
         a1:"s \<in> Invariant B"          
  have "((mut (the (chans (communication_' s) ?p))) = 0 \<longrightarrow>
        ch_spec B ?p s) \<longrightarrow>
       (mut (the (chans (communication_' ?s') ?p)) = 0 \<longrightarrow>
         ch_spec B ?p ?s')"  
  proof (clarify) 
    assume a01:"mut (the (chans (communication_' s) ?p)) = 0 \<longrightarrow>
            ch_spec B ?p s " and
           a02:"mut (the (chans (communication_' ?s') ?p)) = 0"
    have ch:"ch_spec B (port_channel conf (pt (locals_' s ! i))) s" 
      using a01 a02 by auto
    have s0:"(s, ?s', i) \<in> preserves_locals_constr"    
      using a0 a1 unfolding preserves_locals_constr_def
      unfolding Invariant_def state_conf_def by auto          
    show "ch_spec B ?p ?s'"        
     using  local_constr_eq_que_ch_spec[OF ch s0] a0 a1
     unfolding Invariant_def state_conf_def
     by auto      
  qed      
  then show ?thesis
  using   a0 a1 
    unfolding Guarantee_Send_Receive_def Guarantee_Send_Receive'_def Invariant_def  state_conf_def                
  by auto    
qed  

lemma modify_mutex_send_guarantee: 
   "
   s \<in> Invariant B \<Longrightarrow> 
   p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = 0 \<Longrightarrow>   
   (Normal s, Normal (s\<lparr>communication_' := 
          port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>))
      \<in> Guarantee_Send_Receive B i"
unfolding state_conf_def Guarantee_Send_Receive'_def Guarantee_Send_Receive_def Invariant_def  port_set_mutex_def 
                port_get_mutex_def channel_get_mutex_def chan_queuing_def
              channel_set_mutex_def ch_id_queuing_def Let_def p_queuing_def chan_sampling_def
by auto


lemma modify_mutex_zero_send_guarantee: 
   "i < procs conf \<Longrightarrow>
   s \<in> Invariant B \<Longrightarrow> 
   p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex  conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow> 
   ch_spec B (port_channel conf (pt (locals_' s ! i))) s \<Longrightarrow>  
   (Normal s, Normal (s\<lparr>communication_' := 
          port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) 0\<rparr>))
      \<in> Guarantee_Send_Receive B i"
proof -
  let ?s' = "s\<lparr>communication_' := port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) 0\<rparr>" and
     ?p = "port_channel conf (pt (locals_' s !i))"
  assume a0: "i<procs conf" and
         a1:"s \<in> Invariant B" and
         a2: "p_queuing conf (pt (locals_' s ! i))" and
         a3: "port_get_mutex  conf (communication_' s) (pt (locals_' s ! i)) = Suc i" and
         a4: "ch_spec B (port_channel conf (pt (locals_' s ! i))) s"  
  have a0:"i<length (locals_' s)" using procs_len_locals[OF a0 a1] by auto
  then have
    "((mut (the (chans (communication_' s) ?p))) = 0 \<longrightarrow>
        ch_spec B ?p s) \<longrightarrow>
     (mut (the (chans (communication_' ?s') ?p)) = 0 \<longrightarrow>
        ch_spec B ?p ?s')" 
   proof- 
     have l:" i< length (locals_' s)" and
            "(s,?s', i) \<in> preserves_locals_constr" and    
            "(channel_get_messages (the (chans (communication_' s) ?p)) = 
              channel_get_messages (the (chans (communication_' ?s') ?p)))"     
       using a2 a0 a1 
       unfolding  Invariant_def  preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def channel_set_mutex_def p_queuing_def ch_id_queuing_def
              channel_get_messages_def 
       by auto
       thus ?thesis using local_constr_eq_que_ch_spec[OF a4 ] by fastforce
  qed
  thus ?thesis using a0 a1 a2 a3 a4
  unfolding state_conf_def Guarantee_Send_Receive'_def Guarantee_Send_Receive_def Invariant_def  port_set_mutex_def 
                port_get_mutex_def channel_get_mutex_def chan_queuing_def
              channel_set_mutex_def ch_id_queuing_def Let_def p_queuing_def chan_sampling_def  
  by auto
qed


lemma modify_a_aux_msg_guarantee: "i<procs conf \<Longrightarrow>
           s \<in> Invariant B \<Longrightarrow>
           p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>           
           evnt (locals_' s ! i) = ev \<Longrightarrow>
           port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
           (Normal s,
            Normal ( s\<lparr>locals_' := locals_' s [i := (locals_' s ! i)
              \<lparr>a_que_aux := 
               set_que_aux conf (pt (locals_' s ! i))
                 (a_que_aux (locals_' s ! i))
              (add_mset m
                (get_que_aux conf (pt (locals_' s ! i))
                  (a_que_aux (locals_' s ! i))))\<rparr>]\<rparr>))
           \<in> Guarantee_Send_Receive B i"
apply (drule procs_len_locals,assumption)
unfolding state_conf_def Guarantee_Send_Receive'_def Guarantee_Send_Receive_def Invariant_def  port_set_mutex_def 
                port_get_mutex_def channel_get_mutex_def chan_queuing_def
              channel_set_mutex_def ch_id_queuing_def Let_def p_queuing_def chan_sampling_def set_que_aux_def get_que_aux_def
by auto


lemma modify_que_send_guarantee:
    assumes a0:"i<procs conf" and
     a1:"s \<in> Invariant B \<inter> ( \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace>) \<inter>
                    - \<lbrace>p_source conf (pt (\<acute>locals ! i)) \<longrightarrow>
                       p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow>
                       \<not> port_in_part conf (schedule (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
                    \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>                    
                    - \<lbrace>port_full conf \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<and>
               t = s\<lparr>communication_' :=
                       port_insert_message conf (communication_' s) (pt (locals_' s ! i)) (msg (locals_' s ! i))\<rparr>"
   shows "(Normal s, Normal t) \<in> Guarantee_Send_Receive B i"
proof -
  
  have h1:"length (locals_' s) = length (locals_' t) \<and>   
        evnt (locals_' s!i) = evnt (locals_' t !i) \<and> 
        (\<forall>j. (j\<noteq>i) \<longrightarrow> (locals_' s)!j = (locals_' t)!j) \<and>
        pt (locals_' s !i) =  pt (locals_' t !i)               
        "
  using a0 a1 unfolding 
      Invariant_def state_conf_def   
          Let_def ch_id_queuing_def p_queuing_def by auto
  moreover have "state_conf s = state_conf t"
  proof - 
    have "((\<forall>p_id\<in>(ports (communication_' s)).  
               \<exists>p\<in>(ports_conf (commconf conf)). port_id p=p_id) =
            (\<forall>p_id\<in>(ports (communication_' t)).  
               \<exists>p\<in>(ports_conf (commconf conf)). port_id p=p_id))"
    using a0 a1 unfolding Let_def port_insert_message_def       
    by auto
    also have "((\<forall>ch\<in>(channels_conf (commconf conf)). 
              \<exists>ch_s. (chans (communication_' s) (channel_id ch) = Some ch_s \<and> 
                channel_queuing ch = chan_queuing  ch_s)) =
             (\<forall>ch\<in>(channels_conf (commconf conf)). 
              \<exists>ch_s. (chans (communication_' t) (channel_id ch) = Some ch_s \<and> 
             channel_queuing ch = chan_queuing  ch_s)))"
       using a0 a1
       unfolding state_conf_def  Invariant_def  chan_queuing_def Let_def chan_sampling_def
                 port_insert_message_def channel_insert_message_def channel_set_messages_def                
        apply clarify
        apply (case_tac "data (the (chans (communication_' s)
                                         (port_channel conf (pt (locals_' s ! i)))))")
        by auto
     ultimately show ?thesis using a1 unfolding state_conf_def by auto
   qed
   moreover  have "(s, t) \<in> Guarantee_Send_Receive' B i"
   proof -
     have "ports (communication_' s) = ports (communication_' t) \<and>
          {ch. chans (communication_' s) ch = None} = 
            {ch. chans (communication_' t) ch = None}  \<and>
          {ch. \<exists>ch1. chans (communication_' s) ch = Some ch1} = 
             {ch. \<exists>ch1. chans (communication_' t) ch = Some ch1}"
     using a0 a1 unfolding 
        Invariant_def state_conf_def port_insert_message_def  
        Let_def ch_id_queuing_def p_queuing_def by auto
     thus ?thesis       
       using a0 a1 unfolding  Guarantee_Send_Receive'_def  
            port_get_mutex_def channel_get_mutex_def chan_queuing_def
            ch_id_queuing_def Let_def p_queuing_def chan_sampling_def
           port_insert_message_def channel_insert_message_def channel_set_messages_def              
        apply clarify
        apply (case_tac "data (the (chans (communication_' s)
             (port_channel conf (pt (locals_' s ! i)))))")     
        by auto
   qed             
   ultimately show ?thesis unfolding Guarantee_Send_Receive_def by auto
qed 
  
lemma modify_mutex_ch_spec: 
   "i < procs conf \<Longrightarrow>
   s \<in> Invariant B \<Longrightarrow> 
   p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
   comm_ex_port_id (communication_' s) (pt (locals_' s!i)) \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = 0 \<Longrightarrow>   
   ch_spec B (port_channel conf (pt (locals_' s ! i))) (s\<lparr>communication_' := 
          port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>)
   "
proof-
  assume a0:"i < procs conf" and
         a1:"s \<in> Invariant B" and
         a2:"p_queuing conf (pt (locals_' s ! i))" and
         a3:"comm_ex_port_id (communication_' s) (pt (locals_' s!i))" and
         a4:"port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = 0"
  let ?s' = "s\<lparr>communication_' := 
          port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>"
  let ?ch = "(port_channel conf (pt (locals_' s ! i)))"  
  have "mut (the (chans (communication_' s) ?ch ))= 0" 
     using a2 a4 unfolding port_get_mutex_def channel_get_mutex_def
   by auto  
  then have "ch_spec B ?ch s" 
    using a1 a2 a4  unfolding Invariant_def channel_spec_def ch_spec_def
    unfolding Let_def  ch_id_queuing_def p_queuing_def port_get_mutex_def state_conf_def   
    by fastforce          
  moreover have "port_in_channel conf (pt (locals_' s ! i)) ?ch"
    using a1 a2 a3 port_unique_channel
    unfolding comm_ex_port_id_def Invariant_def 
    by fastforce
  ultimately show ?thesis using procs_len_locals[OF a0 a1] modify_mut_ch a1 a2 
    unfolding Invariant_def  
    by blast    
qed

lemma send_correct:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
      (Send_Message_Q,i) sat [ab1 B  \<inter>
                          \<lbrace>evnt (\<acute>locals ! i) =
                         Send_Message_Q\<rbrace>, Rely B
          i, Guarantee  B i, Post_Arinc B,UNIV]"
apply (simp add:Guarantee_Send_Receive_eq_Guarantee )
apply (rule Call,(auto simp add: Norm_def  
                                 body_send                                                                     
                                  send_q_message_i_def reflexive_Guarantee_Send 
                                  Int_assoc
                                 ))    
 apply  solve_sta_rec_send                
apply (rule If,(auto simp add: reflexive_Guarantee_Send))
  apply solve_sta_rec_send
 apply (rule Basic)
    apply (auto simp add: modify_ret_n_guarantee                             
                           Post_Arinc_def modify_ret_inv )
  apply solve_sta_rec_send+                  
apply (rule Seq[where q="Invariant B \<inter>
                                    (\<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace>) \<inter>
                                    - \<lbrace>p_source conf (pt (\<acute>locals ! i)) \<longrightarrow>
                                       p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow>
                                       comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                       \<not> port_in_part conf (schedule (\<acute>locals ! i))
                                           (pt (\<acute>locals !
                                                i))\<rbrace>  \<inter> 
                                      \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = (Suc i)\<rbrace> \<inter>
                                      {x.  ch_spec B (port_channel conf (pt ((locals_' x) ! i))) x}"], 
            (auto simp add: reflexive_Guarantee_Send))
   apply solve_sta_rec_send+
 apply (rule Await)           
    apply solve_sta_rec_send+
 apply vcg                        
 apply (auto simp add: comm_ex_port_id_def current_def modify_mutex_send_guarantee 
                        modify_mut_inv modify_mutex_ch_spec port_get_set_mutex, 
            auto simp add: Let_def port_set_mutex_def )[1]         
apply (rule If, auto simp add: reflexive_Guarantee_Send) 
  apply solve_sta_rec_send 
 apply (rule Seq [where q="(ab1 B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
      {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x})"], (auto simp add: reflexive_Guarantee_Send))
      apply solve_sta_rec_send+
            apply (rule Basic)
             apply solve_sta_rec_send+                        
             apply (auto simp add: modify_ret_n_guarantee )[1]               
               using modify_ret_inv_ch_spec apply auto[1]
    apply (rule Basic, auto simp add: modify_mut_zero_inv modify_mutex_zero_send_guarantee)             
  apply  solve_sta_rec_send+    
apply (rule Seq[where q = "Invariant B"], (auto simp add: reflexive_Guarantee_Send))         
   apply  solve_sta_rec_send+   
 prefer 2   
 apply (rule Basic,(auto simp add:
                        modify_ret_n_guarantee                         
                        Post_Arinc_def modify_ret_inv  ))  
  apply  solve_sta_rec_send+            
apply (rule Seq[where q="Invariant B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>
                                \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) =
                                 Suc i\<rbrace> \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
                                {x. ch_spec B (port_channel conf (pt (locals_' x ! i)))
                                     x}"], 
           (auto simp add: reflexive_Guarantee_Send))         
   apply  solve_sta_rec_send+           
 prefer 2    
 apply (rule Basic, auto simp add: modify_mut_zero_inv modify_mutex_zero_send_guarantee)        
  apply  solve_sta_rec_send+
apply (rule Seq[where q="Invariant B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace>  \<inter>
               \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
               \<lbrace>channel_get_messages (the (chans \<acute>communication  (port_channel conf (pt (\<acute>locals ! i))))) =
          B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
           channel_received_messages (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals  +
            {#msg (\<acute>locals ! i)#} \<and>
           channel_received_messages (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (channel_get_messages ((the (chans \<acute>communication  (port_channel conf (pt (\<acute>locals ! i)))))))
          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"], 
             (auto simp add: reflexive_Guarantee_Send))           
   apply  solve_sta_rec_send+     
 apply (rule Basic)
    apply  solve_sta_rec_send+
  apply (auto simp add: modify_que_send_guarantee)[1]      
 using modify_que_post apply auto[1]      
apply (rule Basic) 
   apply  solve_sta_rec_send+
   apply(auto simp add: modify_a_aux_msg_guarantee )[1]       
by (blast dest: modify_aux_msg_send_post)



lemma execute:
   "i < procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [ab1 B, 
                                       Rely B i, 
                                       Guarantee B i, Post_Arinc B,UNIV]"   
unfolding execute_service_def  
apply (rule If, auto simp add: Sta_intro reflexive_Guarantee_Send')  
  apply solve_sta_rec_send  
  apply (simp add: send_correct)     
 by (rule Conseq, clarify,
           metis Post_Arinc_def lrghoare.Skip 
                 order_refl reflexive_Guarantee_Send' 
                 sta_invariant_rely_send)           
 
(*
lemma Send_Receive_Correct:
 "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
    (COBEGIN SCHEME [0 \<le> i < procs conf]
      (execute_service i, pre_i B i,
      Rely B i, Guarantee B i,
      Post_Arinc B, \<lbrace> True \<rbrace>)
     COEND)
  SAT [Pre_Arinc B, Id,
   {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, Post_Arinc B, \<lbrace> True \<rbrace>]"
apply (subgoal_tac "procs conf>0")
 apply (rule Parallel)              
      apply (auto simp add:  LocalRG_HoareDef.Pre_def LocalRG_HoareDef.Rely_def Com_def Guar_def  Post_def Abr_def,
            (auto simp add: Rely_System_def Rely_def Rely_Send_Receive_def state_conf_def)[1])
       apply (auto simp add: Guar_in_Rely_i Pre_Arinc_def pre_i_def execute)     
by (auto simp add:  n_n Guarantee_def) *)
    
end
  