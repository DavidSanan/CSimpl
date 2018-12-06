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
theory ArincMultiCoreServices_await_no_axiom

imports "../EmbSimpl/HeapList" "../ConCSimpl/XVcgCon" "../EmbSimpl/VcgSeq" Show_prop
        "~~/src/HOL/Library/Multiset"
begin 
section {* Definitions *}

subsection {* Data type, basic components *}

type_synonym  partition_id =  nat
type_synonym channel_id = nat
type_synonym port_id = nat
type_synonym port_name = "string"
type_synonym max_buffer_size = nat
type_synonym buffer_size = nat
datatype port_direction = SOURCE | DESTINATION
typedecl Message

subsection {* System State *}

subsubsection {* Partition Definition *}

record partition = 
   p_ports :: "port_name set"
   part_id :: partition_id

subsubsection {* Communication Definition *}

text {* Port record: *}

datatype port = Sampling_P port_id port_name  port_direction 
                |Queuing_P port_id port_name  port_direction 

text {* Mutex to control access to queue *}

text {* Channel record: *}

datatype channel =
  Sampling_C channel_id port_id "port_id set" "Message option"
 |Queuing_C channel_id port_id port_id max_buffer_size "Message multiset" 
                   

text {* Communication record: structure *}

record communication = 
  ports :: "port_id \<rightharpoonup> port"
  channels :: "channel_id \<rightharpoonup> channel"    
 
subsubsection {* Scheduler Definition *}

text {* very abstract specification of the scheduler *}
type_synonym scheduler = partition_id

subsubsection {* Global state *}
(* record globals_d =   
  partitions_' :: "partition_id \<rightharpoonup> partition"
  communication_' :: "communication"
  scheduler_' :: scheduler *)

subsubsection {* Events *}
datatype Evnt = Send_Message_Q | Receive_Message_Q

subsubsection {* local state *}
record locals = 
  evnt::Evnt 
  pt::port_id
  msg::Message
  ret_n::nat
  ret_msg::"Message option"
  aux_msg:: "Message option"
  current :: "partition_id"

subsubsection {* state *}

record vars = 
  partitions_' :: "partition_id \<rightharpoonup> partition"
  communication_' :: "communication"
  scheduler_' :: "scheduler list"
  locals_' ::"locals list"

locale RelyGuarantee =
fixes n::"nat"
assumes n_n:"n>0"

(* record vars = "globals_d state" + 
  locals_' ::"locals list"*)

datatype Faults = No_F

section {* Utility Functions used for Event Specification *}

subsection {* Partition Functions *}

definition part_id_in_parts::"(partition_id \<rightharpoonup> partition) \<Rightarrow> partition_id  \<Rightarrow> bool"
where
"part_id_in_parts f p_id \<equiv> \<exists>x. f p_id = Some x
"


subsection {* Port  Functions *}
primrec port_get_id :: "port \<Rightarrow> port_id"
where
"port_get_id (Sampling_P p _ _) = p"
|"port_get_id (Queuing_P p _ _) = p"

primrec port_name' :: "port \<Rightarrow> string"
where
"port_name' (Sampling_P _ name _) = name"
|"port_name' (Queuing_P _ name _) = name"


definition port_name :: "port  \<Rightarrow> string option"
where
"port_name p \<equiv>
     Some (port_name' p)   
"

definition port_queuing :: "port  \<Rightarrow> bool"
where
"port_queuing p  \<equiv>     
 (case p of 
       (Queuing_P _ _ _ ) \<Rightarrow> True 
       | _ \<Rightarrow> False) 
"

definition port_sampling :: "port \<Rightarrow> bool"
where
"port_sampling p \<equiv> 
 (case p of 
    (Sampling_P _ _ _ ) \<Rightarrow> True 
    | _ \<Rightarrow> False) 
"

lemma no_p_sampling_queuing:"port_sampling p \<and> port_queuing p \<Longrightarrow> False" 
unfolding port_sampling_def port_queuing_def
apply (cases p)
by auto

definition port_dest :: "port  \<Rightarrow> bool"
where
"port_dest p \<equiv> 
  case p of 
     (Sampling_P _ _ DESTINATION ) \<Rightarrow> True 
    |(Queuing_P _ _  DESTINATION ) \<Rightarrow> True
    | _ \<Rightarrow> False
"

definition port_sour :: "port  \<Rightarrow> bool"
where
"port_sour p \<equiv> 
  case p of 
     (Sampling_P _ _ SOURCE ) \<Rightarrow> True 
    |(Queuing_P _ _ SOURCE ) \<Rightarrow> True
    | _ \<Rightarrow> False
"

definition port_in_part::"(partition_id \<rightharpoonup> partition) \<Rightarrow> partition_id \<Rightarrow> port \<Rightarrow> bool"
where
"port_in_part parts pa_id po \<equiv> 
  let pa = (the (parts pa_id)) in
    part_id_in_parts parts pa_id \<and>    
    (case (port_name po) of
       Some n \<Rightarrow> (n \<in> (p_ports pa) )
      | _ \<Rightarrow> False)
"

subsection {* Channel  Functions *}

definition channel_get_source :: "channel \<Rightarrow> port_id"
where
"channel_get_source c \<equiv>
(case c of 
       (Queuing_C _ s _ _ _) \<Rightarrow> s 
       |(Sampling_C _ s _ _) \<Rightarrow> s) 
"

definition channel_get_dest :: "channel \<Rightarrow> port_id set"
where
"channel_get_dest c \<equiv>
(case c of 
       (Queuing_C _ _ d _ _) \<Rightarrow> {d} 
       |(Sampling_C _ _ d _) \<Rightarrow> d) 
"

definition channel_queuing :: "channel  \<Rightarrow> bool"
where
"channel_queuing c  \<equiv>     
 (case c of 
       (Queuing_C _ _ _ _ _) \<Rightarrow> True 
       | _ \<Rightarrow> False) 
"

definition channel_sampling :: "channel \<Rightarrow> bool"
where
"channel_sampling c \<equiv> 
 (case c of 
    (Sampling_C _ _ _ _) \<Rightarrow> True 
    | _ \<Rightarrow> False) 
"

lemma no_c_sampling_queuing:"channel_sampling c \<and> channel_queuing c \<Longrightarrow> False" 
unfolding channel_sampling_def channel_queuing_def
apply (cases c)
by auto

primrec channel_get_c_id :: "channel \<Rightarrow> channel_id"
where
"channel_get_c_id (Sampling_C c_id _ _ _) = c_id"
|"channel_get_c_id (Queuing_C c_id _ _ _ _) = c_id"


primrec channel_get_messages ::"channel \<Rightarrow> Message multiset"
where
"channel_get_messages (Sampling_C _ _ _ s) = 
   (case s of 
     (Some y) \<Rightarrow> {#y#}
    | _ \<Rightarrow> {#})"
|"channel_get_messages (Queuing_C _ _ _ _ s) = s"

definition channel_get_message ::"channel \<Rightarrow> Message option"
where
"channel_get_message c \<equiv> 
  let m = SOME x. x \<in># channel_get_messages c in
    Some m  
"

primrec channel_remove_message :: "channel \<Rightarrow> Message \<Rightarrow> channel"
where
"channel_remove_message (Sampling_C a1 a2 a3 s) m =  (Sampling_C a1 a2 a3 None)"
|"channel_remove_message (Queuing_C a1 a2 a3 a4 s) m = (Queuing_C a1 a2 a3 a4 (s - {#m#}))"


primrec channel_insert_messages ::"channel \<Rightarrow> Message \<Rightarrow> channel"
where
"channel_insert_messages (Sampling_C a1 a2 a3 s) m =  (Sampling_C a1 a2 a3 (Some m))"
|"channel_insert_messages (Queuing_C a1 a2 a3 a4 s) m = (Queuing_C a1 a2 a3 a4 (s + {#m#}))"

primrec channel_get_current_bufsize :: "channel \<Rightarrow> buffer_size"
where   
  "channel_get_current_bufsize (Sampling_C _ _ _ m) = (if m = None then 0 else 1)"
  |"channel_get_current_bufsize (Queuing_C _ _ _ _ ms) = size ms"

primrec channel_valid_ports :: "channel \<Rightarrow> bool"
where
"channel_valid_ports (Sampling_C _ ps pds  _)  = (ps \<notin> pds)"
|"channel_valid_ports (Queuing_C _ ps pd _ _)  = (ps\<noteq>pd)"

primrec channel_ports :: "channel \<Rightarrow> port_id set"
where 
"channel_ports (Sampling_C _ ps pds  _)  = {ps} \<union> pds"
|"channel_ports (Queuing_C _ ps pd _ _)  = {ps,pd}"

primrec channel_get_max_bufsize :: "channel \<Rightarrow> max_buffer_size"
where 
 "channel_get_max_bufsize (Sampling_C  _ _ _ _) = 1"|
 "channel_get_max_bufsize (Queuing_C _ _ _ n _ ) = n" 
       
definition channel_full :: "channel  \<Rightarrow> bool"
where
"channel_full c \<equiv>   
   channel_get_max_bufsize c = 
   channel_get_current_bufsize c
"

definition channel_empty :: "channel \<Rightarrow> bool"
where
"channel_empty p \<equiv>   
   channel_get_current_bufsize p = 0  
"
subsection {* Communication Functions *}

definition comm_ex_port_id::"communication \<Rightarrow> port_id \<Rightarrow> bool"
where
"comm_ex_port_id c p_id \<equiv> \<exists>x. (ports c) p_id = Some x
"

definition port_id_channel :: "communication \<Rightarrow> port_id \<Rightarrow> channel_id"
where
"port_id_channel com p_id \<equiv> 
   THE ch_id. \<exists>c. (channels com) ch_id = Some c \<and> (p_id \<in>  (channel_ports c))                                   
"


definition port_insert_messages :: "port_id \<Rightarrow> Message \<Rightarrow>communication \<Rightarrow>  communication"
where
"port_insert_messages p_id m com \<equiv> 
   let ch_id = port_id_channel com p_id;
       ch = the ((channels com) ch_id) in
        com\<lparr>channels:= (channels com)(ch_id := Some (channel_insert_messages ch m))\<rparr>
"

definition port_get_message :: "port_id \<Rightarrow> communication \<Rightarrow> Message option"
where
"port_get_message p_id com \<equiv> 
   let ch_id = port_id_channel com p_id;
       ch = the ((channels com) ch_id) in
    channel_get_message ch    
"

definition port_get_buffer :: "port_id \<Rightarrow> communication \<Rightarrow> Message multiset"
where
"port_get_buffer p_id com \<equiv>
  let ch_id = port_id_channel com p_id;
       ch = the ((channels com) ch_id) in
   channel_get_messages ch 
"

definition port_remove_message :: "port_id \<Rightarrow> Message \<Rightarrow> communication \<Rightarrow> communication"
where
"port_remove_message p_id m com \<equiv> 
   let ch_id = port_id_channel com p_id;
       ch = the ((channels com) ch_id) in
      com\<lparr>channels:= (channels com)(ch_id := Some (channel_remove_message ch m))\<rparr>
"

definition port_full :: "port_id \<Rightarrow> communication \<Rightarrow> bool"
where
"port_full p_id com \<equiv>
    let ch_id = port_id_channel com p_id;
       ch = the ((channels com) ch_id) in 
       channel_full ch
"

definition port_empty :: "port_id \<Rightarrow> communication \<Rightarrow> bool"
where
"port_empty p_id com \<equiv>
    let ch_id = port_id_channel com p_id;
       ch = the ((channels com) ch_id) in 
       channel_empty ch
"
subsection {* Lemmas about removing messages *}

lemma queuing_remove:
      "channel_queuing c \<Longrightarrow>
       channel_get_messages (channel_remove_message c mess) = 
                 (channel_get_messages c) - {# mess #}"
proof (cases c)
  case (Queuing_C a1 a2 a3 a4 a5)
  thus ?thesis by auto
next
  assume a0:"channel_queuing c"
  case (Sampling_C a1 a2 a3 a4)
  thus ?thesis using a0 unfolding channel_queuing_def by auto
qed

lemma not_port_empty_buffer_not_empty:
"\<not> port_empty p_id com \<Longrightarrow> 
   port_id_channel com p_id = ch_id \<Longrightarrow>
   channels com ch_id = Some c \<Longrightarrow> 
     size (channel_get_messages c) > 0
"
proof -
  assume a0: "\<not> port_empty p_id com" and
         a1: "port_id_channel com p_id = ch_id" and
         a2: "channels com ch_id = Some c" 
  thus ?thesis
  proof(cases c)
    case (Sampling_C _ _ _ m)    
    thus ?thesis using a0 a1 a2
      unfolding port_empty_def channel_empty_def
      using  gr0I option.sel
      by (cases m, auto)
  next
    case (Queuing_C _ _ _ _ _)
    thus ?thesis using a0 a1 a2
      unfolding port_empty_def channel_empty_def
      using  gr0I option.sel by auto     
  qed
qed

lemma not_port_empty_buffer_elem:
"\<not> port_empty p_id com \<Longrightarrow> 
   port_id_channel com p_id = ch_id \<Longrightarrow>
   channels com ch_id = Some c \<Longrightarrow> 
    \<exists>x. x \<in># channel_get_messages c
"
proof -
  assume a0: "\<not> port_empty p_id com" and
         a1: "port_id_channel com p_id = ch_id" and
         a2: "channels com ch_id = Some c" 
  thus ?thesis
  proof(cases c)
    case (Sampling_C _ _ _ m)    
    thus ?thesis using a0 a1 a2
      unfolding port_empty_def channel_empty_def
      using  gr0I option.sel
      by (cases m, auto)
  next
    case (Queuing_C _ _ _ _ m)
    thus ?thesis using  not_port_empty_buffer_not_empty[OF a0 a1 a2]
      using  gr0I using not0_implies_Suc size_eq_Suc_imp_elem by blast 
  qed
qed

lemma not_port_empty_get_some_message:
"\<not> port_empty p_id com \<Longrightarrow> 
  \<exists>m.  port_get_message p_id com = Some m
"
by (simp add: channel_get_message_def port_get_message_def)


subsection {* definition of communication w.r.t. locals *}                               
              
definition channel_message :: "channel_id \<Rightarrow> communication \<Rightarrow> locals \<Rightarrow> 
                                     (locals \<Rightarrow>  Message option ) \<Rightarrow> Message option"
where                                  
"channel_message ch_id c l f \<equiv> 
  if port_id_channel c (pt l) =  ch_id then f l
  else None                             
"

definition pred_ind :: "channel_id \<Rightarrow> communication \<Rightarrow> locals list \<Rightarrow> 
                        Evnt \<Rightarrow> nat set \<Rightarrow> bool"
where
"pred_ind ch_id c ls ev s \<equiv>
  \<forall>i\<in>s. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
         port_id_channel c (pt (ls!i)) =  ch_id \<and> 
         pt (ls!i) \<in> channel_ports (the ((channels c) ch_id)) \<and>
         (\<exists>m. (aux_msg (ls!i)) = Some m)
"
definition set_messages 
where
"set_messages ch_id c ls ev \<equiv> 
   {i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
        port_id_channel c (pt (ls!i)) =  ch_id \<and> 
        pt (ls!i) \<in> channel_ports (the ((channels c) ch_id)) \<and>
       (\<exists>m. (aux_msg (ls!i)) = Some m)}
"


lemma finite_set_msg: 
  "finite {i. i < length ls \<and>
             evnt (ls ! i) = ev \<and> 
             port_id_channel c (pt (ls ! i)) = ch_id \<and> 
            pt (ls!i) \<in> channel_ports (the ((channels c) ch_id)) \<and>
            (\<exists>m. aux_msg (ls ! i) = Some m)}" 
  by auto

lemma set_messages_cond: 
  "pred_ind ch_id c ls ev (set_messages ch_id c ls ev)"
 unfolding set_messages_def pred_ind_def 
 by fastforce


definition channel_messages :: "channel_id \<Rightarrow> communication \<Rightarrow> locals list \<Rightarrow> 
                                     Evnt \<Rightarrow> Message multiset"
where
"channel_messages ch_id c ls ev \<equiv>     
  let set_m = set_messages ch_id c ls ev in
      Finite_Set.fold (\<lambda>i ms. ms + {# the (aux_msg (ls!i)) #}) {#} set_m
"

(* interpretation com1: 
  comp_fun_commute "(\<lambda>i ms. ms + {# the (aux_msg (ls!i)) #})" 
proof (unfold_locales)
  {fix x y
  
  have "(\<lambda>m. m + {#the (aux_msg (ls ! x))#} + {#the (aux_msg (ls ! y))#}) = 
             (\<lambda>m. m + {#the (aux_msg (ls ! y))#} + {#the (aux_msg (ls ! x))#})"
   using union_assoc union_commute by metis
  then show "(\<lambda>ms. ms + {#the (aux_msg (ls ! y))#}) \<circ> (\<lambda>ms. ms + {#the (aux_msg (ls ! x))#}) = 
             (\<lambda>ms. ms + {#the (aux_msg (ls ! x))#}) \<circ> (\<lambda>ms. ms + {#the (aux_msg (ls ! y))#})"
  unfolding comp_def 
    by auto        
  } 
qed *)
 
interpretation com: 
  comp_fun_commute "(\<lambda>i ms. ms + {# P i #})" 
proof (unfold_locales)
  {fix x y
  
  have "(\<lambda>m. m + {# P x #} + {# P y #}) = 
             (\<lambda>m. m + {#P y #} + {# P x #})"
   using union_assoc union_commute by metis
  then show "(\<lambda>ms. ms + {# P y #}) \<circ> (\<lambda>ms. ms + {# P x #}) = 
             (\<lambda>ms. ms + {# P x #}) \<circ> (\<lambda>ms. ms + {#P y #})"
  unfolding comp_def 
    by auto        
  } 
qed

lemma eq_set_message:"(\<forall>i<length ls. (evnt (ls'!i))= (evnt (ls!i)) \<and> 
            ((aux_msg (ls'!i))= (aux_msg (ls!i))) \<and> 
            ((pt (ls'!i))= (pt (ls!i)))) \<and>
            length ls = length ls' \<Longrightarrow>
       set_messages ch_id c ls ev = set_messages ch_id c ls' ev" 
unfolding set_messages_def
by auto

lemma set_messages_i:"i\<in>set_messages ch_id c ls ev \<Longrightarrow> i<length ls"
unfolding set_messages_def
by auto


lemma same_channel_messages:
  "(\<forall>i<length ls. (evnt (ls'!i))= (evnt (ls!i)) \<and> 
   ((aux_msg (ls'!i))= (aux_msg (ls!i))) \<and>
   ((pt (ls'!i))= (pt (ls!i)))) \<and>
   length ls = length ls' \<Longrightarrow> 
 (channel_messages ch_id c ls ev) = (channel_messages ch_id c ls' ev)" 
proof -
 assume a0: "(\<forall>i<length ls. (evnt (ls'!i))= (evnt (ls!i)) \<and> 
            ((aux_msg (ls'!i))= (aux_msg (ls!i))) \<and>
            ((pt (ls'!i))= (pt (ls!i)))) \<and>
             length ls = length ls'"  
 have "Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} (set_messages ch_id c ls' ev) =
    Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls' ! i))#}) {#} (set_messages ch_id c ls' ev)" 
  using finite_set_msg set_messages_cond[of ch_id c ls' ev] unfolding channel_messages_def
  unfolding set_messages_def
 proof (induct rule: finite_induct)
   case empty thus ?case by auto
 next
   case (insert a as)    
   from insert(4) have "pred_ind ch_id c ls' ev as" 
        unfolding pred_ind_def by fastforce   
   then have "Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} as =
              Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls' ! i))#}) {#} as"
     using insert by auto 
   moreover have "\<forall>i\<in>insert a as. i < length ls'" 
     using insert(4) unfolding pred_ind_def by auto
   moreover have "(\<forall>i<length ls. the( aux_msg (ls' ! i)) = the (aux_msg (ls ! i))) \<and>
                     length ls = length ls'" using a0 by auto
   ultimately show ?case using insert(1,2) sorry  
  qed
  also have "(set_messages ch_id c ls ev) = (set_messages ch_id c ls' ev)"
    using eq_set_message a0 by blast 
  ultimately show ?thesis unfolding channel_messages_def by auto
qed

lemma card_set_less_ls:
   "card (set_messages ch_id c ls ev) \<le> length ls"
proof -  
  have "(set_messages ch_id c ls ev) \<subseteq> 
        {i. i<length ls}"
  unfolding set_messages_def
  by auto
  moreover have "finite {i. i< length ls}" by auto
  ultimately have "card (set_messages ch_id c ls ev) \<le> card {i. i<length ls}"  
  using card_mono unfolding set_messages_def by blast
  then show ?thesis unfolding set_messages_def by auto
qed 

lemma size_fold_f_card:
  "finite s \<Longrightarrow> 
    size (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} s) = 
    card s"
proof (induct rule:finite_induct) 
  case empty thus ?case by auto
next
  case (insert a as)  
  then have "Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} (insert a as) = 
             (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) a  (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} as)"
  using com.fold_insert by auto
  moreover have "card (insert a as) = 1 + card as" using insert by auto
  ultimately show ?case using insert by auto
qed 

 
lemma "size (channel_messages ch_id c ls ev) \<le> (length ls)"
unfolding channel_messages_def sorry (*
proof(simp)  
  note x = size_fold_f_card[OF finite_set_msg]  
  then show "size (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#}
            (set_messages ch_id c ls ev)) \<le> length ls"
 using  card_set_less_ls[of ch_id c ls ev] unfolding set_messages_def
 by metis
qed               *)

lemma in_channel_local: 
  "pred_ind ch_id c ls ev (set_messages ch_id c ls ev ) \<Longrightarrow>
   x \<in># channel_messages ch_id c ls ev \<Longrightarrow>    
   \<exists>i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
        port_id_channel c (pt (ls!i)) =  ch_id \<and> 
       pt (ls!i) \<in> channel_ports (the ((channels c) ch_id)) \<and>
       (aux_msg (ls!i)) = Some x"
unfolding channel_messages_def set_messages_def sorry (*
proof (simp)  
  assume a0:"x\<in>#Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#}
             {i. i < length ls \<and>
                evnt (ls ! i) = ev \<and> 
                port_id_channel c (pt (ls ! i)) = ch_id \<and> 
               pt (ls!i) \<in> channel_ports (the ((channels c) ch_id)) \<and>
               (\<exists>m. aux_msg (ls ! i) = Some m)}"
  assume a1: "pred_ind ch_id c ls ev {i. i < length ls \<and>
                evnt (ls ! i) = ev \<and> 
                port_id_channel c (pt (ls ! i)) = ch_id \<and> 
               pt (ls!i) \<in> channel_ports (the ((channels c) ch_id)) \<and>
               (\<exists>m. aux_msg (ls ! i) = Some m)}"       
  {    
   have "\<exists>i. i<length ls \<and> 
         evnt (ls ! i) = ev \<and> 
         port_id_channel c (pt (ls ! i)) = ch_id \<and> 
         pt (ls!i) \<in> channel_ports (the ((channels c) ch_id)) \<and>
         aux_msg (ls ! i) = Some x" 
  using finite_set_msg a1 a0
  proof (induct rule:finite_induct)
    case empty thus ?case by auto
  next
    case (insert a as) 
    then have "Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} (insert a as) = 
               (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) a  
               (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} as)"
    using com.fold_insert by auto
    then have "x \<in># {#the (aux_msg (ls ! a))#} \<or> 
              x\<in># Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} as"
      using insert by auto
    thus ?thesis
    proof
       assume a0: "x \<in># {#the (aux_msg (ls ! a))#}"
       then have a0:"x = the (aux_msg (ls ! a))"
         using less_not_refl2 by fastforce 
       obtain m where cond:"(a<length ls) \<and> evnt (ls!a) = ev \<and> 
               port_id_channel c (pt (ls!a)) =  ch_id \<and> 
               pt (ls!a) \<in> channel_ports (the ((channels c) ch_id)) \<and>
               (aux_msg (ls!a)) = Some m" 
      using insert(4)
      unfolding pred_ind_def by auto    
      thus ?thesis using a0 by fastforce
    next
      assume a0:"x \<in># Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} as"
      from insert(4) have "pred_ind ch_id c ls ev as" 
        unfolding pred_ind_def by fastforce  
      thus ?thesis using a0 insert(3) by fastforce
    qed     
  qed
  }
  then show ?thesis by auto
qed*)

lemma in_set_messages_in_channel: 
  "pred_ind ch_id c ls ev (set_messages ch_id c ls ev ) \<Longrightarrow>
   i \<in> (set_messages ch_id c ls ev ) \<Longrightarrow>
   the (aux_msg (ls!i)) \<in># channel_messages ch_id c ls ev"
proof -
  assume a0:"pred_ind ch_id c ls ev (set_messages ch_id c ls ev )" and
         a1: "i \<in> (set_messages ch_id c ls ev)"
  show ?thesis
  using finite_set_msg a1 a0 unfolding set_messages_def channel_messages_def
    proof (induct rule:finite_induct)
      case empty thus ?case by auto
    next
      case (insert a as)        
      show ?case
      proof (cases "i=a")
        case True           
        thus ?thesis
        proof -
          have "\<And>m ma. (m::Message) \<in># add_mset m ma"
            by auto
          then have "\<And>f n m N. (f (n::nat)::Message) \<in># Finite_Set.fold (\<lambda>n m. m + {#f n#}) m (insert n N) \<or> n \<in> N \<or> infinite N"
            by (metis (no_types) add_mset_add_single com.fold_insert)
          then show ?thesis
            using True insert.hyps(1) insert.hyps(2) by force
        qed         
      next 
        case False
        then have "i\<in>as" using insert by fastforce
        also have "pred_ind ch_id c ls ev as" 
          using insert unfolding pred_ind_def by blast
        ultimately show ?thesis using insert by (metis com.fold_insert union_iff)
      qed
    qed
qed



definition channel_sent_messages :: "channel_id \<Rightarrow> communication \<Rightarrow> locals list \<Rightarrow> Message multiset"
where                                      
"channel_sent_messages ch_id c ls \<equiv> channel_messages ch_id c ls Send_Message_Q"

definition channel_received_messages :: "channel_id \<Rightarrow> communication \<Rightarrow> locals list \<Rightarrow> Message multiset"
where
"channel_received_messages ch_id c ls \<equiv> channel_messages ch_id c ls Receive_Message_Q"


section {* Event Specification *}

subsection {* send queuing message param *}

definition send_q_message_i::"nat \<Rightarrow> (vars,string,Faults) com"
where
"send_q_message_i i \<equiv>
   (IF (\<not> (comm_ex_port_id \<acute>communication ((pt ((\<acute>locals)!i))))) \<or>
       (\<not> (port_queuing 
             (the ((ports \<acute>communication) (pt (\<acute>locals!i)))))) \<or>  
       (\<not> (port_sour 
             (the ((ports \<acute>communication) (pt (\<acute>locals!i)))))) \<or>
       (\<not> port_in_part \<acute>partitions  
            ((\<acute>scheduler)!i) 
             (the ((ports \<acute>communication) (pt (\<acute>locals!i))))) 
    THEN
        \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 0\<rparr>)]
   ELSE       
     AWAIT True         
       IF\<^sub>s port_full (pt ((\<acute>locals)!i)) \<acute>communication THEN          
         \<acute>locals :==\<^sub>s \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 1\<rparr>)]
       ELSE
         \<acute>communication :==\<^sub>s 
            port_insert_messages 
              (pt (\<acute>locals!i)) (msg (\<acute>locals!i)) \<acute>communication ;;\<^sub>s
         \<acute>locals :==\<^sub>s 
            \<acute>locals[i:=((\<acute>locals!i)
                         \<lparr>aux_msg := Some (msg (\<acute>locals!i))  \<rparr>)] ;;\<^sub>s                  
         \<acute>locals :==\<^sub>s \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 1\<rparr>)]
       FI
   FI)                   
"

subsection {* receive queuing message param *}

definition receive_q_message_i::"nat \<Rightarrow> (vars,string,Faults) com"
where
"receive_q_message_i i \<equiv>
   (IF (\<not> (comm_ex_port_id \<acute>communication ((pt ((\<acute>locals)!i))))) \<or>
       (\<not> (port_queuing (the ((ports \<acute>communication) (pt (\<acute>locals!i)))))) \<or>  
       (\<not> (port_dest (the ((ports \<acute>communication) (pt (\<acute>locals!i)))))) \<or>
       (\<not> port_in_part  \<acute>partitions ((\<acute>scheduler)!i) (the ((ports \<acute>communication) (pt (\<acute>locals!i))))) THEN
        \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_msg := None\<rparr>)]
   ELSE       
     AWAIT True            
        IF\<^sub>s port_empty (pt ((\<acute>locals)!i)) \<acute>communication  THEN            
         \<acute>locals :==\<^sub>s \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_msg := None\<rparr>)]
        ELSE 
          \<acute>locals :==\<^sub>s 
            \<acute>locals[i:=((\<acute>locals!i)
                         \<lparr>ret_msg := port_get_message (pt (\<acute>locals!i)) \<acute>communication \<rparr>)] ;;\<^sub>s          
          \<acute>communication :==\<^sub>s 
              port_remove_message  (pt (\<acute>locals!i))  (the (ret_msg (\<acute>locals!i))) \<acute>communication ;;\<^sub>s
           \<acute>locals :==\<^sub>s 
              \<acute>locals[i:=((\<acute>locals!i)
                         \<lparr>aux_msg := (ret_msg (\<acute>locals!i))  \<rparr>)]        
       FI
   FI)                   
"

subsection {* mapping from parameterized event to list *}

definition parameterized_event_body::"(nat \<Rightarrow> ((vars,string,Faults) com)) \<Rightarrow> nat \<Rightarrow> ((vars,string,Faults) com) list"
where
"parameterized_event_body f i \<equiv> map (\<lambda>i. f i) [0..<i]
"

definition parameterized_event_names::"string \<Rightarrow> nat \<Rightarrow> string list"
where
"parameterized_event_names str i \<equiv> map (\<lambda>i. str @ (show i )) [0..<i]
"

definition send_q_message_body :: "nat \<Rightarrow> ((vars,string,Faults) com) list"
where
"
send_q_message_body n \<equiv> parameterized_event_body send_q_message_i n
"

definition receive_q_message_body :: "nat \<Rightarrow> ((vars,string,Faults) com) list"
where
"
receive_q_message_body n \<equiv> parameterized_event_body receive_q_message_i n
"

definition send_q_message_names :: "nat \<Rightarrow> string list"
where
"send_q_message_names n \<equiv> parameterized_event_names  ''send_q_message_'' n
"

definition receive_q_message_names :: "nat \<Rightarrow> string list"
where
"receive_q_message_names n \<equiv> parameterized_event_names  ''receive_q_message_'' n
"
 



context RelyGuarantee 
begin

definition receive_body::"((vars,string,Faults) com) list"
where "receive_body \<equiv> receive_q_message_body n"

definition send_body::"((vars,string,Faults) com) list"
where "send_body \<equiv> send_q_message_body n"

definition send_names::"string list"
where "send_names \<equiv> send_q_message_names n"

definition receive_names::"string list"
where "receive_names \<equiv> receive_q_message_names n"

definition \<Gamma> :: " string \<Rightarrow> ((vars,string,Faults) com) option"
where
"
\<Gamma> \<equiv> fold (\<lambda>i e. (e(send_names!i := Some (send_body!i)))
                   (receive_names!i := Some (receive_body!i)))
     [0..<n] (\<lambda>str. None)
"


lemma name_i_j_not_eq:
  "i<m \<Longrightarrow> j<m \<Longrightarrow> j\<noteq>i \<Longrightarrow> (parameterized_event_names str m) ! i \<noteq> 
                            (parameterized_event_names str m) !j"
unfolding parameterized_event_names_def
apply auto
using showsp_nat_diff shows_prec_nat_def
by auto 

lemma send_receive_names_not_eq:
  "i<m \<Longrightarrow> j<m \<Longrightarrow>  (parameterized_event_names ''send_q_message_'' m) ! i \<noteq> 
                    (parameterized_event_names ''receive_q_message_'' m) !j"
unfolding parameterized_event_names_def
by auto

lemma diff_send_names: "i<n \<Longrightarrow> j<n \<Longrightarrow> j\<noteq>i \<Longrightarrow> send_names !i \<noteq> send_names !j"
unfolding send_names_def send_q_message_names_def
using name_i_j_not_eq by auto

lemma diff_receive_names:
  "i<n \<Longrightarrow> j<n \<Longrightarrow> j\<noteq>i \<Longrightarrow> receive_names !i \<noteq> receive_names !j"
unfolding receive_names_def receive_q_message_names_def
using name_i_j_not_eq by auto

lemma diff_send_receive_names:
   "i<n \<Longrightarrow> j<n \<Longrightarrow> receive_names !i \<noteq> send_names !i"
using send_receive_names_not_eq 
unfolding receive_names_def send_names_def receive_q_message_names_def send_q_message_names_def
by fastforce

lemma interchange_update:
"0 < m \<Longrightarrow>
 (\<forall>i<m. \<forall>j<m. i\<noteq>j \<longrightarrow> f i\<noteq>f j) \<Longrightarrow>
 (\<forall>i<m. \<forall>j<m. f i \<noteq> g j) \<Longrightarrow> 
  (fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) [0..<m] fn) =  
  (fold (\<lambda>i e. e(g i \<mapsto> g' i,f i \<mapsto> f' i)) [0..<m] fn)
"
proof (induct m )
  case 0
    thus ?case by auto
next
 case (Suc m)
  then have a0:"fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) [0..<m] fn  = 
                  fold (\<lambda>i e. e(g i \<mapsto> g' i, f i \<mapsto> f' i)) [0..<m] fn"
      using Suc by fastforce
  have a1:"f m \<noteq> g m" using Suc by auto    
  then have "fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) ([0..<Suc m]) fn   =
        fold (\<lambda>i e. e(g i \<mapsto> g' i, f i \<mapsto> f' i)) [0..<Suc m] fn" 
    using a0 by auto
  then show ?case by fastforce
qed

lemma fold_different_updates_f:
"0 < m \<Longrightarrow>
 (\<forall>i<m. \<forall>j<m. i\<noteq>j \<longrightarrow> f i\<noteq>f j) \<Longrightarrow>
 (\<forall>i<m. \<forall>j<m. f i \<noteq> g j) \<Longrightarrow>
 i<m  \<Longrightarrow>
  (fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) [0..<m] fn) (f i) =  Some (f' i)
"
proof (induct m arbitrary:i)
  case 0
    thus ?case by auto
next
  case (Suc m)  
  thus ?case 
  proof (cases "i<m")
    case True
    then have a0:"fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) [0..<m] fn (f i) = Some (f' i)"
      using Suc by fastforce
    have "f i \<noteq> f m" using Suc True by auto
    moreover have "f i \<noteq> g m" using Suc by auto
    ultimately have "fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) ([0..<Suc m]) fn (f i) = 
                     ((fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) [0..<m])  fn ) (f i)"
    by auto
    thus ?thesis using a0 by presburger
  next
    case False 
    then have i_eq_m:"i=m" using Suc by auto
    have a1:"fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) ([0..<Suc m]) fn (f i) = 
          (((fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) [0..<m])  fn ) (f m \<mapsto> f' m, g m \<mapsto> g' m)) (f i)"
    by auto
    moreover have "f i \<noteq> g m" using Suc by auto 
    thus ?thesis using i_eq_m by auto
  qed
qed

lemma fold_different_updates_g:
"0 < m \<Longrightarrow>
 (\<forall>i<m. \<forall>j<m. i\<noteq>j \<longrightarrow> g i\<noteq>g j) \<Longrightarrow>
 (\<forall>i<m. \<forall>j<m. f i \<noteq> g j) \<Longrightarrow>
 i<m  \<Longrightarrow>
  (fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) [0..<m] fn) (g i) =  Some (g' i)
"
proof (induct m arbitrary:i)
  case 0
    thus ?case by auto
next
  case (Suc m)
  then have enum_append:"[0..<Suc m] = [0..<m]@[m]" 
    by auto    
  thus ?case 
  proof (cases "i<m")
    case True
    then have a0:"fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) [0..<m] fn (g i) = Some (g' i)"
      using Suc by fastforce
    have "g i \<noteq> g m" using Suc True by auto
    moreover have "g i \<noteq> f m" using Suc(4) Suc.prems(4) 
      by fastforce
    ultimately have "fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) ([0..<Suc m]) fn (g i) = 
                     ((fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) [0..<m])  fn ) (g i)"
    by auto
    thus ?thesis using a0 by presburger
  next
    case False 
    then have i_eq_m:"i=m" using Suc by auto
    have a1:"fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) ([0..<Suc m]) fn (g i) = 
          (((fold (\<lambda>i e. e(f i \<mapsto> f' i, g i \<mapsto> g' i)) [0..<m])  fn ) (f m \<mapsto> f' m, g m \<mapsto> g' m)) (g i)"
    by auto
    moreover have "f i \<noteq> g m" using Suc by auto 
    thus ?thesis using i_eq_m by auto
  qed
qed
    

lemma lemma_send_in_\<Gamma>:
  "i<n \<Longrightarrow> \<Gamma> (send_names!i) = Some (send_body!i)" 
proof -
  assume a1:"i<n"
  then have a2:"0<n" by auto
  have a3:"\<forall>i<n. \<forall>j<n. i \<noteq> j \<longrightarrow> send_names ! i \<noteq> send_names ! j"
    using diff_send_names by auto
  have a4:"\<forall>i<n. \<forall>j<n. send_names ! i \<noteq> receive_names ! j" 
    using diff_send_receive_names
    by (simp add: send_receive_names_not_eq receive_names_def receive_q_message_names_def send_names_def send_q_message_names_def)
  show ?thesis 
   using fold_different_updates_f[OF a2 a3 a4 a1] 
  unfolding \<Gamma>_def
  by fastforce
qed

lemma lemma_receive_in_\<Gamma>:
  "i<n \<Longrightarrow> \<Gamma> (receive_names!i) = Some (receive_body!i)" 
proof -
  assume a1:"i<n"
  then have a2:"0<n" by auto
  have a3:"\<forall>i<n. \<forall>j<n. i \<noteq> j \<longrightarrow> receive_names ! i \<noteq> receive_names ! j"
    using diff_receive_names by auto
  have a4:"\<forall>i<n. \<forall>j<n. send_names ! i \<noteq> receive_names ! j" 
    using diff_send_receive_names
    by (simp add: send_receive_names_not_eq receive_names_def receive_q_message_names_def send_names_def send_q_message_names_def)  
  show ?thesis 
   using fold_different_updates_g[OF a2 a3 a4 a1] 
  unfolding \<Gamma>_def
  by fastforce
qed

definition execute_service :: "nat \<Rightarrow> (vars,string,Faults) com"
where
"execute_service i \<equiv> 
  IF evnt ((\<acute>locals)!i) = Send_Message_Q  THEN 
    Call (send_names!i)
  ELSE IF evnt ((\<acute>locals)!i) = Receive_Message_Q THEN 
    Call (receive_names!i) FI
  FI
"
subsection {* Specification of the Rely Guarantee *}

definition pre_length_locals 
where
"pre_length_locals  \<equiv>
\<lbrace> (length \<acute>locals) = n  \<rbrace>
"
definition pre_ports_in_unique_valid_channel
where
"pre_ports_in_unique_valid_channel \<equiv>
   \<lbrace> \<forall>p_id p.  (ports \<acute>communication) p_id = Some p \<longrightarrow> 
                (port_get_id p = p_id \<and>
                (\<exists>!c_id. \<exists>c. (channels \<acute>communication) c_id = Some c \<and> p_id \<in> channel_ports c )) 
   \<rbrace>
"

definition pre_channel
where
"pre_channel \<equiv>
\<lbrace> \<forall>c_id c. (channels \<acute>communication) c_id = Some c \<longrightarrow> 
              (channel_get_c_id c = c_id \<and> 
               channel_valid_ports c \<and>                
               (\<forall>p_id\<in>(channel_ports c). \<exists>p. (ports \<acute>communication) p_id = Some p) \<and>
               port_sour (the ((ports \<acute>communication) (channel_get_source c))) \<and>
               (\<forall>p_id\<in>(channel_get_dest c).  port_dest (the ((ports \<acute>communication) p_id))) \<and>
               (channel_sampling c \<longrightarrow> 
                  (\<forall>p_id\<in>(channel_ports c). 
                    port_sampling (the ((ports \<acute>communication) p_id) )))  \<and>     
               (channel_queuing c \<longrightarrow> 
                  (\<forall>p_id\<in>(channel_ports c). 
                    port_queuing (the ((ports \<acute>communication) p_id) ))))         
\<rbrace>
"

lemma pid_channels_ports_def:
 " channels (communication_' x) ch_id = Some c \<Longrightarrow>
   pid
    \<in> channel_ports (the (channels (communication_' x) ch_id)) \<Longrightarrow>
  x \<in> pre_channel \<Longrightarrow>
  \<exists>p. ports (communication_' x) pid  = Some p"
unfolding pre_channel_def
by fastforce

definition pre_variable
where
"pre_variable i \<equiv> \<lbrace> aux_msg ((\<acute>locals)!i) =None \<rbrace>
"

definition channel_spec
where
"channel_spec B \<equiv>
  \<lbrace> \<forall>c_id c. (channels \<acute>communication) c_id = Some c \<longrightarrow> 
               channel_get_messages c = (B c_id +                 
               channel_sent_messages c_id \<acute>communication \<acute>locals) -
               channel_received_messages c_id \<acute>communication \<acute>locals \<and>
               (channel_received_messages c_id \<acute>communication \<acute>locals) \<subseteq>#
               (B c_id +                 
               channel_sent_messages c_id \<acute>communication \<acute>locals) \<and>
              (size (channel_get_messages c) \<le> channel_get_max_bufsize c) \<rbrace>
"

lemma channel_spec_eq:  
    "locals_' x1 = locals_' y1 \<Longrightarrow>
     communication_' x1 = communication_' y1 \<Longrightarrow>
     scheduler_' x1 = scheduler_' y1 \<Longrightarrow>
     partitions_' x1 = partitions_' y1 \<Longrightarrow> 
     x1\<in> channel_spec B \<Longrightarrow> y1\<in> channel_spec B"
unfolding channel_spec_def channel_sent_messages_def channel_received_messages_def
          channel_messages_def 
by fastforce

definition Invariant 
where
"Invariant B \<equiv>
 pre_length_locals \<inter> pre_ports_in_unique_valid_channel \<inter> pre_channel \<inter> (channel_spec B)
"

lemma eq_env_eq_channel:
  "locals_' x1 = locals_' y1 \<Longrightarrow>
     communication_' x1 = communication_' y1 \<Longrightarrow>
     scheduler_' x1 = scheduler_' y1 \<Longrightarrow>
     partitions_' x1 = partitions_' y1 \<Longrightarrow> x1\<in> Invariant B \<Longrightarrow> y1\<in> Invariant B"
unfolding Invariant_def pre_length_locals_def pre_ports_in_unique_valid_channel_def pre_channel_def
  apply auto
by (fastforce elim!: channel_spec_eq)

lemma modify_ret_chan:
  "i< length (locals_' x) \<Longrightarrow> 
   x\<in> channel_spec B \<Longrightarrow> 
   x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> channel_spec B"
proof -
  let ?x' = " (x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr>)"
  let ?ls = "locals_' x"
  let ?ls' = "locals_' ?x'"
  assume a0: "i<length (locals_' x)" and
         a1: "x\<in> channel_spec B"
  have locals_eq:"(\<forall>n<length ?ls. (evnt (?ls'!n))= (evnt (?ls!n)) \<and> 
            ((aux_msg (?ls'!n))= (aux_msg (?ls!n))) \<and>
            ((pt (?ls'!n))= (pt (?ls!n)))) \<and>
             length ?ls = length ?ls'"  
  proof -
  { 
    fix n
    assume ln: "n<length ?ls"
    have "(evnt (?ls'!n)) = (evnt (?ls!n)) \<and> 
            ((aux_msg (?ls'!n))= (aux_msg (?ls!n))) \<and>
            ((pt (?ls'!n))= (pt (?ls!n))) \<and>
             length ?ls = length ?ls'" using ln
     by (cases "n=i",(auto simp add: a0 ln))      
  } thus ?thesis by auto 
  qed
  have com_eq:"(communication_' x) = (communication_' ?x')"
    by auto
  have "\<forall>ci m. channel_messages ci (communication_' x) (locals_' x) m =
                   channel_messages ci (communication_' ?x') (locals_' ?x') m "
    using com_eq same_channel_messages[OF locals_eq] by fastforce  
  then show ?thesis using a0 a1
  unfolding channel_spec_def channel_sent_messages_def channel_received_messages_def
  by force
qed

lemma modify_ret_msg_chan:
 "i< length (locals_' x) \<Longrightarrow>
  x\<in> channel_spec B \<Longrightarrow>  
   x\<lparr>locals_' := locals_' x
       [i := ret_msg_update Map.empty (locals_' x ! i)]\<rparr>
   \<in> channel_spec B"
proof-

  let ?x' = "x\<lparr>locals_' := locals_' x
                 [i := ret_msg_update Map.empty (locals_' x ! i)]\<rparr>"
  let ?ls = "locals_' x"
  let ?ls' = "locals_' ?x'"
  assume a0: "i<length (locals_' x)" and
         a1: "x\<in> channel_spec B"
  have locals_eq:"(\<forall>n<length ?ls. (evnt (?ls'!n))= (evnt (?ls!n)) \<and> 
            ((aux_msg (?ls'!n))= (aux_msg (?ls!n))) \<and>
            ((pt (?ls'!n))= (pt (?ls!n)))) \<and>
             length ?ls = length ?ls'"  
  proof -
  { 
    fix n
    assume ln: "n<length ?ls"
    have "(evnt (?ls'!n)) = (evnt (?ls!n)) \<and> 
            ((aux_msg (?ls'!n))= (aux_msg (?ls!n))) \<and>
            ((pt (?ls'!n))= (pt (?ls!n))) \<and>
             length ?ls = length ?ls'" using ln
     by (cases "n=i",(auto simp add: a0 ln))      
  } thus ?thesis by auto 
  qed
  have com_eq:"(communication_' x) = (communication_' ?x')"
    by auto
  have "\<forall>ci m. channel_messages ci (communication_' x) (locals_' x) m =
                   channel_messages ci (communication_' ?x') (locals_' ?x') m "
    using com_eq same_channel_messages[OF locals_eq] by fastforce  
  then show ?thesis using a0 a1
  unfolding channel_spec_def channel_sent_messages_def channel_received_messages_def
  by force
qed

lemma "locals_' V
             [i := (locals_' V
                    [i := (locals_' V ! i)
                       \<lparr>aux_msg := Some (msg (locals_' V ! i))\<rparr>] !
                    i)
                \<lparr>ret_n := Suc 0\<rparr>] = 
        locals_' V
             [i := (locals_' V ! i)
                       \<lparr>aux_msg := Some (msg (locals_' V ! i)),
                        ret_n := Suc 0\<rparr>]"
by (metis (no_types) length_list_update nth_equalityI nth_list_update nth_list_update_neq)



lemma  p_id_def_ch_id_def:"x \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel) \<Longrightarrow>
        ports (communication_' x) p_id = Some p \<Longrightarrow>        
        \<exists>c ch_id. (channels (communication_' x)) ch_id = Some c \<and> (p_id \<in>  (channel_ports c)) 
      "
unfolding pre_ports_in_unique_valid_channel_def 
by fastforce



lemma  p_id_def_unique_ch_id:"x \<in> Invariant B \<Longrightarrow>
        ports (communication_' x) p_id = Some p \<Longrightarrow>        
        (channels (communication_' x)) ch_id = Some c \<and> (p_id \<in>  (channel_ports c)) \<Longrightarrow>
        (channels (communication_' x)) ch_id' = Some c' \<and> (p_id \<in>  (channel_ports c')) \<Longrightarrow>
        ch_id = ch_id'
"
unfolding Invariant_def pre_ports_in_unique_valid_channel_def 
by fastforce

lemma port_id_channel_p_id:" 
x \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel) \<Longrightarrow>
 ports (communication_' x) p_id = Some p \<Longrightarrow>
ch_id = port_id_channel (communication_' x) p_id \<Longrightarrow>
  (\<exists>!ch_id'. \<exists>c. (channels (communication_' x)) ch_id' = Some c \<and> (p_id \<in>  (channel_ports c))) \<and>
  (\<exists>c. (channels (communication_' x)) ch_id = Some c \<and> (p_id \<in>  (channel_ports c)))
"
proof -
let ?p = "(\<lambda>ch_id. \<exists>c. (channels (communication_' x)) ch_id = Some c \<and> (p_id \<in>  (channel_ports c)))"
assume a1: "x \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel)" and
       a2: "ports (communication_' x) p_id = Some p" and
       a3: "ch_id = port_id_channel (communication_' x) p_id"
then have unique:"(\<exists>!c_id. ?p c_id )"
    unfolding Invariant_def pre_ports_in_unique_valid_channel_def
    by fastforce
  obtain ch_id' where 
    some_ch:"?p ch_id'"
    using p_id_def_ch_id_def a1 a2
    unfolding port_id_channel_def 
    by fastforce
   with unique 
   have ch_port_id:
   "ch_id' = (port_id_channel (communication_' x) p_id)"
     using the1_equality[of ?p ] unfolding port_id_channel_def by auto
   then have "ch_id' = ch_id" using some_ch unique a3 by auto
  thus ?thesis using some_ch unique a3 by auto 
qed

lemma channel_insert_mess_same_queuing:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_queuing (channel_insert_messages c m) = channel_queuing c"
by (cases c, auto simp add: channel_queuing_def)

lemma channel_insert_mess_same_sampling:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_sampling (channel_insert_messages c m) = channel_sampling c"
by (cases c, auto simp add: channel_sampling_def)


lemma channel_insert_mess_same_ch_valid_ports:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_valid_ports (channel_insert_messages c m) = channel_valid_ports c"
by (cases c,auto)

lemma channel_insert_mess_same_source:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_get_source (channel_insert_messages c m) = channel_get_source c"
by (cases c,auto simp add: channel_get_source_def)

lemma channel_insert_mess_same_dest:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_get_dest (channel_insert_messages c m) = channel_get_dest c"
by (cases c,auto simp add: channel_get_dest_def)

lemma channel_insert_mess_same_max_buffer:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_get_max_bufsize (channel_insert_messages c m) = channel_get_max_bufsize c"
by (cases c,auto)

lemma channel_insert_mess_same_ch_id:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_get_c_id (channel_insert_messages c m) = channel_get_c_id c"
by (cases c,auto)

lemma channel_insert_mess_same_ch_ports:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_ports (channel_insert_messages c m) = channel_ports c"
by (cases c,auto)


lemma channel_remove_mess_same_queuing:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_queuing (channel_remove_message c m) = channel_queuing c"
by (cases c, auto simp add: channel_queuing_def)

lemma channel_remove_mess_same_sampling:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_sampling (channel_remove_message c m) = channel_sampling c"
by (cases c, auto simp add: channel_sampling_def)


lemma channel_remove_mess_same_ch_valid_ports:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_valid_ports (channel_remove_message c m) = channel_valid_ports c"
by (cases c,auto)

lemma channel_remove_mess_same_source:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_get_source (channel_remove_message c m) = channel_get_source c"
by (cases c,auto simp add: channel_get_source_def)

lemma channel_remove_mess_same_dest:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_get_dest (channel_remove_message c m) = channel_get_dest c"
by (cases c,auto simp add: channel_get_dest_def)

lemma channel_remove_mess_same_max_buffer:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_get_max_bufsize (channel_remove_message c m) = channel_get_max_bufsize c"
by (cases c,auto)

lemma channel_remove_mess_same_ch_id:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_get_c_id (channel_remove_message c m) = channel_get_c_id c"
by (cases c,auto)

lemma channel_remove_mess_same_ch_ports:
  "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    channel_ports (channel_remove_message c m) = channel_ports c"
by (cases c,auto)

definition preserves_locals_constr
where
"preserves_locals_constr  \<equiv> 
    {(x,x',i). length (locals_' x) =  length (locals_' x') \<and>
               (\<forall>i'. (i\<noteq>i' \<longrightarrow> (locals_' x)!i' = (locals_' x')!i') \<and>
                     (i=i' \<longrightarrow> evnt ((locals_' x)!i) = evnt ((locals_' x')!i) \<and>
                                pt ((locals_' x)!i) = pt ((locals_' x')!i)))
   }
"

lemma preserves_locals_D1:
  "(x,x',i)\<in> preserves_locals_constr \<Longrightarrow> 
    length (locals_' x) =  length (locals_' x')
  "
 unfolding preserves_locals_constr_def by auto

lemma preserves_locals_D2:
  "(x,x',i)\<in> preserves_locals_constr \<Longrightarrow> 
     \<forall>i'. (i\<noteq>i' \<longrightarrow> (locals_' x)!i' = (locals_' x')!i')
  "
unfolding preserves_locals_constr_def by auto

lemma preserves_locals_D3:
  "(x,x',i)\<in> preserves_locals_constr \<Longrightarrow> 
     evnt ((locals_' x)!i) = evnt ((locals_' x')!i) \<and>
     pt ((locals_' x)!i) = pt ((locals_' x')!i)
  "
unfolding preserves_locals_constr_def by auto

lemma preserv_locals_sim_a1: 
  "(x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
   (x',x,i) \<in> preserves_locals_constr"
proof -
  assume a0:"(x,x',i) \<in> preserves_locals_constr"  
  then have a1:"length (locals_' x) =  length (locals_' x') \<and>
             (\<forall>i'. (i\<noteq>i' \<longrightarrow> (locals_' x)!i' = (locals_' x')!i') \<and>
                   (i=i' \<longrightarrow> evnt ((locals_' x)!i) = evnt ((locals_' x')!i) \<and>
                                pt ((locals_' x)!i) = pt ((locals_' x')!i)))"
  unfolding preserves_locals_constr_def by auto
  then have l:"length (locals_' x') =  length (locals_' x)" by auto
  have "(\<forall>i'. (i\<noteq>i' \<longrightarrow> (locals_' x')!i' = (locals_' x)!i') \<and>
               (i=i' \<longrightarrow> evnt ((locals_' x')!i) = evnt ((locals_' x)!i) \<and>
                         pt ((locals_' x')!i) = pt ((locals_' x)!i)))"
  by (simp add: a1)  
  thus ?thesis using l unfolding preserves_locals_constr_def by auto
qed

lemma preserv_locals_sim: 
     "(x,x',i) \<in> preserves_locals_constr \<longleftrightarrow>
      (x',x,i) \<in> preserves_locals_constr"
using preserv_locals_sim_a1 by metis

definition preserves_comm_constr
where
"preserves_comm_constr  \<equiv> 
    {(x,x',ch). ports (communication_' x) = ports (communication_' x') \<and>
          (\<forall>ch'. ((ch\<noteq>ch'\<longrightarrow> (channels (communication_' x)) ch' =  (channels (communication_' x')) ch') \<and>                 
                 (ch=ch' \<longrightarrow> 
                   (\<forall>c. channels (communication_' x) ch = Some c \<longrightarrow>                      
                     (\<exists>!c'. (channels (communication_' x')) ch = Some c' \<and>
                     channel_sampling c = channel_sampling c' \<and>
                     channel_queuing c = channel_queuing c' \<and>
                     channel_valid_ports c = channel_valid_ports c' \<and>
                     channel_ports c = channel_ports c' \<and>
                     channel_get_c_id c = channel_get_c_id c'\<and>
                     channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
                     channel_get_dest c = channel_get_dest c' \<and>
                     channel_get_source c = channel_get_source c' 
                     )
                    ) \<and> 
                  (channels (communication_' x) ch = None \<longrightarrow> 
                    (channels (communication_' x') ch' = None )))))
           }
"

lemma preserv_comm_sim_a1: "(x,x',ch) \<in> preserves_comm_constr \<Longrightarrow>
       (x',x,ch) \<in> preserves_comm_constr"
proof -
  {
   assume a0:"(x,x',ch) \<in> preserves_comm_constr" 
   then have ports:"ports (communication_' x) = ports (communication_' x')"
     unfolding preserves_comm_constr_def by auto
   then have channels:
   "(\<forall>ch'. ((ch\<noteq>ch'\<longrightarrow> (channels (communication_' x)) ch' =  (channels (communication_' x')) ch') \<and>                 
         (ch=ch' \<longrightarrow> 
           (\<forall>c. channels (communication_' x) ch = Some c \<longrightarrow>              
             (\<exists>!c'. (channels (communication_' x')) ch = Some c' \<and>
             channel_sampling c = channel_sampling c' \<and>
             channel_queuing c = channel_queuing c' \<and>
             channel_valid_ports c = channel_valid_ports c' \<and>
             channel_ports c = channel_ports c' \<and>
             channel_get_c_id c = channel_get_c_id c'\<and>
             channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
             channel_get_dest c = channel_get_dest c' \<and>
             channel_get_source c = channel_get_source c' 
             )
            ) \<and> 
          (channels (communication_' x) ch = None \<longrightarrow> 
            (channels (communication_' x') ch' = None )))))"
     using a0 unfolding preserves_comm_constr_def by auto
    { 
      have "(\<forall>ch'. ((ch\<noteq>ch'\<longrightarrow> (channels (communication_' x')) ch' =  (channels (communication_' x)) ch') \<and>                 
                 (ch=ch' \<longrightarrow> 
                   (\<forall>c. channels (communication_' x') ch = Some c \<longrightarrow>                      
                     (\<exists>!c'. (channels (communication_' x)) ch = Some c' \<and>
                     channel_sampling c = channel_sampling c' \<and>
                     channel_queuing c = channel_queuing c' \<and>
                     channel_valid_ports c = channel_valid_ports c' \<and>
                     channel_ports c = channel_ports c' \<and>
                     channel_get_c_id c = channel_get_c_id c'\<and>
                     channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
                     channel_get_dest c = channel_get_dest c' \<and>
                     channel_get_source c = channel_get_source c' 
                     )
                    ) \<and> 
                  (channels (communication_' x') ch = None \<longrightarrow> 
                    (channels (communication_' x) ch' = None )))))"
       proof -
       { 
         fix ch'
         { assume a0:"ch\<noteq>ch'"
           then have "channels (communication_' x') ch' =
           channels (communication_' x) ch'"
           using channels by fastforce
         } 
         then have l:"ch\<noteq>ch' \<longrightarrow>channels (communication_' x') ch' =
                             channels (communication_' x) ch' " 
         by fastforce
         {
           assume a0:"ch=ch'"
           {fix c
            assume c:"channels (communication_' x') ch = Some c"            
            then have
               chan_x1:"\<exists>!c'. channels (communication_' x) ch = Some c'"             
            using c a0 channels using option.exhaust option.sel by auto
            then obtain c' where chan_x:"channels (communication_' x) ch = Some c'"
              by auto
            then have 
            "(\<forall>c. channels (communication_' x) ch = Some c \<longrightarrow>              
               (\<exists>!c'. (channels (communication_' x')) ch = Some c' \<and>
               channel_sampling c = channel_sampling c' \<and>
               channel_queuing c = channel_queuing c' \<and>
               channel_valid_ports c = channel_valid_ports c' \<and>
               channel_ports c = channel_ports c' \<and>
               channel_get_c_id c = channel_get_c_id c'\<and>
               channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
               channel_get_dest c = channel_get_dest c' \<and>
               channel_get_source c = channel_get_source c' 
               ) )" using a0 channels by auto            
            then have
            "((channels (communication_' x')) ch = Some c \<and>
                     channel_sampling c' = channel_sampling c \<and>
                     channel_queuing c' = channel_queuing c \<and>
                     channel_valid_ports c' = channel_valid_ports c \<and>
                     channel_ports c' = channel_ports c \<and>
                     channel_get_c_id c' = channel_get_c_id c \<and>
                     channel_get_max_bufsize c' = channel_get_max_bufsize c \<and>
                     channel_get_dest c' = channel_get_dest c \<and>
                     channel_get_source c' = channel_get_source c 
                     )" 
              using c chan_x1 chan_x  using option.sel by auto
            then have "(\<exists>!c'. channels (communication_' x) ch = Some c' \<and>
                       channel_sampling c = channel_sampling c' \<and>
                       channel_queuing c = channel_queuing c' \<and>
                       channel_valid_ports c = channel_valid_ports c' \<and>
                       channel_ports c = channel_ports c' \<and>
                       channel_get_c_id c = channel_get_c_id c' \<and>
                       channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
                       channel_get_dest c = channel_get_dest c' \<and>
                       channel_get_source c = channel_get_source c')"
            using chan_x  by auto
           } 
           then have l1:"\<forall>c. channels (communication_' x') ch = Some c \<longrightarrow>
                      (\<exists>!c'. channels (communication_' x) ch = Some c' \<and>
                       channel_sampling c = channel_sampling c' \<and>
                       channel_queuing c = channel_queuing c' \<and>
                       channel_valid_ports c = channel_valid_ports c' \<and>
                       channel_ports c = channel_ports c' \<and>
                       channel_get_c_id c = channel_get_c_id c' \<and>
                       channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
                       channel_get_dest c = channel_get_dest c' \<and>
                       channel_get_source c = channel_get_source c')
                     "
           by fastforce
           {
            assume a1:"channels (communication_' x') ch = None"
            then have "channels (communication_' x) ch' = None"
              using channels a0 by (metis option.collapse option.discI) 
           } then have l2:"channels (communication_' x') ch = None \<longrightarrow>
                           channels (communication_' x) ch' = None"
             by fastforce
           note this = conjI[OF l1 l2]
         }
         then have "
          (ch\<noteq>ch' \<longrightarrow>channels (communication_' x') ch' =
                             channels (communication_' x) ch') \<and>
           (ch = ch'  \<longrightarrow>
                     (\<forall>c. channels (communication_' x') ch = Some c \<longrightarrow>
            (\<exists>!c'. channels (communication_' x) ch = Some c' \<and>
              channel_sampling c = channel_sampling c' \<and>
              channel_queuing c = channel_queuing c' \<and>
              channel_valid_ports c = channel_valid_ports c' \<and>
              channel_ports c = channel_ports c' \<and>
              channel_get_c_id c = channel_get_c_id c' \<and>
              channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
              channel_get_dest c = channel_get_dest c' \<and>
              channel_get_source c = channel_get_source c')) \<and>
              (channels (communication_' x') ch = None \<longrightarrow>
              channels (communication_' x) ch = None))" 
        using l
        by fastforce
       } thus ?thesis by auto 
       qed             
    }  
    then show "(x',x,ch) \<in> preserves_comm_constr"
    using ports
    unfolding preserves_comm_constr_def by auto    
  }
qed

lemma preserv_comm_sim:"(x',x,ch) \<in> preserves_comm_constr \<longleftrightarrow>
       (x,x',ch) \<in> preserves_comm_constr"
using preserv_comm_sim_a1
by metis 

lemma preserves_comm_D1:"(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
       (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow> 
        (\<exists>!c'. (channels (communication_' x')) ch_id = Some c' \<and>
                     channel_sampling c = channel_sampling c' \<and>
                     channel_queuing c = channel_queuing c' \<and>
                     channel_valid_ports c = channel_valid_ports c' \<and>
                     channel_ports c = channel_ports c' \<and>
                     channel_get_c_id c = channel_get_c_id c'\<and>
                     channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
                     channel_get_dest c = channel_get_dest c' \<and>
                     channel_get_source c = channel_get_source c' 
        )"
unfolding preserves_comm_constr_def
by auto

lemma preserves_comm_D1':
   "(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    (channels (communication_' x') ch_id) = Some c' \<Longrightarrow>
     (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>        
       channel_sampling c = channel_sampling c' \<and>
       channel_queuing c = channel_queuing c' \<and>
       channel_valid_ports c = channel_valid_ports c' \<and>
       channel_ports c = channel_ports c' \<and>
       channel_get_c_id c = channel_get_c_id c'\<and>
       channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
       channel_get_dest c = channel_get_dest c' \<and>
       channel_get_source c = channel_get_source c' 
        "
proof -
  assume a1:"(channels (communication_' x) ch_id) = Some c" and
          a2:"(channels (communication_' x') ch_id) = Some c'" and
          a3:"(x,x',ch_id)\<in> preserves_comm_constr"
  thus ?thesis using a2 preserves_comm_D1[OF a1 a3] by auto
qed

lemma preserves_comm_D2:"(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
       (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>
       ports (communication_' x) = ports (communication_' x')"
unfolding preserves_comm_constr_def
by fastforce

lemma preserves_comm_D3:"(channels (communication_' x) ch_id) = Some c \<Longrightarrow>
       (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>
       \<forall>ch_id'. ch_id\<noteq>ch_id' \<longrightarrow> (channels (communication_' x)) ch_id' =  (channels (communication_' x')) ch_id'"
unfolding preserves_comm_constr_def
by auto


lemma preserves_port_id_channel:
assumes
  a0:"x\<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel)" and
  a1:"ports (communication_' x) p_id = Some p" and
  a2:"ch_id = port_id_channel (communication_' x) p_id" and
  a3:"(x,x',ch_id) \<in> preserves_comm_constr" 
 shows
   "ch_id = port_id_channel (communication_' x') p_id"
proof -   
  let ?p = "(\<lambda>ch_id. \<exists>c. (channels (communication_' x')) ch_id = Some c \<and> (p_id \<in>  (channel_ports c)))"
  note p= port_id_channel_p_id[OF a0 a1 a2]
  then obtain c where p_id_ports:
  "channels (communication_' x) ch_id = Some c \<and>
     p_id \<in> channel_ports c" by auto
  then have ch_id_c:"channels (communication_' x) ch_id = Some c" by auto
  obtain c' where ch_id_c':"channels (communication_' x') ch_id = Some c'"
    using preserves_comm_D1[OF ch_id_c a3] by blast
  have same_ports:"channel_ports c = channel_ports c'"
    using preserves_comm_D1'[OF ch_id_c ch_id_c' a3] by auto
  have a1:"(\<exists>!ch_id'.
               \<exists>c. channels (communication_' x') ch_id' = Some c \<and>
               p_id \<in> channel_ports c) \<and>
            (\<exists>c. channels (communication_' x') ch_id = Some c \<and> p_id \<in> channel_ports c)"    
   using p ch_id_c ch_id_c' preserves_comm_D1'[OF ch_id_c ch_id_c' a3] 
         preserves_comm_D3[OF ch_id_c a3]          
   by (metis (no_types) p_id_ports)
  thus ?thesis unfolding port_id_channel_def 
    using the_equality[of ?p ch_id] by fastforce
qed

lemma preserves_port_id_channel':
assumes
  a0:"x\<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel)" and
  a1:"ports (communication_' x) p_id = Some p" and
  a2:"ch = port_id_channel (communication_' x) p_id" and
  a3:"(x,x',ch_id) \<in> preserves_comm_constr" and
  a4:"ports (communication_' x) p_id' = Some p'" and
  a5:"ch_id = port_id_channel (communication_' x) p_id'" 
   
 shows
   "ch = port_id_channel (communication_' x') p_id"
proof(cases "ch_id=ch")
  case True 
    thus ?thesis using preserves_port_id_channel[OF a0 a1 a2] a3 by auto
next
  case False
  let ?p_ch = "(\<lambda>ch_id. \<exists>c. (channels (communication_' x')) ch_id = Some c \<and> (p_id \<in>  (channel_ports c)))"
  let ?p'_ch_id = "(\<lambda>ch_id. \<exists>c. (channels (communication_' x')) ch_id = Some c \<and> (p_id' \<in>  (channel_ports c)))"
  
  note p_ch_id= port_id_channel_p_id[OF a0 a4 a5]
  then obtain c_ch_id where p_id_ports':
  "channels (communication_' x) ch_id = Some c_ch_id \<and>
     p_id' \<in> channel_ports c_ch_id" by auto
  then have ch_id_c:"channels (communication_' x) ch_id = Some c_ch_id" by auto
  obtain c_ch_id' where ch_id_c':"channels (communication_' x') ch_id = Some c_ch_id'"
    using preserves_comm_D1[OF ch_id_c a3] by blast

  note p_ch= port_id_channel_p_id[OF a0 a1 a2]
  then obtain c_ch where p_id_ports:
  "channels (communication_' x) ch = Some c_ch \<and>
     p_id \<in> channel_ports c_ch" by auto
  then have ch_c:"channels (communication_' x) ch = Some c_ch" by auto
  then obtain c_ch' where ch_c':"channels (communication_' x') ch = Some c_ch'"
    using preserves_comm_D3[OF ch_id_c a3] False by auto
  have unique_ch:"(\<exists>!ch_id'.
               \<exists>c. channels (communication_' x') ch_id' = Some c \<and>
               p_id \<in> channel_ports c) \<and>
            (\<exists>c. channels (communication_' x') ch = Some c \<and> p_id \<in> channel_ports c)"     
  using p_ch ch_c ch_c' preserves_comm_D3[OF ch_id_c a3]  
       p_ch_id p_id_ports  preserves_comm_D1'[OF ch_id_c ch_id_c' a3]
        preserves_comm_D3[OF ch_id_c a3]
  by (metis (mono_tags, lifting) False ch_id_c' option.sel p_id_ports')                             
  thus ?thesis unfolding port_id_channel_def 
    using  the_equality[of ?p_ch ch]
  by fastforce  
qed

lemma port_p_id_channel:
"x \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel) \<Longrightarrow>
 ports (communication_' x) p_id = Some p \<Longrightarrow>
\<exists>c. channels (communication_' x) (port_id_channel (communication_' x) p_id) = Some c"
proof -
 let ?p = "(\<lambda>ch_id. \<exists>c. (channels (communication_' x)) ch_id = Some c \<and> (p_id \<in>  (channel_ports c)))"
 assume a1: "x \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel)" and
         a2: "ports (communication_' x) p_id = Some p"          
  then have unique:"(\<exists>!c_id. ?p c_id )"
    unfolding Invariant_def pre_ports_in_unique_valid_channel_def
    by fastforce
  obtain ch_id where 
    some_ch:"?p ch_id"
    using p_id_def_ch_id_def a1 a2
    unfolding port_id_channel_def 
    by fastforce
   with unique 
   have ch_port_id:
   "ch_id = (port_id_channel (communication_' x) p_id)"
   using the1_equality[of ?p ]
    unfolding port_id_channel_def by auto
   obtain c where 
   ch:"channels (communication_' x) ch_id = Some c \<and>
    p_id \<in> channel_ports c"
    using some_ch by auto
   show ?thesis using ch ch_port_id by auto 
qed

lemma p_id_q_ch_id_q:
"x \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel) \<Longrightarrow>
 ports (communication_' x) p_id = Some p \<Longrightarrow>
 port_queuing p \<Longrightarrow>
 channel_queuing (the ((channels (communication_' x)) 
                    (port_id_channel (communication_' x) p_id)))
"
proof -
 let ?p = "(\<lambda>ch_id. \<exists>c. (channels (communication_' x)) ch_id = Some c \<and> (p_id \<in>  (channel_ports c)))"
 assume a1: "x \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel)" and
         a2: "ports (communication_' x) p_id = Some p" and
         a3: "port_queuing p"
  then have unique:"(\<exists>!c_id. ?p c_id )"
    unfolding Invariant_def pre_ports_in_unique_valid_channel_def
    by fastforce
  obtain ch_id where 
    some_ch:"?p ch_id"
    using p_id_def_ch_id_def a1 a2
    unfolding port_id_channel_def 
    by fastforce
   with unique 
   have ch_port_id:
   "ch_id = (port_id_channel (communication_' x) p_id)"
   using the1_equality[of ?p ]
    unfolding port_id_channel_def by auto
   obtain c where 
   ch:"channels (communication_' x) ch_id = Some c \<and>
    p_id \<in> channel_ports c"
    using some_ch by auto
   show ?thesis 
   proof (cases c) 
     case (Sampling_C x1 x2 x3 x4)
     then have "port_sampling p"
       using a1 a2 ch unfolding Invariant_def pre_channel_def
                                    channel_sampling_def
       by fastforce
     thus ?thesis 
       using a3 no_p_sampling_queuing by auto
   next
      case (Queuing_C x1 x2 x3 x4 x5)
      thus ?thesis unfolding channel_queuing_def
        using ch ch_port_id by auto      
   qed
qed


lemma insert_message_inc_buf_size:        
"channel_queuing c \<Longrightarrow>
 channel_get_current_bufsize (channel_insert_messages c m)
 = (channel_get_current_bufsize c) + 1"
apply (cases c)
by (auto simp add:channel_queuing_def)


lemma not_port_full_size:
" x\<in> Invariant B \<Longrightarrow>
  ports (communication_' x) p_id = Some p \<Longrightarrow>
  \<not> port_full p_id (communication_' x) \<Longrightarrow>
  port_queuing p \<Longrightarrow>
  (channels (communication_' x) ch_id) = Some c \<Longrightarrow> 
  ch_id = port_id_channel (communication_' x) p_id \<Longrightarrow>
  size (channel_get_messages (channel_insert_messages c m)) \<le>
   channel_get_max_bufsize c
 "
proof -
assume
   a0: "x\<in>Invariant B" and
   a1: "ports (communication_' x) p_id = Some p" and
   a2: "\<not> port_full p_id (communication_' x)" and
   a3: "port_queuing p" and
   a4: "(channels (communication_' x) ch_id) = Some c" and 
   a5: "ch_id = port_id_channel (communication_' x) p_id"    
   then have "channel_queuing c" unfolding Invariant_def using p_id_q_ch_id_q by fastforce
   then obtain c1 c2 c3 c4 c5 
     where c_q:"c = (Queuing_C c1 c2 c3 c4 c5)" unfolding channel_queuing_def
     by (cases c, auto)
   then have "channel_get_current_bufsize (channel_insert_messages c m)
              = (channel_get_current_bufsize c) + 1"
     using insert_message_inc_buf_size a4 
     by fastforce
   moreover have "\<not> (channel_get_max_bufsize c = channel_get_current_bufsize c)"
     using a2 a4 a5 unfolding port_full_def channel_full_def by auto
   moreover have "(size (channel_get_messages c) \<le> channel_get_max_bufsize c)"
     using a0 a4 unfolding Invariant_def channel_spec_def 
   by fastforce
   ultimately show ?thesis 
     using c_q by auto            
qed
 
lemma insert_message:
  "channel_queuing c \<Longrightarrow>
   (channel_get_messages c) + {# m #} = channel_get_messages (channel_insert_messages c m)"
proof -
assume a0:"channel_queuing c" 
  then obtain c1 c2 c3 c4 c5 
    where c_q:"c = (Queuing_C c1 c2 c3 c4 c5)" unfolding channel_queuing_def
    by (cases c, auto)
  thus ?thesis by auto
qed

lemma eq_locals_eq_set:
  "\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x ! j) = (locals_' x' ! j) \<Longrightarrow>
   i\<notin> xs \<Longrightarrow>
   finite xs \<Longrightarrow>
   (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#} xs) = 
   (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x ! i))#}) {#} xs)"
proof -
  assume a0:"\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x ! j) = (locals_' x' ! j)" and
         a1: "i\<notin>xs" and
         a2: "finite xs" 
  show ?thesis
  using a2 a0 a1
  proof (induct rule:finite_induct)
    case empty thus ?case by auto
  next
    case (insert a as) thus ?case
    using com.fold_insert sorry
  qed
qed

lemma chan_port_inv_mod:
assumes a0: "x \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel)" and
        a1: "(x,x',ch_id) \<in> preserves_comm_constr" and
        a2:"(channels (communication_' x) ch_id) = Some c"
shows "x' \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel)"
proof -
   obtain c' where ch_id_c':"channels (communication_' x') ch_id = Some c'"
    using preserves_comm_D1[OF a2 a1] by blast
  have p1:"ports (communication_' x') = ports (communication_' x)"
    using preserves_comm_D2[OF a2 a1] by auto
   have p2: "\<forall>ch_id'. ch_id'\<noteq>ch_id \<longrightarrow> 
        (channels (communication_' x')) ch_id' = (channels (communication_' x)) ch_id'"
    using  preserves_comm_D3[OF a2 a1] by auto 
   have p4:"  channel_sampling c = channel_sampling c' \<and>
              channel_queuing c = channel_queuing c' \<and> 
               channel_valid_ports c = channel_valid_ports c' \<and>
                channel_ports c = channel_ports c' \<and>
                channel_get_c_id c = channel_get_c_id c'\<and>
                channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
                channel_get_dest c = channel_get_dest c' \<and>
                channel_get_source c = channel_get_source c'"
    using preserves_comm_D1'[OF a2 ch_id_c' a1] by auto
    have p5:"\<forall>p_id p.
             ports (communication_' x) p_id = Some p \<longrightarrow>
             port_get_id p = p_id \<and>
             (\<exists>!c_id.
                 \<exists>c. channels (communication_' x) c_id = Some c \<and>
                     p_id \<in> channel_ports c)"
      using a0 unfolding Invariant_def pre_ports_in_unique_valid_channel_def
      by auto
    have p6:" \<forall>c_id c. (channels (communication_' x)) c_id = Some c \<longrightarrow> 
              (channel_get_c_id c = c_id \<and> 
               channel_valid_ports c \<and>                
               (\<forall>p_id\<in>(channel_ports c). \<exists>p. (ports (communication_' x)) p_id = Some p) \<and>
               port_sour (the ((ports (communication_' x)) (channel_get_source c))) \<and>
               (\<forall>p_id\<in>(channel_get_dest c).  port_dest (the ((ports (communication_' x)) p_id))) \<and>
               (channel_sampling c \<longrightarrow> 
                  (\<forall>p_id\<in>(channel_ports c). 
                    port_sampling (the ((ports (communication_' x)) p_id) )))  \<and>     
               (channel_queuing c \<longrightarrow> 
                  (\<forall>p_id\<in>(channel_ports c). 
                    port_queuing (the ((ports (communication_' x)) p_id) ))))"
     using a0 unfolding Invariant_def pre_channel_def by auto
   show ?thesis 
   proof
   { fix p_id p
     assume "ports (communication_' x') p_id = Some p"
     then have p_id:"port_get_id p = p_id \<and>
           (\<exists>!c_id.
             \<exists>c. channels (communication_' x) c_id = Some c \<and>
                 p_id \<in> channel_ports c)" using p5 p1 by fastforce     
     then obtain c_id c'' where
        only_one:"channels (communication_' x) c_id = Some c'' \<and>
                 p_id \<in> channel_ports c'' \<and>
                (\<forall>c_id'. (\<exists>c. channels (communication_' x) c_id' = Some c \<and>
                 p_id \<in> channel_ports c) \<longrightarrow> c_id'=c_id)"
        by blast    
     then have "(\<exists>!c_id.
                  \<exists>c. channels (communication_' x') c_id = Some c \<and>
                      p_id \<in> channel_ports c)"       
      proof(cases "c=c''")
        case True 
        thus "(\<exists>!c_id. \<exists>c. channels (communication_' x') c_id = Some c \<and>
                p_id \<in> channel_ports c)"
         using only_one p4 p2 by (metis a2 ch_id_c') 
      next
        case False          
        thus "(\<exists>!c_id. \<exists>c. channels (communication_' x') c_id = Some c \<and>
                p_id \<in> channel_ports c)"
           using p2 only_one p4
        proof -
          { fix cc :: "nat \<Rightarrow> channel" and nn :: "nat \<Rightarrow> nat"
            have "p_id \<notin> channel_ports c' \<and> c_id \<noteq> ch_id"
              by (metis (no_types) False a2 only_one option.sel p4)
            moreover
            { assume "c' \<noteq> cc c_id \<and> c_id \<noteq> ch_id"
              moreover
              { assume "Some (cc c_id) \<noteq> channels (communication_' x') (nn c_id) \<and> c_id \<noteq> ch_id"
                then have "\<exists>n. (\<exists>c. Some c = channels (communication_' x') n \<and> p_id \<in> channel_ports c) \<and> ((Some (cc n) \<noteq> channels (communication_' x') (nn n) \<or> p_id \<notin> channel_ports (cc n)) \<or> nn n = n)"
                  by (metis (no_types) only_one p2) }
              ultimately have "p_id \<notin> channel_ports (cc c_id) \<and> c_id \<noteq> ch_id \<or> (\<exists>n. (\<exists>c. Some c = channels (communication_' x') n \<and> p_id \<in> channel_ports c) \<and> ((Some (cc n) \<noteq> channels (communication_' x') (nn n) \<or> p_id \<notin> channel_ports (cc n)) \<or> nn n = n))"
                by (metis ch_id_c' only_one option.sel p2) }
            ultimately have "\<exists>n. (\<exists>c. Some c = channels (communication_' x') n \<and> p_id \<in> channel_ports c) \<and> ((Some (cc n) \<noteq> channels (communication_' x') (nn n) \<or> p_id \<notin> channel_ports (cc n)) \<or> nn n = n)"
              by (metis only_one p2) }
          then show ?thesis
            by (metis (no_types))
        qed            
      qed 
      then have "port_get_id p = p_id \<and>
            (\<exists>!c_id. \<exists>c. channels (communication_' x') c_id = Some c \<and>
                p_id \<in> channel_ports c)"
      using p_id by fastforce
   }
    then show 
    "x' \<in> pre_ports_in_unique_valid_channel"      
    unfolding pre_ports_in_unique_valid_channel_def
    by auto
next
   {
    fix c_id c''
    assume c_id_c:"channels (communication_' x') c_id = Some c''"
    
    then have "channel_get_c_id c'' = c_id \<and>
              channel_valid_ports c'' \<and>
              (\<forall>p_id\<in>channel_ports c''. \<exists>p. ports (communication_' x') p_id = Some p) \<and>
              port_sour (the (ports (communication_' x') (channel_get_source c''))) \<and>
              (\<forall>p_id\<in>channel_get_dest c''.
                  port_dest (the (ports (communication_' x') p_id))) \<and>
              (channel_sampling c'' \<longrightarrow>
               (\<forall>p_id\<in>channel_ports c''.
                   port_sampling (the (ports (communication_' x') p_id)))) \<and>
              (channel_queuing c'' \<longrightarrow>
               (\<forall>p_id\<in>channel_ports c''.
                   port_queuing (the (ports (communication_' x') p_id))))" 
     proof (cases "c_id=ch_id")
       case True 
       then have "channel_get_c_id c'' = c_id "
         using True p4 a2 ch_id_c' p6 c_id_c by force
       moreover have "channel_valid_ports c''"
         using True p4 a2 ch_id_c' p6 c_id_c by force
       moreover have "(\<forall>p_id\<in>channel_ports c''.
        \<exists>p. ports (communication_' x') p_id = Some p)"
         using True p4 a2 ch_id_c' p6 c_id_c p1 by auto
       moreover have "port_sour
                  (the (ports (communication_' x')
                     (channel_get_source c'')))"
         using True p1 p4 a2 ch_id_c' p6 c_id_c by fastforce
       moreover have "(\<forall>p_id\<in>channel_get_dest c''.
        port_dest
         (the (ports (communication_' x') p_id)))"
         using True p1 p4 a2 ch_id_c' p6 c_id_c by force
       moreover have "(channel_sampling c'' \<longrightarrow>
         (\<forall>p_id\<in>channel_ports c''.
          port_sampling
          (the (ports (communication_' x') p_id))))"
         using True p1 p4 a2 ch_id_c' p6 c_id_c by force
       moreover have "(channel_queuing c \<longrightarrow>
        (\<forall>p_id\<in>channel_ports c.
            port_queuing
             (the (ports (communication_' x) p_id))))"
         using True p1 p4 a2 ch_id_c' p6 c_id_c by force
       ultimately show ?thesis 
         using True ch_id_c' c_id_c p1 p4 by auto
     next
       case False thus ?thesis 
         using p1 p2 p6 c_id_c by fastforce
     qed     
   }
   then show "x' \<in> pre_channel"
   unfolding pre_channel_def by auto
  qed  
qed
 
lemma  update_same_queue:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  evnt (locals_' x ! i) = op_type \<Longrightarrow>  
  ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow>  
  port_queuing p \<Longrightarrow>
  (channels (communication_' x) ch_id) = Some c \<Longrightarrow> 
  ch_id = port_id_channel (communication_' x)  (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>
  (x,x',ch_id) \<in> preserves_comm_constr \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>                                 
      channel_messages ch_id (communication_' x) (locals_' x) op_type + {# mess #}  =
              channel_messages ch_id (communication_' x') (locals_' x') op_type
"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = op_type" and
       a3: "ports (communication_' x) (pt (locals_' x ! i)) = Some p" and
       a4: "port_queuing p" and
       a5: "(channels (communication_' x) ch_id) = Some c" and
       a6: "ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))" and
       a7: "aux_msg (locals_' x ! i) = None" and
       a8: " (x,x',ch_id) \<in> preserves_comm_constr" and
       a9:  " (x,x',i) \<in> preserves_locals_constr" and
       a10: "aux_msg ((locals_' x')!i) = Some mess"         
  then have pre_x:"x \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel)"
    unfolding Invariant_def by auto
  have pre_x':"x' \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel)"
    using chan_port_inv_mod[OF pre_x a8 a5]   by fastforce
  obtain c' where chan_c':"(channels (communication_' x') ch_id) = Some c'" 
    using preserves_comm_D1[OF a5 a8] by auto  
  have other_locals_eq:"\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x ! j) = (locals_' x' ! j)"
  using preserves_locals_D2[OF a9]  by fastforce
  have other_ch_eq:"\<forall>ch_id'. ch_id\<noteq>ch_id' \<longrightarrow> (channels (communication_' x')) ch_id' =
                                  (channels (communication_' x)) ch_id'"
  using preserves_comm_D3[OF a5 a8] by auto
  have x'_x_pres:"(x',x,ch_id) \<in> preserves_comm_constr"
    using preserv_comm_sim a8  by auto

  have i_not_set:"i\<notin>(set_messages ch_id (communication_' x) (locals_' x) op_type)" 
    unfolding set_messages_def using a7 by auto
  
  have "channel_messages ch_id (communication_' x) (locals_' x) op_type + {# mess #} =
         channel_messages ch_id (communication_' x') (locals_' x') op_type"    
  proof -
    have finite:"finite (set_messages ch_id (communication_' x) (locals_' x) op_type)"
      unfolding set_messages_def using finite_set_msg by fastforce
    have "(set_messages ch_id (communication_' x') (locals_' x') op_type) =
          (set_messages ch_id (communication_' x) (locals_' x) op_type) \<union> {i}"
    proof
      { fix i'
        assume "i' \<in> set_messages ch_id (communication_' x') (locals_' x') op_type"
        then have i_set: "(i'<length (locals_' x')) \<and> evnt ((locals_' x')!i') = op_type \<and> 
                    port_id_channel  (communication_' x') (pt ((locals_' x')!i')) =  ch_id \<and> 
                    pt ((locals_' x')!i') \<in> channel_ports (the ((channels  (communication_' x')) ch_id)) \<and>
                    (\<exists>m. (aux_msg ((locals_' x')!i')) = Some m)"
          unfolding set_messages_def by auto
        then have "i' \<in> set_messages ch_id (communication_' x) (locals_' x) op_type \<union> {i}"
        proof (cases "i'=i")
          case True thus ?thesis by auto            
        next
          case False 
            then have "i' < length (locals_' x)"
              using preserves_locals_D1[OF a9] i_set by auto             
            moreover have "evnt (locals_' x ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x ! i') = Some m)"
              using preserves_locals_D2[OF a9] i_set False by auto
            moreover have 
            "pt (locals_' x ! i')
              \<in> channel_ports (the (channels (communication_' x) ch_id))"
            proof -
              obtain cc :: channel where
                "channels (communication_' x') ch_id = Some cc"
                by (meson \<open>\<And>thesis. (\<And>c'. channels (communication_' x') ch_id = Some c' \<Longrightarrow> thesis) \<Longrightarrow> thesis\<close>)
              then show ?thesis
                by (metis (no_types) False preserves_comm_D1' a5 a8 i_set option.sel other_locals_eq)
            qed               
            moreover have "port_id_channel (communication_' x) (pt ((locals_' x)!i')) = ch_id" 
            proof - 
              have "ports (communication_' x') = ports (communication_' x)"
                using preserves_comm_D2[OF a5 a8]  by auto
              have "(pt (locals_' x ! i')) = (pt (locals_' x' ! i'))" 
                using preserves_locals_D2[OF a9] False by auto
              moreover have "\<exists>p. ports (communication_' x') (pt (locals_' x' ! i'))  = Some p"
                using chan_c' i_set  pre_x' unfolding pre_channel_def
                by fastforce                         
              ultimately show ?thesis 
                using x'_x_pres i_set preserves_port_id_channel[OF pre_x'] 
                by fastforce
            qed              
            ultimately show ?thesis using i_set a8 
             unfolding set_messages_def  
             by force 
        qed         
      }thus  " set_messages ch_id (communication_' x') (locals_' x') op_type
             \<subseteq> set_messages ch_id (communication_' x) (locals_' x) op_type \<union> {i}"
      by auto
    next
      { fix i'
        assume i_in_messages:"i' \<in> set_messages ch_id (communication_' x) (locals_' x) op_type \<union> {i}"         
        then have "i' \<in> set_messages ch_id (communication_' x') (locals_' x') op_type"
        proof (cases "i'=i")
           case True 
           have aux_msg_eq:"\<forall>i\<in>(set_messages ch_id (communication_' x) (locals_' x) op_type).
             aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)"
             using other_locals_eq i_not_set by fastforce
           have eq_port_id_ch:"ch_id = port_id_channel (communication_' x') (pt (locals_' x' ! i))"
             using  preserves_port_id_channel[OF pre_x a3 a6 a8] 
             preserves_locals_D3[OF a9]
             by fastforce
           have "pt (locals_' x' ! i)
             \<in> channel_ports (the (channels (communication_' x') ch_id))"
             using a3 pre_x' unfolding pre_ports_in_unique_valid_channel_def        
           by (metis (no_types, lifting) port_id_channel_p_id preserves_comm_D1' 
             preserves_locals_D3 a6 a8 a9 chan_c' option.sel pre_x)    
           then show i_set_mess_x':"i'\<in>(set_messages ch_id (communication_' x') (locals_' x') op_type)" 
             unfolding set_messages_def 
           using  True preserves_locals_D1[OF a9] preserves_locals_D3[OF a9] a8 a0 a2 a10 eq_port_id_ch 
             by auto  
        next
           case False 
            then have i_set: "(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = op_type \<and> 
                    port_id_channel  (communication_' x) (pt ((locals_' x)!i')) =  ch_id \<and> 
                    pt ((locals_' x)!i') \<in> channel_ports (the ((channels  (communication_' x)) ch_id)) \<and>
                    (\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
            using i_in_messages unfolding set_messages_def by auto
            then have "i' < length (locals_' x')"
              using preserves_locals_D1[OF a9] i_set by auto             
            moreover have "evnt (locals_' x' ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x' ! i') = Some m)"
              using preserves_locals_D2[OF a9] i_set False by auto
            moreover have 
            "pt (locals_' x' ! i')
              \<in> channel_ports (the (channels (communication_' x') ch_id))"
            proof -
              obtain cc :: channel where
                "channels (communication_' x') ch_id = Some cc"
                by (meson \<open>\<And>thesis. (\<And>c'. channels (communication_' x') ch_id = Some c' \<Longrightarrow> thesis) \<Longrightarrow> thesis\<close>)
              then show ?thesis
                by (metis (no_types) False preserves_comm_D1' a5 a8 i_set option.sel other_locals_eq)
            qed               
            moreover have "port_id_channel (communication_' x') (pt ((locals_' x')!i')) = ch_id" 
            proof - 
              have "ports (communication_' x) = ports (communication_' x')"
                using preserves_comm_D2[OF a5 a8]  by auto
              have "(pt (locals_' x' ! i')) = (pt (locals_' x ! i'))" 
                using preserves_locals_D2[OF a9] False by auto
              moreover have "\<exists>p. ports (communication_' x) (pt (locals_' x ! i'))  = Some p"
                using a5 i_set  pre_x unfolding pre_channel_def
                by fastforce                         
              ultimately show ?thesis 
                using a8 i_set preserves_port_id_channel[OF pre_x] 
                by fastforce
            qed              
            ultimately show ?thesis using i_set a8 
             unfolding set_messages_def  
             by force
        qed         
      }thus  "set_messages ch_id (communication_' x) (locals_' x) op_type \<union> {i}
             \<subseteq>  set_messages ch_id (communication_' x') (locals_' x') op_type"
      by auto
    qed 
    then have "(set_messages ch_id (communication_' x') (locals_' x') op_type) =
               insert i  (set_messages ch_id (communication_' x) (locals_' x) op_type)"
     by fastforce
    then have 
       "(Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#}) 
          (set_messages ch_id (communication_' x') (locals_' x') op_type)=         
        (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#}) 
          (insert i  (set_messages ch_id (communication_' x) (locals_' x) op_type))"
       by auto
    also have "(Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#}) 
          (insert i  (set_messages ch_id (communication_' x) (locals_' x) op_type)) = 
       (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#} 
             (set_messages ch_id (communication_' x) (locals_' x) op_type))  
          + {#the (aux_msg ((locals_' x') ! i))#}" 
      using com.fold_insert finite i_not_set by auto
    also have "(Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#} 
             (set_messages ch_id (communication_' x) (locals_' x) op_type))  
          + {#the (aux_msg ((locals_' x') ! i))#} = 
           (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x ! i))#}) {#} 
             (set_messages ch_id (communication_' x) (locals_' x) op_type))  
          + {#the (aux_msg ((locals_' x') ! i))#}"   
    using eq_locals_eq_set[OF other_locals_eq i_not_set finite] by auto   
    finally show ?thesis  
      unfolding  channel_messages_def
      using  a0 a10 by auto      
    qed
   thus ?thesis by auto
qed

lemma  update_dif_queue:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  evnt (locals_' x ! i) = ev \<Longrightarrow>
  op_type \<noteq> ev \<Longrightarrow>
  ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow>  
  port_queuing p \<Longrightarrow>
  (channels (communication_' x) ch_id) = Some c \<Longrightarrow> 
  ch_id = port_id_channel (communication_' x)  (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>
  (x,x',ch_id) \<in> preserves_comm_constr \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>                                    
      channel_messages ch_id (communication_' x) (locals_' x) op_type =
      channel_messages ch_id (communication_' x') (locals_' x') op_type  
"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = ev" and
       a3: "ports (communication_' x) (pt (locals_' x ! i)) = Some p" and
       a4: "port_queuing p" and
       a5: "(channels (communication_' x) ch_id) = Some c" and
       a6: "ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))" and
       a7: "aux_msg (locals_' x ! i) = None" and
       a8: " (x,x',ch_id) \<in> preserves_comm_constr" and
       a9:  " (x,x',i) \<in> preserves_locals_constr" and
       a10: "aux_msg ((locals_' x')!i) = Some mess" and
       a11: "op_type \<noteq> ev"
  then have pre_x:"x \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel)"
    unfolding Invariant_def by auto
  have pre_x':"x' \<in> (pre_ports_in_unique_valid_channel \<inter> pre_channel)"
    using chan_port_inv_mod[OF pre_x a8 a5]   by fastforce
  obtain c' where chan_c':"(channels (communication_' x') ch_id) = Some c'" 
    using preserves_comm_D1[OF a5 a8] by auto  
  have other_locals_eq:"\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x ! j) = (locals_' x' ! j)"
  using preserves_locals_D2[OF a9]  by fastforce
  have other_ch_eq:"\<forall>ch_id'. ch_id\<noteq>ch_id' \<longrightarrow> (channels (communication_' x')) ch_id' =
                                  (channels (communication_' x)) ch_id'"
  using preserves_comm_D3[OF a5 a8] by auto
  have x'_x_pres:"(x',x,ch_id) \<in> preserves_comm_constr"
    using preserv_comm_sim a8 by auto

  have i_not_set:"i\<notin>(set_messages ch_id (communication_' x) (locals_' x) op_type)" 
    unfolding set_messages_def using a7 by auto
  
  have "channel_messages ch_id (communication_' x) (locals_' x) op_type =
        channel_messages ch_id (communication_' x') (locals_' x') op_type"    
  proof -
    have finite:"finite (set_messages ch_id (communication_' x) (locals_' x) op_type)"
      unfolding set_messages_def using finite_set_msg by fastforce
    have "(set_messages ch_id (communication_' x') (locals_' x') op_type) =
          (set_messages ch_id (communication_' x) (locals_' x) op_type)"
    proof
      { fix i'
        assume "i' \<in> set_messages ch_id (communication_' x') (locals_' x') op_type"
        then have i_set: "(i'<length (locals_' x')) \<and> evnt ((locals_' x')!i') = op_type \<and> 
                    port_id_channel  (communication_' x') (pt ((locals_' x')!i')) =  ch_id \<and> 
                    pt ((locals_' x')!i') \<in> channel_ports (the ((channels  (communication_' x')) ch_id)) \<and>
                    (\<exists>m. (aux_msg ((locals_' x')!i')) = Some m)"
          unfolding set_messages_def by auto
        then have "i' \<in> set_messages ch_id (communication_' x) (locals_' x) op_type"
        proof (cases "i'=i")
          case True thus ?thesis using i_set
            using Evnt.distinct(1) preserves_locals_D3 
                  a2 a9 a11 by fastforce            
        next
          case False 
            then have "i' < length (locals_' x)"
              using preserves_locals_D1[OF a9] i_set by auto             
            moreover have "evnt (locals_' x ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x ! i') = Some m)"
              using preserves_locals_D2[OF a9] i_set False by auto
            moreover have 
            "pt (locals_' x ! i')
              \<in> channel_ports (the (channels (communication_' x) ch_id))"
            proof -
              obtain cc :: channel where
                "channels (communication_' x') ch_id = Some cc"
                by (meson \<open>\<And>thesis. (\<And>c'. channels (communication_' x') ch_id = Some c' \<Longrightarrow> thesis) \<Longrightarrow> thesis\<close>)
              then show ?thesis
                by (metis (no_types) False preserves_comm_D1' a5 a8 i_set option.sel other_locals_eq)
            qed               
            moreover have "port_id_channel (communication_' x) (pt ((locals_' x)!i')) = ch_id" 
            proof - 
              have "ports (communication_' x') = ports (communication_' x)"
                using preserves_comm_D2[OF a5 a8]  by auto
              have "(pt (locals_' x ! i')) = (pt (locals_' x' ! i'))" 
                using preserves_locals_D2[OF a9] False by auto
              moreover have "\<exists>p. ports (communication_' x') (pt (locals_' x' ! i'))  = Some p"
                using i_set  pre_x' pid_channels_ports_def[OF chan_c'] 
                 by auto       
              ultimately show ?thesis 
                using x'_x_pres i_set preserves_port_id_channel[OF pre_x'] 
                by fastforce
            qed              
            ultimately show ?thesis using i_set a8 
             unfolding set_messages_def  
             by force 
        qed         
      }thus  " set_messages ch_id (communication_' x') (locals_' x') op_type
             \<subseteq> set_messages ch_id (communication_' x) (locals_' x) op_type"
      by auto
    next
      { fix i'
        assume i_in_messages:"i' \<in> set_messages ch_id (communication_' x) (locals_' x) op_type"         
        then have "i' \<in> set_messages ch_id (communication_' x') (locals_' x') op_type"
        proof (cases "i'=i")
           case True thus ?thesis
             using Evnt.distinct(1) a2 a11 i_in_messages pred_ind_def set_messages_cond 
              by auto  
        next
           case False 
            then have i_set: "(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = op_type \<and> 
                    port_id_channel  (communication_' x) (pt ((locals_' x)!i')) =  ch_id \<and> 
                    pt ((locals_' x)!i') \<in> channel_ports (the ((channels  (communication_' x)) ch_id)) \<and>
                    (\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
            using i_in_messages unfolding set_messages_def by auto
            then have "i' < length (locals_' x')"
              using preserves_locals_D1[OF a9] i_set by auto             
            moreover have "evnt (locals_' x' ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x' ! i') = Some m)"
              using preserves_locals_D2[OF a9] i_set False by auto
            moreover have 
            "pt (locals_' x' ! i')
              \<in> channel_ports (the (channels (communication_' x') ch_id))"
            proof -
              obtain cc :: channel where
                "channels (communication_' x') ch_id = Some cc"
                by (meson \<open>\<And>thesis. (\<And>c'. channels (communication_' x') ch_id = Some c' \<Longrightarrow> thesis) \<Longrightarrow> thesis\<close>)
              then show ?thesis
                by (metis (no_types) False  preserves_comm_D1' a5 a8 i_set option.sel other_locals_eq)
            qed               
            moreover have "port_id_channel (communication_' x') (pt ((locals_' x')!i')) = ch_id" 
            proof - 
              have "ports (communication_' x) = ports (communication_' x')"
                using preserves_comm_D2[OF a5 a8]  by auto
              have "(pt (locals_' x' ! i')) = (pt (locals_' x ! i'))" 
                using preserves_locals_D2[OF a9] False by auto
              moreover have "\<exists>p. ports (communication_' x) (pt (locals_' x ! i'))  = Some p"
                using a5 i_set  pre_x unfolding pre_channel_def
                by fastforce                         
              ultimately show ?thesis 
                using a8 i_set preserves_port_id_channel[OF pre_x] 
                by fastforce
            qed              
            ultimately show ?thesis using i_set a8 
             unfolding set_messages_def  
             by force
        qed         
      }thus  "set_messages ch_id (communication_' x) (locals_' x) op_type
             \<subseteq>  set_messages ch_id (communication_' x') (locals_' x') op_type"
      by auto
    qed 
    then have eq_set:"(set_messages ch_id (communication_' x') (locals_' x') op_type) =
               (set_messages ch_id (communication_' x) (locals_' x) op_type)"
     by fastforce
    have not_i:"i\<notin> (set_messages ch_id (communication_' x) (locals_' x) op_type)" 
          unfolding set_messages_def using  preserves_locals_D3 a2 a9 a11 by force    
    show ?thesis unfolding  channel_messages_def
      using  eq_set eq_locals_eq_set[OF other_locals_eq not_i finite]
      by fastforce
    qed thus ?thesis by auto
qed 

lemma not_ch_id_eq_channel:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow> 
  ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow>  
  (channels (communication_' x') ch) = Some c \<Longrightarrow> 
  (channels (communication_' x) ch) = (channels (communication_' x') ch) \<Longrightarrow>
  ch \<noteq> ch_id \<Longrightarrow>
  ch_id = port_id_channel (communication_' x)  (pt (locals_' x ! i)) \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  (x,x',ch_id) \<in> preserves_comm_constr \<Longrightarrow>
       channel_messages ch (communication_' x') (locals_' x') ev =
       channel_messages ch (communication_' x) (locals_' x) ev
  "
proof -
  assume a0:"i<length (locals_' x)" and
         a1:"x\<in> Invariant B" and
         a2:" ports (communication_' x) (pt (locals_' x ! i)) = Some p" and
         a3:"(channels (communication_' x') ch) = Some c" and
         a4:"(channels (communication_' x) ch) = (channels (communication_' x') ch)" and
         a5:"ch \<noteq> ch_id" and
         a6:"ch_id = port_id_channel (communication_' x)  (pt (locals_' x ! i))" and        
         a7:"(x,x',i) \<in> preserves_locals_constr" and
         a8:"(x,x',ch_id) \<in> preserves_comm_constr"
 then have a7':"(x',x,i) \<in> preserves_locals_constr" using preserv_locals_sim
   by auto
 then have a8':"(x',x,ch_id) \<in> preserves_comm_constr" 
  using a8 preserv_comm_sim by auto
 have other_locals_eq:"\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x ! j) = (locals_' x' ! j)"
  using preserves_locals_D2[OF a7]  by fastforce
 have not_i:"i\<notin>set_messages ch (communication_' x) (locals_' x) ev"
 proof
   assume set:"i\<in>set_messages ch (communication_' x) (locals_' x) ev"     
   have i_set:"(i<length (locals_' x)) \<and> evnt ((locals_' x)!i) = ev \<and> 
        port_id_channel (communication_' x) (pt ((locals_' x)!i)) =  ch \<and> 
        pt ((locals_' x)!i) \<in> 
          channel_ports (the ((channels (communication_' x)) ch)) \<and>
       (\<exists>m. (aux_msg ((locals_' x)!i)) = Some m)"
     using set unfolding set_messages_def by fastforce  
   
   have same_pt:"pt (locals_' x ! i) =pt (locals_' x' ! i)"
     using i_set a7' preserves_locals_D3 
     by metis
   then have "ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))"
      using a1 a2 a6 a8  preserves_port_id_channel same_pt
      unfolding Invariant_def by blast 
     then show "False" using i_set a5 by auto
 qed
 have finite:"finite (set_messages ch (communication_' x) (locals_' x) ev)"
      unfolding set_messages_def using finite_set_msg by fastforce
 have "set_messages ch (communication_' x') (locals_' x') ev =
       set_messages ch (communication_' x) (locals_' x) ev"
 proof
    {fix i'           
     assume set:"i'\<in>set_messages ch (communication_' x') (locals_' x') ev"     
     have i_set:"(i'<length (locals_' x')) \<and> evnt ((locals_' x')!i') = ev \<and> 
        port_id_channel (communication_' x') (pt ((locals_' x')!i')) =  ch \<and> 
        pt ((locals_' x')!i') \<in> 
          channel_ports (the ((channels (communication_' x')) ch)) \<and>
       (\<exists>m. (aux_msg ((locals_' x')!i')) = Some m)"
     using set unfolding set_messages_def by auto     
     then have same_pt:"pt (locals_' x ! i') =pt (locals_' x' ! i')"
       using i_set a7' preserves_locals_D3 preserves_locals_D2
      by metis
     have not_eq:"i\<noteq>i'" 
     proof
       assume eq:"i=i'"
       then have "ch_id = port_id_channel (communication_' x') (pt (locals_' x ! i'))"
         using a1 a2 a6 a8  preserves_port_id_channel same_pt
         unfolding Invariant_def by blast
       then have "ch_id = port_id_channel (communication_' x') (pt (locals_' x' ! i'))"
         using eq same_pt by auto
       then show "False" using i_set eq a5 by auto
     qed
     have "pt ((locals_' x)!i') \<in> 
          channel_ports (the ((channels (communication_' x)) ch))"
     proof -
        have "channel_ports (the ((channels (communication_' x)) ch)) =
              channel_ports (the ((channels (communication_' x')) ch))"
        using a3 a4 by auto
        thus ?thesis using i_set a7' preserves_locals_D3 preserves_locals_D2
          by metis
     qed
     moreover have "i'<length (locals_' x)" 
       using i_set a7' preserves_locals_D1 by fastforce   
     moreover have "(\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
       using not_eq preserves_locals_D2 a7 i_set by fastforce
     moreover have "evnt ((locals_' x)!i') = ev"
       using not_eq preserves_locals_D2 a7 i_set by fastforce
     moreover have "port_id_channel (communication_' x) (pt ((locals_' x)!i')) =  ch"
       using preserves_port_id_channel' a1 a8' unfolding Invariant_def
       using not_eq  a8 a8 a5 i_set  same_pt
     by (metis (no_types) Int_iff  pid_channels_ports_def a2 a3 a4 a6) 
       
     ultimately have "i'\<in>set_messages ch (communication_' x) (locals_' x) ev"
      unfolding set_messages_def by fastforce
    } 
    thus "set_messages ch (communication_' x') (locals_' x') ev
          \<subseteq> set_messages ch (communication_' x) (locals_' x) ev" by auto
 next
    {fix i'
     assume set:"i'\<in>set_messages ch (communication_' x) (locals_' x) ev"     
     have i_set:"(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = ev \<and> 
        port_id_channel (communication_' x) (pt ((locals_' x)!i')) =  ch \<and> 
        pt ((locals_' x)!i') \<in> 
          channel_ports (the ((channels (communication_' x)) ch)) \<and>
       (\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
     using set unfolding set_messages_def by auto     
     then have same_pt:"pt (locals_' x' ! i') =pt (locals_' x ! i')"
       using i_set a7' preserves_locals_D3 preserves_locals_D2
      by metis
     have not_eq:"i\<noteq>i'" using not_i set by auto
     have "pt ((locals_' x')!i') \<in> 
          channel_ports (the ((channels (communication_' x')) ch))"
     proof -
        have "channel_ports (the ((channels (communication_' x)) ch)) =
              channel_ports (the ((channels (communication_' x')) ch))"
        using a3 a4 by auto
        thus ?thesis using i_set a7' preserves_locals_D3 preserves_locals_D2
          by metis
     qed
     moreover have "i'<length (locals_' x')" 
       using i_set a7' preserves_locals_D1 by fastforce   
     moreover have "(\<exists>m. (aux_msg ((locals_' x')!i')) = Some m)"
       using not_eq preserves_locals_D2 a7 i_set by fastforce
     moreover have "evnt ((locals_' x')!i') = ev"
       using not_eq preserves_locals_D2 a7 i_set by fastforce
     moreover have "port_id_channel (communication_' x') (pt ((locals_' x')!i')) =  ch"
       using preserves_port_id_channel' a1 a8' unfolding Invariant_def
       using not_eq  a8  a5 i_set  same_pt
     by (metis (no_types) Int_iff  pid_channels_ports_def a2 a3 a4 a6)        
     ultimately have "i'\<in>set_messages ch (communication_' x') (locals_' x') ev"
      unfolding set_messages_def by fastforce  
    } 
    thus "set_messages ch (communication_' x) (locals_' x) ev
          \<subseteq> set_messages ch (communication_' x') (locals_' x') ev" by auto
 qed
 then show ?thesis unfolding channel_messages_def 
   using eq_locals_eq_set[OF other_locals_eq not_i finite]
 by fastforce
qed

lemma channel_spec_not_ch_id:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow> 
  ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow>  
  (channels (communication_' x') ch) = Some c \<Longrightarrow> 
  (channels (communication_' x) ch) = (channels (communication_' x') ch) \<Longrightarrow>
  ch \<noteq> ch_id \<Longrightarrow>
  ch_id = port_id_channel (communication_' x)  (pt (locals_' x ! i)) \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  (x,x',ch_id) \<in> preserves_comm_constr \<Longrightarrow>
  channel_get_messages c =
    B ch + channel_sent_messages ch (communication_' x') (locals_' x') -
    channel_received_messages ch (communication_' x') (locals_' x') \<and>
    channel_received_messages ch (communication_' x') (locals_' x') \<subseteq>#
    B ch + channel_sent_messages ch (communication_' x') (locals_' x') \<and>
    size (channel_get_messages c) \<le> channel_get_max_bufsize c"
proof -
  assume a0:"i<length (locals_' x)" and
         a1:"x\<in> Invariant B" and
         a2:" ports (communication_' x) (pt (locals_' x ! i)) = Some p" and
         a3:"(channels (communication_' x') ch) = Some c" and
         a4:"(channels (communication_' x) ch) = (channels (communication_' x') ch)" and
         a5:"ch \<noteq> ch_id" and
         a6:"ch_id = port_id_channel (communication_' x)  (pt (locals_' x ! i))" and        
         a7:"(x,x',i) \<in> preserves_locals_constr" and
         a8:"(x,x',ch_id) \<in> preserves_comm_constr"
  then have rec_eq:"channel_received_messages ch (communication_' x') (locals_' x') =
       channel_received_messages ch (communication_' x) (locals_' x)"
    using not_ch_id_eq_channel unfolding channel_received_messages_def by fastforce
  also have sen_eq:"channel_sent_messages ch (communication_' x') (locals_' x') =
       channel_sent_messages ch (communication_' x) (locals_' x)"
    using not_ch_id_eq_channel a0 a1 a2 a3 a4 a5 a6 a7 a8 
    unfolding channel_sent_messages_def by fastforce
  ultimately have "channel_get_messages c =
       B ch + channel_sent_messages ch (communication_' x') (locals_' x') -
          channel_received_messages ch (communication_' x') (locals_' x')"
  using a1 a3 a4 unfolding Invariant_def channel_spec_def by fastforce
  moreover have "channel_received_messages ch (communication_' x') (locals_' x') \<subseteq>#
             B ch + channel_sent_messages ch (communication_' x') (locals_' x')" 
      using a1 a3 a4 rec_eq sen_eq 
      unfolding Invariant_def channel_spec_def by fastforce
  moreover have "size (channel_get_messages c) \<le> channel_get_max_bufsize c"
      using a1 a3 a4 rec_eq sen_eq 
      unfolding Invariant_def channel_spec_def by fastforce
  ultimately show ?thesis by auto
qed

lemma send_channel_spec:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  evnt (locals_' x ! i) = Send_Message_Q \<Longrightarrow>
  ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow>  
  port_queuing p \<Longrightarrow>
  (channels (communication_' x) ch_id) = Some c \<Longrightarrow> 
  ch_id = port_id_channel (communication_' x)  (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>
  (x,x',ch_id) \<in> preserves_comm_constr \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>
  \<not> port_full (pt (locals_' x ! i)) (communication_' x) \<Longrightarrow>
  channels (communication_' x') ch_id = Some (channel_insert_messages c mess) \<Longrightarrow> 
   x'\<in>(channel_spec B)"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = Send_Message_Q" and
       a3: "ports (communication_' x) (pt (locals_' x ! i)) = Some p" and
       a4: "port_queuing p" and
       a5: "(channels (communication_' x) ch_id) = Some c" and
       a6: "ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))" and
       a7: "aux_msg (locals_' x ! i) = None" and
       a8: " (x,x',ch_id) \<in> preserves_comm_constr" and
       a9:  " (x,x',i) \<in> preserves_locals_constr" and
       a10: "aux_msg ((locals_' x')!i) = Some mess" and
       a11: "channels (communication_' x') ch_id = Some (channel_insert_messages c mess)" and
       a12: "\<not> port_full (pt (locals_' x ! i)) (communication_' x)"
{ fix ch c1
  assume ass:"channels (communication_' x') ch = Some c1"
  have  "channel_get_messages c1 =
              B ch + channel_sent_messages ch (communication_' x') (locals_' x') -
              channel_received_messages ch (communication_' x') (locals_' x') \<and>
              channel_received_messages ch (communication_' x') (locals_' x') \<subseteq>#
              B ch + channel_sent_messages ch (communication_' x') (locals_' x') \<and>
              size (channel_get_messages c1) \<le> channel_get_max_bufsize c1" 
  proof (cases "ch = ch_id")
    case True
      have c1:"c1 =  (channel_insert_messages c mess)" 
        using ass True a11 by auto
      have q:"channel_queuing c" 
       using a1 a5 a3 a4 unfolding Invariant_def pre_ports_in_unique_valid_channel_def
      proof -
        assume "x \<in> pre_length_locals \<inter> \<lbrace>\<forall>p_id p. ports \<acute>communication p_id = Some p \<longrightarrow> port_get_id p = p_id \<and> (\<exists>!c_id. \<exists>c. channels \<acute>communication c_id = Some c \<and> p_id \<in> channel_ports c)\<rbrace> \<inter> pre_channel \<inter> channel_spec B"
        then have "x \<in> pre_ports_in_unique_valid_channel \<inter> pre_channel"
          by (simp add:  pre_ports_in_unique_valid_channel_def)
        then show ?thesis
          by (metis (no_types)  p_id_q_ch_id_q a3 a4 a5 a6 option.sel)
      qed
      have included:"channel_received_messages ch_id (communication_' x) (locals_' x) \<subseteq>#
            B ch_id + 
                 channel_sent_messages ch_id (communication_' x) (locals_' x)"
      using a1 a5 unfolding Invariant_def channel_spec_def by auto
      then have "channel_get_messages (channel_insert_messages c mess) = 
                 (channel_get_messages c) + {# mess #} 
                 " using q
      using insert_message by fastforce  
      also have "(channel_get_messages c) = 
                 B ch_id + 
                 channel_sent_messages ch_id (communication_' x) (locals_' x) -
                 channel_received_messages ch_id (communication_' x) (locals_' x)"
      using a1 a5 unfolding Invariant_def channel_spec_def
        by fastforce
      finally have "channel_get_messages (channel_insert_messages c mess) =
      B ch_id + channel_sent_messages ch_id (communication_' x) (locals_' x) -
      channel_received_messages ch_id (communication_' x) (locals_' x) +
      {#mess#}" by auto
      also have " B ch_id + channel_sent_messages ch_id (communication_' x) (locals_' x) -
                  channel_received_messages ch_id (communication_' x) (locals_' x) +
                  {#mess#} =
                 B ch_id + channel_sent_messages ch_id (communication_' x) (locals_' x) +
                 {#mess#} - channel_received_messages ch_id (communication_' x) (locals_' x)"
      using included using subset_mset.add_diff_assoc2 by blast
      also have rec:"channel_received_messages ch_id (communication_' x) (locals_' x) =
          channel_received_messages ch_id (communication_' x') (locals_' x')"
       using update_dif_queue a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 
         unfolding channel_received_messages_def
       by fastforce
      finally have "channel_get_messages (channel_insert_messages c mess) =
                      B ch_id + channel_sent_messages ch_id (communication_' x) (locals_' x) +
                    {#mess#} -
                    channel_received_messages ch_id (communication_' x') (locals_' x')"
      by auto
      also have insert: " channel_sent_messages ch_id (communication_' x) (locals_' x) + {# mess #} =
                 channel_sent_messages ch_id (communication_' x') (locals_' x')"
        using update_same_queue a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
        unfolding channel_sent_messages_def by fastforce 
      ultimately have updated:"channel_get_messages (channel_insert_messages c mess) = (B ch_id +                 
                   channel_sent_messages ch_id (communication_' x') (locals_' x') -
                   channel_received_messages ch_id (communication_' x') (locals_' x'))"
      by (metis add.assoc)
      have "size (channel_get_messages (channel_insert_messages c mess)) \<le>
                channel_get_max_bufsize c" 
        using not_port_full_size[OF a1 a3 a12 a4 a5 a6] by auto
      then have not_over:"size (channel_get_messages (channel_insert_messages c mess)) \<le>
                channel_get_max_bufsize (channel_insert_messages c mess)"
        by (metis a5 channel_insert_mess_same_max_buffer)
      have "(channel_received_messages ch_id (communication_' x') (locals_' x')) \<subseteq># 
            (B ch_id + channel_sent_messages ch_id (communication_' x) (locals_' x) +
                    {#mess#})"
      using included  rec mset_subset_eq_add_left subset_mset.order.trans by fastforce   
      then have sub_set: "(channel_received_messages ch_id (communication_' x') (locals_' x')) \<subseteq># 
            (B ch_id + channel_sent_messages ch_id (communication_' x') (locals_' x')) " 
        using insert
      by (metis add.assoc)
      thus ?thesis using not_over sub_set updated a11 c1 True
      unfolding channel_spec_def by auto
  next
    case False
    then have eq_chn:"channels (communication_' x) ch =
               channels (communication_' x') ch"
    using  preserves_comm_D3 a5 a8  by fastforce
    have "(pt (locals_' x ! i))\<in>channel_ports 
            (the (channels (communication_' x') ch_id))" 
      using a3 a5 a6 a8
      proof -   
        have f1: "x \<in> pre_length_locals \<inter> pre_ports_in_unique_valid_channel \<inter> pre_channel"
          by (metis Int_iff  Invariant_def a1)
        have "\<forall>v n. \<exists>c. \<forall>p pa. ((v::'a vars_scheme) \<notin> pre_ports_in_unique_valid_channel \<inter> pre_channel \<or> ports (communication_' v) n \<noteq> Some p \<or> n \<in> channel_ports c) \<and> (v \<notin> pre_ports_in_unique_valid_channel \<inter> pre_channel \<or> ports (communication_' v) n \<noteq> Some pa \<or> channels (communication_' v) (port_id_channel (communication_' v) n) = Some c)"
          by (meson  port_id_channel_p_id)
        then show ?thesis
          using f1 by (metis (no_types) Int_iff  channel_insert_mess_same_ch_ports a11 a3 a5 a6 option.sel)
      qed    
    show ?thesis 
      using channel_spec_not_ch_id[OF a0 a1 a3 ass eq_chn False a6 a9 a8] 
      by auto      
  qed
  }
  thus ?thesis unfolding channel_spec_def by fastforce
qed  

lemma send_Invariant_spec:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  evnt (locals_' x ! i) = Send_Message_Q \<Longrightarrow>
  ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow>  
  port_queuing p \<Longrightarrow>
  (channels (communication_' x) ch_id) = Some c \<Longrightarrow> 
  ch_id = port_id_channel (communication_' x)  (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>
  (x,x',ch_id) \<in> preserves_comm_constr \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>
  \<not> port_full (pt (locals_' x ! i)) (communication_' x) \<Longrightarrow>
  channels (communication_' x') ch_id = Some (channel_insert_messages c mess) \<Longrightarrow> 
   x'\<in>(Invariant B)"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = Send_Message_Q" and
       a3: "ports (communication_' x) (pt (locals_' x ! i)) = Some p" and
       a4: "port_queuing p" and
       a5: "(channels (communication_' x) ch_id) = Some c" and
       a6: "ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))" and
       a7: "aux_msg (locals_' x ! i) = None" and
       a8: " (x,x',ch_id) \<in> preserves_comm_constr" and
       a9:  " (x,x',i) \<in> preserves_locals_constr" and
       a10: "aux_msg ((locals_' x')!i) = Some mess" and
       a11: "channels (communication_' x') ch_id = Some (channel_insert_messages c mess)" and
       a12: "\<not> port_full (pt (locals_' x ! i)) (communication_' x)"
 
  then have "x'\<in>channel_spec B" 
    using send_channel_spec[OF a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a12 a11] 
    by fastforce
  moreover have "x'\<in> pre_ports_in_unique_valid_channel \<inter> pre_channel" 
    using chan_port_inv_mod using a1 a8 a5 unfolding Invariant_def by auto  
  ultimately show ?thesis using a1 a9 
  unfolding Invariant_def pre_length_locals_def preserves_locals_constr_def
  by auto
qed
(* update channel_insert_messages preserves_comm *)
lemma eq_chan: "
   (channels (communication_' x) ch_id) = Some c \<Longrightarrow>
   x' = x\<lparr>
    communication_' := communication_' x
              \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
                 channel_insert_messages
                  (the (channels (communication_' x) ch_id))
                  mess)\<rparr>,
     locals_' := nl\<rparr> \<Longrightarrow>
    (\<exists>c'. (channels (communication_' x') ch_id) = Some c' \<and>
  channel_sampling c = channel_sampling c' \<and>
  channel_queuing c = channel_queuing c' \<and>
  channel_valid_ports c = channel_valid_ports c' \<and>
  channel_ports c = channel_ports c' \<and>
  channel_get_c_id c = channel_get_c_id c'\<and>
  channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
  channel_get_dest c = channel_get_dest c' \<and>
  channel_get_source c = channel_get_source c' )
 "
using channel_insert_mess_same_ch_ports  
     channel_insert_mess_same_ch_id               
     channel_insert_mess_same_max_buffer channel_insert_mess_same_dest 
     channel_insert_mess_same_source   
     channel_insert_mess_same_ch_valid_ports
     channel_insert_mess_same_queuing
     channel_insert_mess_same_sampling  
by fastforce  

lemma act_preserves_comm_constr:
  "ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow> 
   x \<in> Invariant B \<Longrightarrow>        
   (x,  x\<lparr>communication_' :=
              let ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))
              in communication_' x
                 \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
                    channel_insert_messages (the (channels (communication_' x) ch_id)) (msg (locals_' x ! i)))\<rparr>,
              locals_' := locals_' x[i := (locals_' x[i := (locals_' x ! i)\<lparr>aux_msg := Some (msg (locals_' x ! i))\<rparr>] ! i)
              \<lparr>ret_n := Suc 0\<rparr>]\<rparr>, 
     (port_id_channel (communication_' x) (pt (locals_' x ! i)))) \<in> 
         preserves_comm_constr"
proof -
  assume a0:"ports (communication_' x) (pt (locals_' x ! i)) = Some p"  and
         a1:"x \<in> Invariant B"
  then obtain c where a1:"channels (communication_' x) 
                         (port_id_channel (communication_' x) (pt (locals_' x ! i)))  = Some c" 
    using  port_p_id_channel unfolding Invariant_def by fastforce
  show ?thesis using a1 unfolding preserves_comm_constr_def
  using eq_chan[of x]  
   by auto
qed

lemma act_preserves_locals_constr:
  "x \<in> Invariant B \<Longrightarrow> 
    i<n \<Longrightarrow>
   (x, x\<lparr>communication_' :=
                  let ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))
                  in communication_' x
                     \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
                        channel_insert_messages (the (channels (communication_' x) ch_id)) (msg (locals_' x ! i)))\<rparr>,
                  locals_' := locals_' x[i := (locals_' x[i := (locals_' x ! i)\<lparr>aux_msg := Some (msg (locals_' x ! i))\<rparr>] ! i)
                  \<lparr>ret_n := Suc 0\<rparr>]\<rparr>, i) \<in> preserves_locals_constr"
proof- 
  assume a0:"x \<in> Invariant B"  and
         a1:"i<n" 
  let ?x' = "x\<lparr>communication_' :=
                  let ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))
                  in communication_' x
                     \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
                        channel_insert_messages (the (channels (communication_' x) ch_id)) (msg (locals_' x ! i)))\<rparr>,
                  locals_' := locals_' x[i := (locals_' x[i := (locals_' x ! i)\<lparr>aux_msg := Some (msg (locals_' x ! i))\<rparr>] ! i)
                  \<lparr>ret_n := Suc 0\<rparr>]\<rparr>"
  have "i<length (locals_' x)" 
    using a0 a1 unfolding Invariant_def pre_length_locals_def
    by auto 
  then show ?thesis using a0 unfolding preserves_locals_constr_def
  by auto
qed

lemma send_invariant:
  "i < n \<Longrightarrow>
   evnt (locals_' x ! i) = Send_Message_Q \<Longrightarrow>
   aux_msg (locals_' x ! i) = None \<Longrightarrow>
   port_sour p \<Longrightarrow>
   port_queuing p \<Longrightarrow>
   port_in_part (partitions_' x) (scheduler_' x ! i) p \<Longrightarrow>
   ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow>
   \<not> port_full (pt (locals_' x ! i)) (communication_' x) \<Longrightarrow>
   x \<in> Invariant B \<Longrightarrow>
   x\<lparr>communication_' :=
       let ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))
       in communication_' x
          \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
             channel_insert_messages
              (the (channels (communication_' x) ch_id))
              (msg (locals_' x ! i)))\<rparr>,
       locals_' := locals_' x
         [i := (locals_' x
                [i := (locals_' x ! i)
                   \<lparr>aux_msg := Some (msg (locals_' x ! i))\<rparr>] !
                i)
            \<lparr>ret_n := Suc 0\<rparr>]\<rparr>
   \<in> Invariant B"
proof-
  let ?x' = "x\<lparr>communication_' :=
       let ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))
       in communication_' x
          \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
             channel_insert_messages
              (the (channels (communication_' x) ch_id))
              (msg (locals_' x ! i)))\<rparr>,
       locals_' := locals_' x
         [i := (locals_' x
                [i := (locals_' x ! i)
                   \<lparr>aux_msg := Some (msg (locals_' x ! i))\<rparr>] !
                i)
            \<lparr>ret_n := Suc 0\<rparr>]\<rparr>"
   let ?ch_id = "port_id_channel (communication_' x) (pt (locals_' x ! i))"
   let ?tr = "?ch_id = ?ch_id"
  assume a0:"i < n" and
         a1:"evnt (locals_' x ! i) = Send_Message_Q" and
         a2:"aux_msg (locals_' x ! i) = None" and
         a3:"port_sour p" and
         a4:"port_queuing p" and
         a5:"port_in_part (partitions_' x) (scheduler_' x ! i) p" and
         a6:"ports (communication_' x) (pt (locals_' x ! i)) = Some p" and
         a7:"\<not> port_full (pt (locals_' x ! i)) (communication_' x)" and
         a8:"x \<in> Invariant B"
  have p9:"(x,?x',i)\<in> preserves_locals_constr" 
    using act_preserves_locals_constr[OF a8 a0] by auto
  have p8:"(x,?x',port_id_channel (communication_' x) (pt (locals_' x ! i)))
             \<in>  preserves_comm_constr" 
   using act_preserves_comm_constr[OF a6 a8] by auto
  have p0:"i<length (locals_' x)" 
    using a8 a0 unfolding Invariant_def pre_length_locals_def by auto
  obtain c where
     p5:"channels (communication_' x) 
           (port_id_channel (communication_' x) (pt (locals_' x ! i)))  = 
            Some c" 
    using  port_p_id_channel a8 a6 unfolding Invariant_def by fastforce
  have
     p10:"aux_msg ((locals_' ?x')!i) = Some (msg (locals_' x ! i))"
          using p0 by auto
  have p11:
    "channels (communication_' ?x') ?ch_id = 
        Some (channel_insert_messages c (msg (locals_' x ! i)))"   
     using  p5 by auto
  have p6:?tr by auto
  show  ?thesis using send_Invariant_spec[OF p0 a8 a1 a6 a4 p5 p6 a2 p8 p9 p10 a7 p11]
   by auto                   
qed

lemma eq_chanr: "
   (channels (communication_' x) ch_id) = Some c \<Longrightarrow>
    i<length (locals_' x) \<Longrightarrow>
   x' = x\<lparr>
    communication_' :=
        communication_' x
          \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
             channel_remove_message
              (the (channels (communication_' x) ch_id))
              (the (ret_msg
                     (locals_' x
                      [i := (locals_' x ! i)
                         \<lparr>ret_msg :=
                            port_get_message (pt (locals_' x ! i))
                             (communication_' x)\<rparr>] !
                      i))))\<rparr>,
     locals_' := nl\<rparr> \<Longrightarrow>
    (\<exists>c'. (channels (communication_' x') ch_id) = Some c' \<and>
  channel_sampling c = channel_sampling c' \<and>
  channel_queuing c = channel_queuing c' \<and>
  channel_valid_ports c = channel_valid_ports c' \<and>
  channel_ports c = channel_ports c' \<and>
  channel_get_c_id c = channel_get_c_id c'\<and>
  channel_get_max_bufsize c = channel_get_max_bufsize c' \<and>
  channel_get_dest c = channel_get_dest c' \<and>
  channel_get_source c = channel_get_source c' )
 "
using channel_remove_mess_same_ch_ports  
     channel_remove_mess_same_ch_id               
     channel_remove_mess_same_max_buffer channel_remove_mess_same_dest 
     channel_remove_mess_same_source   
     channel_remove_mess_same_ch_valid_ports
     channel_remove_mess_same_queuing
     channel_remove_mess_same_sampling  
by fastforce
  
lemma act_preserves_comm_constr_r:
  "ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow> 
   i<length (locals_' x) \<Longrightarrow>
   x \<in> Invariant B \<Longrightarrow>        
   (x,  x\<lparr>communication_' :=
       let ch_id =
             port_id_channel (communication_' x)
              (pt (locals_' x
                   [i := (locals_' x ! i)
                      \<lparr>ret_msg :=
                         port_get_message (pt (locals_' x ! i))
                          (communication_' x)\<rparr>] !
                   i))
       in communication_' x
          \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
             channel_remove_message
              (the (channels (communication_' x) ch_id))
              (the (ret_msg
                     (locals_' x
                      [i := (locals_' x ! i)
                         \<lparr>ret_msg :=
                            port_get_message (pt (locals_' x ! i))
                             (communication_' x)\<rparr>] !
                      i))))\<rparr>,
       locals_' := locals_' x
         [i := (locals_' x
                [i := (locals_' x ! i)
                   \<lparr>ret_msg :=
                      port_get_message (pt (locals_' x ! i))
                       (communication_' x)\<rparr>] !
                i)
            \<lparr>aux_msg :=
               ret_msg
                (locals_' x
                 [i := (locals_' x ! i)
                    \<lparr>ret_msg :=
                       port_get_message (pt (locals_' x ! i))
                        (communication_' x)\<rparr>] !
                 i)\<rparr>]\<rparr>, 
     (port_id_channel (communication_' x) (pt (locals_' x ! i)))) \<in> 
         preserves_comm_constr"
proof -
  assume a0:"ports (communication_' x) (pt (locals_' x ! i)) = Some p"  and
         a1:"x \<in> Invariant B" and
         a2:"i<length (locals_' x)"

  then obtain c where a1:"channels (communication_' x) 
                         (port_id_channel (communication_' x) (pt (locals_' x ! i)))  = Some c" 
    using  port_p_id_channel unfolding Invariant_def by fastforce
  show ?thesis using a1 unfolding preserves_comm_constr_def
  using a2 eq_chanr[of x]  
   by auto
qed

lemma act_preserves_locals_constr_r:
  "x \<in> Invariant B \<Longrightarrow> 
    i<n \<Longrightarrow>
   (x, x\<lparr>communication_' :=
       let ch_id =
             port_id_channel (communication_' x)
              (pt (locals_' x
                   [i := (locals_' x ! i)
                      \<lparr>ret_msg :=
                         port_get_message (pt (locals_' x ! i))
                          (communication_' x)\<rparr>] !
                   i))
       in communication_' x
          \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
             channel_remove_message
              (the (channels (communication_' x) ch_id))
              (the (ret_msg
                     (locals_' x
                      [i := (locals_' x ! i)
                         \<lparr>ret_msg :=
                            port_get_message (pt (locals_' x ! i))
                             (communication_' x)\<rparr>] !
                      i))))\<rparr>,
       locals_' := locals_' x
         [i := (locals_' x
                [i := (locals_' x ! i)
                   \<lparr>ret_msg :=
                      port_get_message (pt (locals_' x ! i))
                       (communication_' x)\<rparr>] !
                i)
            \<lparr>aux_msg :=
               ret_msg
                (locals_' x
                 [i := (locals_' x ! i)
                    \<lparr>ret_msg :=
                       port_get_message (pt (locals_' x ! i))
                        (communication_' x)\<rparr>] !
                 i)\<rparr>]\<rparr>, i) \<in> preserves_locals_constr"
proof- 
  assume a0:"x \<in> Invariant B"  and
         a1:"i<n" 
  let ?x' = "x\<lparr>communication_' :=
                  let ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))
                  in communication_' x
                     \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
                        channel_insert_messages (the (channels (communication_' x) ch_id)) (msg (locals_' x ! i)))\<rparr>,
                  locals_' := locals_' x[i := (locals_' x[i := (locals_' x ! i)\<lparr>aux_msg := Some (msg (locals_' x ! i))\<rparr>] ! i)
                  \<lparr>ret_n := Suc 0\<rparr>]\<rparr>"
  have "i<length (locals_' x)" 
    using a0 a1 unfolding Invariant_def pre_length_locals_def
    by auto 
  then show ?thesis using a0 unfolding preserves_locals_constr_def
  by auto
qed

lemma rec_channel_spec:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  evnt (locals_' x ! i) = Receive_Message_Q \<Longrightarrow>
  ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow>  
  port_queuing p \<Longrightarrow>
  (channels (communication_' x) ch_id) = Some c \<Longrightarrow> 
  ch_id = port_id_channel (communication_' x)  (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>
  (x,x',ch_id) \<in> preserves_comm_constr \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>
  \<not> port_empty (pt (locals_' x ! i)) (communication_' x) \<Longrightarrow>
  channels (communication_' x') ch_id = Some (channel_remove_message c mess) \<Longrightarrow> 
   mess\<in># channel_get_messages c \<Longrightarrow>
   x'\<in>(channel_spec B)"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = Receive_Message_Q" and
       a3: "ports (communication_' x) (pt (locals_' x ! i)) = Some p" and
       a4: "port_queuing p" and
       a5: "(channels (communication_' x) ch_id) = Some c" and
       a6: "ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))" and
       a7: "aux_msg (locals_' x ! i) = None" and
       a8: " (x,x',ch_id) \<in> preserves_comm_constr" and
       a9:  " (x,x',i) \<in> preserves_locals_constr" and
       a10: "aux_msg ((locals_' x')!i) = Some mess" and
       a11: "channels (communication_' x') ch_id = Some (channel_remove_message c mess)" and
       a12: "\<not> port_empty (pt (locals_' x ! i)) (communication_' x)" and
       a13:" mess\<in># channel_get_messages c"
{ fix ch c1
  assume ass:"channels (communication_' x') ch = Some c1"
  have  "channel_get_messages c1 =
              B ch + channel_sent_messages ch (communication_' x') (locals_' x') -
              channel_received_messages ch (communication_' x') (locals_' x') \<and>
              channel_received_messages ch (communication_' x') (locals_' x') \<subseteq>#
              B ch + channel_sent_messages ch (communication_' x') (locals_' x') \<and>
              size (channel_get_messages c1) \<le> channel_get_max_bufsize c1" 
  proof (cases "ch = ch_id")
    case True
      have c1:"c1 =  (channel_remove_message c mess)" 
        using ass True a11 by auto
      have q:"channel_queuing c" 
       using a1 a5 a3 a4 unfolding Invariant_def pre_ports_in_unique_valid_channel_def
      proof -
        assume "x \<in> pre_length_locals \<inter> \<lbrace>\<forall>p_id p. ports \<acute>communication p_id = Some p \<longrightarrow> port_get_id p = p_id \<and> (\<exists>!c_id. \<exists>c. channels \<acute>communication c_id = Some c \<and> p_id \<in> channel_ports c)\<rbrace> \<inter> pre_channel \<inter> channel_spec B"
        then have "x \<in> pre_ports_in_unique_valid_channel \<inter> pre_channel"
          by (simp add:  pre_ports_in_unique_valid_channel_def)
        then show ?thesis
          by (metis (no_types)  p_id_q_ch_id_q a3 a4 a5 a6 option.sel)
      qed
      have included:"channel_received_messages ch_id (communication_' x) (locals_' x) \<subseteq>#
            B ch_id + 
                 channel_sent_messages ch_id (communication_' x) (locals_' x)"
      using a1 a5 unfolding Invariant_def channel_spec_def by auto
      then have rem_mess:"channel_get_messages (channel_remove_message c mess) = 
                 (channel_get_messages c) - {# mess #}"
      using a13 q queuing_remove by auto
      also have orig_q:"(channel_get_messages c) = 
                 B ch_id + 
                 channel_sent_messages ch_id (communication_' x) (locals_' x) -
                 channel_received_messages ch_id (communication_' x) (locals_' x)"
      using a1 a5 unfolding Invariant_def channel_spec_def
        by fastforce
      finally have "channel_get_messages (channel_remove_message c mess) =
      B ch_id + channel_sent_messages ch_id (communication_' x) (locals_' x) -
      channel_received_messages ch_id (communication_' x) (locals_' x) -
      {#mess#}" by auto
      also have " B ch_id + channel_sent_messages ch_id (communication_' x) (locals_' x) -
                  channel_received_messages ch_id (communication_' x) (locals_' x) -
                  {#mess#} =
                 B ch_id + channel_sent_messages ch_id (communication_' x) (locals_' x) -
                 (channel_received_messages ch_id (communication_' x) (locals_' x) +  {#mess#})"
      using included using subset_mset.add_diff_assoc2 a13 orig_q included by (simp add: diff_diff_add) 
      also have rec:"channel_received_messages ch_id (communication_' x) (locals_' x) +  {#mess#}=
          channel_received_messages ch_id (communication_' x') (locals_' x') "
       using update_same_queue a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 
         unfolding channel_received_messages_def
       by fastforce
      finally have "channel_get_messages (channel_remove_message c mess) =
                    B ch_id + channel_sent_messages ch_id (communication_' x) (locals_' x) -
                    channel_received_messages ch_id (communication_' x') (locals_' x')"
      by auto
      also have insert: " channel_sent_messages ch_id (communication_' x) (locals_' x) =
                 channel_sent_messages ch_id (communication_' x') (locals_' x')"
        using update_dif_queue a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
        unfolding channel_sent_messages_def by fastforce 
      ultimately have updated:"channel_get_messages (channel_remove_message c mess) =
                  B ch_id + channel_sent_messages ch_id (communication_' x') (locals_' x') -
                  channel_received_messages ch_id (communication_' x') (locals_' x')"
      by auto
      have "size (channel_get_messages (channel_remove_message c mess)) \<le>
                channel_get_max_bufsize c" 
      proof -
         have "size (channel_get_messages c) \<le> channel_get_max_bufsize c"
           using a1 a5 unfolding Invariant_def channel_spec_def by fastforce
         also have "size (channel_get_messages (channel_remove_message c mess)) \<le> 
                   size (channel_get_messages c)"
           using q queuing_remove by (simp add: size_mset_mono)
         ultimately show ?thesis by auto
      qed          
      then have not_over:"size (channel_get_messages (channel_remove_message c mess)) \<le>
                channel_get_max_bufsize (channel_remove_message c mess)"
        using a5 channel_remove_mess_same_max_buffer by fastforce
           
      have "(channel_received_messages ch_id (communication_' x) (locals_' x)) \<subseteq># 
            (B ch_id + channel_sent_messages ch_id (communication_' x) (locals_' x))"
      using included  rec mset_subset_eq_add_left subset_mset.order.trans by fastforce   
      then have sub_set: "(channel_received_messages ch_id (communication_' x') (locals_' x')) \<subseteq># 
            (B ch_id + channel_sent_messages ch_id (communication_' x') (locals_' x')) " 
        using insert rem_mess a13 rec
        by (metis mset_subset_eq_mono_add_left_cancel mset_subset_eq_single orig_q subset_mset.add_diff_inverse)              
      thus ?thesis using not_over sub_set updated a11 c1 True
      unfolding channel_spec_def by auto
  next
    case False
    then have eq_chn:"channels (communication_' x) ch =
               channels (communication_' x') ch"
    using  preserves_comm_D3 a5 a8  by fastforce
    have "(pt (locals_' x ! i))\<in>channel_ports 
            (the (channels (communication_' x') ch_id))" 
      using a3 a5 a6 a8
      proof -   
        have f1: "x \<in> pre_length_locals \<inter> pre_ports_in_unique_valid_channel \<inter> pre_channel"
          by (metis Int_iff  Invariant_def a1)
        have "\<forall>v n. \<exists>c. \<forall>p pa. ((v::'a vars_scheme) \<notin> pre_ports_in_unique_valid_channel \<inter> pre_channel \<or> ports (communication_' v) n \<noteq> Some p \<or> n \<in> channel_ports c) \<and> (v \<notin> pre_ports_in_unique_valid_channel \<inter> pre_channel \<or> ports (communication_' v) n \<noteq> Some pa \<or> channels (communication_' v) (port_id_channel (communication_' v) n) = Some c)"
          by (meson  port_id_channel_p_id)
        then show ?thesis
          using f1 by (metis (no_types) Int_iff  channel_remove_mess_same_ch_ports a11 a3 a5 a6 option.sel)
      qed    
    show ?thesis 
      using channel_spec_not_ch_id[OF a0 a1 a3 ass eq_chn False a6 a9 a8] 
      by auto      
  qed
  }
  thus ?thesis unfolding channel_spec_def by fastforce
qed  

lemma rec_Invariant_spec:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  evnt (locals_' x ! i) = Receive_Message_Q \<Longrightarrow>
  ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow>  
  port_queuing p \<Longrightarrow>
  (channels (communication_' x) ch_id) = Some c \<Longrightarrow> 
  ch_id = port_id_channel (communication_' x)  (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>
  (x,x',ch_id) \<in> preserves_comm_constr \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>
  \<not> port_empty (pt (locals_' x ! i)) (communication_' x) \<Longrightarrow>
  channels (communication_' x') ch_id = Some (channel_remove_message c mess) \<Longrightarrow> 
  mess\<in># channel_get_messages c \<Longrightarrow>
   x'\<in>(Invariant B)"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = Receive_Message_Q" and
       a3: "ports (communication_' x) (pt (locals_' x ! i)) = Some p" and
       a4: "port_queuing p" and
       a5: "(channels (communication_' x) ch_id) = Some c" and
       a6: "ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i))" and
       a7: "aux_msg (locals_' x ! i) = None" and
       a8: " (x,x',ch_id) \<in> preserves_comm_constr" and
       a9:  " (x,x',i) \<in> preserves_locals_constr" and
       a10: "aux_msg ((locals_' x')!i) = Some mess" and       
       a11: "\<not> port_empty (pt (locals_' x ! i)) (communication_' x)" and
       a12: "channels (communication_' x') ch_id = Some (channel_remove_message c mess)" and
       a13: " mess\<in># channel_get_messages c"
  then have "x'\<in>channel_spec B" 
    using rec_channel_spec[OF a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13] 
    by fastforce
  moreover have "x'\<in> pre_ports_in_unique_valid_channel \<inter> pre_channel" 
    using chan_port_inv_mod using a1 a8 a5 unfolding Invariant_def by auto  
  ultimately show ?thesis using a1 a9 
  unfolding Invariant_def pre_length_locals_def preserves_locals_constr_def
  by auto
qed

lemma rec_invariant:
  "i < n \<Longrightarrow>
   evnt (locals_' x ! i) = Receive_Message_Q \<Longrightarrow>
   aux_msg (locals_' x ! i) = None \<Longrightarrow>
   port_dest p \<Longrightarrow>
   port_queuing p \<Longrightarrow>
   port_in_part (partitions_' x) (scheduler_' x ! i) p \<Longrightarrow>
   ports (communication_' x) (pt (locals_' x ! i)) = Some p \<Longrightarrow>
   \<not> port_empty (pt (locals_' x ! i)) (communication_' x) \<Longrightarrow>
   x \<in> Invariant B \<Longrightarrow>
   x\<lparr>communication_' :=
       let ch_id =
             port_id_channel (communication_' x)
              (pt (locals_' x
                   [i := (locals_' x ! i)
                      \<lparr>ret_msg :=
                         port_get_message (pt (locals_' x ! i))
                          (communication_' x)\<rparr>] !
                   i))
       in communication_' x
          \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
             channel_remove_message
              (the (channels (communication_' x) ch_id))
              (the (ret_msg
                     (locals_' x
                      [i := (locals_' x ! i)
                         \<lparr>ret_msg :=
                            port_get_message (pt (locals_' x ! i))
                             (communication_' x)\<rparr>] !
                      i))))\<rparr>,
       locals_' := locals_' x
         [i := (locals_' x
                [i := (locals_' x ! i)
                   \<lparr>ret_msg :=
                      port_get_message (pt (locals_' x ! i))
                       (communication_' x)\<rparr>] !
                i)
            \<lparr>aux_msg :=
               ret_msg
                (locals_' x
                 [i := (locals_' x ! i)
                    \<lparr>ret_msg :=
                       port_get_message (pt (locals_' x ! i))
                        (communication_' x)\<rparr>] !
                 i)\<rparr>]\<rparr>
   \<in> Invariant B"
proof-
  let ?x' = "x\<lparr>communication_' :=
           let ch_id =
                 port_id_channel (communication_' x)
                  (pt (locals_' x
                       [i := (locals_' x ! i)
                          \<lparr>ret_msg :=
                             port_get_message (pt (locals_' x ! i))
                              (communication_' x)\<rparr>] !
                       i))
           in communication_' x
              \<lparr>channels := channels (communication_' x)(ch_id \<mapsto>
                 channel_remove_message
                  (the (channels (communication_' x) ch_id))
                  (the (ret_msg
                         (locals_' x
                          [i := (locals_' x ! i)
                             \<lparr>ret_msg :=
                                port_get_message (pt (locals_' x ! i))
                                 (communication_' x)\<rparr>] !
                          i))))\<rparr>,
           locals_' := locals_' x
             [i := (locals_' x
                    [i := (locals_' x ! i)
                       \<lparr>ret_msg :=
                          port_get_message (pt (locals_' x ! i))
                           (communication_' x)\<rparr>] !
                    i)
                \<lparr>aux_msg :=
                   ret_msg
                    (locals_' x
                     [i := (locals_' x ! i)
                        \<lparr>ret_msg :=
                           port_get_message (pt (locals_' x ! i))
                            (communication_' x)\<rparr>] !
                     i)\<rparr>]\<rparr>"
   let ?ch_id = "port_id_channel (communication_' x) (pt (locals_' x ! i))"
   let ?tr = "?ch_id = ?ch_id"
  assume a0:"i < n" and
         a1:"evnt (locals_' x ! i) = Receive_Message_Q" and
         a2:"aux_msg (locals_' x ! i) = None" and
         a3:"port_dest p" and
         a4:"port_queuing p" and
         a5:"port_in_part (partitions_' x) (scheduler_' x ! i) p" and
         a6:"ports (communication_' x) (pt (locals_' x ! i)) = Some p" and
         a7:"\<not> port_empty (pt (locals_' x ! i)) (communication_' x)" and
         a8:"x \<in> Invariant B" 
  have pp0: "?ch_id =?ch_id" by auto
  have p0:"i<length (locals_' x)" 
    using a8 a0 unfolding Invariant_def pre_length_locals_def by auto
  have p9:"(x,?x',i)\<in> preserves_locals_constr" 
    using act_preserves_locals_constr_r[OF a8 a0] by auto
  have p8:"(x,?x',port_id_channel (communication_' x) (pt (locals_' x ! i)))
             \<in>  preserves_comm_constr" 
   using act_preserves_comm_constr_r[OF a6 p0 a8] by auto  
  obtain c where
     p5:"channels (communication_' x) 
           (port_id_channel (communication_' x) (pt (locals_' x ! i)))  = 
            Some c" 
    using  port_p_id_channel a8 a6 unfolding Invariant_def by fastforce
  obtain m where 
    some_m:"port_get_message (pt (locals_' x ! i)) (communication_' x) =
          Some m"
   using not_port_empty_get_some_message a7 by auto
  then have  p10:"aux_msg ((locals_' ?x')!i) = 
           Some m"
          using p0 by auto  
  have p11:
    "channels (communication_' ?x') ?ch_id = 
        Some (channel_remove_message c m)"   
     using p0 p5 some_m by auto
  have p6:?tr by auto
  have p12: "m\<in># channel_get_messages c"
     using some_m not_port_empty_buffer_elem[OF a7 pp0 p5] p5
     unfolding port_get_message_def channel_get_message_def
     proof -
       assume "(let ch_id = port_id_channel (communication_' x) (pt (locals_' x ! i)); ch = the (channels (communication_' x) ch_id) in Let (SOME x. x \<in># channel_get_messages ch) Some) = Some m"
       then have "(SOME m. m \<in># channel_get_messages (the (channels (communication_' x) (port_id_channel (communication_' x) (pt (locals_' x ! i)))))) = m"
         by (metis option.sel)
       then show ?thesis
         by (metis (no_types) \<open>\<exists>x. x \<in># channel_get_messages c\<close> option.sel p5 someI_ex)
     qed
  show  ?thesis using rec_Invariant_spec[OF p0 a8 a1 a6 a4 p5 p6 a2 p8 p9 p10 a7 p11 p12]
   by auto
qed


lemma modify_ret_inv:"i< n \<Longrightarrow> 
      x\<in> Invariant B \<Longrightarrow> 
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> Invariant B"
unfolding Invariant_def 
          pre_length_locals_def
          pre_ports_in_unique_valid_channel_def 
          pre_channel_def 
apply auto
by (auto simp add: modify_ret_chan)

lemma modify_ret_msg_inv:"
  i < n \<Longrightarrow>
  x \<in> Invariant B \<Longrightarrow>
   x\<lparr>locals_' := locals_' x
       [i := ret_msg_update Map.empty (locals_' x ! i)]\<rparr>
   \<in> Invariant B"
unfolding Invariant_def 
          pre_length_locals_def
          pre_ports_in_unique_valid_channel_def 
          pre_channel_def 
apply auto
by (simp add: modify_ret_msg_chan)


definition pre_i 
where
"pre_i B i \<equiv>
  Invariant B \<inter> pre_variable i"

definition pre_send 
where
"pre_send B i \<equiv> pre_i B i \<inter> \<lbrace>evnt (\<acute>locals!i) = Send_Message_Q \<rbrace>"

definition pre_receive
where
"pre_receive B i \<equiv> pre_i B i \<inter> \<lbrace>evnt (\<acute>locals!i) = Receive_Message_Q \<rbrace>"

definition Pre_Arinc
where
"Pre_Arinc B \<equiv> Invariant B \<inter>
         (\<Inter>x\<in>{i. i<n}. pre_variable x)"

definition Guarantee_Send_Receive
where
"Guarantee_Send_Receive B i \<equiv> 
   {(x,y). (\<exists>x1 y1. 
              x=Normal x1 \<and> y=Normal y1 \<and>               
              (\<forall>j<n. (i\<noteq>j) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and>  
              ports (communication_' x1) =  ports (communication_' y1) \<and>  
              partitions_' x1 = partitions_' y1 \<and>  
              scheduler_' x1 = scheduler_' y1 \<and>
              (x1 \<in> Invariant B \<longrightarrow> y1 \<in> Invariant B))
   }
"

definition Rely_Send_Receive
where
"Rely_Send_Receive B i\<equiv>
 {(x,y). (\<exists>x1 y1. 
              x=Normal x1 \<and> y=Normal y1 \<and>               
              (locals_' x1)!i = (locals_' y1)!i \<and>
              ports (communication_' x1) =  ports (communication_' y1) \<and>  
              partitions_' x1 = partitions_' y1 \<and>   
              scheduler_' x1 = scheduler_' y1 \<and>       
              (x1 \<in> Invariant B \<longrightarrow> y1 \<in> Invariant B))
 }
"

definition Post_Send
where
"Post_Send B i \<equiv> Invariant B \<inter> 
                 \<lbrace>(ret_n ((\<acute>locals)!i)) = 1 \<and> aux_msg ((\<acute>locals)!i) \<noteq> None \<longrightarrow>                       
                     aux_msg ((\<acute>locals)!i) =  Some (msg ((\<acute>locals)!i)) \<rbrace>
"

definition Post_Receive
where
"Post_Receive B i \<equiv> 
  Invariant B \<inter> 
  \<lbrace>(ret_n ((\<acute>locals)!i)) = 1 \<longrightarrow>                      
    (comm_ex_port_id \<acute>communication ((pt ((\<acute>locals)!i)))) \<and> 
    the (ret_msg ((\<acute>locals)!i)) \<in># 
     (B (port_id_channel \<acute>communication (pt ((\<acute>locals)!i))) +                 
        channel_sent_messages 
          (port_id_channel \<acute>communication (pt ((\<acute>locals)!i))) 
            \<acute>communication  \<acute>locals) 
  \<rbrace>
"

definition Post_Arinc
where
"Post_Arinc B \<equiv> Invariant B 
"


lemma pre_condition_channel_sent_empty:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c_id c. channel_sent_messages c_id \<acute>communication \<acute>locals = {#}\<rbrace>"
unfolding Pre_Arinc_def pre_variable_def channel_sent_messages_def Invariant_def
          channel_messages_def pre_length_locals_def set_messages_def
apply clarify
apply (subgoal_tac "{i. i < length (locals_' s) \<and>
                        evnt (locals_' s ! i) = Send_Message_Q \<and>
                        port_id_channel (communication_' s) (pt (locals_' s ! i)) = c_id \<and>
                        pt (locals_' s!i) \<in> channel_ports (the ((channels (communication_' s)) c_id)) \<and>
                        (\<exists>m. aux_msg (locals_' s ! i) = Some m)}  = {}")
by (metis fold_empty,simp)


lemma pre_condition_channel_receive_empty:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c_id c. channel_received_messages c_id \<acute>communication \<acute>locals = {#}\<rbrace>"
unfolding Pre_Arinc_def pre_variable_def channel_received_messages_def Invariant_def
          channel_messages_def pre_length_locals_def set_messages_def
apply clarify
apply (subgoal_tac "{i. i < length (locals_' s) \<and>
                 evnt (locals_' s ! i) = Receive_Message_Q \<and>
                 port_id_channel (communication_' s) (pt (locals_' s ! i)) = c_id \<and>
                 pt (locals_' s!i) \<in> channel_ports (the ((channels (communication_' s)) c_id)) \<and>
                 (\<exists>m. aux_msg (locals_' s ! i) = Some m)}  = {}")
by (metis fold_empty,simp)

lemma pre_condition_queue_initial_B:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c_id c. (channels \<acute>communication) c_id = Some c \<longrightarrow> 
                         channel_get_messages c = B c_id\<rbrace>"
proof -
  assume a0:"s\<in>Pre_Arinc B"
  then have "s\<in>\<lbrace> \<forall>c_id. channel_received_messages c_id \<acute>communication \<acute>locals = {#}\<rbrace>"
    using pre_condition_channel_receive_empty by auto
  moreover from a0 have "s\<in>\<lbrace> \<forall>c_id. channel_sent_messages c_id \<acute>communication \<acute>locals = {#}\<rbrace>"
    using pre_condition_channel_sent_empty by auto
  moreover have  "s\<in>\<lbrace> \<forall>c_id c. (channels \<acute>communication) c_id = Some c \<longrightarrow> 
               channel_get_messages c = (B c_id +                 
               channel_sent_messages c_id \<acute>communication \<acute>locals) -
               channel_received_messages c_id \<acute>communication \<acute>locals \<and>
              size (channel_get_messages c) \<le> channel_get_max_bufsize c \<rbrace>"
  using a0 unfolding Pre_Arinc_def channel_spec_def Invariant_def by blast
  ultimately show ?thesis using a0 by fastforce
qed

lemma pre_condition_queue_initial:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c_id c. (channels \<acute>communication) c_id = Some c \<longrightarrow> 
               channel_get_messages c = (B c_id +                 
               channel_sent_messages c_id \<acute>communication \<acute>locals) -
               channel_received_messages c_id \<acute>communication \<acute>locals\<rbrace>"
using pre_condition_queue_initial_B 
      pre_condition_channel_receive_empty
      pre_condition_channel_sent_empty
by fastforce

lemma "(-\<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace> \<inter>
                                - \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) = {}"
apply auto
using Evnt.exhaust by blast

lemma "i<length (locals_' s) \<Longrightarrow>
       evnt ((locals_' s)! i) \<noteq> Send_Message_Q \<Longrightarrow>
       evnt ((locals_' s)! i) = Receive_Message_Q 
       "
using Evnt.exhaust by blast

lemma solve_right_branch:
"i < n \<Longrightarrow>
 s \<in> Invariant B \<Longrightarrow>
 aux_msg (locals_' s ! i) = None \<Longrightarrow>
 \<forall>p'. s \<in> p' \<longrightarrow>
      (\<forall>R'. {(x, y).
             \<exists>x1. x = Normal x1 \<and>
                  (\<exists>y1. y = Normal y1 \<and>
                        locals_' x1 ! i = locals_' y1 ! i \<and>
                        ports (communication_' x1) =
                        ports (communication_' y1) \<and>
                        partitions_' x1 = partitions_' y1 \<and>
                        scheduler_' x1 = scheduler_' y1 \<and>
                        (x1 \<in> Invariant B \<longrightarrow> y1 \<in> Invariant B))}
            \<subseteq> R' \<longrightarrow>
            (\<forall>G'\<subseteq>{(x, y).
                   \<exists>x1. x = Normal x1 \<and>
                        (\<exists>y1. y = Normal y1 \<and>
                              (\<forall>j<n.
i \<noteq> j \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j) \<and>
                              ports (communication_' x1) =
                              ports (communication_' y1) \<and>
                              partitions_' x1 = partitions_' y1 \<and>
                              scheduler_' x1 = scheduler_' y1 \<and>
                              (x1 \<in> Invariant B \<longrightarrow>
y1 \<in> Invariant B))}.
                \<forall>q'\<subseteq>Invariant B.
                   \<forall>x. \<not> \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> SKIP sat [p', R', G', q',x])) \<Longrightarrow>
           evnt (locals_' s ! i) \<noteq> Receive_Message_Q \<Longrightarrow>
           evnt (locals_' s ! i) = Send_Message_Q"
proof -
  assume a0: "i < n" and
         a1: "s \<in> Invariant B" and
         a2: "aux_msg (locals_' s ! i) = None" and
         a3: "\<forall>p'. s \<in> p' \<longrightarrow>
      (\<forall>R'. {(x, y).
             \<exists>x1. x = Normal x1 \<and>
                  (\<exists>y1. y = Normal y1 \<and>
                        locals_' x1 ! i = locals_' y1 ! i \<and>
                        ports (communication_' x1) =
                        ports (communication_' y1) \<and>
                        partitions_' x1 = partitions_' y1 \<and>
                        scheduler_' x1 = scheduler_' y1 \<and>
                        (x1 \<in> Invariant B \<longrightarrow> y1 \<in> Invariant B))}
            \<subseteq> R' \<longrightarrow>
            (\<forall>G'\<subseteq>{(x, y).
                   \<exists>x1. x = Normal x1 \<and>
                        (\<exists>y1. y = Normal y1 \<and>
                              (\<forall>j<n.
i \<noteq> j \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j) \<and>
                              ports (communication_' x1) =
                              ports (communication_' y1) \<and>
                              partitions_' x1 = partitions_' y1 \<and>
                              scheduler_' x1 = scheduler_' y1 \<and>
                              (x1 \<in> Invariant B \<longrightarrow>
y1 \<in> Invariant B))}.
                \<forall>q'\<subseteq>Invariant B.
                   \<forall>x. \<not> \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> SKIP sat [p', R', G', q',x]))" and 
    a4:"evnt (locals_' s ! i) \<noteq> Receive_Message_Q"
  thus ?thesis unfolding Invariant_def pre_length_locals_def
using Evnt.exhaust by metis
qed


lemma " pt (locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := port_get_message (pt (locals_' s ! i)) (communication_' s)\<rparr>] ! i) =
        pt (locals_' s ! i)"
by (metis (no_types, lifting) le_eq_less_or_eq linorder_neqE_nat list_update_beyond locals.select_convs(2) locals.surjective locals.update_convs(5) nth_list_update)


lemma Send_Receive_Correct:
 "
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
    (COBEGIN SCHEME [0 \<le> i < n]
      (execute_service i, pre_i B i,
      Rely_Send_Receive B i, Guarantee_Send_Receive B i,
      Post_Arinc B, \<lbrace> True \<rbrace>)
     COEND)
  SAT [Pre_Arinc B, {(x,y). (\<exists>x1 y1. x=Normal x1 \<and> y=Normal y1 \<and> 
                     locals_' x1 = locals_' y1 \<and> 
                     communication_' x1 = communication_' y1 \<and>
                     scheduler_' x1 = scheduler_' y1 \<and>
                     partitions_' x1 = partitions_' y1)},
  \<lbrace> True \<rbrace>, Post_Arinc B, \<lbrace> True \<rbrace>]"
  apply (subgoal_tac "n>0")
  apply (rule Parallel)
  unfolding pre_i_def Rely_Send_Receive_def Guarantee_Send_Receive_def Pre_Arinc_def Post_Arinc_def
           execute_service_def 
      apply (auto simp add: Pre_def Rely_def Com_def Guar_def Post_def Abr_def)
  apply (rule eq_env_eq_channel,assumption+)
     apply (rule If,(auto simp add:   Sta_def pre_variable_def))
     apply (rule Call,(auto simp add: Norm_def Sta_def pre_variable_def 
                                 lemma_send_in_\<Gamma> 
                                 send_body_def 
                                 send_q_message_body_def 
                                 parameterized_event_body_def send_q_message_i_def))
          apply (rule If,(auto simp add: Norm_def Sta_def pre_variable_def))
     apply (rule Basic,(auto simp add:  modify_ret_inv Norm_def Sta_def pre_variable_def comm_ex_port_id_def))
     apply(rule Await,(auto simp add:   Norm_def Sta_def ))
     apply vcg
         apply (auto simp add: modify_ret_inv port_insert_messages_def)
             apply (subgoal_tac "\<forall>c f. ports (c::communication) = ports (channels_update f c)")
             prefer 2
          apply simp
       apply meson
  apply (simp add: send_invariant)+
     apply (rule If,(auto simp add: Norm_def Sta_def pre_variable_def))
     prefer 2
     apply (rule Conseq)
     apply clarify
     apply simp
     apply (rule solve_right_branch,assumption+)
  apply (rule Call,(auto simp add: Norm_def Sta_def pre_variable_def 
                                 lemma_receive_in_\<Gamma> 
                                 receive_body_def 
                                 receive_q_message_body_def 
                                 parameterized_event_body_def receive_q_message_i_def))
    apply (rule If,(auto simp add: Norm_def Sta_def pre_variable_def))
  apply (rule Basic,auto simp add: modify_ret_msg_inv  Norm_def Sta_def pre_variable_def comm_ex_port_id_def)
  apply(rule Await,(auto simp add:   Norm_def Sta_def )) 
  apply vcg    apply auto
  apply (auto simp add:  modify_ret_msg_inv port_remove_message_def)      
   apply (subgoal_tac "\<forall>c f. ports (c::communication) = ports (channels_update f c)")
       prefer 2 
   apply simp
  apply meson    
by (simp add: rec_invariant n_n)+                                                     
end
end