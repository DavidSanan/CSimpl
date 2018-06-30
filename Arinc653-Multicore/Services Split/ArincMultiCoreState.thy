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
theory ArincMultiCoreState
 
imports "../../EmbSimpl/HeapList" "../../ConCSimpl/XVcgCon" "../../EmbSimpl/VcgSeq" 
        "~~/src/HOL/Library/Multiset" "~~/src/HOL/Eisbach/Eisbach" 
begin 
section {* Definitions *}

subsection {* Data type, basic components *}
datatype Events = EV ("E\<^sub>V")
type_synonym  partition_id =  nat
type_synonym channel_id = nat
type_synonym port_id = nat
type_synonym domain_id = nat
type_synonym port_name = "string"
type_synonym partition_name = "string"
type_synonym max_buffer_size = nat
type_synonym buffer_size = nat
datatype port_direction = SOURCE | DESTINATION
typedecl Message

datatype Port = Port_Que port_id port_name port_direction
              | Port_Samp port_id port_name port_direction

datatype Channel = Channel_Sampling channel_id port_id "port_id set" 
                 | Channel_Queuing channel_id max_buffer_size port_id port_id 

subsection {* System Configuration *}

subsubsection {* Communication Configuration *}

record Communication_Config = 
          ports_conf :: "Port set"
          channels_conf :: "Channel set"

subsubsection {* Partition Configuration *}


datatype partition_type = USER_PARTITION | SYSTEM_PARTITION
datatype partition_mode_type =  IDLE | WARM_START | COLD_START | NORMAL
datatype Partition_Conf = PartConf partition_id partition_name partition_type "port_name set"


subsubsection {* System Configuration *}
record Sys_Config = partconf :: "Partition_Conf set"
                    commconf :: Communication_Config   
                    procs::nat
                    

subsection {* System State *}

subsubsection {* Partition State *}
record Partition = 
    part_mode :: partition_mode_type

type_synonym Partitions = "partition_id \<rightharpoonup> Partition"

subsubsection {* Communication Definition *}

text {* Port record: *}

text {* Mutex to control access to queue *}

type_synonym mutex = nat

text {* Channel record: *}
 

text {* Channel data: the data a channel contains can be 
Sampling, which contains the message if any, and the time the message was inserted;
Queuing, which contains a multiset with the messages in the queue.
 Additinally queuing contains two additional multiset representing the set of messages being
added or removed in the queue. These variables are auxiliary variables keeping the log. we 
use them to check that inserted/remove elements is consistent with the queue. That is the queue
preserves the equation q = a - r /\ $r\<subseteq>a$*}
datatype Channel_data =
  Samp  "Message option" nat
| Queue "Message multiset"

record channel =
  mut :: mutex
  data :: Channel_data

text {* Communication record: structure *}

record communication = 
  chans::"channel_id \<rightharpoonup> channel"
  ports::"port_id set"
  
 
subsubsection {* Scheduler Definition *}

text {* very abstract specification of the scheduler *}
type_synonym scheduler = partition_id

subsubsection {* Global state *}
(* record globals_d =   
  partitions_' :: "partition_id \<rightharpoonup> partition"
  communication_' :: "communication"
  scheduler_' :: scheduler *)

subsubsection {* Events *}
datatype Evnt = Send_Message_Q | Receive_Message_Q | Clear_Message_Q

subsubsection {* local state *}
record locals = 
  evnt::Evnt 
  pt::port_id
  msg::Message
  ret_n::nat
  ret_msg::"Message option"
  a_que_aux:: "channel_id \<Rightarrow> Message multiset"
  r_que_aux:: "channel_id \<Rightarrow> Message multiset"
  schedule :: scheduler

subsubsection {* state *}

record vars =               
  communication_' :: "communication"  
  locals_' ::"locals list"

    

datatype Faults = No_F

section {* Utility Functions used for Event Specification *}

subsection {* Partition Functions *}

primrec part_id
where
"part_id (PartConf p_id _ _ _) = p_id" 

primrec part_name
where
"part_name (PartConf _ p_name _ _) = p_name" 

primrec part_type
where
"part_type (PartConf _ _ p_type _) = p_type"

primrec part_ports
where
"part_ports (PartConf _ _ _ p_set) = p_set"

subsection {* Communication  Functions *}

primrec channel_id 
where
"channel_id (Channel_Sampling ch_id _ _)  = ch_id"
|"channel_id (Channel_Queuing ch_id _ _ _)  = ch_id"

primrec channel_source 
where
"channel_source (Channel_Sampling _ p_s _)  = p_s"
|"channel_source (Channel_Queuing _ _ p_s _)  = p_s"

primrec channel_destination
where
"channel_destination (Channel_Sampling _ _ p_d)  = p_d"
|"channel_destination (Channel_Queuing _ _ _ p_d)  = {p_d}"

primrec channel_ports
where
"channel_ports (Channel_Sampling _ p_s p_d)  = {p_s} \<union> p_d"
|"channel_ports (Channel_Queuing _ _ p_s p_d)  = {p_s} \<union> {p_d}"

primrec channel_size
where
"channel_size (Channel_Queuing _ c_s _ _) = c_s"
|"channel_size (Channel_Sampling _ _ _) = 1"

primrec channel_queuing
where
"channel_queuing (Channel_Sampling _ _ _) = False"
|"channel_queuing (Channel_Queuing _ _ _ _) = True"

primrec channel_sampling
where
"channel_sampling (Channel_Sampling _ _ _) = True"
|"channel_sampling (Channel_Queuing _ _ _ _) = False"


primrec port_id
where
"port_id (Port_Que p_id _ _) = p_id"
|"port_id (Port_Samp p_id _ _) = p_id"

primrec port_name
where
"port_name (Port_Que _ p_n _) = p_n"
|"port_name (Port_Samp _ p_n _) = p_n"

primrec port_dir
where
"port_dir (Port_Que _ _ p_d) = p_d"
|"port_dir (Port_Samp _ _ p_d) = p_d"

primrec port_queuing
where
"port_queuing (Port_Samp _ _ _) = False"
|"port_queuing (Port_Que _ _ _) = True"

primrec port_sampling
where
"port_sampling (Port_Samp _ _ _) = True"
|"port_sampling (Port_Que _ _ _) = False"

primrec port_dest 
where
"port_dest (Port_Que _ _ d) = (d=DESTINATION)"
|"port_dest (Port_Samp _ _  d) =(d=DESTINATION)"

primrec port_sour
where
"port_sour (Port_Que _ _ d) = (d=SOURCE)"
|"port_sour  (Port_Samp _ _  d) =(d=SOURCE)"


lemma no_p_sampling_queuing:"port_sampling p \<and> port_queuing p \<Longrightarrow> False" 
unfolding port_sampling_def port_queuing_def
apply (cases p)
by auto

lemma no_c_sampling_queuing:"channel_sampling c \<and> channel_queuing c \<Longrightarrow> False" 
unfolding channel_sampling_def channel_queuing_def
apply (cases c)
by auto

primrec channel_valid_ports :: "Channel \<Rightarrow> bool"
where
"channel_valid_ports (Channel_Sampling _ ps pds)  = (ps \<notin> pds)"
|"channel_valid_ports (Channel_Queuing _ _ ps pd )  = (ps\<noteq>pd)"

text {* This definitions requires that ch\_id of each channel in system\_conf are different,
        similarly for port\_id *}

definition get_channel::"Sys_Config \<Rightarrow> channel_id \<Rightarrow> Channel"
where                                                                       
"get_channel cnf ch_id \<equiv> THE ch. (ch\<in> (channels_conf (commconf cnf))) \<and> channel_id ch = ch_id
"

definition get_port::"Sys_Config \<Rightarrow> port_id \<Rightarrow> Port"
where
"get_port cnf p_id \<equiv> THE p. (p\<in> (ports_conf (commconf cnf))) \<and> port_id p = p_id
"

definition ch_id_queuing :: "Sys_Config \<Rightarrow> channel_id \<Rightarrow> bool"
where                             
"ch_id_queuing cnf ch_id \<equiv> \<exists>ch.(ch\<in> (channels_conf (commconf cnf))) \<and> channel_id ch = ch_id \<and>  
                               channel_queuing ch
"

definition ch_id_sampling :: "Sys_Config \<Rightarrow> channel_id \<Rightarrow> bool"
where
"ch_id_sampling cnf ch_id \<equiv> \<exists>ch.  (ch\<in> (channels_conf (commconf cnf))) \<and> channel_id ch = ch_id \<and>  channel_sampling ch
"



definition port_in_channel :: "Sys_Config \<Rightarrow> port_id  \<Rightarrow> channel_id \<Rightarrow>bool"
where                           
"port_in_channel cnf p_id ch_id \<equiv> \<exists>ch.  (ch\<in> (channels_conf (commconf cnf))) \<and> 
                                         channel_id ch = ch_id \<and> p_id\<in> channel_ports ch 
"       

definition channel_id_get_source :: "Sys_Config \<Rightarrow> channel_id \<Rightarrow> port_id"
where
"channel_id_get_source cnf ch_id \<equiv> 
  THE p_id. port_in_channel cnf p_id ch_id \<and>
            (\<exists>p. (p\<in> (ports_conf (commconf cnf))) \<and> port_id p = p_id \<and> port_sour p)
"

definition channel_id_get_destinations :: "Sys_Config \<Rightarrow> channel_id \<Rightarrow> port_id set"
where
"channel_id_get_destinations cnf ch_id \<equiv> 
   {p_id. port_in_channel cnf p_id ch_id \<and>
          (\<exists>p. (p\<in> (ports_conf (commconf cnf))) \<and> port_id p = p_id \<and> port_dest p)}
"                                                      

definition conf_ex_port_id::"Sys_Config \<Rightarrow> port_id \<Rightarrow> bool"
where
"conf_ex_port_id cnf p_id \<equiv> \<exists>p. p \<in> ports_conf (commconf cnf) \<and> port_id p = p_id
"

definition port_channel :: "Sys_Config \<Rightarrow> port_id \<Rightarrow> channel_id"
where                                  
"port_channel cnf p \<equiv> THE c. port_in_channel cnf p c"
                                    

definition p_queuing :: "Sys_Config \<Rightarrow> port_id \<Rightarrow> bool"
where
"p_queuing cnf p_id \<equiv> ch_id_queuing cnf (port_channel cnf p_id)
"

definition p_sampling :: "Sys_Config \<Rightarrow> port_id \<Rightarrow> bool"
where
"p_sampling cnf p_id \<equiv>  ch_id_sampling cnf (port_channel cnf p_id)
"

definition p_source ::"Sys_Config \<Rightarrow> port_id \<Rightarrow> bool"
where                                  
"p_source cnf p_id \<equiv>  
  p_id = channel_id_get_source cnf (port_channel cnf p_id)"

definition p_destination ::"Sys_Config \<Rightarrow> port_id \<Rightarrow> bool"
where
"p_destination cnf p_id \<equiv>
  p_id \<in> channel_id_get_destinations cnf (port_channel cnf p_id)"

subsection {* Partition Access *}

definition part_id_in_parts::"(partition_id \<rightharpoonup> Partition_Conf) \<Rightarrow> partition_id  \<Rightarrow> bool"
where
"part_id_in_parts f p_id \<equiv> \<exists>x. f p_id = Some x
"


definition port_in_part:: "Sys_Config \<Rightarrow> partition_id \<Rightarrow> port_id \<Rightarrow> bool"
where
"port_in_part cfg pa_id p_id \<equiv> 
  (\<exists>p\<in>partconf cfg. pa_id = part_id p \<and>       
    ((port_name (get_port cfg p_id)) \<in> (part_ports p) ))
"                              
   
subsection {* Channel  Functions *}

definition channel_get_messages :: "channel \<Rightarrow> Message multiset"
where
"channel_get_messages ch \<equiv>
  case (data ch) of 
     (Queue q ) \<Rightarrow> q
    |(Samp s t) \<Rightarrow>(case s of Some m \<Rightarrow> {#m#}
                 |_ \<Rightarrow> {#})"

definition channel_set_messages :: "channel \<Rightarrow> Message multiset \<Rightarrow> channel"
where
"channel_set_messages ch msgs \<equiv>
  case (data ch) of 
    Queue q \<Rightarrow> ch\<lparr>data:= Queue msgs\<rparr>
   |Samp m ts \<Rightarrow> 
     (case size msgs of 
       0 \<Rightarrow> ch\<lparr>data:=Samp None ts\<rparr>
      |_ \<Rightarrow> ch\<lparr>data:=Samp (Some (SOME m. m\<in># msgs)) ts\<rparr>)
"
  
definition channel_insert_message :: "channel \<Rightarrow> Message \<Rightarrow> channel"
where
"channel_insert_message ch m \<equiv>
  case (data ch) of 
    Queue _  \<Rightarrow> channel_set_messages ch ((channel_get_messages ch) +{#m#})
   |Samp _ _ \<Rightarrow> channel_set_messages ch {# m #}"


definition channel_remove_message :: "channel \<Rightarrow> Message \<Rightarrow> channel"
where
"channel_remove_message ch m \<equiv>
  case (data ch) of Queue q  \<Rightarrow>
    channel_set_messages ch ((channel_get_messages ch) -{#m#})
  |(Samp s ts) \<Rightarrow>
    (case s of Some m' \<Rightarrow>
      if m'=m then ch\<lparr>data:= Samp None ts\<rparr>
      else ch
    | _ \<Rightarrow> ch \<lparr>data := Samp None ts\<rparr>)
"

definition channel_clear_messages :: "channel \<Rightarrow> channel"
where
"channel_clear_messages ch  \<equiv>
   case (data ch) of 
     Queue q \<Rightarrow> ch\<lparr>data:= Queue {#} \<rparr>
   | Samp _ ts \<Rightarrow> ch\<lparr>data:= Samp None ts\<rparr>
"

definition channel_get_mutex :: "channel \<Rightarrow> mutex"
where
"channel_get_mutex ch \<equiv> mut ch"

definition channel_set_mutex :: "channel \<Rightarrow> mutex \<Rightarrow> channel"
where
"channel_set_mutex ch m = ch\<lparr>mut:=m\<rparr>"


definition channel_get_bufsize :: "channel \<Rightarrow>  buffer_size"
where   
"channel_get_bufsize ch = size (channel_get_messages ch)"

       
definition channel_full :: "Sys_Config \<Rightarrow> communication \<Rightarrow> channel_id  \<Rightarrow> bool"
where
"channel_full cnf com ch_id \<equiv> 
   \<exists>ch. (ch\<in> (channels_conf (commconf cnf))) \<and> channel_id ch = ch_id \<and>
        channel_size ch \<le> channel_get_bufsize (the  (chans com ch_id))
"

definition channel_empty :: "communication \<Rightarrow> channel_id  \<Rightarrow> bool"
where
"channel_empty com ch_id \<equiv>   
   channel_get_bufsize (the (chans com ch_id)) = 0  
"

definition chan_sampling
where
"chan_sampling ch \<equiv>
  case (data ch) of Samp _ _ \<Rightarrow> True
 | _ \<Rightarrow> False"

definition chan_queuing
where
"chan_queuing ch \<equiv>
  \<not> (chan_sampling ch)"

subsection {* Communication Functions *}

definition comm_ex_port_id::"communication \<Rightarrow> port_id \<Rightarrow> bool"
where
"comm_ex_port_id c p_id \<equiv>  p_id \<in> (ports c)
"

definition port_get_mutex :: "Sys_Config \<Rightarrow> communication  \<Rightarrow> port_id \<Rightarrow> mutex"
where
"port_get_mutex cnf c p_id  \<equiv> 
   let ch_id = port_channel cnf  p_id in
       channel_get_mutex (the (chans c ch_id))
"     
 
definition port_set_mutex :: "Sys_Config \<Rightarrow> communication  \<Rightarrow> port_id \<Rightarrow> mutex \<Rightarrow> communication "
where                                           
"port_set_mutex cnf c p_id m  \<equiv> 
    let ch_id = port_channel cnf  p_id;
        ch = the ((chans c) ch_id) in            
        c\<lparr> chans := (chans c) (ch_id:= Some (channel_set_mutex ch m)) \<rparr>
"                      

definition port_insert_message :: "Sys_Config \<Rightarrow> communication  \<Rightarrow> port_id \<Rightarrow> Message \<Rightarrow> communication "
where
"port_insert_message cnf c p_id m  \<equiv> 
   let ch_id = port_channel cnf  p_id;
        ch = (the ((chans c) ch_id)) in             
        c\<lparr> chans:= (chans c) (ch_id:= Some (channel_insert_message ch m)) \<rparr>
"    

definition port_get_message :: "Sys_Config \<Rightarrow> communication  \<Rightarrow> port_id \<Rightarrow> Message option"
where
"port_get_message cnf c p_id \<equiv> 
     let ch_id = port_channel cnf  p_id;
         ch = the ((chans c) ch_id) in             
        if channel_get_messages ch = {#} then 
          None
        else Some (SOME m. m\<in>#  channel_get_messages ch)
"

definition port_get_set_message :: "Sys_Config \<Rightarrow> communication  \<Rightarrow> port_id \<Rightarrow> Message multiset"
where
"port_get_set_message cnf c p_id \<equiv> 
     let ch_id = port_channel cnf  p_id;
         ch = the ((chans c) ch_id) in             
        if channel_get_messages ch = {#} then {#}
        else {# (SOME m. m\<in>#  channel_get_messages ch) #}
"

definition port_remove_message :: "Sys_Config \<Rightarrow> communication  \<Rightarrow> port_id \<Rightarrow> Message \<Rightarrow> communication"
where
"port_remove_message cnf c p_id m \<equiv> 
    let ch_id = port_channel cnf p_id;
        ch = the ((chans c) ch_id) in                 
        c\<lparr> chans:= (chans c) (ch_id:= Some (channel_remove_message ch m)) \<rparr>         
       
"

definition port_clear_messages :: "Sys_Config \<Rightarrow> communication  \<Rightarrow> port_id \<Rightarrow>  communication"
where
"port_clear_messages cnf c p_id  \<equiv> 
    let ch_id = port_channel cnf p_id;
        ch = the ((chans c) ch_id) in                 
        c\<lparr> chans:= (chans c) (ch_id:= Some (channel_clear_messages ch)) \<rparr>         
       
"

definition port_get_messages :: "Sys_Config \<Rightarrow> communication  \<Rightarrow> port_id \<Rightarrow> Message multiset"
where
"port_get_messages cnf c p_id \<equiv>
   let ch_id = port_channel cnf p_id;
        ch = the ((chans c) ch_id) in               
      channel_get_messages ch
"             

definition port_full :: "Sys_Config \<Rightarrow> communication \<Rightarrow> port_id \<Rightarrow> bool"
where
"port_full cnf c p_id \<equiv>
    let ch_id = port_channel cnf p_id in
       channel_full cnf c ch_id
"

definition port_empty :: "Sys_Config \<Rightarrow>  communication \<Rightarrow> port_id \<Rightarrow> bool"
where
"port_empty cnf c p_id \<equiv>
    let ch_id = port_channel cnf p_id in       
       channel_empty c ch_id
"

definition set_que_aux :: "Sys_Config \<Rightarrow> port_id \<Rightarrow> (channel_id \<Rightarrow> Message multiset) \<Rightarrow> Message multiset \<Rightarrow> 
                              (channel_id \<Rightarrow> Message multiset)"
where
"set_que_aux cnf p_id aux m \<equiv>
  let ch_id = port_channel cnf p_id in 
    aux(ch_id:= m)
"

definition get_que_aux :: "Sys_Config \<Rightarrow> port_id \<Rightarrow> (channel_id \<Rightarrow> Message multiset) \<Rightarrow> 
                             Message multiset"
where
"get_que_aux cnf p_id aux \<equiv>
  let ch_id = port_channel cnf p_id in 
    (aux ch_id)
"

subsection {* Scheduler abstraction *}

definition current ::"scheduler \<Rightarrow> partition_id"
where
"current sch \<equiv> sch"

                                                                                         
subsection {* Lemmas about removing messages *}

definition conf_wit :: Sys_Config
where 
"conf_wit \<equiv> \<lparr> partconf = {}, 
                        commconf = \<lparr> ports_conf = {}, channels_conf = {}\<rparr>,
                        procs = 1
                       \<rparr>" 

consts conf :: "Sys_Config"

specification (conf) 
  n_n: "procs conf > 0"
  port_id_diff:"\<forall>p1 p2. p1\<noteq>p2 \<and> 
                        p1 \<in> ports_conf (commconf conf) \<and> p2 \<in> ports_conf (commconf conf) \<longrightarrow> 
                  port_id p1 \<noteq> port_id p2"
  ch_id_diff: "\<forall>ch1 ch2. ch1\<noteq>ch2 \<and> 
                        ch1 \<in> channels_conf (commconf conf) \<and> ch2 \<in> channels_conf (commconf conf) \<longrightarrow> 
                  channel_id ch1 \<noteq> channel_id ch2"
  part_id_diff: "\<forall>p1 p2. p1\<noteq>p2 \<and> 
                        p1\<in>partconf conf \<and> p2\<in>partconf conf \<longrightarrow>
                   part_id p1\<noteq>part_id p2 \<and> part_name p1 \<noteq> part_name p2 \<and>
                   part_ports p1 \<inter> part_ports p2 ={}" 
  scdests_not_emp: "\<forall>ch\<in>(channels_conf (commconf conf)). 
                      channel_destination ch \<noteq>{}" 
  src_not_dest: "\<forall>ch\<in>(channels_conf (commconf conf)). 
                   channel_valid_ports ch "
  port_disj: "\<forall>ch1 ch2. ch1\<noteq>ch2 \<and> ch1\<in>(channels_conf (commconf conf)) \<and> 
                        ch2\<in>(channels_conf (commconf conf)) \<longrightarrow>
                           channel_ports ch1 \<inter> channel_ports ch2 = {}"
  no_disconn_port:"\<forall>p\<in>ports_conf (commconf conf). 
                     \<exists>ch\<in>(channels_conf (commconf conf)).
                        port_id p\<in>channel_ports ch"
  no_disconn_ch: "\<forall>ch\<in>channels_conf (commconf conf). 
                    \<forall>p_id \<in> channel_ports ch.
                      \<exists>p\<in>(ports_conf (commconf conf)).
                        port_id p=p_id"
  (*no_disconn_part:"\<forall>part\<in>(partconf conf).   
                     \<forall>p_name\<in>part_ports part.                  
                        \<exists>p\<in>(ports_conf (commconf conf)).
                           port_name p= p_name"*)
  same_type:"\<forall>ch\<in>(channels_conf (commconf conf)). 
               \<forall>p_id \<in> channel_ports ch.                  
                 channel_queuing ch = port_queuing (get_port conf p_id)"
  same_direction_source:"\<forall>ch\<in>(channels_conf (commconf conf)).                     
                           port_dir (get_port conf (channel_source ch)) = SOURCE"
  same_direction_destination:"\<forall>ch\<in>(channels_conf (commconf conf)). 
                                 \<forall>p_id \<in> channel_destination ch. 
                                   port_dir (get_port conf p_id) = DESTINATION"  
  apply (rule exI[of _ conf_wit])   
  by (simp add: conf_wit_def)
        

definition state_conf :: "'b vars_scheme \<Rightarrow> bool"
where
"state_conf s \<equiv>
   (\<forall>ch\<in>(channels_conf (commconf conf)). 
     \<exists>ch_s. chans (communication_' s) (channel_id ch) = Some ch_s \<and>                               
                  channel_queuing ch = chan_queuing  ch_s) \<and>
    (\<forall>p_id\<in>(ports (communication_' s)). 
      \<exists>p\<in>(ports_conf (commconf conf)). port_id p=p_id) \<and>
    procs conf = length (locals_' s)
 (*\<and>
    (\<forall>i<length (locals_' s). \<exists>p\<in>(partconf conf).
                              part_id p = current ((locals_' s)!i) )*)
"
 
(* We establish these lemmas after we define the specification *)
            
lemma exist_only_one_channel: 
  "state_conf s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>    
     \<exists>!ch\<in>(channels_conf (commconf conf)). 
      p_id\<in>channel_ports ch "
unfolding state_conf_def
using no_disconn_port port_disj port_id_diff ch_id_diff
by fastforce

lemma only_ch_id:
"ch_id =  channel_id ch' \<and>
 ch_id' = channel_id ch' \<Longrightarrow>
 ch_id = ch_id'"
by auto
        
lemma only_ch_ch_id:
      "ch\<in>(channels_conf (commconf conf)) \<Longrightarrow>
       ch_id =  channel_id ch \<Longrightarrow>
       ch = (THE ch. (ch\<in> (channels_conf (commconf conf))) \<and> channel_id ch = ch_id)"
by (metis (mono_tags, lifting) ch_id_diff the_equality) 
   
 
lemma exist_port_in_channel: 
  "state_conf s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>
   \<exists>ch_id.  port_in_channel conf p_id ch_id" 
 unfolding port_in_channel_def get_channel_def
   by (metis (full_types) exist_only_one_channel)

lemma exist_only_one_quechannel: 
  assumes a0:"port_in_channel conf p_id ch_id1 \<and> 
              port_in_channel conf p_id ch_id2"
  shows   "ch_id1 = ch_id2"
proof- 
 obtain ch1 ch2 where 
  a1:"(ch1\<in> (channels_conf (commconf conf))) \<and> 
   channel_id ch1 = ch_id1 \<and> p_id\<in> channel_ports ch1" and
  a2:"(ch2\<in> (channels_conf (commconf conf))) \<and> 
    channel_id ch2 = ch_id2 \<and> p_id\<in> channel_ports ch2"
 using a0 unfolding port_in_channel_def by auto
 then have "ch1=ch2" using port_disj no_disconn_ch by auto
 thus ?thesis using a1 a2 port_disj no_disconn_ch port_id_diff by auto
qed

lemma exist_only_one_quechannel': 
  assumes a0:"port_in_channel conf p_id c1" and
          a1:"port_in_channel conf p_id' c1"
  shows   "port_in_channel conf p_id = port_in_channel conf p_id'"
using  exist_only_one_quechannel a0 a1 by blast


lemma port_exist_unique_channel:
 "state_conf s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>      
   \<exists>!ch_id. port_in_channel conf p_id ch_id"
using exist_only_one_quechannel exist_port_in_channel
by auto

lemma port_channel_get_channel:
assumes a0:"state_conf  s" and
        a1:"p_id\<in> ports (communication_' s)" and
        a2:"port_channel conf p_id = ch_id" and
        a3: "(get_channel conf ch_id) = ch" 
shows "ch \<in> channels_conf (commconf conf) \<and>
      channel_id ch = ch_id"
proof - 
 obtain ch_id1 where "port_in_channel conf p_id ch_id1 \<and>
     (\<forall>ch_id. port_in_channel conf p_id ch_id \<longrightarrow>
        ch_id1 = ch_id) \<and> ch_id = ch_id1" 
   using port_exist_unique_channel[OF a0 a1]  a2 the_equality 
   unfolding port_channel_def by blast 
 then show ?thesis
   using a3 only_ch_ch_id
   unfolding get_channel_def  port_in_channel_def by fastforce
qed

lemma port_in_channel_get_channel:
assumes a0:"port_in_channel conf p_id ch_id" and
        a1: "(get_channel conf ch_id) = ch" 
shows "ch \<in> channels_conf (commconf conf) \<and>
      channel_id ch = ch_id"
proof - 
 obtain ch_id1 where "port_in_channel conf p_id ch_id1 \<and>
     (\<forall>ch_id. port_in_channel conf p_id ch_id \<longrightarrow>
        ch_id1 = ch_id) \<and> ch_id = ch_id1" 
   using  a0 
   unfolding port_in_channel_def
   by (metis disjoint_iff_not_equal port_disj)
 then show ?thesis
   using a1 only_ch_ch_id
   unfolding get_channel_def  port_in_channel_def by fastforce
qed


lemma port_channel:"
   port_in_channel conf p_id ch \<Longrightarrow> 
   port_channel conf p_id = ch"
unfolding port_channel_def 
using  exist_only_one_quechannel
by blast

lemma port_in_channel_eq_port_channel:"
   port_in_channel conf p_id ch \<Longrightarrow> 
   port_channel conf p_id = ch1 \<Longrightarrow>
   ch = ch1"
unfolding port_channel_def 
using port_channel port_channel_def by blast
  
  
  
lemma port_unique_channel:
"state_conf s \<Longrightarrow>
 p_id\<in> ports (communication_' s) \<Longrightarrow>             
 \<exists>!ch_id. port_in_channel conf p_id ch_id \<and> port_channel conf p_id = ch_id"
using port_exist_unique_channel port_channel 
by blast

lemma p_queuing_port_queuing:"state_conf s \<Longrightarrow>
      p_id\<in> ports (communication_' s) \<Longrightarrow>
      p_queuing conf p_id \<Longrightarrow> 
      \<exists>p. (p\<in> (ports_conf (commconf conf))) \<and> port_id p = p_id \<and> port_queuing p
"
proof -
  assume a0: "state_conf s" and
         a1:"p_id\<in> ports (communication_' s)" and
         a2:"p_queuing conf p_id"
  then obtain ch_id ch where ch:"(ch\<in> (channels_conf (commconf conf))) \<and> channel_id ch = ch_id \<and>  
              channel_queuing ch \<and> p_id\<in> channel_ports ch"
    using a2  ch_id_diff port_unique_channel
    unfolding p_queuing_def ch_id_queuing_def port_in_channel_def
    by metis
  then obtain p where p:"(p\<in> (ports_conf (commconf conf))) \<and> port_id p = p_id "
    using no_disconn_ch by auto
  then have "p=get_port conf p_id" 
    unfolding get_port_def using port_id_diff the_equality[of "\<lambda>p. (p\<in> (ports_conf (commconf conf))) \<and> port_id p = p_id" p] 
   by fastforce
  then show ?thesis using same_type ch p by blast
qed 

lemma queuing_or_sampling_port:
 "port_sampling p \<or> port_queuing p"
by (cases p, auto)

lemma queuing_or_sampling_channel:
 "channel_sampling c \<or> channel_queuing c"
by (cases c, auto)

lemma queuing_or_sampling_chan:
 "chan_sampling c \<or> chan_queuing c"
unfolding chan_sampling_def chan_queuing_def
by auto

lemma p_queuing_ch_id_queuing:
     "p_queuing conf p_id \<Longrightarrow> 
      port_in_channel conf p_id ch_id \<Longrightarrow>      
      ch_id_queuing conf ch_id
"
using port_channel unfolding p_queuing_def by auto

lemma p_sampling_ch_id_sampling:
     "p_sampling conf p_id \<Longrightarrow> 
      port_in_channel conf p_id ch_id \<Longrightarrow>      
      ch_id_sampling conf ch_id
"
using port_channel unfolding p_sampling_def by auto

lemma p_queuing_chan_queuing:
 assumes a0:"state_conf x" and
         a1: "p_queuing conf p_id" and
         a2: "port_in_channel conf p_id ch_id"          
 shows   "\<exists>chan. chans (communication_' x) ch_id = Some chan \<and> chan_queuing chan"
 using p_queuing_ch_id_queuing[OF a1 a2] a0 
 unfolding ch_id_queuing_def state_conf_def by auto
    
lemma p_sampling_chan_sampling:
 assumes a0:"state_conf  x" and
         a1: "p_sampling conf p_id" and
         a2: "port_in_channel conf p_id ch_id"          
 shows   "\<exists>chan. chans (communication_' x) ch_id = Some chan \<and> chan_sampling chan"
 using p_sampling_ch_id_sampling[OF a1 a2] a0 
 unfolding ch_id_sampling_def state_conf_def
  using no_c_sampling_queuing queuing_or_sampling_chan by blast
    
lemma p_chan:
 assumes a0:"state_conf  x" and         
         a2: "port_in_channel conf p_id ch_id"          
       shows   "\<exists>chan. chans (communication_' x) ch_id = Some chan" 
  using a0 a2 port_in_channel_get_channel state_conf_def by fastforce


(* lemma p_queuing_a_que_aux:
 assumes a0:"state_conf x" and
         a1: "p_queuing conf p_id" and
         a2: "port_in_channel conf p_id ch_id"          
 shows   "\<exists>ms. (a_que_aux (locals_' x!i)) ch_id =  ms"
 using p_queuing_ch_id_queuing[OF a1 a2] a0 
 unfolding ch_id_queuing_def state_conf_def by auto

lemma p_queuing_r_que_aux:
 assumes a0:"state_conf x" and
         a1: "p_queuing conf p_id" and
         a2: "port_in_channel conf p_id ch_id"          
 shows   "\<exists>ms. (r_que_aux (locals_' x!i)) ch_id =  ms"
 using p_queuing_ch_id_queuing[OF a1 a2] a0 
 unfolding ch_id_queuing_def state_conf_def by auto    
*)
lemma port_not_full_channel_not_full:
 "\<not> port_full conf (communication_' s) p_id \<Longrightarrow> 
   port_in_channel conf p_id ch_id \<Longrightarrow>
 \<not> channel_full conf (communication_' s) ch_id"
unfolding port_full_def  port_channel
by auto

lemma queuing_remove:
      "channel_get_messages (channel_remove_message ch m) =
         channel_get_messages ch - {# m #}"
unfolding channel_get_messages_def channel_remove_message_def channel_set_messages_def
by (cases "data ch",auto simp add: diff_single_trivial option.case_eq_if)



lemma port_buffer_remove:
  "port_get_messages conf (port_remove_message conf (communication_' s) p_id m) p_id =
   (port_get_messages conf  (communication_' s) p_id) -{# m #}"
using queuing_remove
unfolding port_get_messages_def port_remove_message_def 
          port_in_channel_def port_channel_def
          Let_def
 by auto
  
lemma get_port_unfold:
 "state_conf s \<Longrightarrow>
  p_id\<in> ports (communication_' s) \<Longrightarrow>
  get_port conf p_id = p \<Longrightarrow>
  (p\<in> (ports_conf (commconf conf))) \<and> port_id p = p_id"
 using port_id_diff the_equality  unfolding get_port_def state_conf_def
    by (metis (mono_tags, lifting))  

lemma not_port_empty_size_messages_not_zero:
" \<not> port_empty conf com p_id \<Longrightarrow>
   size (port_get_messages conf com p_id ) > 0
"
  unfolding  port_empty_def channel_empty_def
             channel_get_bufsize_def  port_get_messages_def 
  by (simp add: nonempty_has_size)  


lemma not_port_empty_buffer_elem:
"\<not> port_empty conf com p \<Longrightarrow> 
    \<exists>x. x \<in># port_get_messages conf com p
" 
using not_port_empty_size_messages_not_zero
by (metis Suc_pred size_eq_Suc_imp_elem) 

lemma not_port_empty_get_some_message:
"\<not> port_empty conf com p_id \<Longrightarrow> 
  \<exists>m.  port_get_message conf com p_id = Some m
"
by (simp add: channel_empty_def channel_get_bufsize_def port_empty_def port_get_message_def)

lemma insert_message_inc_buf_size:        
"chan_queuing ch \<Longrightarrow>
 channel_get_bufsize (channel_insert_message ch m)
 = (channel_get_bufsize ch) + 1"
unfolding channel_get_bufsize_def channel_insert_message_def 
          channel_set_messages_def channel_get_messages_def 
          chan_queuing_def chan_sampling_def
  by (cases "data ch", auto)
    
lemma remove_message_less_eq_buf_size:        
"chan_queuing ch \<Longrightarrow>
 channel_get_bufsize (channel_remove_message ch m)
 \<le> (channel_get_bufsize ch)"
unfolding channel_get_bufsize_def channel_remove_message_def 
          channel_set_messages_def channel_get_messages_def 
          chan_queuing_def chan_sampling_def
 by (cases "data ch", auto simp add: size_mset_mono)
 



lemma insert_message_sampchannel:        
"chan_sampling ch \<Longrightarrow>
 channel_get_bufsize (channel_insert_message ch m)
 = 1"
unfolding  channel_get_bufsize_def channel_insert_message_def 
          channel_set_messages_def channel_get_messages_def 
          chan_sampling_def                
by (cases "data ch", auto)

lemma not_sampport_full_size:
" channel_sampling ch \<Longrightarrow>
  (ch\<in> (channels_conf (commconf conf))) \<and> channel_id ch = ch_id \<Longrightarrow>
  state_conf s \<Longrightarrow>
  size (channel_get_messages (channel_insert_message (the (chans (communication_' s) ch_id)) m)) \<le>
  channel_size ch                
 "
proof -
  assume a0:" channel_sampling ch" and
         a1:" (ch\<in> (channels_conf (commconf conf))) \<and> channel_id ch = ch_id" and
         a2:"state_conf  s"
   then have "channel_get_bufsize (channel_insert_message (the (chans (communication_' s) ch_id)) m) = 1"
     unfolding channel_get_bufsize_def state_conf_def 
     using a0 One_nat_def a1 channel_get_bufsize_def channel_queuing.simps(1) insert_message_sampchannel queuing_or_sampling_chan
       apply (cases ch)
         apply auto       
       by fastforce
       
   then show ?thesis 
   using a0 unfolding channel_get_bufsize_def
    by (cases ch, auto) 
qed
 
lemma queuing_insert_message:
  "chan_queuing ch \<Longrightarrow>
   (channel_get_messages ch) + {# m #} = 
     channel_get_messages (channel_insert_message ch m)"  
  unfolding chan_queuing_def chan_sampling_def channel_get_messages_def channel_insert_message_def
            channel_set_messages_def
  by (cases "data ch", auto)

lemma queuing_port_insert:
  "state_conf s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>
   p_queuing conf p_id \<Longrightarrow>      
   port_get_messages conf (port_insert_message conf (communication_' s) p_id  m) p_id =
   port_get_messages conf (communication_' s) p_id +{# m #}"
proof -
  assume a0: "state_conf s" and
         a1: "p_id \<in> ports (communication_' s)" and
         a2: "p_queuing conf p_id"         
 then have "\<exists>!ch_id. port_in_channel conf p_id ch_id \<and> port_channel conf p_id = ch_id"
   using port_unique_channel by auto 
 thus ?thesis 
 using queuing_insert_message a2
 unfolding port_get_messages_def p_queuing_def port_in_channel_def 
           Let_def state_conf_def port_channel_def port_insert_message_def 
           ch_id_queuing_def 
  apply auto
   by (metis a0  option.sel  state_conf_def)
qed

lemma sampling_insert_message:
  "chan_sampling ch \<Longrightarrow>   
     channel_get_messages (channel_insert_message ch m) = {# m #}"  
unfolding chan_sampling_def 
         channel_get_messages_def channel_insert_message_def channel_set_messages_def
  by (cases "data ch", auto)

lemma sampling_port_insert:
  "state_conf s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>
   p_sampling conf p_id \<Longrightarrow> 
    port_get_messages conf (port_insert_message conf (communication_' s) p_id  m) p_id =
    {# m #}"
proof -
 assume a0: "state_conf s" and
         a1: "p_id \<in> ports (communication_' s)" and
         a2: "p_sampling conf p_id"     
 then have "\<exists>!ch_id. port_in_channel conf p_id ch_id \<and> port_channel conf p_id = ch_id"
   using port_unique_channel by auto 
 thus ?thesis using a2 sampling_insert_message
   unfolding p_sampling_def port_get_messages_def
           Let_def state_conf_def port_channel_def port_insert_message_def 
  apply auto
  using a0 ch_id_sampling_def no_c_sampling_queuing queuing_or_sampling_chan state_conf_def
  by (metis option.sel) (* by fastforce  *)
qed

lemma port_insert:
 "state_conf  s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>
  p_queuing conf p_id \<and> 
   (port_get_messages conf (port_insert_message conf  (communication_' s)  p_id m) p_id =
      port_get_messages conf  (communication_' s) p_id + {# m #}) \<or>
  p_sampling conf p_id \<and> (port_get_messages conf (port_insert_message conf  (communication_' s) p_id m) p_id =
      {# m #}) "
proof-
  assume a0: "state_conf  s" and
         a1: "p_id\<in> ports (communication_' s)"
  then have "p_sampling conf p_id \<or> p_queuing conf p_id"
    unfolding p_sampling_def p_queuing_def state_conf_def
  using queuing_or_sampling_port
    by (metis a0 ch_id_queuing_def ch_id_sampling_def 
         port_in_channel_def port_unique_channel 
        queuing_or_sampling_channel)       
  thus ?thesis 
   using queuing_port_insert[OF a0 a1, of m] sampling_port_insert[OF a0 a1] 
   by auto
qed

lemma queuing_port_clear:
" state_conf  s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>
   p_queuing conf p_id \<Longrightarrow>      
   port_get_messages conf 
         (port_clear_messages conf (communication_' s) p_id ) p_id = {#}
"
proof -
 assume a0: "state_conf  s" and
         a1: "p_id \<in> ports (communication_' s)" and
         a2: "p_queuing conf p_id"         
 then obtain ch_id where ch_id:"port_in_channel conf p_id ch_id \<and> port_channel conf p_id = ch_id"
   using port_unique_channel by auto 
 then have "chan_queuing (the (chans (communication_' s) ch_id))"
   using a0 a2 p_queuing_chan_queuing by fastforce   
 thus ?thesis 
 using a0 a2 ch_id
 unfolding port_get_messages_def 
           Let_def state_conf_def  port_clear_messages_def 
           channel_clear_messages_def channel_get_messages_def chan_queuing_def chan_sampling_def
 apply clarify                           
 apply (cases "data (the (chans (communication_' s) ch_id))")
 by auto
qed

lemma channel_get_set_mutex:
"channel_get_mutex (channel_set_mutex ch i) = i"
unfolding channel_get_mutex_def channel_set_mutex_def
by auto

lemma port_get_set_mutex:
"port_get_mutex conf (port_set_mutex conf (communication_' s) p_id i) p_id = i"
unfolding port_get_mutex_def port_set_mutex_def using channel_get_set_mutex
by (metis communication.select_convs(1) communication.surjective communication.update_convs(1) fun_upd_same option.sel)
                                


definition pre_comm
where
"pre_comm \<equiv> \<lbrace>\<forall>ch_id ch.  
              ((chans \<acute>communication) ch_id ) = Some ch \<longrightarrow>
              channel_get_mutex ch = 0\<rbrace>    
"
subsection {* channel messages *}
text {*
messages on channels definition for management of auxiliary variables
To get track of messages added and removed to/from a channel 
messages are stored in an auxiliary variable. The queue for a channel ch
is always equal to the initial value of the queue plus the auxiliary variables
of the processes sending a message to the channel, minus the auxiliary variables
of the processes removing/clearing messages from the channel. *}


definition channel_messages :: "channel_id  \<Rightarrow> ('a \<Rightarrow> (channel_id \<Rightarrow> Message multiset)) \<Rightarrow> 
                                  'a list \<Rightarrow> Message multiset"
where
"channel_messages ch_id aux ls  \<equiv>       
      fold (\<lambda>m ms. ms + m)  [((aux i) ch_id). i <-ls] {#}
"

lemma union_fold: 
  "fold (\<lambda>m ms. ms + m)  ((l::'a multiset)#ls) s = (l::'a multiset) + (fold (\<lambda>m ms. ms + m)  ls s)"
proof -
  have "\<forall>ms m ma. foldl op + ((ma::'a multiset) + m) ms = foldl op + ma ms + m"
    by (simp add: foldl_assoc union_commute)
  then have "foldl op + s (l # ls) = foldl op + s ls + l"
    by simp
  then show ?thesis
    by (simp add: foldl_conv_fold union_commute)
qed

lemma concat_fold1:
  "fold (\<lambda>m ms. ms + m)  ((l1::'a multiset list)@l2) s = fold (\<lambda>m ms. ms + m)  l1 {#} + 
                                                         fold (\<lambda>m ms. ms + m) l2 s"
proof (induct l1)
  case Nil thus ?case by auto
next
  case (Cons l l1)
  thus ?case
    by (metis (full_types) append_Cons union_commute union_fold union_lcomm)
qed

lemma same_channel_messages:
  "(\<forall>i<length ls.         
           (aux (ls'!i)) ch_id = (aux (ls!i)) ch_id) \<and>
      length ls = length ls' \<Longrightarrow> 
 (channel_messages ch_id aux ls ) = (channel_messages  ch_id aux ls')" 
proof -
 assume a0: "(\<forall>i<length ls.         
               (aux (ls'!i)) ch_id = (aux (ls!i)) ch_id) \<and>
              length ls = length ls'" 
 then have  " [((aux i) ch_id). i <-ls] =  [((aux i) ch_id). i <-ls']"    
   by (simp add: nth_Cons' nth_equalityI)
 thus ?thesis unfolding channel_messages_def by auto
qed

lemma channel_local_s:
"\<not> (x \<in># s) \<Longrightarrow>
 x \<in>#  fold (\<lambda>m ms. ms + m)  [((aux i) ch_id). i <-ls] s \<Longrightarrow>
 \<exists>i. (i<length ls) \<and> x \<in># ((aux (ls!i)) ch_id)
"
proof(induct ls arbitrary: s)
  case Nil then show ?case by auto
next
  case (Cons l ls) 
    then have "x\<in>#  (aux l ch_id) \<or> 
               (\<not>(x\<in>#  (aux l ch_id))) \<and> 
                  x \<in># (fold (\<lambda>m ms. ms + m) (map (\<lambda>i. (aux i ch_id)) (ls))) (s + (aux l ch_id))"
    by auto
    then show ?case proof
      assume "x \<in># (aux l ch_id)" then show ?thesis by auto
    next
      assume ass:
         "(\<not>(x\<in>#  (aux l ch_id))) \<and> 
          x \<in># fold (\<lambda>m ms. ms + m) (map (\<lambda>i. (aux i ch_id)) ls) (s +  (aux l ch_id))"             
      thus ?thesis  
        using Cons(1)[of "(aux l ch_id) + s"] ass Cons(2) by (auto simp add: union_commute)
    qed
qed

lemma in_channel_local: 
  "x \<in># channel_messages ch_id aux ls \<Longrightarrow>    
   \<exists>i. (i<length ls) \<and> x \<in># ((aux (ls!i)) ch_id)"
unfolding channel_messages_def 
using channel_local_s[of x "{#}"] by auto

lemma l1':"s\<subseteq>#s1 \<Longrightarrow>
           s\<subseteq>#fold (\<lambda>m ms. ms + m) ls s1"
proof (induct ls arbitrary: s1)
  case Nil thus ?case by auto
next
  case (Cons l ls)
  then have "s\<subseteq>#s1 + l" 
    using add.commute subset_mset.dual_order.trans
      by (simp add: Cons.prems subset_mset.add_increasing2)    
  moreover have "fold (\<lambda>m ms. ms + m) ls (s1 +  l ) = 
                 fold (\<lambda>m ms. ms + m) (l#ls) s1" by auto
  moreover have "s1 +  l =  l + s1"
    by (simp add: add.commute) 
  ultimately show ?case using Cons(1)[of " l+ s1"] by metis
qed

lemma l1:"s\<subseteq>#s1 \<Longrightarrow>
          s\<subseteq>#fold (\<lambda>m ms. ms + m) (map (\<lambda>i. (aux i ch_id)) ls) s1"
using l1' by auto

lemma channel_in_union: 
  "i<length ls \<Longrightarrow>
    ls!i \<subseteq># fold (\<lambda>m ms. ms + m)  ls s"
proof (induct ls arbitrary: s i)
  case Nil thus ?case by auto
next
  case (Cons l ls)  
  thus ?case proof (cases "(l#ls)!i = l")
    case True
    have f1:" l\<subseteq># s + l" by auto
    have "fold (\<lambda>m ms. ms + m) (l#ls) s = 
               fold (\<lambda>m ms. ms + m) ls (s +  l)" by auto
    then show ?thesis using l1'[OF f1] True by auto
  next
    case False             
    obtain i' where f1:"(l#ls)!i = ls!i' \<and> i'<length ls"
      using Cons.prems False less_Suc_eq_0_disj by auto      
    then have " ls!i' \<subseteq># fold (\<lambda>m ms. ms + m) ls (s +  l)"
      using Cons(1) less_Suc_eq_0_disj by auto
    thus ?thesis using f1 by auto
  qed 
qed

lemma in_set_messages_in_channel: 
  assumes a0:"i<length ls"
  shows "((aux (ls!i)) ch_id) \<subseteq># fold (\<lambda>m ms. ms + m)  [((aux i) ch_id). i <-ls] s"
proof -
  have a0:"i<length [((aux i) ch_id). i <-ls]" using a0 by auto
  have "[((aux i) ch_id). i <-ls]!i = ((aux (ls!i)) ch_id)" using a0 by auto
  then show ?thesis using channel_in_union[OF a0] by auto
qed

lemma i_messages_in_channel: 
  " i<length ls \<Longrightarrow>
   ((aux (ls!i)) ch_id) \<subseteq># channel_messages  ch_id aux ls"
 unfolding channel_messages_def using in_set_messages_in_channel[of i ls ] by auto

lemma union_fold_eq_add_sub:
  assumes a0:"i< length (ls::'a multiset list)"
  shows "fold (\<lambda>m ms. ms + m) ls s = (fold (\<lambda>m ms. ms + m) ls s - ls!i) + ls!i"
 using subset_mset.le_imp_diff_is_add channel_in_union[OF a0] by auto


lemma aux_list_3:
 assumes a0: "i<length ls" and
         a1: "length ls - (i + 1) = k"
 shows "\<exists>ls1 ls2. ls = ls1@[ls!i]@ls2 \<and> length ls1 = i \<and> length ls2 = length ls - i - 1"

using a0 a1  
proof (induct k arbitrary: ls i)
 case 0 thus ?case using take_Suc_conv_app_nth by force   
next
 case (Suc k)      
   then obtain i' where i':"i'=Suc i \<and> i' < length ls" using Suc
     by (metis Suc_eq_plus1 Suc_lessI diff_self_eq_0 less_nat_zero_code zero_less_Suc)
   moreover then have "length ls - (i' + 1) = k" using Suc(3) by auto
   ultimately obtain ls1 ls2 where "ls = ls1 @ [ls ! i'] @ ls2 \<and> length ls1 = i' \<and> length ls2 = length ls - i' - 1"  
     using Suc (1) by fastforce    
   moreover then obtain ls1' where "ls1 = ls1'@[ls!i]"  using i' Suc(2)
     by (metis append_eq_conv_conj hd_drop_conv_nth take_hd_drop) 
   ultimately have "ls = ls1'@[ls!i]@([ls!i']@ls2) \<and> length ls1' = i \<and> 
                    length ([ls!i']@ls2) = length ls - i - 1" using i' by auto
   thus ?case by fastforce
 qed


lemma eq_ls1_ls2:
  assumes a0:"i<length (ls::'a multiset list)" and
     a1: "length ls = length ls'" and
     a2: "\<forall>i'<length ls. i' \<noteq> i \<longrightarrow> ls!i' = ls'!i'"
  shows "\<exists>ls1 ls2. ls = ls1@[ls!i]@ls2 \<and> ls' = ls1@[ls'!i]@ ls2 \<and> 
         length ls1 = i \<and> length ls2 = length ls - i - 1"
proof -
obtain ls1 ls2 where 
  ls1:"ls = ls1@[ls!i]@ls2 \<and> length ls1 = i \<and> length ls2 = length ls - i - 1" 
    using a0 aux_list_3 by metis
  also obtain ls1' ls2' where 
  ls1':"ls' = ls1'@[ls'!i]@ ls2' \<and> length ls1' = i \<and> length ls2' = length ls' - i - 1" using a0 a1 aux_list_3 by metis
  ultimately have "ls1=ls1' \<and> ls2=ls2'"
  proof-
    have ls1_eq_len:"length ls1=length ls1'" using a0 a1 ls1 ls1' by auto
    have ls2_eq_len:"length ls2 = length ls2'" using a0 a1 ls1 ls1' by auto 
    have i_less_ls:"\<forall>i'<i. i'< length ls" using a0 by auto
    have "ls1=ls1'" 
    proof -
      have "\<forall>i'<i. ls1!i' = ls1'!i'" using ls1 ls1' i_less_ls a2
        by (metis cancel_comm_monoid_add_class.diff_cancel not_less0 nth_append zero_less_diff)  
      thus ?thesis using ls1_eq_len ls1 by (simp add: nth_equalityI) 
    qed 
    also have "ls2=ls2'"
    proof -      
      have "\<forall>i'<length ls - i - 1. ls2!i' = ls!(i+i'+1)" 
        using ls1
        by (metis Suc_eq_plus1 add_Suc_right append_Cons append_Nil nth_Cons_Suc nth_append_length_plus)
      also have "\<forall>i'<length ls - i - 1. ls2'!i' = ls'!(i+i'+1)" 
        using ls1'
        by (metis Suc_eq_plus1 add_Suc_right append_Cons append_Nil nth_Cons_Suc nth_append_length_plus)
      ultimately have "\<forall>i'<length ls - i - 1. ls2!i' = ls2'!i'" using a1 a2
        by auto 
      thus ?thesis using ls2_eq_len ls1' ls1 by (simp add: nth_equalityI) 
    qed
    ultimately show ?thesis by auto
  qed
  thus ?thesis using ls1 ls1' by fastforce
qed 


lemma remove_diff_eq:
  assumes a0:"i<length (ls::'a multiset list)" and
     a1: "length ls = length ls'" and
     a2: "\<forall>i'<length ls. i' \<noteq> i \<longrightarrow> ls!i' = ls'!i'" 
  shows "(fold (\<lambda>m ms. ms + m) ls s) - (ls ! i) = (fold (\<lambda>m ms. ms + m) ls' s) - (ls' ! i)"
proof -
  obtain ls1 ls2 where 
   ls:"ls = ls1@(ls!i#ls2) \<and> ls' = ls1@(ls'!i# ls2) \<and> 
    length ls1 = i \<and> length ls2 = length ls - i - 1" using eq_ls1_ls2[OF a0 a1 a2] by auto
  then have "(fold (\<lambda>m ms. ms + m) ls s) = 
     fold (\<lambda>m ms. ms + m)  ls1 {#} + ls!i + fold (\<lambda>m ms. ms + m) ls2 s" 
    using concat_fold1 union_fold by (metis union_assoc) 
  also have "(fold (\<lambda>m ms. ms + m) ls' s) = 
     fold (\<lambda>m ms. ms + m)  ls1 {#} + ls'!i + fold (\<lambda>m ms. ms + m) ls2 s"
    using ls concat_fold1 union_fold by (metis union_assoc)
  ultimately show ?thesis
    by (metis (no_types, lifting) add_implies_diff union_assoc union_commute) 
qed

lemma add_msg_rec:
  assumes a0:"r1 + m = r2" and
          a1:"m \<subseteq># s - (r1 -r0)" and
          a2:"r1 - r0 \<subseteq># s" and
          a3:"r0 \<subseteq># r1" 
  shows "r2 - r0 \<subseteq># s"
using a0 a1 a2 a3 
  by (simp add: subset_mset.le_diff_conv2 union_commute)
    
lemma add_msg_send:
  assumes a0:"r\<subseteq># b + (s1 - s0)" and
          a1:"s0 \<subseteq># s1"                   
  shows "r \<subseteq># b + ((s1+{# m #}) - s0)"
proof -
  have "r - b \<subseteq># s1 - s0 + {#m#}"
    by (metis (no_types) a0 add.commute mset_subset_eq_add_left subset_eq_diff_conv subset_mset.order.trans)
  then show ?thesis
    by (metis a1 add.commute subset_eq_diff_conv subset_mset.diff_add_assoc2)
qed
  
  
lemma same_message_channel:
 assumes 
        a1:"length ls = length ls'" and
        a2:"\<forall>i'. i' \<noteq> i \<longrightarrow> aux_msg (ls ! i') ch = aux_msg (ls' ! i') ch" and
        a3: "aux_msg (ls ! i) ch = aux_msg (ls' ! i) ch" 
 shows
    "channel_messages  ch  aux_msg ls  =
      channel_messages  ch aux_msg ls'"
proof -
  let ?ls="(map (\<lambda>i. aux_msg i ch) ls)"
  let ?ls' = "(map (\<lambda>i. aux_msg i ch) ls')"  
  have a1:"length ?ls = length ?ls'" using a1 by auto
  moreover have a2:"\<forall>i'<length ?ls. ?ls!i' = ?ls'!i'" using  a1 a2 a3 by auto
  ultimately have "?ls = ?ls'" by (simp add: nth_equalityI) 
  thus ?thesis unfolding channel_messages_def by auto   
qed

lemma add_message_channel:
 assumes a0:"i<length ls" and
        a1:"length ls = length ls'" and
        a2:"\<forall>i'. i' \<noteq> i \<longrightarrow> aux_msg (ls ! i') ch = aux_msg (ls' ! i') ch" and
        a3: "aux_msg (ls' ! i) ch = aux_msg (ls ! i) ch + mess" 
 shows
    "channel_messages  ch  aux_msg ls  + mess =
      channel_messages  ch aux_msg ls'"
unfolding channel_messages_def 
proof -
  let ?ls="(map (\<lambda>i. aux_msg i ch) ls)"
  let ?ls' = "(map (\<lambda>i. aux_msg i ch) ls')"
  have a0:"i<length ?ls" using a0 by auto
  have a1:"length ?ls = length ?ls'" using a1 by auto
  have a2:"\<forall>i'<length ?ls. i' \<noteq> i \<longrightarrow> ?ls!i' = ?ls'!i'" using a0 a1 a2 by auto
  obtain ls1 ls2 where 
   ls:"?ls = ls1@(?ls!i#ls2) \<and> ?ls' = ls1@(?ls'!i# ls2) \<and> 
    length ls1 = i \<and> length ls2 = length ?ls - i - 1" using eq_ls1_ls2[OF a0 a1 a2]  by auto
  have ls_eq:"(fold (\<lambda>m ms. ms + m) ?ls {#}) =  
             fold (\<lambda>m ms. ms + m)  ls1 {#} + ?ls!i + fold (\<lambda>m ms. ms + m) ls2 {#}" and
       ls'_eq:"(fold (\<lambda>m ms. ms + m) ?ls' {#}) =  
             fold (\<lambda>m ms. ms + m)  ls1 {#} + ?ls'!i + fold (\<lambda>m ms. ms + m) ls2 {#}"
    by (metis  ls concat_fold1 union_fold union_assoc)+
  also have ls_map:"?ls!i = aux_msg (ls ! i) ch \<and> ?ls'!i = aux_msg(ls'!i) ch" using a2 a0 a1 by auto
  ultimately show "fold (\<lambda>m ms. ms + m) ?ls {#} + mess = fold (\<lambda>m ms. ms + m) ?ls' {#}"   
  proof -
    have "fold (\<lambda>m ma. ma + m) (map (\<lambda>l. aux_msg l ch) ls) {#} + mess = 
        fold (\<lambda>m ma. ma + m) ls1 {#} + map (\<lambda>l. aux_msg l ch) ls ! i + (fold (\<lambda>m ma. ma + m) ls2 {#} + mess)"
    using ls_eq union_assoc by auto
    then have "fold (\<lambda>m ma. ma + m) (map (\<lambda>l. aux_msg l ch) ls) {#} + mess = 
              fold (\<lambda>m ma. ma + m) ls1 {#} + aux_msg (ls ! i) ch + (mess + fold (\<lambda>m ma. ma + m) ls2 {#})"
      by (simp add:ls_map union_commute)
    then show ?thesis
      by (simp add: a3 ls'_eq ls_map union_assoc)
    qed  
qed


definition channel_sent_messages :: "channel_id \<Rightarrow> (nat \<Rightarrow> channel_id \<Rightarrow> Message multiset) \<Rightarrow> locals list \<Rightarrow> Message multiset"
where                                      
"channel_sent_messages ch_id msgs ls \<equiv> (channel_messages ch_id a_que_aux ls) - (channel_messages ch_id msgs [0..< (length ls)])"
                                             
definition channel_received_messages :: "channel_id \<Rightarrow>(nat => channel_id \<Rightarrow> Message multiset) \<Rightarrow> locals list \<Rightarrow> Message multiset"
where
"channel_received_messages ch_id msgs ls \<equiv> channel_messages  ch_id r_que_aux ls - (channel_messages ch_id msgs [0..< (length ls)])"


definition ch_spec
where
"ch_spec B adds rems ch_id x \<equiv>
 let ch = the (chans (communication_' x) ch_id) in
 channel_get_messages ch = 
  (B ch_id + channel_sent_messages  ch_id  adds (locals_' x) ) -
             channel_received_messages  ch_id  rems (locals_' x) \<and>
  channel_received_messages  ch_id rems (locals_' x) \<subseteq># 
    (B ch_id + channel_sent_messages ch_id adds  (locals_' x))
   (* \<and>
  channel_received_messages  ch_id  (locals_' x)  \<subseteq>#
   (B ch_id + channel_sent_messages  ch_id  (locals_' x)) \<and>
(size (channel_get_messages ch) \<le> 
   channel_size (get_channel conf ch_id))*)"
                        (*x s :==(f s1 s2 s3 s4) s *)
    
lemma "Q s = True \<Longrightarrow> card ({|s.  Q s|}) = 1" 
  by auto
 
 
definition channel_spec
where
"channel_spec B adds rems ch_id s \<equiv> 
   \<forall>ch. 
     (chans (communication_' s) ch_id = Some ch \<and> 
     ch_id_queuing conf ch_id \<longrightarrow>  
       ch_spec B adds rems ch_id s)
"


lemma channel_spec_intro:
 "\<forall>ch.  
     (chans (communication_' x) ch_id) = Some ch \<and> 
     ch_id_queuing conf ch_id  \<longrightarrow> 
   ch_spec B adds rems ch_id  x \<Longrightarrow>
  channel_spec B adds rems ch_id x"
unfolding channel_spec_def ch_spec_def by fastforce

lemma channel_spec_dest1:
  "channel_spec B  adds rems ch_id x \<Longrightarrow>
    (chans (communication_' x) ch_id) = Some ch \<and> 
     ch_id_queuing conf ch_id  \<longrightarrow>  
    ch_spec B  adds rems ch_id x"
unfolding channel_spec_def ch_spec_def by fastforce

lemma channel_spec_dest2:
    "channel_spec B  adds rems ch_id x \<Longrightarrow>
    (chans (communication_' x) ch_id) = Some ch \<and> 
     ch_id_queuing conf ch_id  \<Longrightarrow> 
    ch_spec B  adds rems ch_id x"
unfolding channel_spec_def ch_spec_def by fastforce


subsection {*definitions and lemmas on constrainings over local and comm fields
             to preserve channel spec*}
text{* preserves\_locals\_constr establishes local variables to the component and the enviroment
       that cannot modified for correctness of the specification 
       locals: evnt (event being executed); pt (port where the operation is carried out);
               and aux_msg (auxiliary variable to verify the queue. This does not have necessary 
               to be for all i'. i\<noteq>i') as reflected by preserves_locals_constr'*}
definition preserves_locals_constr
where
"preserves_locals_constr  \<equiv> 
    {(x,x',i). length (locals_' x) =  length (locals_' x') \<and>
               (\<forall>i'. (i\<noteq>i' \<longrightarrow> evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                                pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                                
                                (a_que_aux ((locals_' x)!i') = a_que_aux ((locals_' x')!i')) \<and>
                                (r_que_aux ((locals_' x)!i') = r_que_aux ((locals_' x')!i'))) \<and>
                     (i=i' \<longrightarrow> evnt ((locals_' x)!i) = evnt ((locals_' x')!i) \<and>
                                pt ((locals_' x)!i) = pt ((locals_' x')!i) ))
   }
"

definition preserves_locals_constr'
where
"preserves_locals_constr'  \<equiv> 
    {(x,x',i). length (locals_' x) =  length (locals_' x') \<and>
               (\<forall>i'. evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                      pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                     
                     a_que_aux ((locals_' x)!i') (port_channel conf (pt ((locals_' x)!i)))  = 
                     a_que_aux ((locals_' x')!i') (port_channel conf (pt ((locals_' x)!i))) \<and>
                      r_que_aux ((locals_' x)!i') (port_channel conf (pt ((locals_' x)!i)))  = 
                      r_que_aux ((locals_' x')!i') (port_channel conf (pt ((locals_' x)!i))) )
   }
"

lemma preserves_locals'_D1:
  "(x,x',i)\<in> preserves_locals_constr' \<Longrightarrow> 
    length (locals_' x) =  length (locals_' x')
  "
 unfolding preserves_locals_constr'_def by auto

lemma preserves_locals'_D2:
  "(x,x',i)\<in> preserves_locals_constr' \<Longrightarrow> 
    (\<forall>i'. evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
          pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                   
         a_que_aux ((locals_' x)!i') (port_channel conf (pt ((locals_' x)!i)))  = 
         a_que_aux ((locals_' x')!i') (port_channel conf (pt ((locals_' x)!i))) \<and>
          r_que_aux ((locals_' x)!i') (port_channel conf (pt ((locals_' x)!i)))  = 
          r_que_aux ((locals_' x')!i') (port_channel conf (pt ((locals_' x)!i))) )
  "
unfolding preserves_locals_constr'_def by fastforce

lemma preserves_locals'_D3:
  "(x,x',i')\<in> preserves_locals_constr' \<Longrightarrow>        
      a_que_aux ((locals_' x)!i') (port_channel conf (pt ((locals_' x)!i')))  = 
     a_que_aux ((locals_' x')!i') (port_channel conf (pt ((locals_' x)!i'))) \<and>
      r_que_aux ((locals_' x)!i') (port_channel conf (pt ((locals_' x)!i')))  = 
      r_que_aux ((locals_' x')!i') (port_channel conf (pt ((locals_' x)!i'))) 
  "
unfolding preserves_locals_constr'_def by fastforce

lemma preserv_locals_sim'_a1: 
  "(x,x',i) \<in> preserves_locals_constr' \<Longrightarrow>
   (x',x,i) \<in> preserves_locals_constr'"
proof -
  assume a0:"(x,x',i) \<in> preserves_locals_constr'"       
  thus ?thesis unfolding preserves_locals_constr'_def 
  apply auto by metis+
qed

lemma preserv_locals_sim': 
     "(x,x',i) \<in> preserves_locals_constr' \<longleftrightarrow>
      (x',x,i) \<in> preserves_locals_constr'"
using preserv_locals_sim'_a1 by metis

lemma preserves_locals_D1:
  "(x,x',i)\<in> preserves_locals_constr \<Longrightarrow> 
    length (locals_' x) =  length (locals_' x')
  "
 unfolding preserves_locals_constr_def by auto

lemma preserves_locals_D2:
  "(x,x',i)\<in> preserves_locals_constr \<Longrightarrow> 
     \<forall>i'. (i\<noteq>i' \<longrightarrow> evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                    pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                    
                    a_que_aux ((locals_' x)!i')  = 
                    a_que_aux ((locals_' x')!i') \<and>
                    r_que_aux ((locals_' x)!i')  = 
                    r_que_aux ((locals_' x')!i') )
  "
unfolding preserves_locals_constr_def by fastforce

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
             (\<forall>i'. (i\<noteq>i' \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                               pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                               
                               a_que_aux ((locals_' x)!i')  = 
                                a_que_aux ((locals_' x')!i') \<and>
                                r_que_aux ((locals_' x)!i')  = 
                               r_que_aux ((locals_' x')!i')) \<and>
                   (i=i' \<longrightarrow> evnt ((locals_' x)!i) = evnt ((locals_' x')!i) \<and>
                                pt ((locals_' x)!i) = pt ((locals_' x')!i)))
                               "
  unfolding preserves_locals_constr_def by fastforce
  then have l:"length (locals_' x') =  length (locals_' x)" by auto
  have "(\<forall>i'. (i\<noteq>i' \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                         pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                         
                         a_que_aux ((locals_' x)!i')  = 
                          a_que_aux ((locals_' x')!i') \<and>
                          r_que_aux ((locals_' x)!i')  = 
                          r_que_aux ((locals_' x')!i') ) \<and>
               (i=i' \<longrightarrow> evnt ((locals_' x')!i) = evnt ((locals_' x)!i) \<and>
                         pt ((locals_' x')!i) = pt ((locals_' x)!i)))"
  using a1 by fastforce 
  thus ?thesis using l unfolding preserves_locals_constr_def by auto
qed

lemma aux_eq: "(x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
               (a_que_aux ((locals_' x)!i) = a_que_aux ((locals_' x')!i)) \<and>
               (r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i)) \<Longrightarrow>
               \<forall>i. (a_que_aux ((locals_' x)!i) = a_que_aux ((locals_' x')!i)) \<and>
                   (r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i))"
using preserves_locals_D2 by fastforce

lemma preserv_locals_sim: 
     "(x,x',i) \<in> preserves_locals_constr \<longleftrightarrow>
      (x',x,i) \<in> preserves_locals_constr"
using preserv_locals_sim_a1 by metis

definition preserves_comm_constr
where
"preserves_comm_constr  \<equiv> 
   {(x,x',ch). (\<forall>ch'. ch\<noteq>ch' \<longrightarrow> (chans (communication_' x) ch') = 
                                  (chans (communication_' x') ch')) \<and>
                ports (communication_' x) = ports (communication_' x')}
"

lemma preserv_comm_sim_a1: 
    "(x,x',ch) \<in> preserves_comm_constr \<Longrightarrow>
     (x',x,ch) \<in> preserves_comm_constr"
proof -
  {
   assume a0:"(x,x',ch) \<in> preserves_comm_constr" 
   then have channels:
   "(\<forall>ch'. (ch\<noteq>ch'\<longrightarrow> (chans (communication_' x)) ch' =  (chans (communication_' x')) ch')) \<and>
           ports (communication_' x) = ports (communication_' x')"
     using a0 unfolding preserves_comm_constr_def by auto  
    then show "(x',x,ch) \<in> preserves_comm_constr"
    unfolding preserves_comm_constr_def by fastforce    
  }
qed

lemma preserv_comm_sim:
   "(x',x,ch) \<in> preserves_comm_constr \<longleftrightarrow>
    (x,x',ch) \<in> preserves_comm_constr"
using preserv_comm_sim_a1
by metis 

lemma preserves_comm_D2:"
       (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>
       \<forall>ch_id'. ch_id\<noteq>ch_id' \<longrightarrow> (chans (communication_' x)) ch_id' =  
                                 (chans (communication_' x')) ch_id'"
unfolding preserves_comm_constr_def
by auto

lemma preserves_comm_D3:"
       (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>
       ports (communication_' x) = ports (communication_' x')"
unfolding preserves_comm_constr_def
by auto

text{* lemmas on modifying the auxiliar set of messages*}



lemma channel_messages_eq:
     "
     (x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
    a_que_aux ((locals_' x1)!i) ch  = a_que_aux ((locals_' y1)!i) ch \<and>
    r_que_aux ((locals_' x1)!i) ch  = r_que_aux ((locals_' y1)!i) ch \<Longrightarrow>
     (channel_messages  ch a_que_aux (locals_' x1)) = 
       (channel_messages  ch a_que_aux (locals_' y1)) \<and>
       (channel_messages  ch r_que_aux (locals_' x1)) = 
       (channel_messages  ch r_que_aux (locals_' y1))"
proof-
  assume 
         a1: "(x1,y1,i) \<in> preserves_locals_constr" and
         a2: "(a_que_aux ((locals_' x1)!i) ch  = 
              a_que_aux ((locals_' y1)!i) ch) \<and>
              (r_que_aux ((locals_' x1)!i) ch  = 
              r_que_aux ((locals_' y1)!i) ch)"
  then have "\<forall>i'. i\<noteq>i' \<longrightarrow>  evnt ((locals_' x1)!i') = evnt ((locals_' y1)!i') \<and>
                             pt ((locals_' x1)!i') = pt ((locals_' y1)!i') \<and>                             
                             a_que_aux ((locals_' x1)!i') ch = 
                             a_que_aux ((locals_' y1)!i') ch \<and>
                             r_que_aux ((locals_' x1)!i') ch  = 
                             r_que_aux ((locals_' y1)!i') ch"
    using preserves_locals_D2 by auto
  moreover have "pt ((locals_' x1)!i) = pt ((locals_' y1)!i)" 
    using a1 preserves_locals_D3 by auto  
  moreover have "evnt ((locals_' x1) ! i) = evnt ((locals_' y1)  ! i)"
    using preserves_locals_D3 a1 by auto
 
  ultimately have "(\<forall>i'<length (locals_' x1).
                  evnt ((locals_' x1) ! i') = evnt ((locals_' y1)  ! i') \<and>
                  a_que_aux ((locals_' x1)!i') ch = 
                 a_que_aux ((locals_' y1)!i') ch \<and>
                 r_que_aux ((locals_' x1)!i') ch = 
                 r_que_aux ((locals_' y1)!i') ch \<and> 
                  pt ((locals_' x1) ! i') = pt ((locals_' y1)  ! i'))"
  using a2  by auto  
  also have "length (locals_' x1) = length (locals_' y1)" using preserves_locals_D1 a1 by auto 
  ultimately show ?thesis using   preserves_locals_D1
    by (simp add: same_channel_messages) 
qed

  
  lemma channel_messages_eq':
     "
     (x1,y1,i) \<in> preserves_locals_constr'  \<Longrightarrow>   
 
     (channel_messages  (port_channel conf (pt ((locals_' x1)!i))) a_que_aux (locals_' x1)) = 
       (channel_messages  (port_channel conf (pt ((locals_' x1)!i))) a_que_aux (locals_' y1)) \<and>
       (channel_messages  (port_channel conf (pt ((locals_' x1)!i))) r_que_aux (locals_' x1)) = 
       (channel_messages  (port_channel conf (pt ((locals_' x1)!i))) r_que_aux (locals_' y1))"
proof-
  assume 
         a1: "(x1,y1,i) \<in> preserves_locals_constr'"    
  then have a2:"\<forall>i'.  evnt ((locals_' x1)!i') = evnt ((locals_' y1)!i') \<and>
                   pt ((locals_' x1)!i') = pt ((locals_' y1)!i') \<and>                             
                   a_que_aux ((locals_' x1)!i') (port_channel conf (pt ((locals_' x1)!i))) = 
                   a_que_aux ((locals_' y1)!i') (port_channel conf (pt ((locals_' x1)!i))) \<and>
                   r_que_aux ((locals_' x1)!i') (port_channel conf (pt ((locals_' x1)!i)))  = 
                   r_que_aux ((locals_' y1)!i') (port_channel conf (pt ((locals_' x1)!i)))"
    using preserves_locals'_D2 by auto
  moreover have "pt ((locals_' x1)!i) = pt ((locals_' y1)!i)" 
    using a1 unfolding preserves_locals_constr'_def by auto  
  moreover have "evnt ((locals_' x1) ! i) = evnt ((locals_' y1)  ! i)"
    using  a1 unfolding preserves_locals_constr'_def by auto
 
  ultimately have "(\<forall>i'<length (locals_' x1).
                  evnt ((locals_' x1) ! i') = evnt ((locals_' y1)  ! i') \<and>
                  a_que_aux ((locals_' x1)!i') (port_channel conf (pt ((locals_' x1)!i))) = 
                 a_que_aux ((locals_' y1)!i') (port_channel conf (pt ((locals_' x1)!i))) \<and>
                 r_que_aux ((locals_' x1)!i') (port_channel conf (pt ((locals_' x1)!i))) = 
                 r_que_aux ((locals_' y1)!i') (port_channel conf (pt ((locals_' x1)!i))) \<and> 
                  pt ((locals_' x1) ! i') = pt ((locals_' y1)  ! i'))"
  using a2  by auto  
  also have "length (locals_' x1) = length (locals_' y1)" using preserves_locals'_D1 a1 by auto 
  ultimately show ?thesis using   preserves_locals'_D1
    by (simp add: same_channel_messages) 
qed


  
lemma  add_channel_message_evnt:
  " i<length (locals_' x) \<Longrightarrow>           
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) ch =  aux_msg (locals_' x ! i) ch + mess \<Longrightarrow>  
  aux_msg = a_que_aux \<or> aux_msg = r_que_aux \<Longrightarrow>                             
      channel_messages  ch aux_msg (locals_' x)  + mess  =
              channel_messages  ch aux_msg (locals_' x') 
"
proof -
assume a0:"i<length (locals_' x)" and                             
       a1:  "(x,x',i) \<in> preserves_locals_constr" and
       a2: "aux_msg ((locals_' x')!i) ch =  aux_msg (locals_' x ! i) ch + mess" and
       a3: "aux_msg = a_que_aux \<or> aux_msg = r_que_aux" 
  have other_locals_eq:"\<forall>i'. i'\<noteq>i \<longrightarrow> evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                    pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                    
                    aux_msg ((locals_' x)!i') ch = 
                    aux_msg ((locals_' x')!i') ch"
  using preserves_locals_D2[OF a1] a3  by fastforce    
  then have other_aux_msg_eq:"\<forall>i'. i'\<noteq>i \<longrightarrow>
                    aux_msg ((locals_' x)!i') ch = aux_msg ((locals_' x')!i') ch"
    by auto  
  have len:"length (locals_' x) = length (locals_' x')" using preserves_locals_D1[OF a1] by auto
  have assig: "aux_msg ((locals_' x')!i) ch =  aux_msg (locals_' x ! i) ch  + mess" 
    using a2 by auto
  show ?thesis 
  using  a0 other_aux_msg_eq assig add_message_channel[OF a0 len _, of aux_msg ch mess] by auto  
qed

lemma  add_channel_message_not_evnt:
  "         
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>   
  aux_msg = a_que_aux \<or> aux_msg = r_que_aux \<Longrightarrow>
  aux_msg ((locals_' x)!i) ch =  aux_msg ((locals_' x')!i) ch \<Longrightarrow>                                
      channel_messages  ch aux_msg (locals_' x) =
      channel_messages  ch aux_msg (locals_' x')  
"
proof -
assume a0:  " (x,x',i) \<in> preserves_locals_constr" and
       a1: "aux_msg = a_que_aux \<or> aux_msg = r_que_aux" and 
       a2: "aux_msg ((locals_' x)!i) ch =  aux_msg ((locals_' x')!i) ch"            
  have other_locals_eq:"\<forall>i'. i'\<noteq>i \<longrightarrow> evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                    pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                    
                    aux_msg ((locals_' x)!i') ch = 
                    aux_msg ((locals_' x')!i') ch"
  using preserves_locals_D2[OF a0] a1  by fastforce 
  then have other_aux_msg_eq:"\<forall>i'. i'\<noteq>i \<longrightarrow>
                    aux_msg ((locals_' x)!i') ch = aux_msg ((locals_' x')!i') ch"
    by auto 
  have len:"length (locals_' x) = length (locals_' x')" using preserves_locals_D1[OF a0] by auto
  thus ?thesis using same_message_channel[OF len, of i aux_msg ch] other_aux_msg_eq a2 by auto
qed 

text{* Lemmas on the preservation of ch_spec and channel_spec when modifying abstract states 
       it is assumed that locals constrains are not changed*}

text{*not modifying the queue communication nor the auxiliary variable preserves
     ch\_spec and channel\_spec this is the weakest precondition that satisfies
    the relation*}

subsection {* Specification of the Rely Guarantee *}


lemma ch_spec_eq:  
    "chans (communication_' x1) =chans (communication_' y1) \<Longrightarrow>
     (x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
     a_que_aux ((locals_' x1)!i) ch = a_que_aux ((locals_' y1)!i) ch \<Longrightarrow>
     r_que_aux ((locals_' x1)!i) ch = r_que_aux ((locals_' y1)!i) ch \<Longrightarrow>     
     ch_spec B  adds rems ch x1 \<Longrightarrow> ch_spec B  adds rems ch y1"
proof -
  assume a0:"chans (communication_' x1) =chans(communication_' y1)" and
         a1:"(x1,y1,i) \<in> preserves_locals_constr" and
         a2:"a_que_aux ((locals_' x1)!i) ch = a_que_aux ((locals_' y1)!i) ch" and
         a3: "r_que_aux ((locals_' x1)!i) ch = r_que_aux ((locals_' y1)!i) ch" and
         a4:"ch_spec B  adds rems ch x1"
   have 
     eq_channel_message1:
       "channel_messages  ch  a_que_aux (locals_' x1)  = 
         channel_messages  ch a_que_aux (locals_' y1)" and
     eq_channel_message2:
       "channel_messages  ch  r_que_aux (locals_' x1)  = 
         channel_messages  ch r_que_aux (locals_' y1)"
     using channel_messages_eq a0 a1 a2 a3   by auto
    thus ?thesis using a2 a3 a0 a4 unfolding ch_spec_def 
          channel_received_messages_def channel_sent_messages_def
      using a1 preserves_locals_D1 by fastforce
qed

lemma channel_spec_eq:  
    "chans (communication_' x1) =chans(communication_' y1) \<Longrightarrow>
     (x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
     a_que_aux ((locals_' x1)!i)  = a_que_aux ((locals_' y1)!i)  \<Longrightarrow>
     r_que_aux ((locals_' x1)!i)  = r_que_aux ((locals_' y1)!i)  \<Longrightarrow>
     channel_spec B  adds rems ch_id x1 \<Longrightarrow>
     channel_spec B  adds rems ch_id y1"
using ch_spec_eq channel_spec_dest2 channel_spec_intro preserves_locals_D3 by fastforce 


lemma channel_not_queport_full_size:
" state_conf  x \<Longrightarrow>  
  ch_spec B adds rems ch_id x \<Longrightarrow>    
  \<not> port_full conf (communication_' x) p_id \<Longrightarrow>
  p_queuing conf p_id \<Longrightarrow>  
  port_in_channel conf p_id  ch_id \<Longrightarrow>
  (chans (communication_' x) ch_id) = Some ch \<Longrightarrow>
  size (channel_get_messages (channel_insert_message  ch m) ) \<le>
   channel_size (get_channel conf ch_id) 
 "
proof -
assume
   a0: "ch_spec B adds rems ch_id x" and
   a1: "\<not> port_full conf (communication_' x) p_id " and   
   a2: "p_queuing conf p_id" and
   a3: "port_in_channel conf p_id ch_id" and
   a4: "state_conf  x" and   
   a6: "(chans (communication_' x) ch_id) = Some ch"
   have not_channe_full:"\<not> channel_full conf (communication_' x) ch_id"
     using port_not_full_channel_not_full[OF a1 a3]  by auto   
   have "chan_queuing ch" 
     using a6 a2 a3 a4 port_channel ch_id_queuing_def option.sel p_queuing_def state_conf_def
     by metis (* by auto *)      
   then have " channel_get_bufsize (channel_insert_message ch m)
                = (channel_get_bufsize ch) + 1"
     using insert_message_inc_buf_size  
     by fastforce
   moreover have "\<not> (channel_size (get_channel conf ch_id)  = 
                      channel_get_bufsize ch)"
     using not_channe_full a6 port_in_channel_get_channel[OF a3]  port_channel
     unfolding channel_full_def
     by fastforce
   moreover have "size (channel_get_messages ch) \<le> 
                   channel_size (get_channel conf ch_id)"
     using Int_Collect a0 a6  unfolding ch_spec_def
     using option.sel order_refl
     using a3 channel_full_def channel_get_bufsize_def not_channe_full port_in_channel_get_channel by fastforce       
   ultimately show ?thesis unfolding channel_get_bufsize_def
     by auto           
 qed 
   
  (* lemma channel_not_queport_empty_size:
" state_conf  x \<Longrightarrow>  
  ch_spec B adds rems ch_id x \<Longrightarrow>      
  p_queuing conf p_id \<Longrightarrow>  
  port_in_channel conf p_id  ch_id \<Longrightarrow>
  (chans (communication_' x) ch_id) = Some ch \<Longrightarrow>
  size (channel_get_messages (channel_remove_message  ch m) ) \<le>
   channel_size (get_channel conf ch_id) 
 "
proof -
assume
   a0: "ch_spec B adds rems ch_id x" and   
   a2: "p_queuing conf p_id" and
   a3: "port_in_channel conf p_id ch_id" and
   a4: "state_conf  x" and   
   a6: "(chans (communication_' x) ch_id) = Some ch"     
   have "chan_queuing ch" 
     using a6 a2 a3 a4 port_channel ch_id_queuing_def option.sel p_queuing_def state_conf_def
     by metis (* by auto *)      
   then have " channel_get_bufsize (channel_remove_message ch m)
                \<le> (channel_get_bufsize ch)"
     using remove_message_less_eq_buf_size  
     by fastforce
   moreover have "size (channel_get_messages ch) \<le> 
                   channel_size (get_channel conf ch_id)"
     using Int_Collect a0 a6  unfolding ch_spec_def
     using option.sel order_refl
     using a3 channel_full_def channel_get_bufsize_def  port_in_channel_get_channel by fastforce       
   ultimately show ?thesis unfolding channel_get_bufsize_def
     by auto           
 qed *)
   
 subsection {* Properties on channel spec*}   
   text {* modifying the mutex preserves ch_spec*}
lemma local_constr_eq_que_ch_spec:
  "ch_spec B adds rems ch_id x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
    channel_get_messages (the (chans (communication_' x) ch_id)) = 
    channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>              
   a_que_aux ((locals_' x)!i) ch_id = a_que_aux ((locals_' x')!i) ch_id \<Longrightarrow>
   r_que_aux ((locals_' x)!i) ch_id  = r_que_aux ((locals_' x')!i) ch_id \<Longrightarrow>
   ch_spec B adds rems ch_id x'"
proof - 
  assume a1: "ch_spec B adds rems ch_id x" and 
         a2: "(x,x',i) \<in> preserves_locals_constr" and
         a3: " channel_get_messages (the (chans (communication_' x) ch_id)) = 
               channel_get_messages (the (chans (communication_' x') ch_id))" and       
         a4: "a_que_aux ((locals_' x)!i) ch_id  = a_que_aux ((locals_' x')!i) ch_id" and
         a5: "r_que_aux ((locals_' x)!i) ch_id = r_que_aux ((locals_' x')!i) ch_id"
   have " channel_messages  ch_id a_que_aux (locals_' x)  = 
          channel_messages  ch_id a_que_aux (locals_' x') \<and>
          channel_messages  ch_id r_que_aux (locals_' x)  = 
          channel_messages  ch_id r_que_aux (locals_' x')"        
    unfolding preserves_locals_constr_def
    using a2 channel_messages_eq a4 a5 by fastforce
   then show ?thesis using a1 a3 
     unfolding ch_spec_def channel_received_messages_def 
         channel_sent_messages_def Let_def
     using a2 preserves_locals_D1 by fastforce
qed



text {* modifying comm of ch=port\_quechannel (pt ((locals\_' x)!i)) 
       preserving locals const and comm constrains               
        preserves channel_spec of any channel different from  ch
      this helps to preserve the invariant when adding an element to the queue
     in ch and modifying the aux_msg proving that the event does not
      modify any ch'~= ch*}
(*lemma preserve_locals_comm_ch_spec_not_ch:
  "x\<in> channel_spec B adds rems ch_id \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow> 
   (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>  
   \<forall>ch_id'. ch_id \<noteq> ch_id' \<longrightarrow> 
         (a_que_aux ((locals_' x)!i) ch_id' = a_que_aux ((locals_' x')!i) ch_id')  \<and>
         (r_que_aux ((locals_' x)!i) ch_id' = r_que_aux ((locals_' x')!i) ch_id') \<Longrightarrow>           
   \<forall>ch_id' ch. ch_id'\<noteq>ch_id \<longrightarrow> 
      ((chans (communication_' x') ch_id') = Some ch \<and> 
        ch_id_queuing conf ch_id' \<and> channel_get_mutex ch = 0 \<longrightarrow>
         ch_spec B adds rems ch_id' x')"
proof-
  assume
  
  a1: "x\<in> channel_spec B adds rems ch_id" and 
  a2: "(x,x',i) \<in> preserves_locals_constr" and        
  a3: "(x,x',ch_id)\<in> preserves_comm_constr" and 
  a4: "\<forall>ch_id'. ch_id \<noteq> ch_id' \<longrightarrow> 
         (a_que_aux ((locals_' x)!i) ch_id' = a_que_aux ((locals_' x')!i) ch_id')  \<and>
         (r_que_aux ((locals_' x)!i) ch_id' = r_que_aux ((locals_' x')!i) ch_id')"   
  {fix ch_id' ch'   
   assume ass0:"ch_id'\<noteq>ch_id" and
          ass1:"channel_get_mutex ch' = 0 \<and> ch_id_queuing conf ch_id' \<and>
                (chans (communication_' x') ch_id') = Some ch'"  
   then have eq_chans:
      "(chans (communication_' x) ch_id') =
       (chans (communication_' x') ch_id')"  
     using preserves_comm_D2[OF a3] by auto  
   then have "channel_get_mutex ch' = 0 \<and> ch_id_queuing conf ch_id' \<and>
              (chans (communication_' x) ch_id') = Some ch'"
     using ass1 by auto   
   then have ch:"ch_spec B adds rems ch_id' x"  
     using a1 unfolding channel_spec_def ch_spec_def Let_def
     by fastforce    
   then have "ch_spec B  adds rems ch_id' x'" 
     using local_constr_eq_que_ch_spec[OF ch a2 ] eq_chans a4 ass0
     by auto
  } 
  thus ?thesis by auto
qed
  *)

text {*setting the mutex with a value different than zero 
       preserves channel_spec*}



text {* modifying the mutex to any value and preserving comm_constr for the enviroment
        (channel different than ch is not modified) satisfies  channel\_spec if ch\_spec*}
lemma local_constr_ch_spec_channel_spec:
  "
   channel_spec B adds rems ch_id x \<Longrightarrow>     
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
    channel_get_messages (the (chans (communication_' x) ch_id)) = 
    channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>       
   (a_que_aux ((locals_' x)!i) = a_que_aux ((locals_' x')!i)) \<and>
   (r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i)) \<Longrightarrow>
  \<exists>ch. chans (communication_' x) ch_id = Some ch \<Longrightarrow>
    channel_spec B adds rems ch_id x'"
proof -  
  assume 
         a1: "channel_spec B adds rems ch_id x" and 
         a2: "(x,x',i) \<in> preserves_locals_constr" and
         a3: "channel_get_messages (the (chans (communication_' x) ch_id)) = 
              channel_get_messages (the (chans (communication_' x') ch_id))" and        
         a5: "\<exists>ch. chans (communication_' x) ch_id = Some ch" and
         a6: "(a_que_aux ((locals_' x)!i) = a_que_aux ((locals_' x')!i)) \<and>
              (r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i))" 
  {fix ch'
   assume ass:"ch_id_queuing conf ch_id \<and> 
               (chans (communication_' x') ch_id) = Some ch'"  
   then have ch_x:"ch_spec B adds rems ch_id x" 
     using a5 a1 unfolding channel_spec_def by auto
   have "ch_spec B adds rems ch_id x'"
     using local_constr_eq_que_ch_spec[OF ch_x a2 a3] a6 a2 preserves_locals_D3 by force 
  } thus ?thesis  using a2 preserves_locals_D3 unfolding channel_spec_def ch_spec_def by fastforce
qed
  
  lemma local_constr_subset_aux1:
  "
   x\<in>\<lbrace>channel_messages ch_id rems [0..<length \<acute>locals] \<subseteq>#
        channel_messages ch_id r_que_aux \<acute>locals \<and>
        channel_messages ch_id adds [0..<length \<acute>locals] \<subseteq>#
        channel_messages ch_id a_que_aux \<acute>locals\<rbrace> \<Longrightarrow>     
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
   (a_que_aux ((locals_' x)!i) ch_id = a_que_aux ((locals_' x')!i) ch_id) \<and>
   (r_que_aux ((locals_' x)!i) ch_id = r_que_aux ((locals_' x')!i) ch_id) \<Longrightarrow>  
    channel_messages ch_id rems [0..<length (locals_' x)] \<subseteq>#
        channel_messages ch_id r_que_aux (locals_' x')"
proof -  
  assume 
         a1: "x\<in>\<lbrace>channel_messages ch_id rems [0..<length \<acute>locals] \<subseteq>#
                  channel_messages ch_id r_que_aux \<acute>locals \<and>
                  channel_messages ch_id adds [0..<length \<acute>locals] \<subseteq>#
                  channel_messages ch_id a_que_aux \<acute>locals\<rbrace>" and 
         a2: "(x,x',i) \<in> preserves_locals_constr" and         
         a6: "(a_que_aux ((locals_' x)!i) ch_id = a_que_aux ((locals_' x')!i) ch_id) \<and>
              (r_que_aux ((locals_' x)!i) ch_id = r_que_aux ((locals_' x')!i) ch_id)" 
  then show ?thesis
    by (simp add: add_channel_message_not_evnt preserves_locals_D1 preserves_locals_D3)
qed
  
  lemma local_constr_subset_aux2:
  "
   x\<in>\<lbrace>channel_messages ch_id rems [0..<length \<acute>locals] \<subseteq>#
        channel_messages ch_id r_que_aux \<acute>locals \<and>
        channel_messages ch_id adds [0..<length \<acute>locals] \<subseteq>#
        channel_messages ch_id a_que_aux \<acute>locals\<rbrace> \<Longrightarrow>     
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
   (a_que_aux ((locals_' x)!i) ch_id = a_que_aux ((locals_' x')!i) ch_id) \<and>
   (r_que_aux ((locals_' x)!i) ch_id = r_que_aux ((locals_' x')!i) ch_id) \<Longrightarrow>  
    channel_messages ch_id adds [0..<length (locals_' x')] \<subseteq>#
        channel_messages ch_id a_que_aux (locals_' x')"
proof -  
  assume 
         a1: "x\<in>\<lbrace>channel_messages ch_id rems [0..<length \<acute>locals] \<subseteq>#
                  channel_messages ch_id r_que_aux \<acute>locals \<and>
                  channel_messages ch_id adds [0..<length \<acute>locals] \<subseteq>#
                  channel_messages ch_id a_que_aux \<acute>locals\<rbrace>" and 
         a2: "(x,x',i) \<in> preserves_locals_constr" and         
         a6: "(a_que_aux ((locals_' x)!i) ch_id = a_que_aux ((locals_' x')!i) ch_id) \<and>
              (r_que_aux ((locals_' x)!i) ch_id = r_que_aux ((locals_' x')!i) ch_id)" 
  then show ?thesis
    by (simp add: add_channel_message_not_evnt preserves_locals_D1 preserves_locals_D3)
qed
  
lemma local_constr_subset_aux:
  "
   x\<in>\<lbrace>channel_messages ch_id rems [0..<length \<acute>locals] \<subseteq>#
        channel_messages ch_id r_que_aux \<acute>locals \<and>
        channel_messages ch_id adds [0..<length \<acute>locals] \<subseteq>#
        channel_messages ch_id a_que_aux \<acute>locals\<rbrace> \<Longrightarrow>     
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
   (a_que_aux ((locals_' x)!i) ch_id = a_que_aux ((locals_' x')!i) ch_id) \<and>
   (r_que_aux ((locals_' x)!i) ch_id = r_que_aux ((locals_' x')!i) ch_id) \<Longrightarrow>  
    x'\<in> \<lbrace>channel_messages ch_id rems [0..<length \<acute>locals] \<subseteq>#
        channel_messages ch_id r_que_aux \<acute>locals \<and>
        channel_messages ch_id adds [0..<length \<acute>locals] \<subseteq>#
        channel_messages ch_id a_que_aux \<acute>locals\<rbrace>"
proof -  
  assume 
         a1: "x\<in>\<lbrace>channel_messages ch_id rems [0..<length \<acute>locals] \<subseteq>#
                  channel_messages ch_id r_que_aux \<acute>locals \<and>
                  channel_messages ch_id adds [0..<length \<acute>locals] \<subseteq>#
                  channel_messages ch_id a_que_aux \<acute>locals\<rbrace>" and 
         a2: "(x,x',i) \<in> preserves_locals_constr" and         
         a6: "(a_que_aux ((locals_' x)!i) ch_id = a_que_aux ((locals_' x')!i) ch_id) \<and>
              (r_que_aux ((locals_' x)!i) ch_id = r_que_aux ((locals_' x')!i) ch_id)" 
  then show ?thesis
    by (simp add: add_channel_message_not_evnt preserves_locals_D1 preserves_locals_D3)
qed

text {* modifying the queue when the mutex is not zero preserves channel\_spec*}
lemma "c \<subseteq># (a+(b-d)) \<Longrightarrow> d\<subseteq># b  \<Longrightarrow> add_mset m (a + (b-d) - c) = a + ((add_mset m b)-d) -c "  
  by (metis add_mset_add_single mset_subset_eq_multiset_union_diff_commute union_mset_add_mset_right)

  
lemma atomic_tran_channel_ch_spec:
  "i< length (locals_' x) \<Longrightarrow> 
   state_conf x \<Longrightarrow>   
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>   
   channel_get_messages (the (chans (communication_' x) ch_id)) + {# m #} = 
     channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>   
   a_que_aux ((locals_' x')!i) ch_id = a_que_aux ((locals_' x)!i) ch_id + {#m#} \<Longrightarrow>   
   r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i) \<Longrightarrow>   
   (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>   
    port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>    
    p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
    ch_spec B adds rems ch_id x \<Longrightarrow>
   \<not> port_full conf (communication_' x) (pt(locals_' x!i)) \<Longrightarrow>
    channel_messages ch_id adds [0..<length (locals_' x)] \<subseteq># channel_messages  ch_id a_que_aux (locals_' x) \<Longrightarrow>
   (channel_messages ch_id r_que_aux (locals_' x) - channel_messages ch_id rems [0..<length (locals_' x)]) \<subseteq>#
    B ch_id + (channel_messages ch_id a_que_aux (locals_' x) - channel_messages ch_id adds [0..<length (locals_' x)])
   \<Longrightarrow>
   ch_spec B adds rems ch_id x'"
proof-        
 assume
   a0:"i< length (locals_' x)" and  
   a0':"state_conf x" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and  
   a3:"channel_get_messages (the (chans (communication_' x) ch_id)) + {# m #} = 
       channel_get_messages (the (chans (communication_' x') ch_id))" and
   a4:"a_que_aux ((locals_' x')!i) ch_id = a_que_aux ((locals_' x)!i) ch_id + {#m#}" and   
   a6:"r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i)" and   
   a7:"(x,x',ch_id)\<in> preserves_comm_constr" and
   a8:"port_in_channel conf (pt ((locals_' x)!i)) ch_id " and   
   a9:"p_queuing conf (pt (locals_' x ! i))" and
   a10: "ch_spec B adds rems ch_id x" and
   a11:"\<not> port_full conf (communication_' x) (pt(locals_' x!i))" and
   a12:" channel_messages ch_id adds [0..<length (locals_' x)] \<subseteq># channel_messages  ch_id a_que_aux (locals_' x)" and 
   a13:"(channel_messages ch_id r_que_aux (locals_' x) - channel_messages ch_id rems [0..<length (locals_' x)]) \<subseteq>#
    B ch_id + (channel_messages ch_id a_que_aux (locals_' x) - channel_messages ch_id adds [0..<length (locals_' x)])"
  have send_aux:"channel_messages  ch_id a_que_aux (locals_' x)  + {#m#}  = 
                 channel_messages ch_id a_que_aux (locals_' x')"  
    using add_channel_message_evnt[OF a0 a2] a4 by metis
  moreover have rec_aux:"channel_messages  ch_id r_que_aux (locals_' x) = 
                          channel_messages ch_id r_que_aux (locals_' x')"
    using add_channel_message_not_evnt[OF a2 _] a6  by fastforce
  moreover have x:"channel_messages ch_id rems [0..<length (locals_' x)] = channel_messages ch_id rems [0..<length (locals_' x')] \<and> 
                channel_messages ch_id adds [0..<length (locals_' x)] = channel_messages ch_id adds [0..<length (locals_' x')]"
    using a2 preserves_locals_D1 by fastforce   
  ultimately have "channel_get_messages (the (chans (communication_' x') ch_id)) = 
            (B ch_id + channel_sent_messages  ch_id adds (locals_' x')) -
                (channel_received_messages  ch_id rems (locals_' x'))"
    using a10 a3 a4 a3 a12  a13 unfolding channel_received_messages_def ch_spec_def
                channel_sent_messages_def multi_self_add_other_not_self  Let_def
    by (metis (no_types, lifting) add.assoc subset_mset.add_diff_assoc2)                                               
     
  moreover have 
    "channel_messages ch_id r_que_aux (locals_' x') - channel_messages ch_id rems [0..<length (locals_' x')]  
      \<subseteq># B ch_id + (channel_messages ch_id a_que_aux (locals_' x') - channel_messages ch_id adds [0..<length (locals_' x')])"
   using a10 a3 send_aux rec_aux a12 a13
    unfolding ch_spec_def channel_received_messages_def 
              channel_sent_messages_def  Let_def
    by (metis (no_types) a12 a13 ab_semigroup_add_class.add_ac(1) empty_le mset_subset_eq_multiset_union_diff_commute 
                         rec_aux send_aux subset_mset.add_increasing2 x)  
  moreover have 
   "size (channel_get_messages (the (chans (communication_' x') ch_id))) \<le> 
    channel_size (get_channel conf ch_id)"
   using a10 a3 a11 
    unfolding ch_spec_def
    by (metis a0' a10 a8 a9 channel_not_queport_full_size option.sel 
            p_queuing_chan_queuing queuing_insert_message)              
    
  ultimately show ?thesis 
    unfolding ch_spec_def Let_def channel_received_messages_def channel_sent_messages_def by auto     
qed  
  
lemma "r - ri \<subseteq># B + (s - si) \<Longrightarrow>
       s = s' \<Longrightarrow> r' = r - m \<Longrightarrow> m \<subseteq># B + (s - si) - (r - ri) \<Longrightarrow>
       r' - ri \<subseteq># B + (s' - si)
    "
  by (meson diff_subset_eq_self subset_eq_diff_conv subset_mset.order.trans)  
  
lemma atomic_tran_rem_channel_ch_spec:
  "i< length (locals_' x) \<Longrightarrow> 
   state_conf x \<Longrightarrow>   
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>      
   m \<subseteq># channel_get_messages (the (chans (communication_' x) ch_id)) \<Longrightarrow>
   channel_get_messages (the (chans (communication_' x) ch_id)) - m = 
     channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>   
   r_que_aux ((locals_' x')!i) ch_id = r_que_aux ((locals_' x)!i) ch_id + m \<Longrightarrow>   
   a_que_aux ((locals_' x)!i) = a_que_aux ((locals_' x')!i) \<Longrightarrow>   
   (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>   
    port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>    
    p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
    ch_spec B adds rems ch_id x \<Longrightarrow>
   channel_messages ch_id rems [0..<length (locals_' x)] \<subseteq># channel_messages  ch_id r_que_aux (locals_' x) \<Longrightarrow>
   (channel_messages ch_id r_que_aux (locals_' x) - channel_messages ch_id rems [0..<length (locals_' x)]) \<subseteq>#
    B ch_id + (channel_messages ch_id a_que_aux (locals_' x) - channel_messages ch_id adds [0..<length (locals_' x)])
   \<Longrightarrow>
   ch_spec B adds rems ch_id x'"
proof-        
 assume
   a0:"i< length (locals_' x)" and  
   a0':"state_conf x" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and 
   a3':"m \<subseteq># channel_get_messages (the (chans (communication_' x) ch_id))" and
   a3:"channel_get_messages (the (chans (communication_' x) ch_id)) - m = 
       channel_get_messages (the (chans (communication_' x') ch_id))" and
   a4:"r_que_aux ((locals_' x')!i) ch_id = r_que_aux ((locals_' x)!i) ch_id + m" and   
   a6:"a_que_aux ((locals_' x)!i) = a_que_aux ((locals_' x')!i)" and   
   a7:"(x,x',ch_id)\<in> preserves_comm_constr" and
   a8:"port_in_channel conf (pt ((locals_' x)!i)) ch_id " and   
   a9:"p_queuing conf (pt (locals_' x ! i))" and
   a10: "ch_spec B adds rems ch_id x" and 
   a12':" channel_messages ch_id rems [0..<length (locals_' x)] \<subseteq># channel_messages  ch_id r_que_aux (locals_' x)" and
   a13:"(channel_messages ch_id r_que_aux (locals_' x) - channel_messages ch_id rems [0..<length (locals_' x)]) \<subseteq>#
    B ch_id + (channel_messages ch_id a_que_aux (locals_' x) - channel_messages ch_id adds [0..<length (locals_' x)])"
  have send_aux:"channel_messages  ch_id r_que_aux (locals_' x)  + m  = 
                 channel_messages ch_id r_que_aux (locals_' x')"  
    using add_channel_message_evnt[OF a0 a2] a4 by metis
  moreover have rec_aux:"channel_messages  ch_id a_que_aux (locals_' x) = 
                          channel_messages ch_id a_que_aux (locals_' x')"
    using add_channel_message_not_evnt[OF a2 _] a6  by fastforce
  moreover have x:"channel_messages ch_id rems [0..<length (locals_' x)] = channel_messages ch_id rems [0..<length (locals_' x')] \<and> 
                channel_messages ch_id adds [0..<length (locals_' x)] = channel_messages ch_id adds [0..<length (locals_' x')]"
    using a2 preserves_locals_D1 by fastforce   
  ultimately have "channel_get_messages (the (chans (communication_' x') ch_id)) = 
            (B ch_id + channel_sent_messages  ch_id adds (locals_' x')) -
                (channel_received_messages  ch_id rems (locals_' x'))"
    using a10 a3 a4 a3  a12' a13 unfolding channel_received_messages_def ch_spec_def
                channel_sent_messages_def multi_self_add_other_not_self  Let_def
    by simp
  moreover have 
    "channel_messages ch_id r_que_aux (locals_' x') - channel_messages ch_id rems [0..<length (locals_' x')]  
      \<subseteq># B ch_id + (channel_messages ch_id a_que_aux (locals_' x') - channel_messages ch_id adds [0..<length (locals_' x')])"
   using a10 a3 send_aux rec_aux  a12' a13 a3'
    unfolding ch_spec_def channel_received_messages_def 
              channel_sent_messages_def  Let_def x
    by (metis add_msg_rec x)     
  (* moreover have 
   "size (channel_get_messages (the (chans (communication_' x') ch_id))) \<le> 
    channel_size (get_channel conf ch_id)"
   using a10 a3 a11 a0' a10 a8 a9 a3'
   unfolding ch_spec_def Let_def
     
    by (metis a0' a10 a8 a9 channel_not_queport_full_size option.sel 
            p_queuing_chan_queuing queuing_insert_message)   *)           
    
  ultimately show ?thesis 
    unfolding ch_spec_def Let_def channel_received_messages_def channel_sent_messages_def by auto     
qed  



text {* modifying the queue when the mutex is not zero preserves channel\_spec*}


lemma modify_que_channel_ch_spec1:
  " state_conf x \<Longrightarrow>
   ch_spec B adds rems ch_id x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow> 
    chans (communication_' x) ch_id = Some ch \<Longrightarrow>    
    chans (communication_' x') ch_id = Some ch' \<Longrightarrow>
   channel_get_messages ch + {# msg ((locals_' x')!i) #} =  
   channel_get_messages ch' \<Longrightarrow>
   (a_que_aux ((locals_' x)!i) = a_que_aux ((locals_' x')!i)) \<and>
   (r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i)) \<Longrightarrow>   
    port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>
    \<not> port_full conf (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow>
    p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>   
   (channel_messages ch_id r_que_aux (locals_' x) - channel_messages ch_id rems [0..<length (locals_' x)]) \<subseteq>#
    B ch_id + (channel_messages ch_id a_que_aux (locals_' x) - channel_messages ch_id adds [0..<length (locals_' x)]) \<Longrightarrow>
    channel_get_messages  ch' = 
      (B ch_id + channel_sent_messages  ch_id  adds (locals_' x')) - 
                channel_received_messages  ch_id rems (locals_' x')
                + {# msg ((locals_' x')!i) #} \<and>
      channel_received_messages  ch_id rems (locals_' x')  \<subseteq>#
        B ch_id + channel_sent_messages  ch_id adds (locals_' x') \<and>
      size (channel_get_messages ch') \<le> 
         channel_size (get_channel conf ch_id)"
proof-        
 assume 
  
   a0':"state_conf x" and
   a1:"ch_spec B adds rems ch_id x" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and 
   a3:" chans (communication_' x) ch_id = Some ch" and
   a4:" chans (communication_' x') ch_id = Some ch'" and
   a5:"channel_get_messages ch + {# msg ((locals_' x')!i) #} =  
       channel_get_messages ch'" and
   a6: "(a_que_aux ((locals_' x)!i) = a_que_aux ((locals_' x')!i)) \<and>
        (r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i))" and  
   a7:" port_in_channel conf (pt ((locals_' x)!i)) ch_id " and
   a8:"\<not> port_full conf (communication_' x) (pt (locals_' x ! i))" and
   a9:"p_queuing conf (pt (locals_' x ! i))" and   
   a10:"(channel_messages ch_id r_que_aux (locals_' x) - channel_messages ch_id rems [0..<length (locals_' x)]) \<subseteq>#
    B ch_id + (channel_messages ch_id a_que_aux (locals_' x) - channel_messages ch_id adds [0..<length (locals_' x)])" 
   
  also have len_locals:"length (locals_' x) = length (locals_' x')" 
    using a2 preserves_locals_D1 by fastforce
  ultimately have ev:"(channel_messages  ch_id a_que_aux (locals_' x)) = 
              (channel_messages  ch_id a_que_aux (locals_' x')) \<and>
              (channel_messages  ch_id r_que_aux (locals_' x)) = 
              (channel_messages  ch_id r_que_aux (locals_' x'))"
   using channel_messages_eq by fastforce
 then have "channel_get_messages ch' = 
      (B ch_id + channel_sent_messages ch_id adds  (locals_' x')) -
       channel_received_messages  ch_id  rems(locals_' x') + {# msg ((locals_' x')!i) #}"
   using   a1 a3  a5 len_locals
   unfolding ch_spec_def  
             channel_received_messages_def channel_sent_messages_def
   by simp             
 moreover have "channel_received_messages  ch_id rems (locals_' x') \<subseteq>#
                 B ch_id + channel_sent_messages ch_id adds (locals_' x')"
   using ev a1 a3 a10 len_locals
   unfolding channel_received_messages_def  
              channel_sent_messages_def ch_spec_def 
   by auto
 moreover have "(size (channel_get_messages ch') \<le> 
                  channel_size (get_channel conf ch_id))"
  proof -
    have ch_q:"chan_queuing ch" 
      using p_queuing_chan_queuing[OF a0' a9 a7] a3 by auto
    show ?thesis using queuing_insert_message[OF ch_q]
      using channel_not_queport_full_size[OF a0' a1 a8 a9 a7 a3] a5
      by metis
  qed
 ultimately show ?thesis by auto
qed

lemma modify_que_channel_ch_spec:
  "i< length (locals_' x) \<Longrightarrow> 
   state_conf x \<Longrightarrow>   
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>   
   channel_get_messages (the (chans (communication_' x) ch_id)) = 
     channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>   
   a_que_aux ((locals_' x')!i) ch_id = a_que_aux ((locals_' x)!i) ch_id + {#m#} \<Longrightarrow>   
   r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i) \<Longrightarrow>   
   (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>   
    port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>    
    p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
    channel_messages ch_id adds [0..<length (locals_' x)] \<subseteq># channel_messages  ch_id a_que_aux (locals_' x) \<Longrightarrow>
     channel_get_messages (the (chans (communication_' x) ch_id)) = 
            (B ch_id + channel_sent_messages ch_id adds (locals_' x)) -
                 channel_received_messages ch_id rems (locals_' x) +  {#m#} \<and>
             channel_received_messages ch_id  rems (locals_' x)  \<subseteq>#
             (B ch_id + channel_sent_messages  ch_id  adds (locals_' x)) \<and>
          (size (channel_get_messages (the (chans (communication_' x) ch_id))) \<le> 
             channel_size (get_channel conf ch_id)) \<Longrightarrow>
   ch_spec B adds rems ch_id x'"
proof-        
 assume 
   a0:"i< length (locals_' x)" and  
   a0':"state_conf x" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and  
   a3:"channel_get_messages (the (chans (communication_' x) ch_id)) = 
         channel_get_messages (the (chans (communication_' x') ch_id))" and
   a4:"a_que_aux ((locals_' x')!i) ch_id = a_que_aux ((locals_' x)!i) ch_id + {#m#}" and   
   a6:"r_que_aux ((locals_' x)!i) = r_que_aux ((locals_' x')!i)" and   
   a7:"(x,x',ch_id)\<in> preserves_comm_constr" and
   a8:"port_in_channel conf (pt ((locals_' x)!i)) ch_id " and   
   a9:"p_queuing conf (pt (locals_' x ! i))" and
   a10: "channel_get_messages (the (chans (communication_' x) ch_id)) = 
            (B ch_id + channel_sent_messages ch_id adds  (locals_' x)) -
                channel_received_messages ch_id  rems (locals_' x) + {#m#} \<and>
          channel_received_messages  ch_id  rems (locals_' x) \<subseteq>#
             (B ch_id + channel_sent_messages ch_id adds (locals_' x)) \<and>
          (size (channel_get_messages (the (chans (communication_' x) ch_id))) \<le> 
             channel_size (get_channel conf ch_id))" and 
   a11:"channel_messages ch_id adds [0..<length (locals_' x)] \<subseteq># channel_messages  ch_id a_que_aux (locals_' x)"
  then have len_loc:"length (locals_' x) = length (locals_' x')"
    using preserves_locals_D1 by blast
  have send_aux:"channel_messages  ch_id a_que_aux (locals_' x)  + {#m#}  = 
                       channel_messages ch_id a_que_aux (locals_' x')"  
    using add_channel_message_evnt[OF a0 a2] a4 by metis
  moreover have rec_aux:"channel_messages  ch_id r_que_aux (locals_' x) = 
                          channel_messages ch_id r_que_aux (locals_' x')"
    using add_channel_message_not_evnt[OF a2 _] a6  by fastforce
  ultimately have "channel_get_messages (the (chans (communication_' x') ch_id)) = 
            (B ch_id + channel_sent_messages  ch_id adds (locals_' x')) -
                (channel_received_messages  ch_id rems (locals_' x')) \<and>
             channel_received_messages  ch_id rems (locals_' x') \<subseteq># 
                   (B ch_id + channel_sent_messages ch_id adds  (locals_' x'))"
    using len_loc a11 a3
  proof -
    have f1: "\<forall>m ma mb. \<not> (m::Message multiset) \<subseteq># ma \<or> ma - m + mb = ma + mb - m"
      by (metis subset_mset.add_diff_assoc2)
    have "channel_sent_messages ch_id adds (locals_' x') =
           channel_messages ch_id a_que_aux (locals_' x) + {#m#} - 
           channel_messages ch_id adds [0..<length (locals_' x)]"
      using channel_sent_messages_def len_loc send_aux by fastforce
    then have "channel_sent_messages ch_id adds (locals_' x') = 
                channel_messages ch_id a_que_aux (locals_' x) - 
                channel_messages ch_id adds [0..<length (locals_' x)] + {#m#}"
      using f1 a11 by presburger
    then have f2: "B ch_id + channel_sent_messages ch_id adds (locals_' x') = 
                   B ch_id + channel_sent_messages ch_id adds (locals_' x) + {#m#}"
      by (simp add: channel_sent_messages_def)
    have "channel_received_messages ch_id rems (locals_' x') = 
          channel_received_messages ch_id rems (locals_' x)"
      using channel_received_messages_def len_loc rec_aux by presburger
    then show ?thesis
      using f2 f1 a10 a3
      by (metis mset_subset_eq_add_left subset_mset.add_increasing2 
                subset_mset.le_add_same_cancel1) 
  qed                                                     
  then show ?thesis 
    using a10 a3 send_aux rec_aux 
    unfolding ch_spec_def channel_received_messages_def 
              channel_sent_messages_def  
    by auto     
qed
  
   
section {* Rely Guarantee Specification*}   

(*definition "Guarantee_aux"
  where
    "Guarantee_aux adds B rems x y \<equiv>
  \<forall>ch_id j.
       (mut (the (chans (communication_' x) ch_id)) = j+1 \<and> 
       mut (the (chans (communication_' y) ch_id)) = 0 )  \<longrightarrow>
      (port_channel conf (pt (locals_' x !j))) = ch_id \<and> j<length (locals_' x) \<and> 
      ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>rems j (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
       (\<exists>m. r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
          rems j (port_channel conf (pt (locals_' x !j))) + m \<and>
        m\<subseteq># B (port_channel conf (pt (locals_' x !j))) + channel_sent_messages  (port_channel conf (pt (locals_' y !j))) adds  (locals_' x)) \<and>
     a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = adds j (port_channel conf (pt (locals_' x !j)))
     ) \<and>
     (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>adds j (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
       a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = {#msg (locals_' x !j)#} + adds j  (port_channel conf (pt (locals_' x !j))) \<and>
       r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = rems j (port_channel conf (pt (locals_' x !j))) \<and>
       size (channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j)))))) \<le> 
       channel_size (get_channel conf (port_channel conf (pt (locals_' x !j))))
     ) \<and>
     channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = 
       B (port_channel conf (pt (locals_' x !j))) + channel_sent_messages  (port_channel conf (pt (locals_' x !j))) adds  (locals_' y) -
         channel_received_messages  (port_channel conf (pt (locals_' x !j))) rems  (locals_' y)  \<and>
   (\<forall>i. i\<noteq>j \<longrightarrow>  
        a_que_aux (locals_' x !i) ch_id = a_que_aux (locals_' y !i) ch_id \<and> 
        r_que_aux (locals_' x !i) ch_id = r_que_aux (locals_' y !i) ch_id)  
   )\<and>
   (\<forall>ch_id'. ch_id'\<noteq>ch_id \<longrightarrow>
      chans (communication_' x) ch_id' = chans (communication_' y) ch_id'\<and>
      (\<forall>i. a_que_aux (locals_' x !i) ch_id' = a_que_aux (locals_' y !i) ch_id' \<and>
           r_que_aux (locals_' x !i) ch_id' = r_que_aux (locals_' y !i) ch_id'))" *)
    
definition "Guarantee_mod_chan"
  where
  "Guarantee_mod_chan x y j \<equiv>
    (channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) \<noteq>
      channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) \<and>
     p_queuing conf (pt (locals_' x !j))  \<longrightarrow>
      ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
        r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j)))) \<or> 
       (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
        a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))) \<and>
       ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
          (\<exists>m. r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
             r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) + m \<and>
             m\<subseteq># channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) \<and>
            channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = 
              channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) - m) \<and>
            a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) =  
            a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))) \<and>
        (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
           a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
         a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
           {#msg (locals_' x !j)#} + a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<and>         
         r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) = 
         r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))  \<and>
          size (channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j)))))) \<le> 
           channel_size (get_channel conf (port_channel conf (pt (locals_' x !j)))) \<and>
         channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = 
           channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) +   
           {#msg (locals_' x !j)#} ) 
       )) \<and>
     ((channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) =
      channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) \<or> 
      \<not> (p_queuing conf (pt (locals_' x !j)))) \<longrightarrow>
            r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) =
              r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<and>
            a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) =
              a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))           
 "   
lemma "
       (\<forall>ch_id. ch_id\<noteq>(port_channel conf (pt (locals_' x !i))) \<longrightarrow>
            chans (communication_' x) ch_id = chans (communication_' y) ch_id) \<Longrightarrow>
       (\<forall>ch_id. chans (communication_' x) ch_id \<noteq> chans (communication_' y) ch_id) \<longrightarrow>
                   ch_id=(port_channel conf (pt (locals_' x !i))) 
            "  
  by auto
    
lemma "(\<forall>ch_id. 
      (\<nexists>j. j<length (locals_' x1) \<and> ch_id = port_channel conf (pt (locals_' x1 !j))) \<longrightarrow> 
      chans (communication_' x1) ch_id = chans (communication_' y1) ch_id)  \<Longrightarrow> 
     (\<forall>ch_id. 
      chans (communication_' x1) ch_id \<noteq> chans (communication_' y1) ch_id \<longrightarrow>
      (\<exists>j. j<length (locals_' x1) \<and> ch_id = port_channel conf (pt (locals_' x1 !j))) 
      )" by auto

   definition Guarantee_Send_Receive'
where
"Guarantee_Send_Receive' i   \<equiv> 
{(x,y). 
    ports (communication_' x) = ports (communication_' y) \<and>
   ({ch. chans (communication_' x) ch = None} = 
      {ch. chans (communication_' y) ch = None}) \<and>
    ({ch. \<exists>ch1. chans (communication_' x) ch = Some ch1} = 
      {ch. \<exists>ch1. chans (communication_' y) ch = Some ch1}) \<and>
   ((\<exists>ch. chans (communication_' x) (port_channel conf (pt (locals_' x !i))) =  Some ch \<and> 
           chan_queuing ch) \<longrightarrow>
    (\<exists>ch. chans (communication_' y) (port_channel conf (pt (locals_' x !i))) =  Some ch \<and> 
           chan_queuing ch)) \<and>  
    schedule (locals_' x !i) =  schedule (locals_' y !i) \<and>
   (\<forall>ch_id. ch_id\<noteq>(port_channel conf (pt (locals_' x !i))) \<longrightarrow>
            chans (communication_' x) ch_id = chans (communication_' y) ch_id) \<and>       
   (\<forall>ch_id. (ch_id \<noteq> (port_channel conf (pt (locals_' x !i))) \<longrightarrow>
               (a_que_aux (locals_' x !i) ch_id = a_que_aux (locals_' y !i) ch_id) \<and> 
               (r_que_aux (locals_' x !i) ch_id = r_que_aux (locals_' y !i) ch_id))) \<and>
     (* in the rely: no one changes the share variable with the mutex *)
    ((a_que_aux (locals_' x !i) \<noteq> a_que_aux (locals_' y !i) \<or> 
     (r_que_aux (locals_' x !i) \<noteq> r_que_aux (locals_' y !i))) \<longrightarrow>
      (mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = i + 1)
    ) \<and>
    (chans (communication_' x) (port_channel conf (pt (locals_' x !i)))\<noteq> 
    chans (communication_' y) (port_channel conf (pt (locals_' x !i))) \<longrightarrow>
      (mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = i + 1 \<or> 
       mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) = i + 1)) \<and> 
   (mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) \<noteq>
    mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) \<longrightarrow>
      (mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = 0 \<or> 
      mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) = 0)) \<and>   
   (* in the rely: preserves changes of shared variables when the mutex is zero or becomes zero*)    
   Guarantee_mod_chan  x y i   
   }         
"

definition Guarantee_Send_Receive
where
"Guarantee_Send_Receive i   \<equiv> 
 {(x,y). (\<exists>x1 y1. 
    x=Normal x1 \<and> y=Normal y1 \<and> 
    length (locals_' x1) = length (locals_' y1) \<and>   
    evnt (locals_' x1 !i) = evnt (locals_' y1 !i) \<and> 
    pt (locals_' x1 !i) =  pt (locals_' y1 !i) \<and>
    (\<forall>j. (j\<noteq>i) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and>      
    state_conf x1 = state_conf y1 \<and>                                 
    (x1,y1)\<in> Guarantee_Send_Receive' i   
  )                  
 }  
"

definition Guarantee
where
"Guarantee i    \<equiv> 
  {(x,y). 
    (\<exists>x1 y1.              
    x=Normal x1 \<and> y=Normal y1 \<and>      
    length (locals_' x1) = length (locals_' y1) \<and>   
    evnt (locals_' x1 !i) = evnt (locals_' y1 !i) \<and> 
    pt (locals_' x1 !i) =  pt (locals_' y1 !i) \<and>
    (\<forall>j. (j\<noteq>i) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and>      
    state_conf x1 = state_conf y1 \<and> 
    ((evnt ((locals_' x1)!i) = Send_Message_Q \<or> 
     evnt ((locals_' x1)!i) = Receive_Message_Q \<or>
     evnt ((locals_' x1)!i) = Clear_Message_Q)  \<longrightarrow>
        (x1,y1)\<in> Guarantee_Send_Receive' i  )    
  )}                     
"

lemma Guarantee_Send_Receive:
 "((Normal x1, Normal y1)\<in> Guarantee  i) = 
   ((Normal x1, Normal y1)\<in>Guarantee_Send_Receive i)"
using Evnt.exhaust
unfolding Guarantee_def Guarantee_Send_Receive_def  
by auto

lemma Guarantee_Send_Receive_eq_Guarantee:
 "Guarantee i = Guarantee_Send_Receive i"
using Evnt.exhaust
unfolding Guarantee_def Guarantee_Send_Receive_def by auto

lemma Guarantee_Elim1:
  "P (Guarantee_Send_Receive i) \<Longrightarrow> P  (Guarantee i)"
 by (subst Guarantee_Send_Receive_eq_Guarantee)

lemma Guarantee_Elim2:
  "P  (Guarantee i) \<Longrightarrow> P (Guarantee_Send_Receive   i)" 
 by (subst sym[OF Guarantee_Send_Receive_eq_Guarantee])

lemma Guarantee_Elim:
  "(P  (Guarantee i)) = (P (Guarantee_Send_Receive i))"
by (simp add: Guarantee_Send_Receive_eq_Guarantee) 
 

definition Rely_mod_chan
  where
"Rely_mod_chan x y i \<equiv>
   ((channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) \<noteq>
      channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i)))))) \<and>
     p_queuing conf (pt (locals_' x !i)) \<longrightarrow>      
     (\<exists>j<procs conf. 
       (port_channel conf (pt (locals_' x !i))) =  (port_channel conf (pt (locals_' x !j))) \<and>
        ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j)))) \<or> 
         (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))) \<and>
       ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
          (\<exists>m. r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
             r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) + m \<and>
             m\<subseteq># channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) \<and>
            channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = 
              channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) - m) \<and>
            a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) =  
            a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))) \<and>
        (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
           a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
         a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
           {#msg (locals_' x !j)#} + a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<and>         
         r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) = 
            r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))  \<and>
          size (channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j)))))) \<le> 
           channel_size (get_channel conf (port_channel conf (pt (locals_' x !j)))) \<and>
         channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = 
           channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) +   
           {#msg (locals_' x !j)#} ) 
       ) \<and> (\<forall>k. k\<noteq>j \<longrightarrow> locals_' x !k = locals_' y !k) \<and> 
       (\<forall>ch_id. ch_id\<noteq>(port_channel conf (pt (locals_' x !j))) \<longrightarrow> 
          a_que_aux (locals_' x !j) ch_id = a_que_aux (locals_' y !j) ch_id \<and>
          r_que_aux (locals_' x !j) ch_id = r_que_aux (locals_' y !j) ch_id)
       )) \<and>      
    (((channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) =
      channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i)))))) \<or>
     \<not> p_queuing conf (pt (locals_' x !i)) \<longrightarrow>        
            (\<forall>j. r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !i))) =
              r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i))) \<and>
            a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !i))) =
              a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i))))))    
 "  
                 
definition Rely_Send_Receive:: "nat \<Rightarrow> ('b vars_scheme \<times> 'b vars_scheme) set"
where
"Rely_Send_Receive i   \<equiv>
 {(x,y).  
   Rely_mod_chan x y i  \<and>
   ports (communication_' x) = ports (communication_' y) \<and>
   {ch. chans (communication_' x) ch = None} = 
     {ch. chans (communication_' y) ch = None} \<and>
   {ch. \<exists>ch1. chans (communication_' x) ch = Some ch1} = 
     {ch. \<exists>ch1. chans (communication_' y) ch = Some ch1} \<and>  
  (\<forall>ch_id.
    ((\<exists>ch. chans (communication_' x) ch_id =  Some ch \<and> chan_queuing ch) \<longrightarrow>
     (\<exists>ch. chans (communication_' y) ch_id =  Some ch \<and> chan_queuing ch))) \<and>            
  ((mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = i + 1 \<or> 
   mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) = i + 1)  \<longrightarrow>
      chans (communication_' x) (port_channel conf (pt (locals_' x !i))) =
      chans (communication_' y) (port_channel conf (pt (locals_' x !i))) \<and>
      (\<forall>j. (a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i)))) =  
           (a_que_aux(locals_' y !j)) (port_channel conf (pt (locals_' x !i))) \<and>
           (r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i)))) =  
           (r_que_aux(locals_' y !j)) (port_channel conf (pt (locals_' x !i))))                         
   ) \<and>    
   (\<forall>ch_id. 
      (\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (pt (locals_' x !j))) \<longrightarrow> 
      chans (communication_' x) ch_id = chans (communication_' y) ch_id \<and>
       (\<forall>i.(a_que_aux (locals_' x !i) ch_id = a_que_aux (locals_' y !i) ch_id) \<and> 
           (r_que_aux (locals_' x !i) ch_id = r_que_aux (locals_' y !i) ch_id) )) \<and>       
   (mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) \<noteq> i + 1 \<longrightarrow>
      mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) \<noteq> i + 1)
    
 }
"


definition Rely :: " nat \<Rightarrow> (('c vars_scheme, 'a) xstate \<times> ('c vars_scheme, 'a) xstate) set"
where
"Rely i   \<equiv>
  {(x,y). ((\<exists>x1 y1. 
           x=Normal x1 \<and> y = Normal y1 \<and>
           (locals_' x1)!i = (locals_' y1)!i \<and> 
           length (locals_' x1) = length (locals_' y1) \<and>
           (\<forall>j.  (evnt (locals_' x1 !j) = evnt (locals_' y1 !j)) \<and>
                    (pt (locals_' x1 !j) = pt (locals_' y1 !j))) \<and>   
            state_conf x1 = state_conf y1 \<and>                   
           (x1,y1)\<in> Rely_Send_Receive i 
          ) \<or> x = y)
  }"  


  
lemma Rely_eq_send:
  assumes a0':"i<length (locals_' x)" and        
         a1:"channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems (locals_' x) \<subseteq># 
           (B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' x))" and  
         a2:"channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = 
             (B (port_channel conf (pt (locals_' x !i))) + 
            channel_sent_messages  (port_channel conf (pt (locals_' x !i)))  adds (locals_' x) ) -
            channel_received_messages  (port_channel conf (pt (locals_' x !i)))  rems (locals_' x)" and
       a5:"channel_messages (port_channel conf (pt (locals_' x !i))) adds [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) a_que_aux (locals_' x)" and       
       a7:"(x,y,i)\<in>preserves_locals_constr" and
       a8:"a_que_aux (locals_' y ! i) (port_channel conf (pt (locals_' x ! i))) =
           {#msg (locals_' x ! i)#} + a_que_aux (locals_' x ! i) (port_channel conf (pt (locals_' x ! i)))" and
       a9:"r_que_aux (locals_' x ! i) (port_channel conf (pt (locals_' x ! i))) =
           r_que_aux (locals_' y ! i) (port_channel conf (pt (locals_' x ! i)))"  and
       a10:"channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! i))))) =
           channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! i))))) +
           {#msg (locals_' x ! i)#}"
      shows "channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! i))))) =
    B (port_channel conf (pt (locals_' x ! i))) +
    channel_sent_messages (port_channel conf (pt (locals_' x ! i))) adds (locals_' y) -
    channel_received_messages (port_channel conf (pt (locals_' x ! i))) rems (locals_' y)"
proof-
  have eq_rec:"channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems  (locals_' x) =
               channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems  (locals_' y)" 
    using add_channel_message_not_evnt a9 a7 preserves_locals_D1 
    unfolding channel_received_messages_def by fastforce   
  moreover have eq_send:"channel_messages   (port_channel conf (pt (locals_' x ! i))) a_que_aux (locals_' x)  + 
                {#msg (locals_' x ! i)#} =
              channel_messages   (port_channel conf (pt (locals_' x ! i))) a_que_aux (locals_' y)"      
    using a7 add_channel_message_evnt
    by (metis a0' a8 union_commute)
  ultimately show ?thesis
  proof -
    have "channel_sent_messages (port_channel conf (pt (locals_' x ! i))) adds (locals_' y) = 
          channel_messages (port_channel conf (pt (locals_' x ! i))) a_que_aux (locals_' x) - 
              channel_messages (port_channel conf (pt (locals_' x ! i))) adds [0..<length (locals_' y)] + 
              {#msg (locals_' x ! i)#}"
      by (metis (no_types) a5 a7 channel_sent_messages_def eq_send preserves_locals_D1 subset_mset.add_diff_assoc2)
    then have "B (port_channel conf (pt (locals_' x ! i))) + 
              channel_sent_messages (port_channel conf (pt (locals_' x ! i))) adds (locals_' y) = 
                B (port_channel conf (pt (locals_' x ! i))) + 
                channel_sent_messages (port_channel conf (pt (locals_' x ! i))) adds (locals_' x) + {#msg (locals_' x ! i)#}"
      by (metis (no_types) a7 ab_semigroup_add_class.add_ac(1) channel_sent_messages_def preserves_locals_D1)
    then show ?thesis
      by (metis (no_types) a1 a10 a2 eq_rec subset_mset.add_diff_assoc2)
  qed    
qed     
  
lemma Rely_subset_send:
  assumes a0':"i<length (locals_' x)" and        
         a1:"channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems (locals_' x) \<subseteq># 
           (B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' x))" and       
       a5:"channel_messages (port_channel conf (pt (locals_' x !i))) adds [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) a_que_aux (locals_' x)" and       
       a7:"(x,y,i)\<in>preserves_locals_constr" and
       a8:"a_que_aux (locals_' y ! i) (port_channel conf (pt (locals_' x ! i))) =
           {#msg (locals_' x ! i)#} + a_que_aux (locals_' x ! i) (port_channel conf (pt (locals_' x ! i)))" and
       a9:"r_que_aux (locals_' x ! i) (port_channel conf (pt (locals_' x ! i))) =
           r_que_aux (locals_' y ! i) (port_channel conf (pt (locals_' x ! i)))"        
      shows "channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems (locals_' y) \<subseteq># 
           (B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' y))"
proof-
  have eq_rec:"channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems  (locals_' x) =
               channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems  (locals_' y)" 
    using add_channel_message_not_evnt a9 a7 preserves_locals_D1 
    unfolding channel_received_messages_def by fastforce   
  moreover have eq_send:"channel_messages   (port_channel conf (pt (locals_' x ! i))) a_que_aux (locals_' x)  + 
                {#msg (locals_' x ! i)#} =
              channel_messages   (port_channel conf (pt (locals_' x ! i))) a_que_aux (locals_' y)"      
    using a7 add_channel_message_evnt
    by (metis a0' a8 union_commute)
  ultimately show ?thesis
    by (metis a1 a5 a7 add_msg_send channel_sent_messages_def preserves_locals_D1)
qed   


lemma Rely_eq_rec:
  assumes a0':"i<length (locals_' x)" and        
         a1:"channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems (locals_' x) \<subseteq># 
           (B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' x))" and  
         a2:"channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = 
             (B (port_channel conf (pt (locals_' x !i))) + 
            channel_sent_messages  (port_channel conf (pt (locals_' x !i)))  adds (locals_' x) ) -
            channel_received_messages  (port_channel conf (pt (locals_' x !i)))  rems (locals_' x)" and
       a5:"channel_messages (port_channel conf (pt (locals_' x !i))) rems [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) r_que_aux (locals_' x)" and       
       a7:"(x,y,i)\<in>preserves_locals_constr" and
       a8:"r_que_aux (locals_' y ! i) (port_channel conf (pt (locals_' x ! i))) =
        r_que_aux (locals_' x ! i) (port_channel conf (pt (locals_' x ! i))) + m" and
       a9:"m \<subseteq># channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! i)))))" and       
       a11:" a_que_aux (locals_' x ! i) (port_channel conf (pt (locals_' x ! i))) =
             a_que_aux (locals_' y ! i) (port_channel conf (pt (locals_' x ! i)))" and
       a10:"channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! i))))) =
          channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! i))))) - m"
      shows "channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! i))))) =
    B (port_channel conf (pt (locals_' x ! i))) +
    channel_sent_messages (port_channel conf (pt (locals_' x ! i))) adds (locals_' y) -
    channel_received_messages (port_channel conf (pt (locals_' x ! i))) rems (locals_' y)"
proof-
  have eq_rec:"channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' x) =
                  channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' y)" 
    using add_channel_message_not_evnt a11 a7 preserves_locals_D1
    unfolding  channel_sent_messages_def  by fastforce
  moreover have eq_send:"channel_messages   (port_channel conf (pt (locals_' x ! i))) r_que_aux (locals_' x)  + m  =
            channel_messages   (port_channel conf (pt (locals_' x ! i))) r_que_aux (locals_' y)"      
    using a7 add_channel_message_evnt
    by (metis a0' a8 union_commute)
  ultimately show ?thesis
    using a10 a2 a5 a7  preserves_locals_D1 unfolding channel_received_messages_def by fastforce 
 qed      
 

   
lemma Rely_subset_rec:
  assumes a0':"i<length (locals_' x)" and         
         a1:"channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems (locals_' x) \<subseteq># 
           (B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' x))" and       
       a3:"channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = 
             (B (port_channel conf (pt (locals_' x !i))) + 
            channel_sent_messages  (port_channel conf (pt (locals_' x !i)))  adds (locals_' x) ) -
            channel_received_messages  (port_channel conf (pt (locals_' x !i)))  rems (locals_' x)" and
       a4:"channel_messages (port_channel conf (pt (locals_' x !i))) rems [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) r_que_aux (locals_' x)" and       
       a7:"(x,y,i)\<in>preserves_locals_constr" and
       a8:"r_que_aux (locals_' y ! i) (port_channel conf (pt (locals_' x ! i))) =
        r_que_aux (locals_' x ! i) (port_channel conf (pt (locals_' x ! i))) + m" and
       a9:"m \<subseteq># channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! i)))))" and       
       a11:" a_que_aux (locals_' x ! i) (port_channel conf (pt (locals_' x ! i))) =
             a_que_aux (locals_' y ! i) (port_channel conf (pt (locals_' x ! i)))"               
      shows "channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems (locals_' y) \<subseteq># 
           (B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' y))"
proof-
  have "channel_messages   (port_channel conf (pt (locals_' x ! i))) r_que_aux (locals_' x)  + m  =
            channel_messages   (port_channel conf (pt (locals_' x ! i))) r_que_aux (locals_' y)"      
     using a0' a7 a8 add_channel_message_evnt by blast               
    moreover have "channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' x) =
                  channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' y)"
      using add_channel_message_not_evnt a11 a7
      using channel_sent_messages_def preserves_locals_D1 by fastforce   
    moreover have "m\<subseteq>#(B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' y)) -
             channel_received_messages (port_channel conf (pt (locals_' x !i))) rems  (locals_' x)"
      using a3  a9 calculation(2) by auto  
    ultimately show ?thesis using a1  a4  add_msg_rec a7 preserves_locals_D1
      unfolding  channel_received_messages_def by fastforce        
 qed      
  
lemma Rely_subset:
 assumes a0:"p_queuing conf (pt (locals_' x ! i))" and
         a1:"channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems (locals_' x) \<subseteq># 
           (B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' x))" and
       a2:"(Normal x,Normal y)\<in>  Rely i  " and
       a3:"channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = 
             (B (port_channel conf (pt (locals_' x !i))) + 
            channel_sent_messages  (port_channel conf (pt (locals_' x !i)))  adds (locals_' x) ) -
            channel_received_messages  (port_channel conf (pt (locals_' x !i)))  rems (locals_' x)" and
       a4:"channel_messages (port_channel conf (pt (locals_' x !i))) rems [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) r_que_aux (locals_' x)" and
       a5:"channel_messages (port_channel conf (pt (locals_' x !i))) adds [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) a_que_aux (locals_' x)"  and
       a6:"procs conf = length (locals_' x)"
      shows "channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems (locals_' y) \<subseteq># 
           (B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' y))"
proof (cases 
    "channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) \<noteq>
      channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i)))))")
  case True
  have "Rely_mod_chan x y i"    
    using a2 unfolding Rely_def Rely_Send_Receive_def Rely_mod_chan_def
     by fast
  then obtain j where 
   b0: "(j<procs conf \<and>
         port_channel conf (pt (locals_' x ! i)) = port_channel conf (pt (locals_' x ! j)) \<and>
        ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j)))) \<or> 
         (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))) \<and>
         ((r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<noteq>
           r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) \<longrightarrow>
           (\<exists>m. r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) =
                r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) + m \<and>
                m \<subseteq># channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) \<and>
                channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))) =
                channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) - m) \<and>
           a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) =
           a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j)))) \<and>
          (a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<noteq>
           a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) \<longrightarrow>
           a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) =
           {#msg (locals_' x ! j)#} + a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) \<and>
           r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) =
           r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<and>
           size (channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))))
           \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' x ! j)))) \<and>
           channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))) =
           channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) +
           {#msg (locals_' x ! j)#})) \<and>
         (\<forall>k. k \<noteq> j \<longrightarrow> locals_' x ! k = locals_' y ! k) \<and>
         (\<forall>ch_id. ch_id \<noteq> port_channel conf (pt (locals_' x ! j)) \<longrightarrow>
                  a_que_aux (locals_' x ! j) ch_id = a_que_aux (locals_' y ! j) ch_id \<and>
                  r_que_aux (locals_' x ! j) ch_id = r_que_aux (locals_' y ! j) ch_id))"
      using a0 True  unfolding Rely_mod_chan_def Rely_def Rely_Send_Receive_def
      by blast
    have pre_local:"length (locals_' x) = length (locals_' y) \<and>
          (\<forall>i'. evnt ((locals_' x)!i') = evnt ((locals_' y)!i') \<and>
                pt ((locals_' x)!i') = pt ((locals_' y)!i'))"
      using a2 unfolding Rely_def by auto    
    have same_port: " port_channel conf (pt (locals_' x ! i)) = port_channel conf (pt (locals_' x ! j))" 
      using b0 by auto
    have preserves:"(x,y,j)\<in>preserves_locals_constr"
      using pre_local b0 unfolding preserves_locals_constr_def by auto
  { assume "r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<noteq>
           r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j)))"
    then obtain m where 
      mod:"(r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) =
        r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) + m \<and>
        m \<subseteq># channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) \<and>
        channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))) =
          channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) - m) \<and>
        a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) =
          a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<and>
       (\<forall>ch_id. ch_id \<noteq> port_channel conf (pt (locals_' x ! j)) \<longrightarrow>
                  a_que_aux (locals_' x ! j) ch_id = a_que_aux (locals_' y ! j) ch_id \<and>
                  r_que_aux (locals_' x ! j) ch_id = r_que_aux (locals_' y ! j) ch_id) \<and>
        port_channel conf (pt (locals_' x ! i)) = port_channel conf (pt (locals_' x ! j))" 
      using b0 by blast          
    have ?thesis 
      using mod[simplified same_port[THEN sym]] 
         Rely_subset_rec[of j x rems B adds, 
                          OF _ a1[simplified same_port] a3[simplified same_port] a4[simplified same_port] preserves, 
                          simplified same_port[THEN sym]]
      using b0[unfolded a6] by blast     
  }
  moreover { assume "a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<noteq>
            a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j)))"
    then have 
       mod:"a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) =
           {#msg (locals_' x ! j)#} + a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) \<and>
           r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) =
           r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<and>
           size (channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))))
           \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' x ! j)))) \<and>
           channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))) =
           channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) +
           {#msg (locals_' x ! j)#}" 
      using b0 by blast                 
      have ?thesis 
      using mod[simplified same_port[THEN sym]] 
         Rely_subset_send[of j x rems B adds, 
                          OF _ a1[simplified same_port] a5[simplified same_port] preserves, 
                          simplified same_port[THEN sym]]
      using b0[unfolded a6] by blast        
  }
  ultimately show ?thesis using b0 by fastforce
next
  case False
    have "Rely_mod_chan x y i"    
    using a2 unfolding Rely_def Rely_Send_Receive_def Rely_mod_chan_def by fast
    then have b0:"(\<forall>j. r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !i))) =
                    r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i))) \<and>
                    a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !i))) =
                    a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i))))"
      using False unfolding Rely_mod_chan_def by auto 
        have pre_local:"length (locals_' x) = length (locals_' y) \<and>
          (\<forall>i'. evnt ((locals_' x)!i') = evnt ((locals_' y)!i') \<and>
                pt ((locals_' x)!i') = pt ((locals_' y)!i'))"
      using a2 unfolding Rely_def by auto        
    have preserves:"(x,y,i)\<in>preserves_locals_constr'"
      using pre_local b0 unfolding preserves_locals_constr'_def by fastforce
    then have "channel_messages  (port_channel conf (pt ((locals_' x)!i))) a_que_aux (locals_' x) = 
       (channel_messages  (port_channel conf (pt ((locals_' x)!i))) a_que_aux (locals_' y)) \<and>
       (channel_messages  (port_channel conf (pt ((locals_' x)!i))) r_que_aux (locals_' x)) = 
       (channel_messages  (port_channel conf (pt ((locals_' x)!i))) r_que_aux (locals_' y))"    
      using channel_messages_eq'[OF preserves] by auto        
    then show ?thesis using False a1 unfolding channel_received_messages_def channel_sent_messages_def
      by (simp add: pre_local)      
  qed
    
    
lemma Rely_chan_eq:
 assumes a0:"p_queuing conf (pt (locals_' x ! i))" and
         a1:"channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems (locals_' x) \<subseteq># 
           (B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' x))" and
       a2:"(Normal x,Normal y)\<in>  Rely i  " and
       a3:"channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = 
             (B (port_channel conf (pt (locals_' x !i))) + 
            channel_sent_messages  (port_channel conf (pt (locals_' x !i)))  adds (locals_' x) ) -
            channel_received_messages  (port_channel conf (pt (locals_' x !i)))  rems (locals_' x)" and
       a4:"channel_messages (port_channel conf (pt (locals_' x !i))) rems [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) r_que_aux (locals_' x)" and
       a5:"channel_messages (port_channel conf (pt (locals_' x !i))) adds [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) a_que_aux (locals_' x)" and
       a6:"procs conf = length (locals_' x)"
      shows "channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) = 
             (B (port_channel conf (pt (locals_' x !i))) + 
            channel_sent_messages  (port_channel conf (pt (locals_' x !i)))  adds (locals_' y) ) -
            channel_received_messages  (port_channel conf (pt (locals_' x !i)))  rems (locals_' y)"
proof (cases 
    "channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) \<noteq>
      channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i)))))")
  case True
  have "Rely_mod_chan x y i"    
    using a2 unfolding Rely_def Rely_Send_Receive_def Rely_mod_chan_def
     by fast
  then obtain j where 
   b0: "(j<procs conf \<and>
         port_channel conf (pt (locals_' x ! i)) = port_channel conf (pt (locals_' x ! j)) \<and>
         ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j)))) \<or> 
         (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))) \<and>
         ((r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<noteq>
           r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) \<longrightarrow>
           (\<exists>m. r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) =
                r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) + m \<and>
                m \<subseteq># channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) \<and>
                channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))) =
                channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) - m) \<and>
           a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) =
           a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j)))) \<and>
          (a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<noteq>
           a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) \<longrightarrow>
           a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) =
           {#msg (locals_' x ! j)#} + a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) \<and>
           r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) =
           r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<and>
           size (channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))))
           \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' x ! j)))) \<and>
           channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))) =
           channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) +
           {#msg (locals_' x ! j)#})) \<and>
         (\<forall>k. k \<noteq> j \<longrightarrow> locals_' x ! k = locals_' y ! k) \<and>
         (\<forall>ch_id. ch_id \<noteq> port_channel conf (pt (locals_' x ! j)) \<longrightarrow>
                  a_que_aux (locals_' x ! j) ch_id = a_que_aux (locals_' y ! j) ch_id \<and>
                  r_que_aux (locals_' x ! j) ch_id = r_que_aux (locals_' y ! j) ch_id))"
      using a0 True unfolding Rely_mod_chan_def Rely_def Rely_Send_Receive_def
      by blast
    have pre_local:"length (locals_' x) = length (locals_' y) \<and>
          (\<forall>i'. evnt ((locals_' x)!i') = evnt ((locals_' y)!i') \<and>
                pt ((locals_' x)!i') = pt ((locals_' y)!i'))"
      using a2 unfolding Rely_def by auto    
    have same_port: " port_channel conf (pt (locals_' x ! i)) = port_channel conf (pt (locals_' x ! j))" 
      using b0 by auto
    have preserves:"(x,y,j)\<in>preserves_locals_constr"
      using pre_local b0 unfolding preserves_locals_constr_def by auto
  { assume "r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<noteq>
           r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j)))"
    then obtain m where 
      mod:"(r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) =
        r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) + m \<and>
        m \<subseteq># channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) \<and>
        channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))) =
          channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) - m) \<and>
        a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) =
          a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<and>
       (\<forall>ch_id. ch_id \<noteq> port_channel conf (pt (locals_' x ! j)) \<longrightarrow>
                  a_que_aux (locals_' x ! j) ch_id = a_que_aux (locals_' y ! j) ch_id \<and>
                  r_que_aux (locals_' x ! j) ch_id = r_que_aux (locals_' y ! j) ch_id) \<and>
        port_channel conf (pt (locals_' x ! i)) = port_channel conf (pt (locals_' x ! j))" 
      using b0 by blast    
    have ?thesis 
      using mod[simplified same_port[THEN sym]] 
         Rely_eq_rec[of j x rems B adds, 
                          OF _ a1[simplified same_port] a3[simplified same_port] a4[simplified same_port] preserves, 
                          simplified same_port[THEN sym]]
      using b0[unfolded a6] by blast 
  }
  moreover { assume "a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<noteq>
            a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j)))"
    then have 
       mod:"a_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) =
           {#msg (locals_' x ! j)#} + a_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) \<and>
           r_que_aux (locals_' x ! j) (port_channel conf (pt (locals_' x ! j))) =
           r_que_aux (locals_' y ! j) (port_channel conf (pt (locals_' x ! j))) \<and>
           size (channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))))
           \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' x ! j)))) \<and>
           channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x ! j))))) =
           channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! j))))) +
           {#msg (locals_' x ! j)#}" 
      using b0 by blast
      have ?thesis 
      using mod[simplified same_port[THEN sym]] 
         Rely_eq_send[of j x rems B adds, 
                          OF _ a1[simplified same_port] a3[simplified same_port] a5[simplified same_port] preserves, 
                          unfolded same_port[THEN sym]]
      using b0[unfolded a6] by blast
  }
  ultimately show ?thesis using b0 by fastforce 
next
  case False
    have "Rely_mod_chan x y i"    
    using a2 unfolding Rely_def Rely_Send_Receive_def Rely_mod_chan_def by fast
    then have b0:"(\<forall>j. r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !i))) =
                    r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i))) \<and>
                    a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !i))) =
                    a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i))))"
      using False unfolding Rely_mod_chan_def by auto 
        have pre_local:"length (locals_' x) = length (locals_' y) \<and>
          (\<forall>i'. evnt ((locals_' x)!i') = evnt ((locals_' y)!i') \<and>
                pt ((locals_' x)!i') = pt ((locals_' y)!i'))"
      using a2 unfolding Rely_def by auto        
    have preserves:"(x,y,i)\<in>preserves_locals_constr'"
      using pre_local b0 unfolding preserves_locals_constr'_def by fastforce
    then have "channel_messages  (port_channel conf (pt ((locals_' x)!i))) a_que_aux (locals_' x) = 
       (channel_messages  (port_channel conf (pt ((locals_' x)!i))) a_que_aux (locals_' y)) \<and>
       (channel_messages  (port_channel conf (pt ((locals_' x)!i))) r_que_aux (locals_' x)) = 
       (channel_messages  (port_channel conf (pt ((locals_' x)!i))) r_que_aux (locals_' y))"    
      using channel_messages_eq'[OF preserves] by auto        
    then show ?thesis using False a1 unfolding channel_received_messages_def channel_sent_messages_def
      using a3 channel_received_messages_def channel_sent_messages_def pre_local by auto      
  qed
    
lemma Rely_chan_spec:
   assumes a0:"p_queuing conf  (pt (locals_' x ! i))" and
         a1:"channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems (locals_' x) \<subseteq># 
           (B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' x))" and
       a2:"(Normal x,Normal y)\<in>  Rely i  " and
       a3:"channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = 
             (B (port_channel conf (pt (locals_' x !i))) + 
            channel_sent_messages  (port_channel conf (pt (locals_' x !i)))  adds (locals_' x) ) -
            channel_received_messages  (port_channel conf (pt (locals_' x !i)))  rems (locals_' x)" and
       a4:"channel_messages (port_channel conf (pt (locals_' x !i))) rems [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) r_que_aux (locals_' x)" and
       a5:"channel_messages (port_channel conf (pt (locals_' x !i))) adds [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) a_que_aux (locals_' x)" and
       a6:"procs conf = length (locals_' x)"
      shows "channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) = 
             (B (port_channel conf (pt (locals_' x !i))) + 
            channel_sent_messages  (port_channel conf (pt (locals_' x !i)))  adds (locals_' y) ) -
            channel_received_messages  (port_channel conf (pt (locals_' x !i)))  rems (locals_' y) \<and>
            channel_received_messages  (port_channel conf (pt (locals_' x !i))) rems (locals_' y) \<subseteq># 
           (B (port_channel conf (pt (locals_' x !i))) + 
             channel_sent_messages  (port_channel conf (pt (locals_' x !i))) adds  (locals_' y))"
  using Rely_chan_eq[OF a0,of rems B, OF a1 a2 a3 a4 a5 a6] 
        Rely_subset[OF a0, of rems B, OF a1 a2 a3 a4 a5 a6] by auto

lemma Rely_chan_subset1:
  assumes 
       a1:"channel_messages (port_channel conf (pt (locals_' x !i))) rems [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) r_que_aux (locals_' x)" and
       a2:"(Normal x,Normal y)\<in>  Rely i  " and a3:"procs conf = length (locals_' x)"               
      shows "channel_messages (port_channel conf (pt (locals_' x !i))) rems [0..<length (locals_' y)] \<subseteq># 
               channel_messages  (port_channel conf (pt (locals_' x !i))) r_que_aux (locals_' y) " 
proof-
  have len:"length (locals_' x) = length (locals_' y)" using a2 unfolding Rely_def by auto 
  have Rel:"Rely_mod_chan x y i" using a2 unfolding Rely_def Rely_Send_Receive_def Rely_mod_chan_def
        by fast
  {
    assume "channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) \<noteq>
            channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) \<and>
            p_queuing conf (pt (locals_' x !i))"
    then obtain j where 
      mod_mess:"j<procs conf \<and>
       (port_channel conf (pt (locals_' x !i))) =  (port_channel conf (pt (locals_' x !j))) \<and>
        ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j)))) \<or> 
         (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))) \<and>
       ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
          (\<exists>m. r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
             r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) + m \<and>
             m\<subseteq># channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) \<and>
            channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = 
              channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) - m) \<and>
            a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) =  
            a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))) \<and>
        (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
           a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
         a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
           {#msg (locals_' x !j)#} + a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<and>         
         r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) = 
            r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))  \<and>
          size (channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j)))))) \<le> 
           channel_size (get_channel conf (port_channel conf (pt (locals_' x !j)))) \<and>
         channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = 
           channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) +   
           {#msg (locals_' x !j)#} ) 
       ) \<and> (\<forall>k. k\<noteq>j \<longrightarrow> locals_' x !k = locals_' y !k) \<and> 
       (\<forall>ch_id. ch_id\<noteq>(port_channel conf (pt (locals_' x !j))) \<longrightarrow> 
          a_que_aux (locals_' x !j) ch_id = a_que_aux (locals_' y !j) ch_id \<and>
          r_que_aux (locals_' x !j) ch_id = r_que_aux (locals_' y !j) ch_id)"
      using Rel unfolding Rely_mod_chan_def by auto      
    {assume "(r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
             r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))"
      then obtain m where
        "r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
         r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) + m" 
        using mod_mess by fast
      then have ?thesis
        by (metis (full_types)a3 a1 add_message_channel 
                  len mod_mess mset_subset_eq_add_left 
                  subset_mset.add_increasing2 subset_mset.le_add_same_cancel1)
    }
    moreover {assume "(r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
             r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))"
      then have "\<forall>j. r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !i))) =
                     r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i)))"
        using mod_mess by auto
      then have ?thesis using len a1  same_channel_messages by metis 
     }
     ultimately have ?thesis by auto
  }       
  moreover
  { assume ass0: "channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) =
            channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) \<or>
            \<not>p_queuing conf (pt (locals_' x !i))"
    then have "\<forall>j. r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !i))) =
                   r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i)))"
     using Rel unfolding Rely_mod_chan_def by auto
    then have ?thesis using len a1  same_channel_messages by metis 
  }
  ultimately show ?thesis by auto      
qed
  
lemma Rely_chan_subset2:
  assumes        
       a1:"channel_messages (port_channel conf (pt (locals_' x !i))) adds [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) a_que_aux (locals_' x)" and
       a2:"(Normal x,Normal y)\<in>  Rely i  " and a3:"procs conf = length (locals_' x)"                     
      shows "channel_messages (port_channel conf (pt (locals_' x !i))) adds [0..<length (locals_' y)] \<subseteq># 
               channel_messages  (port_channel conf (pt (locals_' x !i))) a_que_aux (locals_' y)" 
  proof-
  have len:"length (locals_' x) = length (locals_' y)" using a2 unfolding Rely_def by auto 
  have Rel:"Rely_mod_chan x y i" using a2 unfolding Rely_def Rely_Send_Receive_def Rely_mod_chan_def
        by fast
  {
    assume "channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) \<noteq>
            channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) \<and>
            p_queuing conf (pt (locals_' x !i))"
    then obtain j where 
      mod_mess:"j<procs conf \<and>
       (port_channel conf (pt (locals_' x !i))) =  (port_channel conf (pt (locals_' x !j))) \<and>
        ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j)))) \<or> 
         (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))) \<and>
       ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
          (\<exists>m. r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
             r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) + m \<and>
             m\<subseteq># channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) \<and>
            channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = 
              channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) - m) \<and>
            a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) =  
            a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))) \<and>
        (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
           a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
         a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
           {#msg (locals_' x !j)#} + a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<and>         
         r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) = 
            r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))  \<and>
          size (channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j)))))) \<le> 
           channel_size (get_channel conf (port_channel conf (pt (locals_' x !j)))) \<and>
         channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = 
           channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) +   
           {#msg (locals_' x !j)#} ) 
       ) \<and> (\<forall>k. k\<noteq>j \<longrightarrow> locals_' x !k = locals_' y !k) \<and> 
       (\<forall>ch_id. ch_id\<noteq>(port_channel conf (pt (locals_' x !j))) \<longrightarrow> 
          a_que_aux (locals_' x !j) ch_id = a_que_aux (locals_' y !j) ch_id \<and>
          r_que_aux (locals_' x !j) ch_id = r_que_aux (locals_' y !j) ch_id)"
      using Rel unfolding Rely_mod_chan_def by auto      
    {assume "(a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
             a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))"
      then obtain m where
        "a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
         a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) + m" 
        using mod_mess by force
      then have ?thesis
        by (metis (full_types) a3 a1 add_message_channel 
                  len mod_mess mset_subset_eq_add_left 
                  subset_mset.add_increasing2 subset_mset.le_add_same_cancel1)
    }
    moreover {assume "(a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
                      a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))"
      then have "\<forall>j. a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !i))) =
                     a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i)))"
        using mod_mess by auto
      then have ?thesis using len a1  same_channel_messages by metis 
     }
     ultimately have ?thesis by auto
  }       
  moreover
  { assume ass0: "channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) =
            channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) \<or>
            \<not>p_queuing conf (pt (locals_' x !i))"
    then have "\<forall>j. a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !i))) =
                   a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !i)))"
     using Rel unfolding Rely_mod_chan_def by auto
    then have ?thesis using len a1  same_channel_messages by metis 
  }
  ultimately show ?thesis by auto      
qed
  
lemma Rely_chan_subset:
  assumes        
       a1:"channel_messages (port_channel conf (pt (locals_' x !i))) rems [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) r_que_aux (locals_' x)" and
       a2:"channel_messages (port_channel conf (pt (locals_' x !i))) adds [0..<length (locals_' x)] \<subseteq># 
           channel_messages  (port_channel conf (pt (locals_' x !i))) a_que_aux (locals_' x)" and        
       a3:"(Normal x,Normal y)\<in>  Rely i  " and a4:"procs conf = length (locals_' x)"
      shows "channel_messages (port_channel conf (pt (locals_' x !i))) rems [0..<length (locals_' y)] \<subseteq># 
               channel_messages  (port_channel conf (pt (locals_' x !i))) r_que_aux (locals_' y) \<and>
             channel_messages (port_channel conf (pt (locals_' x !i))) adds [0..<length (locals_' y)] \<subseteq># 
               channel_messages  (port_channel conf (pt (locals_' x !i))) a_que_aux (locals_' y)"  
  using a1 a2 a3 a4 Rely_chan_subset1 Rely_chan_subset2 by blast
    
lemma rely_eq_channel:"         
          mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))))) = Suc i \<Longrightarrow>  
          (Normal x1, Normal y1) \<in> Rely i  \<Longrightarrow>
            (channel_messages (port_channel conf (pt (locals_' x1 ! i))) a_que_aux  (locals_' x1) )  = 
            (channel_messages (port_channel conf (pt (locals_' y1 ! i))) a_que_aux (locals_' y1))  \<and>
            (channel_messages (port_channel conf (pt (locals_' x1 ! i))) r_que_aux  (locals_' x1) )  = 
            (channel_messages (port_channel conf (pt (locals_' y1 ! i))) r_que_aux (locals_' y1) ) "
proof-
 let ?p = "port_channel conf (pt (locals_' x1 !i))"
 assume
        a1:"mut (the (chans (communication_' x1) ?p)) = Suc i" and
        a2:"(Normal x1, Normal y1) \<in> Rely i "
  have f1:"locals_' x1 ! i = locals_' y1 ! i" using a2 unfolding Rely_def by auto
  moreover have f2:" \<forall>j. evnt (locals_' x1 ! j) = evnt (locals_' y1 ! j) \<and> 
                         pt (locals_' x1 ! j) = pt (locals_' y1 ! j)" 
    using a2 unfolding Rely_def by auto
  moreover then have "(\<forall>j. 
                            (a_que_aux (locals_' x1 !j) (port_channel conf (pt (locals_' x1 !i)))) =  
                            (a_que_aux(locals_' y1 !j)) (port_channel conf (pt (locals_' x1 !i))) \<and>
                            (r_que_aux (locals_' x1 !j) (port_channel conf (pt (locals_' x1 !i)))) =  
                            (r_que_aux(locals_' y1 !j)) (port_channel conf (pt (locals_' x1 !i))))"    
  using a1 a2  unfolding Rely_def Rely_Send_Receive_def  apply simp by blast
  moreover have "length (locals_' x1) = length (locals_' y1)" 
    using a2 unfolding Rely_def by auto
  ultimately show ?thesis
    using same_channel_messages
    by (simp add: same_channel_messages) 
qed

lemma rely_eq_channel_inits:"         
          mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))))) = Suc i \<Longrightarrow>  
          (Normal x1, Normal y1) \<in> Rely i  \<Longrightarrow>
            (channel_messages (port_channel conf (pt (locals_' x1 ! i))) a_que_aux  (locals_' x1) ) -
             (channel_messages (port_channel conf (pt (locals_' x1 ! i))) adds [0..< (length (locals_' x1))]) = 
            (channel_messages (port_channel conf (pt (locals_' y1 ! i))) a_que_aux (locals_' y1) -
             (channel_messages (port_channel conf (pt (locals_' y1 ! i))) adds [0..< (length (locals_' y1))])) \<and>
            (channel_messages (port_channel conf (pt (locals_' x1 ! i))) r_que_aux  (locals_' x1) ) -
             (channel_messages (port_channel conf (pt (locals_' x1 ! i))) rems [0..< (length (locals_' x1))]) = 
            (channel_messages (port_channel conf (pt (locals_' y1 ! i))) r_que_aux (locals_' y1) ) -
             (channel_messages (port_channel conf (pt (locals_' y1 ! i))) rems [0..< (length (locals_' y1))])"
  apply (drule rely_eq_channel,assumption)
  unfolding Rely_def by auto
  
  

lemma rely_eq_queue:"
          (p_queuing conf (pt (locals_' x1 ! i))) \<Longrightarrow>         
          mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))))) = Suc i \<Longrightarrow>  
          (Normal x1, Normal y1) \<in> Rely i  \<Longrightarrow>
          chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))) = 
          chans (communication_' y1) (port_channel conf (pt (locals_' x1 !i)))"
proof-
  assume a0: "(p_queuing conf (pt (locals_' x1 ! i)))" and
        a1:"mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))))) = Suc i" and
        a2:"(Normal x1, Normal y1) \<in> Rely i "        
  thus ?thesis unfolding Rely_def Rely_Send_Receive_def by (simp,fastforce)
qed
  
subsection {* lemmas on reflexivity of Rely_Send*}
  
lemma reflexive_Guarantee_Send:
  "i < n \<Longrightarrow> (Normal s, Normal s) \<in> Guarantee_Send_Receive i"
  unfolding Guarantee_Send_Receive_def Guarantee_Send_Receive'_def 
            Guarantee_mod_chan_def
  by auto


lemma reflexive_Guarantee_Send':           
  "i < n \<Longrightarrow> (Normal s, Normal s) \<in> Guarantee i"
  unfolding Guarantee_def Guarantee_Send_Receive'_def  
    Guarantee_mod_chan_def by auto  
  

lemma sta_ch_spec_mut:" 
           Sta (\<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>                 
                \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                {x.  ch_spec B adds rems (port_channel conf (pt ((locals_' x) ! i))) x})
             (Rely i )"
unfolding  Sta_def 
proof clarify
  fix i y x'
  assume
   a0:"ch_spec B adds rems (port_channel conf (pt (locals_' (x'::'a vars_scheme) ! i))) x'" and
   a1:"p_queuing conf (pt (locals_' x' ! i))" and
   a2:"port_get_mutex conf (communication_' x') (pt (locals_' x' ! i)) = Suc i" and
   a3:"(Normal x', (y::('a vars_scheme, 'b) xstate)) \<in> Rely i  " 
  then obtain y' where y:"y=Normal y' \<and> length (locals_' x') = length (locals_' y')" 
    unfolding Rely_def by auto
  have eq_chan:"channel_messages (port_channel conf (pt (locals_' x' ! i))) a_que_aux  (locals_' x') = 
                channel_messages (port_channel conf (pt (locals_' y' ! i))) a_que_aux  (locals_' y') \<and>
                channel_messages (port_channel conf (pt (locals_' x' ! i))) r_que_aux  (locals_' x') = 
                channel_messages (port_channel conf (pt (locals_' y' ! i))) r_que_aux  (locals_' y')"
  using rely_eq_channel a1 a2 a3 y 
    unfolding port_get_mutex_def  channel_get_mutex_def by fastforce
  also have eq_q:"chans (communication_' x') (port_channel conf (pt (locals_' x' !i))) = 
                  chans (communication_' y') (port_channel conf (pt (locals_' x' !i)))"
  using rely_eq_queue[OF a1]  using a1 a2 a3 y 
    unfolding port_get_mutex_def channel_get_mutex_def by fastforce
  have eq_locals:"locals_' x' !i = locals_' y'!i" using a3 y unfolding Rely_def by auto
  then have eq:"pt (locals_' x' !i) = pt(locals_' y'!i)" by auto
  have f1:"p_queuing conf (pt (locals_' y' ! i))" using a1 y a3 unfolding Rely_def by auto
  have f2:"port_get_mutex conf (communication_' y') (pt (locals_' y' ! i)) = Suc i"
    using a1 a2 a3 y
    unfolding Rely_def Rely_Send_Receive_def  
              port_get_mutex_def channel_get_mutex_def Let_def
              apply simp
    by fastforce
  have f3:"ch_spec B adds rems (port_channel conf (pt (locals_' y' ! i))) y'"
    using a0 eq_chan eq_q eq_locals y
    unfolding ch_spec_def  
        channel_received_messages_def channel_sent_messages_def        
    by auto  
  then show "\<exists>y'. y = Normal y' \<and>
            y' \<in> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>                  
                 \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                  {x. ch_spec B adds rems (port_channel conf (pt (locals_' x ! i))) x}"
   using y f1 f2 f3 by auto
qed
    


lemma sta_send_mod_que:"Sta
          (\<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
           \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
            add_mset (msg (\<acute>locals ! i))
             (B (port_channel conf (pt (\<acute>locals ! i))) + 
             channel_sent_messages (port_channel conf (pt (\<acute>locals ! i))) adds \<acute>locals -
             channel_received_messages (port_channel conf (pt (\<acute>locals ! i))) rems \<acute>locals) \<and>
           channel_received_messages  (port_channel conf (pt (\<acute>locals ! i))) rems \<acute>locals  \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) + 
              channel_sent_messages  (port_channel conf (pt (\<acute>locals ! i))) adds \<acute>locals \<and>
            size (channel_get_messages  (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
            \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>)
          (Rely i )
" 
unfolding  Sta_def 
proof clarify
  fix i y x'
assume
   a1:"p_queuing conf (pt (locals_' (x'::'a vars_scheme) ! i))" and
   a2:"port_get_mutex conf (communication_' x') (pt (locals_' x' ! i)) = Suc i" and
   a3:"(Normal x', (y::('a vars_scheme, 'b) xstate)) \<in> Rely i   " and  
   a4:"channel_get_messages (the (chans (communication_' x') (port_channel conf (pt (locals_' x' ! i))))) =
       add_mset (msg (locals_' x' ! i))
        (B (port_channel conf (pt (locals_' x' ! i))) + 
         channel_sent_messages (port_channel conf (pt (locals_' x' ! i))) adds (locals_' x') -
         channel_received_messages (port_channel conf (pt (locals_' x' ! i))) rems (locals_' x'))" and
   a5:"channel_received_messages  (port_channel conf (pt (locals_' x' ! i))) rems (locals_' x')  \<subseteq>#
        B (port_channel conf (pt (locals_' x' ! i))) + 
          channel_sent_messages  (port_channel conf (pt (locals_' x' ! i))) adds  (locals_' x')" and 
   a6:"size (channel_get_messages  (the (chans (communication_' x') (port_channel conf (pt (locals_' x' ! i))))))
        \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' x' ! i))))" 
  then obtain y' where y:"y=Normal y' \<and> length (locals_' x') = length (locals_' y')" 
    unfolding Rely_def by auto
  have eq_chan:"(channel_messages  (port_channel conf (pt (locals_' x' ! i))) a_que_aux (locals_' x') ) -
                 (channel_messages (port_channel conf (pt (locals_' x' ! i))) adds [0..< (length (locals_' x'))]) = 
                (channel_messages  (port_channel conf (pt (locals_' y' ! i))) a_que_aux  (locals_' y'))-
                 (channel_messages (port_channel conf (pt (locals_' y' ! i))) adds [0..< (length (locals_' y'))]) \<and>
                 (channel_messages  (port_channel conf (pt (locals_' x' ! i))) r_que_aux (locals_' x') )-
                 (channel_messages (port_channel conf (pt (locals_' x' ! i))) rems [0..< (length (locals_' x'))]) = 
                 (channel_messages  (port_channel conf (pt (locals_' y' ! i))) r_que_aux  (locals_' y'))-
                 (channel_messages (port_channel conf (pt (locals_' y' ! i))) rems [0..< (length (locals_' y'))])"
    using rely_eq_channel_inits using a1 a2 a3 y 
    unfolding port_get_mutex_def  Let_def channel_get_mutex_def by blast
  also have eq_q:"chans (communication_' x') (port_channel conf (pt (locals_' x' !i))) = 
                  chans (communication_' y') (port_channel conf (pt (locals_' x' !i)))"
  using rely_eq_queue[OF a1]  using a1 a2 a3 y 
    unfolding port_get_mutex_def  Let_def channel_get_mutex_def by fastforce
  have eq_locals:"locals_' x' !i = locals_' y'!i" using a3 y unfolding Rely_def by auto
  have f1:"p_queuing conf (pt (locals_' y' ! i))" using a1 y a3 unfolding Rely_def by auto
  have f2:"port_get_mutex conf (communication_' y') (pt (locals_' y' ! i)) = Suc i"
    using a1 a2 a3 y 
    unfolding Rely_def Rely_Send_Receive_def port_get_mutex_def  channel_get_mutex_def
    by fastforce
  have f3:"channel_get_messages (the (chans (communication_' y') (port_channel conf (pt (locals_' y' ! i))))) =
        B (port_channel conf (pt (locals_' y' ! i))) + 
          channel_sent_messages (port_channel conf (pt (locals_' y' ! i))) adds (locals_' y') -
          channel_received_messages (port_channel conf (pt (locals_' y' ! i))) rems (locals_' y') + 
            {# msg (locals_' y' ! i) #} \<and>
         channel_received_messages (port_channel conf (pt (locals_' y' ! i))) rems  (locals_' y') \<subseteq>#
          B (port_channel conf (pt (locals_' y' ! i))) + 
            channel_sent_messages (port_channel conf (pt (locals_' y' ! i))) adds   (locals_' y') \<and>
      size (channel_get_messages  (the (chans (communication_' y') (port_channel conf (pt (locals_' y' ! i))))))
        \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' y' ! i))))"
      using a4 a5 a6 eq_chan eq_q eq_locals
      unfolding  channel_received_messages_def channel_sent_messages_def 
        by auto
  then show "\<exists>y'. y = Normal y' \<and>
                   y' \<in> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                         \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
                          add_mset (msg (\<acute>locals ! i))
                            (B (port_channel conf (pt (\<acute>locals ! i))) + 
                              channel_sent_messages (port_channel conf (pt (\<acute>locals ! i))) adds \<acute>locals -
                              channel_received_messages (port_channel conf (pt (\<acute>locals ! i))) rems \<acute>locals) \<and>
                           channel_received_messages (port_channel conf (pt (\<acute>locals ! i))) rems \<acute>locals  \<subseteq>#
                          B (port_channel conf (pt (\<acute>locals ! i))) +
                          channel_sent_messages (port_channel conf (pt (\<acute>locals ! i))) adds \<acute>locals \<and>
                          size (channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
                          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"
   using y f1 f2 f3 by fastforce
qed
subsection {*Guarantee is in Rely*}
text{* we prove that Guarantee j is in Rely i for $j\<noteq>i$ *}

lemma Guar_in_Rely_i1:
"i < n \<Longrightarrow>
 x < n \<Longrightarrow>
 x \<noteq> i \<Longrightarrow>
 a = Normal x1 \<Longrightarrow>
 b = Normal y1 \<Longrightarrow>
 \<forall>j<n. x \<noteq> j \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow>
  (locals_' x1)!i = (locals_' y1)!i"
by auto

lemma Guar_in_Rely_i2:
"i < n \<Longrightarrow>
 x < n \<Longrightarrow>
 x \<noteq> i \<Longrightarrow>
 a = Normal x1 \<Longrightarrow>
 b = Normal y1 \<Longrightarrow>
 \<forall>j<n. x \<noteq> j \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow>
 ports (communication_' x1) = ports (communication_' y1) \<Longrightarrow> 
 ports (communication_' x1) =  ports (communication_' y1)
"
by auto

lemma Guar_in_Rely_i3:
"i < n \<Longrightarrow>
 x < n \<Longrightarrow>
 x \<noteq> i \<Longrightarrow>
 a = Normal x1 \<Longrightarrow>
 b = Normal y1 \<Longrightarrow>
 \<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow> 
 (\<forall>ch. ch \<noteq> port_channel conf (pt (locals_' x1 ! x)) \<longrightarrow>
      chans (communication_' x1) ch = chans (communication_' y1) ch \<and>
     (a_que_aux (locals_' x1 !x) ch = a_que_aux (locals_' y1 !x) ch) \<and> 
     (r_que_aux (locals_' x1 !x) ch = r_que_aux (locals_' y1 !x) ch)) \<Longrightarrow>
 pt (locals_' x1 ! x) = pt (locals_' y1 ! x) \<Longrightarrow>
  (a_que_aux (locals_' x1 !x) (port_channel conf (pt (locals_' x1 !x))) \<noteq> 
   a_que_aux (locals_' y1 !x) (port_channel conf (pt (locals_' x1 !x))) \<or>
   r_que_aux (locals_' x1 !x) (port_channel conf (pt (locals_' x1 !x))) \<noteq> 
   r_que_aux (locals_' y1 !x) (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
    mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 \<or>
    mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 ) \<Longrightarrow>  
 (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x)))\<noteq> 
  chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
      mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 \<or> 
      mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 ) \<Longrightarrow>    
    (mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) \<noteq>
     mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x)))))) \<longrightarrow>
      (mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = 0 \<or> 
      mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = 0) \<Longrightarrow>  
  ((mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))))) = i + 1 \<or> 
   mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !i))))) = i + 1)  \<longrightarrow>
      chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))) =
      chans (communication_' y1) (port_channel conf (pt (locals_' x1 !i))) \<and>
      (\<forall>j. (a_que_aux (locals_' x1 !j) (port_channel conf (pt (locals_' x1 !i)))) =  
                   (a_que_aux(locals_' y1 !j)) (port_channel conf (pt (locals_' x1 !i))) \<and>
                   (r_que_aux (locals_' x1 !j) (port_channel conf (pt (locals_' x1 !i)))) =  
                   (r_que_aux(locals_' y1 !j)) (port_channel conf (pt (locals_' x1 !i))))                         
           )
"
proof(clarify)
  assume a0:" i < n" and
         a1:"x < n" and
         a2:"x \<noteq> i" and
         a3:"a = Normal x1" and
         a4:"b = Normal y1" and
         a5:"\<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j" and         
         a7:" (\<forall>ch. ch \<noteq> port_channel conf (pt (locals_' x1 ! x)) \<longrightarrow>
                  chans (communication_' x1) ch = chans (communication_' y1) ch \<and>
                  (a_que_aux (locals_' x1 !x) ch = a_que_aux (locals_' y1 !x) ch) \<and> 
                  (r_que_aux (locals_' x1 !x) ch = r_que_aux (locals_' y1 !x) ch))" and
         a8:"pt (locals_' x1 ! x) = pt (locals_' y1 ! x)" and
         a9:"(chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x)))\<noteq> 
              chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
                mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 \<or> 
                mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 )" and
         a10:"(mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) \<noteq>
               mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x)))))) \<longrightarrow>
                  (mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = 0 \<or> 
                   mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = 0)" and 
         a11:" a_que_aux (locals_' x1 ! x) (port_channel conf (pt (locals_' x1 ! x))) \<noteq>
               a_que_aux (locals_' y1 ! x) (port_channel conf (pt (locals_' x1 ! x))) \<or>
               r_que_aux (locals_' x1 ! x) (port_channel conf (pt (locals_' x1 ! x))) \<noteq>
               r_que_aux (locals_' y1 ! x) (port_channel conf (pt (locals_' x1 ! x))) \<longrightarrow>
                 mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 \<or>
                 mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 " and
         a12:"mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 ! i))))) = i + 1 \<or>
              mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 ! i))))) = i + 1"    
    have "chans (communication_' x1) (port_channel conf (pt (locals_' x1 ! i))) =
          chans (communication_' y1) (port_channel conf (pt (locals_' x1 ! i)))"
    using a0 a1 a2 a3 a4 a5 a7 a8 a9 a10  a12
    apply (cases "port_channel conf (pt (locals_' y1 ! i)) = port_channel conf (pt (locals_' y1 ! x))")
      apply fastforce
      by force
    also have "(\<forall>j. a_que_aux (locals_' x1 ! j) (port_channel conf (pt (locals_' x1 ! i))) =
                    a_que_aux (locals_' y1 ! j) (port_channel conf (pt (locals_' x1 ! i))) \<and>
                    r_que_aux (locals_' x1 ! j) (port_channel conf (pt (locals_' x1 ! i))) =
                    r_que_aux (locals_' y1 ! j) (port_channel conf (pt (locals_' x1 ! i))))"
    using a0 a1 a2 a3 a4 a5 a7 a8 a11 a10 a12 
    apply clarify 
    apply (cases "port_channel conf (pt (locals_' y1 ! i)) = port_channel conf (pt (locals_' y1 ! x))")
      apply fastforce      
      by metis
  ultimately show 
   "chans (communication_' x1) (port_channel conf (pt (locals_' x1 ! i))) =
    chans (communication_' y1) (port_channel conf (pt (locals_' x1 ! i))) \<and>
    (\<forall>j. a_que_aux (locals_' x1 ! j) (port_channel conf (pt (locals_' x1 ! i))) =
          a_que_aux (locals_' y1 ! j) (port_channel conf (pt (locals_' x1 ! i))) \<and>
          r_que_aux (locals_' x1 ! j) (port_channel conf (pt (locals_' x1 ! i))) =
          r_que_aux (locals_' y1 ! j) (port_channel conf (pt (locals_' x1 ! i))))" by auto
qed

lemma Guar_in_Rely_i4:
"i < n \<Longrightarrow>
 x < n \<Longrightarrow>
 x \<noteq> i \<Longrightarrow>
 a = Normal x1 \<Longrightarrow>
 b = Normal y1 \<Longrightarrow>
 \<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow> 
 (\<forall>ch. ch \<noteq> port_channel conf (pt (locals_' x1 ! x)) \<longrightarrow>
      chans (communication_' x1) ch = chans (communication_' y1) ch) \<Longrightarrow>
 ((\<exists>ch. chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))) =  Some ch \<and> 
     chan_queuing ch) \<longrightarrow>
  (\<exists>ch. chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))) =  Some ch \<and> 
     chan_queuing ch)) \<Longrightarrow>
 (\<forall>ch_id.
     ((\<exists>ch. chans (communication_' x1) ch_id =  Some ch \<and> chan_queuing ch) \<longrightarrow>
      (\<exists>ch. chans (communication_' y1) ch_id =  Some ch \<and> chan_queuing ch)))"
apply clarify
apply (case_tac "ch_id  = port_channel conf (pt (locals_' y1 ! x))")
  by metis+
    
 lemma guar_in_rely_i5:           
  assumes a0:"j\<noteq>i" and a1:"Guarantee_mod_chan x y j" and
    a2:"(chans (communication_' x) (port_channel conf (pt (locals_' x !j)))\<noteq> 
        chans (communication_' y) (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
          (mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) = j + 1 \<or> 
           mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = j + 1))" and
    a3:"(\<forall>ch_id. ch_id\<noteq>(port_channel conf (pt (locals_' x !j))) \<longrightarrow>
            chans (communication_' x) ch_id = chans (communication_' y) ch_id)" and
    a4:" (\<forall>ch_id. (ch_id \<noteq> (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
               (a_que_aux (locals_' x !j) ch_id = a_que_aux (locals_' y !j) ch_id) \<and> 
               (r_que_aux (locals_' x !j) ch_id = r_que_aux (locals_' y !j) ch_id)))" and
    a5:"\<forall>k. k\<noteq>j \<longrightarrow> locals_' x!k =locals_' y!k" and
    a6:"j<procs conf" 
  shows "Rely_mod_chan x y i"     
proof-
  {
   assume eq_chan:"(channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) \<noteq>
      channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))))" and
          p_queuing:"p_queuing conf (pt (locals_' x !i))"          
   then have eq_port:"port_channel conf (pt (locals_' x !i)) = port_channel conf (pt (locals_' x !j))"
     using a3 by auto 
   have p_q:"p_queuing conf (pt (locals_' x !j))" using eq_port p_queuing p_queuing_def by auto 
   moreover have "((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
        r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j)))) \<or> 
       (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
        a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))))) \<and>
       ((r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
          r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
          (\<exists>m. r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
             r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) + m \<and>
             m\<subseteq># channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) \<and>
            channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = 
              channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) - m) \<and>
            a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) =  
            a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))) \<and>
        (a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))\<noteq>
           a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<longrightarrow>
         a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) = 
           {#msg (locals_' x !j)#} + a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<and>         
         r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) = 
         r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j)))  \<and>
          size (channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j)))))) \<le> 
           channel_size (get_channel conf (port_channel conf (pt (locals_' x !j)))) \<and>
         channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !j))))) = 
           channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !j))))) +   
           {#msg (locals_' x !j)#} ) 
       )"
     using a1 eq_chan p_queuing eq_port p_q unfolding Guarantee_mod_chan_def by fastforce
   then have ?thesis using eq_chan p_queuing a5 a4  a6 unfolding Rely_mod_chan_def
     using eq_port by blast 
  } note l1 = this
  moreover {
    assume eq_chan:"(channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) =
       channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i)))))) \<or>
             \<not> (p_queuing conf (pt (locals_' x !i)))"      
      {assume eq_chann:"(channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) =
             channel_get_messages (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))))"
        {assume eq_port:"port_channel conf (pt (locals_' x !i)) = port_channel conf (pt (locals_' x !j))"
         then have "r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) =
            r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<and>
          a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) =
            a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j)))" 
         using a1 eq_chan eq_chann unfolding Guarantee_mod_chan_def by auto         
         then have ?thesis using a5 eq_chann eq_port unfolding Rely_mod_chan_def by fastforce          
        }   
        moreover{assume eq_port:"port_channel conf (pt (locals_' x !i)) \<noteq> port_channel conf (pt (locals_' x !j))"            
           then have ?thesis using a5 eq_chann eq_port unfolding Rely_mod_chan_def
             by (metis a4) 
        }     
        ultimately have "?thesis" by auto
      }
      moreover 
      {assume not_pque:"\<not> p_queuing conf (pt (locals_' x !i))"
         {assume eq_port:"port_channel conf (pt (locals_' x !i)) = port_channel conf (pt (locals_' x !j))"
           then have "r_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) =
            r_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j))) \<and>
            a_que_aux (locals_' y !j) (port_channel conf (pt (locals_' x !j))) =
            a_que_aux (locals_' x !j) (port_channel conf (pt (locals_' x !j)))" 
           using a1 eq_chan not_pque unfolding Guarantee_mod_chan_def p_queuing_def by auto            
          then have ?thesis using a5 eq_port not_pque unfolding Rely_mod_chan_def by auto           
         }   
         moreover{
           assume eq_port:"port_channel conf (pt (locals_' x !i)) \<noteq> port_channel conf (pt (locals_' x !j))"            
           then have ?thesis using a5 not_pque eq_port unfolding Rely_mod_chan_def             
             by (metis a4) 
        }     
        ultimately have "?thesis" by auto         
     }
     ultimately have ?thesis using eq_chan by auto
  }ultimately show ?thesis by auto     
qed


lemma Guar_in_Rely_i:
"i < n \<Longrightarrow> 
 x < n \<Longrightarrow> x \<noteq> i \<Longrightarrow>
 procs conf = n \<Longrightarrow>
 (a::(vars, 'a) xstate, b::(vars, 'a) xstate) \<in> Guarantee x  \<Longrightarrow> 
 (a, b) \<in> Rely i"
proof-
  assume a0:"i<n" and
         a1:"x<n" and
         a2:"x\<noteq>i" and a2':" procs conf = n" and
         a3:"(a,b) \<in> Guarantee x"
 then obtain x1 y1 where
a3a:"a = Normal x1" and
 a3b:"b = Normal y1" and
  a30:"length (locals_' x1) = length (locals_' y1)" and   
  a3':"evnt (locals_' x1 !x) = evnt (locals_' y1 !x) \<and> 
       pt (locals_' x1 !x) =  pt (locals_' y1 !x) \<and>
       state_conf x1 = state_conf y1" and
  a3c: "(\<forall>j. (j\<noteq>x) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j)" and 
  a3'':"((evnt ((locals_' x1)!x) = Send_Message_Q \<or> 
          evnt ((locals_' x1)!x) = Receive_Message_Q \<or>
         evnt ((locals_' x1)!x) = Clear_Message_Q) \<longrightarrow>
          (x1,y1)\<in> Guarantee_Send_Receive' x)"
   unfolding Guarantee_def by fastforce
  then have a3'':"(x1,y1)\<in> Guarantee_Send_Receive' x"
    using Evnt.exhaust  by auto
  then have
  g1:"(\<forall>ch_id. ch_id\<noteq>(port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
            chans (communication_' x1) ch_id = chans (communication_' y1) ch_id \<and>
            (a_que_aux (locals_' x1 !x) ch_id = a_que_aux (locals_' y1 !x) ch_id) \<and> 
               (r_que_aux (locals_' x1 !x) ch_id = r_que_aux (locals_' y1 !x) ch_id))" and     
  g2:" schedule (locals_' x1 !x) =  schedule (locals_' y1 !x) \<and>      
     (\<forall>ch_id. (ch_id \<noteq> (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
               (a_que_aux (locals_' x1 !x) ch_id = a_que_aux (locals_' y1 !x) ch_id) \<and> 
               (r_que_aux (locals_' x1 !x) ch_id = r_que_aux (locals_' y1 !x) ch_id))) \<and>
    ((a_que_aux (locals_' x1 !x) \<noteq> a_que_aux (locals_' y1 !x) \<or> 
     (r_que_aux (locals_' x1 !x) \<noteq> r_que_aux (locals_' y1 !x))) \<longrightarrow>
      (mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 \<or>
       mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1)
    ) \<and>
    (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x)))\<noteq> 
    chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
      (mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 \<or> 
       mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1)) \<and> 
   (mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) \<noteq>
    mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) \<longrightarrow>
      (mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = 0 \<or> 
      mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = 0))" 
    unfolding Guarantee_Send_Receive'_def
    by auto 
   have"ports (communication_' x1) = ports (communication_' y1) \<and>
   ({ch. chans (communication_' x1) ch = None} = 
      {ch. chans (communication_' y1) ch = None}) \<and>
    ({ch. \<exists>ch1. chans (communication_' x1) ch = Some ch1} = 
      {ch. \<exists>ch1. chans (communication_' y1) ch = Some ch1})"    
    using  a3'' unfolding Guarantee_Send_Receive'_def 
    by clarify
   moreover have 
    "(\<forall>ch_id.
      ((\<exists>ch. chans (communication_' x1) ch_id =  Some ch \<and> chan_queuing ch) \<longrightarrow>
      (\<exists>ch. chans (communication_' y1) ch_id =  Some ch \<and> chan_queuing ch)))"
    using a3 a3' a3'' Guar_in_Rely_i4[OF a0 a1 a2 a3a a3b a3c] 
    unfolding Guarantee_Send_Receive'_def by auto
  moreover have "((mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))))) = i + 1 \<or> 
   mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !i))))) = i + 1)  \<longrightarrow>
      chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))) =
      chans (communication_' y1) (port_channel conf (pt (locals_' x1 !i))) \<and>
      (\<forall>j. (a_que_aux (locals_' x1 !j) (port_channel conf (pt (locals_' x1 !i)))) =  
                   (a_que_aux(locals_' y1 !j)) (port_channel conf (pt (locals_' x1 !i))) \<and>
                   (r_que_aux (locals_' x1 !j) (port_channel conf (pt (locals_' x1 !i)))) =  
                   (r_que_aux(locals_' y1 !j)) (port_channel conf (pt (locals_' x1 !i))))                         
           )
   " using Guar_in_Rely_i3[OF a0 a1 a2 a3a a3b a3c g1 ] a3'  g2 by metis
  
  moreover have "(\<forall>ch_id. 
      (\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (pt (locals_' x1 !j))) \<longrightarrow> 
      chans (communication_' x1) ch_id = chans (communication_' y1) ch_id)"
    using a3'' a1 a2'  unfolding Guarantee_Send_Receive'_def by auto             
        
  moreover have "(\<forall>ch_id. 
      (\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (pt (locals_' x1 !j))) \<longrightarrow> 
      chans (communication_' x1) ch_id = chans (communication_' y1) ch_id \<and> 
     (\<forall>i.(a_que_aux (locals_' x1 !i) ch_id = a_que_aux (locals_' y1 !i) ch_id) \<and> 
         (r_que_aux (locals_' x1 !i) ch_id = r_que_aux (locals_' y1 !i) ch_id) ))"
    using a1 a2' a3c g1 by force
          
  moreover have G:"Guarantee_mod_chan x1  y1 x" using a3'' unfolding Guarantee_Send_Receive'_def
    by clarsimp
  then have "Rely_mod_chan x1 y1 i" using guar_in_rely_i5[OF a2  G _ _ _ a3c] g1 g2     
    by (simp add: a1 a2') 
    
  ultimately have "(x1,y1)\<in>Rely_Send_Receive i"
    unfolding Rely_Send_Receive_def  by fastforce
  thus ?thesis using a2 a3a a3b a30 a3' a3c   unfolding Rely_def
   by auto     
qed
    

definition Rely_System
where 
"Rely_System \<equiv> {(x,y). (\<exists>x1 y1. x=Normal x1 \<and> y=Normal y1 \<and> 
                     locals_' x1 = locals_' y1 \<and> 
                     communication_' x1 = communication_' y1)}
"


lemma same_local:"(pt (locals_' V[i := (locals_' V ! i)
                       \<lparr>ret_msg := port_get_message conf (communication_' V) 
                         (pt (locals_' V ! i))\<rparr>] ! i)) =
                  (pt (locals_' V !i))"
by (metis (no_types, lifting) le_eq_less_or_eq linorder_neqE_nat 
     list_update_beyond locals.select_convs(2) locals.surjective 
     locals.update_convs(5) nth_list_update)
   
section {* Property Definitions *}

  
definition Invariant 
where
"Invariant B adds rems i \<equiv>                                         
  {s. state_conf s}   \<inter> {s. channel_spec B adds rems (port_channel conf (pt (locals_' s !i))) s} \<inter> 
           {s. channel_messages (port_channel conf (pt (locals_' s !i))) rems [0..<length (locals_' s)] \<subseteq># 
               channel_messages  (port_channel conf (pt (locals_' s !i))) r_que_aux (locals_' s) \<and>
               channel_messages (port_channel conf (pt (locals_' s !i))) adds [0..<length (locals_' s)] \<subseteq># 
               channel_messages  (port_channel conf (pt (locals_' s !i))) a_que_aux (locals_' s)}
"  

lemma procs_len_locals:"i< procs conf \<Longrightarrow>    
      x\<in> Invariant B adds rems i \<Longrightarrow>
     i< length (locals_' x)"
  unfolding Invariant_def state_conf_def by auto
 
lemma Invariant_eq:  
    "chans (communication_' x1) =chans(communication_' y1) \<Longrightarrow>
     ports (communication_' x1) = ports(communication_' y1) \<Longrightarrow>
     (x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
     a_que_aux ((locals_' x1)!i)  = a_que_aux ((locals_' y1)!i)  \<Longrightarrow>
     r_que_aux ((locals_' x1)!i)  = r_que_aux ((locals_' y1)!i) \<Longrightarrow>
     x1\<in> Invariant B adds rems i \<Longrightarrow>
     y1\<in> Invariant B adds rems i"
  unfolding Invariant_def 
  apply auto
    using  preserves_locals_D1 unfolding   state_conf_def apply fastforce
      using channel_spec_eq  preserves_locals_D2
      apply (simp add: channel_spec_eq preserves_locals_D3)         
   by (simp add: preserves_locals_D1 preserves_locals_D3 add_channel_message_not_evnt)+         
        
    
definition pre_i 
where
"pre_i B adds rems i  \<equiv>
  Invariant B adds rems i"
                      
definition pre_send 
where
"pre_send B adds rems i \<equiv> pre_i B adds rems i  \<inter> \<lbrace>evnt (\<acute>locals!i) = Send_Message_Q \<rbrace>"
(* remove for Case-Study
definition pre_receive
where
"pre_receive B i \<equiv> pre_i B i \<inter> \<lbrace>evnt (\<acute>locals!i) = Receive_Message_Q \<rbrace>"

*) 

definition chans_spec
where
"chans_spec B adds rems \<equiv>
  {s.  \<forall>ch_id. 
     channel_spec B adds rems ch_id s }
"


definition Post_Send
where
"Post_Send B adds rems i \<equiv> Invariant B adds rems i \<inter> 
                 \<lbrace>(ret_n ((\<acute>locals)!i)) = 1 \<and>                        
                      {# (msg ((\<acute>locals)!i)) #} \<subseteq># 
                  a_que_aux (\<acute>locals!i) (port_channel conf (pt (\<acute>locals !i))) \<rbrace>
"

definition Post_Receive
where
"Post_Receive B adds rems i \<equiv> 
  {s. s\<in>Invariant B adds rems i}  \<inter> 
  \<lbrace>(ret_n ((\<acute>locals)!i)) = 1 \<longrightarrow>                      
    (comm_ex_port_id (\<acute>communication)  ((pt ((\<acute>locals)!i)))) \<and> 
    the (ret_msg ((\<acute>locals)!i)) \<in># 
     (B (port_channel conf (pt ((\<acute>locals)!i))) +                 
        channel_sent_messages (port_channel conf  (pt ((\<acute>locals)!i))) adds \<acute>locals) 
  \<rbrace>
"

definition Post_Arinc_i
where                
"Post_Arinc_i B adds rems i \<equiv> Invariant B adds rems i
"
 

definition Post_Arinc
where                
"Post_Arinc B adds rems i \<equiv> Invariant B adds rems i
"
 
definition Inv_QueCom_ch
where
"Inv_QueCom_ch B adds rems ch_id  \<equiv> 
    {s. state_conf s   \<and> channel_spec B adds rems ch_id s \<and> 
    channel_messages ch_id rems [0..<length (locals_' s)] \<subseteq># 
    channel_messages  ch_id r_que_aux (locals_' s) \<and>
    channel_messages ch_id adds [0..<length (locals_' s)] \<subseteq># 
    channel_messages  ch_id a_que_aux (locals_' s)}"  

definition Pre_QueCom_ch
  where
    "Pre_QueCom_ch B adds rems ch_id  \<equiv>   
   {s. state_conf s} \<inter> {s. (\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (pt (locals_' s !j))) \<longrightarrow>
       s\<in>Inv_QueCom_ch B adds rems ch_id }"
    
definition Inv_QueCom
where
"Inv_QueCom B adds rems  \<equiv> {s. state_conf s}   \<inter> {s. \<forall>ch_id. channel_spec B adds rems ch_id s} \<inter> 
           {s. \<forall>ch_id. 
                 channel_messages ch_id rems [0..<length (locals_' s)] \<subseteq># 
                 channel_messages  ch_id r_que_aux (locals_' s) \<and>
                 channel_messages ch_id adds [0..<length (locals_' s)] \<subseteq># 
                  channel_messages  ch_id a_que_aux (locals_' s)}"    

subsection {* lemmas on stability and reflexivity of Rely_Send*}

lemma eq_locals:
 "length (locals_' x) = length (locals_' y) \<Longrightarrow>
  \<forall>i<length (locals_' x). msgc (locals_' x !i) ch_id = msgc (locals_' y !i) ch_id \<Longrightarrow>
  channel_messages  ch_id msgc (locals_' x)  =
  channel_messages  ch_id msgc  (locals_' y) "  
  by (metis same_channel_messages)
      
lemma rely_state_conf:
  assumes a1:"(Normal x', Normal y') \<in> Rely i" and
          a2:"state_conf x'" 
        shows"state_conf y'"
  using  a1 a2 unfolding state_conf_def Rely_def by auto
    
lemma sta_invariant_rely_send:       
 "i<procs conf \<Longrightarrow> Sta (Invariant B adds rems i) (Rely i)"
unfolding Invariant_def Sta_def 
proof clarify  
  fix y x'
  assume a0':"i< procs conf" and a0: "state_conf x'" and         
         a2:"channel_spec B adds rems  (port_channel conf (pt (locals_' x' ! i))) x'" and
         a2':" channel_messages (port_channel conf (pt (locals_' x' ! i))) rems [0..<length (locals_' x')] \<subseteq>#
              channel_messages (port_channel conf (pt (locals_' x' ! i))) r_que_aux (locals_' x')" and 
         a2'':"channel_messages (port_channel conf (pt (locals_' x' ! i))) adds [0..<length (locals_' x')] \<subseteq>#
              channel_messages (port_channel conf (pt (locals_' x' ! i))) a_que_aux (locals_' x')" and
         a3:"(Normal x', (y::('a vars_scheme, 'b) xstate)) \<in> Rely i" 
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_def by auto 
  have i_len:"i<length (locals_' x')" 
    using a0 a0' a2 procs_len_locals unfolding state_conf_def by fastforce   
  have procs_len:"procs conf = length (locals_' x')"
        using a0 a0' a2 procs_len_locals unfolding state_conf_def by fastforce
  have len:"length (locals_' x') = length (locals_' y')" 
    using y a3 unfolding Rely_def by auto
  have pt:"pt ((locals_' x')!i) = pt ((locals_' y')!i)"
    using y a3 unfolding Rely_def by auto
  have "channel_spec B adds rems (port_channel conf (pt (locals_' y' ! i))) y'"
  proof-
    { 
    let ?ch_id = "(port_channel conf (pt (locals_' x' ! i)))"
    fix ch'
    assume ass01: "chans (communication_' y') (port_channel conf (pt (locals_' y' ! i))) = Some ch' \<and>
            ch_id_queuing conf (port_channel conf (pt (locals_' y' ! i)))"

    then have "\<exists>ch'. chans (communication_' x') (port_channel conf (pt (locals_' x' ! i))) = Some ch' \<and>
               ch_id_queuing conf (port_channel conf (pt (locals_' x' ! i)))"
      using y a3 ass01 unfolding Rely_def Rely_Send_Receive_def by auto  
   then obtain ch where assx:"chans (communication_' x') (port_channel conf (pt (locals_' x' ! i))) = Some ch \<and>
               ch_id_queuing conf (port_channel conf (pt (locals_' x' ! i)))"
     by auto  
   have p_q:"p_queuing conf (pt (locals_' x' ! i))"
     using assx  unfolding p_queuing_def by auto
       then have spec_x1:"channel_get_messages ch =
       B (port_channel conf (pt (locals_' x' ! i))) +
       channel_sent_messages (port_channel conf (pt (locals_' x' ! i))) adds (locals_' x') -
       channel_received_messages (port_channel conf (pt (locals_' x' ! i))) rems (locals_' x')" and
       spec_x2:"channel_received_messages (port_channel conf (pt (locals_' x' ! i))) rems (locals_' x') \<subseteq>#
       B (port_channel conf (pt (locals_' x' ! i))) +
       channel_sent_messages (port_channel conf (pt (locals_' x' ! i))) adds (locals_' x')"
       using assx a2 ass01  unfolding channel_spec_def ch_spec_def by auto
     then have "channel_get_messages (the (chans (communication_' y') (port_channel conf (pt (locals_' x' !i))))) = 
             (B (port_channel conf (pt (locals_' x' !i))) + 
            channel_sent_messages  (port_channel conf (pt (locals_' x' !i)))  adds (locals_' y') ) -
            channel_received_messages  (port_channel conf (pt (locals_' x' !i)))  rems (locals_' y') \<and>
             channel_received_messages (port_channel conf (pt (locals_' x' ! i))) rems (locals_' y') \<subseteq>#
              B (port_channel conf (pt (locals_' x' ! i))) + 
              channel_sent_messages (port_channel conf (pt (locals_' x' ! i))) adds (locals_' y')"
     using Rely_chan_spec[OF p_q, of rems B, OF spec_x2 a3[simplified y] _] assx a2' a2'' procs_len by auto
     then have ?thesis  unfolding channel_spec_def ch_spec_def using assx pt by auto       
   } thus ?thesis using channel_spec_intro by blast
 qed
 moreover have " y' \<in> \<lbrace>channel_messages (port_channel conf (pt (\<acute>locals ! i))) rems [0..<length \<acute>locals] \<subseteq>#
                  channel_messages (port_channel conf (pt (\<acute>locals ! i))) r_que_aux \<acute>locals \<and>
                  channel_messages (port_channel conf (pt (\<acute>locals ! i))) adds [0..<length \<acute>locals] \<subseteq>#
                  channel_messages (port_channel conf (pt (\<acute>locals ! i))) a_que_aux \<acute>locals\<rbrace>"
   using  Rely_chan_subset a2' a3 mem_Collect_eq pt y procs_len
   by (metis (no_types, lifting) Rely_chan_subset a2' a2'' a3 mem_Collect_eq pt y)  
  ultimately show "\<exists>y'. y = Normal y' \<and>
            y' \<in> Collect state_conf \<inter> {s. channel_spec B adds rems (port_channel conf (pt (locals_' s ! i))) s} \<inter>
                  \<lbrace>channel_messages (port_channel conf (pt (\<acute>locals ! i))) rems [0..<length \<acute>locals] \<subseteq>#
                   channel_messages (port_channel conf (pt (\<acute>locals ! i))) r_que_aux \<acute>locals \<and>
                   channel_messages (port_channel conf (pt (\<acute>locals ! i))) adds [0..<length \<acute>locals] \<subseteq>#
                   channel_messages (port_channel conf (pt (\<acute>locals ! i))) a_que_aux \<acute>locals\<rbrace>" 
    using a0 a3 y rely_state_conf 
    unfolding channel_spec_def state_conf_def by blast
qed

lemma set_assoc: "(A \<inter> (B \<inter> C)) = (A \<inter> (B \<inter> C)) \<Longrightarrow>
  (A \<inter> (B \<inter> C)) = ((A \<inter> B) \<inter> C)"
by auto

lemma set_splitA: "A \<inter> B = A \<inter> B \<Longrightarrow> A = A"
by auto

lemma set_splitB: "A \<inter> B = A \<inter> B \<Longrightarrow> B = B"
by auto

lemma merge_eq: "A = A \<Longrightarrow> B = B \<Longrightarrow> A \<inter> B= A \<inter> B"
by auto


lemma set_id1: "A=B \<Longrightarrow> B = B"
by auto

lemma Sta_tran1:"a = b \<Longrightarrow> Sta a R   \<Longrightarrow> Sta b R"
by fastforce

method merge  =
(
  match premises in P[thin]:"A = A" and P'[thin]:"?a \<inter> ?b = ?a \<inter> ?b" for A  \<Rightarrow>  
    \<open>match P in "(?c \<inter> ?d) = (?c \<inter> ?d)" \<Rightarrow> \<open>fail\<close> 
    \<bar>_ \<Rightarrow> \<open>insert merge_eq[OF P' P]\<close>\<close> 
 | match premises in P[thin]:"A = A" for A  \<Rightarrow>  
   \<open>match premises in P'[thin]:"B = B" for B \<Rightarrow> \<open>insert merge_eq[OF P' P]\<close>\<close>
)

method merge0 for a::"('a set)"  =
(
   match premises in P[thin]:"A = a" and P'[thin]:"?a \<inter> ?b = ?a \<inter> ?b" for A  \<Rightarrow>  
    \<open>insert merge_eq[OF P' P]\<close>
)

method merge1 for a::"('a set)" and b::"('a set)" and c::"('a set)" and 
                  d:: "('a set)" and e::"('a set)" and e1::"('a set)"=
(
  match premises in P[thin]:"A = b" and P'[thin]:"?a \<inter> ?b = ?a \<inter> ?b" for A  \<Rightarrow>  
    \<open>insert merge_eq[OF merge_eq[OF  BNF_Composition.DEADID.rel_refl[of a] BNF_Composition.DEADID.rel_refl[of b] ] P']\<close>
| match premises in P[thin]:"A = b" for A  \<Rightarrow>  
    \<open>insert merge_eq[OF BNF_Composition.DEADID.rel_refl[of a] P]\<close>
|
  match premises in P[thin]:"A = c" and P'[thin]:"?a \<inter> ?b = ?a \<inter> ?b" for A  \<Rightarrow>  
    \<open>insert merge_eq[OF merge_eq[OF  BNF_Composition.DEADID.rel_refl[of a] BNF_Composition.DEADID.rel_refl[of c] ] P']\<close>
| match premises in P[thin]:"A = c" for A  \<Rightarrow>  
    \<open>insert merge_eq[OF BNF_Composition.DEADID.rel_refl[of a] P]\<close>
|
  match premises in P[thin]:"A = d" and P'[thin]:"?a \<inter> ?b = ?a \<inter> ?b" for A  \<Rightarrow>  
    \<open>insert merge_eq[OF merge_eq[OF  BNF_Composition.DEADID.rel_refl[of a] BNF_Composition.DEADID.rel_refl[of d] ] P']\<close>
| match premises in P[thin]:"A = d" for A  \<Rightarrow>  
    \<open>insert merge_eq[OF BNF_Composition.DEADID.rel_refl[of a] P]\<close>
| match premises in P[thin]:"A = e" and P'[thin]:"?a \<inter> ?b = ?a \<inter> ?b" for A  \<Rightarrow>  

    \<open>insert merge_eq[OF merge_eq[OF BNF_Composition.DEADID.rel_refl[of a] BNF_Composition.DEADID.rel_refl[of e]] P']\<close>
|
  match premises in P[thin]:"A = e" for A  \<Rightarrow>  
    \<open>insert merge_eq[OF BNF_Composition.DEADID.rel_refl[of a] P]\<close>

| match premises in P[thin]:"A = e1" and P'[thin]:"?a \<inter> ?b = ?a \<inter> ?b" for A  \<Rightarrow>  

    \<open>insert merge_eq[OF merge_eq[OF BNF_Composition.DEADID.rel_refl[of a] BNF_Composition.DEADID.rel_refl[of e1]] P']\<close>
|
  match premises in P[thin]:"A = e1" for A  \<Rightarrow>  
    \<open>insert merge_eq[OF BNF_Composition.DEADID.rel_refl[of a] P]\<close>

)

method split =
(match premises in P[thin]:"(a \<inter> b) = (a \<inter> b)" for a b \<Rightarrow>
  \<open>match P in "(a \<inter> (?c \<inter> ?d)) = (a \<inter> (?c \<inter> ?d))" \<Rightarrow> \<open>fail\<close> 
    \<bar>_ \<Rightarrow> \<open>insert set_splitA[OF P], insert set_splitB[OF P]\<close>\<close>
)

method assoc =
(match premises in P[thin]:"(?a \<inter> ?b) = (?a \<inter> ?b)" \<Rightarrow>
  \<open>insert P,drule set_assoc, drule set_id1\<close>
)

 method rem_red  =
(match premises in P[thin]:"A = A" for A  \<Rightarrow>
  \<open>match premises in P':"A = A" \<Rightarrow> \<open>insert P\<close>\<close>
) 

method id = 
(match conclusion in "Sta A ?R" for A \<Rightarrow>
  \<open>insert BNF_Composition.DEADID.rel_refl[of A]\<close>
)

lemma eq_cut: "A = A \<Longrightarrow> B = B \<Longrightarrow> A = B \<or> A \<noteq> B"
by auto

method eq = 
(match premises in P[thin]:"a = a" for a \<Rightarrow>
  \<open>match premises in P'[thin]:"b = b" for b \<Rightarrow>
  \<open>insert eq_cut[OF P P'], erule disjE,auto\<close>\<close>
)


method solve_x for y::"'a set" uses thm1 =
(print_term y,
match premises in P:"?x = y"   \<Rightarrow>  
  \<open>insert thm1\<close>
)

method solve =
(
match premises in P[thin]:"?x = y" for y   \<Rightarrow>  
  \<open>insert P\<close>
)

(*method norm_sta_pred 
  for a::"('a set)" and b::"('a set)" and c::"('a set)" and d::"('a set)"
  uses thma thmb thmc
  = 
(id, ((assoc+,split+)+)?, ((rem_red a b c)+)?,
 ((merge)+)?,
 match premises in P[thin]:"?x = ?y" \<Rightarrow> \<open>id, insert P\<close> ) *)

method solve_unfolding = 
(auto simp add:  
    port_empty_def  port_full_def Let_def
      channel_empty_def channel_full_def channel_get_bufsize_def
      channel_get_messages_def Rely_def Rely_Send_Receive_def Sta_def  
       port_get_mutex_def channel_get_mutex_def comm_ex_port_id_def state_conf_def)[1]

named_theorems execs
  
declare sta_invariant_rely_send[execs] and sta_send_mod_que[execs] and  sta_ch_spec_mut[execs] 
   


method solve_sta 
  for a::"('a set)" and b::"('a set)" and c::"('a set)" and d::"('a set)" and 
      e::"('a set)" and e1::"('a set)" and f::"('a set)" 
  = 
match premises in Q[thin]:"?c < ?d" \<Rightarrow>
\<open>id, (((assoc+)?,split+)+)?, (rem_red+)?,       
      ((merge1 f b c d e e1)+)?,((merge0 a)+)?, 
      ((match premises in P[thin]:"?a \<inter> ?b = ?a \<inter> ?b"  \<Rightarrow> 
          \<open>((merge)+)?,
            (match premises in P'[thin]:"?a = ?a" \<Rightarrow> 
               \<open>insert Q,insert merge_eq[OF P' P],id,eq,rule Sta_tran1,assumption,
                rule Sta_intro, solve_unfolding,(auto simp only: execs|rule Sta_intro,auto simp only: execs)+\<close>
            ) |
            (insert Q,(auto simp only: execs|rule Sta_intro,auto simp only: execs)+)
          \<close>      
     \<bar>P[thin]:"?a=a"  \<Rightarrow> \<open>((merge)+)?, 
            (match premises in P'[thin]:"?a = ?b" \<Rightarrow> 
               \<open>insert Q,insert merge_eq[OF P' P],id,eq,rule Sta_tran1,assumption,
                rule Sta_intro, solve_unfolding,(auto simp only: execs|rule Sta_intro,auto simp only: execs)+\<close>
            ) |
               insert Q,(auto simp only: execs|rule Sta_intro,auto simp only: execs)+
          \<close>)|
      (((merge)+)?,id,eq, rule Sta_tran1,assumption, solve_unfolding)?)\<close>


  
  
abbreviation ab1
where "ab1 B adds rems i \<equiv> Invariant B adds rems i"

abbreviation ab2
  where "ab2 B adds rems \<equiv>\<lambda>i. 
    \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
     add_mset (msg (\<acute>locals ! i))
      (B (port_channel conf (pt (\<acute>locals ! i))) + 
         channel_sent_messages (port_channel conf (pt (\<acute>locals ! i))) adds \<acute>locals -
         channel_received_messages (port_channel conf (pt (\<acute>locals ! i))) rems \<acute>locals) \<and>
    channel_received_messages  (port_channel conf (pt (\<acute>locals ! i))) rems \<acute>locals  \<subseteq>#
    B (port_channel conf (pt (\<acute>locals ! i))) + 
      channel_sent_messages  (port_channel conf (pt (\<acute>locals ! i))) adds \<acute>locals \<and>
    size (channel_get_messages  (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
    \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"

abbreviation ab3
where "ab3 B adds rems \<equiv> \<lambda>i. {x. ch_spec B adds rems (port_channel conf (pt (locals_' x ! i))) x}"

abbreviation ab4
where "ab4 B adds rems \<equiv> \<lambda>i. \<lbrace>\<exists>mess. mess \<in># B (port_channel conf (pt (\<acute>locals ! i))) + 
                          (channel_messages (port_channel conf (pt (\<acute>locals ! i))) a_que_aux \<acute>locals -
                           (channel_messages  (port_channel conf (pt (\<acute>locals ! i))) adds [0..< (length \<acute>locals)]))-  
                          (channel_messages (port_channel conf (pt (\<acute>locals ! i))) r_que_aux \<acute>locals - 
                           (channel_messages  (port_channel conf (pt (\<acute>locals ! i))) rems [0..< (length \<acute>locals)])) \<and>
                            ret_msg (\<acute>locals ! i) = Some mess\<rbrace>"

abbreviation ab5
  where "ab5 B adds rems \<equiv> \<lambda>i. 
     \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
       B (port_channel conf (pt (\<acute>locals ! i))) + 
       channel_sent_messages (port_channel conf (pt (\<acute>locals ! i))) adds \<acute>locals -
       add_mset (the (ret_msg (\<acute>locals ! i))) 
         (channel_received_messages (port_channel conf (pt (\<acute>locals ! i))) rems \<acute>locals) \<and>
      channel_received_messages  (port_channel conf (pt (\<acute>locals ! i))) adds \<acute>locals \<subseteq>#
      B (port_channel conf (pt (\<acute>locals ! i))) + 
        channel_sent_messages  (port_channel conf (pt (\<acute>locals ! i))) rems \<acute>locals \<and>
      size (channel_get_messages  (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
      \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"

abbreviation ab6
where "ab6 B  \<equiv> \<lambda>i. \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace>"

abbreviation ab5a
  where "ab5a B adds rems \<equiv> 
     \<lambda>i.\<lbrace>B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages (port_channel conf (pt (\<acute>locals ! i))) adds \<acute>locals -
         channel_received_messages  (port_channel conf (pt (\<acute>locals ! i))) rems \<acute>locals = {#} \<and>
       channel_received_messages  (port_channel conf (pt (\<acute>locals ! i))) rems \<acute>locals \<subseteq>#
       B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages (port_channel conf (pt (\<acute>locals ! i))) adds  \<acute>locals
       \<rbrace>"
  

method solve_sta_rec_send for a::"('a vars_scheme set)" =
  (match conclusion in "Sta UNIV  (?b  (i::nat))" for  i \<Rightarrow>  
    solve_unfolding
    |match conclusion in "Sta ?r  (?b  (i::nat))" for  i  \<Rightarrow>  
     \<open>auto?,solve_sta a "ab2 B adds rems i" "ab3 B adds rems i" "ab4 B adds rems  i" "ab5 B adds rems i" "ab5a B adds rems i" "ab6 B  i"\<close>
  )
 
    

end