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
theory ArincMultiCoreServices_mutex_no_axiom_clear
imports "../EmbSimpl/HeapList" "../ConCSimpl/XVcgCon" "../EmbSimpl/VcgSeq"
        "~~/src/HOL/Library/Multiset" "~~/src/HOL/Eisbach/Eisbach"
begin 
section {* Definitions *}

subsection {* Data type, basic components *}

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
 

datatype Channel_data =
  Samp  "Message option"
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
  aux_msg:: "Message multiset"
  schedule :: scheduler

subsubsection {* state *}

record vars =               
  communication_' :: "communication"  
  locals_' ::"locals list"

locale RelyGuarantee =
fixes n::"nat"
assumes n_n:"n>0"
  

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
     (Queue q) \<Rightarrow> q
    |(Samp s) \<Rightarrow>(case s of Some m \<Rightarrow> {#m#}
                 |_ \<Rightarrow> {#})"

definition channel_set_messages :: "channel \<Rightarrow> Message multiset \<Rightarrow> channel"
where
"channel_set_messages ch msgs \<equiv>
  case (data ch) of 
   (Queue q) \<Rightarrow> ch\<lparr>data:= Queue msgs\<rparr>
   |_ \<Rightarrow> 
     (case size msgs of 
       0 \<Rightarrow> ch\<lparr>data:=Samp None\<rparr>
      |_ \<Rightarrow> ch\<lparr>data:=Samp (Some (SOME m. m\<in># msgs))\<rparr>)
"

definition channel_insert_message :: "channel \<Rightarrow> Message \<Rightarrow> channel"
where
"channel_insert_message ch m \<equiv>
  case (data ch) of 
    Queue _ \<Rightarrow> channel_set_messages ch ((channel_get_messages ch) +{#m#})
   |Samp _ \<Rightarrow> channel_set_messages ch {# m #}"

definition channel_remove_message :: "channel \<Rightarrow> Message \<Rightarrow> channel"
where
"channel_remove_message ch m \<equiv>
  case (data ch) of Queue q \<Rightarrow>
    channel_set_messages ch ((channel_get_messages ch) -{#m#})
  |(Samp s) \<Rightarrow>
    (case s of Some m' \<Rightarrow>
      if m'=m then ch\<lparr>data:= Samp None\<rparr>
      else ch
    | _ \<Rightarrow> ch \<lparr>data := Samp None \<rparr>)
"

definition channel_clear_messages :: "channel \<Rightarrow> channel"
where
"channel_clear_messages ch  \<equiv>
   case (data ch) of 
   (Queue q) \<Rightarrow> ch\<lparr>data:= Queue {#}\<rparr>
   |_ \<Rightarrow> ch\<lparr>data:= Samp None\<rparr>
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
        channel_size ch = channel_get_bufsize (the  (chans com ch_id))
"

definition channel_empty :: "communication \<Rightarrow> channel_id  \<Rightarrow> bool"
where
"channel_empty com ch_id \<equiv>   
   channel_get_bufsize (the (chans com ch_id)) = 0  
"

definition chan_sampling
where
"chan_sampling ch \<equiv>
  case (data ch) of Samp _ \<Rightarrow> True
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

subsection {* Scheduler abstraction *}

definition current ::"scheduler \<Rightarrow> partition_id"
where
"current sch \<equiv> sch"

                                                                                         
subsection {* Lemmas about removing messages *}

definition sys_config_witness :: Sys_Config
where 
"sys_config_witness \<equiv> \<lparr> partconf = {}, 
                        commconf = \<lparr> ports_conf = {}, channels_conf = {}\<rparr>
                       \<rparr>" 

consts conf :: "Sys_Config"

specification (conf)       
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
  apply (rule exI[of _ "\<lparr> partconf = {}, 
                        commconf = \<lparr> ports_conf = {}, channels_conf = {}\<rparr>
                       \<rparr>"]) 
  
  by simp

definition state_conf :: "Sys_Config \<Rightarrow> vars \<Rightarrow> bool"
where
"state_conf cnf s \<equiv>
   (\<forall>ch\<in>(channels_conf (commconf conf)). 
     \<exists>ch_s. (chans (communication_' s) (channel_id ch) = Some ch_s \<and> 
             channel_queuing ch = chan_queuing  ch_s)) \<and>
    (\<forall>p_id\<in>(ports (communication_' s)). 
      \<exists>p\<in>(ports_conf (commconf conf)). port_id p=p_id) (*\<and>
    (\<forall>i<length (locals_' s). \<exists>p\<in>(partconf conf).
                              part_id p = current ((locals_' s)!i) )*)
"
 
(* We establish these lemmas after we define the specification *)
            
lemma exist_only_one_channel: 
  "state_conf conf s \<Longrightarrow>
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
  "state_conf conf s \<Longrightarrow>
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
 "state_conf conf s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>      
   \<exists>!ch_id. port_in_channel conf p_id ch_id"
using exist_only_one_quechannel exist_port_in_channel
by auto

lemma port_channel_get_channel:
assumes a0:"state_conf conf s" and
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
"state_conf conf s \<Longrightarrow>
 p_id\<in> ports (communication_' s) \<Longrightarrow>             
 \<exists>!ch_id. port_in_channel conf p_id ch_id \<and> port_channel conf p_id = ch_id"
using port_exist_unique_channel port_channel 
by blast

lemma p_queuing_port_queuing:"state_conf conf s \<Longrightarrow>
      p_id\<in> ports (communication_' s) \<Longrightarrow>
      p_queuing conf p_id \<Longrightarrow> 
      \<exists>p. (p\<in> (ports_conf (commconf conf))) \<and> port_id p = p_id \<and> port_queuing p
"
proof -
  assume a0: "state_conf conf s" and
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
 assumes a0:"state_conf conf x" and
         a1: "p_queuing conf p_id" and
         a2: "port_in_channel conf p_id ch_id"          
 shows   "\<exists>chan. chans (communication_' x) ch_id = Some chan \<and> chan_queuing chan"
 using p_queuing_ch_id_queuing[OF a1 a2] a0 
 unfolding ch_id_queuing_def state_conf_def by auto
    
lemma p_sampling_chan_sampling:
 assumes a0:"state_conf conf x" and
         a1: "p_sampling conf p_id" and
         a2: "port_in_channel conf p_id ch_id"          
 shows   "\<exists>chan. chans (communication_' x) ch_id = Some chan \<and> chan_sampling chan"
 using p_sampling_ch_id_sampling[OF a1 a2] a0 
 unfolding ch_id_sampling_def state_conf_def
 using no_c_sampling_queuing queuing_or_sampling_chan by blast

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
 "state_conf conf s \<Longrightarrow>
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
  state_conf conf s \<Longrightarrow>
  size (channel_get_messages (channel_insert_message (the (chans (communication_' s) ch_id)) m)) \<le>
  channel_size ch                
 "
proof -
  assume a0:" channel_sampling ch" and
         a1:" (ch\<in> (channels_conf (commconf conf))) \<and> channel_id ch = ch_id" and
         a2:"state_conf conf s"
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
  "state_conf conf s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>
   p_queuing conf p_id \<Longrightarrow>      
   port_get_messages conf (port_insert_message conf (communication_' s) p_id  m) p_id =
   port_get_messages conf (communication_' s) p_id +{# m #}"
proof -
  assume a0: "state_conf conf s" and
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
  "state_conf conf s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>
   p_sampling conf p_id \<Longrightarrow> 
    port_get_messages conf (port_insert_message conf (communication_' s) p_id  m) p_id =
    {# m #}"
proof -
 assume a0: "state_conf conf s" and
         a1: "p_id \<in> ports (communication_' s)" and
         a2: "p_sampling conf p_id"     
 then have "\<exists>!ch_id. port_in_channel conf p_id ch_id \<and> port_channel conf p_id = ch_id"
   using port_unique_channel by auto 
 thus ?thesis using a2 sampling_insert_message
   unfolding p_sampling_def port_get_messages_def
           Let_def state_conf_def port_channel_def port_insert_message_def 
  apply auto
  using a0 ch_id_sampling_def no_c_sampling_queuing queuing_or_sampling_chan state_conf_def by fastforce  
qed

lemma port_insert:
 "state_conf conf s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>
  p_queuing conf p_id \<and> 
   (port_get_messages conf (port_insert_message conf  (communication_' s)  p_id m) p_id =
      port_get_messages conf  (communication_' s) p_id + {# m #}) \<or>
  p_sampling conf p_id \<and> (port_get_messages conf (port_insert_message conf  (communication_' s) p_id m) p_id =
      {# m #}) "
proof-
  assume a0: "state_conf conf s" and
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

lemma queuing_port_remove:
" state_conf conf s \<Longrightarrow>
   p_id\<in> ports (communication_' s) \<Longrightarrow>
   p_queuing conf p_id \<Longrightarrow>      
   port_get_messages conf 
         (port_clear_messages conf (communication_' s) p_id ) p_id = {#}
"
proof -
 assume a0: "state_conf conf s" and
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
                                             
section {* Event Specification *}

subsection {* send queuing message param *}


definition send_q_message_i::"nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults) com"
where
"send_q_message_i i \<equiv>
   (IF (\<not> (comm_ex_port_id \<acute>communication (pt (\<acute>locals !i)))) \<or>
       (\<not> (p_queuing conf (pt (\<acute>locals!i)))) \<or>  
       (\<not> (p_source conf (pt (\<acute>locals!i)))) \<or>
       (\<not> port_in_part conf (current (schedule (\<acute>locals!i))) (pt (\<acute>locals!i)))  
    THEN
        \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 0\<rparr>)]
   ELSE       
     (AWAIT (port_get_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) = 0)
       (\<acute>communication :==\<^sub>s (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) (i+1))));;
     IF port_full conf \<acute>communication (pt ((\<acute>locals)!i))  THEN          
       \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 1\<rparr>)];;
       \<acute>communication :== (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) 0)
     ELSE
       \<acute>communication :== 
          port_insert_message conf \<acute>communication
            (pt (\<acute>locals!i)) (msg (\<acute>locals!i))  ;;
       \<acute>locals :== 
          \<acute>locals[i:=((\<acute>locals!i)
                       \<lparr>aux_msg :=  {# (msg (\<acute>locals!i)) #}  \<rparr>)] ;;                  
       \<acute>communication :== (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) 0);;
       \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 1\<rparr>)]
        
     FI
   FI)                   
"


subsection {* receive queuing message param *}

definition receive_q_message_i::"nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults) com"
where
"receive_q_message_i i \<equiv>
    (IF (\<not> (comm_ex_port_id \<acute>communication ((pt ((\<acute>locals)!i))))) \<or>
       (\<not> (p_queuing conf (pt (\<acute>locals!i)))) \<or>  
       (\<not> (p_destination conf (pt (\<acute>locals!i)))) \<or>
       (\<not> port_in_part conf (current (schedule (\<acute>locals!i))) (pt (\<acute>locals!i)))
   THEN
        \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_msg := None\<rparr>)]
   ELSE       
     (AWAIT (port_get_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) = 0)
        (\<acute>communication :==\<^sub>s (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) (i+1))));;            
      IF port_empty conf \<acute>communication (pt ((\<acute>locals)!i))   THEN            
        \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_msg := None\<rparr>)];;
       \<acute>communication :== (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) 0)
      ELSE 
        \<acute>locals :== 
          \<acute>locals[i:=((\<acute>locals!i)
                       \<lparr>ret_msg := port_get_message conf \<acute>communication (pt (\<acute>locals!i))  \<rparr>)] ;;          
        \<acute>communication :== 
            port_remove_message conf \<acute>communication (pt (\<acute>locals!i))  (the (ret_msg (\<acute>locals!i))) ;;
         \<acute>locals :== 
            \<acute>locals[i:=((\<acute>locals!i)
                       \<lparr>aux_msg := {# the (ret_msg (\<acute>locals!i)) #}  \<rparr>)];;
         \<acute>communication :== port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) 0
      FI
   FI)                   
"

subsection {* receive queuing message param *}

definition clear_q_message_i::"nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults) com"
where
"clear_q_message_i i \<equiv> 
    (IF (\<not> (comm_ex_port_id \<acute>communication ((pt ((\<acute>locals)!i))))) \<or>
       (\<not> (p_queuing conf (pt (\<acute>locals!i)))) \<or>         
       (\<not> port_in_part conf (current (schedule (\<acute>locals!i))) (pt (\<acute>locals!i)))
   THEN
        \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 0\<rparr>)]
   ELSE       
     (AWAIT (port_get_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) = 0)
        (\<acute>communication :==\<^sub>s (port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) (i+1))));;               
    \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i) \<lparr>ret_n := 1  \<rparr>)] ;;         
    \<acute>locals :== 
        \<acute>locals[i:=((\<acute>locals!i)
                   \<lparr>aux_msg := port_get_messages conf \<acute>communication (pt (\<acute>locals!i)) \<rparr>)];; 
    \<acute>communication :== 
        port_clear_messages conf \<acute>communication (pt (\<acute>locals!i)) ;;     
     \<acute>communication :== port_set_mutex conf \<acute>communication (pt ((\<acute>locals)!i)) 0     
   FI)                   
"

primrec events::"Evnt \<Rightarrow> nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults) com"
where 
"events Send_Message_Q m = (send_q_message_i m)"
|"events Receive_Message_Q m =  (receive_q_message_i m)"
|"events Clear_Message_Q m = (clear_q_message_i m)"

subsection {* mapping from paraeterized event to list *}


context RelyGuarantee 
begin

definition \<Gamma> :: "(Evnt\<times>nat) \<Rightarrow> ((vars,(Evnt\<times>nat),Faults) com) option"
where
"
\<Gamma> \<equiv> (\<lambda> (s,m). if (m<n) then Some (events s m) else None)
"

lemma body_send:"i<n \<Longrightarrow>  \<Gamma> (Send_Message_Q,i) = Some (send_q_message_i i)"
unfolding \<Gamma>_def by auto

lemma body_receive: "i<n  \<Longrightarrow> \<Gamma> (Receive_Message_Q,i) = Some (receive_q_message_i i)"
unfolding \<Gamma>_def by auto

lemma body_clear: "i<n \<Longrightarrow> \<Gamma> (Clear_Message_Q,i) = Some (clear_q_message_i i)"
unfolding \<Gamma>_def by auto


definition execute_service :: "nat \<Rightarrow> (vars,(Evnt\<times>nat),Faults) com"
where
"execute_service i \<equiv> 
  IF evnt ((\<acute>locals)!i) = Send_Message_Q  THEN 
    Call (Send_Message_Q,i)
  ELSE IF evnt ((\<acute>locals)!i) = Receive_Message_Q THEN 
    Call (Receive_Message_Q,i)
  ELSE IF evnt ((\<acute>locals)!i) = Clear_Message_Q THEN
       SKIP
  FI FI FI
"
subsection {* Specification of the Rely Guarantee *}

definition pre_length_locals 
where
"pre_length_locals  \<equiv>
\<lbrace> (length \<acute>locals) = n  \<rbrace>
"

(* definition pre_ports_in_unique_valid_channel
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
" *)

(* lemma pid_channels_ports_def:
 " channels (communication_' x) ch_id = Some c \<Longrightarrow>
   pid
    \<in> channel_ports (the (channels (communication_' x) ch_id)) \<Longrightarrow>
  x \<in> pre_channel \<Longrightarrow>
  \<exists>p. ports (communication_' x) pid  = Some p"
unfolding pre_channel_def
by fastforce *)

definition pre_variable
where
"pre_variable i \<equiv> \<lbrace> aux_msg ((\<acute>locals)!i) ={#} \<rbrace>
"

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

definition pred_ind :: "Sys_Config \<Rightarrow> channel_id \<Rightarrow> locals list \<Rightarrow> 
                        Evnt \<Rightarrow> nat set \<Rightarrow> bool"
where
"pred_ind cfg ch ls ev s \<equiv>
  \<forall>i\<in>s. (i<length ls) \<and> evnt (ls!i) = ev \<and>           
         port_in_channel cfg (pt (ls!i)) ch \<and>
         (aux_msg (ls!i)) \<noteq> {#}
"

definition set_messages 
where
"set_messages cfg ch ls ev \<equiv> 
   {i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
        port_in_channel cfg (pt (ls!i)) ch \<and>
        aux_msg (ls!i) \<noteq> {#}}
"

lemma finite_set_msg: 
  "finite {i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
        port_in_quechannel (pt (ls!i)) ch \<and>
       aux_msg (ls!i)\<noteq>{#}}"  
  by auto

lemma set_messages_cond: 
  "pred_ind cfg ch_id ls ev (set_messages cfg ch_id ls ev)"
 unfolding set_messages_def pred_ind_def 
 by fastforce


definition channel_messages :: "Sys_Config \<Rightarrow> channel_id  \<Rightarrow> locals list \<Rightarrow> 
                                     Evnt \<Rightarrow> Message multiset"
where
"channel_messages cfg ch_id  ls ev \<equiv>     
  let set_m = set_messages cfg ch_id ls ev in
      Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls!i)) {#} set_m
"

interpretation com: 
  comp_fun_commute "(\<lambda>i ms. ms + aux_msg (ls!i))"
proof (unfold_locales)
  {fix x y
  
  have "(\<lambda>m. m + aux_msg (ls ! x) + aux_msg (ls ! y)) = 
             (\<lambda>m. m + aux_msg (ls ! y) + aux_msg (ls ! x))"
   using union_assoc union_commute by metis
  then show "(\<lambda>ms. ms + aux_msg (ls ! y)) \<circ> (\<lambda>ms. ms + aux_msg (ls ! x)) = 
             (\<lambda>ms. ms + aux_msg (ls ! x)) \<circ> (\<lambda>ms. ms + aux_msg (ls ! y))"
  unfolding comp_def 
    by auto        
  } 
qed
 

lemma eq_set_message:
     "(\<forall>i<length ls.  
            (port_in_channel cfg (pt (ls!i)) ch_id \<longrightarrow> 
                 (aux_msg (ls'!i))= (aux_msg (ls!i)) \<and> 
                 (evnt (ls'!i))= (evnt (ls!i))) \<and>
            ((pt (ls'!i))= (pt (ls!i)))) \<and>
            length ls = length ls' \<Longrightarrow>
       set_messages cfg ch_id  ls ev = set_messages cfg ch_id  ls' ev" 
unfolding set_messages_def port_in_channel_def
by auto

lemma set_messages_i:"i\<in>set_messages cfg ch_id  ls ev \<Longrightarrow> i<length ls"
unfolding set_messages_def
by auto

lemma same_channel_messages:
  "(\<forall>i<length ls.  
      (port_in_channel cfg (pt (ls!i)) ch_id \<longrightarrow> 
           (aux_msg (ls'!i))= (aux_msg (ls!i)) \<and> 
           (evnt (ls'!i))= (evnt (ls!i))) \<and>
      ((pt (ls'!i))= (pt (ls!i)))) \<and>
      length ls = length ls' \<Longrightarrow> 
 (channel_messages cfg ch_id  ls ev) = (channel_messages cfg ch_id  ls' ev)" 
proof -
 assume a0: "(\<forall>i<length ls.  
               (port_in_channel cfg (pt (ls!i)) ch_id \<longrightarrow> 
                 (aux_msg (ls'!i))= (aux_msg (ls!i)) \<and> 
                 (evnt (ls'!i))= (evnt (ls!i))) \<and>
               ((pt (ls'!i))= (pt (ls!i)))) \<and>
                length ls = length ls'"    
 have "Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls ! i)) {#} (set_messages cfg ch_id ls' ev) =
    Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls' ! i)) {#} (set_messages cfg ch_id ls' ev)" 
  using finite_set_msg set_messages_cond[of cfg ch_id ls' ev] unfolding channel_messages_def
  unfolding set_messages_def
 proof (induct rule: finite_induct)
   case empty thus ?case by auto
 next
   case (insert a as) 
   then have a1:"Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls ! i)) {#} (insert a as) = 
               (\<lambda>i ms. ms + aux_msg (ls ! i)) a  
               (Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls ! i)) {#} as)"
   using com.fold_insert by auto   
   from insert(4) have "pred_ind cfg ch_id ls' ev as" 
        unfolding pred_ind_def by fastforce
   then have a2: "Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls ! i)) {#} as =
              Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls' ! i)) {#} as"
     using insert by auto 
   thus ?case using  a0 a1 a2  com.fold_insert insert unfolding pred_ind_def by auto   
  qed
  also have "(set_messages cfg ch_id ls ev) = (set_messages cfg ch_id  ls' ev)"
    using a0 eq_set_message[of ls cfg ch_id ls' ev] by auto
  ultimately show ?thesis unfolding channel_messages_def by auto
qed

lemma card_set_less_ls:
   "card (set_messages cfg ch_id ls ev) \<le> length ls"
proof -  
  have "(set_messages cfg ch_id ls ev) \<subseteq> 
        {i. i<length ls}"
  unfolding set_messages_def
  by auto
  moreover have "finite {i. i< length ls}" by auto
  ultimately have "card (set_messages cfg ch_id ls ev) \<le> card {i. i<length ls}"  
  using card_mono unfolding set_messages_def by blast
  then show ?thesis unfolding set_messages_def by auto
qed 


lemma in_channel_local: 
  "pred_ind cfg ch_id ls ev (set_messages cfg ch_id ls ev ) \<Longrightarrow>
   x \<in># channel_messages cfg ch_id ls ev \<Longrightarrow>    
   \<exists>i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
        port_in_channel cfg (pt (ls!i)) ch_id \<and>
       x \<in># (aux_msg (ls!i))"
unfolding channel_messages_def set_messages_def
proof (simp)  
  assume a0:"x\<in>#Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls ! i)) {#}
             {i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
                  port_in_channel cfg (pt (ls!i)) ch_id \<and>
                  aux_msg (ls ! i) \<noteq>{#}}"
  assume a1: "pred_ind cfg ch_id ls ev {i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
                  port_in_channel cfg (pt (ls!i)) ch_id \<and>
                  aux_msg (ls ! i)\<noteq>{#}}"       
  {    
   have "\<exists>i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
              port_in_channel cfg (pt (ls!i)) ch_id \<and>
              x\<in># aux_msg (ls ! i)" 
  using finite_set_msg a1 a0
  proof (induct rule:finite_induct)
    case empty thus ?case by auto
  next
    case (insert a as) 
    then have "Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls ! i)) {#} (insert a as) = 
               (\<lambda>i ms. ms + aux_msg (ls ! i)) a  
               (Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls ! i)) {#} as)"
    using com.fold_insert by auto
    then have "x \<in># aux_msg (ls ! a) \<or> 
              x\<in># Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls ! i)) {#} as"
      using insert by auto
    thus ?thesis
    proof
       assume a0: "x \<in>#  aux_msg (ls ! a)" 
       then have cond:"(a<length ls) \<and> evnt (ls!a) = ev \<and> 
                             port_in_channel cfg (pt (ls!a)) ch_id \<and>               
                            x \<in>#  aux_msg (ls ! a)" 
      using insert(4)
      unfolding pred_ind_def by auto    
      thus ?thesis using a0 by fastforce
    next
      assume a0:"x \<in># Finite_Set.fold (\<lambda>i ms. ms + aux_msg (ls ! i)) {#} as"
      from insert(4) have "pred_ind cfg ch_id ls ev as" 
        unfolding pred_ind_def by fastforce  
      thus ?thesis using a0 insert(3) by fastforce
    qed     
  qed
  }
  then show ?thesis by auto
qed

lemma in_set_messages_in_channel: 
  "pred_ind cfg ch_id  ls ev (set_messages cfg ch_id ls ev ) \<Longrightarrow>
   i \<in> (set_messages cfg ch_id ls ev ) \<Longrightarrow>
   aux_msg (ls!i) \<subseteq># channel_messages cfg ch_id ls ev"
proof -
  assume a0:"pred_ind cfg ch_id ls ev (set_messages cfg ch_id ls ev )" and
          a1: "i \<in> (set_messages cfg ch_id  ls ev)"
  show ?thesis
  using finite_set_msg a1 a0 unfolding set_messages_def channel_messages_def
    proof (induct rule:finite_induct)
      case empty thus ?case by auto
    next
      case (insert a as)              
      have "\<And>m ma. (m::Message multiset) \<subseteq># ma + m"
        by (metis mset_subset_eq_exists_conv union_commute)
      then show ?case
        by (metis (no_types) com.fold_insert_remove finite_insert insert insert_absorb)       
   qed
qed

definition channel_sent_messages :: "Sys_Config \<Rightarrow> channel_id \<Rightarrow> locals list \<Rightarrow> Message multiset"
where                                      
"channel_sent_messages cfg ch_id ls \<equiv> channel_messages cfg ch_id  ls Send_Message_Q"
                                             
definition channel_received_messages :: "Sys_Config \<Rightarrow> channel_id \<Rightarrow> locals list \<Rightarrow> Message multiset"
where
"channel_received_messages cfg ch_id  ls \<equiv> channel_messages cfg ch_id  ls Receive_Message_Q"

definition channel_cleared_messages :: "Sys_Config \<Rightarrow> channel_id \<Rightarrow> locals list \<Rightarrow> Message multiset"
where
"channel_cleared_messages cfg ch_id  ls \<equiv> channel_messages cfg ch_id  ls Clear_Message_Q"


definition ch_spec
where
"ch_spec B ch_id x \<equiv>
 let ch = the (chans (communication_' x) ch_id) in
 channel_get_messages ch = 
  (B ch_id + channel_sent_messages conf ch_id  (locals_' x)) -
      (channel_received_messages conf ch_id  (locals_' x) +
       channel_cleared_messages conf ch_id  (locals_' x)) \<and>
(channel_received_messages conf ch_id  (locals_' x) +
 channel_cleared_messages conf ch_id  (locals_' x)) \<subseteq>#
   (B ch_id + channel_sent_messages conf ch_id  (locals_' x)) \<and>
(size (channel_get_messages ch) \<le> 
   channel_size (get_channel conf ch_id))"
                        
definition channel_spec
where
"channel_spec B \<equiv>
  \<lbrace> \<forall>ch_id ch. 
     (chans \<acute>communication ch_id) = Some ch \<and> 
     ch_id_queuing conf ch_id \<and> channel_get_mutex ch = 0 \<longrightarrow>  
       channel_get_messages ch = 
          (B ch_id + channel_sent_messages conf ch_id  \<acute>locals) -
              (channel_received_messages conf ch_id  \<acute>locals +
               channel_cleared_messages conf ch_id  \<acute>locals) \<and>
        (channel_received_messages conf ch_id  \<acute>locals +
         channel_cleared_messages conf ch_id  \<acute>locals) \<subseteq>#
           (B ch_id + channel_sent_messages conf ch_id \<acute>locals) \<and>
        (size (channel_get_messages ch) \<le> 
           channel_size (get_channel conf ch_id)) \<rbrace>
"

lemma channel_spec_intro:
 "\<forall>ch ch_id.  
     (chans (communication_' x) ch_id) = Some ch \<and> 
     ch_id_queuing conf ch_id \<and> channel_get_mutex ch = 0 \<longrightarrow> 
   ch_spec B ch_id x \<Longrightarrow>
  x\<in>channel_spec B"
unfolding channel_spec_def ch_spec_def by fastforce

lemma channel_spec_dest1:
  "x\<in>channel_spec B \<Longrightarrow>
    (chans (communication_' x) ch_id) = Some ch \<and> 
     ch_id_queuing conf ch_id \<and> channel_get_mutex ch = 0 \<longrightarrow>  
    ch_spec B ch_id x"
unfolding channel_spec_def ch_spec_def by fastforce

lemma channel_spec_dest2:
    "x\<in>channel_spec B \<Longrightarrow>
    (chans (communication_' x) ch_id) = Some ch \<and> 
     ch_id_queuing conf ch_id \<and> channel_get_mutex ch = 0 \<Longrightarrow> 
    ch_spec B ch_id x"
unfolding channel_spec_def ch_spec_def by fastforce

lemma channel_spec_ch_spec:
  "channel_spec B = 
       {x. \<forall>ch ch_id. 
           (chans (communication_' x) ch_id) = Some ch \<and> 
           ch_id_queuing conf ch_id \<and> channel_get_mutex ch = 0 \<longrightarrow>  
                ch_spec B ch_id x }"
  unfolding channel_spec_def ch_spec_def by auto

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
                                aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')) \<and>
                     (i=i' \<longrightarrow> evnt ((locals_' x)!i) = evnt ((locals_' x')!i) \<and>
                                pt ((locals_' x)!i) = pt ((locals_' x')!i) \<and>
                                schedule ((locals_' x)!i) = schedule ((locals_' x')!i)))
   }
"

definition preserves_locals_constr'
where
"preserves_locals_constr'  \<equiv> 
    {(x,x',i). length (locals_' x) =  length (locals_' x') \<and>
               (\<forall>i'. evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                      pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>
                     (port_in_channel conf (pt ((locals_' x)!i')) = 
                      port_in_channel conf (pt ((locals_' x)!i))  \<longrightarrow> 
                       aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')))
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
         (port_in_channel conf (pt ((locals_' x)!i')) = 
          port_in_channel conf (pt ((locals_' x)!i))  \<longrightarrow> 
           aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')))
  "
unfolding preserves_locals_constr'_def by auto

lemma preserves_locals'_D3:
  "(x,x',i)\<in> preserves_locals_constr' \<Longrightarrow> 
      (port_in_channel conf (pt ((locals_' x)!i')) = 
      port_in_channel conf (pt ((locals_' x)!i))  \<longrightarrow> 
        aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i'))
  "
unfolding preserves_locals_constr'_def by auto

lemma preserv_locals_sim'_a1: 
  "(x,x',i) \<in> preserves_locals_constr' \<Longrightarrow>
   (x',x,i) \<in> preserves_locals_constr'"
proof -
  assume a0:"(x,x',i) \<in> preserves_locals_constr'"  
     
  thus ?thesis unfolding preserves_locals_constr'_def by auto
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
                    aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i'))
  "
unfolding preserves_locals_constr_def by auto

lemma preserves_locals_D3:
  "(x,x',i)\<in> preserves_locals_constr \<Longrightarrow> 
     evnt ((locals_' x)!i) = evnt ((locals_' x')!i) \<and>
     pt ((locals_' x)!i) = pt ((locals_' x')!i) \<and> 
     schedule ((locals_' x)!i) = schedule ((locals_' x')!i)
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
                               aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')) \<and>
                   (i=i' \<longrightarrow> evnt ((locals_' x)!i) = evnt ((locals_' x')!i) \<and>
                                pt ((locals_' x)!i) = pt ((locals_' x')!i) \<and>
                                schedule ((locals_' x)!i) = schedule ((locals_' x')!i)))
                               "
  unfolding preserves_locals_constr_def by auto
  then have l:"length (locals_' x') =  length (locals_' x)" by auto
  have "(\<forall>i'. (i\<noteq>i' \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                         pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                         
                         aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')) \<and>
               (i=i' \<longrightarrow> evnt ((locals_' x')!i) = evnt ((locals_' x)!i) \<and>
                         pt ((locals_' x')!i) = pt ((locals_' x)!i) \<and>
                         schedule ((locals_' x)!i) = schedule ((locals_' x')!i)))"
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


lemma channel_messages_eq':
     "(x1,y1,i) \<in> preserves_locals_constr'  \<Longrightarrow>  
     port_in_channel conf (pt ((locals_' x1)!i)) ch \<Longrightarrow>  
       (channel_messages conf ch  (locals_' x1) ev) = 
       (channel_messages conf ch (locals_' y1) ev)"
proof-
  assume a1: "(x1,y1,i) \<in> preserves_locals_constr'" and
         a2: "port_in_channel conf  (pt ((locals_' x1)!i)) ch"  
  have "\<forall>i'. (pt ((locals_' x1)!i') = (pt ((locals_' y1)!i')))"
    using  preserves_locals'_D2[OF a1] by auto
  then have "(\<forall>i'. port_in_channel conf (pt ((locals_' x1)!i')) ch \<longrightarrow> 
           (aux_msg ((locals_' x1)!i'))= (aux_msg ((locals_' y1)!i')))"
     using preserves_locals'_D2[OF a1] a2 exist_only_one_quechannel' by auto 
  then have x:"(\<forall>i<length (locals_' x1).  
             (port_in_channel conf (pt ((locals_' x1)!i)) ch \<longrightarrow> 
               aux_msg (locals_' y1!i) = aux_msg (locals_' x1!i) \<and> 
               evnt (locals_' y1!i)= evnt (locals_' x1!i)) \<and>
             pt (locals_' y1!i)= pt (locals_' x1!i)) \<and> length (locals_' x1) = length (locals_' y1)"
  using preserves_locals'_D1[OF a1] a2 preserves_locals'_D2[OF a1] by auto
  show ?thesis using  x same_channel_messages[OF x]  by blast
qed

lemma preserves_locals_constr'_if_preserves_locals_contr:
  "(x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
   aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i) \<Longrightarrow>
      (x1,y1,i) \<in> preserves_locals_constr'"
unfolding preserves_locals_constr_def preserves_locals_constr'_def by auto

lemma channel_messages_eq:
     "
     (x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
     aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i) \<Longrightarrow>
     (channel_messages conf ch  (locals_' x1) ev) = 
       (channel_messages conf ch (locals_' y1) ev)"
proof-
  assume 
         a1: "(x1,y1,i) \<in> preserves_locals_constr" and
         a2: "aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i)"
  then have "\<forall>i'. i\<noteq>i' \<longrightarrow>  evnt ((locals_' x1)!i') = evnt ((locals_' y1)!i') \<and>
                             pt ((locals_' x1)!i') = pt ((locals_' y1)!i') \<and>                             
                             aux_msg ((locals_' x1)!i') = aux_msg ((locals_' y1)!i')"
    using preserves_locals_D2 by auto
  moreover have "pt ((locals_' x1)!i) = pt ((locals_' y1)!i)" 
    using a1 preserves_locals_D3 by auto  
  moreover have "evnt ((locals_' x1) ! i) = evnt ((locals_' y1)  ! i)"
    using preserves_locals_D3 a1 by auto
  ultimately have "(\<forall>i<length (locals_' x1).
        evnt ((locals_' y1) ! i) = evnt ((locals_' x1)  ! i) \<and>
        aux_msg ((locals_' y1) ! i) = aux_msg ((locals_' x1)  ! i) \<and> 
        pt ((locals_' y1) ! i) = pt ((locals_' x1)  ! i))"
  using a2 by metis
  also have "length (locals_' x1) = length (locals_' y1)" using preserves_locals_D1 a1 by auto 
  ultimately show ?thesis using  same_channel_messages preserves_locals_D1 by blast
qed

lemma eq_locals_eq_set:
  "\<forall>j. j\<noteq>i \<longrightarrow> aux_msg (locals_' x ! j) = aux_msg (locals_' x' ! j) \<Longrightarrow>
   i\<notin> xs \<Longrightarrow>
   finite xs \<Longrightarrow>
   (Finite_Set.fold (\<lambda>i ms. ms + aux_msg (locals_' x' ! i)) {#} xs) = 
   (Finite_Set.fold (\<lambda>i ms. ms + aux_msg (locals_' x ! i)) {#} xs)"
proof -
  assume a0:"\<forall>j. j\<noteq>i \<longrightarrow> aux_msg (locals_' x ! j) = aux_msg (locals_' x' ! j)" and
         a1: "i\<notin>xs" and
         a2: "finite xs" 
  show ?thesis
  using a2 a0 a1
  proof (induct rule:finite_induct)
    case empty thus ?case by auto
  next
    case (insert a as) thus ?case
    using com.fold_insert by fastforce
  qed
qed

lemma  add_channel_message_evnt:
  " i<length (locals_' x) \<Longrightarrow>
  evnt (locals_' x ! i) = op_type \<Longrightarrow>      
  p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>  
  port_in_channel conf (pt (locals_' x ! i)) ch \<Longrightarrow>
  aux_msg (locals_' x ! i) = {#} \<Longrightarrow>  
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) =  mess \<Longrightarrow>                                 
      channel_messages conf ch  (locals_' x) op_type + mess  =
              channel_messages conf ch (locals_' x') op_type
"
proof -
assume a0:"i<length (locals_' x)" and  
       a1:"evnt (locals_' x ! i) = op_type" and
       a2: "p_queuing conf (pt (locals_' x ! i))" and      
       a3: "port_in_channel conf (pt (locals_' x ! i)) ch" and
       a4: "aux_msg (locals_' x ! i) = {#}" and       
       a5:  "(x,x',i) \<in> preserves_locals_constr" and
       a6: "aux_msg ((locals_' x')!i) =  mess" 
 {assume ass:"mess = {#}"
  then have ?thesis using  a4 a5 a6
    by (simp add:  channel_messages_eq)
 }note l=this          
 {assume ass:"mess \<noteq>{#}" 
  have other_locals_eq:"\<forall>i'. i'\<noteq>i \<longrightarrow> evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                    pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                    
                    aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')"
  using preserves_locals_D2[OF a5]  by fastforce    
  then have other_aux_msg_eq:"\<forall>i'. i'\<noteq>i \<longrightarrow>
                    aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')"
    by auto
  have i_not_set:"i\<notin>(set_messages conf ch  (locals_' x) op_type)" 
    unfolding set_messages_def using a4 by auto  
  have "channel_messages conf ch  (locals_' x) op_type + mess =
         channel_messages conf ch  (locals_' x') op_type"    
  proof -
    have finite:"finite (set_messages conf ch  (locals_' x) op_type)"
      unfolding set_messages_def using finite_set_msg by fastforce
    have "(set_messages conf ch  (locals_' x') op_type) =
          (set_messages conf ch  (locals_' x) op_type) \<union> {i}"
    proof
      { fix i' 
        assume ass:"i' \<in> set_messages conf ch  (locals_' x') op_type"
        then have i_set: "(i'<length (locals_' x')) \<and> evnt ((locals_' x')!i') = op_type \<and> 
                    port_in_channel conf (pt (locals_' x' ! i')) ch \<and>                     
                    (\<exists>m. (aux_msg ((locals_' x')!i')) =  m)"
          unfolding set_messages_def by auto
        then have "i' \<in> set_messages conf ch  (locals_' x) op_type \<union> {i}"
        proof (cases "i'=i")
          case True thus ?thesis by auto            
        next
          case False 
            then have "i' < length (locals_' x)"
              using preserves_locals_D1[OF a5] i_set by auto             
            moreover have "evnt (locals_' x ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x ! i') =  m)"
              using preserves_locals_D2[OF a5] i_set False by auto                           
            moreover have "port_in_channel conf (pt ((locals_' x)!i')) ch"
              by (simp add: False i_set other_locals_eq)                        
            ultimately show ?thesis 
             unfolding set_messages_def
            using ass other_aux_msg_eq set_messages_def by fastforce              
        qed         
      }thus  " set_messages conf ch  (locals_' x') op_type
             \<subseteq> set_messages conf ch  (locals_' x) op_type \<union> {i}"
      by auto
    next
      { fix i'
        assume i_in_messages:"i' \<in> set_messages conf ch  (locals_' x) op_type \<union> {i}"         
        then have "i' \<in> set_messages conf ch  (locals_' x') op_type"
        proof (cases "i'=i")
           case True 
           have aux_msg_eq:"\<forall>i\<in>(set_messages conf ch  (locals_' x) op_type).
             aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)"
             using other_locals_eq i_not_set by fastforce           
           then have eq_port_id_ch:"port_in_channel conf (pt (locals_' x ! i')) ch"
             using True a3 
            by auto
           have "aux_msg ((locals_' x')!i') =  mess" using a6 True by fastforce   
           have "evnt (locals_' x ! i') = evnt (locals_' x' ! i')"
              using preserves_locals_D3 a5 True by fastforce           
           then show i_set_mess_x':"i'\<in>(set_messages conf ch  (locals_' x') op_type)"             
            proof -
              have "i < length (locals_' x')"
                using True a0 preserves_locals_D1[OF a5] by auto
              then show ?thesis unfolding set_messages_def
                using True preserves_locals_D3[OF a5] 
                       a1 a4 a6 eq_port_id_ch ass by force
            qed                      
        next
           case False 
            then have i_set: "(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = op_type \<and> 
                    port_in_channel conf (pt (locals_' x ! i')) ch \<and>                     
                    (\<exists>m. (aux_msg ((locals_' x)!i')) =  m)"
            using i_in_messages unfolding set_messages_def by auto
            then have "i' < length (locals_' x')"
              using preserves_locals_D1[OF a5] i_set by auto             
            moreover have "evnt (locals_' x' ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x' ! i') =  m)"
              using preserves_locals_D2[OF a5] i_set False by auto                           
            moreover have "port_in_channel conf (pt (locals_' x' ! i')) ch" 
              using False i_set other_locals_eq by auto  
            ultimately show ?thesis using i_set False i_in_messages 
              other_aux_msg_eq pred_ind_def set_messages_cond
             unfolding set_messages_def
            by fastforce  
             
        qed         
      }thus  "set_messages conf ch  (locals_' x) op_type \<union> {i}
             \<subseteq>  set_messages conf ch (locals_' x') op_type"
      by auto
    qed 
    then have "(set_messages conf ch  (locals_' x') op_type) =
               insert i  (set_messages conf ch  (locals_' x) op_type)"
     by fastforce
    then have 
       "(Finite_Set.fold (\<lambda>i ms. ms + aux_msg (locals_' x' ! i)) {#}) 
          (set_messages conf ch  (locals_' x') op_type)=         
        (Finite_Set.fold (\<lambda>i ms. ms + aux_msg (locals_' x' ! i)) {#}) 
          (insert i  (set_messages conf ch (locals_' x) op_type))"
       by auto
    also have "(Finite_Set.fold (\<lambda>i ms. ms + aux_msg (locals_' x' ! i)) {#}) 
          (insert i  (set_messages conf ch  (locals_' x) op_type)) = 
       (Finite_Set.fold (\<lambda>i ms. ms + aux_msg (locals_' x' ! i)) {#} 
             (set_messages conf ch (locals_' x) op_type))  
          + aux_msg ((locals_' x') ! i)" 
      using com.fold_insert finite i_not_set by auto
    also have "(Finite_Set.fold (\<lambda>i ms. ms + aux_msg (locals_' x' ! i)) {#} 
             (set_messages conf ch  (locals_' x) op_type))  
          + aux_msg ((locals_' x') ! i) = 
           (Finite_Set.fold (\<lambda>i ms. ms + aux_msg (locals_' x ! i)) {#} 
             (set_messages conf ch  (locals_' x) op_type))  
          + aux_msg ((locals_' x') ! i)"   
    using eq_locals_eq_set[OF other_aux_msg_eq i_not_set finite] by auto   
    finally show ?thesis  
      unfolding  channel_messages_def
      using  a6 by auto      
    qed
   then have ?thesis by auto
  } thus ?thesis using l by fastforce
qed

lemma  add_channel_message_not_evnt:
  "
  evnt (locals_' x ! i) = ev \<Longrightarrow>
  op_type \<noteq> ev \<Longrightarrow>    
  p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow> 
  port_in_channel conf (pt (locals_' x ! i)) ch \<Longrightarrow>    
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>                                     
      channel_messages conf ch  (locals_' x) op_type =
      channel_messages conf ch (locals_' x') op_type  
"
proof -
assume       
       a1:"evnt (locals_' x ! i) = ev" and       
       a2: "p_queuing conf (pt (locals_' x ! i))" and
       a3: "port_in_channel conf (pt (locals_' x ! i)) ch" and
       a5:  " (x,x',i) \<in> preserves_locals_constr" and      
       a7: "op_type \<noteq> ev"
  have other_locals_eq:"\<forall>i'. i'\<noteq>i \<longrightarrow> evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                    pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                    
                    aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')"
  using preserves_locals_D2[OF a5]  by fastforce 
  have i_not_set:"i\<notin>(set_messages conf ch  (locals_' x) op_type)" 
    unfolding set_messages_def using a7 a1 by auto
  have p_channel_i_ch:"port_in_channel conf  (pt (locals_' x ! i)) ch" 
    using a3  
    by auto    
  have "channel_messages conf ch (locals_' x) op_type =
        channel_messages conf ch  (locals_' x') op_type"    
  proof -
    have finite:"finite (set_messages conf ch  (locals_' x) op_type)"
      unfolding set_messages_def using finite_set_msg by fastforce
    have "(set_messages conf ch  (locals_' x') op_type) =
          (set_messages conf ch  (locals_' x) op_type)"
    proof
      { fix i'
        assume ass:"i' \<in> set_messages conf ch  (locals_' x') op_type"
        then have i_set: "i' < length (locals_' x') \<and>
                          evnt (locals_' x' ! i') = op_type \<and>
                          port_in_channel conf (pt (locals_' x' ! i')) ch \<and> 
                         (\<exists>m. aux_msg (locals_' x' ! i') = m)"
          unfolding set_messages_def by auto
        then have "i' \<in> set_messages conf ch  (locals_' x) op_type"
        proof (cases "i'=i")
          case True thus ?thesis using i_set
            using Evnt.distinct(1) preserves_locals_D3 
                  a1 a5 a7 by fastforce            
        next
          case False 
            then have "i' < length (locals_' x)"
              using preserves_locals_D1[OF a5] i_set by auto             
            moreover have "evnt (locals_' x ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x ! i') = m)"
              using preserves_locals_D2[OF a5] i_set False by auto                                      
            moreover have "port_in_channel conf (pt ((locals_' x)!i')) ch" 
              using i_set False other_locals_eq by fastforce
            ultimately show ?thesis using i_set a7
             unfolding set_messages_def
               using False ass other_locals_eq pred_ind_def set_messages_cond 
                by auto                
        qed         
      }thus  " set_messages conf ch (locals_' x') op_type
             \<subseteq> set_messages conf ch(locals_' x) op_type"
      by auto
    next
      { fix i'
        assume i_in_messages:"i' \<in> set_messages conf ch  (locals_' x) op_type"         
        then have "i' \<in> set_messages conf ch  (locals_' x') op_type"
        proof (cases "i'=i")
           case True thus ?thesis
             using Evnt.distinct(1) a1 a7 i_in_messages pred_ind_def set_messages_cond 
              by auto  
        next
           case False 
            then have i_set: "(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = op_type \<and> 
                    port_in_channel conf (pt ((locals_' x)!i')) ch \<and>                     
                    (\<exists>m. (aux_msg ((locals_' x)!i')) = m)"
            using i_in_messages unfolding set_messages_def by auto
            then have "i' < length (locals_' x')"
              using preserves_locals_D1[OF a5] i_set by auto             
            moreover have "evnt (locals_' x' ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x' ! i') =  m)"
              using preserves_locals_D2[OF a5] i_set False by auto                          
            moreover have "port_in_channel conf (pt ((locals_' x')!i')) ch" 
              using False other_locals_eq i_set by fastforce                        
            ultimately show ?thesis using i_set a7
              unfolding set_messages_def
              using False i_in_messages 
                   other_locals_eq pred_ind_def set_messages_cond
              by auto
        qed         
      }thus  "set_messages conf ch (locals_' x) op_type
             \<subseteq>  set_messages conf ch  (locals_' x') op_type"
      by auto
    qed 
    then have eq_set:"(set_messages conf ch  (locals_' x') op_type) =
               (set_messages conf ch (locals_' x) op_type)"
     by fastforce
    have not_i:"i\<notin> (set_messages conf ch  (locals_' x) op_type)" 
      unfolding set_messages_def 
      using  preserves_locals_D3 a1 a5 a7 by force  
    have aux_eq:"\<forall>i'. i'\<noteq>i \<longrightarrow> 
                    aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')"  using other_locals_eq
      by auto
    show ?thesis unfolding  channel_messages_def
      using  eq_set eq_locals_eq_set[OF aux_eq not_i finite]
      by fastforce
    qed thus ?thesis by auto
qed 

lemma not_ch_id_eq_channel:
  "ch \<noteq> ch' \<Longrightarrow>
  ch' = port_channel conf (pt (locals_' x ! i)) \<Longrightarrow> 
  (\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                  pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                  
                  aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i'))) \<Longrightarrow>
   length (locals_' x) =  length (locals_' x') \<Longrightarrow>
   pt ((locals_' x)!i) = pt ((locals_' x')!i)  \<Longrightarrow>
       channel_messages conf ch  (locals_' x') ev =
       channel_messages conf ch (locals_' x) ev
  "
proof -
  assume              
         a1:"ch \<noteq> ch'" and
         a2:"ch' = port_channel conf (pt (locals_' x ! i))" and        
         a3:"(\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                  pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                  
                  aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')))" and
         a4:" length (locals_' x) =  length (locals_' x')" and
         a5:"pt ((locals_' x)!i) = pt ((locals_' x')!i)"
 
 have not_i:"i\<notin>set_messages conf ch (locals_' x) ev"
 proof
   assume set:"i\<in>set_messages conf ch  (locals_' x) ev"     
   have i_set:"(i<length (locals_' x)) \<and> evnt ((locals_' x)!i) = ev \<and> 
        port_in_channel conf (pt (locals_' x ! i)) ch \<and>
       (\<exists>m. (aux_msg ((locals_' x)!i)) =  m)"
     using set unfolding set_messages_def by fastforce       
   then have "port_in_channel conf (pt (locals_' x ! i)) ch'"
      using  a2 a4 i_set port_channel by blast  
     then show "False" using i_set a1 exist_only_one_quechannel by blast
 qed
 have finite:"finite (set_messages conf ch (locals_' x) ev)"
      unfolding set_messages_def using finite_set_msg by fastforce
 have eq_set:"set_messages conf ch  (locals_' x') ev =
       set_messages conf ch (locals_' x) ev"
 proof
    {fix i'           
     assume set:"i'\<in>set_messages conf ch (locals_' x') ev"     
     have i_set:"(i'<length (locals_' x')) \<and> evnt ((locals_' x')!i') = ev \<and> 
        port_in_channel conf (pt ((locals_' x')!i')) ch \<and>         
       (\<exists>m. (aux_msg ((locals_' x')!i')) =  m)"
     using set unfolding set_messages_def by auto      
     have not_eq:"i\<noteq>i'" 
     proof
       assume eq:"i=i'"
       then have "port_in_channel conf (pt (locals_' x ! i')) ch'"
         using a2 a5 eq i_set port_channel  by auto
       then have "port_in_channel conf (pt (locals_' x' ! i')) ch'"
         using eq a5 by auto
       then show "False" using i_set eq a1 port_channel by auto
     qed     
     moreover have "i'<length (locals_' x)" 
       using i_set a4 by auto
     moreover have "(\<exists>m. (aux_msg ((locals_' x)!i')) =  m)"
       using not_eq  a3 i_set by fastforce
     moreover have "evnt ((locals_' x)!i') = ev"
       using not_eq  a3 i_set by fastforce
     moreover have "port_in_channel conf (pt ((locals_' x)!i'))  ch"
       using  i_set a3 not_eq by auto            
     ultimately have "i'\<in>set_messages conf ch  (locals_' x) ev"
      unfolding set_messages_def
      using a3 mem_Collect_eq set set_messages_def by fastforce
    } 
    thus "set_messages conf ch (locals_' x') ev
          \<subseteq> set_messages conf ch (locals_' x) ev" by auto
 next
    {fix i'
     assume set:"i'\<in>set_messages conf ch (locals_' x) ev"     
     have i_set:"(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = ev \<and> 
        port_in_channel conf (pt ((locals_' x)!i'))  ch \<and> 
               (\<exists>m. (aux_msg ((locals_' x)!i')) =  m)"
     using set unfolding set_messages_def by auto
     have not_eq:"i\<noteq>i'" using not_i set by auto     
     then have same_pt:"pt (locals_' x' ! i') =pt (locals_' x ! i')"
       using i_set a3 
      by metis          
     moreover have i':"i'<length (locals_' x')" 
       using i_set a4 by fastforce   
     moreover have "(\<exists>m. (aux_msg ((locals_' x')!i')) =  m)"
       using not_eq  a3 i_set by fastforce
     moreover have ev:"evnt ((locals_' x')!i') = ev"
       using not_eq  a3 i_set by fastforce
     moreover have p_in_channel:
       "port_in_channel conf (pt ((locals_' x')!i')) ch"       
       using not_eq  i_set  same_pt by auto        
     ultimately have "i'\<in>set_messages conf ch (locals_' x') ev"     
     proof -
       have "aux_msg (locals_' x ! i') \<noteq> {#}"
         using set set_messages_def by force
       then have "aux_msg (locals_' x' ! i') \<noteq> {#}"
         by (metis a3 not_eq)
       then show ?thesis 
        unfolding set_messages_def
        by (simp add: ev i' p_in_channel)          
      qed  
    } 
    thus "set_messages conf ch (locals_' x) ev
          \<subseteq> set_messages conf ch (locals_' x') ev" by auto
 qed
 have eq_aux:"\<forall>i'. i'\<noteq>i \<longrightarrow> 
                    aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')"
   using a3 by auto
 show ?thesis using eq_set unfolding channel_messages_def 
   using eq_locals_eq_set[OF eq_aux not_i finite]
 by fastforce
qed


text{* Lemmas on the preservation of ch_spec and channel_spec when modifying abstract states 
       it is assumed that locals constrains are not changed*}

text{*not modifying the queue communication nor the auxiliary variable preserves
     ch\_spec and channel\_spec this is the weakest precondition that satisfies
    the relation*}


definition Invariant 
where
"Invariant B \<equiv>                                         
  {s. state_conf conf s}  \<inter> pre_length_locals  \<inter> (channel_spec B)
"

lemma ch_spec_eq:  
    "chans (communication_' x1) =chans (communication_' y1) \<Longrightarrow>
     (x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
     aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i) \<Longrightarrow>
     ch_spec B ch x1 \<Longrightarrow> ch_spec B ch y1"
proof -
  assume a0:"chans (communication_' x1) =chans(communication_' y1)" and
         a1:"(x1,y1,i) \<in> preserves_locals_constr" and
         a2:"aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i)" and
         a3:"ch_spec B ch x1"
   have 
     eq_channel_message1:
       "(channel_messages conf ch  (locals_' x1) Send_Message_Q) = 
        (channel_messages conf ch (locals_' y1) Send_Message_Q)" and
     eq_channel_message2:
       "(channel_messages conf ch  (locals_' x1) Receive_Message_Q) = 
        (channel_messages conf ch  (locals_' y1) Receive_Message_Q)" and
     eq_channel_message3:
       "(channel_messages conf ch  (locals_' x1) Clear_Message_Q) = 
        (channel_messages conf ch  (locals_' y1) Clear_Message_Q)"
     using channel_messages_eq[OF a1 a2] by auto
    thus ?thesis using a3 a0 unfolding ch_spec_def 
          channel_received_messages_def channel_sent_messages_def channel_cleared_messages_def
       by auto
qed

lemma channel_spec_eq:  
    "chans (communication_' x1) =chans(communication_' y1) \<Longrightarrow>
     (x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
     aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i) \<Longrightarrow>
     x1\<in> channel_spec B \<Longrightarrow>
     y1\<in> channel_spec B"
using ch_spec_eq channel_spec_dest2 channel_spec_intro by fastforce


lemma Invariant_eq:  
    "chans (communication_' x1) =chans(communication_' y1) \<Longrightarrow>
     ports (communication_' x1) = ports(communication_' y1) \<Longrightarrow>
     (x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
     aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i) \<Longrightarrow>
     x1\<in> Invariant B \<Longrightarrow>
     y1\<in> Invariant B"
  using channel_spec_eq preserves_locals_D1           
  unfolding Invariant_def pre_length_locals_def state_conf_def
  by fastforce

lemma channel_not_queport_full_size:
" state_conf conf x \<Longrightarrow>  
  ch_spec B ch_id x \<Longrightarrow>    
  \<not> port_full conf (communication_' x) p_id \<Longrightarrow>
  p_queuing conf p_id \<Longrightarrow>  
  port_in_channel conf p_id  ch_id \<Longrightarrow>
  (chans (communication_' x) ch_id) = Some ch \<Longrightarrow>
  size (channel_get_messages (channel_insert_message  ch m) ) \<le>
   channel_size (get_channel conf ch_id) 
 "
proof -
assume
   a0: "ch_spec B ch_id x" and
   a1: "\<not> port_full conf (communication_' x) p_id " and   
   a2: "p_queuing conf p_id" and
   a3: "port_in_channel conf p_id ch_id" and
   a4: "state_conf conf x" and   
   a6: "(chans (communication_' x) ch_id) = Some ch"
   have not_channe_full:"\<not> channel_full conf (communication_' x) ch_id"
     using port_not_full_channel_not_full[OF a1 a3]  by auto   
   have "chan_queuing ch" 
     using a6 a2 a3 a4 port_channel ch_id_queuing_def option.sel p_queuing_def state_conf_def 
     by auto  
   then have " channel_get_bufsize (channel_insert_message ch m)
                = (channel_get_bufsize ch) + 1"
     using insert_message_inc_buf_size  
     by fastforce
   moreover have "\<not> (channel_size (get_channel conf ch_id)  = 
                      channel_get_bufsize ch)"
     using not_channe_full a6 port_in_channel_get_channel[OF a3]  port_channel
     unfolding channel_full_def by auto
   moreover have "size (channel_get_messages ch) \<le> 
                   channel_size (get_channel conf ch_id)"
     using Int_Collect a0 a6  unfolding ch_spec_def 
     by auto
   ultimately show ?thesis unfolding channel_get_bufsize_def
     by auto           
qed

lemma not_queport_full_size:
" x\<in> Invariant B \<Longrightarrow> 
   channel_get_mutex ch = 0 \<Longrightarrow>
  \<not> port_full conf (communication_' x) p_id  \<Longrightarrow>
  p_queuing conf p_id \<Longrightarrow>  
  port_in_channel conf p_id ch_id \<Longrightarrow> 
 (chans (communication_' x) ch_id) = Some ch \<Longrightarrow>
  size (channel_get_messages (channel_insert_message ch m) ) \<le>
   channel_size (get_channel conf ch_id) 
 "
proof -
assume
   a0: "x\<in>Invariant B" and
   a1: "\<not> port_full conf (communication_' x) p_id" and   
   a2: "p_queuing conf p_id" and
   a3: "port_in_channel conf p_id ch_id" and 
   a4: "channel_get_mutex ch = 0" and
   a6: "(chans (communication_' x) ch_id) = Some ch"
   thus ?thesis  
   by (metis (no_types, lifting) IntD2 Int_Collect 
       Invariant_def channel_spec_dest2 a0 channel_not_queport_full_size port_channel
       inf_sup_aci(1) p_queuing_def)
qed

text {*modification of non-relevant vars (communication and local\_constrains)
       preserves channel spec*}

lemma local_constr_channel_eq_comm_chan:
  "i< length (locals_' x) \<Longrightarrow> 
   x\<in> channel_spec B \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
   chans (communication_' x) =chans(communication_' x') \<Longrightarrow>           
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>
   x' \<in> channel_spec B"
using channel_spec_eq by auto

text {* modifying the mutex preserves ch_spec*}
lemma local_constr_eq_que_ch_spec:
  "ch_spec B ch_id x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
    channel_get_messages (the (chans (communication_' x) ch_id)) = 
    channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>              
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>
   ch_spec B ch_id x'"
proof - 
  assume a1: "ch_spec B ch_id x" and 
         a2: "(x,x',i) \<in> preserves_locals_constr" and
         a3: " channel_get_messages (the (chans (communication_' x) ch_id)) = 
               channel_get_messages (the (chans (communication_' x') ch_id))" and       
         a4: "aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)"
   have "\<forall>ev. channel_messages conf ch_id (locals_' x) ev = 
                  channel_messages conf ch_id (locals_' x') ev"        
    unfolding preserves_locals_constr_def
    using a2 channel_messages_eq a4 by blast
   then show ?thesis using a1 a3 
     unfolding ch_spec_def channel_received_messages_def channel_cleared_messages_def
         channel_sent_messages_def Let_def by auto     
qed

text {* modifying the mutex for qmut in queport (port locals_' x) 
       and not modifying aux_msg of those processes where 
       (port\_in\_channel (pt ((locals\_' x)!i')) = 
        port\_in\_channel (pt ((locals\_' x)!i)) 
        preserves ch_spec *}
lemma local_constr_eq_que_ch_spec':
  "
   ch_spec B ch_id x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr' \<Longrightarrow>
    channel_get_messages (the (chans (communication_' x) ch_id)) = 
    channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>   
   port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>           
   ch_spec B ch_id x'"
proof -  
  assume 
         a1: "ch_spec B ch_id x" and 
         a2: "(x,x',i) \<in> preserves_locals_constr'" and
         a3: "channel_get_messages (the (chans (communication_' x) ch_id)) = 
              channel_get_messages (the (chans (communication_' x') ch_id))" and       
         a4: "port_in_channel conf (pt ((locals_' x)!i)) ch_id"
   have "\<forall>ev. channel_messages conf ch_id (locals_' x) ev = 
              channel_messages conf ch_id (locals_' x') ev"        
    unfolding preserves_locals_constr_def
    using a2 channel_messages_eq' a4 unfolding port_queuing_def by blast
   then show ?thesis using a1 a3 unfolding ch_spec_def 
  by (metis  channel_received_messages_def channel_cleared_messages_def
         channel_sent_messages_def )
qed

text {* modifying comm of ch=port\_quechannel (pt ((locals\_' x)!i)) 
       preserving locals const and comm constrains               
        preserves channel_spec of any channel different from  ch
      this helps to preserve the invariant when adding an element to the queue
     in ch and modifying the aux_msg proving that the event does not
      modify any ch'~= ch*}
lemma preserve_locals_comm_ch_spec_not_ch:
  "x\<in> channel_spec B \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow> 
   (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>    
   port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>   
   (the (chans (communication_' x) ch_id)) = ch \<Longrightarrow>
   \<forall>ch_id' ch. ch_id'\<noteq>ch_id \<longrightarrow> 
      ((chans (communication_' x') ch_id') = Some ch \<and> 
        ch_id_queuing conf ch_id' \<and> channel_get_mutex ch = 0 \<longrightarrow>
         ch_spec B ch_id' x')"
proof-
  assume
  
  a1: "x\<in> channel_spec B" and 
  a2: "(x,x',i) \<in> preserves_locals_constr" and        
  a3: "(x,x',ch_id)\<in> preserves_comm_constr" and
  a4: " port_in_channel conf (pt ((locals_' x)!i)) ch_id" and 
  a5: "(the (chans (communication_' x) ch_id)) = ch"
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
   then have ch:"ch_spec B ch_id' x"  
     using a1 unfolding channel_spec_def ch_spec_def Let_def
     by fastforce
   then have "ch_spec B ch_id' x'" 
      using eq_chans a2
   proof (cases "\<exists>i'. port_in_channel conf (pt ((locals_' x)!i')) ch_id' \<and> i'<length (locals_' x)")
     case True
     then obtain i' where por_i:"port_in_channel conf (pt ((locals_' x)!i')) ch_id'" by auto
     then have "\<forall>i''. port_in_channel conf (pt ((locals_' x)!i'')) = 
                     port_in_channel conf (pt ((locals_' x)!i')) \<longrightarrow>
                 i''\<noteq>i" using ass0  a4 exist_only_one_quechannel by auto            
     then have i'_const:"(x,x',i') \<in> preserves_locals_constr'" using a2
        unfolding preserves_locals_constr'_def preserves_locals_constr_def by auto         
     then show ?thesis 
       using ass0 local_constr_eq_que_ch_spec'[OF  ch i'_const _ por_i] 
             preserves_comm_D2[OF a3] True by auto
   next 
       case False 
       then have ass:"\<forall>i'. i'<length (locals_' x) \<longrightarrow> \<not>port_in_channel conf (pt ((locals_' x)!i')) ch_id'"
         by auto         
       then have "set_messages conf ch_id' (locals_' x) Send_Message_Q ={}" 
         unfolding set_messages_def by blast
       moreover have "set_messages conf ch_id' (locals_' x) Receive_Message_Q ={}" using ass
         unfolding set_messages_def by blast
       moreover have "set_messages conf ch_id' (locals_' x) Clear_Message_Q ={}" using ass
         unfolding set_messages_def by blast
       ultimately have fin:"channel_sent_messages conf ch_id'  (locals_' x) = {#} \<and>
                          channel_received_messages conf ch_id'  (locals_' x) = {#} \<and> 
                         channel_cleared_messages conf ch_id'  (locals_' x) = {#}"              
         unfolding channel_sent_messages_def channel_received_messages_def 
                   channel_cleared_messages_def channel_messages_def 
         by auto
       have "length (locals_' x) = length (locals_' x')" 
         using a2 unfolding preserves_locals_constr_def by auto
       also have "\<forall>i. pt ((locals_' x)!i) = pt ((locals_' x')!i)"
         using a2 unfolding preserves_locals_constr_def by auto
       ultimately have 
          ass':"\<forall>i'. i'<length (locals_' x') \<longrightarrow> 
                 \<not>port_in_channel conf (pt ((locals_' x')!i')) ch_id'"
         using ass by fastforce 
       then have "set_messages conf ch_id' (locals_' x') Send_Message_Q ={}" 
         unfolding set_messages_def by blast
       moreover have "set_messages conf ch_id' (locals_' x') Receive_Message_Q ={}" using ass'
         unfolding set_messages_def by blast
       moreover have "set_messages conf ch_id' (locals_' x') Clear_Message_Q ={}" using ass'
         unfolding set_messages_def by blast
       ultimately have fin':"channel_sent_messages conf ch_id'  (locals_' x') = {#} \<and>
                        channel_received_messages conf ch_id'  (locals_' x') = {#} \<and>
                        channel_cleared_messages conf ch_id'  (locals_' x') = {#}"           
         unfolding channel_sent_messages_def channel_cleared_messages_def
                   channel_received_messages_def channel_messages_def
         by auto
       thus ?thesis using fin fin' ch 
        by (simp add: ch_spec_def eq_chans)            
   qed    
  } 
  thus ?thesis by auto
qed

text {*setting the mutex with a value different than zero 
       preserves channel_spec*}
lemma local_constr_mut_to_i_chan_spec:
  "
   x\<in> channel_spec B \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
    channel_get_messages (the (chans (communication_' x) ch_id)) = 
    channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow> 
    channel_get_mutex (the (chans (communication_' x') ch_id)) \<noteq> 0 \<Longrightarrow> 
   (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>
    x'\<in> channel_spec B"
proof -  
  assume
         a1: "x\<in> channel_spec B" and 
         a2: "(x,x',i) \<in> preserves_locals_constr" and
         a3: "channel_get_messages (the (chans (communication_' x) ch_id)) = 
              channel_get_messages (the (chans (communication_' x') ch_id))" and       
         a4: "(x,x',ch_id)\<in> preserves_comm_constr" and 
         a5: "channel_get_mutex (the (chans (communication_' x') ch_id)) \<noteq> 0" and
         a6: "aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)"   
  {fix ch_id' ch'
   assume ass:"channel_get_mutex (the (chans (communication_' x') ch_id')) = 0 \<and>  
               ch_id_queuing conf ch_id' \<and> (chans (communication_' x') ch_id') = Some ch'"  
   have "ch_spec B ch_id' x'"
   proof (cases "ch_id'=ch_id")
     case True thus ?thesis using a5 ass by auto
   next
     case False 
     then have eq_mut:"channel_get_mutex (the (chans (communication_' x) ch_id')) = 
                       channel_get_mutex (the (chans (communication_' x') ch_id'))"
       using preserves_comm_D2[OF a4] by auto
     show ?thesis proof (cases "channel_get_mutex (the (chans (communication_' x) ch_id')) = 0")
       case True 
         then have ch:"ch_spec B ch_id' x" 
           using a1 ass False preserves_comm_D2[OF a4]
           unfolding  channel_spec_def ch_spec_def by fastforce 
         show ?thesis 
           using False local_constr_eq_que_ch_spec[OF ch a2 _ a6] preserves_comm_D2[OF a4] 
           by auto
     next
       case False thus ?thesis using eq_mut ass by auto
     qed    
   qed
  } thus ?thesis unfolding channel_spec_def ch_spec_def by fastforce
qed


text {* modifying the mutex to any value and preserving comm_constr for the enviroment
        (channel different than ch is not modified) satisfies  channel\_spec if ch\_spec*}
lemma local_constr_ch_spec_channel_spec:
  "
   x\<in> channel_spec B \<Longrightarrow> 
   ch_spec B ch_id x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
    channel_get_messages (the (chans (communication_' x) ch_id)) = 
    channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>    
   (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>
    x'\<in> channel_spec B"
proof -  
  assume 
         a1: "x\<in> channel_spec B" and 
         a2: "(x,x',i) \<in> preserves_locals_constr" and
         a3: "channel_get_messages (the (chans (communication_' x) ch_id)) = 
              channel_get_messages (the (chans (communication_' x') ch_id))" and       
         a4: "(x,x',ch_id)\<in> preserves_comm_constr" and 
         a5: "ch_spec B ch_id x" and
         a6: "aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)"   
  {fix ch_id' ch'
   assume ass:"channel_get_mutex (the (chans (communication_' x') ch_id')) = 0 \<and>  
               ch_id_queuing conf ch_id' \<and> (chans (communication_' x') ch_id') = Some ch'"  
   have "ch_spec B ch_id' x'"
   proof (cases "ch_id'=ch_id")
     case True thus ?thesis 
      using local_constr_eq_que_ch_spec[OF  a5 a2 _ a6] a3 by auto
   next
     case False 
     then have eq_mut:
       "channel_get_mutex (the (chans (communication_' x) ch_id')) = 
        channel_get_mutex (the (chans (communication_' x') ch_id'))"
       using preserves_comm_D2[OF a4] by auto
     show ?thesis proof (cases "channel_get_mutex (the (chans (communication_' x) ch_id')) = 0")
       case True 
       then have ch:"ch_spec B ch_id' x" 
         using a1 ass False preserves_comm_D2[OF a4] 
         unfolding  channel_spec_def ch_spec_def by fastforce  
        show ?thesis 
           using False local_constr_eq_que_ch_spec[OF  ch a2 _ a6] preserves_comm_D2[OF a4] 
           by auto
     next
       case False thus ?thesis using eq_mut ass by auto
     qed    
   qed
  } thus ?thesis unfolding channel_spec_def ch_spec_def by fastforce
qed

text {* modifying the queue when the mutex is not zero preserves channel\_spec*}
lemma modify_que_channel_spec:
  " 
   x\<in> channel_spec B \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>   
   channel_get_mutex (the (chans (communication_' x) ch_id)) \<noteq> 0 \<Longrightarrow>
   channel_get_mutex (the (chans (communication_' x) ch_id)) =  
   channel_get_mutex (the (chans (communication_' x') ch_id)) \<Longrightarrow>   
   (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>   
    port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>
    x'\<in> channel_spec B"
proof-
 assume 
 
   a1:"x\<in> channel_spec B" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and
   a3:" channel_get_mutex (the (chans (communication_' x) ch_id)) \<noteq> 0" and
   a4:"channel_get_mutex (the (chans (communication_' x) ch_id)) =  
       channel_get_mutex (the (chans (communication_' x') ch_id))" and
   a5:"(x,x',ch_id)\<in> preserves_comm_constr" and
   a6:"port_in_channel conf (pt ((locals_' x)!i)) ch_id"
 {
  fix ch_id' ch'
   assume ass:"channel_get_mutex (the (chans (communication_' x') ch_id')) = 0 \<and>  
               ch_id_queuing conf ch_id' \<and> (chans (communication_' x') ch_id') = Some ch'" 
  have "ch_spec B ch_id' x'"
  proof (cases "ch_id'=ch_id")
    case True thus ?thesis using a3 a4 ass by auto
  next
    case False
    thus ?thesis 
      using preserve_locals_comm_ch_spec_not_ch[OF  a1 a2 a5 a6]
            preserves_comm_D2[OF a5] ass option.sel by auto 
  qed
 } thus ?thesis unfolding channel_spec_def ch_spec_def by fastforce
qed

lemma modify_que_channel_ch_spec1:
  " 
    state_conf conf x \<Longrightarrow>
   ch_spec B ch_id x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow> 
    chans (communication_' x) ch_id = Some ch \<Longrightarrow>    
    chans (communication_' x') ch_id = Some ch' \<Longrightarrow>
   channel_get_messages ch + {# msg ((locals_' x')!i) #} =  
   channel_get_messages ch' \<Longrightarrow>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>   
    port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>
    \<not> port_full conf (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow>
    p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
    channel_get_messages  ch' = 
      (B ch_id + channel_sent_messages conf ch_id  (locals_' x')) -
      (channel_received_messages conf ch_id (locals_' x') + 
       channel_cleared_messages conf ch_id (locals_' x')) + {# msg ((locals_' x')!i) #} \<and>
    (channel_received_messages conf ch_id (locals_' x') + 
       channel_cleared_messages conf ch_id (locals_' x')) \<subseteq>#
      (B ch_id + channel_sent_messages conf ch_id (locals_' x')) \<and>
    (size (channel_get_messages ch') \<le> 
         channel_size (get_channel conf ch_id))"
proof-        
 assume 
  
   a0':"state_conf conf x" and
   a1:"ch_spec B ch_id x" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and 
   a3:" chans (communication_' x) ch_id = Some ch" and
   a4:" chans (communication_' x') ch_id = Some ch'" and
   a5:"channel_get_messages ch + {# msg ((locals_' x')!i) #} =  
       channel_get_messages ch'" and
   a6: "aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)" and  
   a7:" port_in_channel conf (pt ((locals_' x)!i)) ch_id " and
   a8:"\<not> port_full conf (communication_' x) (pt (locals_' x ! i))" and
   a9:"p_queuing conf (pt (locals_' x ! i))"
 then have ev:"\<forall>ev. (channel_messages conf ch_id (locals_' x) ev) = 
                 (channel_messages conf ch_id (locals_' x') ev)"
   using channel_messages_eq by auto
 then have "channel_get_messages ch' = 
      (B ch_id + channel_sent_messages conf ch_id  (locals_' x')) -
      (channel_received_messages conf ch_id (locals_' x') + 
      channel_cleared_messages conf ch_id (locals_' x')) + {# msg ((locals_' x')!i) #}"
   using   a1 a3  a5  
   unfolding ch_spec_def channel_cleared_messages_def 
             channel_received_messages_def channel_sent_messages_def
   by simp
 moreover have "(channel_received_messages conf ch_id (locals_' x') + 
                 channel_cleared_messages conf ch_id (locals_' x')) \<subseteq>#
                (B ch_id + channel_sent_messages conf ch_id (locals_' x'))"
   using ev a1 a3
   unfolding channel_received_messages_def channel_cleared_messages_def 
              channel_sent_messages_def ch_spec_def
   by fastforce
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
   state_conf conf x \<Longrightarrow>
   msg ((locals_' x)!i) = msg ((locals_' x')!i) \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>   
   channel_get_messages (the (chans (communication_' x) ch_id)) = 
     channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>
   aux_msg ((locals_' x)!i) = {#} \<Longrightarrow>
   aux_msg ((locals_' x')!i) = {#(msg ((locals_' x')!i))#} \<Longrightarrow>
   evnt ((locals_' x)!i) = Send_Message_Q \<Longrightarrow>
   (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>   
    port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>    
    p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
     channel_get_messages (the (chans (communication_' x) ch_id)) = 
            (B ch_id + channel_sent_messages conf ch_id  (locals_' x)) -
                (channel_received_messages conf ch_id  (locals_' x)+
                 channel_cleared_messages conf ch_id  (locals_' x)) +  {#(msg ((locals_' x')!i))#} \<and>
              (channel_received_messages conf ch_id  (locals_' x)+
               channel_cleared_messages conf ch_id  (locals_' x)) \<subseteq>#
             (B ch_id + channel_sent_messages conf ch_id  (locals_' x)) \<and>
          (size (channel_get_messages (the (chans (communication_' x) ch_id))) \<le> 
             channel_size (get_channel conf ch_id)) \<Longrightarrow>
   ch_spec B ch_id x'"
proof-        
 assume 
   a0:"i< length (locals_' x)" and  
   a0':"state_conf conf x" and
   a1:"msg ((locals_' x)!i) = msg ((locals_' x')!i)" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and  
   a3:"channel_get_messages (the (chans (communication_' x) ch_id)) = 
         channel_get_messages (the (chans (communication_' x') ch_id))" and
   a4:"aux_msg ((locals_' x)!i) = {#}" and
   a5: "aux_msg ((locals_' x')!i) = {#(msg ((locals_' x')!i))#}" and
   a6: "evnt ((locals_' x)!i) = Send_Message_Q" and
   a7:"(x,x',ch_id)\<in> preserves_comm_constr" and
   a8:"port_in_channel conf (pt ((locals_' x)!i)) ch_id " and   
   a9:"p_queuing conf (pt (locals_' x ! i))" and
   a10: "channel_get_messages (the (chans (communication_' x) ch_id)) = 
            (B ch_id + channel_sent_messages conf ch_id  (locals_' x)) -
                (channel_received_messages conf ch_id  (locals_' x)+
                 channel_cleared_messages conf ch_id  (locals_' x)) +  {#(msg ((locals_' x')!i))#} \<and>
          (channel_received_messages conf ch_id  (locals_' x)+
                 channel_cleared_messages conf ch_id  (locals_' x)) \<subseteq>#
             (B ch_id + channel_sent_messages conf ch_id  (locals_' x)) \<and>
          (size (channel_get_messages (the (chans (communication_' x) ch_id))) \<le> 
             channel_size (get_channel conf ch_id))"
  then have send_aux:"(channel_messages conf ch_id  (locals_' x) Send_Message_Q + aux_msg ((locals_' x')!i)) = 
                 (channel_messages conf ch_id (locals_' x') Send_Message_Q)"   
    using add_channel_message_evnt[OF a0 a6 a9 a8 a4 a2 a5] by fastforce
  moreover have rec_aux:"channel_messages conf ch_id  (locals_' x) Receive_Message_Q = 
              channel_messages conf ch_id (locals_' x') Receive_Message_Q"
    using add_channel_message_not_evnt[OF a6 _ a9 a8 a2] by fastforce
 moreover have clear_aux:"channel_messages conf ch_id  (locals_' x) Clear_Message_Q = 
                         channel_messages conf ch_id (locals_' x') Clear_Message_Q" 
    using add_channel_message_not_evnt[OF a6 _ a9 a8 a2] by fastforce
  ultimately have "channel_get_messages (the (chans (communication_' x') ch_id)) = 
            (B ch_id + channel_sent_messages conf ch_id  (locals_' x')) -
                (channel_received_messages conf ch_id (locals_' x') +
                 channel_cleared_messages conf ch_id (locals_' x'))"
    using a10 a5 a1 a3 unfolding channel_received_messages_def channel_cleared_messages_def
                channel_sent_messages_def multi_self_add_other_not_self                 
    by (metis ab_semigroup_add_class.add_ac(1)  subset_mset.diff_add_assoc2)     
  then show ?thesis 
    using a10 a3 send_aux rec_aux clear_aux
    unfolding ch_spec_def channel_received_messages_def 
              channel_sent_messages_def channel_cleared_messages_def   
    by (metis   mset_subset_eq_add_left  subset_mset.order.trans union_assoc)     
qed

lemma read_que_channel_rec_ch_spec1:
  " 
   ch_spec B ch_id x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>    
   \<not> port_empty conf (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow>  
   ret_msg (locals_' x'!i) =  port_get_message conf (communication_' x) (pt (locals_' x!i)) \<Longrightarrow>
   channel_get_messages (the (chans (communication_' x) ch_id)) = 
     channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>   
    port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>    
    p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
     \<exists>mess. ret_msg (locals_' x'!i) = Some mess \<and>
            mess \<in># channel_get_messages  (the (chans (communication_' x') ch_id))"
 unfolding  port_get_message_def Let_def port_empty_def  channel_get_bufsize_def
          channel_empty_def p_queuing_def ch_id_queuing_def 
 apply auto
 using port_channel
 by (metis multiset_nonemptyE someI_ex)


lemma modify_que_channel_rec_ch_spec1:
  "
   ch_spec B ch_id x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>      
   mess \<in># channel_get_messages (the (chans (communication_' x) ch_id)) \<Longrightarrow>
   channel_get_messages (the (chans (communication_' x) ch_id)) - {# mess #} =  
   channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>   
    port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>    
    p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
   channel_get_messages  (the (chans (communication_' x') ch_id)) = 
             (B ch_id + channel_sent_messages conf ch_id  (locals_' x')) -
                (channel_received_messages conf ch_id (locals_' x') +
                 channel_cleared_messages conf ch_id (locals_' x')) - {# mess #} \<and>
          (channel_received_messages conf ch_id (locals_' x') +
           channel_cleared_messages conf ch_id (locals_' x')) \<subseteq>#
             (B ch_id + channel_sent_messages conf ch_id (locals_' x')) \<and>
          (size (channel_get_messages (the (chans (communication_' x') ch_id))) \<le> 
           channel_size (get_channel conf ch_id)) \<and> 
          mess \<in># (B ch_id + (channel_sent_messages conf ch_id  (locals_' x')) - 
                 (channel_received_messages conf ch_id (locals_' x') +
                  channel_cleared_messages conf ch_id (locals_' x')))"
proof-        
 assume 
   
   a1:"ch_spec B ch_id x" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and  
   a5:"channel_get_messages (the (chans (communication_' x) ch_id)) - {# mess #} =  
        channel_get_messages (the (chans (communication_' x') ch_id))" and
   a6: "aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)" and  
   a7:"port_in_channel conf (pt ((locals_' x)!i)) ch_id " and   
   a9:"p_queuing conf (pt (locals_' x ! i))" and
   a10:"mess \<in># channel_get_messages (the (chans (communication_' x) ch_id))"
 then have evs:"\<forall>ev. (channel_messages conf ch_id  (locals_' x) ev) = 
                 (channel_messages conf ch_id (locals_' x') ev)"
   using channel_messages_eq by auto
 thus ?thesis 
   unfolding  channel_sent_messages_def 
    channel_received_messages_def  channel_cleared_messages_def   
  proof -
    have f1: "B ch_id + channel_messages conf ch_id (locals_' x') Send_Message_Q = 
              B (port_channel conf (pt (locals_' x ! i))) + 
                channel_sent_messages conf (port_channel conf (pt (locals_' x ! i))) (locals_' x)"
      using evs a7 channel_sent_messages_def port_channel by force
    have f2: "channel_messages conf ch_id (locals_' x') Receive_Message_Q = 
              channel_received_messages conf (port_channel conf (pt (locals_' x ! i))) (locals_' x)"
      using evs a7 channel_received_messages_def port_channel by fastforce
    have f2': "channel_messages conf ch_id (locals_' x') Clear_Message_Q = 
              channel_cleared_messages conf (port_channel conf (pt (locals_' x ! i))) (locals_' x)"
      using evs a7 channel_cleared_messages_def port_channel by fastforce
    then have f3:"B ch_id + channel_messages conf ch_id (locals_' x') Send_Message_Q -  
                 (channel_messages conf ch_id (locals_' x') Receive_Message_Q + 
                  channel_messages conf ch_id (locals_' x') Clear_Message_Q) = 
                 channel_get_messages (the (chans (communication_' x) ch_id))"
      using f1 f2 a1 a7 port_channel unfolding ch_spec_def by metis    
    then show " channel_get_messages (the (chans (communication_' x') ch_id)) =
      B ch_id + channel_messages conf ch_id (locals_' x') Send_Message_Q - 
       (channel_messages conf ch_id (locals_' x') Receive_Message_Q + 
        channel_messages conf ch_id (locals_' x') Clear_Message_Q)-
      {#mess#} \<and>
      (channel_messages conf ch_id (locals_' x') Receive_Message_Q +
       channel_messages conf ch_id (locals_' x') Clear_Message_Q) \<subseteq>#
      B ch_id + channel_messages conf ch_id (locals_' x') Send_Message_Q \<and>
      size (channel_get_messages (the (chans (communication_' x') ch_id))) \<le> channel_size (get_channel conf ch_id) \<and>
      mess \<in>#
      B ch_id + channel_messages conf ch_id (locals_' x') Send_Message_Q - 
           (channel_messages conf ch_id (locals_' x') Receive_Message_Q +
            channel_messages conf ch_id (locals_' x') Clear_Message_Q)"
      using f1 f2 f2' f3 a10 a5 a7 a1 port_channel unfolding ch_spec_def
       by (metis (full_types) Multiset.diff_subset_eq_self le_trans size_mset_mono)      
  qed
qed

lemma modify_que_channel_rec_ch_spec:
  "i< length (locals_' x) \<Longrightarrow>    
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>   
   channel_get_messages (the (chans (communication_' x) ch_id)) = 
   channel_get_messages (the (chans (communication_' x') ch_id)) \<Longrightarrow>
   aux_msg ((locals_' x)!i) = {#} \<Longrightarrow>
   aux_msg ((locals_' x')!i) = {# mess #} \<Longrightarrow>
   evnt ((locals_' x)!i) = Receive_Message_Q \<Longrightarrow>
   (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>   
    port_in_channel conf (pt ((locals_' x)!i)) ch_id \<Longrightarrow>    
    p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
     channel_get_messages  (the (chans (communication_' x) ch_id)) = 
             (B ch_id + channel_sent_messages conf ch_id  (locals_' x)) -
                (channel_received_messages conf ch_id (locals_' x) +
                 channel_cleared_messages conf ch_id (locals_' x)) - {# mess #} \<and>
          (channel_received_messages conf ch_id (locals_' x) +
           channel_cleared_messages conf ch_id (locals_' x)) \<subseteq>#
             (B ch_id + channel_sent_messages conf ch_id (locals_' x)) \<and>
          (size (channel_get_messages (the (chans (communication_' x) ch_id))) \<le> 
           channel_size (get_channel conf ch_id)) \<and> 
          mess \<in># (B ch_id + (channel_sent_messages conf ch_id  (locals_' x)) - 
                 (channel_received_messages conf ch_id (locals_' x) +
                 channel_cleared_messages conf ch_id (locals_' x))) \<Longrightarrow>
   ch_spec B ch_id x'"
proof-        
 assume 
   a0:"i< length (locals_' x)" and      
   a2:"(x,x',i) \<in> preserves_locals_constr" and  
   a3:" channel_get_messages (the (chans (communication_' x) ch_id)) = 
       channel_get_messages (the (chans (communication_' x') ch_id))" and
   a4:"aux_msg ((locals_' x)!i) = {#}" and
   a5: "aux_msg ((locals_' x')!i) = {#mess#}" and
   a6: "evnt ((locals_' x)!i) = Receive_Message_Q" and
   a7:"(x,x',ch_id)\<in> preserves_comm_constr" and
   a8:"port_in_channel conf (pt ((locals_' x)!i)) ch_id " and   
   a9:"p_queuing conf (pt (locals_' x ! i))" and
   a10: "channel_get_messages  (the (chans (communication_' x) ch_id)) = 
             (B ch_id + channel_sent_messages conf ch_id  (locals_' x)) -
                 (channel_received_messages conf ch_id (locals_' x) +
                  channel_cleared_messages conf ch_id (locals_' x)) - {# mess #} \<and>
           (channel_received_messages conf ch_id (locals_' x) +
           channel_cleared_messages conf ch_id (locals_' x)) \<subseteq>#
             (B ch_id + channel_sent_messages conf ch_id (locals_' x)) \<and>
          (size (channel_get_messages (the (chans (communication_' x) ch_id))) \<le> 
           channel_size (get_channel conf ch_id)) \<and> 
          mess \<in># (B ch_id + (channel_sent_messages conf ch_id  (locals_' x)) - 
                  (channel_received_messages conf ch_id (locals_' x) +
                   channel_cleared_messages conf ch_id (locals_' x)))" 
  then have send_aux:"(channel_messages conf ch_id  (locals_' x) Receive_Message_Q + aux_msg ((locals_' x')!i)) = 
                 (channel_messages conf ch_id (locals_' x') Receive_Message_Q)"   
    using  a5  add_channel_message_evnt[OF a0 a6 a9 a8 a4 a2 a5] by fastforce
  moreover have rec_aux:"channel_messages conf ch_id  (locals_' x) Send_Message_Q = 
              channel_messages conf ch_id (locals_' x') Send_Message_Q"
    using add_channel_message_not_evnt[OF a6 _ a9 a8 a2] by fastforce
  moreover have clear_aux:"channel_messages conf ch_id  (locals_' x) Clear_Message_Q = 
              channel_messages conf ch_id (locals_' x') Clear_Message_Q"
    using add_channel_message_not_evnt[OF a6 _ a9 a8 a2] by fastforce
  ultimately have "channel_get_messages  (the (chans (communication_' x') ch_id)) = 
            (B ch_id + channel_sent_messages conf ch_id  (locals_' x')) -
                (channel_received_messages conf ch_id (locals_' x') +
                 channel_cleared_messages conf ch_id (locals_' x'))"
    using a10 a5 a3 unfolding channel_received_messages_def channel_cleared_messages_def
                channel_sent_messages_def multi_self_add_other_not_self
    by (metis add.commute diff_diff_add)        
  then show ?thesis 
    using a10 a3 a5 send_aux rec_aux clear_aux 
    unfolding ch_spec_def channel_received_messages_def 
              channel_sent_messages_def channel_cleared_messages_def Let_def
    by (smt add.assoc add.commute mset_subset_eq_single 
        subset_mset.add_diff_inverse subset_mset.add_le_cancel_left)     
qed

subsection {* instructions preserving locals  *}

lemma ret_chan_preserves_locals:
  "i< length (locals_' x) \<Longrightarrow>
   x' =  x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<Longrightarrow>
   (x,x',i) \<in> preserves_locals_constr \<and>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<and>
   chans (communication_' x) = chans(communication_' x') \<and>
   ports (communication_' x) = ports(communication_' x')"
 unfolding preserves_locals_constr_def by auto

lemma ret_msg_preserves_locals:
  "i< length (locals_' x) \<Longrightarrow>
   x' =  x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr> \<Longrightarrow>
   (x,x',i) \<in> preserves_locals_constr \<and>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<and>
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
     aux_msg ((locals_' s)!i) = aux_msg ((locals_' s')!i) "      
   using port_channel
  unfolding  Invariant_def pre_length_locals_def preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def  
              port_in_channel_def port_channel_def channel_set_mutex_def channel_get_messages_def
              channel_get_mutex_def
  by (cases "data (the (chans (communication_' s) ch_id))",auto)
 
  

lemma modify_aux_msg_preserve_locals:
  "i< length (locals_' s) \<Longrightarrow>
   port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
   s' = s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>aux_msg := m\<rparr>]\<rparr> \<Longrightarrow>
   (s,s',i) \<in> preserves_locals_constr \<and> 
   (s,s', ch_id) \<in> preserves_comm_constr \<and>
    channel_get_messages (the (chans (communication_' s) ch_id)) = 
     channel_get_messages (the (chans (communication_' s') ch_id)) \<and>
    msg ((locals_' s)!i) = msg ((locals_' s')!i) \<and> 
    aux_msg ((locals_' s')!i) = m \<and>
   channel_get_mutex (the (chans (communication_' s) ch_id))  \<noteq> 0 \<and>
    channel_get_mutex (the (chans (communication_' s) ch_id))  =
   channel_get_mutex (the (chans (communication_' s') ch_id)) "
 using port_channel
  unfolding  Invariant_def pre_length_locals_def preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def  port_get_mutex_def
              port_in_channel_def port_channel_def  
  by (cases "(the (chans (communication_' s) ch_id))",auto)

  
lemma modify_que_preserve_locals:
  "
  state_conf conf s \<Longrightarrow>
  port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>
  p_queuing conf  (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
   s' = s\<lparr>communication_' :=
                    port_insert_message conf (communication_' s) (pt (locals_' s ! i)) (msg (locals_' s ! i))\<rparr> \<Longrightarrow>
   (s,s',i) \<in> preserves_locals_constr \<and> 
   (s,s', ch_id) \<in> preserves_comm_constr \<and>    
    msg ((locals_' s)!i) = msg ((locals_' s')!i) \<and> 
    aux_msg ((locals_' s)!i) = aux_msg ((locals_' s')!i)  \<and>
    channel_get_mutex (the (chans (communication_' s) ch_id))  \<noteq> 0 \<and>
    channel_get_mutex (the (chans (communication_' s) ch_id))  =
    channel_get_mutex (the (chans (communication_' s') ch_id)) \<and>
     channel_get_messages (the (chans (communication_' s) ch_id)) + 
             {# msg ((locals_' s')!i) #} =  
          channel_get_messages (the (chans (communication_' s') ch_id))"
 using port_channel p_queuing_chan_queuing
  unfolding  Invariant_def pre_length_locals_def preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def  port_get_mutex_def
              port_in_channel_def port_channel_def  port_insert_message_def 
             channel_get_mutex_def chan_queuing_def chan_sampling_def channel_insert_message_def
             channel_set_messages_def channel_get_messages_def
  by (cases "data (the (chans (communication_' s) ch_id))",auto,fastforce)

lemma remove_que_preserve_locals:
  " port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>   
   s' =  s\<lparr>communication_' :=
                    port_remove_message conf (communication_' s) (pt (locals_' s ! i))  
                   (the (ret_msg (locals_' s ! i)))\<rparr> \<Longrightarrow>
   (s,s',i) \<in> preserves_locals_constr \<and> 
   (s,s', ch_id) \<in> preserves_comm_constr \<and>    
    ret_msg ((locals_' s)!i) = ret_msg ((locals_' s')!i) \<and> 
    aux_msg ((locals_' s)!i) = aux_msg ((locals_' s')!i)  \<and>
     channel_get_mutex (the (chans (communication_' s) ch_id)) \<noteq> 0 \<and>
     channel_get_mutex (the (chans (communication_' s) ch_id)) =
     channel_get_mutex (the (chans (communication_' s') ch_id))
    "
 using port_channel
  unfolding   pre_length_locals_def preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def  port_get_mutex_def
              port_in_channel_def port_channel_def  port_remove_message_def
              channel_get_mutex_def chan_queuing_def chan_sampling_def channel_insert_message_def
             channel_set_messages_def channel_get_messages_def channel_remove_message_def
 by (cases "data (the (chans (communication_' s) ch_id))",
     cases "\<exists>m. data (the (chans (communication_' s) ch_id)) = Samp m \<and> m = None",
     auto, fastforce)
  
lemma clear_que_preserve_locals:
  " port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>   
   s' =  s\<lparr>communication_' := port_clear_messages conf (communication_' s) (pt (locals_' s ! i))\<rparr> \<Longrightarrow>
   (s,s',i) \<in> preserves_locals_constr \<and> 
   (s,s', ch_id) \<in> preserves_comm_constr \<and>    
    ret_msg ((locals_' s)!i) = ret_msg ((locals_' s')!i) \<and> 
    aux_msg ((locals_' s)!i) = aux_msg ((locals_' s')!i)  \<and>
     channel_get_mutex (the (chans (communication_' s) ch_id)) \<noteq> 0 \<and>
     channel_get_mutex (the (chans (communication_' s) ch_id)) =
     channel_get_mutex (the (chans (communication_' s') ch_id))
    "
 using port_channel
  unfolding   pre_length_locals_def preserves_comm_constr_def  
              Let_def preserves_locals_constr_def  port_get_mutex_def
              port_clear_messages_def channel_get_mutex_def 
              channel_clear_messages_def
by (cases "data (the (chans (communication_' s) ch_id))") auto 
 

subsection {* instructions preserving Invariant  *}

lemma modify_mut_ch:
  "port_in_channel conf (pt (locals_' s ! i)) ch_id \<Longrightarrow>
   ch_spec B ch_id s\<Longrightarrow> 
   ch_spec B ch_id (s\<lparr>communication_' := 
         port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>) "
proof -
assume
       a0:"port_in_channel conf (pt (locals_' s ! i)) ch_id" and
       a1:"ch_spec B ch_id s"
  let ?s' = "s\<lparr>communication_' := 
         port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>"

  have a3:"(s,?s', i) \<in> preserves_locals_constr" and     
       a4:" channel_get_messages (the (chans (communication_' s) ch_id)) = 
            channel_get_messages (the (chans (communication_' ?s') ch_id))"
  using modify_mutex_preserves_locals [OF a0 ] by (auto simp add: a1)
  show ?thesis using local_constr_eq_que_ch_spec[OF a1 a3 a4] 
by auto
qed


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

lemma modify_ret_inv:"i< n \<Longrightarrow> 
      x\<in> Invariant B \<Longrightarrow> 
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> Invariant B"
using Invariant_eq ret_chan_preserves_locals
unfolding Invariant_def 
          pre_length_locals_def   state_conf_def
by blast


lemma modify_ret_inv':"i< n \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>     
      ch_spec B ch_id x \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> 
        {x. ch_spec B ch_id x}"
using ch_spec_eq ret_chan_preserves_locals
unfolding Invariant_def 
          pre_length_locals_def   
by (auto, blast)

lemma modify_ret_inva':"i< n \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>     
      ch_spec B (port_channel conf (pt (locals_' x ! i))) x \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> 
        {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x}"
using ch_spec_eq ret_chan_preserves_locals
unfolding Invariant_def 
          pre_length_locals_def   
by (auto, blast)


lemma modify_ret_inv'':"i< n \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>
      port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
      p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> 
        \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
        \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace>"
using ret_chan_preserves_locals
unfolding preserves_locals_constr_def Invariant_def 
          pre_length_locals_def  
by auto


(*lemma modify_ret_inv_ch_spec:"i< n \<Longrightarrow> 
      x\<in> Invariant B \<Longrightarrow> 
      ch_spec B ch_id x \<Longrightarrow>
      port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
      p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> 
       (Invariant B \<inter> {x. ch_spec B ch_id x}) \<inter>
       \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
       \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace>"
using modify_ret_inv modify_ret_inv' modify_ret_inv''
by blast*)

lemma modify_ret_inv_ch_spec:"i< n \<Longrightarrow> 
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
using modify_ret_inv modify_ret_inva' modify_ret_inv'' comm_ex_port_id_def 
by (auto simp add: RelyGuarantee.Invariant_def RelyGuarantee_axioms pre_length_locals_def)



lemma modify_ret_msg_inv:"
  i < n \<Longrightarrow>
  x \<in> Invariant B \<Longrightarrow>
   x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr>
   \<in> Invariant B"
using Invariant_eq ret_msg_preserves_locals
unfolding Invariant_def 
          pre_length_locals_def  state_conf_def
by blast

lemma modify_ret_msg_inv':"i< n \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>     
      ch_spec B ch_id x \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr> \<in> 
        {x. ch_spec B ch_id x}"
using ch_spec_eq ret_msg_preserves_locals
unfolding Invariant_def 
          pre_length_locals_def   
by (auto, blast)

lemma modify_ret_msg_inv'a:"i< n \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>     
      ch_spec B (port_channel conf (pt (locals_' x ! i))) x \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr> \<in> 
        {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x}"
using ch_spec_eq ret_msg_preserves_locals
unfolding Invariant_def 
          pre_length_locals_def   
by (auto, blast)
 


lemma modify_ret_msg_inv'':"i< n \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>
      port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
      p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr> \<in> 
        \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
        \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace>"
using ret_msg_preserves_locals
unfolding preserves_locals_constr_def Invariant_def 
          pre_length_locals_def  
by auto


lemma modify_ret_msg_inv_ch_spec:"i< n \<Longrightarrow> 
      x\<in> Invariant B \<Longrightarrow>
      comm_ex_port_id (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow> 
      ch_spec B (port_channel conf (pt (locals_' x ! i))) x \<Longrightarrow>
      port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
      p_queuing conf (pt (locals_' x ! i)) \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr> \<in> 
       (Invariant B \<inter> {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x}) \<inter>
       \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
       \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
       \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace>"
using modify_ret_msg_inv modify_ret_msg_inv'a modify_ret_msg_inv'' 
unfolding comm_ex_port_id_def
by (auto simp add: RelyGuarantee.Invariant_def RelyGuarantee_axioms pre_length_locals_def)
                                 

lemma modify_mut_inv':
   "i< n \<Longrightarrow> 
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<in> Invariant B \<Longrightarrow> 
   x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) (Suc i)\<rparr> \<in> pre_length_locals  \<inter> (channel_spec B)"
unfolding Invariant_def 
          pre_length_locals_def  
by (auto,metis modify_mut_chan port_exist_unique_channel)

lemma modify_mut_inv'':
   " 
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<in>  Invariant B \<Longrightarrow> 
   x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) m\<rparr> \<in>
      {s. state_conf conf s}
   "
  using port_exist_unique_channel port_channel
  unfolding Invariant_def state_conf_def
          pre_length_locals_def  Let_def  port_set_mutex_def 
         chan_queuing_def chan_sampling_def channel_set_mutex_def
 by(cases "data (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! i)))))",auto)
 

lemma modify_mut_inv:
   "i< n \<Longrightarrow> 
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<in> Invariant B \<Longrightarrow> 
   x\<lparr>communication_' := 
         port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) (Suc i)\<rparr> \<in> Invariant B"
using  modify_mut_inv'  modify_mut_inv''
unfolding Invariant_def
by auto
  

lemma modify_mut_zero_inv':
   "i < n \<Longrightarrow>
   x \<in> Invariant B \<Longrightarrow>
   ch_spec B (port_channel conf (pt (locals_' x ! i))) x \<Longrightarrow>
   port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
   (pt (locals_' x ! i)) \<in>  ports (communication_' x) \<Longrightarrow>
   x\<lparr>communication_' :=
       port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) 0\<rparr>
       \<in> pre_length_locals  \<inter> (channel_spec B)"
unfolding Invariant_def 
          pre_length_locals_def
by (auto, metis port_exist_unique_channel modify_mut_zero_chan port_channel)

lemma modify_mut_zero_inv:
   "i < n \<Longrightarrow>
   x \<in> Invariant B \<Longrightarrow>
   ch_spec B (port_channel conf (pt (locals_' x ! i))) x \<Longrightarrow>
   port_get_mutex conf (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
   comm_ex_port_id (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow>
   x\<lparr>communication_' :=
       port_set_mutex conf (communication_' x) (pt (locals_' x ! i)) 0\<rparr>
       \<in> Invariant B"
using modify_mut_zero_inv' modify_mut_inv''
unfolding Invariant_def comm_ex_port_id_def by auto

lemma modify_aux_msg_send_post:
assumes as0:"i < n" and
        as1:"s \<in>( Invariant B \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                 \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace> \<inter>
         \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         \<lbrace>channel_get_messages (the (chans \<acute>communication  (port_channel conf (pt (\<acute>locals ! i))))) =
          B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
          (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
           channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals )+
            {#msg (\<acute>locals ! i)#} \<and>
          channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
           channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals  \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (channel_get_messages ((the (chans \<acute>communication  (port_channel conf (pt (\<acute>locals ! i)))))))
          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>)"
shows "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>aux_msg := {# msg (locals_' s ! i) #}\<rparr>]\<rparr>\<in>
           (Invariant B \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<rbrace> \<inter> 
                   \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>
                   \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x})"
proof-
let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>aux_msg := {# msg (locals_' s ! i) #}\<rparr>]\<rparr>"
let ?ch = "port_channel conf (pt (locals_' s ! i))"
 have d:"?s' = ?s'" by auto 
 have a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" 
     using as0 as1 unfolding Invariant_def 
     pre_length_locals_def by auto  
 have port_in_channel:
   "port_in_channel conf (pt (locals_' s ! i)) (port_channel conf (pt (locals_' s ! i))) "
   using as0 as1 port_exist_unique_channel port_channel unfolding comm_ex_port_id_def Invariant_def by fast
 have a5:"i< length (locals_' s)" using as0 as1  
     unfolding Invariant_def 
     pre_length_locals_def by auto
 moreover have a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', port_channel conf (pt (locals_' s ! i))) \<in> preserves_comm_constr" and
      a2:"channel_get_messages (the (chans (communication_' s)  ?ch)) = 
          channel_get_messages (the (chans (communication_' ?s')  ?ch))" and
     a3:"msg ((locals_' s)!i) = msg ((locals_' ?s')!i)" and
     a4:"aux_msg ((locals_' ?s')!i) =  {#msg ((locals_' ?s')!i)#}" and
     qmut_not_zero: "channel_get_mutex (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i))))) \<noteq> 0" and
     eq_qmut : "channel_get_mutex (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i))))) = 
                channel_get_mutex (the (chans (communication_' ?s') (port_channel conf (pt (locals_' s ! i)))))" and
     state:  "state_conf conf s"   
     using as1 as0 modify_aux_msg_preserve_locals[OF a5  port_in_channel _ d] 
     unfolding  port_get_mutex_def Let_def Invariant_def
     by auto   
  moreover have a6:"aux_msg ((locals_' s)!i) = {#}" and 
                a7:"evnt ((locals_' s)!i) = Send_Message_Q" and
                a8:"p_queuing conf (pt (locals_' s ! i))" and 
               a9:" channel_get_messages (the (chans (communication_' s)  ?ch)) = 
            (B ?ch + channel_sent_messages conf ?ch  (locals_' s)) -
                (channel_received_messages conf ?ch (locals_' s) + 
                 channel_cleared_messages conf ?ch (locals_' s)) + {# msg ((locals_' s)!i) #} \<and>
          (channel_received_messages conf ?ch (locals_' s) + 
                 channel_cleared_messages conf ?ch (locals_' s)) \<subseteq>#
             (B ?ch + channel_sent_messages conf ?ch (locals_' s)) \<and>
          size (channel_get_messages ((the (chans (communication_' s)  ?ch)))) \<le> 
            channel_size (get_channel conf ?ch)" and 
       a10:"?ch = ?ch"
      using as1 by auto      
  have "ch_spec B ?ch ?s'"  
    using a0' a3 a9 modify_que_channel_ch_spec[OF a5 state a3 a0 a2 a6 a4 a7 a1 port_in_channel a8, of B]    
    by metis
  moreover have "?s' \<in> Invariant B"
    using as1 modify_que_channel_spec[OF _ a0 qmut_not_zero eq_qmut a1 port_in_channel]  
    unfolding Invariant_def pre_length_locals_def state_conf_def
    by auto
  ultimately show ?thesis using as1 by force
qed  

lemma modify_que_post: 
assumes as0:"i < n" and
        as1:"s\<in>(Invariant B \<inter> (\<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<rbrace> \<inter>
            \<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> 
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
                   \<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter>
                   \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace> \<inter>
                   \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   \<lbrace>channel_get_messages (the (chans \<acute>communication  (port_channel conf (pt (locals_' s ! i))))) =
          B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
          (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
           channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) +
            {#msg (\<acute>locals ! i)#} \<and>
          channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
           channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (channel_get_messages ((the (chans \<acute>communication  (port_channel conf (pt (locals_' s ! i)))))))
          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"
proof -
  let ?s' = " s\<lparr>communication_' :=
                    port_insert_message conf (communication_' s) 
                      (pt (locals_' s ! i)) (msg (locals_' s ! i))\<rparr>"
  let ?ch = "port_channel conf (pt (locals_' s ! i))"
  have s:"?s' = ?s'" by auto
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
   "state_conf conf s" using as1 unfolding Invariant_def by auto
  have 
     a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" and 
     a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', ?ch) \<in> preserves_comm_constr" and      
     a3:"msg ((locals_' s)!i) = msg ((locals_' ?s')!i)" and
     a4:"aux_msg ((locals_' s)!i) = aux_msg ((locals_' ?s')!i)" and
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
        pre_length_locals_def by auto
 moreover have "?s'\<in>\<lbrace>channel_get_messages chan' =
          B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
         (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
           channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) +
            {#msg (\<acute>locals ! i)#} \<and>
          (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
           channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (channel_get_messages chan')
          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"
    using chan chan' modify_que_channel_ch_spec1[OF state a5 a0 chan chan' a9 a4 port_in_channel a8 a7] 
       by fastforce
  moreover have "?s' \<in> Invariant B"
    using as1 modify_que_channel_spec[OF  _ a0 qmut_not_zero eq_qmut a1 port_in_channel]
    unfolding Invariant_def pre_length_locals_def state_conf_def  Let_def  port_insert_message_def chan_queuing_def chan_sampling_def    
     ch_id_queuing_def p_queuing_def channel_insert_message_def channel_get_messages_def  channel_set_messages_def    
    by(cases "data (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i)))))",auto)        
  ultimately show ?thesis 
    using as1  eq_qmut chan chan' 
    unfolding port_get_mutex_def port_insert_message_def comm_ex_port_id_def
    by auto
qed

lemma modify_aux_msg_rec_post:
assumes as0:"i < n" and
        as1:
     "s \<in>( Invariant B \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<rbrace> \<inter> 
         \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace> \<inter>
         \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         \<lbrace>channel_get_messages (the (chans \<acute>communication  (port_channel conf (pt (locals_' s ! i))))) =
          B (port_channel conf (pt (\<acute>locals ! i))) + 
            channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
            (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals + 
             channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) -
            {# the (ret_msg (\<acute>locals ! i))#} \<and>
          (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals + 
             channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (channel_get_messages ((the (chans \<acute>communication  (port_channel conf (pt (locals_' s ! i)))))))
          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace> \<inter>
         \<lbrace>\<exists>mess. mess \<in>#
                 B (port_channel conf (pt (\<acute>locals ! i))) +
                 channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Send_Message_Q -
                 (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Receive_Message_Q +
                  channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Clear_Message_Q) \<and>
                 ret_msg (\<acute>locals ! i) = Some mess\<rbrace>)"
shows "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>aux_msg := {# the (ret_msg (locals_' s ! i)) #}\<rparr>]\<rparr>
                \<in> Invariant B \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))  \<rbrace> \<inter>  \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>
                   \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x}"
proof-
let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>aux_msg := {# the (ret_msg (locals_' s ! i)) #}\<rparr>]\<rparr>"
let ?ch = "port_channel conf (pt (locals_' s ! i))"
  have port_in_channel:
   "port_in_channel conf (pt (locals_' s ! i)) ?ch "
   using as0 as1 port_exist_unique_channel port_channel unfolding Invariant_def comm_ex_port_id_def by fast
 have a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" 
     using as0 as1 unfolding Invariant_def 
     pre_length_locals_def by auto 
 have a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', ?ch) \<in> preserves_comm_constr" and     
      a2:"channel_get_messages (the (chans (communication_' s) ?ch)) = 
          channel_get_messages (the (chans (communication_' ?s') ?ch))" and
     a3:"msg ((locals_' s)!i) = msg ((locals_' ?s')!i)" and
     a4:"aux_msg ((locals_' ?s')!i) = {# the (ret_msg ((locals_' ?s')!i)) #}" and
     qmut_not_zero: "channel_get_mutex (the (chans (communication_' s) ?ch)) \<noteq> 0" and
     eq_qmut : "channel_get_mutex (the (chans (communication_' s) ?ch)) = 
                channel_get_mutex (the (chans (communication_' ?s') ?ch))"
    using as1 as0 modify_aux_msg_preserve_locals[OF _  port_in_channel]
    unfolding Invariant_def 
          pre_length_locals_def by auto
  moreover have a5:"i< length (locals_' s)" using as0 as1  
     unfolding Invariant_def 
     pre_length_locals_def by auto
  moreover obtain mess where a6:"aux_msg ((locals_' s)!i) = {#}" and 
                a7:"evnt ((locals_' s)!i) = Receive_Message_Q" and
                a8:"p_queuing conf (pt (locals_' s ! i))" and 
               a9:" channel_get_messages (the (chans (communication_' s) ?ch)) = 
            (B ?ch + channel_sent_messages conf ?ch  (locals_' s)) -
                (channel_received_messages conf ?ch (locals_' s)+
                 channel_cleared_messages conf ?ch (locals_' s)) - {# mess #} \<and>
                (channel_received_messages conf ?ch (locals_' s)+
                 channel_cleared_messages conf ?ch (locals_' s)) \<subseteq>#
             (B ?ch + channel_sent_messages conf ?ch (locals_' s)) \<and>
          (size (channel_get_messages (the (chans (communication_' s) ?ch))) \<le> 
             channel_size (get_channel conf ?ch))" and        
       a11:"mess \<in>#
                 B ?ch +
                 channel_messages conf ?ch (locals_' s) Send_Message_Q -
                 (channel_messages conf ?ch (locals_' s) Receive_Message_Q +
                  channel_messages conf ?ch (locals_' s) Clear_Message_Q)" and
        a12:"ret_msg (locals_' s ! i) = Some mess"
      using as1 by auto  
  have "ret_msg ((locals_' ?s')!i) = ret_msg (locals_' s!i)" using a5 by auto
  then have aux_mess:"aux_msg ((locals_' ?s')!i) = {# mess #}" using a4 a12 by auto
  have "ch_spec B ?ch ?s'"  
    using a0' a9 a11 modify_que_channel_rec_ch_spec[OF a5  a0 a2 a6 aux_mess a7 a1 port_in_channel a8] 
    unfolding channel_sent_messages_def channel_received_messages_def channel_cleared_messages_def
    by metis
  moreover have "?s' \<in> Invariant B"
    using as1 modify_que_channel_spec[OF _ a0 qmut_not_zero eq_qmut a1 port_in_channel]
    unfolding Invariant_def pre_length_locals_def state_conf_def by auto
  ultimately show ?thesis using as1 by force
qed  

lemma remove_que_post: 
assumes as0:"i < n" and
        as1:"s\<in>(Invariant B \<inter> ( 
                \<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
         - \<lbrace>comm_ex_port_id \<acute>communication ((pt ((\<acute>locals)!i))) \<longrightarrow>
            p_destination conf (pt (\<acute>locals ! i)) \<longrightarrow>
            p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow> 
            \<not> port_in_part conf (schedule (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
         \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x} \<inter>
         - \<lbrace>port_empty conf \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
         \<lbrace>\<exists>mess. mess \<in>#
                 B (port_channel conf (pt (\<acute>locals ! i))) +
                 channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Send_Message_Q -
                 (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Receive_Message_Q +
                  channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Clear_Message_Q) \<and>
                 ret_msg (\<acute>locals ! i) = Some mess\<rbrace>)"
shows " 
         s\<lparr>communication_' :=
                    port_remove_message conf (communication_' s) (pt (locals_' s ! i))
                     (the (ret_msg (locals_' s ! i)))\<rparr> \<in>Invariant B \<inter> 
         \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace> \<inter> \<lbrace>comm_ex_port_id \<acute>communication ((pt ((\<acute>locals)!i))) \<rbrace> \<inter>
         \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         \<lbrace>channel_get_messages (the (chans \<acute>communication  (port_channel conf (pt (\<acute>locals ! i))))) =
          B (port_channel conf (pt (\<acute>locals ! i))) + 
            channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
            (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
             channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) -
            {# the (ret_msg (\<acute>locals ! i))#} \<and>
           (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
             channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (channel_get_messages ((the (chans \<acute>communication  (port_channel conf (pt (\<acute>locals ! i)))))))
          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace> \<inter>
         \<lbrace>\<exists>mess. mess \<in>#
                 B (port_channel conf (pt (\<acute>locals ! i))) +
                 channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Send_Message_Q -
                 (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Receive_Message_Q +
                  channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Clear_Message_Q)\<and>
                 ret_msg (\<acute>locals ! i) = Some mess\<rbrace>"
proof -
  let ?s' = " s\<lparr>communication_' :=
                    port_remove_message conf (communication_' s) (pt (locals_' s ! i))  
                   (the (ret_msg (locals_' s ! i)))\<rparr>"
  let ?ch = "port_channel conf (pt (locals_' s ! i))"
  have port_in_channel:
   "port_in_channel conf (pt (locals_' s ! i)) ?ch "
   using as0 as1 port_exist_unique_channel port_channel 
   unfolding comm_ex_port_id_def Invariant_def by fast
  obtain mess where mess:
    "mess \<in>#
      B (port_channel conf (pt (locals_' s ! i))) +
      channel_messages conf (port_channel conf (pt (locals_' s ! i))) (locals_' s) Send_Message_Q -
      (channel_messages conf (port_channel conf (pt (locals_' s ! i))) (locals_' s) Receive_Message_Q +
       channel_messages conf (port_channel conf (pt (locals_' s ! i))) (locals_' s) Clear_Message_Q) \<and>
      ret_msg (locals_' s ! i) = Some mess"
  using as1 by auto
  have 
     a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" and 
     a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', port_channel conf (pt (locals_' s ! i))) \<in> preserves_comm_constr" and      
     a3:"ret_msg ((locals_' s)!i) = ret_msg ((locals_' ?s')!i)" and
     a4:"aux_msg ((locals_' s)!i) = aux_msg ((locals_' ?s')!i)" and
     qmut_not_zero: "channel_get_mutex (the (chans (communication_' s) ?ch)) \<noteq> 0" and
     eq_qmut : "channel_get_mutex (the (chans (communication_' s) ?ch)) = 
                channel_get_mutex (the (chans (communication_' ?s') ?ch))" and
     a5:"ch_spec B ?ch s" and
     a6: "i< length (locals_' s)" and 
     a7: "p_queuing conf (pt (locals_' s !i))" and
     a8: "\<not> port_empty conf (communication_' s) (pt(locals_' s!i))"     
     using as0 as1 port_in_channel remove_que_preserve_locals[of s i ?ch "?s'"]  
     unfolding Invariant_def 
        pre_length_locals_def by auto
 moreover have mess1:"mess \<in># channel_get_messages (the (chans (communication_' s) ?ch))" and
               que:"channel_get_messages (the (chans (communication_' s) ?ch)) - {# mess #} =  
                    channel_get_messages (the (chans (communication_' ?s') ?ch))"
    using a7 a0' a5 mess a3 port_channel port_in_channel
    unfolding ch_spec_def  channel_received_messages_def channel_cleared_messages_def
      channel_sent_messages_def channel_messages_def  port_remove_message_def  Let_def 
      channel_remove_message_def  channel_set_messages_def channel_get_messages_def 
    apply metis            
    by (cases "data (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i)))))",
        cases "\<exists>m. data (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i))))) = Samp m \<and> 
                    m = None",
        auto simp add: diff_single_trivial mess)    
 moreover have "?s'\<in>\<lbrace>channel_get_messages (the (chans \<acute>communication  ?ch)) =
                  B ?ch + channel_sent_messages conf ?ch \<acute>locals -
                  (channel_received_messages conf ?ch \<acute>locals +
                   channel_cleared_messages conf ?ch \<acute>locals) -
                    {#mess#} \<and>
                  (channel_received_messages conf ?ch \<acute>locals +
                   channel_cleared_messages conf ?ch \<acute>locals) \<subseteq>#
                    B ?ch + 
                      channel_sent_messages conf ?ch \<acute>locals \<and>
                    size (channel_get_messages ((the (chans \<acute>communication  (port_channel conf (pt (\<acute>locals ! i))))))) \<le> 
                      channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i)))) \<and>
                  mess \<in>#
                     B (port_channel conf (pt (\<acute>locals ! i))) +
                     channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Send_Message_Q -
                     (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Receive_Message_Q +
                      channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Clear_Message_Q) \<and>
                     ret_msg (\<acute>locals ! i) = Some mess\<rbrace>"
    using port_in_channel a7 modify_que_channel_rec_ch_spec1[OF  a5 a0 mess1 que a4  ]
     mem_Collect_eq mess a0' a3 
    unfolding channel_received_messages_def channel_sent_messages_def  channel_cleared_messages_def
      by auto 
  moreover have "?s' \<in> Invariant B"
  using as1 port_in_channel modify_que_channel_spec[OF _ a0 qmut_not_zero eq_qmut a1]
    unfolding Invariant_def pre_length_locals_def port_remove_message_def Let_def state_conf_def
    channel_remove_message_def  channel_set_messages_def channel_get_messages_def 
    chan_queuing_def chan_sampling_def   
  by (cases "data (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i)))))", 
             auto simp add:option.case_eq_if)        
  ultimately show ?thesis 
    using as1  a3 eq_qmut mess                     
    unfolding comm_ex_port_id_def port_get_mutex_def port_remove_message_def Let_def
    by force
qed

lemma mess_in_que: 
assumes a1:"\<not> port_empty conf c p" 
shows "\<exists>mess. (SOME m. m \<in># channel_get_messages (the (chans c  (port_channel conf p)))) = mess \<and> 
            mess \<in># channel_get_messages (the (chans c  (port_channel conf p)))"
by (metis a1 not_port_empty_buffer_elem port_get_messages_def someI) 


lemma mod_ret_mes_in_que:
 assumes
 as0:"i < n" and
 as1:"s\<in> (Invariant B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
         - \<lbrace>comm_ex_port_id \<acute>communication ((pt ((\<acute>locals)!i))) \<longrightarrow> 
            p_destination conf (pt (\<acute>locals ! i)) \<longrightarrow> p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow> 
           \<not> port_in_part conf (schedule (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
         \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x} \<inter>
         - \<lbrace>port_empty conf \<acute>communication (pt (\<acute>locals ! i))\<rbrace>)"
  shows "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>]\<rparr>
                \<in> (Invariant B \<inter> 
                    (\<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> 
                     \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
                   - \<lbrace>comm_ex_port_id \<acute>communication ((pt ((\<acute>locals)!i))) \<longrightarrow>
                      p_destination conf (pt (\<acute>locals ! i)) \<longrightarrow>
                      p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow> 
                      \<not> port_in_part conf (schedule (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
                   \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x} \<inter>
                   - \<lbrace>port_empty conf \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
                   \<lbrace>\<exists>mess. count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Receive_Message_Q) mess +
                           count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Clear_Message_Q) mess
                           < count (B (port_channel conf (pt (\<acute>locals ! i)))) mess +
                             count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Send_Message_Q) mess \<and>
                           ret_msg (\<acute>locals ! i) = Some mess\<rbrace>)"
proof -
  let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)
               \<lparr>ret_msg := port_get_message conf (communication_' s) (pt (locals_' s ! i))\<rparr>]\<rparr>"
  let ?ch = "port_channel conf (pt (locals_' s ! i))"                            
  have 
     a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" and 
     a0:"(s,?s',i) \<in> preserves_locals_constr" and                
     a4:"aux_msg ((locals_' s)!i) = aux_msg ((locals_' ?s')!i)" and
     qmut_not_zero: "channel_get_mutex (the (chans (communication_' s) ?ch)) \<noteq> 0" and
     eq_qmut : "channel_get_mutex (the (chans (communication_' s) ?ch)) = 
                channel_get_mutex (the (chans (communication_' ?s') (port_channel conf (pt (locals_' s ! i)))))" and
     a5:"ch_spec B ?ch s" and
     a6: "i< length (locals_' s)" and 
     a7: "p_queuing conf (pt (locals_' s !i))" and
     a8: "\<not> port_empty conf (communication_' s) (pt(locals_' s!i))"     
     using as0 as1 ret_msg_preserves_locals [of i s "?s'"]  
     unfolding Invariant_def 
        pre_length_locals_def port_get_mutex_def  
     by auto
 obtain mess where 
   mess:
    "(SOME m. m \<in># channel_get_messages (the (chans (communication_' s) ?ch))) =
                      mess \<and>
     mess \<in># channel_get_messages (the (chans (communication_' s) ?ch))" 
   using mess_in_que[OF a8] by auto 
 moreover then have "ret_msg (locals_' ?s' ! i) = Some mess" 
   using a6 a7 a8 unfolding port_get_message_def  Let_def 
   by auto
 moreover have "mess \<in># B ?ch +
               channel_messages conf ?ch (locals_' ?s') Send_Message_Q -
               (channel_messages conf ?ch (locals_' ?s') Receive_Message_Q +
                channel_messages conf ?ch (locals_' ?s')  Clear_Message_Q)"
 proof-
   have "mess \<in># B ?ch +
           channel_messages conf ?ch (locals_' s) Send_Message_Q -
           (channel_messages conf ?ch (locals_' s) Receive_Message_Q +
            channel_messages conf ?ch (locals_' s)  Clear_Message_Q)"
   using a5 mess 
   unfolding ch_spec_def channel_sent_messages_def channel_cleared_messages_def channel_received_messages_def Let_def
   by auto
   thus ?thesis using qmut_not_zero a0' channel_messages_eq a0 a4 
     by fastforce
 qed
  moreover have "?s' \<in> Invariant B"
    using as1 Invariant_eq a0 a4
    by auto
  moreover have "ch_spec B ?ch ?s'" using as1 ch_spec_eq[OF _ a0 a4 a5]
    by auto
  ultimately show ?thesis using as1 a6 sorry (*by auto*)
qed
   
lemma mod_aux_clear_post:
assumes as0:"i < n" and
        as1:"s\<in>Invariant B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Clear_Message_Q\<rbrace>) \<inter>
             -\<lbrace>p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow>
              comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
              \<not> port_in_part conf (current (schedule (\<acute>locals ! i))) (pt (\<acute>locals ! i))\<rbrace> \<inter>
                \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x}"
  shows "s\<lparr>locals_' := locals_' s
               [i := (locals_' s ! i)\<lparr>aux_msg := port_get_messages conf (communication_' s) (pt (locals_' s ! i))\<rparr>]\<rparr>
         \<in> Invariant B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>
              \<lbrace>aux_msg (\<acute>locals ! i) =
               channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i)))))\<rbrace> \<inter>
              \<lbrace>evnt (\<acute>locals ! i) = Clear_Message_Q\<rbrace> \<inter>
              \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
              \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
              \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
               B (port_channel conf (pt (\<acute>locals ! i))) +
               channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
               (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
                channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) +
               channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) \<and>
               channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
               B (port_channel conf (pt (\<acute>locals ! i))) +
               channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
               size (channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
               \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>" 
proof -
  let ?s'="s\<lparr>locals_' := locals_' s
               [i := (locals_' s ! i)\<lparr>aux_msg := port_get_messages conf (communication_' s) (pt (locals_' s ! i))\<rparr>]\<rparr>"
  let ?ch_id = "(port_channel conf (pt (locals_' s ! i)))"
  let ?ch_id' = "(port_channel conf (pt (locals_' ?s' ! i)))"
  have port_in_channel:
   "port_in_channel conf (pt (locals_' s ! i)) ?ch_id "
   using as0 as1 port_exist_unique_channel port_channel 
   unfolding comm_ex_port_id_def Invariant_def by fast
  have 
     a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" and 
     a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', port_channel conf (pt (locals_' s ! i))) \<in> preserves_comm_constr" and      
     a3:"ret_msg ((locals_' s)!i) = ret_msg ((locals_' ?s')!i)" and
     a4':"aux_msg ((locals_' s)!i) = {#}" and
     a4:"aux_msg ((locals_' ?s')!i) = channel_get_messages (the (chans (communication_' ?s') ?ch_id))" and
     qmut_not_zero: "channel_get_mutex (the (chans (communication_' s) ?ch_id)) \<noteq> 0" and
     eq_qmut : "channel_get_mutex (the (chans (communication_' s) ?ch_id)) = 
                channel_get_mutex (the (chans (communication_' ?s') ?ch_id))" and
     a5:"ch_spec B ?ch_id s" and
     a6: "i< length (locals_' s)" and 
     a7: "p_queuing conf (pt (locals_' s !i))"   and
     a8: "evnt (locals_' s ! i) = Clear_Message_Q"
     using as0 as1 port_in_channel   
     unfolding Invariant_def pre_length_locals_def preserves_comm_constr_def 
                preserves_locals_constr_def port_get_messages_def Let_def 
                port_get_mutex_def
     by auto       
 have ch0:"channel_received_messages conf  ?ch_id (locals_' s) +
          channel_cleared_messages conf  ?ch_id (locals_' s) \<subseteq>#
            B ?ch_id + channel_sent_messages conf  ?ch_id (locals_' s)" and
      ch1:"channel_get_messages (the (chans (communication_' s) ?ch_id)) =
           B (port_channel conf (pt (locals_' s ! i))) +
           channel_sent_messages conf ?ch_id (locals_' s) -
           (channel_received_messages conf  ?ch_id (locals_' s) +
            channel_cleared_messages conf  ?ch_id (locals_' s))" and
      ch3:"size (channel_get_messages (the (chans (communication_' s) ?ch_id))) \<le> 
            channel_size (get_channel conf ?ch_id)"
    using a5  unfolding ch_spec_def Let_def 
    by auto
 have "channel_get_messages (the (chans (communication_' ?s') ?ch_id)) =
               B (port_channel conf (pt (locals_' ?s' ! i))) +
               channel_sent_messages conf ?ch_id (locals_' ?s') -
               (channel_received_messages conf  ?ch_id (locals_' ?s') +
                channel_cleared_messages conf  ?ch_id (locals_' ?s')) +
               channel_get_messages (the (chans (communication_' ?s') ?ch_id)) \<and>
               channel_received_messages conf  ?ch_id (locals_' ?s') +
               channel_cleared_messages conf  ?ch_id (locals_' ?s') \<subseteq>#
               B ?ch_id +
               channel_sent_messages conf  ?ch_id (locals_' ?s') \<and>
               size (channel_get_messages (the (chans (communication_' ?s') ?ch_id)))
               \<le> channel_size (get_channel conf ?ch_id)"
  proof -
    
    have send:"channel_sent_messages conf ?ch_id (locals_' ?s') =  channel_sent_messages conf ?ch_id (locals_' s)" and
          rec:"channel_received_messages conf ?ch_id (locals_' ?s') =  channel_received_messages conf ?ch_id (locals_' s)" 
      using  add_channel_message_not_evnt[OF a8 _ a7 port_in_channel a0]
        unfolding channel_sent_messages_def channel_received_messages_def
        by auto  
    then have clear:"channel_cleared_messages conf ?ch_id (locals_' ?s') =  
               channel_cleared_messages conf ?ch_id (locals_' s) +  
               channel_get_messages (the (chans (communication_' s) ?ch_id))"
        using a0 a1 add_channel_message_evnt[OF a6 a8 a7 port_in_channel a4' a0 a4] 
        unfolding channel_cleared_messages_def port_get_messages_def Let_def Invariant_def 
          pre_length_locals_def
         by auto 
    have "channel_get_messages (the (chans (communication_' ?s') ?ch_id')) =
               B (port_channel conf (pt (locals_' ?s' ! i))) +
               channel_sent_messages conf ?ch_id' (locals_' ?s') -
               (channel_received_messages conf  ?ch_id' (locals_' ?s') +
                channel_cleared_messages conf  ?ch_id' (locals_' ?s')) +
               channel_get_messages (the (chans (communication_' ?s') ?ch_id'))"
    proof -                 
      have f3:" channel_get_messages (the (chans (communication_' ?s') ?ch_id)) = 
           channel_get_messages (the (chans (communication_' s) ?ch_id))"
       by auto      
      then have "{#} = 
                   B ?ch_id' + 
                   channel_sent_messages conf ?ch_id' (locals_' ?s') - 
                   channel_received_messages conf ?ch_id (locals_' s) -
                    channel_cleared_messages conf ?ch_id (locals_' s) - 
                   channel_get_messages (the (chans (communication_' s) ?ch_id))"
       using a5 send  diff_diff_add  unfolding ch_spec_def Let_def pre_length_locals_def
       by (metis (no_types, lifting) a0' cancel_comm_monoid_add_class.diff_cancel)     
      then show ?thesis 
        using a0' add_diff_cancel_left' diff_diff_add diff_zero  f3 clear local.rec
        by (metis (no_types, lifting))        
    qed
    moreover have "channel_received_messages conf  ?ch_id (locals_' ?s') +
                 channel_cleared_messages conf  ?ch_id (locals_' ?s') \<subseteq>#
                 B ?ch_id +
                  channel_sent_messages conf  ?ch_id (locals_' ?s')"
    using ch0 ch1 send rec clear
    by (metis add.assoc subset_mset.add_diff_inverse subset_mset.eq_iff) 
  moreover have "size (channel_get_messages (the (chans (communication_' ?s') ?ch_id)))
               \<le> channel_size (get_channel conf ?ch_id)" 
    using ch3 unfolding port_get_messages_def by auto  
  ultimately show ?thesis using a0' by fastforce  
  qed
  moreover have "?s' \<in> Invariant B"
  using as0 as1 modify_que_channel_spec[OF _  a0 qmut_not_zero eq_qmut a1 port_in_channel]
    unfolding Invariant_def pre_length_locals_def port_remove_message_def Let_def state_conf_def      
    chan_queuing_def chan_sampling_def by auto
  ultimately show ?thesis using  as1 a7 a4' a8 qmut_not_zero a6 as1
    unfolding port_get_messages_def
  by auto
qed

lemma mod_que_clear:
 assumes 
    as0:"i < n" and 
    as1:"s\<in>(Invariant B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>
    \<lbrace>aux_msg (\<acute>locals ! i) = channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i)))))\<rbrace> \<inter>
    \<lbrace>evnt (\<acute>locals ! i) = Clear_Message_Q\<rbrace> \<inter>
    \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
    \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
    \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
     B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
     (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
      channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) +
     channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) \<and>
     channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
     channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
     B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
     size (channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
     \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>)"
  shows "s\<lparr>communication_' := port_clear_messages conf (communication_' s) (pt (locals_' s ! i))\<rparr>
           \<in> (Invariant B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
              \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
              {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x})"
proof -
  let ?s' = "s\<lparr>communication_' := port_clear_messages conf (communication_' s) (pt (locals_' s ! i))\<rparr>"
  let ?ch = "port_channel conf (pt (locals_' s ! i))"
  have port_in_channel:
   "port_in_channel conf (pt (locals_' s ! i)) ?ch "
   using as0 as1 port_exist_unique_channel port_channel 
   unfolding comm_ex_port_id_def Invariant_def by fast  
  have 
     a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" and 
     a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', port_channel conf (pt (locals_' s ! i))) \<in> preserves_comm_constr" and      
     a3:"ret_msg ((locals_' s)!i) = ret_msg ((locals_' ?s')!i)" and
     a4:"aux_msg ((locals_' s)!i) = aux_msg ((locals_' ?s')!i)" and
     qmut_not_zero: "channel_get_mutex (the (chans (communication_' s) ?ch)) \<noteq> 0" and
     eq_qmut : "channel_get_mutex (the (chans (communication_' s) ?ch)) = 
                channel_get_mutex (the (chans (communication_' ?s') ?ch))" and 
     a5:"state_conf conf s" and
     a6: "i< length (locals_' s)" and 
     a7: "p_queuing conf (pt (locals_' s !i))" and 
     a8: "comm_ex_port_id (communication_' s) (pt (locals_' s ! i))"    
     using as0 as1 port_in_channel clear_que_preserve_locals[of s i ?ch "?s'"]  
     unfolding Invariant_def 
        pre_length_locals_def  by auto
 have mess1:"channel_get_messages (the (chans (communication_' s) ?ch)) \<subseteq>#
                        channel_get_messages (the (chans (communication_' s) ?ch))" by auto
 have que:"channel_get_messages (the (chans (communication_' s) ?ch)) - 
                     channel_get_messages (the (chans (communication_' s) ?ch)) =  {#}" by auto
 have que_s': "channel_get_messages (the (chans (communication_' ?s') ?ch)) = {#}"
    using queuing_port_remove[OF a5 _ a7] a8 unfolding comm_ex_port_id_def port_get_messages_def
    by auto               
 moreover have "ch_spec B (port_channel conf (pt (locals_' ?s' ! i))) ?s'"
    using que_s' as1
    unfolding ch_spec_def channel_received_messages_def channel_sent_messages_def  channel_cleared_messages_def      
      by auto      
  moreover have "?s' \<in> Invariant B"
  using as1 port_in_channel modify_que_channel_spec[OF _ a0 qmut_not_zero eq_qmut a1]
    unfolding Invariant_def pre_length_locals_def port_remove_message_def Let_def state_conf_def
    channel_clear_messages_def port_clear_messages_def channel_set_messages_def channel_get_messages_def 
    chan_queuing_def chan_sampling_def   
  by (cases "data (the (chans (communication_' s) (port_channel conf (pt (locals_' s ! i)))))", 
             auto simp add:option.case_eq_if)        
  ultimately show ?thesis 
    using as1  a3 eq_qmut                      
    unfolding comm_ex_port_id_def port_get_mutex_def port_clear_messages_def Let_def
    by auto
qed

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

definition Guarantee_Send_Receive'
where
"Guarantee_Send_Receive' B i \<equiv> 
{(x,y). 
    ports (communication_' x) = ports (communication_' y) \<and>
   ({ch. chans (communication_' x) ch = None} = 
      {ch. chans (communication_' y) ch = None}) \<and>
    ({ch. \<exists>ch1. chans (communication_' x) ch = Some ch1} = 
      {ch. \<exists>ch1. chans (communication_' y) ch = Some ch1}) \<and>
   (\<forall>ch_id. ch_id\<noteq>(port_channel conf (pt (locals_' x !i))) \<longrightarrow>
            chans (communication_' x) ch_id = chans (communication_' y) ch_id) \<and>      
    schedule (locals_' x !i) =  schedule (locals_' y !i) \<and>
    ((\<exists>ch. chans (communication_' x) (port_channel conf (pt (locals_' x !i))) =  Some ch \<and> 
           chan_queuing ch) \<longrightarrow>
    (\<exists>ch. chans (communication_' y) (port_channel conf (pt (locals_' x !i))) =  Some ch \<and> 
           chan_queuing ch)) \<and>
   (chans (communication_' x) (port_channel conf (pt (locals_' x !i)))\<noteq> 
    chans (communication_' y) (port_channel conf (pt (locals_' x !i))) \<longrightarrow>
      mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = i + 1 \<or> 
      mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) = i + 1 ) \<and> 
   ((aux_msg (locals_' x !i)) \<noteq>  (aux_msg (locals_' y !i)) \<longrightarrow>
      mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = i + 1 \<and>
      mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) = i + 1 ) \<and>
   (mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) \<noteq>
    mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) \<longrightarrow>
      (mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = 0 \<or> 
      mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) = 0) (* \<and>
      data (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) =  
      data (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) \<and> 
      (aux_msg (locals_' x !i)) =  (aux_msg (locals_' y !i)) *)) \<and>
    ((mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = 0 \<and>
           ch_id_queuing conf (port_channel conf (pt (locals_' x !i))) \<longrightarrow>
       ch_spec B (port_channel conf (pt (locals_' x !i))) x) \<longrightarrow>
     ((mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) = 0 \<and> 
          ch_id_queuing conf (port_channel conf (pt (locals_' x !i)))) \<longrightarrow>
       ch_spec B (port_channel conf (pt (locals_' x !i))) y))
   }
"

definition Guarantee_Send_Receive
where
"Guarantee_Send_Receive B i \<equiv> 
 {(x,y). (\<exists>x1 y1. 
    x=Normal x1 \<and> y=Normal y1 \<and> 
    length (locals_' x1) = length (locals_' y1) \<and>   
    evnt (locals_' x1 !i) = evnt (locals_' y1 !i) \<and> 
    pt (locals_' x1 !i) =  pt (locals_' y1 !i) \<and>
    (\<forall>j. (j\<noteq>i) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and>      
    state_conf conf x1 = state_conf conf y1 \<and>                                 
    (x1,y1)\<in> Guarantee_Send_Receive' B i 
  )
 }  
"

definition Guarantee
where
"Guarantee B i \<equiv> 
  {(x,y). 
    (\<exists>x1 y1.              
    x=Normal x1 \<and> y=Normal y1 \<and>      
    length (locals_' x1) = length (locals_' y1) \<and>   
    evnt (locals_' x1 !i) = evnt (locals_' y1 !i) \<and> 
    pt (locals_' x1 !i) =  pt (locals_' y1 !i) \<and>
    (\<forall>j. (j\<noteq>i) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and>      
    state_conf conf x1 = state_conf conf y1 \<and> 
    ((evnt ((locals_' x1)!i) = Send_Message_Q \<or> 
     evnt ((locals_' x1)!i) = Receive_Message_Q \<or>
     evnt ((locals_' x1)!i) = Clear_Message_Q) \<longrightarrow>
        (x1,y1)\<in> Guarantee_Send_Receive' B i)    
  )}
"

lemma Guarantee_Send_Receive:
 "((Normal x1, Normal y1)\<in> Guarantee B i) = 
   ((Normal x1, Normal y1)\<in>Guarantee_Send_Receive B i)"
using Evnt.exhaust
unfolding Guarantee_def Guarantee_Send_Receive_def  
by auto

lemma Guarantee_Send_Receive_eq_Guarantee:
 "Guarantee B i = Guarantee_Send_Receive B i"
using Evnt.exhaust
unfolding Guarantee_def Guarantee_Send_Receive_def by auto

lemma Guarantee_Elim1:
  "P (Guarantee_Send_Receive B i) \<Longrightarrow> P  (Guarantee B i)"
 by (subst Guarantee_Send_Receive_eq_Guarantee)

lemma Guarantee_Elim2:
  "P  (Guarantee B i) \<Longrightarrow> P (Guarantee_Send_Receive B i)" 
 by (subst sym[OF Guarantee_Send_Receive_eq_Guarantee])

lemma Guarantee_Elim:
  "(P  (Guarantee B i)) = (P (Guarantee_Send_Receive B i))"
by (simp add: Guarantee_Send_Receive_eq_Guarantee) 
 

lemma modify_ret_n_guarantee: "i < n \<Longrightarrow>
       s \<in> Invariant B \<Longrightarrow>     
       (Normal s, Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := u\<rparr>]\<rparr>))
       \<in> Guarantee_Send_Receive B i"
proof -
let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := u\<rparr>]\<rparr>" and
     ?p = "(port_channel conf (pt (locals_' s !i)))"
  assume a0: "i<n" and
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
      unfolding Invariant_def pre_length_locals_def by auto          
    show "ch_spec B ?p ?s'"        
     using  local_constr_eq_que_ch_spec[OF ch s0] a0 a1
     unfolding Invariant_def pre_length_locals_def
     by auto      
  qed      
  then show ?thesis
  using   a0 a1 
    unfolding Guarantee_Send_Receive_def Guarantee_Send_Receive'_def Invariant_def pre_length_locals_def state_conf_def                
  by auto    
qed  

lemma modify_ret_n_guarantee': "i < n \<Longrightarrow>
       s \<in> Invariant B \<Longrightarrow>   
       evnt ((locals_' x1)!i) = Send_Message_Q \<or> 
       evnt ((locals_' x1)!i) = Receive_Message_Q \<or>
       evnt ((locals_' x1)!i) = Clear_Message_Q \<Longrightarrow>        
       (Normal s, Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := u\<rparr>]\<rparr>))
       \<in> Guarantee B i"
using Guarantee_Send_Receive modify_ret_n_guarantee by fast

lemma modify_ret_msg_guarantee: "i < n \<Longrightarrow>
       s \<in> Invariant B \<Longrightarrow>       
       (Normal s, Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := u\<rparr>]\<rparr>))
       \<in> Guarantee_Send_Receive B i"
proof -
  let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := u\<rparr>]\<rparr>" and
     ?p = "(port_channel conf (pt (locals_' s !i)))"
  assume a0: "i<n" and
         a1:"s \<in> Invariant B" 
  have "((mut (the (chans (communication_' s) ?p))) = 0 \<longrightarrow>
        ch_spec B ?p s) \<longrightarrow>
       (mut (the (chans (communication_' ?s') ?p)) = 0 \<longrightarrow>
         ch_spec B ?p ?s')"  
  proof (clarify)   
    assume a01:"mut (the (chans (communication_' s) ?p)) = 0 \<longrightarrow>
            ch_spec B ?p s " and
           a02:"mut (the (chans (communication_' ?s') ?p)) = 0"
    thus "ch_spec B ?p ?s'" using a0 a1 local_constr_eq_que_ch_spec Invariant_def pre_length_locals_def
      unfolding Invariant_def pre_length_locals_def preserves_locals_constr_def
    proof -
      assume "s \<in> {s. state_conf conf s} \<inter> \<lbrace>length \<acute>locals = n\<rbrace> \<inter> channel_spec B"
      then have "s \<in> Collect (state_conf conf) \<inter> pre_length_locals \<inter> channel_spec B"
        using pre_length_locals_def by blast
      then show ?thesis
        using Invariant_def a0 a01 a02 modify_ret_msg_inv' by auto
    qed        
  qed      
  thus ?thesis using a0 a1
   unfolding Guarantee_Send_Receive_def state_conf_def Guarantee_Send_Receive'_def 
        Invariant_def pre_length_locals_def    
   by simp
qed


lemma modify_ret_msg_guarantee': "i < n \<Longrightarrow>
       s \<in> Invariant B \<Longrightarrow>
       evnt ((locals_' x1)!i) = Send_Message_Q \<or> 
       evnt ((locals_' x1)!i) = Receive_Message_Q \<or>
       evnt ((locals_' x1)!i) = Clear_Message_Q \<Longrightarrow>        
       (Normal s, Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := u\<rparr>]\<rparr>))
       \<in> Guarantee B i"
using Guarantee_Send_Receive modify_ret_msg_guarantee by fast

lemma modify_mutex_send_guarantee: 
   "i < n \<Longrightarrow>
   s \<in> Invariant B \<Longrightarrow> 
   p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = 0 \<Longrightarrow>   
   (Normal s, Normal (s\<lparr>communication_' := 
          port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>))
      \<in> Guarantee_Send_Receive B i"
unfolding state_conf_def Guarantee_Send_Receive'_def Guarantee_Send_Receive_def Invariant_def pre_length_locals_def port_set_mutex_def 
                port_get_mutex_def channel_get_mutex_def chan_queuing_def
              channel_set_mutex_def ch_id_queuing_def Let_def p_queuing_def chan_sampling_def
by auto

lemma modify_mutex_send_guarantee': 
   "i < n \<Longrightarrow>
   s \<in> Invariant B \<Longrightarrow> 
   evnt ((locals_' x1)!i) = Send_Message_Q \<or> 
   evnt ((locals_' x1)!i) = Receive_Message_Q \<or>
   evnt ((locals_' x1)!i) = Clear_Message_Q \<Longrightarrow>
   p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = 0 \<Longrightarrow>   
   (Normal s, Normal (s\<lparr>communication_' := 
          port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>))
      \<in> Guarantee B i"
using Guarantee_Send_Receive modify_mutex_send_guarantee by blast


lemma modify_mutex_zero_send_guarantee: 
   "i < n \<Longrightarrow>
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
  assume a0: "i<n" and
         a1:"s \<in> Invariant B" and
         a2: "p_queuing conf (pt (locals_' s ! i))" and
         a3: "port_get_mutex  conf (communication_' s) (pt (locals_' s ! i)) = Suc i" and
         a4: "ch_spec B (port_channel conf (pt (locals_' s ! i))) s"     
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
       unfolding  Invariant_def pre_length_locals_def preserves_comm_constr_def port_set_mutex_def 
              Let_def preserves_locals_constr_def channel_set_mutex_def p_queuing_def ch_id_queuing_def
              channel_get_messages_def 
       by auto
       thus ?thesis using local_constr_eq_que_ch_spec[OF a4 ] by fastforce
  qed
  thus ?thesis using a0 a1 a2 a3 a4
  unfolding state_conf_def Guarantee_Send_Receive'_def Guarantee_Send_Receive_def Invariant_def pre_length_locals_def port_set_mutex_def 
                port_get_mutex_def channel_get_mutex_def chan_queuing_def
              channel_set_mutex_def ch_id_queuing_def Let_def p_queuing_def chan_sampling_def  
  by auto
qed


lemma modify_mutex_zero_send_guarantee': 
   "i < n \<Longrightarrow>
   s \<in> Invariant B \<Longrightarrow> 
   evnt ((locals_' x1)!i) = Send_Message_Q \<or> 
   evnt ((locals_' x1)!i) = Receive_Message_Q \<or>
   evnt ((locals_' x1)!i) = Clear_Message_Q \<Longrightarrow>
   p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex  conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow> 
   ch_spec B (port_channel conf (pt (locals_' s ! i))) s \<Longrightarrow>  
   (Normal s, Normal (s\<lparr>communication_' := 
          port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) 0\<rparr>))
      \<in> Guarantee B i"
using Guarantee_Send_Receive_eq_Guarantee modify_mutex_zero_send_guarantee by blast

lemma modify_aux_msg_guarantee: "i < n \<Longrightarrow>
           s \<in> Invariant B \<Longrightarrow>
           p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
           aux_msg (locals_' s ! i) = {#} \<Longrightarrow>
           evnt (locals_' s ! i) = ev \<Longrightarrow>
           port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
           (Normal s,
            Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)
                       \<lparr>aux_msg := sub\<rparr>]\<rparr>))
           \<in> Guarantee_Send_Receive B i"
unfolding state_conf_def Guarantee_Send_Receive'_def Guarantee_Send_Receive_def Invariant_def pre_length_locals_def port_set_mutex_def 
                port_get_mutex_def channel_get_mutex_def chan_queuing_def
              channel_set_mutex_def ch_id_queuing_def Let_def p_queuing_def chan_sampling_def
by auto

lemma modify_aux_msg_guarantee': "i < n \<Longrightarrow>
           s \<in> Invariant B \<Longrightarrow>
           evnt ((locals_' x1)!i) = Send_Message_Q \<or> 
           evnt ((locals_' x1)!i) = Receive_Message_Q \<or>
           evnt ((locals_' x1)!i) = Clear_Message_Q \<Longrightarrow>
           p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
           aux_msg (locals_' s ! i) = {#} \<Longrightarrow>
           evnt (locals_' s ! i) = ev \<Longrightarrow>
           port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
           (Normal s,
            Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)
                       \<lparr>aux_msg :=  {#(msg (locals_' s ! i))#}\<rparr>]\<rparr>))
           \<in> Guarantee B i"
using Guarantee_Send_Receive_eq_Guarantee modify_aux_msg_guarantee by blast

lemma modify_que_send_guarantee:
    assumes a0:"i < n" and
     a1:"s \<in> Invariant B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = {#} \<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace>) \<inter>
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
  moreover have "state_conf conf s = state_conf conf t"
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
     ultimately show ?thesis unfolding state_conf_def by auto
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

lemma modify_que_send_guarantee':
     "i < n \<Longrightarrow>
      evnt ((locals_' x1)!i) = Send_Message_Q \<or> 
      evnt ((locals_' x1)!i) = Receive_Message_Q \<or>
      evnt ((locals_' x1)!i) = Clear_Message_Q \<Longrightarrow>
      s \<in> Invariant B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = {#} \<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace>) \<inter>
          - \<lbrace>p_source conf (pt (\<acute>locals ! i)) \<longrightarrow>
             p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow>
             \<not> port_in_part conf (schedule (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
          \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>                    
          - \<lbrace>port_full conf \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<and>
     t = s\<lparr>communication_' :=
             port_insert_message conf (communication_' s) (pt (locals_' s ! i)) (msg (locals_' s ! i))\<rparr> \<Longrightarrow>
     (Normal s, Normal t) \<in> Guarantee B i"
using modify_que_send_guarantee  Guarantee_Send_Receive_eq_Guarantee by blast

lemma remove_msg_guarantee:
  assumes a0:"i < n" and
   a1:"s \<in> Invariant B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
               - \<lbrace>p_destination conf (pt (\<acute>locals ! i)) \<longrightarrow>
                  comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                  p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow> \<not> port_in_part conf (schedule (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
               \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
               {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x} \<inter>
               - \<lbrace>port_empty conf \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
               \<lbrace>\<exists>mess. count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Receive_Message_Q) mess +
                       count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Clear_Message_Q) mess
                       < count (B (port_channel conf (pt (\<acute>locals ! i)))) mess +
                         count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals Send_Message_Q) mess \<and>
                       ret_msg (\<acute>locals ! i) = Some mess\<rbrace> \<and>
          t = s\<lparr>communication_' :=
                  port_remove_message conf (communication_' s) (pt (locals_' s ! i)) (the (ret_msg (locals_' s ! i)))\<rparr>"
  shows "(Normal s, Normal t) \<in> Guarantee_Send_Receive B i "
proof -
  have h1:"length (locals_' s) = length (locals_' t) \<and>   
        evnt (locals_' s!i) = evnt (locals_' t !i) \<and> 
        (\<forall>j. (j\<noteq>i) \<longrightarrow> (locals_' s)!j = (locals_' t)!j) \<and>
        pt (locals_' s !i) =  pt (locals_' t !i)               
        "
  using a0 a1 unfolding 
      Invariant_def state_conf_def   
          Let_def ch_id_queuing_def p_queuing_def by auto
  moreover have "state_conf conf s = state_conf conf t"
  proof - 
    have "((\<forall>p_id\<in>(ports (communication_' s)).  
               \<exists>p\<in>(ports_conf (commconf conf)). port_id p=p_id) =
            (\<forall>p_id\<in>(ports (communication_' t)).  
               \<exists>p\<in>(ports_conf (commconf conf)). port_id p=p_id))"
    using a0 a1 unfolding Let_def port_remove_message_def       
    by auto
    also have "((\<forall>ch\<in>(channels_conf (commconf conf)). 
              \<exists>ch_s. (chans (communication_' s) (channel_id ch) = Some ch_s \<and> 
                channel_queuing ch = chan_queuing  ch_s)) =
             (\<forall>ch\<in>(channels_conf (commconf conf)). 
              \<exists>ch_s. (chans (communication_' t) (channel_id ch) = Some ch_s \<and> 
             channel_queuing ch = chan_queuing  ch_s)))"
       using a0 a1
       unfolding state_conf_def  Invariant_def  chan_queuing_def Let_def chan_sampling_def
                 port_remove_message_def channel_remove_message_def channel_set_messages_def 
                   p_queuing_def ch_id_queuing_def
        apply clarify
        apply (case_tac "data (the (chans (communication_' s)
                                         (port_channel conf (pt (locals_' s ! i)))))")
        by auto
     ultimately show ?thesis unfolding state_conf_def by auto
   qed
   moreover  have "(s, t) \<in> Guarantee_Send_Receive' B i"
   proof -
     have "ports (communication_' s) = ports (communication_' t) \<and>
          {ch. chans (communication_' s) ch = None} = 
            {ch. chans (communication_' t) ch = None}  \<and>
          {ch. \<exists>ch1. chans (communication_' s) ch = Some ch1} = 
             {ch. \<exists>ch1. chans (communication_' t) ch = Some ch1}"
     using a0 a1 unfolding 
        Invariant_def state_conf_def port_remove_message_def  
        Let_def ch_id_queuing_def p_queuing_def p_sampling_def by auto
     thus ?thesis       
       using a0 a1 unfolding  Guarantee_Send_Receive'_def  state_conf_def Invariant_def
            port_get_mutex_def channel_get_mutex_def chan_queuing_def
            ch_id_queuing_def Let_def p_queuing_def  chan_sampling_def
           port_remove_message_def channel_remove_message_def channel_set_messages_def                         
        apply clarify
        apply (case_tac "data (the (chans (communication_' s)
             (port_channel conf (pt (locals_' s ! i)))))")     
        by auto 
   qed             
   ultimately show ?thesis unfolding Guarantee_Send_Receive_def by auto
qed


  
lemma modify_mutex_ch_spec: 
   "i < n \<Longrightarrow>
   s \<in> Invariant B \<Longrightarrow> 
   p_queuing conf (pt (locals_' s ! i)) \<Longrightarrow>
   comm_ex_port_id (communication_' s) (pt (locals_' s!i)) \<Longrightarrow>
   port_get_mutex conf (communication_' s) (pt (locals_' s ! i)) = 0 \<Longrightarrow>   
   ch_spec B (port_channel conf (pt (locals_' s ! i))) (s\<lparr>communication_' := 
          port_set_mutex conf (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>)
   "
proof-
  assume a0:"i < n" and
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
  ultimately show ?thesis using a0 modify_mut_ch a1 a2 
    unfolding Invariant_def  
    by blast    
qed

definition Rely_Send_Receive
where
"Rely_Send_Receive B i\<equiv>
 {(x,y).  ports (communication_' x) = ports (communication_' y) \<and>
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
              (\<forall>j. (j\<noteq>i \<and> (port_channel conf (pt (locals_' x !j))) = 
                           (port_channel conf (pt (locals_' x !i)))) \<longrightarrow> 
                     (aux_msg (locals_' x !j)) =  (aux_msg (locals_' y !j)))                         
           ) \<and>
           (* mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) = i + 1 \<longrightarrow>
           mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) = i + 1 \<and> *)
           (mut (the (chans (communication_' x) (port_channel conf (pt (locals_' x !i))))) \<noteq> i + 1 \<longrightarrow>
            mut (the (chans (communication_' y) (port_channel conf (pt (locals_' x !i))))) \<noteq> i + 1)  \<and>
           (\<forall>ch. ((mut (the (chans (communication_' x) ch)) = 0 \<and>                   
                  ch_id_queuing conf ch) \<longrightarrow> ch_spec B ch x) \<longrightarrow> 
                 ((mut (the (chans (communication_' y) ch)) = 0\<and>                   
                  ch_id_queuing conf ch) \<longrightarrow> ch_spec B ch y))
 }
"

definition Rely
where
"Rely B i \<equiv>
  {(x,y). (\<exists>x1 y1. 
           x=Normal x1 \<and> y = Normal y1 \<and>
           (locals_' x1)!i = (locals_' y1)!i \<and> 
           length (locals_' x1) = length (locals_' y1) \<and>
           (\<forall>j.  (evnt (locals_' x1 !j) = evnt (locals_' y1 !j)) \<and>
                    (pt (locals_' x1 !j) = pt (locals_' y1 !j))) \<and>   
            state_conf conf x1 = state_conf conf y1 \<and>                   
           (x1,y1)\<in> Rely_Send_Receive B i
          )
  }"


lemma rely_eq_channel1:"locals_' x1 ! i = locals_' y1 ! i  \<Longrightarrow>
          \<forall>j. evnt (locals_' x1 ! j) = evnt (locals_' y1 ! j) \<and> 
             pt (locals_' x1 ! j) = pt (locals_' y1 ! j) \<Longrightarrow>                       
          \<forall>j. j \<noteq> i \<and> port_channel conf (pt (locals_' y1 ! j)) = 
                       port_channel conf (pt (locals_' y1 ! i)) \<longrightarrow>
                 aux_msg (locals_' x1 ! j) = aux_msg (locals_' y1 ! j) \<Longrightarrow>
          length (locals_' x1) = length (locals_' y1) \<Longrightarrow>   
          (\<forall>i1<length (locals_' x1).  
             (port_in_channel conf (pt ((locals_' x1)!i1)) (port_channel conf (pt (locals_' x1 !i))) \<longrightarrow> 
             (aux_msg ((locals_' y1)!i1))= (aux_msg ((locals_' x1)!i1)) \<and> 
           (evnt ((locals_' y1)!i1))= (evnt ((locals_' x1)!i1))) \<and>
           ((pt ((locals_' y1)!i1))= (pt ((locals_' y1)!i1)))) \<and>
            length (locals_' x1) = length (locals_' y1)"
proof-
 assume a0: "locals_' x1 ! i = locals_' y1 ! i " and
        a1:"\<forall>j. evnt (locals_' x1 ! j) = evnt (locals_' y1 ! j) \<and> 
                pt (locals_' x1 ! j) = pt (locals_' y1 ! j)" and                
        a2:"\<forall>j. j \<noteq> i \<and> port_channel conf (pt (locals_' y1 ! j)) = 
                       port_channel conf (pt (locals_' y1 ! i)) \<longrightarrow>
                 aux_msg (locals_' x1 ! j) = aux_msg (locals_' y1 ! j)" and        
        a3: "length (locals_' x1) = length (locals_' y1)" 
  then have len:"length (locals_' x1) = length (locals_' y1)" 
     by auto       
  {fix i1
   assume "i1<length (locals_' x1)"
   have "(port_in_channel conf (pt ((locals_' x1)!i1)) (port_channel conf (pt (locals_' x1 !i))) \<longrightarrow> 
           (aux_msg ((locals_' y1)!i1))= (aux_msg ((locals_' x1)!i1)) \<and> 
         (evnt ((locals_' y1)!i1))= (evnt ((locals_' x1)!i1))) \<and>
         ((pt ((locals_' y1)!i1))= (pt ((locals_' y1)!i1)))" 
   proof (cases "i1=i") 
     case True thus ?thesis using a0 
       by auto
   next
     case False then have evs:"evnt (locals_' y1 ! i1) = evnt (locals_' x1 ! i1) \<and>
                           pt (locals_' y1 ! i1) = pt (locals_' y1 ! i1)"
     using a1 by auto
     { assume "port_in_channel conf (pt ((locals_' x1)!i1)) (port_channel conf (pt (locals_' x1 !i)))"
        then have "port_channel conf (pt ((locals_' x1)!i1)) = (port_channel conf (pt (locals_' x1 !i)))"  
          using port_channel by auto
        then have "(aux_msg ((locals_' y1)!i1))= (aux_msg ((locals_' x1)!i1))"
        using a1 a2 False  by fastforce
     } thus ?thesis using evs by auto
   qed          
  } 
  thus ?thesis using len by auto
qed

lemma rely_eq_channel:"         
          mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))))) = Suc i \<Longrightarrow>  
          (Normal x1, Normal y1) \<in> Rely B i \<Longrightarrow>
          \<forall>ev.(channel_messages conf (port_channel conf (pt (locals_' x1 ! i)))  (locals_' x1) ev) = 
              (channel_messages conf (port_channel conf (pt (locals_' y1 ! i)))  (locals_' y1) ev)"
proof-
 let ?p = "port_channel conf (pt (locals_' x1 !i))"
 assume
        a1:"mut (the (chans (communication_' x1) ?p)) = Suc i" and
        a2:"(Normal x1, Normal y1) \<in> Rely B i"
  have f1:"locals_' x1 ! i = locals_' y1 ! i" using a2 unfolding Rely_def by auto
  moreover have f2:" \<forall>j. evnt (locals_' x1 ! j) = evnt (locals_' y1 ! j) \<and> 
                         pt (locals_' x1 ! j) = pt (locals_' y1 ! j)" 
    using a2 unfolding Rely_def by auto
  moreover then have f3:"\<forall>j. j \<noteq> i \<and> port_channel conf (pt (locals_' y1 ! j)) = 
                        port_channel conf (pt (locals_' y1 ! i)) \<longrightarrow>
                 aux_msg (locals_' x1 ! j) = aux_msg (locals_' y1 ! j)"    
  using a1 a2  unfolding Rely_def Rely_Send_Receive_def by force          
  moreover have f4:"length (locals_' x1) = length (locals_' y1)" 
    using a2 unfolding Rely_def by auto
  ultimately have "(\<forall>i1<length (locals_' x1).  
             (port_in_channel conf (pt ((locals_' x1)!i1)) ?p \<longrightarrow> 
             (aux_msg ((locals_' y1)!i1))= (aux_msg ((locals_' x1)!i1)) \<and> 
           (evnt ((locals_' y1)!i1))= (evnt ((locals_' x1)!i1))) \<and>
           ((pt ((locals_' y1)!i1))= (pt ((locals_' y1)!i1)))) \<and>
            length (locals_' x1) = length (locals_' y1)"
    using rely_eq_channel1 a1 by blast
  thus ?thesis using same_channel_messages f2  by fastforce
qed

lemma rely_eq_queue:"
          (p_queuing conf (pt (locals_' x1 ! i))) \<Longrightarrow>         
          mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))))) = Suc i \<Longrightarrow>  
          (Normal x1, Normal y1) \<in> Rely B i \<Longrightarrow>
          chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))) = 
          chans (communication_' y1) (port_channel conf (pt (locals_' x1 !i)))"
proof-
  assume a0: "(p_queuing conf (pt (locals_' x1 ! i)))" and
        a1:"mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))))) = Suc i" and
        a2:"(Normal x1, Normal y1) \<in> Rely B i"        
  thus ?thesis unfolding Rely_def Rely_Send_Receive_def by fastforce                                          
qed


definition Post_Send
where
"Post_Send B i \<equiv> Invariant B \<inter> 
                 \<lbrace>(ret_n ((\<acute>locals)!i)) = 1 \<and> aux_msg ((\<acute>locals)!i) \<noteq> {#} \<longrightarrow>                       
                     aux_msg ((\<acute>locals)!i) =  {# (msg ((\<acute>locals)!i)) #} \<rbrace>
"

definition Post_Receive
where
"Post_Receive B i \<equiv> 
  Invariant B \<inter> 
  \<lbrace>(ret_n ((\<acute>locals)!i)) = 1 \<longrightarrow>                      
    (comm_ex_port_id (\<acute>communication)  ((pt ((\<acute>locals)!i)))) \<and> 
    the (ret_msg ((\<acute>locals)!i)) \<in># 
     (B (port_channel conf (pt ((\<acute>locals)!i))) +                 
        channel_sent_messages conf (port_channel conf  (pt ((\<acute>locals)!i))) \<acute>locals) 
  \<rbrace>
"

definition Post_Arinc
where                
"Post_Arinc B \<equiv> Invariant B 
"
subsection {* lemmas on stability and reflexivity of Rely_Send*}


lemma reflexive_Guarantee_Send:
  "i < n \<Longrightarrow> (Normal s, Normal s) \<in> Guarantee_Send_Receive B i"
  unfolding Guarantee_Send_Receive_def Guarantee_Send_Receive'_def by auto


lemma reflexive_Guarantee_Send':
  "i < n \<Longrightarrow> (Normal s, Normal s) \<in> Guarantee B i"
  unfolding Guarantee_def Guarantee_Send_Receive'_def by auto

lemma sta_invariant_rely_send:       
 "Sta (Invariant B) (Rely B i)"
unfolding Invariant_def Sta_def 
proof clarify
  fix i y x'
  assume a0: "state_conf conf x'" and
         a1: "x' \<in> pre_length_locals" and
         a2:"x' \<in> channel_spec B" and                  
         a3:"(Normal x', (y::(vars, 'a) xstate)) \<in> Rely B i " 
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_def by auto
  moreover then have  "y' \<in> pre_length_locals" 
    using a1 a3 unfolding pre_length_locals_def Rely_def
    by auto
  moreover have "y'\<in>channel_spec B"  
     using a1 a2 a3 channel_spec_intro  option.sel channel_spec_dest2 a0 ch_id_queuing_def state_conf_def
     unfolding  Rely_def Rely_Send_Receive_def  p_queuing_def   
   
  proof -    
    have ch:"(\<forall>ch. ((mut (the (chans (communication_' x') ch)) = 0 \<and>                   
                  ch_id_queuing conf ch) \<longrightarrow> ch_spec B ch x') \<longrightarrow> 
                 ((mut (the (chans (communication_' y') ch)) = 0\<and>                   
                  ch_id_queuing conf ch) \<longrightarrow> ch_spec B ch y'))"
    using a3 y unfolding  Rely_def Rely_Send_Receive_def by auto        
    obtain nn :: "vars \<Rightarrow> (nat \<Rightarrow> Message multiset) \<Rightarrow> nat" and 
           cc :: "vars \<Rightarrow> (nat \<Rightarrow> Message multiset) \<Rightarrow> channel" where
      f1: "\<forall>v f. chans (communication_' v) (nn v f) = Some (cc v f) \<and> 
                 ch_id_queuing conf (nn v f) \<and> channel_get_mutex (cc v f) = 0 \<and> 
                 \<not> ch_spec f (nn v f) v \<or> v \<in> channel_spec f"
      using channel_spec_intro by moura
    moreover
    { assume "chans (communication_' x') (nn y' B) \<noteq> Some (the (chans (communication_' x') (nn y' B)))"
      then have "\<not> ch_id_queuing conf (nn y' B)"
        using a0 ch_id_queuing_def state_conf_def by auto } note x = this       
    ultimately have "ch_id_queuing conf (nn y' B)    \<longrightarrow> y' \<in> channel_spec B"
      by (metis (no_types) ch a2 channel_get_mutex_def channel_spec_dest2 option.sel)
    then show ?thesis using f1 by auto      
  qed                
  moreover have "state_conf conf y'" 
    using a0 a1 a2 a3 y unfolding state_conf_def Rely_def by auto  
  ultimately show "\<exists>y'. y = Normal y' \<and> y' \<in> Collect (state_conf conf) \<inter>  
                   pre_length_locals \<inter> channel_spec B"
    by auto
qed

lemma sta_ch_spec_mut:" 
           Sta (\<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>                 
                \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                {x.  ch_spec B (port_channel conf (pt ((locals_' x) ! i))) x})
             (Rely B i)"
unfolding  Sta_def 
proof clarify
  fix i y x'
  assume
   a0:"ch_spec B (port_channel conf (pt (locals_' (x'::vars) ! i))) x'" and
   a1:"p_queuing conf (pt (locals_' x' ! i))" and
   a2:"port_get_mutex conf (communication_' x') (pt (locals_' x' ! i)) = Suc i" and
   a3:"(Normal x', (y::(vars, 'a) xstate)) \<in> Rely B i " 
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_def by auto
  have eq_chan:" \<forall>ev.(channel_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x') ev) = 
              (channel_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y') ev)"
  using rely_eq_channel a1 a2 a3 y 
    unfolding port_get_mutex_def  channel_get_mutex_def by fastforce
  also have eq_q:"chans (communication_' x') (port_channel conf (pt (locals_' x' !i))) = 
                  chans (communication_' y') (port_channel conf (pt (locals_' x' !i)))"
  using rely_eq_queue[OF a1]  using a1 a2 a3 y 
    unfolding port_get_mutex_def channel_get_mutex_def by fastforce
  have eq_locals:"locals_' x' !i = locals_' y'!i" using a3 y unfolding Rely_def by auto
  have f1:"p_queuing conf (pt (locals_' y' ! i))" using a1 y a3 unfolding Rely_def by auto
  have f2:"port_get_mutex conf (communication_' y') (pt (locals_' y' ! i)) = Suc i"
    using a1 a2 a3 y 
    unfolding Rely_def Rely_Send_Receive_def  
              port_get_mutex_def channel_get_mutex_def Let_def
    by auto
  have f3:"ch_spec B (port_channel conf (pt (locals_' y' ! i))) y'"
    using a0 eq_chan eq_q eq_locals 
    unfolding ch_spec_def channel_cleared_messages_def 
        channel_received_messages_def channel_sent_messages_def
    by auto  
  then show "\<exists>y'. y = Normal y' \<and>
            y' \<in> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>                  
                 \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                  {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x}"
   using y f1 f2 f3 by auto
qed

lemma sta_send_mod_que:"Sta
          (\<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
           \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
            B (port_channel conf (pt (\<acute>locals ! i))) + 
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
              (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) +
            {#msg (\<acute>locals ! i)#} \<and>
            (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) + 
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (channel_get_messages  (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
            \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>)
          (Rely B i)
" 
unfolding  Sta_def 
proof clarify
  fix i y x'
assume
   a1:"p_queuing conf (pt (locals_' (x'::vars) ! i))" and
   a2:"port_get_mutex conf (communication_' x') (pt (locals_' x' ! i)) = Suc i" and
   a3:"(Normal x', (y::(vars, 'a) xstate)) \<in> Rely B i " and  
   a4:"channel_get_messages (the (chans (communication_' x') (port_channel conf (pt (locals_' x' ! i))))) =
        B (port_channel conf (pt (locals_' x' ! i))) + 
          channel_sent_messages conf (port_channel conf (pt (locals_' x' ! i))) (locals_' x') -
          (channel_received_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x') +
           channel_cleared_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x')) +
        {#msg (locals_' x' ! i)#}" and
   a5:"(channel_received_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x') +
           channel_cleared_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x')) \<subseteq>#
        B (port_channel conf (pt (locals_' x' ! i))) + 
          channel_sent_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x')" and 
   a6:"size (channel_get_messages  (the (chans (communication_' x') (port_channel conf (pt (locals_' x' ! i))))))
        \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' x' ! i))))" 
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_def by auto
  have eq_chan:" \<forall>ev.(channel_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x') ev) = 
              (channel_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y') ev)"
    using rely_eq_channel using a1 a2 a3 y 
    unfolding port_get_mutex_def  Let_def channel_get_mutex_def by fastforce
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
          channel_sent_messages conf (port_channel conf (pt (locals_' y' ! i))) (locals_' y') -
          (channel_received_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y') + 
           channel_cleared_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y'))+
        {#msg (locals_' y' ! i)#} \<and>
       (channel_received_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y') + 
           channel_cleared_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y')) \<subseteq>#
        B (port_channel conf (pt (locals_' y' ! i))) + 
          channel_sent_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y') \<and>
      size (channel_get_messages  (the (chans (communication_' y') (port_channel conf (pt (locals_' y' ! i))))))
        \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' y' ! i))))"
      using a4 a5 a6 eq_chan eq_q eq_locals
      unfolding  channel_received_messages_def channel_sent_messages_def channel_cleared_messages_def
    by (simp add: in_diff_count)
  then show "\<exists>y'. y = Normal y' \<and>
                   y' \<in> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                         \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
                          B (port_channel conf (pt (\<acute>locals ! i))) +
                          channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
                          (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
                           channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) +
                          {#msg (\<acute>locals ! i)#} \<and>
                          (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
                           channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
                          B (port_channel conf (pt (\<acute>locals ! i))) +
                          channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
                          size (channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
                          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"
   using y f1 f2 f3 by fastforce
qed

lemma sta_rec_mod_que:"Sta
          (\<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
           \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
              (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) -
              {#the (ret_msg (\<acute>locals ! i))#} \<and>
            (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) + 
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (channel_get_messages  (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
            \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>)
          (Rely B i)
" 
unfolding  Sta_def 
proof clarify
  fix i y x' mess
assume
    a1:"p_queuing conf (pt (locals_' (x'::vars) ! i))" and
   a2:"port_get_mutex conf (communication_' x') (pt (locals_' x' ! i)) = Suc i" and
   a3:"(Normal x', (y::(vars, 'a) xstate)) \<in> Rely B i " and  
   a4:"channel_get_messages (the (chans (communication_' x') (port_channel conf (pt (locals_' x' ! i))))) =
        B (port_channel conf (pt (locals_' x' ! i))) + 
          channel_sent_messages conf (port_channel conf (pt (locals_' x' ! i))) (locals_' x') -
          (channel_received_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x') +
           channel_cleared_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x')) -
       {#the (ret_msg (locals_' x' ! i))#}" and
   a5:"(channel_received_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x') +
           channel_cleared_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x')) \<subseteq>#
        B (port_channel conf (pt (locals_' x' ! i))) + 
          channel_sent_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x')" and 
   a6:"size (channel_get_messages  (the (chans (communication_' x') (port_channel conf (pt (locals_' x' ! i))))))
        \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' x' ! i))))" 
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_def by auto
  have eq_chan:" \<forall>ev.(channel_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x') ev) = 
              (channel_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y') ev)"
    using rely_eq_channel a1 a2 a3 y 
    unfolding port_get_mutex_def  channel_get_mutex_def by fastforce
  also have eq_q:"chans (communication_' x') (port_channel conf (pt (locals_' x' !i))) = 
                  chans (communication_' y') (port_channel conf (pt (locals_' x' !i)))"
  using rely_eq_queue[OF a1]  using a1 a2 a3 y 
    unfolding port_get_mutex_def channel_get_mutex_def by fastforce
  have eq_locals:"locals_' x' !i = locals_' y'!i" using a3 y unfolding Rely_def by auto
  have f1:"p_queuing conf (pt (locals_' y' ! i))" using a1 y a3 unfolding Rely_def by auto
  have f2:"port_get_mutex conf (communication_' y') (pt (locals_' y' ! i)) = Suc i"
    using a1 a2 a3 y 
    unfolding Rely_def Rely_Send_Receive_def  
              port_get_mutex_def channel_get_mutex_def Let_def
    by auto
  have f3:"channel_get_messages (the (chans (communication_' y') (port_channel conf (pt (locals_' y' ! i))))) =
        B (port_channel conf (pt (locals_' y' ! i))) + 
          channel_sent_messages conf (port_channel conf (pt (locals_' y' ! i))) (locals_' y') -
          (channel_received_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y')+
           channel_cleared_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y')) -
       {#the (ret_msg (locals_' y' ! i))#} \<and>
       (channel_received_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y')+
           channel_cleared_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y')) \<subseteq>#
        B (port_channel conf (pt (locals_' y' ! i))) + 
          channel_sent_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y') \<and>
      size (channel_get_messages  (the (chans (communication_' y') (port_channel conf (pt (locals_' y' ! i))))))
        \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' y' ! i))))"
      using a4 a5 a6 eq_chan eq_q eq_locals
      unfolding  channel_received_messages_def channel_sent_messages_def channel_cleared_messages_def
    by (simp add: in_diff_count)  
  then show "\<exists>y'. y = Normal y' \<and>
             y' \<in> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
                    B (port_channel conf (pt (\<acute>locals ! i))) +
                    channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
                    (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals + 
                     channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) -
             {#the (ret_msg (\<acute>locals ! i))#} \<and>
             (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals + 
                     channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
                    B (port_channel conf (pt (\<acute>locals ! i))) +
                    channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
                    size (channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
                    \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"
   using y f1 f2 f3 by fastforce
qed

lemma sta_clear_mod_que: "LocalRG_HoareDef.Sta
     (\<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>              
      \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
      \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
       B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
       (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
        channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) +
       channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) \<and>
       channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
       channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
       B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
       size (channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
       \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>)
     (local.Rely B i)"
unfolding  Sta_def 
proof clarify
  fix i y x' mess
assume
    a1:"p_queuing conf (pt (locals_' (x'::vars) ! i))" and
   a2:"port_get_mutex conf (communication_' x') (pt (locals_' x' ! i)) = Suc i" and
   a3:"(Normal x', (y::(vars, 'a) xstate)) \<in> Rely B i " and  
   a4:"channel_get_messages (the (chans (communication_' x') (port_channel conf (pt (locals_' x' ! i))))) =
        B (port_channel conf (pt (locals_' x' ! i))) + channel_sent_messages conf (port_channel conf (pt (locals_' x' ! i))) (locals_' x') -
        (channel_received_messages conf (port_channel conf (pt (locals_' x' ! i))) (locals_' x') +
         channel_cleared_messages conf (port_channel conf (pt (locals_' x' ! i))) (locals_' x')) +
        channel_get_messages (the (chans (communication_' x') (port_channel conf (pt (locals_' x' ! i)))))" and
   a5:"(channel_received_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x') +
           channel_cleared_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x')) \<subseteq>#
        B (port_channel conf (pt (locals_' x' ! i))) + 
          channel_sent_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x')" and 
   a6:"size (channel_get_messages  (the (chans (communication_' x') (port_channel conf (pt (locals_' x' ! i))))))
        \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' x' ! i))))" 
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_def by auto
  have eq_chan:" \<forall>ev.(channel_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x') ev) = 
              (channel_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y') ev)"
    using rely_eq_channel a1 a2 a3 y 
    unfolding port_get_mutex_def  channel_get_mutex_def by fastforce
  also have eq_q:"chans (communication_' x') (port_channel conf (pt (locals_' x' !i))) = 
                  chans (communication_' y') (port_channel conf (pt (locals_' x' !i)))"
  using rely_eq_queue[OF a1]  using a1 a2 a3 y 
    unfolding port_get_mutex_def channel_get_mutex_def by fastforce
  have eq_locals:"locals_' x' !i = locals_' y'!i" using a3 y unfolding Rely_def by auto
  have f1:"p_queuing conf (pt (locals_' y' ! i))" using a1 y a3 unfolding Rely_def by auto
  have f2:"port_get_mutex conf (communication_' y') (pt (locals_' y' ! i)) = Suc i"
    using a1 a2 a3 y 
    unfolding Rely_def Rely_Send_Receive_def  
              port_get_mutex_def channel_get_mutex_def Let_def
    by auto
  have f3:"channel_get_messages (the (chans (communication_' y') (port_channel conf (pt (locals_' y' ! i))))) =
        B (port_channel conf (pt (locals_' y' ! i))) + 
          channel_sent_messages conf (port_channel conf (pt (locals_' y' ! i))) (locals_' y') -
          (channel_received_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y')+
           channel_cleared_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y')) +
        channel_get_messages (the (chans (communication_' y') (port_channel conf (pt (locals_' y' ! i))))) \<and>
       (channel_received_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y')+
           channel_cleared_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y')) \<subseteq>#
        B (port_channel conf (pt (locals_' y' ! i))) + 
          channel_sent_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y') \<and>
      size (channel_get_messages  (the (chans (communication_' y') (port_channel conf (pt (locals_' y' ! i))))))
        \<le> channel_size (get_channel conf (port_channel conf (pt (locals_' y' ! i))))"
      using a4 a5 a6 eq_chan eq_q eq_locals
      unfolding  channel_received_messages_def channel_sent_messages_def channel_cleared_messages_def
    by (simp add: in_diff_count)  
  then show "\<exists>y'. y = Normal y' \<and>
             y' \<in> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
                    B (port_channel conf (pt (\<acute>locals ! i))) +
                    channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
                    (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals + 
                     channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals)  +
       channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) \<and>
             (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals + 
                     channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
                    B (port_channel conf (pt (\<acute>locals ! i))) +
                    channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
                    size (channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
                    \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"
   using y f1 f2 f3 by fastforce
qed

(* lemma x: "s\<in>channel_spec B \<and> aux_msg (locals_' s ! i) = m \<and> evnt(locals_' s ! i) = Send_Message_Q \<and> 
          communication_' s = communication_' s' \<and> (aux_msg (locals_' s' ! i) = m \<or> evnt(locals_' s' ! i) \<noteq> Send_Message_Q) \<Longrightarrow>
          s\<in>channel_spec (B (i:= B i +m))" *)

lemma sta_rec_mess_que:"Sta
          (\<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>           
            \<lbrace>\<exists>mess. count
              (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                Receive_Message_Q) mess + 
                 count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                   Clear_Message_Q) mess
             < count (B (port_channel conf (pt (\<acute>locals ! i)))) mess +
               count
                (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                  Send_Message_Q) mess \<and>
                   ret_msg (\<acute>locals ! i) = Some mess\<rbrace>)
          (Rely B i)
" 
unfolding  Sta_def 
proof clarify
  fix i y x' mess
assume
   a1:"p_queuing conf (pt (locals_' (x':: vars) ! i))" and
   a2:"port_get_mutex conf (communication_' x') (pt (locals_' x' ! i)) = Suc i" and
   a3:"(Normal x', (y::(vars, 'a) xstate)) \<in> Rely B i " and     
   a7:"count (channel_messages conf (port_channel conf (pt (locals_' x' ! i))) (locals_' x')
                Receive_Message_Q) mess +
       count (channel_messages conf (port_channel conf (pt (locals_' x' ! i))) (locals_' x')
                Clear_Message_Q) mess < 
       count (B (port_channel conf (pt (locals_' x' ! i)))) mess +
       count (channel_messages conf (port_channel conf (pt (locals_' x' ! i))) (locals_' x')
                  Send_Message_Q) mess" and
   a8:"ret_msg (locals_' x' ! i) = Some mess"
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_def by auto
  have eq_chan:" \<forall>ev.(channel_messages conf (port_channel conf (pt (locals_' x' ! i)))  (locals_' x') ev) = 
              (channel_messages conf (port_channel conf (pt (locals_' y' ! i)))  (locals_' y') ev)"
    using rely_eq_channel using a1 a2 a3 y 
    unfolding port_get_mutex_def  Let_def channel_get_mutex_def by fastforce
  also have eq_q:"chans (communication_' x') (port_channel conf (pt (locals_' x' !i))) = 
                  chans (communication_' y') (port_channel conf (pt (locals_' x' !i)))"
  using rely_eq_queue[OF a1]  using a1 a2 a3 y 
    unfolding port_get_mutex_def channel_get_mutex_def by fastforce
  have eq_locals:"locals_' x' !i = locals_' y'!i" using a3 y unfolding Rely_def by auto
  have f1:"p_queuing conf (pt (locals_' y' ! i))" using a1 y a3 unfolding Rely_def by auto
  have f2:"port_get_mutex conf (communication_' y') (pt (locals_' y' ! i)) = Suc i"
    using a1 a2 a3 y 
    unfolding Rely_def Rely_Send_Receive_def port_get_mutex_def 
              channel_get_mutex_def
    by fastforce
   have f4:"mess \<in>#
       B (port_channel conf (pt (locals_' y' ! i))) +
       channel_messages conf (port_channel conf (pt (locals_' y' ! i))) (locals_' y') Send_Message_Q -
       (channel_messages conf (port_channel conf (pt (locals_' y' ! i))) (locals_' y') Receive_Message_Q+
        channel_messages conf (port_channel conf (pt (locals_' y' ! i))) (locals_' y') Clear_Message_Q)"
    using a7  eq_chan eq_q eq_locals
      unfolding  channel_received_messages_def channel_sent_messages_def channel_cleared_messages_def
    by (simp add: in_diff_count)
   have f5: "ret_msg (locals_' y' ! i) = Some mess" using a8 eq_locals by auto
  then show "\<exists>y'. y = Normal y' \<and>
            y' \<in> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                 \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>                  
                   \<lbrace>\<exists>mess. count
              (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                Receive_Message_Q) mess +
               count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                Clear_Message_Q) mess
             < count (B (port_channel conf (pt (\<acute>locals ! i)))) mess +
               count
                (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                  Send_Message_Q) mess \<and>
                     ret_msg (\<acute>locals ! i) = Some mess\<rbrace>"
   using y f1 f2 a7 eq_chan eq_locals by auto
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
    port_empty_def pre_variable_def  port_full_def Let_def
      channel_empty_def channel_full_def channel_get_bufsize_def
      channel_get_messages_def Rely_def Rely_Send_Receive_def Sta_def  
       port_get_mutex_def channel_get_mutex_def comm_ex_port_id_def state_conf_def)[1]

named_theorems execs
declare sta_invariant_rely_send[execs] and sta_send_mod_que[execs] and  sta_ch_spec_mut[execs] 
        and sta_rec_mess_que[execs] and sta_rec_mod_que[execs] and sta_clear_mod_que[execs]
   


method solve_sta 
  for a::"('a set)" and b::"('a set)" and c::"('a set)" and d::"('a set)" and 
      e::"('a set)" and e1::"('a set)" and f::"('a set)"
  = 
(id, (((assoc+)?,split+)+)?, (rem_red+)?,       
      ((merge1 f b c d e e1)+)?,((merge0 a)+)?, 
      ((match premises in P[thin]:"?a \<inter> ?b = ?a \<inter> ?b"  \<Rightarrow> 
          \<open>((merge)+)?,
            (match premises in P'[thin]:"?a = ?a" \<Rightarrow> 
               \<open>insert merge_eq[OF P' P],id,eq,rule Sta_tran1,assumption,
                rule Sta_intro, solve_unfolding,(auto simp only: execs|rule Sta_intro,auto simp only: execs)+\<close>
            ) |
            (auto simp only: execs|rule Sta_intro,auto simp only: execs)+
          \<close>      
     \<bar>P[thin]:"?a=a" \<Rightarrow> \<open>((merge)+)?, 
            (match premises in P'[thin]:"?a = ?b" \<Rightarrow> 
               \<open>insert merge_eq[OF P' P],id,eq,rule Sta_tran1,assumption,
                rule Sta_intro, solve_unfolding,(auto simp only: execs|rule Sta_intro,auto simp only: execs)+\<close>
            ) |
                   (auto simp only: execs|rule Sta_intro,auto simp only: execs)+
          \<close>)|
      (((merge)+)?,id,eq, rule Sta_tran1,assumption, solve_unfolding)?))


abbreviation ab1
where "ab1 B\<equiv> Invariant B"

abbreviation ab2
where "ab2 B \<equiv>\<lambda>i. \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
            B (port_channel conf (pt (\<acute>locals ! i))) + 
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
              (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals + 
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) +
            {#msg (\<acute>locals ! i)#} \<and>
            (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals + 
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) + 
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (channel_get_messages  (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
            \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"

abbreviation ab3
where "ab3 B \<equiv> \<lambda>i. {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x}"

abbreviation ab4
where "ab4 B \<equiv> \<lambda>i. \<lbrace>\<exists>mess. count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                             Receive_Message_Q) mess +
                           count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                             Clear_Message_Q) mess < 
                             count (B (port_channel conf (pt (\<acute>locals ! i)))) mess + count
                              (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                                 Send_Message_Q) mess \<and>
                            ret_msg (\<acute>locals ! i) = Some mess\<rbrace>"

abbreviation ab5
where "ab5 B \<equiv> \<lambda>i. \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
              (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) -
              {#the (ret_msg (\<acute>locals ! i))#} \<and>
            (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals)\<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) + 
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (channel_get_messages  (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
            \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"

abbreviation ab6
where "ab6 B  \<equiv> \<lambda>i. \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace>"

abbreviation ab5a
where "ab5a B \<equiv> \<lambda>i.\<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
       B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
       (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
        channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) +
       channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) \<and>
       channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
       channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
       B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
       size (channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
       \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"

method solve_sta_rec_send = 
  (match conclusion in "Sta UNIV  (?b (B:: (nat \<Rightarrow> Message multiset ))(i::nat))" for B i \<Rightarrow>  
    solve_unfolding
  |match conclusion in "Sta ?r  (?b (B:: (nat \<Rightarrow> Message multiset ))(i::nat))" for B i  \<Rightarrow>  
     \<open>auto?,solve_sta "ab1 B" "ab2 B i" "ab3 B i" "ab4 B i" "ab5 B i" "ab5a B i" "ab6 B i"\<close>
  )


lemma sta_rec_mess_que11:" Sta
          (\<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
           \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
             (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) -
              {#the (ret_msg (\<acute>locals ! i))#} \<and>
            (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) + 
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (channel_get_messages  (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
            \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace> )
          (Rely B i)
" 
sorry (*by solve_sta_rec_send*)

lemma sta_rec_mess_que12:"Sta
          (\<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
           \<lbrace>channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))) =
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
             (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) -
              {#the (ret_msg (\<acute>locals ! i))#} \<and>
            (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals +
               channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) + 
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (channel_get_messages  (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i))))))
            \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace> \<inter>
           \<lbrace>\<exists>mess. count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                             Receive_Message_Q) mess +
                   count (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                             Clear_Message_Q) mess < 
                             count (B (port_channel conf (pt (\<acute>locals ! i)))) mess + count
                              (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                                 Send_Message_Q) mess \<and>
                            ret_msg (\<acute>locals ! i) = Some mess\<rbrace> )
          (Rely B i)
" 
sorry (*by solve_sta_rec_send*)


lemma sta_rec_mess_que111:"Sta
          (ab1 B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace>) \<inter>
      \<lbrace>p_source conf (pt (\<acute>locals ! i)) \<longrightarrow>
       p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow>
       comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
       \<not> port_in_part conf (current (schedule (\<acute>locals ! i))) (pt (\<acute>locals ! i))\<rbrace>)
       (local.Rely B i)
" 
sorry (*by solve_sta_rec_send*)



     

(* lemma "Sta (\<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>           
            \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter> (( {x.  ch_spec B (port_quechannel (pt ((locals_' x) ! i))) x}) \<inter> (Invariant B))) (Rely_Send_Receive B i)"
apply (norm_sta_pred "Invariant B" "\<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
            B (port_quechannel (pt (\<acute>locals ! i))) + channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals +
            {#msg (\<acute>locals ! i)#} \<and>
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
            B (port_quechannel (pt (\<acute>locals ! i))) + channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
            \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace>" "{x.  ch_spec B (port_quechannel (pt ((locals_' x) ! i))) x}"
            "\<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>           
            \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace>" 
        thma:sta_invariant_rely_send[of B i] sta_send_mod_que'[of i B] sta_send_Await_cond2'''[of i B])
*)

 
lemma pre_condition_channel_sent_empty:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c_id c. channel_sent_messages conf c_id \<acute>locals = {#}\<rbrace>"
unfolding Pre_Arinc_def pre_variable_def channel_sent_messages_def Invariant_def
          channel_messages_def pre_length_locals_def set_messages_def 
apply clarify 
apply (subgoal_tac "{i. i < length (locals_' s) \<and>
                      evnt (locals_' s ! i) = Send_Message_Q \<and>
                      port_in_channel conf (pt (locals_' s ! i)) c_id \<and> 
                      aux_msg (locals_' s ! i) \<noteq> {#}}  = {}")
by (metis fold_empty,simp)


lemma pre_condition_channel_receive_empty:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c_id c. channel_received_messages conf c_id \<acute>locals = {#}\<rbrace>"
unfolding Pre_Arinc_def pre_variable_def channel_received_messages_def Invariant_def
          channel_messages_def pre_length_locals_def set_messages_def
apply clarify
apply (subgoal_tac "{i. i < length (locals_' s) \<and>
                      evnt (locals_' s ! i) = Receive_Message_Q \<and>
                      port_in_channel conf (pt (locals_' s ! i)) c_id \<and> 
                      aux_msg (locals_' s ! i) \<noteq> {#}}  = {}")
by (metis fold_empty,simp)

(* lemma pre_condition_queue_initial_B:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c. mut (the (chans \<acute>communication c)) = 0 \<longrightarrow> 
                            channel_get_messages (the (chans \<acute>communication c)) = B c\<rbrace>"
proof -
  assume a0:"s\<in>Pre_Arinc B"
  then have "s\<in>\<lbrace> \<forall>c_id. channel_received_messages conf c_id  \<acute>locals = {#}\<rbrace>"
    using pre_condition_channel_receive_empty by auto
  moreover from a0 have "s\<in>\<lbrace> \<forall>c_id. channel_sent_messages conf c_id \<acute>locals = {#}\<rbrace>"
    using pre_condition_channel_sent_empty by auto
  moreover have  "s\<in> \<lbrace> \<forall>ch_id ch. chans \<acute>communication ch_id = Some ch \<and> ch_id_queuing conf ch_id \<and> channel_get_mutex ch = 0 \<longrightarrow>
                                  channel_get_messages ch = B ch_id + 
                                  channel_sent_messages conf ch_id \<acute>locals - 
                                  channel_received_messages conf ch_id \<acute>locals \<and>
                                  channel_received_messages conf ch_id \<acute>locals \<subseteq># 
                                    B ch_id + channel_sent_messages conf ch_id \<acute>locals \<and>
                                  size (channel_get_messages ch) \<le> 
                                    channel_size (get_channel conf ch_id) \<rbrace>"
  using a0 unfolding Pre_Arinc_def channel_spec_def Invariant_def by blast
  ultimately show ?thesis using a0 by fastforce
qed

lemma pre_condition_queue_initial:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c. qmut ((quechannel \<acute>communication) c) = 0 \<longrightarrow>
                             quechannel_get_messages ((quechannel \<acute>communication)  c) = 
                             (B c + channel_sent_messages c \<acute>locals) -
                             channel_received_messages c  \<acute>locals\<rbrace>"
using pre_condition_queue_initial_B 
      pre_condition_channel_receive_empty
      pre_condition_channel_sent_empty
by fastforce *)

lemma same_local:"(pt (locals_' V[i := (locals_' V ! i)
                       \<lparr>ret_msg := port_get_message conf (communication_' V) 
                         (pt (locals_' V ! i))\<rparr>] ! i)) =
                  (pt (locals_' V !i))"
by (metis (no_types, lifting) le_eq_less_or_eq linorder_neqE_nat 
     list_update_beyond locals.select_convs(2) locals.surjective 
     locals.update_convs(5) nth_list_update)


subsection {*Guarantee is in Rely*}
text{* we prove that Guarantee j is in Rely i for $j\<noteq>i$ *}
lemma ch_spec_not_ch_id:
  "
  ch_spec B ch x \<Longrightarrow>     
  (chans (communication_' x) ch) = (chans (communication_' x') ch) \<Longrightarrow>
  ch \<noteq> ch' \<Longrightarrow> 
  ch' = port_channel conf (pt (locals_' x ! i)) \<Longrightarrow> 
  (\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                  pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                  
                  aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i'))) \<Longrightarrow>
   length (locals_' x) =  length (locals_' x') \<Longrightarrow>
   pt ((locals_' x)!i) = pt ((locals_' x')!i)  \<Longrightarrow>  
  ch_spec B ch x'"
proof -
  assume 
         a1:"ch_spec B ch x" and
         a2:"(chans (communication_' x) ch) = (chans (communication_' x') ch)" and         
         a3:"ch \<noteq> ch'" and
         a4:"ch' = port_channel conf (pt (locals_' x ! i))" and        
         a5:"(\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                               pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                  
                               aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')))" and
         a6:" length (locals_' x) =  length (locals_' x')" and
         a7:"pt ((locals_' x)!i) = pt ((locals_' x')!i)"     
   then have rec_eq:"channel_received_messages conf ch  (locals_' x') =
                     channel_received_messages conf ch (locals_' x)"
    using not_ch_id_eq_channel[OF a3 a4 a5] unfolding channel_received_messages_def by fastforce
   moreover have sen_eq:
     "channel_sent_messages conf ch (locals_' x') = channel_sent_messages conf ch  (locals_' x)"
     using not_ch_id_eq_channel[OF a3 a4 a5 a6 a7]   
     unfolding channel_sent_messages_def by fastforce
   moreover have clear_eq:
     "channel_cleared_messages conf ch  (locals_' x') =
      channel_cleared_messages conf ch (locals_' x)"
     using not_ch_id_eq_channel[OF a3 a4 a5 a6 a7] unfolding channel_cleared_messages_def by fastforce
   moreover  have "channel_get_messages (the (chans (communication_' x) ch)) = 
                     B ch + channel_sent_messages conf ch  (locals_' x) - 
                           (channel_received_messages conf ch  (locals_' x) + 
                            channel_cleared_messages conf ch  (locals_' x))"
     using a1  unfolding ch_spec_def Let_def by blast
   ultimately have  "channel_get_messages (the (chans (communication_' x') ch)) = 
                     B ch + channel_sent_messages conf ch  (locals_' x') - 
                           (channel_received_messages conf ch  (locals_' x') +
                            channel_cleared_messages conf ch  (locals_' x'))"
   using a2  by auto
   moreover have "(channel_received_messages conf ch (locals_' x') + 
                   channel_cleared_messages conf ch (locals_' x')) \<subseteq>#
             B ch + channel_sent_messages conf ch (locals_' x')" 
      using a1 a3 a4 rec_eq sen_eq clear_eq
      unfolding ch_spec_def Let_def by fastforce
  moreover have "size (channel_get_messages (the (chans (communication_' x') ch))) \<le> 
                  channel_size (get_channel conf ch)"
  proof - 
    have "size (channel_get_messages (the (chans (communication_' x) ch))) \<le> 
         channel_size (get_channel conf ch)"
      using a1 unfolding ch_spec_def Let_def by blast
    thus ?thesis using a2 by auto     
  qed
  ultimately have "ch_spec B ch x'"  
   by (simp add: a2 channel_get_messages_def ch_spec_def) 
 thus ?thesis by auto
qed

lemma channel_spec_not_ch_id:
  "mut (the (chans (communication_' x)  ch)) = 0 \<and> ch_id_queuing conf ch \<longrightarrow>
     ch_spec B ch x \<Longrightarrow>     
   chans (communication_' x) ch = chans (communication_' x') ch \<Longrightarrow>
   ch \<noteq> ch' \<Longrightarrow>
   ch' = port_channel conf (pt (locals_' x ! i)) \<Longrightarrow>
   (\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                  pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                  
                  aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i'))) \<Longrightarrow>
   length (locals_' x) =  length (locals_' x') \<Longrightarrow>
   pt ((locals_' x)!i) = pt ((locals_' x')!i)  \<Longrightarrow>   
   mut (the (chans (communication_' x')  ch)) = 0  \<and> ch_id_queuing conf ch \<longrightarrow>
    ch_spec B ch x'"
proof -
  assume 
         a1:"mut (the (chans (communication_' x)  ch)) = 0  \<and> ch_id_queuing conf ch \<longrightarrow>
                ch_spec B ch x" and
         a2:"chans (communication_' x) ch = chans (communication_' x') ch" and         
         a3:"ch \<noteq> ch'" and
         a4:"ch' = port_channel conf  (pt (locals_' x ! i))" and        
         a5:"(\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                  pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                 
                  aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')))" and
         a6:" length (locals_' x) =  length (locals_' x')" and
         a7:"pt ((locals_' x)!i) = pt ((locals_' x')!i)"
  
  {assume ass:"mut (the (chans (communication_' x')  ch)) = 0" and
          ass1:"ch_id_queuing conf ch"
   then have qmut_0:"mut (the (chans (communication_' x)  ch)) = 0" using a2 by auto
   then have "ch_spec B ch x" using a1 ass1 channel_spec_dest2 unfolding Invariant_def by auto
   then have "ch_spec B ch x'" 
     using ch_spec_not_ch_id[OF _ a2 a3  a4 a5 a6 a7]   
       by auto
   } thus ?thesis by auto
qed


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
      chans (communication_' x1) ch = chans (communication_' y1) ch) \<Longrightarrow>
 pt (locals_' x1 ! x) = pt (locals_' y1 ! x) \<Longrightarrow>
  ((aux_msg (locals_' x1 !x)) \<noteq>  (aux_msg (locals_' y1 !x)) \<longrightarrow>
    mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 \<and>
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
      (\<forall>j. (j\<noteq>i \<and> (port_channel conf (pt (locals_' x1 !j))) = 
                   (port_channel conf (pt (locals_' x1 !i)))) \<longrightarrow> 
             (aux_msg (locals_' x1 !j)) =  (aux_msg (locals_' y1 !j)))                         
           )
"
proof(clarify)
  assume a0:" i < n" and
         a1:"x < n" and
         a2:"x \<noteq> i" and
         a3:"a = Normal x1" and
         a4:"b = Normal y1" and
         a5:"\<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j" and         
         a7:"(\<forall>ch. ch \<noteq> port_channel conf (pt (locals_' x1 ! x)) \<longrightarrow>
              chans (communication_' x1) ch = chans (communication_' y1) ch)" and
         a8:"pt (locals_' x1 ! x) = pt (locals_' y1 ! x)" and
         a9:"(chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x)))\<noteq> 
              chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
                mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 \<or> 
                mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 )" and
         a10:"(mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) \<noteq>
               mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x)))))) \<longrightarrow>
                  (mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = 0 \<or> 
                   mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = 0)" and 
         a11:"(aux_msg (locals_' x1 !x)) \<noteq>  (aux_msg (locals_' y1 !x)) \<longrightarrow>
              mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 \<and>
              mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = x + 1 " and
         a12:"mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 ! i))))) = i + 1 \<or>
              mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 ! i))))) = i + 1"    
    have "chans (communication_' x1) (port_channel conf (pt (locals_' x1 ! i))) =
          chans (communication_' y1) (port_channel conf (pt (locals_' x1 ! i)))"
    using a0 a1 a2 a3 a4 a5 a7 a8 a9 a10  a12
    apply (cases "port_channel conf (pt (locals_' y1 ! i)) = port_channel conf (pt (locals_' y1 ! x))")
      apply fastforce
      by force
    also have "(\<forall>j. j \<noteq> i \<and> port_channel conf (pt (locals_' x1 ! j)) = port_channel conf (pt (locals_' x1 ! i)) \<longrightarrow>
               aux_msg (locals_' x1 ! j) = aux_msg (locals_' y1 ! j))"
    using a0 a1 a2 a3 a4 a5 a7 a8 a11 a12
    apply clarify
    apply (cases "port_channel conf (pt (locals_' y1 ! i)) = port_channel conf (pt (locals_' y1 ! x))")
      apply fastforce
      by metis
  ultimately show 
   "chans (communication_' x1) (port_channel conf (pt (locals_' x1 ! i))) =
    chans (communication_' y1) (port_channel conf (pt (locals_' x1 ! i))) \<and>
    (\<forall>j. j \<noteq> i \<and> port_channel conf (pt (locals_' x1 ! j)) = port_channel conf (pt (locals_' x1 ! i)) \<longrightarrow>
         aux_msg (locals_' x1 ! j) = aux_msg (locals_' y1 ! j))" by auto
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


lemma Guar_in_Rely_i5:
"length (locals_' x1) = length (locals_' y1) \<Longrightarrow>
 i < n \<Longrightarrow>
 x < n \<Longrightarrow>
 x \<noteq> i \<Longrightarrow>
 a = Normal x1 \<Longrightarrow>
 b = Normal y1 \<Longrightarrow>
 \<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow> 
 (\<forall>ch. ch \<noteq> port_channel conf (pt (locals_' x1 ! x)) \<longrightarrow>
      chans (communication_' x1) ch = chans (communication_' y1) ch) \<Longrightarrow>
 pt (locals_' x1 ! x) = pt (locals_' y1 ! x) \<Longrightarrow>  
 ((mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = 0 \<and>
           ch_id_queuing conf (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
    ch_spec B (port_channel conf (pt (locals_' x1 !x))) x1) \<longrightarrow>
  (mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = 0 \<and>
           ch_id_queuing conf (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
    ch_spec B (port_channel conf (pt (locals_' x1 !x))) y1)) \<Longrightarrow>
  (\<forall>ch. (mut (the (chans (communication_' x1) ch)) = 0 \<and> ch_id_queuing conf ch \<longrightarrow> ch_spec B ch x1) \<longrightarrow> 
        (mut (the (chans (communication_' y1) ch)) = 0 \<and> ch_id_queuing conf ch \<longrightarrow> ch_spec B ch y1))
"
proof -
assume 
 a1:"length (locals_' x1) = length (locals_' y1)" and
 a2:"i < n" and
 a3:"x < n" and
 a4:"x \<noteq> i" and
 a5:"a = Normal x1" and
 a6:"b = Normal y1" and
 a7:"\<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j" and
 a8:"(\<forall>ch. ch \<noteq> port_channel conf (pt (locals_' x1 ! x)) \<longrightarrow>
      chans (communication_' x1) ch = chans (communication_' y1) ch)" and
 a9:"pt (locals_' x1 ! x) = pt (locals_' y1 ! x)" and
 a10:"((mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !x))))) = 0 \<and>
           ch_id_queuing conf (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
        ch_spec B (port_channel conf (pt (locals_' x1 !x))) x1) \<longrightarrow>
      (mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !x))))) = 0 \<and>
           ch_id_queuing conf (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
        ch_spec B (port_channel conf (pt (locals_' x1 !x))) y1))"
 then have a7':"(\<forall>i'. (i'\<noteq>x \<longrightarrow>  evnt ((locals_' x1)!i') = evnt ((locals_' y1)!i') \<and>
                  pt ((locals_' x1)!i') = pt ((locals_' y1)!i') \<and>                  
                  aux_msg ((locals_' x1)!i') = aux_msg ((locals_' y1)!i')))"
   by auto
  
 {fix ch
  have "(mut (the (chans (communication_' x1) ch)) = 0 \<and> ch_id_queuing conf ch \<longrightarrow> ch_spec B ch x1) \<longrightarrow> 
        (mut (the (chans (communication_' y1) ch)) = 0 \<and> ch_id_queuing conf ch \<longrightarrow> ch_spec B ch y1)"
  proof (cases "ch = port_channel conf (pt (locals_' x1 ! x))")
    case True thus ?thesis using a10 a9 by fastforce
  next
    case False 
    { 
     assume 
       ch: "(mut (the (chans (communication_' x1) ch)) = 0 \<and> ch_id_queuing conf ch \<longrightarrow> ch_spec B ch x1)" 
     then have quch_eq:"chans (communication_' x1) ch = 
                        chans (communication_' y1) ch"
       using False a8 by auto
     have "(mut (the (chans (communication_' y1) ch)) = 0 \<and> ch_id_queuing conf ch \<longrightarrow> ch_spec B ch y1)"      
       using channel_spec_not_ch_id[OF ch quch_eq  False _ a7' a1 a9]   by auto
   } thus ?thesis by auto
  qed
 } thus ?thesis by auto
qed



lemma Guar_in_Rely_i:
"i < n \<Longrightarrow> 
 x < n \<Longrightarrow> x \<noteq> i \<Longrightarrow>
 (a::(vars, 'a) xstate, b::(vars, 'a) xstate) \<in> Guarantee B x \<Longrightarrow> 
 (a, b) \<in> Rely B i"
proof-
  assume a0:"i<n" and
         a1:"x<n" and
         a2:"x\<noteq>i" and
         a3:"(a,b) \<in> Guarantee B x"
 then obtain x1 y1 where
 a3a:"a = Normal x1" and
 a3b:"b = Normal y1" and
  a30:"length (locals_' x1) = length (locals_' y1)" and   
  a3':"evnt (locals_' x1 !x) = evnt (locals_' y1 !x) \<and> 
       pt (locals_' x1 !x) =  pt (locals_' y1 !x) \<and>
       state_conf conf x1 = state_conf conf y1" and
  a3c: "(\<forall>j. (j\<noteq>x) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j)" and 
  a3'':"((evnt ((locals_' x1)!x) = Send_Message_Q \<or> 
        evnt ((locals_' x1)!x) = Receive_Message_Q \<or>
        evnt ((locals_' x1)!x) = Clear_Message_Q) \<longrightarrow>
          (x1,y1)\<in> Guarantee_Send_Receive' B x)"
   unfolding Guarantee_def by fastforce
  then have a3'':"(x1,y1)\<in> Guarantee_Send_Receive' B x"
  using Evnt.exhaust unfolding Guarantee_Send_Receive'_def by auto
  then have 
   a3''0:"\<forall>ch. ch \<noteq> port_channel conf (pt (locals_' x1 ! x)) \<longrightarrow> 
         chans (communication_' x1) ch = chans (communication_' y1) ch" and
   a3''1:"(mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 ! x))))) = 0 \<and>
           ch_id_queuing conf (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
              ch_spec B (port_channel conf (pt (locals_' x1 ! x))) x1) \<longrightarrow>
          mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 ! x))))) = 0  \<and>
           ch_id_queuing conf (port_channel conf (pt (locals_' x1 !x))) \<longrightarrow>
          ch_spec B (port_channel conf (pt (locals_' x1 ! x))) y1 "
  unfolding Guarantee_Send_Receive'_def by auto
 have "(locals_' x1)!i = (locals_' y1)!i \<and> 
            length (locals_' x1) = length (locals_' y1) \<and> 
            (\<forall>j.  (evnt (locals_' x1 !j) = evnt (locals_' y1 !j)) \<and>
                   (pt (locals_' x1 !j) = pt (locals_' y1 !j))) \<and>   
            state_conf conf x1 = state_conf conf y1"  
   using Guar_in_Rely_i1[OF a0 a1 a2 a3a a3b ] a3' a3c a30 by fastforce
 moreover have " ports (communication_' x1) = ports (communication_' y1) \<and>
           {ch. chans (communication_' x1) ch = None} = 
             {ch. chans (communication_' y1) ch = None} \<and>
           {ch. \<exists>ch1. chans (communication_' x1) ch = Some ch1} = 
             {ch. \<exists>ch1. chans (communication_' y1) ch = Some ch1}"
  using a3'' unfolding Guarantee_Send_Receive'_def by auto
 moreover have 
    "(\<forall>ch_id.
      ((\<exists>ch. chans (communication_' x1) ch_id =  Some ch \<and> chan_queuing ch) \<longrightarrow>
      (\<exists>ch. chans (communication_' y1) ch_id =  Some ch \<and> chan_queuing ch)))"
    using a3 a3' a3'' Guar_in_Rely_i4[OF a0 a1 a2 a3a a3b a3c] 
    unfolding Guarantee_Send_Receive'_def by auto
 moreover have 
  "(mut (the (chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))))) = i + 1 \<or> 
   mut (the (chans (communication_' y1) (port_channel conf (pt (locals_' x1 !i))))) = i + 1)  \<longrightarrow>
      chans (communication_' x1) (port_channel conf (pt (locals_' x1 !i))) =
      chans (communication_' y1) (port_channel conf (pt (locals_' x1 !i))) \<and>
      (\<forall>j. (j\<noteq>i \<and> (port_channel conf (pt (locals_' x1 !j))) = 
                   (port_channel conf (pt (locals_' x1 !i)))) \<longrightarrow> 
             (aux_msg (locals_' x1 !j)) =  (aux_msg (locals_' y1 !j)))"
   using Guar_in_Rely_i3[OF  a0 a1 a2 a3a a3b a3c] a3' a3'' 
   unfolding Guarantee_Send_Receive'_def by fastforce
 moreover have 
     "(\<forall>ch. (mut (the (chans (communication_' x1) ch)) = 0 \<and> ch_id_queuing conf ch \<longrightarrow> ch_spec B ch x1) \<longrightarrow> 
        (mut (the (chans (communication_' y1) ch)) = 0 \<and> ch_id_queuing conf ch \<longrightarrow> ch_spec B ch y1))"
   using Guar_in_Rely_i5[OF a30 a0 a1 a2 a3a a3b a3c a3''0 _ a3''1] a3'
   by auto
 moreover have
   "(\<forall>j.  (evnt (locals_' x1 !j) = evnt (locals_' y1 !j)) \<and>
          (pt (locals_' x1 !j) = pt (locals_' y1 !j)))" using a3 a3' a0 a1 a2 a3c by metis
 ultimately show ?thesis
 using a3a a3b  unfolding Rely_def Rely_Send_Receive_def
 by fastforce    
qed

definition Rely_System
where 
"Rely_System \<equiv> {(x,y). (\<exists>x1 y1. x=Normal x1 \<and> y=Normal y1 \<and> 
                     locals_' x1 = locals_' y1 \<and> 
                     communication_' x1 = communication_' y1)}
"

lemma send_correct:
  "i < n \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
      (Send_Message_Q,i) sat [ab1 B \<inter> pre_variable i \<inter>
                          \<lbrace>evnt (\<acute>locals ! i) =
                         Send_Message_Q\<rbrace>, Rely B
          i, Guarantee  B i, Post_Arinc B,UNIV]"
apply (simp add:Guarantee_Send_Receive_eq_Guarantee )
apply (rule Call,(auto simp add: Norm_def pre_variable_def 
                                 body_send                                                                     
                                  send_q_message_i_def reflexive_Guarantee_Send 
                                  Int_assoc
                                 ))    
 apply  solve_sta_rec_send                
apply (rule If,(auto simp add: reflexive_Guarantee_Send))
  apply solve_sta_rec_send
 apply (rule Basic)
    apply (auto simp add: modify_ret_n_guarantee                             
                           Post_Arinc_def modify_ret_inv pre_variable_def)
  apply solve_sta_rec_send+                  
apply (rule Seq[where q="Invariant B \<inter>
                                    (\<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace>) \<inter>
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
                        Post_Arinc_def modify_ret_inv pre_variable_def ))  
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
apply (rule Seq[where q="Invariant B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace> \<inter>
               \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
               \<lbrace>channel_get_messages (the (chans \<acute>communication  (port_channel conf (pt (\<acute>locals ! i))))) =
          B (port_channel conf (pt (\<acute>locals ! i))) + channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals -
          (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals + 
           channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) +
            {#msg (\<acute>locals ! i)#} \<and>
          (channel_received_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals + 
           channel_cleared_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals) \<subseteq>#
            B (port_channel conf (pt (\<acute>locals ! i))) +
              channel_sent_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (channel_get_messages ((the (chans \<acute>communication  (port_channel conf (pt (\<acute>locals ! i)))))))
          \<le> channel_size (get_channel conf (port_channel conf (pt (\<acute>locals ! i))))\<rbrace>"], 
             (auto simp add: reflexive_Guarantee_Send))           
   apply  solve_sta_rec_send+     
 apply (rule Basic)
    sorry (*apply  solve_sta_rec_send+
  apply (auto simp add: modify_que_send_guarantee)[1]      
 using modify_que_post apply auto[1]      
apply (rule Basic) 
   apply  solve_sta_rec_send+
 apply(auto simp add: modify_aux_msg_guarantee)[1]
by (blast dest: modify_aux_msg_send_post)*)


lemma receive_correct:"i < n \<Longrightarrow>
         \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                       (Receive_Message_Q,i) sat [ab1 B \<inter> pre_variable i \<inter>
                                - \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace> \<inter>
                                \<lbrace>evnt (\<acute>locals ! i) =
                                 Receive_Message_Q\<rbrace>, Rely B
             i, Guarantee B i, Post_Arinc B,UNIV]"
apply (simp add:Guarantee_Send_Receive_eq_Guarantee )
apply (simp add:  Post_Arinc_def pre_variable_def)
apply (rule Call,(auto simp add: Norm_def pre_variable_def body_receive
                                    receive_q_message_i_def reflexive_Guarantee_Send Int_assoc))
 apply solve_sta_rec_send
apply (rule If,(auto simp add:reflexive_Guarantee_Send))
  apply solve_sta_rec_send
 apply (rule Basic,(auto simp add:
                        modify_ret_msg_guarantee 
                        sta_invariant_rely_send 
                        Post_Arinc_def modify_ret_msg_inv pre_variable_def))   
 apply solve_sta_rec_send
 apply (rule Seq[where q="Invariant B \<inter>
                            (\<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
                            - \<lbrace>p_destination conf (pt (\<acute>locals ! i)) \<longrightarrow>
                               p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow>
                               comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                              \<not> port_in_part conf (schedule (\<acute>locals ! i))
                                           (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                             \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = (Suc i)\<rbrace> \<inter>
                             {x.  ch_spec B (port_channel conf (pt ((locals_' x) ! i))) x}"])
    apply(auto simp add: reflexive_Guarantee_Send)     
   apply solve_sta_rec_send+       
 apply (rule Await)
    apply solve_sta_rec_send+            
 apply vcg                 
 apply (auto simp add:comm_ex_port_id_def current_def  
                          modify_mutex_send_guarantee 
                             modify_mut_inv modify_mutex_ch_spec port_get_set_mutex)[1]
 apply (auto simp add: port_set_mutex_def Let_def )[1]
apply (rule If, auto simp add: reflexive_Guarantee_Send) 
  apply solve_sta_rec_send
 apply (rule Seq[where q="(ab1 B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                                     \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                                     \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
                                     {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x})"], 
                  (auto simp add: reflexive_Guarantee_Send))
    apply solve_sta_rec_send+
  apply (rule Basic)
     apply solve_sta_rec_send+
   apply (auto simp add: modify_ret_msg_guarantee)[1]         
  using modify_ret_msg_inv_ch_spec apply auto[1]           
 apply (rule Basic, auto simp add: modify_mut_zero_inv modify_mutex_zero_send_guarantee)             
  apply solve_sta_rec_send+
apply (rule Seq[where q="Invariant B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
                                \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) =
                                 Suc i\<rbrace> \<inter>
                                {x. ch_spec B (port_channel conf (pt (locals_' x ! i)))
                                     x}"], (auto simp add: reflexive_Guarantee_Send))       
   apply solve_sta_rec_send+
 prefer 2 
 apply (rule Basic, auto simp add: modify_mut_zero_inv modify_mutex_zero_send_guarantee)           
  apply solve_sta_rec_send+
   apply (rule Seq[where q="Invariant B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                   \<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace> \<inter>
               \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
               \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter> 
             {x. channel_get_messages (the (chans (communication_' x)  (port_channel conf (pt (locals_' x ! i))))) = 
            (B (port_channel conf (pt ((locals_' x)!i))) + channel_sent_messages conf (port_channel conf (pt ((locals_' x)!i)))  (locals_' x)) -
                (channel_received_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x) +
                 channel_cleared_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x)) - {# the (ret_msg ((locals_' x)!i)) #} \<and>
          (channel_received_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x) +
            channel_cleared_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x)) \<subseteq>#
             (B (port_channel conf (pt ((locals_' x)!i))) + channel_sent_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x)) \<and>
          (size (channel_get_messages ((the (chans (communication_' x)  (port_channel conf (pt (locals_' x ! i))))))) \<le> 
             channel_size (get_channel conf (port_channel conf (pt (locals_' x ! i)))))} \<inter>
               {x. \<exists>mess. mess \<in># B (port_channel conf (pt ((locals_' x)!i))) + channel_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x) Send_Message_Q -  
                          (channel_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x) Receive_Message_Q +
                           channel_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x) Clear_Message_Q) \<and>
                          ret_msg (locals_' x!i) = Some mess}"], (auto simp add: reflexive_Guarantee_Send))           
   apply solve_sta_rec_send+
 prefer 2    
 apply (rule Basic)
    sorry (*apply solve_sta_rec_send+
  apply (simp add:Guarantee_Send_Receive_def Guarantee_Send_Receive'_def Invariant_def 
        pre_length_locals_def port_get_mutex_def Let_def
        channel_get_mutex_def port_insert_message_def 
        channel_insert_message_def state_conf_def)
 using modify_aux_msg_rec_post apply auto[1]    
apply (rule Seq[where q="Invariant B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
                                           - \<lbrace>p_destination conf (pt (\<acute>locals ! i)) \<longrightarrow>
                                              comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                              p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow>
                                              \<not> port_in_part conf (schedule (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
                                           \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                                           {x. ch_spec B (port_channel conf (pt (locals_' x ! i))) x} \<inter>
                                           - \<lbrace>port_empty conf \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>\<exists>mess. mess \<in>#
                                              B (port_channel conf (pt (\<acute>locals ! i))) +
                                              channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                                               Send_Message_Q -
                                              (channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                                               Receive_Message_Q + 
                                               channel_messages conf (port_channel conf (pt (\<acute>locals ! i))) \<acute>locals
                                               Clear_Message_Q) \<and>
                                              ret_msg (\<acute>locals ! i) =
                                              Some mess\<rbrace>"], (auto simp add: reflexive_Guarantee_Send))
   apply solve_sta_rec_send+
 apply (rule Basic) 
    apply solve_sta_rec_send+ 
  apply (simp add:Guarantee_Send_Receive_def Invariant_def 
        pre_length_locals_def port_get_mutex_def Let_def
        channel_get_mutex_def Guarantee_Send_Receive'_def state_conf_def)
 using mod_ret_mes_in_que apply auto[1]        
apply (rule Basic) 
   apply solve_sta_rec_send+ 
 using remove_msg_guarantee apply blast
using remove_que_post by auto*)

lemma clear_correct:"i < n \<Longrightarrow>
         \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                       (Clear_Message_Q,i) sat [ab1 B \<inter> pre_variable i  \<inter>
                                \<lbrace>evnt (\<acute>locals ! i) =
                                 Clear_Message_Q\<rbrace>, Rely B
             i, Guarantee B i, Post_Arinc B,UNIV]"
apply (simp add:Guarantee_Send_Receive_eq_Guarantee )
apply (simp add:  Post_Arinc_def pre_variable_def)
apply (rule Call,(auto simp add: Norm_def pre_variable_def body_clear
                                    clear_q_message_i_def reflexive_Guarantee_Send Int_assoc))
 apply solve_sta_rec_send
apply (rule If,(auto simp add:reflexive_Guarantee_Send))
  apply solve_sta_rec_send
 apply (rule Basic,(auto simp add:
                        modify_ret_n_guarantee 
                        sta_invariant_rely_send 
                        Post_Arinc_def modify_ret_inv pre_variable_def))   
 apply solve_sta_rec_send   
apply (rule Seq[where q="Invariant B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
                                \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) =
                                 Suc i\<rbrace> \<inter>
                                {x. ch_spec B (port_channel conf (pt (locals_' x ! i)))
                                     x}"], (auto simp add: reflexive_Guarantee_Send))            
   apply solve_sta_rec_send+       
 prefer 2
 apply (rule Basic, auto simp add: modify_mut_zero_inv modify_mutex_zero_send_guarantee)
  apply solve_sta_rec_send+
apply (rule Seq[where q="Invariant B \<inter> \<lbrace>p_queuing conf (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                   \<lbrace>aux_msg (\<acute>locals ! i) = 
                      channel_get_messages (the (chans \<acute>communication (port_channel conf (pt (\<acute>locals ! i)))))\<rbrace> \<inter> 
                   \<lbrace>evnt (\<acute>locals ! i) = Clear_Message_Q\<rbrace> \<inter>
               \<lbrace>comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
               \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter> 
             {x. channel_get_messages (the (chans (communication_' x)  (port_channel conf (pt (locals_' x ! i))))) = 
            (B (port_channel conf (pt ((locals_' x)!i))) + channel_sent_messages conf (port_channel conf (pt ((locals_' x)!i)))  (locals_' x)) -
                (channel_received_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x) +
                 channel_cleared_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x)) +
                 channel_get_messages (the (chans (communication_' x) (port_channel conf (pt (locals_' x ! i))))) \<and>
          (channel_received_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x) +
            channel_cleared_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x)) \<subseteq>#
             (B (port_channel conf (pt ((locals_' x)!i))) + channel_sent_messages conf (port_channel conf (pt ((locals_' x)!i))) (locals_' x)) \<and>
          (size (channel_get_messages ((the (chans (communication_' x)  (port_channel conf (pt (locals_' x ! i))))))) \<le> 
             channel_size (get_channel conf (port_channel conf (pt (locals_' x ! i)))))}"], (auto simp add: reflexive_Guarantee_Send))
   apply solve_sta_rec_send+
 prefer 2
 apply (rule Basic)
    sorry (*apply solve_sta_rec_send+
   apply (simp add:Guarantee_Send_Receive_def Guarantee_Send_Receive'_def Invariant_def 
        pre_length_locals_def port_get_mutex_def Let_def
        channel_get_mutex_def port_clear_messages_def comm_ex_port_id_def
        channel_clear_messages_def  ch_id_queuing_def p_queuing_def  state_conf_def chan_queuing_def chan_sampling_def)
  apply (clarify, case_tac "data (the (chans (communication_' s)
                                (port_channel conf (pt (locals_' s ! i)))))", auto)[1]     
 apply (blast dest: mod_que_clear)
apply (rule Seq[where q="ab1 B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Clear_Message_Q\<rbrace>) \<inter>
                                      - \<lbrace>p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow>
                                         comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                         \<not> port_in_part conf (current (schedule (\<acute>locals ! i)))
                                             (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                             \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                             {x. ch_spec B (port_channel conf (pt (locals_' x ! i)))
                                     x}"], 
            (auto simp add: reflexive_Guarantee_Send))                     
   apply solve_sta_rec_send+
 prefer 2
 apply (rule Basic)
    apply solve_sta_rec_send+
  apply(auto simp add: modify_aux_msg_guarantee)[1]
 using  mod_aux_clear_post  apply blast
apply (rule Seq[where q="ab1 B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = {#}\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Clear_Message_Q\<rbrace>) \<inter>
                                      - \<lbrace>p_queuing conf (pt (\<acute>locals ! i)) \<longrightarrow>
                                         comm_ex_port_id \<acute>communication (pt (\<acute>locals ! i)) \<longrightarrow>
                                         \<not> port_in_part conf (current (schedule (\<acute>locals ! i)))
                                             (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                             \<lbrace>port_get_mutex conf \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                             {x. ch_spec B (port_channel conf (pt (locals_' x ! i)))
                                     x}"], 
            (auto simp add: reflexive_Guarantee_Send))
   apply solve_sta_rec_send+
 prefer 2
 apply (rule Basic)
    apply solve_sta_rec_send+
  apply(auto simp add: modify_ret_n_guarantee)[1]
 using modify_ret_inv_ch_spec apply auto[1]
   apply (auto simp add: Invariant_def pre_length_locals_def)[3]
apply (rule Await)
   apply solve_sta_rec_send+
apply vcg
apply (auto simp add:comm_ex_port_id_def   
                       modify_mutex_send_guarantee 
                       modify_mut_inv modify_mutex_ch_spec port_get_set_mutex )
by (auto simp add: port_set_mutex_def Let_def )*)

lemma execute:
   "i < n \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [ab1 B \<inter> pre_variable i, 
                                       Rely B i, 
                                       Guarantee B i, Post_Arinc B,UNIV]"   
unfolding execute_service_def  
apply (rule If, auto simp add: Sta_intro reflexive_Guarantee_Send')  
  apply solve_sta_rec_send  
 apply (simp add: send_correct)    
apply (rule If, auto simp add: reflexive_Guarantee_Send')   
  apply  solve_sta_rec_send
 apply (simp add:receive_correct) 
apply (rule If, auto simp add: reflexive_Guarantee_Send')
  apply  solve_sta_rec_send
 apply (rule Conseq, clarify,
           metis Post_Arinc_def lrghoare.Skip 
                 order_refl reflexive_Guarantee_Send' 
                 sta_invariant_rely_send)       
by (rule Conseq, clarify,metis Evnt.exhaust) 

lemma Send_Receive_Correct:
 "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
    (COBEGIN SCHEME [0 \<le> i < n]
      (execute_service i, pre_i B i,
      Rely B i, Guarantee B i,
      Post_Arinc B, \<lbrace> True \<rbrace>)
     COEND)
  SAT [Pre_Arinc B, Rely_System,
  \<lbrace> True \<rbrace>, Post_Arinc B, \<lbrace> True \<rbrace>]"
apply (subgoal_tac "n>0")
 apply (rule Parallel)              
      apply (auto simp add: Pre_def LocalRG_HoareDef.Rely_def Com_def Guar_def  Post_def Abr_def,
            (auto simp add: Rely_System_def Rely_def Rely_Send_Receive_def state_conf_def)[1],
            metis ch_spec_def)       
   apply (auto simp add: Guar_in_Rely_i Pre_Arinc_def pre_i_def execute)            
by ( simp add: same_local n_n)+
 
end
end