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
theory ArincMultiCoreServices
imports "../EmbSimpl/HeapList" "../ConCSimpl/XVcgCon" "../EmbSimpl/VcgSeq" Show_prop
        "~~/src/HOL/Library/Multiset" "~~/src/HOL/Eisbach/Eisbach"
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

typedecl part
typedecl sched
typedecl port
typedecl sampchannel
typedecl quechannel

subsection {* System State *}

subsubsection {* Partition Definition *}

subsubsection {* Communication Definition *}

text {* Port record: *}

text {* Mutex to control access to queue *}

type_synonym mutex = nat

text {* Channel record: *}
                   
record samp_c = smut:: mutex
                s_msg:: "Message option"

record queue_c = qmut:: mutex
                 que:: "Message multiset"

text {* Communication record: structure *}

record communication =   
  sampchannel :: "sampchannel \<Rightarrow> samp_c"    
  quechannel :: "quechannel \<Rightarrow> queue_c"
 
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
  pt::port
  msg::Message
  ret_n::nat
  ret_msg::"Message option"
  aux_msg:: "Message option"
  current :: "part"

subsubsection {* state *}

record vars =               
  communication_' :: "communication"  
  locals_' ::"locals list"

locale RelyGuarantee =
fixes n::"nat"
assumes n_n:"n>0"

record sys_conf = p2s :: "part \<Rightarrow> nat set"
                p2p :: "port \<Rightarrow> part"
                scsrc :: "sampchannel \<Rightarrow> port"
                scdests :: "sampchannel \<Rightarrow> port set"                                
                qcsrc :: "quechannel \<Rightarrow> port"
                qcdests :: "quechannel \<Rightarrow> port"
                qcsize :: "quechannel \<Rightarrow> max_buffer_size"

axiomatization conf::sys_conf 
  where surj_p2c: "\<forall>p. \<forall>c \<in> (p2s conf) p. c<n" and
        scdests_not_emp: "\<forall>sc. (scdests conf) sc \<noteq> {}" and
        port_disj: " range (scsrc conf) \<inter> (\<Union> range (scdests conf)) = {} \<and>
                     range (scsrc conf) \<inter> range (qcsrc conf) = {} \<and>
                     range (scsrc conf) \<inter> range (qcdests conf) = {} \<and>
                     (\<Union> range (scdests conf)) \<inter> range (qcsrc conf) = {} \<and>
                     (\<Union> range (scdests conf)) \<inter>  range (qcdests conf) = {} \<and>
                     range (qcsrc conf) \<inter> range (qcdests conf) = {}  
                    " and
        no_disconn_port: "\<forall>p. p\<in>range (scsrc conf) \<or> p\<in>\<Union> range (scdests conf) \<or>
                              p\<in>range (qcsrc conf) \<or> p\<in>range (qcdests conf)" and
        no_same_source: "inj (scsrc conf) \<and> inj (qcsrc conf)" and  
        no_same_dest: "inj (qcdests conf) \<and> (\<forall>ch1 ch2. ch1\<noteq>ch2 \<longrightarrow> 
                         ((scdests conf) ch1 \<inter> (scdests conf) ch2) = {}) " and        
        bij_p2p: "inj (p2p conf)"


(* record vars = "globals_d state" + 
  locals_' ::"locals list"*)

datatype Faults = No_F

section {* Utility Functions used for Event Specification *}

subsection {* Partition Functions *}

subsection {* Port  Functions *}

definition port_in_quechannel :: "port  \<Rightarrow> quechannel \<Rightarrow>bool"
where                           
"port_in_quechannel p c \<equiv>  p = qcsrc conf c \<or> p= qcdests conf c    
"

definition port_queuing :: "port  \<Rightarrow> bool"
where                           
"port_queuing p  \<equiv> \<exists>c.  port_in_quechannel p c    
"

lemma exist_only_one_quechannel: 
  "port_in_quechannel p c1 \<and> port_in_quechannel p c2 \<Longrightarrow>
   c1 = c2 "
unfolding port_in_quechannel_def
using port_disj no_same_source no_same_dest
by (metis (mono_tags, lifting) disjoint_iff_not_equal injD rangeI)

lemma exist_only_one_quechannel': 
  "port_in_quechannel p c1 \<Longrightarrow>
   port_in_quechannel p' c1 \<Longrightarrow>
   port_in_quechannel p = port_in_quechannel p'"
using exist_only_one_quechannel by blast

definition port_in_sampchannel :: "port  \<Rightarrow> sampchannel \<Rightarrow> bool"
where
"port_in_sampchannel p c \<equiv>  p = scsrc conf c \<or> p\<in> (scdests conf c)
"


definition port_sampling :: "port  \<Rightarrow> bool"
where
"port_sampling p \<equiv> \<exists>c. port_in_sampchannel p c
"

lemma exist_only_one_sampchannel: 
  "port_in_sampchannel p c1 \<and> port_in_sampchannel p c2 \<Longrightarrow>
   c1 = c2 "
unfolding port_in_sampchannel_def
using port_disj no_same_source no_same_dest
by (meson UnionI disjoint_iff_not_equal injD rangeI)

lemma no_p_sampling_queuing:"port_sampling p \<and> port_queuing p \<Longrightarrow> False" 
unfolding port_sampling_def port_queuing_def 
          port_in_quechannel_def port_in_sampchannel_def
using port_disj
by (metis (no_types, lifting) UnionI disjoint_iff_not_equal 
            rangeI)

lemma queport_no_sampport:"port_queuing p \<Longrightarrow> \<not> port_sampling p"
using no_p_sampling_queuing
by auto

lemma sampport_no_queport:"port_sampling p \<Longrightarrow> \<not> port_queuing p"
using no_p_sampling_queuing
by auto

lemma queuing_or_sampling_port:
 "port_sampling p \<or> port_queuing p"
unfolding port_sampling_def port_queuing_def 
          port_in_quechannel_def port_in_sampchannel_def
using no_disconn_port by auto

lemma sampport_all_channel_equall:
 "port_sampling p \<Longrightarrow>
  \<exists>c1. port_in_sampchannel p c1 \<and>
     (\<forall>c2. port_in_sampchannel p c2 \<longrightarrow> c1 = c2)"
using exist_only_one_sampchannel
unfolding port_in_sampchannel_def port_sampling_def
by fastforce

lemma queport_all_channel_equal:
 "port_queuing p \<Longrightarrow>
  \<exists>c1. port_in_quechannel p c1 \<and>
     (\<forall>c2. port_in_quechannel p c2 \<longrightarrow> c1 = c2)"
using exist_only_one_quechannel
unfolding port_in_quechannel_def port_queuing_def
by fastforce

lemma queport_exist_unique_channel:
 "port_queuing p \<Longrightarrow>
   \<exists>!c. port_in_quechannel p c"
using exist_only_one_quechannel
unfolding port_in_quechannel_def port_queuing_def
by fastforce

lemma sampport_exist_unique_channel:
 "port_sampling p \<Longrightarrow>
   \<exists>!c. port_in_sampchannel p c"
using exist_only_one_sampchannel
unfolding port_in_sampchannel_def port_sampling_def
by fastforce

lemma port_exist_unique_channel:
  "(\<exists>!c. port_in_quechannel p c) \<or> (\<exists>!c. port_in_sampchannel p c)"
using queuing_or_sampling_port 
      sampport_exist_unique_channel 
      queport_exist_unique_channel
by blast

definition port_dest :: "port  \<Rightarrow> bool"
where
"port_dest p \<equiv> (\<exists>c. p\<in>scdests conf c) \<or> (\<exists>c. p=qcdests conf c)
"

definition port_sour :: "port  \<Rightarrow> bool"
where
"port_sour p \<equiv> (\<exists>c. p=scsrc conf c) \<or> (\<exists>c. p=qcsrc conf c)
"


definition comm_ex_port_id::"port \<Rightarrow> bool"
where
"comm_ex_port_id p \<equiv> (\<exists>c. (scsrc conf c) = p \<or> p\<in>  (scdests conf c)) \<or>
                     (\<exists>c. (qcsrc conf c) = p \<or> (qcdests conf c) = p)
"

lemma exist_channel_port:
  "\<forall>p. comm_ex_port_id p"
  unfolding comm_ex_port_id_def
  using no_disconn_port
proof -
  { fix pp :: port
    have ff1: "\<forall>P f S. (P::port set) \<notin> f ` S \<or> (\<exists>s. f (s::sampchannel) = P \<and> s \<in> S)"
      by (metis imageE)
    have ff2: "\<forall>p f Q. (p::port) \<notin> f ` Q \<or> (\<exists>q. f (q::quechannel) = p \<and> q \<in> Q)"
      by blast
    have "\<forall>p f S. (p::port) \<notin> f ` S \<or> (\<exists>s. f (s::sampchannel) = p \<and> s \<in> S)"
      by blast
    then have "(\<exists>s. scsrc conf s = pp \<or> pp \<in> scdests conf s) \<or> (\<exists>q. qcsrc conf q = pp \<or> qcdests conf q = pp)"
      using ff2 ff1 by (metis (full_types) UnionE no_disconn_port) }
  then show "\<forall>p. (\<exists>s. scsrc conf s = p \<or> p \<in> scdests conf s) \<or> (\<exists>q. qcsrc conf q = p \<or> qcdests conf q = p)"
    by metis
qed
  

definition port_in_part::"part \<Rightarrow> port \<Rightarrow> bool"
where
"port_in_part p po \<equiv> p2p conf po = p
"

definition port_quechannel :: "port \<Rightarrow> quechannel"
where
"port_quechannel p \<equiv> THE c. port_in_quechannel p c"
      
lemma port_quechannel:"port_in_quechannel p ch \<Longrightarrow> port_quechannel p = ch"
unfolding port_quechannel_def 
using exist_only_one_quechannel 
by auto
                             
definition port_sampchannel :: "port \<Rightarrow> sampchannel"
where
"port_sampchannel p \<equiv> THE c. port_in_sampchannel p c"

lemma port_sampchannel:"port_in_sampchannel p ch \<Longrightarrow> port_sampchannel p = ch"
unfolding port_sampchannel_def 
using exist_only_one_sampchannel 
by auto

lemma port_queuing_channel:
"port_queuing p \<Longrightarrow> \<exists>!ch. port_in_quechannel p ch \<and> port_quechannel p = ch"
using queport_exist_unique_channel port_quechannel by blast

lemma port_sampling_channel:
"port_sampling p \<Longrightarrow> \<exists>!ch. port_in_sampchannel p ch \<and> port_sampchannel p = ch"
using sampport_exist_unique_channel port_sampchannel by blast

subsection {* Channel  Functions *}

definition sampchannel_get_source :: "sampchannel \<Rightarrow> port"
where
"sampchannel_get_source c \<equiv> scsrc conf c 
"

definition sampchannel_get_dest :: "sampchannel \<Rightarrow> port set"
where
"sampchannel_get_dest c \<equiv> scdests conf c
"

definition quechannel_get_source :: "quechannel \<Rightarrow> port"
where
"quechannel_get_source c \<equiv> qcsrc conf c 
"

definition quechannel_get_dest :: "quechannel \<Rightarrow> port"
where
"quechannel_get_dest c \<equiv> qcdests conf c 
"

definition quechannel_get_messages ::"queue_c \<Rightarrow> Message multiset"
where
"quechannel_get_messages ch \<equiv> que ch"


definition quechannel_remove_message :: "queue_c \<Rightarrow> Message \<Rightarrow> queue_c"
where
"quechannel_remove_message ch m\<equiv> ch\<lparr>que:= (que ch) - {#m#} \<rparr> 
"

definition quechannel_insert_message :: "queue_c \<Rightarrow> Message \<Rightarrow> queue_c"
where
"quechannel_insert_message ch m\<equiv> ch\<lparr>que:= (que ch) + {#m#} \<rparr>
"

definition quechannel_get_mutex ::"queue_c \<Rightarrow> mutex"
where
"quechannel_get_mutex ch \<equiv> qmut ch"

definition quechannel_set_mutex ::"queue_c \<Rightarrow> mutex \<Rightarrow> queue_c"
where
"quechannel_set_mutex ch m \<equiv> ch\<lparr>qmut:= m\<rparr> "


definition sampchannel_get_message ::"samp_c \<Rightarrow> Message option"
where
"sampchannel_get_message ch \<equiv> s_msg ch"

definition sampchannel_get_mutex ::"samp_c \<Rightarrow> mutex"
where
"sampchannel_get_mutex ch \<equiv> smut ch"

definition sampchannel_set_mutex ::"samp_c \<Rightarrow> mutex \<Rightarrow> samp_c"
where
"sampchannel_set_mutex ch m \<equiv> ch\<lparr>smut:=m\<rparr>"

definition sampchannel_remove_message :: "samp_c \<Rightarrow>  samp_c"
where
"sampchannel_remove_message ch \<equiv> ch\<lparr>s_msg:=None\<rparr>
"

definition sampchannel_remove_message_m :: "samp_c  \<Rightarrow> Message \<Rightarrow> samp_c"
where
"sampchannel_remove_message_m ch m \<equiv> 
   case s_msg ch of 
     None \<Rightarrow> ch
    |Some m' \<Rightarrow> 
     (if(m=m') then 
        sampchannel_remove_message ch
     else ch)   
"

definition sampchannel_set_message :: "samp_c \<Rightarrow>  Message \<Rightarrow> samp_c"
where
"sampchannel_set_message ch m\<equiv> ch\<lparr>s_msg:= (Some m)\<rparr>
"

definition quechannel_get_current_bufsize :: "queue_c \<Rightarrow>  buffer_size"
where   
  "quechannel_get_current_bufsize ch = size (quechannel_get_messages ch)"

definition sampchannel_get_current_bufsize :: "samp_c \<Rightarrow> buffer_size"
where   
  "sampchannel_get_current_bufsize ch \<equiv> 
     if (sampchannel_get_message ch) = None then 0 else 1"

definition quechannel_ports ::"quechannel \<Rightarrow> port set"
where "quechannel_ports ch \<equiv> {qcsrc conf ch, qcdests conf ch} "

definition sampchannel_ports ::"sampchannel \<Rightarrow> port set"
where "sampchannel_ports ch \<equiv> {scsrc conf ch} \<union> (scdests conf ch)"

definition quechannel_get_max_bufsize :: "quechannel \<Rightarrow> max_buffer_size"
where 
 "quechannel_get_max_bufsize ch \<equiv> (qcsize conf ch)" 

definition sampchannel_get_max_bufsize :: "sampchannel \<Rightarrow> max_buffer_size"
where 
 "sampchannel_get_max_bufsize ch \<equiv> 1"
       
definition quechannel_full :: "communication => quechannel  \<Rightarrow> bool"
where
"quechannel_full c ch \<equiv> 
   quechannel_get_max_bufsize ch = 
      quechannel_get_current_bufsize ((quechannel c) ch)
"

definition sampchannel_full :: "communication => sampchannel  \<Rightarrow> bool"
where
"sampchannel_full c ch \<equiv> 
   sampchannel_get_max_bufsize ch = 
     sampchannel_get_current_bufsize ((sampchannel c) ch)
"

definition quechannel_empty :: "communication \<Rightarrow> quechannel \<Rightarrow> bool"
where
"quechannel_empty c ch \<equiv>   
   quechannel_get_current_bufsize ((quechannel c) ch) = 0  
"

definition sampchannel_empty :: "communication \<Rightarrow> sampchannel \<Rightarrow> bool"
where
"sampchannel_empty c ch \<equiv>   
   sampchannel_get_current_bufsize ((sampchannel c) ch) = 0  
"

subsection {* Communication Functions *}

definition queport_get_mutex :: "communication  \<Rightarrow> port \<Rightarrow> mutex"
where
"queport_get_mutex c p  \<equiv> 
   let ch = port_quechannel p;
       ch_dat = (quechannel c) ch in            
       (quechannel_get_mutex ch_dat)        
"     

definition sampport_get_mutex :: "communication  \<Rightarrow> port \<Rightarrow> mutex"
where
"sampport_get_mutex c p  \<equiv> 
   let ch = port_sampchannel p;
       ch_dat = (sampchannel c) ch in            
       (sampchannel_get_mutex ch_dat)        
"                  

definition port_get_mutex :: "communication  \<Rightarrow> port \<Rightarrow> mutex"
where
"port_get_mutex com p  \<equiv>
   if port_queuing p then queport_get_mutex com p 
   else sampport_get_mutex com p 
"


definition queport_set_mutex :: "communication  \<Rightarrow> port \<Rightarrow> mutex \<Rightarrow> communication "
where
"queport_set_mutex c p m  \<equiv> 
   let ch = port_quechannel p;
       ch_dat = (quechannel c) ch in            
        c\<lparr> quechannel:= (quechannel c) (ch:= (quechannel_set_mutex ch_dat m)) \<rparr>
"                      

definition sampport_set_mutex :: "communication  \<Rightarrow> port \<Rightarrow> mutex \<Rightarrow> communication "
where
"sampport_set_mutex c p m  \<equiv> 
   let ch = port_sampchannel p;
       ch_dat = (sampchannel c) ch in            
       c\<lparr> sampchannel:= (sampchannel c) (ch:=  sampchannel_set_mutex ch_dat m) \<rparr>
"

definition port_set_mutex :: "communication  \<Rightarrow> port \<Rightarrow> mutex \<Rightarrow> communication "
where
"port_set_mutex com p m \<equiv>
   if port_queuing p then queport_set_mutex com p m
   else sampport_set_mutex com p m
"

definition queport_insert_messages :: "communication  \<Rightarrow> port \<Rightarrow> Message \<Rightarrow> communication "
where
"queport_insert_messages c p m  \<equiv> 
   let ch = port_quechannel p;
       ch_dat = (quechannel c) ch in            
        c\<lparr> quechannel:= (quechannel c) (ch:= (quechannel_insert_message ch_dat m)) \<rparr>
"                      

definition sampport_insert_messages :: "communication  \<Rightarrow> port \<Rightarrow> Message \<Rightarrow> communication "
where
"sampport_insert_messages c p m  \<equiv> 
   let ch = port_sampchannel p;
       ch_dat = (sampchannel c) ch in            
       c\<lparr> sampchannel:= (sampchannel c) (ch:=  sampchannel_set_message ch_dat m) \<rparr>
"

definition port_insert_message :: "communication  \<Rightarrow> port \<Rightarrow> Message \<Rightarrow> communication "
where
"port_insert_message com p m \<equiv>
   if port_queuing p then queport_insert_messages com p m
   else sampport_insert_messages com p m
"

definition queport_get_message :: "communication  \<Rightarrow> port \<Rightarrow> Message option"
where
"queport_get_message c p \<equiv> 
    let ch = port_quechannel p;
        ch_dat = (quechannel c) ch in             
        if quechannel_get_messages ch_dat = {#} then 
          None
        else Some (SOME m. m\<in>#  (quechannel_get_messages ch_dat))
"

definition sampport_get_message:: "communication  \<Rightarrow> port \<Rightarrow> Message option"
where
"sampport_get_message c p \<equiv> 
    let ch = port_sampchannel p; 
        ch_dat = (sampchannel c) ch in            
        sampchannel_get_message ch_dat
"

definition port_get_message:: "communication  \<Rightarrow> port \<Rightarrow> Message option"
where
"port_get_message c p \<equiv>
   if port_queuing p then queport_get_message c p 
   else sampport_get_message c p 
 "

definition queport_remove_message :: "communication  \<Rightarrow> port \<Rightarrow> Message \<Rightarrow> communication"
where
"queport_remove_message c p m \<equiv> 
    let ch = port_quechannel p;
        ch_dat = (quechannel c) ch in   
        c\<lparr> quechannel:= (quechannel c) (ch:= (quechannel_remove_message ch_dat m)) \<rparr>         
       
"

definition sampport_remove_message :: "communication  \<Rightarrow> port \<Rightarrow> Message \<Rightarrow> communication"
where
"sampport_remove_message c p m \<equiv>
   let ch = port_sampchannel p;
       ch_dat = (sampchannel c) ch in            
       c\<lparr> sampchannel:= (sampchannel c) (ch:=  sampchannel_remove_message_m ch_dat m) \<rparr>                 
"

definition port_remove_message ::"communication  \<Rightarrow> port \<Rightarrow> Message \<Rightarrow> communication"
where
"port_remove_message c p m \<equiv>
  if port_queuing p then queport_remove_message c p m
   else sampport_remove_message c p m
"

definition port_get_buffer :: "communication \<Rightarrow> port \<Rightarrow> Message multiset"
where
"port_get_buffer c p \<equiv>
    let ch = port_quechannel p;
        ch_dat = (quechannel c) ch in              
      quechannel_get_messages ch_dat
"

definition port_get_messages :: "communication \<Rightarrow> port \<Rightarrow> Message multiset"
where 
"port_get_messages c p \<equiv>
  if port_queuing p then port_get_buffer c p
   else 
     (case (sampport_get_message c p) of 
        None \<Rightarrow> {#}
       |Some m \<Rightarrow> {#m#}
     )
"


definition queport_full :: "communication \<Rightarrow> port \<Rightarrow> bool"
where
"queport_full c p \<equiv>
    let ch = port_quechannel p in       
       quechannel_full c ch
"

definition sampport_full :: "communication \<Rightarrow> port \<Rightarrow> bool"
where
"sampport_full c p \<equiv>
    let ch = port_sampchannel p in       
       sampchannel_full c ch
"

definition port_full ::"communication  \<Rightarrow> port \<Rightarrow>  bool"
where
"port_full c p  \<equiv>
  if port_queuing p then queport_full c p 
   else sampport_full c p 
"

definition queport_empty :: "communication \<Rightarrow> port \<Rightarrow> bool"
where
"queport_empty  c p \<equiv>
     let ch = port_quechannel p in       
       quechannel_empty c ch
"

definition sampport_empty :: "communication \<Rightarrow> port \<Rightarrow> bool"
where
"sampport_empty  c p \<equiv>
     let ch = port_sampchannel p in       
       sampchannel_empty c ch
"

definition port_empty ::"communication  \<Rightarrow> port \<Rightarrow>  bool"
where
"port_empty c p  \<equiv>
  if port_queuing p then queport_empty c p 
   else sampport_empty c p 
"

subsection {* Lemmas about removing messages *}

lemma queport_not_full_channel_not_full:
       "port_queuing p \<Longrightarrow>
       \<not> port_full c p \<Longrightarrow> 
         port_quechannel p = ch \<Longrightarrow>
       \<not> quechannel_full c ch
     "
unfolding port_full_def queport_full_def port_quechannel_def 
by auto

lemma sampport_not_full_channel_not_full:
       "port_sampling p \<Longrightarrow>
       \<not> port_full c p \<Longrightarrow> 
         port_sampchannel p = ch \<Longrightarrow>
       \<not> sampchannel_full c ch
     "
unfolding port_full_def sampport_full_def port_quechannel_def 
using sampport_no_queport
by auto 


lemma queuing_remove:
      "quechannel_get_messages (quechannel_remove_message ch m) =
         quechannel_get_messages ch - {# m #}"
unfolding quechannel_get_messages_def quechannel_remove_message_def
by auto

lemma queuing_port_buffer_remove:
  "port_queuing p \<Longrightarrow>
    port_get_buffer (port_remove_message c p m) p =
    port_get_buffer c p -{# m #}"
using queuing_remove
unfolding port_get_buffer_def port_remove_message_def 
         quechannel_get_messages_def port_in_quechannel_def port_quechannel_def
         queport_remove_message_def sampport_remove_message_def Let_def
 by auto
  

lemma queuing_port_remove:
  "port_queuing p \<Longrightarrow>
    port_get_messages (port_remove_message c p m) p =
    port_get_messages c p - {# m #}"
using queuing_port_buffer_remove
unfolding port_get_messages_def by auto

lemma sampling_port_remove:
  "port_sampling p \<Longrightarrow>
    port_get_messages (port_remove_message c p m) p =
    port_get_messages c p - {# m #}"
proof -
  assume a0:"port_sampling p"  
  obtain ch where "port_in_sampchannel p ch \<and> (\<forall>ch'. port_in_sampchannel p ch' \<longrightarrow> ch = ch')" 
    using a0 sampport_exist_unique_channel by fastforce
  then have ch:"port_sampchannel p = ch" unfolding port_sampchannel_def by auto
  also have not_que:"\<not>port_queuing p"
    using a0 no_p_sampling_queuing by blast
  ultimately show ?thesis   
    proof (cases "s_msg (sampchannel c ch)") 
      case None thus ?thesis
       using not_que ch unfolding port_get_messages_def port_remove_message_def 
             sampport_get_message_def sampchannel_get_message_def 
              sampchannel_remove_message_m_def sampport_remove_message_def port_in_sampchannel_def
       by auto
    next
      case (Some a) 
      thus ?thesis
        using not_que ch unfolding port_get_messages_def port_remove_message_def 
       sampport_get_message_def sampchannel_get_message_def sampchannel_remove_message_def
        sampchannel_remove_message_m_def sampport_remove_message_def port_in_sampchannel_def
        Let_def
      by (simp add: diff_single_trivial)      
    qed
qed

lemma port_remove:
 "port_get_messages (port_remove_message c p m) p =
    port_get_messages c p - {# m #}"
proof-
  have "port_sampling p \<or> port_queuing p"
    by (simp add: queuing_or_sampling_port) 
  thus ?thesis using sampling_port_remove queuing_port_remove by auto
qed

lemma que_not_port_empty_size_messages_not_zero:
"  port_queuing p \<Longrightarrow>
   \<not> port_empty com p \<Longrightarrow>        
     size (port_get_messages com p ) > 0
"
proof -
  assume a0: "port_queuing p" and
         a1: "\<not> port_empty com p"                   
  then obtain ch' 
  where "port_in_quechannel p ch' \<and> 
  (\<forall>ch''. port_in_quechannel p ch'' \<longrightarrow> ch' = ch'')" 
    using a0 queport_exist_unique_channel by fastforce  
  thus ?thesis using a0 a1 unfolding port_get_messages_def port_get_buffer_def 
   unfolding quechannel_get_messages_def port_empty_def queport_empty_def quechannel_empty_def
             quechannel_get_current_bufsize_def 
    by (simp add: nonempty_has_size)  
qed

lemma samp_not_port_empty_size_messages_not_zero:
"  port_sampling p \<Longrightarrow>
   \<not> port_empty com p \<Longrightarrow>        
     size (port_get_messages com p ) > 0
"
proof -
  assume a0: "port_sampling p" and
         a1: "\<not> port_empty com p"                   
  then obtain ch' where ch:"port_in_sampchannel p ch' \<and> (\<forall>ch''. port_in_sampchannel p ch'' \<longrightarrow> ch' = ch'') \<and> 
                         (port_sampchannel p) = ch'" 
    using a0 sampport_exist_unique_channel unfolding port_sampchannel_def by fastforce  
  also have no_que:"\<not> port_queuing p" using a0
    using no_p_sampling_queuing by auto 
  ultimately show ?thesis
  proof (cases "s_msg (sampchannel com ch')")
     case None then show ?thesis  using a0 a1 ch no_que
        unfolding  port_empty_def sampchannel_empty_def sampchannel_get_current_bufsize_def
              sampport_get_message_def port_get_messages_def sampport_empty_def 
              sampchannel_get_message_def by auto
  next 
     case (Some a) then show ?thesis    
       using a0 a1 ch no_que
       unfolding  port_empty_def sampchannel_empty_def sampchannel_get_current_bufsize_def
              sampport_get_message_def port_get_messages_def sampport_empty_def 
              sampchannel_get_message_def  by auto  
  qed      
qed

lemma not_port_empty_size_messages_not_zero:
" \<not> port_empty com p \<Longrightarrow>        
     size (port_get_messages com p ) > 0
"
using queuing_or_sampling_port samp_not_port_empty_size_messages_not_zero
  que_not_port_empty_size_messages_not_zero by fastforce

lemma not_port_empty_buffer_elem:
"\<not> port_empty com p \<Longrightarrow> 
    \<exists>x. x \<in># port_get_messages com p
" 
using not_port_empty_size_messages_not_zero
by (metis Suc_pred size_eq_Suc_imp_elem) 

lemma not_port_empty_get_some_message:
"\<not> port_empty p_id com \<Longrightarrow> 
  \<exists>m.  port_get_message p_id com = Some m
"
proof -
  assume "\<not> port_empty p_id com"
  then have f1: "0 < size (port_get_messages p_id com)"
    by (metis not_port_empty_size_messages_not_zero)  
  then have "port_get_message p_id com = None \<and> port_queuing com \<longrightarrow> 
             (\<exists>m. port_get_message p_id com = Some m)"
    using f1 port_get_buffer_def port_get_message_def port_get_messages_def queport_get_message_def 
    unfolding Let_def using nonempty_has_size by auto    
  then show ?thesis
    using f1 by (metis less_not_refl2 not_None_eq option.simps(4) port_get_message_def port_get_messages_def size_eq_0_iff_empty)
qed

lemma insert_message_inc_buf_size:        
"
 quechannel_get_current_bufsize (quechannel_insert_message ch m)
 = (quechannel_get_current_bufsize ch) + 1"
unfolding quechannel_get_current_bufsize_def quechannel_insert_message_def
          quechannel_get_messages_def
by auto

lemma insert_message_sampchannel:        
"
 sampchannel_get_current_bufsize (sampchannel_set_message ch m)
 = 1"
unfolding sampchannel_get_current_bufsize_def sampchannel_set_message_def      
          sampchannel_get_message_def    
by auto

lemma not_sampport_full_size:
" size (sampchannel_get_message (sampchannel_set_message ((sampchannel c) ch) m)) \<le>
   sampchannel_get_max_bufsize ch
 "
proof -     
   have "sampchannel_get_current_bufsize (sampchannel_set_message ((sampchannel c) ch) m) = 1"
     using insert_message_sampchannel  
     by auto   
   then show ?thesis 
     unfolding sampchannel_get_current_bufsize_def sampchannel_get_max_bufsize_def
   by (metis One_nat_def le_numeral_extra(4) option.exhaust option.size(4) zero_neq_one)
qed
 
lemma queuing_insert_message:
  "(quechannel_get_messages ch) + {# m #} = 
     quechannel_get_messages (quechannel_insert_message ch m)"
  unfolding quechannel_get_messages_def quechannel_insert_message_def
  by auto

lemma queuing_port_buffer_insert:
  "port_queuing p \<Longrightarrow>
    port_get_buffer (port_insert_message c p m) p =
    port_get_buffer c p +{# m #}"
using quechannel_get_messages_def queuing_insert_message
unfolding port_queuing_def port_get_buffer_def port_insert_message_def 
         quechannel_get_messages_def port_in_quechannel_def port_quechannel_def 
         queport_insert_messages_def Let_def
by auto

lemma queuing_port_insert:
  "port_queuing p \<Longrightarrow>
    port_get_messages (port_insert_message c p m) p =
    port_get_messages c p + {# m #}"
using queuing_port_buffer_insert
unfolding port_get_messages_def by auto

lemma sampling_port_insert:
  "port_sampling p \<Longrightarrow>
    port_get_messages (port_insert_message c p m) p =
    {# m #}"
proof -
  assume a0:"port_sampling p"  
  obtain ch where "port_in_sampchannel p ch \<and> (\<forall>ch'. port_in_sampchannel p ch' \<longrightarrow> ch = ch')" 
    using a0 sampport_exist_unique_channel by fastforce
  then have ch:"port_sampchannel p = ch" unfolding port_sampchannel_def by auto
  also have not_que:"\<not>port_queuing p"
    using a0 no_p_sampling_queuing by blast
  ultimately show ?thesis   
    proof (cases "s_msg (sampchannel c ch)") 
      case None thus ?thesis
       using not_que ch unfolding port_get_messages_def port_insert_message_def 
             sampport_get_message_def sampchannel_get_message_def 
              sampchannel_set_message_def  port_in_sampchannel_def sampport_insert_messages_def
       by auto
    next
      case (Some a) 
      thus ?thesis
        using not_que ch unfolding port_get_messages_def port_remove_message_def 
       sampport_get_message_def sampchannel_get_message_def 
        sampchannel_set_message_def sampport_insert_messages_def port_in_sampchannel_def      
        port_insert_message_def 
      by auto
    qed
qed

lemma port_insert:
 "port_queuing p \<and> 
   (port_get_messages (port_insert_message c p m) p =
      port_get_messages c p + {# m #}) \<or>
  port_sampling p \<and> (port_get_messages (port_insert_message c p m) p =
      {# m #}) "
proof-
  have "port_sampling p \<or> port_queuing p"
    by (simp add: queuing_or_sampling_port) 
  thus ?thesis using queuing_port_insert sampling_port_insert by auto
qed

lemma queuing_port_get_set_mutex:"
   port_queuing p \<Longrightarrow>  
   port_get_mutex (port_set_mutex c p i) p = i
"
unfolding quechannel_get_mutex_def quechannel_set_mutex_def 
          port_get_mutex_def port_set_mutex_def queport_get_mutex_def 
          queport_set_mutex_def Let_def
by auto

lemma sampling_port_get_set_mutex:"
   port_sampling p \<Longrightarrow>  
   port_get_mutex (port_set_mutex c p i) p = i
"
using sampport_no_queport
unfolding quechannel_get_mutex_def quechannel_set_mutex_def 
          port_get_mutex_def port_set_mutex_def sampport_get_mutex_def 
          sampport_set_mutex_def Let_def sampchannel_set_mutex_def
          sampchannel_get_mutex_def
by auto

lemma port_get_set_mutex:
"port_get_mutex (port_set_mutex c p i) p = i"
using queuing_port_get_set_mutex sampling_port_get_set_mutex queuing_or_sampling_port
by fastforce

subsection {* definition of communication w.r.t. locals *}                               
              
definition quechannel_message :: "quechannel \<Rightarrow> communication \<Rightarrow> locals \<Rightarrow> 
                                     (locals \<Rightarrow>  Message option ) \<Rightarrow> Message option"
where                                  
"quechannel_message ch c l f \<equiv> 
  if (port_quechannel (pt l)) = ch then f l
  else None                             
"

definition sampchannel_message :: "sampchannel \<Rightarrow> communication \<Rightarrow> locals \<Rightarrow> 
                                     (locals \<Rightarrow>  Message option ) \<Rightarrow> Message option"
where                                  
"sampchannel_message ch c l f \<equiv> 
  if (port_sampchannel (pt l)) = ch then f l
  else None                             
"

definition que_pred_ind :: "quechannel \<Rightarrow> locals list \<Rightarrow> 
                        Evnt \<Rightarrow> nat set \<Rightarrow> bool"
where
"que_pred_ind ch ls ev s \<equiv>
  \<forall>i\<in>s. (i<length ls) \<and> evnt (ls!i) = ev \<and>           
         port_in_quechannel (pt (ls!i)) ch \<and>
         (\<exists>m. (aux_msg (ls!i)) = Some m)
"
definition set_messages 
where
"set_messages ch ls ev \<equiv> 
   {i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
        port_in_quechannel (pt (ls!i)) ch \<and>
       (\<exists>m. (aux_msg (ls!i)) = Some m)}
"

lemma finite_set_msg: 
  "finite {i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
        port_in_quechannel (pt (ls!i)) ch \<and>
       (\<exists>m. (aux_msg (ls!i)) = Some m)}"  
  by auto

lemma set_messages_cond: 
  "que_pred_ind ch_id ls ev (set_messages ch_id ls ev)"
 unfolding set_messages_def que_pred_ind_def 
 by fastforce


definition channel_messages :: "quechannel  \<Rightarrow> locals list \<Rightarrow> 
                                     Evnt \<Rightarrow> Message multiset"
where
"channel_messages ch_id  ls ev \<equiv>     
  let set_m = set_messages ch_id ls ev in
      Finite_Set.fold (\<lambda>i ms. ms + {# the (aux_msg (ls!i)) #}) {#} set_m
"

interpretation com: 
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
qed
 

lemma eq_set_message:
     "(\<forall>i<length ls.  
            (port_in_quechannel (pt (ls!i)) ch_id \<longrightarrow> 
                 (aux_msg (ls'!i))= (aux_msg (ls!i)) \<and> 
                 (evnt (ls'!i))= (evnt (ls!i))) \<and>
            ((pt (ls'!i))= (pt (ls!i)))) \<and>
            length ls = length ls' \<Longrightarrow>
       set_messages ch_id  ls ev = set_messages ch_id  ls' ev" 
unfolding set_messages_def port_in_quechannel_def
by auto

lemma set_messages_i:"i\<in>set_messages ch_id  ls ev \<Longrightarrow> i<length ls"
unfolding set_messages_def
by auto

lemma same_channel_messages:
  "(\<forall>i<length ls.  
      (port_in_quechannel (pt (ls!i)) ch_id \<longrightarrow> 
           (aux_msg (ls'!i))= (aux_msg (ls!i)) \<and> 
           (evnt (ls'!i))= (evnt (ls!i))) \<and>
      ((pt (ls'!i))= (pt (ls!i)))) \<and>
      length ls = length ls' \<Longrightarrow> 
 (channel_messages ch_id  ls ev) = (channel_messages ch_id  ls' ev)" 
proof -
 assume a0: "(\<forall>i<length ls.  
               (port_in_quechannel (pt (ls!i)) ch_id \<longrightarrow> 
                 (aux_msg (ls'!i))= (aux_msg (ls!i)) \<and> 
                 (evnt (ls'!i))= (evnt (ls!i))) \<and>
               ((pt (ls'!i))= (pt (ls!i)))) \<and>
                length ls = length ls'"    
 have "Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} (set_messages ch_id ls' ev) =
    Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls' ! i))#}) {#} (set_messages ch_id ls' ev)" 
  using finite_set_msg set_messages_cond[of ch_id ls' ev] unfolding channel_messages_def
  unfolding set_messages_def
 proof (induct rule: finite_induct)
   case empty thus ?case by auto
 next
   case (insert a as) 
   then have a1:"Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} (insert a as) = 
               (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) a  
               (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} as)"
   using com.fold_insert by auto   
   from insert(4) have "que_pred_ind ch_id ls' ev as" 
        unfolding que_pred_ind_def by fastforce
   then have a2: "Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} as =
              Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls' ! i))#}) {#} as"
     using insert by auto 
   thus ?case using  a0 a1 a2  com.fold_insert insert unfolding que_pred_ind_def
   proof -
     assume a1: "\<forall>i\<in>insert a as. i < length ls' \<and> evnt (ls' ! i) = ev \<and> port_in_quechannel (pt (ls' ! i)) ch_id \<and> (\<exists>m. aux_msg (ls' ! i) = Some m)"
     { fix mm :: "Message multiset" and nn :: nat
       obtain mma :: "nat \<Rightarrow> Message" where
         ff1: "\<forall>n. n \<notin> insert a as \<or> n < length ls' \<and> evnt (ls' ! n) = ev \<and> port_in_quechannel (pt (ls' ! n)) ch_id \<and> aux_msg (ls' ! n) = Some (mma n)"
         using a1 by meson
       then have ff2: "a < length ls'"
         by blast
       have "port_in_quechannel (pt (ls' ! a)) ch_id"
         using ff1 by (metis insertCI)
    then have "Finite_Set.fold (\<lambda>n m. m + {#the (aux_msg (ls ! n))#}) {#} (insert a as) = Finite_Set.fold (\<lambda>n m. m + {#the (aux_msg (ls' ! n))#}) {#} (insert a as) \<or> mm + {#the (aux_msg (ls ! nn))#} = mm + {#the (aux_msg (ls' ! nn))#}"
   using ff2 by (metis (no_types) \<open>a \<notin> as\<close> \<open>finite as\<close> a0 a2 com.fold_insert) }
  then show ?thesis
    by presburger
  qed   
  qed
  also have "(set_messages ch_id ls ev) = (set_messages ch_id  ls' ev)"
    using a0 eq_set_message[of ls ch_id ls' ev] by auto
  ultimately show ?thesis unfolding channel_messages_def by auto
qed

lemma card_set_less_ls:
   "card (set_messages ch_id ls ev) \<le> length ls"
proof -  
  have "(set_messages ch_id ls ev) \<subseteq> 
        {i. i<length ls}"
  unfolding set_messages_def
  by auto
  moreover have "finite {i. i< length ls}" by auto
  ultimately have "card (set_messages ch_id ls ev) \<le> card {i. i<length ls}"  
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

 
lemma size_channel_messages_small_ls:
"size (channel_messages ch_id  ls ev) \<le> (length ls)"
unfolding channel_messages_def sorry(*
proof(simp)  
  note x = size_fold_f_card[OF finite_set_msg]  
  then show "size (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#}
            (set_messages ch_id ls ev)) \<le> length ls"
 using  card_set_less_ls[of ch_id ls ev] unfolding set_messages_def
 by metis
qed               *)

lemma in_channel_local: 
  "que_pred_ind ch ls ev (set_messages ch ls ev ) \<Longrightarrow>
   x \<in># channel_messages ch ls ev \<Longrightarrow>    
   \<exists>i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
        port_in_quechannel (pt (ls!i)) ch \<and>
       (aux_msg (ls!i)) = Some x "
unfolding channel_messages_def set_messages_def sorry (*
proof (simp)  
  assume a0:"x\<in>#Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#}
             {i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
                  port_in_quechannel (pt (ls!i)) ch \<and>
                 (\<exists>m. aux_msg (ls ! i) = Some m)}"
  assume a1: "que_pred_ind ch ls ev {i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
                  port_in_quechannel (pt (ls!i)) ch \<and>
                 (\<exists>m. aux_msg (ls ! i) = Some m)}"       
  {    
   have "\<exists>i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
              port_in_quechannel (pt (ls!i)) ch \<and>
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
                             port_in_quechannel (pt (ls!a)) ch \<and>               
               (aux_msg (ls!a)) = Some m" 
      using insert(4)
      unfolding que_pred_ind_def by auto    
      thus ?thesis using a0 by fastforce
    next
      assume a0:"x \<in># Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} as"
      from insert(4) have "que_pred_ind ch ls ev as" 
        unfolding que_pred_ind_def by fastforce  
      thus ?thesis using a0 insert(3) by fastforce
    qed     
  qed
  }
  then show ?thesis by auto
qed*)

lemma in_set_messages_in_channel: 
  "que_pred_ind ch_id  ls ev (set_messages ch_id ls ev ) \<Longrightarrow>
   i \<in> (set_messages ch_id ls ev ) \<Longrightarrow>
   the (aux_msg (ls!i)) \<in># channel_messages ch_id ls ev"
proof -
  assume a0:"que_pred_ind ch_id ls ev (set_messages ch_id ls ev )" and
         a1: "i \<in> (set_messages ch_id  ls ev)"
  show ?thesis
  using finite_set_msg a1 a0 unfolding set_messages_def channel_messages_def
    proof (induct rule:finite_induct)
      case empty thus ?case by auto
    next
      case (insert a as)        
      show ?case
      proof (cases "i=a")
        case True           
        thus ?thesis using True insert
        proof -
          have "\<And>m f ma N. (m::Message) \<in># add_mset m (Finite_Set.fold f ma (N::nat set))"
            by simp
          then show ?thesis
            by (metis (no_types) True add_mset_add_single com.fold_insert insert.hyps(1) insert.hyps(2))
        qed 
      next 
        case False
        then have "i\<in>as" using insert by fastforce
        also have "que_pred_ind ch_id ls ev as" 
          using insert unfolding que_pred_ind_def by blast
        ultimately show ?thesis
        proof -
          have f1: "\<And>m. the (aux_msg (ls ! i)) \<in># Finite_Set.fold (\<lambda>n m. m + {#the (aux_msg (ls ! n))#}) {#} as + m"
            using \<open>i \<in> as\<close> \<open>que_pred_ind ch_id ls ev as\<close> insert.hyps(3) by fastforce
          have "\<And>ls m N n. Finite_Set.fold (\<lambda>n m. m + {#the (aux_msg (ls ! n::locals))#}) m N + {#the (aux_msg (ls ! n))#} = Finite_Set.fold (\<lambda>n m. m + {#the (aux_msg (ls ! n))#}) m (insert n N) \<or> n \<in> N \<or> infinite N"
            by (metis com.fold_insert)
          then show ?thesis
            using f1 by (metis (no_types) insert.hyps(1) insert.hyps(2))
        qed
      qed
    qed
qed

definition channel_sent_messages :: "quechannel \<Rightarrow> locals list \<Rightarrow> Message multiset"
where                                      
"channel_sent_messages ch_id ls \<equiv> channel_messages ch_id  ls Send_Message_Q"
                                             
definition channel_received_messages :: "quechannel \<Rightarrow> locals list \<Rightarrow> Message multiset"
where
"channel_received_messages ch_id  ls \<equiv> channel_messages ch_id  ls Receive_Message_Q"


section {* Event Specification *}

subsection {* send queuing message param *}



definition send_q_message_i::"nat \<Rightarrow> (vars,string,Faults) com"
where
"send_q_message_i i \<equiv>
   (IF (\<not> (comm_ex_port_id  ((pt ((\<acute>locals)!i))))) \<or>
       (\<not> (port_queuing (pt (\<acute>locals!i)))) \<or>  
       (\<not> (port_sour (pt (\<acute>locals!i)))) \<or>
       (\<not> port_in_part (current (\<acute>locals!i)) (pt (\<acute>locals!i)))  
    THEN
        \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 0\<rparr>)]
   ELSE       
     (AWAIT (port_get_mutex \<acute>communication (pt ((\<acute>locals)!i)) = 0)
       (\<acute>communication :==\<^sub>s (port_set_mutex \<acute>communication (pt ((\<acute>locals)!i)) (i+1))));;
     IF port_full \<acute>communication (pt ((\<acute>locals)!i))  THEN          
       \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 1\<rparr>)];;
       \<acute>communication :== (port_set_mutex \<acute>communication (pt ((\<acute>locals)!i)) 0)
     ELSE
       \<acute>communication :== 
          port_insert_message \<acute>communication
            (pt (\<acute>locals!i)) (msg (\<acute>locals!i))  ;;
       \<acute>locals :== 
          \<acute>locals[i:=((\<acute>locals!i)
                       \<lparr>aux_msg := Some (msg (\<acute>locals!i))  \<rparr>)] ;;                  
       \<acute>communication :== (port_set_mutex \<acute>communication (pt ((\<acute>locals)!i)) 0);;
       \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 1\<rparr>)]
        
     FI
   FI)                   
"


subsection {* receive queuing message param *}

definition receive_q_message_i::"nat \<Rightarrow> (vars,string,Faults) com"
where
"receive_q_message_i i \<equiv>
    (IF (\<not> (comm_ex_port_id  ((pt ((\<acute>locals)!i))))) \<or>
       (\<not> (port_queuing (pt (\<acute>locals!i)))) \<or>  
       (\<not> (port_dest (pt (\<acute>locals!i)))) \<or>
       (\<not> port_in_part (current (\<acute>locals!i)) (pt (\<acute>locals!i)))
   THEN
        \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_msg := None\<rparr>)]
   ELSE       
     (AWAIT (port_get_mutex \<acute>communication (pt ((\<acute>locals)!i)) = 0)
        (\<acute>communication :==\<^sub>s (port_set_mutex \<acute>communication (pt ((\<acute>locals)!i)) (i+1))));;            
      IF port_empty \<acute>communication (pt ((\<acute>locals)!i))   THEN            
        \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_msg := None\<rparr>)];;
       \<acute>communication :== (port_set_mutex \<acute>communication (pt ((\<acute>locals)!i)) 0)
      ELSE 
        \<acute>locals :== 
          \<acute>locals[i:=((\<acute>locals!i)
                       \<lparr>ret_msg := port_get_message \<acute>communication (pt (\<acute>locals!i))  \<rparr>)] ;;          
        \<acute>communication :== 
            port_remove_message \<acute>communication (pt (\<acute>locals!i))  (the (ret_msg (\<acute>locals!i))) ;;
         \<acute>locals :== 
            \<acute>locals[i:=((\<acute>locals!i)
                       \<lparr>aux_msg := (ret_msg (\<acute>locals!i))  \<rparr>)];;
         \<acute>communication :== port_set_mutex \<acute>communication (pt ((\<acute>locals)!i)) 0
      FI
   FI)                   
"

subsection {* mapping from paraeterized event to list *}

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
"pre_variable i \<equiv> \<lbrace> aux_msg ((\<acute>locals)!i) =None \<rbrace>
"

definition pre_comm
where
"pre_comm \<equiv> \<lbrace>\<forall>ch. qmut ((quechannel \<acute>communication) ch) = 0 \<rbrace> \<inter>
            \<lbrace>\<forall>ch. smut ((sampchannel \<acute>communication) ch) = 0 \<rbrace>
"


definition ch_spec
where
"ch_spec B ch x \<equiv>
 quechannel_get_messages ((quechannel (communication_' x))  ch) = 
            (B ch + channel_sent_messages ch  (locals_' x)) -
                channel_received_messages ch  (locals_' x) \<and>
          (channel_received_messages ch  (locals_' x)) \<subseteq>#
             (B ch + channel_sent_messages ch  (locals_' x)) \<and>
          (size (quechannel_get_messages ((quechannel (communication_' x))  ch)) \<le> 
             quechannel_get_max_bufsize ch)"

definition channel_spec
where
"channel_spec B \<equiv>
  \<lbrace> \<forall>ch. qmut ((quechannel \<acute>communication) ch) = 0 \<longrightarrow>  
         quechannel_get_messages ((quechannel \<acute>communication)  ch) = 
            (B ch + channel_sent_messages ch  \<acute>locals) -
                channel_received_messages ch  \<acute>locals \<and>
          (channel_received_messages ch \<acute>locals) \<subseteq>#
             (B ch + channel_sent_messages ch  \<acute>locals) \<and>
          (size (quechannel_get_messages ((quechannel \<acute>communication)  ch)) \<le> 
             quechannel_get_max_bufsize ch) \<rbrace>
"

lemma channel_spec_intro:
 "\<forall>ch. qmut (quechannel (communication_' x) ch) = 0 \<longrightarrow> ch_spec B ch x \<Longrightarrow>
  x\<in>channel_spec B"
unfolding channel_spec_def ch_spec_def by blast

lemma channel_spec_dest1:
  "x\<in>channel_spec B \<Longrightarrow>
    qmut ((quechannel (communication_' x) ch)) = 0 \<longrightarrow>  
    ch_spec B ch x"
unfolding channel_spec_def ch_spec_def by blast

lemma channel_spec_dest2:
    "x\<in>channel_spec B \<Longrightarrow>
    qmut ((quechannel (communication_' x) ch)) = 0 \<Longrightarrow> 
    ch_spec B ch x"
unfolding channel_spec_def ch_spec_def by blast

lemma channel_spec_ch_spec:
  "channel_spec B = 
       {x. \<forall>ch. qmut ((quechannel (communication_' x) ch)) = 0 \<longrightarrow>  
                ch_spec B ch x }"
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
                                current ((locals_' x)!i) = current ((locals_' x')!i)))
   }
"

definition preserves_locals_constr'
where
"preserves_locals_constr'  \<equiv> 
    {(x,x',i). length (locals_' x) =  length (locals_' x') \<and>
               (\<forall>i'. evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                      pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>
                     (port_in_quechannel (pt ((locals_' x)!i')) = 
                      port_in_quechannel (pt ((locals_' x)!i))  \<longrightarrow> 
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
         (port_in_quechannel (pt ((locals_' x)!i')) = 
          port_in_quechannel (pt ((locals_' x)!i))  \<longrightarrow> 
           aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')))
  "
unfolding preserves_locals_constr'_def by auto

lemma preserves_locals'_D3:
  "(x,x',i)\<in> preserves_locals_constr' \<Longrightarrow> 
      (port_in_quechannel (pt ((locals_' x)!i')) = 
      port_in_quechannel (pt ((locals_' x)!i))  \<longrightarrow> 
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
     current ((locals_' x)!i) = current ((locals_' x')!i)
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
                                current ((locals_' x)!i) = current ((locals_' x')!i)))
                               "
  unfolding preserves_locals_constr_def by auto
  then have l:"length (locals_' x') =  length (locals_' x)" by auto
  have "(\<forall>i'. (i\<noteq>i' \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                         pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                         
                         aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')) \<and>
               (i=i' \<longrightarrow> evnt ((locals_' x')!i) = evnt ((locals_' x)!i) \<and>
                         pt ((locals_' x')!i) = pt ((locals_' x)!i) \<and>
                         current ((locals_' x)!i) = current ((locals_' x')!i)))"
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
   {(x,x',ch). (\<forall>ch'. ch\<noteq>ch' \<longrightarrow> (quechannel (communication_' x) ch') = 
                                  (quechannel (communication_' x') ch'))}
"

lemma preserv_comm_sim_a1: "(x,x',ch) \<in> preserves_comm_constr \<Longrightarrow>
       (x',x,ch) \<in> preserves_comm_constr"
proof -
  {
   assume a0:"(x,x',ch) \<in> preserves_comm_constr" 
   then have channels:
   "(\<forall>ch'. (ch\<noteq>ch'\<longrightarrow> (quechannel (communication_' x)) ch' =  (quechannel (communication_' x')) ch'))"
     using a0 unfolding preserves_comm_constr_def by auto  
    then show "(x',x,ch) \<in> preserves_comm_constr"
    unfolding preserves_comm_constr_def by fastforce    
  }
qed

lemma preserv_comm_sim:"(x',x,ch) \<in> preserves_comm_constr \<longleftrightarrow>
       (x,x',ch) \<in> preserves_comm_constr"
using preserv_comm_sim_a1
by metis 

lemma preserves_comm_D2:"
       (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>
       \<forall>ch_id'. ch_id\<noteq>ch_id' \<longrightarrow> (quechannel (communication_' x)) ch_id' =  
                                 (quechannel (communication_' x')) ch_id'"
unfolding preserves_comm_constr_def
by auto

text{* lemmas on modifying the auxiliar set of messages*}


lemma channel_messages_eq':
     "
     (x1,y1,i) \<in> preserves_locals_constr'  \<Longrightarrow>  
     port_in_quechannel (pt ((locals_' x1)!i)) ch \<Longrightarrow>  
     (channel_messages ch  (locals_' x1) ev) = 
       (channel_messages ch (locals_' y1) ev)"
proof-
  assume 
         a1: "(x1,y1,i) \<in> preserves_locals_constr'" and
         a2: "port_in_quechannel  (pt ((locals_' x1)!i)) ch"    
  have "(\<forall>i'. port_in_quechannel (pt ((locals_' x1)!i')) ch \<longrightarrow> 
           (aux_msg ((locals_' x1)!i'))= (aux_msg ((locals_' y1)!i')))"
     using preserves_locals'_D2[OF a1] a2 exist_only_one_quechannel' by auto   
  then have x:"(\<forall>i<length (locals_' x1).  
             (port_in_quechannel(pt ((locals_' x1)!i)) ch \<longrightarrow> 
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
     (channel_messages ch  (locals_' x1) ev) = 
       (channel_messages ch (locals_' y1) ev)"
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
   (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#} xs) = 
   (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x ! i))#}) {#} xs)"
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
    using com.fold_insert sorry
  qed
qed

lemma  add_channel_message_evnt:
  " i<length (locals_' x) \<Longrightarrow>
  evnt (locals_' x ! i) = op_type \<Longrightarrow>      
  port_queuing (pt (locals_' x ! i)) \<Longrightarrow>  
  ch = port_quechannel (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>  
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>                                 
      channel_messages ch  (locals_' x) op_type + {# mess #}  =
              channel_messages ch (locals_' x') op_type
"
proof -
assume a0:"i<length (locals_' x)" and  
       a1:"evnt (locals_' x ! i) = op_type" and
       a2: "port_queuing (pt (locals_' x ! i))" and      
       a3: "ch = port_quechannel (pt (locals_' x ! i))" and
       a4: "aux_msg (locals_' x ! i) = None" and       
       a5:  "(x,x',i) \<in> preserves_locals_constr" and
       a6: "aux_msg ((locals_' x')!i) = Some mess"           
  have other_locals_eq:"\<forall>i'. i'\<noteq>i \<longrightarrow> evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                    pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                    
                    aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')"
  using preserves_locals_D2[OF a5]  by fastforce    
  then have other_aux_msg_eq:"\<forall>i'. i'\<noteq>i \<longrightarrow>
                    aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')"
    by auto
  have i_not_set:"i\<notin>(set_messages ch  (locals_' x) op_type)" 
    unfolding set_messages_def using a4 by auto  
  have "channel_messages ch  (locals_' x) op_type + {# mess #} =
         channel_messages ch  (locals_' x') op_type"    
  proof -
    have finite:"finite (set_messages ch  (locals_' x) op_type)"
      unfolding set_messages_def using finite_set_msg by fastforce
    have "(set_messages ch  (locals_' x') op_type) =
          (set_messages ch  (locals_' x) op_type) \<union> {i}"
    proof
      { fix i' 
        assume "i' \<in> set_messages ch  (locals_' x') op_type"
        then have i_set: "(i'<length (locals_' x')) \<and> evnt ((locals_' x')!i') = op_type \<and> 
                    port_in_quechannel (pt (locals_' x' ! i')) ch \<and>                     
                    (\<exists>m. (aux_msg ((locals_' x')!i')) = Some m)"
          unfolding set_messages_def by auto
        then have "i' \<in> set_messages ch  (locals_' x) op_type \<union> {i}"
        proof (cases "i'=i")
          case True thus ?thesis by auto            
        next
          case False 
            then have "i' < length (locals_' x)"
              using preserves_locals_D1[OF a5] i_set by auto             
            moreover have "evnt (locals_' x ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x ! i') = Some m)"
              using preserves_locals_D2[OF a5] i_set False by auto                           
            moreover have "port_in_quechannel (pt ((locals_' x)!i')) ch"
              by (simp add: False i_set other_locals_eq)                        
            ultimately show ?thesis 
             unfolding set_messages_def  
             by auto 
        qed         
      }thus  " set_messages ch  (locals_' x') op_type
             \<subseteq> set_messages ch  (locals_' x) op_type \<union> {i}"
      by auto
    next
      { fix i'
        assume i_in_messages:"i' \<in> set_messages ch  (locals_' x) op_type \<union> {i}"         
        then have "i' \<in> set_messages ch  (locals_' x') op_type"
        proof (cases "i'=i")
           case True 
           have aux_msg_eq:"\<forall>i\<in>(set_messages ch  (locals_' x) op_type).
             aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)"
             using other_locals_eq i_not_set by fastforce
           have eq_port_id_ch:"port_in_quechannel (pt (locals_' x' ! i')) ch"
             using a2 a3 a5 preserves_locals_D3 port_queuing_channel True by fastforce
           have "aux_msg ((locals_' x')!i') = Some mess" using a6 True by fastforce   
           have "evnt (locals_' x ! i') = evnt (locals_' x' ! i')"
              using preserves_locals_D3 a5 True by fastforce           
           then show i_set_mess_x':"i'\<in>(set_messages ch  (locals_' x') op_type)"             
            proof -
              have "i < length (locals_' x')"
                using True a0 preserves_locals_D1[OF a5] by auto
              then show ?thesis unfolding set_messages_def
                using True preserves_locals_D3[OF a5] 
                       a1 a4 a6 eq_port_id_ch by force
            qed                      
        next
           case False 
            then have i_set: "(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = op_type \<and> 
                    port_in_quechannel (pt (locals_' x ! i')) ch \<and>                     
                    (\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
            using i_in_messages unfolding set_messages_def by auto
            then have "i' < length (locals_' x')"
              using preserves_locals_D1[OF a5] i_set by auto             
            moreover have "evnt (locals_' x' ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x' ! i') = Some m)"
              using preserves_locals_D2[OF a5] i_set False by auto                           
            moreover have "port_in_quechannel (pt (locals_' x' ! i')) ch" 
              using False i_set other_locals_eq by auto  
            ultimately show ?thesis using i_set  
             unfolding set_messages_def  
             by force
        qed         
      }thus  "set_messages ch  (locals_' x) op_type \<union> {i}
             \<subseteq>  set_messages ch (locals_' x') op_type"
      by auto
    qed 
    then have "(set_messages ch  (locals_' x') op_type) =
               insert i  (set_messages ch  (locals_' x) op_type)"
     by fastforce
    then have 
       "(Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#}) 
          (set_messages ch  (locals_' x') op_type)=         
        (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#}) 
          (insert i  (set_messages ch (locals_' x) op_type))"
       by auto
    also have "(Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#}) 
          (insert i  (set_messages ch  (locals_' x) op_type)) = 
       (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#} 
             (set_messages ch (locals_' x) op_type))  
          + {#the (aux_msg ((locals_' x') ! i))#}" 
      using com.fold_insert finite i_not_set by auto
    also have "(Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#} 
             (set_messages ch  (locals_' x) op_type))  
          + {#the (aux_msg ((locals_' x') ! i))#} = 
           (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x ! i))#}) {#} 
             (set_messages ch  (locals_' x) op_type))  
          + {#the (aux_msg ((locals_' x') ! i))#}"   
    using eq_locals_eq_set[OF other_aux_msg_eq i_not_set finite] by auto   
    finally show ?thesis  
      unfolding  channel_messages_def
      using  a6 by auto      
    qed
   thus ?thesis by auto
qed

lemma  add_channel_message_not_evnt:
  "
  evnt (locals_' x ! i) = ev \<Longrightarrow>
  op_type \<noteq> ev \<Longrightarrow>    
  port_queuing (pt (locals_' x ! i)) \<Longrightarrow> 
  ch = port_quechannel  (pt (locals_' x ! i)) \<Longrightarrow>    
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>                                    
      channel_messages ch  (locals_' x) op_type =
      channel_messages ch (locals_' x') op_type  
"
proof -
assume       
       a1:"evnt (locals_' x ! i) = ev" and       
       a2: "port_queuing (pt (locals_' x ! i))" and
       a3: "ch = port_quechannel (pt (locals_' x ! i))" and
       a5:  " (x,x',i) \<in> preserves_locals_constr" and
       a6: "aux_msg ((locals_' x')!i) = Some mess" and
       a7: "op_type \<noteq> ev"
  
  have other_locals_eq:"\<forall>i'. i'\<noteq>i \<longrightarrow> evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                    pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                    
                    aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')"
  using preserves_locals_D2[OF a5]  by fastforce 
  have i_not_set:"i\<notin>(set_messages ch  (locals_' x) op_type)" 
    unfolding set_messages_def using a7 a1 by auto
  have p_channel_i_ch:"port_in_quechannel  (pt (locals_' x ! i)) ch" 
    using port_queuing_channel[OF a2] a3  by blast
  have "channel_messages ch (locals_' x) op_type =
        channel_messages ch  (locals_' x') op_type"    
  proof -
    have finite:"finite (set_messages ch  (locals_' x) op_type)"
      unfolding set_messages_def using finite_set_msg by fastforce
    have "(set_messages ch  (locals_' x') op_type) =
          (set_messages ch  (locals_' x) op_type)"
    proof
      { fix i'
        assume "i' \<in> set_messages ch  (locals_' x') op_type"
        then have i_set: "i' < length (locals_' x') \<and>
                          evnt (locals_' x' ! i') = op_type \<and>
                          port_in_quechannel (pt (locals_' x' ! i')) ch \<and> 
                         (\<exists>m. aux_msg (locals_' x' ! i') = Some m)"
          unfolding set_messages_def by auto
        then have "i' \<in> set_messages ch  (locals_' x) op_type"
        proof (cases "i'=i")
          case True thus ?thesis using i_set
            using Evnt.distinct(1) preserves_locals_D3 
                  a1 a5 a7 by fastforce            
        next
          case False 
            then have "i' < length (locals_' x)"
              using preserves_locals_D1[OF a5] i_set by auto             
            moreover have "evnt (locals_' x ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x ! i') = Some m)"
              using preserves_locals_D2[OF a5] i_set False by auto                                      
            moreover have "port_in_quechannel (pt ((locals_' x)!i')) ch" 
              using i_set False other_locals_eq by fastforce
            ultimately show ?thesis using i_set a7
             unfolding set_messages_def  
             by force 
        qed         
      }thus  " set_messages ch (locals_' x') op_type
             \<subseteq> set_messages ch(locals_' x) op_type"
      by auto
    next
      { fix i'
        assume i_in_messages:"i' \<in> set_messages ch  (locals_' x) op_type"         
        then have "i' \<in> set_messages ch  (locals_' x') op_type"
        proof (cases "i'=i")
           case True thus ?thesis
             using Evnt.distinct(1) a1 a7 i_in_messages que_pred_ind_def set_messages_cond 
              by auto  
        next
           case False 
            then have i_set: "(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = op_type \<and> 
                    port_in_quechannel (pt ((locals_' x)!i')) ch \<and>                     
                    (\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
            using i_in_messages unfolding set_messages_def by auto
            then have "i' < length (locals_' x')"
              using preserves_locals_D1[OF a5] i_set by auto             
            moreover have "evnt (locals_' x' ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x' ! i') = Some m)"
              using preserves_locals_D2[OF a5] i_set False by auto                          
            moreover have "port_in_quechannel (pt ((locals_' x')!i')) ch" 
              using False other_locals_eq i_set by fastforce                        
            ultimately show ?thesis using i_set a7
             unfolding set_messages_def  
             by force
        qed         
      }thus  "set_messages ch (locals_' x) op_type
             \<subseteq>  set_messages ch  (locals_' x') op_type"
      by auto
    qed 
    then have eq_set:"(set_messages ch  (locals_' x') op_type) =
               (set_messages ch (locals_' x) op_type)"
     by fastforce
    have not_i:"i\<notin> (set_messages ch  (locals_' x) op_type)" 
          unfolding set_messages_def using  preserves_locals_D3 a1 a5 a7 by force  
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
  ch' = port_quechannel (pt (locals_' x ! i)) \<Longrightarrow> 
  (\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                  pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                  
                  aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i'))) \<Longrightarrow>
   length (locals_' x) =  length (locals_' x') \<Longrightarrow>
   pt ((locals_' x)!i) = pt ((locals_' x')!i)  \<Longrightarrow>
       channel_messages ch  (locals_' x') ev =
       channel_messages ch (locals_' x) ev
  "
proof -
  assume              
         a1:"ch \<noteq> ch'" and
         a2:"ch' = port_quechannel (pt (locals_' x ! i))" and        
         a3:"(\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                  pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                  
                  aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')))" and
         a4:" length (locals_' x) =  length (locals_' x')" and
         a5:"pt ((locals_' x)!i) = pt ((locals_' x')!i)"
 
 have not_i:"i\<notin>set_messages ch (locals_' x) ev"
 proof
   assume set:"i\<in>set_messages ch  (locals_' x) ev"     
   have i_set:"(i<length (locals_' x)) \<and> evnt ((locals_' x)!i) = ev \<and> 
        port_in_quechannel (pt (locals_' x ! i)) ch \<and>
       (\<exists>m. (aux_msg ((locals_' x)!i)) = Some m)"
     using set unfolding set_messages_def by fastforce       
   then have "port_in_quechannel (pt (locals_' x ! i)) ch'"
      using  a2 a4 i_set port_quechannel by blast  
     then show "False" using i_set a1 exist_only_one_quechannel by blast
 qed
 have finite:"finite (set_messages ch (locals_' x) ev)"
      unfolding set_messages_def using finite_set_msg by fastforce
 have eq_set:"set_messages ch  (locals_' x') ev =
       set_messages ch (locals_' x) ev"
 proof
    {fix i'           
     assume set:"i'\<in>set_messages ch (locals_' x') ev"     
     have i_set:"(i'<length (locals_' x')) \<and> evnt ((locals_' x')!i') = ev \<and> 
        port_in_quechannel (pt ((locals_' x')!i')) ch \<and>         
       (\<exists>m. (aux_msg ((locals_' x')!i')) = Some m)"
     using set unfolding set_messages_def by auto      
     have not_eq:"i\<noteq>i'" 
     proof
       assume eq:"i=i'"
       then have "port_in_quechannel (pt (locals_' x ! i')) ch'"
         using a2 a5 eq i_set port_quechannel  by auto
       then have "port_in_quechannel (pt (locals_' x' ! i')) ch'"
         using eq a5 by auto
       then show "False" using i_set eq a1 port_quechannel by auto
     qed     
     moreover have "i'<length (locals_' x)" 
       using i_set a4 by auto
     moreover have "(\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
       using not_eq  a3 i_set by fastforce
     moreover have "evnt ((locals_' x)!i') = ev"
       using not_eq  a3 i_set by fastforce
     moreover have "port_in_quechannel (pt ((locals_' x)!i'))  ch"
       using  i_set a3 not_eq by auto            
     ultimately have "i'\<in>set_messages ch  (locals_' x) ev"
      unfolding set_messages_def by fastforce
    } 
    thus "set_messages ch (locals_' x') ev
          \<subseteq> set_messages ch (locals_' x) ev" by auto
 next
    {fix i'
     assume set:"i'\<in>set_messages ch (locals_' x) ev"     
     have i_set:"(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = ev \<and> 
        port_in_quechannel (pt ((locals_' x)!i'))  ch \<and> 
               (\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
     using set unfolding set_messages_def by auto
     have not_eq:"i\<noteq>i'" using not_i set by auto     
     then have same_pt:"pt (locals_' x' ! i') =pt (locals_' x ! i')"
       using i_set a3 
      by metis          
     moreover have "i'<length (locals_' x')" 
       using i_set a4 by fastforce   
     moreover have "(\<exists>m. (aux_msg ((locals_' x')!i')) = Some m)"
       using not_eq  a3 i_set by fastforce
     moreover have "evnt ((locals_' x')!i') = ev"
       using not_eq  a3 i_set by fastforce
     moreover have "port_in_quechannel (pt ((locals_' x')!i')) ch"       
       using not_eq  i_set  same_pt by auto        
     ultimately have "i'\<in>set_messages ch (locals_' x') ev"
      unfolding set_messages_def by fastforce  
    } 
    thus "set_messages ch (locals_' x) ev
          \<subseteq> set_messages ch (locals_' x') ev" by auto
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
 pre_length_locals  \<inter> (channel_spec B)
"

lemma ch_spec_eq:  
    "quechannel (communication_' x1) =quechannel(communication_' y1) \<Longrightarrow>
     (x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
     aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i) \<Longrightarrow>
     ch_spec B ch x1 \<Longrightarrow> ch_spec B ch y1"
proof -
  assume a0:"quechannel (communication_' x1) =quechannel(communication_' y1)" and
         a1:"(x1,y1,i) \<in> preserves_locals_constr" and
         a2:"aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i)" and
         a3:"ch_spec B ch x1"
   have 
     eq_channel_message1:"(channel_messages ch  (locals_' x1) Send_Message_Q) = 
       (channel_messages ch (locals_' y1) Send_Message_Q)" and
     eq_channel_message2:"(channel_messages ch  (locals_' x1) Receive_Message_Q) = 
       (channel_messages ch  (locals_' y1) Receive_Message_Q)"
     using channel_messages_eq[OF a1 a2] by auto
    thus ?thesis using a3 a0 unfolding ch_spec_def quechannel_get_messages_def
          channel_received_messages_def channel_sent_messages_def
       by auto
qed

lemma channel_spec_eq:  
    "quechannel (communication_' x1) =quechannel(communication_' y1) \<Longrightarrow>
     (x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
     aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i) \<Longrightarrow>
     x1\<in> channel_spec B \<Longrightarrow>
     y1\<in> channel_spec B"
proof -
assume a0:"quechannel (communication_' x1) =quechannel(communication_' y1)" and
       a1:"(x1,y1,i) \<in> preserves_locals_constr" and
       a2:"aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i)" and
       a3:"x1\<in> channel_spec B"
  then have "\<forall>ch. qmut ((quechannel (communication_' y1) ch)) = 0 \<longrightarrow>  
                  ch_spec B ch y1"
  proof -  
  {fix ch
   assume a0':"qmut ((quechannel (communication_' y1) ch)) = 0"
   then have qmut:"qmut ((quechannel (communication_' x1) ch)) = 0"
     using a0 by auto
   then have "ch_spec B ch x1" using channel_spec_dest2[OF a3 ] by auto   
   then have "ch_spec B ch y1" using ch_spec_eq[OF a0 a1 a2] by auto
  } thus ?thesis by auto qed
 thus ?thesis using channel_spec_intro by blast
qed

lemma Invariant_eq:  
    "quechannel (communication_' x1) =quechannel(communication_' y1) \<Longrightarrow>
     (x1,y1,i) \<in> preserves_locals_constr  \<Longrightarrow>
     aux_msg ((locals_' x1)!i) = aux_msg ((locals_' y1)!i) \<Longrightarrow>
     x1\<in> Invariant B \<Longrightarrow>
     y1\<in> Invariant B"
  using channel_spec_eq preserves_locals_D1 
  unfolding Invariant_def pre_length_locals_def
  by fastforce




lemma channel_not_queport_full_size:
" ch_spec B ch x \<Longrightarrow>    
  \<not> port_full (communication_' x) p  \<Longrightarrow>
  port_queuing p \<Longrightarrow>  
  ch = port_quechannel p \<Longrightarrow>
  size (quechannel_get_messages (quechannel_insert_message  (quechannel (communication_' x) ch) m) ) \<le>
   quechannel_get_max_bufsize ch
 "
proof -
assume
   a0: "ch_spec B ch x" and
   a1: "\<not> port_full (communication_' x) p " and   
   a2: "port_queuing p" and
   a3: "ch = port_quechannel p" 
   have not_channe_full:"\<not> quechannel_full (communication_' x) ch"
     using queport_not_full_channel_not_full[OF a2 a1] a3 by auto
   then have " quechannel_get_current_bufsize (quechannel_insert_message  (quechannel (communication_' x) ch) m)
                = (quechannel_get_current_bufsize (quechannel (communication_' x) ch)) + 1"
     using insert_message_inc_buf_size  
     by fastforce
   moreover have "\<not> (quechannel_get_max_bufsize ch = 
                      quechannel_get_current_bufsize  (quechannel (communication_' x) ch))"
     using not_channe_full unfolding quechannel_full_def  by auto
   moreover have "(size (quechannel_get_messages (quechannel (communication_' x) ch)) \<le> 
                   quechannel_get_max_bufsize ch)"
     using Int_Collect a0  unfolding ch_spec_def channel_spec_def
     by blast
   ultimately show ?thesis unfolding quechannel_get_current_bufsize_def
     by auto           
qed

lemma not_queport_full_size:
" x\<in> Invariant B \<Longrightarrow> 
   qmut (quechannel (communication_' x) ch) = 0 \<Longrightarrow>
  \<not> port_full (communication_' x) p  \<Longrightarrow>
  port_queuing p \<Longrightarrow>  
  ch = port_quechannel p \<Longrightarrow>
  size (quechannel_get_messages (quechannel_insert_message  (quechannel (communication_' x) ch) m) ) \<le>
   quechannel_get_max_bufsize ch
 "
proof -
assume
   a0: "x\<in>Invariant B" and
   a1: "\<not> port_full (communication_' x) p " and   
   a2: "port_queuing p" and
   a3: "ch = port_quechannel p" and 
   a4: "qmut (quechannel (communication_' x) ch) = 0"
   thus ?thesis using channel_not_queport_full_size 
     unfolding channel_spec_def Invariant_def ch_spec_def by blast
qed
text {*modification of non-relevant vars (communication and local\_constrains)
       preserves channel spec*}

lemma local_constr_channel_eq_comm_chan:
  "i< length (locals_' x) \<Longrightarrow> 
   x\<in> channel_spec B \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
   quechannel (communication_' x) =quechannel(communication_' x') \<Longrightarrow>           
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>
   x' \<in> channel_spec B"
using channel_spec_eq by blast

text {* modifying the mutex preserves ch_spec*}
lemma local_constr_eq_que_ch_spec:
  "i< length (locals_' x) \<Longrightarrow> 
   ch_spec B ch x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
    que ((quechannel (communication_' x) ch)) = 
     que ((quechannel (communication_' x') ch)) \<Longrightarrow>           
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>
   ch_spec B ch x'"
proof -  
  assume a0: "i<length (locals_' x)" and
         a1: "ch_spec B ch x" and 
         a2: "(x,x',i) \<in> preserves_locals_constr" and
         a3: "que ((quechannel (communication_' x) ch)) =
               que ((quechannel (communication_' x') ch))" and       
         a4: "aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)"
   have "\<forall>ev. channel_messages ch (locals_' x) ev = 
                  channel_messages ch (locals_' x') ev"        
    unfolding preserves_locals_constr_def
    using a2 channel_messages_eq a4 by blast
   then show ?thesis using a1 a3 unfolding ch_spec_def 
  by (metis  channel_received_messages_def 
         channel_sent_messages_def quechannel_get_messages_def)
qed

text {* modifying the mutex for qmut in queport (port locals_' x) 
       and not modifying aux_msg of those processes where 
       (port\_in\_quechannel (pt ((locals\_' x)!i')) = 
        port\_in\_quechannel (pt ((locals\_' x)!i)) 
        preserves ch_spec *}
lemma local_constr_eq_que_ch_spec':
  "i< length (locals_' x) \<Longrightarrow> 
   ch_spec B ch x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr' \<Longrightarrow>
    que ((quechannel (communication_' x) ch)) = 
     que ((quechannel (communication_' x') ch)) \<Longrightarrow>   
   port_in_quechannel (pt ((locals_' x)!i)) ch \<Longrightarrow>           
   ch_spec B ch x'"
proof -  
  assume a0: "i<length (locals_' x)" and
         a1: "ch_spec B ch x" and 
         a2: "(x,x',i) \<in> preserves_locals_constr'" and
         a3: "que ((quechannel (communication_' x) ch)) =
               que ((quechannel (communication_' x') ch))" and       
         a4: "port_in_quechannel (pt ((locals_' x)!i)) ch"
   have "\<forall>ev. channel_messages ch (locals_' x) ev = 
                  channel_messages ch (locals_' x') ev"        
    unfolding preserves_locals_constr_def
    using a2 channel_messages_eq' a4 unfolding port_queuing_def by blast
   then show ?thesis using a1 a3 unfolding ch_spec_def 
  by (metis  channel_received_messages_def 
         channel_sent_messages_def quechannel_get_messages_def)
qed

text {* modifying comm of ch=port\_quechannel (pt ((locals\_' x)!i)) 
       preserving locals const and comm constrains               
        preserves channel_spec of any channel different from  ch
      this helps to preserve the invariant when adding an element to the queue
     in ch and modifying the aux_msg proving that the event does not
      modify any ch'~= ch*}
lemma preserve_locals_comm_ch_spec_not_ch:
  "i< length (locals_' x) \<Longrightarrow> 
   x\<in> channel_spec B \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow> 
   (x,x',ch)\<in> preserves_comm_constr \<Longrightarrow> 
   ch = port_quechannel (pt ((locals_' x)!i)) \<Longrightarrow>
   \<forall>ch'. ch'\<noteq>ch \<longrightarrow> 
      (qmut ((quechannel (communication_' x') ch')) = 0 \<longrightarrow>
         ch_spec B ch' x')"
proof-
  assume
  a0: "i<length (locals_' x)" and
  a1: "x\<in> channel_spec B" and 
  a2: "(x,x',i) \<in> preserves_locals_constr" and        
  a3: "(x,x',ch)\<in> preserves_comm_constr" and
  a4: "ch = port_quechannel (pt ((locals_' x)!i))"
  {fix ch'    
   assume ass0:"ch'\<noteq>ch" and
          ass1:"qmut (quechannel (communication_' x') ch') = 0"  
   then have eq_mut:"qmut ((quechannel (communication_' x) ch')) = 
                qmut ((quechannel (communication_' x') ch'))"
     using preserves_comm_D2[OF a3] by auto
   have eq_que:"que (quechannel (communication_' x) ch') = 
         que (quechannel (communication_' x') ch')"
     using preserves_comm_D2[OF a3] ass0 by auto
   have "ch_spec B ch' x'" 
   proof (cases "qmut (quechannel (communication_' x) ch') = 0")
     case True 
       then have ch:"ch_spec B ch' x" using a1 unfolding channel_spec_def ch_spec_def by blast 
       show ?thesis 
       proof (cases "\<exists>i'. port_in_quechannel (pt ((locals_' x)!i')) ch' \<and> i'<length (locals_' x)")
         case True
         then obtain i' where por_i:"port_in_quechannel (pt ((locals_' x)!i')) ch'" and 
                              len: "i'<length (locals_' x)" by auto
         then have "\<forall>i''. port_in_quechannel (pt ((locals_' x)!i'')) = 
                         port_in_quechannel (pt ((locals_' x)!i')) \<longrightarrow>
                     i''\<noteq>i" using ass0  a4 port_quechannel by auto          
         then have i'_const:"(x,x',i') \<in> preserves_locals_constr'" using a2
            unfolding preserves_locals_constr'_def preserves_locals_constr_def by auto         
         then show ?thesis
           using ass0 local_constr_eq_que_ch_spec'[OF len ch i'_const _ por_i] 
                 preserves_comm_D2[OF a3] True by auto
       next 
         case False 
         then have ass:"\<forall>i'. i'<length (locals_' x) \<longrightarrow> \<not>port_in_quechannel (pt ((locals_' x)!i')) ch'"
           by auto         
         then have "set_messages ch' (locals_' x) Send_Message_Q ={}" 
           unfolding set_messages_def by blast
         also have "set_messages ch' (locals_' x) Receive_Message_Q ={}" using ass
           unfolding set_messages_def by blast
         ultimately have fin:"channel_sent_messages ch'  (locals_' x) = {#} \<and>
                          channel_received_messages ch'  (locals_' x) = {#}"                
           unfolding channel_sent_messages_def channel_received_messages_def channel_messages_def
           by auto
         have "length (locals_' x) = length (locals_' x')" 
           using a2 unfolding preserves_locals_constr_def by auto
         also have "\<forall>i. pt ((locals_' x)!i) = pt ((locals_' x')!i)"
           using a2 unfolding preserves_locals_constr_def by auto
         ultimately have 
            ass':"\<forall>i'. i'<length (locals_' x') \<longrightarrow> 
                   \<not>port_in_quechannel (pt ((locals_' x')!i')) ch'"
           using ass by fastforce 
         then have "set_messages ch' (locals_' x') Send_Message_Q ={}" 
           unfolding set_messages_def by blast
         also have "set_messages ch' (locals_' x') Receive_Message_Q ={}" using ass'
           unfolding set_messages_def by blast
         ultimately have fin':"channel_sent_messages ch'  (locals_' x') = {#} \<and>
                          channel_received_messages ch'  (locals_' x') = {#}"           
           unfolding channel_sent_messages_def channel_received_messages_def channel_messages_def
           by auto
         thus ?thesis using fin fin' ch eq_que unfolding ch_spec_def quechannel_get_messages_def
           by auto
       qed
   next
     case False thus ?thesis using eq_mut ass1 by auto
   qed       
  } thus ?thesis by auto 
qed

text {*setting the mutex with a value different than zero 
       preserves channel_spec*}
lemma local_constr_mut_to_i_chan_spec:
  "i< length (locals_' x) \<Longrightarrow> 
   x\<in> channel_spec B \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
    que ((quechannel (communication_' x) ch)) = 
     que ((quechannel (communication_' x') ch)) \<Longrightarrow> 
    qmut ((quechannel (communication_' x') ch)) \<noteq> 0 \<Longrightarrow> 
   (x,x',ch)\<in> preserves_comm_constr \<Longrightarrow>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>
    x'\<in> channel_spec B"
proof -  
  assume a0: "i<length (locals_' x)" and
         a1: "x\<in> channel_spec B" and 
         a2: "(x,x',i) \<in> preserves_locals_constr" and
         a3: "que ((quechannel (communication_' x) ch)) =
               que ((quechannel (communication_' x') ch))" and       
         a4: "(x,x',ch)\<in> preserves_comm_constr" and 
         a5: " qmut ((quechannel (communication_' x') ch)) \<noteq> 0" and
         a6: "aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)"   
  {fix ch'
   assume ass:"qmut (quechannel (communication_' x') ch') = 0"  
   have "ch_spec B ch' x'"
   proof (cases "ch'=ch")
     case True thus ?thesis using a5 ass by auto
   next
     case False 
     then have eq_mut:"qmut ((quechannel (communication_' x) ch')) = 
                qmut ((quechannel (communication_' x') ch'))"
       using preserves_comm_D2[OF a4] by auto
     show ?thesis proof (cases "qmut (quechannel (communication_' x) ch') = 0")
       case True 
         then have ch:"ch_spec B ch' x" using a1 unfolding channel_spec_def ch_spec_def by blast 
         show ?thesis 
           using False local_constr_eq_que_ch_spec[OF a0 ch a2 _ a6] preserves_comm_D2[OF a4] 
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
  "i< length (locals_' x) \<Longrightarrow> 
   x\<in> channel_spec B \<Longrightarrow> 
   ch_spec B ch x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
    que ((quechannel (communication_' x) ch)) = 
     que ((quechannel (communication_' x') ch)) \<Longrightarrow>    
   (x,x',ch)\<in> preserves_comm_constr \<Longrightarrow>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>
    x'\<in> channel_spec B"
proof -  
  assume a0: "i<length (locals_' x)" and
         a1: "x\<in> channel_spec B" and 
         a2: "(x,x',i) \<in> preserves_locals_constr" and
         a3: "que ((quechannel (communication_' x) ch)) =
               que ((quechannel (communication_' x') ch))" and       
         a4: "(x,x',ch)\<in> preserves_comm_constr" and 
         a5: "ch_spec B ch x" and
         a6: "aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)"   
  {fix ch'
   assume ass:"qmut (quechannel (communication_' x') ch') = 0"  
   have "ch_spec B ch' x'"
   proof (cases "ch'=ch")
     case True thus ?thesis 
      using local_constr_eq_que_ch_spec[OF a0 a5 a2 _ a6] a3 by auto
   next
     case False 
     then have eq_mut:"qmut ((quechannel (communication_' x) ch')) = 
                qmut ((quechannel (communication_' x') ch'))"
       using preserves_comm_D2[OF a4] by auto
     show ?thesis proof (cases "qmut (quechannel (communication_' x) ch') = 0")
       case True 
         then have ch:"ch_spec B ch' x" using a1 unfolding channel_spec_def ch_spec_def by blast 
         show ?thesis 
           using False local_constr_eq_que_ch_spec[OF a0 ch a2 _ a6] preserves_comm_D2[OF a4] 
           by auto
     next
       case False thus ?thesis using eq_mut ass by auto
     qed    
   qed
  } thus ?thesis unfolding channel_spec_def ch_spec_def by fastforce
qed

text {* modifying the queue when the mutex is not zero preserves channel\_spec*}
lemma modify_que_channel_spec:
  "i< length (locals_' x) \<Longrightarrow> 
   x\<in> channel_spec B \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>   
   qmut ((quechannel (communication_' x) ch)) \<noteq> 0 \<Longrightarrow>
   qmut ((quechannel (communication_' x) ch)) =  
     qmut ((quechannel (communication_' x') ch)) \<Longrightarrow>   
   (x,x',ch)\<in> preserves_comm_constr \<Longrightarrow>   
    ch = port_quechannel (pt ((locals_' x)!i)) \<Longrightarrow>
    x'\<in> channel_spec B"
proof-
 assume 
   a0:"i< length (locals_' x)" and
   a1:"x\<in> channel_spec B" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and
   a3:"qmut ((quechannel (communication_' x) ch)) \<noteq> 0" and
   a4:"qmut ((quechannel (communication_' x) ch)) =  
      qmut ((quechannel (communication_' x') ch))" and
   a5:"(x,x',ch)\<in> preserves_comm_constr" and
   a6:"ch = port_quechannel (pt ((locals_' x)!i)) "
 {
  fix ch1
  assume ass:"qmut ((quechannel (communication_' x')) ch1) = 0"
  have "ch_spec B ch1 x'"
  proof (cases "ch1=ch")
    case True thus ?thesis using a3 a4 ass by auto
  next
    case False
    thus ?thesis 
      using preserve_locals_comm_ch_spec_not_ch[OF a0 a1 a2 a5 a6]
            preserves_comm_D2[OF a5] ass by blast 
  qed
 } thus ?thesis unfolding channel_spec_def ch_spec_def by blast
qed

lemma modify_que_channel_ch_spec1:
  "i< length (locals_' x) \<Longrightarrow> 
   ch_spec B ch x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>      
   que ((quechannel (communication_' x) ch)) + {# msg ((locals_' x')!i) #} =  
   que ((quechannel (communication_' x') ch)) \<Longrightarrow>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>   
    ch = port_quechannel (pt ((locals_' x)!i)) \<Longrightarrow>
    \<not> port_full (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow>
    port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
   quechannel_get_messages ((quechannel (communication_' x'))  ch) = 
            (B ch + channel_sent_messages ch  (locals_' x')) -
                channel_received_messages ch (locals_' x') + {# msg ((locals_' x')!i) #} \<and>
          (channel_received_messages ch (locals_' x')) \<subseteq>#
             (B ch + channel_sent_messages ch (locals_' x')) \<and>
          (size (quechannel_get_messages ((quechannel  (communication_' x'))  ch)) \<le> 
             quechannel_get_max_bufsize ch)"
proof-        
 assume 
   a0:"i< length (locals_' x)" and
   a1:"ch_spec B ch x" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and  
   a5:"que ((quechannel (communication_' x) ch)) + {# msg ((locals_' x')!i) #} =  
      que ((quechannel (communication_' x') ch))" and
   a6: "aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)" and  
   a7:"ch = port_quechannel (pt ((locals_' x)!i)) " and
   a8:"\<not> port_full (communication_' x) (pt (locals_' x ! i))" and
   a9:"port_queuing (pt (locals_' x ! i))"
 then have "\<forall>ev. (channel_messages ch  (locals_' x) ev) = 
                 (channel_messages ch (locals_' x') ev)"
   using channel_messages_eq by auto
 thus ?thesis 
   using a0 a1 a2  a5 a6 a7 a8 a9
   unfolding quechannel_get_messages_def channel_sent_messages_def 
    channel_received_messages_def quechannel_get_max_bufsize_def
   by (metis RelyGuarantee.ch_spec_def RelyGuarantee_axioms 
          channel_not_queport_full_size channel_received_messages_def 
          channel_sent_messages_def quechannel_get_max_bufsize_def 
          quechannel_get_messages_def queuing_insert_message)   
qed

lemma modify_que_channel_ch_spec:
  "i< length (locals_' x) \<Longrightarrow> 
   msg ((locals_' x)!i) = msg ((locals_' x')!i) \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>   
   que ((quechannel (communication_' x) ch)) = 
       que ((quechannel (communication_' x') ch)) \<Longrightarrow>
   aux_msg ((locals_' x)!i) = None \<Longrightarrow>
   aux_msg ((locals_' x')!i) = Some (msg ((locals_' x')!i)) \<Longrightarrow>
   evnt ((locals_' x)!i) = Send_Message_Q \<Longrightarrow>
   (x,x',ch)\<in> preserves_comm_constr \<Longrightarrow>   
    ch = port_quechannel (pt ((locals_' x)!i)) \<Longrightarrow>    
    port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
    quechannel_get_messages ((quechannel (communication_' x))  ch) = 
            (B ch + channel_sent_messages ch  (locals_' x)) -
                channel_received_messages ch (locals_' x) + {# msg ((locals_' x)!i) #} \<and>
          (channel_received_messages ch (locals_' x)) \<subseteq>#
             (B ch + channel_sent_messages ch (locals_' x)) \<and>
          (size (quechannel_get_messages ((quechannel  (communication_' x))  ch)) \<le> 
             quechannel_get_max_bufsize ch) \<Longrightarrow>
   ch_spec B ch x'"
proof-        
 assume 
   a0:"i< length (locals_' x)" and   
   a1:"msg ((locals_' x)!i) = msg ((locals_' x')!i)" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and  
   a3:"que ((quechannel (communication_' x) ch)) = 
       que ((quechannel (communication_' x') ch))" and
   a4:"aux_msg ((locals_' x)!i) = None" and
   a5: "aux_msg ((locals_' x')!i) = Some (msg ((locals_' x')!i))" and
   a6: "evnt ((locals_' x)!i) = Send_Message_Q" and
   a7:"(x,x',ch)\<in> preserves_comm_constr" and
   a8:"ch = port_quechannel (pt ((locals_' x)!i)) " and   
   a9:"port_queuing (pt (locals_' x ! i))" and
   a10: "quechannel_get_messages ((quechannel (communication_' x))  ch) = 
            (B ch + channel_sent_messages ch  (locals_' x)) -
                channel_received_messages ch (locals_' x) + {# msg ((locals_' x)!i) #} \<and>
          (channel_received_messages ch (locals_' x)) \<subseteq>#
             (B ch + channel_sent_messages ch (locals_' x)) \<and>
          (size (quechannel_get_messages ((quechannel  (communication_' x))  ch)) \<le> 
             quechannel_get_max_bufsize ch)"
  then have send_aux:"(channel_messages ch  (locals_' x) Send_Message_Q + {# the (aux_msg ((locals_' x')!i)) #}) = 
                 (channel_messages ch (locals_' x') Send_Message_Q)"   
    using add_channel_message_evnt[OF a0 a6 a9 a8 a4 a2 a5] by fastforce
  also have rec_aux:"channel_messages ch  (locals_' x) Receive_Message_Q = 
              channel_messages ch (locals_' x') Receive_Message_Q"
    using add_channel_message_not_evnt[OF a6 _ a9 a8 a2 a5] by fastforce
  ultimately have "quechannel_get_messages ((quechannel (communication_' x'))  ch) = 
            (B ch + channel_sent_messages ch  (locals_' x')) -
                channel_received_messages ch (locals_' x')"
    using a10 a5 a1 unfolding channel_received_messages_def 
                channel_sent_messages_def multi_self_add_other_not_self 
                quechannel_get_messages_def
    by (metis a3 ab_semigroup_add_class.add_ac(1) option.sel subset_mset.diff_add_assoc2)     
  then show ?thesis 
    using a10 a3 send_aux rec_aux
    unfolding ch_spec_def channel_received_messages_def 
              channel_sent_messages_def quechannel_get_messages_def   
    by (metis   mset_subset_eq_add_left  subset_mset.order.trans union_assoc)     
qed

lemma read_que_channel_rec_ch_spec1:
  "i< length (locals_' x) \<Longrightarrow> 
   ch_spec B ch x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>    
   \<not> port_empty (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow>  
   ret_msg (locals_' x'!i) =  port_get_message (communication_' x) (pt (locals_' x!i)) \<Longrightarrow>
   que ((quechannel (communication_' x) ch)) =  
   que ((quechannel (communication_' x') ch)) \<Longrightarrow>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>   
    ch = port_quechannel (pt ((locals_' x)!i)) \<Longrightarrow>    
    port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
     \<exists>mess. ret_msg (locals_' x'!i) = Some mess \<and>
            mess \<in># que ((quechannel (communication_' x') ch))"
 unfolding port_get_message_def queport_get_message_def Let_def port_empty_def queport_empty_def 
          quechannel_empty_def quechannel_get_current_bufsize_def quechannel_get_messages_def 
 apply auto
by (metis multiset_nonemptyE someI_ex)


lemma modify_que_channel_rec_ch_spec1:
  "i< length (locals_' x) \<Longrightarrow> 
   ch_spec B ch x \<Longrightarrow> 
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>      
   mess \<in># que ((quechannel (communication_' x) ch)) \<Longrightarrow>
   que ((quechannel (communication_' x) ch)) - {# mess #} =  
   que ((quechannel (communication_' x') ch)) \<Longrightarrow>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<Longrightarrow>   
    ch = port_quechannel (pt ((locals_' x)!i)) \<Longrightarrow>    
    port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
   quechannel_get_messages ((quechannel (communication_' x'))  ch) = 
            (B ch + channel_sent_messages ch  (locals_' x')) -
                channel_received_messages ch (locals_' x') - {# mess #} \<and>
          (channel_received_messages ch (locals_' x')) \<subseteq>#
             (B ch + channel_sent_messages ch (locals_' x')) \<and>
          (size (quechannel_get_messages ((quechannel  (communication_' x'))  ch)) \<le> 
             quechannel_get_max_bufsize ch) \<and> 
          mess \<in># (B ch + (channel_sent_messages ch  (locals_' x')) - 
                                            (channel_received_messages ch (locals_' x')))"
proof-        
 assume 
   a0:"i< length (locals_' x)" and
   a1:"ch_spec B ch x" and
   a2:"(x,x',i) \<in> preserves_locals_constr" and  
   a5:"que ((quechannel (communication_' x) ch)) - {# mess #} =  
      que ((quechannel (communication_' x') ch))" and
   a6: "aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)" and  
   a7:"ch = port_quechannel (pt ((locals_' x)!i)) " and   
   a9:"port_queuing (pt (locals_' x ! i))" and
   a10:"mess \<in># que ((quechannel (communication_' x) ch))"
 then have evs:"\<forall>ev. (channel_messages ch  (locals_' x) ev) = 
                 (channel_messages ch (locals_' x') ev)"
   using channel_messages_eq by auto
 thus ?thesis 
   unfolding quechannel_get_messages_def channel_sent_messages_def 
    channel_received_messages_def quechannel_get_max_bufsize_def    
proof -
  have f1: "B ch + channel_messages ch (locals_' x') Send_Message_Q = 
            B (port_quechannel (pt (locals_' x ! i))) + 
              channel_sent_messages (port_quechannel (pt (locals_' x ! i))) (locals_' x)"
    using evs a7 channel_sent_messages_def by force
  have f2: "channel_messages ch (locals_' x') Receive_Message_Q = 
            channel_received_messages (port_quechannel (pt (locals_' x ! i))) (locals_' x)"
    using evs a7 channel_received_messages_def by fastforce
  then have "B ch + channel_messages ch (locals_' x') Send_Message_Q -  
               channel_messages ch (locals_' x') Receive_Message_Q = 
               quechannel_get_messages (quechannel (communication_' x) ch)"
    using f1 by (metis (no_types) RelyGuarantee.ch_spec_def RelyGuarantee_axioms a1 a7)
  then show "que (quechannel (communication_' x') ch) = 
             B ch + channel_messages ch (locals_' x') Send_Message_Q - 
               channel_messages ch (locals_' x') Receive_Message_Q - {# mess#} \<and> 
             channel_messages ch (locals_' x') Receive_Message_Q \<subseteq># 
               B ch + channel_messages ch (locals_' x') Send_Message_Q \<and> 
             size (que (quechannel (communication_' x') ch)) \<le> qcsize conf ch \<and> 
             mess \<in>#
               B ch + channel_messages ch (locals_' x') Send_Message_Q -  
                 channel_messages ch (locals_' x') Receive_Message_Q"
    using f2 f1  a1 a5 a7 a10
    by (metis (no_types) Multiset.diff_subset_eq_self RelyGuarantee.ch_spec_def RelyGuarantee_axioms 
        a1 a5 a7 le_trans quechannel_get_max_bufsize_def quechannel_get_messages_def size_mset_mono)
qed

qed

lemma modify_que_channel_rec_ch_spec:
  "i< length (locals_' x) \<Longrightarrow>    
   (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>   
   que ((quechannel (communication_' x) ch)) = 
       que ((quechannel (communication_' x') ch)) \<Longrightarrow>
   aux_msg ((locals_' x)!i) = None \<Longrightarrow>
   aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>
   evnt ((locals_' x)!i) = Receive_Message_Q \<Longrightarrow>
   (x,x',ch)\<in> preserves_comm_constr \<Longrightarrow>   
    ch = port_quechannel (pt ((locals_' x)!i)) \<Longrightarrow>    
    port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
    quechannel_get_messages ((quechannel (communication_' x))  ch) = 
            (B ch + channel_sent_messages ch  (locals_' x)) -
                channel_received_messages ch (locals_' x) - {# mess #} \<and>
          (channel_received_messages ch (locals_' x)) \<subseteq>#
             (B ch + channel_sent_messages ch (locals_' x)) \<and>
          (size (quechannel_get_messages ((quechannel  (communication_' x))  ch)) \<le> 
             quechannel_get_max_bufsize ch) \<and>
           mess \<in># B ch + channel_messages ch (locals_' x) Send_Message_Q -  
                 channel_messages ch (locals_' x) Receive_Message_Q \<Longrightarrow>
   ch_spec B ch x'"
proof-        
 assume 
   a0:"i< length (locals_' x)" and      
   a2:"(x,x',i) \<in> preserves_locals_constr" and  
   a3:"que ((quechannel (communication_' x) ch)) = 
       que ((quechannel (communication_' x') ch))" and
   a4:"aux_msg ((locals_' x)!i) = None" and
   a5: "aux_msg ((locals_' x')!i) = Some mess" and
   a6: "evnt ((locals_' x)!i) = Receive_Message_Q" and
   a7:"(x,x',ch)\<in> preserves_comm_constr" and
   a8:"ch = port_quechannel (pt ((locals_' x)!i)) " and   
   a9:"port_queuing (pt (locals_' x ! i))" and
   a10: "quechannel_get_messages ((quechannel (communication_' x))  ch) = 
            (B ch + channel_sent_messages ch  (locals_' x)) -
                channel_received_messages ch (locals_' x) - {# mess #} \<and>
          (channel_received_messages ch (locals_' x)) \<subseteq>#
             (B ch + channel_sent_messages ch (locals_' x)) \<and>
          (size (quechannel_get_messages ((quechannel  (communication_' x))  ch)) \<le> 
             quechannel_get_max_bufsize ch) \<and>
         mess \<in># B ch + channel_messages ch (locals_' x) Send_Message_Q -  
                 channel_messages ch (locals_' x) Receive_Message_Q" 
  then have send_aux:"(channel_messages ch  (locals_' x) Receive_Message_Q + {# the (aux_msg ((locals_' x')!i)) #}) = 
                 (channel_messages ch (locals_' x') Receive_Message_Q)"   
    using  a5  add_channel_message_evnt[OF a0 a6 a9 a8 a4 a2 a5] by fastforce
  also have rec_aux:"channel_messages ch  (locals_' x) Send_Message_Q = 
              channel_messages ch (locals_' x') Send_Message_Q"
    using add_channel_message_not_evnt[OF a6 _ a9 a8 a2 a5] by fastforce
  ultimately have "quechannel_get_messages ((quechannel (communication_' x'))  ch) = 
            (B ch + channel_sent_messages ch  (locals_' x')) -
                channel_received_messages ch (locals_' x')"
    using a10 a5 a3 unfolding channel_received_messages_def 
                channel_sent_messages_def multi_self_add_other_not_self 
                quechannel_get_messages_def 
       by (simp add: diff_diff_add)         
  then show ?thesis 
    using a10 a3 send_aux rec_aux 
    unfolding ch_spec_def channel_received_messages_def 
              channel_sent_messages_def quechannel_get_messages_def
    by (metis  a5 mset_subset_eq_single option.sel subset_mset.le_diff_conv2 union_commute)        
qed

subsection {* instructions preserving locals  *}

lemma ret_chan_preserves_locals:
  "i< length (locals_' x) \<Longrightarrow>
   x' =  x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<Longrightarrow>
   (x,x',i) \<in> preserves_locals_constr \<and>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<and>
   quechannel (communication_' x) =quechannel(communication_' x')"
 unfolding preserves_locals_constr_def by auto

lemma ret_msg_preserves_locals:
  "i< length (locals_' x) \<Longrightarrow>
   x' =  x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr> \<Longrightarrow>
   (x,x',i) \<in> preserves_locals_constr \<and>
   aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i) \<and>
   quechannel (communication_' x) =quechannel(communication_' x')"
 unfolding preserves_locals_constr_def by auto

lemma modify_mutex_preserves_locals: 
  "port_queuing (pt (locals_' s ! i)) \<Longrightarrow>      
   s' = s\<lparr>communication_' := 
          port_set_mutex (communication_' s) (pt (locals_' s ! i)) m\<rparr> \<Longrightarrow>     
     (s,s', i) \<in> preserves_locals_constr \<and>
     (s,s', port_quechannel (pt (locals_' s ! i))) \<in> preserves_comm_constr \<and>
     (que ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) = 
     que ((quechannel (communication_' s') (port_quechannel (pt (locals_' s ! i)))))) \<and> 
     qmut ((quechannel (communication_' s') (port_quechannel (pt (locals_' s ! i))))) = m \<and>
     aux_msg ((locals_' s)!i) = aux_msg ((locals_' s')!i) "   
  unfolding  preserves_comm_constr_def port_set_mutex_def queport_set_mutex_def
             quechannel_set_mutex_def Let_def preserves_locals_constr_def
  by auto

lemma modify_aux_msg_preserve_locals:
  "i< length (locals_' s) \<Longrightarrow>
   port_queuing (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
   s' = s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>aux_msg := m\<rparr>]\<rparr> \<Longrightarrow>
   (s,s',i) \<in> preserves_locals_constr \<and> 
   (s,s', port_quechannel (pt (locals_' s ! i))) \<in> preserves_comm_constr \<and>
    (que ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) = 
     que ((quechannel (communication_' s') (port_quechannel (pt (locals_' s ! i)))))) \<and>
    msg ((locals_' s)!i) = msg ((locals_' s')!i) \<and> 
    aux_msg ((locals_' s')!i) = m \<and>
    qmut ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) \<noteq> 0 \<and>
    qmut ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) =
    qmut ((quechannel (communication_' s') (port_quechannel (pt (locals_' s ! i)))))"
unfolding  Invariant_def pre_length_locals_def preserves_comm_constr_def port_set_mutex_def queport_set_mutex_def
             quechannel_set_mutex_def Let_def preserves_locals_constr_def
            port_get_mutex_def queport_get_mutex_def quechannel_get_mutex_def
  by force

lemma modify_que_preserve_locals:
  "i< length (locals_' s) \<Longrightarrow>
   port_queuing (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
   s' = s\<lparr>communication_' :=
                    port_insert_message (communication_' s) (pt (locals_' s ! i)) (msg (locals_' s ! i))\<rparr> \<Longrightarrow>
   (s,s',i) \<in> preserves_locals_constr \<and> 
   (s,s', port_quechannel (pt (locals_' s ! i))) \<in> preserves_comm_constr \<and>    
    msg ((locals_' s)!i) = msg ((locals_' s')!i) \<and> 
    aux_msg ((locals_' s)!i) = aux_msg ((locals_' s')!i)  \<and>
    qmut ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) \<noteq> 0 \<and>
    qmut ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) =
    qmut ((quechannel (communication_' s') (port_quechannel (pt (locals_' s ! i))))) \<and>
    que ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) + 
             {# msg ((locals_' s')!i) #} =  
          que ((quechannel (communication_' s') (port_quechannel (pt (locals_' s ! i)))))"
unfolding  Invariant_def pre_length_locals_def preserves_comm_constr_def port_set_mutex_def queport_set_mutex_def
             quechannel_set_mutex_def Let_def preserves_locals_constr_def
            port_get_mutex_def queport_get_mutex_def quechannel_get_mutex_def port_insert_message_def
           queport_insert_messages_def quechannel_insert_message_def   
  by fastforce

lemma remove_que_preserve_locals:
  "i< length (locals_' s) \<Longrightarrow>
   port_queuing (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>   
   s' =  s\<lparr>communication_' :=
                    port_remove_message (communication_' s) (pt (locals_' s ! i))  
                   (the (ret_msg (locals_' s ! i)))\<rparr> \<Longrightarrow>
   (s,s',i) \<in> preserves_locals_constr \<and> 
   (s,s', port_quechannel (pt (locals_' s ! i))) \<in> preserves_comm_constr \<and>    
    ret_msg ((locals_' s)!i) = ret_msg ((locals_' s')!i) \<and> 
    aux_msg ((locals_' s)!i) = aux_msg ((locals_' s')!i)  \<and>
    qmut ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) \<noteq> 0 \<and>
    qmut ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) =
    qmut ((quechannel (communication_' s') (port_quechannel (pt (locals_' s ! i)))))
    "
unfolding  Invariant_def pre_length_locals_def preserves_comm_constr_def port_set_mutex_def queport_set_mutex_def
             quechannel_set_mutex_def Let_def preserves_locals_constr_def
            port_get_mutex_def queport_get_mutex_def quechannel_get_mutex_def port_remove_message_def
           queport_remove_message_def quechannel_remove_message_def   
  by fastforce
  

subsection {* instructions preserving Invariant  *}

lemma modify_mut_ch:
  "i< length (locals_' s) \<Longrightarrow> 
   port_queuing (pt (locals_' s ! i)) \<Longrightarrow>
   ch_spec B (port_quechannel (pt (locals_' s ! i))) s\<Longrightarrow> 
   ch_spec B (port_quechannel (pt (locals_' s ! i))) (s\<lparr>communication_' := 
         port_set_mutex (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>) "
proof -
assume a0:"i< length (locals_' s)" and 
       a1:"port_queuing (pt (locals_' s ! i))" and
       a2:"ch_spec B (port_quechannel (pt (locals_' s ! i))) s"
  let ?s' = "s\<lparr>communication_' := 
         port_set_mutex (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>"

  have a3:"(s,?s', i) \<in> preserves_locals_constr" and     
       a4:"(que ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) = 
       que ((quechannel (communication_' ?s') (port_quechannel (pt (locals_' s ! i))))))" and      
       a5:"aux_msg ((locals_' s)!i) = aux_msg ((locals_' ?s')!i)"
  using modify_mutex_preserves_locals [OF a1 ] by (auto simp add: a1)
  show ?thesis using local_constr_eq_que_ch_spec[OF a0 a2 a3 a4 a5] 
by auto
qed


lemma modify_mut_chan:
  "i<length (locals_' x) \<Longrightarrow>
   x\<in> channel_spec B \<Longrightarrow>  
   port_queuing (pt (locals_' x ! i)) \<Longrightarrow>    
   x\<lparr>communication_' := 
         port_set_mutex (communication_' x) (pt (locals_' x ! i)) (Suc i)\<rparr> \<in> channel_spec B"
using modify_mutex_preserves_locals local_constr_mut_to_i_chan_spec
by fastforce

lemma modify_mut_zero_chan:
   "i<length (locals_' x) \<Longrightarrow>
   x\<in> channel_spec B \<Longrightarrow> 
   ch_spec B (port_quechannel (pt (locals_' x ! i))) x \<Longrightarrow>
   port_get_mutex (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
   port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
   x\<lparr>communication_' :=
       port_set_mutex (communication_' x) (pt (locals_' x ! i)) 0\<rparr>
       \<in> channel_spec B"
using modify_mutex_preserves_locals local_constr_ch_spec_channel_spec
by fastforce

lemma modify_ret_inv:"i< n \<Longrightarrow> 
      x\<in> Invariant B \<Longrightarrow> 
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> Invariant B"
using Invariant_eq ret_chan_preserves_locals
unfolding Invariant_def 
          pre_length_locals_def   
by blast


lemma modify_ret_inv':"i< n \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>     
      ch_spec B (port_quechannel (pt (locals_' x ! i))) x \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> 
        {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x}"
using ch_spec_eq ret_chan_preserves_locals
unfolding Invariant_def 
          pre_length_locals_def   
by (auto, blast)



lemma modify_ret_inv'':"i< n \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>
      port_get_mutex (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
      port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> 
        \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
        \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace>"
using ret_chan_preserves_locals
unfolding preserves_locals_constr_def Invariant_def 
          pre_length_locals_def  
by auto


lemma modify_ret_inv_ch_spec:"i< n \<Longrightarrow> 
      x\<in> Invariant B \<Longrightarrow> 
      ch_spec B (port_quechannel (pt (locals_' x ! i))) x \<Longrightarrow>
      port_get_mutex (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
      port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> 
       (Invariant B \<inter> {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x}) \<inter>
       \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
       \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace>"
using modify_ret_inv modify_ret_inv' modify_ret_inv''
by blast

lemma modify_ret_msg_inv:"
  i < n \<Longrightarrow>
  x \<in> Invariant B \<Longrightarrow>
   x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr>
   \<in> Invariant B"
using Invariant_eq ret_msg_preserves_locals
unfolding Invariant_def 
          pre_length_locals_def      
by blast

lemma modify_ret_msg_inv':"i< n \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>     
      ch_spec B (port_quechannel (pt (locals_' x ! i))) x \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr> \<in> 
        {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x}"
using ch_spec_eq ret_msg_preserves_locals
unfolding Invariant_def 
          pre_length_locals_def   
by (auto, blast)


lemma modify_ret_msg_inv'':"i< n \<Longrightarrow>  
      x\<in> Invariant B \<Longrightarrow>
      port_get_mutex (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
      port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr> \<in> 
        \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
        \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace>"
using ret_msg_preserves_locals
unfolding preserves_locals_constr_def Invariant_def 
          pre_length_locals_def  
by auto


lemma modify_ret_msg_inv_ch_spec:"i< n \<Longrightarrow> 
      x\<in> Invariant B \<Longrightarrow> 
      ch_spec B (port_quechannel (pt (locals_' x ! i))) x \<Longrightarrow>
      port_get_mutex (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
      port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_msg := u\<rparr>]\<rparr> \<in> 
       (Invariant B \<inter> {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x}) \<inter>
       \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
       \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace>"
using modify_ret_msg_inv modify_ret_msg_inv' modify_ret_msg_inv''
by blast

lemma modify_mut_inv:
   "i< n \<Longrightarrow> 
   port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
   x\<in> Invariant B \<Longrightarrow> 
   x\<lparr>communication_' := 
         port_set_mutex (communication_' x) (pt (locals_' x ! i)) (Suc i)\<rparr> \<in> Invariant B"
unfolding Invariant_def 
          pre_length_locals_def          
by (simp add: modify_mut_chan)

lemma modify_mut_zero_inv:
   "i < n \<Longrightarrow>
   x \<in> Invariant B \<Longrightarrow>
   ch_spec B (port_quechannel (pt (locals_' x ! i))) x \<Longrightarrow>
   port_get_mutex (communication_' x) (pt (locals_' x ! i)) = Suc i \<Longrightarrow>
   port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
   x\<lparr>communication_' :=
       port_set_mutex (communication_' x) (pt (locals_' x ! i)) 0\<rparr>
       \<in> Invariant B"
unfolding Invariant_def 
          pre_length_locals_def          
by (simp add: modify_mut_zero_chan)

lemma modify_aux_msg_send_post:
assumes as0:"i < n" and
        as1:"s \<in>( Invariant B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace> \<inter>
         \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         \<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
          B (port_quechannel (pt (\<acute>locals ! i))) + channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
          channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals +
          {#msg (\<acute>locals ! i)#} \<and>
          channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
          B (port_quechannel (pt (\<acute>locals ! i))) + channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
          \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace>)"
shows "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>aux_msg := Some (msg (locals_' s ! i))\<rparr>]\<rparr>\<in>
           (Invariant B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>
                   \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x})"
proof-
let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>aux_msg := Some (msg (locals_' s ! i))\<rparr>]\<rparr>"
let ?ch = "port_quechannel (pt (locals_' s ! i))"
 have a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" 
     using as0 as1 unfolding Invariant_def 
     pre_length_locals_def by auto 
 have a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', port_quechannel (pt (locals_' s ! i))) \<in> preserves_comm_constr" and
      a2:"(que ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) = 
     que ((quechannel (communication_' ?s') (port_quechannel (pt (locals_' s ! i))))))" and
     a3:"msg ((locals_' s)!i) = msg ((locals_' ?s')!i)" and
     a4:"aux_msg ((locals_' ?s')!i) = Some (msg ((locals_' ?s')!i))" and
     qmut_not_zero: "qmut ((quechannel (communication_' s) ?ch)) \<noteq> 0" and
     eq_qmut : "qmut ((quechannel (communication_' s) ?ch)) = 
                qmut ((quechannel (communication_' ?s') ?ch))"
    using as1 as0 modify_aux_msg_preserve_locals 
    unfolding Invariant_def 
          pre_length_locals_def by auto
  moreover have a5:"i< length (locals_' s)" using as0 as1  
     unfolding Invariant_def 
     pre_length_locals_def by auto
  moreover have a6:"aux_msg ((locals_' s)!i) = None" and 
                a7:"evnt ((locals_' s)!i) = Send_Message_Q" and
                a8:"port_queuing (pt (locals_' s ! i))" and 
               a9:" quechannel_get_messages ((quechannel (communication_' s)) ?ch) = 
            (B ?ch + channel_sent_messages ?ch  (locals_' s)) -
                channel_received_messages ?ch (locals_' s) + {# msg ((locals_' s)!i) #} \<and>
          (channel_received_messages ?ch (locals_' s)) \<subseteq>#
             (B ?ch + channel_sent_messages ?ch (locals_' s)) \<and>
          (size (quechannel_get_messages ((quechannel  (communication_' s))  ?ch)) \<le> 
             quechannel_get_max_bufsize ?ch)" and 
       a10:"port_quechannel (pt (locals_' s ! i)) = port_quechannel (pt (locals_' s ! i))"
      using as1 by auto      
  have "ch_spec B (port_quechannel (pt (locals_' ?s' ! i))) ?s'"  
    using a0' a9 modify_que_channel_ch_spec[OF a5 a3 a0 a2 a6 a4 a7 a1 a10 a8 ] 
    by metis
  moreover have "?s' \<in> Invariant B"
    using as1 modify_que_channel_spec[OF a5 _ a0 qmut_not_zero eq_qmut a1]
    unfolding Invariant_def pre_length_locals_def by auto
  ultimately show ?thesis using as1 by fastforce
qed  

lemma modify_que_post: 
assumes as0:"i < n" and
        as1:"s\<in>(Invariant B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace>) \<inter>
            \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>
         \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x} \<inter>
         - \<lbrace>port_full \<acute>communication (pt (\<acute>locals ! i))\<rbrace>)"
shows " 
          s\<lparr>communication_' :=
                    port_insert_message (communication_' s) (pt (locals_' s ! i)) (msg (locals_' s ! i))\<rparr>
                \<in>Invariant B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter>
                   \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace> \<inter>
                   \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   \<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
                    B (port_quechannel (pt (\<acute>locals ! i))) +
                    channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
                    channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals +
                    {#msg (\<acute>locals ! i)#} \<and>
                    channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
                    B (port_quechannel (pt (\<acute>locals ! i))) +
                    channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
                    size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
                    \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace>"
proof -
  let ?s' = " s\<lparr>communication_' :=
                    port_insert_message (communication_' s) (pt (locals_' s ! i)) (msg (locals_' s ! i))\<rparr>"
  let ?ch = "port_quechannel (pt (locals_' s ! i))"
  have 
     a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" and 
     a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', port_quechannel (pt (locals_' s ! i))) \<in> preserves_comm_constr" and      
     a3:"msg ((locals_' s)!i) = msg ((locals_' ?s')!i)" and
     a4:"aux_msg ((locals_' s)!i) = aux_msg ((locals_' ?s')!i)" and
     qmut_not_zero: "qmut ((quechannel (communication_' s) ?ch)) \<noteq> 0" and
     eq_qmut : "qmut ((quechannel (communication_' s) ?ch)) = 
                qmut ((quechannel (communication_' ?s') ?ch))" and
     a5:"ch_spec B (port_quechannel (pt (locals_' s ! i))) s" and
     a6: "i< length (locals_' s)" and 
     a7: "port_queuing (pt (locals_' s !i))" and
     a8: "\<not> port_full (communication_' s) (pt(locals_' s!i))" and
     a9: "que ((quechannel (communication_' s) ?ch)) + {# msg ((locals_' ?s')!i) #} =  
   que ((quechannel (communication_' ?s') ?ch))"
     using as0 as1 modify_que_preserve_locals [of i s "?s'"]  
     unfolding Invariant_def 
        pre_length_locals_def by auto
 moreover have "?s'\<in>\<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
                  B (port_quechannel (pt (\<acute>locals ! i))) + channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
                  channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals +
                    {#msg (\<acute>locals ! i)#} \<and>
                  channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
                    B (port_quechannel (pt (\<acute>locals ! i))) + 
                      channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
                   size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
                    \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace>"
    using modify_que_channel_ch_spec1[OF a6 a5 a0 a9 a4 _ a8 a7] by fastforce
  moreover have "?s' \<in> Invariant B"
    using as1 modify_que_channel_spec[OF a6 _ a0 qmut_not_zero eq_qmut a1]
    unfolding Invariant_def pre_length_locals_def by auto
  ultimately show ?thesis 
    using as1  eq_qmut unfolding port_get_mutex_def queport_get_mutex_def quechannel_get_mutex_def
    by force
qed

lemma modify_aux_msg_rec_post:
assumes as0:"i < n" and
        as1:"s \<in>( Invariant B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace> \<inter>
         \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         \<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
          B (port_quechannel (pt (\<acute>locals ! i))) +
          channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
          channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
          {# the (ret_msg (\<acute>locals ! i))#} \<and>
          channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
          B (port_quechannel (pt (\<acute>locals ! i))) +
          channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
          size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
          \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace> \<inter>
         \<lbrace>\<exists>mess. mess \<in>#
                 B (port_quechannel (pt (\<acute>locals ! i))) +
                 channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals Send_Message_Q -
                 channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals Receive_Message_Q \<and>
                 ret_msg (\<acute>locals ! i) = Some mess\<rbrace>)"
shows "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>aux_msg := ret_msg (locals_' s ! i)\<rparr>]\<rparr>
                \<in> Invariant B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>
                   \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x}"
proof-
let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>aux_msg := ret_msg (locals_' s ! i)\<rparr>]\<rparr>"
let ?ch = "port_quechannel (pt (locals_' s ! i))"
 have a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" 
     using as0 as1 unfolding Invariant_def 
     pre_length_locals_def by auto 
 have a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', port_quechannel (pt (locals_' s ! i))) \<in> preserves_comm_constr" and
      a2:"(que ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) = 
     que ((quechannel (communication_' ?s') (port_quechannel (pt (locals_' s ! i))))))" and
     a3:"msg ((locals_' s)!i) = msg ((locals_' ?s')!i)" and
     a4:"aux_msg ((locals_' ?s')!i) = ret_msg ((locals_' ?s')!i)" and
     qmut_not_zero: "qmut ((quechannel (communication_' s) ?ch)) \<noteq> 0" and
     eq_qmut : "qmut ((quechannel (communication_' s) ?ch)) = 
                qmut ((quechannel (communication_' ?s') ?ch))"
    using as1 as0 modify_aux_msg_preserve_locals 
    unfolding Invariant_def 
          pre_length_locals_def by auto
  moreover have a5:"i< length (locals_' s)" using as0 as1  
     unfolding Invariant_def 
     pre_length_locals_def by auto
  moreover obtain mess where a6:"aux_msg ((locals_' s)!i) = None" and 
                a7:"evnt ((locals_' s)!i) = Receive_Message_Q" and
                a8:"port_queuing (pt (locals_' s ! i))" and 
               a9:" quechannel_get_messages ((quechannel (communication_' s)) ?ch) = 
            (B ?ch + channel_sent_messages ?ch  (locals_' s)) -
                channel_received_messages ?ch (locals_' s) - {# mess #} \<and>
          (channel_received_messages ?ch (locals_' s)) \<subseteq>#
             (B ?ch + channel_sent_messages ?ch (locals_' s)) \<and>
          (size (quechannel_get_messages ((quechannel  (communication_' s))  ?ch)) \<le> 
             quechannel_get_max_bufsize ?ch)" and 
       a10:"port_quechannel (pt (locals_' s ! i)) = port_quechannel (pt (locals_' s ! i))" and
       a11:"mess \<in>#
                 B (port_quechannel (pt (locals_' s ! i))) +
                 channel_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s) Send_Message_Q -
                 channel_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s) Receive_Message_Q" and
        a12:"ret_msg (locals_' s ! i) = Some mess"
      using as1 by auto  
  have "ret_msg ((locals_' ?s')!i) = ret_msg (locals_' s!i)" using a5 by auto
  then have aux_mess:"aux_msg ((locals_' ?s')!i) = Some mess" using a4 a12 by auto
  have "ch_spec B (port_quechannel (pt (locals_' ?s' ! i))) ?s'"  
    using a0' a9 a11 modify_que_channel_rec_ch_spec[OF a5  a0 a2 a6 aux_mess a7 a1 a10 a8] 
    by metis
  moreover have "?s' \<in> Invariant B"
    using as1 modify_que_channel_spec[OF a5 _ a0 qmut_not_zero eq_qmut a1]
    unfolding Invariant_def pre_length_locals_def by auto
  ultimately show ?thesis using as1 by fastforce
qed  

lemma remove_que_post: 
assumes as0:"i < n" and
        as1:"s\<in>(Invariant B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
         - \<lbrace>port_dest (pt (\<acute>locals ! i)) \<longrightarrow>
            port_queuing (pt (\<acute>locals ! i)) \<longrightarrow> \<not> port_in_part (current (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
         \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x} \<inter>
         - \<lbrace>port_empty \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
         \<lbrace>\<exists>mess. mess \<in>#
                 B (port_quechannel (pt (\<acute>locals ! i))) +
                 channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals Send_Message_Q -
                 channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals Receive_Message_Q \<and>
                 ret_msg (\<acute>locals ! i) = Some mess\<rbrace>)"
shows " 
         s\<lparr>communication_' :=
                    port_remove_message (communication_' s) (pt (locals_' s ! i))
                     (the (ret_msg (locals_' s ! i)))\<rparr>
                \<in>Invariant B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter>
                   \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace> \<inter>
                   \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   \<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
                    B (port_quechannel (pt (\<acute>locals ! i))) +
                    channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
                    channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
                    {#the (ret_msg (\<acute>locals ! i))#} \<and>
                    channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
                    B (port_quechannel (pt (\<acute>locals ! i))) +
                    channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
                    size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
                    \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace> \<inter>
                   \<lbrace>\<exists>mess. mess \<in>#
                           B (port_quechannel (pt (\<acute>locals ! i))) +
                           channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals Send_Message_Q -
                           channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals Receive_Message_Q \<and>
                           ret_msg (\<acute>locals ! i) = Some mess\<rbrace>"
proof -
  let ?s' = " s\<lparr>communication_' :=
                    port_remove_message (communication_' s) (pt (locals_' s ! i))  
                   (the (ret_msg (locals_' s ! i)))\<rparr>"
  let ?ch = "port_quechannel (pt (locals_' s ! i))"
  obtain mess where mess:"mess \<in>#
                           B (port_quechannel (pt (locals_' s ! i))) +
                           channel_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s) Send_Message_Q -
                           channel_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s) Receive_Message_Q \<and>
                           ret_msg (locals_' s ! i) = Some mess"
  using as1 by auto
  have 
     a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" and 
     a0:"(s,?s',i) \<in> preserves_locals_constr" and 
      a1:"(s,?s', port_quechannel (pt (locals_' s ! i))) \<in> preserves_comm_constr" and      
     a3:"ret_msg ((locals_' s)!i) = ret_msg ((locals_' ?s')!i)" and
     a4:"aux_msg ((locals_' s)!i) = aux_msg ((locals_' ?s')!i)" and
     qmut_not_zero: "qmut ((quechannel (communication_' s) ?ch)) \<noteq> 0" and
     eq_qmut : "qmut ((quechannel (communication_' s) ?ch)) = 
                qmut ((quechannel (communication_' ?s') ?ch))" and
     a5:"ch_spec B (port_quechannel (pt (locals_' s ! i))) s" and
     a6: "i< length (locals_' s)" and 
     a7: "port_queuing (pt (locals_' s !i))" and
     a8: "\<not> port_empty (communication_' s) (pt(locals_' s!i))"     
     using as0 as1 remove_que_preserve_locals [of i s "?s'"]  
     unfolding Invariant_def 
        pre_length_locals_def by auto
 moreover have mess1:"mess \<in># que ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i)))))" and
               que:"que ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) - {# mess #} =  
   que ((quechannel (communication_' ?s') (port_quechannel (pt (locals_' s ! i)))))"
    using a7 a0' a5 mess 
    unfolding ch_spec_def  channel_received_messages_def 
      channel_sent_messages_def quechannel_get_messages_def queport_remove_message_def
      port_remove_message_def quechannel_remove_message_def Let_def   
    by auto
 moreover have "?s'\<in>\<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
                  B (port_quechannel (pt (\<acute>locals ! i))) + channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
                  channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
                    {#mess#} \<and>
                  channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
                    B (port_quechannel (pt (\<acute>locals ! i))) + 
                      channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
                   size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
                    \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i))) \<and>
                  mess \<in># (B (port_quechannel (pt (\<acute>locals ! i))) + (channel_sent_messages (port_quechannel (pt (\<acute>locals ! i)))  (\<acute>locals)) - 
                                            (channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) (\<acute>locals)))\<rbrace>"
    using modify_que_channel_rec_ch_spec1[OF a6 a5 a0 mess1 que a4 _ a7] by fastforce
  moreover have "?s' \<in> Invariant B"
    using as1 modify_que_channel_spec[OF a6 _ a0 qmut_not_zero eq_qmut a1]
    unfolding Invariant_def pre_length_locals_def by auto
  ultimately show ?thesis 
    using as1  a3 eq_qmut mess
    unfolding port_get_mutex_def queport_get_mutex_def quechannel_get_mutex_def
    by force
qed

lemma mess_in_que: 
assumes a1:"\<not> port_empty c p" and
        a2:"port_queuing p"
shows "\<exists>mess. (SOME m. m \<in># quechannel_get_messages (quechannel c (port_quechannel p))) = mess \<and> 
            mess \<in># quechannel_get_messages (quechannel c (port_quechannel p))" 
proof -
 obtain mess1 where a:"mess1 \<in># quechannel_get_messages (quechannel c (port_quechannel p))"
   using not_port_empty_buffer_elem a1 a2
   unfolding port_get_messages_def port_get_buffer_def Let_def by fastforce
 obtain mess where b:"port_get_message c p = Some mess"
   using a1 not_port_empty_get_some_message by blast 
 then have "\<not> quechannel_get_messages (quechannel c (port_quechannel p)) = {#}"
   using a1 a2  unfolding port_get_message_def queport_get_message_def Let_def by auto
 then have "(SOME m. m \<in># quechannel_get_messages (quechannel c (port_quechannel p))) = mess"
   using b a2 unfolding port_get_message_def queport_get_message_def Let_def by auto
 also then have "mess \<in># quechannel_get_messages (quechannel c (port_quechannel p))"
   using  Hilbert_Choice.someI a by metis
 ultimately show ?thesis by auto
qed

lemma mod_ret_mes_in_que:
 assumes
 as0:"i < n" and
 as1:"s\<in> (Invariant B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
         - \<lbrace>port_dest (pt (\<acute>locals ! i)) \<longrightarrow> port_queuing (pt (\<acute>locals ! i)) \<longrightarrow> \<not> port_in_part (current (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
         \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
         {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x} \<inter>
         - \<lbrace>port_empty \<acute>communication (pt (\<acute>locals ! i))\<rbrace>)"
  shows "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := port_get_message (communication_' s) (pt (locals_' s ! i))\<rparr>]\<rparr>
                \<in> (Invariant B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
                   - \<lbrace>port_dest (pt (\<acute>locals ! i)) \<longrightarrow>
                      port_queuing (pt (\<acute>locals ! i)) \<longrightarrow> \<not> port_in_part (current (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
                   \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                   {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x} \<inter>
                   - \<lbrace>port_empty \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<inter>
                   \<lbrace>\<exists>mess. count (channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals Receive_Message_Q) mess
                           < count (B (port_quechannel (pt (\<acute>locals ! i)))) mess +
                             count (channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals Send_Message_Q) mess \<and>
                           ret_msg (\<acute>locals ! i) = Some mess\<rbrace>)"
proof -
  let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := port_get_message (communication_' s) (pt (locals_' s ! i))\<rparr>]\<rparr>"
  let ?ch = "port_quechannel (pt (locals_' s ! i))"                            
  have 
     a0':"pt (locals_' s ! i) = pt (locals_' ?s' ! i)" and 
     a0:"(s,?s',i) \<in> preserves_locals_constr" and                
     a4:"aux_msg ((locals_' s)!i) = aux_msg ((locals_' ?s')!i)" and
     qmut_not_zero: "qmut ((quechannel (communication_' s) ?ch)) \<noteq> 0" and
     eq_quechanan : "quechannel (communication_' s)  = 
                     quechannel (communication_' ?s')" and
     a5:"ch_spec B (port_quechannel (pt (locals_' s ! i))) s" and
     a6: "i< length (locals_' s)" and 
     a7: "port_queuing (pt (locals_' s !i))" and
     a8: "\<not> port_empty (communication_' s) (pt(locals_' s!i))"     
     using as0 as1 ret_msg_preserves_locals [of i s "?s'"]  
     unfolding Invariant_def 
        pre_length_locals_def port_get_mutex_def queport_get_mutex_def quechannel_get_mutex_def 
     by auto
 obtain mess where 
   mess:
    "(SOME m. m \<in># quechannel_get_messages (quechannel  (communication_' s) ?ch)) =
                      mess \<and>
     mess \<in># quechannel_get_messages (quechannel  (communication_' s) ?ch)" 
   using mess_in_que[OF a8 a7] by auto 
 moreover then have "ret_msg (locals_' ?s' ! i) = Some mess" 
   using a6 a7 a8 unfolding port_get_message_def queport_get_message_def Let_def 
   by auto
 moreover have "mess \<in># B (port_quechannel (pt (locals_' ?s' ! i))) +
               channel_messages (port_quechannel (pt (locals_' ?s' ! i))) (locals_' ?s') Send_Message_Q -
               channel_messages (port_quechannel (pt (locals_' ?s' ! i))) (locals_' ?s') Receive_Message_Q"
 proof-
   have "mess \<in># B (port_quechannel (pt (locals_' s ! i))) +
           channel_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s) Send_Message_Q -
           channel_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s) Receive_Message_Q"
   using a5 mess unfolding ch_spec_def channel_sent_messages_def channel_received_messages_def
   by auto
   thus ?thesis using qmut_not_zero a0' channel_messages_eq a0 a4 
     by fastforce
 qed
  moreover have "?s' \<in> Invariant B"
    using as1 Invariant_eq[OF eq_quechanan a0 a4]
    by auto
  moreover have "ch_spec B ?ch ?s'" using as1 ch_spec_eq[OF eq_quechanan a0 a4]
    by auto
  ultimately show ?thesis using as1 a6 sorry (*by auto*)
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

definition Guarantee_Send_Receive
where
"Guarantee_Send_Receive B i \<equiv> 
   {(x,y). (\<exists>x1 y1.              
              x=Normal x1 \<and> y=Normal y1 \<and> 
              length (locals_' x1) = length (locals_' y1) \<and>                      
              (\<forall>j. (j\<noteq>i) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and>  
              sampchannel (communication_' x1) =  sampchannel (communication_' y1) \<and>  
              (\<forall>ch. ch\<noteq> (port_quechannel (pt (locals_' x1 !i))) \<longrightarrow>
                       quechannel (communication_' x1) ch = quechannel (communication_' y1) ch) \<and>
               ((pt (locals_' x1 !i)) =  (pt (locals_' y1 !i))) \<and> (evnt (locals_' x1 !i) = evnt (locals_' y1 !i)) \<and>
               (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))\<noteq> 
                quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !i))) \<longrightarrow>
                  qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) = i + 1 \<or> 
                  qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !i)))) = i + 1 ) \<and> 
               ((aux_msg (locals_' x1 !i)) \<noteq>  (aux_msg (locals_' y1 !i)) \<longrightarrow>
                  qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) = i + 1 \<and>
                  qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !i)))) = i + 1 ) \<and>
               (qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) \<noteq>
                qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !i)))) \<longrightarrow>
                  qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) = 0 \<or> 
                  qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !i)))) = 0 ) \<and>                
               ((qmut ((quechannel (communication_' x1)) (port_quechannel (pt (locals_' x1 !i)))) = 0 \<longrightarrow> 
                 ch_spec B (port_quechannel (pt (locals_' x1 !i))) x1) \<longrightarrow> 
                  (qmut ((quechannel (communication_' y1)) (port_quechannel (pt (locals_' y1 !i)))) = 0 \<longrightarrow> 
                  ch_spec B (port_quechannel (pt (locals_' y1 !i))) y1))      
            )
   }
"

definition Guarantee_Send_Receive1
where
"Guarantee_Send_Receive1 B i \<equiv> 
   {(x,y). (\<exists>x1 y1.              
              x=Normal x1 \<and> y=Normal y1 \<and> 
              length (locals_' x1) = length (locals_' y1) \<and>                      
              (\<forall>j. (j\<noteq>i) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and>  
              sampchannel (communication_' x1) =  sampchannel (communication_' y1) \<and>  
              (\<forall>ch. ch\<noteq> (port_quechannel (pt (locals_' x1 !i))) \<longrightarrow>
                       quechannel (communication_' x1) ch = quechannel (communication_' y1) ch) \<and>
               ((pt (locals_' x1 !i)) =  (pt (locals_' y1 !i))) \<and> (evnt (locals_' x1 !i) = evnt (locals_' y1 !i)) \<and>
               (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))\<noteq> 
                quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !i))) \<longrightarrow>
                  qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) = i + 1 \<or> 
                  qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !i)))) = i + 1 ) \<and> 
               ((aux_msg (locals_' x1 !i)) \<noteq>  (aux_msg (locals_' y1 !i)) \<longrightarrow>
                  qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) = i + 1 \<and>
                  qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !i)))) = i + 1 ) \<and>
               (qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) \<noteq>
                qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !i)))) \<longrightarrow>
                  qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) = 0 \<or> 
                  qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !i)))) = 0 )
            )
   }
"

lemma same_quechannel_aux:"(Normal x,Normal y)\<in>Guarantee_Send_Receive1 B i \<Longrightarrow> 
        qmut (quechannel (communication_' x) (port_quechannel (pt (locals_' x !i)))) = 0 \<Longrightarrow>
        qmut (quechannel (communication_' y) (port_quechannel (pt (locals_' y !i)))) = 0 \<Longrightarrow>
           quechannel (communication_' x) (port_quechannel (pt (locals_' x !i))) = 
           quechannel (communication_' y) (port_quechannel (pt (locals_' y !i))) \<and>
           aux_msg (locals_' x !i) =  aux_msg (locals_' y !i)"
  unfolding Guarantee_Send_Receive1_def
by auto

lemma guarantee_assumes_ch_spec:
      assumes a0: "(Normal x,Normal y)\<in>Guarantee_Send_Receive1 B i" and
              a1:" qmut (quechannel (communication_' x) (port_quechannel (pt (locals_' x !i)))) = 0" and
              a2:" qmut (quechannel (communication_' y) (port_quechannel (pt (locals_' y !i)))) = 0"
      shows" ch_spec B (port_quechannel (pt (locals_' x !i))) x = 
             ch_spec B (port_quechannel (pt (locals_' y !i))) y"
proof -  
  let ?ch_id = "port_quechannel (pt (locals_' x !i))"  
  have a1:"quechannel (communication_' x) (port_quechannel (pt (locals_' x !i))) = 
       quechannel (communication_' y) (port_quechannel (pt (locals_' y !i))) \<and>
       aux_msg (locals_' x !i) =  aux_msg (locals_' y !i)" 
     using same_quechannel_aux[OF a0 a1 a2] by auto  
  moreover have "\<forall>ev. channel_messages ?ch_id  (locals_' x)  ev = 
             channel_messages ?ch_id  (locals_' y)  ev"
  proof -
    have same_len:"length (locals_' x) =  length (locals_' y)" 
      using a0 unfolding Guarantee_Send_Receive1_def by auto
    moreover have "\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x)!j = (locals_' y)!j"
      using a0 unfolding Guarantee_Send_Receive1_def by auto
    moreover have "evnt ((locals_' x)!i)= evnt ((locals_' y)!i) \<and>
                  pt ((locals_' x)!i)= pt ((locals_' y)!i)"
      using a0 unfolding Guarantee_Send_Receive1_def by auto 
    ultimately have "(\<forall>i<length (locals_' x).  
                      (port_in_quechannel (pt ((locals_' x)!i)) ?ch_id \<longrightarrow> 
                        (aux_msg ((locals_' y)!i))= (aux_msg ((locals_' x)!i)) \<and> 
                        (evnt ((locals_' y)!i))= (evnt ((locals_' x)!i))) \<and>
                      ((pt ((locals_' y)!i))= (pt ((locals_' x)!i))))"   
      using a1  by metis
    then show ?thesis using same_channel_messages same_len by blast
  qed 
  moreover have " pt (locals_' x ! i) = pt (locals_' y ! i)" 
    using a0 unfolding Guarantee_Send_Receive1_def by auto
  ultimately show ?thesis using a0  
    unfolding ch_spec_def  quechannel_get_messages_def channel_sent_messages_def 
              channel_received_messages_def
    by auto 
qed
  


lemma modify_ret_send_guarantee: "i < n \<Longrightarrow>
       s \<in> Invariant B \<Longrightarrow>       
       (Normal s, Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := u\<rparr>]\<rparr>))
       \<in> Guarantee_Send_Receive B i"
proof -
let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := u\<rparr>]\<rparr>"
  assume a0: "i<n" and
         a1:"s \<in> Invariant B" 
  have "?s'  \<in> channel_spec B"
    using a1  a0 modify_ret_inv unfolding Invariant_def pre_length_locals_def by auto   
  also have s0:"qmut (quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i)))) = 0 \<longrightarrow>
             qmut (quechannel (communication_' ?s') (port_quechannel (pt (locals_' ?s' ! i)))) = 0 "
    using a0 a1 
    unfolding Invariant_def pre_length_locals_def by auto
  ultimately show ?thesis
  using  channel_spec_dest2 a0 a1
    unfolding Guarantee_Send_Receive_def Invariant_def pre_length_locals_def    
    by (auto simp add: s0 channel_spec_dest2)
qed  

lemma modify_ret_msg_guarantee: "i < n \<Longrightarrow>
       s \<in> Invariant B \<Longrightarrow>       
       (Normal s, Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := u\<rparr>]\<rparr>))
       \<in> Guarantee_Send_Receive B i"
proof -
let ?s' = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_msg := u\<rparr>]\<rparr>"
  assume a0: "i<n" and
         a1:"s \<in> Invariant B" 
  have "?s'  \<in> channel_spec B"
    using modify_ret_msg_inv[OF a0 a1] unfolding Invariant_def pre_length_locals_def by auto   
  also have s0:"qmut (quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i)))) = 0 \<longrightarrow>
             qmut (quechannel (communication_' ?s') (port_quechannel (pt (locals_' ?s' ! i)))) = 0 "
    using a0 a1 
    unfolding Invariant_def pre_length_locals_def by auto
  ultimately show ?thesis
  using  channel_spec_dest2 a0 a1
    unfolding Guarantee_Send_Receive_def Invariant_def pre_length_locals_def    
    by (auto simp add: s0 channel_spec_dest2)
qed  

lemma modify_mutex_send_guarantee: 
   "i < n \<Longrightarrow>
   s \<in> Invariant B \<Longrightarrow> 
   port_queuing (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex (communication_' s) (pt (locals_' s ! i)) = 0 \<Longrightarrow>   
   (Normal s, Normal (s\<lparr>communication_' := 
          port_set_mutex (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>))
      \<in> Guarantee_Send_Receive B i"
proof -
let ?s' = "s\<lparr>communication_' := 
             port_set_mutex (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>"
  assume a0: "i<n" and
         a1:"s \<in> Invariant B" and
         a2:"port_queuing (pt (locals_' s ! i))" and
         a3:"port_get_mutex (communication_' s) (pt (locals_' s ! i)) = 0 "  
  then have " i< length (locals_' s) \<and>
        s\<in> channel_spec B \<and>
     (s,?s', i) 
    \<in> preserves_locals_constr \<and>
     (s,?s', port_quechannel (pt (locals_' s ! i))) 
    \<in> preserves_comm_constr \<and>
     (que ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) = 
     que ((quechannel (communication_' ?s') (port_quechannel (pt (locals_' s ! i)))))) \<and> 
     qmut ((quechannel (communication_' ?s') (port_quechannel (pt (locals_' s ! i))))) \<noteq> 0 \<and>
     aux_msg ((locals_' s)!i) = aux_msg ((locals_' ?s')!i)"  
  using a2 a0 a1
  unfolding  Invariant_def pre_length_locals_def preserves_comm_constr_def port_set_mutex_def queport_set_mutex_def
             quechannel_set_mutex_def Let_def preserves_locals_constr_def
  by auto
  then have "?s'  \<in> channel_spec B" 
  using local_constr_mut_to_i_chan_spec 
    by fastforce
  then show ?thesis
  using  channel_spec_dest2 a0 a1 a2 a3
    unfolding Guarantee_Send_Receive_def Invariant_def pre_length_locals_def port_set_mutex_def 
              queport_set_mutex_def port_get_mutex_def queport_get_mutex_def quechannel_get_mutex_def
              quechannel_set_mutex_def
    by (auto simp add: channel_spec_dest2 Let_def)       
qed  

lemma modify_mutex_zero_send_guarantee: 
   "i < n \<Longrightarrow>
   s \<in> Invariant B \<Longrightarrow> 
   port_queuing (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>   
   ch_spec B (port_quechannel (pt (locals_' s ! i))) s \<Longrightarrow>
   (Normal s, Normal (s\<lparr>communication_' := 
          port_set_mutex (communication_' s) (pt (locals_' s ! i)) 0\<rparr>))
      \<in> Guarantee_Send_Receive B i"
proof -
let ?s' = "s\<lparr>communication_' := 
             port_set_mutex (communication_' s) (pt (locals_' s ! i)) 0\<rparr>"
  assume a0: "i<n" and
         a1:"s \<in> Invariant B" and
         a2:"port_queuing (pt (locals_' s ! i))" and
         a3:"port_get_mutex (communication_' s) (pt (locals_' s ! i)) = Suc i " and 
         a4:" ch_spec B (port_quechannel (pt (locals_' s ! i))) s"
  then have " i< length (locals_' s) \<and>
        s\<in> channel_spec B \<and>
     (s,?s', i) 
    \<in> preserves_locals_constr \<and>
     (s,?s', port_quechannel (pt (locals_' s ! i))) 
    \<in> preserves_comm_constr \<and>
     (que ((quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i))))) = 
     que ((quechannel (communication_' ?s') (port_quechannel (pt (locals_' s ! i)))))) \<and> 
     qmut ((quechannel (communication_' ?s') (port_quechannel (pt (locals_' s ! i))))) = 0 \<and>
     aux_msg ((locals_' s)!i) = aux_msg ((locals_' ?s')!i)"  
  using a2 a0 a1
  unfolding  Invariant_def pre_length_locals_def preserves_comm_constr_def port_set_mutex_def queport_set_mutex_def
             quechannel_set_mutex_def Let_def preserves_locals_constr_def
  by auto
  then have "?s'  \<in> channel_spec B" 
  using local_constr_ch_spec_channel_spec a4
    by fastforce
  then show ?thesis
  using  channel_spec_dest2 a0 a1 a2 a3
    unfolding Guarantee_Send_Receive_def Invariant_def pre_length_locals_def port_set_mutex_def 
              queport_set_mutex_def port_get_mutex_def queport_get_mutex_def quechannel_get_mutex_def
              quechannel_set_mutex_def
    by (auto simp add: channel_spec_dest2 Let_def)       
qed  

lemma  modify_aux_msg_send_guarantee: "i < n \<Longrightarrow>
           s \<in> Invariant B \<Longrightarrow>
           port_queuing (pt (locals_' s ! i)) \<Longrightarrow>
           aux_msg (locals_' s ! i) = None \<Longrightarrow>
           evnt (locals_' s ! i) = ev \<Longrightarrow>
           port_get_mutex (communication_' s) (pt (locals_' s ! i)) = Suc i \<Longrightarrow>
           quechannel_get_messages (quechannel (communication_' s) (port_quechannel (pt (locals_' s ! i)))) =
           B (port_quechannel (pt (locals_' s ! i))) +
           channel_sent_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s) -
           channel_received_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s) +
           {#msg (locals_' s ! i)#} \<Longrightarrow>
           channel_received_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s) \<subseteq>#
           B (port_quechannel (pt (locals_' s ! i))) +
           channel_sent_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s) \<Longrightarrow>
           Suc (size (B (port_quechannel (pt (locals_' s ! i))) +
                      channel_sent_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s) -
                      channel_received_messages (port_quechannel (pt (locals_' s ! i))) (locals_' s)))
           \<le> quechannel_get_max_bufsize (port_quechannel (pt (locals_' s ! i))) \<Longrightarrow>
           (Normal s,
            Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>aux_msg := Some (msg (locals_' s ! i))\<rparr>]\<rparr>))
           \<in> Guarantee_Send_Receive B i"
unfolding Guarantee_Send_Receive_def Invariant_def 
          pre_length_locals_def port_get_mutex_def queport_get_mutex_def Let_def
          quechannel_get_mutex_def
by auto

lemma modify_que_send_guarantee:
    "i < n \<Longrightarrow>
     \<forall>s t. s \<in> Invariant B \<inter> (\<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace>) \<inter>
                    - \<lbrace>port_sour (pt (\<acute>locals ! i)) \<longrightarrow>
                       port_queuing (pt (\<acute>locals ! i)) \<longrightarrow>
                       \<not> port_in_part (current (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
                    \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                    {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x} \<inter>
                    - \<lbrace>port_full \<acute>communication (pt (\<acute>locals ! i))\<rbrace> \<and>
               t = s\<lparr>communication_' :=
                       port_insert_message (communication_' s) (pt (locals_' s ! i)) (msg (locals_' s ! i))\<rparr> \<longrightarrow>
      (Normal s, Normal t) \<in> Guarantee_Send_Receive B i"
unfolding Guarantee_Send_Receive_def Invariant_def 
          pre_length_locals_def port_get_mutex_def queport_get_mutex_def Let_def
          quechannel_get_mutex_def port_insert_message_def queport_insert_messages_def
          quechannel_insert_message_def
by auto

lemma modify_mutex_ch_spec: 
   "i < n \<Longrightarrow>
   s \<in> Invariant B \<Longrightarrow> 
   port_queuing (pt (locals_' s ! i)) \<Longrightarrow>
   port_get_mutex (communication_' s) (pt (locals_' s ! i)) = 0 \<Longrightarrow>   
   ch_spec B (port_quechannel (pt (locals_' s ! i))) (s\<lparr>communication_' := 
          port_set_mutex (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>)
   "
proof-
  assume a0:"i < n" and
         a1:"s \<in> Invariant B" and
         a2:"port_queuing (pt (locals_' s ! i))" and
         a3:"port_get_mutex (communication_' s) (pt (locals_' s ! i)) = 0"
  let ?s' = "s\<lparr>communication_' := 
          port_set_mutex (communication_' s) (pt (locals_' s ! i)) (Suc i)\<rparr>"
  let ?ch = "(port_quechannel (pt (locals_' s ! i)))"
  have "qmut (quechannel (communication_' s) ?ch )= 0" 
     using a2 a3 unfolding port_get_mutex_def queport_get_mutex_def quechannel_get_mutex_def
   by auto  
  then have "ch_spec B ?ch s" 
    using a1  unfolding Invariant_def channel_spec_def ch_spec_def
    by blast
  thus ?thesis using a0 modify_mut_ch a1 a2 unfolding Invariant_def pre_length_locals_def 
    by blast
qed
 

definition Rely_Send_Receive
where
"Rely_Send_Receive B i\<equiv>
 {(x,y). (\<exists>x1 y1. 
              x=Normal x1 \<and> y=Normal y1 \<and>               
              (locals_' x1)!i = (locals_' y1)!i \<and> 
              (\<forall>j.  (evnt (locals_' x1 !j) = evnt (locals_' y1 !j)) \<and>
                    (pt (locals_' x1 !j) = pt (locals_' y1 !j))) \<and>
              length (locals_' x1) = length (locals_' y1) \<and> 
              sampchannel (communication_' x1) =  sampchannel (communication_' y1) \<and>                               
              (((qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) = i+1) \<or> 
               (qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !i)))) = i+1)) \<longrightarrow>
                  quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i))) = 
                  quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !i))) \<and>
                  (\<forall>j. (j\<noteq>i \<and> (port_quechannel (pt (locals_' x1 !j))) = 
                              (port_quechannel (pt (locals_' x1 !i)))) \<longrightarrow> 
                         (aux_msg (locals_' x1 !j)) =  (aux_msg (locals_' y1 !j)))                         
              ) \<and>                               
              (\<forall>ch. (qmut ((quechannel (communication_' x1)) ch) = 0 \<longrightarrow> ch_spec B ch x1) \<longrightarrow> 
                    (qmut ((quechannel (communication_' y1)) ch) = 0 \<longrightarrow> ch_spec B ch y1)))
 }
"

lemma rely_eq_channel1:"locals_' x1 ! i = locals_' y1 ! i  \<Longrightarrow>
          \<forall>j. evnt (locals_' x1 ! j) = evnt (locals_' y1 ! j) \<and> 
             pt (locals_' x1 ! j) = pt (locals_' y1 ! j) \<Longrightarrow>
          (port_queuing (pt (locals_' x1 ! i))) \<Longrightarrow>
          \<forall>j. j \<noteq> i \<and> port_quechannel (pt (locals_' y1 ! j)) = 
                       port_quechannel (pt (locals_' y1 ! i)) \<longrightarrow>
                 aux_msg (locals_' x1 ! j) = aux_msg (locals_' y1 ! j) \<Longrightarrow>
          length (locals_' x1) = length (locals_' y1) \<Longrightarrow>
          qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! i)))) = Suc i \<Longrightarrow>   
          (\<forall>i1<length (locals_' x1).  
             (port_in_quechannel (pt ((locals_' x1)!i1)) (port_quechannel (pt (locals_' x1 !i))) \<longrightarrow> 
             (aux_msg ((locals_' y1)!i1))= (aux_msg ((locals_' x1)!i1)) \<and> 
           (evnt ((locals_' y1)!i1))= (evnt ((locals_' x1)!i1))) \<and>
           ((pt ((locals_' y1)!i1))= (pt ((locals_' y1)!i1)))) \<and>
            length (locals_' x1) = length (locals_' y1)"
proof-
 assume a0: "locals_' x1 ! i = locals_' y1 ! i " and
        a1:"\<forall>j. evnt (locals_' x1 ! j) = evnt (locals_' y1 ! j) \<and> 
                pt (locals_' x1 ! j) = pt (locals_' y1 ! j)" and
        a2:"\<forall>j. j \<noteq> i \<and> port_quechannel (pt (locals_' y1 ! j)) = port_quechannel (pt (locals_' y1 ! i)) \<longrightarrow>
                 aux_msg (locals_' x1 ! j) = aux_msg (locals_' y1 ! j)" and
        a3:"(port_queuing (pt (locals_' x1 ! i)))" and 
        a4:" qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! i)))) = Suc i" and
        a5: "length (locals_' x1) = length (locals_' y1)"
  then have len:"length (locals_' x1) = length (locals_' y1)" 
     by auto       
  {fix i1
   assume "i1<length (locals_' x1)"
   have "(port_in_quechannel (pt ((locals_' x1)!i1)) (port_quechannel (pt (locals_' x1 !i))) \<longrightarrow> 
           (aux_msg ((locals_' y1)!i1))= (aux_msg ((locals_' x1)!i1)) \<and> 
         (evnt ((locals_' y1)!i1))= (evnt ((locals_' x1)!i1))) \<and>
         ((pt ((locals_' y1)!i1))= (pt ((locals_' y1)!i1)))" 
   proof (cases "i1=i") 
     case True thus ?thesis using a0 
       by auto
   next
     case False then have evs:"evnt (locals_' y1 ! i1) = evnt (locals_' x1 ! i1) \<and>
                           pt (locals_' y1 ! i1) = pt (locals_' y1 ! i1)"
     using a0 a1 a2 a3 a4 a5 by auto
     { assume "port_in_quechannel (pt ((locals_' x1)!i1)) (port_quechannel (pt (locals_' x1 !i)))"
        then have "port_quechannel (pt ((locals_' x1)!i1)) = (port_quechannel (pt (locals_' x1 !i)))"  
          using port_quechannel by auto
        then have "(aux_msg ((locals_' y1)!i1))= (aux_msg ((locals_' x1)!i1))"
        using a1 a2 False  by fastforce
     } thus ?thesis using evs by auto
   qed          
  } 
  thus ?thesis using len by auto
qed


lemma rely_eq_channel:"
          (port_queuing (pt (locals_' x1 ! i))) \<Longrightarrow>         
          qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! i)))) = Suc i \<Longrightarrow>  
          (Normal x1, Normal y1) \<in> Rely_Send_Receive B i \<Longrightarrow>
          \<forall>ev.(channel_messages (port_quechannel (pt (locals_' x1 ! i)))  (locals_' x1) ev) = 
              (channel_messages (port_quechannel (pt (locals_' y1 ! i)))  (locals_' y1) ev)"
proof-
 assume a0: "(port_queuing (pt (locals_' x1 ! i)))" and
        a1:"qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! i)))) = Suc i" and
        a2:"(Normal x1, Normal y1) \<in> Rely_Send_Receive B i"
  then have f1:"locals_' x1 ! i = locals_' y1 ! i" unfolding Rely_Send_Receive_def by auto
  moreover have f2:" \<forall>j. evnt (locals_' x1 ! j) = evnt (locals_' y1 ! j) \<and> 
             pt (locals_' x1 ! j) = pt (locals_' y1 ! j)" 
    using a2 unfolding Rely_Send_Receive_def by auto
  moreover have f3:"\<forall>j. j \<noteq> i \<and> port_quechannel (pt (locals_' y1 ! j)) = port_quechannel (pt (locals_' y1 ! i)) \<longrightarrow>
                 aux_msg (locals_' x1 ! j) = aux_msg (locals_' y1 ! j)"
    using a2 a1 unfolding Rely_Send_Receive_def by auto
  moreover have f4:"length (locals_' x1) = length (locals_' y1)" 
    using a2 unfolding Rely_Send_Receive_def by auto
  ultimately have "(\<forall>i1<length (locals_' x1).  
             (port_in_quechannel (pt ((locals_' x1)!i1)) (port_quechannel (pt (locals_' x1 !i))) \<longrightarrow> 
             (aux_msg ((locals_' y1)!i1))= (aux_msg ((locals_' x1)!i1)) \<and> 
           (evnt ((locals_' y1)!i1))= (evnt ((locals_' x1)!i1))) \<and>
           ((pt ((locals_' y1)!i1))= (pt ((locals_' y1)!i1)))) \<and>
            length (locals_' x1) = length (locals_' y1)"
    using rely_eq_channel1 a0 a1 by blast
  thus ?thesis using same_channel_messages f2  by fastforce
qed

lemma rely_eq_queue:"
          (port_queuing (pt (locals_' x1 ! i))) \<Longrightarrow>         
          qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! i)))) = Suc i \<Longrightarrow>  
          (Normal x1, Normal y1) \<in> Rely_Send_Receive B i \<Longrightarrow>
          quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i))) = 
          quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !i)))"
proof-
 assume a0: "(port_queuing (pt (locals_' x1 ! i)))" and
        a1:"qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! i)))) = Suc i" and
        a2:"(Normal x1, Normal y1) \<in> Rely_Send_Receive B i"
  thus ?thesis unfolding Rely_Send_Receive_def by fastforce
qed


lemma Channel_spec_rely:"(\<forall>ch. (qmut ((quechannel (communication_' x1)) ch) = 0 \<longrightarrow> ch_spec B ch x1) \<longrightarrow> 
                   (qmut ((quechannel (communication_' y1)) ch) = 0 \<longrightarrow> ch_spec B ch y1)) \<Longrightarrow>
       x1 \<in>channel_spec B \<longrightarrow> y1\<in>channel_spec B"
unfolding channel_spec_def ch_spec_def
by auto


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
    (comm_ex_port_id  ((pt ((\<acute>locals)!i)))) \<and> 
    the (ret_msg ((\<acute>locals)!i)) \<in># 
     (B (port_quechannel (pt ((\<acute>locals)!i))) +                 
        channel_sent_messages (port_quechannel  (pt ((\<acute>locals)!i))) \<acute>locals) 
  \<rbrace>
"

definition Post_Arinc
where                
"Post_Arinc B \<equiv> Invariant B 
"
subsection {* lemmas on stability and reflexivity of Rely_Send*}

lemma reflexive_Rely_Send:
  "i < n \<Longrightarrow> (Normal s, Normal s) \<in> Guarantee_Send_Receive B i"
  unfolding Guarantee_Send_Receive_def by auto

lemma sta_invariant_rely_send:       
 "Sta (Invariant B) (Rely_Send_Receive B i)"
unfolding Invariant_def Sta_def 
proof clarify
  fix i y x'
  assume 
         a1:"(x'::'a vars_scheme) \<in> pre_length_locals" and
         a2:"x' \<in> channel_spec B" and
         a3:"(Normal x', (y::('a vars_scheme, 'b) xstate)) \<in> Rely_Send_Receive B i " 
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_Send_Receive_def by auto
  moreover then have  "y' \<in> pre_length_locals" 
    using a1 a3 unfolding pre_length_locals_def Rely_Send_Receive_def
    by auto
  moreover have "y'\<in>channel_spec B" 
  proof -
    have " (\<forall>ch. (qmut ((quechannel (communication_' x')) ch) = 0 \<longrightarrow> ch_spec B ch x') \<longrightarrow> 
                   (qmut ((quechannel (communication_' y')) ch) = 0 \<longrightarrow> ch_spec B ch y'))"
    using a3 y unfolding Rely_Send_Receive_def
    by auto
    thus ?thesis using a2
     using channel_spec_dest1 channel_spec_intro by blast       
  qed    
  ultimately show "\<exists>y'. y = Normal y' \<and> y' \<in> pre_length_locals \<inter> channel_spec B"
    by auto
qed


lemma sta_ch_spec_mut:" 
           Sta (\<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>
                \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                {x.  ch_spec B (port_quechannel (pt ((locals_' x) ! i))) x})
             (Rely_Send_Receive B i)"
unfolding  Sta_def 
proof clarify
  fix i y x'
  assume
   a0:"ch_spec B (port_quechannel (pt (locals_' (x'::'a vars_scheme) ! i))) x'" and
   a1:"port_queuing (pt (locals_' x' ! i))" and
   a2:"port_get_mutex (communication_' x') (pt (locals_' x' ! i)) = Suc i" and
   a3:"(Normal x', (y::('a vars_scheme, 'b) xstate)) \<in> Rely_Send_Receive B i "  
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_Send_Receive_def by auto
  have eq_chan:" \<forall>ev.(channel_messages (port_quechannel (pt (locals_' x' ! i)))  (locals_' x') ev) = 
              (channel_messages (port_quechannel (pt (locals_' y' ! i)))  (locals_' y') ev)"
  using rely_eq_channel[OF a1 ] using a1 a2 a3 y 
    unfolding port_get_mutex_def queport_get_mutex_def Let_def quechannel_get_mutex_def by fastforce
  also have eq_q:"quechannel (communication_' x') (port_quechannel (pt (locals_' x' !i))) = 
             quechannel (communication_' y') (port_quechannel (pt (locals_' x' !i)))"
  using rely_eq_queue[OF a1]  using a1 a2 a3 y 
    unfolding port_get_mutex_def queport_get_mutex_def Let_def quechannel_get_mutex_def by fastforce
  have eq_locals:"locals_' x' !i = locals_' y'!i" using a3 y unfolding Rely_Send_Receive_def by auto
  have f1:"port_queuing (pt (locals_' y' ! i))" using a1 y a3 unfolding Rely_Send_Receive_def by auto
  have f2:"port_get_mutex (communication_' y') (pt (locals_' y' ! i)) = Suc i"
    using a1 a2 a3 y 
    unfolding Rely_Send_Receive_def port_get_mutex_def 
              queport_get_mutex_def quechannel_get_mutex_def
    by auto
  have f3:"ch_spec B (port_quechannel (pt (locals_' y' ! i))) y'"
    using a0 eq_chan eq_q eq_locals unfolding ch_spec_def channel_received_messages_def channel_sent_messages_def
    by auto
  then show "\<exists>y'. y = Normal y' \<and>
            y' \<in> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                  {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x}"
   using y f1 f2 f3 by auto
qed

lemma sta_send_mod_que:"Sta
          (\<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
           \<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
            B (port_quechannel (pt (\<acute>locals ! i))) + channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals +
            {#msg (\<acute>locals ! i)#} \<and>
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
            B (port_quechannel (pt (\<acute>locals ! i))) + channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
            \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace>)
          (Rely_Send_Receive B i)
" 
unfolding  Sta_def 
proof clarify
  fix i y x'
assume
   a1:"port_queuing (pt (locals_' (x'::'a vars_scheme) ! i))" and
   a2:"port_get_mutex (communication_' x') (pt (locals_' x' ! i)) = Suc i" and
   a3:"(Normal x', (y::('a vars_scheme, 'b) xstate)) \<in> Rely_Send_Receive B i " and  
   a4:"quechannel_get_messages (quechannel (communication_' x') (port_quechannel (pt (locals_' x' ! i)))) =
       B (port_quechannel (pt (locals_' x' ! i))) +
       channel_sent_messages (port_quechannel (pt (locals_' x' ! i))) (locals_' x') -
       channel_received_messages (port_quechannel (pt (locals_' x' ! i))) (locals_' x') +
       {#msg (locals_' x' ! i)#}" and
   a5:"channel_received_messages (port_quechannel (pt (locals_' x' ! i))) (locals_' x') \<subseteq>#
       B (port_quechannel (pt (locals_' x' ! i))) +
       channel_sent_messages (port_quechannel (pt (locals_' x' ! i))) (locals_' x')" and 
   a6:"size (quechannel_get_messages (quechannel (communication_' x') (port_quechannel (pt (locals_' x' ! i)))))
       \<le> quechannel_get_max_bufsize (port_quechannel (pt (locals_' x' ! i)))" 
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_Send_Receive_def by auto
  have eq_chan:" \<forall>ev.(channel_messages (port_quechannel (pt (locals_' x' ! i)))  (locals_' x') ev) = 
              (channel_messages (port_quechannel (pt (locals_' y' ! i)))  (locals_' y') ev)"
    using rely_eq_channel[OF a1 ] using a1 a2 a3 y 
    unfolding port_get_mutex_def queport_get_mutex_def Let_def quechannel_get_mutex_def by fastforce
  also have eq_q:"quechannel (communication_' x') (port_quechannel (pt (locals_' x' !i))) = 
             quechannel (communication_' y') (port_quechannel (pt (locals_' x' !i)))"
  using rely_eq_queue[OF a1]  using a1 a2 a3 y 
    unfolding port_get_mutex_def queport_get_mutex_def Let_def quechannel_get_mutex_def by fastforce
  have eq_locals:"locals_' x' !i = locals_' y'!i" using a3 y unfolding Rely_Send_Receive_def by auto
  have f1:"port_queuing (pt (locals_' y' ! i))" using a1 y a3 unfolding Rely_Send_Receive_def by auto
  have f2:"port_get_mutex (communication_' y') (pt (locals_' y' ! i)) = Suc i"
    using a1 a2 a3 y 
    unfolding Rely_Send_Receive_def port_get_mutex_def 
              queport_get_mutex_def quechannel_get_mutex_def
    by fastforce
  have f3:"quechannel_get_messages (quechannel (communication_' y') (port_quechannel (pt (locals_' y' ! i)))) =
       B (port_quechannel (pt (locals_' y' ! i))) +
       channel_sent_messages (port_quechannel (pt (locals_' y' ! i))) (locals_' y') -
       channel_received_messages (port_quechannel (pt (locals_' y' ! i))) (locals_' y') +
       {#msg (locals_' y' ! i)#} \<and>
       channel_received_messages (port_quechannel (pt (locals_' y' ! i))) (locals_' y') \<subseteq>#
       B (port_quechannel (pt (locals_' y' ! i))) +
       channel_sent_messages (port_quechannel (pt (locals_' y' ! i))) (locals_' y') \<and>
       size (quechannel_get_messages (quechannel (communication_' y') (port_quechannel (pt (locals_' y' ! i)))))
       \<le> quechannel_get_max_bufsize (port_quechannel (pt (locals_' y' ! i)))"
      using a4 a5 a6 eq_chan eq_q eq_locals
      unfolding  channel_received_messages_def channel_sent_messages_def
    by fastforce
  then show "\<exists>y'. y = Normal y' \<and>
            y' \<in> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                 \<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
                   B (port_quechannel (pt (\<acute>locals ! i))) +
                   channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
                   channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals +
                   {#msg (\<acute>locals ! i)#} \<and>
                   channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
                   B (port_quechannel (pt (\<acute>locals ! i))) +
                   channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
                   size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
                   \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace>"
   using y f1 f2 f3 by fastforce
qed

lemma sta_rec_mod_que:"Sta
          (\<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
           \<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
            B (port_quechannel (pt (\<acute>locals ! i))) +
            channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
            {#the (ret_msg (\<acute>locals ! i))#} \<and>
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
            B (port_quechannel (pt (\<acute>locals ! i))) +
            channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
            \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace>)
          (Rely_Send_Receive B i)
" 
unfolding  Sta_def 
proof clarify
  fix i y x' mess
assume
   a1:"port_queuing (pt (locals_' (x'::'a vars_scheme) ! i))" and
   a2:"port_get_mutex (communication_' x') (pt (locals_' x' ! i)) = Suc i" and
   a3:"(Normal x', (y::('a vars_scheme, 'b) xstate)) \<in> Rely_Send_Receive B i " and  
   a4:"quechannel_get_messages (quechannel (communication_' x') (port_quechannel (pt (locals_' x' ! i)))) =
       B (port_quechannel (pt (locals_' x' ! i))) +
       channel_sent_messages (port_quechannel (pt (locals_' x' ! i))) (locals_' x') -
       channel_received_messages (port_quechannel (pt (locals_' x' ! i))) (locals_' x') -
       {#the (ret_msg (locals_' x' ! i))#}" and
   a5:"channel_received_messages (port_quechannel (pt (locals_' x' ! i))) (locals_' x') \<subseteq>#
       B (port_quechannel (pt (locals_' x' ! i))) +
       channel_sent_messages (port_quechannel (pt (locals_' x' ! i))) (locals_' x')" and 
   a6:"size (quechannel_get_messages (quechannel (communication_' x') (port_quechannel (pt (locals_' x' ! i)))))       \<le> quechannel_get_max_bufsize (port_quechannel (pt (locals_' x' ! i)))" 
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_Send_Receive_def by auto
  have eq_chan:" \<forall>ev.(channel_messages (port_quechannel (pt (locals_' x' ! i)))  (locals_' x') ev) = 
              (channel_messages (port_quechannel (pt (locals_' y' ! i)))  (locals_' y') ev)"
    using rely_eq_channel[OF a1 ] using a1 a2 a3 y 
    unfolding port_get_mutex_def queport_get_mutex_def Let_def quechannel_get_mutex_def by fastforce
  also have eq_q:"quechannel (communication_' x') (port_quechannel (pt (locals_' x' !i))) = 
             quechannel (communication_' y') (port_quechannel (pt (locals_' x' !i)))"
  using rely_eq_queue[OF a1]  using a1 a2 a3 y 
    unfolding port_get_mutex_def queport_get_mutex_def Let_def quechannel_get_mutex_def by fastforce
  have eq_locals:"locals_' x' !i = locals_' y'!i" using a3 y unfolding Rely_Send_Receive_def by auto
  have f1:"port_queuing (pt (locals_' y' ! i))" using a1 y a3 unfolding Rely_Send_Receive_def by auto
  have f2:"port_get_mutex (communication_' y') (pt (locals_' y' ! i)) = Suc i"
    using a1 a2 a3 y 
    unfolding Rely_Send_Receive_def port_get_mutex_def 
              queport_get_mutex_def quechannel_get_mutex_def
    by fastforce
  have f3:"quechannel_get_messages (quechannel (communication_' y') (port_quechannel (pt (locals_' y' ! i)))) =
       B (port_quechannel (pt (locals_' y' ! i))) +
       channel_sent_messages (port_quechannel (pt (locals_' y' ! i))) (locals_' y') -
       channel_received_messages (port_quechannel (pt (locals_' y' ! i))) (locals_' y') -
       {#the (ret_msg (locals_' y' ! i))#} \<and>
       channel_received_messages (port_quechannel (pt (locals_' y' ! i))) (locals_' y') \<subseteq>#
       B (port_quechannel (pt (locals_' y' ! i))) +
       channel_sent_messages (port_quechannel (pt (locals_' y' ! i))) (locals_' y') \<and>
       size (quechannel_get_messages (quechannel (communication_' y') (port_quechannel (pt (locals_' y' ! i)))))
       \<le> quechannel_get_max_bufsize (port_quechannel (pt (locals_' y' ! i)))"
      using a4 a5 a6 eq_chan eq_q eq_locals
      unfolding  channel_received_messages_def channel_sent_messages_def
    by fastforce  
  then show "\<exists>y'. y = Normal y' \<and>
            y' \<in> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                  \<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
                   B (port_quechannel (pt (\<acute>locals ! i))) +
                   channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
                   channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
                   {#the (ret_msg (\<acute>locals ! i))#} \<and>
                   channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
                   B (port_quechannel (pt (\<acute>locals ! i))) +
                   channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
                   size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
                   \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace>"
   using y f1 f2 f3 by fastforce
qed

lemma sta_rec_mess_que:"Sta
          (\<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>           
            \<lbrace>\<exists>mess. count
              (channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals
                Receive_Message_Q) mess
             < count (B (port_quechannel (pt (\<acute>locals ! i)))) mess +
               count
                (channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals
                  Send_Message_Q) mess \<and>
                   ret_msg (\<acute>locals ! i) = Some mess\<rbrace>)
          (Rely_Send_Receive B i)
" 
unfolding  Sta_def 
proof clarify
  fix i y x' mess
assume
   a1:"port_queuing (pt (locals_' (x'::'a vars_scheme) ! i))" and
   a2:"port_get_mutex (communication_' x') (pt (locals_' x' ! i)) = Suc i" and
   a3:"(Normal x', (y::('a vars_scheme, 'b) xstate)) \<in> Rely_Send_Receive B i " and     
   a7:"count (channel_messages (port_quechannel (pt (locals_' x' ! i))) (locals_' x')
                Receive_Message_Q) mess < 
       count (B (port_quechannel (pt (locals_' x' ! i)))) mess +
       count (channel_messages (port_quechannel (pt (locals_' x' ! i))) (locals_' x')
                  Send_Message_Q) mess" and
   a8:"ret_msg (locals_' x' ! i) = Some mess"
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_Send_Receive_def by auto
  have eq_chan:" \<forall>ev.(channel_messages (port_quechannel (pt (locals_' x' ! i)))  (locals_' x') ev) = 
              (channel_messages (port_quechannel (pt (locals_' y' ! i)))  (locals_' y') ev)"
    using rely_eq_channel[OF a1 ] using a1 a2 a3 y 
    unfolding port_get_mutex_def queport_get_mutex_def Let_def quechannel_get_mutex_def by fastforce
  also have eq_q:"quechannel (communication_' x') (port_quechannel (pt (locals_' x' !i))) = 
             quechannel (communication_' y') (port_quechannel (pt (locals_' x' !i)))"
  using rely_eq_queue[OF a1]  using a1 a2 a3 y 
    unfolding port_get_mutex_def queport_get_mutex_def Let_def quechannel_get_mutex_def by fastforce
  have eq_locals:"locals_' x' !i = locals_' y'!i" using a3 y unfolding Rely_Send_Receive_def by auto
  have f1:"port_queuing (pt (locals_' y' ! i))" using a1 y a3 unfolding Rely_Send_Receive_def by auto
  have f2:"port_get_mutex (communication_' y') (pt (locals_' y' ! i)) = Suc i"
    using a1 a2 a3 y 
    unfolding Rely_Send_Receive_def port_get_mutex_def 
              queport_get_mutex_def quechannel_get_mutex_def
    by fastforce
   have f4:"mess \<in>#
       B (port_quechannel (pt (locals_' y' ! i))) +
       channel_messages (port_quechannel (pt (locals_' y' ! i))) (locals_' y') Send_Message_Q -
       channel_messages (port_quechannel (pt (locals_' y' ! i))) (locals_' y') Receive_Message_Q"
    using a7  eq_chan eq_q eq_locals
      unfolding  channel_received_messages_def channel_sent_messages_def
    by (simp add: in_diff_count)
   have f5: "ret_msg (locals_' y' ! i) = Some mess" using a8 eq_locals by auto
  then show "\<exists>y'. y = Normal y' \<and>
            y' \<in> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>                  
                   \<lbrace>\<exists>mess. count
              (channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals
                Receive_Message_Q) mess
             < count (B (port_quechannel (pt (\<acute>locals ! i)))) mess +
               count
                (channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals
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
by auto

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

method merge1 for a::"('a set)" and b::"('a set)" and c::"('a set)" and d:: "('a set)" and e::"('a set)"=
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
    port_empty_def pre_variable_def queport_empty_def port_full_def queport_full_def Let_def
      quechannel_empty_def quechannel_full_def quechannel_get_current_bufsize_def quechannel_get_max_bufsize_def
      quechannel_get_messages_def Rely_Send_Receive_def Sta_def port_get_mutex_def 
       queport_get_mutex_def quechannel_get_mutex_def)[1]

named_theorems execs
declare sta_invariant_rely_send[execs] and sta_send_mod_que[execs] and  sta_ch_spec_mut[execs] 
        and sta_rec_mess_que[execs] and sta_rec_mod_que[execs]
   


method solve_sta 
  for a::"('a set)" and b::"('a set)" and c::"('a set)" and d::"('a set)" and e::"('a set)" and f::"('a set)"
  = 
(id, (((assoc+)?,split+)+)?, (rem_red+)?,       
      ((merge1 f b c d e)+)?,((merge0 a)+)?, 
      ((match premises in P[thin]:"?a \<inter> ?b = ?a \<inter> ?b"  \<Rightarrow>
          \<open>((merge)+)?,
            (match premises in P'[thin]:"?a = ?a" \<Rightarrow> 
               \<open>insert merge_eq[OF P' P],id,eq,rule Sta_tran1,assumption,
                rule Sta_intro, solve_unfolding,(auto simp add: execs|rule Sta_intro,auto simp add: execs)+\<close>
            ) |
            (auto simp add: execs|rule Sta_intro,auto simp add: execs)+
          \<close>      
     \<bar>P[thin]:"?a=a" \<Rightarrow> \<open>((merge)+)?, 
            (match premises in P'[thin]:"?a = ?b" \<Rightarrow> 
               \<open>insert merge_eq[OF P' P],id,eq,rule Sta_tran1,assumption,
                rule Sta_intro, solve_unfolding,(auto simp add: execs|rule Sta_intro,auto simp add: execs)+\<close>
            ) |
                   (auto simp add: execs|rule Sta_intro,auto simp add: execs)+
          \<close>)|
      (((merge)+)?,id,eq, rule Sta_tran1,assumption, solve_unfolding)?))


abbreviation ab1
where "ab1 B\<equiv> Invariant B"

abbreviation ab2
where "ab2 B \<equiv>\<lambda>i. \<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
            B (port_quechannel (pt (\<acute>locals ! i))) + channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals +
            {#msg (\<acute>locals ! i)#} \<and>
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
            B (port_quechannel (pt (\<acute>locals ! i))) + channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
            \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace>"

abbreviation ab3
where "ab3 B \<equiv> \<lambda>i. {x.  ch_spec B (port_quechannel (pt ((locals_' x) ! i))) x}"

abbreviation ab4
where "ab4 B \<equiv> \<lambda>i. \<lbrace>\<exists>mess. count (channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals
                             Receive_Message_Q) mess < 
                             count (B (port_quechannel (pt (\<acute>locals ! i)))) mess +
                             count (channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals
                             Send_Message_Q) mess \<and>
                           ret_msg (\<acute>locals ! i) = Some mess\<rbrace>"

abbreviation ab5
where "ab5 B \<equiv> \<lambda>i. \<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
            B (port_quechannel (pt (\<acute>locals ! i))) +
            channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
            {#the (ret_msg (\<acute>locals ! i))#} \<and>
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
            B (port_quechannel (pt (\<acute>locals ! i))) +
            channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
            \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace>"

abbreviation ab6
where "ab6 B  \<equiv> \<lambda>i. \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>           
            \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace>"




method solve_sta_rec_send = 
  (match conclusion in "Sta UNIV (?b (i::nat))" for i \<Rightarrow>  
    solve_unfolding
  |match conclusion in "Sta ?r (?b (i::nat))" for i \<Rightarrow>  
     \<open>auto?, solve_sta "ab1 B" "ab2 B i" "ab3 B i" "ab4 B i" "ab5 B i" "ab6 B i"\<close>
  )

lemma sta_rec_mess_que11:"Sta
          (\<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>           
           \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
           \<lbrace>quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))) =
            B (port_quechannel (pt (\<acute>locals ! i))) +
            channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals -
            {#the (ret_msg (\<acute>locals ! i))#} \<and>
            channel_received_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<subseteq>#
            B (port_quechannel (pt (\<acute>locals ! i))) +
            channel_sent_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals \<and>
            size (quechannel_get_messages (quechannel \<acute>communication (port_quechannel (pt (\<acute>locals ! i)))))
            \<le> quechannel_get_max_bufsize (port_quechannel (pt (\<acute>locals ! i)))\<rbrace> \<inter>
            \<lbrace>\<exists>mess. mess \<in>#
                   B (port_quechannel (pt (\<acute>locals ! i))) +
                   channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals Send_Message_Q -
                   channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals Receive_Message_Q \<and>
                   ret_msg (\<acute>locals ! i) = Some mess\<rbrace>)
          (Rely_Send_Receive B i)
" 
apply auto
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
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c_id c. channel_sent_messages c_id \<acute>locals = {#}\<rbrace>"
unfolding Pre_Arinc_def pre_variable_def channel_sent_messages_def Invariant_def
          channel_messages_def pre_length_locals_def set_messages_def 
apply clarify 
apply (subgoal_tac "{i. i < length (locals_' s) \<and>
                        evnt (locals_' s ! i) = Send_Message_Q \<and>
                        port_in_quechannel (pt (locals_' s ! i)) c_id \<and>                        
                        (\<exists>m. aux_msg (locals_' s ! i) = Some m)}  = {}")
by (metis fold_empty,simp)


lemma pre_condition_channel_receive_empty:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c_id c. channel_received_messages c_id \<acute>locals = {#}\<rbrace>"
unfolding Pre_Arinc_def pre_variable_def channel_received_messages_def Invariant_def
          channel_messages_def pre_length_locals_def set_messages_def
apply clarify
apply (subgoal_tac "{i. i < length (locals_' s) \<and>
                 evnt (locals_' s ! i) = Receive_Message_Q \<and>
                 port_in_quechannel (pt (locals_' s ! i)) c_id \<and>  
                 (\<exists>m. aux_msg (locals_' s ! i) = Some m)}  = {}")
by (metis fold_empty,simp)

lemma pre_condition_queue_initial_B:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c. qmut ((quechannel \<acute>communication) c) = 0 \<longrightarrow> 
                            quechannel_get_messages ((quechannel \<acute>communication)  c) = B c\<rbrace>"
proof -
  assume a0:"s\<in>Pre_Arinc B"
  then have "s\<in>\<lbrace> \<forall>c_id. channel_received_messages c_id  \<acute>locals = {#}\<rbrace>"
    using pre_condition_channel_receive_empty by auto
  moreover from a0 have "s\<in>\<lbrace> \<forall>c_id. channel_sent_messages c_id \<acute>locals = {#}\<rbrace>"
    using pre_condition_channel_sent_empty by auto
  moreover have  "s\<in> \<lbrace> \<forall>ch.  qmut ((quechannel \<acute>communication) ch) = 0 \<longrightarrow>
                             quechannel_get_messages ((quechannel \<acute>communication)  ch) = 
                             (B ch + channel_sent_messages ch  \<acute>locals) -
                                  channel_received_messages ch \<acute>locals \<and>
                             (channel_received_messages ch  \<acute>locals) \<subseteq>#
                                (B ch + channel_sent_messages ch \<acute>locals) \<and>
                             (size (quechannel_get_messages ((quechannel \<acute>communication)  ch)) \<le> 
                                quechannel_get_max_bufsize ch) \<rbrace>"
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
by fastforce

lemma same_local:"(pt (locals_' V[i := (locals_' V ! i)
                          \<lparr>ret_msg := port_get_message (communication_' V) (pt (locals_' V ! i))\<rparr>] ! i)) =
       (pt (locals_' V !i))"
by (metis (no_types, lifting) le_eq_less_or_eq linorder_neqE_nat list_update_beyond locals.select_convs(2) locals.surjective locals.update_convs(5) nth_list_update)


subsection {*Guarantee is in Rely*}
text{* we prove that Guarantee j is in Rely i for $j\<noteq>i$ *}
lemma ch_spec_not_ch_id:
  "
  ch_spec B ch x \<Longrightarrow>     
  (quechannel (communication_' x) ch) = (quechannel (communication_' x') ch) \<Longrightarrow>
  ch \<noteq> ch' \<Longrightarrow> 
  ch' = port_quechannel (pt (locals_' x ! i)) \<Longrightarrow> 
  (\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                  pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                  
                  aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i'))) \<Longrightarrow>
   length (locals_' x) =  length (locals_' x') \<Longrightarrow>
   pt ((locals_' x)!i) = pt ((locals_' x')!i)  \<Longrightarrow>  
  ch_spec B ch x'"
proof -
  assume 
         a1:"ch_spec B ch x" and
         a2:"(quechannel (communication_' x) ch) = (quechannel (communication_' x') ch)" and         
         a3:"ch \<noteq> ch'" and
         a4:"ch' = port_quechannel (pt (locals_' x ! i))" and        
         a5:"(\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                  pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                  
                  aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')))" and
         a6:" length (locals_' x) =  length (locals_' x')" and
         a7:"pt ((locals_' x)!i) = pt ((locals_' x')!i)"     
   then have rec_eq:"channel_received_messages ch  (locals_' x') =
       channel_received_messages ch (locals_' x)"
    using not_ch_id_eq_channel[OF a3 a4 a5] unfolding channel_received_messages_def by fastforce
   moreover have sen_eq:"channel_sent_messages ch (locals_' x') =
       channel_sent_messages ch  (locals_' x)"
     using not_ch_id_eq_channel[OF a3 a4 a5 a6 a7]   
     unfolding channel_sent_messages_def by fastforce
   moreover  have "quechannel_get_messages (quechannel (communication_' x) ch) = 
         B ch + channel_sent_messages ch  (locals_' x) - 
           channel_received_messages ch  (locals_' x)"
     using a1  unfolding ch_spec_def by blast
   ultimately have "quechannel_get_messages ((quechannel (communication_' x'))  ch) =
       B ch + channel_sent_messages ch  (locals_' x') -
          channel_received_messages ch  (locals_' x')"
   using a2  by auto
   moreover have "channel_received_messages ch (locals_' x') \<subseteq>#
             B ch + channel_sent_messages ch (locals_' x')" 
      using a1 a3 a4 rec_eq sen_eq 
      unfolding ch_spec_def by fastforce
  moreover have "size (quechannel_get_messages ((quechannel (communication_' x'))  ch)) \<le> 
                  quechannel_get_max_bufsize ch"
  proof - 
    have "size (quechannel_get_messages (quechannel (communication_' x) ch)) \<le> quechannel_get_max_bufsize ch"
      using a1 unfolding ch_spec_def by blast
    thus ?thesis using a2 by auto     
  qed
  ultimately have "ch_spec B ch x'"  
   by (simp add: a2 quechannel_get_messages_def ch_spec_def) 
 thus ?thesis by auto
qed

lemma channel_spec_not_ch_id:
  "
  (qmut ((quechannel (communication_' x))  ch) = 0 \<longrightarrow>
  ch_spec B ch x) \<Longrightarrow>     
  (quechannel (communication_' x) ch) = (quechannel (communication_' x') ch) \<Longrightarrow>
  ch \<noteq> ch' \<Longrightarrow>
  ch' = port_quechannel (pt (locals_' x ! i)) \<Longrightarrow>
  (\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                  pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                  
                  aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i'))) \<Longrightarrow>
   length (locals_' x) =  length (locals_' x') \<Longrightarrow>
   pt ((locals_' x)!i) = pt ((locals_' x')!i)  \<Longrightarrow>   
  qmut ((quechannel (communication_' x'))  ch) = 0 \<longrightarrow>
  ch_spec B ch x'"
proof -
  assume 
         a1:"(qmut ((quechannel (communication_' x))  ch) = 0 \<longrightarrow>
             ch_spec B ch x)" and
         a2:"(quechannel (communication_' x) ch) = (quechannel (communication_' x') ch)" and         
         a3:"ch \<noteq> ch'" and
         a4:"ch' = port_quechannel (pt (locals_' x ! i))" and        
         a5:"(\<forall>i'. (i'\<noteq>i \<longrightarrow>  evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                  pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                 
                  aux_msg ((locals_' x)!i') = aux_msg ((locals_' x')!i')))" and
         a6:" length (locals_' x) =  length (locals_' x')" and
         a7:"pt ((locals_' x)!i) = pt ((locals_' x')!i)"
  
  {assume ass:"qmut ((quechannel (communication_' x'))  ch) = 0" 
   then have qmut_0:"qmut ((quechannel (communication_' x))  ch) = 0" using a2 by auto
   then have "ch_spec B ch x" using a1 channel_spec_dest2 unfolding Invariant_def by auto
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
 sampchannel (communication_' x1) = sampchannel (communication_' y1) \<Longrightarrow> 
 sampchannel (communication_' x1) =  sampchannel (communication_' y1)
"
by auto



lemma Guar_in_Rely_i3:
"i < n \<Longrightarrow>
 x < n \<Longrightarrow>
 x \<noteq> i \<Longrightarrow>
 a = Normal x1 \<Longrightarrow>
 b = Normal y1 \<Longrightarrow>
 \<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow>
 sampchannel (communication_' x1) = sampchannel (communication_' y1) \<Longrightarrow>
 (\<forall>ch. ch \<noteq> port_quechannel (pt (locals_' x1 ! x)) \<longrightarrow>
      quechannel (communication_' x1) ch = quechannel (communication_' y1) ch) \<Longrightarrow>
 pt (locals_' x1 ! x) = pt (locals_' y1 ! x) \<Longrightarrow>
 ( quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !x)))\<noteq> 
  quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !x))) \<longrightarrow>
      qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !x)))) = x + 1 \<or> 
      qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !x)))) = x + 1 ) \<Longrightarrow>    
  (qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !x)))) \<noteq>
   qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !x)))) \<longrightarrow>
    qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !x)))) = 0 \<or> 
    qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !x)))) = 0 ) \<Longrightarrow>  
  (((qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) = i+1) \<or> 
  (qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !i)))) = i+1)) \<longrightarrow>
     quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i))) = 
     quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !i)))
              )
"
proof(clarify)
  assume a0:" i < n" and
         a1:"x < n" and
         a2:"x \<noteq> i" and
         a3:"a = Normal x1" and
         a4:"b = Normal y1" and
         a5:"\<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j" and
         a6:"sampchannel (communication_' x1) = sampchannel (communication_' y1)" and
         a7:" \<forall>ch. ch \<noteq> port_quechannel (pt (locals_' x1 ! x)) \<longrightarrow>
              quechannel (communication_' x1) ch = quechannel (communication_' y1) ch" and
         a8:"pt (locals_' x1 ! x) = pt (locals_' y1 ! x)" and
         a9:"quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! x))) \<noteq>
             quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 ! x))) \<longrightarrow>
               qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! x)))) = x + 1 \<or>
               qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 ! x)))) = x + 1" and
         a10:"qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! x)))) \<noteq>
              qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 ! x)))) \<longrightarrow>
                qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! x)))) = 0 \<or>
                qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 ! x)))) = 0" and
         a11:"qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! i)))) = i + 1 \<or>
              qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 ! i)))) = i + 1"
 then show
    "quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! i))) =
     quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 ! i))) " 
apply (cases "port_quechannel (pt (locals_' y1 ! i)) = port_quechannel (pt (locals_' y1 ! x))")  
  apply fastforce
  by force
qed


lemma Guar_in_Rely_i4:
"length (locals_' x1) = length (locals_' y1) \<Longrightarrow>
 i < n \<Longrightarrow>
 x < n \<Longrightarrow>
 x \<noteq> i \<Longrightarrow>
 a = Normal x1 \<Longrightarrow>
 b = Normal y1 \<Longrightarrow>
 \<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow>
 sampchannel (communication_' x1) = sampchannel (communication_' y1) \<Longrightarrow>
 \<forall>ch. ch \<noteq> port_quechannel (pt (locals_' x1 ! x)) \<longrightarrow>
      quechannel (communication_' x1) ch = quechannel (communication_' y1) ch \<Longrightarrow>
 pt (locals_' x1 ! x) = pt (locals_' y1 ! x) \<Longrightarrow>  
 (qmut ((quechannel (communication_' x1)) (port_quechannel (pt (locals_' x1 !x)))) = 0 \<longrightarrow> 
      ch_spec B (port_quechannel (pt (locals_' x1 !x))) x1) \<longrightarrow> 
  (qmut ((quechannel (communication_' y1)) (port_quechannel (pt (locals_' y1 !x)))) = 0 \<longrightarrow> 
     ch_spec B (port_quechannel (pt (locals_' y1 !x))) y1) \<Longrightarrow>
  (\<forall>ch. (qmut ((quechannel (communication_' x1)) ch) = 0 \<longrightarrow> ch_spec B ch x1) \<longrightarrow> 
        (qmut ((quechannel (communication_' y1)) ch) = 0 \<longrightarrow> ch_spec B ch y1))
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
 a8:"\<forall>ch. ch \<noteq> port_quechannel (pt (locals_' x1 ! x)) \<longrightarrow>
      quechannel (communication_' x1) ch = quechannel (communication_' y1) ch" and
 a9:"pt (locals_' x1 ! x) = pt (locals_' y1 ! x)" and
 a10:"(qmut ((quechannel (communication_' x1)) (port_quechannel (pt (locals_' x1 !x)))) = 0 \<longrightarrow> 
        ch_spec B (port_quechannel (pt (locals_' x1 !x))) x1) \<longrightarrow> 
     (qmut ((quechannel (communication_' y1)) (port_quechannel (pt (locals_' y1 !x)))) = 0 \<longrightarrow> 
       ch_spec B (port_quechannel (pt (locals_' y1 !x))) y1)"
 then have a7':"(\<forall>i'. (i'\<noteq>x \<longrightarrow>  evnt ((locals_' x1)!i') = evnt ((locals_' y1)!i') \<and>
                  pt ((locals_' x1)!i') = pt ((locals_' y1)!i') \<and>                  
                  aux_msg ((locals_' x1)!i') = aux_msg ((locals_' y1)!i')))"
   by auto
 {fix ch
  have "(qmut ((quechannel (communication_' x1)) ch) = 0 \<longrightarrow> ch_spec B ch x1) \<longrightarrow> 
        (qmut ((quechannel (communication_' y1)) ch) = 0 \<longrightarrow> ch_spec B ch y1)"
  proof (cases "ch = port_quechannel (pt (locals_' x1 ! x))")
    case True thus ?thesis using a10 a9 by fastforce
  next
    case False 
    { 
     assume 
       ch: "(qmut ((quechannel (communication_' x1)) ch) = 0 \<longrightarrow> ch_spec B ch x1)" 
     then have quch_eq:"quechannel (communication_' x1) ch = 
                quechannel (communication_' y1) ch"
       using False a8 by auto
     have "qmut (quechannel (communication_' y1) ch) = 0 \<longrightarrow> ch_spec B ch y1"      
       using channel_spec_not_ch_id[OF ch quch_eq  False _ a7' a1 a9]   by auto
   } thus ?thesis by auto
  qed
 } thus ?thesis by auto
qed

lemma Guar_in_Rely_i5:
"i < n \<Longrightarrow>
 x < n \<Longrightarrow>
 x \<noteq> i \<Longrightarrow>
 a = Normal x1 \<Longrightarrow>
 b = Normal y1 \<Longrightarrow>
 \<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow>
 sampchannel (communication_' x1) = sampchannel (communication_' y1) \<Longrightarrow>
 (\<forall>ch. ch \<noteq> port_quechannel (pt (locals_' x1 ! x)) \<longrightarrow>
      quechannel (communication_' x1) ch = quechannel (communication_' y1) ch) \<Longrightarrow>
 pt (locals_' x1 ! x) = pt (locals_' y1 ! x) \<Longrightarrow>
 ((aux_msg (locals_' x1 !x)) \<noteq>  (aux_msg (locals_' y1 !x)) \<longrightarrow>
    qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !x)))) = x + 1 \<and>
    qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !x)))) = x + 1 ) \<Longrightarrow>   
  (((qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) = i+1) \<or> 
  (qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !i)))) = i+1)) \<longrightarrow>     
      (\<forall>j. j\<noteq>i \<and> (port_quechannel (pt (locals_' x1 !j))) = 
                  (port_quechannel (pt (locals_' x1 !i))) \<longrightarrow> 
           (aux_msg (locals_' x1 !j)) =  (aux_msg (locals_' y1 !j))))
"
proof(clarify)
  fix j
  assume a0:" i < n" and
         a1:"x < n" and
         a2:"x \<noteq> i" and
         a3:"a = Normal x1" and
         a4:"b = Normal y1" and
         a5:"\<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j" and
         a6:"sampchannel (communication_' x1) = sampchannel (communication_' y1)" and
         a7:" \<forall>ch. ch \<noteq> port_quechannel (pt (locals_' x1 ! x)) \<longrightarrow>
              quechannel (communication_' x1) ch = quechannel (communication_' y1) ch" and
         a8:"pt (locals_' x1 ! x) = pt (locals_' y1 ! x)" and
         a9:"((aux_msg (locals_' x1 !x)) \<noteq>  (aux_msg (locals_' y1 !x)) \<longrightarrow>
                qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !x)))) = x + 1 \<and>
                qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !x)))) = x + 1 )" and 
         a10: "j\<noteq>i" and
         a11:"qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 ! i)))) = i + 1 \<or>
              qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 ! i)))) = i + 1 " and
         a12: " (port_quechannel (pt (locals_' x1 !j))) = 
               (port_quechannel (pt (locals_' x1 !i)))"
 then show
    "(aux_msg (locals_' x1 !j)) =  (aux_msg (locals_' y1 !j))" 
   apply (cases "port_quechannel (pt (locals_' y1 ! i)) = port_quechannel (pt (locals_' y1 ! x))")  
  apply fastforce
  by metis
qed


lemma Guar_in_Rely_i:
"i < n \<Longrightarrow> 
 x < n \<Longrightarrow> x \<noteq> i \<Longrightarrow>
 (a::('a vars_scheme, 'b) xstate, b::('a vars_scheme, 'b) xstate) \<in> Guarantee_Send_Receive B x \<Longrightarrow> 
 (a, b) \<in> Rely_Send_Receive B i"
proof-
  assume a0:"i<n" and
         a1:"x<n" and
         a2:"x\<noteq>i" and
         a3:"(a,b) \<in> Guarantee_Send_Receive B x"
 then obtain x1 y1 where
 a3:"a = Normal x1 \<and>
  b = Normal y1" and
  a3':"(\<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j) \<and>
  sampchannel (communication_' x1) = sampchannel (communication_' y1) \<and>
 length (locals_' x1) = length (locals_' y1) \<and> 
  (\<forall>ch. ch \<noteq> port_quechannel (pt (locals_' x1 ! x)) \<longrightarrow>
        quechannel (communication_' x1) ch = quechannel (communication_' y1) ch) \<and>
  pt (locals_' x1 ! x) = pt (locals_' y1 ! x) \<and> (evnt (locals_' x1 !x) = evnt (locals_' y1 !x)) \<and> 
  (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !x)))\<noteq> 
  quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !x))) \<longrightarrow>
    qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !x)))) = x + 1 \<or> 
    qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !x)))) = x + 1 ) \<and> 
 ((aux_msg (locals_' x1 !x)) \<noteq>  (aux_msg (locals_' y1 !x)) \<longrightarrow>
    qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !x)))) = x + 1 \<and>
    qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !x)))) = x + 1 ) \<and>
 (qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !x)))) \<noteq>
  qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !x)))) \<longrightarrow>
    qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !x)))) = 0 \<or> 
    qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' y1 !x)))) = 0 ) \<and>
 ((qmut ((quechannel (communication_' x1)) (port_quechannel (pt (locals_' x1 !x)))) = 0 \<longrightarrow> 
             ch_spec B (port_quechannel (pt (locals_' x1 !x))) x1) \<longrightarrow> 
  (qmut ((quechannel (communication_' y1)) (port_quechannel (pt (locals_' y1 !x)))) = 0 \<longrightarrow> 
                    ch_spec B (port_quechannel (pt (locals_' y1 !x))) y1)) "
   unfolding Guarantee_Send_Receive_def by fastforce
 then have "(locals_' x1)!i = (locals_' y1)!i \<and> 
            length (locals_' x1) = length (locals_' y1)" 
   using Guar_in_Rely_i1 a0 a1 a2 by auto
 moreover have "sampchannel (communication_' x1) =  sampchannel (communication_' y1)" 
   using Guar_in_Rely_i2 a0 a1 a2 a3 a3' by auto
 moreover have "((qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) = i+1)
              \<or> (qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !i)))) = i+1)) \<longrightarrow>
                   quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i))) = 
                   quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !i)))"
   using Guar_in_Rely_i3  a0 a1 a2 a3 a3' by blast
 moreover have "((qmut (quechannel (communication_' x1) (port_quechannel (pt (locals_' x1 !i)))) = i+1)
                \<or> (qmut (quechannel (communication_' y1) (port_quechannel (pt (locals_' x1 !i)))) = i+1)) \<longrightarrow>
                  (\<forall>j. j\<noteq>i \<and> (port_quechannel (pt (locals_' x1 !j))) = 
                              (port_quechannel (pt (locals_' x1 !i))) \<longrightarrow> 
                         (aux_msg (locals_' x1 !j)) =  (aux_msg (locals_' y1 !j)))"
   using Guar_in_Rely_i5  a0 a1 a2 a3 a3' by blast
 moreover have 
     "(\<forall>ch. (qmut ((quechannel (communication_' x1)) ch) = 0 \<longrightarrow> ch_spec B ch x1) \<longrightarrow> 
            (qmut ((quechannel (communication_' y1)) ch) = 0 \<longrightarrow> ch_spec B ch y1))"
   using Guar_in_Rely_i4[of x1 y1 i x a b B] a0 a1 a2 a3 a3' by fastforce      
 moreover have
   "(\<forall>j.  (evnt (locals_' x1 !j) = evnt (locals_' y1 !j)) \<and>
          (pt (locals_' x1 !j) = pt (locals_' y1 !j)))" using a3 a3' a0 a1 a2 by metis
 ultimately show ?thesis unfolding Rely_Send_Receive_def
    using a3  by fastforce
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
      (send_names !i) sat [ab1 B \<inter> pre_variable i \<inter>
                          \<lbrace>evnt (\<acute>locals ! i) =
                         Send_Message_Q\<rbrace>, Rely_Send_Receive B
          i, Guarantee_Send_Receive B i, Post_Arinc B,UNIV]"
     apply (rule Call,(auto simp add: Norm_def pre_variable_def 
                                 lemma_send_in_\<Gamma> 
                                 send_body_def 
                                 send_q_message_body_def 
                                 parameterized_event_body_def send_q_message_i_def reflexive_Rely_Send 
                                  Int_assoc
                                 ))    
  apply  solve_sta_rec_send                
      apply (rule If,(auto simp add: reflexive_Rely_Send))
    apply solve_sta_rec_send
      apply (rule Basic,(auto simp add: modify_ret_send_guarantee                         
                        Post_Arinc_def modify_ret_inv pre_variable_def 
                        exist_channel_port))   
  apply solve_sta_rec_send+
      apply (rule Seq[where q="Invariant B \<inter>
                                    (\<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace>) \<inter>
                                    - \<lbrace>port_sour (pt (\<acute>locals ! i)) \<longrightarrow>
                                       port_queuing (pt (\<acute>locals ! i)) \<longrightarrow>
                                       \<not> port_in_part (current (\<acute>locals ! i))
                                           (pt (\<acute>locals !
                                                i))\<rbrace>  \<inter> 
                                      \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = (Suc i)\<rbrace> \<inter>
                                      {x.  ch_spec B (port_quechannel (pt ((locals_' x) ! i))) x}"], 
            (auto simp add: reflexive_Rely_Send))
    apply solve_sta_rec_send+
        apply (rule Await)           
    apply solve_sta_rec_send+
    apply vcg
    apply (simp add: )             
      apply (subgoal_tac "\<forall>c f. sampchannel (c::communication) = sampchannel (quechannel_update f c)")
    prefer 2 apply simp
  apply (auto simp add: modify_mutex_send_guarantee modify_mut_inv modify_mutex_ch_spec port_get_set_mutex)
      apply (rule If, auto simp add: reflexive_Rely_Send) 
    apply solve_sta_rec_send 
        apply (rule Seq [where q="(ab1 B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
      {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x})"], (auto simp add: reflexive_Rely_Send))
      apply solve_sta_rec_send+
            apply (rule Basic)
             apply solve_sta_rec_send+                        
             apply (auto simp add: modify_ret_send_guarantee)[1]
               using modify_ret_inv_ch_spec apply fastforce                   
       apply (rule Basic, auto simp add: modify_mut_zero_inv modify_mutex_zero_send_guarantee)             
     apply  solve_sta_rec_send+    
    apply (rule Seq[where q = "Invariant B"], (auto simp add: reflexive_Rely_Send))         
     apply  solve_sta_rec_send+   
     prefer 2   
     apply (rule Basic,(auto simp add:
                        modify_ret_send_guarantee                         
                        Post_Arinc_def modify_ret_inv pre_variable_def exist_channel_port))  
     apply  solve_sta_rec_send+            
     apply (rule Seq[where q="Invariant B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>
                                \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) =
                                 Suc i\<rbrace> \<inter>
                                {x. ch_spec B (port_quechannel (pt (locals_' x ! i)))
                                     x}"], 
           (auto simp add: reflexive_Rely_Send))         
     apply  solve_sta_rec_send+           
     prefer 2    
     apply (rule Basic, auto simp add: modify_mut_zero_inv modify_mutex_zero_send_guarantee)        
   apply  solve_sta_rec_send+
       apply (rule Seq[where q="Invariant B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace> \<inter>
               \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter> 
               {x. quechannel_get_messages ((quechannel (communication_' x)) (port_quechannel (pt ((locals_' x)!i)))) = 
                   (B (port_quechannel (pt ((locals_' x)!i))) + channel_sent_messages (port_quechannel (pt ((locals_' x)!i)))  (locals_' x)) -
                     channel_received_messages (port_quechannel (pt ((locals_' x)!i))) (locals_' x) + {# msg ((locals_' x)!i) #} \<and>
                     (channel_received_messages (port_quechannel (pt ((locals_' x)!i))) (locals_' x)) \<subseteq>#
                   (B (port_quechannel (pt ((locals_' x)!i))) + channel_sent_messages (port_quechannel (pt ((locals_' x)!i))) (locals_' x)) \<and>
                     (size (quechannel_get_messages ((quechannel  (communication_' x))  (port_quechannel (pt ((locals_' x)!i))))) \<le> 
                     quechannel_get_max_bufsize (port_quechannel (pt ((locals_' x)!i))))}"], 
             (auto simp add: reflexive_Rely_Send))           
    apply  solve_sta_rec_send+     
          apply (rule Basic)
      sorry (*apply  solve_sta_rec_send+
    apply (auto simp add: modify_que_send_guarantee)[1]      
  apply (blast dest: modify_que_post)
        apply (rule Basic) 
    apply  solve_sta_rec_send+
  apply(auto simp add: modify_aux_msg_send_guarantee)[1]
by (blast dest: modify_aux_msg_send_post)*)


lemma receive_correct:"i < n \<Longrightarrow>
         \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                       (receive_names !
                        i) sat [ab1 B \<inter> pre_variable i \<inter>
                                - \<lbrace>evnt (\<acute>locals ! i) = Send_Message_Q\<rbrace> \<inter>
                                \<lbrace>evnt (\<acute>locals ! i) =
                                 Receive_Message_Q\<rbrace>, Rely_Send_Receive B
             i, Guarantee_Send_Receive B i, Post_Arinc B,UNIV]"
 apply (simp add:  Post_Arinc_def pre_variable_def)
   apply (rule Call[where c="(receive_names ! i)"],(auto simp add: Norm_def pre_variable_def 
                                 lemma_receive_in_\<Gamma> 
                                 receive_body_def 
                                 receive_q_message_body_def 
                                 parameterized_event_body_def receive_q_message_i_def reflexive_Rely_Send                                   Int_assoc
                                 ))
   apply solve_sta_rec_send
   apply (rule If,(auto simp add:reflexive_Rely_Send))
   apply solve_sta_rec_send
   apply (rule Basic,(auto simp add:
                        modify_ret_msg_guarantee 
                        sta_invariant_rely_send 
                        Post_Arinc_def modify_ret_msg_inv pre_variable_def exist_channel_port))   
   apply solve_sta_rec_send
   apply (rule Seq[where q="Invariant B \<inter>
                            (\<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
                            - \<lbrace>port_dest (pt (\<acute>locals ! i)) \<longrightarrow>
                               port_queuing (pt (\<acute>locals ! i)) \<longrightarrow>
                              \<not> port_in_part (current (\<acute>locals ! i))
                                           (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                             \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = (Suc i)\<rbrace> \<inter>
                             {x.  ch_spec B (port_quechannel (pt ((locals_' x) ! i))) x}"])
   apply(auto simp add: reflexive_Rely_Send)     
     apply solve_sta_rec_send+       
       apply (rule Await)
         apply solve_sta_rec_send+            
       apply vcg
       apply (simp add: )             
         apply (subgoal_tac "\<forall>c f. sampchannel (c::communication) = sampchannel (quechannel_update f c)")
         prefer 2
       apply simp
     apply (auto simp add: modify_mutex_send_guarantee modify_mut_inv modify_mutex_ch_spec port_get_set_mutex)
     apply (rule If, auto simp add: reflexive_Rely_Send) 
     apply solve_sta_rec_send
           apply (rule Seq[where q="(ab1 B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> 
                                     \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                                     {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x})"], 
                  (auto simp add: reflexive_Rely_Send))
           apply solve_sta_rec_send+
               apply (rule Basic)
           apply solve_sta_rec_send+
           apply (auto simp add: modify_ret_msg_guarantee)[1]         
           using modify_ret_msg_inv_ch_spec apply fastforce                
     apply (rule Basic, auto simp add: modify_mut_zero_inv modify_mutex_zero_send_guarantee)             
   apply solve_sta_rec_send+
       apply (rule Seq[where q="Invariant B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter>
                                \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) =
                                 Suc i\<rbrace> \<inter>
                                {x. ch_spec B (port_quechannel (pt (locals_' x ! i)))
                                     x}"], (auto simp add: reflexive_Rely_Send))       
     apply solve_sta_rec_send+
     prefer 2 
     apply (rule Basic, auto simp add: modify_mut_zero_inv modify_mutex_zero_send_guarantee)           
   apply solve_sta_rec_send+
       apply (rule Seq[where q="Invariant B \<inter> \<lbrace>port_queuing (pt (\<acute>locals ! i))\<rbrace> \<inter> \<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace> \<inter>
               \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter> 
             {x. quechannel_get_messages ((quechannel (communication_' x)) (port_quechannel (pt ((locals_' x)!i)))) = 
            (B (port_quechannel (pt ((locals_' x)!i))) + channel_sent_messages (port_quechannel (pt ((locals_' x)!i)))  (locals_' x)) -
                channel_received_messages (port_quechannel (pt ((locals_' x)!i))) (locals_' x) - {# the (ret_msg ((locals_' x)!i)) #} \<and>
          (channel_received_messages (port_quechannel (pt ((locals_' x)!i))) (locals_' x)) \<subseteq>#
             (B (port_quechannel (pt ((locals_' x)!i))) + channel_sent_messages (port_quechannel (pt ((locals_' x)!i))) (locals_' x)) \<and>
          (size (quechannel_get_messages ((quechannel  (communication_' x))  (port_quechannel (pt ((locals_' x)!i))))) \<le> 
             quechannel_get_max_bufsize (port_quechannel (pt ((locals_' x)!i))))} \<inter>
               {x. \<exists>mess. mess \<in># B (port_quechannel (pt ((locals_' x)!i))) + channel_messages (port_quechannel (pt ((locals_' x)!i))) (locals_' x) Send_Message_Q -  
                          channel_messages (port_quechannel (pt ((locals_' x)!i))) (locals_' x) Receive_Message_Q \<and>
                          ret_msg (locals_' x!i) = Some mess}"], (auto simp add: reflexive_Rely_Send))           
     apply solve_sta_rec_send+
     prefer 2    
          apply (rule Basic)
      apply solve_sta_rec_send+
    apply (simp add:Guarantee_Send_Receive_def Invariant_def 
        pre_length_locals_def port_get_mutex_def queport_get_mutex_def Let_def
        quechannel_get_mutex_def port_insert_message_def queport_insert_messages_def
        quechannel_insert_message_def)
    using modify_aux_msg_rec_post apply auto[1]
      sorry (*apply (rule Seq[where q="Invariant B \<inter>
                                           (\<lbrace>aux_msg (\<acute>locals ! i) = None\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) = Receive_Message_Q\<rbrace>) \<inter>
                                           - \<lbrace>port_dest (pt (\<acute>locals ! i)) \<longrightarrow>
                                              port_queuing (pt (\<acute>locals ! i)) \<longrightarrow>
                                              \<not> port_in_part (current (\<acute>locals ! i)) (pt (\<acute>locals ! i))\<rbrace> \<inter>
                                           \<lbrace>port_get_mutex \<acute>communication (pt (\<acute>locals ! i)) = Suc i\<rbrace> \<inter>
                                           {x. ch_spec B (port_quechannel (pt (locals_' x ! i))) x} \<inter>
                                           - \<lbrace>port_empty \<acute>communication
                                               (pt (\<acute>locals !
                                                    i))\<rbrace> \<inter> \<lbrace>\<exists>mess. mess \<in>#
                                              B (port_quechannel (pt (\<acute>locals ! i))) +
                                              channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals
                                               Send_Message_Q -
                                              channel_messages (port_quechannel (pt (\<acute>locals ! i))) \<acute>locals
                                               Receive_Message_Q \<and>
                                              ret_msg (\<acute>locals ! i) =
                                              Some mess\<rbrace>"], (auto simp add: reflexive_Rely_Send))
      apply solve_sta_rec_send+
        apply (rule Basic) 
     apply solve_sta_rec_send+ 
   apply (simp add:Guarantee_Send_Receive_def Invariant_def 
        pre_length_locals_def port_get_mutex_def queport_get_mutex_def Let_def
        quechannel_get_mutex_def port_remove_message_def queport_remove_message_def 
       quechannel_remove_message_def)
     using mod_ret_mes_in_que apply auto[1]        
   apply (rule Basic) 
   apply solve_sta_rec_send+
   apply (simp add:Guarantee_Send_Receive_def Invariant_def 
        pre_length_locals_def port_get_mutex_def queport_get_mutex_def Let_def
        quechannel_get_mutex_def port_remove_message_def queport_remove_message_def 
       quechannel_remove_message_def)       
by (fastforce dest: remove_que_post )*)

lemma execute:
   "i < n \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [ab1 B \<inter> pre_variable i, 
                                       Rely_Send_Receive B i, 
                                       Guarantee_Send_Receive B i, Post_Arinc B,UNIV]"   
unfolding execute_service_def  
      apply (rule If, auto simp add: Sta_intro reflexive_Rely_Send)  
    apply solve_sta_rec_send  
  apply (simp add: send_correct)    
      apply (rule If, auto simp add: reflexive_Rely_Send)   
    apply  solve_sta_rec_send
  apply (simp add:receive_correct)       
by (rule Conseq, clarify,metis Evnt.exhaust)

lemma Send_Receive_Correct:
 "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
    (COBEGIN SCHEME [0 \<le> i < n]
      (execute_service i, pre_i B i,
      Rely_Send_Receive B i, Guarantee_Send_Receive B i,
      Post_Arinc B, \<lbrace> True \<rbrace>)
     COEND)
  SAT [Pre_Arinc B, Rely_System,
  \<lbrace> True \<rbrace>, Post_Arinc B, \<lbrace> True \<rbrace>]"
  apply (subgoal_tac "n>0")
  apply (rule Parallel)              
      apply (auto simp add: Pre_def Rely_def Com_def Guar_def Post_def Abr_def,
             (auto simp add: Rely_System_def Rely_Send_Receive_def)[1] , metis ch_spec_def)       
      apply (auto simp add: Guar_in_Rely_i Pre_Arinc_def pre_i_def)      
       unfolding execute_service_def            
       apply (rule If, auto simp add: Sta_intro reflexive_Rely_Send)  
     apply solve_sta_rec_send  
  apply (simp add: send_correct)    
  apply (rule If, auto simp add: reflexive_Rely_Send)   
     apply  solve_sta_rec_send
      apply (simp add:receive_correct)       
    apply (rule Conseq, clarify,metis Evnt.exhaust)                 
by ( simp add: same_local n_n)+
end
end