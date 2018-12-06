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
theory ArincMultiCoreServices_axiom_await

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

definition que_pred_ind :: "quechannel \<Rightarrow> communication \<Rightarrow> locals list \<Rightarrow> 
                        Evnt \<Rightarrow> nat set \<Rightarrow> bool"
where
"que_pred_ind ch c ls ev s \<equiv>
  \<forall>i\<in>s. (i<length ls) \<and> evnt (ls!i) = ev \<and>           
         port_in_quechannel (pt (ls!i)) ch \<and>
         (\<exists>m. (aux_msg (ls!i)) = Some m)
"
definition set_messages 
where
"set_messages ch c ls ev \<equiv> 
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
  "que_pred_ind ch_id c ls ev (set_messages ch_id c ls ev)"
 unfolding set_messages_def que_pred_ind_def 
 by fastforce


definition channel_messages :: "quechannel \<Rightarrow> communication \<Rightarrow> locals list \<Rightarrow> 
                                     Evnt \<Rightarrow> Message multiset"
where
"channel_messages ch_id c ls ev \<equiv>     
  let set_m = set_messages ch_id c ls ev in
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
      
   from insert(4) have "que_pred_ind ch_id c ls' ev as" 
        unfolding que_pred_ind_def by fastforce
   then have a2: "Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#} as =
              Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls' ! i))#}) {#} as"
     using insert by auto 
   show ?case using  a0  a2 insert(1-2,4)
     unfolding que_pred_ind_def
   proof -
     assume a1: "\<forall>i\<in>insert a as. i < length ls' \<and> evnt (ls' ! i) = ev \<and> port_in_quechannel (pt (ls' ! i)) ch_id \<and> (\<exists>m. aux_msg (ls' ! i) = Some m)"
     { fix mm :: "Message multiset" and nn :: nat
       have "aux_msg (ls ! a) = aux_msg (ls' ! a)"
         using a1 by (simp add: a0)
       then have "Finite_Set.fold (\<lambda>n m. m + {#the (aux_msg (ls ! n))#}) {#} (insert a as) = Finite_Set.fold (\<lambda>n m. m + {#the (aux_msg (ls' ! n))#}) {#} (insert a as) \<or> mm + {#the (aux_msg (ls ! nn))#} = mm + {#the (aux_msg (ls' ! nn))#}"
         by (metis (no_types) \<open>a \<notin> as\<close> \<open>finite as\<close> a2 com.fold_fun_left_comm com.fold_insert2) }
     then show ?thesis
       by presburger
   qed   
  qed
  also have "(set_messages ch_id c ls ev) = (set_messages ch_id c ls' ev)"
    using a0 eq_set_message[of ls ls' ch_id c ev] by auto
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

 
lemma size_channel_messages_small_ls:
"size (channel_messages ch_id c ls ev) \<le> (length ls)"
unfolding channel_messages_def sorry (*
proof(simp)  
  note x = size_fold_f_card[OF finite_set_msg]  
  then show "size (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#}
            (set_messages ch_id c ls ev)) \<le> length ls"
 using  card_set_less_ls[of ch_id c ls ev] unfolding set_messages_def
 by metis
qed               *)

lemma in_channel_local: 
  "que_pred_ind ch c ls ev (set_messages ch c ls ev ) \<Longrightarrow>
   x \<in># channel_messages ch c ls ev \<Longrightarrow>    
   \<exists>i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
        port_in_quechannel (pt (ls!i)) ch \<and>
       (aux_msg (ls!i)) = Some x "
unfolding channel_messages_def set_messages_def sorry (*
proof (simp)  
  assume a0:"x\<in>#Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (ls ! i))#}) {#}
             {i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
                  port_in_quechannel (pt (ls!i)) ch \<and>
                 (\<exists>m. aux_msg (ls ! i) = Some m)}"
  assume a1: "que_pred_ind ch c ls ev {i. (i<length ls) \<and> evnt (ls!i) = ev \<and> 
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
      from insert(4) have "que_pred_ind ch c ls ev as" 
        unfolding que_pred_ind_def by fastforce  
      thus ?thesis using a0 insert(3) by fastforce
    qed     
  qed
  }
  then show ?thesis by auto
qed*)

lemma in_set_messages_in_channel: 
  "que_pred_ind ch_id c ls ev (set_messages ch_id c ls ev ) \<Longrightarrow>
   i \<in> (set_messages ch_id c ls ev ) \<Longrightarrow>
   the (aux_msg (ls!i)) \<in># channel_messages ch_id c ls ev"
proof -
  assume a0:"que_pred_ind ch_id c ls ev (set_messages ch_id c ls ev )" and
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
        thus ?thesis using True insert
        by (metis add_mset_add_single com.fold_insert_remove union_single_eq_member) 
      next 
        case False
        then have "i\<in>as" using insert by fastforce
        also have "que_pred_ind ch_id c ls ev as" 
          using insert unfolding que_pred_ind_def by blast
        ultimately show ?thesis using insert by (metis com.fold_insert union_iff)
      qed
    qed
qed

definition channel_sent_messages :: "quechannel \<Rightarrow> communication \<Rightarrow> locals list \<Rightarrow> Message multiset"
where                                      
"channel_sent_messages ch_id c ls \<equiv> channel_messages ch_id c ls Send_Message_Q"

definition channel_received_messages :: "quechannel \<Rightarrow> communication \<Rightarrow> locals list \<Rightarrow> Message multiset"
where
"channel_received_messages ch_id c ls \<equiv> channel_messages ch_id c ls Receive_Message_Q"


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
     AWAIT True         
       IF\<^sub>s port_full \<acute>communication (pt ((\<acute>locals)!i))  THEN          
         \<acute>locals :==\<^sub>s \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := 1\<rparr>)]
       ELSE
         \<acute>communication :==\<^sub>s 
            port_insert_message \<acute>communication
              (pt (\<acute>locals!i)) (msg (\<acute>locals!i))  ;;\<^sub>s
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
    (IF (\<not> (comm_ex_port_id  ((pt ((\<acute>locals)!i))))) \<or>
       (\<not> (port_queuing (pt (\<acute>locals!i)))) \<or>  
       (\<not> (port_dest (pt (\<acute>locals!i)))) \<or>
       (\<not> port_in_part (current (\<acute>locals!i)) (pt (\<acute>locals!i)))
   THEN
        \<acute>locals :== \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_msg := None\<rparr>)]
   ELSE       
     AWAIT True            
        IF\<^sub>s port_empty \<acute>communication (pt ((\<acute>locals)!i))   THEN            
         \<acute>locals :==\<^sub>s \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_msg := None\<rparr>)]
        ELSE 
          \<acute>locals :==\<^sub>s 
            \<acute>locals[i:=((\<acute>locals!i)
                         \<lparr>ret_msg := port_get_message \<acute>communication (pt (\<acute>locals!i))  \<rparr>)] ;;\<^sub>s          
          \<acute>communication :==\<^sub>s 
              port_remove_message \<acute>communication (pt (\<acute>locals!i))  (the (ret_msg (\<acute>locals!i)))  ;;\<^sub>s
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

definition channel_spec
where
"channel_spec B \<equiv>
  \<lbrace> \<forall>ch.  quechannel_get_messages ((quechannel \<acute>communication)  ch) = 
            (B ch + channel_sent_messages ch \<acute>communication \<acute>locals) -
                channel_received_messages ch \<acute>communication \<acute>locals \<and>
          (channel_received_messages ch \<acute>communication \<acute>locals) \<subseteq>#
             (B ch + channel_sent_messages ch \<acute>communication \<acute>locals) \<and>
          (size (quechannel_get_messages ((quechannel \<acute>communication)  ch)) \<le> 
             quechannel_get_max_bufsize ch) \<rbrace>
"

lemma channel_spec_eq:  
    "locals_' x1 = locals_' y1 \<Longrightarrow>
     communication_' x1 = communication_' y1 \<Longrightarrow>
     x1\<in> channel_spec B \<Longrightarrow> y1\<in> channel_spec B"
unfolding channel_spec_def channel_sent_messages_def channel_received_messages_def
          channel_messages_def 
by fastforce

definition Invariant 
where
"Invariant B \<equiv>
 pre_length_locals  \<inter> (channel_spec B)
"

lemma not_queport_full_size:
" x\<in> Invariant B \<Longrightarrow> 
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
     using a0  unfolding Invariant_def channel_spec_def 
   by fastforce
   ultimately show ?thesis unfolding quechannel_get_current_bufsize_def
     by auto           
qed

lemma eq_env_eq_channel:
  "locals_' x1 = locals_' y1 \<Longrightarrow>
     communication_' x1 = communication_' y1 \<Longrightarrow>
     x1\<in> Invariant B \<Longrightarrow> y1\<in> Invariant B"
unfolding Invariant_def pre_length_locals_def 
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
  by (simp,metis)  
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
  by (simp,metis)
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


definition preserves_locals_constr
where
"preserves_locals_constr  \<equiv> 
    {(x,x',i). length (locals_' x) =  length (locals_' x') \<and>
               (\<forall>i'. (i\<noteq>i' \<longrightarrow> (locals_' x)!i' = (locals_' x')!i') \<and>
                     (i=i' \<longrightarrow> evnt ((locals_' x)!i) = evnt ((locals_' x')!i) \<and>
                                pt ((locals_' x)!i) = pt ((locals_' x')!i) \<and>
                                current ((locals_' x)!i) = current ((locals_' x')!i)))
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
             (\<forall>i'. (i\<noteq>i' \<longrightarrow> (locals_' x)!i' = (locals_' x')!i') \<and>
                   (i=i' \<longrightarrow> evnt ((locals_' x)!i) = evnt ((locals_' x')!i) \<and>
                                pt ((locals_' x)!i) = pt ((locals_' x')!i) \<and>
                                current ((locals_' x)!i) = current ((locals_' x')!i)))
                               "
  unfolding preserves_locals_constr_def by auto
  then have l:"length (locals_' x') =  length (locals_' x)" by auto
  have "(\<forall>i'. (i\<noteq>i' \<longrightarrow> (locals_' x')!i' = (locals_' x)!i') \<and>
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
   {(x,x',ch). (sampchannel (communication_' x) = sampchannel (communication_' x')) \<and>
               (\<forall>ch'. ch\<noteq>ch' \<longrightarrow> (quechannel (communication_' x) ch') = 
                                  (quechannel (communication_' x') ch'))}
"

lemma preserv_comm_sim_a1: "(x,x',ch) \<in> preserves_comm_constr \<Longrightarrow>
       (x',x,ch) \<in> preserves_comm_constr"
proof -
  {
   assume a0:"(x,x',ch) \<in> preserves_comm_constr" 
   then have samp:"sampchannel (communication_' x) = sampchannel (communication_' x')"
     unfolding preserves_comm_constr_def by auto
   then have channels:
   "(\<forall>ch'. (ch\<noteq>ch'\<longrightarrow> (quechannel (communication_' x)) ch' =  (quechannel (communication_' x')) ch'))"
     using a0 unfolding preserves_comm_constr_def by auto  
    then show "(x',x,ch) \<in> preserves_comm_constr"
    using samp
    unfolding preserves_comm_constr_def by fastforce    
  }
qed

lemma preserv_comm_sim:"(x',x,ch) \<in> preserves_comm_constr \<longleftrightarrow>
       (x,x',ch) \<in> preserves_comm_constr"
using preserv_comm_sim_a1
by metis 

lemma preserves_comm_D1:"
       (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>
       sampchannel (communication_' x) = sampchannel (communication_' x')"
unfolding preserves_comm_constr_def
by fastforce

lemma preserves_comm_D2:"
       (x,x',ch_id)\<in> preserves_comm_constr \<Longrightarrow>
       \<forall>ch_id'. ch_id\<noteq>ch_id' \<longrightarrow> (quechannel (communication_' x)) ch_id' =  
                                 (quechannel (communication_' x')) ch_id'"
unfolding preserves_comm_constr_def
by auto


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


lemma  update_same_queue:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  evnt (locals_' x ! i) = op_type \<Longrightarrow>      
  port_queuing (pt (locals_' x ! i)) \<Longrightarrow>  
  ch = port_quechannel (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>  
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>                                 
      channel_messages ch (communication_' x) (locals_' x) op_type + {# mess #}  =
              channel_messages ch(communication_' x') (locals_' x') op_type
"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = op_type" and
       a3: "port_queuing (pt (locals_' x ! i))" and      
       a4: "ch = port_quechannel (pt (locals_' x ! i))" and
       a5: "aux_msg (locals_' x ! i) = None" and       
       a6:  "(x,x',i) \<in> preserves_locals_constr" and
       a7: "aux_msg ((locals_' x')!i) = Some mess"         
  have other_locals_eq:"\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x ! j) = (locals_' x' ! j)"
  using preserves_locals_D2[OF a6]  by fastforce  
  have i_not_set:"i\<notin>(set_messages ch (communication_' x) (locals_' x) op_type)" 
    unfolding set_messages_def using a5 by auto  
  have "channel_messages ch (communication_' x) (locals_' x) op_type + {# mess #} =
         channel_messages ch (communication_' x') (locals_' x') op_type"    
  proof -
    have finite:"finite (set_messages ch (communication_' x) (locals_' x) op_type)"
      unfolding set_messages_def using finite_set_msg by fastforce
    have "(set_messages ch (communication_' x') (locals_' x') op_type) =
          (set_messages ch (communication_' x) (locals_' x) op_type) \<union> {i}"
    proof
      { fix i' 
        assume "i' \<in> set_messages ch (communication_' x') (locals_' x') op_type"
        then have i_set: "(i'<length (locals_' x')) \<and> evnt ((locals_' x')!i') = op_type \<and> 
                    port_in_quechannel (pt (locals_' x' ! i')) ch \<and>                     
                    (\<exists>m. (aux_msg ((locals_' x')!i')) = Some m)"
          unfolding set_messages_def by auto
        then have "i' \<in> set_messages ch (communication_' x) (locals_' x) op_type \<union> {i}"
        proof (cases "i'=i")
          case True thus ?thesis by auto            
        next
          case False 
            then have "i' < length (locals_' x)"
              using preserves_locals_D1[OF a6] i_set by auto             
            moreover have "evnt (locals_' x ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x ! i') = Some m)"
              using preserves_locals_D2[OF a6] i_set False by auto                           
            moreover have "port_in_quechannel (pt ((locals_' x)!i')) ch"
              by (simp add: False i_set other_locals_eq)                        
            ultimately show ?thesis 
             unfolding set_messages_def  
             by auto 
        qed         
      }thus  " set_messages ch (communication_' x') (locals_' x') op_type
             \<subseteq> set_messages ch (communication_' x) (locals_' x) op_type \<union> {i}"
      by auto
    next
      { fix i'
        assume i_in_messages:"i' \<in> set_messages ch (communication_' x) (locals_' x) op_type \<union> {i}"         
        then have "i' \<in> set_messages ch (communication_' x') (locals_' x') op_type"
        proof (cases "i'=i")
           case True 
           have aux_msg_eq:"\<forall>i\<in>(set_messages ch (communication_' x) (locals_' x) op_type).
             aux_msg ((locals_' x)!i) = aux_msg ((locals_' x')!i)"
             using other_locals_eq i_not_set by fastforce
           have eq_port_id_ch:"port_in_quechannel (pt (locals_' x' ! i)) ch"
             using a3 a4 a6 preserves_locals_D3 port_queuing_channel by fastforce                                     
           then show i_set_mess_x':"i'\<in>(set_messages ch (communication_' x') (locals_' x') op_type)" 
             unfolding set_messages_def 
           using  True preserves_locals_D1[OF a6] 
                  preserves_locals_D3[OF a6] a0 a2  a7              
             by auto  
        next
           case False 
            then have i_set: "(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = op_type \<and> 
                    port_in_quechannel (pt (locals_' x ! i')) ch \<and>                     
                    (\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
            using i_in_messages unfolding set_messages_def by auto
            then have "i' < length (locals_' x')"
              using preserves_locals_D1[OF a6] i_set by auto             
            moreover have "evnt (locals_' x' ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x' ! i') = Some m)"
              using preserves_locals_D2[OF a6] i_set False by auto                           
            moreover have "port_in_quechannel (pt (locals_' x' ! i')) ch" 
              using False i_set other_locals_eq by auto  
            ultimately show ?thesis using i_set  
             unfolding set_messages_def  
             by force
        qed         
      }thus  "set_messages ch (communication_' x) (locals_' x) op_type \<union> {i}
             \<subseteq>  set_messages ch (communication_' x') (locals_' x') op_type"
      by auto
    qed 
    then have "(set_messages ch (communication_' x') (locals_' x') op_type) =
               insert i  (set_messages ch (communication_' x) (locals_' x) op_type)"
     by fastforce
    then have 
       "(Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#}) 
          (set_messages ch (communication_' x') (locals_' x') op_type)=         
        (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#}) 
          (insert i  (set_messages ch (communication_' x) (locals_' x) op_type))"
       by auto
    also have "(Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#}) 
          (insert i  (set_messages ch (communication_' x) (locals_' x) op_type)) = 
       (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#} 
             (set_messages ch (communication_' x) (locals_' x) op_type))  
          + {#the (aux_msg ((locals_' x') ! i))#}" 
      using com.fold_insert finite i_not_set by auto
    also have "(Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x' ! i))#}) {#} 
             (set_messages ch (communication_' x) (locals_' x) op_type))  
          + {#the (aux_msg ((locals_' x') ! i))#} = 
           (Finite_Set.fold (\<lambda>i ms. ms + {#the (aux_msg (locals_' x ! i))#}) {#} 
             (set_messages ch (communication_' x) (locals_' x) op_type))  
          + {#the (aux_msg ((locals_' x') ! i))#}"   
    using eq_locals_eq_set[OF other_locals_eq i_not_set finite] by auto   
    finally show ?thesis  
      unfolding  channel_messages_def
      using  a0 a7 by auto      
    qed
   thus ?thesis by auto
qed

lemma  update_dif_queue:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  evnt (locals_' x ! i) = ev \<Longrightarrow>
  op_type \<noteq> ev \<Longrightarrow>    
  port_queuing (pt (locals_' x ! i)) \<Longrightarrow> 
  ch = port_quechannel  (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>  
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>                                    
      channel_messages ch (communication_' x) (locals_' x) op_type =
      channel_messages ch (communication_' x') (locals_' x') op_type  
"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = ev" and       
       a3: "port_queuing (pt (locals_' x ! i))" and
       a4: "ch = port_quechannel (pt (locals_' x ! i))" and
       a5: "aux_msg (locals_' x ! i) = None" and
       a6:  " (x,x',i) \<in> preserves_locals_constr" and
       a7: "aux_msg ((locals_' x')!i) = Some mess" and
       a8: "op_type \<noteq> ev"
  
  have other_locals_eq:"\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x ! j) = (locals_' x' ! j)"
  using preserves_locals_D2[OF a6]  by fastforce 
  have i_not_set:"i\<notin>(set_messages ch (communication_' x) (locals_' x) op_type)" 
    unfolding set_messages_def using a5 by auto
  have p_channel_i_ch:"port_in_quechannel  (pt (locals_' x ! i)) ch" 
    using port_queuing_channel[OF a3] a4  by blast
  have "channel_messages ch (communication_' x) (locals_' x) op_type =
        channel_messages ch (communication_' x') (locals_' x') op_type"    
  proof -
    have finite:"finite (set_messages ch (communication_' x) (locals_' x) op_type)"
      unfolding set_messages_def using finite_set_msg by fastforce
    have "(set_messages ch (communication_' x') (locals_' x') op_type) =
          (set_messages ch (communication_' x) (locals_' x) op_type)"
    proof
      { fix i'
        assume "i' \<in> set_messages ch (communication_' x') (locals_' x') op_type"
        then have i_set: "i' < length (locals_' x') \<and>
                          evnt (locals_' x' ! i') = op_type \<and>
                          port_in_quechannel (pt (locals_' x' ! i')) ch \<and> 
                         (\<exists>m. aux_msg (locals_' x' ! i') = Some m)"
          unfolding set_messages_def by auto
        then have "i' \<in> set_messages ch (communication_' x) (locals_' x) op_type"
        proof (cases "i'=i")
          case True thus ?thesis using i_set
            using Evnt.distinct(1) preserves_locals_D3 
                  a2 a6 a8 by fastforce            
        next
          case False 
            then have "i' < length (locals_' x)"
              using preserves_locals_D1[OF a6] i_set by auto             
            moreover have "evnt (locals_' x ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x ! i') = Some m)"
              using preserves_locals_D2[OF a6] i_set False by auto                                      
            moreover have "port_in_quechannel (pt ((locals_' x)!i')) ch" 
              using i_set False other_locals_eq by fastforce
            ultimately show ?thesis using i_set a8 
             unfolding set_messages_def  
             by force 
        qed         
      }thus  " set_messages ch (communication_' x') (locals_' x') op_type
             \<subseteq> set_messages ch (communication_' x) (locals_' x) op_type"
      by auto
    next
      { fix i'
        assume i_in_messages:"i' \<in> set_messages ch (communication_' x) (locals_' x) op_type"         
        then have "i' \<in> set_messages ch (communication_' x') (locals_' x') op_type"
        proof (cases "i'=i")
           case True thus ?thesis
             using Evnt.distinct(1) a2 a8 i_in_messages que_pred_ind_def set_messages_cond 
              by auto  
        next
           case False 
            then have i_set: "(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = op_type \<and> 
                    port_in_quechannel (pt ((locals_' x)!i')) ch \<and>                     
                    (\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
            using i_in_messages unfolding set_messages_def by auto
            then have "i' < length (locals_' x')"
              using preserves_locals_D1[OF a6] i_set by auto             
            moreover have "evnt (locals_' x' ! i') = op_type \<and> 
                          (\<exists>m. aux_msg (locals_' x' ! i') = Some m)"
              using preserves_locals_D2[OF a6] i_set False by auto                          
            moreover have "port_in_quechannel (pt ((locals_' x')!i')) ch" 
              using False other_locals_eq i_set by fastforce                        
            ultimately show ?thesis using i_set a8 
             unfolding set_messages_def  
             by force
        qed         
      }thus  "set_messages ch (communication_' x) (locals_' x) op_type
             \<subseteq>  set_messages ch (communication_' x') (locals_' x') op_type"
      by auto
    qed 
    then have eq_set:"(set_messages ch (communication_' x') (locals_' x') op_type) =
               (set_messages ch (communication_' x) (locals_' x) op_type)"
     by fastforce
    have not_i:"i\<notin> (set_messages ch (communication_' x) (locals_' x) op_type)" 
          unfolding set_messages_def using  preserves_locals_D3 a2 a6 a8 by force    
    show ?thesis unfolding  channel_messages_def
      using  eq_set eq_locals_eq_set[OF other_locals_eq not_i finite]
      by fastforce
    qed thus ?thesis by auto
qed 

lemma not_ch_id_eq_channel:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  ch \<noteq> ch' \<Longrightarrow>
  ch' = port_quechannel (pt (locals_' x ! i)) \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
       channel_messages ch (communication_' x') (locals_' x') ev =
       channel_messages ch (communication_' x) (locals_' x) ev
  "
proof -
  assume a0:"i<length (locals_' x)" and
         a1:"x\<in> Invariant B" and         
         a2:"ch \<noteq> ch'" and
         a3:"ch' = port_quechannel (pt (locals_' x ! i))" and        
         a4:"(x,x',i) \<in> preserves_locals_constr"
 then have a4':"(x',x,i) \<in> preserves_locals_constr" using preserv_locals_sim
   by auto
 have other_locals_eq:"\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x ! j) = (locals_' x' ! j)"
  using preserves_locals_D2[OF a4]  by fastforce
 have not_i:"i\<notin>set_messages ch (communication_' x) (locals_' x) ev"
 proof
   assume set:"i\<in>set_messages ch (communication_' x) (locals_' x) ev"     
   have i_set:"(i<length (locals_' x)) \<and> evnt ((locals_' x)!i) = ev \<and> 
        port_in_quechannel (pt (locals_' x ! i)) ch \<and>
       (\<exists>m. (aux_msg ((locals_' x)!i)) = Some m)"
     using set unfolding set_messages_def by fastforce     
   have same_pt:"pt (locals_' x ! i) =pt (locals_' x' ! i)"
     using i_set a4' preserves_locals_D3 
     by metis
   then have "port_in_quechannel (pt (locals_' x ! i)) ch'"
      using a1 a2 a3 same_pt
      unfolding Invariant_def using i_set port_quechannel by blast  
     then show "False" using i_set a2 exist_only_one_quechannel by blast
 qed
 have finite:"finite (set_messages ch (communication_' x) (locals_' x) ev)"
      unfolding set_messages_def using finite_set_msg by fastforce
 have "set_messages ch (communication_' x') (locals_' x') ev =
       set_messages ch (communication_' x) (locals_' x) ev"
 proof
    {fix i'           
     assume set:"i'\<in>set_messages ch (communication_' x') (locals_' x') ev"     
     have i_set:"(i'<length (locals_' x')) \<and> evnt ((locals_' x')!i') = ev \<and> 
        port_in_quechannel (pt ((locals_' x')!i')) ch \<and>         
       (\<exists>m. (aux_msg ((locals_' x')!i')) = Some m)"
     using set unfolding set_messages_def by auto     
     then have same_pt:"pt (locals_' x ! i') =pt (locals_' x' ! i')"
       using i_set a4' preserves_locals_D3 preserves_locals_D2
      by metis
     have not_eq:"i\<noteq>i'" 
     proof
       assume eq:"i=i'"
       then have "port_in_quechannel (pt (locals_' x ! i')) ch'"
         using a3 same_pt eq i_set port_quechannel same_pt by auto
       then have "port_in_quechannel (pt (locals_' x' ! i')) ch'"
         using eq same_pt by auto
       then show "False" using i_set eq a2 port_quechannel by auto
     qed     
     moreover have "i'<length (locals_' x)" 
       using i_set a4' preserves_locals_D1 by fastforce   
     moreover have "(\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
       using not_eq preserves_locals_D2 a4 i_set by fastforce
     moreover have "evnt ((locals_' x)!i') = ev"
       using not_eq preserves_locals_D2 a4 i_set by fastforce
     moreover have "port_in_quechannel (pt ((locals_' x)!i'))  ch"
       using a1 i_set same_pt by auto            
     ultimately have "i'\<in>set_messages ch (communication_' x) (locals_' x) ev"
      unfolding set_messages_def by fastforce
    } 
    thus "set_messages ch (communication_' x') (locals_' x') ev
          \<subseteq> set_messages ch (communication_' x) (locals_' x) ev" by auto
 next
    {fix i'
     assume set:"i'\<in>set_messages ch (communication_' x) (locals_' x) ev"     
     have i_set:"(i'<length (locals_' x)) \<and> evnt ((locals_' x)!i') = ev \<and> 
        port_in_quechannel (pt ((locals_' x)!i'))  ch \<and> 
               (\<exists>m. (aux_msg ((locals_' x)!i')) = Some m)"
     using set unfolding set_messages_def by auto     
     then have same_pt:"pt (locals_' x' ! i') =pt (locals_' x ! i')"
       using i_set a4' preserves_locals_D3 preserves_locals_D2
      by metis
     have not_eq:"i\<noteq>i'" using not_i set by auto     
     moreover have "i'<length (locals_' x')" 
       using i_set a4' preserves_locals_D1 by fastforce   
     moreover have "(\<exists>m. (aux_msg ((locals_' x')!i')) = Some m)"
       using not_eq preserves_locals_D2 a4 i_set by fastforce
     moreover have "evnt ((locals_' x')!i') = ev"
       using not_eq preserves_locals_D2 a4 i_set by fastforce
     moreover have "port_in_quechannel (pt ((locals_' x')!i')) ch"       
       using not_eq  i_set  same_pt by auto        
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
  (quechannel (communication_' x) ch) = (quechannel (communication_' x') ch) \<Longrightarrow>
  ch \<noteq> ch' \<Longrightarrow>
  ch' = port_quechannel (pt (locals_' x ! i)) \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow> 
  quechannel_get_messages ((quechannel (communication_' x'))  ch) =
    B ch + channel_sent_messages ch (communication_' x') (locals_' x') -
    channel_received_messages ch (communication_' x') (locals_' x') \<and>
    channel_received_messages ch (communication_' x') (locals_' x') \<subseteq>#
    B ch + channel_sent_messages ch (communication_' x') (locals_' x') \<and>
    size (quechannel_get_messages ((quechannel (communication_' x'))  ch)) \<le> 
       quechannel_get_max_bufsize ch"
proof -
  assume a0:"i<length (locals_' x)" and
         a1:"x\<in> Invariant B" and
         a2:"(quechannel (communication_' x) ch) = (quechannel (communication_' x') ch)" and         
         a3:"ch \<noteq> ch'" and
         a4:"ch' = port_quechannel (pt (locals_' x ! i))" and        
         a5:"(x,x',i) \<in> preserves_locals_constr" 
  then have rec_eq:"channel_received_messages ch (communication_' x') (locals_' x') =
       channel_received_messages ch (communication_' x) (locals_' x)"
    using not_ch_id_eq_channel unfolding channel_received_messages_def by fastforce
  moreover have sen_eq:"channel_sent_messages ch (communication_' x') (locals_' x') =
       channel_sent_messages ch (communication_' x) (locals_' x)"
    using not_ch_id_eq_channel a0 a1 a2 a3 a4 a5  
    unfolding channel_sent_messages_def by fastforce
  moreover  have "quechannel_get_messages (quechannel (communication_' x) ch) = 
         B ch + channel_sent_messages ch (communication_' x) (locals_' x) - 
           channel_received_messages ch (communication_' x) (locals_' x)"
    using a1 unfolding Invariant_def channel_spec_def by blast
  ultimately have "quechannel_get_messages ((quechannel (communication_' x'))  ch) =
       B ch + channel_sent_messages ch (communication_' x') (locals_' x') -
          channel_received_messages ch (communication_' x') (locals_' x')"
  using a2  by auto
  moreover have "channel_received_messages ch (communication_' x') (locals_' x') \<subseteq>#
             B ch + channel_sent_messages ch (communication_' x') (locals_' x')" 
      using a1 a3 a4 rec_eq sen_eq 
      unfolding Invariant_def channel_spec_def by fastforce
  moreover have "size (quechannel_get_messages ((quechannel (communication_' x'))  ch)) \<le> 
                  quechannel_get_max_bufsize ch"
  proof - 
    have "size (quechannel_get_messages (quechannel (communication_' x) ch)) \<le> quechannel_get_max_bufsize ch"
      using a1 unfolding Invariant_def channel_spec_def by blast
    thus ?thesis using a2 by auto     
  qed
  ultimately show ?thesis  by (simp add: a2 quechannel_get_messages_def) 
qed

lemma send_channel_spec:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  evnt (locals_' x ! i) = Send_Message_Q \<Longrightarrow>    
  port_queuing (pt (locals_' x ! i)) \<Longrightarrow>  
  ch = port_quechannel (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>  
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>
  \<not> port_full (communication_' x) (pt (locals_' x ! i))  \<Longrightarrow>
 (quechannel (communication_' x') ch) = 
    quechannel_insert_message (quechannel (communication_' x) ch) mess \<Longrightarrow> 
  (x,x',ch) \<in> preserves_comm_constr \<Longrightarrow>
   x'\<in>(channel_spec B)"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = Send_Message_Q" and
       a3: "port_queuing (pt (locals_' x ! i))" and      
       a4: "ch = port_quechannel (pt (locals_' x ! i))" and
       a5: "aux_msg (locals_' x ! i) = None" and      
       a6:  " (x,x',i) \<in> preserves_locals_constr" and
       a7: "aux_msg ((locals_' x')!i) = Some mess" and
       a8: "(quechannel (communication_' x') ch) = 
               quechannel_insert_message (quechannel (communication_' x) ch) mess" and
       a9: "\<not> port_full (communication_' x) (pt (locals_' x ! i))" and
       a10:"(x,x',ch) \<in> preserves_comm_constr"
{ fix ch'  
  have  "quechannel_get_messages ((quechannel (communication_' x'))  ch') =
              B ch' + channel_sent_messages ch' (communication_' x') (locals_' x') -
              channel_received_messages ch' (communication_' x') (locals_' x') \<and>
              channel_received_messages ch' (communication_' x') (locals_' x') \<subseteq>#
              B ch' + channel_sent_messages ch' (communication_' x') (locals_' x') \<and>
              size (quechannel_get_messages ((quechannel (communication_' x'))  ch')) \<le> 
                quechannel_get_max_bufsize ch'"   
  proof (cases "ch' = ch")
    case True         
      have included:"channel_received_messages ch (communication_' x) (locals_' x) \<subseteq>#
            B ch + 
                 channel_sent_messages ch (communication_' x) (locals_' x)"
      using a1 a5 unfolding Invariant_def channel_spec_def by auto
      then have "quechannel_get_messages (quechannel_insert_message (quechannel (communication_' x) ch) mess) = 
                 (quechannel_get_messages (quechannel (communication_' x) ch)) + {# mess #} 
                 "
      using queuing_insert_message by fastforce  
      also have "(quechannel_get_messages (quechannel (communication_' x) ch)) = 
                 B ch + 
                 channel_sent_messages ch (communication_' x) (locals_' x) -
                 channel_received_messages ch (communication_' x) (locals_' x)"
      using a1 a5 unfolding Invariant_def channel_spec_def
        by fastforce
      finally have 
        "quechannel_get_messages 
           (quechannel_insert_message (quechannel (communication_' x) ch) mess)  =
          B ch + channel_sent_messages ch (communication_' x) (locals_' x) -
          channel_received_messages ch (communication_' x) (locals_' x) +
         {#mess#}" by auto
      also have " B ch + channel_sent_messages ch (communication_' x) (locals_' x) -
                  channel_received_messages ch (communication_' x) (locals_' x) +
                  {#mess#} =
                 B ch + channel_sent_messages ch (communication_' x) (locals_' x) +
                 {#mess#} - channel_received_messages ch (communication_' x) (locals_' x)"
      using included using subset_mset.add_diff_assoc2 by blast
      also have rec:"channel_received_messages ch (communication_' x) (locals_' x) =
          channel_received_messages ch (communication_' x') (locals_' x')"
       using update_dif_queue a0 a1 a2 a3 a4 a5 a6 a7 
         unfolding channel_received_messages_def
       by fastforce
      finally have 
        "quechannel_get_messages 
           (quechannel_insert_message (quechannel (communication_' x) ch) mess)  =
         B ch + channel_sent_messages ch (communication_' x) (locals_' x) + {#mess#} -
                    channel_received_messages ch (communication_' x') (locals_' x')"
      by auto
      also have insert: " channel_sent_messages ch (communication_' x) (locals_' x) + {# mess #} =
                 channel_sent_messages ch (communication_' x') (locals_' x')"
        using update_same_queue a0 a1 a2 a3 a4 a5 a6 a7
        unfolding channel_sent_messages_def by fastforce 
      ultimately have updated:
       "quechannel_get_messages 
           (quechannel_insert_message (quechannel (communication_' x) ch) mess)  = 
         (B ch + channel_sent_messages ch (communication_' x') (locals_' x') -
             channel_received_messages ch (communication_' x') (locals_' x'))"
      by (metis union_assoc)
      have "size (quechannel_get_messages 
                    (quechannel_insert_message (quechannel (communication_' x) ch) mess)) \<le>
            quechannel_get_max_bufsize ch" 
        using not_queport_full_size[OF a1 a9 a3 a4] by auto
      then have not_over:
        "size (quechannel_get_messages 
           (quechannel_insert_message (quechannel (communication_' x) ch) mess)) \<le>
         quechannel_get_max_bufsize ch'"
        using True by auto
      have "(channel_received_messages ch (communication_' x') (locals_' x')) \<subseteq># 
            (B ch + channel_sent_messages ch (communication_' x) (locals_' x) +
                    {#mess#})"
      using included  rec mset_subset_eq_add_left subset_mset.order.trans by fastforce   
      then have sub_set: "(channel_received_messages ch (communication_' x') (locals_' x')) \<subseteq># 
            (B ch + channel_sent_messages ch (communication_' x') (locals_' x')) " 
        using insert
       by (metis union_assoc)
      thus ?thesis using not_over  updated a8  True
      unfolding channel_spec_def by (simp add: quechannel_get_messages_def)
  next
    case False
    then have eq_chn:"(quechannel (communication_' x) ch') = 
                      (quechannel (communication_' x') ch')"
    using  a5 a8 a10 preserves_comm_D2  by fastforce     
    show ?thesis 
      using channel_spec_not_ch_id[OF a0 a1 eq_chn False a4 a6]  
      by auto      
  qed
  }
  thus ?thesis unfolding channel_spec_def by fastforce
qed  

lemma send_Invariant_spec:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  evnt (locals_' x ! i) = Send_Message_Q \<Longrightarrow>  
  port_queuing (pt (locals_' x ! i)) \<Longrightarrow>   
  ch = port_quechannel (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>
  (x,x',ch) \<in> preserves_comm_constr \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>
  \<not> port_full (communication_' x) (pt (locals_' x ! i))  \<Longrightarrow>
  quechannel (communication_' x') ch =
    (quechannel_insert_message (quechannel (communication_' x) ch) mess) \<Longrightarrow> 
   x'\<in>(Invariant B)"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = Send_Message_Q" and       
       a3: "port_queuing (pt (locals_' x ! i))" and       
       a4: "ch = port_quechannel (pt (locals_' x ! i))" and
       a5: "aux_msg (locals_' x ! i) = None" and
       a6: " (x,x',ch) \<in> preserves_comm_constr" and
       a7:  " (x,x',i) \<in> preserves_locals_constr" and
       a8: "aux_msg ((locals_' x')!i) = Some mess" and
       a9: "quechannel (communication_' x') ch =
             (quechannel_insert_message (quechannel (communication_' x) ch) mess)" and
       a10: "\<not> port_full  (communication_' x) (pt (locals_' x ! i))"
 
  then have "x'\<in>channel_spec B" 
    using send_channel_spec[OF a0 a1 a2 a3 a4 a5 a7 a8 a10 a9 a6]
    by fastforce  
  then show ?thesis using a1 a7 
  unfolding Invariant_def pre_length_locals_def preserves_locals_constr_def
  by auto
qed
(* update channel_insert_messages preserves_comm *)

lemma act_preserves_comm_constr:
  "x \<in> Invariant B \<Longrightarrow>        
   (x,  x\<lparr>communication_' :=
              let ch = port_quechannel (pt (locals_' x ! i))
              in communication_' x
                 \<lparr>quechannel := (quechannel (communication_' x)) (ch :=
                    (quechannel_insert_message (quechannel (communication_' x) ch) (msg (locals_' x ! i)))) \<rparr>,
              locals_' := locals_' x[i := (locals_' x[i := (locals_' x ! i)\<lparr>aux_msg := Some (msg (locals_' x ! i))\<rparr>] ! i)
              \<lparr>ret_n := Suc 0\<rparr>]\<rparr>, 
     (port_quechannel (pt (locals_' x ! i)))) \<in> 
         preserves_comm_constr"
proof -
  assume a0:"x \<in> Invariant B"
  then obtain ch where a1:"(port_quechannel (pt (locals_' x ! i)))  = ch" 
     unfolding Invariant_def by fastforce
  show ?thesis using a1 unfolding preserves_comm_constr_def 
   by auto
qed

lemma act_preserves_locals_constr:
  "x \<in> Invariant B \<Longrightarrow> 
    i<n \<Longrightarrow>
   (x,  x\<lparr>communication_' :=
              let ch = port_quechannel (pt (locals_' x ! i))
              in communication_' x
                 \<lparr>quechannel := (quechannel (communication_' x)) (ch :=
                   quechannel_insert_message (quechannel (communication_' x) ch) (msg (locals_' x ! i)))\<rparr>,
              locals_' := locals_' x[i := (locals_' x[i := (locals_' x ! i)\<lparr>aux_msg := Some (msg (locals_' x ! i))\<rparr>] ! i)
              \<lparr>ret_n := Suc 0\<rparr>]\<rparr>,  i) \<in> preserves_locals_constr"
proof- 
  assume a0:"x \<in> Invariant B"  and
         a1:"i<n"   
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
   port_sour (pt (locals_' x ! i)) \<Longrightarrow>
   port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
   port_in_part (current (locals_' x!i)) (pt (locals_' x ! i))  \<Longrightarrow>   
   \<not> port_full (communication_' x) (pt (locals_' x ! i))  \<Longrightarrow>
   x \<in> Invariant B \<Longrightarrow>
   x\<lparr>communication_' :=
              let ch = port_quechannel (pt (locals_' x ! i))
              in communication_' x
                 \<lparr>quechannel := (quechannel (communication_' x)) 
                   (ch := quechannel_insert_message 
                           (quechannel (communication_' x) ch) (msg (locals_' x ! i)))\<rparr>,
              locals_' := locals_' x[i := (locals_' x[i := (locals_' x ! i)\<lparr>aux_msg := Some (msg (locals_' x ! i))\<rparr>] ! i)
              \<lparr>ret_n := Suc 0\<rparr>]\<rparr>
   \<in> Invariant B"
proof-
  let ?x' = "x\<lparr>communication_' :=
              let ch = port_quechannel (pt (locals_' x ! i))
              in communication_' x
                 \<lparr>quechannel := (quechannel (communication_' x)) 
                   (ch := quechannel_insert_message 
                            (quechannel (communication_' x) ch) (msg (locals_' x ! i)))\<rparr>,
              locals_' := locals_' x[i := (locals_' x[i := (locals_' x ! i)\<lparr>aux_msg := Some (msg (locals_' x ! i))\<rparr>] ! i)
              \<lparr>ret_n := Suc 0\<rparr>]\<rparr>"
   let ?ch = "port_quechannel (pt (locals_' x ! i))"
   let ?tr = "?ch = ?ch"
  assume a0:"i < n" and
         a1:"evnt (locals_' x ! i) = Send_Message_Q" and
         a2:"aux_msg (locals_' x ! i) = None" and
         a3:"port_sour (pt (locals_' x ! i))" and
         a4:"port_queuing (pt (locals_' x ! i))" and
         a5:"port_in_part (current (locals_' x!i)) (pt (locals_' x ! i))" and
         a6:"\<not> port_full (communication_' x) (pt (locals_' x ! i))" and
         a7:"x \<in> Invariant B"
  have p9:"(x,?x',i)\<in> preserves_locals_constr" 
    using act_preserves_locals_constr[OF a7 a0] by auto
  have p8:"(x,?x',port_quechannel (pt (locals_' x ! i)))
             \<in>  preserves_comm_constr" 
   using act_preserves_comm_constr[OF a7] by auto
  have p0:"i<length (locals_' x)" 
    using a7 a0 unfolding Invariant_def pre_length_locals_def by auto  
  have
     p10:"aux_msg ((locals_' ?x')!i) = Some (msg (locals_' x ! i))"
          using p0 by auto       
  have p11:
    "quechannel (communication_' ?x') ?ch =
       quechannel_insert_message (quechannel (communication_' x) ?ch)  (msg (locals_' x ! i))"   
    unfolding quechannel_insert_message_def quechannel_get_messages_def Let_def
    by auto  
  have p6:?tr by auto
  show  ?thesis using send_Invariant_spec[OF p0 a7 a1 a4 p6 a2 p8 p9 p10 a6 p11] 
   by auto              
qed
  
lemma act_preserves_comm_constr_r:
  "i<length (locals_' x) \<Longrightarrow>
   x \<in> Invariant B \<Longrightarrow>        
   (x,  x\<lparr>communication_' :=
       let ch_id =
             port_quechannel 
              (pt (locals_' x
                   [i := (locals_' x ! i)
                      \<lparr>ret_msg :=
                         port_get_message (communication_' x) (pt (locals_' x ! i))
                       \<rparr>] ! i))
       in communication_' x
          \<lparr>quechannel := (quechannel (communication_' x)) (ch_id :=
             quechannel_remove_message (quechannel (communication_' x) ch_id)
                 (the (ret_msg
                        (locals_' x
                         [i := (locals_' x ! i)
                            \<lparr>ret_msg :=
                              port_get_message (communication_' x) (pt (locals_' x ! i)) \<rparr>] ! i))))\<rparr>,
       locals_' := locals_' x
         [i := (locals_' x
                [i := (locals_' x ! i)
                   \<lparr>ret_msg :=
                      port_get_message (communication_' x) (pt (locals_' x ! i))
                       \<rparr>] !
                i)
            \<lparr>aux_msg :=
               ret_msg
                (locals_' x
                 [i := (locals_' x ! i)
                    \<lparr>ret_msg :=
                       port_get_message (communication_' x) (pt (locals_' x ! i))
                     \<rparr>] !
                 i)\<rparr>]\<rparr>, 
     (port_quechannel (pt (locals_' x ! i)))) \<in> 
         preserves_comm_constr"
proof -
  assume a1:"x \<in> Invariant B" and
         a2:"i<length (locals_' x)"
  
  show ?thesis using a1 unfolding preserves_comm_constr_def
  using a2 unfolding Let_def
   by auto
qed

lemma act_preserves_locals_constr_r:
  "x \<in> Invariant B \<Longrightarrow> 
    i<n \<Longrightarrow>
   (x,  x\<lparr>communication_' :=
       let ch_id =
             port_quechannel 
              (pt (locals_' x
                   [i := (locals_' x ! i)
                      \<lparr>ret_msg :=
                         port_get_message (communication_' x) (pt (locals_' x ! i))
                       \<rparr>] ! i))
       in communication_' x
          \<lparr>quechannel := (quechannel (communication_' x)) (ch_id :=
             quechannel_remove_message (quechannel (communication_' x) ch_id)
                 (the (ret_msg
                        (locals_' x
                         [i := (locals_' x ! i)
                            \<lparr>ret_msg :=
                              port_get_message (communication_' x) (pt (locals_' x ! i)) \<rparr>] ! i))))\<rparr>,
       locals_' := locals_' x
         [i := (locals_' x
                [i := (locals_' x ! i)
                   \<lparr>ret_msg :=
                      port_get_message (communication_' x) (pt (locals_' x ! i))
                       \<rparr>] !
                i)
            \<lparr>aux_msg :=
               ret_msg
                (locals_' x
                 [i := (locals_' x ! i)
                    \<lparr>ret_msg :=
                       port_get_message (communication_' x) (pt (locals_' x ! i))
                     \<rparr>] !
                 i)\<rparr>]\<rparr>, i) \<in> preserves_locals_constr"
proof- 
  assume a0:"x \<in> Invariant B"  and
         a1:"i<n"  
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
  port_queuing (pt (locals_' x ! i)) \<Longrightarrow> 
  ch = port_quechannel (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>
  (x,x',ch) \<in> preserves_comm_constr \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>
  \<not> port_empty (communication_' x) (pt (locals_' x ! i))  \<Longrightarrow>
  quechannel (communication_' x') ch = 
      (quechannel_remove_message (quechannel (communication_' x) ch) mess) \<Longrightarrow> 
   mess\<in># quechannel_get_messages (quechannel (communication_' x) ch) \<Longrightarrow>
   x'\<in>(channel_spec B)"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = Receive_Message_Q" and
       a3: "port_queuing (pt (locals_' x ! i))" and       
       a4: "ch = port_quechannel (pt (locals_' x ! i))" and
       a5: "aux_msg (locals_' x ! i) = None" and
       a6: " (x,x',ch) \<in> preserves_comm_constr" and
       a7:  " (x,x',i) \<in> preserves_locals_constr" and
       a8: "aux_msg ((locals_' x')!i) = Some mess" and
       a9: "quechannel (communication_' x') ch = 
              (quechannel_remove_message (quechannel (communication_' x) ch) mess)" and
       a10: "\<not> port_empty (communication_' x) (pt (locals_' x ! i)) " and
       a11:" mess\<in># quechannel_get_messages (quechannel (communication_' x) ch)"
{ fix ch'
  have  "quechannel_get_messages ((quechannel (communication_' x'))  ch') =
              B ch' + channel_sent_messages ch' (communication_' x') (locals_' x') -
              channel_received_messages ch' (communication_' x') (locals_' x') \<and>
              channel_received_messages ch' (communication_' x') (locals_' x') \<subseteq>#
              B ch' + channel_sent_messages ch' (communication_' x') (locals_' x') \<and>
              size (quechannel_get_messages ((quechannel (communication_' x'))  ch')) \<le> 
                quechannel_get_max_bufsize ch'" 
  proof (cases "ch' = ch")
    case True      
      have included:"channel_received_messages ch (communication_' x) (locals_' x) \<subseteq>#
            B ch + 
                 channel_sent_messages ch (communication_' x) (locals_' x)"
      using a1 unfolding Invariant_def channel_spec_def by auto
      then have 
         rem_mess:"quechannel_get_messages 
                    (quechannel_remove_message ((quechannel (communication_' x))  ch) mess) = 
                     (quechannel_get_messages ((quechannel (communication_' x))  ch)) - {# mess #}"
      using a10 queuing_remove by auto
      also have orig_q:"(quechannel_get_messages ((quechannel (communication_' x))  ch)) = 
                 B ch + 
                 channel_sent_messages ch (communication_' x) (locals_' x) -
                 channel_received_messages ch (communication_' x) (locals_' x)"
      using a1 a5 unfolding Invariant_def channel_spec_def
        by fastforce
      finally have "quechannel_get_messages 
         (quechannel_remove_message ((quechannel (communication_' x))  ch) mess) =
          B ch + channel_sent_messages ch (communication_' x) (locals_' x) -
            channel_received_messages ch (communication_' x) (locals_' x) - {#mess#}" by auto
      also have "B ch + channel_sent_messages ch (communication_' x) (locals_' x) -
                    channel_received_messages ch (communication_' x) (locals_' x) - {#mess#} =
                 B ch + channel_sent_messages ch (communication_' x) (locals_' x) -
                 (channel_received_messages ch (communication_' x) (locals_' x) +  {#mess#})"
      using included using subset_mset.add_diff_assoc2 orig_q included by (simp add: diff_diff_add) 
      also have rec:"channel_received_messages ch (communication_' x) (locals_' x) +  {#mess#}=
          channel_received_messages ch (communication_' x') (locals_' x') "
        using update_same_queue a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 
        unfolding channel_received_messages_def
        by fastforce
      finally have 
        "quechannel_get_messages 
            (quechannel_remove_message ((quechannel (communication_' x))  ch) mess) =
         B ch + channel_sent_messages ch (communication_' x) (locals_' x) -
           channel_received_messages ch (communication_' x') (locals_' x')"
      by auto
      also have insert: 
          "channel_sent_messages ch (communication_' x) (locals_' x) =
                 channel_sent_messages ch (communication_' x') (locals_' x')"
        using update_dif_queue a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
        unfolding channel_sent_messages_def by fastforce 
      ultimately have 
      updated:"quechannel_get_messages
                 (quechannel_remove_message ((quechannel (communication_' x))  ch) mess) =
               B ch + channel_sent_messages ch (communication_' x') (locals_' x') -
                  channel_received_messages ch (communication_' x') (locals_' x')"
      by auto
      have "size (quechannel_get_messages 
            (quechannel_remove_message ((quechannel (communication_' x))  ch) mess)) \<le>
                quechannel_get_max_bufsize ch" 
      proof -
         have "size (quechannel_get_messages ((quechannel (communication_' x))  ch)) \<le> 
               quechannel_get_max_bufsize ch"
           using a1 a5 unfolding Invariant_def channel_spec_def by fastforce
         also have "size (quechannel_get_messages 
                           (quechannel_remove_message ((quechannel (communication_' x))  ch) mess)) \<le> 
                   size (quechannel_get_messages ((quechannel (communication_' x))  ch))"
           using  queuing_remove by (simp add: size_mset_mono)
         ultimately show ?thesis by auto
      qed          
      then have not_over:
         "size (quechannel_get_messages 
            (quechannel_remove_message ((quechannel (communication_' x))  ch) mess)) \<le>
                quechannel_get_max_bufsize ch'"
        using a5 True by auto            
      have "(channel_received_messages ch (communication_' x) (locals_' x)) \<subseteq># 
            (B ch + channel_sent_messages ch (communication_' x) (locals_' x))"
      using included  rec mset_subset_eq_add_left subset_mset.order.trans by fastforce   
      then have sub_set: "(channel_received_messages ch (communication_' x') (locals_' x')) \<subseteq># 
            (B ch + channel_sent_messages ch (communication_' x') (locals_' x')) " 
        using insert a11 rem_mess rec
        by (metis mset_subset_eq_mono_add_left_cancel mset_subset_eq_single orig_q subset_mset.add_diff_inverse)     
      thus ?thesis using not_over sub_set updated a9 True
      unfolding channel_spec_def by auto
  next
    case False
    then have eq_chn:
         "quechannel (communication_' x) ch' =
          quechannel (communication_' x') ch'"
    using a6 preserves_comm_D2 by fast
      
    show ?thesis 
      using channel_spec_not_ch_id[OF a0 a1 eq_chn False a4 a7] 
      by auto      
  qed
  }
  thus ?thesis unfolding channel_spec_def by fastforce
qed  

lemma rec_Invariant_spec:
  "i<length (locals_' x) \<Longrightarrow>
  x\<in> Invariant B \<Longrightarrow>
  evnt (locals_' x ! i) = Receive_Message_Q \<Longrightarrow>    
  port_queuing (pt (locals_' x ! i)) \<Longrightarrow> 
  ch = port_quechannel (pt (locals_' x ! i)) \<Longrightarrow>
  aux_msg (locals_' x ! i) = None \<Longrightarrow>
  (x,x',ch) \<in> preserves_comm_constr \<Longrightarrow>
  (x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
  aux_msg ((locals_' x')!i) = Some mess \<Longrightarrow>
  \<not> port_empty (communication_' x) (pt (locals_' x ! i)) \<Longrightarrow>
  quechannel (communication_' x') ch = 
          (quechannel_remove_message (quechannel (communication_' x) ch) mess) \<Longrightarrow> 
  mess\<in># quechannel_get_messages (quechannel (communication_' x) ch) \<Longrightarrow>
   x'\<in>(Invariant B)"
proof -
assume a0:"i<length (locals_' x)" and
       a1:"x\<in> Invariant B" and
       a2:"evnt (locals_' x ! i) = Receive_Message_Q" and
       a3: "port_queuing (pt (locals_' x ! i))" and
       a4: "ch = port_quechannel (pt (locals_' x ! i)) " and
       a5: "aux_msg (locals_' x ! i) = None" and
       a6: " (x,x',ch) \<in> preserves_comm_constr" and
       a7:  " (x,x',i) \<in> preserves_locals_constr" and
       a8: "aux_msg ((locals_' x')!i) = Some mess" and       
       a9: "\<not> port_empty (communication_' x)  (pt (locals_' x ! i)) " and
       a10: "quechannel (communication_' x') ch = 
              (quechannel_remove_message (quechannel (communication_' x) ch) mess)" and
       a11: " mess\<in># quechannel_get_messages (quechannel (communication_' x) ch)"
  then have "x'\<in>channel_spec B" 
    using rec_channel_spec[OF a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11] 
    by fastforce   
  then show ?thesis using a1 a7
  unfolding Invariant_def pre_length_locals_def preserves_locals_constr_def
  by auto
qed

lemma rec_invariant:
  "i < n \<Longrightarrow>
   evnt (locals_' x ! i) = Receive_Message_Q \<Longrightarrow>
   aux_msg (locals_' x ! i) = None \<Longrightarrow>
   port_dest (pt (locals_' x ! i)) \<Longrightarrow>
   port_queuing (pt (locals_' x ! i)) \<Longrightarrow>
   port_in_part (current (locals_' x!i)) (pt (locals_' x ! i)) \<Longrightarrow>   
   \<not> port_empty (communication_' x) (pt (locals_' x ! i))  \<Longrightarrow>
   x \<in> Invariant B \<Longrightarrow>
   x\<lparr>communication_' :=
       let ch_id =
             port_quechannel 
              (pt (locals_' x
                   [i := (locals_' x ! i)
                      \<lparr>ret_msg :=
                         port_get_message  (communication_' x) (pt (locals_' x ! i)) \<rparr>] !
                   i))
       in communication_' x
          \<lparr>quechannel := (quechannel (communication_' x))(ch_id :=
            quechannel_remove_message
              (quechannel (communication_' x) ch_id)
              (the (ret_msg
                     (locals_' x
                      [i := (locals_' x ! i)
                         \<lparr>ret_msg :=
                            port_get_message (communication_' x) (pt (locals_' x ! i))\<rparr>] ! i))))\<rparr>,
       locals_' := locals_' x
         [i := (locals_' x
                [i := (locals_' x ! i)
                   \<lparr>ret_msg :=
                      port_get_message (communication_' x) (pt (locals_' x ! i))\<rparr>] ! i)
            \<lparr>aux_msg :=
               ret_msg
                (locals_' x
                 [i := (locals_' x ! i)
                    \<lparr>ret_msg :=
                       port_get_message (communication_' x) (pt (locals_' x ! i))\<rparr>] ! i)\<rparr>]\<rparr>
    \<in> Invariant B"
proof-
  let ?x' = "x\<lparr>communication_' :=
       let ch_id =
             port_quechannel 
              (pt (locals_' x
                   [i := (locals_' x ! i)
                      \<lparr>ret_msg :=
                         port_get_message  (communication_' x) (pt (locals_' x ! i)) \<rparr>] !
                   i))
       in communication_' x
          \<lparr>quechannel := (quechannel (communication_' x))(ch_id :=
            quechannel_remove_message
              (quechannel (communication_' x) ch_id)
              (the (ret_msg
                     (locals_' x
                      [i := (locals_' x ! i)
                         \<lparr>ret_msg :=
                            port_get_message (communication_' x) (pt (locals_' x ! i))\<rparr>] ! i))))\<rparr>,
       locals_' := locals_' x
         [i := (locals_' x
                [i := (locals_' x ! i)
                   \<lparr>ret_msg :=
                      port_get_message (communication_' x) (pt (locals_' x ! i))\<rparr>] ! i)
            \<lparr>aux_msg :=
               ret_msg
                (locals_' x
                 [i := (locals_' x ! i)
                    \<lparr>ret_msg :=
                       port_get_message (communication_' x) (pt (locals_' x ! i))\<rparr>] ! i)\<rparr>]\<rparr>"
   let ?ch_id = "port_quechannel (pt (locals_' x ! i))"
   let ?tr = "?ch_id = ?ch_id"
  assume a0:"i < n" and
         a1:"evnt (locals_' x ! i) = Receive_Message_Q" and
         a2:"aux_msg (locals_' x ! i) = None" and
         a3:"port_dest  (pt (locals_' x ! i))" and
         a4:"port_queuing  (pt (locals_' x ! i))" and
         a5:"port_in_part (current (locals_' x!i)) (pt (locals_' x ! i))" and        
         a6:"\<not> port_empty (communication_' x) (pt (locals_' x ! i)) " and
         a7:"x \<in> Invariant B"   
  have pp0: "?ch_id =?ch_id" by auto
  have p0:"i<length (locals_' x)" 
    using a7 a0 unfolding Invariant_def pre_length_locals_def by auto
  have p9:"(x,?x',i)\<in> preserves_locals_constr" 
    using act_preserves_locals_constr_r[OF a7 a0] by auto
  have p8:"(x,?x',port_quechannel (pt (locals_' x ! i)))
             \<in>  preserves_comm_constr" 
  using act_preserves_comm_constr_r[OF p0 a7] by auto    
  obtain m where 
    some_m:"port_get_message (communication_' x) (pt (locals_' x ! i))  =
          Some m"
   using not_port_empty_get_some_message a6 by auto
  then have  p10:"aux_msg ((locals_' ?x')!i) = 
           Some m"
          using p0 by auto  
  have p11:
    "quechannel (communication_' ?x') ?ch_id = 
         (quechannel_remove_message (quechannel (communication_' x) ?ch_id) m)"   
     using p0 some_m unfolding Let_def by auto
  have p6:?tr by auto
  have p12: "m\<in># quechannel_get_messages (quechannel (communication_' x) ?ch_id)"
     using some_m not_port_empty_buffer_elem[OF a6] a4
     unfolding port_get_message_def quechannel_get_messages_def 
              queport_get_message_def port_get_messages_def port_get_buffer_def Let_def
     by (auto, metis option.distinct(1) option.sel someI_ex)     
  show  ?thesis using rec_Invariant_spec[OF p0 a7 a1 a4 p6 a2 p8 p9 p10 a6 p11 p12]
   by auto
qed


lemma modify_ret_inv:"i< n \<Longrightarrow> 
      x\<in> Invariant B \<Longrightarrow> 
      x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<in> Invariant B"
unfolding Invariant_def 
          pre_length_locals_def                   
by (auto simp add: modify_ret_chan)

lemma modify_ret_msg_inv:"
  i < n \<Longrightarrow>
  x \<in> Invariant B \<Longrightarrow>
   x\<lparr>locals_' := locals_' x
       [i := ret_msg_update Map.empty (locals_' x ! i)]\<rparr>
   \<in> Invariant B"
unfolding Invariant_def 
          pre_length_locals_def          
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
              sampchannel (communication_' x1) =  sampchannel (communication_' y1) \<and>               
              (x1 \<in> Invariant B \<longrightarrow> y1 \<in> Invariant B))
   }
"

definition Rely_Send_Receive
where
"Rely_Send_Receive B i\<equiv>
 {(x,y). (\<exists>x1 y1. 
              x=Normal x1 \<and> y=Normal y1 \<and>               
              (locals_' x1)!i = (locals_' y1)!i \<and>
              sampchannel (communication_' x1) =  sampchannel (communication_' y1) \<and>                       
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
    (comm_ex_port_id  ((pt ((\<acute>locals)!i)))) \<and> 
    the (ret_msg ((\<acute>locals)!i)) \<in># 
     (B (port_quechannel (pt ((\<acute>locals)!i))) +                 
        channel_sent_messages 
          (port_quechannel  (pt ((\<acute>locals)!i))) 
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
                        port_in_quechannel (pt (locals_' s ! i)) c_id \<and>                        
                        (\<exists>m. aux_msg (locals_' s ! i) = Some m)}  = {}")
by (metis fold_empty,simp)


lemma pre_condition_channel_receive_empty:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c_id c. channel_received_messages c_id \<acute>communication \<acute>locals = {#}\<rbrace>"
unfolding Pre_Arinc_def pre_variable_def channel_received_messages_def Invariant_def
          channel_messages_def pre_length_locals_def set_messages_def
apply clarify
apply (subgoal_tac "{i. i < length (locals_' s) \<and>
                 evnt (locals_' s ! i) = Receive_Message_Q \<and>
                 port_in_quechannel (pt (locals_' s ! i)) c_id \<and>  
                 (\<exists>m. aux_msg (locals_' s ! i) = Some m)}  = {}")
by (metis fold_empty,simp)

lemma pre_condition_queue_initial_B:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c. quechannel_get_messages ((quechannel \<acute>communication)  c) = B c\<rbrace>"
proof -
  assume a0:"s\<in>Pre_Arinc B"
  then have "s\<in>\<lbrace> \<forall>c_id. channel_received_messages c_id \<acute>communication \<acute>locals = {#}\<rbrace>"
    using pre_condition_channel_receive_empty by auto
  moreover from a0 have "s\<in>\<lbrace> \<forall>c_id. channel_sent_messages c_id \<acute>communication \<acute>locals = {#}\<rbrace>"
    using pre_condition_channel_sent_empty by auto
  moreover have  "s\<in> \<lbrace> \<forall>ch.  quechannel_get_messages ((quechannel \<acute>communication)  ch) = 
                             (B ch + channel_sent_messages ch \<acute>communication \<acute>locals) -
                                  channel_received_messages ch \<acute>communication \<acute>locals \<and>
                             (channel_received_messages ch \<acute>communication \<acute>locals) \<subseteq>#
                                (B ch + channel_sent_messages ch \<acute>communication \<acute>locals) \<and>
                             (size (quechannel_get_messages ((quechannel \<acute>communication)  ch)) \<le> 
                                quechannel_get_max_bufsize ch) \<rbrace>"
  using a0 unfolding Pre_Arinc_def channel_spec_def Invariant_def by blast
  ultimately show ?thesis using a0 by fastforce
qed

lemma pre_condition_queue_initial:
"s\<in>Pre_Arinc B \<Longrightarrow>  s\<in>\<lbrace> \<forall>c. quechannel_get_messages ((quechannel \<acute>communication)  ch) = 
                             (B ch + channel_sent_messages ch \<acute>communication \<acute>locals) -
                             channel_received_messages ch \<acute>communication \<acute>locals\<rbrace>"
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
                        sampchannel (communication_' x1) =
                        sampchannel (communication_' y1) \<and>                        
                        (x1 \<in> Invariant B \<longrightarrow> y1 \<in> Invariant B))}
            \<subseteq> R' \<longrightarrow>
            (\<forall>G'\<subseteq>{(x, y).
                   \<exists>x1. x = Normal x1 \<and>
                        (\<exists>y1. y = Normal y1 \<and>
                              (\<forall>j<n.
i \<noteq> j \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j) \<and>
                              sampchannel (communication_' x1) =
                              sampchannel (communication_' y1) \<and>                              
                              (x1 \<in> Invariant B \<longrightarrow> y1 \<in> Invariant B))}.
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
                        sampchannel (communication_' x1) =
                        sampchannel (communication_' y1) \<and>                        
                        (x1 \<in> Invariant B \<longrightarrow> y1 \<in> Invariant B))}
            \<subseteq> R' \<longrightarrow>
            (\<forall>G'\<subseteq>{(x, y).
                   \<exists>x1. x = Normal x1 \<and>
                        (\<exists>y1. y = Normal y1 \<and>
                              (\<forall>j<n.
i \<noteq> j \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j) \<and>
                              sampchannel (communication_' x1) =
                              sampchannel (communication_' y1) \<and>                              
                              (x1 \<in> Invariant B \<longrightarrow> y1 \<in> Invariant B))}.
                \<forall>q'\<subseteq>Invariant B.
                   \<forall>x. \<not> \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> SKIP sat [p', R', G', q',x]))" and 
    a4:"evnt (locals_' s ! i) \<noteq> Receive_Message_Q"
  thus ?thesis unfolding Invariant_def pre_length_locals_def
using Evnt.exhaust by metis
qed

lemma same_local:"(pt (locals_' V[i := (locals_' V ! i)\<lparr>ret_msg := port_get_message (communication_' V) (pt (locals_' V ! i))\<rparr>] ! i)) =
       (pt (locals_' V !i))"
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
                     communication_' x1 = communication_' y1)},
  \<lbrace> True \<rbrace>, Post_Arinc B, \<lbrace> True \<rbrace>]"
  apply (subgoal_tac "n>0")
  apply (rule Parallel)
  unfolding pre_i_def Rely_Send_Receive_def Guarantee_Send_Receive_def Pre_Arinc_def Post_Arinc_def
           execute_service_def 
      apply (auto simp add: Pre_def Rely_def Com_def Guar_def Post_def Abr_def)
  apply (rule eq_env_eq_channel,assumption+)
     apply (rule If,(auto simp add:  Norm_def Sta_def pre_variable_def))
     apply (rule Call,(auto simp add: Norm_def Sta_def pre_variable_def 
                                 lemma_send_in_\<Gamma> 
                                 send_body_def 
                                 send_q_message_body_def 
                                 parameterized_event_body_def send_q_message_i_def))
          apply (rule If,(auto simp add: Norm_def Sta_def pre_variable_def))
     apply (rule Basic,(auto simp add:  modify_ret_inv Norm_def Sta_def pre_variable_def exist_channel_port))
     apply(rule Await,(auto simp add:   Norm_def Sta_def ))
     apply vcg
         apply (auto simp add: modify_ret_inv port_insert_message_def queport_insert_messages_def)             
             apply (subgoal_tac "\<forall>c f. sampchannel (c::communication) = sampchannel (quechannel_update f c)")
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
  apply (rule Basic,auto simp add: modify_ret_msg_inv  Norm_def Sta_def pre_variable_def exist_channel_port)
  apply(rule Await,(auto simp add:   Norm_def Sta_def )) 
  apply vcg    
  apply (auto simp add:  modify_ret_msg_inv port_remove_message_def queport_remove_message_def)      
  apply (subgoal_tac "\<forall>c f. sampchannel (c::communication) = sampchannel (quechannel_update f c)")
       prefer 2 
   apply simp
  apply meson  
 apply (simp add: rec_invariant)+
by ( simp add: same_local n_n)+
end
end