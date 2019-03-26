(*
Created by Yongwang Zhao (zhaoyongwang@gmail.com, zhaoyw@buaa.edu.cn)
School of Computer Science & Engineering, Beihang University, China
*)

section \<open>Formal Specification and Reasoning of ARINC653 Multicore Microkernel\<close>

theory ARINC653_MultiCore_QueIPC
imports "../../Adapter_SIMP/picore_SIMP_lemma"
begin

subsection \<open>functional specification\<close>
typedecl Part
typedecl Sched
typedecl Message 
typedecl Port
typedecl Core

typedecl QChannel

record Config = c2s :: "Core \<Rightarrow> Sched"
                p2s :: "Part \<Rightarrow> Sched"
                p2p :: "Port \<Rightarrow> Part"
                chsrc :: "QChannel \<Rightarrow> Port"
                chdest :: "QChannel \<Rightarrow> Port"  
                chmax :: "QChannel \<Rightarrow> nat"
  
axiomatization conf::Config 
  where bij_c2s: "bij (c2s conf)" 
    and portsrc_disj: "\<forall>c1 c2. c1 \<noteq> c2 \<longrightarrow> (chsrc conf) c1 \<noteq> (chsrc conf) c2" 
    and portdest_disj: "\<forall>c1 c2. c1 \<noteq> c2 \<longrightarrow> (chdest conf) c1 \<noteq> (chdest conf) c2" 
    and portsrcdest_disj: "\<forall>c1 c2. (chsrc conf) c1 \<noteq> (chdest conf) c2"

lemma inj_surj_c2s: "inj (c2s conf) \<and> surj (c2s conf)"
  using bij_c2s by (simp add: bij_def) 

(*
definition gsch :: "Config \<Rightarrow> Core \<Rightarrow> Sched"
  where "gsch cfg k \<equiv> (c2s cfg) k"
*)

definition is_src_qport :: "Config \<Rightarrow> Port \<Rightarrow> bool"
  where "is_src_qport sc p \<equiv> (p\<in>range (chsrc sc))"

definition is_dest_qport :: "Config \<Rightarrow> Port \<Rightarrow> bool"
  where "is_dest_qport sc p \<equiv> (p\<in>range (chdest sc))"

definition port_of_part :: "Config \<Rightarrow> Port \<Rightarrow> Part \<Rightarrow> bool"
  where "port_of_part sc po pa \<equiv> ((p2p sc) po = pa)"

definition ch_srcqport :: "Config \<Rightarrow> Port \<Rightarrow> QChannel"
  where "ch_srcqport sc p \<equiv> SOME c. (chsrc sc) c = p"

datatype PartMode = IDLE | READY | RUN

record State = cur :: "Sched \<Rightarrow> Part option"
               qbuf :: "QChannel \<Rightarrow> Message list"
               qbufsize :: "QChannel \<Rightarrow> nat"
               partst :: "Part \<Rightarrow> PartMode"

datatype EL = Core_InitE | ScheduleE | Send_Que_MessageE |  Recv_Que_MessageE

datatype parameter = Port Port | Message Message | Partition Part

type_synonym EventLabel = "EL \<times> (parameter list \<times> Core)" 

definition get_evt_label :: "EL \<Rightarrow> parameter list \<Rightarrow> Core \<Rightarrow> EventLabel" ("_ _ @ _" [0,0,0] 20)
  where "get_evt_label el ps k \<equiv> (el,(ps,k))"

definition Core_Init :: "Core \<Rightarrow> (EventLabel, Core, State, State com option) event" 
  where "Core_Init k\<equiv> 
    EVENT Core_InitE [] @ k 
    THEN 
      \<acute>partst := (\<lambda>p. if p2s conf p = c2s conf k \<and> \<acute>partst p = IDLE 
                      then READY else \<acute>partst p)
    END"

definition System_Init :: "Config \<Rightarrow> (State \<times> (EventLabel, Core, State, State com option) x)"
  where "System_Init cfg \<equiv> (\<lparr>cur=(\<lambda>c. None ),
                            qbuf = (\<lambda>c. []),
                            qbufsize = (\<lambda>c. 0),
                            partst = (\<lambda>p. IDLE)\<rparr>, 
                            (\<lambda>k. Core_Init k))"


definition Schedule :: "Core \<Rightarrow> Part \<Rightarrow> (EventLabel, Core, State, State com option) event" 
  where "Schedule k p \<equiv> 
    EVENT ScheduleE [Partition p] @ k 
    WHEN
      p2s conf p = c2s conf k
      \<and> (\<acute>partst p \<noteq> IDLE)
      \<and> (\<acute>cur((c2s conf) k) = None 
          \<or> p2s conf (the (\<acute>cur((c2s conf) k))) = c2s conf k)
    THEN 
      IF (\<acute>cur((c2s conf) k) \<noteq> None) THEN 
        ATOMIC
          \<acute>partst := \<acute>partst(the (\<acute>cur ((c2s conf) k)) := READY);;
          \<acute>cur := \<acute>cur((c2s conf) k := None)
        END
      FI;;
      
      ATOMIC
        \<acute>cur := \<acute>cur((c2s conf) k := Some p);;
        \<acute>partst := \<acute>partst(p := RUN)
      END

    END"

definition Send_Que_Message :: "Core \<Rightarrow> Port \<Rightarrow> Message \<Rightarrow> (EventLabel, Core, State, State com option) event" 
  where "Send_Que_Message k p m \<equiv> 
    EVENT Send_Que_MessageE [Port p, Message m] @ k 
    WHEN
      is_src_qport conf p
      \<and> \<acute>cur ((c2s conf) k) \<noteq> None
      \<and> port_of_part conf p (the (\<acute>cur ((c2s conf) k)))
    THEN
      AWAIT \<acute>qbufsize (ch_srcqport conf p) < chmax conf (ch_srcqport conf p) THEN 
        \<acute>qbuf := \<acute>qbuf (ch_srcqport conf p := \<acute>qbuf (ch_srcqport conf p) @ [m]);;
        \<acute>qbufsize := \<acute>qbufsize (ch_srcqport conf p := \<acute>qbufsize (ch_srcqport conf p) + 1)
      END
    END"

definition Recv_Que_Message :: "Core \<Rightarrow> Port \<Rightarrow> (EventLabel, Core, State, State com option) event" 
  where "Recv_Que_Message k p \<equiv> 
    EVENT Recv_Que_MessageE [Port p] @ k 
    WHEN
      is_dest_qport conf p 
      \<and> \<acute>cur ((c2s conf) k) \<noteq> None
      \<and> port_of_part conf p (the (\<acute>cur ((c2s conf) k)))
    THEN 
      AWAIT \<acute>qbufsize (ch_srcqport conf p) > 0 THEN 
        \<acute>qbuf := \<acute>qbuf (ch_srcqport conf p := tl (\<acute>qbuf (ch_srcqport conf p)));;
        \<acute>qbufsize := \<acute>qbufsize (ch_srcqport conf p := \<acute>qbufsize (ch_srcqport conf p) - 1)
      END
    END"

subsection \<open>Rely-guarantee condition of events\<close>

abbreviation "core_init_pre k \<equiv> \<lbrace>\<forall>p. p2s conf p = c2s conf k \<longrightarrow> \<acute>partst p = IDLE\<rbrace>"
abbreviation "core_init_rely k \<equiv> \<lbrace>(\<forall>p. p2s conf p = c2s conf k \<longrightarrow> \<ordfeminine>partst p = \<ordmasculine>partst p)\<rbrace>"
abbreviation "core_init_guar k \<equiv> \<lbrace>\<ordfeminine>cur= \<ordmasculine>cur \<and> \<ordfeminine>qbuf= \<ordmasculine>qbuf \<and> \<ordfeminine>qbufsize= \<ordmasculine>qbufsize 
            \<and> (\<forall>p. p2s conf p = c2s conf k \<longrightarrow> \<ordmasculine>partst p = IDLE \<and> \<ordfeminine>partst p = READY)
            \<and> (\<forall>c p. c \<noteq> k \<and> p2s conf p = c2s conf c \<longrightarrow> \<ordfeminine>partst  p = \<ordmasculine>partst p)\<rbrace> \<union> Id"
abbreviation "core_init_post \<equiv> \<lbrace>True\<rbrace>"
definition Core_Init_RGCond :: "Core \<Rightarrow> (State) PiCore_Hoare.rgformula"
where "Core_Init_RGCond k \<equiv> RG[core_init_pre k, core_init_rely k, core_init_guar k, core_init_post]"


abbreviation "schedule_pre \<equiv> \<lbrace>True\<rbrace>"
abbreviation "schedule_rely k \<equiv> 
  \<lbrace>\<ordfeminine>cur (c2s conf k) = \<ordmasculine>cur  (c2s conf k) \<and>
        (\<forall>p. p2s conf p = c2s conf k \<longrightarrow> \<ordfeminine>partst  p = \<ordmasculine>partst p)\<rbrace>"
abbreviation "schedule_guar k p \<equiv> 
  \<lbrace>(\<ordfeminine>cur = \<ordmasculine>cur(c2s conf k := Some p) 
          \<and> \<ordfeminine>partst = \<ordmasculine>partst(the (\<ordfeminine>cur(c2s conf k)) := RUN) 
          \<and> p2s conf p = c2s conf k
             \<or> (\<ordfeminine>cur = \<ordmasculine>cur(c2s conf k := None) 
                \<and> \<ordfeminine>partst = \<ordmasculine>partst(the (\<ordmasculine>cur (c2s conf k)) := READY)))
          \<and> (\<forall>c. c \<noteq> k \<longrightarrow> \<ordfeminine>cur (c2s conf c) = \<ordmasculine>cur  (c2s conf c))
          \<and> (\<forall>c p. c \<noteq> k \<and> p2s conf p = c2s conf c \<longrightarrow> \<ordfeminine>partst  p = \<ordmasculine>partst p )
          \<and> \<ordfeminine>qbuf= \<ordmasculine>qbuf 
          \<and> \<ordfeminine>qbufsize= \<ordmasculine>qbufsize\<rbrace> \<union> Id"
abbreviation "schedule_post \<equiv> \<lbrace>True\<rbrace>"
definition Schedule_RGCond :: "Core \<Rightarrow> Part \<Rightarrow> (State) PiCore_Hoare.rgformula"
where "Schedule_RGCond k p \<equiv> RG[schedule_pre, schedule_rely k, schedule_guar k p, schedule_post]"

  
abbreviation "snd_recv_pre \<equiv> \<lbrace>True\<rbrace>"
abbreviation "snd_recv_rely k \<equiv> \<lbrace>\<ordfeminine>cur (c2s conf k) = \<ordmasculine>cur  (c2s conf k)\<rbrace>"
abbreviation "snd_recv_guar p \<equiv> 
  \<lbrace>\<ordfeminine>cur = \<ordmasculine>cur \<and> \<ordfeminine>partst = \<ordmasculine>partst \<and>
    (\<ordmasculine>qbufsize (ch_srcqport conf p) = length (\<ordmasculine>qbuf (ch_srcqport conf p))
      \<longrightarrow> \<ordfeminine>qbufsize (ch_srcqport conf p) = length (\<ordfeminine>qbuf (ch_srcqport conf p))) \<and>
    (\<forall>c. c \<noteq> ch_srcqport conf p \<longrightarrow> \<ordfeminine>qbuf c = \<ordmasculine>qbuf c) \<and>
    (\<forall>c. c \<noteq> ch_srcqport conf p \<longrightarrow> \<ordfeminine>qbufsize c = \<ordmasculine>qbufsize c)\<rbrace>"
abbreviation "snd_recv_post \<equiv> \<lbrace>True\<rbrace>"

definition Send_Que_Message_RGCond :: "Core \<Rightarrow> Port \<Rightarrow> Message \<Rightarrow> (State) PiCore_Hoare.rgformula"
where "Send_Que_Message_RGCond k p m \<equiv> RG[snd_recv_pre, snd_recv_rely k, snd_recv_guar p, snd_recv_post]"

definition Recv_Que_Message_RGCond :: "Core \<Rightarrow> Port \<Rightarrow> (State) PiCore_Hoare.rgformula"
where "Recv_Que_Message_RGCond k p \<equiv> RG[snd_recv_pre, snd_recv_rely k, snd_recv_guar p, snd_recv_post]"

definition Core_Init_RGF :: "Core \<Rightarrow> (EventLabel, Core, State, State com option) rgformula_e"
  where "Core_Init_RGF k \<equiv> (Core_Init k, Core_Init_RGCond k)"

definition Schedule_RGF :: "Core \<Rightarrow> Part \<Rightarrow> (EventLabel, Core, State, State com option) rgformula_e"
  where "Schedule_RGF k p \<equiv> (Schedule k p, Schedule_RGCond k p)"

definition Send_Que_Message_RGF :: "Core \<Rightarrow> Port \<Rightarrow> Message \<Rightarrow> (EventLabel, Core, State, State com option) rgformula_e"
  where "Send_Que_Message_RGF k p m \<equiv> (Send_Que_Message k p m, Send_Que_Message_RGCond k p m)"

definition Recv_Que_Message_RGF :: "Core \<Rightarrow> Port \<Rightarrow> (EventLabel, Core, State, State com option) rgformula_e"
  where "Recv_Que_Message_RGF k p  \<equiv> (Recv_Que_Message k p, Recv_Que_Message_RGCond k p)"

definition EvtSys1_on_Core_RGF :: "Core \<Rightarrow> (EventLabel, Core, State, State com option) rgformula_es"
  where "EvtSys1_on_Core_RGF k \<equiv> 
            (rgf_EvtSys (\<Union>p.{Schedule_RGF k p} \<union>
                          (\<Union>(p, m). {Send_Que_Message_RGF k p m}) \<union>
                          (\<Union>p.{Recv_Que_Message_RGF k p})),
               RG[\<lbrace>True\<rbrace>,
                  schedule_rely k,
                  ((\<Union>p. schedule_guar k p) \<union> (\<Union>p. snd_recv_guar p) \<union> Id),
                  \<lbrace>True\<rbrace>])"


definition EvtSys_on_Core_RGF :: "Core \<Rightarrow> (EventLabel, Core, State, State com option) rgformula_es"
  where "EvtSys_on_Core_RGF k  \<equiv> 
          (rgf_EvtSeq (Core_Init_RGF k) (EvtSys1_on_Core_RGF k),
           RG[core_init_pre k,
              schedule_rely k,
              ((\<Union>p. schedule_guar k p) \<union> (\<Union>p. snd_recv_guar p) \<union> Id \<union> (core_init_guar k)),
              \<lbrace>True\<rbrace>])"

definition ARINCXKernel_Spec :: "(EventLabel, Core, State, State com option) rgformula_par"
  where "ARINCXKernel_Spec \<equiv> (\<lambda>k. EvtSys_on_Core_RGF k)"

consts s0::State
definition s0_witness::"State"
  where "s0_witness \<equiv> fst (System_Init conf)"

specification (s0) 
  s0_init: "s0 \<equiv> fst (System_Init conf)"
  by simp


subsection \<open>Functional correctness by rely guarantee proof\<close>


lemma Core_Init_SatRG: "\<forall>k. \<Gamma> (Core_Init k) \<turnstile> Core_Init_RGCond k"
  apply(simp add:Evt_sat_RG_def)
  apply(rule allI)
  apply(simp add:Core_Init_def)
  apply(rule BasicEvt)
    apply(simp add:body_def Core_Init_RGCond_def Pre\<^sub>f_def Post\<^sub>f_def 
                  Rely\<^sub>f_def Guar\<^sub>f_def getrgformula_def)
    apply(rule Basic)
    unfolding guard_def apply simp 
    apply simp 
    apply auto
    using inj_surj_c2s injI surj_def apply (simp add: inj_eq)
    apply(simp add:stable_def)+
    apply(simp add:Core_Init_RGCond_def Pre\<^sub>f_def Post\<^sub>f_def Guar\<^sub>f_def 
                  Rely\<^sub>f_def getrgformula_def guard_def stable_def)
    apply(simp add:Core_Init_RGCond_def Guar\<^sub>f_def getrgformula_def stable_def)
  done


lemma Sched_SatRG_h2: 
   "\<turnstile>\<^sub>I Some (\<acute>cur := \<acute>cur(c2s conf k \<mapsto> p);;
       \<acute>partst := \<acute>partst (p := RUN)) 
     sat\<^sub>p [\<lbrace>p2s conf p = c2s conf k \<and> \<acute>cur (c2s conf k) = None\<rbrace> \<inter> {V}, 
          {(s, t). s = t}, UNIV, 
          \<lbrace>(\<acute>cur = cur V(c2s conf k \<mapsto> p) \<and>
             \<acute>partst = (partst V)(the (\<acute>cur (c2s conf k)) := RUN) \<and>
             p2s conf p = c2s conf k \<or>
             \<acute>cur = (cur V)(c2s conf k := None) \<and>
             \<acute>partst = (partst V)(the (cur V (c2s conf k)) := READY)) \<and>
            (\<forall>c. c \<noteq> k \<longrightarrow> \<acute>cur (c2s conf c) = cur V (c2s conf c)) \<and>
            (\<forall>c p. c \<noteq> k \<and> p2s conf p = c2s conf c \<longrightarrow> \<acute>partst p = partst V p) \<and>
            \<acute>qbuf = qbuf V \<and> \<acute>qbufsize = qbufsize V \<or>
            \<acute>((=) V)\<rbrace>]"
  apply(case_tac "p2s conf p = c2s conf k \<and> (cur V) (c2s conf k) = None")
    apply simp
    apply(rule Seq[where mid="{s. s = V \<lparr> cur := (cur V) (c2s conf k := Some p)\<rparr>}"])
      apply(rule Basic)
        apply auto[1]
        apply(simp add:stable_def)+
      apply(rule Basic)
        apply simp 
        apply(rule disjI1) 
        using inj_surj_c2s injI surj_def apply (simp add: inj_eq)
        apply(simp add:stable_def)+ apply auto[1]
    apply(rule Seq[where mid="{}"])
      apply(rule Basic)
        apply(simp add:stable_def)+
      apply(rule Basic)
        apply(simp add:stable_def)+ apply auto[1]
  done

lemma Sched_SatRG_h1:
    "\<turnstile>\<^sub>I Some (\<acute>partst := \<acute>partst(the (\<acute>cur (c2s conf k)) := READY);;
       \<acute>cur := \<acute>cur (c2s conf k := None)) 
     sat\<^sub>p [\<lbrace>p2s conf p = c2s conf k \<and> \<acute>partst p \<noteq> IDLE \<and> (\<acute>cur (c2s conf k) = None 
            \<or> p2s conf (the (\<acute>cur (c2s conf k))) = c2s conf k)\<rbrace> \<inter>
                \<lbrace>\<exists>y. \<acute>cur (c2s conf k) = Some y\<rbrace> \<inter> {V}, 
           {(s, t). s = t}, UNIV, 
           \<lbrace>(\<acute>cur = cur V(c2s conf k \<mapsto> p) \<and>
               \<acute>partst = (partst V)(the (\<acute>cur (c2s conf k)) := RUN) \<and>
               p2s conf p = c2s conf k \<or>
               \<acute>cur = (cur V)(c2s conf k := None) \<and>
               \<acute>partst = (partst V)(the (cur V (c2s conf k)) := READY)) \<and>
              (\<forall>c. c \<noteq> k \<longrightarrow> \<acute>cur (c2s conf c) = cur V (c2s conf c)) \<and>
              (\<forall>c p. c \<noteq> k \<and> p2s conf p = c2s conf c \<longrightarrow> \<acute>partst p = partst V p) \<and>
              \<acute>qbuf = qbuf V \<and> \<acute>qbufsize = qbufsize V \<or>
              \<acute>((=) V)\<rbrace> \<inter>
             \<lbrace>p2s conf p = c2s conf k \<and> \<acute>cur (c2s conf k) = None\<rbrace>]"
   apply(case_tac "p2s conf p = c2s conf k \<and> partst V p \<noteq> IDLE 
          \<and> ((cur V) (c2s conf k) = None \<or> p2s conf (the ((cur V) (c2s conf k))) = c2s conf k) 
            \<and> (\<exists>y. (cur V) (c2s conf k) = Some y)")
    apply simp
    apply(rule Seq[where mid="{s. s = V \<lparr> partst := (partst V) (the ((cur V) (c2s conf k)) := READY)\<rparr>
                                   \<and> p2s conf p = c2s conf k}"])
      apply simp
      apply(rule Basic)
        apply auto[1]
        apply(simp add:stable_def)+
      apply(rule Basic)
        apply simp 
        apply(rule disjI1) 
          apply(rule conjI)
            using inj_surj_c2s injI surj_def apply (simp add: inj_eq)
            apply(rule impI) 
            apply(case_tac "cur V (c2s conf k) = None")
              apply simp
              using inj_surj_c2s injI surj_def apply (simp add: inj_eq)
        apply simp
        apply(simp add:stable_def)
        apply(simp add:stable_def) apply auto[1]
    apply(rule Seq[where mid="{}"])
      apply(rule Basic)
        apply(simp add:stable_def)+
      apply(rule Basic)
        apply(simp add:stable_def)+
        apply auto[1]
  done

lemma Sched_SatRG: "\<Gamma> (Schedule k p) \<turnstile> Schedule_RGCond k p"
  apply(simp add:Evt_sat_RG_def)  
  apply(simp add:Schedule_def)
  apply(rule BasicEvt) 
    apply(simp add:body_def Schedule_RGCond_def guard_def Pre\<^sub>f_def 
            Post\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def getrgformula_def)
    apply(rule Seq[where mid="\<lbrace>p2s conf p = c2s conf k \<and> \<acute>cur(c2s conf k) = None \<rbrace>"])
      apply(rule Cond)
        apply(simp add: stable_def)
        apply(rule Await)
          apply(simp add: stable_def)+
          apply(rule allI) apply(rule Sched_SatRG_h1)
          apply(simp add: Skip_def)
        apply(rule Basic)
          apply auto[1]
          apply auto[1]
          apply(simp add: stable_def)+
      apply(rule Await)
        apply(simp add: stable_def)+
        apply(rule allI) apply(rule Sched_SatRG_h2)
          apply(simp add: stable_def Schedule_RGCond_def Pre\<^sub>f_def 
                  Post\<^sub>f_def Guar\<^sub>f_def getrgformula_def)
    apply(simp add: Schedule_RGCond_def Pre\<^sub>f_def Post\<^sub>f_def Guar\<^sub>f_def getrgformula_def)
  done

lemma Send_Que_Message_SatRG_h1: 
    "\<turnstile>\<^sub>I Some (\<acute>qbuf := \<acute>qbuf(ch_srcqport conf p := \<acute>qbuf (ch_srcqport conf p) @ [m]);;
       \<acute>qbufsize := \<acute>qbufsize (ch_srcqport conf p :=
              Suc (\<acute>qbufsize (ch_srcqport conf p))))
      sat\<^sub>p [\<lbrace>is_src_qport conf p \<and> (\<exists>y. \<acute>cur ((c2s conf) k) = Some y) 
              \<and> port_of_part conf p (the (\<acute>cur ((c2s conf) k)))\<rbrace> \<inter>
             \<lbrace>\<acute>qbufsize (ch_srcqport conf p) < chmax conf (ch_srcqport conf p)\<rbrace> \<inter> {V}, 
             {(s, t). s = t}, UNIV, 
            \<lbrace>\<acute>(Pair V) \<in> \<lbrace>\<ordfeminine>cur = \<ordmasculine>cur \<and>
                         \<ordfeminine>partst = \<ordmasculine>partst \<and>
                         (\<ordmasculine>qbufsize (ch_srcqport conf p) =
                          length (\<ordmasculine>qbuf (ch_srcqport conf p)) \<longrightarrow>
                          \<ordfeminine>qbufsize (ch_srcqport conf p) =
                          length (\<ordfeminine>qbuf (ch_srcqport conf p))) \<and>
                         (\<forall>c. c \<noteq> ch_srcqport conf p \<longrightarrow> \<ordfeminine>qbuf c = \<ordmasculine>qbuf c) \<and>
                         (\<forall>c. c \<noteq> ch_srcqport conf p \<longrightarrow> \<ordfeminine>qbufsize c = \<ordmasculine>qbufsize c)\<rbrace>\<rbrace> \<inter> UNIV]"
  apply(case_tac "is_src_qport conf p \<and> (\<exists>y. (cur V) ((c2s conf) k) = Some y) 
                  \<and> port_of_part conf p (the ((cur V) ((c2s conf) k)))
                  \<and> (qbufsize V) (ch_srcqport conf p) < chmax conf (ch_srcqport conf p)")
    apply simp
    apply(rule Seq[where mid="{s. s = V\<lparr>qbuf := (qbuf V)(ch_srcqport conf p 
                                    := (qbuf V) (ch_srcqport conf p) @ [m])\<rparr>}"])
      apply(rule Basic)
        apply auto[1]
        apply(simp add: stable_def)+
      apply(rule Basic)
        apply auto[1]
        apply(simp add: stable_def)+
    apply(rule Seq[where mid="{}"])
      apply(rule Basic)
        apply(simp add:stable_def)+
      apply(rule Basic)
        apply(simp add:stable_def)+
  done


lemma Send_Que_Message_SatRG: 
  "\<Gamma> (Send_Que_Message k p m) \<turnstile> Send_Que_Message_RGCond k p m"
  apply(simp add:Evt_sat_RG_def)
  apply(simp add:Send_Que_Message_def)
  apply(rule BasicEvt)
  apply(simp add:body_def Send_Que_Message_RGCond_def guard_def Pre\<^sub>f_def 
          Post\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def getrgformula_def)
    apply(rule Await)
      apply(simp add: stable_def) 
      apply(simp add: stable_def)
      apply(rule allI) apply(rule Send_Que_Message_SatRG_h1)
  apply(simp add: stable_def Send_Que_Message_RGCond_def Pre\<^sub>f_def Rely\<^sub>f_def getrgformula_def)
  apply(simp add: Send_Que_Message_RGCond_def Guar\<^sub>f_def getrgformula_def)
  done


lemma Recv_Que_Message_SatRG_h1: 
    "\<turnstile>\<^sub>I Some (\<acute>qbuf := \<acute>qbuf(ch_srcqport conf p := tl (\<acute>qbuf (ch_srcqport conf p)));;
       \<acute>qbufsize := \<acute>qbufsize (ch_srcqport conf p := \<acute>qbufsize (ch_srcqport conf p) - Suc 0))
     sat\<^sub>p [\<lbrace>is_dest_qport conf p \<and> (\<exists>y. \<acute>cur ((c2s conf) k) = Some y) 
              \<and> port_of_part conf p (the (\<acute>cur ((c2s conf) k)))\<rbrace> \<inter>
            \<lbrace>0 < \<acute>qbufsize (ch_srcqport conf p)\<rbrace> \<inter> {V}, 
          {(s, t). s = t}, UNIV, 
          \<lbrace>\<acute>(Pair V) \<in> \<lbrace>\<ordfeminine>cur = \<ordmasculine>cur \<and> \<ordfeminine>partst = \<ordmasculine>partst \<and>
                         (\<ordmasculine>qbufsize (ch_srcqport conf p) = length (\<ordmasculine>qbuf (ch_srcqport conf p)) \<longrightarrow>
                          \<ordfeminine>qbufsize (ch_srcqport conf p) = length (\<ordfeminine>qbuf (ch_srcqport conf p))) \<and>
                         (\<forall>c. c \<noteq> ch_srcqport conf p \<longrightarrow> \<ordfeminine>qbuf c = \<ordmasculine>qbuf c) \<and>
                         (\<forall>c. c \<noteq> ch_srcqport conf p \<longrightarrow> \<ordfeminine>qbufsize c = \<ordmasculine>qbufsize c)\<rbrace>\<rbrace> \<inter> UNIV]"
  apply(case_tac "is_dest_qport conf p \<and> (\<exists>y. (cur V) ((c2s conf) k) = Some y) 
                  \<and> port_of_part conf p (the ((cur V) ((c2s conf) k)))
                  \<and> 0 < (qbufsize V) (ch_srcqport conf p)")
    apply simp
    apply(rule Seq[where mid="{s. s = V\<lparr>qbuf := (qbuf V)(ch_srcqport conf p := tl ((qbuf V) (ch_srcqport conf p)))\<rparr>}"])
      apply(rule Basic)
        apply auto[1]
        apply(simp add: stable_def)+
      apply(rule Basic)
        apply auto[1]
        apply(simp add: stable_def)+
    apply(rule Seq[where mid="{}"])
      apply(rule Basic)
        apply(simp add:stable_def)+
      apply(rule Basic)
        apply(simp add:stable_def)+
  done


lemma Recv_Que_Message_SatRG: "\<Gamma> (Recv_Que_Message k p) \<turnstile> Recv_Que_Message_RGCond k p"
  apply(simp add:Evt_sat_RG_def)
  apply(simp add:Recv_Que_Message_def)
  apply(rule BasicEvt)
  apply(simp add:body_def Recv_Que_Message_RGCond_def guard_def Pre\<^sub>f_def 
            Post\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def getrgformula_def)
    apply(rule Await)
      apply(simp add: stable_def)+
      apply(rule allI) using Recv_Que_Message_SatRG_h1 apply fastforce
  apply(simp add: stable_def Recv_Que_Message_RGCond_def Pre\<^sub>f_def Rely\<^sub>f_def getrgformula_def)
  apply(simp add: Recv_Que_Message_RGCond_def Guar\<^sub>f_def getrgformula_def)
  done


lemma EvtSys1_on_core_SatRG: 
  "\<forall>k. \<Gamma> \<turnstile> fst (EvtSys1_on_Core_RGF k) sat\<^sub>s 
              [Pre\<^sub>f (snd (EvtSys1_on_Core_RGF k)), 
               Rely\<^sub>f (snd (EvtSys1_on_Core_RGF k)), 
               Guar\<^sub>f (snd (EvtSys1_on_Core_RGF k)), 
               Post\<^sub>f (snd (EvtSys1_on_Core_RGF k))]"
  apply(rule allI)
  apply(simp add:EvtSys1_on_Core_RGF_def Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def getrgformula_def)
  apply(rule EvtSys_h)

  apply(clarify)
  apply(case_tac "(a,b)\<in> {(Schedule_RGF k x)}")
  using Sched_SatRG Schedule_RGF_def Evt_sat_RG_def E\<^sub>e_def Pre\<^sub>e_def Rely\<^sub>e_def Guar\<^sub>e_def Post\<^sub>e_def 
    Guar\<^sub>f_def Post\<^sub>f_def Pre\<^sub>f_def Rely\<^sub>f_def snd_conv fst_conv apply (metis singletonD)
  apply(case_tac "(a,b)\<in>(\<Union>(p, m). {Send_Que_Message_RGF k p m})")
  apply(clarify)
  using Send_Que_Message_SatRG Send_Que_Message_RGF_def E\<^sub>e_def Pre\<^sub>e_def Rely\<^sub>e_def Guar\<^sub>e_def Post\<^sub>e_def 
    Guar\<^sub>f_def Post\<^sub>f_def Pre\<^sub>f_def Rely\<^sub>f_def snd_conv fst_conv Evt_sat_RG_def apply metis
  apply(case_tac "(a,b)\<in>(\<Union>p. {Recv_Que_Message_RGF k p})")
  apply(clarify)
  using Recv_Que_Message_SatRG Recv_Que_Message_RGF_def E\<^sub>e_def Pre\<^sub>e_def Rely\<^sub>e_def Guar\<^sub>e_def Post\<^sub>e_def 
    Guar\<^sub>f_def Post\<^sub>f_def Pre\<^sub>f_def Rely\<^sub>f_def snd_conv fst_conv Evt_sat_RG_def apply metis
  apply blast
  
  apply(clarify)
  apply(case_tac "(a,b)\<in> {(Schedule_RGF k x)}")
  apply(simp add:Schedule_RGF_def Schedule_RGCond_def Pre\<^sub>e_def getrgformula_def)
  apply(case_tac "(a,b)\<in>(\<Union>(p, m). {Send_Que_Message_RGF k p m})")
  apply clarify
  apply(simp add:Send_Que_Message_RGF_def Send_Que_Message_RGCond_def Pre\<^sub>e_def getrgformula_def)
  apply(case_tac "(a,b)\<in>(\<Union>p. {Recv_Que_Message_RGF k p})")
  apply(clarify)
  apply(simp add:Recv_Que_Message_RGF_def Recv_Que_Message_RGCond_def Pre\<^sub>e_def getrgformula_def)
  apply blast
  
  apply(clarify)
  apply(case_tac "(a,b)\<in> {(Schedule_RGF k x)}")
  apply(simp add:Schedule_RGF_def Schedule_RGCond_def Rely\<^sub>e_def getrgformula_def) 
  apply(case_tac "(a,b)\<in>(\<Union>(p, m). {Send_Que_Message_RGF k p m})")
  apply clarify
  apply(simp add:Send_Que_Message_RGF_def Send_Que_Message_RGCond_def Rely\<^sub>e_def getrgformula_def)
  apply(case_tac "(a,b)\<in>(\<Union>p. {Recv_Que_Message_RGF k p})")
  apply(clarify)
  apply(simp add:Recv_Que_Message_RGF_def Recv_Que_Message_RGCond_def Rely\<^sub>e_def getrgformula_def)
  apply blast
  
  apply(clarify)
  apply(case_tac "(a,b)\<in> {(Schedule_RGF k x)}")
  apply(simp add:Schedule_RGF_def Schedule_RGCond_def getrgformula_def Guar\<^sub>e_def) 
    apply auto[1] 
  apply(case_tac "(a,b)\<in>(\<Union>(p, m). {Send_Que_Message_RGF k p m})")
  apply(simp add:Send_Que_Message_RGF_def Send_Que_Message_RGCond_def getrgformula_def Guar\<^sub>e_def) 
    apply auto[1] 
  apply(case_tac "(a,b)\<in>(\<Union>p. {Recv_Que_Message_RGF k p})")
  apply(simp add:Recv_Que_Message_RGF_def Recv_Que_Message_RGCond_def getrgformula_def Guar\<^sub>e_def) 
    apply auto[1] 
  apply blast
  
  apply(clarify)
  apply(case_tac "(a,b)\<in> {(Schedule_RGF k x)}")
  apply(simp add:Schedule_RGF_def Schedule_RGCond_def getrgformula_def Guar\<^sub>e_def)
  apply(case_tac "(a,b)\<in>(\<Union>(p, m). {Send_Que_Message_RGF k p m})")
  apply(simp add:Send_Que_Message_RGF_def Send_Que_Message_RGCond_def getrgformula_def Guar\<^sub>e_def)
  apply(case_tac "(a,b)\<in>(\<Union>p. {Recv_Que_Message_RGF k p})")
  apply(simp add:Recv_Que_Message_RGF_def Recv_Que_Message_RGCond_def getrgformula_def Guar\<^sub>e_def)
  apply blast

  apply(clarify)
  apply(case_tac "(a,b)\<in> {(Schedule_RGF k xa)}")
    apply(case_tac "(aa,ba)\<in> {(Schedule_RGF k xb)}")
    apply(simp add:Schedule_RGF_def Schedule_RGCond_def getrgformula_def Pre\<^sub>e_def)
    apply(case_tac "(aa,ba)\<in>(\<Union>(p, m). {Send_Que_Message_RGF k p m})")
    apply(simp add:Send_Que_Message_RGF_def Send_Que_Message_RGCond_def getrgformula_def Pre\<^sub>e_def)  
      apply auto[1] 
    apply(case_tac "(aa,ba)\<in>(\<Union>p. {Recv_Que_Message_RGF k p})")
    apply(simp add:Recv_Que_Message_RGF_def Recv_Que_Message_RGCond_def getrgformula_def Pre\<^sub>e_def) 
      apply auto[1] 
    apply blast

  apply(case_tac "(a,b)\<in>(\<Union>(p, m). {Send_Que_Message_RGF k p m})")
    apply(case_tac "(aa,ba)\<in> {(Schedule_RGF k xb)}")
    apply(simp add:Schedule_RGF_def Schedule_RGCond_def getrgformula_def Pre\<^sub>e_def)
    apply(case_tac "(aa,ba)\<in>(\<Union>(p, m). {Send_Que_Message_RGF k p m})")
    apply(simp add:Send_Que_Message_RGF_def Send_Que_Message_RGCond_def getrgformula_def Pre\<^sub>e_def) 
      apply auto[1] 
    apply(case_tac "(aa,ba)\<in>(\<Union>p. {Recv_Que_Message_RGF k p})")
    apply(simp add:Recv_Que_Message_RGF_def Recv_Que_Message_RGCond_def getrgformula_def Pre\<^sub>e_def) 
      apply auto[1] 
    apply blast
  apply(case_tac "(a,b)\<in>(\<Union>p. {Recv_Que_Message_RGF k p})")
    apply(case_tac "(aa,ba)\<in> {(Schedule_RGF k xb)}")
    apply(simp add:Schedule_RGF_def Schedule_RGCond_def getrgformula_def Pre\<^sub>e_def)
    apply(case_tac "(aa,ba)\<in>(\<Union>(p, m). {Send_Que_Message_RGF k p m})")
    apply(simp add:Send_Que_Message_RGF_def Send_Que_Message_RGCond_def getrgformula_def Pre\<^sub>e_def) 
      apply auto[1] 
    apply(case_tac "(aa,ba)\<in>(\<Union>p. {Recv_Que_Message_RGF k p})")
    apply(simp add:Recv_Que_Message_RGF_def Recv_Que_Message_RGCond_def getrgformula_def Pre\<^sub>e_def) 
      apply auto[1] 
    apply blast
  apply blast
  apply (simp add:stable_def)
  by simp

lemma EvtSys_on_core_SatRG: 
  "\<forall>k. \<Gamma> \<turnstile> fst (EvtSys_on_Core_RGF k) sat\<^sub>s 
              [Pre\<^sub>f (snd (EvtSys_on_Core_RGF k)), 
               Rely\<^sub>f (snd (EvtSys_on_Core_RGF k)), 
               Guar\<^sub>f (snd (EvtSys_on_Core_RGF k)), 
               Post\<^sub>f (snd (EvtSys_on_Core_RGF k))]"
  apply(rule allI)
  apply(simp add:EvtSys_on_Core_RGF_def Pre\<^sub>f_def Rely\<^sub>f_def 
              Guar\<^sub>f_def Post\<^sub>f_def getrgformula_def)
  apply(rule EvtSeq_h)

  apply(simp add:E\<^sub>e_def Core_Init_RGF_def Pre\<^sub>e_def Rely\<^sub>e_def Guar\<^sub>e_def Post\<^sub>e_def)
  using Core_Init_SatRG getrgformula_def 
    apply (simp add: Evt_sat_RG_def Guar\<^sub>f_def Post\<^sub>f_def Pre\<^sub>f_def Rely\<^sub>f_def)  apply fastforce
  using EvtSys1_on_core_SatRG apply fastforce
  apply(simp add:Core_Init_RGF_def Core_Init_RGCond_def Pre\<^sub>e_def getrgformula_def) 
  apply(simp add:EvtSys1_on_Core_RGF_def Post\<^sub>f_def getrgformula_def)
  apply(simp add:Core_Init_RGF_def Core_Init_RGCond_def Rely\<^sub>e_def getrgformula_def) 
    apply auto[1]
  apply(simp add:EvtSys1_on_Core_RGF_def Rely\<^sub>f_def getrgformula_def Core_Init_RGF_def)
  
  apply(simp add:Core_Init_RGF_def Core_Init_RGCond_def Guar\<^sub>e_def Guar\<^sub>f_def 
          getrgformula_def EvtSys1_on_Core_RGF_def) 
  apply(simp add:EvtSys1_on_Core_RGF_def Core_Init_RGCond_def Guar\<^sub>f_def getrgformula_def)
  by (simp add:EvtSys1_on_Core_RGF_def Core_Init_RGF_def Core_Init_RGCond_def 
          Post\<^sub>e_def Pre\<^sub>f_def getrgformula_def)

definition "sys_guar \<equiv> \<Union>k. ((\<Union>p. schedule_guar k p) \<union> (\<Union>p. snd_recv_guar p) \<union> Id \<union> (core_init_guar k))"

lemma esys_guar_in_sys: "Guar\<^sub>e\<^sub>s (ARINCXKernel_Spec k) \<subseteq> sys_guar"
apply(simp add:Guar\<^sub>e\<^sub>s_def ARINCXKernel_Spec_def EvtSys_on_Core_RGF_def getrgformula_def sys_guar_def)
by auto

lemma spec_sat_rg: "\<Gamma> \<turnstile> ARINCXKernel_Spec SAT [{s0}, {}, sys_guar, UNIV]"
  apply (rule ParallelESys)
  apply(simp add:ARINCXKernel_Spec_def) using EvtSys_on_core_SatRG
    apply (simp add: Guar\<^sub>e\<^sub>s_def Guar\<^sub>f_def Post\<^sub>e\<^sub>s_def Post\<^sub>f_def Pre\<^sub>e\<^sub>s_def Pre\<^sub>f_def Rely\<^sub>e\<^sub>s_def Rely\<^sub>f_def)  
    apply fastforce
  apply(simp add:ARINCXKernel_Spec_def EvtSys_on_Core_RGF_def Pre\<^sub>e\<^sub>s_def getrgformula_def s0_def System_Init_def) 
  apply simp

  apply clarsimp
  apply(simp add:ARINCXKernel_Spec_def EvtSys_on_Core_RGF_def 
        Guar\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def getrgformula_def)  
  apply auto[1] apply metis apply metis apply metis
  using esys_guar_in_sys apply fast
  apply simp+
  done


subsection \<open>Invariant proof\<close>

definition cur_part_cond :: "State \<Rightarrow> bool"
  where "cur_part_cond s \<equiv> \<forall>sched p. (cur s) sched = Some p \<longrightarrow> sched = (p2s conf) p"

definition cur_part_mode_cond :: "State \<Rightarrow> bool"
  where "cur_part_mode_cond s \<equiv> 
          \<forall>sched p. p2s conf p = sched \<and> (cur s) sched = Some p \<longrightarrow> (partst s) p = RUN"


definition qbuf_size_cond :: "State \<Rightarrow> bool"
  where "qbuf_size_cond s \<equiv> \<forall>c. (qbufsize s) c = length ((qbuf s) c)"

definition "invariant s \<equiv> cur_part_cond s \<and> cur_part_mode_cond s \<and> qbuf_size_cond s"

lemma init_sat_inv: "invariant s0" 
  by(simp add:s0_init System_Init_def invariant_def cur_part_cond_def 
          cur_part_mode_cond_def qbuf_size_cond_def)


lemma stb_guar_coreinit: "stable (Collect invariant) (core_init_guar k)"
  unfolding stable_def invariant_def cur_part_cond_def 
          cur_part_mode_cond_def qbuf_size_cond_def
  apply clarify
  apply simp
  apply (rule conjI)
    apply(rule allI)+ apply(rule impI) apply presburger
    apply(rule conjI)
      apply(rule allI)+ apply(rule impI) 
      apply(case_tac "x = y")
        apply blast
        apply(case_tac "p2s conf p = c2s conf k")
          apply (metis PartMode.distinct(3))
          apply (metis (no_types, lifting) inj_surj_c2s surj_def)
      apply(rule allI) by metis

lemma stb_guar_sched: "stable (Collect invariant) (schedule_guar k p)"
  apply(simp add:stable_def invariant_def cur_part_cond_def 
          cur_part_mode_cond_def qbuf_size_cond_def)
  apply(rule allI)
  apply(rule impI)
  apply(rule allI)
  apply(rule conjI)
    apply(rule impI)
    apply(rule conjI)
      apply(rule allI)+
      apply(rule impI)
        apply auto[1]
        apply (metis option.sel)
        apply (metis option.discI)
    apply(rule allI)+
    apply(rule impI) 
    apply(case_tac "p2s conf pa = c2s conf k")
      apply auto[1]
      apply (metis (no_types, lifting) inj_surj_c2s surj_def)
    apply(rule impI) 
    apply(rule conjI)
      apply blast
      apply(rule allI)
      by simp

lemma stb_guar_sndrecvmsg: 
  "stable (Collect invariant) (snd_recv_guar p)"
  apply(simp add:stable_def invariant_def cur_part_cond_def qbuf_size_cond_def)
  apply(simp add:cur_part_mode_cond_def)
  apply(rule allI) apply(rule impI)
  apply(rule allI) apply(rule impI)
  apply(rule allI) by metis

lemma stb_pred_rel: "stable (Collect P) RG \<Longrightarrow> (s, r) \<in> RG \<Longrightarrow> P s \<Longrightarrow> P r"
by(simp add:stable_def)


lemma core_init_g_stb_inv: "(s,r)\<in>core_init_guar k \<Longrightarrow> invariant s \<Longrightarrow> invariant r"
using stb_guar_coreinit[of k] stb_pred_rel[of invariant "core_init_guar k" s r] by fast

lemma sched_g_stb_inv: "(s,r)\<in>schedule_guar k p \<Longrightarrow> invariant s \<Longrightarrow> invariant r"
using stb_guar_sched[of k] stb_pred_rel[of invariant "schedule_guar k p" s r] by fast

lemma snd_recv_g_stb_inv: "(s,r)\<in>snd_recv_guar p \<Longrightarrow> invariant s \<Longrightarrow> invariant r"
using stb_guar_sndrecvmsg[of p] stb_pred_rel[of invariant "snd_recv_guar p" s r] by fast


theorem "invariant_presv_pares \<Gamma> invariant (paresys_spec ARINCXKernel_Spec) {s0} {}"
apply(rule invariant_theorem[where G="sys_guar" and pst = UNIV])
  using spec_sat_rg apply fast
  apply(simp add:stable_def)
  apply(simp add:sys_guar_def)
  apply(rule stable_un_S) apply clarify
    apply(rule stable_un_R) apply(rule stable_un_R) apply(rule stable_un_R) 
    using stb_guar_sched apply (smt stable_def UN_iff Un_iff mem_Collect_eq) 
    apply(rule stable_un_S) apply clarify using stb_guar_sndrecvmsg apply fast
    apply(simp add:stable_def)
    using stb_guar_coreinit apply fast
    using init_sat_inv apply simp 
done

end