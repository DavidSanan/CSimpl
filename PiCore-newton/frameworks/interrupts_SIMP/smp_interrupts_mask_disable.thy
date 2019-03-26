(*
Created by Yongwang Zhao (zhaoyongwang@gmail.com, zhaoyw@buaa.edu.cn)
School of Computer Science & Engineering, Beihang University, China
*)

theory smp_interrupts_mask_disable
imports "../picore_SIMP_lemma"

begin

(************************************************
the structure of multi-APIC
    ______        _______         _______       __________
   |      |      |       |       |       |     |          |
   | CPU0 |      | CPU1  | ....  | CPUn  | <== |local APIC|   (local IRQ for each CPU, e.g. timer)
   |______|      |_______|       |_______|     |__________|
      \<Up>              \<Up>               \<Up>
      \<Down>   IPI        \<Down>               \<Down>       Interprocessor Interrupt(IPI)
<=========================ICC bus=================>
                     \<Up>               
                     \<Down> I/O IRQ              
                  ________
                 |        |
                 |  I/O   |
                 |  APIC  |
                 |________|

************************************************)
(*
we have a Controller to trigger the interrupts (IRQ from APIC, IRQ from local, IPI). 
The Controller is a design of our specification.
The priority and queue of IRQs in APIC is its internal design, we only concerns the
external interface of APIC, i.e. the IRQs send to CPUs via ICC bus.

masking/unmasking and maskable interrupts are supported in this version.

enable/disable interrupts are supported. it is different from masking/unmasking, disable will shutdown all interrupts, either maskable or unmaskable
*)

(*
'c: CPUi
'i: independent trigger (I/O devices, CPUi (IPI), local trigger (local IRQ, e.g. timer), thread (software IRQ),...)
    we assume all CPUs have same local IRQs and same I/O IRQs. 
'k: the executors (each is an event system in picore)
's: type of state
'p: type of event parameter
'e: type of event name
*)

type_synonym ('e,'p,'k) EventLabel = "'e \<times> ('p list \<times> 'k)"

locale SMP_interrupt0 =
  fixes stack :: "'s \<Rightarrow> 'c \<Rightarrow> 'i list" (* each CPU has a IRQ stack *)
  fixes iflag :: "'s \<Rightarrow> 'c \<Rightarrow> bool"  (* each CPU has a interrupt flag.  True: interrupt is open, False: close *)
  fixes stack_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" (* other fields (except stack) are the same *)
  fixes iflag_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" (* other fields (except iflag) are the same *)
  fixes IPI :: "'c \<Rightarrow> 'i" (* wrap the CPU to a interruptor of IPI *)
  fixes PIController :: 'k (* the name of the controller *)
  fixes Exec :: "'c \<Rightarrow> 'i \<Rightarrow> 'k" (* wrap the pair of core and interrupt to an executor *)
  fixes Irq :: "'i \<Rightarrow> 'p" (* construct the parameter type of interrupt (irq) *)
  fixes Cor :: "'c \<Rightarrow> 'p" (* construct the parameter type of CPU core *)
  fixes PIController_evt_name :: "'e" (* the event name of the controller *)
  fixes maskable :: "'i \<Rightarrow> bool"  (* config the maskable interrupts *)
  fixes masked :: "'s \<Rightarrow> 'i \<Rightarrow> bool"  (* indicate whether a maskable interrupt is masked *)
  fixes masked_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
  fixes i_enabled :: "'s \<Rightarrow> 'c \<Rightarrow> bool"
  fixes i_enabled_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
begin


definition iret :: "'c \<Rightarrow> 's prog" 
  where "iret c \<equiv> Basic (\<lambda>s. SOME t. stack t = (stack s)(c := tl (stack s c)) \<and> stack_rest_eq s t)"

definition push :: "'c \<Rightarrow> 'i \<Rightarrow> 's prog" 
  where "push c d \<equiv> Basic (\<lambda>s. SOME t. stack t = (stack s)(c := d # stack s c) \<and> stack_rest_eq s t)"

definition cli :: "'c \<Rightarrow> 's prog" 
  where "cli c \<equiv> Basic (\<lambda>s. SOME t. iflag t = (iflag s)(c := False) \<and> iflag_rest_eq s t)"

definition sti :: "'c \<Rightarrow> 's prog" 
  where "sti c \<equiv> Basic (\<lambda>s. SOME t. iflag t c = True \<and> iflag_rest_eq s t)"

definition get_evt_label :: "'e \<Rightarrow> 'p list \<Rightarrow> 'k \<Rightarrow> ('e,'p,'k) EventLabel" ("_ _ @ _" [0,0,0] 20)
  where "get_evt_label el ps k \<equiv> (el,(ps,k))"

definition IRQs :: "'c \<Rightarrow> 'i \<Rightarrow> (('e,'p,'k) EventLabel, 'k, 's, 's prog option) event" 
where "IRQs c i \<equiv> 
  EVENT\<^sub>A (PIController_evt_name [Cor c, Irq i] @ PIController)  (* atomic event *)
  WHEN \<acute>iflag c \<and> (\<acute>stack c = [] \<or> i \<noteq> hd (\<acute>stack c))
  THEN 
    SKIP
  END"


(*
the rely-guarantee condition of PIC is defined as default
I think its the same for different concrete cases.
However, we can define case-specific condition later, and assign it to the ``pic_rg'' var of locale 
*)
definition IRQs_RGCond :: "'c \<Rightarrow> 'i \<Rightarrow> 's rgformula"
  where "IRQs_RGCond c i \<equiv> 
          RG[\<lbrace>True\<rbrace>,
            \<lbrace>True\<rbrace>,
            ((\<lbrace>(\<ordmasculine>stack c = [] \<or> hd (\<ordmasculine>stack c) \<noteq> i) \<and> \<ordfeminine>stack c = i # \<ordmasculine>stack c \<rbrace> \<inter> {(s,t). stack_rest_eq s t}) \<union> Id),
            \<lbrace>True\<rbrace>]"

(*
definition IRQs_RGF :: "'c \<Rightarrow> 'i \<Rightarrow> (('e,'p,'k)EventLabel, 'k, 's) rgformula_e"
  where "IRQs_RGF c i \<equiv> (IRQs c i, IRQs_RGCond c i)"

definition "pic_rg \<equiv> \<Union>c i. {(IRQs c i, IRQs_RGCond c i)}"
*)

definition stuck_stm :: "'s prog \<Rightarrow> 'c \<Rightarrow> 'i \<Rightarrow> 's prog"
  where "stuck_stm p c i \<equiv> AWAIT \<acute>stack c \<noteq> [] \<and> hd (\<acute>stack c) = i THEN p END"

primrec stuckize_prog :: "'s prog \<Rightarrow> 'c \<Rightarrow> 'i \<Rightarrow> 's prog"
where "stuckize_prog (Basic a) c i = stuck_stm (Basic a) c i" |
      "stuckize_prog (Seq p1 p2) c i = Seq (stuckize_prog p1 c i) (stuckize_prog p2 c i)" |
      "stuckize_prog (Cond b p1 p2) c i = Cond b (stuckize_prog p1 c i) (stuckize_prog p2 c i)" |
      "stuckize_prog (While b p) c i = While b (stuckize_prog p c i)" |
      "stuckize_prog (Await b p) c i = stuck_stm (Await b p) c i" |
      "stuckize_prog (Nondt s) c i = stuck_stm (Nondt s) c i" 
      
primrec stuckize_prog2 :: "'s prog option \<Rightarrow> 'c \<Rightarrow> 'i \<Rightarrow> 's prog option"
where "stuckize_prog2 None c i = None" |
      "stuckize_prog2 (Some P) c i = Some (stuckize_prog P c i)"

(*
stuckize each statement
////add (hd \<acute>stack = i) to the guard condition
*)
primrec stuckize_evt :: "(('e,'p,'k) EventLabel,'k,'s, 's prog option) event \<Rightarrow> 'c \<Rightarrow> 'i \<Rightarrow> (('e,'p,'k) EventLabel,'k,'s,'s prog option) event"
where "stuckize_evt (BasicEvent e) c i = (BasicEvent (fst e, (fst (snd e), stuckize_prog2 (snd (snd e)) c i)))" |
      "stuckize_evt (AnonyEvent p) c i = AnonyEvent (stuckize_prog2 p c i)"

end

locale SMP_interrupt = SMP_interrupt0 stack iflag stack_rest_eq iflag_rest_eq IPI PIController
                                      Exec Irq Cor PIController_evt_name 
  for stack :: "'s \<Rightarrow> 'c \<Rightarrow> 'i list" (* each CPU has a IRQ stack *)
  and iflag :: "'s \<Rightarrow> 'c \<Rightarrow> bool"  (* each CPU has a interrupt flag.  True: interrupt is open, False: close *)
  and stack_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" (* other fields (except stack) are the same *)
  and iflag_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" (* other fields (except iflag) are the same *)
  and IPI :: "'c \<Rightarrow> 'i" (* wrap the CPU to a interruptor of IPI *)
  and PIController :: 'k (* the name of the controller *)
  and Exec :: "'c \<Rightarrow> 'i \<Rightarrow> 'k" (* wrap the pair of core and interrupt to an executor *)
  and Irq :: "'i \<Rightarrow> 'p" (* construct the parameter type of interrupt (irq) *)
  and Cor :: "'c \<Rightarrow> 'p" (* construct the parameter type of CPU core *)
  and PIController_evt_name :: "'e" (* the event name of the controller *)
  (*and maskable :: "'i \<Rightarrow> bool" (* indicate the maskable of interrupts *)*)
 +
  fixes s0 :: 's
  fixes evts_bind_i :: "'c \<Rightarrow> 'i \<Rightarrow> (('e,'p,'k) EventLabel,'k,'s,'s prog option) rgformula_e set" 
  (* binding a set of events with rg condition to each system *) 
    (* event ``IRQs'' is bound to PIC in default.  *)

  fixes pic_rg :: "'c \<Rightarrow> 'i \<Rightarrow> 's rgformula" (* the rg cond for PIC *)
  assumes inj_exec: "inj (case_prod Exec)" (* 'k = PIController | Exec 'i 'c, thus Exec is injective *)
  (*fixes whole_rg :: "'s rgformula" (* the RG cond for the whole system *)*)
  assumes iflag_s0: "iflag s0 = (\<lambda>c. True)"
  assumes stack_s0: "stack s0 = (\<lambda>c. [])"
  assumes all_basicevt: "\<forall>i c. \<forall>e\<in>evts_bind_i i c. is_basicevt (fst e)" (* all events are BASIC events *)
begin

definition "pic_rgf \<equiv> \<Union>c i. {(IRQs c i, pic_rg c i)}"

definition evts_bind_stuckize :: "'k \<Rightarrow> (('e,'p,'k) EventLabel,'k,'s,'s prog option) rgformula_e set"
where "evts_bind_stuckize k = 
  (if k = PIController then pic_rgf 
   else {(e,rg). \<exists>e' c i. k = Exec c i \<and> e = stuckize_evt e' c i \<and> (e',rg)\<in>evts_bind_i c i})"

definition "get_esys \<equiv> \<lambda>k. rgf_EvtSys (evts_bind_stuckize k)"

definition get_esys_f :: "'k \<Rightarrow> (('e,'p,'k) EventLabel,'k,'s,'s prog option) rgformula_es"
where "get_esys_f \<equiv> \<lambda>k. (get_esys k, RG[get_int_pre (evts_bind_stuckize k), get_int_rely (evts_bind_stuckize k), 
                                         get_un_guar (evts_bind_stuckize k), get_un_post (evts_bind_stuckize k)])"

definition "get_parsys_f \<equiv> \<lambda>k. get_esys_f k"


lemma esys_sat_rg:
assumes evs_sat: "\<forall>ef\<in>evts_bind_stuckize k. \<Gamma> (fst ef) \<turnstile> (snd ef)"
assumes ev_pst_in_pre: "\<forall>ef1 ef2. ef1\<in> evts_bind_stuckize k \<and> ef2\<in> evts_bind_stuckize k \<longrightarrow> Post\<^sub>e ef1 \<subseteq> Pre\<^sub>e ef2"
assumes stb: "stable (get_int_pre (evts_bind_stuckize k)) (get_int_rely (evts_bind_stuckize k))"
assumes id_guar: "\<forall>s. (s, s)\<in>Guar\<^sub>e\<^sub>s (get_parsys_f k)"
shows "\<Gamma> \<turnstile> (fst (get_parsys_f k)) sat\<^sub>s [(Pre\<^sub>e\<^sub>s (get_parsys_f k)), (Rely\<^sub>e\<^sub>s (get_parsys_f k)), (Guar\<^sub>e\<^sub>s (get_parsys_f k)), (Post\<^sub>e\<^sub>s (get_parsys_f k))]"
apply(simp add:get_parsys_f_def get_esys_f_def get_esys_def) 
apply(rule EvtSys_h) 
  apply(simp add:E\<^sub>e_def Pre\<^sub>e_def Rely\<^sub>e_def Guar\<^sub>e_def Post\<^sub>e_def) 
    using evs_sat apply(simp add:Evt_sat_RG_def Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def)
  apply(simp add:get_int_pre_def get_int_rely_def get_un_guar_def get_un_post_def 
          Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def getrgformula_def Pre\<^sub>e\<^sub>s_def Pre\<^sub>e_def evts_bind_stuckize_def)
    apply(rule conjI) apply auto[1] using inj_exec apply blast
  apply(simp add:get_int_pre_def get_int_rely_def get_un_guar_def get_un_post_def 
          Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def getrgformula_def Rely\<^sub>e\<^sub>s_def Rely\<^sub>e_def evts_bind_stuckize_def)
    apply(rule conjI) apply auto[1] using inj_exec apply blast
  apply(simp add:Guar\<^sub>e_def Guar\<^sub>e\<^sub>s_def getrgformula_def get_un_guar_def Guar\<^sub>f_def evts_bind_stuckize_def stuckize_evt_def) 
    apply auto[1] apply force
  apply(simp add:Post\<^sub>e_def Post\<^sub>e\<^sub>s_def getrgformula_def get_un_post_def Post\<^sub>f_def evts_bind_stuckize_def stuckize_evt_def) 
    apply auto[1] apply force
  using ev_pst_in_pre apply(simp add:Post\<^sub>e_def Pre\<^sub>e_def evts_bind_stuckize_def stuckize_evt_def)
  using stb apply(simp add:Pre\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def getrgformula_def)
  using id_guar apply(simp add:Guar\<^sub>e\<^sub>s_def get_parsys_f_def get_esys_f_def getrgformula_def)
done


lemma parsys_sat_rg:
  assumes evs_sat: "\<forall>k. \<forall>ef\<in>evts_bind_stuckize k. \<Gamma> (fst ef) \<turnstile> (snd ef)"
  assumes ev_pst_in_pre: "\<forall>k. \<forall>ef1 ef2. ef1\<in> evts_bind_stuckize k \<and> ef2\<in> evts_bind_stuckize k \<longrightarrow> Post\<^sub>e ef1 \<subseteq> Pre\<^sub>e ef2"
  assumes stb: "\<forall>k. stable (get_int_pre (evts_bind_stuckize k)) (get_int_rely (evts_bind_stuckize k))"
  assumes id_guar: "\<forall>k. \<forall>s. (s, s)\<in>Guar\<^sub>e\<^sub>s (get_parsys_f k)"
  assumes pre_in: "\<forall>k. Pre\<^sub>f whole_rg \<subseteq> get_int_pre (evts_bind_stuckize k)"
  assumes rely_in: "\<forall>k. Rely\<^sub>f whole_rg \<subseteq> get_int_rely (evts_bind_stuckize k)"
  assumes guar_rely: "\<forall>i j. i \<noteq> j \<longrightarrow> get_un_guar (evts_bind_stuckize i) \<subseteq> get_int_rely (evts_bind_stuckize j)"
  assumes guar_in: "\<forall>k. get_un_guar (evts_bind_stuckize k) \<subseteq> Guar\<^sub>f whole_rg"
  assumes post_in: "\<forall>k. get_un_post (evts_bind_stuckize k) \<subseteq> Post\<^sub>f whole_rg"
  shows "\<Gamma> \<turnstile> (get_parsys_f) SAT [(Pre\<^sub>f whole_rg), (Rely\<^sub>f whole_rg), (Guar\<^sub>f whole_rg), (Post\<^sub>f whole_rg)]"
apply(rule ParallelESys)
  using esys_sat_rg assms apply (simp add: esys_sat_rg) 
  using pre_in apply(simp add: get_parsys_f_def Pre\<^sub>e\<^sub>s_def get_esys_f_def getrgformula_def)
  using rely_in apply(simp add: get_parsys_f_def Rely\<^sub>e\<^sub>s_def get_esys_f_def getrgformula_def)
  using guar_rely apply(simp add:Guar\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def get_parsys_f_def get_esys_f_def getrgformula_def)
  using guar_in apply(simp add:Guar\<^sub>e\<^sub>s_def Guar\<^sub>f_def get_parsys_f_def get_esys_f_def getrgformula_def)
  using post_in apply(simp add:Post\<^sub>e\<^sub>s_def get_parsys_f_def get_esys_f_def getrgformula_def)
done


lemma basic_stuckize_basic: "is_basicevt e \<Longrightarrow> is_basicevt (stuckize_evt e c i)"
  apply(induct e) apply auto
done

thm invariant_theorem


end
end