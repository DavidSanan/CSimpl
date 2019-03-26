(*
Created by Yongwang Zhao (zhaoyongwang@gmail.com, zhaoyw@buaa.edu.cn)
School of Computer Science & Engineering, Beihang University, China
*)

(************************************************
the structure of PIC
          ______   
         |      |  
         | CPU  |  
         |______| 
             \<Up>   
             \<Down>  IRQ              
        __________
        |        |
        |        |
        |  PIC   |
        |________|

************************************************)
(*
PIC: interrupts from external I/O devices, interrupts from CPU timer
priorities and queue of IRQs is internal semantics of the PIC,
we only consider the externel semantics of PIC, i.e. the IRQ triggered by PIC and the handler executed by CPU.

masking/unmasking and maskable interrupts are supported in this version.

enable/disable interrupts are supported. it is different from masking/unmasking, disable will shutdown all interrupts, either maskable or unmaskable
*)
theory monocore_interrupts_mask_disable
imports "PiCore-SIMP.picore_SIMP_lemma"

begin


type_synonym ('e,'p,'k) EventLabel = "'e \<times> ('p list \<times> 'k)"

(* 
's: type of state
'i: independent trigger (I/O devices, local trigger (local IRQ, e.g. timer), thread (software IRQ),...)
'k: the executors (each is an event system in picore)
'p: type of event parameter
'e: type of event name
*)
locale monocore0 =
  fixes stack :: "'s \<Rightarrow> 'i list"
  fixes iflag :: "'s \<Rightarrow> bool"  (* flag of interrupt, True: interrupt is open, False: close *)
  fixes stack_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
  fixes iflag_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
  fixes Exec :: "'i \<Rightarrow> 'k" (* wrap the interruptor to an executor *)
  fixes Irq :: "'i \<Rightarrow> 'p" (* construct the parameter type of irq *)
  fixes pic_evt_name :: "'e" (* the event name of IRQ of PIC *)
  fixes pic :: 'k (* the name of PIC *)
  fixes maskable :: "'i \<Rightarrow> bool"  (* config the maskable interrupts *)
  fixes masked :: "'s \<Rightarrow> 'i \<Rightarrow> bool"  (* indicate whether a maskable interrupt is masked *)
  fixes masked_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
  fixes i_enabled :: "'s \<Rightarrow> bool"
  fixes i_enabled_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
begin

definition iret :: "'s com" 
  where "iret \<equiv> Basic (\<lambda>s. SOME t. stack t = tl (stack s) \<and> stack_rest_eq s t)"

definition push :: "'i \<Rightarrow> 's com" 
  where "push i \<equiv> Basic (\<lambda>s. SOME t. stack t = i # stack s \<and> stack_rest_eq s t)"

definition cli :: "'s com" 
  where "cli \<equiv> Basic (\<lambda>s. SOME t. iflag t = False \<and> iflag_rest_eq s t)"

definition sti :: "'s com" 
  where "sti \<equiv> Basic (\<lambda>s. SOME t. iflag t = True \<and> iflag_rest_eq s t)"

(*
this operation should be atomic
*)
definition mask :: "'i \<Rightarrow> 's com" 
  where "mask i \<equiv> 
    ATOMIC 
      IF maskable i THEN 
        Basic (\<lambda>s. SOME t. masked t = (masked s)(i := True) \<and> masked_rest_eq s t) 
      FI 
    END"

(*
this operation should be atomic
*)
definition unmask :: "'i \<Rightarrow> 's com" 
  where "unmask i \<equiv> 
    ATOMIC 
      IF maskable i THEN 
        Basic (\<lambda>s. SOME t. masked t = (masked s)(i := False) \<and> masked_rest_eq s t) 
      FI 
    END"

definition disable_interrupt :: "'s com" 
  where "disable_interrupt \<equiv> Basic (\<lambda>s. SOME t. i_enabled t = False \<and> i_enabled_rest_eq s t)"

definition enable_interrupt :: "'s com" 
  where "enable_interrupt \<equiv> Basic (\<lambda>s. SOME t. i_enabled t = True \<and> i_enabled_rest_eq s t)"

definition get_evt_label :: "'e \<Rightarrow> 'p list \<Rightarrow> 'k \<Rightarrow> ('e,'p,'k) EventLabel" ("_ _ @ _" [0,0,0] 20)
  where "get_evt_label el ps k \<equiv> (el,(ps,k))"

(* a device can not interrupt itself, but if it has been interrupt other IRQ i, then i can be interrupted by the device *)
(* so we use d \<noteq> hd \<acute>stack, while not d \<notin> set \<acute>stack *)
(* PIC is not interupts, so d \<noteq> pic *)
(* have condition \<acute>stack = [], since hd is defined on nonempty list *)
(* iflag = True then masked interrupts of maskable ones can not occur, other can. 
   iflag = False: only unmaskable interrupts can occur, i.e. maskable interrupts are disabled. *)
definition IRQs :: "'i \<Rightarrow> (('e,'p,'k) EventLabel, 'k, 's,'s com option) event" 
  where "IRQs i \<equiv> 
    EVENT\<^sub>A ((pic_evt_name) [Irq i] @ pic)  (* atomic event *)
    WHEN \<acute>i_enabled \<and> (\<acute>iflag \<and> \<not>\<acute>masked i \<or> \<not>\<acute>iflag \<and> \<not>maskable i) \<and> (\<acute>stack = [] \<or> i \<noteq> hd \<acute>stack)
    THEN 
      push i
    END"

(*
the rely-guarantee condition of PIC is defined as default
I think its the same for different concrete cases.
However, we can define case-specific condition later, and assign it to the ``pic_rg'' var of locale 
*)
definition IRQs_RGCond :: "'i \<Rightarrow> 's PiCore_Hoare.rgformula"
  where "IRQs_RGCond d \<equiv> 
          RG[\<lbrace>True\<rbrace>,
            \<lbrace>True\<rbrace>,
            ((\<lbrace>(\<ordmasculine>stack = [] \<or> hd \<ordmasculine>stack \<noteq> d) \<and> \<ordfeminine>stack = d # \<ordmasculine>stack \<rbrace> \<inter> {(s,t). stack_rest_eq s t}) \<union> Id),
            \<lbrace>True\<rbrace>]"

definition IRQs_RGF :: "'i \<Rightarrow> (('e,'p,'k)EventLabel, 'k, 's,'s com option) rgformula_e"
  where "IRQs_RGF r \<equiv> (IRQs r, IRQs_RGCond r)"

definition "pic_rg \<equiv> (\<Union>d.{(IRQs d, IRQs_RGCond d)})"

end

locale monocore = 
  monocore0 stack iflag stack_rest_eq iflag_rest_eq Exec Irq pic_evt_name pic 
            maskable masked masked_rest_eq i_enabled i_enabled_rest_eq
for stack :: "'s \<Rightarrow> 'i list"
and iflag :: "'s \<Rightarrow> bool"  (* flag of interrupt, True: interrupt is open, False: close *)
and stack_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
and iflag_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
and Exec :: "'i \<Rightarrow> 'k" 
and Irq :: "'i \<Rightarrow> 'p" (* construct the parameter type of irq *)
and pic_evt_name :: "'e" (* the event name of IRQ of PIC *)
and pic :: 'k (* the name of PIC *)
and maskable :: "'i \<Rightarrow> bool" 
and masked :: "'s \<Rightarrow> 'i \<Rightarrow> bool"
and masked_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
and i_enabled :: "'s \<Rightarrow> bool"
and i_enabled_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
  +
  fixes s0 :: 's
  fixes evts_bind_i :: "'i \<Rightarrow> (('e,'p,'k) EventLabel,'k,'s,'s com option) rgformula_e set" 
    (* binding a set of events with rg condition to each interrupt *) 
    (* event ``IRQs'' is bound to PIC in default.  *)

  fixes pic_rg :: "'i \<Rightarrow> 's PiCore_Hoare.rgformula" (* the rg cond for PIC *)
  (*fixes whole_rg :: "'s rgformula" (* the RG cond for the whole system *)*)
  assumes inj_exec: "inj Exec" (* 'k = PIController | Exec 'i, thus Exec is injective *)
  assumes "iflag s0 = True"
  assumes "stack s0 = []"
  assumes all_basicevt: "\<forall>i. \<forall>e\<in>evts_bind_i i. is_basicevt (fst e)" (* all events are BASIC events *)
begin

definition "pic_rgf \<equiv> \<Union>i. {(IRQs i, pic_rg i)}"

definition stuck_stm :: "'s com \<Rightarrow> 'i \<Rightarrow> 's com" ("_ \<^enum> _")
  where "stuck_stm p d \<equiv> AWAIT \<acute>stack \<noteq> [] \<and> hd \<acute>stack = d THEN p END"

primrec stuckize_prog :: "'s com \<Rightarrow> 'i \<Rightarrow> 's com"
where "stuckize_prog (Basic a) i = stuck_stm (Basic a) i" |
      "stuckize_prog (Seq p1 p2) i = Seq (stuckize_prog p1 i) (stuckize_prog p2 i)" |
      "stuckize_prog (Cond b p1 p2) i = Cond b (stuckize_prog p1 i) (stuckize_prog p2 i)" |
      "stuckize_prog (While b p) i = While b (stuckize_prog p i)" |
      "stuckize_prog (Await b p) i = stuck_stm (Await b p) i"
      

primrec stuckize_prog2 :: "'s com option \<Rightarrow> 'i \<Rightarrow> 's com option"
where "stuckize_prog2 None i = None" |
      "stuckize_prog2 (Some P) i = Some (stuckize_prog P i)"

(*
stuckize each statement
////add (hd \<acute>stack = i) to the guard condition
*)
primrec stuckize_evt :: "('l,'k,'s, 's com option) event \<Rightarrow> 'i \<Rightarrow> ('l,'k,'s,'s com option) event"
where "stuckize_evt (BasicEvent e) i = (BasicEvent (fst e, (fst (snd e), stuckize_prog2 (snd (snd e)) i)))" |
      "stuckize_evt (AnonyEvent p) i = AnonyEvent (stuckize_prog2 p i)"

(* add the stuck at the begining of each statement of events, except those of PIC *)
definition evts_bind_stuckize :: "'k \<Rightarrow> (('e,'p,'k) EventLabel,'k,'s,'s com option) rgformula_e set"
where "evts_bind_stuckize k \<equiv>
  (if k = pic then pic_rgf 
   else {(e,rg). \<exists>e' i. k = Exec i \<and> e = stuckize_evt e' i \<and> (e',rg)\<in>evts_bind_i i})"

definition "get_esys \<equiv> \<lambda>k. rgf_EvtSys (evts_bind_stuckize k)"

definition get_esys_f :: "'k \<Rightarrow> (('e,'p,'k) EventLabel,'k,'s,'s com option) rgformula_es"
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
    apply auto[1]
  apply(simp add:get_int_pre_def get_int_rely_def get_un_guar_def get_un_post_def 
          Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def getrgformula_def Rely\<^sub>e\<^sub>s_def Rely\<^sub>e_def evts_bind_stuckize_def)
    apply auto[1]
  apply(simp add:Guar\<^sub>e_def Guar\<^sub>e\<^sub>s_def getrgformula_def get_un_guar_def Guar\<^sub>f_def evts_bind_stuckize_def stuckize_evt_def) 
    apply auto[1]
  apply(simp add:Post\<^sub>e_def Post\<^sub>e\<^sub>s_def getrgformula_def get_un_post_def Post\<^sub>f_def evts_bind_stuckize_def stuckize_evt_def) 
    apply auto[1]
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

lemma basic_stuckize_basic: "is_basicevt e \<Longrightarrow> is_basicevt (stuckize_evt e y)"
  apply(induct e) apply auto
done

theorem parsys_sat_inv:
  "rghoare_pes \<Gamma> (get_parsys_f) init {} UNIV UNIV \<Longrightarrow>
  \<forall>erg\<in>all_evts get_parsys_f. the (evtrgfs (E\<^sub>e erg)) = snd erg \<Longrightarrow>
  \<forall>k. \<forall>ef\<in>evts_bind_i k. stable invar (Guar\<^sub>e ef) \<Longrightarrow>
  \<forall>ef\<in>pic_rgf. stable invar (Guar\<^sub>e ef) \<Longrightarrow> 
  init\<subseteq>invar \<Longrightarrow>
  invariant_of_pares \<Gamma> (paresys_spec get_parsys_f) init invar"
apply(rule invariant_theorem[of \<Gamma> get_parsys_f init evtrgfs invar])
  apply simp
  apply(simp add:get_parsys_f_def get_esys_f_def all_evts_def E\<^sub>e_def get_esys_def evts_bind_stuckize_def pic_rgf_def)
    apply auto[1] apply(simp add:IRQs_def) 
      using all_basicevt basic_stuckize_basic apply fastforce
      using all_basicevt basic_stuckize_basic apply fastforce

  apply(simp add:get_parsys_f_def get_esys_f_def all_evts_def get_esys_def Guar\<^sub>e_def) apply auto[1]
      apply (smt evts_bind_stuckize_def mem_Collect_eq old.prod.case snd_conv)
  apply simp
done



end

end