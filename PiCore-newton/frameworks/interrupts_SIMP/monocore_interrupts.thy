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

masking/unmasking and maskable interrupts are not supported in this version.
we assume all interrupts are maskable, and thus when iflag = False, all interrupts are dead.
*)
theory monocore_interrupts
imports "PiCore-SIMP.picore_SIMP_lemma"

begin

type_synonym ('e,'p,'k) EventLabel = "'e \<times> ('p list \<times> 'k)"

(* 
's: type of state
'k: type of core (devices)
'p: type of event parameter
'e: type of event name
*)
locale monocore0 =
  fixes stack :: "'s \<Rightarrow> 'k list"
  fixes iflag :: "'s \<Rightarrow> bool"  (* flag of interrupt, True: interrupt is open, False: close *)
  fixes stack_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
  fixes iflag_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
  fixes Irq :: "'k \<Rightarrow> 'p" (* construct the parameter type of irq *)
  fixes pic_evt_name :: "'e" (* the event name of IRQ of PIC *)
  fixes pic :: 'k (* the name of PIC *)
begin

definition iret :: "'s com" 
  where "iret \<equiv> Basic (\<lambda>s. SOME t. stack t = tl (stack s) \<and> stack_rest_eq s t)"

definition push :: "'k \<Rightarrow> 's com" 
  where "push d \<equiv> Basic (\<lambda>s. SOME t. stack t = d # stack s \<and> stack_rest_eq s t)"

definition cli :: "'s com" 
  where "cli \<equiv> Basic (\<lambda>s. SOME t. iflag t = False \<and> iflag_rest_eq s t)"

definition sti :: "'s com" 
  where "sti \<equiv> Basic (\<lambda>s. SOME t. iflag t = True \<and> iflag_rest_eq s t)"

definition get_evt_label :: "'e \<Rightarrow> 'p list \<Rightarrow> 'k \<Rightarrow> ('e,'p,'k) EventLabel" ("_ _ @ _" [0,0,0] 20)
  where "get_evt_label el ps k \<equiv> (el,(ps,k))"

(* a device can not interrupt itself, but if it has been interrupt other IRQ i, then i can be interrupted by the device *)
(* so we use d \<noteq> hd \<acute>stack, while not d \<notin> set \<acute>stack *)
(* PIC is not interupts, so d \<noteq> pic *)
(* have condition \<acute>stack = [], since hd is defined on nonempty list *)
definition IRQs :: "'k \<Rightarrow> (('e,'p,'k) EventLabel, 'k, 's, 's com option) event" 
  where "IRQs d \<equiv> 
    EVENT\<^sub>A ((pic_evt_name) [Irq d] @ pic)  (* atomic event *)
    WHEN \<acute>iflag \<and> (\<acute>stack = [] \<or> d \<noteq> hd \<acute>stack) \<and> d \<noteq> pic
    THEN 
      push d
    END"

(*
the rely-guarantee condition of PIC is defined as default
I think its the same for different concrete cases.
However, we can define case-specific condition later, and assign it to the ``pic_rg'' var of locale 
*)
definition IRQs_RGCond :: "'k \<Rightarrow> 's PiCore_Hoare.rgformula"
  where "IRQs_RGCond d \<equiv> 
          RG[\<lbrace>True\<rbrace>,
            \<lbrace>True\<rbrace>,
            ((\<lbrace>(\<ordmasculine>stack = [] \<or> hd \<ordmasculine>stack \<noteq> d) \<and> \<ordfeminine>stack = d # \<ordmasculine>stack \<and> d \<noteq> pic \<rbrace> \<inter> {(s,t). stack_rest_eq s t}) \<union> Id),
            \<lbrace>True\<rbrace>]"

definition IRQs_RGF :: "'k \<Rightarrow> (('e,'p,'k)EventLabel, 'k, 's, 's com option) rgformula_e"
  where "IRQs_RGF r \<equiv> (IRQs r, IRQs_RGCond r)"

(* definition "pic_rg \<equiv> (\<Union>d.{(IRQs d, IRQs_RGCond d)})" *)
definition "pic_rg \<equiv> {t. \<exists>d. d \<noteq> pic \<and> t = (IRQs d, IRQs_RGCond d)}"

end

locale monocore = monocore0 stack iflag stack_rest_eq iflag_rest_eq Irq pic_evt_name pic
for stack :: "'s \<Rightarrow> 'k list"
and iflag :: "'s \<Rightarrow> bool"  (* flag of interrupt, True: interrupt is open, False: close *)
and stack_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
and iflag_rest_eq :: "'s \<Rightarrow> 's \<Rightarrow> bool" 
and Irq :: "'k \<Rightarrow> 'p" (* construct the parameter type of irq *)
and pic_evt_name :: "'e" (* the event name of IRQ of PIC *)
and pic :: 'k (* the name of PIC *)
  +
  fixes s0 :: 's
  fixes evts_bind :: "'k \<Rightarrow> (('e,'p,'k) EventLabel,'k,'s, 's com option) rgformula_e set" (* binding a set of events with rg condition to each system *) 
    (* event ``IRQs'' is bound to PIC in default.  *)

  fixes pic_rg :: "(('e,'p,'k) EventLabel,'k,'s, 's com option) rgformula_e set" (* the rg cond for PIC *)
  (*fixes whole_rg :: "'s rgformula" (* the RG cond for the whole system *)*)
  assumes "iflag s0 = True"
  assumes "stack s0 = []"
  assumes evts_bind_pic: "evts_bind pic = pic_rg" 
  assumes evts_bind_pic_evt: "(\<Union>ef\<in>pic_rg. {fst ef}) = ({t. \<exists>k. k \<noteq> pic \<and> t = IRQs k})"
  assumes all_basicevt: "\<forall>k. \<forall>e\<in>evts_bind k. is_basicevt (fst e)" (* all events are BASIC events *)
begin


definition stuck_stm :: "'s com \<Rightarrow> 'k \<Rightarrow> 's com" ("_ \<^enum> _")
  where "stuck_stm p d \<equiv> AWAIT \<acute>stack \<noteq> [] \<and> hd \<acute>stack = d THEN p END"

primrec stuckize_prog :: "'s com \<Rightarrow> 'k \<Rightarrow> 's com"
where "stuckize_prog (Basic a) i = stuck_stm (Basic a) i" |
      "stuckize_prog (Seq p1 p2) i = Seq (stuckize_prog p1 i) (stuckize_prog p2 i)" |
      "stuckize_prog (Cond b p1 p2) i = Cond b (stuckize_prog p1 i) (stuckize_prog p2 i)" |
      "stuckize_prog (While b p) i = While b (stuckize_prog p i)" |
      "stuckize_prog (Await b p) i = stuck_stm (Await b p) i" 
      
primrec stuckize_prog2 :: "'s com option \<Rightarrow> 'k \<Rightarrow> 's com option"
where "stuckize_prog2 None i = None" |
      "stuckize_prog2 (Some P) i = Some (stuckize_prog P i)"

(*
stuckize each statement
////add (hd \<acute>stack = i) to the guard condition
*)
primrec stuckize_evt :: "('l,'k,'s, 's com option) event \<Rightarrow> 'k \<Rightarrow> ('l,'k,'s, 's com option) event"
where "stuckize_evt (BasicEvent e) i = (BasicEvent (fst e, (fst (snd e), stuckize_prog2 (snd (snd e)) i)))" |
      "stuckize_evt (AnonyEvent p) i = AnonyEvent (stuckize_prog2 p i)"

(* add the stuck at the begining of each statement of events, except those of PIC *)
definition "evts_bind_stuckize \<equiv> 
  (\<lambda>k. if k = pic then evts_bind k else {(e,rg). \<exists>e'. e = stuckize_evt e' k \<and> (e',rg)\<in>evts_bind k})"

definition "get_esys \<equiv> \<lambda>k. rgf_EvtSys (evts_bind_stuckize k)"

definition get_esys_f :: "'k \<Rightarrow> (('e,'p,'k) EventLabel,'k,'s, 's com option) rgformula_es"
where "get_esys_f \<equiv> \<lambda>k. (get_esys k, RG[get_int_pre (evts_bind k), get_int_rely (evts_bind k), 
                                         get_un_guar (evts_bind k), get_un_post (evts_bind k)])"

definition "get_parsys_f \<equiv> \<lambda>k. get_esys_f k"

lemma esys_sat_rg:
assumes evs_sat: "\<forall>ef\<in>evts_bind_stuckize k. \<Gamma> (fst ef) \<turnstile> (snd ef)"
assumes ev_pst_in_pre: "\<forall>ef1 ef2. ef1\<in> evts_bind_stuckize k \<and> ef2\<in> evts_bind_stuckize k \<longrightarrow> Post\<^sub>e ef1 \<subseteq> Pre\<^sub>e ef2"
assumes stb: "stable (get_int_pre (evts_bind k)) (get_int_rely (evts_bind k))"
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
  assumes stb: "\<forall>k. stable (get_int_pre (evts_bind k)) (get_int_rely (evts_bind k))"
  assumes id_guar: "\<forall>k. \<forall>s. (s, s)\<in>Guar\<^sub>e\<^sub>s (get_parsys_f k)"
  assumes pre_in: "\<forall>k. Pre\<^sub>f whole_rg \<subseteq> get_int_pre (evts_bind k)"
  assumes rely_in: "\<forall>k. Rely\<^sub>f whole_rg \<subseteq> get_int_rely (evts_bind k)"
  assumes guar_rely: "\<forall>i j. i \<noteq> j \<longrightarrow> get_un_guar (evts_bind i) \<subseteq> get_int_rely (evts_bind j)"
  assumes guar_in: "\<forall>k. get_un_guar (evts_bind k) \<subseteq> Guar\<^sub>f whole_rg"
  assumes post_in: "\<forall>k. get_un_post (evts_bind k) \<subseteq> Post\<^sub>f whole_rg"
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


thm invariant_theorem

end

end