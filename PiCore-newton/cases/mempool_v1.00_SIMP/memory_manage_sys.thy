(*
Created by Yongwang Zhao (zhaoyw@buaa.edu.cn)
School of Computer Science & Engineering, Beihang University, China
*)

theory memory_manage_sys
imports rg_cond func_cor_other func_cor_mempoolfree  func_cor_mempoolalloc
begin

section \<open> formal specification of Zephyr memory management \<close>
definition Mem_pool_alloc_RGF :: "Thread \<Rightarrow> mempool_ref \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (EventLabel, Core, State, State com option) rgformula_e"
where "Mem_pool_alloc_RGF t p sz timeout 
  \<equiv> (Mem_pool_alloc t p sz timeout, Mem_pool_alloc_RGCond t p sz timeout)"

definition Mem_pool_free_RGF :: "Thread \<Rightarrow> Mem_block \<Rightarrow> (EventLabel, Core, State, State com option) rgformula_e"
where "Mem_pool_free_RGF t b \<equiv> (Mem_pool_free t b, Mem_pool_free_RGCond t b)"

definition Schedule_RGF :: "Thread \<Rightarrow> (EventLabel, Core, State, State com option) rgformula_e"
where "Schedule_RGF t \<equiv> (Schedule t, Schedule_RGCond t)"

definition Tick_RGF :: "(EventLabel, Core, State, State com option) rgformula_e"
where "Tick_RGF \<equiv> (Tick, Tick_RGCond)"

definition Thread_RGF :: "Thread \<Rightarrow> (EventLabel, Core, State, State com option) rgformula_es"
where "Thread_RGF t \<equiv>  (rgf_EvtSys ((\<Union>(p, sz, timeout).{Mem_pool_alloc_RGF t p sz timeout}) \<union>
                         (\<Union>b. {Mem_pool_free_RGF t b})),
         RG[(Mem_pool_free_pre t \<inter> Mem_pool_alloc_pre t),
            (Mem_pool_free_rely t \<inter> Mem_pool_alloc_rely t),
            (Mem_pool_free_guar t \<union> Mem_pool_alloc_guar t),
            (Mem_pool_free_post t \<union> (\<Union>(p, sz, timeout).Mem_pool_alloc_post t p sz timeout))])"

definition Scheduler_RGF :: "(EventLabel, Core, State, State com option) rgformula_es"
where "Scheduler_RGF \<equiv>  (rgf_EvtSys (\<Union>t. {Schedule_RGF t}),
         RG[{s. inv s}, Schedule_rely, Schedule_guar, {s. inv s}])"

definition Timer_RGF :: "(EventLabel, Core, State, State com option) rgformula_es"
where "Timer_RGF \<equiv>  (rgf_EvtSys {Tick_RGF},
         RG[\<lbrace>True\<rbrace>, Tick_rely, Tick_guar, \<lbrace>True\<rbrace>])"

definition Memory_manage_system_Spec :: "(EventLabel, Core, State, State com option) rgformula_par"
where "Memory_manage_system_Spec k \<equiv> 
    case k of (\<T> t) \<Rightarrow> Thread_RGF t
            | \<S> \<Rightarrow> Scheduler_RGF
            | Timer \<Rightarrow> Timer_RGF"


section \<open> functional correctness of the whole specification\<close>
definition "sys_rely \<equiv> {}"
(*definition "sys_rely \<equiv> {(s,t). inv s \<longrightarrow> inv t}"*)
(*definition "sys_rely \<equiv> (\<Inter>t. lvars_nochange_rel t) \<inter> gvars_conf_stable \<inter> {(s,t). inv s \<longrightarrow> inv t}"*)

definition "sys_guar \<equiv> Tick_guar \<union> Schedule_guar \<union> (\<Union>t. (Mem_pool_free_guar t \<union> Mem_pool_alloc_guar t))"

lemma scheduler_esys_sat: "\<Gamma> \<turnstile> fst (Memory_manage_system_Spec \<S>) 
  sat\<^sub>s [Pre\<^sub>e\<^sub>s (Memory_manage_system_Spec \<S>), 
        Rely\<^sub>e\<^sub>s (Memory_manage_system_Spec \<S>), 
        Guar\<^sub>e\<^sub>s (Memory_manage_system_Spec \<S>), 
        Post\<^sub>e\<^sub>s (Memory_manage_system_Spec \<S>)]"
apply(simp add:Memory_manage_system_Spec_def Scheduler_RGF_def Schedule_RGF_def)
  apply(rule EvtSys_h)
    apply auto[1] apply(simp add:E\<^sub>e_def Pre\<^sub>e_def Rely\<^sub>e_def Guar\<^sub>e_def Post\<^sub>e_def)
    using Schedule_satRG apply(simp add:Schedule_RGCond_def Evt_sat_RG_def Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def)
    apply fast
    apply(simp add:Pre\<^sub>e\<^sub>s_def Pre\<^sub>e_def Schedule_RGCond_def)
    apply(simp add:Rely\<^sub>e\<^sub>s_def Rely\<^sub>e_def Schedule_RGCond_def)
    apply(simp add:Guar\<^sub>e\<^sub>s_def Guar\<^sub>e_def Schedule_RGCond_def)
    apply(simp add:Post\<^sub>e\<^sub>s_def Post\<^sub>e_def Schedule_RGCond_def)
    apply(simp add:Post\<^sub>e_def Pre\<^sub>e_def Schedule_RGCond_def getrgformula_def) 
    apply(simp add:Pre\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def getrgformula_def)
      using stable_inv_sched_rely apply(simp add:stable_def)
    apply(simp add:Guar\<^sub>e\<^sub>s_def getrgformula_def Schedule_guar_def) 
done

lemma thread_esys_sat: "\<Gamma> \<turnstile> fst (Memory_manage_system_Spec (\<T> x)) 
  sat\<^sub>s [Pre\<^sub>e\<^sub>s (Memory_manage_system_Spec (\<T> x)), 
        Rely\<^sub>e\<^sub>s (Memory_manage_system_Spec (\<T> x)), 
        Guar\<^sub>e\<^sub>s (Memory_manage_system_Spec (\<T> x)), 
        Post\<^sub>e\<^sub>s (Memory_manage_system_Spec (\<T> x))]"
apply(simp add:Memory_manage_system_Spec_def Thread_RGF_def Mem_pool_alloc_RGF_def Mem_pool_free_RGF_def)
apply(rule EvtSys_h)
  apply auto[1] 
    apply(simp add:E\<^sub>e_def Pre\<^sub>e_def Rely\<^sub>e_def Guar\<^sub>e_def Post\<^sub>e_def getrgformula_def Mem_pool_alloc_RGCond_def)
      using Mempool_alloc_satRG apply(simp add:Evt_sat_RG_def Mem_pool_alloc_RGCond_def 
                                      getrgformula_def Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def) apply fast
    apply(simp add:E\<^sub>e_def Pre\<^sub>e_def Rely\<^sub>e_def Guar\<^sub>e_def Post\<^sub>e_def getrgformula_def Mem_pool_free_RGCond_def)
      using Mempool_free_satRG apply(simp add:Evt_sat_RG_def Mem_pool_free_RGCond_def 
                                      getrgformula_def Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def) apply fast
  apply auto[1]
    apply(simp add:Pre\<^sub>e\<^sub>s_def Pre\<^sub>e_def getrgformula_def Mem_pool_alloc_RGCond_def)
    apply(simp add:Pre\<^sub>e\<^sub>s_def Pre\<^sub>e_def getrgformula_def Mem_pool_free_RGCond_def)
  apply auto[1]
    apply(simp add:Rely\<^sub>e\<^sub>s_def Rely\<^sub>e_def getrgformula_def Mem_pool_alloc_RGCond_def)
    apply(simp add:Rely\<^sub>e\<^sub>s_def Rely\<^sub>e_def getrgformula_def Mem_pool_free_RGCond_def)
  apply auto[1]
    apply(simp add:Guar\<^sub>e\<^sub>s_def Guar\<^sub>e_def getrgformula_def Mem_pool_alloc_RGCond_def)
    apply(simp add:Guar\<^sub>e\<^sub>s_def Guar\<^sub>e_def getrgformula_def Mem_pool_free_RGCond_def)
  apply auto[1]
    apply(simp add:Post\<^sub>e\<^sub>s_def Post\<^sub>e_def getrgformula_def Mem_pool_alloc_RGCond_def) apply auto[1]
    apply(simp add:Post\<^sub>e\<^sub>s_def Post\<^sub>e_def getrgformula_def Mem_pool_free_RGCond_def)
  apply auto[1]
    apply(simp add:Post\<^sub>e_def Pre\<^sub>e_def Mem_pool_alloc_RGCond_def getrgformula_def Mem_pool_alloc_post_def)
    apply(simp add:Post\<^sub>e_def Pre\<^sub>e_def Mem_pool_alloc_RGCond_def Mem_pool_free_RGCond_def 
          getrgformula_def Mem_pool_alloc_post_def)
    apply(simp add:Post\<^sub>e_def Pre\<^sub>e_def Mem_pool_alloc_RGCond_def Mem_pool_free_RGCond_def 
          getrgformula_def Mem_pool_free_post_def)
    apply(simp add:Post\<^sub>e_def Pre\<^sub>e_def Mem_pool_free_RGCond_def getrgformula_def Mem_pool_free_post_def)
  apply(simp add:Pre\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def getrgformula_def Mem_pool_free_rely_def Mem_pool_alloc_rely_def) 
    defer 1 (* proved in mem_alloc *)
  apply(simp add:Guar\<^sub>e\<^sub>s_def getrgformula_def Mem_pool_free_guar_def)
  using mem_pool_free_pre_stb apply(simp add:Mem_pool_free_rely_def)
done

lemma timer_esys_sat: "\<Gamma> \<turnstile> fst (Memory_manage_system_Spec Timer) 
  sat\<^sub>s [Pre\<^sub>e\<^sub>s (Memory_manage_system_Spec Timer), 
        Rely\<^sub>e\<^sub>s (Memory_manage_system_Spec Timer), 
        Guar\<^sub>e\<^sub>s (Memory_manage_system_Spec Timer), 
        Post\<^sub>e\<^sub>s (Memory_manage_system_Spec Timer)]"
apply(simp add:Memory_manage_system_Spec_def Timer_RGF_def Tick_RGF_def)
apply(rule EvtSys_h)
  apply auto[1] apply(simp add:E\<^sub>e_def Pre\<^sub>e_def Rely\<^sub>e_def Guar\<^sub>e_def Post\<^sub>e_def)
    using Tick_satRG apply(simp add:Tick_RGCond_def Evt_sat_RG_def Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def) 
    apply fast
  apply(simp add:Pre\<^sub>e\<^sub>s_def Pre\<^sub>e_def Tick_RGCond_def)
  apply(simp add:Rely\<^sub>e\<^sub>s_def Rely\<^sub>e_def Tick_RGCond_def)
  apply(simp add:Guar\<^sub>e\<^sub>s_def Guar\<^sub>e_def Tick_RGCond_def)
  apply(simp add:Post\<^sub>e\<^sub>s_def Post\<^sub>e_def Tick_RGCond_def)
  apply(simp add:Post\<^sub>e_def Pre\<^sub>e_def Tick_RGCond_def getrgformula_def) 
  apply(simp add:Pre\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def getrgformula_def)
    using stable_inv_sched_rely apply(simp add:stable_def)
  apply(simp add:Guar\<^sub>e\<^sub>s_def getrgformula_def Tick_guar_def) 
done

lemma esys_sat: "\<Gamma> \<turnstile> fst (Memory_manage_system_Spec k) 
  sat\<^sub>s [Pre\<^sub>e\<^sub>s (Memory_manage_system_Spec k), 
        Rely\<^sub>e\<^sub>s (Memory_manage_system_Spec k), 
        Guar\<^sub>e\<^sub>s (Memory_manage_system_Spec k), 
        Post\<^sub>e\<^sub>s (Memory_manage_system_Spec k)]"
  apply(induct k)
  using scheduler_esys_sat apply fast
  using thread_esys_sat apply fast
  using timer_esys_sat apply fast
done

lemma s0_esys_pre: "{s0} \<subseteq> Pre\<^sub>e\<^sub>s (Memory_manage_system_Spec k)"
apply(induct k)
  apply(simp add:Memory_manage_system_Spec_def Pre\<^sub>e\<^sub>s_def Scheduler_RGF_def getrgformula_def)
    using s0_inv apply fast
  apply(simp add:Memory_manage_system_Spec_def Pre\<^sub>e\<^sub>s_def Thread_RGF_def getrgformula_def)
    using s0_inv s0a4 s0a10 apply auto[1]
  apply(simp add:Memory_manage_system_Spec_def Pre\<^sub>e\<^sub>s_def Timer_RGF_def getrgformula_def)
done

lemma alloc_free_eq_guar: "Mem_pool_free_guar x = Mem_pool_alloc_guar x"
  by(simp add:Mem_pool_free_guar_def Mem_pool_alloc_guar_def)

lemma alloc_free_eq_rely: "Mem_pool_free_rely x = Mem_pool_alloc_rely x"
  by(simp add:Mem_pool_free_rely_def Mem_pool_alloc_rely_def)

lemma esys_guar_in_other:
  "jj \<noteq> k \<longrightarrow> Guar\<^sub>e\<^sub>s (Memory_manage_system_Spec jj) \<subseteq> Rely\<^sub>e\<^sub>s (Memory_manage_system_Spec k)"
apply auto
apply(induct jj)
  apply(induct k)
    apply simp
    apply(simp add:Guar\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def Memory_manage_system_Spec_def Scheduler_RGF_def Thread_RGF_def getrgformula_def)
      using schedguar_in_allocrely  apply(simp add:Mem_pool_free_rely_def Mem_pool_alloc_rely_def) apply auto[1]
    apply(simp add:Guar\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def Memory_manage_system_Spec_def Scheduler_RGF_def Timer_RGF_def getrgformula_def)
      using schedguar_in_tickrely apply auto[1]
  apply(induct k)
    apply(simp add:Guar\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def Memory_manage_system_Spec_def Scheduler_RGF_def Thread_RGF_def getrgformula_def)
      apply auto[1]
      using allocguar_in_schedrely alloc_free_eq_guar apply fast
      using allocguar_in_schedrely apply fast
    apply(simp add:Guar\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def Memory_manage_system_Spec_def Thread_RGF_def getrgformula_def)
      apply auto[1]
      using allocguar_in_allocrely alloc_free_eq_guar alloc_free_eq_rely apply fast+
    apply(simp add:Guar\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def Memory_manage_system_Spec_def Timer_RGF_def Thread_RGF_def getrgformula_def)
      apply auto[1]
      using allocguar_in_tickrely alloc_free_eq_guar alloc_free_eq_rely apply fast+
  apply(induct k)
    apply(simp add:Guar\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def Memory_manage_system_Spec_def Scheduler_RGF_def Timer_RGF_def getrgformula_def)
      using tickguar_in_schedrely apply fast
    apply(simp add:Guar\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def Memory_manage_system_Spec_def Thread_RGF_def Timer_RGF_def getrgformula_def)
      apply auto[1]
      using tickguar_in_allocrely alloc_free_eq_guar alloc_free_eq_rely apply fast+
done

lemma esys_guar_in_sys: "Guar\<^sub>e\<^sub>s (Memory_manage_system_Spec k) \<subseteq> sys_guar"
apply(induct k)
  apply(simp add:Guar\<^sub>e\<^sub>s_def Memory_manage_system_Spec_def Scheduler_RGF_def getrgformula_def sys_guar_def) apply auto[1]
  apply(simp add:Guar\<^sub>e\<^sub>s_def Memory_manage_system_Spec_def Thread_RGF_def getrgformula_def sys_guar_def) apply auto[1]
  apply(simp add:Guar\<^sub>e\<^sub>s_def Memory_manage_system_Spec_def Timer_RGF_def getrgformula_def sys_guar_def) apply auto[1]
done

lemma mem_sys_sat: "\<Gamma> \<turnstile> Memory_manage_system_Spec SAT [{s0}, sys_rely, sys_guar, UNIV]"
apply(rule ParallelESys[of \<Gamma> Memory_manage_system_Spec"{s0}" sys_rely sys_guar UNIV])
  apply clarify using esys_sat apply fast
  using s0_esys_pre apply fast
  apply(simp add:sys_rely_def)
  using esys_guar_in_other apply fast
  using esys_guar_in_sys apply fast
  apply simp
done

end
