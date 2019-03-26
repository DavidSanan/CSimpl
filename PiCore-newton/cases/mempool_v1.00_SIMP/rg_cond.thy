(*
Created by Yongwang Zhao (zhaoyw@buaa.edu.cn)
School of Computer Science & Engineering, Beihang University, China
*)

theory rg_cond
imports mem_spec invariant (*"../picore-lib/picore_lemma"*)
begin

section \<open>Rely-guarantee condition of events\<close>

subsection \<open>defs of rely-guarantee conditions\<close>
definition lvars_nochange :: "Thread \<Rightarrow> State \<Rightarrow> State \<Rightarrow> bool"
where "lvars_nochange t r s \<equiv> 
    i r t = i s t \<and> j r t = j s t \<and> ret r t = ret s t
    \<and> endt r t = endt s t \<and> rf r t = rf s t \<and> tmout r t = tmout s t
    \<and> lsizes r t = lsizes s t \<and> alloc_l r t = alloc_l s t \<and> free_l r t = free_l s t 
    \<and> from_l r t = from_l s t \<and> blk r t = blk s t \<and> nodev r t = nodev s t 
    \<and> bn r t = bn s t \<and> lbn r t = lbn s t \<and> lsz r t = lsz s t \<and> block2 r t = block2 s t 
    \<and> free_block_r r t = free_block_r s t \<and> alloc_lsize_r r t = alloc_lsize_r s t \<and> lvl r t = lvl s t \<and> bb r t = bb s t
    \<and> block_pt r t = block_pt s t \<and> th r t = th s t \<and> need_resched r t = need_resched s t
    \<and> mempoolalloc_ret r t = mempoolalloc_ret s t
    \<and> freeing_node r t = freeing_node s t \<and> allocating_node r t = allocating_node s t"

definition lvars_nochange_rel :: "Thread \<Rightarrow> (State \<times> State) set"
where "lvars_nochange_rel t \<equiv> {(s,r). lvars_nochange t s r}"

definition lvars_nochange_4all :: "(State \<times> State) set"
where "lvars_nochange_4all \<equiv> {(s,r). \<forall>t. lvars_nochange t s r}"

definition lvars_nochange1 :: "Thread \<Rightarrow> State \<Rightarrow> State \<Rightarrow> bool"
where "lvars_nochange1 t r s \<equiv> freeing_node r t = freeing_node s t \<and> allocating_node r t = allocating_node s t"

definition lvars_nochange1_rel :: "Thread \<Rightarrow> (State \<times> State) set"
where "lvars_nochange1_rel t \<equiv> {(s,r). lvars_nochange1 t s r}"

definition lvars_nochange1_4all :: "(State \<times> State) set"
where "lvars_nochange1_4all \<equiv> {(s,r). \<forall>t. lvars_nochange1 t s r}"

lemma lvars_nochange_trans:
"lvars_nochange t x y \<Longrightarrow> lvars_nochange t y z \<Longrightarrow> lvars_nochange t x z"
apply(simp add:lvars_nochange_def)
done

lemma lvars_nochange_sym:
"lvars_nochange t x y \<Longrightarrow> lvars_nochange t y x"
apply(simp add:lvars_nochange_def)
done

lemma lvars_nochange_refl:
"lvars_nochange t x x"
apply(simp add:lvars_nochange_def)
done

lemma lvars_nc_nc1: "lvars_nochange t r s \<Longrightarrow> lvars_nochange1 t r s"
  unfolding lvars_nochange_def lvars_nochange1_def by simp

lemma lv_noch_all1: "(s,r)\<in>lvars_nochange_4all 
      \<Longrightarrow> (s,r)\<in>lvars_nochange_rel t \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> (s,r)\<in>lvars_nochange_rel t')"
  unfolding lvars_nochange_4all_def lvars_nochange_rel_def by auto

lemma lv_noch_all2: "(s,r)\<in>lvars_nochange_rel t \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' s r) 
        \<Longrightarrow> (s,r)\<in>lvars_nochange_4all"
  unfolding lvars_nochange_4all_def lvars_nochange_rel_def by auto
  
definition gvars_nochange :: "State \<Rightarrow> State \<Rightarrow> bool"
where "gvars_nochange s r \<equiv> cur r = cur s \<and> tick r = tick s \<and> thd_state r = thd_state s 
                          \<and> mem_pools r = mem_pools s \<and> mem_pool_info r = mem_pool_info s"

definition gvars_nochange_rel :: "(State \<times> State) set"
where "gvars_nochange_rel \<equiv> {(s,r). gvars_nochange s r}"

definition gvars_conf :: "State \<Rightarrow> State \<Rightarrow> bool"
where "gvars_conf s r \<equiv> 
  mem_pools r = mem_pools s 
    \<and> (\<forall>p. buf (mem_pool_info s p) = buf (mem_pool_info r p) 
          \<and> max_sz (mem_pool_info s p) = max_sz (mem_pool_info r p) 
          \<and> n_max (mem_pool_info s p) = n_max (mem_pool_info r p) 
          \<and> n_levels (mem_pool_info s p) = n_levels (mem_pool_info r p)
          \<and> length (levels (mem_pool_info s p)) = length (levels (mem_pool_info r p))
          \<and> (\<forall>i. length (bits (levels (mem_pool_info s p) ! i))
                   = length (bits (levels (mem_pool_info r p) ! i))) )"

definition gvars_conf_stable :: "(State \<times> State) set"
where "gvars_conf_stable \<equiv> {(s,r). gvars_conf s r}"

definition inv_sta_rely :: "(State \<times> State) set"
where "inv_sta_rely \<equiv> {(s,r). inv s \<longrightarrow> inv r}"

definition inv_sta_guar :: "(State \<times> State) set"
where "inv_sta_guar \<equiv> {(s,r). inv s \<longrightarrow> inv r}"


lemma glnochange_inv0:
  "(a, b) \<in> lvars_nochange1_4all \<Longrightarrow> cur a = cur b \<Longrightarrow>
     thd_state a = thd_state b \<Longrightarrow> mem_pools a = mem_pools b \<Longrightarrow>
     mem_pool_info a = mem_pool_info b \<Longrightarrow> inv a \<Longrightarrow> inv b"
  apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def inv_def)
  apply(rule conjI) apply(simp add:inv_cur_def)
    apply(rule conjI) apply(simp add:inv_thd_waitq_def) apply auto[1]
    apply(rule conjI) apply(simp add:inv_mempool_info_def)
    apply(rule conjI) apply(simp add:inv_bitmap_freelist_def)
    apply(rule conjI) apply(simp add:inv_bitmap_def)
    apply(rule conjI) apply(simp add: inv_aux_vars_def mem_block_addr_valid_def) 
    apply(rule conjI) apply(simp add:inv_bitmap0_def)
    apply(rule conjI) apply(simp add:inv_bitmapn_def)
    apply(simp add:inv_bitmap_not4free_def)
done

lemma glnochange_inv1:
  "(a, b) \<in> lvars_nochange_4all \<Longrightarrow> cur a = cur b \<Longrightarrow>
     thd_state a = thd_state b \<Longrightarrow> mem_pools a = mem_pools b \<Longrightarrow>
     mem_pool_info a = mem_pool_info b \<Longrightarrow> inv a \<Longrightarrow> inv b"
  apply(simp add:lvars_nochange_4all_def lvars_nochange_def)
  using glnochange_inv0
  apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def) 
  by metis

lemma glnochange_inv: 
  "inv a \<Longrightarrow> \<forall>t'. t' \<noteq> t1 \<longrightarrow> lvars_nochange t' a b 
      \<Longrightarrow> gvars_nochange a b \<Longrightarrow> lvars_nochange t1 a b \<Longrightarrow> inv b" 
  apply(subgoal_tac "(a, b) \<in> lvars_nochange_4all")
    apply(simp add: gvars_nochange_def)
    using glnochange_inv1 apply auto
  using lv_noch_all2[of a b t1] apply auto[1] 
  by(simp add: lvars_nochange_rel_def)

definition Schedule_rely :: "(State \<times> State) set"
where "Schedule_rely \<equiv> {(s,r). inv s \<longrightarrow> inv r} \<union> Id"

definition Schedule_guar :: "(State \<times> State) set"
where "Schedule_guar \<equiv> 
  ((*\<lbrace>(\<ordmasculine>cur \<noteq> Some t \<longrightarrow> 
          (\<ordmasculine>cur \<noteq> None \<longrightarrow> \<ordfeminine>thd_state = (\<ordmasculine>thd_state (the (\<ordmasculine>cur) := READY))(t := RUNNING) \<and> \<ordfeminine>cur = Some t)
        \<and> (\<ordmasculine>cur = None \<longrightarrow> \<ordfeminine>thd_state = \<ordmasculine>thd_state (t := RUNNING)) \<and> \<ordfeminine>cur = Some t)
    \<and> (\<ordmasculine>cur = Some t \<longrightarrow> \<ordfeminine>thd_state = \<ordmasculine>thd_state \<and> \<ordmasculine>cur = \<ordfeminine>cur) \<rbrace>*)
   {(s,r). inv s \<longrightarrow> inv r}
   \<inter> \<lbrace>\<ordmasculine>tick = \<ordfeminine>tick \<and> \<ordmasculine>mem_pools = \<ordfeminine>mem_pools \<and> \<ordmasculine>mem_pool_info = \<ordfeminine>mem_pool_info\<rbrace> 
   \<inter> (\<Inter>t. lvars_nochange_rel t)) \<union> Id"

definition Schedule_RGCond :: "Thread \<Rightarrow> (State) PiCore_Hoare.rgformula"
  where "Schedule_RGCond t \<equiv> 
          RG[{s. inv s},
          Schedule_rely,  Schedule_guar,
          {s. inv s}]"

definition Tick_rely :: "(State \<times> State) set"
where "Tick_rely \<equiv> \<lbrace>\<ordmasculine>tick = \<ordfeminine>tick\<rbrace> \<union> Id"

definition Tick_guar :: "(State \<times> State) set"
where "Tick_guar \<equiv> (\<lbrace>\<ordfeminine>tick = \<ordmasculine>tick + 1 \<and> \<ordmasculine>cur = \<ordfeminine>cur \<and> \<ordmasculine>thd_state = \<ordfeminine>thd_state
                      \<and> \<ordmasculine>mem_pools = \<ordfeminine>mem_pools \<and> \<ordmasculine>mem_pool_info = \<ordfeminine>mem_pool_info\<rbrace>
                      \<inter> (\<Inter>t. lvars_nochange_rel t)) \<union> Id"

definition Tick_RGCond :: "(State) PiCore_Hoare.rgformula"
  where "Tick_RGCond \<equiv> 
          RG[\<lbrace>True\<rbrace>, Tick_rely, Tick_guar, \<lbrace>True\<rbrace>]"

abbreviation alloc_blk_valid :: "State \<Rightarrow> mempool_ref \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> mem_ref \<Rightarrow> bool"
where "alloc_blk_valid s p lv bnum blkaddr
        \<equiv> (blkaddr = buf (mem_pool_info s p) + bnum * ((max_sz (mem_pool_info s p)) div (4 ^ lv))
            \<and> bnum < n_max (mem_pool_info s p) * (4 ^ lv))"

abbreviation alloc_memblk_data_valid :: "State \<Rightarrow> mempool_ref \<Rightarrow> Mem_block \<Rightarrow> bool"
where "alloc_memblk_data_valid s p mb \<equiv> alloc_blk_valid s p (level mb) (block mb) (data mb)"

definition alloc_memblk_valid :: "State \<Rightarrow> mempool_ref \<Rightarrow> nat \<Rightarrow> Mem_block \<Rightarrow> bool"
where "alloc_memblk_valid s p sz mb \<equiv> 
        p = pool mb \<and> p \<in> mem_pools s 
         \<and> sz \<le> (max_sz (mem_pool_info s p)) div (4 ^ (level mb)) (* block size of level mb + 1 < sz \<le> block size of level mb *)
         \<and> (level mb < n_levels (mem_pool_info s p) - 1 \<longrightarrow> sz > (max_sz (mem_pool_info s p)) div (4 ^ (level mb + 1)))
         \<and> alloc_memblk_data_valid s p mb" (* (data mb = buf (mem_pool_info s p) + (block mb) * ((max_sz (mem_pool_info s p)) div (4 ^ (level mb))))" *)
         (* mem ref of allocated block should be the address of block id in the level *)
         (*\<and> (bits (levels (mem_pool_info s p) ! (level mb))) ! (block mb) = ALLOCATED"*) 
          (* flag bit should be ALLOCATED, we remove the condition since 
            other threads may free the block after allocating and before service returning *)

abbreviation Mem_pool_alloc_pre :: "Thread \<Rightarrow> State set"
where "Mem_pool_alloc_pre t \<equiv> {s. inv s \<and> allocating_node s t = None \<and> freeing_node s t = None}"

definition Mem_pool_alloc_rely :: "Thread \<Rightarrow> (State \<times> State) set"
where "Mem_pool_alloc_rely t \<equiv> 
   ((lvars_nochange_rel t \<inter> gvars_conf_stable
    \<inter> {(s,r). inv s \<longrightarrow> inv r}
    \<inter> {(s,r).(cur s = Some t \<longrightarrow> mem_pool_info s = mem_pool_info r
                  \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' s r))}) \<union> Id)"

definition Mem_pool_alloc_guar :: "Thread \<Rightarrow> (State \<times> State) set"
where "Mem_pool_alloc_guar t \<equiv> 
        ((gvars_conf_stable \<inter> 
          {(s,r). (cur s \<noteq> Some t \<longrightarrow> gvars_nochange s r \<and> lvars_nochange t s r)
                  \<and> (cur s = Some t \<longrightarrow> inv s \<longrightarrow> inv r) 
                  \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' s r) }
          \<inter> \<lbrace>\<ordmasculine>tick = \<ordfeminine>tick\<rbrace>) \<union> Id)"

definition Mem_pool_alloc_post :: "Thread \<Rightarrow> mempool_ref \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> State set"
where "Mem_pool_alloc_post t p sz timeout \<equiv> 
  {s. inv s \<and> allocating_node s t = None \<and> freeing_node s t = None
      \<and> (timeout = FOREVER \<longrightarrow> (ret s t = ESIZEERR \<and> mempoolalloc_ret s t = None 
                              \<or> ret s t = OK \<and> (\<exists>mblk. mempoolalloc_ret s t = Some mblk \<and> alloc_memblk_valid s p sz mblk)))
      \<and> (timeout = NOWAIT \<longrightarrow> ((ret s t = ENOMEM \<or> ret s t = ESIZEERR) \<and> mempoolalloc_ret s t = None)
                              \<or> (ret s t = OK \<and> (\<exists>mblk. mempoolalloc_ret s t = Some mblk \<and> alloc_memblk_valid s p sz mblk)))
      \<and> (timeout > 0 \<longrightarrow> ((ret s t = ETIMEOUT \<or> ret s t = ESIZEERR) \<and> mempoolalloc_ret s t = None)
                         \<or> (ret s t = OK \<and> (\<exists>mblk. mempoolalloc_ret s t = Some mblk \<and> alloc_memblk_valid s p sz mblk)))}"

definition Mem_pool_alloc_RGCond :: "Thread \<Rightarrow> mempool_ref \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (State) PiCore_Hoare.rgformula"
  where "Mem_pool_alloc_RGCond t p sz timeout \<equiv> 
          RG[Mem_pool_alloc_pre t,
              Mem_pool_alloc_rely t,
              Mem_pool_alloc_guar t,
              Mem_pool_alloc_post t p sz timeout]"

abbreviation Mem_pool_free_pre :: "Thread \<Rightarrow> State set"
where "Mem_pool_free_pre t \<equiv> {s. inv s \<and> allocating_node s t = None \<and> freeing_node s t = None}"

definition Mem_pool_free_rely :: "Thread \<Rightarrow> (State \<times> State) set"
where "Mem_pool_free_rely t \<equiv> 
   ((lvars_nochange_rel t \<inter> gvars_conf_stable
    \<inter> {(s,r). inv s \<longrightarrow> inv r}
    \<inter> {(s,r).(cur s = Some t \<longrightarrow> mem_pool_info s = mem_pool_info r
                  \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' s r))}) \<union> Id)"

definition Mem_pool_free_guar :: "Thread \<Rightarrow> (State \<times> State) set"
where "Mem_pool_free_guar t \<equiv> 
        ((gvars_conf_stable \<inter> 
          {(s,r). (cur s \<noteq> Some t \<longrightarrow> gvars_nochange s r \<and> lvars_nochange t s r)
                  \<and> (cur s = Some t \<longrightarrow> inv s \<longrightarrow> inv r) 
                  \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' s r) }
          \<inter> \<lbrace>\<ordmasculine>tick = \<ordfeminine>tick\<rbrace>) \<union> Id)"

definition Mem_pool_free_post :: "Thread \<Rightarrow> State set"
where "Mem_pool_free_post t \<equiv> {s. inv s \<and> allocating_node s t = None \<and> freeing_node s t = None}"


definition Mem_pool_free_RGCond :: "Thread \<Rightarrow> Mem_block \<Rightarrow> (State) PiCore_Hoare.rgformula"
  where "Mem_pool_free_RGCond t b \<equiv> 
          RG[Mem_pool_free_pre t,
              Mem_pool_free_rely t,
              Mem_pool_free_guar t,
              Mem_pool_free_post t]"

subsection \<open>stablility, subset relations of rely-guarantee conditions\<close>

lemma stable_inv_free_rely:
  "(s,r)\<in>Mem_pool_free_rely t \<Longrightarrow> inv s \<Longrightarrow> inv r"
  apply (simp add:Mem_pool_free_rely_def)
  apply(case_tac "cur s = Some t") apply simp
    apply(subgoal_tac "(s, r) \<in> lvars_nochange_4all")
      apply(simp add:lvars_nochange_4all_def lvars_nochange_def)
      apply(simp add:inv_def) unfolding gvars_conf_stable_def gvars_conf_def
      apply(rule conjI) apply(simp add:inv_cur_def) apply auto[1] apply metis
        apply(simp add:lvars_nochange_4all_def lvars_nochange_rel_def) 
        apply auto[1] apply(simp add:lvars_nochange_def)
        apply auto
done

lemma stable_inv_free_rely1: "stable \<lbrace>\<acute>inv\<rbrace> (Mem_pool_free_rely t)"
  using stable_inv_free_rely unfolding stable_def by auto

lemma stable_inv_alloc_rely:
  "(s,r)\<in>Mem_pool_alloc_rely t \<Longrightarrow> inv s \<Longrightarrow> inv r"
  apply(subgoal_tac "Mem_pool_alloc_rely t = Mem_pool_free_rely t")
  using stable_inv_free_rely apply simp
  by (simp add:Mem_pool_alloc_rely_def Mem_pool_free_rely_def)

lemma stable_inv_alloc_rely1: "stable \<lbrace>\<acute>inv\<rbrace> (Mem_pool_alloc_rely t)"
  using stable_inv_alloc_rely unfolding stable_def by auto

lemma stable_inv_sched_rely:
  "(s,r)\<in>Schedule_rely \<Longrightarrow> inv s \<Longrightarrow> inv r"
  apply (simp add:Schedule_rely_def) by auto

lemma stable_inv_sched_rely1: "stable \<lbrace>\<acute>inv\<rbrace> Schedule_rely"
  using stable_inv_sched_rely unfolding stable_def by auto

lemma free_guar_stb_inv: "stable \<lbrace>\<acute>inv\<rbrace> (Mem_pool_free_guar t)"
proof -
{
  fix x
  assume a0: "inv x"
  {
    fix y
    assume b0: "(x,y)\<in>Mem_pool_free_guar t"
    hence "(x,y)\<in> {(s,r). (cur s \<noteq> Some t \<longrightarrow> gvars_nochange s r \<and> lvars_nochange t s r)
                  \<and> (cur s = Some t \<longrightarrow> inv s \<longrightarrow> inv r)
                  \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' s r)}"
      unfolding Mem_pool_free_guar_def gvars_nochange_def lvars_nochange_def by auto
    hence "(cur x \<noteq> Some t \<longrightarrow> gvars_nochange x y \<and> lvars_nochange t x y)
            \<and> (cur x = Some t \<longrightarrow> inv x \<longrightarrow> inv y)
            \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' x y)" by simp
    hence "inv y"
      apply(case_tac "cur x \<noteq> Some t") 
        apply (simp add: gvars_nochange_def lvars_nochange_def) using a0 apply clarify 
        apply(simp add:inv_def) 
        apply(rule conjI) apply(simp add:inv_cur_def)  
        apply(rule conjI) apply(simp add:inv_thd_waitq_def) apply metis
        apply(rule conjI) apply(simp add:inv_mempool_info_def)
        apply(rule conjI) using inv_bitmap_freelist_def apply metis
        apply(rule conjI) apply(simp add:inv_bitmap_def)
        apply(rule conjI) apply(simp add:inv_aux_vars_def) 
          apply(rule conjI) apply metis 
          apply(rule conjI) apply(simp add:mem_block_addr_valid_def) apply metis 
          apply(rule conjI) apply metis 
          apply(rule conjI) apply(simp add:mem_block_addr_valid_def) apply metis 
          apply(rule conjI) apply metis 
          apply(rule conjI) apply metis 
          apply metis 
        apply(rule conjI) apply(simp add:inv_bitmap0_def) 
        apply(rule conjI) apply(simp add:inv_bitmapn_def) 
        apply(simp add:inv_bitmap_not4free_def) 
      using a0 by auto
  }
}
then show ?thesis by (simp add:stable_def)
qed

lemma alloc_guar_stb_inv: "stable \<lbrace>\<acute>inv\<rbrace> (Mem_pool_alloc_guar t)"
  apply(subgoal_tac "Mem_pool_alloc_guar t = Mem_pool_free_guar t")
  using free_guar_stb_inv apply simp
  by (simp add:Mem_pool_alloc_guar_def Mem_pool_free_guar_def)

lemma sched_guar_stb_inv: 
  "(s,r)\<in>Schedule_guar \<Longrightarrow> inv s \<Longrightarrow> inv r"
  apply(simp add:Schedule_guar_def) 
  apply(erule disjE) by auto

lemma tick_guar_stb_inv: 
  "(s,r)\<in>Tick_guar \<Longrightarrow> inv s \<Longrightarrow> inv r"  
  apply(simp add:Tick_guar_def) apply(erule disjE)
    using glnochange_inv0 lvars_nc_nc1 
    unfolding lvars_nochange1_4all_def lvars_nochange_rel_def apply auto[1] apply blast
  by auto
     
lemma mem_pool_alloc_pre_stb: "stable (Mem_pool_alloc_pre t) (Mem_pool_alloc_rely t)"
  apply(rule subst[where t="\<lbrace>\<acute>inv \<and> \<acute>allocating_node t = None \<and> \<acute>freeing_node t = None\<rbrace>" 
        and s="\<lbrace>\<acute>inv\<rbrace> \<inter> \<lbrace>\<acute>allocating_node t = None \<and> \<acute>freeing_node t = None\<rbrace>"])
    apply auto[1]
  apply(rule stable_int2) apply (simp add: stable_inv_alloc_rely1)
  apply(simp add:stable_def Mem_pool_alloc_rely_def gvars_conf_stable_def lvars_nochange_rel_def lvars_nochange_def) 
done

lemma mp_alloc_post_stb: "stable (Mem_pool_alloc_post t p sz timeout) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def Mem_pool_alloc_post_def) 
  apply(rule conjI)
    apply(simp add:gvars_conf_stable_def) unfolding gvars_conf_def apply metis
    apply(simp add:lvars_nochange_rel_def lvars_nochange_def)
    apply(case_tac "x = y") 
      apply simp apply clarify 
      apply(simp add:alloc_memblk_valid_def gvars_conf_def gvars_conf_stable_def)
done

lemma mem_pool_free_pre_stb: "stable (Mem_pool_free_pre t) (Mem_pool_free_rely t)"
  apply(rule subst[where t="\<lbrace>\<acute>inv \<and> \<acute>allocating_node t = None \<and> \<acute>freeing_node t = None\<rbrace>" 
        and s="\<lbrace>\<acute>inv\<rbrace> \<inter> \<lbrace>\<acute>allocating_node t = None \<and> \<acute>freeing_node t = None\<rbrace>"])
    apply auto[1]
  apply(rule stable_int2) apply (simp add: stable_inv_free_rely1)
  apply(simp add:stable_def Mem_pool_free_rely_def gvars_conf_stable_def lvars_nochange_rel_def lvars_nochange_def) 

done

lemma mem_pool_free_post_stb: "stable (Mem_pool_free_post t) (Mem_pool_free_rely t)"
  using mem_pool_free_pre_stb apply(simp add:Mem_pool_free_post_def) 
done

lemma allocguar_in_allocrely: "t1 \<noteq> t2 \<Longrightarrow> Mem_pool_alloc_guar t1 \<subseteq> Mem_pool_alloc_rely t2"
  apply clarify
  proof -
    fix a b
    assume p0: "t1 \<noteq> t2"
      and  p1: "(a, b) \<in> Mem_pool_alloc_guar t1"
    hence p2: "(a, b) \<in> gvars_conf_stable 
                  \<and> (cur a \<noteq> Some t1 \<longrightarrow> gvars_nochange a b \<and> lvars_nochange t1 a b)
                  \<and> (cur a = Some t1 \<longrightarrow> inv a \<longrightarrow> inv b) 
                  \<and> (\<forall>t'. t' \<noteq> t1 \<longrightarrow> lvars_nochange t' a b)
                  \<and> tick a = tick b \<or> a = b"
      unfolding Mem_pool_alloc_guar_def by auto

    from p0 p2 have 
      "(a, b) \<in> lvars_nochange_rel t2 \<and> (a, b) \<in> gvars_conf_stable
        \<and> (inv a \<longrightarrow> inv b)
        \<and> (cur a = Some t2 \<longrightarrow>  mem_pool_info a = mem_pool_info b
                \<and> (\<forall>t'. t' \<noteq> t2 \<longrightarrow> lvars_nochange t' a b))
        \<or> a = b"
      apply clarify
      apply(rule conjI) apply(simp add:lvars_nochange_rel_def)
      apply(rule conjI) apply simp
      apply(rule conjI) apply clarify using glnochange_inv apply auto[1]
      apply clarify 
      apply(rule conjI) apply(simp add:gvars_nochange_def) 
      by auto
      
    thus "(a, b) \<in> Mem_pool_alloc_rely t2" unfolding Mem_pool_alloc_rely_def by simp
  qed
  
lemma schedguar_in_allocrely: "Schedule_guar \<subseteq> Mem_pool_alloc_rely t2"
apply clarify
proof -
  fix a b
  assume p0: "(a, b) \<in> Schedule_guar"
  hence p1: "(inv a \<longrightarrow> inv b) \<and> tick a = tick b \<and> mem_pools a = mem_pools b \<and> mem_pool_info a = mem_pool_info b
            \<and> (a,b)\<in>(\<Inter>t. lvars_nochange_rel t) \<or> a = b" 
    by(simp add:Schedule_guar_def) 
  
  hence "(a, b) \<in> lvars_nochange_rel t2 \<and> (a, b) \<in> gvars_conf_stable
        \<and> (inv a \<longrightarrow> inv b)
        \<and> (cur a = Some t2 \<longrightarrow>  mem_pool_info a = mem_pool_info b
                \<and> (\<forall>t'. t' \<noteq> t2 \<longrightarrow> lvars_nochange t' a b))
        \<or> a = b"
      apply clarify
      apply(rule conjI) apply(simp add:lvars_nochange_rel_def)
      apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
      apply(rule conjI) apply clarify apply clarify
      by(simp add:lvars_nochange_rel_def)

  thus "(a, b) \<in> Mem_pool_alloc_rely t2" by(simp add:Mem_pool_alloc_rely_def)
qed

lemma schedguar_in_tickrely: "Schedule_guar \<subseteq> Tick_rely"
  apply(simp add:Schedule_guar_def Tick_rely_def)
  by auto

lemma allocguar_in_tickrely: "Mem_pool_alloc_guar t \<subseteq> Tick_rely"
  apply(simp add:Mem_pool_alloc_guar_def Tick_rely_def)
  by auto

lemma tickguar_in_allocrely: "Tick_guar \<subseteq> Mem_pool_alloc_rely t"
  apply clarify
  proof -
  fix a b
  assume p0: "(a, b) \<in> Tick_guar"
  hence p1: "tick b = tick a + 1 \<and> cur a = cur b \<and> thd_state a = thd_state b 
            \<and> mem_pools a = mem_pools b \<and> mem_pool_info a = mem_pool_info b
            \<and> (a,b)\<in>(\<Inter>t. lvars_nochange_rel t) \<or> a = b" 
    by(simp add:Tick_guar_def) 
  
  hence "(a, b) \<in> lvars_nochange_rel t \<and> (a, b) \<in> gvars_conf_stable
        \<and> (inv a \<longrightarrow> inv b)
        \<and> (cur a = Some t \<longrightarrow>  mem_pool_info a = mem_pool_info b
                \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' a b))
        \<or> a = b"
      apply clarify
      apply(rule conjI) apply(simp add:lvars_nochange_rel_def)
      apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
      apply(rule conjI) using glnochange_inv0 lvars_nc_nc1 unfolding lvars_nochange_rel_def lvars_nochange1_4all_def
        apply auto[1] apply blast
      by auto

  thus "(a, b) \<in> Mem_pool_alloc_rely t" by(simp add:Mem_pool_alloc_rely_def)
qed

lemma allocguar_in_schedrely: "Mem_pool_alloc_guar t \<subseteq> Schedule_rely"
  apply(simp add:Mem_pool_alloc_guar_def Schedule_rely_def)
  apply clarify
  apply(case_tac "cur a = Some t")
    apply simp
    apply clarify
    using glnochange_inv by auto

lemma tickguar_in_schedrely: "Tick_guar \<subseteq> Schedule_rely"
  apply clarify
  proof -
    fix a b
    assume p0: "(a, b) \<in> Tick_guar"
    thus "(a, b) \<in> Schedule_rely" 
      apply(simp add:Tick_guar_def Schedule_rely_def) apply auto
      using glnochange_inv1 by(simp add:lvars_nochange_4all_def lvars_nochange_rel_def) 
  qed


end