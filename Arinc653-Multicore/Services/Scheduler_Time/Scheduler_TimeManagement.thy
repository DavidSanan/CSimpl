theory Scheduler_TimeManagement
  imports "../ArincMultiCoreState"
begin

definition Rely_partition_schedule
  where "Rely_partition_schedule i x1 y1 \<equiv>
    length (locals_' x1) = length (locals_' y1) \<and>
    (locals_' x1)!i = (locals_' y1)!i \<and>
        (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
        pt ((locals_' x1)!j) =  pt ((locals_' y1)!j) \<and>
        a_que_aux ((locals_' x1)!j) = a_que_aux ((locals_' y1)!j) \<and>
        r_que_aux ((locals_' x1)!j) = r_que_aux ((locals_' y1)!j) \<and>
        core_timer ((locals_' x1)!j) = core_timer ((locals_' y1)!j) \<and>
        port_name_' ((locals_' x1)!j) = port_name_' ((locals_' y1)!j) \<and>
        in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>
        in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
        i_partition ((locals_' x1)!j) = i_partition ((locals_' y1)!j)) \<and>
    timer_' x1  = timer_' y1"

definition Guarantee_partition_schedule
  where "Guarantee_partition_schedule i x1 y1 \<equiv>
    length (locals_' x1) = length (locals_' y1) \<and>
    evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
    pt ((locals_' x1)!i) =  pt ((locals_' y1)!i) \<and>
    a_que_aux ((locals_' x1)!i) = a_que_aux ((locals_' y1)!i) \<and>
    r_que_aux ((locals_' x1)!i) = r_que_aux ((locals_' y1)!i) \<and>
    core_timer ((locals_' x1)!i) = core_timer ((locals_' y1)!i) \<and>
    port_name_' ((locals_' x1)!i) = port_name_' ((locals_' y1)!i) \<and>
    in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
    in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
    i_partition ((locals_' x1)!i) = i_partition ((locals_' y1)!i) \<and>
        (\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and>
    timer_' x1 = timer_' y1"

definition Guarantee_part
  where "Guarantee_part i \<equiv>
    {(x,y).
      (\<exists>x1 y1.
      x= Normal x1 \<and> y = Normal y1 \<and>
      (evnt ((locals_' x1) ! i) = Scheduler \<longrightarrow> Guarantee_partition_schedule i x1 y1) \<and>
      (evnt ((locals_' x1) ! i) = Get_System_Time \<longrightarrow> Guarantee_partition_schedule i x1 y1) \<and>
      (evnt ((locals_' x1) ! i) = Get_Partition_Time \<longrightarrow> Guarantee_partition_schedule i x1 y1) \<and>
      (((evnt ((locals_' x1) ! i) \<noteq> Scheduler) \<and> (evnt ((locals_' x1) ! i) \<noteq> Get_System_Time) \<and> (evnt ((locals_' x1) ! i) \<noteq> Get_Partition_Time)) \<longrightarrow> x1 = y1)
    )}"

definition Rely_part
  where "Rely_part i \<equiv>
    {(x,y).
      (\<exists>x1 y1.
      x = Normal x1 \<and> y = Normal y1 \<and>
      Rely_partition_schedule i x1 y1 \<or> (x = y)
    )}"

lemma h1:
  "i < Sys_Config.procs conf \<Longrightarrow>
   x < Sys_Config.procs conf \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   n = Sys_Config.procs conf \<Longrightarrow>
   a = Normal x1 \<Longrightarrow>
   b = Normal y1 \<Longrightarrow>       
   Guarantee_partition_schedule x x1 y1 \<Longrightarrow>
   x1 \<noteq> y1 \<Longrightarrow>
   evnt ((locals_' x1) ! x) = Scheduler \<Longrightarrow> 
   Rely_partition_schedule i x1 y1"
  unfolding Guarantee_partition_schedule_def Rely_partition_schedule_def
  apply clarify
  by metis

lemma h2:
  "i < Sys_Config.procs conf \<Longrightarrow>
   x < Sys_Config.procs conf \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   n = Sys_Config.procs conf \<Longrightarrow>
   a = Normal x1 \<Longrightarrow>
   b = Normal y1 \<Longrightarrow>       
   Guarantee_partition_schedule x x1 y1 \<Longrightarrow>
   x1 \<noteq> y1 \<Longrightarrow>
   evnt ((locals_' x1) ! x) = Get_Syetem_Time \<Longrightarrow> 
   Rely_partition_schedule i x1 y1"
  unfolding Guarantee_partition_schedule_def Rely_partition_schedule_def
  apply clarify
  by metis

lemma h3:
  "i < Sys_Config.procs conf \<Longrightarrow>
   x < Sys_Config.procs conf \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   n = Sys_Config.procs conf \<Longrightarrow>
   a = Normal x1 \<Longrightarrow>
   b = Normal y1 \<Longrightarrow>       
   Guarantee_partition_schedule x x1 y1 \<Longrightarrow>
   x1 \<noteq> y1 \<Longrightarrow>
   evnt ((locals_' x1) ! x) = Get_Partition_Time \<Longrightarrow> 
   Rely_partition_schedule i x1 y1"
  unfolding Guarantee_partition_schedule_def Rely_partition_schedule_def
  apply clarify
  by metis

lemma Guar_Rely_Send_ReceiveQ:
  "i < n \<Longrightarrow>
   x < n \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   procs conf = n \<Longrightarrow>
   (a, b) \<in> Guarantee_part x \<Longrightarrow> 
   (a, b) \<in> Rely_part i"
  unfolding Guarantee_part_def Rely_part_def
  apply simp
  by(fastforce intro:h1 h2 h3)

definition get_offset_ptw:: "timer \<Rightarrow> (partition_id \<times> timer \<times> vid) list \<Rightarrow> ptw_id"
  where "get_offset_ptw ti li \<equiv>
    THE n. n < length li \<and>
           ti \<ge> fst(snd(li!n)) \<and>
           (((length li) > 1 \<and> (n < (length li) - 1)) \<longrightarrow> ti < fst(snd(li!(Suc n))))"

lemma le_and_eq:
  "length (li:: (partition_id \<times> timer) list) > 1 \<Longrightarrow>
  \<forall>m < length li. \<forall>n < length li. m < n \<longrightarrow> snd(li!m) < snd(li!n) \<Longrightarrow>
  x1 < length li \<Longrightarrow>
  x2 < length li \<Longrightarrow>
  x1 \<le> x2 \<Longrightarrow>
  snd(li!x1) \<le> snd(li!x2)"
proof-
  assume a0: "length (li:: (partition_id \<times> timer) list) > 1"
     and a1: "\<forall>m < length li. \<forall>n < length li. m < n \<longrightarrow> snd(li!m) < snd(li!n)"
     and a2: "x1 < length li"
     and a3: "x2 < length li"
     and a4: "x1 \<le> x2"
  {assume "x1 < x2"
    then have "snd(li!x1) < snd(li!x2)" using a0 a1 a2 a3 by auto
  }moreover
  {assume "x1 = x2"
    then have "snd(li!x1) = snd(li!x2)" by auto
  }
  ultimately have ?thesis using a4 by linarith 
  then show ?thesis by auto
qed

lemma middle_ti:
  "length (li:: (partition_id \<times> timer \<times> vid) list) > 1 \<Longrightarrow>
  \<forall>m < length li. \<forall>n < length li. m < n \<longrightarrow> fst(snd(li!m)) < fst(snd(li!n)) \<Longrightarrow>
  ti \<ge> fst(snd(li!0)) \<Longrightarrow>
  ti < fst(snd(li!(length li - 1))) \<Longrightarrow>
  \<exists>!n. n \<ge> 0 \<and> n < length li - 1 \<and> ti \<ge> fst(snd(li!n)) \<and> ti < fst(snd(li!(Suc n)))"
proof(induct "length li - 1" arbitrary: li)
  case 0
  then show ?case by auto
next
  case (Suc xa)
  have suc_xa_gr_1: "Suc xa \<ge> 1" by simp 
  {assume suc_xa_eq_1: "Suc xa = 1"
    have len_eq_2: "length li = 2" using suc_xa_eq_1 Suc(2) by auto
    have n_eq_0: "ti \<ge> fst(snd(li!0)) \<and> ti < fst(snd(li!(Suc 0)))"
      using Suc.hyps(2) Suc.prems(3) Suc.prems(4) suc_xa_eq_1 by auto
    then have ?case using Suc.hyps(2) suc_xa_eq_1 by auto 
  }
  moreover
  {assume suc_xa_gr_1: "Suc xa > 1"
    have xa_val: "xa = length (butlast li) - 1" using Suc(2) nth_butlast by auto
    have butlast_gr_1: "length (butlast li) > 1" using suc_xa_gr_1 xa_val by auto
    have li_imp: "\<forall>m<length (butlast li). \<forall>n<length (butlast li). m < n \<longrightarrow> fst (snd ((butlast li) ! m)) < fst (snd ((butlast li) ! n))"
      using Suc(4) by (simp add: nth_butlast) 
    have ti_gr_butlast: "fst (snd ((butlast li) ! 0)) \<le> ti"
      using Suc(5) by (metis Suc.hyps(2) length_butlast nth_butlast zero_less_Suc)
    {assume ti_case0: "ti < fst(snd((butlast li)!(length (butlast li) - 1)))"
      have step_case0: "\<exists>!n. n \<ge> 0 \<and> n < (length (butlast li)) - 1 \<and> ti \<ge> fst(snd((butlast li)!n)) \<and> ti < fst(snd((butlast li)!(Suc n)))"
        using Suc(1) xa_val butlast_gr_1 li_imp ti_gr_butlast ti_case0 by presburger
      have last_case0: "fst(snd((butlast li)!(length (butlast li) - 1))) < fst(snd(li!(length li - 1)))"
        by (metis (no_types, hide_lams) Suc.hyps(2) Suc.prems(2) diff_le_self length_butlast less_le less_trans n_not_Suc_n nth_butlast xa_val) 
      have "\<exists>!n. 0 \<le> n \<and> n < length li - 1 \<and> fst (snd (li ! n)) \<le> ti \<and> ti < fst (snd (li ! Suc n))"
        using step_case0 last_case0 ti_case0
        by (metis (no_types, lifting) Suc.hyps(2) Suc_mono length_butlast less_Suc_eq not_less nth_butlast xa_val)
    }moreover
    {assume ti_case1: "ti \<ge> fst(snd((butlast li)!(length (butlast li) - 1)))"
      have "ti \<ge> fst(snd(li!((length li - 1) - 1))) \<and> ti < fst(snd(li!(length li - 1)))"
        using ti_case1 Suc(6) by (metis Suc.hyps(2) diff_Suc_1 length_butlast lessI nth_butlast) 
      then have "\<exists>!n. 0 \<le> n \<and> n < length li - 1 \<and> fst (snd (li ! n)) \<le> ti \<and> ti < fst (snd (li ! Suc n))"
        using Suc(2,4) Suc.prems(1) nth_butlast butlast_gr_1 calculation
        by (smt One_nat_def Suc_lessD diff_Suc_1 diff_less_Suc length_butlast lessI less_SucE less_imp_le_nat less_trans_Suc)
    }
    ultimately have ?case by linarith
  }
  ultimately have ?case by linarith
  then show ?case by auto
qed

lemma e1:
  "length (li:: (partition_id \<times> timer \<times> vid) list) > 0 \<Longrightarrow>
   \<forall>m < length li. \<forall>n < length li. m < n \<longrightarrow> fst(snd(li!m)) < fst(snd(li!n)) \<Longrightarrow>
   ti \<ge> fst (snd (li!0)) \<Longrightarrow>
   \<exists>!n. n < length li \<and>
        ti \<ge> fst (snd (li!n)) \<and>
        (((length li) > 1 \<and> (n < (length li) - 1)) \<longrightarrow> ti < fst (snd (li!(Suc n))))"
proof(cases "length (li:: (partition_id \<times> timer \<times> vid) list) > 1")
  case True
  assume a0: "length (li:: (partition_id \<times> timer \<times> vid) list) > 0"
     and a1: "\<forall>m < length li. \<forall>n < length li. m < n \<longrightarrow> fst(snd(li!m)) < fst(snd(li!n))"
     and a2: "ti \<ge> fst (snd (li!0))"
  {assume b0: "ti \<ge> fst (snd (li!(length li - 1)))"
    have b1: "length li - 1 < length li" using a0 by auto
    moreover have "ti \<ge> fst (snd (li!(length li - 1)))" using b0 by auto
    moreover have "(((length li) > 1 \<and> ((length li - 1) < (length li) - 1)) \<longrightarrow> ti < fst (snd (li!(Suc (length li - 1)))))" by auto
    ultimately have exist_n: "\<exists>n. n < length li \<and>
                             ti \<ge> fst (snd (li!n)) \<and> 
                             (((length li) > 1 \<and> (n < (length li) - 1)) \<longrightarrow> ti < fst (snd (li!(Suc n))))" by auto
    then obtain n where obtain_n: "n < length li \<and>
                                  ti \<ge> fst (snd (li!n)) \<and> 
                                  (((length li) > 1 \<and> (n < (length li) - 1)) \<longrightarrow> ti < fst (snd (li!(Suc n))))" by auto
    {assume "n \<ge> length li"
      then have ?thesis using obtain_n by auto
    }
    then have s0: "\<not> n \<ge> length li"
      using obtain_n by linarith 
    moreover
    {assume b2: "n < length li - 1"
      then have b3: "ti < fst (snd (li!(Suc n)))" using True obtain_n by auto
      have "Suc n \<le> length li - 1" using b2 by auto
      then have "fst (snd (li!(Suc n))) \<le> fst (snd (li!(length li - 1)))" 
        using le_and_eq True a1 b1 b2 obtain_n
        by (metis Suc_lessI le_antisym less_or_eq_imp_le)
      then have "fst (snd (li!(Suc n))) \<le> ti" using b0 by auto
      then have ?thesis using b3 by auto
    }
    then have s1: "\<not> n < length li - 1"
      using b1 b0 obtain_n by blast
    ultimately have "n = length li - 1" using obtain_n by linarith 
    then have ?thesis using obtain_n True a0 a1
      by (smt Suc_diff_1 Suc_leI less_SucE less_imp_le_nat less_trans_Suc not_less_eq_eq)
  }
  moreover
  {assume c0: "ti < fst (snd (li ! (length li - 1)))"
    have c1: "\<exists>!n. n \<ge> 0 \<and> n < length li - 1 \<and> ti \<ge> fst (snd (li!n)) \<and> ti < fst (snd (li!(Suc n)))"
      using middle_ti True a1 a2 c0 by auto
    obtain n where middle_n: "n \<ge> 0 \<and> n < length li - 1 \<and> ti \<ge> fst (snd (li!n)) \<and> ti < fst (snd (li!(Suc n)))"
      using c1 by auto
    then have "n < length li \<and>
              ti \<ge> fst (snd (li!n)) \<and>
              (((length li) > 1 \<and> (n < (length li) - 1)) \<longrightarrow> ti < fst (snd (li!(Suc n))))" by auto
    then have ?thesis
      by (metis (no_types, lifting) Suc_diff_1 True a0 c1 calculation le0 less_SucE) 
  }
  ultimately have ?thesis by linarith
  then show ?thesis by auto
next
  case False
  assume d0: "length li > 0"
     and d1: "ti \<ge> fst (snd (li!0))"
  have "length li = 1" using d0 False by linarith
  then show ?thesis using d0 d1 hd_conv_nth by force
qed

lemma e2:
  "length (li:: (partition_id \<times> timer \<times> vid) list) > 0 \<Longrightarrow>
   \<forall>m < length li. \<forall>n < length li. m < n \<longrightarrow> fst(snd(li!m)) < fst(snd(li!n)) \<Longrightarrow>
   ti \<ge> fst (snd (li!(length li - 1))) \<Longrightarrow>
   get_offset_ptw ti li = length li - 1"
proof-
  assume a0: "length (li:: (partition_id \<times> timer \<times> vid) list) > 0"
     and a1: "\<forall>m < length li. \<forall>n < length li. m < n \<longrightarrow> fst(snd(li!m)) < fst(snd(li!n))"
     and a2: "ti \<ge> fst (snd (li!(length li - 1)))"
  then have "fst(snd(li!0)) \<le> fst(snd(li!(length li - 1)))"
    by (metis One_nat_def Suc_lessI diff_less diff_self_eq_0 less_numeral_extra(1) less_or_eq_imp_le zero_less_diff)
  then have a3: "ti \<ge> fst(snd(li!0))" using a2 by auto
  have exist_n: "\<exists>!n. n < length li \<and> fst (snd (li ! n)) \<le> ti \<and> (1 < length li \<and> n < length li - 1 \<longrightarrow> ti < fst (snd (li ! Suc n)))"
    using e1 a0 a1 a3 by auto
  obtain n where obtain_n: "n < length li \<and> fst (snd (li ! n)) \<le> ti \<and> (1 < length li \<and> n < length li - 1 \<longrightarrow> ti < fst (snd (li ! Suc n)))"
    using exist_n by auto
  {assume len_gr_1: "length (li:: (partition_id \<times> timer \<times> vid) list) > 1"
    {assume "n \<ge> length li"
      then have ?thesis unfolding get_offset_ptw_def using obtain_n by auto
    }
    then have s0: "\<not> n \<ge> length li"
      using obtain_n by linarith
    moreover
    {assume n_le_len_sub: "n < length li - 1"
      then have ti_le_suc: "ti < fst(snd(li!(Suc n)))"
        using obtain_n len_gr_1 by auto
      have "Suc n \<le> length li - 1" using n_le_len_sub by auto
      then have "fst (snd (li!(Suc n))) \<le> fst (snd (li!(length li - 1)))"
        using le_and_eq len_gr_1 a0 a1 a2 obtain_n exist_n
        by (metis diff_less less_numeral_extra(1) n_le_len_sub nat_neq_iff)
      then have "fst(snd(li!(Suc n))) \<le> ti"
        using a2 by auto
      then have ?thesis using ti_le_suc by auto
    }
    then have s1: "\<not> n < length li - 1"
      using a0 a2 obtain_n exist_n by (metis diff_less less_irrefl zero_less_one)
    ultimately have "n = length li - 1" using obtain_n by linarith
    then have ?thesis unfolding get_offset_ptw_def using obtain_n exist_n
      by (metis (no_types, lifting) the_equality) 
  }
  moreover
  {assume "\<not> (length (li:: (partition_id \<times> timer \<times> vid) list) > 1)"
    then have "length li = 1" using a0 by linarith
    then have ?thesis unfolding get_offset_ptw_def
      using obtain_n a3 by force
  }
  ultimately have ?thesis by linarith
  then show ?thesis by auto
qed

lemma e3:
  "length (li:: (partition_id \<times> timer \<times> vid) list) > 1 \<Longrightarrow>
   \<forall>m < length li. \<forall>n < length li. m < n \<longrightarrow> fst(snd(li!m)) < fst(snd(li!n)) \<Longrightarrow>
   n < length li - 1 \<Longrightarrow>
   ti \<ge> fst (snd (li!n)) \<Longrightarrow>
   ti < fst (snd (li!(Suc n))) \<Longrightarrow>
   get_offset_ptw ti li = n"
proof-
  assume a0: "length (li:: (partition_id \<times> timer \<times> vid) list) > 1"
     and a1: "\<forall>m < length li. \<forall>n < length li. m < n \<longrightarrow> fst(snd(li!m)) < fst(snd(li!n))"
     and a2: "n < length li - 1 "
     and a3: "ti \<ge> fst (snd (li!n))"
     and a4: "ti < fst (snd (li!(Suc n)))"
  have "n \<ge> 0" using a0 a2 by auto
  then have "fst(snd(li!n)) \<ge> fst(snd(li!0))"
    using le_and_eq a0 a1 a2
    by (metis (no_types, hide_lams) less_imp_diff_less neq0_conv not_less not_less_eq order.asym)
  then have ti_gr_fst: "ti \<ge> fst(snd(li!0))" using a3 by auto
  have ti_le_last: "ti < fst(snd(li!(length li - 1)))" using a2 a4
    by (smt Suc_lessD Suc_lessI a0 a1 diff_less less_numeral_extra(1) less_trans_Suc)
  have exist_n: "\<exists>!n. n \<ge> 0 \<and> n < length li - 1 \<and> ti \<ge> fst (snd (li!n)) \<and> ti < fst (snd (li!(Suc n)))"
    using middle_ti a0 a1 ti_gr_fst ti_le_last by auto
  then have ?thesis unfolding get_offset_ptw_def using a0 a2 a3 a4
  proof -
    have f1: "\<And>n. \<not> length li - 1 < n \<or> length li \<le> n"
  by (metis (no_types) One_nat_def Suc_diff_1 Suc_leI a0 less_trans zero_less_Suc)
    have "\<forall>p n. \<exists>na. \<forall>nb. \<not> (nb::nat) < nb \<and> (na::nat) \<noteq> n \<and> (\<not> p n \<or> p na \<or> The p = n)"
      by (metis (full_types) less_not_refl n_not_Suc_n theI_unique)
    then obtain nn :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat" where
      f2: "\<And>n p na. \<not> (n::nat) < n \<and> nn p na \<noteq> na \<and> (\<not> p na \<or> p (nn p na) \<or> The p = na)"
      by moura
    have f3: "\<not> fst (snd (li ! (length li - 1))) \<le> ti"
  using ti_le_last by linarith
    have "n < length li"
      using a2 by linarith
  then show "(THE n. n < length li \<and> fst (snd (li ! n)) \<le> ti \<and> (1 < length li \<and> n < length li - 1 \<longrightarrow> ti < fst (snd (li ! Suc n)))) = n"
    using f3 f2 f1 by (metis (lifting) a0 a3 a4 exist_n le0 nat_neq_iff not_less)
  qed 
  then show ?thesis by auto
qed

definition partition_schedule:: "nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com"
  where "partition_schedule i \<equiv>
         let offset_time = (\<lambda>l. (core_timer l) mod snd((schedule_order conf)!i));
             next_ptw = (\<lambda>l. (Suc (get_offset_ptw (offset_time l) (fst((schedule_order conf)!i)))) mod (length(fst((schedule_order conf)!i))));
             next_vcpu = (\<lambda>l. snd(snd((fst((schedule_order conf)!i))!(next_ptw l))));
             cur_vcpu = (\<lambda>l. snd(snd((fst((schedule_order conf)!i))!(schedule l)))) in
         \<acute>vcpus :== vcpu_set_sched (vcpu_set_acc \<acute>vcpus (cur_vcpu(\<acute>locals!i)) ((vcpu_get_acc \<acute>vcpus (cur_vcpu(\<acute>locals!i))) + \<acute>timer - (vcpu_get_sched \<acute>vcpus (cur_vcpu(\<acute>locals!i)))))
                                   (next_vcpu(\<acute>locals!i))
                                   \<acute>timer;;
         \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>schedule := next_ptw(\<acute>locals!i),
                                            ret_n := 1\<rparr>]"

definition get_systime:: "nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com"
  where "get_systime i \<equiv>
        \<acute>locals :== \<acute>locals[i:= (\<acute>locals!i)\<lparr>ret_t:= \<acute>timer,
                                            ret_n:= 1\<rparr>]"

definition get_exetime:: "nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com"
  where "get_exetime i \<equiv>
         let cur_vcpu = (\<lambda>l. snd(snd((fst((schedule_order conf)!i))!(schedule l)))) in
        \<acute>locals :== \<acute>locals[i:= (\<acute>locals!i)\<lparr>ret_t:= (vcpu_get_acc \<acute>vcpus (cur_vcpu (\<acute>locals!i))) + \<acute>timer - (vcpu_get_sched \<acute>vcpus (cur_vcpu (\<acute>locals!i))),
                                            ret_n:= 1\<rparr>]"

primrec events:: "Evnt \<Rightarrow> nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com"
  where "events Scheduler m = (partition_schedule m)" |
        "events Get_System_Time m = (get_systime m)" |
        "events Get_Partition_Time m = (get_exetime m)"

definition execute_service:: "nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com"
  where "execute_service i \<equiv>
         IF evnt ((\<acute>locals)!i) = Scheduler THEN Call (Scheduler,i)
            ELSE IF evnt ((\<acute>locals)!i) = Get_System_Time THEN Call (Get_System_Time,i)
                    ELSE IF evnt ((\<acute>locals)!i) = Get_Partition_Time THEN Call (Get_Partition_Time,i)
                    FI
            FI
         FI"

definition \<Gamma>:: "(Evnt\<times>nat) \<Rightarrow> ((vars_vcpu,(Evnt\<times>nat),Faults,Events) com) option"
  where "\<Gamma> \<equiv> (\<lambda>(s,m). if (m<procs conf) then Some (events s m) else None)"

named_theorems body

lemma body_schedule[body]: "i < procs conf \<Longrightarrow>  \<Gamma> (Scheduler,i) = Some (partition_schedule i)"
  unfolding \<Gamma>_def by auto

lemma body_get_systime[body]: "i < procs conf \<Longrightarrow>  \<Gamma> (Get_System_Time,i) = Some (get_systime i)"
  unfolding \<Gamma>_def by auto

lemma body_get_exetime[body]: "i < procs conf \<Longrightarrow>  \<Gamma> (Get_Partition_Time,i) = Some (get_exetime i)"
  unfolding \<Gamma>_def by auto

lemma reflexive_Guarantee_Part:
  "(Normal s, Normal s) \<in> Guarantee_part i"
  unfolding Guarantee_part_def Guarantee_partition_schedule_def
  by auto

lemma m1:
  "i < length (locals_' x) \<Longrightarrow>
   fst (schedule_order conf ! i) \<noteq> [] \<Longrightarrow>
   evnt (locals_' x ! i) = Scheduler \<Longrightarrow>
   ptwid = schedule (locals_' x ! i) \<Longrightarrow>
   fst (snd (fst (schedule_order conf ! i) ! schedule (locals_' x ! i))) \<le> core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) \<Longrightarrow>
   Sys_Config.procs conf = length (locals_' x) \<Longrightarrow>
   schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) \<Longrightarrow>
   \<not> Suc 0 < length (fst (schedule_order conf ! i)) \<Longrightarrow>
   Suc (get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i)))
   mod length (fst (schedule_order conf ! i)) =
   Suc (schedule (locals_' x ! i)) mod length (fst (schedule_order conf ! i))"
proof-
  assume a0: "fst (schedule_order conf ! i) \<noteq> []"
     and a1: "\<not> Suc 0 < length (fst (schedule_order conf ! i))"
     and a2: "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i))"
  have p0: "length (fst (schedule_order conf ! i)) > 0" using a0 by auto
  have p1: "length (fst (schedule_order conf ! i)) \<le> Suc 0" using a1 by auto
  from p0 p1 have p2: "length (fst (schedule_order conf ! i)) = Suc 0" by linarith
  moreover
  have "schedule (locals_' x ! i) \<equiv> 0" using a2 p2 by auto
  ultimately show ?thesis by auto
qed

lemma m2:
  "i < length (locals_' x) \<Longrightarrow>
   fst (schedule_order conf ! i) \<noteq> [] \<Longrightarrow>
   \<forall>m<length (fst (schedule_order conf ! i)). \<forall>n<length (fst (schedule_order conf ! i)).
    m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n)) \<Longrightarrow>
   evnt (locals_' x ! i) = Scheduler \<Longrightarrow>
   ptwid = schedule (locals_' x ! i) \<Longrightarrow>
   fst (snd (fst (schedule_order conf ! i) ! schedule (locals_' x ! i))) \<le> core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) \<Longrightarrow>
   Sys_Config.procs conf = length (locals_' x) \<Longrightarrow>
   schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) \<Longrightarrow>
   \<not> schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<Longrightarrow>
   Suc (get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i)))
   mod length (fst (schedule_order conf ! i)) =
   Suc (schedule (locals_' x ! i)) mod length (fst (schedule_order conf ! i))"
proof-
  assume a0: "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i))"
     and a1: "\<not> schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0"
     and a2: "fst (snd (fst (schedule_order conf ! i) ! schedule (locals_' x ! i))) \<le> core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)"
     and a3: "\<forall>m<length (fst (schedule_order conf ! i)). \<forall>n<length (fst (schedule_order conf ! i)).
               m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))"
  have p0: "schedule (locals_' x ! i) = length (fst (schedule_order conf ! i)) - Suc 0" using a0 a1 by auto
  have p1: "Suc (schedule (locals_' x ! i)) mod length (fst (schedule_order conf ! i)) = 0" using a0 p0 mod_Suc by auto
  moreover
  have p2: "length (fst (schedule_order conf ! i)) > 0" using a0 by linarith 
  have p3: "core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) \<ge> fst (snd (fst (schedule_order conf ! i) ! (length (fst (schedule_order conf ! i)) - Suc 0)))"
    using a2 p0 by auto
  have p4: "get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i)) = length (fst (schedule_order conf ! i)) - Suc 0"
    using p2 a3 p3 e2 by auto
  have p5: "Suc (get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) mod length (fst (schedule_order conf ! i)) = 0"
    using p0 p1 p4 by auto
  ultimately show ?thesis by auto
qed

lemma m3:
  "i < length (locals_' x) \<Longrightarrow>
   evnt (locals_' x ! i) = Scheduler \<Longrightarrow>
   ptwid = schedule (locals_' x ! i) \<Longrightarrow>
   Suc 0 < length (fst (schedule_order conf ! i)) \<and> schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
   core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (locals_' x ! i)))) \<Longrightarrow>
   fst (snd (fst (schedule_order conf ! i) ! schedule (locals_' x ! i))) \<le> core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) \<Longrightarrow>
   schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) \<Longrightarrow>
   \<forall>m<length (fst (schedule_order conf ! i)). \<forall>n<length (fst (schedule_order conf ! i)).
    m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n)) \<Longrightarrow>
   Sys_Config.procs conf = length (locals_' x) \<Longrightarrow>
   fst (schedule_order conf ! i) \<noteq> [] \<Longrightarrow>
   Suc 0 < length (fst (schedule_order conf ! i)) \<Longrightarrow>
   schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<Longrightarrow>
   Suc (get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) mod
   length (fst (schedule_order conf ! i)) =
   Suc (schedule (locals_' x ! i)) mod length (fst (schedule_order conf ! i))"
proof-
  assume a0: "\<forall>m<length (fst (schedule_order conf ! i)). \<forall>n<length (fst (schedule_order conf ! i)).
               m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))"
     and a1: "fst (snd (fst (schedule_order conf ! i) ! schedule (locals_' x ! i)))
              \<le> core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)"
     and a2: "Suc 0 < length (fst (schedule_order conf ! i)) \<and> schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
              core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (locals_' x ! i))))"
     and a3: "Suc 0 < length (fst (schedule_order conf ! i))"
     and a4: "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0"
     and a5: "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i))"
  have p0: "core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (locals_' x ! i))))"
    using a2 a3 a4 by auto
  have p1: "length (fst (schedule_order conf ! i)) > 0"
    using a3 by auto 
  have p2: "Suc (schedule (locals_' x ! i)) < length (fst (schedule_order conf ! i))"
    using a4 by auto
  have p3: "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - 1" using p2 by auto
  moreover
  have p5: "(get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) = schedule (locals_' x ! i)"
    using e3 a3 a0 p3 a1 p0 by auto
  ultimately show ?thesis by auto
qed

lemma partition_schedule_next_ptw_1:
  "i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> (\<acute>vcpus :== vcpu_set_sched
                   (vcpu_set_acc \<acute>vcpus 
                                 (snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i))))
                                 (vcpu_get_acc \<acute>vcpus (snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))) + \<acute>timer - vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i))))))
                   (snd (snd (fst (schedule_order conf ! i) ! (Suc (get_offset_ptw (core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) mod length (fst (schedule_order conf ! i))))))
                   \<acute>timer)
            sat [\<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter> \<lbrace>schedule (\<acute>locals ! i) = ptwid\<rbrace> \<inter>
                (\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter> \<lbrace>0 < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                 \<lbrace>\<forall>m<length (fst (schedule_order conf ! i)).
                     \<forall>n<length (fst (schedule_order conf ! i)).
                        m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))\<rbrace> \<inter>
                 \<lbrace>schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                 \<lbrace>fst (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i))) \<le> core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)\<rbrace> \<inter>
                 \<lbrace>Suc 0 < length (fst (schedule_order conf ! i)) \<and> schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
                  core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)
                  < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (\<acute>locals ! i))))\<rbrace>),
                Rely_part i, Guarantee_part i, 
                \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter> \<lbrace>schedule (\<acute>locals ! i) = ptwid\<rbrace> \<inter>
                (\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter> \<lbrace>0 < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                 \<lbrace>\<forall>m<length (fst (schedule_order conf ! i)).
                     \<forall>n<length (fst (schedule_order conf ! i)).
                        m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))\<rbrace> \<inter>
                 \<lbrace>schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                 \<lbrace>fst (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))
                  \<le> core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)\<rbrace> \<inter>
                 \<lbrace>Suc 0 < length (fst (schedule_order conf ! i)) \<and>
                  schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
                  core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)
                  < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (\<acute>locals ! i))))\<rbrace>),UNIV]"
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
  apply clarify
  by simp

lemma partition_schedule_next_ptw_2:
  "i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> (\<acute>locals ! i :== (\<acute>locals ! i)
                  \<lparr>schedule := Suc (get_offset_ptw (core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) mod length (fst (schedule_order conf ! i)),
                   ret_n := 1\<rparr>) 
            sat [\<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter> \<lbrace>schedule (\<acute>locals ! i) = ptwid\<rbrace> \<inter>
               (\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter> \<lbrace>0 < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                \<lbrace>\<forall>m<length (fst (schedule_order conf ! i)).
                    \<forall>n<length (fst (schedule_order conf ! i)).
                       m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))\<rbrace> \<inter>
                \<lbrace>schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                \<lbrace>fst (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))
                 \<le> core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)\<rbrace> \<inter>
                \<lbrace>Suc 0 < length (fst (schedule_order conf ! i)) \<and> schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
                 core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)
                 < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (\<acute>locals ! i))))\<rbrace>),
                Rely_part i, Guarantee_part i,
                \<lbrace>i < Sys_Config.procs conf\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter>
                \<lbrace>schedule (\<acute>locals ! i) = Suc ptwid mod length (fst (schedule_order conf ! i))\<rbrace>,UNIV]"
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
  apply clarify
  apply simp
  apply(case_tac "Suc 0 < length (fst (schedule_order conf ! i))")
   prefer 2
   apply(simp add: m1)[1]
  apply(case_tac "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0")
  prefer 2
   apply(simp add: m2)[1]
  by(simp add: m3)

lemma partition_schedule_next_ptw:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> partition_schedule i sat [
      \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter>
        \<lbrace>schedule (\<acute>locals ! i) = ptwid\<rbrace> \<inter>
        (\<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter>
        \<lbrace>length(fst((schedule_order conf)!i)) > 0\<rbrace> \<inter>
        \<lbrace>\<forall>m < length(fst((schedule_order conf)!i)). \<forall>n < length(fst((schedule_order conf)!i)).
         m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!i))!m)) < fst(snd((fst((schedule_order conf)!i))!n))\<rbrace> \<inter>
        \<lbrace>schedule (\<acute>locals!i) < length(fst((schedule_order conf)!i))\<rbrace> \<inter>
        \<lbrace>(core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i)) \<ge> fst(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i))))\<rbrace> \<inter>
        \<lbrace>(length(fst((schedule_order conf)!i)) > Suc 0 \<and>
         schedule (\<acute>locals ! i) < length(fst((schedule_order conf)!i)) - Suc 0)
         \<longrightarrow> (core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i)) < fst(snd((fst((schedule_order conf)!i))!(Suc (schedule (\<acute>locals!i)))))\<rbrace>),
      Rely_part i,
      Guarantee_part i,
      \<lbrace>i < procs conf\<rbrace> \<inter>
        \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter>
        \<lbrace>schedule (\<acute>locals!i) = (Suc ptwid) mod (length(fst((schedule_order conf)!i)))\<rbrace>,UNIV]"
  unfolding partition_schedule_def Let_def
  apply(rule Seq[of _ _ _ _ _ _ _ _ "\<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter>
                                    \<lbrace>schedule (\<acute>locals ! i) = ptwid\<rbrace> \<inter>
                                    (\<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter>
                                    \<lbrace>length(fst((schedule_order conf)!i)) > 0\<rbrace> \<inter>
                                    \<lbrace>\<forall>m < length(fst((schedule_order conf)!i)). \<forall>n < length(fst((schedule_order conf)!i)).
                                     m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!i))!m)) < fst(snd((fst((schedule_order conf)!i))!n))\<rbrace> \<inter>
                                    \<lbrace>schedule (\<acute>locals!i) < length(fst((schedule_order conf)!i))\<rbrace> \<inter>
                                    \<lbrace>(core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i)) \<ge> fst(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i))))\<rbrace> \<inter>
                                    \<lbrace>(length(fst((schedule_order conf)!i)) > Suc 0 \<and>
                                     schedule (\<acute>locals ! i) < length(fst((schedule_order conf)!i)) - Suc 0)
                                     \<longrightarrow> (core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i)) < fst(snd((fst((schedule_order conf)!i))!(Suc (schedule (\<acute>locals!i)))))\<rbrace>)"])
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
  using partition_schedule_next_ptw_1 apply auto[1]
  using partition_schedule_next_ptw_2 by auto

lemma c1:
  "j < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> partition_schedule
                  j sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) = Scheduler \<and>
                          schedule (\<acute>locals ! j) = ptwid \<and>
                          fst (schedule_order conf ! j) \<noteq> [] \<and>
                          (\<forall>m<length (fst (schedule_order conf ! j)).
                              \<forall>n<length (fst (schedule_order conf ! j)).
                                 m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! j) ! m)) < fst (snd (fst (schedule_order conf ! j) ! n))) \<and>
                          schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) \<and>
                          fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) \<le> core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) \<and>
                          (Suc 0 < length (fst (schedule_order conf ! j)) \<and> schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) - Suc 0 \<longrightarrow>
                           core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < fst (snd (fst (schedule_order conf ! j) ! Suc (schedule (\<acute>locals ! j)))))\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) = Scheduler\<rbrace>,
                         Rely_part j, Guarantee_part j,
                         \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) = Scheduler \<and> schedule (\<acute>locals ! j) = Suc ptwid mod length (fst (schedule_order conf ! j))\<rbrace>,UNIV]"
  unfolding partition_schedule_def Let_def
  apply(rule Seq[of _ _ _ _ _ _ _ _ "\<lbrace>evnt (\<acute>locals ! j) = Scheduler\<rbrace> \<inter>
                                    \<lbrace>schedule (\<acute>locals ! j) = ptwid\<rbrace> \<inter>
                                    (\<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter>
                                    \<lbrace>length(fst((schedule_order conf)!j)) > 0\<rbrace> \<inter>
                                    \<lbrace>\<forall>m < length(fst((schedule_order conf)!j)). \<forall>n < length(fst((schedule_order conf)!j)).
                                     m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!j))!m)) < fst(snd((fst((schedule_order conf)!j))!n))\<rbrace> \<inter>
                                    \<lbrace>schedule (\<acute>locals!j) < length(fst((schedule_order conf)!j))\<rbrace> \<inter>
                                    \<lbrace>(core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j)) \<ge> fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j))))\<rbrace> \<inter>
                                    \<lbrace>(length(fst((schedule_order conf)!j)) > Suc 0 \<and>
                                     schedule (\<acute>locals ! j) < length(fst((schedule_order conf)!j)) - Suc 0)
                                     \<longrightarrow> (core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j)) < fst(snd((fst((schedule_order conf)!j))!(Suc (schedule (\<acute>locals!j)))))\<rbrace>)"])
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
   apply auto[1]
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
  apply clarify
  apply simp
  apply(case_tac "Suc 0 < length (fst (schedule_order conf ! j))")
   prefer 2
   apply(simp add: m1)[1]
  apply(case_tac "schedule (locals_' x ! j) < length (fst (schedule_order conf ! j)) - Suc 0")
  prefer 2
   apply(simp add: m2)[2]
  by(simp add: m3)

lemma execute_service_partition_schedule_if:
  "j < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> IF evnt (\<acute>locals ! j) = Get_System_Time THEN LanguageCon.com.Call (Get_System_Time, j)
                 ELSE IF evnt (\<acute>locals ! j) = Get_Partition_Time THEN LanguageCon.com.Call (Get_Partition_Time, j) FI
                 FI sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) = Scheduler \<and>
                          schedule (\<acute>locals ! j) = ptwid \<and>
                          fst (schedule_order conf ! j) \<noteq> [] \<and>
                          (\<forall>m<length (fst (schedule_order conf ! j)).
                              \<forall>n<length (fst (schedule_order conf ! j)).
                                 m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! j) ! m)) < fst (snd (fst (schedule_order conf ! j) ! n))) \<and>
                          schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) \<and>
                          fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) \<le> core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) \<and>
                          (Suc 0 < length (fst (schedule_order conf ! j)) \<and> schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) - Suc 0 \<longrightarrow>
                           core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < fst (snd (fst (schedule_order conf ! j) ! Suc (schedule (\<acute>locals ! j)))))\<rbrace> \<inter>
                         - \<lbrace>evnt (\<acute>locals ! j) = Scheduler\<rbrace>,
                         Rely_part j, Guarantee_part j,
                         \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) = Scheduler \<and> schedule (\<acute>locals ! j) = Suc ptwid mod length (fst (schedule_order conf ! j))\<rbrace>,UNIV]"
  apply(rule If)
  apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
      apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
  unfolding get_systime_def Let_def
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply auto[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
      apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
  unfolding get_exetime_def Let_def
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply auto[1]
  apply(rule conseqPre)
   apply(rule Skip)
    apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
  by(auto simp add:reflexive_Guarantee_Part)

lemma c2:
  "i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> partition_schedule
                  i sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace>, Rely_part i, Guarantee_part i, \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace>,UNIV]"
  unfolding partition_schedule_def Let_def
  apply(rule Seq[of _ _ _ _ _ _ _ _ "\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                                     \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace>"])
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
   apply auto[1]
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
  by auto

lemma c3:
  "i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> get_systime
                  i sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! i) = Get_System_Time\<rbrace>, Rely_part i, Guarantee_part i, \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace>,UNIV]"
  unfolding get_systime_def Let_def
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
   apply auto
  by(auto simp add: Guarantee_part_def Guarantee_partition_schedule_def)

lemma c4:
  "i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> get_exetime
                  i sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_System_Time\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! i) = Get_Partition_Time\<rbrace>, Rely_part i, Guarantee_part i, \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace>,UNIV]"
  unfolding get_exetime_def Let_def
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
   apply auto
  by(auto simp add: Guarantee_part_def Guarantee_partition_schedule_def)

lemma execute_service_partition_schedule:
  "j < Sys_Config.procs conf \<Longrightarrow>
   i < Sys_Config.procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service
                 i sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                        \<lbrace>i = j \<longrightarrow>
                         evnt (\<acute>locals ! j) = Scheduler \<and>
                         schedule (\<acute>locals ! j) = ptwid \<and>
                         fst (schedule_order conf ! j) \<noteq> [] \<and>
                         (\<forall>m<length (fst (schedule_order conf ! j)).
                             \<forall>n<length (fst (schedule_order conf ! j)).
                                m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! j) ! m)) < fst (snd (fst (schedule_order conf ! j) ! n))) \<and>
                         schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) \<and>
                         fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) \<le> core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) \<and>
                         (Suc 0 < length (fst (schedule_order conf ! j)) \<and> schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) - Suc 0 \<longrightarrow>
                          core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < fst (snd (fst (schedule_order conf ! j) ! Suc (schedule (\<acute>locals ! j)))))\<rbrace>,
                        Rely_part i, Guarantee_part i,
                        \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                        \<lbrace>i = j \<longrightarrow>
                         evnt (\<acute>locals ! j) = Scheduler \<and>
                         schedule (\<acute>locals ! j) = Suc ptwid mod length (fst (schedule_order conf ! j))\<rbrace>,UNIV]"
  unfolding execute_service_def Let_def
  apply(cases "i = j")
  apply auto
   apply(rule If)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(rule Call)
       apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
      apply(auto simp add:reflexive_Guarantee_Part)[1]
     apply(auto simp add: body)[2]
    apply(auto intro:conseqPrePost[OF c1])[1]
   apply(auto intro:conseqPrePost[OF execute_service_partition_schedule_if])[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
   apply(auto intro:c2)[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
   apply(auto intro:c3)[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
   apply(auto intro:c4)[1]
   apply(rule conseqPre)
    apply(rule Skip)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
  by auto

lemma c5:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{}, Rely_part i, Guarantee_part i, {},UNIV]"
  unfolding execute_service_def Let_def
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
  unfolding partition_schedule_def Let_def
   apply(rule Seq[of _ _ _ _ _ _ _ _ "{}"])
       apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(rule Basic)
       apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
     apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
    apply auto[1]
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
     apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
   apply auto[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
  unfolding get_systime_def Let_def
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply auto[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
  unfolding get_exetime_def Let_def
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply auto[1]
  apply(rule conseqPre)
   apply(rule Skip)
    apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
  by(auto simp add:reflexive_Guarantee_Part)

lemma partition_schedule_next_ptw_parallel:
  "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub>
    (COBEGIN SCHEME [0 \<le> i < procs conf]
      (execute_service i,
          \<lbrace>(procs conf = length \<acute>locals)\<rbrace> \<inter> \<lbrace>(j < procs conf)\<rbrace> \<inter>
          \<lbrace>(i = j) \<longrightarrow>
          ((evnt (\<acute>locals ! j) = Scheduler) \<and>
          (schedule (\<acute>locals ! j) = ptwid) \<and>
          (length(fst((schedule_order conf)!j)) > 0) \<and>
          (\<forall>m < length(fst((schedule_order conf)!j)). \<forall>n < length(fst((schedule_order conf)!j)).
            m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!j))!m)) < fst(snd((fst((schedule_order conf)!j))!n))) \<and>
          (schedule (\<acute>locals!j) < length(fst((schedule_order conf)!j))) \<and>
          (core_timer (\<acute>locals!j) mod snd((schedule_order conf)!j) \<ge> fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j))))) \<and>
          (length(fst((schedule_order conf)!j)) > Suc 0 \<and> schedule (\<acute>locals ! j) < length(fst((schedule_order conf)!j)) - Suc 0 \<longrightarrow> 
            core_timer (\<acute>locals!j) mod snd((schedule_order conf)!j) < fst(snd((fst((schedule_order conf)!j))!(Suc (schedule (\<acute>locals!j)))))))\<rbrace>,
      Rely_part i, Guarantee_part i,
      \<lbrace>(procs conf = length \<acute>locals)\<rbrace> \<inter> \<lbrace>(j < procs conf)\<rbrace> \<inter>
      \<lbrace>(i = j) \<longrightarrow>
        ((evnt (\<acute>locals ! j) = Scheduler) \<and>
        (schedule (\<acute>locals!j) = (Suc ptwid) mod length(fst((schedule_order conf)!j))))\<rbrace>,UNIV)
    COEND)
    SAT [\<lbrace>(procs conf = length \<acute>locals)\<rbrace> \<inter>
            \<lbrace>(j < procs conf) \<and>
            (evnt (\<acute>locals ! j) = Scheduler) \<and>
            (schedule (\<acute>locals ! j) = ptwid) \<and>
            (length(fst((schedule_order conf)!j)) > 0) \<and>
            (\<forall>m < length(fst((schedule_order conf)!j)). \<forall>n < length(fst((schedule_order conf)!j)).
              m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!j))!m)) < fst(snd((fst((schedule_order conf)!j))!n))) \<and>
            (schedule (\<acute>locals!j) < length(fst((schedule_order conf)!j))) \<and>
            (core_timer (\<acute>locals!j) mod snd((schedule_order conf)!j) \<ge> fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j))))) \<and>
            (length(fst((schedule_order conf)!j)) > Suc 0 \<and> schedule (\<acute>locals ! j) < length(fst((schedule_order conf)!j)) - Suc 0 \<longrightarrow> 
              core_timer (\<acute>locals!j) mod snd((schedule_order conf)!j) < fst(snd((fst((schedule_order conf)!j))!(Suc (schedule (\<acute>locals!j))))))\<rbrace>,
        Id, {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1},
        \<lbrace>(procs conf = length \<acute>locals)\<rbrace> \<inter>
        \<lbrace>(j < procs conf) \<and>
          (evnt (\<acute>locals ! j) = Scheduler) \<and>
          (schedule (\<acute>locals!j) = (Suc ptwid) mod length(fst((schedule_order conf)!j)))\<rbrace>,UNIV]"
  apply(subgoal_tac "procs conf > 0")
   apply(rule Parallel)
        apply(auto simp add:Id_def Rely_def Guar_def)[1]
  apply(simp add:Rely_part_def Rely_partition_schedule_def)[1]
  apply(simp add:Guar_Rely_Send_ReceiveQ)[1]
       apply(simp add:Guar_def)[1]
       apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
      apply(auto simp add:Pre_def)[1]
     apply(auto simp add:Post_def)[1]
    apply(auto simp add:Abr_def)[1]
   apply(auto simp add:Pre_def Rely_def Com_def Guar_def Post_def Abr_def)[1]
    apply(auto intro:conseqPrePost[OF execute_service_partition_schedule])[1]
  apply(auto intro:c5)
  by(auto intro:n_n)

lemma v1:
  "i < length (locals_' x) \<Longrightarrow>
   fst (schedule_order conf ! i) \<noteq> [] \<Longrightarrow>
   evnt (locals_' x ! i) = Scheduler \<Longrightarrow>
   ptwid = schedule (locals_' x ! i) \<Longrightarrow>
   fst (snd (fst (schedule_order conf ! i) ! schedule (locals_' x ! i))) \<le> core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) \<Longrightarrow>
   Sys_Config.procs conf = length (locals_' x) \<Longrightarrow>
   schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) \<Longrightarrow>
   \<not> Suc 0 < length (fst (schedule_order conf ! i)) \<Longrightarrow>
   snd (snd (fst (schedule_order conf ! i) ! (Suc (get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) mod length (fst (schedule_order conf ! i))))) =
   snd (snd (fst (schedule_order conf ! i) ! (Suc (schedule (locals_' x ! i)) mod length (fst (schedule_order conf ! i)))))"
proof-
  assume a0: "fst (schedule_order conf ! i) \<noteq> []"
     and a1: "\<not> Suc 0 < length (fst (schedule_order conf ! i))"
     and a2: "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i))"
  have p0: "length (fst (schedule_order conf ! i)) > 0" using a0 by auto
  have p1: "length (fst (schedule_order conf ! i)) \<le> Suc 0" using a1 by auto
  from p0 p1 have p2: "length (fst (schedule_order conf ! i)) = Suc 0" by linarith
  moreover
  have "schedule (locals_' x ! i) \<equiv> 0" using a2 p2 by auto
  ultimately show ?thesis by auto
qed

lemma v2:
  "i < length (locals_' x) \<Longrightarrow>
   fst (schedule_order conf ! i) \<noteq> [] \<Longrightarrow>
   \<forall>m<length (fst (schedule_order conf ! i)). \<forall>n<length (fst (schedule_order conf ! i)).
    m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n)) \<Longrightarrow>
   evnt (locals_' x ! i) = Scheduler \<Longrightarrow>
   ptwid = schedule (locals_' x ! i) \<Longrightarrow>
   fst (snd (fst (schedule_order conf ! i) ! schedule (locals_' x ! i))) \<le> core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) \<Longrightarrow>
   Sys_Config.procs conf = length (locals_' x) \<Longrightarrow>
   schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) \<Longrightarrow>
   \<not> schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<Longrightarrow>
   snd (snd (fst (schedule_order conf ! i) ! (Suc (get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) mod length (fst (schedule_order conf ! i))))) =
   snd (snd (fst (schedule_order conf ! i) ! (Suc (schedule (locals_' x ! i)) mod length (fst (schedule_order conf ! i)))))"
proof-
  assume a0: "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i))"
     and a1: "\<not> schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0"
     and a2: "fst (snd (fst (schedule_order conf ! i) ! schedule (locals_' x ! i))) \<le> core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)"
     and a3: "\<forall>m<length (fst (schedule_order conf ! i)). \<forall>n<length (fst (schedule_order conf ! i)).
               m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))"
  have p0: "schedule (locals_' x ! i) = length (fst (schedule_order conf ! i)) - Suc 0" using a0 a1 by auto
  have p1: "Suc (schedule (locals_' x ! i)) mod length (fst (schedule_order conf ! i)) = 0" using a0 p0 mod_Suc by auto
  moreover
  have p2: "length (fst (schedule_order conf ! i)) > 0" using a0 by linarith 
  have p3: "core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) \<ge> fst (snd (fst (schedule_order conf ! i) ! (length (fst (schedule_order conf ! i)) - Suc 0)))"
    using a2 p0 by auto
  have p4: "get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i)) = length (fst (schedule_order conf ! i)) - Suc 0"
    using p2 a3 p3 e2 by auto
  have p5: "Suc (get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) mod length (fst (schedule_order conf ! i)) = 0"
    using p0 p1 p4 by auto
  ultimately show ?thesis by auto
qed

lemma v3:
  "i < length (locals_' x) \<Longrightarrow>
   evnt (locals_' x ! i) = Scheduler \<Longrightarrow>
   ptwid = schedule (locals_' x ! i) \<Longrightarrow>
   Suc 0 < length (fst (schedule_order conf ! i)) \<and> schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
   core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (locals_' x ! i)))) \<Longrightarrow>
   fst (snd (fst (schedule_order conf ! i) ! schedule (locals_' x ! i))) \<le> core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) \<Longrightarrow>
   schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) \<Longrightarrow>
   \<forall>m<length (fst (schedule_order conf ! i)). \<forall>n<length (fst (schedule_order conf ! i)).
    m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n)) \<Longrightarrow>
   Sys_Config.procs conf = length (locals_' x) \<Longrightarrow>
   fst (schedule_order conf ! i) \<noteq> [] \<Longrightarrow>
   Suc 0 < length (fst (schedule_order conf ! i)) \<Longrightarrow>
   schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<Longrightarrow>
   snd (snd (fst (schedule_order conf ! i) ! (Suc (get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) mod length (fst (schedule_order conf ! i))))) =
   snd (snd (fst (schedule_order conf ! i) ! (Suc (schedule (locals_' x ! i)) mod length (fst (schedule_order conf ! i)))))"
proof-
  assume a0: "\<forall>m<length (fst (schedule_order conf ! i)). \<forall>n<length (fst (schedule_order conf ! i)).
               m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))"
     and a1: "fst (snd (fst (schedule_order conf ! i) ! schedule (locals_' x ! i)))
              \<le> core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)"
     and a2: "Suc 0 < length (fst (schedule_order conf ! i)) \<and> schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
              core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (locals_' x ! i))))"
     and a3: "Suc 0 < length (fst (schedule_order conf ! i))"
     and a4: "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0"
     and a5: "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i))"
  have p0: "core_timer (locals_' x ! i) mod snd (schedule_order conf ! i) < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (locals_' x ! i))))"
    using a2 a3 a4 by auto
  have p1: "length (fst (schedule_order conf ! i)) > 0"
    using a3 by auto 
  have p2: "Suc (schedule (locals_' x ! i)) < length (fst (schedule_order conf ! i))"
    using a4 by auto
  have p3: "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - 1" using p2 by auto
  moreover
  have p5: "(get_offset_ptw (core_timer (locals_' x ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) = schedule (locals_' x ! i)"
    using e3 a3 a0 p3 a1 p0 by auto
  ultimately show ?thesis by auto
qed

lemma partition_schedule_next_vcpu_1:
  "i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> (\<acute>vcpus :== vcpu_set_sched
                   (vcpu_set_acc \<acute>vcpus
                                 (snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i))))
                                 (vcpu_get_acc \<acute>vcpus (snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))) + \<acute>timer - vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i))))))
                   (snd (snd (fst (schedule_order conf ! i) ! (Suc (get_offset_ptw (core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) mod length (fst (schedule_order conf ! i))))))
                   \<acute>timer) 
            sat [\<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter> \<lbrace>schedule (\<acute>locals ! i) = ptwid\<rbrace> \<inter>
                (\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter> \<lbrace>0 < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                 \<lbrace>\<forall>m<length (fst (schedule_order conf ! i)).
                     \<forall>n<length (fst (schedule_order conf ! i)).
                        m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))\<rbrace> \<inter>
                 \<lbrace>schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                 \<lbrace>fst (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))
                  \<le> core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)\<rbrace> \<inter>
                 \<lbrace>Suc 0 < length (fst (schedule_order conf ! i)) \<and>
                  schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
                  core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)
                  < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (\<acute>locals ! i))))\<rbrace>),
                Rely_part i, Guarantee_part i,
                \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter> \<lbrace>schedule (\<acute>locals ! i) = ptwid\<rbrace> \<inter>
                (\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter> \<lbrace>0 < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                 \<lbrace>\<forall>m<length (fst (schedule_order conf ! i)).
                     \<forall>n<length (fst (schedule_order conf ! i)).
                        m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))\<rbrace> \<inter>
                 \<lbrace>schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                 \<lbrace>fst (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))
                  \<le> core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)\<rbrace> \<inter>
                 \<lbrace>Suc 0 < length (fst (schedule_order conf ! i)) \<and> schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
                  core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i) < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (\<acute>locals ! i))))\<rbrace>),UNIV]"
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
  apply clarify
  by simp

lemma partition_schedule_next_vcpu_2:
  "i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> (\<acute>locals ! i :== (\<acute>locals ! i)
                  \<lparr>schedule := Suc (get_offset_ptw (core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)) (fst (schedule_order conf ! i))) mod length (fst (schedule_order conf ! i)),
                   ret_n := 1\<rparr>) 
            sat [\<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter> \<lbrace>schedule (\<acute>locals ! i) = ptwid\<rbrace> \<inter>
                (\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter> \<lbrace>0 < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                 \<lbrace>\<forall>m<length (fst (schedule_order conf ! i)).
                     \<forall>n<length (fst (schedule_order conf ! i)).
                        m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))\<rbrace> \<inter>
                 \<lbrace>schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
                 \<lbrace>fst (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))
                  \<le> core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)\<rbrace> \<inter>
                 \<lbrace>Suc 0 < length (fst (schedule_order conf ! i)) \<and> schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
                  core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i) < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (\<acute>locals ! i))))\<rbrace>),
                Rely_part i, Guarantee_part i,
                \<lbrace>i < Sys_Config.procs conf\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter>
                \<lbrace>snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i))) =
                 snd (snd (fst (schedule_order conf ! i) ! (Suc ptwid mod length (fst (schedule_order conf ! i)))))\<rbrace>,UNIV]"
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
  apply clarify
  apply simp
  apply(case_tac "Suc 0 < length (fst (schedule_order conf ! i))")
  prefer 2         
   apply(simp add:v1)[1]
  apply(case_tac "schedule (locals_' x ! i) < length (fst (schedule_order conf ! i)) - Suc 0")
   prefer 2
   apply(simp add:v2)[1]
  by(simp add:v3)

lemma partition_schedule_next_vcpu:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> partition_schedule i sat [
      \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter>
        \<lbrace>schedule (\<acute>locals ! i) = ptwid\<rbrace> \<inter>
        (\<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter>
        \<lbrace>length(fst((schedule_order conf)!i)) > 0\<rbrace> \<inter>
        \<lbrace>\<forall>m < length(fst((schedule_order conf)!i)). \<forall>n < length(fst((schedule_order conf)!i)).
         m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!i))!m)) < fst(snd((fst((schedule_order conf)!i))!n))\<rbrace> \<inter>
        \<lbrace>schedule (\<acute>locals!i) < length(fst((schedule_order conf)!i))\<rbrace> \<inter>
        \<lbrace>(core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i)) \<ge> fst(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i))))\<rbrace> \<inter>
        \<lbrace>(length(fst((schedule_order conf)!i)) > Suc 0 \<and>
         schedule (\<acute>locals ! i) < length(fst((schedule_order conf)!i)) - Suc 0)
         \<longrightarrow> (core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i)) < fst(snd((fst((schedule_order conf)!i))!(Suc (schedule (\<acute>locals!i)))))\<rbrace>),
      Rely_part i,
      Guarantee_part i,
      \<lbrace>i < procs conf\<rbrace> \<inter>
        \<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter>
        \<lbrace>snd(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i)))) = snd(snd((fst((schedule_order conf)!i))!((Suc ptwid) mod (length(fst((schedule_order conf)!i))))))\<rbrace>,UNIV]"
  unfolding partition_schedule_def Let_def
  apply(rule Seq[of _ _ _ _ _ _ _ _ "\<lbrace>evnt (\<acute>locals ! i) = Scheduler\<rbrace> \<inter>
                                    \<lbrace>schedule (\<acute>locals ! i) = ptwid\<rbrace> \<inter>
                                    (\<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter>
                                    \<lbrace>length(fst((schedule_order conf)!i)) > 0\<rbrace> \<inter>
                                    \<lbrace>\<forall>m < length(fst((schedule_order conf)!i)). \<forall>n < length(fst((schedule_order conf)!i)).
                                     m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!i))!m)) < fst(snd((fst((schedule_order conf)!i))!n))\<rbrace> \<inter>
                                    \<lbrace>schedule (\<acute>locals!i) < length(fst((schedule_order conf)!i))\<rbrace> \<inter>
                                    \<lbrace>(core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i)) \<ge> fst(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i))))\<rbrace> \<inter>
                                    \<lbrace>(length(fst((schedule_order conf)!i)) > Suc 0 \<and>
                                     schedule (\<acute>locals ! i) < length(fst((schedule_order conf)!i)) - Suc 0)
                                     \<longrightarrow> (core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i)) < fst(snd((fst((schedule_order conf)!i))!(Suc (schedule (\<acute>locals!i)))))\<rbrace>)"])
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
  using partition_schedule_next_vcpu_1 apply auto[1]
  using partition_schedule_next_vcpu_2 by auto

lemma x1:
  "j < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> partition_schedule
                  j sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) = Scheduler \<and>
                          schedule (\<acute>locals ! j) = ptwid \<and>
                          fst (schedule_order conf ! j) \<noteq> [] \<and>
                          (\<forall>m<length (fst (schedule_order conf ! j)).
                              \<forall>n<length (fst (schedule_order conf ! j)).
                                 m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! j) ! m)) < fst (snd (fst (schedule_order conf ! j) ! n))) \<and>
                          schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) \<and>
                          fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) \<le> core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) \<and>
                          (Suc 0 < length (fst (schedule_order conf ! j)) \<and>
                           schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) - Suc 0 \<longrightarrow>
                           core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < fst (snd (fst (schedule_order conf ! j) ! Suc (schedule (\<acute>locals ! j)))))\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) = Scheduler\<rbrace>,
                         Rely_part j, Guarantee_part j,
                         \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) = Scheduler \<and>
                         snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) =
                         snd (snd (fst (schedule_order conf ! j) ! (Suc ptwid mod length (fst (schedule_order conf ! j)))))\<rbrace>,UNIV]"
  unfolding partition_schedule_def Let_def
  apply(rule Seq[of _ _ _ _ _ _ _ _ "\<lbrace>evnt (\<acute>locals ! j) = Scheduler\<rbrace> \<inter>
                                    \<lbrace>schedule (\<acute>locals ! j) = ptwid\<rbrace> \<inter>
                                    (\<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter>
                                    \<lbrace>length(fst((schedule_order conf)!j)) > 0\<rbrace> \<inter>
                                    \<lbrace>\<forall>m < length(fst((schedule_order conf)!j)). \<forall>n < length(fst((schedule_order conf)!j)).
                                     m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!j))!m)) < fst(snd((fst((schedule_order conf)!j))!n))\<rbrace> \<inter>
                                    \<lbrace>schedule (\<acute>locals!j) < length(fst((schedule_order conf)!j))\<rbrace> \<inter>
                                    \<lbrace>(core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j)) \<ge> fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j))))\<rbrace> \<inter>
                                    \<lbrace>(length(fst((schedule_order conf)!j)) > Suc 0 \<and>
                                     schedule (\<acute>locals ! j) < length(fst((schedule_order conf)!j)) - Suc 0)
                                     \<longrightarrow> (core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j)) < fst(snd((fst((schedule_order conf)!j))!(Suc (schedule (\<acute>locals!j)))))\<rbrace>)"])
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
   apply auto[1]
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
  apply clarify
  apply simp
  apply(case_tac "Suc 0 < length (fst (schedule_order conf ! j))")
   prefer 2
   apply(simp add: v1)[1]
  apply(case_tac "schedule (locals_' x ! j) < length (fst (schedule_order conf ! j)) - Suc 0")
  prefer 2
   apply(simp add: v2)[2]
  by(simp add: v3)

lemma execute_service_partition_schedule_vcpu_if:
  "j < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> IF evnt (\<acute>locals ! j) = Get_System_Time THEN LanguageCon.com.Call (Get_System_Time, j)
                 ELSE IF evnt (\<acute>locals ! j) = Get_Partition_Time THEN LanguageCon.com.Call (Get_Partition_Time, j) FI
                 FI sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) = Scheduler \<and>
                          schedule (\<acute>locals ! j) = ptwid \<and>
                          fst (schedule_order conf ! j) \<noteq> [] \<and>
                          (\<forall>m<length (fst (schedule_order conf ! j)).
                              \<forall>n<length (fst (schedule_order conf ! j)).
                                 m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! j) ! m)) < fst (snd (fst (schedule_order conf ! j) ! n))) \<and>
                          schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) \<and>
                          fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) \<le> core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) \<and>
                          (Suc 0 < length (fst (schedule_order conf ! j)) \<and> schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) - Suc 0 \<longrightarrow>
                           core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < fst (snd (fst (schedule_order conf ! j) ! Suc (schedule (\<acute>locals ! j)))))\<rbrace> \<inter>
                         - \<lbrace>evnt (\<acute>locals ! j) = Scheduler\<rbrace>,
                         Rely_part j, Guarantee_part j,
                         \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) = Scheduler \<and>
                         snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) =
                         snd (snd (fst (schedule_order conf ! j) ! (Suc ptwid mod length (fst (schedule_order conf ! j)))))\<rbrace>,UNIV]"
  apply(rule If)
  apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
      apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
  unfolding get_systime_def Let_def
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply auto[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
      apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
  unfolding get_exetime_def Let_def
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply auto[1]
  apply(rule conseqPre)
   apply(rule Skip)
    apply (auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
  by(auto simp add:reflexive_Guarantee_Part)

lemma execute_service_partition_schedule_vcpu:
  "j < Sys_Config.procs conf \<Longrightarrow>
   i < Sys_Config.procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service
                 i sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                        \<lbrace>i = j \<longrightarrow>
                         evnt (\<acute>locals ! j) = Scheduler \<and>
                         schedule (\<acute>locals ! j) = ptwid \<and>
                         fst (schedule_order conf ! j) \<noteq> [] \<and>
                         (\<forall>m<length (fst (schedule_order conf ! j)).
                             \<forall>n<length (fst (schedule_order conf ! j)).
                                m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! j) ! m)) < fst (snd (fst (schedule_order conf ! j) ! n))) \<and>
                         schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) \<and>
                         fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) \<le> core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) \<and>
                         (Suc 0 < length (fst (schedule_order conf ! j)) \<and> schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) - Suc 0 \<longrightarrow>
                          core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < fst (snd (fst (schedule_order conf ! j) ! Suc (schedule(\<acute>locals ! j)))))\<rbrace>,
                        Rely_part i, Guarantee_part i, \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                        \<lbrace>i = j \<longrightarrow>
                         evnt (\<acute>locals ! j) = Scheduler \<and>
                         snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) =
                         snd (snd (fst (schedule_order conf ! j) ! (Suc ptwid mod length (fst (schedule_order conf ! j)))))\<rbrace>,UNIV]"
  unfolding execute_service_def Let_def
  apply(cases "i = j")
  apply auto
   apply(rule If)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(rule Call)
       apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
      apply(auto simp add:reflexive_Guarantee_Part)[1]
     apply(auto simp add: body)[2]
    apply(auto intro:conseqPrePost[OF x1])[1]
   apply(auto intro:conseqPrePost[OF execute_service_partition_schedule_vcpu_if])[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
   apply(auto intro:c2)[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
   apply(auto intro:c3)[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
   apply(auto intro:c4)[1]
   apply(rule conseqPre)
    apply(rule Skip)
     apply(auto simp add:Sta_def Rely_part_def Rely_partition_schedule_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
  by auto

lemma partition_schedule_next_vcpu_parallel:
  "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub>
    (COBEGIN SCHEME [0 \<le> i < procs conf]
      (execute_service i,
          \<lbrace>(procs conf = length \<acute>locals)\<rbrace> \<inter> \<lbrace>(j < procs conf)\<rbrace> \<inter>
          \<lbrace>(i = j) \<longrightarrow>
          ((evnt (\<acute>locals ! j) = Scheduler) \<and>
          (schedule (\<acute>locals ! j) = ptwid) \<and>
          (length(fst((schedule_order conf)!j)) > 0) \<and>
          (\<forall>m < length(fst((schedule_order conf)!j)). \<forall>n < length(fst((schedule_order conf)!j)).
            m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!j))!m)) < fst(snd((fst((schedule_order conf)!j))!n))) \<and>
          (schedule (\<acute>locals!j) < length(fst((schedule_order conf)!j))) \<and>
          (core_timer (\<acute>locals!j) mod snd((schedule_order conf)!j) \<ge> fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j))))) \<and>
          (length(fst((schedule_order conf)!j)) > Suc 0 \<and> schedule (\<acute>locals ! j) < length(fst((schedule_order conf)!j)) - Suc 0 \<longrightarrow> 
            core_timer (\<acute>locals!j) mod snd((schedule_order conf)!j) < fst(snd((fst((schedule_order conf)!j))!(Suc (schedule (\<acute>locals!j)))))))\<rbrace>,
      Rely_part i, Guarantee_part i,
      \<lbrace>(procs conf = length \<acute>locals)\<rbrace> \<inter> \<lbrace>(j < procs conf)\<rbrace> \<inter>
      \<lbrace>(i = j) \<longrightarrow>
        ((evnt (\<acute>locals ! j) = Scheduler) \<and>
        snd(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))) = snd(snd((fst((schedule_order conf)!j))!((Suc ptwid) mod (length(fst((schedule_order conf)!j)))))))\<rbrace>,UNIV)
    COEND)
    SAT [\<lbrace>(procs conf = length \<acute>locals)\<rbrace> \<inter>
            \<lbrace>(j < procs conf) \<and>
            (evnt (\<acute>locals ! j) = Scheduler) \<and>
            (schedule (\<acute>locals ! j) = ptwid) \<and>
            (length(fst((schedule_order conf)!j)) > 0) \<and>
            (\<forall>m < length(fst((schedule_order conf)!j)). \<forall>n < length(fst((schedule_order conf)!j)).
              m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!j))!m)) < fst(snd((fst((schedule_order conf)!j))!n))) \<and>
            (schedule (\<acute>locals!j) < length(fst((schedule_order conf)!j))) \<and>
            (core_timer (\<acute>locals!j) mod snd((schedule_order conf)!j) \<ge> fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j))))) \<and>
            (length(fst((schedule_order conf)!j)) > Suc 0 \<and> schedule (\<acute>locals ! j) < length(fst((schedule_order conf)!j)) - Suc 0 \<longrightarrow> 
              core_timer (\<acute>locals!j) mod snd((schedule_order conf)!j) < fst(snd((fst((schedule_order conf)!j))!(Suc (schedule (\<acute>locals!j))))))\<rbrace>,
        Id, {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1},
        \<lbrace>(procs conf = length \<acute>locals)\<rbrace> \<inter>
        \<lbrace>(j < procs conf) \<and>
          (evnt (\<acute>locals ! j) = Scheduler) \<and>
          snd(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))) = snd(snd((fst((schedule_order conf)!j))!((Suc ptwid) mod (length(fst((schedule_order conf)!j))))))\<rbrace>,UNIV]"
  apply(subgoal_tac "procs conf > 0")
   apply(rule Parallel)
        apply(auto simp add:Id_def Rely_def Guar_def)[1]
         apply(simp add:Rely_part_def Rely_partition_schedule_def)[1]
        apply(simp add:Guar_Rely_Send_ReceiveQ)[1]
       apply(simp add:Guar_def)[1]
       apply(auto simp add:Guarantee_part_def Guarantee_partition_schedule_def)[1]
      apply(auto simp add:Pre_def)[1]
     apply(auto simp add:Post_def)[1]
    apply(auto simp add:Abr_def)[1]
   apply(auto simp add:Pre_def Rely_def Com_def Guar_def Post_def Abr_def)[1]
    apply(auto intro:conseqPrePost[OF execute_service_partition_schedule_vcpu])[1]
   apply(auto intro:c5)
  by(auto intro:n_n)

end