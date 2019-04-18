theory HealthMonitoring
  imports "../ArincMultiCoreState"
begin

definition Rely_health_monitoring
  where "Rely_health_monitoring i x1 y1 \<equiv>
    length (locals_' x1) = length (locals_' y1) \<and>
    (locals_' x1)!i = (locals_' y1)!i \<and>
    a_hmlog_aux ((locals_' x1)!i) = a_hmlog_aux ((locals_' y1)!i) \<and>
    r_hmlog_aux ((locals_' x1)!i) = r_hmlog_aux ((locals_' y1)!i) \<and>
    (logs_mutex (hmlogs_' x1) = i+1 \<or> logs_mutex (hmlogs_' y1) = i+1 \<longrightarrow>
        logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and>
        (\<forall>j\<noteq>i. a_hmlog_aux ((locals_' x1)!j) = a_hmlog_aux ((locals_' y1)!j) \<and>
               r_hmlog_aux ((locals_' x1)!j) = r_hmlog_aux ((locals_' y1)!j))) \<and>
    (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
        (\<exists>j<procs conf.
            part_type (the (partition_conf conf (current j (schedule ((locals_' x1)!j))))) = SYSTEM_PARTITION \<and>
            evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
            logs_mutex (hmlogs_' x1) = j+1 \<and>
            (a_hmlog_aux ((locals_' x1)!j) \<noteq> a_hmlog_aux ((locals_' y1)!j) \<or>
             r_hmlog_aux ((locals_' x1)!j) \<noteq> r_hmlog_aux ((locals_' y1)!j)) \<and>
            (a_hmlog_aux ((locals_' x1)!j) \<noteq> a_hmlog_aux ((locals_' y1)!j) \<longrightarrow>
                (\<exists>hm. logs (hmlogs_' x1) + {#hm#} = logs (hmlogs_' y1) \<and>
                      evnt ((locals_' x1)!j) = Raise_Hm_Event \<and>
                      eve ((locals_' x1)!j) = eve ((locals_' y1)!j) \<and>
                      hm_pid hm = current j (schedule ((locals_' x1)!j)) \<and>
                      timestamp hm = timer_' x1 \<and>
                      hme hm = eve ((locals_' x1)!j) \<and>
                      hac hm = hm_action (the (hm_conf_action conf (eve ((locals_' x1)!j))
                                                              (part_type (the (partition_conf conf (current j (schedule ((locals_' x1)!j)))))))) \<and>
                      a_hmlog_aux ((locals_' y1)!j) = a_hmlog_aux ((locals_' x1)!j) + {#hm#} \<and>
                      r_hmlog_aux ((locals_' x1)!j) = r_hmlog_aux ((locals_' y1)!j))) \<and>
            (r_hmlog_aux ((locals_' x1)!j) \<noteq> r_hmlog_aux ((locals_' y1)!j) \<longrightarrow>
                (\<exists>hm. logs (hmlogs_' x1) = logs (hmlogs_' y1) + {#hm#} \<and>
                      evnt ((locals_' x1)!j) = Read_Hm_Event \<and>
                      ret_hmlog ((locals_' y1)!j) = hm \<and>
                      a_hmlog_aux ((locals_' x1)!j) = a_hmlog_aux ((locals_' y1)!j) \<and>
                      r_hmlog_aux ((locals_' y1)!j) = r_hmlog_aux ((locals_' x1)!j) + {#hm#})) \<and>
            (\<forall>k\<noteq>j. a_hmlog_aux ((locals_' x1)!k) = a_hmlog_aux ((locals_' y1)!k) \<and>
                   r_hmlog_aux ((locals_' x1)!k) = r_hmlog_aux ((locals_' y1)!k)))) \<and>
    (logs (hmlogs_' x1) = logs (hmlogs_' y1) \<longrightarrow>
        (\<forall>j\<noteq>i. a_hmlog_aux ((locals_' x1)!j) = a_hmlog_aux ((locals_' y1)!j) \<and>
               r_hmlog_aux ((locals_' x1)!j) = r_hmlog_aux ((locals_' y1)!j))) \<and>
    (logs_mutex (hmlogs_' x1) \<noteq> i+1 \<longrightarrow>
        logs_mutex (hmlogs_' y1) \<noteq> i+1)"

definition Guarantee_health_monitoring
  where "Guarantee_health_monitoring i x1 y1 \<equiv>
    length (locals_' x1) = length (locals_' y1) \<and>
    evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
    (\<forall>j\<noteq>i. (locals_' x1)!j = (locals_' y1)!j) \<and>
    (\<forall>j\<noteq>i. (a_hmlog_aux ((locals_' x1)!j) = a_hmlog_aux ((locals_' y1)!j) \<and>
            r_hmlog_aux ((locals_' x1)!j) = r_hmlog_aux ((locals_' y1)!j))) \<and>
    (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
        (logs_mutex (hmlogs_' x1) = i+1 \<and>
         part_type (the (partition_conf conf (current i (schedule ((locals_' x1)!i))))) = SYSTEM_PARTITION \<and>
         (a_hmlog_aux ((locals_' x1)!i) \<noteq> a_hmlog_aux ((locals_' y1)!i) \<or>
          r_hmlog_aux ((locals_' x1)!i) \<noteq> r_hmlog_aux ((locals_' y1)!i)) \<and>
         (a_hmlog_aux ((locals_' x1)!i) \<noteq> a_hmlog_aux ((locals_' y1)!i) \<longrightarrow>
            (\<exists>hm. logs (hmlogs_' x1) + {#hm#} = logs (hmlogs_' y1) \<and>
                  evnt ((locals_' x1)!i) = Raise_Hm_Event \<and>
                  size (logs (hmlogs_' x1)) \<noteq> noele (hmlogs_' x1) \<and>
                  eve ((locals_' x1)!i) = eve ((locals_' y1)!i) \<and>
                  hm_pid hm = current i (schedule ((locals_' x1)!i)) \<and>
                  timestamp hm = timer_' x1 \<and>
                  hme hm = eve ((locals_' x1)!i) \<and>
                  hac hm = hm_action (the (hm_conf_action conf (eve ((locals_' x1)!i))
                                                          (part_type (the (partition_conf conf (current i (schedule ((locals_' x1)!i)))))))) \<and>
                  a_hmlog_aux ((locals_' y1)!i) = a_hmlog_aux ((locals_' x1)!i) + {#hm#} \<and>
                  r_hmlog_aux ((locals_' x1)!i) = r_hmlog_aux ((locals_' y1)!i))) \<and>
         (r_hmlog_aux ((locals_' x1)!i) \<noteq> r_hmlog_aux ((locals_' y1)!i) \<longrightarrow>
            (\<exists>hm. logs (hmlogs_' x1) = logs (hmlogs_' y1) + {#hm#} \<and>
                  evnt ((locals_' x1)!i) = Read_Hm_Event \<and>
                  size (logs (hmlogs_' x1)) \<noteq> 0 \<and>
                  ret_hmlog ((locals_' y1)!i) = hm \<and>
                  a_hmlog_aux ((locals_' x1)!i) = a_hmlog_aux ((locals_' y1)!i) \<and>
                  r_hmlog_aux ((locals_' y1)!i) = r_hmlog_aux ((locals_' x1)!i) + {#hm#})))) \<and>
    (logs (hmlogs_' x1) = logs (hmlogs_' y1) \<longrightarrow>
          (a_hmlog_aux ((locals_' x1)!i) = a_hmlog_aux ((locals_' y1)!i) \<and>
          r_hmlog_aux ((locals_' x1)!i) = r_hmlog_aux ((locals_' y1)!i))) \<and>
    (logs_mutex (hmlogs_' x1) \<noteq> logs_mutex (hmlogs_' y1) \<longrightarrow>
        (logs_mutex (hmlogs_' x1) = 0 \<and> logs_mutex (hmlogs_' y1) = i+1) \<or>
        (logs_mutex (hmlogs_' x1) = i+1 \<and> logs_mutex (hmlogs_' y1) = 0))"

definition Rely_part
  where "Rely_part i \<equiv>
    {(x,y). (\<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> Rely_health_monitoring i x1 y1) \<or>
            (x = y)}"

definition Guarantee_part
  where "Guarantee_part i \<equiv>
    {(x,y).
      (\<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and>
      (evnt ((locals_' x1)!i) = Raise_Hm_Event \<longrightarrow> Guarantee_health_monitoring i x1 y1) \<and>
      (evnt ((locals_' x1)!i) = Read_Hm_Event \<longrightarrow> Guarantee_health_monitoring i x1 y1) \<and>
      (evnt ((locals_' x1)!i) = Ctrl_Hm_Event \<longrightarrow> Guarantee_health_monitoring i x1 y1) \<and>
      ((evnt ((locals_' x1)!i) \<noteq> Raise_Hm_Event \<and> evnt ((locals_' x1)!i) \<noteq> Read_Hm_Event \<and> evnt ((locals_' x1)!i) \<noteq> Ctrl_Hm_Event) \<longrightarrow> x1 = y1))
    }"

lemma h1:
  "i < Sys_Config.procs conf \<Longrightarrow>
   x < Sys_Config.procs conf \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   n = Sys_Config.procs conf \<Longrightarrow>
   a = Normal x1 \<Longrightarrow>
   b = Normal y1 \<Longrightarrow>       
   Guarantee_health_monitoring x x1 y1 \<Longrightarrow>
   x1 \<noteq> y1 \<Longrightarrow>
   evnt ((locals_' x1) ! x) = Raise_Hm_Event \<Longrightarrow> 
   Rely_health_monitoring i x1 y1"
  unfolding Guarantee_health_monitoring_def Rely_health_monitoring_def
  apply clarify
  apply(rule conjI)
   apply simp
  apply(rule conjI)
   apply simp
  apply(rule conjI)
   apply simp
  apply(rule conjI)
   apply (metis Suc_eq_plus1 add.commute add_left_cancel nat.simps(3))
  apply(rule conjI)
   apply blast
  apply(rule conjI)
   apply (metis (no_types))
  by (metis (full_types) Suc_eq_plus1 nat.inject nat.simps(3))

lemma h2:
  "i < Sys_Config.procs conf \<Longrightarrow>
   x < Sys_Config.procs conf \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   n = Sys_Config.procs conf \<Longrightarrow>
   a = Normal x1 \<Longrightarrow>
   b = Normal y1 \<Longrightarrow>       
   Guarantee_health_monitoring x x1 y1 \<Longrightarrow>
   x1 \<noteq> y1 \<Longrightarrow>
   evnt ((locals_' x1) ! x) = Read_Hm_Event \<Longrightarrow> 
   Rely_health_monitoring i x1 y1"
  unfolding Guarantee_health_monitoring_def Rely_health_monitoring_def
  apply clarify
  apply(rule conjI)
   apply simp
  apply(rule conjI)
   apply simp
  apply(rule conjI)
   apply simp
  apply(rule conjI)
   apply (metis Suc_eq_plus1 add.commute add_left_cancel nat.simps(3))
  apply(rule conjI)
   apply blast
  apply(rule conjI)
   apply force
  by (metis Suc_eq_plus1 add.commute add_left_cancel nat.simps(3))

lemma h3:
  "i < Sys_Config.procs conf \<Longrightarrow>
   x < Sys_Config.procs conf \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   n = Sys_Config.procs conf \<Longrightarrow>
   a = Normal x1 \<Longrightarrow>
   b = Normal y1 \<Longrightarrow>       
   Guarantee_health_monitoring x x1 y1 \<Longrightarrow>
   x1 \<noteq> y1 \<Longrightarrow>
   evnt ((locals_' x1) ! x) = Ctrl_Hm_Event \<Longrightarrow> 
   Rely_health_monitoring i x1 y1"
  unfolding Guarantee_health_monitoring_def Rely_health_monitoring_def
  apply clarify
  apply(rule conjI)
   apply simp
  apply(rule conjI)
   apply simp
  apply(rule conjI)
   apply simp
  apply(rule conjI)
   apply (metis Suc_eq_plus1 add.commute add_left_cancel nat.simps(3))
  apply(rule conjI)
   apply blast
  apply(rule conjI)
   apply (metis (no_types))
  by (metis Suc_eq_plus1 add.commute add_left_cancel nat.simps(3))

lemma Guar_Imp_Rely:
  "i < n \<Longrightarrow>
   x < n \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   procs conf = n \<Longrightarrow>
   (a, b) \<in> Guarantee_part x \<Longrightarrow> 
   (a, b) \<in> Rely_part i"
  unfolding Guarantee_part_def Rely_part_def
  apply simp
  by(metis h1 h2 h3)

definition write_hm_log :: "nat \<Rightarrow> (vars_eve,(Evnt\<times>nat),Faults,Events) com"
  where "write_hm_log i \<equiv>
  let p_cur = the o partition_conf conf o current i o schedule in
    IF \<not> (part_type (p_cur (\<acute>locals!i)) = SYSTEM_PARTITION) THEN
      \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
    ELSE
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
          (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
          (IF\<^sub>s (size (logs \<acute>hmlogs) = (noele \<acute>hmlogs)) THEN
              \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
           ELSE
              \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := (logs \<acute>hmlogs) +
                                          {#\<lparr>hm_pid = current i (schedule (\<acute>locals!i)),
                                            timestamp = \<acute>timer,
                                            hme = (eve (\<acute>locals!i)),
                                            hac = hm_action (the (hm_conf_action conf (eve (\<acute>locals!i)) (part_type (p_cur (\<acute>locals!i)))))\<rparr>#}\<rparr>;;\<^sub>s
              \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>a_hmlog_aux := (a_hmlog_aux (\<acute>locals!i)) +
                                                                {#\<lparr>hm_pid = current i (schedule (\<acute>locals!i)),
                                                                  timestamp = \<acute>timer,
                                                                  hme = (eve (\<acute>locals!i)),
                                                                  hac = hm_action (the (hm_conf_action conf (eve (\<acute>locals!i)) (part_type (p_cur (\<acute>locals!i)))))\<rparr>#},
                                                 ret_n := 1\<rparr>];;\<^sub>s
              \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0
          FI))
    FI"

definition read_hm_log :: "nat \<Rightarrow> (vars_eve,(Evnt\<times>nat),Faults,Events) com"
  where "read_hm_log i \<equiv>
  let p_cur = the o partition_conf conf o current i o schedule in
    IF \<not> (part_type (p_cur (\<acute>locals!i)) = SYSTEM_PARTITION) THEN
      \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
    ELSE
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
        (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
        (IF\<^sub>s (size (logs \<acute>hmlogs) = 0) THEN
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
        ELSE
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_hmlog := (SOME m. m \<in># (logs \<acute>hmlogs))\<rparr>];;\<^sub>s
          \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := (logs \<acute>hmlogs) - {#ret_hmlog(\<acute>locals!i)#}\<rparr>;;\<^sub>s
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>r_hmlog_aux := (r_hmlog_aux (\<acute>locals!i)) +
                                                             {#ret_hmlog (\<acute>locals!i)#},
                                              ret_n := 1\<rparr>];;\<^sub>s
          \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0
        FI))
    FI"

definition ctrl_hm_log :: "nat \<Rightarrow> (vars_eve,(Evnt\<times>nat),Faults,Events) com"
  where "ctrl_hm_log i \<equiv>
  let p_cur = the o partition_conf conf o current i o schedule in
    IF \<not> (part_type (p_cur (\<acute>locals!i)) = SYSTEM_PARTITION) THEN
      \<acute>locals :==\<^sub>E\<^sub>V \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
    ELSE
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
          (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
      (AWAIT True
          (\<acute>locals :==\<^sub>s \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := size (logs \<acute>hmlogs)\<rparr>)];;\<^sub>s
          \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0))
    FI"

primrec events :: "Evnt \<Rightarrow> nat \<Rightarrow> (vars_eve,(Evnt\<times>nat),Faults,Events) com"
  where "events Raise_Hm_Event m = (write_hm_log m)" |
        "events Read_Hm_Event m = (read_hm_log m)" |
        "events Ctrl_Hm_Event m = (ctrl_hm_log m)"

definition execute_service :: "nat \<Rightarrow> (vars_eve,(Evnt\<times>nat),Faults,Events) com"
  where "execute_service i \<equiv> 
    IF evnt (\<acute>locals!i) = Raise_Hm_Event THEN
        Call (Raise_Hm_Event,i)
        ELSE IF evnt (\<acute>locals!i) = Read_Hm_Event THEN
            Call (Read_Hm_Event,i)
            ELSE IF evnt (\<acute>locals!i) = Ctrl_Hm_Event THEN
                Call (Ctrl_Hm_Event,i)
            FI
        FI
    FI"  

definition \<Gamma>:: "(Evnt\<times>nat) \<Rightarrow> ((vars_eve,(Evnt\<times>nat),Faults,Events) com) option"
  where "\<Gamma> \<equiv> (\<lambda>(s,m). if (m<procs conf) then Some (events s m) else None)"

named_theorems body

lemma body_write_hm_log[body]: "i < procs conf \<Longrightarrow>  \<Gamma> (Raise_Hm_Event,i) = Some (write_hm_log i)"
  unfolding \<Gamma>_def by auto

lemma body_read_hm_log[body]: "i < procs conf \<Longrightarrow>  \<Gamma> (Read_Hm_Event,i) = Some (read_hm_log i)"
  unfolding \<Gamma>_def by auto

lemma body_ctrl_hm_log[body]: "i < procs conf \<Longrightarrow>  \<Gamma> (Ctrl_Hm_Event,i) = Some (ctrl_hm_log i)"
  unfolding \<Gamma>_def by auto

lemma reflexive_Guarantee_Part:
  "(Normal s, Normal s) \<in> Guarantee_part i"
  unfolding Guarantee_part_def Guarantee_health_monitoring_def
  by auto

definition hmlogmultiset :: "('a \<Rightarrow> hmlog multiset) \<Rightarrow> 'a list \<Rightarrow> hmlog multiset"
  where "hmlogmultiset aux ls \<equiv>
        fold (\<lambda>h hs. hs + h) [(aux i). i <- ls] {#}"

lemma union_fold: 
  "fold (\<lambda>m ms. ms + m) ((l::'a multiset)#ls) s = (l::'a multiset) + (fold (\<lambda>m ms. ms + m) ls s)"
  sorry

lemma concat_fold1:
  "fold (\<lambda>m ms. ms + m) ((l1::'a multiset list)@l2) s = fold (\<lambda>m ms. ms + m) l1 {#} + fold (\<lambda>m ms. ms + m) l2 s"
proof (induct l1)
  case Nil thus ?case by auto
next
  case (Cons l l1)
  thus ?case
    by (metis (full_types) append_Cons union_commute union_fold union_lcomm)
qed

lemma aux_list:
 assumes a0: "i < length ls" and
         a1: "length ls - (i + 1) = k"
 shows "\<exists>ls1 ls2. ls = ls1@[ls!i]@ls2 \<and> length ls1 = i \<and> length ls2 = length ls - i - 1"
using a0 a1  
proof (induct k arbitrary: ls i)
 case 0 thus ?case using take_Suc_conv_app_nth by force
next
 case (Suc k)      
  then obtain i' where i': "i'=Suc i \<and> i' < length ls"
    using Suc by (metis Suc_eq_plus1 Suc_lessI diff_self_eq_0 less_nat_zero_code zero_less_Suc)
  moreover then have "length ls - (i' + 1) = k"
    using Suc(3) by auto
  ultimately obtain ls1 ls2 where "ls = ls1 @ [ls ! i'] @ ls2 \<and> length ls1 = i' \<and> length ls2 = length ls - i' - 1"  
    using Suc(1) by fastforce    
  moreover then obtain ls1' where "ls1 = ls1'@[ls!i]"
    using i' Suc(2) by (metis append_eq_conv_conj hd_drop_conv_nth take_hd_drop) 
  ultimately have "ls = ls1'@[ls!i]@([ls!i']@ls2) \<and> length ls1' = i \<and> 
                   length ([ls!i']@ls2) = length ls - i - 1" using i' by auto
  thus ?case by fastforce
qed

lemma eq_ls1_ls2:
  assumes a0: "i < length (ls::'a multiset list)" and
          a1: "length ls = length ls'" and
          a2: "\<forall>i' < length ls. i' \<noteq> i \<longrightarrow> ls!i' = ls'!i'"
  shows "\<exists>ls1 ls2. ls = ls1@[ls!i]@ls2 \<and> ls' = ls1@[ls'!i]@ ls2 \<and> 
                   length ls1 = i \<and> length ls2 = length ls - i - 1"
proof -
obtain ls1 ls2 where 
  ls1: "ls = ls1@[ls!i]@ls2 \<and> length ls1 = i \<and> length ls2 = length ls - i - 1" 
  using a0 aux_list by metis
  also obtain ls1' ls2' where
  ls1': "ls' = ls1'@[ls'!i]@ ls2' \<and> length ls1' = i \<and> length ls2' = length ls' - i - 1"
    using a0 a1 aux_list by metis
  ultimately have "ls1=ls1' \<and> ls2=ls2'"
  proof-
    have ls1_eq_len: "length ls1 = length ls1'"
      using a0 a1 ls1 ls1' by auto
    have ls2_eq_len: "length ls2 = length ls2'"
      using a0 a1 ls1 ls1' by auto 
    have i_less_ls: "\<forall>i' < i. i'< length ls" using a0 by auto
    have "ls1=ls1'"
    proof -
      have "\<forall>i'<i. ls1!i' = ls1'!i'" using ls1 ls1' i_less_ls a2
        by (metis cancel_comm_monoid_add_class.diff_cancel not_less0 nth_append zero_less_diff)  
      thus ?thesis using ls1_eq_len ls1 by (simp add: nth_equalityI)
    qed
    also have "ls2 = ls2'"
    proof -
      have "\<forall>i' < length ls - i - 1. ls2!i' = ls!(i+i'+1)"
        using ls1 by (metis Suc_eq_plus1 add_Suc_right append_Cons append_Nil nth_Cons_Suc nth_append_length_plus)
      also have "\<forall>i' < length ls - i - 1. ls2'!i' = ls'!(i+i'+1)" 
        using ls1' by (metis Suc_eq_plus1 add_Suc_right append_Cons append_Nil nth_Cons_Suc nth_append_length_plus)
      ultimately have "\<forall>i'<length ls - i - 1. ls2!i' = ls2'!i'" using a1 a2
        by auto 
      thus ?thesis using ls2_eq_len ls1' ls1 by (simp add: nth_equalityI)
    qed
    ultimately show ?thesis by auto
  qed
  thus ?thesis using ls1 ls1' by fastforce
qed

lemma add_hmlog:
 assumes a0: "i < length ls" and
         a1: "length ls = length ls'" and
         a2: "\<forall>j. j \<noteq> i \<longrightarrow> aux_hm (ls ! j) = aux_hm (ls' ! j)" and
         a3: "aux_hm (ls' ! i) = aux_hm (ls ! i) + hm" 
 shows
    "hmlogmultiset aux_hm ls' = hmlogmultiset aux_hm ls + hm"
  unfolding hmlogmultiset_def
proof-
  let ?ls = "(map (\<lambda>i. aux_hm i) ls)"
  let ?ls' = "(map (\<lambda>i. aux_hm i) ls')"
  have a0: "i < length ?ls"
    using a0 by auto
  have a1: "length ?ls = length ?ls'"
    using a1 by auto
  have a2: "\<forall>j < length ?ls. j \<noteq> i \<longrightarrow> ?ls ! j = ?ls' ! j"
    using a0 a1 a2 by auto
  obtain ls1 ls2 where
   ls: "?ls = ls1@(?ls!i#ls2) \<and>
        ?ls' = ls1@(?ls'!i#ls2) \<and> 
        length ls1 = i \<and>
        length ls2 = length ?ls - i - 1"
    using eq_ls1_ls2[OF a0 a1 a2] by auto
  have ls_eq: "(fold (\<lambda>m ms. ms + m) ?ls {#}) = fold (\<lambda>m ms. ms + m) ls1 {#} + ?ls!i + fold (\<lambda>m ms. ms + m) ls2 {#}" and
       ls'_eq: "(fold (\<lambda>m ms. ms + m) ?ls' {#}) = fold (\<lambda>m ms. ms + m) ls1 {#} + ?ls'!i + fold (\<lambda>m ms. ms + m) ls2 {#}"
    by (metis ls concat_fold1 union_fold union_assoc)+
  also have ls_map: "?ls!i = aux_hm (ls!i) \<and> ?ls'!i = aux_hm (ls'!i)"
    using a2 a0 a1 by auto
  ultimately show "fold (\<lambda>m ms. ms + m) ?ls' {#} = fold (\<lambda>m ms. ms + m) ?ls {#} + hm"
    by (simp add: a3)
qed

lemma same_hmlog:
  "(\<forall>i<length ls. (aux (ls'!i)) = (aux (ls!i))) \<and> length ls = length ls' \<Longrightarrow>
  (hmlogmultiset aux ls) = (hmlogmultiset aux ls')"
proof -
  assume a0: "(\<forall>i<length ls. (aux (ls'!i)) = (aux (ls!i))) \<and> length ls = length ls'"
  then have "[(aux i). i <-ls] = [(aux i). i <-ls']"
   by (simp add: nth_Cons' nth_equalityI)
  thus ?thesis unfolding hmlogmultiset_def by auto
qed

definition Invariant
  where "Invariant \<equiv> {s. procs conf = length (locals_' s) \<and>
                         logs (hmlogs_' s) \<subseteq># hmlogmultiset a_hmlog_aux (locals_' s) \<and>
                         logs (hmlogs_' s) \<subseteq># hmlogmultiset r_hmlog_aux (locals_' s)}"

lemma Rely_hmlogmultiset1:
  assumes a0: "i < Sys_Config.procs conf"
      and a1: "procs conf = length (locals_' x)"
      and a2: "logs (hmlogs_' x) \<subseteq># hmlogmultiset a_hmlog_aux (locals_' x)"
      and a3: "(Normal x, Normal y) \<in> Rely_part i"
    shows "logs (hmlogs_' y) \<subseteq># hmlogmultiset a_hmlog_aux (locals_' y)"
proof-
  have rely_hm: "Rely_health_monitoring i x y"
    using a3 unfolding Rely_part_def Rely_health_monitoring_def by fastforce 
  have len: "procs conf = length (locals_' y)"
    using a1 rely_hm unfolding Rely_health_monitoring_def by auto
  {
    assume not_equ: "logs (hmlogs_' x) \<noteq> logs (hmlogs_' y)"
    note b0 = rely_hm[simplified Rely_health_monitoring_def]
    then obtain j where b0:
      "a_hmlog_aux ((locals_' x)!i) = a_hmlog_aux ((locals_' y)!i) \<and>
       r_hmlog_aux ((locals_' x)!i) = r_hmlog_aux ((locals_' y)!i) \<and>
       j<procs conf \<and>
          part_type (the (partition_conf conf (current j (schedule ((locals_' x)!j))))) = SYSTEM_PARTITION \<and>
          evnt ((locals_' x)!j) = evnt ((locals_' y)!j) \<and>
          logs_mutex (hmlogs_' x) = j+1 \<and>
          (a_hmlog_aux ((locals_' x)!j) \<noteq> a_hmlog_aux ((locals_' y)!j) \<or>
           r_hmlog_aux ((locals_' x)!j) \<noteq> r_hmlog_aux ((locals_' y)!j)) \<and>
          (a_hmlog_aux ((locals_' x)!j) \<noteq> a_hmlog_aux ((locals_' y)!j) \<longrightarrow>
              (\<exists>hm. logs (hmlogs_' x) + {#hm#} = logs (hmlogs_' y) \<and>
                    evnt ((locals_' x)!j) = Raise_Hm_Event \<and>
                    eve ((locals_' x)!j) = eve ((locals_' y)!j) \<and>
                    hm_pid hm = current j (schedule ((locals_' x)!j)) \<and>
                    timestamp hm = timer_' x \<and>
                    hme hm = eve ((locals_' x)!j) \<and>
                    hac hm = hm_action (the (hm_conf_action conf (eve ((locals_' x)!j))
                                                            (part_type (the (partition_conf conf (current j (schedule ((locals_' x)!j)))))))) \<and>
                    a_hmlog_aux ((locals_' y)!j) = a_hmlog_aux ((locals_' x)!j) + {#hm#} \<and>
                    r_hmlog_aux ((locals_' x)!j) = r_hmlog_aux ((locals_' y)!j))) \<and>
          (r_hmlog_aux ((locals_' x)!j) \<noteq> r_hmlog_aux ((locals_' y)!j) \<longrightarrow>
              (\<exists>hm. logs (hmlogs_' x) = logs (hmlogs_' y) + {#hm#} \<and>
                    evnt ((locals_' x)!j) = Read_Hm_Event \<and>
                    ret_hmlog ((locals_' y)!j) = hm \<and>
                    a_hmlog_aux ((locals_' x)!j) = a_hmlog_aux ((locals_' y)!j) \<and>
                    r_hmlog_aux ((locals_' y)!j) = r_hmlog_aux ((locals_' x)!j) + {#hm#})) \<and>
          (\<forall>k\<noteq>j. a_hmlog_aux ((locals_' x)!k) = a_hmlog_aux ((locals_' y)!k) \<and>
                 r_hmlog_aux ((locals_' x)!k) = r_hmlog_aux ((locals_' y)!k))"
      using not_equ by auto
    {assume case1: "a_hmlog_aux ((locals_' x)!j) \<noteq> a_hmlog_aux ((locals_' y)!j)"
      obtain hm where obt_case1: "logs (hmlogs_' x) + {#hm#} = logs (hmlogs_' y) \<and>
                                  a_hmlog_aux ((locals_' y)!j) = a_hmlog_aux ((locals_' x)!j) + {#hm#} \<and>
                                  r_hmlog_aux ((locals_' x)!j) = r_hmlog_aux ((locals_' y)!j) \<and>
                                  (\<forall>k\<noteq>j. a_hmlog_aux ((locals_' x)!k) = a_hmlog_aux ((locals_' y)!k) \<and>
                                         r_hmlog_aux ((locals_' x)!k) = r_hmlog_aux ((locals_' y)!k))"
        using b0 case1 by blast
      have "hmlogmultiset a_hmlog_aux (locals_' y) = hmlogmultiset a_hmlog_aux (locals_' x) + {#hm#}"
        unfolding hmlogmultiset_def using b0 obt_case1 a0 a1 len
        proof -
          have f1: "((r_hmlog_aux (locals_' x ! j) \<noteq> r_hmlog_aux (locals_' y ! j) \<longrightarrow> (\<exists>h. logs (hmlogs_' x) = logs (hmlogs_' y) + {#h#} \<and> evnt (locals_' x ! j) = Read_Hm_Event \<and> ret_hmlog (locals_' y ! j) = h \<and> a_hmlog_aux (locals_' x ! j) = a_hmlog_aux (locals_' y ! j) \<and> r_hmlog_aux (locals_' y ! j) = r_hmlog_aux (locals_' x ! j) + {#h#})) \<and> (\<forall>n. n \<noteq> j \<longrightarrow> a_hmlog_aux (locals_' x ! n) = a_hmlog_aux (locals_' y ! n) \<and> r_hmlog_aux (locals_' x ! n) = r_hmlog_aux (locals_' y ! n))) = ((r_hmlog_aux (locals_' x ! j) = r_hmlog_aux (locals_' y ! j) \<or> (\<exists>h. logs (hmlogs_' x) = logs (hmlogs_' y) + {#h#} \<and> evnt (locals_' x ! j) = Read_Hm_Event \<and> ret_hmlog (locals_' y ! j) = h \<and> a_hmlog_aux (locals_' x ! j) = a_hmlog_aux (locals_' y ! j) \<and> r_hmlog_aux (locals_' y ! j) = r_hmlog_aux (locals_' x ! j) + {#h#})) \<and> (\<forall>n. n = j \<or> a_hmlog_aux (locals_' x ! n) = a_hmlog_aux (locals_' y ! n) \<and> r_hmlog_aux (locals_' x ! n) = r_hmlog_aux (locals_' y ! n)))"
            by blast
          have "(a_hmlog_aux (locals_' x ! j) \<noteq> a_hmlog_aux (locals_' y ! j) \<longrightarrow> (\<exists>v0. logs (hmlogs_' x) + {#v0#} = logs (hmlogs_' y) \<and> evnt (locals_' x ! j) = Raise_Hm_Event \<and> eve (locals_' x ! j) = eve (locals_' y ! j) \<and> hm_pid v0 = current j (schedule (locals_' x ! j)) \<and> timestamp v0 = timer_' x \<and> hme v0 = eve (locals_' x ! j) \<and> hac v0 = hm_action (the (hm_conf_action conf (eve (locals_' x ! j)) (part_type (the (partition_conf conf (current j (schedule (locals_' x ! j)))))))) \<and> a_hmlog_aux (locals_' y ! j) = a_hmlog_aux (locals_' x ! j) + {#v0#} \<and> r_hmlog_aux (locals_' x ! j) = r_hmlog_aux (locals_' y ! j))) = (a_hmlog_aux (locals_' x ! j) = a_hmlog_aux (locals_' y ! j) \<or> (\<exists>v0. logs (hmlogs_' x) + {#v0#} = logs (hmlogs_' y) \<and> evnt (locals_' x ! j) = Raise_Hm_Event \<and> eve (locals_' x ! j) = eve (locals_' y ! j) \<and> hm_pid v0 = current j (schedule (locals_' x ! j)) \<and> timestamp v0 = timer_' x \<and> hme v0 = eve (locals_' x ! j) \<and> hac v0 = hm_action (the (hm_conf_action conf (eve (locals_' x ! j)) (part_type (the (partition_conf conf (current j (schedule (locals_' x ! j)))))))) \<and> a_hmlog_aux (locals_' y ! j) = a_hmlog_aux (locals_' x ! j) + {#v0#} \<and> r_hmlog_aux (locals_' x ! j) = r_hmlog_aux (locals_' y ! j)))"
            by auto
          then have f2: "a_hmlog_aux (locals_' x ! i) = a_hmlog_aux (locals_' y ! i) \<and> r_hmlog_aux (locals_' x ! i) = r_hmlog_aux (locals_' y ! i) \<and> j < Sys_Config.procs conf \<and> part_type (the (partition_conf conf (current j (schedule (locals_' x ! j))))) = SYSTEM_PARTITION \<and> evnt (locals_' x ! j) = evnt (locals_' y ! j) \<and> logs_mutex (hmlogs_' x) = j + 1 \<and> (a_hmlog_aux (locals_' x ! j) = a_hmlog_aux (locals_' y ! j) \<or> (\<exists>h. logs (hmlogs_' x) + {#h#} = logs (hmlogs_' y) \<and> evnt (locals_' x ! j) = Raise_Hm_Event \<and> eve (locals_' x ! j) = eve (locals_' y ! j) \<and> hm_pid h = current j (schedule (locals_' x ! j)) \<and> timestamp h = timer_' x \<and> hme h = eve (locals_' x ! j) \<and> hac h = hm_action (the (hm_conf_action conf (eve (locals_' x ! j)) (part_type (the (partition_conf conf (current j (schedule (locals_' x ! j)))))))) \<and> a_hmlog_aux (locals_' y ! j) = a_hmlog_aux (locals_' x ! j) + {#h#} \<and> r_hmlog_aux (locals_' x ! j) = r_hmlog_aux (locals_' y ! j))) \<and> (r_hmlog_aux (locals_' x ! j) = r_hmlog_aux (locals_' y ! j) \<or> (\<exists>h. logs (hmlogs_' x) = logs (hmlogs_' y) + {#h#} \<and> evnt (locals_' x ! j) = Read_Hm_Event \<and> ret_hmlog (locals_' y ! j) = h \<and> a_hmlog_aux (locals_' x ! j) = a_hmlog_aux (locals_' y ! j) \<and> r_hmlog_aux (locals_' y ! j) = r_hmlog_aux (locals_' x ! j) + {#h#})) \<and> (\<forall>n. n = j \<or> a_hmlog_aux (locals_' x ! n) = a_hmlog_aux (locals_' y ! n) \<and> r_hmlog_aux (locals_' x ! n) = r_hmlog_aux (locals_' y ! n))"
            using f1 b0 by force
          have f3: "length (locals_' x) = length (locals_' y)"
            by (metis a1 len)
          have "j < length (locals_' x)"
            using f2 by (metis a1)
          then have ?thesis
            using f3 by (meson add_hmlog obt_case1)
          then show "fold (\<lambda>m ma. ma + m) (map a_hmlog_aux (locals_' y)) {#} = fold (\<lambda>m ma. ma + m) (map a_hmlog_aux (locals_' x)) {#} + {#hm#}"
            by (simp add: hmlogmultiset_def)
        qed
      then have ?thesis using a2 obt_case1
        by (metis add_mset_add_single mset_subset_eq_add_mset_cancel)
    }
    moreover
    {assume case2: "a_hmlog_aux ((locals_' x)!j) = a_hmlog_aux ((locals_' y)!j)"
      obtain hm where obt_case2: "logs (hmlogs_' x) = logs (hmlogs_' y) + {#hm#} \<and>
                                  (\<forall>k. a_hmlog_aux ((locals_' x)!k) = a_hmlog_aux ((locals_' y)!k))"
        using b0 case2 by fastforce
      then have "hmlogmultiset a_hmlog_aux (locals_' y) = hmlogmultiset a_hmlog_aux (locals_' x)"
        using a0 a1 len same_hmlog by metis
      then have ?thesis using a2 obt_case2
        by (metis mset_subset_eq_add_left subset_mset.order.trans) 
    }
    ultimately have ?thesis by blast
  }
  moreover
  {assume equ: "logs (hmlogs_' x) = logs (hmlogs_' y)"
    note b1 = rely_hm[simplified Rely_health_monitoring_def]
    then obtain i where b1:
      "a_hmlog_aux (locals_' x ! i) = a_hmlog_aux (locals_' y ! i) \<and>
       r_hmlog_aux (locals_' x ! i) = r_hmlog_aux (locals_' y ! i) \<and>
       (logs (hmlogs_' x) = logs (hmlogs_' y) \<longrightarrow>
       (\<forall>j. j \<noteq> i \<longrightarrow> a_hmlog_aux (locals_' x ! j) = a_hmlog_aux (locals_' y ! j) \<and> r_hmlog_aux (locals_' x ! j) = r_hmlog_aux (locals_' y ! j)))"
      by auto
    have "hmlogmultiset a_hmlog_aux (locals_' y) = hmlogmultiset r_hmlog_aux (locals_' x)"
      using a0 a1 len b1 equ unfolding hmlogmultiset_def
      
    then have ?thesis using len by auto
  }
  ultimately show ?thesis by auto
qed

lemma sta_event:
  "i < Sys_Config.procs conf \<Longrightarrow>
   LocalRG_HoareDef.Sta \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace> (Rely_part i)"
  unfolding Sta_def Rely_part_def Rely_health_monitoring_def
  by fastforce

lemma sta_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
   LocalRG_HoareDef.Sta Invariant (Rely_part i)"
  unfolding Sta_def Invariant_def
proof clarify
  fix x' y
  assume a0: "i < Sys_Config.procs conf"
     and a1: "procs conf = length (locals_' x')"
     and a2: "logs (hmlogs_' (x'::'a vars_eve_scheme)) = hmlogmultiset a_hmlog_aux (locals_' x') -
                                   hmlogmultiset r_hmlog_aux (locals_' x')"
     and a3: "(Normal x', (y::('a vars_eve_scheme, 'b) xstate)) \<in> Rely_part i"
  then obtain y' where y: "y = Normal y'"
    unfolding Rely_part_def by auto
  have "procs conf = length (locals_' y')"
    using a1 a3 y unfolding Rely_part_def Rely_health_monitoring_def by auto
  moreover have "y' \<in> \<lbrace>logs \<acute>hmlogs = hmlogmultiset a_hmlog_aux \<acute>locals -
                             hmlogmultiset r_hmlog_aux \<acute>locals\<rbrace>"
    using Rely_hmlogmultiset a2 a3 y 
  ultimately show "\<exists>y'. y = Normal y' \<and>
                        y' \<in> \<lbrace>procs conf = length \<acute>locals \<and>
                              logs \<acute>hmlogs = hmlogmultiset a_hmlog_aux \<acute>locals -
                                             hmlogmultiset r_hmlog_aux \<acute>locals\<rbrace>"
    using y by auto
qed

lemma sta_event_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
   LocalRG_HoareDef.Sta (Invariant \<inter> \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace>) (Rely_part i)"
  using sta_event sta_inv
  by(fastforce intro:Sta_intro)

lemma write_correct:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> write_hm_log i sat
  [Invariant  \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_Hm_Event\<rbrace>,
   Rely_part i,
   Guarantee_part i,
   Invariant, UNIV]"
  unfolding write_hm_log_def Let_def
  apply(rule If)
     apply(auto simp add:sta_event_inv)
    apply(auto simp add:reflexive_Guarantee_Part)
  sorry
  

end