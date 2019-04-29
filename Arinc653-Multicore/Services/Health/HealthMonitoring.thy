theory HealthMonitoring
  imports "../ArincMultiCoreState"
begin

definition Rely_health_monitoring
  where "Rely_health_monitoring i x1 y1 \<equiv>
    length (locals_' x1) = length (locals_' y1) \<and>
    (locals_' x1)!i = (locals_' y1)!i \<and>
        a_hmlog_aux ((locals_' x1)!i) = a_hmlog_aux ((locals_' y1)!i) \<and>
        r_hmlog_aux ((locals_' x1)!i) = r_hmlog_aux ((locals_' y1)!i) \<and>
    ((logs_mutex (hmlogs_' x1) = i+1 \<or> logs_mutex (hmlogs_' y1) = i+1) \<longrightarrow>
        logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and>
        logs_mutex (hmlogs_' x1) = logs_mutex (hmlogs_' y1) \<and>
        (\<forall>j\<noteq>i. a_hmlog_aux ((locals_' x1)!j) = a_hmlog_aux ((locals_' y1)!j) \<and>
               r_hmlog_aux ((locals_' x1)!j) = r_hmlog_aux ((locals_' y1)!j))) \<and>
    (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
        (\<exists>j<procs conf.
            part_type (the (partition_conf conf (current j (schedule ((locals_' x1)!j))))) = SYSTEM_PARTITION \<and>
            evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
            (a_hmlog_aux ((locals_' x1)!j) \<noteq> a_hmlog_aux ((locals_' y1)!j) \<or> r_hmlog_aux ((locals_' x1)!j) \<noteq> r_hmlog_aux ((locals_' y1)!j)) \<and>
            (a_hmlog_aux ((locals_' x1)!j) \<noteq> a_hmlog_aux ((locals_' y1)!j) \<longrightarrow>
                (\<exists>hm. logs (hmlogs_' x1) + {#hm#} = logs (hmlogs_' y1) \<and>
                      evnt ((locals_' x1)!j) = Raise_Hm_Event \<and>
                      eve ((locals_' x1)!j) = eve ((locals_' y1)!j) \<and>
                      hm_pid hm = current j (schedule ((locals_' x1)!j)) \<and>
                      timestamp hm = timer_' x1 \<and>
                      hme hm = eve ((locals_' x1)!j) \<and>
                      hac hm = hm_action (the (hm_conf_action conf (eve ((locals_' x1)!j)) (part_type (the (partition_conf conf (current j (schedule ((locals_' x1)!j)))))))) \<and>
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
    (logs_mutex (hmlogs_' x1) \<noteq> i+1 \<longrightarrow> logs_mutex (hmlogs_' y1) \<noteq> i+1)"

definition Guarantee_health_monitoring
  where "Guarantee_health_monitoring i x1 y1 \<equiv>
    length (locals_' x1) = length (locals_' y1) \<and>
    evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
    (\<forall>j\<noteq>i. (locals_' x1)!j = (locals_' y1)!j) \<and>
    (\<forall>j\<noteq>i. (a_hmlog_aux ((locals_' x1)!j) = a_hmlog_aux ((locals_' y1)!j) \<and>
            r_hmlog_aux ((locals_' x1)!j) = r_hmlog_aux ((locals_' y1)!j))) \<and>
    (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
        ((logs_mutex (hmlogs_' x1) = i+1 \<or> logs_mutex (hmlogs_' y1) = i+1) \<and>
         part_type (the (partition_conf conf (current i (schedule ((locals_' x1)!i))))) = SYSTEM_PARTITION \<and>
         (a_hmlog_aux ((locals_' x1)!i) \<noteq> a_hmlog_aux ((locals_' y1)!i) \<or> r_hmlog_aux ((locals_' x1)!i) \<noteq> r_hmlog_aux ((locals_' y1)!i)) \<and>
         (a_hmlog_aux ((locals_' x1)!i) \<noteq> a_hmlog_aux ((locals_' y1)!i) \<longrightarrow>
            (\<exists>hm. logs (hmlogs_' x1) + {#hm#} = logs (hmlogs_' y1) \<and>
                  evnt ((locals_' x1)!i) = Raise_Hm_Event \<and>
                  size (logs (hmlogs_' x1)) \<noteq> noele (hmlogs_' x1) \<and>
                  eve ((locals_' x1)!i) = eve ((locals_' y1)!i) \<and>
                  hm_pid hm = current i (schedule ((locals_' x1)!i)) \<and>
                  timestamp hm = timer_' x1 \<and>
                  hme hm = eve ((locals_' x1)!i) \<and>
                  hac hm = hm_action (the (hm_conf_action conf (eve ((locals_' x1)!i)) (part_type (the (partition_conf conf (current i (schedule ((locals_' x1)!i)))))))) \<and>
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
    {(x,y). (\<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and>
                     Rely_health_monitoring i x1 y1) \<or>
            (x = y)}"
(*
definition Guarantee_part
  where "Guarantee_part i \<equiv>
    {(x,y).
      (\<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and>
      (evnt ((locals_' x1)!i) = Raise_Hm_Event \<longrightarrow> Guarantee_health_monitoring i x1 y1) \<and>
      (evnt ((locals_' x1)!i) = Read_Hm_Event \<longrightarrow> Guarantee_health_monitoring i x1 y1) \<and>
      (evnt ((locals_' x1)!i) = Ctrl_Hm_Event \<longrightarrow> Guarantee_health_monitoring i x1 y1) \<and>
      ((evnt ((locals_' x1)!i) \<noteq> Raise_Hm_Event \<and> evnt ((locals_' x1)!i) \<noteq> Read_Hm_Event \<and> evnt ((locals_' x1)!i) \<noteq> Ctrl_Hm_Event) \<longrightarrow> x1 = y1))
    }"
*)

definition Guarantee_part
  where "Guarantee_part i \<equiv>
    {(x,y).
      (\<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and>
               Guarantee_health_monitoring i x1 y1)
    }"
(*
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
*)
lemma Guar_Imp_Rely:
  "i < n \<Longrightarrow>
   x < n \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   procs conf = n \<Longrightarrow>
   (a, b) \<in> Guarantee_part x \<Longrightarrow> 
   (a, b) \<in> Rely_part i"
  unfolding Guarantee_part_def Rely_part_def Guarantee_health_monitoring_def Rely_health_monitoring_def
  apply clarify
  apply simp
  proof -
    fix x1 :: "'a vars_eve_scheme" and y1 :: "'a vars_eve_scheme"
    assume a1: "logs_mutex (hmlogs_' x1) = Suc i \<and> (Suc i = logs_mutex (hmlogs_' y1) \<longrightarrow> logs (hmlogs_' x1) = logs (hmlogs_' y1) \<longrightarrow> (\<exists>j. j \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! j) = a_hmlog_aux (locals_' y1 ! j) \<longrightarrow> r_hmlog_aux (locals_' x1 ! j) \<noteq> r_hmlog_aux (locals_' y1 ! j)))) \<or> logs_mutex (hmlogs_' y1) = Suc i \<and> (logs_mutex (hmlogs_' x1) = Suc i \<longrightarrow> logs (hmlogs_' x1) = logs (hmlogs_' y1) \<longrightarrow> (\<exists>j. j \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! j) = a_hmlog_aux (locals_' y1 ! j) \<longrightarrow> r_hmlog_aux (locals_' x1 ! j) \<noteq> r_hmlog_aux (locals_' y1 ! j)))) \<or> logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<and> (\<forall>j. evnt (locals_' x1 ! j) = evnt (locals_' y1 ! j) \<longrightarrow> part_type (the (partition_conf conf (current j (schedule (locals_' x1 ! j))))) = SYSTEM_PARTITION \<longrightarrow> j < Sys_Config.procs conf \<longrightarrow> a_hmlog_aux (locals_' x1 ! j) = a_hmlog_aux (locals_' y1 ! j) \<and> r_hmlog_aux (locals_' x1 ! j) = r_hmlog_aux (locals_' y1 ! j) \<or> a_hmlog_aux (locals_' x1 ! j) \<noteq> a_hmlog_aux (locals_' y1 ! j) \<and> (\<forall>hm. a_hmlog_aux (locals_' y1 ! j) = add_mset hm (a_hmlog_aux (locals_' x1 ! j)) \<longrightarrow> hac hm = hm_action (the (hm_conf_action conf (eve (locals_' x1 ! j)) SYSTEM_PARTITION)) \<longrightarrow> hme hm = eve (locals_' x1 ! j) \<longrightarrow> timestamp hm = timer_' x1 \<longrightarrow> hm_pid hm = current j (schedule (locals_' x1 ! j)) \<longrightarrow> eve (locals_' x1 ! j) = eve (locals_' y1 ! j) \<longrightarrow> evnt (locals_' y1 ! j) = Raise_Hm_Event \<longrightarrow> add_mset hm (logs (hmlogs_' x1)) = logs (hmlogs_' y1) \<longrightarrow> r_hmlog_aux (locals_' x1 ! j) \<noteq> r_hmlog_aux (locals_' y1 ! j)) \<or> r_hmlog_aux (locals_' x1 ! j) \<noteq> r_hmlog_aux (locals_' y1 ! j) \<and> (a_hmlog_aux (locals_' x1 ! j) = a_hmlog_aux (locals_' y1 ! j) \<longrightarrow> evnt (locals_' y1 ! j) = Read_Hm_Event \<longrightarrow> logs (hmlogs_' x1) = add_mset (ret_hmlog (locals_' y1 ! j)) (logs (hmlogs_' y1)) \<longrightarrow> r_hmlog_aux (locals_' y1 ! j) \<noteq> add_mset (ret_hmlog (locals_' y1 ! j)) (r_hmlog_aux (locals_' x1 ! j))) \<or> (\<exists>k. k \<noteq> j \<and> (a_hmlog_aux (locals_' x1 ! k) = a_hmlog_aux (locals_' y1 ! k) \<longrightarrow> r_hmlog_aux (locals_' x1 ! k) \<noteq> r_hmlog_aux (locals_' y1 ! k)))) \<or> logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and> (\<exists>j. j \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! j) = a_hmlog_aux (locals_' y1 ! j) \<longrightarrow> r_hmlog_aux (locals_' x1 ! j) \<noteq> r_hmlog_aux (locals_' y1 ! j))) \<or> logs_mutex (hmlogs_' x1) \<noteq> Suc i \<and> logs_mutex (hmlogs_' y1) = Suc i"
    assume a2: "logs_mutex (hmlogs_' x1) \<noteq> logs_mutex (hmlogs_' y1) \<longrightarrow> logs_mutex (hmlogs_' x1) = 0 \<and> logs_mutex (hmlogs_' y1) = Suc x \<or> logs_mutex (hmlogs_' x1) = Suc x \<and> logs_mutex (hmlogs_' y1) = 0"
    assume a3: "x \<noteq> i"
    assume a4: "\<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j"
    assume a5: "logs (hmlogs_' x1) = logs (hmlogs_' y1) \<longrightarrow> a_hmlog_aux (locals_' x1 ! x) = a_hmlog_aux (locals_' y1 ! x) \<and> r_hmlog_aux (locals_' x1 ! x) = r_hmlog_aux (locals_' y1 ! x)"
    assume a6: "x < Sys_Config.procs conf"
    assume a7: "evnt (locals_' x1 ! x) = evnt (locals_' y1 ! x)"
    assume a8: "logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow> (logs_mutex (hmlogs_' x1) = Suc x \<or> logs_mutex (hmlogs_' y1) = Suc x) \<and> part_type (the (partition_conf conf (current x (schedule (locals_' x1 ! x))))) = SYSTEM_PARTITION \<and> (a_hmlog_aux (locals_' x1 ! x) = a_hmlog_aux (locals_' y1 ! x) \<longrightarrow> r_hmlog_aux (locals_' x1 ! x) \<noteq> r_hmlog_aux (locals_' y1 ! x)) \<and> (a_hmlog_aux (locals_' x1 ! x) \<noteq> a_hmlog_aux (locals_' y1 ! x) \<longrightarrow> (\<exists>hm. add_mset hm (logs (hmlogs_' x1)) = logs (hmlogs_' y1) \<and> evnt (locals_' y1 ! x) = Raise_Hm_Event \<and> size (logs (hmlogs_' x1)) \<noteq> noele (hmlogs_' x1) \<and> eve (locals_' x1 ! x) = eve (locals_' y1 ! x) \<and> hm_pid hm = current x (schedule (locals_' x1 ! x)) \<and> timestamp hm = timer_' x1 \<and> hme hm = eve (locals_' x1 ! x) \<and> hac hm = hm_action (the (hm_conf_action conf (eve (locals_' x1 ! x)) (part_type (the (partition_conf conf (current x (schedule (locals_' x1 ! x)))))))) \<and> a_hmlog_aux (locals_' y1 ! x) = add_mset hm (a_hmlog_aux (locals_' x1 ! x)) \<and> r_hmlog_aux (locals_' x1 ! x) = r_hmlog_aux (locals_' y1 ! x))) \<and> (r_hmlog_aux (locals_' x1 ! x) \<noteq> r_hmlog_aux (locals_' y1 ! x) \<longrightarrow> logs (hmlogs_' x1) = add_mset (ret_hmlog (locals_' y1 ! x)) (logs (hmlogs_' y1)) \<and> evnt (locals_' y1 ! x) = Read_Hm_Event \<and> logs (hmlogs_' x1) \<noteq> {#} \<and> a_hmlog_aux (locals_' x1 ! x) = a_hmlog_aux (locals_' y1 ! x) \<and> r_hmlog_aux (locals_' y1 ! x) = add_mset (ret_hmlog (locals_' y1 ! x)) (r_hmlog_aux (locals_' x1 ! x)))"
    have f9: "(Suc i = logs_mutex (hmlogs_' y1) \<and> logs (hmlogs_' x1) = logs (hmlogs_' y1) \<longrightarrow> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<longrightarrow> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)))) = ((Suc i \<noteq> logs_mutex (hmlogs_' y1) \<or> logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1)) \<or> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n))))"
      by blast
    have f10: "(logs_mutex (hmlogs_' x1) = Suc i \<and> logs (hmlogs_' x1) = logs (hmlogs_' y1) \<longrightarrow> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<longrightarrow> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)))) = ((logs_mutex (hmlogs_' x1) \<noteq> Suc i \<or> logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1)) \<or> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n))))"
      by blast
    have "\<forall>n. (evnt (locals_' x1 ! n) = evnt (locals_' y1 ! n) \<and> part_type (the (partition_conf conf (current n (schedule (locals_' x1 ! n))))) = SYSTEM_PARTITION \<and> n < Sys_Config.procs conf \<longrightarrow> a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<and> r_hmlog_aux (locals_' x1 ! n) = r_hmlog_aux (locals_' y1 ! n) \<or> a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<and> (\<forall>h. a_hmlog_aux (locals_' y1 ! n) = add_mset h (a_hmlog_aux (locals_' x1 ! n)) \<and> hac h = hm_action (the (hm_conf_action conf (eve (locals_' x1 ! n)) SYSTEM_PARTITION)) \<and> hme h = eve (locals_' x1 ! n) \<and> timestamp h = timer_' x1 \<and> hm_pid h = current n (schedule (locals_' x1 ! n)) \<and> eve (locals_' x1 ! n) = eve (locals_' y1 ! n) \<and> evnt (locals_' y1 ! n) = Raise_Hm_Event \<and> add_mset h (logs (hmlogs_' x1)) = logs (hmlogs_' y1) \<longrightarrow> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n) \<and> (a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<and> evnt (locals_' y1 ! n) = Read_Hm_Event \<and> logs (hmlogs_' x1) = add_mset (ret_hmlog (locals_' y1 ! n)) (logs (hmlogs_' y1)) \<longrightarrow> r_hmlog_aux (locals_' y1 ! n) \<noteq> add_mset (ret_hmlog (locals_' y1 ! n)) (r_hmlog_aux (locals_' x1 ! n))) \<or> (\<exists>na. na \<noteq> n \<and> (a_hmlog_aux (locals_' x1 ! na) = a_hmlog_aux (locals_' y1 ! na) \<longrightarrow> r_hmlog_aux (locals_' x1 ! na) \<noteq> r_hmlog_aux (locals_' y1 ! na)))) = ((evnt (locals_' x1 ! n) \<noteq> evnt (locals_' y1 ! n) \<or> part_type (the (partition_conf conf (current n (schedule (locals_' x1 ! n))))) \<noteq> SYSTEM_PARTITION \<or> \<not> n < Sys_Config.procs conf) \<or> a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<and> r_hmlog_aux (locals_' x1 ! n) = r_hmlog_aux (locals_' y1 ! n) \<or> a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<and> (\<forall>h. (a_hmlog_aux (locals_' y1 ! n) \<noteq> add_mset h (a_hmlog_aux (locals_' x1 ! n)) \<or> hac h \<noteq> hm_action (the (hm_conf_action conf (eve (locals_' x1 ! n)) SYSTEM_PARTITION)) \<or> hme h \<noteq> eve (locals_' x1 ! n) \<or> timestamp h \<noteq> timer_' x1 \<or> hm_pid h \<noteq> current n (schedule (locals_' x1 ! n)) \<or> eve (locals_' x1 ! n) \<noteq> eve (locals_' y1 ! n) \<or> evnt (locals_' y1 ! n) \<noteq> Raise_Hm_Event \<or> add_mset h (logs (hmlogs_' x1)) \<noteq> logs (hmlogs_' y1)) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n) \<and> ((a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> evnt (locals_' y1 ! n) \<noteq> Read_Hm_Event \<or> logs (hmlogs_' x1) \<noteq> add_mset (ret_hmlog (locals_' y1 ! n)) (logs (hmlogs_' y1))) \<or> r_hmlog_aux (locals_' y1 ! n) \<noteq> add_mset (ret_hmlog (locals_' y1 ! n)) (r_hmlog_aux (locals_' x1 ! n))) \<or> (\<exists>na. na \<noteq> n \<and> (a_hmlog_aux (locals_' x1 ! na) \<noteq> a_hmlog_aux (locals_' y1 ! na) \<or> r_hmlog_aux (locals_' x1 ! na) \<noteq> r_hmlog_aux (locals_' y1 ! na))))"
      by blast
    then have "(logs_mutex (hmlogs_' x1) = Suc i \<and> (Suc i = logs_mutex (hmlogs_' y1) \<and> logs (hmlogs_' x1) = logs (hmlogs_' y1) \<longrightarrow> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<longrightarrow> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)))) \<or> logs_mutex (hmlogs_' y1) = Suc i \<and> (logs_mutex (hmlogs_' x1) = Suc i \<and> logs (hmlogs_' x1) = logs (hmlogs_' y1) \<longrightarrow> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<longrightarrow> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)))) \<or> logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<and> (\<forall>n. evnt (locals_' x1 ! n) = evnt (locals_' y1 ! n) \<and> part_type (the (partition_conf conf (current n (schedule (locals_' x1 ! n))))) = SYSTEM_PARTITION \<and> n < Sys_Config.procs conf \<longrightarrow> a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<and> r_hmlog_aux (locals_' x1 ! n) = r_hmlog_aux (locals_' y1 ! n) \<or> a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<and> (\<forall>h. a_hmlog_aux (locals_' y1 ! n) = add_mset h (a_hmlog_aux (locals_' x1 ! n)) \<and> hac h = hm_action (the (hm_conf_action conf (eve (locals_' x1 ! n)) SYSTEM_PARTITION)) \<and> hme h = eve (locals_' x1 ! n) \<and> timestamp h = timer_' x1 \<and> hm_pid h = current n (schedule (locals_' x1 ! n)) \<and> eve (locals_' x1 ! n) = eve (locals_' y1 ! n) \<and> evnt (locals_' y1 ! n) = Raise_Hm_Event \<and> add_mset h (logs (hmlogs_' x1)) = logs (hmlogs_' y1) \<longrightarrow> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n) \<and> (a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<and> evnt (locals_' y1 ! n) = Read_Hm_Event \<and> logs (hmlogs_' x1) = add_mset (ret_hmlog (locals_' y1 ! n)) (logs (hmlogs_' y1)) \<longrightarrow> r_hmlog_aux (locals_' y1 ! n) \<noteq> add_mset (ret_hmlog (locals_' y1 ! n)) (r_hmlog_aux (locals_' x1 ! n))) \<or> (\<exists>na. na \<noteq> n \<and> (a_hmlog_aux (locals_' x1 ! na) = a_hmlog_aux (locals_' y1 ! na) \<longrightarrow> r_hmlog_aux (locals_' x1 ! na) \<noteq> r_hmlog_aux (locals_' y1 ! na)))) \<or> logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<longrightarrow> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n))) \<or> logs_mutex (hmlogs_' x1) \<noteq> Suc i \<and> logs_mutex (hmlogs_' y1) = Suc i) = (logs_mutex (hmlogs_' x1) = Suc i \<and> ((Suc i \<noteq> logs_mutex (hmlogs_' y1) \<or> logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1)) \<or> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)))) \<or> logs_mutex (hmlogs_' y1) = Suc i \<and> ((logs_mutex (hmlogs_' x1) \<noteq> Suc i \<or> logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1)) \<or> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)))) \<or> logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<and> (\<forall>n. (evnt (locals_' x1 ! n) \<noteq> evnt (locals_' y1 ! n) \<or> part_type (the (partition_conf conf (current n (schedule (locals_' x1 ! n))))) \<noteq> SYSTEM_PARTITION \<or> \<not> n < Sys_Config.procs conf) \<or> a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<and> r_hmlog_aux (locals_' x1 ! n) = r_hmlog_aux (locals_' y1 ! n) \<or> a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<and> (\<forall>h. (a_hmlog_aux (locals_' y1 ! n) \<noteq> add_mset h (a_hmlog_aux (locals_' x1 ! n)) \<or> hac h \<noteq> hm_action (the (hm_conf_action conf (eve (locals_' x1 ! n)) SYSTEM_PARTITION)) \<or> hme h \<noteq> eve (locals_' x1 ! n) \<or> timestamp h \<noteq> timer_' x1 \<or> hm_pid h \<noteq> current n (schedule (locals_' x1 ! n)) \<or> eve (locals_' x1 ! n) \<noteq> eve (locals_' y1 ! n) \<or> evnt (locals_' y1 ! n) \<noteq> Raise_Hm_Event \<or> add_mset h (logs (hmlogs_' x1)) \<noteq> logs (hmlogs_' y1)) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n) \<and> ((a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> evnt (locals_' y1 ! n) \<noteq> Read_Hm_Event \<or> logs (hmlogs_' x1) \<noteq> add_mset (ret_hmlog (locals_' y1 ! n)) (logs (hmlogs_' y1))) \<or> r_hmlog_aux (locals_' y1 ! n) \<noteq> add_mset (ret_hmlog (locals_' y1 ! n)) (r_hmlog_aux (locals_' x1 ! n))) \<or> (\<exists>na. na \<noteq> n \<and> (a_hmlog_aux (locals_' x1 ! na) \<noteq> a_hmlog_aux (locals_' y1 ! na) \<or> r_hmlog_aux (locals_' x1 ! na) \<noteq> r_hmlog_aux (locals_' y1 ! na)))) \<or> logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n))) \<or> logs_mutex (hmlogs_' x1) \<noteq> Suc i \<and> logs_mutex (hmlogs_' y1) = Suc i)"
      using f10 f9 by presburger
    then have f11: "logs_mutex (hmlogs_' x1) = Suc i \<and> ((Suc i \<noteq> logs_mutex (hmlogs_' y1) \<or> logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1)) \<or> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)))) \<or> logs_mutex (hmlogs_' y1) = Suc i \<and> ((logs_mutex (hmlogs_' x1) \<noteq> Suc i \<or> logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1)) \<or> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)))) \<or> logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<and> (\<forall>n. (evnt (locals_' x1 ! n) \<noteq> evnt (locals_' y1 ! n) \<or> part_type (the (partition_conf conf (current n (schedule (locals_' x1 ! n))))) \<noteq> SYSTEM_PARTITION \<or> \<not> n < Sys_Config.procs conf) \<or> a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<and> r_hmlog_aux (locals_' x1 ! n) = r_hmlog_aux (locals_' y1 ! n) \<or> a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<and> (\<forall>h. (a_hmlog_aux (locals_' y1 ! n) \<noteq> add_mset h (a_hmlog_aux (locals_' x1 ! n)) \<or> hac h \<noteq> hm_action (the (hm_conf_action conf (eve (locals_' x1 ! n)) SYSTEM_PARTITION)) \<or> hme h \<noteq> eve (locals_' x1 ! n) \<or> timestamp h \<noteq> timer_' x1 \<or> hm_pid h \<noteq> current n (schedule (locals_' x1 ! n)) \<or> eve (locals_' x1 ! n) \<noteq> eve (locals_' y1 ! n) \<or> evnt (locals_' y1 ! n) \<noteq> Raise_Hm_Event \<or> add_mset h (logs (hmlogs_' x1)) \<noteq> logs (hmlogs_' y1)) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n) \<and> ((a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> evnt (locals_' y1 ! n) \<noteq> Read_Hm_Event \<or> logs (hmlogs_' x1) \<noteq> add_mset (ret_hmlog (locals_' y1 ! n)) (logs (hmlogs_' y1))) \<or> r_hmlog_aux (locals_' y1 ! n) \<noteq> add_mset (ret_hmlog (locals_' y1 ! n)) (r_hmlog_aux (locals_' x1 ! n))) \<or> (\<exists>na. na \<noteq> n \<and> (a_hmlog_aux (locals_' x1 ! na) \<noteq> a_hmlog_aux (locals_' y1 ! na) \<or> r_hmlog_aux (locals_' x1 ! na) \<noteq> r_hmlog_aux (locals_' y1 ! na)))) \<or> logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and> (\<exists>n. n \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n))) \<or> logs_mutex (hmlogs_' x1) \<noteq> Suc i \<and> logs_mutex (hmlogs_' y1) = Suc i"
      using a1 by metis
    obtain nn :: "nat \<Rightarrow> nat" where
      f12: "\<forall>x0. (\<exists>v1. v1 \<noteq> x0 \<and> (a_hmlog_aux (locals_' x1 ! v1) \<noteq> a_hmlog_aux (locals_' y1 ! v1) \<or> r_hmlog_aux (locals_' x1 ! v1) \<noteq> r_hmlog_aux (locals_' y1 ! v1))) = (nn x0 \<noteq> x0 \<and> (a_hmlog_aux (locals_' x1 ! nn x0) \<noteq> a_hmlog_aux (locals_' y1 ! nn x0) \<or> r_hmlog_aux (locals_' x1 ! nn x0) \<noteq> r_hmlog_aux (locals_' y1 ! nn x0)))"
      by moura
    obtain nna :: nat where
      f13: "(\<exists>v0. v0 \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! v0) \<noteq> a_hmlog_aux (locals_' y1 ! v0) \<or> r_hmlog_aux (locals_' x1 ! v0) \<noteq> r_hmlog_aux (locals_' y1 ! v0))) = (nna \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! nna) \<noteq> a_hmlog_aux (locals_' y1 ! nna) \<or> r_hmlog_aux (locals_' x1 ! nna) \<noteq> r_hmlog_aux (locals_' y1 ! nna)))"
      by moura
    have f14: "\<forall>x0 x1a. ((a_hmlog_aux (locals_' y1 ! x1a) \<noteq> add_mset x0 (a_hmlog_aux (locals_' x1 ! x1a)) \<or> hac x0 \<noteq> hm_action (the (hm_conf_action conf (eve (locals_' x1 ! x1a)) SYSTEM_PARTITION)) \<or> hme x0 \<noteq> eve (locals_' x1 ! x1a) \<or> timestamp x0 \<noteq> timer_' x1 \<or> hm_pid x0 \<noteq> current x1a (schedule (locals_' x1 ! x1a)) \<or> eve (locals_' x1 ! x1a) \<noteq> eve (locals_' y1 ! x1a) \<or> evnt (locals_' y1 ! x1a) \<noteq> Raise_Hm_Event \<or> add_mset x0 (logs (hmlogs_' x1)) \<noteq> logs (hmlogs_' y1)) \<or> r_hmlog_aux (locals_' x1 ! x1a) \<noteq> r_hmlog_aux (locals_' y1 ! x1a)) = (a_hmlog_aux (locals_' y1 ! x1a) \<noteq> add_mset x0 (a_hmlog_aux (locals_' x1 ! x1a)) \<or> hac x0 \<noteq> hm_action (the (hm_conf_action conf (eve (locals_' x1 ! x1a)) SYSTEM_PARTITION)) \<or> hme x0 \<noteq> eve (locals_' x1 ! x1a) \<or> timestamp x0 \<noteq> timer_' x1 \<or> hm_pid x0 \<noteq> current x1a (schedule (locals_' x1 ! x1a)) \<or> eve (locals_' x1 ! x1a) \<noteq> eve (locals_' y1 ! x1a) \<or> evnt (locals_' y1 ! x1a) \<noteq> Raise_Hm_Event \<or> add_mset x0 (logs (hmlogs_' x1)) \<noteq> logs (hmlogs_' y1) \<or> r_hmlog_aux (locals_' x1 ! x1a) \<noteq> r_hmlog_aux (locals_' y1 ! x1a))"
      by fastforce
    have f15: "\<forall>x0. ((a_hmlog_aux (locals_' x1 ! x0) \<noteq> a_hmlog_aux (locals_' y1 ! x0) \<or> evnt (locals_' y1 ! x0) \<noteq> Read_Hm_Event \<or> logs (hmlogs_' x1) \<noteq> add_mset (ret_hmlog (locals_' y1 ! x0)) (logs (hmlogs_' y1))) \<or> r_hmlog_aux (locals_' y1 ! x0) \<noteq> add_mset (ret_hmlog (locals_' y1 ! x0)) (r_hmlog_aux (locals_' x1 ! x0))) = (a_hmlog_aux (locals_' x1 ! x0) \<noteq> a_hmlog_aux (locals_' y1 ! x0) \<or> evnt (locals_' y1 ! x0) \<noteq> Read_Hm_Event \<or> logs (hmlogs_' x1) \<noteq> add_mset (ret_hmlog (locals_' y1 ! x0)) (logs (hmlogs_' y1)) \<or> r_hmlog_aux (locals_' y1 ! x0) \<noteq> add_mset (ret_hmlog (locals_' y1 ! x0)) (r_hmlog_aux (locals_' x1 ! x0)))"
      by blast
    have f16: "logs_mutex (hmlogs_' x1) = logs_mutex (hmlogs_' y1) \<or> logs_mutex (hmlogs_' x1) = 0 \<and> logs_mutex (hmlogs_' y1) = Suc x \<or> logs_mutex (hmlogs_' x1) = Suc x \<and> logs_mutex (hmlogs_' y1) = 0"
      using a2 by blast
    have f17: "Suc x \<noteq> Suc i"
      using a3 by (metis old.nat.inject)
    then have f18: "logs_mutex (hmlogs_' x1) = Suc i \<or> logs_mutex (hmlogs_' y1) \<noteq> Suc i"
      using f16 by (metis (full_types) nat.simps(3))
    have f19: "\<forall>n. n = x \<or> locals_' x1 ! n = locals_' y1 ! n"
      using a4 by blast
    have f20: "logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<and> (\<forall>n. evnt (locals_' x1 ! n) \<noteq> evnt (locals_' y1 ! n) \<or> part_type (the (partition_conf conf (current n (schedule (locals_' x1 ! n))))) \<noteq> SYSTEM_PARTITION \<or> \<not> n < Sys_Config.procs conf \<or> a_hmlog_aux (locals_' x1 ! n) = a_hmlog_aux (locals_' y1 ! n) \<and> r_hmlog_aux (locals_' x1 ! n) = r_hmlog_aux (locals_' y1 ! n) \<or> a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<and> (\<forall>h. a_hmlog_aux (locals_' y1 ! n) \<noteq> add_mset h (a_hmlog_aux (locals_' x1 ! n)) \<or> hac h \<noteq> hm_action (the (hm_conf_action conf (eve (locals_' x1 ! n)) SYSTEM_PARTITION)) \<or> hme h \<noteq> eve (locals_' x1 ! n) \<or> timestamp h \<noteq> timer_' x1 \<or> hm_pid h \<noteq> current n (schedule (locals_' x1 ! n)) \<or> eve (locals_' x1 ! n) \<noteq> eve (locals_' y1 ! n) \<or> evnt (locals_' y1 ! n) \<noteq> Raise_Hm_Event \<or> add_mset h (logs (hmlogs_' x1)) \<noteq> logs (hmlogs_' y1) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n)) \<or> r_hmlog_aux (locals_' x1 ! n) \<noteq> r_hmlog_aux (locals_' y1 ! n) \<and> (a_hmlog_aux (locals_' x1 ! n) \<noteq> a_hmlog_aux (locals_' y1 ! n) \<or> evnt (locals_' y1 ! n) \<noteq> Read_Hm_Event \<or> logs (hmlogs_' x1) \<noteq> add_mset (ret_hmlog (locals_' y1 ! n)) (logs (hmlogs_' y1)) \<or> r_hmlog_aux (locals_' y1 ! n) \<noteq> add_mset (ret_hmlog (locals_' y1 ! n)) (r_hmlog_aux (locals_' x1 ! n))) \<or> nn n \<noteq> n \<and> (a_hmlog_aux (locals_' x1 ! nn n) \<noteq> a_hmlog_aux (locals_' y1 ! nn n) \<or> r_hmlog_aux (locals_' x1 ! nn n) \<noteq> r_hmlog_aux (locals_' y1 ! nn n))) \<or> logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and> nna \<noteq> i \<and> (a_hmlog_aux (locals_' x1 ! nna) \<noteq> a_hmlog_aux (locals_' y1 ! nna) \<or> r_hmlog_aux (locals_' x1 ! nna) \<noteq> r_hmlog_aux (locals_' y1 ! nna)) \<or> logs_mutex (hmlogs_' x1) = Suc i"
      using f18 f15 f14 f13 f12 f11 by presburger
    have f21: "logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<or> a_hmlog_aux (locals_' x1 ! x) = a_hmlog_aux (locals_' y1 ! x) \<and> r_hmlog_aux (locals_' x1 ! x) = r_hmlog_aux (locals_' y1 ! x)"
      using a5 by blast
    obtain hh :: hmlog where
      f22: "logs (hmlogs_' x1) = logs (hmlogs_' y1) \<or> (logs_mutex (hmlogs_' x1) = Suc x \<or> logs_mutex (hmlogs_' y1) = Suc x) \<and> part_type (the (partition_conf conf (current x (schedule (locals_' x1 ! x))))) = SYSTEM_PARTITION \<and> (a_hmlog_aux (locals_' x1 ! x) \<noteq> a_hmlog_aux (locals_' y1 ! x) \<or> r_hmlog_aux (locals_' x1 ! x) \<noteq> r_hmlog_aux (locals_' y1 ! x)) \<and> (a_hmlog_aux (locals_' x1 ! x) = a_hmlog_aux (locals_' y1 ! x) \<or> add_mset hh (logs (hmlogs_' x1)) = logs (hmlogs_' y1) \<and> evnt (locals_' y1 ! x) = Raise_Hm_Event \<and> size (logs (hmlogs_' x1)) \<noteq> noele (hmlogs_' x1) \<and> eve (locals_' x1 ! x) = eve (locals_' y1 ! x) \<and> hm_pid hh = current x (schedule (locals_' x1 ! x)) \<and> timestamp hh = timer_' x1 \<and> hme hh = eve (locals_' x1 ! x) \<and> hac hh = hm_action (the (hm_conf_action conf (eve (locals_' x1 ! x)) (part_type (the (partition_conf conf (current x (schedule (locals_' x1 ! x)))))))) \<and> a_hmlog_aux (locals_' y1 ! x) = add_mset hh (a_hmlog_aux (locals_' x1 ! x)) \<and> r_hmlog_aux (locals_' x1 ! x) = r_hmlog_aux (locals_' y1 ! x)) \<and> (r_hmlog_aux (locals_' x1 ! x) = r_hmlog_aux (locals_' y1 ! x) \<or> logs (hmlogs_' x1) = add_mset (ret_hmlog (locals_' y1 ! x)) (logs (hmlogs_' y1)) \<and> evnt (locals_' y1 ! x) = Read_Hm_Event \<and> logs (hmlogs_' x1) \<noteq> {#} \<and> a_hmlog_aux (locals_' x1 ! x) = a_hmlog_aux (locals_' y1 ! x) \<and> r_hmlog_aux (locals_' y1 ! x) = add_mset (ret_hmlog (locals_' y1 ! x)) (r_hmlog_aux (locals_' x1 ! x)))"
      using a8 by blast
    then have "logs_mutex (hmlogs_' x1) = Suc i"
      using f21 f20 f19 a7 a6 by metis
    then show "x1 = y1"
      using f22 f21 f19 f17 f16 f11 by auto
  qed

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

subsection {*correctness of the functions*}

definition hmlogmultiset :: "('a \<Rightarrow> hmlog multiset) \<Rightarrow> 'a list \<Rightarrow> hmlog multiset"
  where "hmlogmultiset aux ls \<equiv>
        fold (\<lambda>h hs. hs + h) [(aux i). i <- ls] {#}"

lemma union_fold: 
  "fold (\<lambda>m ms. ms + m)  ((l::'a multiset)#ls) s = (l::'a multiset) + (fold (\<lambda>m ms. ms + m)  ls s)"
proof -
  have "\<forall>ms m ma. foldl (+) ((ma::'a multiset) + m) ms = foldl (+) ma ms + m"
    by (simp add: add.foldl_assoc union_commute)
  then have "foldl (+) s (l # ls) = foldl (+) s ls + l"
    by simp
  then show ?thesis
    by (simp add: foldl_conv_fold union_commute)
qed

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
                         hmlogmultiset a_hmlog_aux (locals_' s) = hmlogmultiset r_hmlog_aux (locals_' s) + logs (hmlogs_' s)}"

lemma Rely_hmlogmultiset:
  assumes a0: "i < Sys_Config.procs conf"
      and a1: "procs conf = length (locals_' x)"
      and a2: "hmlogmultiset a_hmlog_aux (locals_' x) = hmlogmultiset r_hmlog_aux (locals_' x) + logs (hmlogs_' x)"
      and a3: "(Normal x, Normal y) \<in> Rely_part i"
    shows "hmlogmultiset a_hmlog_aux (locals_' y) = hmlogmultiset r_hmlog_aux (locals_' y) + logs (hmlogs_' y)"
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
          have f1: "\<forall>n ls lsa f m. (\<not> n < length ls \<or> length ls \<noteq> length lsa \<or> (\<exists>na. na \<noteq> n \<and> f (ls ! na::locals) \<noteq> f (lsa ! na)) \<or> f (lsa ! n) \<noteq> f (ls ! n) + m) \<or> hmlogmultiset f lsa = hmlogmultiset f ls + m"
            using add_hmlog by blast
          have f2: "length (locals_' x) = length (locals_' y)"
            by (metis a1 len)
          have "j < length (locals_' x)"
            by (metis (full_types) a1 b0)
          then have ?thesis
            using f2 f1 by (meson obt_case1)
          then show "fold (\<lambda>m ma. ma + m) (map a_hmlog_aux (locals_' y)) {#} = fold (\<lambda>m ma. ma + m) (map a_hmlog_aux (locals_' x)) {#} + {#hm#}"
            by (simp add: hmlogmultiset_def)
        qed
      then have ?thesis using a2 obt_case1
        proof -
          obtain nn :: "locals list \<Rightarrow> (locals \<Rightarrow> hmlog multiset) \<Rightarrow> locals list \<Rightarrow> nat" where
            f1: "\<forall>x0 x1 x2. (\<exists>v3<length x2. x1 (x0 ! v3) \<noteq> x1 (x2 ! v3)) = (nn x0 x1 x2 < length x2 \<and> x1 (x0 ! nn x0 x1 x2) \<noteq> x1 (x2 ! nn x0 x1 x2))"
            by moura
          have "length (locals_' y) = length (locals_' x)"
            by (metis a1 len)
          then have f2: "nn (locals_' x) r_hmlog_aux (locals_' y) < length (locals_' y) \<and> r_hmlog_aux (locals_' x ! nn (locals_' x) r_hmlog_aux (locals_' y)) \<noteq> r_hmlog_aux (locals_' y ! nn (locals_' x) r_hmlog_aux (locals_' y)) \<or> hmlogmultiset r_hmlog_aux (locals_' y) = hmlogmultiset r_hmlog_aux (locals_' x)"
            using f1 by (meson same_hmlog)
          have f3: "logs (hmlogs_' x) + {#hm#} = logs (hmlogs_' y) \<and> a_hmlog_aux (locals_' y ! j) = a_hmlog_aux (locals_' x ! j) + {#hm#} \<and> r_hmlog_aux (locals_' x ! j) = r_hmlog_aux (locals_' y ! j) \<and> (\<forall>n. n = j \<or> a_hmlog_aux (locals_' x ! n) = a_hmlog_aux (locals_' y ! n) \<and> r_hmlog_aux (locals_' x ! n) = r_hmlog_aux (locals_' y ! n))"
            using obt_case1 by blast
          then have "hmlogmultiset r_hmlog_aux (locals_' y) = hmlogmultiset r_hmlog_aux (locals_' x)"
            using f2 by auto
          then show ?thesis
            using f3 by (simp add: \<open>hmlogmultiset a_hmlog_aux (locals_' y) = hmlogmultiset a_hmlog_aux (locals_' x) + {#hm#}\<close> a2)
        qed
    }
    moreover
    {assume case2: "a_hmlog_aux ((locals_' x)!j) = a_hmlog_aux ((locals_' y)!j)"
      obtain hm where obt_case2: "logs (hmlogs_' x) = logs (hmlogs_' y) + {#hm#} \<and>
                                  a_hmlog_aux ((locals_' x)!j) = a_hmlog_aux ((locals_' y)!j) \<and>
                                  r_hmlog_aux ((locals_' y)!j) = r_hmlog_aux ((locals_' x)!j) + {#hm#} \<and>
                                  (\<forall>k\<noteq>j. a_hmlog_aux ((locals_' x)!k) = a_hmlog_aux ((locals_' y)!k) \<and>
                                         r_hmlog_aux ((locals_' x)!k) = r_hmlog_aux ((locals_' y)!k))"
        using b0 case2 by blast
      have "hmlogmultiset r_hmlog_aux (locals_' y) = hmlogmultiset r_hmlog_aux (locals_' x) + {#hm#}"
        unfolding hmlogmultiset_def using b0 obt_case2 a0 a1 len
        proof -
          have f1: "length (locals_' x) = length (locals_' y)"
            using a1 len by presburger
          have "j < length (locals_' x)"
            using a1 b0 by presburger
          then have ?thesis
            using f1 by (meson add_hmlog obt_case2)
          then show "fold (\<lambda>m ma. ma + m) (map r_hmlog_aux (locals_' y)) {#} = fold (\<lambda>m ma. ma + m) (map r_hmlog_aux (locals_' x)) {#} + {#hm#}"
            by (simp add: hmlogmultiset_def)
        qed
      then have ?thesis using a2 obt_case2
        proof -
          have "length (locals_' y) = length (locals_' x)"
            by (metis a1 len)
          then obtain nn :: "locals list \<Rightarrow> (locals \<Rightarrow> hmlog multiset) \<Rightarrow> locals list \<Rightarrow> nat" where
            "nn (locals_' x) a_hmlog_aux (locals_' y) < length (locals_' y) \<and> a_hmlog_aux (locals_' x ! nn (locals_' x) a_hmlog_aux (locals_' y)) \<noteq> a_hmlog_aux (locals_' y ! nn (locals_' x) a_hmlog_aux (locals_' y)) \<or> hmlogmultiset a_hmlog_aux (locals_' y) = hmlogmultiset a_hmlog_aux (locals_' x)"
            by (meson same_hmlog)
          then show ?thesis
            using \<open>hmlogmultiset r_hmlog_aux (locals_' y) = hmlogmultiset r_hmlog_aux (locals_' x) + {#hm#}\<close> a2 obt_case2 by fastforce
        qed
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
      by blast
    have a_equ: "hmlogmultiset a_hmlog_aux (locals_' y) = hmlogmultiset a_hmlog_aux (locals_' x)"
      using a0 a1 len b1 equ unfolding hmlogmultiset_def
      by (metis hmlogmultiset_def same_hmlog)
    have r_equ: "hmlogmultiset r_hmlog_aux (locals_' y) = hmlogmultiset r_hmlog_aux (locals_' x)"
      using a0 a1 len b1 equ unfolding hmlogmultiset_def
      by (metis hmlogmultiset_def same_hmlog)
    have ?thesis using equ a2 a_equ r_equ by simp
  }
  ultimately show ?thesis by auto
qed

lemma sta_event:
  "LocalRG_HoareDef.Sta \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace> (Rely_part i)"
  unfolding Sta_def Rely_part_def Rely_health_monitoring_def
  apply clarify
  apply simp
  by metis

lemma sta_not_event:
  "LocalRG_HoareDef.Sta (- \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace>) (Rely_part i)"
  unfolding Sta_def Rely_part_def Rely_health_monitoring_def
  apply clarify
  apply simp
  by metis

lemma sta_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
   LocalRG_HoareDef.Sta Invariant (Rely_part i)"
  unfolding Sta_def Invariant_def
proof clarify
  fix x' y
  assume a0: "i < Sys_Config.procs conf"
     and a1: "procs conf = length (locals_' x')"
     and a2: "hmlogmultiset a_hmlog_aux (locals_' (x'::'a vars_eve_scheme)) = hmlogmultiset r_hmlog_aux (locals_' x') + logs (hmlogs_' x')"
     and a3: "(Normal x', (y::('a vars_eve_scheme, 'b) xstate)) \<in> Rely_part i"
  then obtain y' where y: "y = Normal y'"
    unfolding Rely_part_def by auto
  have "procs conf = length (locals_' y')"
    using a1 a3 y unfolding Rely_part_def Rely_health_monitoring_def by auto
  moreover have "y' \<in> \<lbrace>hmlogmultiset a_hmlog_aux \<acute>locals = hmlogmultiset r_hmlog_aux \<acute>locals + logs \<acute>hmlogs\<rbrace>"
    using Rely_hmlogmultiset a0 a1 a2 a3 y by blast
  ultimately show "\<exists>y'. y = Normal y' \<and>
                        y' \<in> \<lbrace>procs conf = length \<acute>locals \<and>
                              hmlogmultiset a_hmlog_aux \<acute>locals = hmlogmultiset r_hmlog_aux \<acute>locals + logs \<acute>hmlogs\<rbrace>"
    using y by auto
qed

lemma sta_event_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
   LocalRG_HoareDef.Sta (Invariant \<inter> \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace>) (Rely_part i)"
  using sta_event sta_inv
  by(fastforce intro:Sta_intro)

lemma sta_not_event_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
   LocalRG_HoareDef.Sta (Invariant \<inter> - \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace>) (Rely_part i)"
  using sta_not_event sta_inv
  by(fastforce intro:Sta_intro)

lemma modify_ret_n_guarantee:
  "i < Sys_Config.procs conf \<Longrightarrow>
  procs conf = length (locals_' s) \<Longrightarrow>
  (Normal s, Normal (s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := n\<rparr>]\<rparr>)) \<in> Guarantee_part i"
  unfolding Guarantee_part_def Guarantee_health_monitoring_def
  apply clarify
  by simp

definition preserves_locals
  where "preserves_locals \<equiv> {(x, y, i). length (locals_' x) =  length (locals_' y) \<and>
                                        logs (hmlogs_' x) = logs (hmlogs_' y) \<and>
                                (\<forall>j. (j \<noteq> i \<longrightarrow> evnt ((locals_' x)!j) = evnt ((locals_' y)!j) \<and>
                                                r_hmlog_aux ((locals_' x)!j) = r_hmlog_aux ((locals_' y)!j) \<and>
                                                a_hmlog_aux ((locals_' x)!j) = a_hmlog_aux ((locals_' y)!j)) \<and>
                                     (j = i \<longrightarrow> evnt ((locals_' x)!i) = evnt ((locals_' y)!i)))}"

lemma ret_preserves_locals:
  "i < length (locals_' x) \<Longrightarrow>
  x' =  x\<lparr>locals_' := locals_' x[i := (locals_' x ! i)\<lparr>ret_n := m\<rparr>]\<rparr> \<Longrightarrow>
  (x, x', i) \<in> preserves_locals \<and>
  r_hmlog_aux ((locals_' x)!i) = r_hmlog_aux ((locals_' x')!i) \<and>
  a_hmlog_aux ((locals_' x)!i) = a_hmlog_aux ((locals_' x')!i)"
  unfolding preserves_locals_def by auto

lemma locals_preserves_invariant:
  "(x1, y1, i) \<in> preserves_locals \<Longrightarrow>
  (r_hmlog_aux ((locals_' x1)!i) = r_hmlog_aux ((locals_' y1)!i)) \<Longrightarrow>
  (a_hmlog_aux ((locals_' x1)!i) = a_hmlog_aux ((locals_' y1)!i)) \<Longrightarrow>
  x1 \<in> Invariant \<Longrightarrow>
  y1 \<in> Invariant"
proof-
  assume a0: "(x1, y1, i) \<in> preserves_locals"
     and a1: "(r_hmlog_aux ((locals_' x1)!i) = r_hmlog_aux ((locals_' y1)!i))"
     and a2: "(a_hmlog_aux ((locals_' x1)!i) = a_hmlog_aux ((locals_' y1)!i))"
     and a3: "x1 \<in> Invariant"
  have x1_y1_len: "length (locals_' x1) =  length (locals_' y1)"
    using a0 unfolding preserves_locals_def by auto
  have x1_y1_hmlog: "logs (hmlogs_' x1) = logs (hmlogs_' y1)"
    using a0 unfolding preserves_locals_def by auto
  have r_a: "(\<forall>j\<noteq>i. r_hmlog_aux ((locals_' x1)!j) = r_hmlog_aux ((locals_' y1)!j) \<and>
                    a_hmlog_aux ((locals_' x1)!j) = a_hmlog_aux ((locals_' y1)!j))"
    using a0 unfolding preserves_locals_def by auto
  have x1_len: "procs conf = length (locals_' x1)"
    using a3 unfolding Invariant_def by auto
  have x1_hmlog: "hmlogmultiset a_hmlog_aux (locals_' x1) = hmlogmultiset r_hmlog_aux (locals_' x1) + logs (hmlogs_' x1)"
    using a3 unfolding Invariant_def by auto
  have y1_len: "procs conf = length (locals_' y1)"
    using x1_y1_len x1_len by auto
  have a_r_aux: "(\<forall>j. r_hmlog_aux ((locals_' x1)!j) = r_hmlog_aux ((locals_' y1)!j) \<and>
                      a_hmlog_aux ((locals_' x1)!j) = a_hmlog_aux ((locals_' y1)!j))"
    using a1 a2 r_a x1_y1_len x1_len y1_len by auto
  have y1_hmlog: "hmlogmultiset a_hmlog_aux (locals_' y1) = hmlogmultiset r_hmlog_aux (locals_' y1) + logs (hmlogs_' y1)"
    using x1_y1_hmlog x1_hmlog a_r_aux
    by (metis same_hmlog x1_y1_len)
  then show ?thesis using y1_len unfolding Invariant_def by auto
qed

lemma modify_ret_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
  s \<in> Invariant \<Longrightarrow>
  s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := u\<rparr>]\<rparr> \<in> Invariant"
proof-
  assume a0: "i < Sys_Config.procs conf"
     and a1: "s \<in> Invariant"
  then have "i < length (locals_' s)" unfolding Invariant_def by auto
  thus ?thesis
    using ret_preserves_locals locals_preserves_invariant a1 by metis
qed

lemma sta_uni:
  "i < Sys_Config.procs conf \<Longrightarrow>
  LocalRG_HoareDef.Sta UNIV (Rely_part i)"
  unfolding Sta_def Rely_part_def Rely_health_monitoring_def by blast

lemma sta_not_cond:
  "i < Sys_Config.procs conf \<Longrightarrow>
  LocalRG_HoareDef.Sta
  (- \<lbrace>part_type (the (partition_conf conf (current i (schedule (\<acute>locals ! i))))) \<noteq> SYSTEM_PARTITION\<rbrace>)
  (Rely_part i)"
  unfolding Sta_def apply clarify
  unfolding Rely_part_def apply auto
  by (simp add: Rely_health_monitoring_def)

lemma sta_not_cond_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
  LocalRG_HoareDef.Sta
  (Invariant \<inter> \<lbrace>evnt (\<acute>locals ! i) = Ev\<rbrace> \<inter> - \<lbrace>part_type (the (partition_conf conf (current i (schedule (\<acute>locals ! i))))) \<noteq> SYSTEM_PARTITION\<rbrace>)
  (Rely_part i)"
  using sta_not_cond sta_event_inv
  by (fastforce intro:Sta_intro)

lemma sta_not_cond_inv_mut':
  "i < Sys_Config.procs conf \<Longrightarrow>
  LocalRG_HoareDef.Sta
  \<lbrace>syslog_get_mutex \<acute>hmlogs = Suc i\<rbrace>
  (Rely_part i)"
  unfolding Sta_def apply auto
  unfolding syslog_get_mutex_def Rely_part_def Rely_health_monitoring_def
  apply simp
  by metis

lemma sta_not_cond_inv_mut:
  "i < Sys_Config.procs conf \<Longrightarrow>
  LocalRG_HoareDef.Sta
  (Invariant \<inter> \<lbrace>evnt (\<acute>locals ! i) = Ev\<rbrace> \<inter> - \<lbrace>part_type (the (partition_conf conf (current i (schedule (\<acute>locals ! i))))) \<noteq> SYSTEM_PARTITION\<rbrace> \<inter>
  \<lbrace>syslog_get_mutex \<acute>hmlogs = Suc i\<rbrace>)
  (Rely_part i)"
  by (simp add: Sta_intro sta_event sta_inv sta_not_cond sta_not_cond_inv_mut')

lemma syslog_get_set_mutex:
  "syslog_get_mutex (syslog_set_mutex (hmlogs_' s) i) = i"
  unfolding syslog_get_mutex_def syslog_set_mutex_def by auto

lemma modify_mutex_guarantee:
  "i < Sys_Config.procs conf \<Longrightarrow>
   syslog_get_mutex (hmlogs_' s) = 0 \<Longrightarrow>
   (Normal s, Normal (s\<lparr>hmlogs_' := syslog_set_mutex (hmlogs_' s) (Suc i)\<rparr>)) \<in> Guarantee_part i"
  unfolding syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_def Guarantee_health_monitoring_def
  by auto

lemma modify_mutex_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
   s \<in> Invariant \<Longrightarrow>
   s\<lparr>hmlogs_' := syslog_set_mutex (hmlogs_' s) (Suc i)\<rparr> \<in> Invariant"
  unfolding Invariant_def syslog_set_mutex_def
  by auto

lemma insert_hmlog_guarantee:
  "i < Sys_Config.procs conf \<Longrightarrow>
         V \<in> Invariant \<Longrightarrow>
         syslog_get_mutex (hmlogs_' V) = Suc i \<Longrightarrow>
         part_type (the (partition_conf conf (current i (schedule (locals_' V ! i))))) = SYSTEM_PARTITION \<Longrightarrow>
         evnt (locals_' V ! i) = Raise_Hm_Event \<Longrightarrow>
         size (logs (hmlogs_' V)) \<noteq> noele (hmlogs_' V) \<Longrightarrow>
         (Normal V,
          Normal
           (V\<lparr>locals_' := locals_' V
                [i := (locals_' V ! i)
                   \<lparr>a_hmlog_aux :=
                      add_mset
                       \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i),
                          hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr>
                       (a_hmlog_aux (locals_' V ! i)),
                      ret_n := Suc 0\<rparr>],
                hmlogs_' :=
                  syslog_set_mutex
                   (hmlogs_' V
                    \<lparr>logs :=
                       add_mset
                        \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i),
                           hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr>
                        (logs (hmlogs_' V))\<rparr>)
                   0\<rparr>))
         \<in> Guarantee_part i"
  unfolding Invariant_def syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_def Guarantee_health_monitoring_def
  apply clarify
  by auto

lemma insert_hmlog_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
  V \<in> Invariant \<Longrightarrow>
  V\<lparr>locals_' := locals_' V[i := (locals_' V ! i)
        \<lparr>a_hmlog_aux := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)),
                                 timestamp = timer_' V,
                                 hme = eve (locals_' V ! i),
                                 hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (a_hmlog_aux (locals_' V ! i)),
         ret_n := Suc 0\<rparr>],
    hmlogs_' := syslog_set_mutex ((hmlogs_' V)
        \<lparr>logs := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)),
                          timestamp = timer_' V,
                          hme = eve (locals_' V ! i),
                          hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (logs (hmlogs_' V))\<rparr>) 0\<rparr>
  \<in> Invariant"
proof-
  assume a0: "i < Sys_Config.procs conf"
     and a1: "V \<in> Invariant"
  let ?hm = "\<lparr>hm_pid = current i (schedule (locals_' V ! i)),
             timestamp = timer_' V,
             hme = eve (locals_' V ! i),
             hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr>"
  have v_eq: "V\<lparr>locals_' := locals_' V[i := (locals_' V ! i)
                    \<lparr>a_hmlog_aux := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)),
                                             timestamp = timer_' V,
                                             hme = eve (locals_' V ! i),
                                             hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (a_hmlog_aux (locals_' V ! i)),
                     ret_n := Suc 0\<rparr>],
                hmlogs_' := syslog_set_mutex ((hmlogs_' V)
                    \<lparr>logs := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)),
                                      timestamp = timer_' V,
                                      hme = eve (locals_' V ! i),
                                      hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (logs (hmlogs_' V))\<rparr>) 0\<rparr> =
      V\<lparr>locals_' := locals_' V[i := (locals_' V ! i)\<lparr>a_hmlog_aux := add_mset ?hm (a_hmlog_aux (locals_' V ! i)),
                                                    ret_n := Suc 0\<rparr>],
        hmlogs_' := syslog_set_mutex ((hmlogs_' V)\<lparr>logs := add_mset ?hm (logs (hmlogs_' V))\<rparr>) 0\<rparr>"
    by auto
  let ?V = "V\<lparr>locals_' := locals_' V[i := (locals_' V ! i)\<lparr>a_hmlog_aux := add_mset ?hm (a_hmlog_aux (locals_' V ! i)),
                                                          ret_n := Suc 0\<rparr>],
              hmlogs_' := syslog_set_mutex ((hmlogs_' V)\<lparr>logs := add_mset ?hm (logs (hmlogs_' V))\<rparr>) 0\<rparr>"
  have v_inv: "procs conf = length (locals_' V) \<and>
              hmlogmultiset a_hmlog_aux (locals_' V) = hmlogmultiset r_hmlog_aux (locals_' V) + logs (hmlogs_' V)"
    using a1 unfolding Invariant_def by auto
  have len_equ: "length (locals_' V) = length (locals_' ?V)"
    by auto
  have v_inv1: "procs conf = length (locals_' ?V)"
    using v_inv len_equ by linarith
  have i_len1: "i < length (locals_' V)"
    using a0 v_inv by auto
  have i_len2: "i < length (locals_' ?V)"
    using i_len1 len_equ by linarith
  have new_log: "logs (hmlogs_' ?V) = (logs (hmlogs_' V)) + {#?hm#}"
    unfolding syslog_set_mutex_def by auto
  have new_ahm1: "a_hmlog_aux (locals_' ?V ! i) = a_hmlog_aux (locals_' V ! i)  + {#?hm#}"
    using i_len2 by auto
  have new_ahm2: "\<forall>j\<noteq>i. a_hmlog_aux (locals_' ?V ! j) = a_hmlog_aux (locals_' V ! j)"
    using i_len2 by auto
  have new_ahm: "hmlogmultiset a_hmlog_aux (locals_' ?V) = hmlogmultiset a_hmlog_aux (locals_' V) + {#?hm#}"
    unfolding hmlogmultiset_def using new_ahm1 new_ahm2 len_equ i_len1 i_len2
    proof -
      have f1: "\<forall>n ls lsa f m. (\<not> n < length ls \<or> length ls \<noteq> length lsa \<or> (\<exists>na. na \<noteq> n \<and> f (ls ! na::locals) \<noteq> f (lsa ! na)) \<or> f (lsa ! n) \<noteq> f (ls ! n) + m) \<or> hmlogmultiset f lsa = hmlogmultiset f ls + m"
        using add_hmlog by blast
      obtain nn :: "(locals \<Rightarrow> hmlog multiset) \<Rightarrow> locals list \<Rightarrow> locals list \<Rightarrow> nat \<Rightarrow> nat" where
        "\<forall>x1 x2 x3 x4. (\<exists>v5. v5 \<noteq> x4 \<and> x1 (x3 ! v5) \<noteq> x1 (x2 ! v5)) = (nn x1 x2 x3 x4 \<noteq> x4 \<and> x1 (x3 ! nn x1 x2 x3 x4) \<noteq> x1 (x2 ! nn x1 x2 x3 x4))"
        by moura
      then have f2: "\<forall>n ls lsa f m. (\<not> n < length ls \<or> length ls \<noteq> length lsa \<or> nn f lsa ls n \<noteq> n \<and> f (ls ! nn f lsa ls n) \<noteq> f (lsa ! nn f lsa ls n) \<or> f (lsa ! n) \<noteq> f (ls ! n) + m) \<or> hmlogmultiset f lsa = hmlogmultiset f ls + m"
        using f1 by presburger
      have "nn a_hmlog_aux (locals_' (V\<lparr>locals_' := locals_' V [i := (locals_' V ! i) \<lparr>a_hmlog_aux := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i), hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (a_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>], hmlogs_' := syslog_set_mutex (hmlogs_' V \<lparr>logs := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i), hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (logs (hmlogs_' V))\<rparr>) 0\<rparr>)) (locals_' V) i = i \<or> a_hmlog_aux (locals_' V ! nn a_hmlog_aux (locals_' (V\<lparr>locals_' := locals_' V [i := (locals_' V ! i) \<lparr>a_hmlog_aux := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i), hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (a_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>], hmlogs_' := syslog_set_mutex (hmlogs_' V \<lparr>logs := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i), hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (logs (hmlogs_' V))\<rparr>) 0\<rparr>)) (locals_' V) i) = a_hmlog_aux (locals_' (V\<lparr>locals_' := locals_' V [i := (locals_' V ! i) \<lparr>a_hmlog_aux := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i), hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (a_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>], hmlogs_' := syslog_set_mutex (hmlogs_' V \<lparr>logs := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i), hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (logs (hmlogs_' V))\<rparr>) 0\<rparr>) ! nn a_hmlog_aux (locals_' (V\<lparr>locals_' := locals_' V [i := (locals_' V ! i) \<lparr>a_hmlog_aux := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i), hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (a_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>], hmlogs_' := syslog_set_mutex (hmlogs_' V \<lparr>logs := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i), hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (logs (hmlogs_' V))\<rparr>) 0\<rparr>)) (locals_' V) i)"
        by (metis (no_types) new_ahm2)
      then have ?thesis
        using f2 i_len1 len_equ new_ahm1 by blast
      then show "fold (\<lambda>m ma. ma + m) (map a_hmlog_aux (locals_' (V\<lparr>locals_' := locals_' V [i := (locals_' V ! i) \<lparr>a_hmlog_aux := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i), hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (a_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>], hmlogs_' := syslog_set_mutex (hmlogs_' V \<lparr>logs := add_mset \<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i), hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr> (logs (hmlogs_' V))\<rparr>) 0\<rparr>))) {#} = fold (\<lambda>m ma. ma + m) (map a_hmlog_aux (locals_' V)) {#} + {#\<lparr>hm_pid = current i (schedule (locals_' V ! i)), timestamp = timer_' V, hme = eve (locals_' V ! i), hac = hm_action (the (hm_conf_action conf (eve (locals_' V ! i)) SYSTEM_PARTITION))\<rparr>#}"
        by (simp add: hmlogmultiset_def)
    qed
  have new_rhm1: "r_hmlog_aux (locals_' ?V ! i) = r_hmlog_aux (locals_' V ! i)"
    using i_len2 by auto
  have new_rhm2: "\<forall>j\<noteq>i. r_hmlog_aux (locals_' ?V ! j) = r_hmlog_aux (locals_' V ! j)"
    using i_len2 by auto
  have new_rhm': "\<forall>j. r_hmlog_aux (locals_' ?V ! j) = r_hmlog_aux (locals_' V ! j)"
    using new_rhm1 new_rhm2 len_equ i_len1 i_len2
    proof -
      show ?thesis
        using new_rhm1 new_rhm2 by fastforce
    qed
  have new_rhm: "hmlogmultiset r_hmlog_aux (locals_' ?V) = hmlogmultiset r_hmlog_aux (locals_' V)"
    using new_rhm' len_equ
    by (metis (no_types, lifting) same_hmlog)
  have v_inv2: "hmlogmultiset a_hmlog_aux (locals_' ?V) = hmlogmultiset r_hmlog_aux (locals_' ?V) + logs (hmlogs_' ?V)"
    using v_inv new_log new_ahm new_rhm by auto
  show ?thesis unfolding Invariant_def using v_inv1 v_inv2 by auto
qed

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
   apply(rule conseqPre[where p'="Invariant"])
    apply(rule Basic)
       apply(rule sta_inv, assumption)+
     apply(simp add:modify_ret_n_guarantee Invariant_def)
    apply(auto simp add:modify_ret_inv)
  apply(rule Seq[where q="Invariant \<inter>
                          \<lbrace>evnt (\<acute>locals ! i) = Raise_Hm_Event\<rbrace> \<inter>
                          - \<lbrace>part_type (the (partition_conf conf (current i (schedule (\<acute>locals ! i))))) \<noteq> SYSTEM_PARTITION\<rbrace> \<inter>
                          \<lbrace>syslog_get_mutex \<acute>hmlogs = (Suc i)\<rbrace>"], auto simp add:reflexive_Guarantee_Part)
     apply(rule sta_uni sta_not_cond_inv, assumption?)+
   apply(rule Await)
      apply (rule sta_uni sta_not_cond_inv sta_not_cond_inv_mut, assumption?)+
   apply vcg
   apply(auto intro:syslog_get_set_mutex)[1]
    apply(simp add:modify_mutex_guarantee)
   apply(simp add:modify_mutex_inv)
  apply(rule Await)
     apply (rule sta_not_cond_inv_mut sta_inv sta_uni, assumption?)+
  apply vcg
  apply auto
     apply(simp add:modify_ret_n_guarantee Invariant_def)
    apply(simp add:modify_ret_inv)
   apply(simp add:insert_hmlog_guarantee)
  by(simp add:insert_hmlog_inv)

lemma delete_hmlog_guarantee:
  "i < Sys_Config.procs conf \<Longrightarrow>
         V \<in> Invariant \<Longrightarrow>
         syslog_get_mutex (hmlogs_' V) = Suc i \<Longrightarrow>
         part_type (the (partition_conf conf (current i (schedule (locals_' V ! i))))) = SYSTEM_PARTITION \<Longrightarrow>
         evnt (locals_' V ! i) = Read_Hm_Event \<Longrightarrow>
         logs (hmlogs_' V) \<noteq> {#} \<Longrightarrow>
         (Normal V,
          Normal
           (V\<lparr>locals_' := locals_' V
                [i := (locals_' V[i := (locals_' V ! i)\<lparr>ret_hmlog := SOME m. m \<in># logs (hmlogs_' V)\<rparr>] ! i)
                   \<lparr>r_hmlog_aux :=
                      add_mset (ret_hmlog (locals_' V[i := (locals_' V ! i)\<lparr>ret_hmlog := SOME m. m \<in># logs (hmlogs_' V)\<rparr>] ! i))
                       (r_hmlog_aux (locals_' V[i := (locals_' V ! i)\<lparr>ret_hmlog := SOME m. m \<in># logs (hmlogs_' V)\<rparr>] ! i)),
                      ret_n := Suc 0\<rparr>],
                hmlogs_' :=
                  syslog_set_mutex
                   (hmlogs_' V\<lparr>logs := logs (hmlogs_' V) - {#ret_hmlog (locals_' V[i := (locals_' V ! i)\<lparr>ret_hmlog := SOME m. m \<in># logs (hmlogs_' V)\<rparr>] ! i)#}\<rparr>) 0\<rparr>))
         \<in> Guarantee_part i"
  unfolding Invariant_def syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_def Guarantee_health_monitoring_def
  apply clarify
  apply simp
  proof -
    assume a1: "logs (hmlogs_' V) \<noteq> {#}"
    then have "logs (hmlogs_' V) - {#SOME h. h \<in># logs (hmlogs_' V)#} \<noteq> logs (hmlogs_' V)"
      by (meson multi_drop_mem_not_eq multiset_nonemptyE someI)
    then show "(logs (hmlogs_' V) \<noteq> logs (hmlogs_' V) - {#SOME h. h \<in># logs (hmlogs_' V)#} \<longrightarrow> logs (hmlogs_' V) = add_mset (SOME h. h \<in># logs (hmlogs_' V)) (logs (hmlogs_' V) - {#SOME h. h \<in># logs (hmlogs_' V)#})) \<and> logs (hmlogs_' V) \<noteq> logs (hmlogs_' V) - {#SOME h. h \<in># logs (hmlogs_' V)#}"
      using a1 by (metis (no_types) add.right_neutral insert_DiffM2 multiset_nonemptyE someI union_mset_add_mset_right)
  qed

lemma delete_hmlog_inv':
  "i < length (locals_' V) \<Longrightarrow>
  logs (hmlogs_' V) \<noteq> {#} \<Longrightarrow>
  Sys_Config.procs conf = length (locals_' V) \<Longrightarrow>
  hmlogmultiset a_hmlog_aux (locals_' V) = hmlogmultiset r_hmlog_aux (locals_' V) + logs (hmlogs_' V) \<Longrightarrow>
  hmlogmultiset a_hmlog_aux
   (locals_' V
    [i := (locals_' V ! i)
       \<lparr>ret_hmlog := SOME m. m \<in># logs (hmlogs_' V),
        r_hmlog_aux := add_mset (SOME m. m \<in># logs (hmlogs_' V)) (r_hmlog_aux (locals_' V ! i)),
        ret_n := Suc 0\<rparr>]) =
  hmlogmultiset r_hmlog_aux
   (locals_' V
    [i := (locals_' V ! i)
       \<lparr>ret_hmlog := SOME m. m \<in># logs (hmlogs_' V),
        r_hmlog_aux := add_mset (SOME m. m \<in># logs (hmlogs_' V)) (r_hmlog_aux (locals_' V ! i)),
        ret_n := Suc 0\<rparr>]) +
  (logs (hmlogs_' V) - {#SOME m. m \<in># logs (hmlogs_' V)#})"
proof-
  assume a0: "i < length (locals_' V)"
     and a1: "logs (hmlogs_' V) \<noteq> {#}"
     and a2: "Sys_Config.procs conf = length (locals_' V)"
     and a3: "hmlogmultiset a_hmlog_aux (locals_' V) = hmlogmultiset r_hmlog_aux (locals_' V) + logs (hmlogs_' V)"
  let ?h = "SOME m. m \<in># logs (hmlogs_' V)"
  let ?V = "(locals_' V
            [i := (locals_' V ! i)
               \<lparr>ret_hmlog := ?h,
                r_hmlog_aux := add_mset ?h (r_hmlog_aux (locals_' V ! i)),
                ret_n := Suc 0\<rparr>])"
  have len_eq: "length (locals_' V) = length ?V"
    by auto
  have i_len: "i < length ?V"
    using a0 len_eq by linarith
  have new_rhm1: "r_hmlog_aux (?V ! i) = r_hmlog_aux (locals_' V ! i) + {#?h#}"
    using i_len by auto
  have new_rhm2: "\<forall>j\<noteq>i. r_hmlog_aux (?V ! j) = r_hmlog_aux (locals_' V ! j)"
    using i_len by auto
  have new_rhm: "hmlogmultiset r_hmlog_aux ?V = hmlogmultiset r_hmlog_aux (locals_' V) + {#?h#}"
    unfolding hmlogmultiset_def using new_rhm1 new_rhm2 len_eq a0 i_len
    proof -
      have f1: "\<forall>n ls lsa f m. (\<not> n < length ls \<or> length ls \<noteq> length lsa \<or> (\<exists>na. na \<noteq> n \<and> f (ls ! na::locals) \<noteq> f (lsa ! na)) \<or> f (lsa ! n) \<noteq> f (ls ! n) + m) \<or> hmlogmultiset f lsa = hmlogmultiset f ls + m"
        using add_hmlog by blast
      obtain nn :: "(locals \<Rightarrow> hmlog multiset) \<Rightarrow> locals list \<Rightarrow> locals list \<Rightarrow> nat \<Rightarrow> nat" where
        "\<forall>x1 x2 x3 x4. (\<exists>v5. v5 \<noteq> x4 \<and> x1 (x3 ! v5) \<noteq> x1 (x2 ! v5)) = (nn x1 x2 x3 x4 \<noteq> x4 \<and> x1 (x3 ! nn x1 x2 x3 x4) \<noteq> x1 (x2 ! nn x1 x2 x3 x4))"
        by moura
      then have f2: "\<forall>n ls lsa f m. \<not> n < length ls \<or> length ls \<noteq> length lsa \<or> nn f lsa ls n \<noteq> n \<and> f (ls ! nn f lsa ls n) \<noteq> f (lsa ! nn f lsa ls n) \<or> f (lsa ! n) \<noteq> f (ls ! n) + m \<or> hmlogmultiset f lsa = hmlogmultiset f ls + m"
        using f1 by presburger
      have "r_hmlog_aux (locals_' V [i := (locals_' V ! i) \<lparr>ret_hmlog := SOME h. h \<in># logs (hmlogs_' V), r_hmlog_aux := add_mset (SOME h. h \<in># logs (hmlogs_' V)) (r_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>] ! nn r_hmlog_aux (locals_' V [i := (locals_' V ! i) \<lparr>ret_hmlog := SOME h. h \<in># logs (hmlogs_' V), r_hmlog_aux := add_mset (SOME h. h \<in># logs (hmlogs_' V)) (r_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>]) (locals_' V) i) = r_hmlog_aux (locals_' V ! nn r_hmlog_aux (locals_' V [i := (locals_' V ! i) \<lparr>ret_hmlog := SOME h. h \<in># logs (hmlogs_' V), r_hmlog_aux := add_mset (SOME h. h \<in># logs (hmlogs_' V)) (r_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>]) (locals_' V) i) \<longrightarrow> nn r_hmlog_aux (locals_' V [i := (locals_' V ! i) \<lparr>ret_hmlog := SOME h. h \<in># logs (hmlogs_' V), r_hmlog_aux := add_mset (SOME h. h \<in># logs (hmlogs_' V)) (r_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>]) (locals_' V) i = i \<or> r_hmlog_aux (locals_' V ! nn r_hmlog_aux (locals_' V [i := (locals_' V ! i) \<lparr>ret_hmlog := SOME h. h \<in># logs (hmlogs_' V), r_hmlog_aux := add_mset (SOME h. h \<in># logs (hmlogs_' V)) (r_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>]) (locals_' V) i) = r_hmlog_aux (locals_' V [i := (locals_' V ! i) \<lparr>ret_hmlog := SOME h. h \<in># logs (hmlogs_' V), r_hmlog_aux := add_mset (SOME h. h \<in># logs (hmlogs_' V)) (r_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>] ! nn r_hmlog_aux (locals_' V [i := (locals_' V ! i) \<lparr>ret_hmlog := SOME h. h \<in># logs (hmlogs_' V), r_hmlog_aux := add_mset (SOME h. h \<in># logs (hmlogs_' V)) (r_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>]) (locals_' V) i)"
        by presburger
      then have ?thesis
        using f2 a0 len_eq new_rhm1 new_rhm2 by blast
      then show "fold (\<lambda>m ma. ma + m) (map r_hmlog_aux (locals_' V [i := (locals_' V ! i) \<lparr>ret_hmlog := SOME h. h \<in># logs (hmlogs_' V), r_hmlog_aux := add_mset (SOME h. h \<in># logs (hmlogs_' V)) (r_hmlog_aux (locals_' V ! i)), ret_n := Suc 0\<rparr>])) {#} = fold (\<lambda>m ma. ma + m) (map r_hmlog_aux (locals_' V)) {#} + {#SOME h. h \<in># logs (hmlogs_' V)#}"
        by (simp add: hmlogmultiset_def)
    qed
  have new_ahm1: "a_hmlog_aux (?V ! i) = a_hmlog_aux (locals_' V ! i)"
    using i_len by auto
  have new_ahm2: "\<forall>j\<noteq>i. a_hmlog_aux (?V ! j) = a_hmlog_aux (locals_' V ! j)"
    using i_len by auto  
  have new_ahm': "\<forall>j. a_hmlog_aux (?V ! j) = a_hmlog_aux (locals_' V ! j)"
    using new_ahm1 new_ahm2 len_eq i_len
    proof -
      show ?thesis
        using new_ahm1 new_ahm2 by fastforce
    qed
  have new_ahm: "hmlogmultiset a_hmlog_aux ?V = hmlogmultiset a_hmlog_aux (locals_' V)"
    using new_ahm' len_eq
    by (metis same_hmlog)
  have v_inv': "hmlogmultiset a_hmlog_aux (locals_' V) = (hmlogmultiset r_hmlog_aux (locals_' V) + {#?h#}) + (logs (hmlogs_' V) - {#?h#})"
    using a3 apply auto
    by (meson a1 add_mset_remove_trivial_eq multiset_nonemptyE someI)
  have v_inv: "hmlogmultiset a_hmlog_aux ?V = hmlogmultiset r_hmlog_aux ?V + (logs (hmlogs_' V) - {#?h#})"
    using v_inv' new_ahm new_rhm by auto
  then show ?thesis by auto
qed

lemma delete_hmlog_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
  V \<in> Invariant \<Longrightarrow>
  logs (hmlogs_' V) \<noteq> {#} \<Longrightarrow>
  V\<lparr>locals_' := locals_' V
     [i := (locals_' V[i := (locals_' V ! i)\<lparr>ret_hmlog := SOME m. m \<in># logs (hmlogs_' V)\<rparr>] ! i)
        \<lparr>r_hmlog_aux :=
           add_mset (ret_hmlog (locals_' V[i := (locals_' V ! i)\<lparr>ret_hmlog := SOME m. m \<in># logs (hmlogs_' V)\<rparr>] ! i))
            (r_hmlog_aux (locals_' V[i := (locals_' V ! i)\<lparr>ret_hmlog := SOME m. m \<in># logs (hmlogs_' V)\<rparr>] ! i)),
           ret_n := Suc 0\<rparr>],
     hmlogs_' :=
       syslog_set_mutex
        (hmlogs_' V\<lparr>logs := logs (hmlogs_' V) - {#ret_hmlog (locals_' V[i := (locals_' V ! i)\<lparr>ret_hmlog := SOME m. m \<in># logs (hmlogs_' V)\<rparr>] ! i)#}\<rparr>) 0\<rparr>
  \<in> Invariant"
  unfolding Invariant_def syslog_set_mutex_def
  apply clarify
  apply simp
  using delete_hmlog_inv' by auto

lemma read_correct:
  "i < procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> read_hm_log i sat
  [Invariant  \<inter> \<lbrace>evnt (\<acute>locals ! i) = Read_Hm_Event\<rbrace>,
  Rely_part i,
  Guarantee_part i,
  Invariant, UNIV]"
  unfolding read_hm_log_def Let_def
  apply(rule If)
     apply(auto simp add:sta_event_inv)
    apply(auto simp add:reflexive_Guarantee_Part)
   apply(rule conseqPre[where p'="Invariant"])
    apply(rule Basic)
       apply(rule sta_inv, assumption)+
     apply(simp add:modify_ret_n_guarantee Invariant_def)
    apply(auto simp add:modify_ret_inv)
  apply(rule Seq[where q="Invariant \<inter>
                          \<lbrace>evnt (\<acute>locals ! i) = Read_Hm_Event\<rbrace> \<inter>
                          - \<lbrace>part_type (the (partition_conf conf (current i (schedule (\<acute>locals ! i))))) \<noteq> SYSTEM_PARTITION\<rbrace> \<inter>
                          \<lbrace>syslog_get_mutex \<acute>hmlogs = (Suc i)\<rbrace>"], auto simp add:reflexive_Guarantee_Part)
     apply(rule sta_uni sta_not_cond_inv, assumption?)+
   apply(rule Await)
      apply (rule sta_uni sta_not_cond_inv sta_not_cond_inv_mut, assumption?)+
   apply vcg
   apply(auto intro:syslog_get_set_mutex)[1]
    apply(simp add:modify_mutex_guarantee)
   apply(simp add:modify_mutex_inv)
  apply(rule Await)
     apply (rule sta_not_cond_inv_mut sta_inv sta_uni, assumption?)+
  apply vcg
  apply auto
     apply(simp add:modify_ret_n_guarantee Invariant_def)
    apply(simp add:modify_ret_inv)
   apply(simp add:delete_hmlog_guarantee)
  by(simp add:delete_hmlog_inv)

lemma modify_ret_size_guarantee:
  "i < Sys_Config.procs conf \<Longrightarrow>
  procs conf = length (locals_' V) \<Longrightarrow>
  syslog_get_mutex (hmlogs_' V) = Suc i \<Longrightarrow>
  (Normal V, Normal (V\<lparr>locals_' := locals_' V[i := (locals_' V ! i)\<lparr>ret_n := size (logs (hmlogs_' V))\<rparr>], hmlogs_' := syslog_set_mutex (hmlogs_' V) 0\<rparr>)) \<in> Guarantee_part i"
  unfolding Guarantee_part_def Guarantee_health_monitoring_def syslog_get_mutex_def syslog_set_mutex_def
  apply clarify
  by simp

lemma modify_ret_size_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
  s \<in> Invariant \<Longrightarrow>
  s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := size (logs (hmlogs_' s))\<rparr>], hmlogs_' := syslog_set_mutex (hmlogs_' s) 0\<rparr> \<in> Invariant"
proof-
  assume a0: "i < Sys_Config.procs conf"
     and a1: "s \<in> Invariant"
  let ?s = "s\<lparr>locals_' := locals_' s[i := (locals_' s ! i)\<lparr>ret_n := size (logs (hmlogs_' s))\<rparr>],
              hmlogs_' := syslog_set_mutex (hmlogs_' s) 0\<rparr>"
  have len_eq: "length (locals_' s) = length (locals_' ?s)"
    by auto
  have s_inv: "procs conf = length (locals_' s) \<and>
              hmlogmultiset a_hmlog_aux (locals_' s) = hmlogmultiset r_hmlog_aux (locals_' s) + logs (hmlogs_' s)"
    using a1 unfolding Invariant_def by auto
  have inv1: "procs conf = length (locals_' ?s)"
    using s_inv len_eq by linarith
  have i_len: "i < length (locals_' ?s)"
    using a0 inv1 by auto
  have new_ahm1: "a_hmlog_aux (locals_' ?s ! i) = a_hmlog_aux (locals_' s ! i)"
    using i_len by auto
  have new_ahm2: "\<forall>j\<noteq>i. a_hmlog_aux (locals_' ?s ! j) = a_hmlog_aux (locals_' s ! j)"
    using i_len by auto
  have a_aux: "\<forall>j. a_hmlog_aux (locals_' ?s ! j) = a_hmlog_aux (locals_' s ! j)"
    using new_ahm1 new_ahm2 len_eq i_len
    proof -
      show ?thesis
        using new_ahm1 new_ahm2 by fastforce
    qed
  have ahmlog: "hmlogmultiset a_hmlog_aux (locals_' ?s) = hmlogmultiset a_hmlog_aux (locals_' s)"
    using len_eq a_aux by (metis same_hmlog)
  have new_rhm1: "r_hmlog_aux (locals_' ?s ! i) = r_hmlog_aux (locals_' s ! i)"
    using i_len by auto
  have new_rhm2: "\<forall>j\<noteq>i. r_hmlog_aux (locals_' ?s ! j) = r_hmlog_aux (locals_' s ! j)"
    using i_len by auto
  have r_aux: "\<forall>j. r_hmlog_aux (locals_' ?s ! j) = r_hmlog_aux (locals_' s ! j)"
    using new_rhm1 new_rhm2 len_eq i_len
    proof -
      show ?thesis
        using new_rhm1 new_rhm2 by fastforce
    qed
  have rhmlog: "hmlogmultiset r_hmlog_aux (locals_' ?s) = hmlogmultiset r_hmlog_aux (locals_' s)"
    using len_eq r_aux by (metis same_hmlog)
  have hmlog: "logs (hmlogs_' ?s) = logs (hmlogs_' s)"
    unfolding syslog_set_mutex_def by auto
  have inv2: "hmlogmultiset a_hmlog_aux (locals_' ?s) = hmlogmultiset r_hmlog_aux (locals_' ?s) + logs (hmlogs_' ?s)"
    using s_inv ahmlog rhmlog hmlog by auto
  show ?thesis using inv1 inv2 unfolding Invariant_def by auto
qed

lemma ctrl_correct:
  "i < procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> ctrl_hm_log i sat
  [Invariant  \<inter> \<lbrace>evnt (\<acute>locals ! i) = Ctrl_Hm_Event\<rbrace>,
  Rely_part i,
  Guarantee_part i,
  Invariant, UNIV]"
  unfolding ctrl_hm_log_def Let_def
  apply(rule If)
     apply(auto simp add:sta_event_inv)
    apply(auto simp add:reflexive_Guarantee_Part)
   apply(rule conseqPre[where p'="Invariant"])
    apply(rule Basic)
       apply(rule sta_inv, assumption)+
     apply(simp add:modify_ret_n_guarantee Invariant_def)
    apply(auto simp add:modify_ret_inv)
  apply(rule Seq[where q="Invariant \<inter>
                          \<lbrace>evnt (\<acute>locals ! i) = Ctrl_Hm_Event\<rbrace> \<inter>
                          - \<lbrace>part_type (the (partition_conf conf (current i (schedule (\<acute>locals ! i))))) \<noteq> SYSTEM_PARTITION\<rbrace> \<inter>
                          \<lbrace>syslog_get_mutex \<acute>hmlogs = (Suc i)\<rbrace>"], auto simp add:reflexive_Guarantee_Part)
     apply(rule sta_uni sta_not_cond_inv, assumption?)+
   apply(rule Await)
      apply (rule sta_uni sta_not_cond_inv sta_not_cond_inv_mut, assumption?)+
   apply vcg
   apply(auto intro:syslog_get_set_mutex)[1]
    apply(simp add:modify_mutex_guarantee)
   apply(simp add:modify_mutex_inv)
  apply(rule Await)
     apply (rule sta_not_cond_inv_mut sta_inv sta_uni, assumption?)+
  apply vcg
  apply auto
   apply(simp add:modify_ret_size_guarantee Invariant_def)
  by(simp add:modify_ret_size_inv)

subsection {*correctness on the call for each event*}

lemma call_write_correct:
  "i < procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call (Raise_Hm_Event, i) sat
  [Invariant  \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_Hm_Event\<rbrace>,
  Rely_part i,
  Guarantee_part i,
  Invariant, UNIV]"
  apply(rule Call)
  apply(auto simp add:body_write_hm_log reflexive_Guarantee_Part write_correct)
  by(simp add:sta_event_inv)

lemma call_read_correct:
  "i < procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call (Read_Hm_Event, i) sat
  [Invariant  \<inter> \<lbrace>evnt (\<acute>locals ! i) = Read_Hm_Event\<rbrace>,
  Rely_part i,
  Guarantee_part i,
  Invariant, UNIV]"
  apply(rule Call)
  apply(auto simp add:body_read_hm_log reflexive_Guarantee_Part read_correct)
  by(simp add:sta_event_inv)

lemma call_ctrl_correct:
  "i < procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call (Ctrl_Hm_Event, i) sat
  [Invariant  \<inter> \<lbrace>evnt (\<acute>locals ! i) = Ctrl_Hm_Event\<rbrace>,
  Rely_part i,
  Guarantee_part i,
  Invariant, UNIV]"
  apply(rule Call)
  apply(auto simp add:body_ctrl_hm_log reflexive_Guarantee_Part ctrl_correct)
  by(simp add:sta_event_inv)

lemma health_monitoring_execute_correct:
  "i < procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat
  [Invariant,
  Rely_part i,
  Guarantee_part i,
  Invariant, UNIV]"
  unfolding execute_service_def
  apply(rule If, auto simp add:reflexive_Guarantee_Part sta_inv,
        auto dest:call_write_correct)
  apply(rule If, auto simp add:sta_not_event_inv reflexive_Guarantee_Part,
        auto dest:call_write_correct call_read_correct intro:conseqPre)
  apply(rule If, auto simp add:reflexive_Guarantee_Part,
        auto dest:call_write_correct call_read_correct call_ctrl_correct intro:conseqPre)
   apply(auto simp add:Sta_intro sta_not_event sta_not_event_inv)
  apply(rule conseqPre, auto)
  by(rule Skip, auto simp add:sta_inv reflexive_Guarantee_Part)

lemma health_monitoring_execute_parallel:
  "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub>
    (COBEGIN SCHEME [0 \<le> i < procs conf]
      (execute_service i,
      Invariant,
      Rely_part i,
      Guarantee_part i,
      Invariant,UNIV)
    COEND)
    SAT [Invariant,
        Id, {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1},
        Invariant,UNIV]"
  apply(subgoal_tac "procs conf > 0")
   apply(rule Parallel)
        apply(auto simp add:Id_def Rely_def Guar_def)[1]
         apply(simp add:Rely_part_def Rely_health_monitoring_def)[1]
        apply(simp add:Guar_Imp_Rely)[1]
  apply(simp add:Guar_def)[1]
       apply(auto simp add:Guarantee_part_def Guarantee_health_monitoring_def)[1]
      apply(auto simp add:Pre_def)[1]
     apply(auto simp add:Post_def)[1]
    apply(auto simp add:Abr_def)[1]
   apply(auto simp add:Pre_def Rely_def Com_def Guar_def Post_def Abr_def)[1]
   apply(auto intro:conseqPrePost[OF health_monitoring_execute_correct])[1]
  by(auto intro:n_n)

end