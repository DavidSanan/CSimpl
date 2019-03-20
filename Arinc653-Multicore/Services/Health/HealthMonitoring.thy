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
    (\<forall>hm. logs (hmlogs_' x1) + {#hm#} = logs (hmlogs_' y1) \<longrightarrow>
        (\<exists>j\<noteq>i. evnt ((locals_' x1)!j) = Raise_Hm_Event \<and>
               part_type (the (partition_conf conf (current j (schedule ((locals_' x1)!j))))) = SYSTEM_PARTITION \<and>
               evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
               eve ((locals_' x1)!j) = eve ((locals_' y1)!j) \<and>
               logs_mutex (hmlogs_' x1) = j+1 \<and>
               hm_pid hm = current j (schedule ((locals_' x1)!j)) \<and>
               timestamp hm = timer_' x1 \<and>
               hme hm = eve ((locals_' x1)!j) \<and>
               hac hm = hm_action (the (hm_conf_action conf (eve ((locals_' x1)!j))
                                                       (part_type (the (partition_conf conf (current j (schedule ((locals_' x1)!j)))))))) \<and>
               a_hmlog_aux ((locals_' y1)!j) = a_hmlog_aux ((locals_' x1)!j) + {#hm#} \<and>
               r_hmlog_aux ((locals_' x1)!j) = r_hmlog_aux ((locals_' y1)!j))) \<and>
    (\<forall>hm. logs (hmlogs_' x1) = logs (hmlogs_' y1) + {#hm#} \<longrightarrow>
        (\<exists>j\<noteq>i. evnt ((locals_' x1)!j) = Read_Hm_Event \<and>
               part_type (the (partition_conf conf (current j (schedule ((locals_' x1)!j))))) = SYSTEM_PARTITION \<and>
               evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
               logs_mutex (hmlogs_' x1) = j+1 \<and>
               ret_hmlog ((locals_' y1)!j) = hm \<and>
               a_hmlog_aux ((locals_' x1)!j) = a_hmlog_aux ((locals_' y1)!j) \<and>
               r_hmlog_aux ((locals_' y1)!j) = r_hmlog_aux ((locals_' x1)!j) + {#hm#})) \<and>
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
    (\<forall>hm. logs (hmlogs_' x1) + {#hm#} = logs (hmlogs_' y1) \<longrightarrow>
        (evnt ((locals_' x1)!i) = Raise_Hm_Event \<and>
        part_type (the (partition_conf conf (current i (schedule ((locals_' x1)!i))))) = SYSTEM_PARTITION \<and>
        size (logs (hmlogs_' x1)) \<noteq> noele (hmlogs_' x1) \<and>
        eve ((locals_' x1)!i) = eve ((locals_' y1)!i) \<and>
        logs_mutex (hmlogs_' x1) = i+1 \<and>
        hm_pid hm = current i (schedule ((locals_' x1)!i)) \<and>
        timestamp hm = timer_' x1 \<and>
        hme hm = eve ((locals_' x1)!i) \<and>
        hac hm = hm_action (the (hm_conf_action conf (eve ((locals_' x1)!i))
                                                (part_type (the (partition_conf conf (current i (schedule ((locals_' x1)!i)))))))) \<and>
        a_hmlog_aux ((locals_' y1)!i) = a_hmlog_aux ((locals_' x1)!i) + {#hm#} \<and>
        r_hmlog_aux ((locals_' x1)!i) = r_hmlog_aux ((locals_' y1)!i))) \<and>
    (\<forall>hm. logs (hmlogs_' x1) = logs (hmlogs_' y1) + {#hm#} \<longrightarrow>
        (evnt ((locals_' x1)!i) = Read_Hm_Event \<and>
        part_type (the (partition_conf conf (current i (schedule ((locals_' x1)!i))))) = SYSTEM_PARTITION \<and>
        size (logs (hmlogs_' x1)) \<noteq> 0 \<and>
        logs_mutex (hmlogs_' x1) = i+1 \<and>
        ret_hmlog ((locals_' y1)!i) = hm \<and>
        a_hmlog_aux ((locals_' x1)!i) = a_hmlog_aux ((locals_' y1)!i) \<and>
        r_hmlog_aux ((locals_' y1)!i) = r_hmlog_aux ((locals_' x1)!i) + {#hm#})) \<and>
    (logs (hmlogs_' x1) = logs (hmlogs_' y1) \<longrightarrow>
          (a_hmlog_aux ((locals_' x1)!i) = a_hmlog_aux ((locals_' y1)!i) \<and>
          r_hmlog_aux ((locals_' x1)!i) = r_hmlog_aux ((locals_' y1)!i))) \<and>
    (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
        (logs_mutex (hmlogs_' x1) = i+1 \<and>
        (a_hmlog_aux ((locals_' x1)!i) \<noteq> a_hmlog_aux ((locals_' y1)!i) \<or>
        r_hmlog_aux ((locals_' x1)!i) \<noteq> r_hmlog_aux ((locals_' y1)!i)))) \<and>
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
   apply simp
  apply(rule conjI)
   apply auto[1]
  by linarith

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
   apply simp
  apply(rule conjI)
   apply auto[1]
  by linarith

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
   apply simp
  apply(rule conjI)
   apply auto[1]
  by linarith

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

definition Invariant
  where "Invariant \<equiv> {s. procs conf = length (locals_' s) \<and>
                         logs (hmlogs_' s) = hmlogmultiset a_hmlog_aux (locals_' s) - 
                                             hmlogmultiset r_hmlog_aux (locals_' s)}"

lemma Rely_hmlogmultiset:
  assumes a0: "i < Sys_Config.procs conf"
      and a1: "procs conf = length (locals_' x)"
      and a2: "logs (hmlogs_' x) = hmlogmultiset a_hmlog_aux (locals_' x) -
                                   hmlogmultiset r_hmlog_aux (locals_' x)"
      and a3: "(Normal x, Normal y) \<in> Rely_part i"
    shows "procs conf = length (locals_' y) \<and>
           logs (hmlogs_' y) = hmlogmultiset a_hmlog_aux (locals_' y) -
                               hmlogmultiset r_hmlog_aux (locals_' y)"
proof-
  have rely_hm: "Rely_health_monitoring i x y"
    using a3 unfolding Rely_part_def Rely_health_monitoring_def by fastforce 
  have len: "procs conf = length (locals_' y)"
    using a1 rely_hm unfolding Rely_health_monitoring_def by auto
  {assume not_equ: "logs (hmlogs_' x) \<noteq> logs (hmlogs_' y)"
    note b0 = rely_hm[simplified Rely_health_monitoring_def]
    then obtain i where b0:
      "a_hmlog_aux (locals_' x ! i) = a_hmlog_aux (locals_' y ! i) \<and>
       r_hmlog_aux (locals_' x ! i) = r_hmlog_aux (locals_' y ! i) \<and>
      (\<forall>hm. logs (hmlogs_' x) + {#hm#} = logs (hmlogs_' y) \<longrightarrow>
            (\<exists>j. j \<noteq> i \<and>
                 evnt (locals_' x ! j) = Raise_Hm_Event \<and>
                 part_type (the (partition_conf conf (current j (schedule (locals_' x ! j))))) = SYSTEM_PARTITION \<and>
                 evnt (locals_' x ! j) = evnt (locals_' y ! j) \<and>
                 eve (locals_' x ! j) = eve (locals_' y ! j) \<and>
                 logs_mutex (hmlogs_' x) = j + 1 \<and>
                 hm_pid hm = current j (schedule (locals_' x ! j)) \<and>
                 timestamp hm = timer_' x \<and>
                 hme hm = eve (locals_' x ! j) \<and>
                 hac hm = hm_action (the (hm_conf_action conf (eve (locals_' x ! j)) (part_type (the (partition_conf conf (current j (schedule (locals_' x ! j)))))))) \<and>
                 a_hmlog_aux (locals_' y ! j) = a_hmlog_aux (locals_' x ! j) + {#hm#} \<and> r_hmlog_aux (locals_' x ! j) = r_hmlog_aux (locals_' y ! j))) \<and>
      (\<forall>hm. logs (hmlogs_' x) = logs (hmlogs_' y) + {#hm#} \<longrightarrow>
            (\<exists>j. j \<noteq> i \<and>
                 evnt (locals_' x ! j) = Read_Hm_Event \<and>
                 part_type (the (partition_conf conf (current j (schedule (locals_' x ! j))))) = SYSTEM_PARTITION \<and>
                 evnt (locals_' x ! j) = evnt (locals_' y ! j) \<and>
                 logs_mutex (hmlogs_' x) = j + 1 \<and>
                 ret_hmlog (locals_' y ! j) = hm \<and>
                 a_hmlog_aux (locals_' x ! j) = a_hmlog_aux (locals_' y ! j) \<and> r_hmlog_aux (locals_' y ! j) = r_hmlog_aux (locals_' x ! j) + {#hm#}))"
      by auto
    {assume case1: "\<forall>hm. logs (hmlogs_' x) + {#hm#} = logs (hmlogs_' y)"
      then have ?thesis sorry
    }
    moreover
    {assume case2: "\<forall>hm. logs (hmlogs_' x) = logs (hmlogs_' y) + {#hm#}"
      then have ?thesis sorry
    }
    ultimately have ?thesis using not_equ 
    then have ?thesis sorry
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
    have "logs (hmlogs_' y) = hmlogmultiset a_hmlog_aux (locals_' y) - hmlogmultiset r_hmlog_aux (locals_' y)"
      using a0 a1 len a2 b1 equ unfolding hmlogmultiset_def
      proof -
        assume a1: "logs (hmlogs_' x) = fold (\<lambda>h hs. hs + h) (map a_hmlog_aux (locals_' x)) {#} - fold (\<lambda>h hs. hs + h) (map r_hmlog_aux (locals_' x)) {#}"
        have "\<forall>ms msa. (length ms \<noteq> length msa \<or> (\<exists>n<length ms. (ms ! n::hmlog multiset) \<noteq> msa ! n)) \<or> ms = msa"
          by (meson nth_equalityI)
        then obtain nn :: "hmlog multiset list \<Rightarrow> hmlog multiset list \<Rightarrow> nat" where
          f2: "\<forall>ms msa. length ms \<noteq> length msa \<or> nn msa ms < length ms \<and> ms ! nn msa ms \<noteq> msa ! nn msa ms \<or> ms = msa"
          by (metis (no_types))
        have f3: "length (map r_hmlog_aux (locals_' x)) = length (map r_hmlog_aux (locals_' y))"
          using a1 len by (simp add: assms(2))
        have "\<forall>n ls f. \<not> n < length ls \<or> map f ls ! n = (f (ls ! n::locals)::hmlog multiset)"
          using nth_map by blast
        then have f4: "map a_hmlog_aux (locals_' x) = map a_hmlog_aux (locals_' y)"
          using f2 by (metis assms(2) b1 equ len length_map)
        { assume "map r_hmlog_aux (locals_' x) ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)) \<noteq> map r_hmlog_aux (locals_' y) ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x))"
          { assume "map r_hmlog_aux (locals_' x) ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)) \<noteq> r_hmlog_aux (locals_' y ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)))"
            have "nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)) < length (locals_' x) \<and> map r_hmlog_aux (locals_' y) ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)) = r_hmlog_aux (locals_' y ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x))) \<longrightarrow> \<not> nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)) < length (map r_hmlog_aux (locals_' x)) \<or> map r_hmlog_aux (locals_' x) ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)) = map r_hmlog_aux (locals_' y) ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x))"
              using b1 equ by force
            then have "map r_hmlog_aux (locals_' y) ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)) = r_hmlog_aux (locals_' y ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x))) \<longrightarrow> \<not> nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)) < length (map r_hmlog_aux (locals_' x)) \<or> map r_hmlog_aux (locals_' x) ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)) = map r_hmlog_aux (locals_' y) ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x))"
              by force
          }
          then have "\<not> nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)) < length (map r_hmlog_aux (locals_' x)) \<or> map r_hmlog_aux (locals_' x) ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x)) = map r_hmlog_aux (locals_' y) ! nn (map r_hmlog_aux (locals_' y)) (map r_hmlog_aux (locals_' x))"
            using a1 len assms(2) by force
        }
        then have "map r_hmlog_aux (locals_' x) = map r_hmlog_aux (locals_' y)"
          using f3 f2 by blast
        then show "logs (hmlogs_' y) = fold (\<lambda>m ma. ma + m) (map a_hmlog_aux (locals_' y)) {#} - fold (\<lambda>m ma. ma + m) (map r_hmlog_aux (locals_' y)) {#}"
          using f4 a1 equ by presburger
      qed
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
    using Rely_hmlogmultiset a0 a2 a3 y by blast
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