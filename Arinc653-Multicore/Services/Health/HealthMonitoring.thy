theory HealthMonitoring
  imports "../ArincMultiCoreState" "../Partition/PartitionManager"
begin

definition insert_hm_log :: "nat \<Rightarrow> (vars_part,(Evnt\<times>nat),Faults,Events) com"
  where "insert_hm_log i \<equiv>
  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
          (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
          ((IF\<^sub>s size (logs \<acute>hmlogs) \<noteq> (noele \<acute>hmlogs) THEN
              \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := (logs \<acute>hmlogs) + {#i_log(\<acute>locals!i)#}\<rparr>;;\<^sub>s
              \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>a_hmlog_aux := (a_hmlog_aux (\<acute>locals!i)) + {#i_log(\<acute>locals!i)#}\<rparr>]
           FI);;\<^sub>s
          \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0))"

definition write_hm_log :: "nat \<Rightarrow> (vars_part,(Evnt\<times>nat),Faults,Events) com"
  where "write_hm_log i \<equiv>
  let p_cur = the o partition_conf conf o current i o schedule;
      ha = (\<lambda>l. hm_action(the (hm_conf_action conf (hme(i_log l)) (part_type (p_cur l))))) in
    IF hm_exists conf (hme(i_log(\<acute>locals!i))) THEN
      insert_hm_log i
    ELSE
      \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
    FI;;
    IF ha(\<acute>locals!i) = IGNORE THEN
      \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 1\<rparr>]
    FI;;
    IF ha(\<acute>locals!i) = SYS_COLD_RESET THEN
      \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := HM_MODULE_RESTART,
                                         in_p_mode := COLD_START\<rparr>];;
      Call (Set_Partition_Mode, i)
    FI;;
    IF ha(\<acute>locals!i) = SYS_WARM_RESET THEN
      \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := HM_MODULE_RESTART,
                                         in_p_mode := WARM_START\<rparr>];;
      Call (Set_Partition_Mode, i)
    FI"

definition read_hm_log :: "nat \<Rightarrow> (vars_part,(Evnt\<times>nat),Faults,Events) com"
  where "read_hm_log i \<equiv>
  let p_cur = the o partition_conf conf o current i o schedule in
    IF \<not>(part_type (p_cur (\<acute>locals!i)) = SYSTEM_PARTITION) THEN
      \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
    ELSE
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
          (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
        ((IF\<^sub>s (size (logs \<acute>hmlogs) = 0) THEN
            \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
         ELSE
            (IF\<^sub>s size (logs \<acute>hmlogs) \<le> i_hmlog_size (\<acute>locals!i) THEN
                \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_hmlog := (logs \<acute>hmlogs)\<rparr>];;\<^sub>s
                \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := {#}\<rparr>;;\<^sub>s
                \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>r_hmlog_aux := (r_hmlog_aux (\<acute>locals!i)) +
                                                                   ret_hmlog (\<acute>locals!i),
                                                    ret_n := 1\<rparr>]
            ELSE
                \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_hmlog := (SOME m. m \<subseteq># (logs \<acute>hmlogs) \<and> size m = i_hmlog_size (\<acute>locals!i))\<rparr>];;\<^sub>s
                \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := (logs \<acute>hmlogs) - ret_hmlog(\<acute>locals!i)\<rparr>;;\<^sub>s
                \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>r_hmlog_aux := (r_hmlog_aux (\<acute>locals!i)) +
                                                                   ret_hmlog (\<acute>locals!i),
                                                    ret_n := 1\<rparr>]
            FI)
         FI);;\<^sub>s
        \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0))
    FI"

definition ctrl_hm_log :: "nat \<Rightarrow> (vars_part,(Evnt\<times>nat),Faults,Events) com"
  where "ctrl_hm_log i \<equiv>
  let p_cur = the o partition_conf conf o current i o schedule in
    IF \<not>(part_type (p_cur (\<acute>locals!i)) = SYSTEM_PARTITION) THEN
      \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
    ELSE
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
          (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
          (\<acute>locals :==\<^sub>s \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := size (logs \<acute>hmlogs)\<rparr>)];;\<^sub>s
          \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0))
    FI"

end