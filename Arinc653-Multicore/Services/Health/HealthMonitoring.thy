theory HealthMonitoring
  imports "../ArincMultiCoreState"
begin

definition Rely_health_monitoring
  where "Rely_health_monitoring i x1 y1 \<equiv>
    length (locals_' x1) = length (locals_' y1) \<and>
    (locals_' x1)!i = (locals_' y1)!i \<and>
    timer_' x1  = timer_' y1"

definition write_hm_log :: "nat \<Rightarrow> (vars_eve,(Evnt\<times>nat),Faults,Events) com"
  where "write_hm_log i \<equiv>
  let p_cur = the o partition_conf conf o current i o schedule in
    IF \<not> (part_type (p_cur (\<acute>locals!i)) = SYSTEM_PARTITION) THEN
      \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
    ELSE
      ((AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
          (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
          ((IF\<^sub>s (size (logs \<acute>hmlogs) = (noele \<acute>hmlogs)) THEN
              \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
           ELSE
              \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := (logs \<acute>hmlogs) +
                                          {#\<lparr>hm_pid = current i (schedule (\<acute>locals!i)),
                                            timestamp = \<acute>timer,
                                            hme = (eve (\<acute>locals!i)),
                                            hac = hm_action (the (hm_conf_action conf (eve (\<acute>locals!i)) (part_type (p_cur (\<acute>locals!i)))))\<rparr>#}\<rparr>;;\<^sub>s
              \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 1\<rparr>]
          FI);;\<^sub>s
          \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0)))
    FI"

definition read_hm_log :: "nat \<Rightarrow> (vars_eve,(Evnt\<times>nat),Faults,Events) com"
  where "read_hm_log i \<equiv>
  let p_cur = the o partition_conf conf o current i o schedule in
    IF \<not> (part_type (p_cur (\<acute>locals!i)) = SYSTEM_PARTITION) THEN
      \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
    ELSE
      ((AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
        (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
        ((IF\<^sub>s (size (logs \<acute>hmlogs) = 0) THEN
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
        ELSE
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_hmlog := (SOME m. m \<in># (logs \<acute>hmlogs)),
                                             ret_n := 1\<rparr>];;\<^sub>s
          \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := (logs \<acute>hmlogs) - {#ret_hmlog(\<acute>locals!i)#}\<rparr>
        FI);;\<^sub>s
        \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0)))
    FI"

definition ctrl_hm_log :: "nat \<Rightarrow> (vars_eve,(Evnt\<times>nat),Faults,Events) com"
  where "ctrl_hm_log i \<equiv>
  let p_cur = the o partition_conf conf o current i o schedule in
    IF \<not> (part_type (p_cur (\<acute>locals!i)) = SYSTEM_PARTITION) THEN
      \<acute>locals :==\<^sub>E\<^sub>V \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
    ELSE
      ((AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
          (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
      (AWAIT True
          (\<acute>locals :==\<^sub>s \<acute>locals[i:=((\<acute>locals!i)\<lparr>ret_n := size (logs \<acute>hmlogs)\<rparr>)];;\<^sub>s
          \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0)))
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


end