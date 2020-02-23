theory HealthMonitoring
  imports "../Partition/PartitionManager"
begin
(* \<forall>i<length (locals_' s). hm_exists conf (hme (i_log((locals_' s)!i))) \<and> *)
definition HM_state_conf :: "'a vars_hm_scheme \<Rightarrow> bool" where
  "HM_state_conf s \<equiv> 
   
       procs conf = length (locals_' s)"
(*

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   ret_n ((locals_' y1)!i) = 1 \<and> i_log ((locals_' y1)!i) \<in># logs (hmlogs_' y1)) \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)\<and>
   (evnt ((locals_' x1)!i) = ReportT_App_Message \<longrightarrow>
      (size (logs (hmlogs_' x1)) < noele (hmlogs_' x1) \<and> i_log ((locals_' y1)!i) \<in># logs (hmlogs_' y1)))  ) \<and>*)
definition Guarantee_part_report where
  "Guarantee_part_report i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  )  "

(*definition Guarantee_part_report where
  "Guarantee_part_report i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)   \<and>
   logs (hmlogs_' y1) = logs (hmlogs_' x1) +  {#i_log (\<acute>locals ! i)#} ) \<and>

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>

  noele (hmlogs_' x1) = noele (hmlogs_' y1)" *)
(*

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   ret_n ((locals_' y1)!i) = 1 ) \<and>*)
definition Guarantee_part_get where
  "Guarantee_part_get i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) 
  "

definition Guarantee_part_raise where
  "Guarantee_part_raise i x1 y1 \<equiv> Guarantee_part_get i x1 y1"

(* definition Rely_part_HM where
  "Rely_part_HM i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j)  ) \<and>

  noele (hmlogs_' x1) = noele (hmlogs_' y1)  \<and> 
 
  (syslog_get_mutex (hmlogs_' x1) = i+1 \<longrightarrow>  
    syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1) \<and>
    logs (hmlogs_' x1) = logs (hmlogs_' y1) )  \<and>
   (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1)) \<longrightarrow>
      (\<exists>i. logs (hmlogs_' y1) = logs (hmlogs_' x1) +  {#i_log (locals_' x1! i)#} \<and> 
        hm_exists conf (hme (i_log (locals_' x1 ! i)))) \<and>
  timer_' x1 = timer_' y1 
" *)

definition Rely_part_HM where
  "Rely_part_HM i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) ) \<and>
 
  (syslog_get_mutex (hmlogs_' x1) = i+1 \<longrightarrow>  
    syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1) \<and>
    logs (hmlogs_' x1) = logs (hmlogs_' y1) )  \<and>   
  timer_' x1 = timer_' y1 
"

(*\<or> PartitionManager.Rely_part_set_mode i x1 y1*)
definition Rely_part where
  "Rely_part i \<equiv>
  {(x,y). \<exists>x1 y1.
    x=Normal x1 \<and> y=Normal y1 \<and> (Rely_part_HM i x1 y1 \<or> x1=y1)
    }"

definition Guarantee_part where
  "Guarantee_part i \<equiv> 
  {(x,y). \<exists>x1 y1.
    x=Normal x1 \<and> y=Normal y1 \<and>
    ((evnt (locals_' x1 !i) = ReportT_App_Message \<longrightarrow> Guarantee_part_report i x1 y1) \<and>
     (evnt (locals_' x1 !i) = Get_Error_Status \<longrightarrow> Guarantee_part_get i x1 y1)\<and>
     (evnt (locals_' x1 !i) = Raise_App_Error \<longrightarrow> Guarantee_part_raise i x1 y1)) \<and>
    (evnt (locals_' x1 !i) \<noteq> ReportT_App_Message \<and>
      evnt (locals_' x1 !i) \<noteq> Get_Error_Status \<and>
      evnt (locals_' x1 !i) \<noteq> Raise_App_Error \<longrightarrow> x1=y1) 
    }"

lemma "(\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and> i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
ret_n((locals_' x1)!j) = ret_n((locals_' y1)!j) " by fastforce

lemma "
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
      (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    ret_n(locals_' y1 !i) = 1 ) \<and>

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
     (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>
i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>

(syslog_get_mutex (hmlogs_' x1) = j+1 \<or> syslog_get_mutex (hmlogs_' y1) = j+1) \<longrightarrow>  
      syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1) \<and>
      logs (hmlogs_' x1) = logs (hmlogs_' y1) 
"by fastforce

lemma "
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
     syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1 ) \<and>

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
     (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>
i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(syslog_get_mutex (hmlogs_' x1) = j+1 \<or> syslog_get_mutex (hmlogs_' y1) = j+1) \<longrightarrow>  
      syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1) \<and>
      logs (hmlogs_' x1) = logs (hmlogs_' y1) 
"by fastforce

lemma "
    (ports_mut (communication_' x1) \<noteq> ports_mut (communication_' y1) \<longrightarrow>
      (ports_mut (communication_' x1) = 0 \<or> ports_mut (communication_' y1) = 0) \<and>
      (ports_mut (communication_' x1) = i+1 \<or> ports_mut (communication_' y1) = i+1))

\<and> i \<noteq>j \<and> x1\<noteq>y1  \<Longrightarrow>

    ports_mut (communication_' x1) = j+1 \<or> ports_mut (communication_' y1) = j+1 \<longrightarrow>
       ports_mut (communication_' x1) = ports_mut (communication_' y1)" 
by fastforce

lemma "
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1) ) \<and>

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
     (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>
i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(syslog_get_mutex (hmlogs_' x1) = j+1 \<or> syslog_get_mutex (hmlogs_' y1) = j+1) \<longrightarrow>  
      syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1) \<and>
      logs (hmlogs_' x1) = logs (hmlogs_' y1)
"by fastforce

lemma "
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) ) \<and>

i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(syslog_get_mutex (hmlogs_' x1) = j+1) \<longrightarrow>  

      logs (hmlogs_' x1) = logs (hmlogs_' y1)
"by fastforce

lemma "

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
     (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>
i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(syslog_get_mutex (hmlogs_' x1) = j+1) \<longrightarrow>  
      syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1)

"by fastforce

definition report_app_message :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com"
  where "report_app_message i \<equiv>
  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
            (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True (
    IF\<^sub>s hm_exists conf (hme (i_log (\<acute>locals ! i)))
    THEN IF\<^sub>s size (logs \<acute>hmlogs) < noele conf 
         THEN \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := logs \<acute>hmlogs + {#i_log (\<acute>locals ! i)#}\<rparr>;;\<^sub>s
           \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>a_hmlog_aux := a_hmlog_aux (\<acute>locals ! i) + {#i_log (\<acute>locals ! i)#}, 
                                          ret_n := 1\<rparr>
         ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr> FI
    ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr> FI;;\<^sub>s
    \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0)
  )"

definition get_error_status :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "get_error_status i \<equiv>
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
              \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_hmlog := (SOME m. m \<subseteq># (logs \<acute>hmlogs) \<and> 
                                                                  size m = i_hmlog_size (\<acute>locals!i))\<rparr>];;\<^sub>s
              \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := (logs \<acute>hmlogs) - ret_hmlog(\<acute>locals!i)\<rparr>;;\<^sub>s
              \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>r_hmlog_aux := (r_hmlog_aux (\<acute>locals!i)) +
                                                                 ret_hmlog (\<acute>locals!i),
                                                  ret_n := 1\<rparr>]
          FI)
       FI);;\<^sub>s
      \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0))"

definition get_a_hmlog :: "hmlog multiset \<Rightarrow> hmlog" where
  "get_a_hmlog hms = (SOME hm. hm \<in># hms)"

definition raise_app_error :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where 
  "raise_app_error i \<equiv> let p_cur = the o partition_conf conf o current i o schedule;
                           ha = (\<lambda>l. hm_action(the (hm_conf_action conf (hme(get_a_hmlog (r_hmlog_aux l))) (part_type (p_cur l))))) in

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
                                                                 ret_hmlog (\<acute>locals!i)\<rparr>]
          ELSE
              \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_hmlog := (SOME m. m \<subseteq># (logs \<acute>hmlogs) \<and> 
                                                                  size m = i_hmlog_size (\<acute>locals!i))\<rparr>];;\<^sub>s
              \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := (logs \<acute>hmlogs) - ret_hmlog(\<acute>locals!i)\<rparr>;;\<^sub>s
              \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>r_hmlog_aux := (r_hmlog_aux (\<acute>locals!i)) +
                                                                 ret_hmlog (\<acute>locals!i)\<rparr>]
          FI);;\<^sub>s
          ( IF\<^sub>s ha(\<acute>locals!i) = IGNORE THEN
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 1\<rparr>]
          FI;;\<^sub>s
          IF\<^sub>s ha(\<acute>locals!i) = SYS_COLD_RESET THEN
            \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := HM_MODULE_RESTART,
                                               in_p_mode := COLD_START,
                                                  ret_n := 1\<rparr>]
          FI;;\<^sub>s
          IF\<^sub>s ha(\<acute>locals!i) = SYS_WARM_RESET THEN
            \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := HM_MODULE_RESTART,
                                               in_p_mode := WARM_START,
                                                  ret_n := 1\<rparr>]
          FI 
            )
       FI);;\<^sub>s
      \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0))
  "
(*
definition raise_app_error :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where 
  "raise_app_error i \<equiv> let p_cur = the o partition_conf conf o current i o schedule;
                           ha = (\<lambda>l. hm_action(the (hm_conf_action conf (hme(get_a_hmlog (r_hmlog_aux l))) (part_type (p_cur l))))) in

      Call (Get_Error_Status, i);;
      
      IF ret_n(\<acute>locals!i) = 0 THEN SKIP
      ELSE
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
        FI 
      FI
  "
*)

primrec events::"Evnt \<Rightarrow> nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where 
    "events ReportT_App_Message m = (report_app_message m)"
  | "events Get_Error_Status m = (get_error_status m)"
  | "events Raise_App_Error m = (raise_app_error m)" (*
  | "events Get_Partition_Status m = PartitionManager.events Get_Partition_Status m"
  | "events Set_Partition_Mode m = PartitionManager.events Set_Partition_Mode m" *)
  

subsection {* mapping from parameterized event to list *}

definition execute_service :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "execute_service i \<equiv> 
  IF evnt ((\<acute>locals)!i) = ReportT_App_Message  THEN    
     Call (ReportT_App_Message,i)
  ELSE IF evnt ((\<acute>locals)!i) = Get_Error_Status  THEN    
     Call (Get_Error_Status,i)  
  ELSE IF evnt ((\<acute>locals)!i) = Raise_App_Error  THEN    
     Call (Raise_App_Error,i)   
  FI FI FI"  
  
definition \<Gamma> :: "(Evnt\<times>nat) \<Rightarrow> ((vars_hm,(Evnt\<times>nat),Faults,Events) com) option" where
  "\<Gamma> \<equiv> (\<lambda> (e,m). if (m<procs conf) then Some (events e m) else None)"
    
subsection {*Properties*}
subsubsection {*Sta*}
lemma HM_state_confImRely: "i < procs conf \<Longrightarrow> 
  Sta (Collect HM_state_conf) (Rely_part i)"
unfolding HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def
by auto

lemma Sta_get_mutes:"i < Sys_Config.procs conf \<Longrightarrow> 
  Sta (Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> 
        \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace>) 
      (Rely_part i)"
unfolding HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def
by auto

lemma UnChangedState_Guarantee:" i < Sys_Config.procs conf \<Longrightarrow> 
  (Normal s, Normal s) \<in> HealthMonitoring.Guarantee_part i"
apply(auto simp add: Guarantee_part_def Guarantee_part_report_def
                        Guarantee_part_get_def Guarantee_part_raise_def)
done

lemma Sta_UNIV:"i < Sys_Config.procs conf \<Longrightarrow> Sta UNIV (HealthMonitoring.Rely_part i)"
by(auto simp add: Sta_def Rely_part_def)

lemma Sta01:"i < Sys_Config.procs conf \<Longrightarrow>
Sta (Collect HM_state_conf \<inter> 
      \<lbrace>\<forall>j<procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> 
      - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
      \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace>)
 (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def)

lemma Sta02: "i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
         \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)

lemma Sta03: "
 i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)

lemma Sta04:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)

lemma Sta05:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)

lemma Sta06: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> 
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)

lemma Sta_NotEqual: "i < Sys_Config.procs conf \<Longrightarrow>
    Sta (\<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)

(**** Sta *****)

lemma "{s. B(s)} \<subseteq> {s. a \<longrightarrow> B(s)}"by blast

named_theorems HMbody

lemma HM_report_body[HMbody]:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma> (ReportT_App_Message, i) = Some (report_app_message i)"
  unfolding \<Gamma>_def by auto

lemma HM_get_body[HMbody]:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma> (Get_Error_Status, i) = Some (get_error_status i)"
  unfolding \<Gamma>_def by auto

lemma HM_raise_body[HMbody]:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma> (Raise_App_Error, i) = Some (raise_app_error i)"
  unfolding \<Gamma>_def by auto

lemma " i < procs conf \<Longrightarrow>
    \<forall>V. \<Gamma>\<^sub>\<not>\<^sub>a\<turnstile> (\<lbrace>part_get_mutex \<acute>partitions (i_partition (\<acute>locals ! i)) = 0\<rbrace> \<inter> {V})
            
              \<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions (i_partition (\<acute>locals ! i)) (Suc i)

              \<lbrace>part_get_mutex \<acute>partitions (i_partition (\<acute>locals ! i)) = Suc i\<rbrace>,

              ({s. (Normal V, Normal s) \<in> Guarantee_part i} \<inter> UNIV)"
apply vcg
apply (auto simp add: PartitionManager.Guarantee_part_def PartitionManager.Guarantee_part_set_mode_def part_state_conf_def 
                     current_def part_exists_def part_get_mutex_def part_set_mutex_def)
done

lemma \<Gamma>_not_a:"i < Sys_Config.procs conf \<Longrightarrow>
    \<forall>V. HealthMonitoring.\<Gamma>\<^sub>\<not>\<^sub>a
           \<turnstile> (Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> \<lbrace>syslog_get_mutex \<acute>hmlogs = 0\<rbrace> \<inter> {V}) \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i + 1)
              ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter>
               (Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace>)),
              ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter> UNIV)"
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )
done

lemma \<Gamma>_not_a1:"i < Sys_Config.procs conf \<Longrightarrow>
    \<forall>V. HealthMonitoring.\<Gamma>\<^sub>\<not>\<^sub>a
           \<turnstile> (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
               \<lbrace>syslog_get_mutex \<acute>hmlogs = 0\<rbrace> \<inter>
               {V})
              \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i + 1)
              ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter>
               (Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace> \<inter>
                \<lbrace>\<forall>j<Sys_Config.procs conf. \<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace>)),
              ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter> UNIV)"
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )
done

lemma "\<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> =
  {s. evnt ((locals_' s) ! i) = ReportT_App_Message}" by blast

lemma GuarSubsRely_s0:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_raise i x1 y1 \<Longrightarrow>  
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
        a01: "Guarantee_part_raise i x1 y1" 
  have a10:"
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
     syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1 ) \<and>

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
     (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and> 

  timer_' x1 = timer_' y1"
    using a01 unfolding Guarantee_part_raise_def Guarantee_part_get_def by simp

  hence a11:"length (locals_' x1) = length (locals_' y1) \<and>
        timer_' x1 = timer_' y1" using a00 by simp
  have a12: "\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j)" using a10 by auto

  have "(logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
     syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1 ) \<and>

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
     (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>
i\<noteq>j \<and> x1\<noteq>y1" using a10 a00 by simp
  hence a13: "(syslog_get_mutex (hmlogs_' x1) = j+1 \<or> syslog_get_mutex (hmlogs_' y1) = j+1) \<longrightarrow>  
      syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1) \<and>
      logs (hmlogs_' x1) = logs (hmlogs_' y1)"  by fastforce
  (*have "ret_n((locals_' x1)!i) = ret_n((locals_' y1)!i)" sorry
  hence "\<forall>k\<noteq>j. ret_n((locals_' x1)!k) = ret_n((locals_' y1)!k)" using a10 by fastforce
  have "ret_n((locals_' x1)!j) = 1 \<longrightarrow> ret_n((locals_' y1)!j) = 1" sorry*)
  thus "Rely_part_HM j x1 y1" unfolding Rely_part_HM_def using a11 a12 a13 by auto
qed

lemma Guarantee_get_EQ_report:
  "Guarantee_part_get i x1 y1 = Guarantee_part_report i x1 y1"
unfolding Guarantee_part_get_def Guarantee_part_report_def by auto

lemma GuarSubsRely_s1:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_get i x1 y1 \<Longrightarrow>  
  Rely_part_HM j x1 y1"
using GuarSubsRely_s0 Guarantee_get_EQ_report unfolding Guarantee_part_raise_def by blast

lemma GuarSubsRely:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<Longrightarrow> 
  Guarantee_part i \<subseteq> Rely_part j"
unfolding Guarantee_part_def Rely_part_def
apply auto 
apply(auto simp add: GuarSubsRely_s0) 
by(auto simp add: GuarSubsRely_s0 Guarantee_get_EQ_report Guarantee_part_raise_def)

lemma GuarImplyRely:
  "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<Longrightarrow> 
  (s,t) \<in> Guarantee_part i \<longrightarrow> (s,t)\<in> Rely_part j"
using GuarSubsRely by blast

lemma Guarantee_Id: " 0 < procs conf \<Longrightarrow> 
  \<Union> (Guarantee_part ` {..<procs conf}) \<subseteq> {x. \<exists>nx. x = Normal nx} \<times> {y. \<exists>ny. y = Normal ny}"
unfolding Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def
apply clarify
apply (rule conjI)+  apply (metis (mono_tags, lifting) mem_Collect_eq)
by (metis (mono_tags, lifting) mem_Collect_eq) 

lemma "Sta (Collect HM_state_conf \<inter> \<lbrace>\<forall>j. \<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace>) 
    (Rely_part i)"
unfolding HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def
by auto  

lemma "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta (Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> 
        \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace>) 
    (Rely_part i)"
unfolding HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def
by auto

lemma \<Gamma>_not_a2_hme_equl_Meta:"
       i < length ls \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow> 
       procs conf = length ls \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
        hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_n := 0\<rparr>] ! j)) \<Longrightarrow> False"
proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls" and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a09: "hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_n := 0\<rparr>] ! j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have " i_log (ls[i := (ls ! i)\<lparr>ret_n := 0\<rparr>] ! j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a09 by auto
qed

lemma \<Gamma>_not_a2_hme_equl:"
  i < length ls \<Longrightarrow>
  j < length ls \<Longrightarrow>
  h \<in> hmconf conf \<Longrightarrow>
  procs conf = length ls \<Longrightarrow>
  evnt (ls ! i) = ReportT_App_Message \<Longrightarrow>
  logs_mutex hm = Suc i \<Longrightarrow>
  \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
  hm_event \<equiv> rec_Health_Monitor_Conf (\<lambda>he _ _. he) \<Longrightarrow>
  (\<And>cfg h_id. hm_exists cfg h_id \<equiv> \<exists>h\<in>hmconf cfg. hm_event h = h_id) \<Longrightarrow> 
  hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_n := 0\<rparr>] ! j)) \<Longrightarrow> False"
proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls"
    "evnt (ls ! i) = ReportT_App_Message" and "logs_mutex hm = Suc i" and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a07: "hm_event \<equiv> rec_Health_Monitor_Conf (\<lambda>he _ _. he)" and
    a08: "\<And>cfg h_id. hm_exists cfg h_id \<equiv> \<exists>h\<in>hmconf cfg. hm_event h = h_id" and
    a09: "hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_n := 0\<rparr>] ! j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have " i_log (ls[i := (ls ! i)\<lparr>ret_n := 0\<rparr>] ! j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a09 by auto
qed

lemma \<Gamma>_not_a2_hme_equl01':"
       i < length ls \<Longrightarrow>
       j < length ls \<Longrightarrow>  
       h \<in> hmconf conf \<Longrightarrow>
       procs conf = length ls \<Longrightarrow>
       evnt (ls ! i) = Get_Error_Status \<Longrightarrow> 
       logs_mutex hm = Suc i \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       logs hm = {#} \<Longrightarrow> 
       hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_n := 0\<rparr>] ! j)) \<Longrightarrow> False"
proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls"
    "evnt (ls ! i) = Get_Error_Status" and "logs_mutex hm = Suc i" and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a07: "logs hm = {#}" and
    a09: "hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_n := 0\<rparr>] ! j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have " i_log (ls[i := (ls ! i)\<lparr>ret_n := 0\<rparr>] ! j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a09 by auto
qed

lemma \<Gamma>_not_a2_hme_equl01:"\<And>locals hmlogs j h.
       i < length locals \<Longrightarrow>
       Sys_Config.procs conf = length locals \<Longrightarrow>
       \<forall>j<length locals. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (locals ! j)) \<Longrightarrow>
       evnt (locals ! i) = Get_Error_Status \<Longrightarrow>
       logs_mutex hmlogs = Suc i \<Longrightarrow> logs hmlogs = {#} \<Longrightarrow> j < length locals \<Longrightarrow> h \<in> hmconf conf \<Longrightarrow> hm_event h = hme (i_log (locals[i := (locals ! i)\<lparr>ret_n := 0\<rparr>] ! j)) \<Longrightarrow> False"
using \<Gamma>_not_a2_hme_equl01' by blast

lemma \<Gamma>_not_a2_hme_equl02:"
       i < length ls \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow>
       procs conf = length ls \<Longrightarrow>
       evnt (ls ! i) = Get_Error_Status \<Longrightarrow>
       logs_mutex hm = Suc i \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       logs hm \<noteq> {#} \<Longrightarrow>
       size (logs hm) \<le> i_hmlog_size (ls ! i) \<Longrightarrow>
       hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, ret_n := Suc 0\<rparr>] ! j)) 
        \<Longrightarrow> False"
proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls"
    "evnt (ls ! i) = Get_Error_Status" and "logs_mutex hm = Suc i" and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a07: "logs hm \<noteq> {#}" and
    a09: "size (logs hm) \<le> i_hmlog_size (ls ! i)" and
    a010: "hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, ret_n := Suc 0\<rparr>] ! j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have " i_log (ls[i := (ls ! i)\<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, ret_n := Suc 0\<rparr>] ! j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a010 by auto
qed

lemma \<Gamma>_not_a2_hme_equl03:"
       i < length ls \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow>
       procs conf = length ls \<Longrightarrow>
       logs_mutex hm = Suc i \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       logs hm \<noteq> {#} \<Longrightarrow>
       \<not> size (logs hm) \<le> i_hmlog_size (ls ! i) \<Longrightarrow>
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), ret_n := Suc 0\<rparr>] !
              j)) \<Longrightarrow>
       False"
proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls"
     "logs_mutex hm = Suc i" and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a07: "logs hm \<noteq> {#}" and
    a09: "\<not> size (logs hm) \<le> i_hmlog_size (ls ! i)" and
    a010: "hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), ret_n := Suc 0\<rparr>] !
              j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have " i_log (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), ret_n := Suc 0\<rparr>] !
              j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a010 by auto
qed


lemma \<Gamma>_not_a2_hme_equl04:"
       i < length ls \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow>
       procs conf = length ls \<Longrightarrow>
       evnt (ls ! i) = Raise_App_Error \<Longrightarrow>
       logs_mutex hm = Suc i \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       logs hm \<noteq> {#} \<Longrightarrow>
       size (logs hm) \<le> i_hmlog_size (ls ! i) \<Longrightarrow>
       hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, ret_n := Suc 0\<rparr>] ! j)) \<Longrightarrow> False"
proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls"
    "evnt (ls ! i) = Raise_App_Error" and "logs_mutex hm = Suc i" and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a07: "logs hm \<noteq> {#}" and
    a09: "size (logs hm) \<le> i_hmlog_size (ls ! i)" and
    a010: "hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, ret_n := Suc 0\<rparr>] ! j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have " i_log (ls[i := (ls ! i)\<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, ret_n := Suc 0\<rparr>] ! j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a010 by auto
qed


lemma \<Gamma>_not_a2_hme_equl05:"
       i < length ls \<Longrightarrow>
       Sys_Config.procs conf = length ls \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       logs_mutex hm = Suc i \<Longrightarrow>
       logs hm \<noteq> {#} \<Longrightarrow>
       size (logs hm) \<le> i_hmlog_size (ls ! i) \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow>
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, in_r_mode := HM_MODULE_RESTART, in_p_mode := COLD_START, ret_n := Suc 0\<rparr>] !
              j)) \<Longrightarrow>
       False"
proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls"
     "logs_mutex hm = Suc i" and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a07: "logs hm \<noteq> {#}" and
    a09: "size (logs hm) \<le> i_hmlog_size (ls ! i)"  and
    a010: "hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, in_r_mode := HM_MODULE_RESTART, in_p_mode := COLD_START, ret_n := Suc 0\<rparr>] !
              j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have " i_log (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, in_r_mode := HM_MODULE_RESTART, in_p_mode := COLD_START, ret_n := Suc 0\<rparr>] !
              j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a010 by auto
qed


lemma \<Gamma>_not_a2_hme_equl06:"
       i < length ls \<Longrightarrow>
       Sys_Config.procs conf = length ls \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       logs_mutex hm = Suc i \<Longrightarrow>
       logs hm \<noteq> {#} \<Longrightarrow>
       size (logs hm) \<le> i_hmlog_size (ls ! i) \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow>
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, in_r_mode := HM_MODULE_RESTART, in_p_mode := WARM_START, ret_n := Suc 0\<rparr>] !
              j)) \<Longrightarrow>
       False"

proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls"
     "logs_mutex hm = Suc i" and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a07: "logs hm \<noteq> {#}" and
    a09: "size (logs hm) \<le> i_hmlog_size (ls ! i)"  and
    a010: "
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, in_r_mode := HM_MODULE_RESTART, in_p_mode := WARM_START, ret_n := Suc 0\<rparr>] !
              j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have " i_log (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm, in_r_mode := HM_MODULE_RESTART, in_p_mode := WARM_START, ret_n := Suc 0\<rparr>] !
              j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a010 by auto
qed


lemma \<Gamma>_not_a2_hme_equl07:"
       i < length ls \<Longrightarrow>
       procs conf = length ls \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       logs_mutex hm = Suc i \<Longrightarrow>
       logs hm \<noteq> {#} \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow> 
  hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm\<rparr>] ! j)) \<Longrightarrow> False"

proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls" and
    "logs_mutex hm = Suc i" and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a07: "logs hm \<noteq> {#}" and
    a09: "hm_event h = hme (i_log (ls[i := (ls ! i)\<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm\<rparr>] ! j)) "
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have " i_log (ls[i := (ls ! i)\<lparr>ret_hmlog := logs hm, r_hmlog_aux := r_hmlog_aux (ls ! i) + logs hm\<rparr>] ! j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a09 by auto
qed


lemma \<Gamma>_not_a2_hme_equl08: "
       i < length ls \<Longrightarrow>
       Sys_Config.procs conf = length ls \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow>
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), ret_n := Suc 0\<rparr>] !
              j)) \<Longrightarrow>
       False"

proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls"  and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a010: "
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), ret_n := Suc 0\<rparr>] !
              j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have " i_log (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), ret_n := Suc 0\<rparr>] !
              j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a010 by auto
qed

lemma \<Gamma>_not_a2_hme_equl09:"
       i < length ls \<Longrightarrow>
       Sys_Config.procs conf = length ls \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow>
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), in_r_mode := HM_MODULE_RESTART,
                    in_p_mode := COLD_START, ret_n := Suc 0\<rparr>] !
              j)) \<Longrightarrow>
       False"
proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls"  and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a010: "
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), in_r_mode := HM_MODULE_RESTART,
                    in_p_mode := COLD_START, ret_n := Suc 0\<rparr>] !
              j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have "i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), in_r_mode := HM_MODULE_RESTART,
                    in_p_mode := COLD_START, ret_n := Suc 0\<rparr>] !
              j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a010 by auto
qed


lemma \<Gamma>_not_a2_hme_equl010:"
       i < length ls \<Longrightarrow>
       Sys_Config.procs conf = length ls \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow>
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), in_r_mode := HM_MODULE_RESTART,
                    in_p_mode := WARM_START, ret_n := Suc 0\<rparr>] !
              j)) \<Longrightarrow>
       False"
proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls"  and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a010: "
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), in_r_mode := HM_MODULE_RESTART,
                    in_p_mode := WARM_START, ret_n := Suc 0\<rparr>] !
              j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have "i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), in_r_mode := HM_MODULE_RESTART,
                    in_p_mode := WARM_START, ret_n := Suc 0\<rparr>] !
              j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a010 by auto
qed

lemma \<Gamma>_not_a2_hme_equl011:"
       i < length ls \<Longrightarrow>
       Sys_Config.procs conf = length ls \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow>
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i))\<rparr>] !
              j)) \<Longrightarrow>
       False"
proof-
  assume "i < length ls" and "j < length ls" and "h \<in> hmconf conf" and "procs conf = length ls"  and
    a06: "\<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j))" and
    a010: "
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i))\<rparr>] !
              j))"
  have "hm_event h \<noteq> hme (i_log (ls ! j))" 
    using a06 `procs conf = length ls` `h \<in> hmconf conf` `j < length ls` by auto
  have "i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i))\<rparr>] !
              j) =
         i_log (ls ! j)" 
    apply(cases "i=j") apply auto  using \<open>i < length ls\<close> by auto
  thus False
  using \<open>hm_event h \<noteq> hme (i_log (ls ! j))\<close> a010 by auto
qed

lemma \<Gamma>_not_a2: "i < Sys_Config.procs conf \<Longrightarrow>
  \<forall>V. 
  \<Gamma>\<^sub>\<not>\<^sub>a \<turnstile> (Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> 
          \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace> \<inter> \<lbrace>True\<rbrace> \<inter> 
          \<lbrace>\<forall>j<Sys_Config.procs conf. \<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace> \<inter> {V})
    IF\<^sub>s hm_exists conf (hme (i_log (\<acute>locals ! i)))
    THEN IF\<^sub>s size (logs \<acute>hmlogs) < noele conf
         THEN \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := logs \<acute>hmlogs + {#i_log (\<acute>locals ! i)#}\<rparr>;;\<^sub>s
           \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>a_hmlog_aux := a_hmlog_aux (\<acute>locals ! i) + {#i_log (\<acute>locals ! i)#}, ret_n := 1\<rparr>
         ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr> FI
    ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr> FI;;\<^sub>s
    \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0
    ({s. (Normal V, Normal s) \<in> Guarantee_part i} \<inter> \<lbrace>\<forall>j < procs conf. \<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace>),
    ({s. (Normal V, Normal s) \<in> Guarantee_part i} \<inter> UNIV)"

apply vcg
apply(auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def     
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )
using hm_event_def hm_exists_def apply auto
using \<Gamma>_not_a2_hme_equl apply blast
done

lemma report_sat:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
    (IF\<^sub>s hm_exists conf (hme (i_log (\<acute>locals ! i))) THEN 
      IF\<^sub>s size (logs \<acute>hmlogs) < noele conf THEN 
        \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := logs \<acute>hmlogs + {#i_log (\<acute>locals ! i)#}\<rparr>;;\<^sub>s
        \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>a_hmlog_aux := a_hmlog_aux (\<acute>locals ! i) + {#i_log (\<acute>locals ! i)#}, ret_n := 1\<rparr>
      ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr> 
      FI
     ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr> 
    FI;;\<^sub>s
    \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0)  
  sat [Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
        \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace> \<inter> 
        \<lbrace>\<forall>j < procs conf.\<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace>, 
      Rely_part i, Guarantee_part i, 
      \<lbrace>\<forall>j < procs conf.\<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace>,UNIV]"
apply(rule Await)
apply(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using \<Gamma>_not_a2 apply auto
done

lemma NotReportEV01_True_Get:"i < Sys_Config.procs conf \<Longrightarrow>
  \<forall>V. \<Gamma>\<^sub>\<not>\<^sub>a 
  \<turnstile> 
  (Collect HM_state_conf \<inter> 
    \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> 
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
    \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
    \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace> \<inter> \<lbrace>True\<rbrace> \<inter> {V})
  IF\<^sub>s size (logs \<acute>hmlogs) = 0 THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr>
  ELSE IF\<^sub>s size (logs \<acute>hmlogs) \<le> i_hmlog_size (\<acute>locals ! i)
       THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_hmlog := logs \<acute>hmlogs\<rparr>;;\<^sub>s \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := {#}\<rparr>;;\<^sub>s
         \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals ! i) + ret_hmlog (\<acute>locals ! i), ret_n := 1\<rparr>
       ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_hmlog := SOME m. m \<subseteq># logs \<acute>hmlogs \<and> size m = i_hmlog_size (\<acute>locals ! i)\<rparr>;;\<^sub>s
         \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := logs \<acute>hmlogs - ret_hmlog (\<acute>locals ! i)\<rparr>;;\<^sub>s
         \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals ! i) + ret_hmlog (\<acute>locals ! i), ret_n := 1\<rparr>
       FI
  FI;;\<^sub>s
  \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0
  ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter> 
  \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace>),
  ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter> UNIV)"
apply vcg
apply(auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def    
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)
using \<Gamma>_not_a2_hme_equl01 apply metis[1]
using \<Gamma>_not_a2_hme_equl02 apply metis[1]
using \<Gamma>_not_a2_hme_equl03 apply blast
done

lemma \<Gamma>_c:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> report_app_message i
  sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>j < procs conf.\<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace> \<inter>
        \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace>, 
    Rely_part i, Guarantee_part i, 
  \<lbrace>\<forall>j < procs conf.\<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace>,UNIV]"
unfolding report_app_message_def
apply (rule Seq[of _ _ _ _ _ _ _ _ 
        "Collect HM_state_conf \<inter>  \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
          \<lbrace>syslog_get_mutex \<acute>hmlogs = i+1\<rbrace> \<inter>
        \<lbrace>\<forall>j < procs conf.\<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace>"])
apply(auto simp add: Sta_def Rely_part_def)[1]
apply(auto simp add: Sta_def Rely_part_def HM_state_conf_def Rely_part_HM_def)[1]
apply(auto simp add: Guarantee_part_def Guarantee_part_report_def
                        Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply(rule Await)
apply(auto simp add: Sta_def Rely_part_def HM_state_conf_def Rely_part_HM_def)[1]
apply(auto simp add: Sta_def Rely_part_def HM_state_conf_def Rely_part_HM_def)[1]
apply(auto simp add: Sta_def Rely_part_def HM_state_conf_def Rely_part_HM_def)[1]
using \<Gamma>_not_a1 apply fastforce[1]
using report_sat  apply auto
done

lemma "i < procs conf \<Longrightarrow> (Get_Error_Status, i) \<in> dom HealthMonitoring.\<Gamma>"
 by (simp add: HM_get_body HoareCon.lookup_Some_in_dom)

lemma "i < Sys_Config.procs conf \<Longrightarrow> Sta UNIV (HealthMonitoring.Rely_part i)"
by(auto simp add: Sta_def Rely_part_def)[1]

lemma NotReportEV01_True:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
  ( IF\<^sub>s size (logs \<acute>hmlogs) = 0 THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr>
    ELSE IF\<^sub>s size (logs \<acute>hmlogs) \<le> i_hmlog_size (\<acute>locals ! i)
         THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_hmlog := logs \<acute>hmlogs\<rparr>;;\<^sub>s \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := {#}\<rparr>;;\<^sub>s
           \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals ! i) + ret_hmlog (\<acute>locals ! i), ret_n := 1\<rparr>
         ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_hmlog := SOME m. m \<subseteq># logs \<acute>hmlogs \<and> size m = i_hmlog_size (\<acute>locals ! i)\<rparr>;;\<^sub>s
           \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := logs \<acute>hmlogs - ret_hmlog (\<acute>locals ! i)\<rparr>;;\<^sub>s
           \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals ! i) + ret_hmlog (\<acute>locals ! i), ret_n := 1\<rparr>
         FI
    FI;;\<^sub>s
    \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0 )  
  sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter>
               - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
               \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
               \<lbrace>syslog_get_mutex \<acute>hmlogs =
                i +
                1\<rbrace>, HealthMonitoring.Rely_part
                     i, HealthMonitoring.Guarantee_part i, \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace>,UNIV]"
apply(rule Await)
using Sta02 apply auto[1]
using Sta_NotEqual apply auto[1]
using Sta_UNIV apply auto[1]
using NotReportEV01_True_Get apply auto[1]
done

lemma NotReportEV01_01:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> the (\<Gamma> (Get_Error_Status, i)) 
  sat 
  [Collect HM_state_conf \<inter> 
    \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace>, 
  Rely_part i, Guarantee_part i, 
  \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace>,UNIV]"
unfolding HM_get_body apply auto
unfolding get_error_status_def
apply (rule Seq [of _ _ _ _ _ _ _ _ 
        "Collect HM_state_conf \<inter> 
    \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter>
      - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
      \<lbrace>syslog_get_mutex \<acute>hmlogs = i+1\<rbrace>"])
apply(auto simp add: Sta_def Rely_part_def)[1]
apply(auto simp add: Sta_def Rely_part_def HM_state_conf_def Rely_part_HM_def)[1]
using UnChangedState_Guarantee apply auto[1]
apply(rule Await)
using Sta01 apply auto[1]
using Sta02 apply auto[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
using NotReportEV01_True by blast

lemma NotReportEV01:" i < procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> Call (Get_Error_Status, i) 
  sat 
  [Collect HM_state_conf \<inter> 
    \<lbrace>\<forall>j<procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
    \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace>, 
  Rely_part i, Guarantee_part i, 
  \<lbrace>\<forall>j<procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace>,UNIV]"
apply(rule Call)
apply(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def)[1]
using UnChangedState_Guarantee apply auto[1]
apply (simp add: HM_get_body HoareCon.lookup_Some_in_dom)[1]
using NotReportEV01_01 
by meson


lemma NotReportEV02_True_Nota:"i < Sys_Config.procs conf \<Longrightarrow>
    \<forall>V. HealthMonitoring.\<Gamma>\<^sub>\<not>\<^sub>a
           \<turnstile> (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
               - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
               \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
               \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace> \<inter>
               \<lbrace>True\<rbrace> \<inter>
               {V})
              IF\<^sub>s size (logs \<acute>hmlogs) = 0 THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr>
              ELSE IF\<^sub>s size (logs \<acute>hmlogs) \<le> i_hmlog_size (\<acute>locals ! i)
                   THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_hmlog := logs \<acute>hmlogs\<rparr>;;\<^sub>s \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := {#}\<rparr>;;\<^sub>s
                     \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals ! i) + ret_hmlog (\<acute>locals ! i)\<rparr>
                   ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_hmlog := SOME m. m \<subseteq># logs \<acute>hmlogs \<and> size m = i_hmlog_size (\<acute>locals ! i)\<rparr>;;\<^sub>s
                     \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := logs \<acute>hmlogs - ret_hmlog (\<acute>locals ! i)\<rparr>;;\<^sub>s
                     \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals ! i) + ret_hmlog (\<acute>locals ! i)\<rparr>
                   FI;;\<^sub>s
                (IF\<^sub>s hm_action
                     (the (hm_conf_action conf (hme (get_a_hmlog (r_hmlog_aux (\<acute>locals ! i)))) (part_type ((the \<circ> partition_conf conf \<circ> current i \<circ> schedule) (\<acute>locals ! i))))) =
                    IGNORE
                 THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 1\<rparr> ELSE SKIP\<^sub>s FI;;\<^sub>s
                 IF\<^sub>s hm_action
                     (the (hm_conf_action conf (hme (get_a_hmlog (r_hmlog_aux (\<acute>locals ! i)))) (part_type ((the \<circ> partition_conf conf \<circ> current i \<circ> schedule) (\<acute>locals ! i))))) =
                    SYS_COLD_RESET
                 THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>in_r_mode := HM_MODULE_RESTART, in_p_mode := COLD_START, ret_n := 1\<rparr> ELSE SKIP\<^sub>s FI;;\<^sub>s
                 IF\<^sub>s hm_action
                     (the (hm_conf_action conf (hme (get_a_hmlog (r_hmlog_aux (\<acute>locals ! i)))) (part_type ((the \<circ> partition_conf conf \<circ> current i \<circ> schedule) (\<acute>locals ! i))))) =
                    SYS_WARM_RESET
                 THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>in_r_mode := HM_MODULE_RESTART, in_p_mode := WARM_START, ret_n := 1\<rparr> ELSE SKIP\<^sub>s FI)
              FI;;\<^sub>s
              \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0
              ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace>),
              ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter> UNIV)"

apply vcg
apply(auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def     
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )
using \<Gamma>_not_a2_hme_equl_Meta apply metis[1]
using \<Gamma>_not_a2_hme_equl04 apply metis[1]
using \<Gamma>_not_a2_hme_equl05 apply metis[1]
using \<Gamma>_not_a2_hme_equl06 apply metis[1]
using \<Gamma>_not_a2_hme_equl07 apply metis[1]
using \<Gamma>_not_a2_hme_equl08 apply blast[1]
using \<Gamma>_not_a2_hme_equl09 apply blast[1]
using \<Gamma>_not_a2_hme_equl010 apply blast[1]
using \<Gamma>_not_a2_hme_equl011 apply blast[1]
done

lemma "
       i < length ls \<Longrightarrow>
       Sys_Config.procs conf = length ls \<Longrightarrow>
       \<forall>j<length ls. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (ls ! j)) \<Longrightarrow>
       j < length ls \<Longrightarrow>
       h \<in> hmconf conf \<Longrightarrow>
       hm_event h =
       hme (i_log
             (ls
              [i := (ls ! i)
                 \<lparr>ret_hmlog := SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i),
                    r_hmlog_aux := r_hmlog_aux (ls ! i) + (SOME m. m \<subseteq># logs hm \<and> size m = i_hmlog_size (ls ! i)), ret_n := Suc 0\<rparr>] !
              j)) \<Longrightarrow>
       False" using \<Gamma>_not_a2_hme_equl08 apply blast

lemma NotReportEV02_True:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
  ( IF\<^sub>s size (logs \<acute>hmlogs) = 0 THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr>
    ELSE IF\<^sub>s size (logs \<acute>hmlogs) \<le> i_hmlog_size (\<acute>locals ! i)
       THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_hmlog := logs \<acute>hmlogs\<rparr>;;\<^sub>s \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := {#}\<rparr>;;\<^sub>s
         \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals ! i) + ret_hmlog (\<acute>locals ! i)\<rparr>
       ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_hmlog := SOME m. m \<subseteq># logs \<acute>hmlogs \<and> size m = i_hmlog_size (\<acute>locals ! i)\<rparr>;;\<^sub>s
         \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := logs \<acute>hmlogs - ret_hmlog (\<acute>locals ! i)\<rparr>;;\<^sub>s
         \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals ! i) + ret_hmlog (\<acute>locals ! i)\<rparr>
       FI;;\<^sub>s
    (IF\<^sub>s hm_action
         (the (hm_conf_action conf (hme (get_a_hmlog (r_hmlog_aux (\<acute>locals ! i))))
                (part_type ((the \<circ> partition_conf conf \<circ> current i \<circ> schedule) (\<acute>locals ! i))))) =
        IGNORE
     THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 1\<rparr> ELSE SKIP\<^sub>s FI;;\<^sub>s
     IF\<^sub>s hm_action
         (the (hm_conf_action conf (hme (get_a_hmlog (r_hmlog_aux (\<acute>locals ! i))))
                (part_type ((the \<circ> partition_conf conf \<circ> current i \<circ> schedule) (\<acute>locals ! i))))) =
        SYS_COLD_RESET
     THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>in_r_mode := HM_MODULE_RESTART, in_p_mode := COLD_START, ret_n := 1\<rparr> ELSE SKIP\<^sub>s FI;;\<^sub>s
     IF\<^sub>s hm_action
         (the (hm_conf_action conf (hme (get_a_hmlog (r_hmlog_aux (\<acute>locals ! i))))
                (part_type ((the \<circ> partition_conf conf \<circ> current i \<circ> schedule) (\<acute>locals ! i))))) =
        SYS_WARM_RESET
     THEN \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>in_r_mode := HM_MODULE_RESTART, in_p_mode := WARM_START, ret_n := 1\<rparr> ELSE SKIP\<^sub>s FI)
  FI;;\<^sub>s
  \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0)  sat 
  [Collect HM_state_conf \<inter> 
    \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
      \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
    \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace>, 
  Rely_part i, Guarantee_part i, 
  \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace>,UNIV]"
apply (rule Await)
using Sta05 apply auto[1]
using Sta06 apply auto[1]
using Sta_UNIV apply auto[1]
using NotReportEV02_True_Nota apply auto
done

lemma NotReportEV02_01:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
    the (\<Gamma> (Raise_App_Error, i)) sat 
  [Collect HM_state_conf \<inter> 
    \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
      \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace>, 
  Rely_part i, Guarantee_part i, 
  \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace>,UNIV]"
unfolding HM_raise_body apply auto
unfolding raise_app_error_def Let_def
apply (rule Seq [of _ _ _ _ _ _ _ _ 
        "Collect HM_state_conf \<inter> 
    \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
      \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
      \<lbrace>syslog_get_mutex \<acute>hmlogs = i+1\<rbrace>"])
apply(auto simp add: Sta_def Rely_part_def)[1]
apply(auto simp add: Sta_def Rely_part_def HM_state_conf_def Rely_part_HM_def)[1]
using UnChangedState_Guarantee apply auto[1]
apply(rule Await)
using Sta03 apply auto[1]
using Sta04 apply auto[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
using NotReportEV02_True by blast

lemma NotReportEV02_CallRaise:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> Call (Raise_App_Error, i) 
  sat 
  [Collect HM_state_conf \<inter> 
    \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
      \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace>, 
  Rely_part i, Guarantee_part i, 
  \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace>,UNIV]"
apply(rule Call)
apply(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def)[1]
using UnChangedState_Guarantee apply auto[1]
apply (simp add: HM_raise_body HoareCon.lookup_Some_in_dom)[1]
using NotReportEV02_01 
by meson

lemma NotReportEV02_Skip:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> SKIP sat 
[Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) =
                                               Raise_App_Error\<rbrace>, HealthMonitoring.Rely_part
                                                                  i, HealthMonitoring.Guarantee_part
                                                                      i, \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace>,UNIV]"
apply (rule conseqPre) 
apply (rule Skip)
apply(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def)[1]
using UnChangedState_Guarantee apply auto[1]
by auto

lemma NotReportEV02:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
    IF evnt (\<acute>locals ! i) = Raise_App_Error THEN Call (Raise_App_Error, i)
    FI sat 
  [Collect HM_state_conf \<inter> 
    \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace>, 
    Rely_part i, Guarantee_part i, 
  \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace>,UNIV]"
apply (rule If)
apply(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def)[1]
using UnChangedState_Guarantee apply auto[1]
using NotReportEV02_CallRaise apply auto[1]
using NotReportEV02_Skip apply auto
done

lemma NotReportEV: "i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
    IF evnt (\<acute>locals ! i) = Get_Error_Status THEN 
      Call (Get_Error_Status, i)
    ELSE IF evnt (\<acute>locals ! i) = Raise_App_Error THEN 
      Call (Raise_App_Error, i) 
          FI
    FI sat 
  [Collect HM_state_conf \<inter> \<lbrace>\<forall>j<procs conf. \<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace>, 
    Rely_part i, Guarantee_part i, 
    \<lbrace>\<forall>j<Sys_Config.procs conf. \<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace>,UNIV]"
apply(rule If)
apply (auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def)
using UnChangedState_Guarantee apply auto[1]
using NotReportEV01 apply (auto simp add: Rely_part_def Rely_part_HM_def)[1]
using NotReportEV02 apply (auto simp add: Rely_part_def Rely_part_HM_def)
done

lemma execute_sat: "i < procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i 
  sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>j < procs conf.\<not> hm_exists conf (hme (i_log(\<acute>locals!j)))\<rbrace>, 
  Rely_part i, Guarantee_part i, 
  \<lbrace>\<forall>j < procs conf. \<not> hm_exists conf (hme (i_log(\<acute>locals!j)))\<rbrace>,UNIV]"
unfolding execute_service_def
apply(rule If)
apply(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def)[1]
apply(auto simp add: Guarantee_part_def Guarantee_part_report_def
                        Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply(rule Call)
apply(auto simp add:Sta_def HM_state_conf_def hm_exists_def hm_event_def Rely_part_def
                    Rely_part_HM_def)[1]
apply(auto simp add: Guarantee_part_def Guarantee_part_report_def
                        Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply(auto simp add: \<Gamma>_def)[1]
using \<Gamma>_c using HM_report_body apply simp[1]
using NotReportEV apply auto
done

lemma Part_not_conds:
"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  (COBEGIN SCHEME [0 \<le> i < procs conf]
  (execute_service i, 
    {s. HM_state_conf s} \<inter> \<lbrace>\<forall>j < procs conf. \<not> hm_exists conf (hme (i_log(\<acute>locals!j)))\<rbrace>,  
    Rely_part i, Guarantee_part i, 
    \<lbrace>\<forall>j < procs conf. \<not> hm_exists conf (hme (i_log(\<acute>locals!j)))\<rbrace>,
    UNIV)
  COEND)
  SAT 
    [{s. HM_state_conf s} \<inter> \<lbrace>\<forall>j < procs conf. \<not> hm_exists conf (hme (i_log(\<acute>locals!j)))\<rbrace>, 
      {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> y1=x1}, 
      {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, 
      \<lbrace>\<forall>j < procs conf. \<not> hm_exists conf (hme (i_log(\<acute>locals!j)))\<rbrace>,
      UNIV]"    
apply (subgoal_tac "procs conf>0") unfolding Let_def                  
apply (rule Parallel)
apply(auto simp add: Rely_def Guar_def)[1]  
apply (auto simp add: Rely_part_def)[1] 
using GuarImplyRely apply blast
apply(simp add:Guar_def)[1]
apply(simp add: Guarantee_Id)[1]
apply(auto simp add:Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1]
apply(auto simp add:Pre_def)[1]
apply(auto simp add:Post_def)[1] 
apply(auto simp add:Abr_def)[1]
apply(auto simp add:Pre_def Rely_def Com_def Guar_def Post_def Abr_def)[1]
using execute_sat apply simp 
by(auto intro:n_n)

   
(*
lemma report_sat:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
  (IF\<^sub>s hm_exists conf (hme (i_log (\<acute>locals ! i)))
  THEN IF\<^sub>s size (logs \<acute>hmlogs) < noele conf
       THEN \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := logs \<acute>hmlogs + {#i_log (\<acute>locals ! i)#}\<rparr>;;\<^sub>s
         \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>a_hmlog_aux := a_hmlog_aux (\<acute>locals ! i) + {#i_log (\<acute>locals ! i)#}, ret_n := 1\<rparr>
       ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr> FI
  ELSE \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr> FI;;\<^sub>s
  \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0  )
sat 
  [Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> 
    \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace>, 
    Rely_part i, Guarantee_part i, 
    \<lbrace>let p_cur = the \<circ> partition_conf conf \<circ> current i \<circ> schedule; ha = \<lambda>l. hm_action (the (hm_conf_action conf (hme (get_a_hmlog (r_hmlog_aux l))) (part_type (p_cur l))))
         in (evnt (\<acute>locals ! i) = ReportT_App_Message \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs) \<and>
            (evnt (\<acute>locals ! i) = Get_Error_Status \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow> size (logs \<acute>hmlogs) < noele conf) \<and>
            (evnt (\<acute>locals ! i) = Raise_App_Error \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow>
             (ha (\<acute>locals ! i) = SYS_COLD_RESET \<longrightarrow> in_r_mode (\<acute>locals ! i) = HM_MODULE_RESTART \<and> in_p_mode (\<acute>locals ! i) = COLD_START) \<and>
             (ha (\<acute>locals ! i) = SYS_WARM_RESET \<longrightarrow> in_r_mode (\<acute>locals ! i) = HM_MODULE_RESTART \<and> in_p_mode (\<acute>locals ! i) = WARM_START))\<rbrace>,UNIV]"
apply(rule Await)
apply(fastforce intro: Sta_get_mutes)[1]

sorry

lemma \<Gamma>_c:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> report_app_message i sat 
  [Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace>, 
    Rely_part i, Guarantee_part i, 
    \<lbrace>let p_cur = the \<circ> partition_conf conf \<circ> current i \<circ> schedule; ha = \<lambda>l. hm_action (the (hm_conf_action conf (hme (get_a_hmlog (r_hmlog_aux l))) (part_type (p_cur l))))
         in (evnt (\<acute>locals ! i) = ReportT_App_Message \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs) \<and>
            (evnt (\<acute>locals ! i) = Get_Error_Status \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow> size (logs \<acute>hmlogs) < noele conf) \<and>
            (evnt (\<acute>locals ! i) = Raise_App_Error \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow>
             (ha (\<acute>locals ! i) = SYS_COLD_RESET \<longrightarrow> in_r_mode (\<acute>locals ! i) = HM_MODULE_RESTART \<and> in_p_mode (\<acute>locals ! i) = COLD_START) \<and>
             (ha (\<acute>locals ! i) = SYS_WARM_RESET \<longrightarrow> in_r_mode (\<acute>locals ! i) = HM_MODULE_RESTART \<and> in_p_mode (\<acute>locals ! i) = WARM_START))\<rbrace>,UNIV] "
unfolding report_app_message_def
apply (rule Seq[of _ _ _ _ _ _ _ _ 
        "Collect HM_state_conf \<inter>  \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
          \<lbrace>syslog_get_mutex \<acute>hmlogs = i+1\<rbrace>"])
apply(auto simp add: Sta_def Rely_part_def)[1]
apply(auto simp add: Sta_def Rely_part_def HM_state_conf_def Rely_part_HM_def)[1]
apply(auto simp add: Guarantee_part_def Guarantee_part_report_def
                        Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply(rule Await)
apply(auto simp add: Sta_def Rely_part_def HM_state_conf_def Rely_part_HM_def)[1]
apply(auto simp add: Sta_def Rely_part_def HM_state_conf_def Rely_part_HM_def)[1]
apply(auto simp add: Sta_def Rely_part_def HM_state_conf_def Rely_part_HM_def)[1]
using \<Gamma>_not_a apply fastforce[1]
using report_sat apply auto
done

lemma execute_sat: "i < Sys_Config.procs conf \<Longrightarrow>
         HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> HealthMonitoring.execute_service
                                        i sat [Collect
                                                HM_state_conf, HealthMonitoring.Rely_part
                                                                i, HealthMonitoring.Guarantee_part
                                                                    i, \<lbrace>let p_cur = the \<circ> partition_conf conf \<circ> current i \<circ> schedule; ha = \<lambda>l. hm_action (the (hm_conf_action conf (hme (get_a_hmlog (r_hmlog_aux l))) (part_type (p_cur l))))
         in (evnt (\<acute>locals ! i) = ReportT_App_Message \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs) \<and>
            (evnt (\<acute>locals ! i) = Get_Error_Status \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow> size (logs \<acute>hmlogs) < noele conf) \<and>
            (evnt (\<acute>locals ! i) = Raise_App_Error \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow>
             (ha (\<acute>locals ! i) = SYS_COLD_RESET \<longrightarrow> in_r_mode (\<acute>locals ! i) = HM_MODULE_RESTART \<and> in_p_mode (\<acute>locals ! i) = COLD_START) \<and>
             (ha (\<acute>locals ! i) = SYS_WARM_RESET \<longrightarrow> in_r_mode (\<acute>locals ! i) = HM_MODULE_RESTART \<and> in_p_mode (\<acute>locals ! i) = WARM_START))\<rbrace>,UNIV]"
unfolding execute_service_def
apply(rule If)
using HM_state_confImRely apply auto[1]
apply(auto simp add: Guarantee_part_def Guarantee_part_report_def
                        Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply(rule Call)
apply(auto simp add:Sta_def HM_state_conf_def hm_exists_def hm_event_def Rely_part_def
                    Rely_part_HM_def)[1]
apply(auto simp add: Guarantee_part_def Guarantee_part_report_def
                        Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply(auto simp add: \<Gamma>_def)[1]
using \<Gamma>_c using HM_report_body  
apply simp[1]

sorry  
lemma Part_not_conds:
"
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  (COBEGIN SCHEME [0 \<le> i < procs conf]
  (execute_service i, 
    {s. HM_state_conf s},  
    Rely_part i, Guarantee_part i, 
    \<lbrace>let p_cur = the o partition_conf conf o current i o schedule;
    ha = (\<lambda>l. hm_action(the (hm_conf_action conf (hme(get_a_hmlog (r_hmlog_aux l))) (part_type (p_cur l))))) in
    (evnt (\<acute>locals ! i) = ReportT_App_Message \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs) \<and>
            (evnt (\<acute>locals ! i) = Get_Error_Status \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow> size (logs \<acute>hmlogs) < noele conf) \<and>
            (evnt (\<acute>locals ! i) = Raise_App_Error \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow>
             (ha (\<acute>locals ! i) = SYS_COLD_RESET \<longrightarrow> in_r_mode (\<acute>locals ! i) = HM_MODULE_RESTART \<and> in_p_mode (\<acute>locals ! i) = COLD_START) \<and>
             (ha (\<acute>locals ! i) = SYS_WARM_RESET \<longrightarrow> in_r_mode (\<acute>locals ! i) = HM_MODULE_RESTART \<and> in_p_mode (\<acute>locals ! i) = WARM_START))
    \<rbrace>,
    UNIV)
  COEND)
  SAT 
    [{s. HM_state_conf s}, 
      {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> y1=x1}, 
      {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, 
      \<lbrace>\<forall>i. let p_cur = the o partition_conf conf o current i o schedule;
    ha = (\<lambda>l. hm_action(the (hm_conf_action conf (hme(get_a_hmlog (r_hmlog_aux l))) (part_type (p_cur l))))) in
      (0 \<le> i \<and> i  < procs conf) \<longrightarrow> 
        (evnt (\<acute>locals ! i) = ReportT_App_Message \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs) \<and>
            (evnt (\<acute>locals ! i) = Get_Error_Status \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow> size (logs \<acute>hmlogs) < noele conf) \<and>
            (evnt (\<acute>locals ! i) = Raise_App_Error \<and> ret_n (\<acute>locals ! i) = 1 \<longrightarrow>
             (ha (\<acute>locals ! i) = SYS_COLD_RESET \<longrightarrow> in_r_mode (\<acute>locals ! i) = HM_MODULE_RESTART \<and> in_p_mode (\<acute>locals ! i) = COLD_START) \<and>
             (ha (\<acute>locals ! i) = SYS_WARM_RESET \<longrightarrow> in_r_mode (\<acute>locals ! i) = HM_MODULE_RESTART \<and> in_p_mode (\<acute>locals ! i) = WARM_START)) \<rbrace>,
      UNIV]"    
apply (subgoal_tac "procs conf>0") unfolding Let_def                  
apply (rule Parallel)
apply(auto simp add: Rely_def Guar_def)[1]  
apply (auto simp add: Rely_part_def)[1] 
using GuarImplyRely apply blast
apply(simp add:Guar_def)[1]
apply(simp add: Guarantee_Id)[1]
apply(auto simp add:Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1]
apply(auto simp add:Pre_def)[1]
apply(auto simp add:Post_def)[1] 
apply(auto simp add:Abr_def)[1]
apply(auto simp add:Pre_def Rely_def Com_def Guar_def Post_def Abr_def)[1]
using execute_sat apply simp 
by(auto intro:n_n)
*)
(*




(*\<forall>hmlg \<in># logs (hmlogs_' s). hm_exists conf (hme hmlg) \<and>
 
*)
definition HM_state_conf :: "'a vars_hm_scheme \<Rightarrow> bool" where
  "HM_state_conf s \<equiv> 
    \<forall>i<length (locals_' s). hm_exists conf (hme (i_log((locals_' s)!i))) \<and> 
      noele(hmlogs_' s) >0 \<and> procs conf = length (locals_' s)"
(*\<and>
  (syslog_get_mutex (hmlogs_' x1)  \<noteq> syslog_get_mutex (hmlogs_' y1)  \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1)  = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1))*)
definition Guarantee_part_report where
  "Guarantee_part_report i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  r_hmlog_aux ((locals_' x1)!i) = r_hmlog_aux ((locals_' y1)!i) \<and>
  noele (hmlogs_' x1) = noele (hmlogs_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and> timer_' x1 = timer_' y1 "
 
definition Guarantee_part_get where
  "Guarantee_part_get i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log ((locals_' x1)!i) = i_log ((locals_' y1)!i) \<and>
  a_hmlog_aux ((locals_' x1)!i) = a_hmlog_aux ((locals_' y1)!i) \<and>
  noele (hmlogs_' x1) = noele (hmlogs_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and> timer_' x1 = timer_' y1"

definition Guarantee_part_raise where
  "Guarantee_part_raise i x1 y1 \<equiv>
  Guarantee_part_get i x1 y1"
(*
  (\<forall>p. (part_exists (partitions_' x1) p = part_exists (partitions_' y1) p)) \<and>
  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j)\<and>
      a_hmlog_aux ((locals_' x1)!j) = a_hmlog_aux ((locals_' x1)!j) \<and>
      r_hmlog_aux ((locals_' x1)!j) = r_hmlog_aux ((locals_' x1)!j) \<and>
      ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' x1)!j)) \<and>*)
definition Rely_part_HM where
  "Rely_part_HM i x1 y1 \<equiv>
  (locals_' x1)!i = (locals_' y1)!i \<and>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  (\<forall>j\<noteq>i. (locals_' x1)!j = (locals_' y1)!j) \<and> timer_' x1 = timer_' y1 \<and>
  i_log ((locals_' x1)!i) = i_log ((locals_' y1)!i) \<and>
  noele (hmlogs_' x1) = noele (hmlogs_' y1)"

(*\<or> PartitionManager.Rely_part_set_mode i x1 y1*)
definition Rely_part where
  "Rely_part i \<equiv>
  {(x,y). \<exists>x1 y1.
    x=Normal x1 \<and> y=Normal y1 \<and> (Rely_part_HM i x1 y1 \<or> x1=y1)
    }"

definition Guarantee_part where
  "Guarantee_part i \<equiv> 
  {(x,y). \<exists>x1 y1.
    x=Normal x1 \<and> y=Normal y1 \<and>
    ((evnt (locals_' x1 !i) = ReportT_App_Message \<longrightarrow> Guarantee_part_report i x1 y1) \<and>
     (evnt (locals_' x1 !i) = Get_Error_Status \<longrightarrow> Guarantee_part_get i x1 y1)\<and>
     (evnt (locals_' x1 !i) = Raise_App_Error \<longrightarrow> Guarantee_part_raise i x1 y1)) \<and>
    (evnt (locals_' x1 !i) \<noteq> ReportT_App_Message \<and>
      evnt (locals_' x1 !i) \<noteq> Get_Error_Status \<and>
      evnt (locals_' x1 !i) \<noteq> Raise_App_Error \<longrightarrow> x1=y1) 
    }"



*)
end