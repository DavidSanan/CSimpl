theory HealthMonitoring
  imports "../Partition/PartitionManager"
begin
(* \<and> 
  (\<forall>i j.  i \<noteq> j \<longrightarrow> cur_par ((locals_' s) ! j) \<noteq> cur_par ((locals_' s) ! i))*)
(* \<and>
  (\<forall>i. part_get_mutex (partitions_' s) (cur_par ((locals_' s)! i)) = Suc i \<longrightarrow>
       (\<forall>j. cur_par ((locals_' s)! j) = cur_par ((locals_' s)! i) \<longrightarrow>
            part_get_mutex (partitions_' s) (cur_par ((locals_' s)! j)) = 0))*)
definition HM_state_conf :: "'a vars_hm_scheme \<Rightarrow> bool" where
  "HM_state_conf s \<equiv> 
  procs conf = length (locals_' s)"

definition Guarantee_part_create where
  "Guarantee_part_create i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  in_mr_mode ((locals_' x1)!i) = in_mr_mode ((locals_' y1)!i) \<and>
  in_mp_mode ((locals_' x1)!i) = in_mp_mode ((locals_' y1)!i) \<and>
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>  
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>             
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  hm_table_mutex (hm_error_' x1) = hm_table_mutex (hm_error_' y1) \<and>
  (partitions_' x1) = (partitions_' y1) \<and>

  logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and>
  get_logs_mutex (hmlogs_' x1) = get_logs_mutex (hmlogs_' y1)\<and>

  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   \<not> exist_error_handler (hm_error_' x1) \<and> exist_error_handler (hm_error_' y1)) \<and>
   
  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   (get_handler_mutex (hm_error_' x1) = i+1 \<and> get_handler_mutex (hm_error_' y1) = 0)) \<and>

  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) = 0 \<or> get_handler_mutex (hm_error_' y1) = 0) \<and>
    (get_handler_mutex (hm_error_' x1) = i+1 \<or> get_handler_mutex (hm_error_' y1) = i+1))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)
"

definition Guarantee_part_report where
  "Guarantee_part_report i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  in_mr_mode ((locals_' x1)!i) = in_mr_mode ((locals_' y1)!i) \<and>
  in_mp_mode ((locals_' x1)!i) = in_mp_mode ((locals_' y1)!i) \<and>
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>  
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  hm_table_mutex (hm_error_' x1) = hm_table_mutex (hm_error_' y1) \<and>
  get_handler_mutex (hm_error_' x1) = get_handler_mutex (hm_error_' y1) \<and>
  (partitions_' x1) = (partitions_' y1) \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) = 0)) \<and>
  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)  "

definition Guarantee_part_raise where
  "Guarantee_part_raise i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>

  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) = 0 \<or> get_handler_mutex (hm_error_' y1) = 0) \<and>
    (get_handler_mutex (hm_error_' x1) = i+1 \<or> get_handler_mutex (hm_error_' y1) = i+1)) \<and>

  (\<not> exist_error_handler (hm_error_' x1) \<longrightarrow>
    ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>  
    logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and>
    get_logs_mutex (hmlogs_' x1) = get_logs_mutex (hmlogs_' y1)\<and>

  (hm_table_mutex (hm_error_' x1) \<noteq> hm_table_mutex (hm_error_' y1) \<longrightarrow>
    (hm_table_mutex (hm_error_' x1) = 0 \<or> hm_table_mutex (hm_error_' y1) = 0)\<and>
    (hm_table_mutex (hm_error_' x1) = i+1 \<or> hm_table_mutex (hm_error_' y1) = i+1)) \<and> 
 
   ( (in_mr_mode ((locals_' x1)!i) \<noteq> in_mr_mode ((locals_' y1)!i) \<or>
      in_mp_mode ((locals_' x1)!i) \<noteq> in_mp_mode ((locals_' y1)!i)) \<longrightarrow> 
      (hm_table_mutex (hm_error_' x1) = i+1 \<and> hm_table_mutex (hm_error_' y1) = 0))  \<and>
  (partitions_' x1) = (partitions_' y1)) \<and>

  (exist_error_handler (hm_error_' x1) \<longrightarrow>
  hm_table_mutex (hm_error_' x1) = hm_table_mutex (hm_error_' y1) \<and>

  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) =i+1)\<and>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) =0)) \<and>
  ((logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<or>
    ret_hmlog ((locals_' x1)!i) \<noteq> ret_hmlog ((locals_' y1)!i)) \<longrightarrow>  
      get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) =0) \<and>

  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) \<longrightarrow>
   (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = 0\<or>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = 0)\<and>
    (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = i+1\<or>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = i+1)) \<and>

  ((in_r_mode ((locals_' x1)!i) \<noteq> in_r_mode ((locals_' y1)!i) \<or>
    in_p_mode ((locals_' x1)!i) \<noteq> in_p_mode ((locals_' y1)!i)) \<longrightarrow> 
      (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = i+1 \<and>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = 0))\<and>
  (\<forall>p_id. p_id \<noteq> (cur_par ((locals_' x1)!i)) \<longrightarrow> 
          (partitions_' x1) p_id = (partitions_' y1) p_id) ) \<and>

  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) = 0 \<or> get_handler_mutex (hm_error_' y1) = 0) \<and>
    (get_handler_mutex (hm_error_' x1) = i+1 \<or> get_handler_mutex (hm_error_' y1) = i+1))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"

definition Guarantee_part_handler where
  "Guarantee_part_handler i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_mr_mode ((locals_' x1)!i) = in_mr_mode ((locals_' y1)!i) \<and>
  in_mp_mode ((locals_' x1)!i) = in_mp_mode ((locals_' y1)!i) \<and>
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)  \<and>
  hm_table_mutex (hm_error_' x1) = hm_table_mutex (hm_error_' y1) \<and>
  get_handler_mutex (hm_error_' x1) = get_handler_mutex (hm_error_' y1) \<and>
  (\<forall>p_id. p_id \<noteq> (cur_par ((locals_' x1)!i)) \<longrightarrow> 
          (partitions_' x1) p_id = (partitions_' y1) p_id) \<and>

  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) =i+1)\<and>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) =0)) \<and>
  ((logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<or>
    ret_hmlog ((locals_' x1)!i) \<noteq> ret_hmlog ((locals_' y1)!i)) \<longrightarrow>  
      get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) =0) \<and>

  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) \<longrightarrow>
   (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = 0\<or>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = 0)\<and>
    (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = i+1\<or>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = i+1)) \<and>

  ((in_r_mode ((locals_' x1)!i) \<noteq> in_r_mode ((locals_' y1)!i) \<or>
    in_p_mode ((locals_' x1)!i) \<noteq> in_p_mode ((locals_' y1)!i)) \<longrightarrow> 
      (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = i+1 \<and>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = 0))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"

definition Guarantee_part_get where
  "Guarantee_part_get i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  in_mr_mode ((locals_' x1)!i) = in_mr_mode ((locals_' y1)!i) \<and>
  in_mp_mode ((locals_' x1)!i) = in_mp_mode ((locals_' y1)!i) \<and>
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  hm_table_mutex (hm_error_' x1) = hm_table_mutex (hm_error_' y1) \<and>
  get_handler_mutex (hm_error_' x1) = get_handler_mutex (hm_error_' y1) \<and>
  (partitions_' x1) = (partitions_' y1) \<and>

  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) =i+1)\<and>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) =0)) \<and>
  ((logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<or>
    ret_hmlog ((locals_' x1)!i) \<noteq> ret_hmlog ((locals_' y1)!i)) \<longrightarrow>  
      get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) =0)\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"

definition Guarantee_part_table where
  "Guarantee_part_table i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>  
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>
  logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)\<and>
  get_handler_mutex (hm_error_' x1) = get_handler_mutex (hm_error_' y1) \<and>
  (partitions_' x1) = (partitions_' y1) \<and>

  logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and>
  get_logs_mutex (hmlogs_' x1) = get_logs_mutex (hmlogs_' y1)\<and>

  (hm_table_mutex (hm_error_' x1) \<noteq> hm_table_mutex (hm_error_' y1) \<longrightarrow>
    (hm_table_mutex (hm_error_' x1) = 0 \<or> hm_table_mutex (hm_error_' y1) = 0)\<and>
    (hm_table_mutex (hm_error_' x1) = i+1 \<or> hm_table_mutex (hm_error_' y1) = i+1)) \<and> 
 
   ( (in_mr_mode ((locals_' x1)!i) \<noteq> in_mr_mode ((locals_' y1)!i) \<or>
      in_mp_mode ((locals_' x1)!i) \<noteq> in_mp_mode ((locals_' y1)!i)) \<longrightarrow> 
      (hm_table_mutex (hm_error_' x1) = i+1 \<and> hm_table_mutex (hm_error_' y1) = 0))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"
(*
  ((\<forall>j. evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
        evnt ((locals_' x1)!j) = Create_Error_Handler) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<subset># logs (hmlogs_' y1)))\<and>

  ((\<forall>j. evnt ((locals_' x1)!j) \<noteq> ReportT_App_Message) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1)))*)

definition Rely_part_HM where
  "Rely_part_HM i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  in_mr_mode ((locals_' x1)!i) = in_mr_mode ((locals_' y1)!i) \<and>
  in_mp_mode ((locals_' x1)!i) = in_mp_mode ((locals_' y1)!i) \<and>
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and> 
  timer_' x1 = timer_' y1 \<and> 

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
      i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j) \<and>
      cur_par (locals_' x1!j) = cur_par (locals_' y1!j)) \<and>

  ((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)) \<and>

  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    get_logs_mutex (hmlogs_' x1) \<noteq> i+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> i+1) \<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) \<noteq> i+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> i+1)) \<and>

  (hm_table_mutex (hm_error_' x1) \<noteq> hm_table_mutex (hm_error_' y1) \<longrightarrow>
    hm_table_mutex (hm_error_' x1) \<noteq> i+1 \<and> hm_table_mutex (hm_error_' y1) \<noteq> i+1) \<and>

  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) \<longrightarrow>
    part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) \<noteq> i+1 \<and>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) \<noteq> i+1) \<and>
   
  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   (get_handler_mutex (hm_error_' x1) \<noteq> i+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> i+1)) \<and>
  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) \<noteq> i+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> i+1))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)
  "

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
     (evnt (locals_' x1 !i) = Get_Error_Status \<longrightarrow> Guarantee_part_get i x1 y1) \<and>
     (evnt (locals_' x1 !i) = Raise_App_Error \<longrightarrow> Guarantee_part_raise i x1 y1) \<and>
     (evnt (locals_' x1 !i) = Create_Error_Handler \<longrightarrow> Guarantee_part_create i x1 y1) \<and>
     (evnt (locals_' x1 !i) = Error_Handler \<longrightarrow> Guarantee_part_handler i x1 y1) \<and>
     (evnt (locals_' x1 !i) = Hm_Config_Table \<longrightarrow> Guarantee_part_table i x1 y1)  ) \<and>
    (evnt (locals_' x1 !i) \<noteq> ReportT_App_Message \<and>
      evnt (locals_' x1 !i) \<noteq> Get_Error_Status \<and>
      evnt (locals_' x1 !i) \<noteq> Raise_App_Error \<and>
      evnt (locals_' x1 !i) \<noteq> Create_Error_Handler \<and>
      evnt (locals_' x1 !i) \<noteq> Error_Handler \<and>
      evnt (locals_' x1 !i) \<noteq> Hm_Config_Table \<longrightarrow> x1=y1) 
    }"

lemma "
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) = 0)) \<and>
  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1)) \<Longrightarrow>
  i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1) \<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1))"
 by auto


lemma "
  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1)) \<Longrightarrow>
  i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1) " by auto

lemma "(exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
      \<not> exist_error_handler (hm_error_' x1)  \<and> exist_error_handler (hm_error_' y1) )  \<Longrightarrow>
  ((exist_error_handler (hm_error_' x1) ) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1))" by fastforce

lemma "
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
      (get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) = 0) \<and>
    ret_n(locals_' y1 !i) = 1 ) \<and>

  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
     (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1)  ) \<and>
i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>

(get_logs_mutex (hmlogs_' x1) = j+1 \<or> get_logs_mutex (hmlogs_' y1) = j+1) \<longrightarrow>  
      get_logs_mutex (hmlogs_' x1) = get_logs_mutex (hmlogs_' y1) \<and>
      logs (hmlogs_' x1) = logs (hmlogs_' y1) 
"by fastforce

lemma "
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
     get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1 ) \<and>

  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
     (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1)  ) \<and>
i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(get_logs_mutex (hmlogs_' x1) = j+1 \<or> get_logs_mutex (hmlogs_' y1) = j+1) \<longrightarrow>  
      get_logs_mutex (hmlogs_' x1) = get_logs_mutex (hmlogs_' y1) \<and>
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
   (get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) = 0) ) \<and>

i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(get_logs_mutex (hmlogs_' x1) = j+1) \<longrightarrow>  

      logs (hmlogs_' x1) = logs (hmlogs_' y1)
"by fastforce

lemma "
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1) ) \<and>

  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
     (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1)  ) \<and>
i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(get_logs_mutex (hmlogs_' x1) = j+1 \<or> get_logs_mutex (hmlogs_' y1) = j+1) \<longrightarrow>  
      get_logs_mutex (hmlogs_' x1) = get_logs_mutex (hmlogs_' y1) \<and>
      logs (hmlogs_' x1) = logs (hmlogs_' y1)
"by fastforce

lemma "

  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
     (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1)  ) \<and>
i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(get_logs_mutex (hmlogs_' x1) = j+1) \<longrightarrow>  
      get_logs_mutex (hmlogs_' x1) = get_logs_mutex (hmlogs_' y1)

"by fastforce
(*(AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (part_get_mutex \<acute>partitions (cur_par (\<acute>locals!i)) = 0)
            (\<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions  (cur_par (\<acute>locals!i)) (i+1)));; 

IF\<^sub>s part_get_mode \<acute>partitions (cur_par (\<acute>locals!i)) = NORMAL THEN 
       \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := INVALID_MODE\<rparr>]
    ELSE*)
definition CREATE_ERROR_HANDLER :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "CREATE_ERROR_HANDLER i \<equiv> 
  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (get_handler_mutex \<acute>hm_error = 0 )
            (\<acute>hm_error :==\<^sub>s set_handler_mutex \<acute>hm_error (i+1)));; 

  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
    (IF\<^sub>s  (exist_error_handler \<acute>hm_error) THEN
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
    ELSE \<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr>exist_error_handler := True\<rparr>;;\<^sub>s
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := NO_ERROR\<rparr>] 
    FI;;\<^sub>s
    \<acute>hm_error :==\<^sub>s set_handler_mutex \<acute>hm_error 0))"
  
definition REPORT_APP_MSG :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "REPORT_APP_MSG i \<equiv>
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (get_logs_mutex \<acute>hmlogs  = 0)
            (\<acute>hmlogs :==\<^sub>s set_logs_mutex  \<acute>hmlogs (i+1)));;

    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True    
      (IF\<^sub>s size (logs \<acute>hmlogs) < logs_max_length \<acute>hmlogs THEN
        \<acute>hmlogs :==\<^sub>s insert_log \<acute>hmlogs (i_log (\<acute>locals ! i));;\<^sub>s
        \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i) \<lparr>a_hmlog_aux := a_hmlog_aux (\<acute>locals ! i) + {#i_log (\<acute>locals ! i)#}, 
                                                      RETURN_CODE := NO_ERROR\<rparr>
      ELSE 
        \<acute>hmlogs :==\<^sub>s delete_then_insert \<acute>hmlogs (i_log (\<acute>locals ! i));;\<^sub>s
        \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i) \<lparr>a_hmlog_aux := a_hmlog_aux (\<acute>locals ! i) + {#i_log (\<acute>locals ! i)#}, 
                                                      RETURN_CODE := NO_ERROR\<rparr> 
      FI;;\<^sub>s

      \<acute>hmlogs :==\<^sub>s set_logs_mutex \<acute>hmlogs 0))
  "

definition RAISE_APP_ERROR :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where 
  "RAISE_APP_ERROR i \<equiv>
    IF \<not>i_proc (\<acute>locals!i) = ERROR_PROCESSES  THEN
      \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := INVALID_PARAM\<rparr>]
    ELSE   
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (get_handler_mutex \<acute>hm_error = 0 )
                 (\<acute>hm_error :==\<^sub>s set_handler_mutex \<acute>hm_error (i+1)));;

      IF \<not>exist_error_handler \<acute>hm_error THEN

          Call (Hm_Config_Table, i)
      
      ELSE Call (Error_Handler, i) 
      FI;;

      \<acute>hm_error :== set_handler_mutex \<acute>hm_error 0
      
    FI
"

definition error_handler :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "error_handler i \<equiv>

    Call (Get_Error_Status, i);;

    IF part_exists \<acute>partitions (cur_par (\<acute>locals!i)) THEN
  
      (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (part_get_mutex \<acute>partitions (cur_par (\<acute>locals!i)) = 0)
              (\<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions  (cur_par (\<acute>locals!i)) (i+1)));;
  
      AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True 
        (IF\<^sub>s part_get_mode \<acute>partitions (cur_par (\<acute>locals!i)) = COLD_START THEN
            \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := PARTITION_RESTART,
                                                in_p_mode := (SOME md. md \<noteq> WARM_START)\<rparr>]
        ELSE IF\<^sub>s part_get_mode \<acute>partitions (cur_par (\<acute>locals!i)) = NORMAL THEN
            \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := PARTITION_RESTART,
                                                in_p_mode := (SOME md. md \<noteq> NORMAL)\<rparr>]
        FI FI;;\<^sub>s
        \<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions (cur_par (\<acute>locals!i)) 0)
    FI
  "

definition GET_ERROR_STATUS :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "GET_ERROR_STATUS i \<equiv>
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (get_logs_mutex \<acute>hmlogs = 0)
              (\<acute>hmlogs :==\<^sub>s set_logs_mutex  \<acute>hmlogs (i+1)));;
    AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
      (IF\<^sub>s size (logs \<acute>hmlogs)  = 0 THEN              
            \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
       ELSE
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_hmlog := (SOME lg. lg \<in># logs \<acute>hmlogs)\<rparr>];;\<^sub>s
          \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := logs \<acute>hmlogs - {#ret_hmlog (\<acute>locals!i)#}\<rparr>;;\<^sub>s
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals!i) +
                                                             {#ret_hmlog (\<acute>locals!i)#},
                                              RETURN_CODE := NO_ERROR\<rparr>]
       FI;;\<^sub>s
      \<acute>hmlogs :==\<^sub>s set_logs_mutex  \<acute>hmlogs 0)
"
lemma "((A \<longrightarrow>C) \<and> (B \<longrightarrow>C)) = (A \<or> B) \<longrightarrow> C" by auto

definition HM_CONFIG_TABLE ::"nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "HM_CONFIG_TABLE i \<equiv>
  IF \<not> exist_error_id (i_log(\<acute>locals!i)) THEN
    \<acute>locals ! i :== (\<acute>locals ! i) \<lparr>RETURN_CODE := NOT_AVAILABLE\<rparr>
  ELSE
  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (hm_table_mutex \<acute>hm_error = 0)
          (\<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr>hm_table_mutex := i+1\<rparr>));;

  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True    
    (IF\<^sub>s process_lvl_hmaction (action_of_hm(get_hm_by_id (i_log(\<acute>locals!i)))) THEN
      \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i) \<lparr>RETURN_CODE := NO_ACTION\<rparr>
    ELSE IF\<^sub>s partition_lvl_hmaction (action_of_hm(get_hm_by_id (i_log(\<acute>locals!i)))) THEN  
      \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_mr_mode := PARTITION_RESTART,
                                         in_mp_mode := 
                    case part_get_mode \<acute>partitions (cur_par (\<acute>locals!i)) of 
                          COLD_START \<Rightarrow> (SOME md. md \<noteq> WARM_START) |
                              NORMAL \<Rightarrow> (SOME md. md \<noteq> NORMAL),
                                          RETURN_CODE := NO_ERROR\<rparr>]
    ELSE IF\<^sub>s module_lvl_hmaction (action_of_hm(get_hm_by_id (i_log(\<acute>locals!i)))) THEN 
      \<acute>locals :==\<^sub>s (case restart_action(action_of_hm(get_hm_by_id (i_log(\<acute>locals!i)))) of
                    IGNORE \<Rightarrow> \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>] |
                  SHUTDOWN \<Rightarrow> \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_mp_mode := IDLE,RETURN_CODE := NO_ERROR\<rparr>] |
                     RESET \<Rightarrow> \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_mr_mode := PARTITION_RESTART,
                                                    in_mp_mode :=  (case (part_get_mode \<acute>partitions (cur_par (\<acute>locals!i))) of
                                                          NORMAL \<Rightarrow> WARM_START |
                                                      WARM_START \<Rightarrow> COLD_START |
                                                      COLD_START \<Rightarrow> COLD_START),
                                                    RETURN_CODE := NO_ERROR\<rparr>])
    FI FI FI;;\<^sub>s
    
    \<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr>hm_table_mutex := 0\<rparr>)) 
  FI"

term "{#x \<in># M. True#}"
value "{#e. e \<in># P #}"
definition logs_get_log :: " (int\<Rightarrow>nat)set" where
  "logs_get_log \<equiv> {f::(int\<Rightarrow>nat). f (1::int) = 0}"

definition logs_get_log1 :: "int multiset" where
  "logs_get_log1 \<equiv> (SOME M. set_mset M = {(1::int)})"

primrec events::"Evnt \<Rightarrow> nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where 
    "events ReportT_App_Message m = (REPORT_APP_MSG m)"
  | "events Get_Error_Status m = (GET_ERROR_STATUS m)"
  | "events Raise_App_Error m = (RAISE_APP_ERROR m)"
  | "events Create_Error_Handler m = (CREATE_ERROR_HANDLER m)"
  | "events Error_Handler m = (error_handler m)" 
  | "events Hm_Config_Table m = (HM_CONFIG_TABLE m)"
  
subsection {* mapping from parameterized event to list *}

definition execute_service :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "execute_service i \<equiv> 
  IF evnt ((\<acute>locals)!i) = ReportT_App_Message  THEN    
     Call (ReportT_App_Message,i)
  ELSE IF evnt ((\<acute>locals)!i) = Get_Error_Status  THEN    
     Call (Get_Error_Status,i)  
  ELSE IF evnt ((\<acute>locals)!i) = Raise_App_Error  THEN    
     Call (Raise_App_Error,i)   
  ELSE IF evnt ((\<acute>locals)!i) = Create_Error_Handler  THEN    
     Call (Create_Error_Handler,i)   
  ELSE IF evnt ((\<acute>locals)!i) = Error_Handler  THEN    
     Call (Error_Handler,i)  
  ELSE IF evnt ((\<acute>locals)!i) = Hm_Config_Table  THEN  
     Call (Hm_Config_Table,i)  
  FI FI FI FI FI FI"  
  
definition \<Gamma> :: "(Evnt\<times>nat) \<Rightarrow> ((vars_hm,(Evnt\<times>nat),Faults,Events) com) option" where
  "\<Gamma> \<equiv> (\<lambda> (e,m). if (m<procs conf) then Some (events e m) else None)"
    
subsection {*Properties*}
subsubsection {*Sta*}

lemma t0:"A\<subseteq>B \<and> Sta C B \<Longrightarrow> Sta C A"
by (auto simp add:Rely_part_def  Rely_part_HM_def Sta_def)

lemma t1:"i < Sys_Config.procs conf \<Longrightarrow>
  Sta \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
     evnt (\<acute>locals ! i) = ReportT_App_Message \<longrightarrow> size (logs \<acute>hmlogs) < noele conf \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs\<rbrace>
  {(x,y). \<exists>x1 y1. x=Normal x1 \<and> y=Normal y1 \<and> 
    ((

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
      i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j) ) \<and>
  
  ((\<forall>j. evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
        evnt ((locals_' x1)!j) = Create_Error_Handler) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<subset># logs (hmlogs_' y1))) )

    \<or>
    x1=y1)}"
apply (auto simp add:Rely_part_def mset_subsetD Rely_part_HM_def Sta_def)
by (meson Suc_less_SucD less_SucI less_trans_Suc mset_subset_size)+

named_theorems HMbody

lemma HM_report_body[HMbody]:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma> (ReportT_App_Message, i) = Some (REPORT_APP_MSG i)"
  unfolding \<Gamma>_def by auto

lemma HM_get_body[HMbody]:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma> (Get_Error_Status, i) = Some (GET_ERROR_STATUS i)"
  unfolding \<Gamma>_def by auto

lemma HM_raise_body[HMbody]:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma> (Raise_App_Error, i) = Some (RAISE_APP_ERROR i)"
  unfolding \<Gamma>_def by auto

lemma HM_create_body[HMbody]:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma> (Create_Error_Handler, i) = Some (CREATE_ERROR_HANDLER i)"
  unfolding \<Gamma>_def by auto

lemma HM_table_body[HMbody]:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma> (Hm_Config_Table, i) = Some (HM_CONFIG_TABLE i)"
  unfolding \<Gamma>_def by auto

lemma HM_errorhandler_body[HMbody]:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma> (Error_Handler, i) = Some (error_handler i)"
  unfolding \<Gamma>_def by auto

lemma " i < procs conf \<Longrightarrow>
    \<forall>V. \<Gamma>\<^sub>\<not>\<^sub>a\<turnstile> (\<lbrace>part_get_mutex \<acute>partitions (cur_par (\<acute>locals ! i)) = 0\<rbrace> \<inter> {V})
            
              \<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions (cur_par (\<acute>locals ! i)) (Suc i)

              \<lbrace>part_get_mutex \<acute>partitions (cur_par (\<acute>locals ! i)) = Suc i\<rbrace>,

              ({s. (Normal V, Normal s) \<in> Guarantee_part i} \<inter> UNIV)"
apply vcg
apply (auto simp add: PartitionManager.Guarantee_part_def PartitionManager.Guarantee_part_set_mode_def part_state_conf_def 
                     current_def part_exists_def part_get_mutex_def part_set_mutex_def)
done

lemma \<Gamma>_not_a:"i < Sys_Config.procs conf \<Longrightarrow>
    \<forall>V. HealthMonitoring.\<Gamma>\<^sub>\<not>\<^sub>a
           \<turnstile> (Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> \<lbrace>get_logs_mutex \<acute>hmlogs = 0\<rbrace> \<inter> {V}) \<acute>hmlogs :==\<^sub>s set_logs_mutex \<acute>hmlogs (i + 1)
              ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter>
               (Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> \<lbrace>get_logs_mutex \<acute>hmlogs = i + 1\<rbrace>)),
              ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter> UNIV)"
apply vcg
apply(auto simp add:  HM_state_conf_def  set_logs_mutex_def get_logs_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )
done

definition hm_exists :: "Sys_Config \<Rightarrow> Error_ID \<Rightarrow> bool"
  where "hm_exists cfg h_id \<equiv> \<exists>h\<in> hm_config_table cfg. id_of_hm h = h_id"

lemma \<Gamma>_not_a1:"i < Sys_Config.procs conf \<Longrightarrow>
    \<forall>V. HealthMonitoring.\<Gamma>\<^sub>\<not>\<^sub>a
           \<turnstile> (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
               \<lbrace>get_logs_mutex \<acute>hmlogs = 0\<rbrace> \<inter>
               {V})
              \<acute>hmlogs :==\<^sub>s set_logs_mutex \<acute>hmlogs (i + 1)
              ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter>
               (Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> \<lbrace>get_logs_mutex \<acute>hmlogs = i + 1\<rbrace> \<inter>
                \<lbrace>\<forall>j<Sys_Config.procs conf. \<not> hm_exists conf (hme (i_log (\<acute>locals ! j)))\<rbrace>)),
              ({s. (Normal V, Normal s) \<in> HealthMonitoring.Guarantee_part i} \<inter> UNIV)"
apply vcg
apply(auto simp add:  HM_state_conf_def   get_logs_mutex_def set_logs_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )
done

(* evnt ((locals_' y1)!i) = Create_Error_Handler \<Longrightarrow>*)

lemma GuarSubsRely_create:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_create i x1 y1 \<Longrightarrow>       
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_create i x1 y1"

  have a10: "
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  in_mr_mode ((locals_' x1)!i) = in_mr_mode ((locals_' y1)!i) \<and>
  in_mp_mode ((locals_' x1)!i) = in_mp_mode ((locals_' y1)!i) \<and>
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>  
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>             
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  hm_table_mutex (hm_error_' x1) = hm_table_mutex (hm_error_' y1) \<and>
  (\<forall>j\<noteq>i. part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) =
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j))) \<and>

  logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and>
  get_logs_mutex (hmlogs_' x1) = get_logs_mutex (hmlogs_' y1)\<and>

  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   \<not> exist_error_handler (hm_error_' x1) \<and> exist_error_handler (hm_error_' y1)) \<and>
   
  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   (get_handler_mutex (hm_error_' x1) = i+1 \<and> get_handler_mutex (hm_error_' y1) = 0)) \<and>

  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) = 0 \<or> get_handler_mutex (hm_error_' y1) = 0) \<and>
    (get_handler_mutex (hm_error_' x1) = i+1 \<or> get_handler_mutex (hm_error_' y1) = i+1)) \<and>

  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) \<longrightarrow>
   (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = 0\<or>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = 0)\<and>
    (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = i+1\<or>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = i+1))"
    using Guarantee_part_create_def using a01 by smt

  have a101:"
    (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
      get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1) \<and>
    (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
      (get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1))"
   using a10 by auto

  moreover have "length (locals_' x1) = length (locals_' y1) \<and>
  ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j) \<and> 
  in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
  in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>
  in_mr_mode ((locals_' x1)!j) = in_mr_mode ((locals_' y1)!j) \<and>
  in_mp_mode ((locals_' x1)!j) = in_mp_mode ((locals_' y1)!j) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
      i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j) \<and>
      cur_par (locals_' x1!j) = cur_par (locals_' y1!j) ) \<and>
  timer_' x1 = timer_' y1" using a10 a00 by metis

  moreover have "((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)) "
  using a10 by auto

  moreover have "(hm_table_mutex (hm_error_' x1) \<noteq> hm_table_mutex (hm_error_' y1) \<longrightarrow>
    hm_table_mutex (hm_error_' x1) \<noteq> j+1 \<and> hm_table_mutex (hm_error_' y1) \<noteq> j+1) "
    using a10 by metis
  moreover have "
  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<longrightarrow>
    part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq> j+1 \<and>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<noteq> j+1)\<and>
   
  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1)) \<and>
  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"
    using a10 a00
    by (smt Guarantee_part_create_def a01 add_right_cancel zero_eq_add_iff_both_eq_0 zero_neq_one)
  ultimately show ?thesis unfolding Rely_part_HM_def by auto
qed

lemma GuarSubsRely_report:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_report i x1 y1 \<Longrightarrow>
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_report i x1 y1"

  have a10: "
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  in_mr_mode ((locals_' x1)!i) = in_mr_mode ((locals_' y1)!i) \<and>
  in_mp_mode ((locals_' x1)!i) = in_mp_mode ((locals_' y1)!i) \<and>
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>  
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  hm_table_mutex (hm_error_' x1) = hm_table_mutex (hm_error_' y1) \<and>
  get_handler_mutex (hm_error_' x1) = get_handler_mutex (hm_error_' y1) \<and>
  (partitions_' x1) = (partitions_' y1) \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) = 0)) \<and>
  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1)  ) "
    using a01 unfolding Guarantee_part_report_def by simp
  hence "(logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) = 0)) \<and>
  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1)  )" by simp
  hence a11: "(get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1)\<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1))"
    using a00 by auto

  moreover have "
  ((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)) "
    using a10 a00 by metis

  moreover have "
  length (locals_' x1) = length (locals_' y1)  \<and>
  ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j) \<and> 
  in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
  in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>
  in_mr_mode ((locals_' x1)!j) = in_mr_mode ((locals_' y1)!j) \<and>
  in_mp_mode ((locals_' x1)!j) = in_mp_mode ((locals_' y1)!j) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
      i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j)  \<and>
      cur_par (locals_' x1!j) = cur_par (locals_' y1!j) ) \<and>

  timer_' x1 = timer_' y1"
    using a10 a00 by metis
  moreover have "(hm_table_mutex (hm_error_' x1) \<noteq> hm_table_mutex (hm_error_' y1) \<longrightarrow>
    hm_table_mutex (hm_error_' x1) \<noteq> j+1 \<and> hm_table_mutex (hm_error_' y1) \<noteq> j+1)"
    using a10 by metis
  moreover have "
  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<longrightarrow>
    part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq> j+1 \<and>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<noteq> j+1)\<and>
   
  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1)) \<and>
  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"
    by (metis a10 a00)
  ultimately show ?thesis unfolding  Rely_part_HM_def a10 by auto
qed

lemma GuarSubsRely_get:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_get i x1 y1 \<Longrightarrow>
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_get i x1 y1" 
  have a10: "
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  in_mr_mode ((locals_' x1)!i) = in_mr_mode ((locals_' y1)!i) \<and>
  in_mp_mode ((locals_' x1)!i) = in_mp_mode ((locals_' y1)!i) \<and>
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  hm_table_mutex (hm_error_' x1) = hm_table_mutex (hm_error_' y1) \<and>
  get_handler_mutex (hm_error_' x1) = get_handler_mutex (hm_error_' y1) \<and>
  (partitions_' x1) = (partitions_' y1) \<and>

  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) =i+1)\<and>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) =0)) \<and>
  ((logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<or>
    ret_hmlog ((locals_' x1)!i) \<noteq> ret_hmlog ((locals_' y1)!i)) \<longrightarrow>  
      get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) =0)"
    using a01 unfolding Guarantee_part_get_def by simp
  hence "(get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1)\<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1))"
    using a00 by (metis add_right_cancel zero_eq_add_iff_both_eq_0 zero_neq_one)
  moreover have "
  ((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1))"
    using a10 by auto

  moreover have "
  length (locals_' x1) = length (locals_' y1)  \<and>
  ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j) \<and> 
  in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
  in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>
  in_mr_mode ((locals_' x1)!j) = in_mr_mode ((locals_' y1)!j) \<and>
  in_mp_mode ((locals_' x1)!j) = in_mp_mode ((locals_' y1)!j) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
  i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j)  \<and>
      cur_par (locals_' x1!j) = cur_par (locals_' y1!j) ) \<and>

  timer_' x1 = timer_' y1"
    using a10 a00 by metis
  moreover have "(hm_table_mutex (hm_error_' x1) \<noteq> hm_table_mutex (hm_error_' y1) \<longrightarrow>
    hm_table_mutex (hm_error_' x1) \<noteq> j+1 \<and> hm_table_mutex (hm_error_' y1) \<noteq> j+1) "
    using a10 by metis
  moreover have "
  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<longrightarrow>
    part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq> j+1 \<and>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<noteq> j+1)\<and>
   
  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1)) \<and>
  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"
    by (metis (no_types) a10)
  
  ultimately show ?thesis unfolding  Rely_part_HM_def a10 by auto
qed

lemma GuarSubsRely_handler:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_handler i x1 y1  \<Longrightarrow>
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_handler i x1 y1" 

  have a10: "
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_mr_mode ((locals_' x1)!i) = in_mr_mode ((locals_' y1)!i) \<and>
  in_mp_mode ((locals_' x1)!i) = in_mp_mode ((locals_' y1)!i) \<and>
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)  \<and>
  hm_table_mutex (hm_error_' x1) = hm_table_mutex (hm_error_' y1) \<and>
  get_handler_mutex (hm_error_' x1) = get_handler_mutex (hm_error_' y1) \<and>
  (\<forall>p_id. p_id \<noteq> (cur_par ((locals_' x1)!i)) \<longrightarrow> 
          (partitions_' x1) p_id = (partitions_' y1) p_id) \<and>

  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) =i+1)\<and>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) =0)) \<and>
  ((logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<or>
    ret_hmlog ((locals_' x1)!i) \<noteq> ret_hmlog ((locals_' y1)!i)) \<longrightarrow>  
      get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) =0) \<and>

  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) \<longrightarrow>
   (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = 0\<or>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = 0)\<and>
    (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = i+1\<or>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = i+1)) \<and>

  ((in_r_mode ((locals_' x1)!i) \<noteq> in_r_mode ((locals_' y1)!i) \<or>
    in_p_mode ((locals_' x1)!i) \<noteq> in_p_mode ((locals_' y1)!i)) \<longrightarrow> 
      (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = i+1 \<and>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = 0))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"
    using a01 unfolding Guarantee_part_handler_def by smt
  hence "(logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) = 0)) \<and>
  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1)  )" by simp
  hence a11: "(get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1)\<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1))"
    using a00 by auto

  moreover have "
  ((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1))"
    using a10 a00 by (metis) 

  moreover have "
  length (locals_' x1) = length (locals_' y1)  \<and>
  ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j) \<and> 
  in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
  in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>
  in_mr_mode ((locals_' x1)!j) = in_mr_mode ((locals_' y1)!j) \<and>
  in_mp_mode ((locals_' x1)!j) = in_mp_mode ((locals_' y1)!j) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
  i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j)  \<and>
      cur_par (locals_' x1!j) = cur_par (locals_' y1!j) ) \<and>

  timer_' x1 = timer_' y1"
    using a10 a00 by metis
  moreover have "(hm_table_mutex (hm_error_' x1) \<noteq> hm_table_mutex (hm_error_' y1) \<longrightarrow>
    hm_table_mutex (hm_error_' x1) \<noteq> j+1 \<and> hm_table_mutex (hm_error_' y1) \<noteq> j+1) "
    using a10 by metis
  moreover have "
  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<longrightarrow>
    part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq> j+1 \<and>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<noteq> j+1)\<and>
   
  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1)) \<and>
  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"
      using a00 a10
      by (smt add_right_imp_eq part_get_mutex_def zero_eq_add_iff_both_eq_0 zero_neq_one)

  ultimately show ?thesis unfolding  Rely_part_HM_def a10 by auto
qed

lemma GuarSubsRely_table:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_table i x1 y1 \<Longrightarrow> 
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_table i x1 y1" 
  have a10: "
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>  
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>
  logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)\<and>
  get_handler_mutex (hm_error_' x1) = get_handler_mutex (hm_error_' y1) \<and>
  (partitions_' x1) = (partitions_' y1) \<and>

  logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and>
  get_logs_mutex (hmlogs_' x1) = get_logs_mutex (hmlogs_' y1)\<and>

  (hm_table_mutex (hm_error_' x1) \<noteq> hm_table_mutex (hm_error_' y1) \<longrightarrow>
    (hm_table_mutex (hm_error_' x1) = 0 \<or> hm_table_mutex (hm_error_' y1) = 0)\<and>
    (hm_table_mutex (hm_error_' x1) = i+1 \<or> hm_table_mutex (hm_error_' y1) = i+1)) \<and> 
 
   ( (in_mr_mode ((locals_' x1)!i) \<noteq> in_mr_mode ((locals_' y1)!i) \<or>
      in_mp_mode ((locals_' x1)!i) \<noteq> in_mp_mode ((locals_' y1)!i)) \<longrightarrow> 
      (hm_table_mutex (hm_error_' x1) = i+1 \<and> hm_table_mutex (hm_error_' y1) = 0))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"
    using Guarantee_part_table_def using a01 by auto
  hence "(logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) = 0)) \<and>
  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1)  )" by simp
  hence a11: "(get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1)\<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1))"
    using a00 by auto

  moreover have "
  ((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)) "
    using a10 a00 by (metis) 

  moreover have "
  length (locals_' x1) = length (locals_' y1)  \<and>
  ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j) \<and> 
  in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
  in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>
  in_mr_mode ((locals_' x1)!j) = in_mr_mode ((locals_' y1)!j) \<and>
  in_mp_mode ((locals_' x1)!j) = in_mp_mode ((locals_' y1)!j) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
  i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j) \<and>
      cur_par (locals_' x1!j) = cur_par (locals_' y1!j) ) \<and>

  timer_' x1 = timer_' y1"
    using a10 a00 by metis
  moreover have "(hm_table_mutex (hm_error_' x1) \<noteq> hm_table_mutex (hm_error_' y1) \<longrightarrow>
    hm_table_mutex (hm_error_' x1) \<noteq> j+1 \<and> hm_table_mutex (hm_error_' y1) \<noteq> j+1)"
    using a10
    using Guarantee_part_table_def a01 calculation(3) a00
    by (smt add_right_cancel zero_eq_add_iff_both_eq_0 zero_neq_one)
  moreover have "
  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<longrightarrow>
    part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq> j+1 \<and>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<noteq> j+1)\<and>
   
  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1)) \<and>
  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"
    by (metis a10)

  ultimately show ?thesis unfolding  Rely_part_HM_def a10 by auto
qed

lemma GuarSubsRely_raise:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_raise i x1 y1 \<Longrightarrow> 
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_raise i x1 y1" 
  hence "Guarantee_part_raise i x1 y1" by simp
  hence a10: "
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  cur_par ((locals_' x1)!i) = cur_par ((locals_' y1)!i) \<and>
  timer_' x1 = timer_' y1 \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>

  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) = 0 \<or> get_handler_mutex (hm_error_' y1) = 0) \<and>
    (get_handler_mutex (hm_error_' x1) = i+1 \<or> get_handler_mutex (hm_error_' y1) = i+1)) \<and>

  (\<not> exist_error_handler (hm_error_' x1) \<longrightarrow>
    ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>  
    logs (hmlogs_' x1) = logs (hmlogs_' y1) \<and>
    get_logs_mutex (hmlogs_' x1) = get_logs_mutex (hmlogs_' y1)\<and>

  (hm_table_mutex (hm_error_' x1) \<noteq> hm_table_mutex (hm_error_' y1) \<longrightarrow>
    (hm_table_mutex (hm_error_' x1) = 0 \<or> hm_table_mutex (hm_error_' y1) = 0)\<and>
    (hm_table_mutex (hm_error_' x1) = i+1 \<or> hm_table_mutex (hm_error_' y1) = i+1)) \<and> 
 
   ( (in_mr_mode ((locals_' x1)!i) \<noteq> in_mr_mode ((locals_' y1)!i) \<or>
      in_mp_mode ((locals_' x1)!i) \<noteq> in_mp_mode ((locals_' y1)!i)) \<longrightarrow> 
      (hm_table_mutex (hm_error_' x1) = i+1 \<and> hm_table_mutex (hm_error_' y1) = 0))  \<and>
  (partitions_' x1) = (partitions_' y1)) \<and>

  (exist_error_handler (hm_error_' x1) \<longrightarrow>
  hm_table_mutex (hm_error_' x1) = hm_table_mutex (hm_error_' y1) \<and>

  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) =i+1)\<and>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) =0)) \<and>
  ((logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<or>
    ret_hmlog ((locals_' x1)!i) \<noteq> ret_hmlog ((locals_' y1)!i)) \<longrightarrow>  
      get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) =0) \<and>

  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) \<longrightarrow>
   (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = 0\<or>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = 0)\<and>
    (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = i+1\<or>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = i+1)) \<and>

  ((in_r_mode ((locals_' x1)!i) \<noteq> in_r_mode ((locals_' y1)!i) \<or>
    in_p_mode ((locals_' x1)!i) \<noteq> in_p_mode ((locals_' y1)!i)) \<longrightarrow> 
      (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! i)) = i+1 \<and>
      part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! i)) = 0))\<and>
  (\<forall>p_id. p_id \<noteq> (cur_par ((locals_' x1)!i)) \<longrightarrow> 
          (partitions_' x1) p_id = (partitions_' y1) p_id) ) \<and>

  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) = 0 \<or> get_handler_mutex (hm_error_' y1) = 0) \<and>
    (get_handler_mutex (hm_error_' x1) = i+1 \<or> get_handler_mutex (hm_error_' y1) = i+1))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"
    unfolding Guarantee_part_raise_def by smt

  have a101':"exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
      (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) = 0 \<or> get_handler_mutex (hm_error_' y1) = 0) \<and>
    (get_handler_mutex (hm_error_' x1) = i+1 \<or> get_handler_mutex (hm_error_' y1) = i+1))" 
    using a10 by auto

  hence a101:"(logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (get_logs_mutex (hmlogs_' x1) = i+1 \<and> get_logs_mutex (hmlogs_' y1) = 0)) \<and>
  (get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) = 0 \<or> get_logs_mutex (hmlogs_' y1) = 0) \<and>
    (get_logs_mutex (hmlogs_' x1) = i+1 \<or> get_logs_mutex (hmlogs_' y1) = i+1)  )"
    using a10 by metis

  have "
  length (locals_' x1) = length (locals_' y1)  \<and>
  ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j) \<and> 
  in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
  in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>
  in_mr_mode ((locals_' x1)!j) = in_mr_mode ((locals_' y1)!j) \<and>
  in_mp_mode ((locals_' x1)!j) = in_mp_mode ((locals_' y1)!j) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
      i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j)\<and>
      cur_par (locals_' x1!j) = cur_par (locals_' y1!j) ) \<and>
  timer_' x1 = timer_' y1" using a10 a00 by metis

  moreover have "(get_logs_mutex (hmlogs_' x1) \<noteq> get_logs_mutex (hmlogs_' y1) \<longrightarrow>
    get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1)\<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (get_logs_mutex (hmlogs_' x1) \<noteq> j+1 \<and> get_logs_mutex (hmlogs_' y1) \<noteq> j+1))"
    using a00 a101 by auto

  moreover have "((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1))"
  using a10 by auto
  moreover have "(hm_table_mutex (hm_error_' x1) \<noteq> hm_table_mutex (hm_error_' y1) \<longrightarrow>
    hm_table_mutex (hm_error_' x1) \<noteq> j+1 \<and> hm_table_mutex (hm_error_' y1) \<noteq> j+1)"
    using a10
    using Guarantee_part_table_def a01 calculation(3)
    by (smt a00 add_right_cancel zero_eq_add_iff_both_eq_0 zero_neq_one)
  moreover have "
  (part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<longrightarrow>
    part_get_mutex (partitions_' x1) (cur_par ((locals_' x1)! j)) \<noteq> j+1 \<and>
    part_get_mutex (partitions_' y1) (cur_par ((locals_' y1)! j)) \<noteq> j+1)"
    using a00 a10 part_get_mutex_def unfolding part_get_mutex_def
    apply (cases "(cur_par ((locals_' x1)! j)) = (cur_par ((locals_' x1)! i))")
    apply (metis (no_types, lifting) add_right_cancel zero_eq_add_iff_both_eq_0 zero_neq_one)
    by metis

  moreover have "
  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1)) \<and>
  (get_handler_mutex (hm_error_' x1) \<noteq> get_handler_mutex (hm_error_' y1) \<longrightarrow>
    (get_handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> get_handler_mutex (hm_error_' y1) \<noteq> j+1))\<and>
  (\<forall>pid. part_exists (partitions_' x1) pid = part_exists (partitions_' y1) pid)"
    using a101' a00 a10 
    by (smt add_less_cancel_right gr_implies_not_zero less_add_one less_not_refl linorder_neqE_nat part_get_mutex_def)

  ultimately show ?thesis unfolding Rely_part_HM_def a10 by auto
qed

lemma "(A\<longrightarrow>B) \<or> (\<not>A\<longrightarrow>C) = (\<not>A\<or>B)\<or>(A\<or>C)"by blast
lemma "(\<not>A\<or>B)\<or>(A\<or>C) = C\<or>(B\<or>A\<or>C)" by blast
lemma "C\<or>(B\<or>A\<or>C) = B \<or> A \<or> C" by blast

lemma GuarSubsRely:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<Longrightarrow> 
  Guarantee_part i \<subseteq> Rely_part j"
unfolding Guarantee_part_def Rely_part_def 
apply clarify apply auto 
apply (auto simp add:GuarSubsRely_create  GuarSubsRely_raise GuarSubsRely_handler GuarSubsRely_report
                      GuarSubsRely_get GuarSubsRely_table)  
done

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

(*****Sta******)
lemma StaNotExRely:"Sta \<lbrace>\<forall>j. \<not> hm_exists conf ((i_log (\<acute>locals ! j)))\<rbrace> (Rely_part i)"
by(smt Rely_part_def hm_exists_def  Rely_part_HM_def part_exists_def Sta_def
    Int_Collect case_prodD mem_Collect_eq xstate.inject(1))

lemma StaEXhandler:"i < Sys_Config.procs conf \<Longrightarrow> 
    Sta \<lbrace>exist_error_handler \<acute>hm_error\<rbrace> 
    (HealthMonitoring.Rely_part i)"
unfolding HM_state_conf_def Rely_part_def   Rely_part_HM_def
          part_exists_def Sta_def
by auto             

lemma HM_state_confImRely: "i < procs conf \<Longrightarrow> 
  Sta (Collect HM_state_conf) (Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def Rely_part_HM_def Sta_def)

lemma Sta_evntCreat:"i < Sys_Config.procs conf \<Longrightarrow> 
    Sta \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> 
    (HealthMonitoring.Rely_part i)"
unfolding HM_state_conf_def Rely_part_def Rely_part_HM_def Sta_def
by auto 

lemma Sta_NotevntCreat:"i < Sys_Config.procs conf \<Longrightarrow> 
    Sta (-\<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace>) 
    (HealthMonitoring.Rely_part i)"
unfolding HM_state_conf_def Rely_part_def Rely_part_HM_def Sta_def
by auto 

lemma Sta_NotevntCreat':"i < Sys_Config.procs conf \<Longrightarrow> 
    Sta (\<lbrace>\<not> evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace>) 
    (HealthMonitoring.Rely_part i)"
unfolding HM_state_conf_def Rely_part_def Rely_part_HM_def Sta_def
by auto 

lemma Sta_property1:"i < Sys_Config.procs conf \<Longrightarrow> 
    Sta \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace> 
    (HealthMonitoring.Rely_part i)"
unfolding HM_state_conf_def Rely_part_def   Rely_part_HM_def
          part_exists_def Sta_def
by auto 

lemma HM_state_conf_Report: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace>
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma HM_state_conf_NotReport: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta (-\<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace>)
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma HM_state_conf_Create: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace>
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma HM_state_conf_NotCreate: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta (-\<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace>)
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma HM_state_conf_Get: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace>
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma HM_state_conf_NotGet: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta (-\<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace>)
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma HM_state_conf_Raise: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace>
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma HM_state_conf_NotRaise: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta (-\<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace>)
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def) 
 
lemma HM_state_conf_Handler: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace>
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma HM_state_conf_NotHandler: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta (-\<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace>)
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)
 
lemma HM_state_conf_table: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta \<lbrace>evnt (\<acute>locals ! i) = Hm_Config_Table\<rbrace>
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma HM_state_conf_Nottable: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta (-\<lbrace>evnt (\<acute>locals ! i) = Hm_Config_Table\<rbrace>)
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma UnChangedState_Guarantee:" i < Sys_Config.procs conf \<Longrightarrow> 
  (Normal s, Normal s) \<in> HealthMonitoring.Guarantee_part i"
apply(auto simp add: Guarantee_part_def Guarantee_part_report_def Guarantee_part_raise_def get_logs_mutex_def
     Guarantee_part_get_def Guarantee_part_create_def Guarantee_part_handler_def Guarantee_part_table_def)
done

lemma Sta_UNIV:"i < Sys_Config.procs conf \<Longrightarrow> Sta UNIV (HealthMonitoring.Rely_part i)"
by(auto simp add: Sta_def Rely_part_def get_logs_mutex_def)

lemma Sta01:"i < Sys_Config.procs conf \<Longrightarrow>
Sta (Collect HM_state_conf \<inter> 
      \<lbrace>\<forall>j<procs conf. \<forall>h\<in>hm_config_table conf. h \<noteq> get_hm_by_id (i_log (\<acute>locals ! j))\<rbrace> \<inter> 
      - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
      \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace>)
 (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma Sta03: "
 i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hm_config_table conf. h \<noteq> get_hm_by_id (i_log (\<acute>locals ! j))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma Sta06: "i < Sys_Config.procs conf \<Longrightarrow> 
  Sta \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hm_config_table conf. h \<noteq> get_hm_by_id (i_log (\<acute>locals ! j))\<rbrace> 
  (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def Rely_part_HM_def
                  part_exists_def Sta_def)

lemma Sta_NotEqual: "i < Sys_Config.procs conf \<Longrightarrow>
    Sta (\<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hm_config_table conf. h \<noteq> get_hm_by_id (i_log (\<acute>locals ! j))\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  part_exists_def Sta_def)

lemma Sta_iproc:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace>
     (HealthMonitoring.Rely_part i)"
by (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
                  part_exists_def Sta_def get_logs_mutex_def)[1]
lemma Sta_iprocNot:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (-\<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
                  part_exists_def Sta_def get_logs_mutex_def)[1]

lemma Sta_exist_error_id:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta \<lbrace>exist_error_id (i_log (\<acute>locals ! i))\<rbrace>
     (Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  Sta_def exist_error_id_def)

lemma Sta_exist_error_id':"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (- \<lbrace>\<not> exist_error_id (i_log (\<acute>locals ! i))\<rbrace>)
     (Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  Sta_def exist_error_id_def)

lemma Sta_Notexist_error_id:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta \<lbrace>\<not> exist_error_id (i_log (\<acute>locals ! i))\<rbrace>
     (Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def  Rely_part_HM_def
                  Sta_def exist_error_id_def)
lemma A_B:"\<lbrace>A \<and> B\<rbrace> = \<lbrace>A\<rbrace> \<inter> \<lbrace>B\<rbrace>" by auto

lemma "{s. B(s)} \<subseteq> {s. a \<longrightarrow> B(s)}"by blast

(**Mutexes**)


lemma StalogsSuci:"i < Sys_Config.procs conf \<Longrightarrow> Sta \<lbrace>get_logs_mutex \<acute>hmlogs = i + 1\<rbrace> 
    (HealthMonitoring.Rely_part i)"
by (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
                  part_exists_def Sta_def get_logs_mutex_def)[1]

lemma StaHandlerSuci:"i < Sys_Config.procs conf \<Longrightarrow> Sta \<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace>
    (HealthMonitoring.Rely_part i)"
by (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
                  part_exists_def Sta_def get_logs_mutex_def get_handler_mutex_def)[1]

lemma Sta_tableMutexSuci:"i < Sys_Config.procs conf \<Longrightarrow> Sta \<lbrace>hm_table_mutex \<acute>hm_error = i+1\<rbrace>
    (HealthMonitoring.Rely_part i)"
by (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
                  part_exists_def Sta_def get_logs_mutex_def get_handler_mutex_def)[1]

(*lemma StaPartmutexSuci:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (\<lbrace>part_get_mutex \<acute>partitions (current i (schedule (\<acute>locals ! i))) = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
                  part_exists_def Sta_def get_logs_mutex_def get_handler_mutex_def)[1]*)

lemma StaPartmutexSuci:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (\<lbrace>part_get_mutex \<acute>partitions (cur_par (\<acute>locals ! i)) = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
                  part_exists_def Sta_def get_logs_mutex_def get_handler_mutex_def)[1]

lemma Sta_partExist:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta \<lbrace>part_exists \<acute>partitions (cur_par (\<acute>locals ! i))\<rbrace>
        (Rely_part i)"
apply (simp add: Sta_def) 
apply (simp add: Rely_part_def Rely_part_HM_def part_exists_def)
by metis

(*lemma StaPartmutexNotSuci:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (-\<lbrace>part_get_mutex \<acute>partitions (current i (schedule (\<acute>locals ! i))) = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
                  part_exists_def Sta_def get_logs_mutex_def get_handler_mutex_def)[1]*)

(*lemma StaPartmutexNotSuci':"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (-\<lbrace>part_get_mutex \<acute>partitions (cur_par (\<acute>locals ! i)) = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by (metis HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
                  part_exists_def Sta_def get_logs_mutex_def get_handler_mutex_def)[1]*)
(**Mutexes**)

lemma StaHandlerSuciEx:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (\<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace> \<inter> \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
                  part_exists_def Sta_def get_logs_mutex_def get_handler_mutex_def)[1]

lemma StaHandlerSuciEx':"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (\<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace> \<inter> - \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
                  part_exists_def Sta_def get_logs_mutex_def get_handler_mutex_def)[1] 

lemma StaHandlerSuciRaise:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace>)
     (HealthMonitoring.Rely_part i)"
proof-
  assume a00: "i < procs conf"
  hence "Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> 
              - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> 
                \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace>)
     (HealthMonitoring.Rely_part i)"
    by (metis Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotReport 
            HM_state_conf_Raise Sta_iprocNot)
  moreover have "Sta (\<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace>)
     (HealthMonitoring.Rely_part i)" using a00 StaHandlerSuci by auto
  ultimately show ?thesis using a00 Sta_intro Sta_assoc by blast 
qed

lemma StaHandlerSuciNotEx:"i < procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace> \<inter>
         \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace>)
     (HealthMonitoring.Rely_part i)"     
by(metis Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotReport 
            HM_state_conf_Raise Sta_iprocNot StaHandlerSuciEx Sta_assoc)

lemma StaHandlerSuci_NotEx:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace> \<inter>
         - \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace>)
     (HealthMonitoring.Rely_part i)"   
by(metis Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotReport 
            HM_state_conf_Raise Sta_iprocNot StaHandlerSuciEx' Sta_assoc)   

lemma StaHandlerSuci_NotEx':"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         - \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace>)
     (HealthMonitoring.Rely_part i)"   
proof-
  assume a00: "i < procs conf"
  hence "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         - \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace> =
          Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace> \<inter>
         - \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace>" by auto
  thus ?thesis using a00 StaHandlerSuci_NotEx by metis 
qed

lemma StaHandlerSuciNotEx1:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace>)
     (HealthMonitoring.Rely_part i)"
proof-
  assume a00: "i < procs conf"
  hence "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace> = 
          Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = i + 1\<rbrace> \<inter>
         \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace>"
    by blast
  then show ?thesis using a00 StaHandlerSuciNotEx by metis 
qed        

lemma StaHandlerSuciPartmutexSuci:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
         - \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
         \<lbrace>part_get_mutex \<acute>partitions (cur_par (\<acute>locals ! i)) = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
proof-
  assume a0:"i < Sys_Config.procs conf"
  hence "Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
         - \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace>) (HealthMonitoring.Rely_part i)"
    using StaHandlerSuci_NotEx by auto
  thus ?thesis  using Sta_intro Sta_assoc StaPartmutexSuci Suc_eq_plus1  a0
    unfolding Sta_intro Sta_assoc StaPartmutexSuci Suc_eq_plus1 a0 by auto 
qed

lemma StaCreateHandlerPartSuci:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
         \<lbrace>part_get_mutex \<acute>partitions (cur_par (\<acute>locals ! i)) = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
proof-
  assume a0:"i < Sys_Config.procs conf"
  hence "Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace>) (HealthMonitoring.Rely_part i)"
   by (auto simp add:Sta_intro Sta_assoc HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise 
         HM_state_conf_NotReport HM_state_conf_Create StaHandlerSuci StaPartmutexSuci Suc_eq_plus1)
  hence "Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace> )
     (HealthMonitoring.Rely_part i)" using a0 by (metis Sta_intro StaHandlerSuci  Suc_eq_plus1)
  thus ?thesis  using Sta_intro Sta_assoc StaPartmutexSuci Suc_eq_plus1  a0
    unfolding Sta_intro Sta_assoc StaPartmutexSuci Suc_eq_plus1 a0 by auto 
qed

lemma StaHandlerPartSuci:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
         \<lbrace>part_get_mutex \<acute>partitions (cur_par (\<acute>locals ! i)) = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
proof-
  assume a0:"i < Sys_Config.procs conf"
  hence "Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> ) (HealthMonitoring.Rely_part i)"
   by (metis Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_Handler)
  thus ?thesis  using Sta_intro Sta_assoc StaPartmutexSuci Suc_eq_plus1  a0
    unfolding Sta_intro Sta_assoc StaPartmutexSuci Suc_eq_plus1 a0 by auto 
qed

lemma StaCreateHandlerSuci:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
proof-
  assume a0:"i < Sys_Config.procs conf"
  hence "Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace>) (HealthMonitoring.Rely_part i)"
   by (auto simp add:Sta_intro Sta_assoc HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise 
         HM_state_conf_NotReport HM_state_conf_Create StaHandlerSuci StaPartmutexSuci Suc_eq_plus1)
  thus "Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace> )
     (HealthMonitoring.Rely_part i)" using a0 by (metis Sta_intro StaHandlerSuci  Suc_eq_plus1)
qed

lemma StatableMutexSuci:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Hm_Config_Table\<rbrace> \<inter>
         - \<lbrace>\<not> exist_error_id (i_log (\<acute>locals ! i))\<rbrace> \<inter>
         \<lbrace>hm_table_mutex \<acute>hm_error = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
proof-
  assume a0:"i < Sys_Config.procs conf"
  have "Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Hm_Config_Table\<rbrace> \<inter>
         - \<lbrace>\<not> exist_error_id (i_log (\<acute>locals ! i))\<rbrace> )
     (HealthMonitoring.Rely_part i)"
    using a0 by (auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_NotHandler 
          HM_state_conf_table Sta_exist_error_id')[1]
  thus ?thesis using a0 Sta_intro Sta_tableMutexSuci Suc_eq_plus1 by metis
qed

lemma StaHandlerlogsSuci:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
         \<lbrace>get_logs_mutex \<acute>hmlogs = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
proof-
  assume a0:"i < Sys_Config.procs conf"
  have "Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace>)
     (HealthMonitoring.Rely_part i)"
    using a0 by (auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_Handler 
          HM_state_conf_table Sta_exist_error_id')[1]
  thus ?thesis using a0 Sta_intro StalogsSuci Suc_eq_plus1 by metis
qed

lemma Sta_partExistMutex:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
         \<lbrace>part_exists \<acute>partitions (cur_par (\<acute>locals ! i))\<rbrace> \<inter>
         \<lbrace>part_get_mutex \<acute>partitions (cur_par (\<acute>locals ! i)) = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
  by (simp add: HM_state_confImRely HM_state_conf_Handler HM_state_conf_NotCreate 
                HM_state_conf_NotGet HM_state_conf_NotRaise HM_state_conf_NotReport 
                StaPartmutexSuci Sta_intro Sta_partExist)

lemma Sta_partExistMutex':"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
         - \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
         \<lbrace>part_exists \<acute>partitions (cur_par (\<acute>locals ! i))\<rbrace> \<inter>
         \<lbrace>part_get_mutex \<acute>partitions (cur_par (\<acute>locals ! i)) = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
proof-
  assume a0:"i < Sys_Config.procs conf"
  have "Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
         - \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
         \<lbrace>part_exists \<acute>partitions (cur_par (\<acute>locals ! i))\<rbrace> )
     (HealthMonitoring.Rely_part i)"
    using a0 by (smt Sta_intro Sta_assoc StaHandlerSuci_NotEx Sta_partExist Suc_eq_plus1 Collect_cong)
  thus ?thesis using a0 Sta_intro StaPartmutexSuci Suc_eq_plus1 by blast
qed

(**** Sta ******************)


lemma multiset_count_sub:"(\<forall>x\<in>#M. count M x = count N x) \<longrightarrow> M \<subseteq># N"
proof-
  {assume a0:"\<forall>x\<in>#M. count M x = count N x"
    hence "M \<subseteq># N"
      proof-
        {assume a10:"\<not> M \<subseteq># N"
          hence "M \<supset># N" by (metis a0 count_empty not_in_iff order_refl subset_mset.zero_le subseteq_mset_def) 
          then obtain y where "y \<in># M \<and> y \<notin># N" 
            by (metis a0 a10 count_empty not_in_iff order_refl subset_mset.zero_le subseteq_mset_def)
          hence False using a0
          using count_eq_zero_iff by fastforce}
        thus ?thesis by blast
      qed  
  }
  thus ?thesis by simp
qed

lemma multise_minus_noteuql:"set_mset M = set_mset N - T \<Longrightarrow> T \<noteq> {} \<and> T\<subset>set_mset N \<Longrightarrow>  M \<noteq> N" by blast


subsection{*first theorem*}

lemma scheduleInv:"schedule (ls ! j) =
      schedule (ls[i := (ls ! i)\<lparr>a_hmlog_aux := add_mset (i_log (ls ! i)) (a_hmlog_aux (ls ! i)), RETURN_CODE := NO_ERROR\<rparr>] ! j)"
      by (smt length_list_update list_eq_iff_nth_eq locals.ext_inject locals.surjective locals.update_convs(11) locals.update_convs(24) nth_list_update_eq nth_list_update_neq)

lemma part_mutexInv:"
       part_mutex (the (ps (cur_par (ls ! j)))) =
       part_mutex (the (ps (cur_par (ls[i := (ls ! i)\<lparr>a_hmlog_aux := add_mset (i_log (ls ! i)) (a_hmlog_aux (ls ! i)), RETURN_CODE := NO_ERROR\<rparr>] ! j))))"
      by (smt length_list_update list_eq_iff_nth_eq locals.ext_inject locals.surjective locals.update_convs(11) locals.update_convs(24) nth_list_update_eq nth_list_update_neq)

lemma part_mutexInv':"part_mutex (the (ps (cur_par (ls ! j)))) = 
       part_mutex (the (ps (cur_par (ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>] ! j))))"
      by (smt length_list_update list_eq_iff_nth_eq locals.select_convs(25) locals.surjective locals.update_convs(24) nth_list_update_eq nth_list_update_neq)


(*lemma part_mutexInv:"part_mutex (the (ps (cur_par (ls ! j)))) = part_mutex (the (ps (cur_par (ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>] ! j))))"
      by (smt length_list_update list_eq_iff_nth_eq locals.ext_inject locals.surjective locals.update_convs(11) 
              locals.update_convs(25) nth_list_update_eq nth_list_update_neq)*)
(*
lemma part_mutexInv:"part_mutex (the (ps (current j (schedule (ls ! j))))) = 
       part_mutex (the (ps (current j (schedule (ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>] ! j)))))"
      by (smt length_list_update list_eq_iff_nth_eq locals.ext_inject locals.surjective locals.update_convs(11) 
              locals.update_convs(25) nth_list_update_eq nth_list_update_neq)*)
lemma part_mutexInv1:"i < length ls \<Longrightarrow>
       procs conf = length ls \<Longrightarrow>
       evnt (ls ! i) = Get_Error_Status \<Longrightarrow>
       logs_mutex hms = Suc i \<Longrightarrow>
       logs hms \<noteq> {#} \<Longrightarrow>
       part_mutex (the (ps (cur_par (ls ! j)))) =
       part_mutex
        (the (ps
               (cur_par
                 (ls
                  [i := (ls ! i)
                     \<lparr>ret_hmlog := SOME lg. lg \<in># logs hms, r_hmlog_aux := add_mset (SOME lg. lg \<in># logs hms) (r_hmlog_aux (ls ! i)),
                        RETURN_CODE := NO_ERROR\<rparr>] !
                  j))))"
proof-
  assume "i < length ls" and "procs conf = length ls" and "evnt (ls ! i) = Get_Error_Status" and
        "logs_mutex hms = Suc i" and "logs hms \<noteq> {#}" 
  hence "cur_par(ls
                    [i := (ls ! i)\<lparr>ret_hmlog := SOME lg. lg \<in># logs hms, r_hmlog_aux := add_mset (SOME lg. lg \<in># logs hms) (r_hmlog_aux (ls ! i)), RETURN_CODE := NO_ERROR\<rparr>] !
                    j) = cur_par(ls!j)" 
    proof(cases "i=j")
    case True
      hence "cur_par(ls
                    [i := (ls ! i)\<lparr>ret_hmlog := SOME lg. lg \<in># logs hms, r_hmlog_aux := add_mset (SOME lg. lg \<in># logs hms) (r_hmlog_aux (ls ! i)), RETURN_CODE := NO_ERROR\<rparr>] !
                    j) =cur_par((ls ! j))
                  " using \<open>i < length ls\<close> `i=j` by auto
      then show ?thesis by auto
    next
    case False
      hence "ls
                    [i := (ls ! i)\<lparr>ret_hmlog := SOME lg. lg \<in># logs hms, r_hmlog_aux := add_mset (SOME lg. lg \<in># logs hms) (r_hmlog_aux (ls ! i)), RETURN_CODE := NO_ERROR\<rparr>] !
                    j= ls!j"by auto
      then show ?thesis by auto
    qed
  thus ?thesis by auto
qed


lemma execute_sat_report_': "i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> the (HealthMonitoring.\<Gamma>
                                        (ReportT_App_Message,
                                         i)) sat [Collect HM_state_conf \<inter>
                                                  \<lbrace>evnt (\<acute>locals ! i) =
                                                   ReportT_App_Message\<rbrace>, HealthMonitoring.Rely_part
                                                                          i, HealthMonitoring.Guarantee_part
                                                                              i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding HM_report_body apply auto
unfolding REPORT_APP_MSG_def
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
      \<lbrace>get_logs_mutex \<acute>hmlogs  = i+1\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_Report)[1]
apply(auto simp add:UnChangedState_Guarantee)[1]
apply(rule Await)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_Report)[1]
apply (metis Sta_intro HM_state_confImRely HM_state_conf_Report StalogsSuci 
      One_nat_def add.right_neutral add_Suc_right)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add:  HM_state_conf_def get_logs_mutex_def set_logs_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply(rule Await)
apply (metis Sta_intro HM_state_confImRely HM_state_conf_Report StalogsSuci 
      One_nat_def add.right_neutral add_Suc_right)[1]
apply(smt Rely_part_def Rely_part_HM_def Sta_def mem_Collect_eq split_conv xstate.simps(1))[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add:  HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1]
(*using part_mutexInv 
by metis*)done

lemma execute_sat_report_get:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                                   (Get_Error_Status,
                                    i) sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             Get_Error_Status\<rbrace>, HealthMonitoring.Rely_part
                                                                 i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
apply(rule Call)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_Get HM_state_conf_NotReport)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def )[1]
apply (auto simp add:HM_get_body)[1]
unfolding GET_ERROR_STATUS_def
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) =
                                              Get_Error_Status\<rbrace>\<inter>
                                             \<lbrace>get_logs_mutex \<acute>hmlogs = i+1\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_Get HM_state_conf_NotReport)[1]
apply(auto simp add:UnChangedState_Guarantee)[1]
apply(rule Await)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_Get HM_state_conf_NotReport)[1]
apply(metis Sta_intro HM_state_confImRely HM_state_conf_Get HM_state_conf_NotReport StalogsSuci
                    One_nat_def add.right_neutral add_Suc_right)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add:  HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1]
apply(rule Await)
apply(metis Sta_intro HM_state_confImRely HM_state_conf_Get HM_state_conf_NotReport StalogsSuci
                    One_nat_def add.right_neutral add_Suc_right)[1]
apply(smt Rely_part_def Rely_part_HM_def Sta_def mem_Collect_eq split_conv xstate.simps(1))[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add:  HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1]
(*apply(blast intro: part_mutexInv')[1]
using part_mutexInv1
by metis[1]*)done

lemma execute_sat_report:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                                   (ReportT_App_Message,
                                    i) sat [Collect HM_state_conf \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             ReportT_App_Message\<rbrace>, HealthMonitoring.Rely_part
                                                                    i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
apply(rule Call)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_Report)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def )[1]
using execute_sat_report_'  
by auto

lemma eventINv:"i < length ls \<Longrightarrow>
       evnt (ls ! i) =
       evnt
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         i)"
  apply (cases "restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i))))")
  by auto


lemma ilogInv:"i < length ls \<Longrightarrow>
       i_log (ls ! i) =
       i_log
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         i)"
  apply (cases "restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i))))")
  by auto

lemma i_procInv:"i < length ls \<Longrightarrow>
       i_proc (ls ! i) = i_proc
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         i)"
  apply (cases "restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i))))")
  by auto

lemma cur_parInv:"
       i < length ls \<Longrightarrow>
       Sys_Config.procs conf = length ls \<Longrightarrow>
       cur_par (ls ! i) =
       cur_par
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         i)"
  apply (cases "restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i))))")
  by auto

lemma cur_parInv0:"i < length (locals_' s) \<Longrightarrow> j < length (locals_' s) \<Longrightarrow> i \<noteq> j \<Longrightarrow>
  cur_par ((locals_' s)[i := (locals_' s ! i)\<lparr>RETURN_CODE := NOT_AVAILABLE\<rparr>] ! j) =
  cur_par ((locals_' s) !j)" by auto

lemma cur_parInv0':"i < length (locals_' s) \<Longrightarrow> j < length (locals_' s) \<Longrightarrow> i \<noteq> j \<Longrightarrow>
  cur_par ((locals_' s)[i := (locals_' s ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>] ! j) =
  cur_par ((locals_' s) !j)" by auto

lemma cur_parInv1:"i < length (locals_' s) \<Longrightarrow> j < length (locals_' s) \<Longrightarrow> 
    cur_par ((locals_' s)[i := (locals_' s ! i)\<lparr>RETURN_CODE := NOT_AVAILABLE\<rparr>] ! i) =
    cur_par ((locals_' s) !i)" by auto

lemma cur_parInv1':"i < length (locals_' s) \<Longrightarrow> j < length (locals_' s) \<Longrightarrow> 
    cur_par ((locals_' s)[i := (locals_' s ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>] ! i) =
    cur_par ((locals_' s) !i)" by auto

lemma cur_parInv':"i < length (locals_' s) \<Longrightarrow> j < length (locals_' s) \<Longrightarrow> i \<noteq> j \<Longrightarrow>
  cur_par ((locals_' s)[i := (locals_' s ! i)\<lparr>RETURN_CODE := NOT_AVAILABLE\<rparr>] ! j) = 
  cur_par ((locals_' s)[i := (locals_' s ! i)\<lparr>RETURN_CODE := NOT_AVAILABLE\<rparr>] ! i) \<Longrightarrow>
  procs conf = length (locals_' s) \<Longrightarrow> 
  \<forall>i j. i < length (locals_' s) \<and> j < length (locals_' s) \<and> i \<noteq> j \<longrightarrow> cur_par (locals_' s ! j) \<noteq> cur_par (locals_' s ! i) \<Longrightarrow> False"
by auto

lemma cur_parInv'_1:"i < length (locals_' x) \<Longrightarrow> ia \<noteq> j \<Longrightarrow>
       \<forall>i j. i \<noteq> j \<longrightarrow> cur_par (locals_' x ! j) \<noteq> cur_par (locals_' x ! i) \<Longrightarrow>
       cur_par ((locals_' x)[i := (locals_' x ! i)\<lparr>RETURN_CODE := NOT_AVAILABLE\<rparr>] ! j) \<noteq> cur_par ((locals_' x)[i := (locals_' x ! i)\<lparr>RETURN_CODE := NOT_AVAILABLE\<rparr>] ! ia) "
apply (cases "i=j") apply simp
by (metis locals.select_convs(25) locals.surjective locals.update_convs(24) nth_list_update_eq nth_list_update_neq)
          
lemma cur_parInv2:"i < length ls \<Longrightarrow> j < length ls \<Longrightarrow>
       cur_par
        (ls
         [i := (ls ! i)
            \<lparr>in_mr_mode := PARTITION_RESTART, in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of COLD_START \<Rightarrow> SOME md. md \<noteq> WARM_START | NORMAL \<Rightarrow> SOME md. md \<noteq> NORMAL,
               RETURN_CODE := NO_ERROR\<rparr>] !
         j) =cur_par
        (ls ! j)"apply(cases "i=j") by auto

lemma cur_parInv3:"i < length ls \<Longrightarrow>
       \<forall>i j. i \<noteq> j \<longrightarrow> cur_par (ls ! j) \<noteq> cur_par (ls ! i) \<Longrightarrow>
       ia \<noteq> j \<Longrightarrow>
       cur_par (ls[i := (ls ! i)\<lparr>in_r_mode := PARTITION_RESTART, in_p_mode := SOME md. md \<noteq> WARM_START\<rparr>] ! j) \<noteq>
       cur_par (ls[i := (ls ! i)\<lparr>in_r_mode := PARTITION_RESTART, in_p_mode := SOME md. md \<noteq> WARM_START\<rparr>] ! ia)"
proof-
  assume a00:"i < length ls" and a01:"\<forall>i j. i \<noteq> j \<longrightarrow> cur_par (ls ! j) \<noteq> cur_par (ls ! i)" and
          a02:"ia \<noteq> j"
  have "cur_par (ls[i := (ls ! i)\<lparr>in_r_mode := PARTITION_RESTART, in_p_mode := SOME md. md \<noteq> WARM_START\<rparr>] ! j) =
        cur_par (ls ! j)"using a00 apply (cases "i=j") by auto
  moreover have "cur_par (ls[i := (ls ! i)\<lparr>in_r_mode := PARTITION_RESTART, in_p_mode := SOME md. md \<noteq> WARM_START\<rparr>] ! ia) =
        cur_par (ls ! ia)"using a00 apply (cases "i=ia") by auto
  ultimately show ?thesis using a02 a01 by auto
qed

lemma cur_parInv4:"i < length ls \<Longrightarrow>
       \<forall>i j. i \<noteq> j \<longrightarrow> cur_par (ls ! j) \<noteq> cur_par (ls ! i) \<Longrightarrow>
       ia \<noteq> j \<Longrightarrow>
       cur_par (ls[i := (ls ! i)\<lparr>in_r_mode := PARTITION_RESTART, in_p_mode := SOME md. md \<noteq> NORMAL\<rparr>] ! j) \<noteq>
       cur_par (ls[i := (ls ! i)\<lparr>in_r_mode := PARTITION_RESTART, in_p_mode := SOME md. md \<noteq> NORMAL\<rparr>] ! ia)"
proof-
  assume a00:"i < length ls" and a01:"\<forall>i j. i \<noteq> j \<longrightarrow> cur_par (ls ! j) \<noteq> cur_par (ls ! i)" and
          a02:"ia \<noteq> j"
  have "cur_par (ls[i := (ls ! i)\<lparr>in_r_mode := PARTITION_RESTART, in_p_mode := SOME md. md \<noteq> NORMAL\<rparr>] ! j) =
        cur_par (ls ! j)"using a00 apply (cases "i=j") by auto
  moreover have "cur_par (ls[i := (ls ! i)\<lparr>in_r_mode := PARTITION_RESTART, in_p_mode := SOME md. md \<noteq> NORMAL\<rparr>] ! ia) =
        cur_par (ls ! ia)"using a00 apply (cases "i=ia") by auto
  ultimately show ?thesis using a02 a01 by auto
qed

lemma scheduleInv1:"
       i < length ls \<Longrightarrow>
       Sys_Config.procs conf = length ls \<Longrightarrow>
       schedule (ls ! i) =
       schedule
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         i)"
  apply (cases "restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i))))")
  by auto

lemma ret_hmlogInv:"
       i < length ls \<Longrightarrow>
       ret_hmlog (ls ! i) =
       ret_hmlog
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         i)"
  apply (cases "restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i))))")
  by auto

lemma list_jth_Inv:"
       i < length ls \<Longrightarrow>
       j \<noteq> i \<Longrightarrow>
       ls ! j =
       (case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
        | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
        | RESET \<Rightarrow> ls
            [i := (ls ! i)
               \<lparr>in_mr_mode := PARTITION_RESTART,
                  in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                  RETURN_CODE := NO_ERROR\<rparr>]) !
       j"
  apply (cases "restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i))))")
  by auto


lemma cur_parInv_inmr:"i < length ls \<Longrightarrow>
       \<forall>i j. i \<noteq> j \<longrightarrow> cur_par (ls ! j) \<noteq> cur_par (ls ! i) \<Longrightarrow>
       ia \<noteq> j \<Longrightarrow>
       cur_par
        (ls
         [i := (ls ! i)
            \<lparr>in_mr_mode := PARTITION_RESTART, in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of COLD_START \<Rightarrow> SOME md. md \<noteq> WARM_START | NORMAL \<Rightarrow> SOME md. md \<noteq> NORMAL,
               RETURN_CODE := NO_ERROR\<rparr>] !
         j) \<noteq>
       cur_par
        (ls
         [i := (ls ! i)
            \<lparr>in_mr_mode := PARTITION_RESTART, in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of COLD_START \<Rightarrow> SOME md. md \<noteq> WARM_START | NORMAL \<Rightarrow> SOME md. md \<noteq> NORMAL,
               RETURN_CODE := NO_ERROR\<rparr>] !
         ia)"
proof-
  assume a00:"i < length ls" and a01:"\<forall>i j. i \<noteq> j \<longrightarrow> cur_par (ls ! j) \<noteq> cur_par (ls ! i)" and
         a04:"ia \<noteq> j"
  have a10:"cur_par (ls ! j) \<noteq> cur_par (ls ! ia)" using a04 a01  by auto
  have "cur_par
        (ls
         [i := (ls ! i)
            \<lparr>in_mr_mode := PARTITION_RESTART, in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of COLD_START \<Rightarrow> SOME md. md \<noteq> WARM_START | NORMAL \<Rightarrow> SOME md. md \<noteq> NORMAL,
               RETURN_CODE := NO_ERROR\<rparr>] !
         j) = cur_par (ls ! j)" using cur_parInv2 a00  by (metis (mono_tags) nth_list_update_neq)
  moreover have "cur_par
        (ls
         [i := (ls ! i)
            \<lparr>in_mr_mode := PARTITION_RESTART, in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of COLD_START \<Rightarrow> SOME md. md \<noteq> WARM_START | NORMAL \<Rightarrow> SOME md. md \<noteq> NORMAL,
               RETURN_CODE := NO_ERROR\<rparr>] !
         ia) = cur_par (ls ! ia)"using cur_parInv2 a00  by (metis (mono_tags) nth_list_update_neq)
  ultimately show ?thesis using a10 by auto
qed



lemma cur_parInv_inmrcases':"i < length ls \<Longrightarrow>j < length ls \<Longrightarrow>
       cur_par
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         j)=cur_par(ls ! j)"
  apply(cases "restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i))))")
  apply (metis Recov_Action.simps(7) locals.select_convs(25) locals.surjective locals.update_convs(24) nth_list_update_eq nth_list_update_neq)[1]
  apply (cases "i=j") apply auto    apply (cases "i=j") by auto

lemma cur_parInv_inmrcases:"i < length ls \<Longrightarrow>
       \<forall>i j. i \<noteq> j \<longrightarrow> cur_par (ls ! j) \<noteq> cur_par (ls ! i) \<Longrightarrow>ia \<noteq> j \<Longrightarrow>
       cur_par
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         j) \<noteq>
       cur_par
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         ia)"
proof-
  assume a00:"i < length ls" and a01:"\<forall>i j. i \<noteq> j \<longrightarrow> cur_par (ls ! j) \<noteq> cur_par (ls ! i)" and
         a04:"ia \<noteq> j"
  have "cur_par
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         j) =cur_par(ls ! j)"using cur_parInv_inmrcases' a00 by (metis (mono_tags) list_jth_Inv)
  moreover have "cur_par
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         ia) = cur_par(ls ! ia)"using cur_parInv_inmrcases' a00 by (metis (mono_tags) list_jth_Inv)
  ultimately show ?thesis using a01  a04 by auto
qed

lemma cur_parInv_hmlogcases:"
       i < length ls \<Longrightarrow>
       \<forall>i j. i \<noteq> j \<longrightarrow> cur_par (ls ! j) \<noteq> cur_par (ls ! i) \<Longrightarrow>
        ia \<noteq> j \<Longrightarrow>
       cur_par
        (ls[i := (ls ! i)\<lparr>ret_hmlog := SOME lg. lg \<in># logs hms, r_hmlog_aux := add_mset (SOME lg. lg \<in># logs hms) (r_hmlog_aux (ls ! i)), RETURN_CODE := NO_ERROR\<rparr>] ! j) \<noteq>
       cur_par
        (ls[i := (ls ! i)\<lparr>ret_hmlog := SOME lg. lg \<in># logs hms, r_hmlog_aux := add_mset (SOME lg. lg \<in># logs hms) (r_hmlog_aux (ls ! i)), RETURN_CODE := NO_ERROR\<rparr>] !
         ia)"
proof-
  assume a00:"i < length ls" and a01:"\<forall>i j. i \<noteq> j \<longrightarrow> cur_par (ls ! j) \<noteq> cur_par (ls ! i)" and
        a04:"ia \<noteq> j"
  have "cur_par
        (ls[i := (ls ! i)\<lparr>ret_hmlog := SOME lg. lg \<in># logs hms, r_hmlog_aux := add_mset (SOME lg. lg \<in># logs hms) (r_hmlog_aux (ls ! i)), RETURN_CODE := NO_ERROR\<rparr>] ! j) =
      cur_par(ls!j)" using a00 a01 a04 apply(cases "i=j") by auto
  moreover have "cur_par
        (ls[i := (ls ! i)\<lparr>ret_hmlog := SOME lg. lg \<in># logs hms, r_hmlog_aux := add_mset (SOME lg. lg \<in># logs hms) (r_hmlog_aux (ls ! i)), RETURN_CODE := NO_ERROR\<rparr>] !
         ia) = cur_par(ls!ia)"using a00 a01  a04 apply(cases "i=ia") by auto
  ultimately show ?thesis using a00 a01  a04 by auto
qed

lemma cur_parInv_j:"i < length ls \<Longrightarrow>
       cur_par (ls ! j) =
       cur_par
                 (ls
                  [i := (ls ! i)
                     \<lparr>in_mr_mode := PARTITION_RESTART,
                        in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of COLD_START \<Rightarrow> SOME md. md \<noteq> WARM_START | NORMAL \<Rightarrow> SOME md. md \<noteq> NORMAL,
                        RETURN_CODE := NO_ERROR\<rparr>] !
                  j)"
proof -
assume "i < length ls"
then have "cur_par (ls[i := (ls ! i) \<lparr>in_mr_mode := PARTITION_RESTART, in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of COLD_START \<Rightarrow> SOME p. p \<noteq> WARM_START | NORMAL \<Rightarrow> SOME p. p \<noteq> NORMAL, RETURN_CODE := NO_ERROR\<rparr>] ! i) = cur_par (ls ! i)"
using cur_parInv2 by blast
then show ?thesis
by (metis nth_list_update_neq)
qed

lemma inrmod_parInv_i:"i < length ls \<Longrightarrow>
       in_r_mode (ls ! i) =
       in_r_mode
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         i)"
  apply(cases "restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i))))") by auto

lemma inpmod_parInv_i:"i < length ls \<Longrightarrow>
       in_p_mode (ls ! i) =
       in_p_mode
        ((case restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i)))) of IGNORE \<Rightarrow> ls[i := (ls ! i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
          | SHUTDOWN \<Rightarrow> ls[i := (ls ! i)\<lparr>in_mp_mode := IDLE, RETURN_CODE := NO_ERROR\<rparr>]
          | RESET \<Rightarrow> ls
              [i := (ls ! i)
                 \<lparr>in_mr_mode := PARTITION_RESTART,
                    in_mp_mode := case part_get_mode ps (cur_par (ls ! i)) of WARM_START \<Rightarrow> COLD_START | COLD_START \<Rightarrow> COLD_START | NORMAL \<Rightarrow> WARM_START,
                    RETURN_CODE := NO_ERROR\<rparr>]) !
         i)"
  apply(cases "restart_action (action_of_hm (get_hm_by_id (i_log (ls ! i))))") by auto


lemma StaRaiseNotiporc:"i < procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> )
     (HealthMonitoring.Rely_part i)"   
  by(metis Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotReport 
            HM_state_conf_Raise Sta_iprocNot)

lemma "i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter> \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
         \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by (metis Sta_intro StaRaiseNotiporc StaHandlerSuci Suc_eq_plus1)

lemma execute_sat_Raise:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                                   (Raise_App_Error,
                                    i) sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             Raise_App_Error\<rbrace>, HealthMonitoring.Rely_part
                                                                i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
apply(rule Call)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotReport HM_state_conf_NotGet HM_state_conf_Raise)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def )[1]
apply (auto simp add:HM_raise_body)[1]
unfolding RAISE_APP_ERROR_def
apply(rule If)
apply(metis Sta_intro HM_state_confImRely HM_state_conf_NotReport HM_state_conf_NotGet HM_state_conf_Raise)[1]
using UnChangedState_Guarantee apply auto[1]   
apply(rule Basic)
apply(metis Sta_intro Sta_iproc HM_state_confImRely HM_state_conf_NotReport 
            HM_state_conf_NotGet HM_state_conf_Raise)[1]
apply (smt Rely_part_def Rely_part_HM_def Sta_def mem_Collect_eq split_conv xstate.simps(1))[1]
apply(auto simp add:  HM_state_conf_def get_logs_mutex_def set_logs_mutex_def Guarantee_part_create_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1] 
apply(auto simp add:  HM_state_conf_def get_logs_mutex_def set_logs_mutex_def Guarantee_part_create_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1] 
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                            - \<lbrace>i_proc (\<acute>locals ! i) \<noteq>
                                               ERROR_PROCESSES\<rbrace>\<inter>
                                             \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace>"])  
apply(simp add:Sta_UNIV)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotReport 
                    HM_state_conf_Raise Sta_iprocNot)[1]
apply(auto simp add:UnChangedState_Guarantee)[1]
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                            - \<lbrace>i_proc (\<acute>locals ! i) \<noteq>
                                               ERROR_PROCESSES\<rbrace>\<inter>
                                             \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotReport 
                    HM_state_conf_Raise Sta_iprocNot)[1]
apply(auto simp add:UnChangedState_Guarantee)[1]
apply(rule Await)
apply(metis Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotReport 
            HM_state_conf_Raise Sta_iprocNot)[1]
apply(metis Sta_intro Sta_assoc HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotReport 
                    HM_state_conf_Raise Sta_iprocNot StaHandlerSuci Suc_eq_plus1)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def 
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1]
apply(rule If)
apply(metis Sta_intro Sta_assoc HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotReport 
                    HM_state_conf_Raise Sta_iprocNot StaHandlerSuci Suc_eq_plus1)[1]
using UnChangedState_Guarantee apply auto[1]  
apply (rule Call)
apply(metis StaHandlerSuciNotEx Suc_eq_plus1)[1]
using UnChangedState_Guarantee apply auto[1]
apply(auto simp add: \<Gamma>_def)[1] 
apply(auto simp add: HM_table_body)[1] 
unfolding HM_CONFIG_TABLE_def
apply(rule If)   
apply(metis StaHandlerSuciNotEx Suc_eq_plus1)[1]
using UnChangedState_Guarantee apply auto[1]
apply(rule Basic)  
apply(metis Sta_intro Sta_Notexist_error_id StaHandlerSuciNotEx Suc_eq_plus1)[1]
apply(metis Sta_intro Sta_assoc HM_state_confImRely HM_state_conf_NotReport 
            HM_state_conf_NotGet HM_state_conf_Raise Sta_iprocNot StaHandlerSuci Suc_eq_plus1)[1]
apply(auto simp add:  HM_state_conf_def get_logs_mutex_def set_logs_mutex_def Guarantee_part_create_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1] 
apply(auto simp add:  HM_state_conf_def get_logs_mutex_def set_logs_mutex_def Guarantee_part_create_def
    Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1] 
(*apply (metis cur_parInv'_1)[1]*)
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                                - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
                                                \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                                \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
                                                - \<lbrace>\<not> exist_error_id
                                                       (i_log
                                                         (\<acute>locals !
                                                          i))\<rbrace>\<inter>
                                             \<lbrace>hm_table_mutex \<acute>hm_error = i+1\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(metis Sta_intro StaHandlerSuciNotEx Sta_exist_error_id' Suc_eq_plus1)[1]
apply(auto simp add:UnChangedState_Guarantee)[1]
apply(rule Await)
apply(metis Sta_intro StaHandlerSuciNotEx Sta_exist_error_id' Suc_eq_plus1)[1]
apply(metis Sta_intro Sta_assoc StaHandlerSuciNotEx Sta_exist_error_id' Sta_tableMutexSuci Suc_eq_plus1)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def 
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1]
apply(rule Await)
apply(metis Sta_intro StaHandlerSuciNotEx Sta_exist_error_id' Sta_tableMutexSuci Suc_eq_plus1)[1]
apply(metis Sta_intro HM_state_confImRely Sta_iprocNot StaHandlerSuci 
            HM_state_conf_NotReport HM_state_conf_NotGet HM_state_conf_Raise Suc_eq_plus1)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def 
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1]
apply (smt Recov_Action.exhaust Recov_Action.simps(7) Recov_Action.simps(8) Recov_Action.simps(9) length_list_update)[1]
using eventINv apply fastforce
apply (simp add: ilogInv)
using i_procInv apply fastforce
using cur_parInv apply blast
apply (simp add: list_jth_Inv)      
using ret_hmlogInv apply blast
apply (smt Recov_Action.exhaust Recov_Action.simps(7) Recov_Action.simps(8) Recov_Action.simps(9) length_list_update)
using eventINv apply fastforce
using eventINv apply fastforce
using eventINv apply fastforce                           
apply (metis i_procInv)   
apply (rule Call)
apply(metis StaHandlerSuci_NotEx Suc_eq_plus1)[1]
using UnChangedState_Guarantee apply auto[1]
apply(auto simp add: \<Gamma>_def)[1] 
apply(auto simp add: HM_errorhandler_body)[1] 
unfolding error_handler_def
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                             - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
                                             \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                             - \<lbrace>\<not> exist_error_handler
                                                    \<acute>hm_error\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(metis StaHandlerSuci_NotEx Suc_eq_plus1)[1]
apply(auto simp add:UnChangedState_Guarantee)[1]
apply (rule Call)
apply(metis StaHandlerSuci_NotEx Suc_eq_plus1)[1]
using UnChangedState_Guarantee apply auto[1]
apply(auto simp add: \<Gamma>_def)[1] 
apply(auto simp add: HM_get_body)[1] 
unfolding GET_ERROR_STATUS_def
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                               \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                               - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
                                               \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                               - \<lbrace>\<not> exist_error_handler
                                                      \<acute>hm_error\<rbrace>\<inter>
                                             \<lbrace>get_logs_mutex \<acute>hmlogs = Suc i\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(metis StaHandlerSuci_NotEx Suc_eq_plus1)[1]
apply(auto simp add:UnChangedState_Guarantee)[1] 
apply(rule Await)
using StaHandlerSuci_NotEx apply auto[1]
using StaHandlerSuci_NotEx Sta_intro StalogsSuci apply fastforce
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def 
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1]
apply(rule Await)
using StaHandlerSuci_NotEx apply auto[1]
using StaHandlerSuci_NotEx Sta_intro StalogsSuci apply fastforce
apply(metis StaHandlerSuci_NotEx Suc_eq_plus1)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def 
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1]
apply(rule If)
apply(metis StaHandlerSuci_NotEx Suc_eq_plus1)[1]
using UnChangedState_Guarantee apply auto[1]  
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                             - \<lbrace>i_proc (\<acute>locals ! i) \<noteq> ERROR_PROCESSES\<rbrace> \<inter>
                                             \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                             - \<lbrace>\<not> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
                                             \<lbrace>part_exists \<acute>partitions
                                               (cur_par
                                                 (\<acute>locals !
                                                  i))\<rbrace> \<inter> \<lbrace>part_get_mutex \<acute>partitions (cur_par (\<acute>locals ! i)) = Suc i\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(smt Sta_intro Sta_assoc StaHandlerSuci_NotEx Sta_partExist Suc_eq_plus1 Collect_cong)[1]
using UnChangedState_Guarantee apply auto[1]
apply(rule Await)
apply(smt Sta_intro Sta_assoc StaHandlerSuci_NotEx Sta_partExist Suc_eq_plus1 Collect_cong)[1]
apply(auto simp add: Sta_partExistMutex')[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def part_exists_def
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def part_set_mutex_def
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1] 
apply(rule Await)
apply(auto simp add: Sta_partExistMutex')[1]
apply (metis Sta_intro StaRaiseNotiporc StaHandlerSuci Suc_eq_plus1)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def part_set_mutex_def
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def part_get_mode_def
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def part_exists_def)[1]
(*apply (metis locals.select_convs(25) locals.surjective locals.update_convs(24) nth_list_update_eq nth_list_update_neq)[1]
apply (metis cur_parInv_hmlogcases)*)
  
apply (rule conseqPre) 
apply (rule Skip)
apply (metis Sta_intro StaRaiseNotiporc StaHandlerSuci Suc_eq_plus1)[1]
using UnChangedState_Guarantee apply auto[1]
apply auto[1]
apply(rule Basic)
apply (metis Sta_intro StaRaiseNotiporc StaHandlerSuci Suc_eq_plus1)[1]
apply (simp add: Sta_property1)[1]
apply(auto simp add:  HM_state_conf_def get_logs_mutex_def set_logs_mutex_def Guarantee_part_create_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def 
      get_handler_mutex_def set_handler_mutex_def)[1] 
by(auto simp add:  HM_state_conf_def get_logs_mutex_def set_logs_mutex_def Guarantee_part_create_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]


lemma execute_sat_Create:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                                   (Create_Error_Handler,
                                    i) sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             Create_Error_Handler\<rbrace>, HealthMonitoring.Rely_part
                                                                     i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
apply(rule Call)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet 
        HM_state_conf_NotRaise HM_state_conf_NotReport HM_state_conf_Create)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def )[1]
apply (auto simp add:HM_create_body)[1]
unfolding CREATE_ERROR_HANDLER_def
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) =
                                              Create_Error_Handler\<rbrace> \<inter> 
    \<lbrace>get_handler_mutex \<acute>hm_error = Suc i\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet 
        HM_state_conf_NotRaise HM_state_conf_NotReport HM_state_conf_Create)[1]
apply(auto simp add:UnChangedState_Guarantee)[1] 
apply(rule Await)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet 
        HM_state_conf_NotRaise HM_state_conf_NotReport HM_state_conf_Create)[1]

apply (auto simp add: StaCreateHandlerSuci)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
        set_handler_mutex_def get_handler_mutex_def Guarantee_part_def part_set_mutex_def
        Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def Guarantee_part_create_def)[1]
apply(rule Await)
apply(metis Sta_intro HM_state_confImRely HM_state_conf_NotGet Suc_eq_plus1
        HM_state_conf_NotRaise HM_state_conf_NotReport HM_state_conf_Create StaHandlerSuci)[1]
apply (simp add: Sta_property1)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
        set_handler_mutex_def get_handler_mutex_def Guarantee_part_def part_set_mutex_def
        Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def Guarantee_part_create_def)[1]
(*apply (simp add: part_mutexInv')
by (metis (no_types, lifting) locals.ext_inject locals.surjective locals.update_convs(24) nth_list_update_eq nth_list_update_neq)
*)done



lemma execute_sat_Handler:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                                   (Error_Handler,
                                    i) sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             Error_Handler\<rbrace>, HealthMonitoring.Rely_part
                                                              i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
apply(rule Call)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_Handler)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def )[1]
apply (auto simp add:HM_errorhandler_body)[1]
unfolding error_handler_def
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) =
                                              Error_Handler\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_Handler)[1]
apply(auto simp add:UnChangedState_Guarantee)[1]
apply (rule Call)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_Handler)[1]
using UnChangedState_Guarantee apply auto[1]
apply(auto simp add: \<Gamma>_def)[1] 
apply(auto simp add: HM_get_body)[1] 
unfolding GET_ERROR_STATUS_def
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) =
                                              Error_Handler\<rbrace>\<inter> 
    \<lbrace>get_logs_mutex \<acute>hmlogs = Suc i\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_Handler)[1]
apply(auto simp add:UnChangedState_Guarantee)[1]
apply(rule Await)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_Handler)[1]
apply(metis Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise Suc_eq_plus1
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_Handler StalogsSuci)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def 
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def 
                    Guarantee_part_handler_def)[1]   
apply(rule Await)
apply(auto simp add:StaHandlerlogsSuci)[1]
apply(metis Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise Suc_eq_plus1
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_Handler StalogsSuci)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def 
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def 
                    Guarantee_part_handler_def)[1]   
apply(rule If)
apply (simp add: HM_state_confImRely HM_state_conf_Handler HM_state_conf_NotCreate HM_state_conf_NotGet 
                HM_state_conf_NotRaise HM_state_conf_NotReport Sta_intro)[1]
using UnChangedState_Guarantee apply auto[1]  
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
                                             \<lbrace>part_exists \<acute>partitions
                                               (cur_par
                                                 (\<acute>locals !
                                                  i))\<rbrace>\<inter> 
    \<lbrace>part_get_mutex \<acute>partitions (cur_par (\<acute>locals ! i))  = Suc i\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_Handler Sta_partExist)[1]
apply(auto simp add:UnChangedState_Guarantee)[1]
apply(rule Await)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_Handler Sta_partExist)[1]
apply(auto simp add: Sta_partExistMutex)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def 
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def 
                    Guarantee_part_handler_def part_set_mutex_def part_exists_def)[1]  
apply(rule Await)
apply(auto simp add: Sta_partExistMutex)[1]
using Sta_property1 apply blast
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def 
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def 
                    Guarantee_part_handler_def part_set_mutex_def part_exists_def)[1]    
apply (rule conseqPre) 
apply (rule Skip)
apply (auto simp add:Sta_property1)[1] 
using UnChangedState_Guarantee apply auto[1]
unfolding Guarantee_part_create_def Guarantee_part_handler_def 
by auto

lemma execute_sat_Table:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                                   (Hm_Config_Table,
                                    i) sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             Hm_Config_Table\<rbrace>, HealthMonitoring.Rely_part
                                                                i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
apply(rule Call)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_NotHandler HM_state_conf_table)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def )[1]
apply (auto simp add:HM_table_body)[1]
unfolding HM_CONFIG_TABLE_def
apply(rule If) 
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_NotHandler HM_state_conf_table)[1]
using UnChangedState_Guarantee apply auto[1]   
apply(rule Basic)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_NotHandler 
          HM_state_conf_table Sta_Notexist_error_id)[1]
apply(auto simp add: Sta_property1)[1]
apply(auto simp add:  HM_state_conf_def get_logs_mutex_def set_logs_mutex_def Guarantee_part_create_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def
      Guarantee_part_table_def part_get_mutex_def)[1] 
apply auto[1]
apply (simp add: HM_state_conf_def)
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) = Hm_Config_Table\<rbrace> \<inter>
                                                - \<lbrace>\<not> exist_error_id
                                                       (i_log
                                                         (\<acute>locals !
                                                          i))\<rbrace>\<inter> 
    \<lbrace>hm_table_mutex \<acute>hm_error = Suc i\<rbrace>"]) 
apply(simp add:Sta_UNIV)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_NotHandler 
          HM_state_conf_table Sta_exist_error_id')[1]
apply(auto simp add:UnChangedState_Guarantee)[1]
apply(rule Await)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_NotHandler 
          HM_state_conf_table Sta_exist_error_id')[1]
apply(auto simp add:StatableMutexSuci)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def 
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def 
                    Guarantee_part_handler_def Guarantee_part_table_def)[1] 
apply(rule Await)
apply(auto simp add:StatableMutexSuci)[1]
apply(auto simp add:Sta_property1)[1]
apply(simp add:Sta_UNIV)
apply vcg
apply(auto simp add: HM_state_conf_def get_logs_mutex_def set_logs_mutex_def part_get_mutex_def 
                    set_handler_mutex_def get_handler_mutex_def Guarantee_part_def 
                    Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def 
                    Guarantee_part_handler_def Guarantee_part_table_def)[1]
apply (smt Recov_Action.exhaust Recov_Action.simps(7) Recov_Action.simps(8) Recov_Action.simps(9) length_list_update)[1]
apply(metis eventINv)  
apply(metis ilogInv) 
apply(metis i_procInv)
apply(metis inrmod_parInv_i)
apply(metis inpmod_parInv_i) 
apply(metis ret_hmlogInv)
apply(metis cur_parInv)
apply(metis list_jth_Inv)
by (metis (no_types) Evnt.distinct(269) eventINv)



lemma execute_sat:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i 
  sat [Collect HM_state_conf, Rely_part i, Guarantee_part i, 
  \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding execute_service_def
apply(rule If)
using HM_state_confImRely apply auto[1]
using UnChangedState_Guarantee apply auto[1]  
using execute_sat_report apply auto[1] 
apply (rule If)       
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotReport)[1]
using UnChangedState_Guarantee apply auto[1]
using execute_sat_report_get apply auto[1]
apply(rule If)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotReport)[1]
using UnChangedState_Guarantee apply auto[1]  
using execute_sat_Raise apply auto[1] 
apply(rule If)     
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet 
        HM_state_conf_NotRaise HM_state_conf_NotReport)[1]
using UnChangedState_Guarantee apply auto[1]
apply (simp add:execute_sat_Create)
apply(rule If)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet 
        HM_state_conf_NotRaise HM_state_conf_NotReport HM_state_conf_NotCreate)[1]
using UnChangedState_Guarantee apply auto[1]
using execute_sat_Handler apply auto[1]      
apply(rule If)
apply(auto simp add:Sta_intro HM_state_confImRely HM_state_conf_NotGet HM_state_conf_NotRaise
         HM_state_conf_NotReport HM_state_conf_NotCreate HM_state_conf_NotHandler)[1]
using UnChangedState_Guarantee apply auto[1]
using execute_sat_Table apply auto[1]
apply (rule conseqPre) 
apply (rule Skip)
apply (auto simp add:Sta_property1)[1] 
using UnChangedState_Guarantee apply auto[1]
unfolding Guarantee_part_create_def Guarantee_part_handler_def 
by auto


theorem create_exist:
"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  (COBEGIN SCHEME [0 \<le> i < procs conf]
  (execute_service i, 
    {s. HM_state_conf s} ,  
    Rely_part i, Guarantee_part  i, 
    \<lbrace>evnt (\<acute>locals!i) = Create_Error_Handler\<longrightarrow>
     exist_error_handler \<acute>hm_error\<rbrace>,UNIV)
  COEND)
  SAT 
  [{s. HM_state_conf s},       
    {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> y1=x1}, 
    {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, 
    \<lbrace>(\<forall>i< (procs conf). evnt (\<acute>locals!i) = Create_Error_Handler)\<longrightarrow>
                        exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
apply (subgoal_tac "procs conf>0")                  
apply (rule Parallel) 
apply(auto simp add: Rely_def Guar_def)[1]    
apply (auto simp add: Rely_part_def)[1]  
using GuarImplyRely apply blast   
apply(simp add:Guar_def)[1]
apply(simp add: Guarantee_Id)[1]
apply(auto simp add:Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def 
                    Guarantee_part_raise_def Guarantee_part_create_def Guarantee_part_handler_def )[1]
apply(auto simp add:Pre_def)[1]
apply(auto simp add:Post_def )[1] 
apply(auto simp add:Abr_def)[1]
apply(auto simp add:Pre_def Rely_def Com_def Guar_def Post_def Abr_def)[1]  
using execute_sat apply simp 
by(auto intro:n_n)  

end