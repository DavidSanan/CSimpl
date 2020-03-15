theory HealthMonitoring
  imports "../Partition/PartitionManager"
begin
(* \<forall>i<length (locals_' s). hm_exists conf (hme (i_log((locals_' s)!i))) \<and> *)
(*Id, {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}*)

definition HM_state_conf :: "'a vars_hm_scheme \<Rightarrow> bool" where
  "HM_state_conf s \<equiv> 
  procs conf = length (locals_' s)"    

(*\<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode((locals_' x1)!i) = in_r_mode((locals_' y1)!i) \<and>
  in_p_mode((locals_' x1)!i) = in_p_mode((locals_' y1)!i) \<and>
  ret_hmlog((locals_' x1)!i) = ret_hmlog((locals_' y1)!i) \<and>
  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1))*)

definition Guarantee_part_create where
  "Guarantee_part_create i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>
  syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1) \<and>
  handler_mutex (hm_error_' x1) = handler_mutex (hm_error_' y1) \<and>

  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   \<not> exist_error_handler (hm_error_' x1) \<and> exist_error_handler (hm_error_' y1)) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>
  logs (hmlogs_' x1) = logs (hmlogs_' y1)"

definition Guarantee_part_raise where
  "Guarantee_part_raise i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (\<not>(syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<longrightarrow> 
    ret_hmlog((locals_' x1)!i) = ret_hmlog((locals_' y1)!i)) \<and>

  (in_r_mode ((locals_' x1)!i) \<noteq> in_r_mode ((locals_' y1)!i) \<or>
   in_p_mode ((locals_' x1)!i) \<noteq> in_p_mode ((locals_' y1)!i)  \<longrightarrow>
   (handler_mutex (hm_error_' x1) = i+1 \<and> handler_mutex (hm_error_' y1) = 0)) \<and>
  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1))\<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) "
(*
definition Guarantee_part_handler where
  "Guarantee_part_handler i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) "
*)

(*
  (\<forall>j\<noteq>i. evnt (locals_' x1 !j) \<noteq> Error_Handler \<longrightarrow>
    handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> handler_mutex (hm_error_' y1) \<noteq> j+1)\<and>

  (\<forall>j\<noteq>i. 
    handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> handler_mutex (hm_error_' y1) \<noteq> j+1)\<and>*)

definition Guarantee_part_handler where
  "Guarantee_part_handler i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (\<not>(syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<longrightarrow> 
    ret_hmlog((locals_' x1)!i) = ret_hmlog((locals_' y1)!i)) \<and>

  (in_r_mode ((locals_' x1)!i) \<noteq> in_r_mode ((locals_' y1)!i) \<or>
   in_p_mode ((locals_' x1)!i) \<noteq> in_p_mode ((locals_' y1)!i)  \<longrightarrow>
   (handler_mutex (hm_error_' x1) = i+1 \<and> handler_mutex (hm_error_' y1) = 0)) \<and>
  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1))\<and>


  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) "

definition Guarantee_part_get where
  "Guarantee_part_get i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (\<not>(syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<longrightarrow> 
    ret_hmlog((locals_' x1)!i) = ret_hmlog((locals_' y1)!i)) \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)) \<and>
  handler_mutex (hm_error_' x1) = handler_mutex (hm_error_' y1)"

definition Guarantee_part_report where
  "Guarantee_part_report i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>
  handler_mutex (hm_error_' x1) = handler_mutex (hm_error_' y1) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  )  "

definition Rely_part_HM where
  "Rely_part_HM i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
      i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j) ) \<and>

  ((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)) \<and>

  (
    handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    handler_mutex (hm_error_' x1) \<noteq> i+1 \<and> handler_mutex (hm_error_' y1) \<noteq> i+1) \<and>

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    syslog_get_mutex (hmlogs_' x1) \<noteq> i+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> i+1) \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) \<noteq> i+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> i+1)) \<and> 

  timer_' x1 = timer_' y1"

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
     (evnt (locals_' x1 !i) = Error_Handler \<longrightarrow> Guarantee_part_handler i x1 y1)  ) \<and>
    (evnt (locals_' x1 !i) \<noteq> ReportT_App_Message \<and>
      evnt (locals_' x1 !i) \<noteq> Get_Error_Status \<and>
      evnt (locals_' x1 !i) \<noteq> Raise_App_Error \<and>
      evnt (locals_' x1 !i) \<noteq> Create_Error_Handler \<and>
      evnt (locals_' x1 !i) \<noteq> Error_Handler \<longrightarrow> x1=y1) 
    }"

lemma "
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)) \<Longrightarrow>
  i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1) \<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1))"
 by auto


lemma "
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)) \<Longrightarrow>
  i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1) " by auto

lemma "(\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and> i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
ret_n((locals_' x1)!j) = ret_n((locals_' y1)!j) " by fastforce


lemma "(exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
      \<not> exist_error_handler (hm_error_' x1) \<and> exist_error_handler (hm_error_' y1))  \<Longrightarrow>
  ((exist_error_handler (hm_error_' x1) ) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1))" by fastforce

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
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) ) \<and>

i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(syslog_get_mutex (hmlogs_' x1) = j+1) \<longrightarrow>  

      logs (hmlogs_' x1) = logs (hmlogs_' y1)
"by fastforce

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

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
     (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>
i\<noteq>j \<and> x1\<noteq>y1 \<Longrightarrow>
(syslog_get_mutex (hmlogs_' x1) = j+1) \<longrightarrow>  
      syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1)

"by fastforce

definition creat_error_handler :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "creat_error_handler i \<equiv>
   AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True    
    (IF\<^sub>s \<not> (exist_error_handler \<acute>hm_error) THEN 
          \<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr>exist_error_handler :=True\<rparr>
     FI)"

(*definition get_a_hmlog :: "hmlog multiset \<Rightarrow> hmlog" where
  "get_a_hmlog hms = (SOME hm. hm \<in># hms)"*)

definition raise_app_error :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where 
  "raise_app_error i \<equiv> 
  IF i_proc (\<acute>locals!i) = ERROR_PROCESSES \<and> 
     exist_error_handler \<acute>hm_error THEN 
     
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (handler_mutex \<acute>hm_error = 0)
              (\<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr> handler_mutex:= i+1\<rparr>));;

    Call (Error_Handler, i)
    
  FI
  "

definition error_handler :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "error_handler i \<equiv>let p_cur = the o partition_conf conf o current i o schedule;
                        ha = (\<lambda>l. hm_action(the (hm_conf_action conf (hme(ret_hmlog l)) (part_type (p_cur l))))) in
  IF (handler_mutex \<acute>hm_error = i+1) THEN
  Call (Get_Error_Status, i);;

  AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True 
  ( IF\<^sub>s ha(\<acute>locals!i) = SYS_COLD_RESET THEN
        \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := HM_MODULE_RESTART,
                                            in_p_mode := COLD_START,
                                            ret_n := 1,
                                            releaseMutexFlag_raise := False\<rparr>]
    FI;;\<^sub>s
    IF\<^sub>s ha(\<acute>locals!i) = SYS_WARM_RESET THEN
        \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := HM_MODULE_RESTART,
                                            in_p_mode := WARM_START,
                                            ret_n := 1,
                                            releaseMutexFlag_raise := False\<rparr>]
    FI;;\<^sub>s 
    (\<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr> handler_mutex:= 0\<rparr>)
  ) FI"

definition get_error_status :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "get_error_status i \<equiv>
  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
    (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
    (IF\<^sub>s size (logs \<acute>hmlogs) = 0 THEN              
      \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0,
                                          releaseMutexFlag_raise := True\<rparr>]
      ELSE
        \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_hmlog := (SOME m. m \<in># (logs \<acute>hmlogs))\<rparr>];;\<^sub>s
        \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := (logs \<acute>hmlogs) - {#ret_hmlog(\<acute>locals!i)#}\<rparr>;;\<^sub>s
        \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals!i) +
                                                           {#ret_hmlog (\<acute>locals!i)#},
                                            ret_n := 1,
                                            releaseMutexFlag_raise := True\<rparr>]
     FI;;\<^sub>s
    \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0)
  )
"

definition report_app_message :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "report_app_message i \<equiv>
  IF hm_exists conf (hme (i_log (\<acute>locals ! i))) THEN
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
            (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True    
      (IF\<^sub>s size (logs \<acute>hmlogs) < noele conf THEN 
        \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := logs \<acute>hmlogs + {#i_log (\<acute>locals ! i)#}\<rparr>;;\<^sub>s
        \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)
                           \<lparr>a_hmlog_aux := a_hmlog_aux (\<acute>locals ! i) + {#i_log (\<acute>locals ! i)#}, 
                            ret_n := 1\<rparr>
      ELSE 
       \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr>
      FI;;\<^sub>s
      \<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs 0))
  FI"


primrec events::"Evnt \<Rightarrow> nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where 
    "events ReportT_App_Message m = (report_app_message m)"
  | "events Get_Error_Status m = (get_error_status m)"
  | "events Raise_App_Error m = (raise_app_error m)"
  | "events Create_Error_Handler m = (creat_error_handler m)"
  | "events Error_Handler m = (error_handler m)" 
  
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
  FI FI FI FI FI"  
  
definition \<Gamma> :: "(Evnt\<times>nat) \<Rightarrow> ((vars_hm,(Evnt\<times>nat),Faults,Events) com) option" where
  "\<Gamma> \<equiv> (\<lambda> (e,m). if (m<procs conf) then Some (events e m) else None)"
    
subsection {*Properties*}
subsubsection {*Sta*}


lemma HM_state_confImRely: "i < procs conf \<Longrightarrow> 
  Sta (Collect HM_state_conf) (Rely_part i)"
unfolding HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def
by auto 

lemma UnChangedState_Guarantee:" i < Sys_Config.procs conf \<Longrightarrow> 
  (Normal s, Normal s) \<in> HealthMonitoring.Guarantee_part i"
apply(auto simp add: Guarantee_part_def Guarantee_part_report_def Guarantee_part_raise_def
     Guarantee_part_get_def Guarantee_part_create_def Guarantee_part_handler_def)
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
(*
lemma Sta02: "i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
         \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def) *)

lemma Sta03: "
 i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)
(*
lemma Sta04:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def) *)
(*
lemma Sta05:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
         \<lbrace>syslog_get_mutex \<acute>hmlogs = i + 1\<rbrace>)
     (HealthMonitoring.Rely_part i)"
by(auto simp add: HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)
*)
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

lemma HM_create_body[HMbody]:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma> (Create_Error_Handler, i) = Some (creat_error_handler i)"
  unfolding \<Gamma>_def by auto

lemma HM_errorhandler_body[HMbody]:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma> (Error_Handler, i) = Some (error_handler i)"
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

lemma "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
    evnt (locals_' x1 ! i) = Set_Partition_Mode \<Longrightarrow>
  Guarantee_part_set_mode i x1 y1 \<Longrightarrow> Rely_part_set_mode j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "evnt (locals_' x1 ! i) = Set_Partition_Mode" and
    a02: "Guarantee_part_set_mode i x1 y1"
  
  have a10:"
  let p_cur = the o partition_conf conf o current i o schedule in
      length (locals_' x1) = length (locals_' y1) \<and>
      evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
      pt ((locals_' x1)!i) =  pt ((locals_' y1)!i) \<and>
      i_partition ((locals_' x1)!i) = i_partition ((locals_' y1)!i) \<and>
      in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
      pt_name ((locals_' x1)!i) = pt_name ((locals_' y1)!i) \<and>
      a_que_aux ((locals_' x1)!i) = a_que_aux ((locals_' y1)!i) \<and> 
      r_que_aux ((locals_' x1)!i) = r_que_aux ((locals_' y1)!i) \<and>
      schedule ((locals_' x1)!i) =  schedule ((locals_' y1)!i) \<and>
      (\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and>
      timer_' x1 = timer_' y1 
      \<and>
      (part_get_mutex (partitions_' x1) (i_partition ((locals_' x1)!i)) \<noteq> part_get_mutex (partitions_' y1) (i_partition ((locals_' x1)!i)) \<longrightarrow>
      (part_get_mutex (partitions_' x1) (i_partition ((locals_' x1)!i)) = 0 \<or> part_get_mutex (partitions_' y1) (i_partition ((locals_' x1)!i)) = 0) \<and>
      (part_get_mutex (partitions_' x1) (i_partition ((locals_' x1)!i)) = i+1 \<or> part_get_mutex (partitions_' y1) (i_partition ((locals_' x1)!i)) = i+1))
      \<and>
      (partitions_' x1 \<noteq> partitions_' y1 \<longrightarrow>
      (part_get_mutex (partitions_' x1) (i_partition ((locals_' x1)!i)) = i+1 \<or> part_get_mutex (partitions_' y1) (i_partition ((locals_' x1)!i)) = i+1) \<and>
       part_exists (partitions_' x1) (i_partition ((locals_' x1)!i)) \<and>
       part_exists (partitions_' y1) (i_partition ((locals_' x1)!i)) \<and>
       ((part_mode (the (partitions_' x1 (i_partition ((locals_' x1)!i)))) \<noteq> part_mode (the (partitions_' y1 (i_partition ((locals_' x1!i))))) \<or>
         part_restart (the (partitions_' x1 (i_partition ((locals_' x1)!i)))) \<noteq> part_restart (the (partitions_' y1 (i_partition ((locals_' x1)!i))))) \<longrightarrow>
         ((i_partition ((locals_' x1)!i) = (current i (schedule ((locals_' x1)!i)))) \<or> part_type (p_cur ((locals_' x1)!i)) = SYSTEM_PARTITION) \<and>
            part_mode (the ((partitions_' y1) (i_partition ((locals_' x1)!i)))) = (in_p_mode (locals_' x1!i)) \<and>
           (part_mode (the ((partitions_' x1) (i_partition ((locals_' x1)!i)))) = COLD_START \<longrightarrow> (in_p_mode ((locals_' x1)!i)) \<noteq> WARM_START) \<and>
           part_restart (the ((partitions_' y1) (i_partition (locals_' x1!i)))) = (in_r_mode ((locals_' x1)!i))))
      \<and>
      (\<forall>p_id. p_id \<noteq> (i_partition ((locals_' x1)!i)) \<longrightarrow> (partitions_' x1) p_id = (partitions_' y1) p_id)"
    using a02 Guarantee_part_set_mode_def by blast

  hence "let p_cur = the o partition_conf conf o current i o schedule in
  (partitions_' x1 \<noteq> partitions_' y1 \<longrightarrow>
      (part_get_mutex (partitions_' x1) (i_partition ((locals_' x1)!i)) = i+1 \<or> part_get_mutex (partitions_' y1) (i_partition ((locals_' x1)!i)) = i+1) \<and>
       part_exists (partitions_' x1) (i_partition ((locals_' x1)!i)) \<and>
       part_exists (partitions_' y1) (i_partition ((locals_' x1)!i)) \<and>
       ((part_mode (the (partitions_' x1 (i_partition ((locals_' x1)!i)))) \<noteq> part_mode (the (partitions_' y1 (i_partition ((locals_' x1!i))))) \<or>
         part_restart (the (partitions_' x1 (i_partition ((locals_' x1)!i)))) \<noteq> part_restart (the (partitions_' y1 (i_partition ((locals_' x1)!i))))) \<longrightarrow>
         ((i_partition ((locals_' x1)!i) = (current i (schedule ((locals_' x1)!i)))) \<or> part_type (p_cur ((locals_' x1)!i)) = SYSTEM_PARTITION) \<and>
            part_mode (the ((partitions_' y1) (i_partition ((locals_' x1)!i)))) = (in_p_mode (locals_' x1!i)) \<and>
           (part_mode (the ((partitions_' x1) (i_partition ((locals_' x1)!i)))) = COLD_START \<longrightarrow> (in_p_mode ((locals_' x1)!i)) \<noteq> WARM_START) \<and>
           part_restart (the ((partitions_' y1) (i_partition (locals_' x1!i)))) = (in_r_mode ((locals_' x1)!i))))
      \<and>
      (\<forall>p_id. p_id \<noteq> (i_partition ((locals_' x1)!i)) \<longrightarrow> (partitions_' x1) p_id = (partitions_' y1) p_id)" unfolding Let_def by blast

  hence "\<forall>p_id. p_id \<noteq> (i_partition ((locals_' x1)!i)) \<longrightarrow> (partitions_' x1) p_id = (partitions_' y1) p_id"unfolding Let_def by auto
  hence "
  (partitions_' x1 \<noteq> partitions_' y1 \<longrightarrow> 
    partitions_' x1(i_partition ((locals_' x1)!i))  \<noteq> partitions_' y1 (i_partition ((locals_' x1)!i)) )"
proof-
    let ?pid = "(i_partition ((locals_' x1)!i))"
  {assume "\<not> ?thesis"
    hence tt:"(partitions_' x1 \<noteq> partitions_' y1 \<and> partitions_' x1 ?pid = partitions_' y1 ?pid)" by auto
    hence "partitions_' x1 \<noteq> partitions_' y1" by simp
    have "\<forall>p_id. p_id \<noteq> ?pid \<longrightarrow> (partitions_' x1) p_id = (partitions_' y1) p_id" using a10 unfolding Let_def by auto
    hence "partitions_' x1 ?pid \<noteq> partitions_' y1 ?pid"
      proof-
        {assume "partitions_' x1 ?pid = partitions_' y1 ?pid"
          hence "\<forall>p_id. p_id = ?pid \<longrightarrow> (partitions_' x1) p_id = (partitions_' y1) p_id" by blast
          moreover have "\<forall>p_id. p_id \<noteq> ?pid \<longrightarrow> (partitions_' x1) p_id = (partitions_' y1) p_id"
            using `\<forall>p_id. p_id \<noteq> ?pid \<longrightarrow> (partitions_' x1) p_id = (partitions_' y1) p_id` by blast
          ultimately have "partitions_' x1  = partitions_' y1" by blast
        hence False using `partitions_' x1 \<noteq> partitions_' y1` by blast}
        thus ?thesis by blast
      qed
    hence "False" using tt by blast
  }
  thus ?thesis  by blast
qed

  moreover have "partitions_' x1(i_partition ((locals_' x1)!i))  \<noteq> partitions_' y1 (i_partition ((locals_' x1)!i)) \<longrightarrow>
partitions_' x1 \<noteq> partitions_' y1" by auto
  ultimately have a19:"(partitions_' x1 \<noteq> partitions_' y1) =
    (partitions_' x1(i_partition ((locals_' x1)!i))  \<noteq> partitions_' y1 (i_partition ((locals_' x1)!i)))" by blast

  have a20:"let p_cur = the o partition_conf conf o current i o schedule in
(\<forall>p_id. p_id \<noteq> (i_partition ((locals_' x1)!i)) \<longrightarrow> (partitions_' x1) p_id = (partitions_' y1) p_id) \<and>
      (partitions_' x1 \<noteq> partitions_' y1 \<longrightarrow>
      (part_get_mutex (partitions_' x1) (i_partition ((locals_' x1)!i)) = i+1 \<or> part_get_mutex (partitions_' y1) (i_partition ((locals_' x1)!i)) = i+1) \<and>
       part_exists (partitions_' x1) (i_partition ((locals_' x1)!i)) \<and>
       part_exists (partitions_' y1) (i_partition ((locals_' x1)!i)) \<and>
       ((part_mode (the (partitions_' x1 (i_partition ((locals_' x1)!i)))) \<noteq> part_mode (the (partitions_' y1 (i_partition ((locals_' x1!i))))) \<or>
         part_restart (the (partitions_' x1 (i_partition ((locals_' x1)!i)))) \<noteq> part_restart (the (partitions_' y1 (i_partition ((locals_' x1)!i))))) \<longrightarrow>
         ((i_partition ((locals_' x1)!i) = (current i (schedule ((locals_' x1)!i)))) \<or> part_type (p_cur ((locals_' x1)!i)) = SYSTEM_PARTITION)))"
      using a10 unfolding Let_def by blast
  hence a20':"let p_cur = the o partition_conf conf o current i o schedule in
(\<forall>p_id. p_id \<noteq> (i_partition ((locals_' x1)!i)) \<longrightarrow> (partitions_' x1) p_id = (partitions_' y1) p_id) \<and>

      (partitions_' x1(i_partition ((locals_' x1)!i))  \<noteq> partitions_' y1 (i_partition ((locals_' x1)!i)) \<longrightarrow>
      (part_get_mutex (partitions_' x1) (i_partition ((locals_' x1)!i)) = i+1 \<or> part_get_mutex (partitions_' y1) (i_partition ((locals_' x1)!i)) = i+1) \<and>
       part_exists (partitions_' x1) (i_partition ((locals_' x1)!i)) \<and>
       part_exists (partitions_' y1) (i_partition ((locals_' x1)!i)) \<and>
       ((part_mode (the (partitions_' x1 (i_partition ((locals_' x1)!i)))) \<noteq> part_mode (the (partitions_' y1 (i_partition ((locals_' x1!i))))) \<or>
         part_restart (the (partitions_' x1 (i_partition ((locals_' x1)!i)))) \<noteq> part_restart (the (partitions_' y1 (i_partition ((locals_' x1)!i))))) \<longrightarrow>
         ((i_partition ((locals_' x1)!i) = (current i (schedule ((locals_' x1)!i)))) \<or> part_type (p_cur ((locals_' x1)!i)) = SYSTEM_PARTITION)))"
    using a19 by auto

  have a16:"partitions_' x1 (i_partition (locals_' x1 ! j)) \<noteq> partitions_' y1 (i_partition (locals_' x1 ! j)) \<longrightarrow>
     (\<exists>ja<procs conf.
         ja \<noteq> j \<and>
         i_partition (locals_' x1 ! ja) = i_partition (locals_' x1 ! j) \<and>
         part_exists (partitions_' x1) (i_partition (locals_' x1 ! ja)) \<and>
         evnt (locals_' x1 ! ja) = Set_Partition_Mode \<and>
         (part_mode (the (partitions_' x1 (i_partition (locals_' x1 ! j)))) \<noteq> part_mode (the (partitions_' y1 (i_partition (locals_' x1 ! j)))) \<or>
          part_restart (the (partitions_' x1 (i_partition (locals_' x1 ! j)))) \<noteq> part_restart (the (partitions_' y1 (i_partition (locals_' x1 ! j)))) \<longrightarrow>
          (i_partition (locals_' x1 ! ja) = current ja (schedule (locals_' x1 ! ja)) \<or>
           part_type ((the \<circ> partition_conf conf \<circ> current ja \<circ> schedule) (locals_' x1 ! ja)) = SYSTEM_PARTITION)  ) )"using a10
  proof-
    let ?p_cur = "the o partition_conf conf o current i o schedule"
    {assume "i_partition (locals_' x1 ! j) = i_partition (locals_' x1 ! i)"
      hence "partitions_' x1 (i_partition (locals_' x1 ! j)) \<noteq> partitions_' y1 (i_partition (locals_' x1 ! j)) \<longrightarrow>
      (\<exists>ja<procs conf.
         ja \<noteq> j \<and> 
        i_partition (locals_' x1 ! ja) = i_partition (locals_' x1 ! j) \<and>
        part_exists (partitions_' x1) (i_partition ((locals_' x1)!ja)) \<and>
        evnt (locals_' x1 ! ja) = Set_Partition_Mode \<and>
       (part_mode (the (partitions_' x1 (i_partition ((locals_' x1)!j)))) \<noteq> part_mode (the (partitions_' y1 (i_partition ((locals_' x1!j))))) \<or>
         part_restart (the (partitions_' x1 (i_partition ((locals_' x1)!j)))) \<noteq> part_restart (the (partitions_' y1 (i_partition ((locals_' x1)!j)))) \<longrightarrow>
         (i_partition ((locals_' x1)!ja) = (current ja (schedule ((locals_' x1)!ja))) \<or> 
          part_type ((the \<circ> partition_conf conf \<circ> current ja \<circ> schedule) (locals_' x1 ! ja)) = SYSTEM_PARTITION)))"
        using a20' a00 a01 by auto
      hence ?thesis by (metis (full_types) a00  )
    }
    moreover
    {assume "i_partition (locals_' x1 ! j) \<noteq> i_partition (locals_' x1 ! i)"
      have "\<forall>p_id. p_id \<noteq> (i_partition ((locals_' x1)!i)) \<longrightarrow> (partitions_' x1) p_id = (partitions_' y1) p_id" 
        using `\<forall>p_id. p_id \<noteq> (i_partition ((locals_' x1)!i)) \<longrightarrow> (partitions_' x1) p_id = (partitions_' y1) p_id` by blast
      hence "(partitions_' x1) (i_partition (locals_' x1 ! j)) = (partitions_' y1) (i_partition (locals_' x1 ! j))"
        using `i_partition (locals_' x1 ! j) \<noteq> i_partition (locals_' x1 ! i)` by blast
      hence ?thesis by blast
    }
    ultimately show ?thesis by blast
  qed

  have a11:"partitions_' x1 \<noteq> partitions_' y1 \<longrightarrow>
       part_exists (partitions_' x1) (i_partition ((locals_' x1)!i)) \<and>
       part_exists (partitions_' y1) (i_partition ((locals_' x1)!i))" using a10 by meson
  hence a12:"(partitions_' x1 = partitions_' y1) \<or>
          (part_exists (partitions_' x1) (i_partition ((locals_' x1)!i)) \<and>
          part_exists (partitions_' y1) (i_partition ((locals_' x1)!i)))" by blast
  have a13:"partitions_' x1 \<noteq> partitions_' y1 \<longrightarrow> 
      (\<forall>p. p = (i_partition ((locals_' x1)!i)) \<longrightarrow> 
          (part_exists (partitions_' x1) p = part_exists (partitions_' y1) p))" using a11 by blast
  have "partitions_' x1 \<noteq> partitions_' y1 \<longrightarrow> (\<forall>p. p \<noteq> (i_partition ((locals_' x1)!i)) \<longrightarrow> 
        (partitions_' x1) p = (partitions_' y1) p)" using a10 by metis
  hence a14:"partitions_' x1 \<noteq> partitions_' y1 \<longrightarrow> (\<forall>p. p \<noteq> (i_partition ((locals_' x1)!i)) \<longrightarrow> 
        (part_exists (partitions_' x1) p = part_exists (partitions_' y1) p))" unfolding part_exists_def by metis
  hence a15:"\<forall>p. (part_exists (partitions_' x1) p = part_exists (partitions_' y1) p)" using a12 a13   by metis

  
  moreover have " 
    (\<forall>p_id. (\<nexists>j. j<procs conf \<and> p_id =  (i_partition (locals_' x1!j))) \<longrightarrow> 
             (partitions_' x1) p_id = (partitions_' y1) p_id)" sorry

  moreover have "  
    locals_' x1 ! j = locals_' y1 ! j \<and>
    length (locals_' x1) = length (locals_' y1) \<and>
    (\<forall>j. evnt (locals_' x1 ! j) = evnt (locals_' y1 ! j) \<and>
         pt (locals_' x1 ! j) = pt (locals_' y1 ! j) \<and>
         pt_name (locals_' x1 ! j) = pt_name (locals_' y1 ! j) \<and>
         a_que_aux (locals_' x1 ! j) = a_que_aux (locals_' y1 ! j) \<and>
         r_que_aux (locals_' x1 ! j) = r_que_aux (locals_' y1 ! j) \<and>
         (evnt (locals_' x1 ! j) \<noteq> Scheduler \<longrightarrow> schedule (locals_' x1 ! j) = schedule (locals_' y1 ! j)) \<and>
         i_partition (locals_' x1 ! j) = i_partition (locals_' y1 ! j) \<and> in_p_mode (locals_' x1 ! j) = in_p_mode (locals_' y1 ! j)) \<and>
    timer_' x1 = timer_' y1 \<and>
    (\<forall>p. part_exists (partitions_' x1) p = part_exists (partitions_' y1) p) \<and>

    (part_get_mutex (partitions_' x1) (i_partition (locals_' x1 ! j)) = j + 1 \<or> part_get_mutex (partitions_' y1) (i_partition (locals_' x1 ! j)) = j + 1 \<longrightarrow>
     partitions_' x1 (i_partition (locals_' x1 ! j)) = partitions_' y1 (i_partition (locals_' x1 ! j))) \<and>
    (\<forall>p_id. \<not> (\<exists>j<Sys_Config.procs conf. p_id = i_partition (locals_' x1 ! j)) \<longrightarrow> partitions_' x1 p_id = partitions_' y1 p_id)"sorry

  moreover have "  
    (partitions_' x1 (i_partition (locals_' x1 ! j)) \<noteq> partitions_' y1 (i_partition (locals_' x1 ! j)) \<longrightarrow>
     (\<exists>ja<Sys_Config.procs conf.
         ja \<noteq> j \<and>
         i_partition (locals_' x1 ! ja) = i_partition (locals_' x1 ! j) \<and>
         part_exists (partitions_' x1) (i_partition (locals_' x1 ! ja)) \<and>
         evnt (locals_' x1 ! ja) = Set_Partition_Mode \<and>
         (part_mode (the (partitions_' x1 (i_partition (locals_' x1 ! j)))) \<noteq> part_mode (the (partitions_' y1 (i_partition (locals_' x1 ! j)))) \<or>
          part_restart (the (partitions_' x1 (i_partition (locals_' x1 ! j)))) \<noteq> part_restart (the (partitions_' y1 (i_partition (locals_' x1 ! j)))) \<longrightarrow>
          (i_partition (locals_' x1 ! ja) = current ja (schedule (locals_' x1 ! ja)) \<or>
           part_type ((the \<circ> partition_conf conf \<circ> current ja \<circ> schedule) (locals_' x1 ! ja)) = SYSTEM_PARTITION) \<and>
          part_mode (the (partitions_' y1 (i_partition (locals_' x1 ! ja)))) = in_p_mode (locals_' x1 ! ja) \<and>
          (part_mode (the (partitions_' x1 (i_partition (locals_' x1 ! ja)))) = COLD_START \<longrightarrow> in_p_mode (locals_' x1 ! ja) \<noteq> WARM_START) \<and>
          part_restart (the (partitions_' y1 (i_partition (locals_' x1 ! ja)))) = in_r_mode (locals_' x1 ! ja))))" sorry

  ultimately show  ?thesis using Rely_part_set_mode_def  unfolding Rely_part_set_mode_def by meson
qed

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
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>
  syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1) \<and>
  handler_mutex (hm_error_' x1) = handler_mutex (hm_error_' y1) \<and>

  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   \<not> exist_error_handler (hm_error_' x1) \<and> exist_error_handler (hm_error_' y1)) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>
  logs (hmlogs_' x1) = logs (hmlogs_' y1)"
    using Guarantee_part_create_def using a01 by auto

  hence a101:"(logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  )"
     by simp

  have a102: "(handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1))" 
    using a10 by simp

  have "
  length (locals_' x1) = length (locals_' y1) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
      i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j) ) \<and>
  timer_' x1 = timer_' y1" using a10 a00 by metis

  moreover have "(syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1)\<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1))"
    using a00 a101 by auto

  moreover have "((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1))"
  using a10 by auto

  moreover have "handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> handler_mutex (hm_error_' y1) \<noteq> j+1"
    using a102 a00 by auto

  moreover have "
  in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
  in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>
  ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j)"
    using a10 a00 by auto

  ultimately show ?thesis unfolding Rely_part_HM_def by auto
qed

lemma GuarSubsRely_raise:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_raise i x1 y1 \<Longrightarrow>
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_raise i x1 y1" 

  have a10: "
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (\<not>(syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<longrightarrow> 
    ret_hmlog((locals_' x1)!i) = ret_hmlog((locals_' y1)!i)) \<and>

  (in_r_mode ((locals_' x1)!i) \<noteq> in_r_mode ((locals_' y1)!i) \<or>
   in_p_mode ((locals_' x1)!i) \<noteq> in_p_mode ((locals_' y1)!i)  \<longrightarrow>
   (handler_mutex (hm_error_' x1) = i+1 \<and> handler_mutex (hm_error_' y1) = 0)) \<and>
  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1))\<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  )"
    using Guarantee_part_raise_def using a01 by auto

  hence a101:"(logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  )"
     by simp

  have a102: "(handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1))" 
    using a10 by simp

  have "
  length (locals_' x1) = length (locals_' y1) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
      i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j) ) \<and>
  timer_' x1 = timer_' y1" using a10 a00 by metis

  moreover have "(syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1)\<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1))"
    using a00 a101 by auto

  moreover have "((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1))"
  using a10 by auto

  moreover have "handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> handler_mutex (hm_error_' y1) \<noteq> j+1"
    using a102 a00 by auto

  moreover have "
  in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
  in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>
  ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j)"
    using a10 a00 by auto

  ultimately show ?thesis unfolding Rely_part_HM_def by auto
qed


lemma GuarSubsRely_handler:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_handler i x1 y1 \<Longrightarrow> evnt (locals_' x1 !i) = Error_Handler \<Longrightarrow>
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_handler i x1 y1" and
    a02: "evnt (locals_' x1 !i) = Error_Handler"

  have a10: "
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (in_r_mode ((locals_' x1)!i) \<noteq> in_r_mode ((locals_' y1)!i) \<or>
   in_p_mode ((locals_' x1)!i) \<noteq> in_p_mode ((locals_' y1)!i)  \<longrightarrow>
   (handler_mutex (hm_error_' x1) = i+1 \<and> handler_mutex (hm_error_' y1) = 0)) \<and>
  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1))\<and>


  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) "
    using a01 unfolding Guarantee_part_handler_def by simp
  hence "(logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  )" by simp
  hence a11: "(syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1)\<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1))"
    using a00 by auto

  moreover have "
  ((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)) \<and>

  (
    handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> handler_mutex (hm_error_' y1) \<noteq> j+1)"
    using a10 a00 a02 by (metis add_right_cancel zero_eq_add_iff_both_eq_0 zero_neq_one) 

  moreover have "
  length (locals_' x1) = length (locals_' y1)  \<and>
  in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
  in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
  i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j)  ) \<and>

  timer_' x1 = timer_' y1"
    using a10 a00 by metis
  
  moreover have "ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j) "
    using a10 a00 by auto

  ultimately show ?thesis unfolding  Rely_part_HM_def a10 by auto
qed

lemma "(A\<longrightarrow>B) \<or> (\<not>A\<longrightarrow>C) = (\<not>A\<or>B)\<or>(A\<or>C)"by blast
lemma "(\<not>A\<or>B)\<or>(A\<or>C) = C\<or>(B\<or>A\<or>C)" by blast
lemma "C\<or>(B\<or>A\<or>C) = B \<or> A \<or> C" by blast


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
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>
  handler_mutex (hm_error_' x1) = handler_mutex (hm_error_' y1) \<and>
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  )"
    using a01 unfolding Guarantee_part_report_def by simp
  hence "(logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  )" by simp
  hence a11: "(syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1)\<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1))"
    using a00 by auto

  moreover have "
  ((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)) \<and>

  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> handler_mutex (hm_error_' y1) \<noteq> j+1)"
    using a10 a00 by (metis add_right_cancel zero_eq_add_iff_both_eq_0 zero_neq_one)

  moreover have "
  length (locals_' x1) = length (locals_' y1)  \<and>
  in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
  in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
  i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j)  ) \<and>

  timer_' x1 = timer_' y1"
    using a10 a00 by metis
  
  moreover have "ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j) "
    using a10 a00 by auto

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
  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (\<not>(syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<longrightarrow> 
    ret_hmlog((locals_' x1)!i) = ret_hmlog((locals_' y1)!i)) \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)) \<and>
  handler_mutex (hm_error_' x1) = handler_mutex (hm_error_' y1)"
    using a01 unfolding Guarantee_part_get_def by simp
  hence "(syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1)\<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) \<noteq> j+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> j+1))"
    using a00 by (metis add_right_cancel zero_eq_add_iff_both_eq_0 zero_neq_one)
  moreover have "
  ((exist_error_handler (hm_error_' x1)) \<longrightarrow>
    exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)) \<and>

  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    handler_mutex (hm_error_' x1) \<noteq> j+1 \<and> handler_mutex (hm_error_' y1) \<noteq> j+1)"
    using a10 by auto

  moreover have "
  length (locals_' x1) = length (locals_' y1)  \<and>
  in_r_mode ((locals_' x1)!j) = in_r_mode ((locals_' y1)!j) \<and>
  in_p_mode ((locals_' x1)!j) = in_p_mode ((locals_' y1)!j) \<and>

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
  i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j)  ) \<and>

  timer_' x1 = timer_' y1"
    using a10 a00 by metis
  
  moreover have "ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j) "
    using a10 a00 by auto

  ultimately show ?thesis unfolding  Rely_part_HM_def a10 by auto
qed

lemma GuarSubsRely:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<Longrightarrow> 
  Guarantee_part i \<subseteq> Rely_part j"
unfolding Guarantee_part_def Rely_part_def 
apply clarify apply auto 
by (auto simp add:GuarSubsRely_create  GuarSubsRely_raise GuarSubsRely_handler GuarSubsRely_report
GuarSubsRely_get)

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
(*********************************************)
(*********************************************)
(*********************************************)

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

lemma "i < procs conf \<Longrightarrow> (Get_Error_Status, i) \<in> dom HealthMonitoring.\<Gamma>"
 by (simp add: HM_get_body HoareCon.lookup_Some_in_dom)

lemma "i < Sys_Config.procs conf \<Longrightarrow> Sta UNIV (HealthMonitoring.Rely_part i)"
by(auto simp add: Sta_def Rely_part_def)[1]
(* \<inter> \<lbrace>evnt (\<acute>locals!i) = Create_Error_Handler\<rbrace>*)

lemma execute_sat_report':"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> the (\<Gamma> (ReportT_App_Message, i)) 
  sat 
  [Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace>, 
    Rely_part i, Guarantee_part i, 
    \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding HM_report_body apply auto
unfolding report_app_message_def
apply(rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:UnChangedState_Guarantee)[1] 
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter>
      \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message \<and>
       syslog_get_mutex \<acute>hmlogs = i+1 \<rbrace>\<inter>
                                             \<lbrace>hm_exists conf
                                               (hme (i_log
                                                      (\<acute>locals !
                                                       i)))\<rbrace>"])
apply (simp add: Sta_UNIV)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:UnChangedState_Guarantee)[1] 
apply(rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (simp add: Sta_UNIV)[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)
apply(rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (simp add: Sta_UNIV)[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)
apply (rule conseqPre) 
apply (rule Skip)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1] apply auto 
unfolding Guarantee_part_create_def Guarantee_part_handler_def by auto

lemma execute_sat_report:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> Call (ReportT_App_Message, i) 
  sat [Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace>, 
  HealthMonitoring.Rely_part i, HealthMonitoring.Guarantee_part i, 
  \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
apply(rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def )[1]
using execute_sat_report' by auto

lemma execute_sat_get:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> Call (Get_Error_Status, i) 
  sat 
  [Collect HM_state_conf \<inter> 
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> 
    \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace>, 
  HealthMonitoring.Rely_part i, HealthMonitoring.Guarantee_part i, 
  \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
apply(rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def )[1]
unfolding HM_get_body apply simp
unfolding get_error_status_def 
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
        \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status \<and>
          syslog_get_mutex \<acute>hmlogs = Suc i\<rbrace>"])
using Sta_UNIV apply auto[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg[1]
apply(auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def     
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg[1]
by (auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def     
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]

lemma execute_sat_handler_get:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> get_error_status
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                          \<lbrace>handler_mutex \<acute>hm_error =
                                           Suc i\<rbrace>, HealthMonitoring.Rely_part
                                                    i, HealthMonitoring.Guarantee_part
                                                        i, Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                           \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                                           \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                                           \<lbrace>handler_mutex \<acute>hm_error = Suc i\<rbrace>,UNIV]"
unfolding get_error_status_def
apply(rule Seq[of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> 
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
    \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter> 
    \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error \<and>
      handler_mutex \<acute>hm_error = Suc i \<and> syslog_get_mutex \<acute>hmlogs = Suc i\<rbrace>"])
using Sta_UNIV apply auto[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg
by(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]

lemma execute_sat_handler:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> error_handler
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and>
                                           exist_error_handler \<acute>hm_error \<and>
                                           handler_mutex \<acute>hm_error =
                                           Suc i\<rbrace>, HealthMonitoring.Rely_part
                                                    i, HealthMonitoring.Guarantee_part i, 
  \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding error_handler_def Let_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                                \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                                \<lbrace>handler_mutex \<acute>hm_error =
                                                 i +
                                                 1\<rbrace>"])
using Sta_UNIV apply auto[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add: \<Gamma>_def)[1] 
apply (auto simp add: HM_get_body)[1]
apply (auto simp add: execute_sat_handler_get)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]

apply (rule conseqPre) 
apply (rule Skip)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
by auto 

lemma execute_sat_raise: " i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> raise_app_error i 
  sat 
  [Collect HM_state_conf \<inter> 
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> 
    - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
    \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace>, 
  Rely_part i, Guarantee_part i, 
  \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding raise_app_error_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq[of _ _ _ _ _ _ _ _
  "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                              \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                              \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and>
                                               exist_error_handler
                                                \<acute>hm_error \<and>
    handler_mutex \<acute>hm_error = Suc i\<rbrace>"])
using Sta_UNIV apply auto[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add: \<Gamma>_def)[1]
apply (auto simp add:HM_errorhandler_body)[1]
apply (auto simp add:execute_sat_handler)[1]
apply (rule conseqPre) 
apply (rule Skip)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
by auto 

lemma execute_sat_creat:" i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> creat_error_handler i 
  sat 
  [Collect HM_state_conf \<inter> 
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
    - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
    \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace>, 
  HealthMonitoring.Rely_part i, HealthMonitoring.Guarantee_part i, 
  \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding creat_error_handler_def
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg
by(auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_create_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]

lemma execute_sat_handler1_get:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> get_error_status
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
                                          \<lbrace>handler_mutex \<acute>hm_error =
                                           Suc i\<rbrace>, HealthMonitoring.Rely_part
                                                    i, HealthMonitoring.Guarantee_part
                                                        i, Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                           - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                                           - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                                           \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
                                                           \<lbrace>handler_mutex \<acute>hm_error = Suc i\<rbrace>,UNIV]"
unfolding get_error_status_def
apply(rule Seq[of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
                                             \<lbrace>handler_mutex \<acute>hm_error =
                                              Suc i \<and> syslog_get_mutex \<acute>hmlogs = Suc i\<rbrace>"])
using Sta_UNIV apply auto[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg
by(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]


lemma execute_sat_handler1: "i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> error_handler
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Error_Handler\<rbrace>, HealthMonitoring.Rely_part
                                                            i, HealthMonitoring.Guarantee_part
                                                                i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding error_handler_def Let_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
                                                \<lbrace>handler_mutex \<acute>hm_error =
                                                 i +
                                                 1\<rbrace>"])
using Sta_UNIV apply auto[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add: \<Gamma>_def)[1] 
apply (auto simp add: HM_get_body)[1]
apply (auto simp add: execute_sat_handler1_get)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]

apply (rule conseqPre) 
apply (rule Skip)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
by auto

lemma execute_sat:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i 
  sat 
  [Collect HM_state_conf , 
    Rely_part i, Guarantee_part i, 
    \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding execute_service_def
apply(rule If)
using HM_state_confImRely apply auto[1]
using UnChangedState_Guarantee apply auto[1]  
using execute_sat_report apply auto[1] 
apply (rule If)       
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
using execute_sat_get apply auto[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply(auto simp add: \<Gamma>_def)[1]
apply(auto simp add: HM_raise_body)[1]
using execute_sat_raise apply(auto)[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
apply(auto simp add: \<Gamma>_def)[1]
apply(auto simp add: HM_create_body)[1] 
apply(auto simp add: execute_sat_creat)[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
apply(auto simp add: \<Gamma>_def)[1] 
apply(auto simp add: HM_errorhandler_body)[1] 
apply(auto simp add: execute_sat_handler1)[1]
apply (rule conseqPre) 
apply (rule Skip)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
by auto

theorem 
"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  (COBEGIN SCHEME [0 \<le> i < procs conf]
  (execute_service i, 
    {s. HM_state_conf s} ,  
    Rely_part i, Guarantee_part  i, 
    \<lbrace>evnt (\<acute>locals!i) = Create_Error_Handler\<longrightarrow>exist_error_handler \<acute>hm_error\<rbrace>,UNIV)
  COEND)
  SAT 
  [{s. HM_state_conf s},       
    {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> y1=x1}, 
    {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, 
    \<lbrace>(\<exists>i< (procs conf). evnt (\<acute>locals!i) = Create_Error_Handler)\<longrightarrow>exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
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