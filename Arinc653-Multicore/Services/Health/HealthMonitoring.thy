theory HealthMonitoring
  imports "../Partition/PartitionManager"
begin
(* \<forall>i<length (locals_' s). hm_exists conf (hme (i_log((locals_' s)!i))) \<and> *)
(*Id, {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}*)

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
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>
  syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1) \<and>

  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   (handler_mutex (hm_error_' x1) = i+1 \<and> handler_mutex (hm_error_' y1) = 0)) \<and>
  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1))\<and>

  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   \<not> exist_error_handler (hm_error_' x1) \<and> exist_error_handler (hm_error_' y1)) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>
  logs (hmlogs_' x1) = logs (hmlogs_' y1)"
(*
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
   (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1))) \<and>*)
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
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
   (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1))) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) "
(*
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
   (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1))) \<and>*)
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
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
   (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1))) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) "
(*
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
   (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1))) \<and>*)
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
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
   (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1))) \<and>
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
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)\<and>
    logs (hmlogs_' x1) \<subset># logs (hmlogs_' y1)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  )  "
(* *)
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

  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    handler_mutex (hm_error_' x1) \<noteq> i+1 \<and> handler_mutex (hm_error_' y1) \<noteq> i+1) \<and>

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    syslog_get_mutex (hmlogs_' x1) \<noteq> i+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> i+1) \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) \<noteq> i+1 \<and> syslog_get_mutex (hmlogs_' y1) \<noteq> i+1)) \<and> 

  timer_' x1 = timer_' y1 \<and>
  
  ((\<forall>j. evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
        evnt ((locals_' x1)!j) = Create_Error_Handler) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<subset># logs (hmlogs_' y1)))\<and>

  ((\<forall>j. evnt ((locals_' x1)!j) \<noteq> ReportT_App_Message) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1)))
  "

definition Rely_part where
  "Rely_part i \<equiv>
  {(x,y). \<exists>x1 y1.
    x=Normal x1 \<and> y=Normal y1 \<and> (Rely_part_HM i x1 y1 \<or> x1=y1)
    }" 
(*
lemma "i < Sys_Config.procs conf \<Longrightarrow>
  Sta 
    (\<lbrace>\<forall>i<length \<acute>locals. evnt (\<acute>locals!i) = ReportT_App_Message \<or> 
                        evnt (\<acute>locals!i) = Create_Error_Handler\<rbrace> \<inter> 
    \<lbrace>evnt (\<acute>locals!i) = ReportT_App_Message\<longrightarrow>
      size (logs \<acute>hmlogs) < noele conf \<longrightarrow> 
      i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs\<rbrace>)
  (HealthMonitoring.Rely_part i)"
apply (auto simp add: Rely_part_def mset_subsetD  Rely_part_HM_def Sta_def)[1]
by (meson Suc_less_SucD less_SucI less_trans_Suc mset_subset_size) +*)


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
(*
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
      \<not> exist_error_handler (hm_error_' x1) pid \<and> exist_error_handler (hm_error_' y1) pid)  \<Longrightarrow>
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
*)

definition get_logs_mutex :: "syshmlogs \<Rightarrow> partition_id \<Rightarrow> mutex" where
  "get_logs_mutex lgs pid = (logs_mutex lgs) pid"

definition set_logs_mutex :: "nat \<Rightarrow> syshmlogs \<Rightarrow> partition_id  \<Rightarrow> syshmlogs" where
  "set_logs_mutex i lgs pid = lgs\<lparr>logs_mutex := (logs_mutex lgs) (pid := i+1)\<rparr>"

definition get_handler_mutex :: "nat \<Rightarrow> HM_Error \<Rightarrow> partition_id \<Rightarrow> mutex" where
  "get_handler_mutex i hm pid = (handler_mutex hm) pid"

definition set_handler_mutex :: "nat \<Rightarrow> HM_Error \<Rightarrow> partition_id  \<Rightarrow> HM_Error" where
  "set_handler_mutex i hm pid = hm\<lparr>handler_mutex := (handler_mutex hm) (pid := i+1)\<rparr>"

definition set_True_handler :: "(partition_id \<Rightarrow> bool) \<Rightarrow> partition_id \<Rightarrow> 
                                (partition_id \<Rightarrow> bool)" where
  "set_True_handler pbh pid = pbh ( pid := True )"

(*definition CREATE_ERROR_HANDLER :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "CREATE_ERROR_HANDLER i \<equiv> 
   (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (get_handler_mutex i \<acute>hm_error (current i (schedule(\<acute>locals!i))) = 0)
            (\<acute>hm_error :==\<^sub>s set_handler_mutex i \<acute>hm_error (current i (schedule(\<acute>locals!i)))));;
    
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (part_get_mutex \<acute>partitions (current i (schedule(\<acute>locals!i))) = 0)
              (\<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions  (i_partition (\<acute>locals!i)) (i+1))) ;;

   (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True    
    (IF\<^sub>s  (exist_error_handler \<acute>hm_error) (current i (schedule(\<acute>locals!i))) THEN
         \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
      ELSE IF\<^sub>s part_get_mode \<acute>partitions (current i (schedule(\<acute>locals!i))) = NORMAL THEN 
         \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := INVALID_MODE\<rparr>]
      ELSE  \<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr>exist_error_handler :=
             set_True_handler (exist_error_handler \<acute>hm_error) (current i (schedule(\<acute>locals!i)))\<rparr>;;\<^sub>s
            \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := NO_ERROR\<rparr>]
      FI
    FI;;\<^sub>s

    \<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions (current i (schedule(\<acute>locals!i))) 0;;\<^sub>s
    \<acute>hm_error :==\<^sub>s set_handler_mutex i \<acute>hm_error 0))"*)

definition CREATE_ERROR_HANDLER :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "CREATE_ERROR_HANDLER i \<equiv> 
   (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (get_handler_mutex i \<acute>hm_error (current i (schedule(\<acute>locals!i))) = 0)
            (\<acute>hm_error :==\<^sub>s set_handler_mutex i \<acute>hm_error (current i (schedule(\<acute>locals!i)))));;    
   (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True    
    (IF\<^sub>s  (exist_error_handler \<acute>hm_error) (current i (schedule(\<acute>locals!i))) THEN
         \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
    FI;;\<^sub>s
    \<acute>hm_error :==\<^sub>s set_handler_mutex i \<acute>hm_error 0));;

    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (part_get_mutex \<acute>partitions (current i (schedule(\<acute>locals!i))) = 0)
              (\<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions  (i_partition (\<acute>locals!i)) (i+1))) ;;
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True    
      ( IF\<^sub>s \<not>(exist_error_handler \<acute>hm_error) (current i (schedule(\<acute>locals!i))) \<and>
            part_get_mode \<acute>partitions (current i (schedule(\<acute>locals!i))) = NORMAL THEN 
           \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := INVALID_MODE\<rparr>]
      FI;;\<^sub>s
      \<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions (current i (schedule(\<acute>locals!i))) 0));;
    
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (get_handler_mutex i \<acute>hm_error (current i (schedule(\<acute>locals!i))) = 0)
            (\<acute>hm_error :==\<^sub>s set_handler_mutex i \<acute>hm_error (current i (schedule(\<acute>locals!i)))));;
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True    
    ( IF\<^sub>s \<not>(exist_error_handler \<acute>hm_error) (current i (schedule(\<acute>locals!i))) \<and>
          \<not> part_get_mode \<acute>partitions (current i (schedule(\<acute>locals!i))) = NORMAL THEN 
            \<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr>exist_error_handler :=
             set_True_handler (exist_error_handler \<acute>hm_error) (current i (schedule(\<acute>locals!i)))\<rparr>;;\<^sub>s
            \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := NO_ERROR\<rparr>]
    FI;;\<^sub>s
    \<acute>hm_error :==\<^sub>s set_handler_mutex i \<acute>hm_error 0))"

definition insert_log :: "syshmlogs \<Rightarrow> partition_id \<Rightarrow> hmlog \<Rightarrow> syshmlogs" where
  "insert_log slgs pid lg = slgs\<lparr>logs := (logs slgs) (pid := (logs slgs) pid + {#lg#})\<rparr>"

definition delete_log :: "syshmlogs \<Rightarrow> partition_id \<Rightarrow> hmlog \<Rightarrow> syshmlogs" where
  "delete_log slgs pid lg = slgs\<lparr>logs := (logs slgs) (pid := (logs slgs) pid - {#lg#})\<rparr>"

definition delete_then_insert :: "syshmlogs \<Rightarrow> partition_id \<Rightarrow> hmlog \<Rightarrow> syshmlogs" where
  "delete_then_insert slgs pid lg = slgs\<lparr>logs := (logs slgs) (pid := (logs slgs) pid 
                                                                  -{#(SOME onelg. onelg\<in>#(logs slgs) pid)#} 
                                                                  + {#lg#})\<rparr>"
  
definition REPORT_APP_MSG :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "REPORT_APP_MSG i \<equiv>
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (get_logs_mutex \<acute>hmlogs (current i (schedule(\<acute>locals!i))) = 0)
            (\<acute>hmlogs :==\<^sub>s set_logs_mutex i \<acute>hmlogs (current i (schedule(\<acute>locals!i)))));;

    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True    
      (IF\<^sub>s size (logs \<acute>hmlogs (current i (schedule(\<acute>locals!i))) ) < logs_max_length \<acute>hmlogs THEN
        \<acute>hmlogs :==\<^sub>s insert_log \<acute>hmlogs (current i (schedule(\<acute>locals!i))) (i_log (\<acute>locals ! i));;\<^sub>s
        \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i) \<lparr>a_hmlog_aux := a_hmlog_aux (\<acute>locals ! i) + {#i_log (\<acute>locals ! i)#}, 
                                                      RETURN_CODE := NO_ERROR\<rparr>
      ELSE 
        \<acute>hmlogs :==\<^sub>s delete_then_insert \<acute>hmlogs (current i (schedule(\<acute>locals!i))) (i_log (\<acute>locals ! i));;\<^sub>s
        \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i) \<lparr>a_hmlog_aux := a_hmlog_aux (\<acute>locals ! i) + {#i_log (\<acute>locals ! i)#}, 
                                                      RETURN_CODE := NO_ERROR\<rparr> 
      FI;;\<^sub>s

      \<acute>hmlogs :==\<^sub>s set_logs_mutex i \<acute>hmlogs 0))
  "

definition RAISE_APP_ERROR :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where 
  "RAISE_APP_ERROR i \<equiv>

   (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (get_handler_mutex i \<acute>hm_error (current i (schedule(\<acute>locals!i))) = 0)
            (\<acute>hm_error :==\<^sub>s set_handler_mutex i \<acute>hm_error (current i (schedule(\<acute>locals!i)))));;
     
  IF \<not>i_proc (\<acute>locals!i) = ERROR_PROCESSES  THEN
    
    \<acute>locals :== \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := INVALID_PARAM\<rparr>]
    
  ELSE IF \<not>exist_error_handler \<acute>hm_error (current i (schedule(\<acute>locals!i))) THEN

          Call (Hm_Config_Table, i)

  ELSE  Call (Error_Handler, i)

  FI FI;;

  \<acute>hm_error :== \<acute>hm_error\<lparr>hm_table_mutex := 0\<rparr>
"

definition error_handler :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "error_handler i \<equiv>
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (get_logs_mutex \<acute>hmlogs (current i (schedule(\<acute>locals!i))) = 0)
             (\<acute>hmlogs :==\<^sub>s set_logs_mutex i \<acute>hmlogs (current i (schedule(\<acute>locals!i)))));; 
    
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (part_get_mutex \<acute>partitions (current i (schedule(\<acute>locals!i))) = 0)
       (\<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions  (i_partition (\<acute>locals!i)) (i+1))) ;;
  
    Call (Get_Error_Status, i);;
  
    AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True 
      (IF\<^sub>s part_get_mode \<acute>partitions (current i (schedule(\<acute>locals!i))) = COLD_START THEN
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := HM_MODULE_RESTART,
                                              in_p_mode := (SOME md. md \<noteq> WARM_START)\<rparr>]
      FI;;\<^sub>s
      IF\<^sub>s part_get_mode \<acute>partitions (current i (schedule(\<acute>locals!i))) = NORMAL THEN
          \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := HM_MODULE_RESTART,
                                              in_p_mode := (SOME md. md \<noteq> NORMAL)\<rparr>]
      FI;;\<^sub>s
      \<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions (current i (schedule(\<acute>locals!i))) 0;;\<^sub>s
      \<acute>hmlogs :==\<^sub>s set_logs_mutex i \<acute>hmlogs 0)
  "

definition get_log :: "syshmlogs \<Rightarrow> partition_id \<Rightarrow> hmlog" where
  "get_log slgs pid = (SOME lg. lg \<in># (logs slgs) pid)"

definition GET_ERROR_STATUS :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "GET_ERROR_STATUS i \<equiv>
  AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
    (IF\<^sub>s size ((logs \<acute>hmlogs) (current i (schedule(\<acute>locals!i)))) = 0 THEN              
      \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>RETURN_CODE := NO_ACTION\<rparr>]
      ELSE
        \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_hmlog := get_log \<acute>hmlogs (current i (schedule(\<acute>locals!i)))\<rparr>];;\<^sub>s
        \<acute>hmlogs :==\<^sub>s insert_log \<acute>hmlogs (current i (schedule(\<acute>locals!i))) (ret_hmlog (\<acute>locals ! i));;\<^sub>s
        \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals!i) +
                                                           {#ret_hmlog (\<acute>locals!i)#},
                                            RETURN_CODE := NO_ERROR\<rparr>]
     FI)
"

primrec id_of_hm :: "Health_Monitor_Conf \<Rightarrow> Error_ID" where
  "id_of_hm (HMConf erid _) = erid"

primrec action_of_hm :: "Health_Monitor_Conf \<Rightarrow> HM_Actions" where
  "action_of_hm (HMConf _ hma) = hma"


definition process_lvl_hmaction :: "HM_Actions \<Rightarrow>bool" where
  "process_lvl_hmaction hm = (case hm of (PROCESS_LVL _ _) \<Rightarrow> True |
                                          _ \<Rightarrow> False)"

definition partition_lvl_hmaction :: "HM_Actions \<Rightarrow>bool" where
  "partition_lvl_hmaction hm = (case hm of (PARTITION_LVL _ _) \<Rightarrow> True |
                                            _ \<Rightarrow> False)"  

definition module_lvl_hmaction :: "HM_Actions \<Rightarrow>bool" where
  "module_lvl_hmaction hm = (case hm of (MODULE_LVL _ _) \<Rightarrow> True |
                                          _ \<Rightarrow> False)"

definition exist_error_id :: "Error_ID \<Rightarrow> bool" where
  "exist_error_id erid = (\<exists>hm. hm \<in> (hm_config_table conf) \<and> id_of_hm hm = erid)"

definition get_hm_by_id :: "Error_ID \<Rightarrow> Health_Monitor_Conf" where
  "get_hm_by_id erid = (THE hm. hm \<in> (hm_config_table conf) \<and> id_of_hm hm = erid)"

primrec get_hmaction :: "Health_Monitor_Conf \<Rightarrow> HM_Actions" where
  "get_hmaction (HMConf _ hma) = hma"

primrec ignore_action where
  "ignore_action (MODULE_LVL _ act) = act" | 
  "ignore_action (PARTITION_LVL _ act) = act" |
  "ignore_action (PROCESS_LVL _ act) = act" 

definition set_module_action :: "HM_Error \<Rightarrow> module_id \<Rightarrow> Recov_Action \<Rightarrow> HM_Error" where 
  "set_module_action hm mid ra = hm \<lparr>mod_sta := (mod_sta hm)(mid := ra)\<rparr>"

definition get_modid_by_partic :: "partition_id \<Rightarrow> module_id" where
  "get_modid_by_partic pid = the((module_conf conf) pid)"

definition HM_CONFIG_TABLE ::"nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "HM_CONFIG_TABLE i \<equiv>
  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (hm_table_mutex \<acute>hm_error = 0)
          (\<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr>hm_table_mutex := i+1\<rparr>));;
    
  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (part_get_mutex \<acute>partitions (current i (schedule(\<acute>locals!i))) = 0)
          (\<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions  (i_partition (\<acute>locals!i)) (i+1))) ;;

  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True    
    (IF\<^sub>s \<not> exist_error_id (os_log(\<acute>locals!i)) THEN
        \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i) \<lparr>RETURN_CODE := NOT_AVAILABLE\<rparr> 
    ELSE IF\<^sub>s process_lvl_hmaction (action_of_hm(get_hm_by_id (os_log(\<acute>locals!i)))) THEN
      \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i) \<lparr>RETURN_CODE := NO_ACTION\<rparr>
    ELSE IF\<^sub>s partition_lvl_hmaction (action_of_hm(get_hm_by_id (os_log(\<acute>locals!i)))) THEN
      \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := HM_MODULE_RESTART,
                                         in_p_mode := 
                    case part_get_mode \<acute>partitions (current i (schedule(\<acute>locals!i))) of 
                          COLD_START \<Rightarrow> (SOME md. md \<noteq> WARM_START) |
                              NORMAL \<Rightarrow> (SOME md. md \<noteq> NORMAL),
                                          RETURN_CODE := NO_ERROR\<rparr>]
    ELSE IF\<^sub>s module_lvl_hmaction (action_of_hm(get_hm_by_id (os_log(\<acute>locals!i)))) THEN
      \<acute>hm_error :==\<^sub>s set_module_action \<acute>hm_error (the((module_conf conf) (current i (schedule(\<acute>locals!i))))) 
              (ignore_action (get_hmaction (get_hm_by_id (os_log(\<acute>locals!i)))));;\<^sub>s
      \<acute>locals ! i :==\<^sub>s (\<acute>locals ! i) \<lparr>RETURN_CODE := NO_ERROR\<rparr> 
    FI FI FI FI;;\<^sub>s

    \<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr>hm_table_mutex := 0\<rparr>;;\<^sub>s
    \<acute>partitions :==\<^sub>s part_set_mutex \<acute>partitions (current i (schedule(\<acute>locals!i))) 0))
"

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

lemma Sta_Posti_Rely:"i < procs conf \<Longrightarrow>
    Sta \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
         evnt (\<acute>locals ! i) = ReportT_App_Message \<longrightarrow> size (logs \<acute>hmlogs) < noele conf \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs\<rbrace>
     (HealthMonitoring.Rely_part i)"
proof-
  assume a00: "i < procs conf"

  have a10:"Sta \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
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
    x1=y1)}" using a00
apply (auto simp add:Rely_part_def mset_subsetD Rely_part_HM_def Sta_def)
by (meson Suc_less_SucD less_SucI less_trans_Suc mset_subset_size)+

  have  "{(x,y). \<exists>x1 y1. x=Normal x1 \<and> y=Normal y1 \<and> 
    ((

  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
      i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j) ) \<and>
  
  ((\<forall>j. evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
        evnt ((locals_' x1)!j) = Create_Error_Handler) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<subset># logs (hmlogs_' y1))) )

    \<or>
    x1=y1)}\<supseteq> Rely_part i
" using Rely_part_def Rely_part_HM_def t0 a10
  unfolding Rely_part_def Rely_part_HM_def by blast

  thus ?thesis using Rely_part_def Rely_part_HM_def t0 a10
  unfolding Rely_part_def Rely_part_HM_def by smt
qed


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

lemma Sta03: "
 i < Sys_Config.procs conf \<Longrightarrow>
    Sta (Collect HM_state_conf \<inter> \<lbrace>\<forall>j<Sys_Config.procs conf. \<forall>h\<in>hmconf conf. hm_event h \<noteq> hme (i_log (\<acute>locals ! j))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
         - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
         \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace>)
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

lemma GuarSubsRely_create:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_create i x1 y1 \<Longrightarrow> evnt ((locals_' y1)!i) = Create_Error_Handler \<Longrightarrow>
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_create i x1 y1" and
    a02: "evnt ((locals_' y1)!i) = Create_Error_Handler"

  have a10: "
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode ((locals_' x1)!i) = in_r_mode ((locals_' y1)!i) \<and>
  in_p_mode ((locals_' x1)!i) = in_p_mode ((locals_' y1)!i) \<and>
  ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>
  syslog_get_mutex (hmlogs_' x1) = syslog_get_mutex (hmlogs_' y1) \<and>

  (exist_error_handler (hm_error_' x1) \<noteq> exist_error_handler (hm_error_' y1)\<longrightarrow>
   (handler_mutex (hm_error_' x1) = i+1 \<and> handler_mutex (hm_error_' y1) = 0)) \<and>
  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1))\<and>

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
  ret_n ((locals_' x1)!j) = ret_n ((locals_' y1)!j) \<and>
  ret_hmlog ((locals_' x1)!j) = ret_hmlog ((locals_' y1)!j)"
    using a10 a00 by metis

  moreover have "
  ((\<forall>j<length (locals_' x1). evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
                              evnt ((locals_' x1)!j) = Create_Error_Handler) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<subset># logs (hmlogs_' y1)))\<and>

  ((\<forall>j. evnt ((locals_' x1)!j) \<noteq> ReportT_App_Message) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1)))" using a10 by blast

  ultimately show ?thesis unfolding Rely_part_HM_def by auto
qed

lemma GuarSubsRely_raise:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_raise i x1 y1 \<Longrightarrow> evnt ((locals_' y1)!i) = Raise_App_Error \<Longrightarrow>
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_raise i x1 y1" and
    a02: "evnt ((locals_' y1)!i) = Raise_App_Error"
  have a021:"\<not>(\<forall>j. evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
                   evnt ((locals_' x1)!j) = Create_Error_Handler)"
    proof -
      have f1: "\<forall>x0 x1a x2. (syslog_get_mutex (hmlogs_' (x1a::'a vars_hm_scheme)) \<noteq> syslog_get_mutex (hmlogs_' (x0::'a vars_hm_scheme)) \<longrightarrow> (syslog_get_mutex (hmlogs_' x1a) = 0 \<or> syslog_get_mutex (hmlogs_' x0) = 0) \<and> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<or> syslog_get_mutex (hmlogs_' x0) = x2 + 1)) = (syslog_get_mutex (hmlogs_' x1a) = syslog_get_mutex (hmlogs_' x0) \<or> (syslog_get_mutex (hmlogs_' x1a) = 0 \<or> syslog_get_mutex (hmlogs_' x0) = 0) \<and> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<or> syslog_get_mutex (hmlogs_' x0) = x2 + 1))"
      by fastforce
      have f2: "\<forall>x0 x1a x2. (logs (hmlogs_' (x1a::'a vars_hm_scheme)) \<noteq> logs (hmlogs_' (x0::'a vars_hm_scheme)) \<longrightarrow> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<and> syslog_get_mutex (hmlogs_' x0) = 0) \<and> logs (hmlogs_' x0) \<subset># logs (hmlogs_' x1a)) = (logs (hmlogs_' x1a) = logs (hmlogs_' x0) \<or> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<and> syslog_get_mutex (hmlogs_' x0) = 0) \<and> logs (hmlogs_' x0) \<subset># logs (hmlogs_' x1a))"
      by meson
      have f3: "\<forall>x0 x1a x2. (handler_mutex (hm_error_' (x1a::'a vars_hm_scheme)) \<noteq> handler_mutex (hm_error_' (x0::'a vars_hm_scheme)) \<longrightarrow> (handler_mutex (hm_error_' x1a) = 0 \<or> handler_mutex (hm_error_' x0) = 0) \<and> (handler_mutex (hm_error_' x1a) = x2 + 1 \<or> handler_mutex (hm_error_' x0) = x2 + 1)) = (handler_mutex (hm_error_' x1a) = handler_mutex (hm_error_' x0) \<or> (handler_mutex (hm_error_' x1a) = 0 \<or> handler_mutex (hm_error_' x0) = 0) \<and> (handler_mutex (hm_error_' x1a) = x2 + 1 \<or> handler_mutex (hm_error_' x0) = x2 + 1))"
      by meson
      have f4: "\<forall>x0 x1a x2. (in_r_mode (locals_' (x1a::'a vars_hm_scheme) ! x2) \<noteq> in_r_mode (locals_' (x0::'a vars_hm_scheme) ! x2) \<or> in_p_mode (locals_' x1a ! x2) \<noteq> in_p_mode (locals_' x0 ! x2) \<longrightarrow> handler_mutex (hm_error_' x1a) = x2 + 1 \<and> handler_mutex (hm_error_' x0) = 0) = (in_r_mode (locals_' x1a ! x2) = in_r_mode (locals_' x0 ! x2) \<and> in_p_mode (locals_' x1a ! x2) = in_p_mode (locals_' x0 ! x2) \<or> handler_mutex (hm_error_' x1a) = x2 + 1 \<and> handler_mutex (hm_error_' x0) = 0)"
      by auto
      have f5: "\<forall>x0 x1a x2. (syslog_get_mutex (hmlogs_' (x1a::'a vars_hm_scheme)) \<noteq> x2 + 1 \<or> syslog_get_mutex (hmlogs_' (x0::'a vars_hm_scheme)) \<noteq> 0 \<longrightarrow> ret_hmlog (locals_' x1a ! x2) = ret_hmlog (locals_' x0 ! x2)) = (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<and> syslog_get_mutex (hmlogs_' x0) = 0 \<or> ret_hmlog (locals_' x1a ! x2) = ret_hmlog (locals_' x0 ! x2))"
      by fastforce
      have "\<forall>x0 x1a x2 x3. (x0 \<noteq> x3 \<longrightarrow> locals_' (x2::'a vars_hm_scheme) ! x0 = locals_' (x1a::'a vars_hm_scheme) ! x0) = (x0 = x3 \<or> locals_' x2 ! x0 = locals_' x1a ! x0)"
      by fastforce
      then have "\<forall>n v va. Guarantee_part_raise n (v::'a vars_hm_scheme) (va::'a vars_hm_scheme) = (length (locals_' v) = length (locals_' va) \<and> evnt (locals_' v ! n) = evnt (locals_' va ! n) \<and> i_log (locals_' v ! n) = i_log (locals_' va ! n) \<and> i_proc (locals_' v ! n) = i_proc (locals_' va ! n) \<and> exist_error_handler (hm_error_' v) = exist_error_handler (hm_error_' va) \<and> (\<forall>na. na = n \<or> locals_' v ! na = locals_' va ! na) \<and> timer_' v = timer_' va \<and> (syslog_get_mutex (hmlogs_' v) = n + 1 \<and> syslog_get_mutex (hmlogs_' va) = 0 \<or> ret_hmlog (locals_' v ! n) = ret_hmlog (locals_' va ! n)) \<and> (in_r_mode (locals_' v ! n) = in_r_mode (locals_' va ! n) \<and> in_p_mode (locals_' v ! n) = in_p_mode (locals_' va ! n) \<or> handler_mutex (hm_error_' v) = n + 1 \<and> handler_mutex (hm_error_' va) = 0) \<and> (handler_mutex (hm_error_' v) = handler_mutex (hm_error_' va) \<or> (handler_mutex (hm_error_' v) = 0 \<or> handler_mutex (hm_error_' va) = 0) \<and> (handler_mutex (hm_error_' v) = n + 1 \<or> handler_mutex (hm_error_' va) = n + 1)) \<and> (logs (hmlogs_' v) = logs (hmlogs_' va) \<or> syslog_get_mutex (hmlogs_' v) = n + 1 \<and> syslog_get_mutex (hmlogs_' va) = 0 \<and> logs (hmlogs_' va) \<subset># logs (hmlogs_' v)) \<and> (syslog_get_mutex (hmlogs_' v) = syslog_get_mutex (hmlogs_' va) \<or> (syslog_get_mutex (hmlogs_' v) = 0 \<or> syslog_get_mutex (hmlogs_' va) = 0) \<and> (syslog_get_mutex (hmlogs_' v) = n + 1 \<or> syslog_get_mutex (hmlogs_' va) = n + 1)))"
      using f5 f4 f3 f2 f1 by (simp add: Guarantee_part_raise_def)
      then have "evnt (locals_' x1 ! i) = Raise_App_Error"
      using a01 a02 by presburger
      then show ?thesis
      by (metis (no_types) Evnt.distinct(223) Evnt.distinct(235))
    qed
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
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)\<and>
   (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1))) \<and>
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

  moreover have "
  ((\<forall>j. evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
                              evnt ((locals_' x1)!j) = Create_Error_Handler) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<subset># logs (hmlogs_' y1)))\<and>

  ((\<forall>j. evnt ((locals_' x1)!j) \<noteq> ReportT_App_Message) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1)))" using a021 a10 by auto

  ultimately show ?thesis unfolding Rely_part_HM_def by auto
qed


lemma GuarSubsRely_handler:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_handler i x1 y1 \<Longrightarrow> evnt (locals_' x1 !i) = Error_Handler \<Longrightarrow>
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_handler i x1 y1" and
    a02: "evnt (locals_' x1 !i) = Error_Handler"
  have a021:"\<not>(\<forall>j. evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
                                evnt ((locals_' x1)!j) = Create_Error_Handler)"
    proof -
      have f1: "\<forall>x0 x1a x2. (syslog_get_mutex (hmlogs_' (x1a::'a vars_hm_scheme)) \<noteq> syslog_get_mutex (hmlogs_' (x0::'a vars_hm_scheme)) \<longrightarrow> (syslog_get_mutex (hmlogs_' x1a) = 0 \<or> syslog_get_mutex (hmlogs_' x0) = 0) \<and> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<or> syslog_get_mutex (hmlogs_' x0) = x2 + 1)) = (syslog_get_mutex (hmlogs_' x1a) = syslog_get_mutex (hmlogs_' x0) \<or> (syslog_get_mutex (hmlogs_' x1a) = 0 \<or> syslog_get_mutex (hmlogs_' x0) = 0) \<and> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<or> syslog_get_mutex (hmlogs_' x0) = x2 + 1))"
      by fastforce
      have f2: "\<forall>x0 x1a x2. (logs (hmlogs_' (x1a::'a vars_hm_scheme)) \<noteq> logs (hmlogs_' (x0::'a vars_hm_scheme)) \<longrightarrow> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<and> syslog_get_mutex (hmlogs_' x0) = 0) \<and> logs (hmlogs_' x0) \<subset># logs (hmlogs_' x1a)) = (logs (hmlogs_' x1a) = logs (hmlogs_' x0) \<or> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<and> syslog_get_mutex (hmlogs_' x0) = 0) \<and> logs (hmlogs_' x0) \<subset># logs (hmlogs_' x1a))"
      by meson
      have f3: "\<forall>x0 x1a x2. (handler_mutex (hm_error_' (x1a::'a vars_hm_scheme)) \<noteq> handler_mutex (hm_error_' (x0::'a vars_hm_scheme)) \<longrightarrow> (handler_mutex (hm_error_' x1a) = 0 \<or> handler_mutex (hm_error_' x0) = 0) \<and> (handler_mutex (hm_error_' x1a) = x2 + 1 \<or> handler_mutex (hm_error_' x0) = x2 + 1)) = (handler_mutex (hm_error_' x1a) = handler_mutex (hm_error_' x0) \<or> (handler_mutex (hm_error_' x1a) = 0 \<or> handler_mutex (hm_error_' x0) = 0) \<and> (handler_mutex (hm_error_' x1a) = x2 + 1 \<or> handler_mutex (hm_error_' x0) = x2 + 1))"
      by meson
      have f4: "\<forall>x0 x1a x2. (in_r_mode (locals_' (x1a::'a vars_hm_scheme) ! x2) \<noteq> in_r_mode (locals_' (x0::'a vars_hm_scheme) ! x2) \<or> in_p_mode (locals_' x1a ! x2) \<noteq> in_p_mode (locals_' x0 ! x2) \<longrightarrow> handler_mutex (hm_error_' x1a) = x2 + 1 \<and> handler_mutex (hm_error_' x0) = 0) = (in_r_mode (locals_' x1a ! x2) = in_r_mode (locals_' x0 ! x2) \<and> in_p_mode (locals_' x1a ! x2) = in_p_mode (locals_' x0 ! x2) \<or> handler_mutex (hm_error_' x1a) = x2 + 1 \<and> handler_mutex (hm_error_' x0) = 0)"
      by auto
      have f5: "\<forall>x0 x1a x2. (syslog_get_mutex (hmlogs_' (x1a::'a vars_hm_scheme)) \<noteq> x2 + 1 \<or> syslog_get_mutex (hmlogs_' (x0::'a vars_hm_scheme)) \<noteq> 0 \<longrightarrow> ret_hmlog (locals_' x1a ! x2) = ret_hmlog (locals_' x0 ! x2)) = (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<and> syslog_get_mutex (hmlogs_' x0) = 0 \<or> ret_hmlog (locals_' x1a ! x2) = ret_hmlog (locals_' x0 ! x2))"
      by fastforce
      have "\<forall>x0 x1a x2 x3. (x0 \<noteq> x3 \<longrightarrow> locals_' (x2::'a vars_hm_scheme) ! x0 = locals_' (x1a::'a vars_hm_scheme) ! x0) = (x0 = x3 \<or> locals_' x2 ! x0 = locals_' x1a ! x0)"
      by fastforce
      then have "\<forall>n v va. Guarantee_part_raise n (v::'a vars_hm_scheme) (va::'a vars_hm_scheme) = (length (locals_' v) = length (locals_' va) \<and> evnt (locals_' v ! n) = evnt (locals_' va ! n) \<and> i_log (locals_' v ! n) = i_log (locals_' va ! n) \<and> i_proc (locals_' v ! n) = i_proc (locals_' va ! n) \<and> exist_error_handler (hm_error_' v) = exist_error_handler (hm_error_' va) \<and> (\<forall>na. na = n \<or> locals_' v ! na = locals_' va ! na) \<and> timer_' v = timer_' va \<and> (syslog_get_mutex (hmlogs_' v) = n + 1 \<and> syslog_get_mutex (hmlogs_' va) = 0 \<or> ret_hmlog (locals_' v ! n) = ret_hmlog (locals_' va ! n)) \<and> (in_r_mode (locals_' v ! n) = in_r_mode (locals_' va ! n) \<and> in_p_mode (locals_' v ! n) = in_p_mode (locals_' va ! n) \<or> handler_mutex (hm_error_' v) = n + 1 \<and> handler_mutex (hm_error_' va) = 0) \<and> (handler_mutex (hm_error_' v) = handler_mutex (hm_error_' va) \<or> (handler_mutex (hm_error_' v) = 0 \<or> handler_mutex (hm_error_' va) = 0) \<and> (handler_mutex (hm_error_' v) = n + 1 \<or> handler_mutex (hm_error_' va) = n + 1)) \<and> (logs (hmlogs_' v) = logs (hmlogs_' va) \<or> syslog_get_mutex (hmlogs_' v) = n + 1 \<and> syslog_get_mutex (hmlogs_' va) = 0 \<and> logs (hmlogs_' va) \<subset># logs (hmlogs_' v)) \<and> (syslog_get_mutex (hmlogs_' v) = syslog_get_mutex (hmlogs_' va) \<or> (syslog_get_mutex (hmlogs_' v) = 0 \<or> syslog_get_mutex (hmlogs_' va) = 0) \<and> (syslog_get_mutex (hmlogs_' v) = n + 1 \<or> syslog_get_mutex (hmlogs_' va) = n + 1)))"
      using f5 f4 f3 f2 f1 by (simp add: Guarantee_part_raise_def)
      then have "evnt (locals_' x1 ! i) = Error_Handler"
      using a01 a02 by presburger
      then show ?thesis
      by (metis Evnt.distinct(227) Evnt.distinct(239))
    qed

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
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)\<and>
   (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1))) \<and>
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

  moreover have "
  ((\<forall>j. evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
                              evnt ((locals_' x1)!j) = Create_Error_Handler) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<subset># logs (hmlogs_' y1)))\<and>

  ((\<forall>j. evnt ((locals_' x1)!j) \<noteq> ReportT_App_Message) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1)))" using a021 a10 by auto

  ultimately show ?thesis unfolding  Rely_part_HM_def a10 by auto
qed

lemma "(A\<longrightarrow>B) \<or> (\<not>A\<longrightarrow>C) = (\<not>A\<or>B)\<or>(A\<or>C)"by blast
lemma "(\<not>A\<or>B)\<or>(A\<or>C) = C\<or>(B\<or>A\<or>C)" by blast
lemma "C\<or>(B\<or>A\<or>C) = B \<or> A \<or> C" by blast


lemma GuarSubsRely_report:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_report i x1 y1 \<Longrightarrow> evnt (locals_' x1 !i) = ReportT_App_Message \<Longrightarrow>
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_report i x1 y1" and
    a02: "evnt (locals_' x1 !i) = ReportT_App_Message"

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
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    logs (hmlogs_' x1) \<subset># logs (hmlogs_' y1)) \<and>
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

  moreover have "
  ((\<forall>j. evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
                              evnt ((locals_' x1)!j) = Create_Error_Handler) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<subset># logs (hmlogs_' y1)))\<and>

  ((\<forall>j. evnt ((locals_' x1)!j) \<noteq> ReportT_App_Message) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1)))" using a10 a02 by auto

  ultimately show ?thesis unfolding  Rely_part_HM_def a10 by auto
qed

lemma GuarSubsRely_get:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1 \<Longrightarrow> 
  Guarantee_part_get i x1 y1 \<Longrightarrow> evnt (locals_' x1 !i) = Get_Error_Status \<Longrightarrow>
  Rely_part_HM j x1 y1"
proof-
  assume a00: "i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<and> x1 \<noteq> y1" and
    a01: "Guarantee_part_get i x1 y1" and
    a02: "evnt (locals_' x1 !i) = Get_Error_Status"
  have a021:"\<not>(\<forall>j. evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
                                evnt ((locals_' x1)!j) = Create_Error_Handler)"
    proof -
      have f1: "\<forall>x0 x1a x2. (syslog_get_mutex (hmlogs_' (x1a::'a vars_hm_scheme)) \<noteq> syslog_get_mutex (hmlogs_' (x0::'a vars_hm_scheme)) \<longrightarrow> (syslog_get_mutex (hmlogs_' x1a) = 0 \<or> syslog_get_mutex (hmlogs_' x0) = 0) \<and> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<or> syslog_get_mutex (hmlogs_' x0) = x2 + 1)) = (syslog_get_mutex (hmlogs_' x1a) = syslog_get_mutex (hmlogs_' x0) \<or> (syslog_get_mutex (hmlogs_' x1a) = 0 \<or> syslog_get_mutex (hmlogs_' x0) = 0) \<and> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<or> syslog_get_mutex (hmlogs_' x0) = x2 + 1))"
      by fastforce
      have f2: "\<forall>x0 x1a x2. (logs (hmlogs_' (x1a::'a vars_hm_scheme)) \<noteq> logs (hmlogs_' (x0::'a vars_hm_scheme)) \<longrightarrow> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<and> syslog_get_mutex (hmlogs_' x0) = 0) \<and> logs (hmlogs_' x0) \<subset># logs (hmlogs_' x1a)) = (logs (hmlogs_' x1a) = logs (hmlogs_' x0) \<or> (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<and> syslog_get_mutex (hmlogs_' x0) = 0) \<and> logs (hmlogs_' x0) \<subset># logs (hmlogs_' x1a))"
      by meson
      have f3: "\<forall>x0 x1a x2. (handler_mutex (hm_error_' (x1a::'a vars_hm_scheme)) \<noteq> handler_mutex (hm_error_' (x0::'a vars_hm_scheme)) \<longrightarrow> (handler_mutex (hm_error_' x1a) = 0 \<or> handler_mutex (hm_error_' x0) = 0) \<and> (handler_mutex (hm_error_' x1a) = x2 + 1 \<or> handler_mutex (hm_error_' x0) = x2 + 1)) = (handler_mutex (hm_error_' x1a) = handler_mutex (hm_error_' x0) \<or> (handler_mutex (hm_error_' x1a) = 0 \<or> handler_mutex (hm_error_' x0) = 0) \<and> (handler_mutex (hm_error_' x1a) = x2 + 1 \<or> handler_mutex (hm_error_' x0) = x2 + 1))"
      by meson
      have f4: "\<forall>x0 x1a x2. (in_r_mode (locals_' (x1a::'a vars_hm_scheme) ! x2) \<noteq> in_r_mode (locals_' (x0::'a vars_hm_scheme) ! x2) \<or> in_p_mode (locals_' x1a ! x2) \<noteq> in_p_mode (locals_' x0 ! x2) \<longrightarrow> handler_mutex (hm_error_' x1a) = x2 + 1 \<and> handler_mutex (hm_error_' x0) = 0) = (in_r_mode (locals_' x1a ! x2) = in_r_mode (locals_' x0 ! x2) \<and> in_p_mode (locals_' x1a ! x2) = in_p_mode (locals_' x0 ! x2) \<or> handler_mutex (hm_error_' x1a) = x2 + 1 \<and> handler_mutex (hm_error_' x0) = 0)"
      by auto
      have f5: "\<forall>x0 x1a x2. (syslog_get_mutex (hmlogs_' (x1a::'a vars_hm_scheme)) \<noteq> x2 + 1 \<or> syslog_get_mutex (hmlogs_' (x0::'a vars_hm_scheme)) \<noteq> 0 \<longrightarrow> ret_hmlog (locals_' x1a ! x2) = ret_hmlog (locals_' x0 ! x2)) = (syslog_get_mutex (hmlogs_' x1a) = x2 + 1 \<and> syslog_get_mutex (hmlogs_' x0) = 0 \<or> ret_hmlog (locals_' x1a ! x2) = ret_hmlog (locals_' x0 ! x2))"
      by fastforce
      have "\<forall>x0 x1a x2 x3. (x0 \<noteq> x3 \<longrightarrow> locals_' (x2::'a vars_hm_scheme) ! x0 = locals_' (x1a::'a vars_hm_scheme) ! x0) = (x0 = x3 \<or> locals_' x2 ! x0 = locals_' x1a ! x0)"
      by fastforce
      then have "\<forall>n v va. Guarantee_part_raise n (v::'a vars_hm_scheme) (va::'a vars_hm_scheme) = (length (locals_' v) = length (locals_' va) \<and> evnt (locals_' v ! n) = evnt (locals_' va ! n) \<and> i_log (locals_' v ! n) = i_log (locals_' va ! n) \<and> i_proc (locals_' v ! n) = i_proc (locals_' va ! n) \<and> exist_error_handler (hm_error_' v) = exist_error_handler (hm_error_' va) \<and> (\<forall>na. na = n \<or> locals_' v ! na = locals_' va ! na) \<and> timer_' v = timer_' va \<and> (syslog_get_mutex (hmlogs_' v) = n + 1 \<and> syslog_get_mutex (hmlogs_' va) = 0 \<or> ret_hmlog (locals_' v ! n) = ret_hmlog (locals_' va ! n)) \<and> (in_r_mode (locals_' v ! n) = in_r_mode (locals_' va ! n) \<and> in_p_mode (locals_' v ! n) = in_p_mode (locals_' va ! n) \<or> handler_mutex (hm_error_' v) = n + 1 \<and> handler_mutex (hm_error_' va) = 0) \<and> (handler_mutex (hm_error_' v) = handler_mutex (hm_error_' va) \<or> (handler_mutex (hm_error_' v) = 0 \<or> handler_mutex (hm_error_' va) = 0) \<and> (handler_mutex (hm_error_' v) = n + 1 \<or> handler_mutex (hm_error_' va) = n + 1)) \<and> (logs (hmlogs_' v) = logs (hmlogs_' va) \<or> syslog_get_mutex (hmlogs_' v) = n + 1 \<and> syslog_get_mutex (hmlogs_' va) = 0 \<and> logs (hmlogs_' va) \<subset># logs (hmlogs_' v)) \<and> (syslog_get_mutex (hmlogs_' v) = syslog_get_mutex (hmlogs_' va) \<or> (syslog_get_mutex (hmlogs_' v) = 0 \<or> syslog_get_mutex (hmlogs_' va) = 0) \<and> (syslog_get_mutex (hmlogs_' v) = n + 1 \<or> syslog_get_mutex (hmlogs_' va) = n + 1)))"
      using f5 f4 f3 f2 f1 by (simp add: Guarantee_part_raise_def)
      then have "evnt (locals_' x1 ! i) = Get_Error_Status"
      using a01 a02 by presburger
      then show ?thesis
      by (metis Evnt.distinct(221) Evnt.distinct(231))
    qed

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
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)\<and>
   (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1))) \<and>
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

  moreover have "
  ((\<forall>j. evnt ((locals_' x1)!j) = ReportT_App_Message \<or> 
                              evnt ((locals_' x1)!j) = Create_Error_Handler) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<subset># logs (hmlogs_' y1)))\<and>

  ((\<forall>j. evnt ((locals_' x1)!j) \<noteq> ReportT_App_Message) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1)))" using a021 a10 by auto

  ultimately show ?thesis unfolding  Rely_part_HM_def a10 by auto
qed

lemma GuarSubsRely:"i < procs conf \<and> j < procs conf \<and> i\<noteq>j \<Longrightarrow> 
  Guarantee_part i \<subseteq> Rely_part j"
unfolding Guarantee_part_def Rely_part_def 
apply clarify apply auto 
apply (auto simp add:GuarSubsRely_create  GuarSubsRely_raise GuarSubsRely_handler GuarSubsRely_report
GuarSubsRely_get)   
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_create_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (simp add: GuarSubsRely_create Guarantee_part_raise_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (simp add: GuarSubsRely_create Guarantee_part_raise_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (simp add: GuarSubsRely_raise Guarantee_part_raise_def)
apply (smt GuarSubsRely_create Guarantee_part_create_def)
apply(simp add: GuarSubsRely_raise Guarantee_part_raise_def)
by (smt GuarSubsRely_create Guarantee_part_create_def)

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
    \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
      evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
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
  part_exists_def Sta_def syslog_get_mutex_def)[1] 
apply auto 
unfolding Guarantee_part_create_def Guarantee_part_handler_def 
by auto

lemma execute_sat_report:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> Call (ReportT_App_Message, i) 
  sat [Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace>, 
  HealthMonitoring.Rely_part i, HealthMonitoring.Guarantee_part i, 
  \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
    evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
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
  \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
    evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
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
apply (auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def     
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
by (metis diff_single_trivial mset_subset_diff_self)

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

lemma "(SOME M. M >(1::nat)) > (1::nat)"
by (meson lessI someI_ex)  


lemma "(\<exists>M. set_mset M = set_mset (logs hmls) - {SOME m. m \<in># logs hmls}) \<longrightarrow>
  (\<exists>MM. MM = (SOME M. set_mset M = set_mset (logs hmls) - {SOME m. m \<in># logs hmls}))" by blast

lemma execute_sat_handler_get:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> get_error_status
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                          \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
                                          \<lbrace>handler_mutex \<acute>hm_error =
                                           Suc i\<rbrace>, HealthMonitoring.Rely_part
                                                    i, HealthMonitoring.Guarantee_part
                                                        i, Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                           \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                                           \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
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
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
by (metis diff_single_trivial mset_subset_diff_self)
(*
lemma execute_sat_handler:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> error_handler
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                          \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and>
                                           exist_error_handler
                                            \<acute>hm_error\<rbrace>, HealthMonitoring.Rely_part
                                                         i, HealthMonitoring.Guarantee_part
                                                             i, Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                                                - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                                \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace>,UNIV]"
unfolding error_handler_def Let_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                                \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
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
by auto *)
lemma execute_sat_report_':"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> the (HealthMonitoring.\<Gamma>
                                        (ReportT_App_Message,
                                         i)) sat [Collect HM_state_conf \<inter>
                                                  \<lbrace>evnt (\<acute>locals ! i) =
                                                   ReportT_App_Message\<rbrace>, HealthMonitoring.Rely_part
                                                                          i, HealthMonitoring.Guarantee_part
                                                                              i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"

unfolding HM_report_body apply auto
unfolding report_app_message_def
apply(rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:UnChangedState_Guarantee)[1]
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<and>
       syslog_get_mutex \<acute>hmlogs = i+1\<rbrace> \<inter>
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
  part_exists_def Sta_def syslog_get_mutex_def)[1] 
apply auto 
unfolding Guarantee_part_create_def Guarantee_part_handler_def 
by auto

lemma execute_sat_report_:" i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                                   (ReportT_App_Message,
                                    i) sat [Collect HM_state_conf \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             ReportT_App_Message\<rbrace>, HealthMonitoring.Rely_part
                                                                    i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
apply(rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def )[1]
using execute_sat_report_'  by auto

lemma execute_sat_get_:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                                   (Get_Error_Status,
                                    i) sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             Get_Error_Status\<rbrace>, HealthMonitoring.Rely_part
                                                                 i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
apply(rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def )[1]
unfolding HM_get_body apply simp
unfolding get_error_status_def
apply(rule Seq[of _ _ _ _ _ _ _ _ 
      "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) =
                                              Get_Error_Status \<and>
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
apply (auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def     
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
by (metis diff_single_trivial mset_subset_diff_self)

lemma execute_sat_raise_handler_:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> error_handler
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                          \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and>
                                           exist_error_handler
                                            \<acute>hm_error\<rbrace>, HealthMonitoring.Rely_part
                                                         i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding error_handler_def Let_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                            \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
                                            \<lbrace>handler_mutex \<acute>hm_error =
                                             i +
                                             1\<rbrace>"])using Sta_UNIV
apply auto[1]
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



lemma execute_sat_raise_:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> raise_app_error
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Raise_App_Error\<rbrace>, HealthMonitoring.Rely_part
                                                              i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding raise_app_error_def
apply (rule Seq[of _ _ _ _ _ _ _ _
  "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             Raise_App_Error\<and>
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
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add: \<Gamma>_def)[1]
apply (auto simp add: HM_errorhandler_body)[1]
apply (auto simp add:execute_sat_raise_handler_)[1]
apply (rule conseqPre) 
apply (rule Skip)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
by auto 

lemma execute_sat_creat_:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> creat_error_handler
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Create_Error_Handler\<rbrace>, HealthMonitoring.Rely_part
                                                                   i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding creat_error_handler_def
apply (rule Seq[of _ _ _ _ _ _ _ _
  "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) =
                                                 Create_Error_Handler \<and>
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
apply(auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_create_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]  
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_create_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]  
done

lemma execute_sat_handler1_get_:" i < Sys_Config.procs conf \<Longrightarrow>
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
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
by (metis diff_single_trivial mset_subset_diff_self)

lemma execute_sat_handler1_:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> error_handler
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Error_Handler\<rbrace>, HealthMonitoring.Rely_part
                                                            i, HealthMonitoring.Guarantee_part i, \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding error_handler_def Let_def
apply(rule If)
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
apply (auto simp add: execute_sat_handler1_get_)[1]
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

lemma execute_sat':"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i 
  sat 
  [Collect HM_state_conf, Rely_part i, Guarantee_part i, 
    \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,
    UNIV]"
unfolding execute_service_def
apply(rule If)
using HM_state_confImRely apply auto[1]
using UnChangedState_Guarantee apply auto[1]  
using execute_sat_report_ apply auto[1] 
apply (rule If)       
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
using execute_sat_get_ apply auto[1]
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
using execute_sat_raise_ apply(auto)[1]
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
apply(auto simp add: execute_sat_creat_)[1]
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
apply(auto simp add: execute_sat_handler1_)[1]
apply (rule conseqPre) 
apply (rule Skip)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
by auto

theorem create_exist':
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
using execute_sat' apply simp 
by(auto intro:n_n)  





(**-------------------------------------For create_exist ****)




lemma execute_sat_raise_handler:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> error_handler
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                          \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and>
                                           exist_error_handler
                                            \<acute>hm_error\<rbrace>, HealthMonitoring.Rely_part
                                                         i, HealthMonitoring.Guarantee_part
                                                             i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
                                                                 evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding error_handler_def Let_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                                \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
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
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> raise_app_error
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Raise_App_Error\<rbrace>, HealthMonitoring.Rely_part
                                                              i, HealthMonitoring.Guarantee_part
                                                                  i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
                                                                      evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding raise_app_error_def
apply (rule Seq[of _ _ _ _ _ _ _ _
  "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             Raise_App_Error \<and>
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
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add: \<Gamma>_def)[1]
apply (auto simp add: HM_errorhandler_body)[1]
apply (auto simp add:execute_sat_raise_handler)[1]
apply (rule conseqPre) 
apply (rule Skip)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
by auto 

lemma execute_sat_creat:" i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> creat_error_handler
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Create_Error_Handler\<rbrace>, HealthMonitoring.Rely_part
                                                                   i, HealthMonitoring.Guarantee_part
                                                                       i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
                                                                           evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding creat_error_handler_def
apply (rule Seq[of _ _ _ _ _ _ _ _
  "Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) =
                                                 Create_Error_Handler \<and>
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
apply(auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_create_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]  
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_create_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]  
done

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
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
by (metis diff_single_trivial mset_subset_diff_self)


lemma execute_sat_handler1: "i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> error_handler
                                   i sat [Collect HM_state_conf \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Error_Handler\<rbrace>, HealthMonitoring.Rely_part
                                                            i, HealthMonitoring.Guarantee_part
                                                                i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
                                                                    evnt (\<acute>locals ! i) = Create_Error_Handler \<longrightarrow> exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
unfolding error_handler_def Let_def
apply(rule If)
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
    \<lbrace>(\<forall>i. evnt (\<acute>locals!i) = ReportT_App_Message \<or> 
          evnt (\<acute>locals!i) = Create_Error_Handler) \<longrightarrow>
      evnt (\<acute>locals!i) = Create_Error_Handler\<longrightarrow>
      exist_error_handler \<acute>hm_error\<rbrace>,UNIV]"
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

theorem create_exist:
"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  (COBEGIN SCHEME [0 \<le> i < procs conf]
  (execute_service i, 
    {s. HM_state_conf s} ,  
    Rely_part i, Guarantee_part  i, 
    \<lbrace>(\<forall>i. evnt (\<acute>locals!i) = ReportT_App_Message \<or> 
          evnt (\<acute>locals!i) = Create_Error_Handler) \<longrightarrow>
      evnt (\<acute>locals!i) = Create_Error_Handler\<longrightarrow>
      exist_error_handler \<acute>hm_error\<rbrace>,UNIV)
  COEND)
  SAT 
  [{s. HM_state_conf s},       
    {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> y1=x1}, 
    {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, 
    \<lbrace>(\<forall>i. evnt (\<acute>locals!i) = ReportT_App_Message \<or> 
          evnt (\<acute>locals!i) = Create_Error_Handler) \<longrightarrow>
      (\<exists>i< (procs conf). evnt (\<acute>locals!i) = Create_Error_Handler)\<longrightarrow>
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
     
(****************************)     
(****************************)    
(****************************)

lemma report_exist_SeqEx_report:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> report_app_message
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           ReportT_App_Message\<rbrace>, HealthMonitoring.Rely_part
                                                                  i, HealthMonitoring.Guarantee_part
                                                                      i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
                                                                          evnt (\<acute>locals ! i) = ReportT_App_Message \<longrightarrow>
                                                                          size (logs \<acute>hmlogs) < noele conf \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs\<rbrace>,UNIV]"
unfolding report_app_message_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                             \<lbrace>hm_exists conf
                                               (hme (i_log
                                                      (\<acute>locals !
                                                       i))) \<and>  syslog_get_mutex \<acute>hmlogs = Suc i\<rbrace>"]) 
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
apply (auto simp add: Sta_Posti_Rely)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]

apply (rule conseqPre)
apply (rule Skip)
apply (auto simp add: Sta_Posti_Rely)[1]
using UnChangedState_Guarantee apply auto[1]
apply auto
by (metis (no_types) HM_state_conf_def)

lemma report_exist_SeqEx_get:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> get_error_status
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Get_Error_Status\<rbrace>, HealthMonitoring.Rely_part
                                                               i, HealthMonitoring.Guarantee_part
                                                                   i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
                                                                       evnt (\<acute>locals ! i) = ReportT_App_Message \<longrightarrow>
                                                                       size (logs \<acute>hmlogs) < noele conf \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs\<rbrace>,UNIV]"
unfolding get_error_status_def
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) =
                                              Get_Error_Status \<and>  syslog_get_mutex \<acute>hmlogs = Suc i\<rbrace>"]) 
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
apply (auto simp add: Sta_Posti_Rely)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
by (metis diff_single_trivial mset_subset_diff_self)


lemma ilog_same:"i < length ls \<Longrightarrow>
       \<forall>i<length ls. hm_exists conf (hme (i_log (ls ! i))) \<Longrightarrow>
       logs hml \<noteq> {#} \<Longrightarrow>
       j < length ls \<Longrightarrow>
       hm_exists conf
        (hme (i_log
               (ls
                [i := (ls ! i)
                   \<lparr>ret_hmlog := SOME m. m \<in># logs hml, r_hmlog_aux := add_mset (SOME m. m \<in># logs hml) (r_hmlog_aux (ls ! i)), ret_n := Suc 0\<rparr>] !
                j)))"
proof-
    assume "i < length ls" and 
    a02: "\<forall>i<length ls. hm_exists conf (hme (i_log (ls ! i)))" and
    "logs hml \<noteq> {#}"  and "j < length ls" 

  have a10:"i_log(ls
                [i := (ls ! i)
                   \<lparr>ret_hmlog := SOME m. m \<in># logs hml, r_hmlog_aux := add_mset (SOME m. m \<in># logs hml) (r_hmlog_aux (ls ! i)), ret_n := Suc 0\<rparr>] ! j) =
    i_log(ls ! j)"  
    proof-
      {assume "j=i" 
        have "i_log(ls
                [i := (ls ! i)
                   \<lparr>ret_hmlog := SOME m. m \<in># logs hml, r_hmlog_aux := add_mset (SOME m. m \<in># logs hml) (r_hmlog_aux (ls ! i)), ret_n := Suc 0\<rparr>] ! j) =
            i_log((ls ! i)
                   \<lparr>ret_hmlog := SOME m. m \<in># logs hml, r_hmlog_aux := add_mset (SOME m. m \<in># logs hml) (r_hmlog_aux (ls ! i)), ret_n := Suc 0\<rparr>)" using `i < length ls` `j=i` by auto
        hence ?thesis using `j=i` by auto}
      moreover
      {assume "j\<noteq>i" hence ?thesis using `i < length ls`  by auto}
      ultimately show ?thesis by blast
    qed
  thus ?thesis using a02 `j < length ls` by smt
qed

lemma report_exist_SeqEx_raiseHadlerget:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> get_error_status
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                          \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
                                          \<lbrace>handler_mutex \<acute>hm_error =
                                           Suc i\<rbrace>, HealthMonitoring.Rely_part
                                                    i, HealthMonitoring.Guarantee_part
                                                        i, Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                                           - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                                           - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                           \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                                           \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
                                                           \<lbrace>handler_mutex \<acute>hm_error = Suc i\<rbrace>,UNIV]"
unfolding get_error_status_def 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                             \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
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
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def )[1]
apply(simp add: nth_list_update)+
apply (metis (full_types) diff_single_trivial mset_subset_diff_self)
using ilog_same 
by blast


lemma report_exist_SeqEx_raiseHadler:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> error_handler
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                          \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and>
                                           exist_error_handler
                                            \<acute>hm_error\<rbrace>, HealthMonitoring.Rely_part
                                                         i, HealthMonitoring.Guarantee_part
                                                             i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
                                                                 evnt (\<acute>locals ! i) = ReportT_App_Message \<longrightarrow>
                                                                 size (logs \<acute>hmlogs) < noele conf \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs\<rbrace>,UNIV]"
unfolding error_handler_def Let_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                                \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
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
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_get_body)[1]
apply (auto simp add:report_exist_SeqEx_raiseHadlerget)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add: Sta_Posti_Rely)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule conseqPre)
apply (rule Skip)
apply (auto simp add: Sta_Posti_Rely)[1]
using UnChangedState_Guarantee apply auto[1]
using UnChangedState_Guarantee by auto[1]

lemma report_exist_SeqEx_raise:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> raise_app_error
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Raise_App_Error\<rbrace>, HealthMonitoring.Rely_part
                                                              i, HealthMonitoring.Guarantee_part
                                                                  i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
                                                                      evnt (\<acute>locals ! i) = ReportT_App_Message \<longrightarrow>
                                                                      size (logs \<acute>hmlogs) < noele conf \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs\<rbrace>,UNIV]"
unfolding raise_app_error_def
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             Raise_App_Error \<and>  handler_mutex \<acute>hm_error = Suc i\<rbrace>"]) 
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
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_errorhandler_body)[1]
apply (auto simp add:report_exist_SeqEx_raiseHadler)[1]
apply (rule conseqPre)
apply (rule Skip)
apply (auto simp add: Sta_Posti_Rely)[1]
using UnChangedState_Guarantee apply auto[1]
using UnChangedState_Guarantee by auto[1]

lemma report_exist_SeqEx_create:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> creat_error_handler
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Create_Error_Handler\<rbrace>, HealthMonitoring.Rely_part
                                                                   i, HealthMonitoring.Guarantee_part
                                                                       i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
                                                                           evnt (\<acute>locals ! i) = ReportT_App_Message \<longrightarrow>
                                                                           size (logs \<acute>hmlogs) < noele conf \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs\<rbrace>,UNIV]"
unfolding creat_error_handler_def
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) =
                                                 Create_Error_Handler \<and>  handler_mutex \<acute>hm_error = Suc i\<rbrace>"]) 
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
apply(auto simp add:  HM_state_conf_def Guarantee_part_create_def  syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:Sta_Posti_Rely)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def Guarantee_part_create_def  syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
done


lemma report_exist_SeqEx_errorhandler_get:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> get_error_status
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
                                          \<lbrace>handler_mutex \<acute>hm_error =
                                           Suc i\<rbrace>, HealthMonitoring.Rely_part
                                                    i, HealthMonitoring.Guarantee_part
                                                        i, Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                                           - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                                           - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                           - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                                           - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                                           \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
                                                           \<lbrace>handler_mutex \<acute>hm_error = Suc i\<rbrace>,UNIV]"
unfolding get_error_status_def
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) = Error_Handler\<rbrace> \<inter>
                                             \<lbrace>handler_mutex \<acute>hm_error =
                                              Suc i \<and>  syslog_get_mutex \<acute>hmlogs = Suc i\<rbrace>"]) 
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
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply(simp add: nth_list_update)+
apply (metis (full_types) diff_single_trivial mset_subset_diff_self)
using ilog_same 
by blast

lemma report_exist_SeqEx_errorhandler:" i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> error_handler
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Error_Handler\<rbrace>, HealthMonitoring.Rely_part
                                                            i, HealthMonitoring.Guarantee_part
                                                                i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) = ReportT_App_Message \<or> evnt (\<acute>locals ! i) = Create_Error_Handler) \<longrightarrow>
                                                                    evnt (\<acute>locals ! i) = ReportT_App_Message \<longrightarrow>
                                                                    size (logs \<acute>hmlogs) < noele conf \<longrightarrow> i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs\<rbrace>,UNIV]"

unfolding error_handler_def Let_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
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
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_get_body)[1]
apply (auto simp add:report_exist_SeqEx_errorhandler_get)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add: Sta_Posti_Rely)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule conseqPre)
apply (rule Skip)
apply (auto simp add: Sta_Posti_Rely)[1]
using UnChangedState_Guarantee apply auto[1]
using UnChangedState_Guarantee by auto[1]


lemma report_exist_SeqEx:"i < Sys_Config.procs conf \<Longrightarrow>
  \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat 
  [Collect HM_state_conf \<inter>
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>, 
  HealthMonitoring.Rely_part i, HealthMonitoring.Guarantee_part i,
  \<lbrace>(\<forall>i. evnt (\<acute>locals!i) = ReportT_App_Message \<or> 
                      evnt (\<acute>locals!i) = Create_Error_Handler) \<longrightarrow>
    (evnt (\<acute>locals ! i) = ReportT_App_Message \<longrightarrow> 
    size (logs \<acute>hmlogs) < noele conf \<longrightarrow> 
    i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs)\<rbrace>,UNIV]"
unfolding execute_service_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add: \<Gamma>_def)[1] 
apply (auto simp add: HM_report_body)[1]
apply (auto simp add: report_exist_SeqEx_report)[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_get_body)[1]
using report_exist_SeqEx_get apply auto[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_raise_body)[1]
apply (auto simp add:report_exist_SeqEx_raise)[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_create_body)[1]
apply (auto simp add:report_exist_SeqEx_create)[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_errorhandler_body)[1]
apply (auto simp add:report_exist_SeqEx_errorhandler)[1]
apply (rule conseqPre)
apply (rule Skip)
apply (auto simp add: Sta_Posti_Rely)[1]
using UnChangedState_Guarantee apply auto[1]
using UnChangedState_Guarantee by auto[1]

theorem report_exist:
"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  (COBEGIN SCHEME [0 \<le> i < procs conf]
  (execute_service i, 
    {s. HM_state_conf s} \<inter> 
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,  
    Rely_part i, Guarantee_part  i,
    \<lbrace>(\<forall>i. evnt (\<acute>locals!i) = ReportT_App_Message \<or> 
          evnt (\<acute>locals!i) = Create_Error_Handler) \<longrightarrow>
    (evnt (\<acute>locals!i) = ReportT_App_Message\<longrightarrow>
      size (logs \<acute>hmlogs) < noele conf \<longrightarrow> 
      i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs)\<rbrace>,UNIV)
  COEND)
  SAT 
  [{s. HM_state_conf s} \<inter>
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,       
    {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> y1=x1}, 
    {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, 
    \<lbrace>(\<forall>i. evnt (\<acute>locals!i) = ReportT_App_Message \<or> 
          evnt (\<acute>locals!i) = Create_Error_Handler) \<longrightarrow>
    (\<forall>i< (procs conf). evnt (\<acute>locals!i) = ReportT_App_Message\<longrightarrow>
      size (logs \<acute>hmlogs) < noele conf \<longrightarrow> 
      i_log (\<acute>locals ! i) \<in># logs \<acute>hmlogs)\<rbrace>,UNIV]"
apply (subgoal_tac "procs conf>0")                  
apply (rule Parallel) 
apply (auto simp add: Rely_def Guar_def)[1]    
apply (auto simp add: Rely_part_def)[1]  
using GuarImplyRely apply blast   
apply (simp add:Guar_def)[1]
apply (simp add: Guarantee_Id)[1]
apply (auto simp add:Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def 
                    Guarantee_part_raise_def Guarantee_part_create_def Guarantee_part_handler_def )[1]
apply (auto simp add:Pre_def)[1]
apply (auto simp add:Post_def )[1] 
apply (auto simp add:Abr_def)[1]
apply (auto simp add:Pre_def Rely_def Com_def Guar_def Post_def Abr_def)[1]  
using report_exist_SeqEx apply simp 
by (auto intro:n_n)   

lemma "\<forall>x. (P x \<longrightarrow> Q x) \<Longrightarrow> (\<forall>x. P x) \<longrightarrow> (\<forall>x. Q x)" by blast

lemma "a \<in># A \<and> count A a=1 \<longrightarrow> a\<notin>#A-{#a#}" using multiset_def
by (simp add: in_diff_count) 
term "{#x \<in># M. True#}"
value "{#e. e \<in># P #}"

definition logs_get_log3 :: " (int\<Rightarrow>nat)set" where
  "logs_get_log3 \<equiv> {f::(int\<Rightarrow>nat). f (1::int) = 0}"

definition logs_get_log2 :: "int multiset" where
  "logs_get_log2 \<equiv> (SOME M. set_mset M = {(1::int)})"

(*1.1.1 the second proved property in this .thy*)

(*1.2.1*)  
theorem
"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  (COBEGIN SCHEME [0 \<le> i < procs conf]
  (execute_service i, 
    {s. HM_state_conf s} \<inter> 
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,  
    Rely_part i, Guarantee_part  i,
    \<lbrace>(\<forall>i. evnt (\<acute>locals!i) \<noteq> ReportT_App_Message) \<longrightarrow>
    (evnt (\<acute>locals!i) = Get_Error_Status\<longrightarrow>
      ret_n (\<acute>locals ! i) = 0 \<longrightarrow> size (logs \<acute>hmlogs) = 0)\<rbrace>,UNIV)
  COEND)
  SAT 
  [{s. HM_state_conf s} \<inter>
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,       
    {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> y1=x1}, 
    {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, 
    \<lbrace>(\<forall>i. evnt (\<acute>locals!i) \<noteq> ReportT_App_Message) \<longrightarrow>
    (\<forall>i< (procs conf). evnt (\<acute>locals!i) = Get_Error_Status\<longrightarrow>
      ret_n (\<acute>locals ! i) = 0 \<longrightarrow> size (logs \<acute>hmlogs) = 0)\<rbrace>,UNIV]" sorry

(*1.2.2 We should change the service definition, such that the GET service delete
        all the logs same to the get log (ret_hmlog (\<acute>locals ! i))
        Corresponding to my Question in 1.2 *)
theorem get_not_exist:
"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  (COBEGIN SCHEME [0 \<le> i < procs conf]
  (execute_service i, 
    {s. HM_state_conf s} \<inter> 
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,  
    Rely_part i, Guarantee_part  i,
    \<lbrace>(\<forall>i. evnt (\<acute>locals!i) \<noteq> ReportT_App_Message) \<longrightarrow>
    (evnt (\<acute>locals!i) = Get_Error_Status\<longrightarrow>
      size (logs \<acute>hmlogs) \<noteq> 0 \<longrightarrow> 
      ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs)\<rbrace>,UNIV)
  COEND)
  SAT 
  [{s. HM_state_conf s} \<inter>
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,       
    {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> y1=x1}, 
    {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, 
    \<lbrace>(\<forall>i. evnt (\<acute>locals!i) \<noteq> ReportT_App_Message) \<longrightarrow>
    (\<forall>i< (procs conf). evnt (\<acute>locals!i) = Get_Error_Status\<longrightarrow>
      size (logs \<acute>hmlogs) \<noteq> 0 \<longrightarrow> 
      ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs)\<rbrace>,UNIV]" sorry


(*1.3.1 similar to 1.2.1*)  

(*1.3.2 similar to 1.2.2*)

(*1.3.3*)
theorem
"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  (COBEGIN SCHEME [0 \<le> i < procs conf]
  (execute_service i, 
    {s. HM_state_conf s} \<inter> 
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,  
    Rely_part i, Guarantee_part  i,
    \<lbrace>(let p_cur = the o partition_conf conf o current i o schedule;
                        ha = (\<lambda>l. hm_action(the (hm_conf_action conf (hme(ret_hmlog l)) (part_type (p_cur l))))) in
      evnt (\<acute>locals!i) = ReportT_App_Message\<longrightarrow> ret_n (\<acute>locals ! i) = 0 \<longrightarrow> 
        ha(\<acute>locals!i) = SYS_COLD_RESET \<longrightarrow> 
      in_r_mode(\<acute>locals!i) = HM_MODULE_RESTART \<and> in_p_mode(\<acute>locals!i) = COLD_START)\<rbrace>,UNIV)
  COEND)
  SAT 
  [{s. HM_state_conf s} \<inter>
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,       
    {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> y1=x1}, 
    {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, 
    \<lbrace>(\<forall>i< (procs conf). let p_cur = the o partition_conf conf o current i o schedule;
                        ha = (\<lambda>l. hm_action(the (hm_conf_action conf (hme(ret_hmlog l)) (part_type (p_cur l))))) in
      evnt (\<acute>locals!i) = ReportT_App_Message\<longrightarrow> ret_n (\<acute>locals ! i) = 0 \<longrightarrow> 
        ha(\<acute>locals!i) = SYS_COLD_RESET \<longrightarrow> 
      in_r_mode(\<acute>locals!i) = HM_MODULE_RESTART \<and> in_p_mode(\<acute>locals!i) = COLD_START)\<rbrace>,UNIV]" sorry

(*1.3.4*)
theorem
"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  (COBEGIN SCHEME [0 \<le> i < procs conf]
  (execute_service i, 
    {s. HM_state_conf s} \<inter> 
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,  
    Rely_part i, Guarantee_part  i,
    \<lbrace>(let p_cur = the o partition_conf conf o current i o schedule;
                        ha = (\<lambda>l. hm_action(the (hm_conf_action conf (hme(ret_hmlog l)) (part_type (p_cur l))))) in
      evnt (\<acute>locals!i) = ReportT_App_Message\<longrightarrow> ret_n (\<acute>locals ! i) = 0 \<longrightarrow> 
        ha(\<acute>locals!i) = SYS_WARM_RESET \<longrightarrow> 
      in_r_mode(\<acute>locals!i) = HM_MODULE_RESTART \<and> in_p_mode(\<acute>locals!i) = WARM_START)\<rbrace>,UNIV)
  COEND)
  SAT 
  [{s. HM_state_conf s} \<inter>
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,       
    {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> y1=x1}, 
    {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, 
    \<lbrace>(\<forall>i< (procs conf). let p_cur = the o partition_conf conf o current i o schedule;
                        ha = (\<lambda>l. hm_action(the (hm_conf_action conf (hme(ret_hmlog l)) (part_type (p_cur l))))) in
      evnt (\<acute>locals!i) = ReportT_App_Message\<longrightarrow> ret_n (\<acute>locals ! i) = 0 \<longrightarrow> 
        ha(\<acute>locals!i) = SYS_WARM_RESET \<longrightarrow> 
      in_r_mode(\<acute>locals!i) = HM_MODULE_RESTART \<and> in_p_mode(\<acute>locals!i) = WARM_START)\<rbrace>,UNIV]" sorry

(*1.4.1 - 4 similar to 1.3.1 - 4*)

(*1.5.1 the first proved property in this .thy*)


(**************************************)
(**************************************)
(**************************************)
(*
lemma Sta_Posti_Rely1:"i < Sys_Config.procs conf \<Longrightarrow>
    Sta \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) \<noteq> ReportT_App_Message) \<longrightarrow> 
        evnt (\<acute>locals ! i) = Get_Error_Status \<longrightarrow> 
        logs \<acute>hmlogs \<noteq> {#} \<longrightarrow> ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs\<rbrace>
     (HealthMonitoring.Rely_part i)"
proof-
  assume a00: "i < procs conf"

  have a10:"Sta \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) \<noteq> ReportT_App_Message) \<longrightarrow> 
        evnt (\<acute>locals ! i) = Get_Error_Status \<longrightarrow> 
        logs \<acute>hmlogs \<noteq> {#} \<longrightarrow> ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs\<rbrace>
  {(x,y). \<exists>x1 y1. x=Normal x1 \<and> y=Normal y1 \<and> 
    ((
 ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>
  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
      i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j) ) \<and>
  
  ((\<forall>j. evnt ((locals_' x1)!j) \<noteq> ReportT_App_Message) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1))) )

    \<or>
    x1=y1)}" using a00 by(auto simp add:Rely_part_def mset_subsetD Rely_part_HM_def Sta_def) 

  have  "{(x,y). \<exists>x1 y1. x=Normal x1 \<and> y=Normal y1 \<and> 
    ((
ret_hmlog ((locals_' x1)!i) = ret_hmlog ((locals_' y1)!i) \<and>
  (\<forall>j. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j) \<and>
      i_log((locals_' x1)!j) = i_log((locals_' y1)!j) \<and>
      i_proc((locals_' x1)!j) = i_proc((locals_' y1)!j) ) \<and>
  
  ((\<forall>j. evnt ((locals_' x1)!j) \<noteq> ReportT_App_Message) \<longrightarrow>
    logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
    (logs (hmlogs_' x1) \<supset># logs (hmlogs_' y1))) )

    \<or>
    x1=y1)}\<supseteq> Rely_part i
" using Rely_part_def Rely_part_HM_def t0 a10
  unfolding Rely_part_def Rely_part_HM_def by blast

  thus ?thesis using Rely_part_def Rely_part_HM_def t0 a10
  unfolding Rely_part_def Rely_part_HM_def by smt
qed

lemma not_exist_report: "i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> report_app_message
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           ReportT_App_Message\<rbrace>, HealthMonitoring.Rely_part
                                                                  i, HealthMonitoring.Guarantee_part
                                                                      i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) \<noteq> ReportT_App_Message) \<longrightarrow>
                                                                          evnt (\<acute>locals ! i) = Get_Error_Status \<longrightarrow>
                                                                          logs \<acute>hmlogs \<noteq> {#} \<longrightarrow> ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs\<rbrace>,UNIV]" 
unfolding report_app_message_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                             \<lbrace>hm_exists conf
                                               (hme (i_log
                                                      (\<acute>locals !
                                                       i))) \<and> syslog_get_mutex \<acute>hmlogs = i+1\<rbrace>"]) 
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
using Sta_Posti_Rely1 apply auto[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule conseqPre)
apply (rule Skip)
apply (auto simp add: Sta_Posti_Rely1)[1]
using UnChangedState_Guarantee apply auto[1]
using UnChangedState_Guarantee by auto[1]


lemma not_exist_get:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> get_error_status
                                   i sat 
  [Collect HM_state_conf \<inter> 
    \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> 
    - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Get_Error_Status\<rbrace>, HealthMonitoring.Rely_part
                                                               i, HealthMonitoring.Guarantee_part
                                                                   i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) \<noteq> ReportT_App_Message) \<longrightarrow>
                                                                       evnt (\<acute>locals ! i) = Get_Error_Status \<longrightarrow> logs \<acute>hmlogs \<noteq> {#} \<longrightarrow> ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs\<rbrace>,UNIV]"
unfolding get_error_status_def 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i))) \<rbrace> \<inter>
                                             - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                             \<lbrace>evnt (\<acute>locals ! i) =
                                              Get_Error_Status \<and> syslog_get_mutex \<acute>hmlogs = i+1\<rbrace>"]) 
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
apply vcgby (metis One_nat_def in_diffD in_diff_count less_one multi_member_last not_in_iff)
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using Sta_Posti_Rely1 apply auto[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (metis (full_types) diff_single_trivial mset_subset_diff_self)
sorry


lemma not_exist_raise_handler:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> error_handler
                                   i sat [Collect HM_state_conf \<inter> 
  \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                          \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and>
                                           exist_error_handler
                                            \<acute>hm_error\<rbrace>, HealthMonitoring.Rely_part
                                                         i, HealthMonitoring.Guarantee_part
                                                             i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) \<noteq> ReportT_App_Message) \<longrightarrow>
                                                                 evnt (\<acute>locals ! i) = Get_Error_Status \<longrightarrow> logs \<acute>hmlogs \<noteq> {#} \<longrightarrow> ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs\<rbrace>,UNIV]"
unfolding error_handler_def Let_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error \<and> handler_mutex \<acute>hm_error = Suc i\<rbrace> \<inter>
                                                \<lbrace>i_proc (\<acute>locals ! i) = ERROR_PROCESSES \<and> exist_error_handler \<acute>hm_error\<rbrace> \<inter>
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
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_get_body)[1]
apply (auto simp add:report_exist_SeqEx_raiseHadlerget)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add: Sta_Posti_Rely1)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule conseqPre)
apply (rule Skip)
apply (auto simp add: Sta_Posti_Rely1)[1]
using UnChangedState_Guarantee apply auto[1]
using UnChangedState_Guarantee by auto[1]




lemma not_exist_raise:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> raise_app_error
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Raise_App_Error\<rbrace>, HealthMonitoring.Rely_part
                                                              i, HealthMonitoring.Guarantee_part
                                                                  i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) \<noteq> ReportT_App_Message) \<longrightarrow>
                                                                      evnt (\<acute>locals ! i) = Get_Error_Status \<longrightarrow> logs \<acute>hmlogs \<noteq> {#} \<longrightarrow> ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs\<rbrace>,UNIV]"
unfolding raise_app_error_def
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                            - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                            \<lbrace>evnt (\<acute>locals ! i) =
                                             Raise_App_Error \<and>  handler_mutex \<acute>hm_error = Suc i\<rbrace>"]) 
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
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1]
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_errorhandler_body)[1]
apply (auto simp add:not_exist_raise_handler)[1]
apply (rule conseqPre)
apply (rule Skip)
apply (auto simp add: Sta_Posti_Rely1)[1]
using UnChangedState_Guarantee apply auto[1]
using UnChangedState_Guarantee by auto[1]


lemma not_exist_create:"i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> creat_error_handler
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Create_Error_Handler\<rbrace>, HealthMonitoring.Rely_part
                                                                   i, HealthMonitoring.Guarantee_part
                                                                       i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) \<noteq> ReportT_App_Message) \<longrightarrow>
                                                                           evnt (\<acute>locals ! i) = Get_Error_Status \<longrightarrow>
                                                                           logs \<acute>hmlogs \<noteq> {#} \<longrightarrow> ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs\<rbrace>,UNIV]"
unfolding creat_error_handler_def
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                                \<lbrace>evnt (\<acute>locals ! i) =
                                                 Create_Error_Handler \<and>  handler_mutex \<acute>hm_error = Suc i\<rbrace>"]) 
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
apply(auto simp add:  HM_state_conf_def Guarantee_part_create_def  syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add:Sta_Posti_Rely1)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def Guarantee_part_create_def  syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
done

lemma not_exist_errohandler: "i < Sys_Config.procs conf \<Longrightarrow>
    HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> error_handler
                                   i sat [Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Raise_App_Error\<rbrace> \<inter>
                                          - \<lbrace>evnt (\<acute>locals ! i) = Create_Error_Handler\<rbrace> \<inter>
                                          \<lbrace>evnt (\<acute>locals ! i) =
                                           Error_Handler\<rbrace>, HealthMonitoring.Rely_part
                                                            i, HealthMonitoring.Guarantee_part
                                                                i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) \<noteq> ReportT_App_Message) \<longrightarrow>
                                                                    evnt (\<acute>locals ! i) = Get_Error_Status \<longrightarrow> logs \<acute>hmlogs \<noteq> {#} \<longrightarrow> ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs\<rbrace>,UNIV]"
unfolding error_handler_def Let_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Seq [of _ _ _ _ _ _ _ _ 
  "Collect HM_state_conf \<inter> \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log (\<acute>locals ! i)))\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = ReportT_App_Message\<rbrace> \<inter>
                                                - \<lbrace>evnt (\<acute>locals ! i) = Get_Error_Status\<rbrace> \<inter>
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
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_get_body)[1]
apply (auto simp add:report_exist_SeqEx_errorhandler_get)[1]
apply (rule Await)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
apply (auto simp add: Sta_Posti_Rely1)[1]
using Sta_UNIV apply auto[1]
apply vcg
apply(auto simp add:  HM_state_conf_def   syslog_get_mutex_def syslog_set_mutex_def Guarantee_part_handler_def
      Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def)[1]
apply (rule conseqPre)
apply (rule Skip)
apply (auto simp add: Sta_Posti_Rely1)[1]
using UnChangedState_Guarantee apply auto[1]
using UnChangedState_Guarantee by auto[1]

lemma get_not_exist_SeqEx: "i < Sys_Config.procs conf \<Longrightarrow>
         HealthMonitoring.\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> HealthMonitoring.execute_service
                                        i sat [Collect HM_state_conf \<inter>
                                               \<lbrace>\<forall>i<length \<acute>locals.
                                                   hm_exists conf
                                                    (hme (i_log
                                                           (\<acute>locals !
                                                            i)))\<rbrace>, HealthMonitoring.Rely_part
                                                                    i, HealthMonitoring.Guarantee_part
                                                                        i, \<lbrace>(\<forall>i. evnt (\<acute>locals ! i) \<noteq> ReportT_App_Message) \<longrightarrow>
                                                                            evnt (\<acute>locals ! i) = Get_Error_Status \<longrightarrow>
                                                                            logs \<acute>hmlogs \<noteq> {#} \<longrightarrow> ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs\<rbrace>,UNIV]"

unfolding execute_service_def
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add: \<Gamma>_def)[1] 
apply (auto simp add: HM_report_body)[1]
apply (auto simp add: not_exist_report)[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_get_body)[1]
using not_exist_get apply auto[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_raise_body)[1]
apply (auto simp add:not_exist_raise)[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_create_body)[1]
apply (auto simp add:not_exist_create)[1]
apply (rule If)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (rule Call)
apply (auto simp add:HM_state_conf_def Rely_part_def hm_exists_def  Rely_part_HM_def
  part_exists_def Sta_def syslog_get_mutex_def)[1]
using UnChangedState_Guarantee apply auto[1] 
apply (auto simp add:\<Gamma>_def)[1]
apply (auto simp add:HM_errorhandler_body)[1]
apply (auto simp add:not_exist_errohandler)[1]
apply (rule conseqPre)
apply (rule Skip)
apply (auto simp add: Sta_Posti_Rely1)[1]
using UnChangedState_Guarantee apply auto[1]
using UnChangedState_Guarantee by auto[1]

theorem get_not_exist:
"\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> 
  (COBEGIN SCHEME [0 \<le> i < procs conf]
  (execute_service i, 
    {s. HM_state_conf s} \<inter> 
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,  
    Rely_part i, Guarantee_part  i,
    \<lbrace>(\<forall>i. evnt (\<acute>locals!i) \<noteq> ReportT_App_Message) \<longrightarrow>
    (evnt (\<acute>locals!i) = Get_Error_Status\<longrightarrow>
      size (logs \<acute>hmlogs) \<noteq> 0 \<longrightarrow> 
      ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs)\<rbrace>,UNIV)
  COEND)
  SAT 
  [{s. HM_state_conf s} \<inter>
      \<lbrace>\<forall>i<length \<acute>locals. hm_exists conf (hme (i_log(\<acute>locals!i)))\<rbrace>,       
    {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1 \<and> y1=x1}, 
    {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}, 
    \<lbrace>(\<forall>i. evnt (\<acute>locals!i) \<noteq> ReportT_App_Message) \<longrightarrow>
    (\<forall>i< (procs conf). evnt (\<acute>locals!i) = Get_Error_Status\<longrightarrow>
      size (logs \<acute>hmlogs) \<noteq> 0 \<longrightarrow> 
      ret_hmlog (\<acute>locals ! i) \<notin># logs \<acute>hmlogs)\<rbrace>,UNIV]"
apply (subgoal_tac "procs conf>0")                  
apply (rule Parallel) 
apply (auto simp add: Rely_def Guar_def)[1]    
apply (auto simp add: Rely_part_def)[1]  
using GuarImplyRely apply blast   
apply (simp add:Guar_def)[1]
apply (simp add: Guarantee_Id)[1]
apply (auto simp add:Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def 
                    Guarantee_part_raise_def Guarantee_part_create_def Guarantee_part_handler_def )[1]
apply (auto simp add:Pre_def)[1]
apply (auto simp add:Post_def )[1] 
apply (auto simp add:Abr_def)[1]
apply (auto simp add:Pre_def Rely_def Com_def Guar_def Post_def Abr_def)[1]  
using get_not_exist_SeqEx apply simp 
by (auto intro:n_n)   

*)

end