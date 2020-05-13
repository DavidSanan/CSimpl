theory NewP
imports "../ArincMultiCoreState"
begin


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
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
     syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1 ) \<and>

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
     (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>

  noele (hmlogs_' x1) = noele (hmlogs_' y1) \<and>
  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow> 
    syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)"
 
definition Guarantee_part_get where
  "Guarantee_part_get i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i)\<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
     syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1 ) \<and>

  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
     (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>

  noele (hmlogs_' x1) = noele (hmlogs_' y1) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and> timer_' x1 = timer_' y1"

definition Guarantee_part_raise where
  "Guarantee_part_raise i x1 y1 \<equiv> Guarantee_part_get i x1 y1"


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

lemma " 0 < procs conf \<Longrightarrow> 
  \<Union> (Guarantee_part ` {..<procs conf}) \<subseteq> {x. \<exists>nx. x = Normal nx} \<times> {y. \<exists>ny. y = Normal ny}"
unfolding Guarantee_part_def Guarantee_part_report_def Guarantee_part_get_def Guarantee_part_raise_def
apply clarify
apply (rule conjI)+  apply (metis (mono_tags, lifting) mem_Collect_eq)
by (metis (mono_tags, lifting) mem_Collect_eq) 
      
     



   

 

end