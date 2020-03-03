theory HealthMonitoring
  imports "../Partition/PartitionManager"
begin
(* \<forall>i<length (locals_' s). hm_exists conf (hme (i_log((locals_' s)!i))) \<and> *)
(*Id, {(x,y). \<exists>nx ny. x=Normal nx \<and> y=Normal ny}*)
definition HM_state_conf :: "'a vars_hm_scheme \<Rightarrow> bool" where
  "HM_state_conf s \<equiv> procs conf = length (locals_' s)"

definition Guarantee_part_creat where
  "Guarantee_part_creat i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)) \<and>
  
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode((locals_' x1)!i) = in_r_mode((locals_' y1)!i) \<and>
  in_p_mode((locals_' x1)!i) = in_p_mode((locals_' y1)!i) \<and>
  ret_hmlog((locals_' x1)!i) = ret_hmlog((locals_' y1)!i) \<and>
  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1))"

definition Guarantee_part_handler where
  "Guarantee_part_handler i x1 y1 \<equiv>
  length (locals_' x1) = length (locals_' y1) \<and>
  evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
  i_log((locals_' x1)!i) = i_log((locals_' y1)!i) \<and>
  (\<forall>j. j\<noteq>i \<longrightarrow> ((locals_' x1)!j) = ((locals_' y1)!j)) \<and> 
  timer_' x1 = timer_' y1 \<and>

  (logs (hmlogs_' x1) \<noteq> logs (hmlogs_' y1) \<longrightarrow>
   (syslog_get_mutex (hmlogs_' x1) = i+1 \<and> syslog_get_mutex (hmlogs_' y1) = 0)) \<and>
  (syslog_get_mutex (hmlogs_' x1) \<noteq> syslog_get_mutex (hmlogs_' y1) \<longrightarrow>
    (syslog_get_mutex (hmlogs_' x1) = 0 \<or> syslog_get_mutex (hmlogs_' y1) = 0) \<and>
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  )\<and>

  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1)) "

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
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>

  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode((locals_' x1)!i) = in_r_mode((locals_' y1)!i) \<and>
  in_p_mode((locals_' x1)!i) = in_p_mode((locals_' y1)!i) \<and>
  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1)) "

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
    (syslog_get_mutex (hmlogs_' x1) = i+1 \<or> syslog_get_mutex (hmlogs_' y1) = i+1)  ) \<and>

  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1) \<and>
  i_proc((locals_' x1)!i) = i_proc((locals_' y1)!i) \<and>
  in_r_mode((locals_' x1)!i) = in_r_mode((locals_' y1)!i) \<and>
  in_p_mode((locals_' x1)!i) = in_p_mode((locals_' y1)!i) \<and>
  ret_hmlog((locals_' x1)!i) = ret_hmlog((locals_' y1)!i) \<and>
  (handler_mutex (hm_error_' x1) \<noteq> handler_mutex (hm_error_' y1) \<longrightarrow>
    (handler_mutex (hm_error_' x1) = 0 \<or> handler_mutex (hm_error_' y1) = 0) \<and>
    (handler_mutex (hm_error_' x1) = i+1 \<or> handler_mutex (hm_error_' y1) = i+1))"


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
  timer_' x1 = timer_' y1 \<and>

  exist_error_handler (hm_error_' x1) = exist_error_handler (hm_error_' y1)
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

definition creat_error_handler :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "creat_error_handler i \<equiv>
   AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True    
    (IF\<^sub>s \<not> (exist_error_handler \<acute>hm_error) THEN 
          \<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr>exist_error_handler :=True\<rparr>
     FI)"

(*definition get_a_hmlog :: "hmlog multiset \<Rightarrow> hmlog" where
  "get_a_hmlog hms = (SOME hm. hm \<in># hms)"*)

definition error_handler :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "error_handler i \<equiv>let p_cur = the o partition_conf conf o current i o schedule;
                        ha = (\<lambda>l. hm_action(the (hm_conf_action conf (hme(ret_hmlog l)) (part_type (p_cur l))))) in

  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (syslog_get_mutex \<acute>hmlogs = 0)
              (\<acute>hmlogs :==\<^sub>s syslog_set_mutex \<acute>hmlogs (i+1)));;

  Call (Get_Error_Status, i);;

  \<acute>hmlogs :== syslog_set_mutex \<acute>hmlogs 0;;

  AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True 
    (IF\<^sub>s ha(\<acute>locals!i) = IGNORE THEN
         \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 1\<rparr>]
    FI;;\<^sub>s
    IF\<^sub>s ha(\<acute>locals!i) = SYS_COLD_RESET THEN
        \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := HM_MODULE_RESTART,
                                            in_p_mode := COLD_START\<rparr>]
    FI;;\<^sub>s
    IF\<^sub>s ha(\<acute>locals!i) = SYS_WARM_RESET THEN
        \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>in_r_mode := HM_MODULE_RESTART,
                                            in_p_mode := WARM_START\<rparr>]
    FI)"

definition get_error_status :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where
  "get_error_status i \<equiv>
  (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V True
    (IF\<^sub>s size (logs \<acute>hmlogs) = 0 THEN              
      \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_n := 0\<rparr>]
      ELSE
        \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>ret_hmlog := (SOME m. m \<in># (logs \<acute>hmlogs))\<rparr>];;\<^sub>s
        \<acute>hmlogs :==\<^sub>s \<acute>hmlogs\<lparr>logs := (logs \<acute>hmlogs) - {#ret_hmlog(\<acute>locals!i)#}\<rparr>;;\<^sub>s
        \<acute>locals :==\<^sub>s \<acute>locals[i:=(\<acute>locals!i)\<lparr>r_hmlog_aux := r_hmlog_aux (\<acute>locals!i) +
                                                           {#ret_hmlog (\<acute>locals!i)#},
                                            ret_n := 1\<rparr>]
     FI)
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
  ELSE \<acute>locals ! i :== (\<acute>locals ! i)\<lparr>ret_n := 0\<rparr> FI"

definition raise_app_error :: "nat \<Rightarrow> ('a vars_hm_scheme,(Evnt\<times>nat),Faults,Events) com" where 
  "raise_app_error i \<equiv> 
  IF i_proc (\<acute>locals!i) = ERROR_PROCESSES \<and> 
     exist_error_handler \<acute>hm_error THEN 
     
    (AWAIT\<^sub>\<down>\<^sub>E\<^sub>V (handler_mutex \<acute>hm_error = 0)
             (\<acute>hm_error :==\<^sub>s \<acute>hm_error\<lparr> handler_mutex:= i+1\<rparr>));;

    Call (Error_Handler, i);;

    \<acute>hm_error :== \<acute>hm_error\<lparr> handler_mutex:= 0\<rparr>
    
  FI
  "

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


lemma "i < procs conf \<Longrightarrow> (Get_Error_Status, i) \<in> dom HealthMonitoring.\<Gamma>"
 by (simp add: HM_get_body HoareCon.lookup_Some_in_dom)

lemma "i < Sys_Config.procs conf \<Longrightarrow> Sta UNIV (HealthMonitoring.Rely_part i)"
by(auto simp add: Sta_def Rely_part_def)[1]



end