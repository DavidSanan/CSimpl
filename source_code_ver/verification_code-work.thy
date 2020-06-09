theory verification_code
imports XtratuM_Verification.code   

begin

record Sys_Config = procs::nat
consts conf :: "Sys_Config"

context verification
begin
subsubsection {* System Configuration *}



definition Rely_CreateSamplingPort
  where "Rely_CreateSamplingPort s_t i  \<equiv> {x. fst x= snd x}"

abbreviation heap where "heap s \<equiv> hrs_mem (t_hrs_' (fst (fst s)))"

definition mem_pos_value_eq
  where "mem_pos_value_eq x y ptr \<equiv> ptr \<noteq> NULL \<longrightarrow> h_val (heap x) ptr = h_val (heap y) ptr"

definition guest_eq 
  where "guest_eq x y p \<equiv>
   mem_pos_value_eq x y p"

definition kThread_t_eq
  where "kThread_t_eq x y p \<equiv>
let ptr_g = (PTR(guest_C) (&(p \<rightarrow>[''g_C'']))) in
   (h_val (heap x) ptr_g) = (h_val (heap y) ptr_g) \<and>
   mem_pos_value_eq x y p
"

definition kThread_t_eq2
  where "kThread_t_eq2 x y p \<equiv>
   h_val (heap x) (PTR(guest_C ptr) &((snd (fst x))\<rightarrow>[''g_C'']))
"

definition schedData_eq 
  where "schedData_eq x y p \<equiv> 
  let ptr_kThread = (PTR(t_C ptr) (&(p \<rightarrow>[''kThread_C'']))) in
  mem_pos_value_eq x y p \<and>
  (ptr_kThread \<noteq> NULL \<longrightarrow> kThread_t_eq x y (h_val (heap x) ptr_kThread))
"

definition local_processor_mem_eq
  where 
"local_processor_mem_eq x y p \<equiv> 
let ptr_sched = (PTR(localProcessorSched_C) (&(p \<rightarrow>[''sched_C''])));
    ptr_schedTT = (PTR(t_C ptr) (&(ptr_sched \<rightarrow>[''schedThreadTab_C''])));
    ptr_fpuOw = (PTR(t_C ptr) (&(ptr_sched \<rightarrow>[''fpuOwner_C''])));
    ptr_ck = (PTR(t_C ptr) (&(ptr_sched \<rightarrow>[''cKThread_C''])));
    ptr_idle = (PTR(t_C ptr) (&(ptr_sched \<rightarrow>[''idleKThread_C''])));
    ptr_data = (PTR(schedData_C ptr) (&(ptr_sched \<rightarrow>[''data_C''])))
    in

  (ptr_schedTT \<noteq> NULL \<longrightarrow> kThread_t_eq x y (h_val (heap x) ptr_schedTT)) \<and>
  (ptr_fpuOw \<noteq> NULL \<longrightarrow> kThread_t_eq x y (h_val (heap x) ptr_fpuOw)) \<and>
  (ptr_ck \<noteq> NULL \<longrightarrow> kThread_t_eq x y (h_val (heap x) ptr_ck)) \<and>
  (ptr_idle \<noteq> NULL \<longrightarrow> kThread_t_eq x y (h_val (heap x) ptr_idle)) \<and>
  mem_pos_value_eq x y p"
 
definition local_processor_info_eq  
  where 
"local_processor_info_eq (t::('f::len) itself) x y p \<equiv> 
 let info = (\<lambda>i::'f word. PTR_COERCE(AnonStruct1'[4] \<rightarrow> AnonStruct1') p +\<^sub>p (sint i)) in
    \<forall>i<4. (info i \<noteq> NULL \<longrightarrow> 
            (mem_pos_value_eq x y (info i)) \<and> (local_processor_mem_eq x y (info i)))
  "


definition xmcCommChannels_eq
  where "xmcCommChannels_eq x y ptr l \<equiv>
let xmcChannel = (\<lambda>i. ptr +\<^sub>p (sint i)) in
   \<forall>i<l. mem_pos_value_eq x y (xmcChannel i)
"


definition xmcCommPorts_eq
  where "xmcCommPorts_eq x y ptr l \<equiv>
let xmcport = (\<lambda>i.  ptr +\<^sub>p (sint i)) in
   \<forall>i<l. mem_pos_value_eq x y (xmcport i)
"
definition partition_kthread_eq
  where "partition_kthread_eq  x y ptr \<equiv>
   let ptr_kThread_i = (\<lambda>i::32 word. PTR_COERCE(t_C[5] \<rightarrow> t_C) ptr +\<^sub>p (sint i)) in
   \<forall>i<5. (ptr_kThread_i i  \<noteq> NULL \<longrightarrow> kThread_t_eq x y (ptr_kThread_i i))
"                                         


definition partition_eq
  where "partition_eq x y ptr \<equiv>
  let ptr_xmcPartition = (PTR(xmcPartition_C) (&(ptr \<rightarrow>[''cfg_C''])));
      ptr_kThread = (PTR(t_C[5]) (&(ptr \<rightarrow>[''kThread_C'']))) in 
  mem_pos_value_eq x y ptr \<and> 
  (ptr_xmcPartition \<noteq> NULL \<longrightarrow> (h_val (heap x) ptr_xmcPartition) = (h_val (heap x) ptr_xmcPartition))  \<and>
  (ptr_xmcPartition \<noteq> NULL \<longrightarrow> partition_kthread_eq x y ptr_kThread)
"

definition partition_list_eq
  where "partition_list_eq x y ptr l \<equiv>
  let xmcport = (\<lambda>i. ptr +\<^sub>p (sint i)) in
  \<forall>i<l. partition_eq x y (xmcport i)
"

definition xmcStringTab_eq
  where "xmcStringTab_eq x y ptr l \<equiv>
  let xmcPart = (\<lambda>i::('f::len) word. ptr +\<^sub>p (sint i)) in
  \<forall>i<l. mem_pos_value_eq x y (xmcPart i)
"

definition Guarantee_CreateSamplingPort
  where "Guarantee_CreateSamplingPort s_t (i::('f::len) word)  \<equiv> 
 let info = (\<lambda>i::('f::len) word. PTR_COERCE(AnonStruct1'[4] \<rightarrow> AnonStruct1')
                                (PTR(AnonStruct1'[4]) (s_t ''localProcessorInfo'')) +\<^sub>p
                               (sint i)) in
  {(x,y). \<exists>nx ny. 
        (x = Normal nx \<and> y = Normal ny \<longrightarrow> 
          fst (fst nx) = fst (fst ny) \<and>
          snd nx = snd ny \<and> 
        local_processor_info_eq (TYPE (('f::len))) nx ny (PTR(AnonStruct1'[4]) (s_t ''localProcessorInfo''))) \<and>
        xmcCommChannels_eq nx ny xmcCommChannelTab (noCommChannels_C xmcTab)  \<and>
        xmcCommPorts_eq nx ny xmcCommPorts (noCommPorts_C xmcTab)  \<and>
        partition_list_eq nx ny partitionTab (noPartitions_C xmcTab)  \<and>
        xmcStringTab_eq nx ny xmcStringTab (stringTabLength_C xmcTab) \<and>
        (\<not>(x = Normal nx \<and> y = Normal ny) \<longrightarrow> x = y)}"

(* lemma clear_correct':
  " i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> CreateSamplingPort1_body  sat [Pre_QueCom_ch B adds rems ch_id \<inter>
                           \<lbrace>evnt (\<acute>locals ! i) =
                            Clear_Message_Q\<rbrace>, Rely_Send_ReceiveQ
                                              i, Guarantee_Send_Receive i, Pre_QueCom_ch B adds rems ch_id,UNIV]"*)
thm CreateSamplingPort_body_def
term \<Gamma>  
term AnonStruct1'
term schedData_C
term xmcTab
term xmcCommChannelTab
thm c_guard_def c_null_guard_def ptr_coerce_def

term noCommChannels_C

term "c_guard (PTR(AnonStruct1'[2]) (symbol_table ''localProcessorInfo''))"
definition pre::"(char list \<Rightarrow> 32 word) \<Rightarrow> 32 signed word \<Rightarrow> ((globals \<times> locals_myvars) \<times> locals_myvars list) set"
  where
"pre s_t i \<equiv> 
  {x. id_' (snd (fst x)) = i \<and> (\<forall>j<length (snd x). id_' ((snd x)!j) \<noteq> i) \<and>
      c_guard (PTR(AnonStruct1'[4]) (symbol_table ''localProcessorInfo''))       
  }

"
term "(PTR(AnonStruct1'[4]) (s_t ''localProcessorInfo''))"
term localProcessorSched_C
term t_hrs_' 

term "info_'"
term "typ_name_itself (TYPE ((AnonStruct1'[4]) ptr))"

thm field_lvalue_def field_offset_def field_offset_untyped_def typ_uinfo_t_def export_uinfo_def 
term xmcTab
term partitionTab
thm GetPartition_body_def c_guard_def

lemma clear_correct':
  " i < (4::32 signed word) \<Longrightarrow> 0 <=s i \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> CreateSamplingPort_body  sat [pre symbol_table i, Rely_CreateSamplingPort symbol_table i,
                                               Guarantee_CreateSamplingPort symbol_table i, UNIV,UNIV]"
  unfolding CreateSamplingPort_body_def
  apply (rule LocalRG_HoareDef.Catch)
  apply (auto  simp add: Sta_def Rely_CreateSamplingPort_def Guarantee_CreateSamplingPort_def)[2]
  apply blast

  sorry

(* definition CreateSamplingPort1_body
where "CreateSamplingPort1_body \<equiv>
TRY
  lvar_nondet_init (\<lambda>s. pid_' (snd s)) (\<lambda>f s. (fst s, pid_'_update f (snd s)));;
  \<acute>pid :== \<acute>id;;
  LanguageCon.com.Guard ArrayBounds \<lbrace>\<acute>pid <s 4\<rbrace>
   (LanguageCon.com.Guard ArrayBounds \<lbrace>0 <=s \<acute>pid\<rbrace>
     (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (PTR(AnonStruct1'[4]) (symbol_table ''localProcessorInfo''))\<rbrace>
       (\<acute>info :==
          PTR_COERCE(AnonStruct1'[4] \<rightarrow> AnonStruct1') (PTR(AnonStruct1'[4]) (symbol_table ''localProcessorInfo'')) +\<^sub>p
          sint \<acute>pid)));;
  lvar_nondet_init (\<lambda>s. partition_' (snd s)) (\<lambda>f s. (fst s, partition_'_update f (snd s)));;
  lvar_nondet_init (\<lambda>s. port_' (snd s)) (\<lambda>f s. (fst s, port_'_update f (snd s)));;
  lvar_nondet_init (\<lambda>s. flags___unsigned_' (snd s)) (\<lambda>f s. (fst s, flags___unsigned_'_update f (snd s)));;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>info\<rbrace>
   (\<acute>partition :== CALL GetPartitionCfg_'proc(h_val (hrs_mem \<acute>t_hrs)
                                               (PTR(t_C ptr)
                                                 &(PTR(localProcessorSched_C) &(\<acute>info\<rightarrow>[''sched_C''])\<rightarrow>[''cKThread_C'']))));;
  \<acute>ret__int :== CALL CheckGParam_'proc(PTR_COERCE(8 word \<rightarrow> unit) \<acute>portName,SCAST(32 signed \<rightarrow> 32) 0x10,
  SCAST(32 signed \<rightarrow> 32) 1,2);;
  IF \<acute>ret__int <s 0 THEN
    LanguageCon.com.Guard SignedArithmetic \<lbrace>- 2147483648 \<le> - sint 3 \<and> - sint 3 \<le> 2147483647\<rbrace>
     (creturn (\<lambda>f s. (fst s, global_exn_var_'_update f (snd s))) (\<lambda>f s. (fst s, ret__int_'_update f (snd s))) (\<lambda>s. - 3))
  FI;;
  IF \<acute>direction \<noteq> SCAST(32 signed \<rightarrow> 32) 2 \<and> \<acute>direction \<noteq> SCAST(32 signed \<rightarrow> 32) 1 THEN
    LanguageCon.com.Guard SignedArithmetic \<lbrace>- 2147483648 \<le> - sint 3 \<and> - sint 3 \<le> 2147483647\<rbrace>
     (creturn (\<lambda>f s. (fst s, global_exn_var_'_update f (snd s))) (\<lambda>f s. (fst s, ret__int_'_update f (snd s))) (\<lambda>s. - 3))
  FI;;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>partition\<rbrace>
   (\<acute>port :== UCAST(32 \<rightarrow> 32 signed) (h_val (hrs_mem \<acute>t_hrs) (PTR(32 word) &(\<acute>partition\<rightarrow>[''commPortsOffset_C'']))));;
  TRY
    LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>partition\<rbrace>
     (LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>partition\<rbrace>
       (WHILE SCAST(32 signed \<rightarrow> 32) \<acute>port
              < SCAST(32 signed \<rightarrow> 32) (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(\<acute>partition\<rightarrow>[''noPorts_C'']))) +
                h_val (hrs_mem \<acute>t_hrs) (PTR(32 word) &(\<acute>partition\<rightarrow>[''commPortsOffset_C''])) 
        DO
          LanguageCon.com.Guard C_Guard
           \<lbrace>c_guard
             (xmcStringTab +\<^sub>p
              uint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''nameOffset_C'']))))\<rbrace>
           (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
             (\<acute>ret__int :== CALL strncmp_'proc(\<acute>portName,
              xmcStringTab +\<^sub>p
              uint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''nameOffset_C'']))),
              SCAST(32 signed \<rightarrow> 32) 0x10)));;
          IF \<not> \<acute>ret__int \<noteq> 0 THEN
            cbreak (\<lambda>f s. (fst s, global_exn_var_'_update f (snd s)))
          FI;;
          LanguageCon.com.Guard SignedArithmetic \<lbrace>- 2147483648 \<le> sint \<acute>port + sint 1 \<and> sint \<acute>port + sint 1 \<le> 2147483647\<rbrace>
           (\<acute>port :== \<acute>port + 1);;
          LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>partition\<rbrace> (LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>partition\<rbrace> SKIP)
        OD))
  CATCH ccatchbrk (\<lambda>s. global_exn_var_' (snd s))
  END;;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>partition\<rbrace>
   (LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>partition\<rbrace>
     (IF SCAST(32 signed \<rightarrow> 32) (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(\<acute>partition\<rightarrow>[''noPorts_C'']))) +
         h_val (hrs_mem \<acute>t_hrs) (PTR(32 word) &(\<acute>partition\<rightarrow>[''commPortsOffset_C'']))
         \<le> SCAST(32 signed \<rightarrow> 32) \<acute>port THEN
        LanguageCon.com.Guard SignedArithmetic \<lbrace>- 2147483648 \<le> - sint 5 \<and> - sint 5 \<le> 2147483647\<rbrace>
         (creturn (\<lambda>f s. (fst s, global_exn_var_'_update f (snd s))) (\<lambda>f s. (fst s, ret__int_'_update f (snd s))) (\<lambda>s. - 5))
      FI));;
  IF noCommPorts_C xmcTab <=s \<acute>port THEN
    LanguageCon.com.Guard SignedArithmetic \<lbrace>- 2147483648 \<le> - sint 3 \<and> - sint 3 \<le> 2147483647\<rbrace>
     (creturn (\<lambda>f s. (fst s, global_exn_var_'_update f (snd s))) (\<lambda>f s. (fst s, ret__int_'_update f (snd s))) (\<lambda>s. - 3))
  FI;;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
   (IF h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''type_C''])) \<noteq> 0 THEN
      LanguageCon.com.Guard SignedArithmetic \<lbrace>- 2147483648 \<le> - sint 5 \<and> - sint 5 \<le> 2147483647\<rbrace>
       (creturn (\<lambda>f s. (fst s, global_exn_var_'_update f (snd s))) (\<lambda>f s. (fst s, ret__int_'_update f (snd s))) (\<lambda>s. - 5))
    FI);;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
   (IF \<acute>direction \<noteq>
       SCAST(32 signed \<rightarrow> 32)
        (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''direction_C'']))) THEN
      LanguageCon.com.Guard SignedArithmetic \<lbrace>- 2147483648 \<le> - sint 5 \<and> - sint 5 \<le> 2147483647\<rbrace>
       (creturn (\<lambda>f s. (fst s, global_exn_var_'_update f (snd s))) (\<lambda>f s. (fst s, ret__int_'_update f (snd s))) (\<lambda>s. - 5))
    FI);;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard (portTab +\<^sub>p sint \<acute>port)\<rbrace>
   (AWAIT h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(portTab +\<^sub>p sint \<acute>port\<rightarrow>[''spinLock_C''])) = 0
    \<acute>t_hrs :==\<^sub>s hrs_mem_update (heap_update (PTR(32 signed word) &(portTab +\<^sub>p sint \<acute>port\<rightarrow>[''spinLock_C''])) (\<acute>id + 1)));;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard (portTab +\<^sub>p sint \<acute>port)\<rbrace>
   (\<acute>flags___unsigned :== h_val (hrs_mem \<acute>t_hrs) (PTR(32 word) &(portTab +\<^sub>p sint \<acute>port\<rightarrow>[''flags_C''])));;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard (portTab +\<^sub>p sint \<acute>port)\<rbrace>
   (\<acute>t_hrs :== hrs_mem_update (heap_update (PTR(32 signed word) &(portTab +\<^sub>p sint \<acute>port\<rightarrow>[''spinLock_C''])) 0));;
  IF \<acute>flags___unsigned && SCAST(32 signed \<rightarrow> 32) 1 \<noteq> 0 THEN
    LanguageCon.com.Guard SignedArithmetic \<lbrace>- 2147483648 \<le> - sint 1 \<and> - sint 1 \<le> 2147483647\<rbrace>
     (creturn (\<lambda>f s. (fst s, global_exn_var_'_update f (snd s))) (\<lambda>f s. (fst s, ret__int_'_update f (snd s))) (\<lambda>s. - 1))
  FI;;
  LanguageCon.com.Guard SignedArithmetic \<lbrace>- 2147483648 \<le> - sint 1 \<and> - sint 1 \<le> 2147483647\<rbrace>
   (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
     (IF h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])) \<noteq> - 1 THEN
        LanguageCon.com.Guard C_Guard
         \<lbrace>c_guard
           (xmcCommChannelTab +\<^sub>p
            sint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C'']))))\<rbrace>
         (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
           (IF SCAST(32 signed \<rightarrow> 32)
                (h_val (hrs_mem \<acute>t_hrs)
                  (PTR(32 signed word)
                    &(PTR(AnonStruct2')
                       &(xmcCommChannelTab +\<^sub>p
                         sint
                          (h_val (hrs_mem \<acute>t_hrs)
                            (PTR(32 signed word)
                              &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''s_C''])\<rightarrow>[''maxLength_C'']))) \<noteq>
               \<acute>maxMsgSize THEN
              LanguageCon.com.Guard SignedArithmetic \<lbrace>- 2147483648 \<le> - sint 5 \<and> - sint 5 \<le> 2147483647\<rbrace>
               (creturn (\<lambda>f s. (fst s, global_exn_var_'_update f (snd s))) (\<lambda>f s. (fst s, ret__int_'_update f (snd s)))
                 (\<lambda>s. - 5))
            FI));;
        LanguageCon.com.Guard C_Guard
         \<lbrace>c_guard
           (xmcCommChannelTab +\<^sub>p
            sint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C'']))))\<rbrace>
         (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
           (IF UCAST(32 \<rightarrow> 64 signed)
                (h_val (hrs_mem \<acute>t_hrs)
                  (PTR(32 word)
                    &(PTR(AnonStruct2')
                       &(xmcCommChannelTab +\<^sub>p
                         sint
                          (h_val (hrs_mem \<acute>t_hrs)
                            (PTR(32 signed word)
                              &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''s_C''])\<rightarrow>[''refreshPeriod_C'']))) \<noteq>
               \<acute>refreshPeriod THEN
              LanguageCon.com.Guard SignedArithmetic \<lbrace>- 2147483648 \<le> - sint 5 \<and> - sint 5 \<le> 2147483647\<rbrace>
               (creturn (\<lambda>f s. (fst s, global_exn_var_'_update f (snd s))) (\<lambda>f s. (fst s, ret__int_'_update f (snd s)))
                 (\<lambda>s. - 5))
            FI));;
        IF \<acute>direction = SCAST(32 signed \<rightarrow> 32) 1 THEN
          LanguageCon.com.Guard C_Guard
           \<lbrace>c_guard
             (h_val (hrs_mem \<acute>t_hrs)
               (PTR(t_C ptr ptr)
                 &(channelTab +\<^sub>p
                   sint
                    (h_val (hrs_mem \<acute>t_hrs)
                      (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''receiverTab_C''])) +\<^sub>p
              sint
               (h_val (hrs_mem \<acute>t_hrs)
                 (PTR(32 signed word)
                   &(channelTab +\<^sub>p
                     sint
                      (h_val (hrs_mem \<acute>t_hrs)
                        (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''noReceivers_C'']))))\<rbrace>
           (LanguageCon.com.Guard C_Guard
             \<lbrace>c_guard
               (channelTab +\<^sub>p
                sint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C'']))))\<rbrace>
             (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
               (LanguageCon.com.Guard C_Guard
                 \<lbrace>c_guard
                   (channelTab +\<^sub>p
                    sint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C'']))))\<rbrace>
                 (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
                   (LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>info\<rbrace>
                     (\<acute>t_hrs :==
                        hrs_mem_update
                         (heap_update
                           (h_val (hrs_mem \<acute>t_hrs)
                             (PTR(t_C ptr ptr)
                               &(channelTab +\<^sub>p
                                 sint
                                  (h_val (hrs_mem \<acute>t_hrs)
                                    (PTR(32 signed word)
                                      &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''receiverTab_C''])) +\<^sub>p
                            sint
                             (h_val (hrs_mem \<acute>t_hrs)
                               (PTR(32 signed word)
                                 &(channelTab +\<^sub>p
                                   sint
                                    (h_val (hrs_mem \<acute>t_hrs)
                                      (PTR(32 signed word)
                                        &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''noReceivers_C'']))))
                           (h_val (hrs_mem \<acute>t_hrs)
                             (PTR(t_C ptr) &(PTR(localProcessorSched_C) &(\<acute>info\<rightarrow>[''sched_C''])\<rightarrow>[''cKThread_C'']))))))))));;
          LanguageCon.com.Guard C_Guard
           \<lbrace>c_guard
             (h_val (hrs_mem \<acute>t_hrs)
               (PTR(32 signed word ptr)
                 &(channelTab +\<^sub>p
                   sint
                    (h_val (hrs_mem \<acute>t_hrs)
                      (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''receiverPortTab_C''])) +\<^sub>p
              sint
               (h_val (hrs_mem \<acute>t_hrs)
                 (PTR(32 signed word)
                   &(channelTab +\<^sub>p
                     sint
                      (h_val (hrs_mem \<acute>t_hrs)
                        (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''noReceivers_C'']))))\<rbrace>
           (LanguageCon.com.Guard C_Guard
             \<lbrace>c_guard
               (channelTab +\<^sub>p
                sint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C'']))))\<rbrace>
             (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
               (LanguageCon.com.Guard C_Guard
                 \<lbrace>c_guard
                   (channelTab +\<^sub>p
                    sint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C'']))))\<rbrace>
                 (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
                   (\<acute>t_hrs :==
                      hrs_mem_update
                       (heap_update
                         (h_val (hrs_mem \<acute>t_hrs)
                           (PTR(32 signed word ptr)
                             &(channelTab +\<^sub>p
                               sint
                                (h_val (hrs_mem \<acute>t_hrs)
                                  (PTR(32 signed word)
                                    &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''receiverPortTab_C''])) +\<^sub>p
                          sint
                           (h_val (hrs_mem \<acute>t_hrs)
                             (PTR(32 signed word)
                               &(channelTab +\<^sub>p
                                 sint
                                  (h_val (hrs_mem \<acute>t_hrs)
                                    (PTR(32 signed word)
                                      &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''noReceivers_C'']))))
                         \<acute>port))))));;
          LanguageCon.com.Guard C_Guard
           \<lbrace>c_guard
             (channelTab +\<^sub>p
              sint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C'']))))\<rbrace>
           (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
             (LanguageCon.com.Guard SignedArithmetic
               \<lbrace>- 2147483648
                \<le> sint (h_val (hrs_mem \<acute>t_hrs)
                          (PTR(32 signed word)
                            &(channelTab +\<^sub>p
                              sint
                               (h_val (hrs_mem \<acute>t_hrs)
                                 (PTR(32 signed word)
                                   &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''noReceivers_C'']))) +
                   sint 1 \<and>
                sint
                 (h_val (hrs_mem \<acute>t_hrs)
                   (PTR(32 signed word)
                     &(channelTab +\<^sub>p
                       sint
                        (h_val (hrs_mem \<acute>t_hrs)
                          (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''noReceivers_C'']))) +
                sint 1
                \<le> 2147483647\<rbrace>
               (LanguageCon.com.Guard C_Guard
                 \<lbrace>c_guard
                   (channelTab +\<^sub>p
                    sint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C'']))))\<rbrace>
                 (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
                   (\<acute>t_hrs :==
                      hrs_mem_update
                       (heap_update
                         (PTR(32 signed word)
                           &(channelTab +\<^sub>p
                             sint
                              (h_val (hrs_mem \<acute>t_hrs)
                                (PTR(32 signed word)
                                  &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''noReceivers_C'']))
                         (h_val (hrs_mem \<acute>t_hrs)
                           (PTR(32 signed word)
                             &(channelTab +\<^sub>p
                               sint
                                (h_val (hrs_mem \<acute>t_hrs)
                                  (PTR(32 signed word)
                                    &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''noReceivers_C''])) +
                          1)))))))
        ELSE
          LanguageCon.com.Guard C_Guard
           \<lbrace>c_guard
             (channelTab +\<^sub>p
              sint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C'']))))\<rbrace>
           (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
             (LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>info\<rbrace>
               (\<acute>t_hrs :==
                  hrs_mem_update
                   (heap_update
                     (PTR(t_C ptr)
                       &(channelTab +\<^sub>p
                         sint
                          (h_val (hrs_mem \<acute>t_hrs)
                            (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''sender_C'']))
                     (h_val (hrs_mem \<acute>t_hrs)
                       (PTR(t_C ptr) &(PTR(localProcessorSched_C) &(\<acute>info\<rightarrow>[''sched_C''])\<rightarrow>[''cKThread_C''])))))));;
          LanguageCon.com.Guard C_Guard
           \<lbrace>c_guard
             (channelTab +\<^sub>p
              sint (h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C'']))))\<rbrace>
           (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (xmcCommPorts +\<^sub>p sint \<acute>port)\<rbrace>
             (\<acute>t_hrs :==
                hrs_mem_update
                 (heap_update
                   (PTR(32 signed word)
                     &(channelTab +\<^sub>p
                       sint
                        (h_val (hrs_mem \<acute>t_hrs)
                          (PTR(32 signed word) &(xmcCommPorts +\<^sub>p sint \<acute>port\<rightarrow>[''channelId_C''])))\<rightarrow>[''senderPort_C'']))
                   \<acute>port)))
        FI
      FI));;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard (portTab +\<^sub>p sint \<acute>port)\<rbrace>
   (AWAIT h_val (hrs_mem \<acute>t_hrs) (PTR(32 signed word) &(portTab +\<^sub>p sint \<acute>port\<rightarrow>[''spinLock_C''])) = 0
    \<acute>t_hrs :==\<^sub>s hrs_mem_update (heap_update (PTR(32 signed word) &(portTab +\<^sub>p sint \<acute>port\<rightarrow>[''spinLock_C''])) (\<acute>id + 1)));;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard (portTab +\<^sub>p sint \<acute>port)\<rbrace>
   (LanguageCon.com.Guard C_Guard \<lbrace>c_guard (portTab +\<^sub>p sint \<acute>port)\<rbrace>
     (\<acute>t_hrs :==
        hrs_mem_update
         (heap_update (PTR(32 word) &(portTab +\<^sub>p sint \<acute>port\<rightarrow>[''flags_C'']))
           (h_val (hrs_mem \<acute>t_hrs) (PTR(32 word) &(portTab +\<^sub>p sint \<acute>port\<rightarrow>[''flags_C''])) ||
            SCAST(32 signed \<rightarrow> 32) (1 || 0)))));;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>info\<rbrace>
   (\<acute>ret__ptr_to_struct_xmcPartition_C :== CALL GetPartitionCfg_'proc(h_val (hrs_mem \<acute>t_hrs)
         (PTR(t_C ptr) &(PTR(localProcessorSched_C) &(\<acute>info\<rightarrow>[''sched_C''])\<rightarrow>[''cKThread_C'']))));;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard (portTab +\<^sub>p sint \<acute>port)\<rbrace>
   (LanguageCon.com.Guard C_Guard \<lbrace>c_guard \<acute>ret__ptr_to_struct_xmcPartition_C\<rbrace>
     (\<acute>t_hrs :==
        hrs_mem_update
         (heap_update (PTR(32 word) &(portTab +\<^sub>p sint \<acute>port\<rightarrow>[''partitionId_C'']))
           (h_val (hrs_mem \<acute>t_hrs) (PTR(32 word) &(\<acute>ret__ptr_to_struct_xmcPartition_C\<rightarrow>[''pid_C'']))))));;
  LanguageCon.com.Guard C_Guard \<lbrace>c_guard (portTab +\<^sub>p sint \<acute>port)\<rbrace>
   (\<acute>t_hrs :== hrs_mem_update (heap_update (PTR(32 signed word) &(portTab +\<^sub>p sint \<acute>port\<rightarrow>[''spinLock_C''])) 0));;
  creturn (\<lambda>f s. (fst s, global_exn_var_'_update f (snd s))) (\<lambda>f s. (fst s, ret__int_'_update f (snd s)))
   (\<lambda>s. port_' (snd s));;
  LanguageCon.com.Guard DontReach {} SKIP
CATCH SKIP
END" *)

end
end