theory verification_code
imports XtratuM_Verification.code   

begin

record Sys_Config = procs::nat
consts conf :: "Sys_Config"

context verification
begin
subsubsection {* System Configuration *}

term \<Gamma>

definition Rely_CreateSamplingPort
  where "Rely_CreateSamplingPort \<equiv> {x. fst x= snd x}"

definition Guarantee_CreateSamplingPort
  where "Guarantee_CreateSamplingPort \<equiv> {x. fst x= snd x}"

(* lemma clear_correct':
  " i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> CreateSamplingPort1_body  sat [Pre_QueCom_ch B adds rems ch_id \<inter>
                           \<lbrace>evnt (\<acute>locals ! i) =
                            Clear_Message_Q\<rbrace>, Rely_Send_ReceiveQ
                                              i, Guarantee_Send_Receive i, Pre_QueCom_ch B adds rems ch_id,UNIV]"*)
thm CreateSamplingPort_body_def

lemma clear_correct':
  " i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> CreateSamplingPort_body  sat [UNIV, Rely_CreateSamplingPort,
                                               Guarantee_CreateSamplingPort, UNIV,UNIV]"
  unfolding CreateSamplingPort_body_def
  apply (rule LocalRG_HoareDef.Catch)
  apply (auto  simp add: Sta_def Rely_CreateSamplingPort_def Guarantee_CreateSamplingPort_def)[2]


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