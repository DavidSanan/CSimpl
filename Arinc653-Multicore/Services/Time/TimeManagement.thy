theory TimeManagement
  imports "../ArincMultiCoreState"
begin

definition Rely_time where
  "Rely_time i x1 y1 \<equiv>
    length (locals_' x1) = length (locals_' y1) \<and>
    (locals_' x1)!i = (locals_' y1)!i \<and>
    (\<forall>j\<noteq>i. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j)) \<and>
    vcpus_' x1 = vcpus_' y1 \<and>
    timer_' x1  = timer_' y1"

definition Guarantee_time where
  "Guarantee_time i x1 y1 \<equiv>
    length (locals_' x1) = length (locals_' y1) \<and>
    evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
    (\<forall>j\<noteq>i. (locals_' x1)!j = (locals_' y1)!j) \<and>
    vcpus_' x1 = vcpus_' y1 \<and>
    timer_' x1 = timer_' y1"

definition Guarantee_part where
  "Guarantee_part i \<equiv>
    {(x,y).
      (\<exists>x1 y1.
      x= Normal x1 \<and> y = Normal y1 \<and>
      Guarantee_time i x1 y1
    )}"

definition Rely_part where
  "Rely_part i \<equiv>
    {(x,y).
      (\<exists>x1 y1.
      x = Normal x1 \<and> y = Normal y1 \<and>
      Rely_time i x1 y1 \<or> (x = y)
    )}"
(*
lemma Guar_Imp_Rely_systemtime:
  "i < Sys_Config.procs conf \<Longrightarrow>
   x < Sys_Config.procs conf \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   n = Sys_Config.procs conf \<Longrightarrow>
   a = Normal x1 \<Longrightarrow>
   b = Normal y1 \<Longrightarrow>       
   Guarantee_time x x1 y1 \<Longrightarrow>
   x1 \<noteq> y1 \<Longrightarrow>
   evnt ((locals_' x1) ! x) = Get_System_Time \<Longrightarrow> 
   Rely_time i x1 y1"
  unfolding Guarantee_time_def Rely_time_def
  apply clarify
  by metis

lemma Guar_Imp_Rely_exetime:
  "i < Sys_Config.procs conf \<Longrightarrow>
   x < Sys_Config.procs conf \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   n = Sys_Config.procs conf \<Longrightarrow>
   a = Normal x1 \<Longrightarrow>
   b = Normal y1 \<Longrightarrow>       
   Guarantee_time x x1 y1 \<Longrightarrow>
   x1 \<noteq> y1 \<Longrightarrow>
   evnt ((locals_' x1) ! x) = Get_Partition_Time \<Longrightarrow> 
   Rely_time i x1 y1"
  unfolding Guarantee_time_def Rely_time_def
  apply clarify
  by metis
*)

lemma Guar_Imp_Rely:
  "i < n \<Longrightarrow>
   x < n \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   procs conf = n \<Longrightarrow>
   (a, b) \<in> Guarantee_part x \<Longrightarrow> 
   (a, b) \<in> Rely_part i"
  unfolding Guarantee_part_def Guarantee_time_def Rely_part_def Rely_time_def
  apply clarify
  apply simp
  by (metis (full_types))

definition get_systime:: "nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com" where
  "get_systime i \<equiv>
        \<acute>locals :== \<acute>locals[i:= (\<acute>locals!i)\<lparr>ret_t:= \<acute>timer,
                                            ret_n:= 1\<rparr>]"

definition get_exetime:: "nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com" where
  "get_exetime i \<equiv>
         let cur_vcpu = (\<lambda>l. snd(snd((fst((schedule_order conf)!i))!(schedule l)))) in
        \<acute>locals :== \<acute>locals[i:= (\<acute>locals!i)\<lparr>ret_t:= (vcpu_get_acc \<acute>vcpus (cur_vcpu (\<acute>locals!i))) + 
                                                    (\<acute>timer - (vcpu_get_sched \<acute>vcpus (cur_vcpu (\<acute>locals!i)))),
                                            ret_n:= 1\<rparr>]"

primrec events:: "Evnt \<Rightarrow> nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com" where
  "events Get_System_Time m = (get_systime m)" |
        "events Get_Partition_Time m = (get_exetime m)"

definition execute_service:: "nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com" where
  "execute_service i \<equiv>
         IF evnt ((\<acute>locals)!i) = Get_System_Time THEN Call (Get_System_Time,i)
            ELSE IF evnt ((\<acute>locals)!i) = Get_Partition_Time THEN Call (Get_Partition_Time,i)
            FI
         FI"

definition \<Gamma>:: "(Evnt\<times>nat) \<Rightarrow> ((vars_vcpu,(Evnt\<times>nat),Faults,Events) com) option" where
  "\<Gamma> \<equiv> (\<lambda>(s,m). if (m<procs conf) then Some (events s m) else None)"

named_theorems body

lemma body_get_systime[body]: "i < procs conf \<Longrightarrow>  \<Gamma> (Get_System_Time,i) = Some (get_systime i)"
  unfolding \<Gamma>_def by auto

lemma body_get_exetime[body]: "i < procs conf \<Longrightarrow>  \<Gamma> (Get_Partition_Time,i) = Some (get_exetime i)"
  unfolding \<Gamma>_def by auto

lemma reflexive_Guarantee_Part:
  "(Normal s, Normal s) \<in> Guarantee_part i"
  unfolding Guarantee_part_def Guarantee_time_def
  by auto

subsection {*property of exetime*}

lemma sta_pre_rely:
  "i < Sys_Config.procs conf \<Longrightarrow>
    LocalRG_HoareDef.Sta
     (\<lbrace>evnt (\<acute>locals ! i) = Get_Partition_Time\<rbrace> \<inter> \<lbrace>0 < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
      \<lbrace>\<forall>m<length (fst (schedule_order conf ! i)).
          \<forall>n<length (fst (schedule_order conf ! i)). m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))\<rbrace> \<inter>
      \<lbrace>schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
      \<lbrace>fst (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i))) \<le> core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)\<rbrace> \<inter>
      \<lbrace>Suc 0 < length (fst (schedule_order conf ! i)) \<and> schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
       core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i) < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (\<acute>locals ! i))))\<rbrace> \<inter>
      \<lbrace>core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i) < snd (schedule_order conf ! i)\<rbrace> \<inter>
      \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
      \<lbrace>vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))) \<le> \<acute>timer\<rbrace> \<inter>
      \<lbrace>\<acute>timer - vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))) =
       core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i) - fst (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))\<rbrace>)
     (Rely_part i)"
  unfolding Sta_def Rely_part_def Rely_time_def vcpu_get_sched_def Let_def
  apply clarify
  apply simp
  by (metis (no_types))

lemma sta_post_rely:
  "i < Sys_Config.procs conf \<Longrightarrow>
    LocalRG_HoareDef.Sta
     (\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
      \<lbrace>ret_t (\<acute>locals ! i) =
       vcpu_get_acc \<acute>vcpus (snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))) +
       (core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i) - fst (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i))))\<rbrace>)
     (Rely_part i)"
  unfolding Sta_def Rely_part_def Rely_time_def vcpu_get_acc_def Let_def
  apply clarify
  apply simp
  by (metis (no_types))

lemma modify_ret_n_guarantee:"i < Sys_Config.procs conf \<Longrightarrow>
    \<forall>s t. s \<in> \<lbrace>evnt (\<acute>locals ! i) = Get_Partition_Time\<rbrace> \<inter> \<lbrace>0 < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
               \<lbrace>\<forall>m<length (fst (schedule_order conf ! i)).
                   \<forall>n<length (fst (schedule_order conf ! i)).
                      m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! i) ! m)) < fst (snd (fst (schedule_order conf ! i) ! n))\<rbrace> \<inter>
               \<lbrace>schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i))\<rbrace> \<inter>
               \<lbrace>fst (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i))) \<le> core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i)\<rbrace> \<inter>
               \<lbrace>Suc 0 < length (fst (schedule_order conf ! i)) \<and> schedule (\<acute>locals ! i) < length (fst (schedule_order conf ! i)) - Suc 0 \<longrightarrow>
                core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i) < fst (snd (fst (schedule_order conf ! i) ! Suc (schedule (\<acute>locals ! i))))\<rbrace> \<inter>
               \<lbrace>core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i) < snd (schedule_order conf ! i)\<rbrace> \<inter>
               \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
               \<lbrace>vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))) \<le> \<acute>timer\<rbrace> \<inter>
               \<lbrace>\<acute>timer - vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))) =
                core_timer (\<acute>locals ! i) mod snd (schedule_order conf ! i) - fst (snd (fst (schedule_order conf ! i) ! schedule (\<acute>locals ! i)))\<rbrace> \<and>
          t = s
          \<lparr>locals_' := (locals_' s)
             [i := (locals_' s ! i)
                \<lparr>ret_t :=
                   vcpu_get_acc (vcpus_' s) (snd (snd (fst (schedule_order conf ! i) ! schedule (locals_' s ! i)))) +
                   (timer_' s - vcpu_get_sched (vcpus_' s) (snd (snd (fst (schedule_order conf ! i) ! schedule (locals_' s ! i))))),
                   ret_n := 1\<rparr>]\<rparr> \<longrightarrow>
          (Normal s, Normal t) \<in> Guarantee_part i" 
  unfolding Guarantee_part_def Guarantee_time_def vcpu_get_acc_def vcpu_get_sched_def Let_def
  apply clarify
  by simp

lemma exetime_consistency:
  "i < procs conf \<Longrightarrow>
   \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> get_exetime i sat
      [\<lbrace>evnt (\<acute>locals ! i) = Get_Partition_Time\<rbrace> \<inter>
      \<lbrace>length(fst((schedule_order conf)!i)) > 0\<rbrace> \<inter>
      \<lbrace>\<forall>m < length(fst((schedule_order conf)!i)). \<forall>n < length(fst((schedule_order conf)!i)).
        m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!i))!m)) < fst(snd((fst((schedule_order conf)!i))!n))\<rbrace> \<inter>
      \<lbrace>schedule (\<acute>locals!i) < length(fst((schedule_order conf)!i))\<rbrace> \<inter>
      \<lbrace>(core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i)) \<ge> fst(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i))))\<rbrace> \<inter>
      \<lbrace>(length(fst((schedule_order conf)!i)) > Suc 0 \<and> schedule (\<acute>locals ! i) < length(fst((schedule_order conf)!i)) - Suc 0)
        \<longrightarrow> (core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i)) < fst(snd((fst((schedule_order conf)!i))!(Suc (schedule (\<acute>locals!i)))))\<rbrace> \<inter>
      \<lbrace>(core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i)) < snd((schedule_order conf)!i)\<rbrace> \<inter>
      \<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter>
      \<lbrace>\<acute>timer \<ge> (vcpu_get_sched \<acute>vcpus (snd(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i))))))\<rbrace> \<inter>
      \<lbrace>\<acute>timer - (vcpu_get_sched \<acute>vcpus (snd(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i)))))) =
       ((core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i))) - (fst(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i)))))\<rbrace>,
      Rely_part i,
      Guarantee_part i,
      \<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter>
      \<lbrace>ret_t (\<acute>locals!i) = (vcpu_get_acc \<acute>vcpus (snd(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i)))))) +
                           (((core_timer (\<acute>locals!i)) mod (snd((schedule_order conf)!i))) - (fst(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i))))))\<rbrace>,UNIV]"
  unfolding get_exetime_def Let_def
  apply(rule Basic)
  using sta_pre_rely apply blast
  using sta_post_rely apply blast
  using modify_ret_n_guarantee  apply blast
  unfolding vcpu_get_acc_def vcpu_get_sched_def Let_def
  apply clarify
  by auto 

lemma call_get_exetime:
  "j < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                  (Get_Partition_Time,
                   j) sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                           \<lbrace>evnt (\<acute>locals ! j) = Get_Partition_Time \<and>
                            fst (schedule_order conf ! j) \<noteq> [] \<and>
                            (\<forall>m<length (fst (schedule_order conf ! j)).
                                \<forall>n<length (fst (schedule_order conf ! j)).
                                   m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! j) ! m)) < fst (snd (fst (schedule_order conf ! j) ! n))) \<and>
                            schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) \<and>
                            fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) \<le> core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) \<and>
                            (Suc 0 < length (fst (schedule_order conf ! j)) \<and> schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) - Suc 0 \<longrightarrow>
                             core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < fst (snd (fst (schedule_order conf ! j) ! Suc (schedule (\<acute>locals ! j))))) \<and>
                            core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < snd (schedule_order conf ! j) \<and>
                            vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j)))) \<le> \<acute>timer \<and>
                            \<acute>timer - vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j)))) =
                            core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) - fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j)))\<rbrace> \<inter>
                           - \<lbrace>evnt (\<acute>locals ! j) = Get_System_Time\<rbrace> \<inter>
                           \<lbrace>evnt (\<acute>locals ! j) =
                            Get_Partition_Time\<rbrace>, Rely_part
                                                  j, Guarantee_part
                                                      j, \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                                                         \<lbrace>evnt (\<acute>locals ! j) = Get_Partition_Time \<and>
                                                          ret_t (\<acute>locals ! j) =
                                                          vcpu_get_acc \<acute>vcpus (snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j)))) +
                                                          (core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) -
                                                           fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))))\<rbrace>,UNIV]"
  apply(rule Call)
     apply(auto simp add:Sta_def Rely_part_def Rely_time_def vcpu_get_sched_def Let_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(auto simp add:body)[2]
  unfolding get_exetime_def Let_def
  apply(rule Basic)
     apply(auto simp add:Sta_def Rely_part_def Rely_time_def vcpu_get_sched_def vcpu_get_acc_def Let_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_time_def vcpu_get_acc_def vcpu_get_sched_def Let_def)[1]
  apply clarify
  by simp

lemma call_get_exetime2:
  "i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                  (Get_Partition_Time,
                   i) sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter> - \<lbrace>evnt (\<acute>locals ! i) = Get_System_Time\<rbrace> \<inter>
                           \<lbrace>evnt (\<acute>locals ! i) = Get_Partition_Time\<rbrace>, Rely_part i, Guarantee_part i, \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace>,UNIV]"
  apply(rule Call)
     apply (auto simp add:Sta_def Rely_part_def Rely_time_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(auto simp add:body)[2]
  unfolding get_exetime_def Let_def
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_time_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_time_def)[1]
  by auto

lemma get_systime_correct:
  "j < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> get_systime
                  j sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) = Get_Partition_Time \<and>
                          fst (schedule_order conf ! j) \<noteq> [] \<and>
                          (\<forall>m<length (fst (schedule_order conf ! j)).
                              \<forall>n<length (fst (schedule_order conf ! j)).
                                 m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! j) ! m)) < fst (snd (fst (schedule_order conf ! j) ! n))) \<and>
                          schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) \<and>
                          fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) \<le> core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) \<and>
                          (Suc 0 < length (fst (schedule_order conf ! j)) \<and> schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) - Suc 0 \<longrightarrow>
                           core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < fst (snd (fst (schedule_order conf ! j) ! Suc (schedule (\<acute>locals ! j))))) \<and>
                          core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < snd (schedule_order conf ! j) \<and>
                          vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j)))) \<le> \<acute>timer \<and>
                          \<acute>timer - vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j)))) =
                          core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) - fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j)))\<rbrace> \<inter>
                         \<lbrace>evnt (\<acute>locals ! j) =
                          Get_System_Time\<rbrace>, Rely_part
                                             j, Guarantee_part
                                                 j, \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                                                    \<lbrace>evnt (\<acute>locals ! j) = Get_Partition_Time \<and>
                                                     ret_t (\<acute>locals ! j) =
                                                     vcpu_get_acc \<acute>vcpus (snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j)))) +
                                                     (core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) -
                                                      fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))))\<rbrace>,UNIV]"
  unfolding get_systime_def Let_def
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_time_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_time_def)[1]
  apply clarify
  by simp

lemma call_get_systime:
  "i < Sys_Config.procs conf \<Longrightarrow>
    \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> LanguageCon.com.Call
                  (Get_System_Time,
                   i) sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                           \<lbrace>evnt (\<acute>locals ! i) = Get_System_Time\<rbrace>, Rely_part i, Guarantee_part i, \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace>,UNIV]"
  apply(rule Call)
     apply (auto simp add:Sta_def Rely_part_def Rely_time_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(auto simp add:body)[2]
  unfolding get_systime_def
  apply(rule Basic)
     apply (auto simp add:Sta_def Rely_part_def Rely_time_def)[2]
   apply(auto simp add:Guarantee_part_def Guarantee_time_def)[1]
  by auto

lemma exetime_consistency_execute_service:
  "j < Sys_Config.procs conf \<Longrightarrow>
         i < Sys_Config.procs conf \<Longrightarrow>
         \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service
                       i sat [\<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                              \<lbrace>i = j \<longrightarrow>
                               evnt (\<acute>locals ! j) = Get_Partition_Time \<and>
                               fst (schedule_order conf ! j) \<noteq> [] \<and>
                               (\<forall>m<length (fst (schedule_order conf ! j)).
                                   \<forall>n<length (fst (schedule_order conf ! j)).
                                      m < n \<longrightarrow> fst (snd (fst (schedule_order conf ! j) ! m)) < fst (snd (fst (schedule_order conf ! j) ! n))) \<and>
                               schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) \<and>
                               fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))) \<le> core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) \<and>
                               (Suc 0 < length (fst (schedule_order conf ! j)) \<and> schedule (\<acute>locals ! j) < length (fst (schedule_order conf ! j)) - Suc 0 \<longrightarrow>
                                core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < fst (snd (fst (schedule_order conf ! j) ! Suc (schedule (\<acute>locals ! j))))) \<and>
                               core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) < snd (schedule_order conf ! j) \<and>
                               vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j)))) \<le> \<acute>timer \<and>
                               \<acute>timer - vcpu_get_sched \<acute>vcpus (snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j)))) =
                               core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) -
                               fst (snd (fst (schedule_order conf ! j) !
                                         schedule
                                          (\<acute>locals !
                                           j)))\<rbrace>, Rely_part
                                                   i, Guarantee_part
                                                       i, \<lbrace>Sys_Config.procs conf = length \<acute>locals\<rbrace> \<inter>
                                                          \<lbrace>i = j \<longrightarrow>
                                                           evnt (\<acute>locals ! j) = Get_Partition_Time \<and>
                                                           ret_t (\<acute>locals ! j) =
                                                           vcpu_get_acc \<acute>vcpus (snd (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j)))) +
                                                           (core_timer (\<acute>locals ! j) mod snd (schedule_order conf ! j) -
                                                            fst (snd (fst (schedule_order conf ! j) ! schedule (\<acute>locals ! j))))\<rbrace>,UNIV]"
  unfolding execute_service_def Let_def
  apply(cases "i = j")
   apply auto
   apply(rule If)
      apply(auto simp add:Sta_def Rely_part_def Rely_time_def vcpu_get_sched_def Let_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(rule Call)
       apply(auto simp add:Sta_def Rely_part_def Rely_time_def vcpu_get_sched_def Let_def)[1]
      apply(auto simp add:reflexive_Guarantee_Part)[1]
     apply(auto simp add: body)[2]
    apply(auto intro:conseqPrePost[OF get_systime_correct])[1]
   apply(rule If)
      apply(auto simp add:Sta_def Rely_part_def Rely_time_def vcpu_get_sched_def Let_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto intro:conseqPrePost[OF call_get_exetime])[1]
   apply(rule conseqPre)
    apply(rule Skip)
     apply(auto simp add:Sta_def Rely_part_def Rely_time_def vcpu_get_acc_def Let_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply auto[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_time_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(auto intro:call_get_systime)[1]
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_time_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(auto intro:call_get_exetime2)[1]
  apply(rule conseqPre)
   apply(rule Skip)
    apply(auto simp add:Sta_def Rely_part_def Rely_time_def)[1]
   apply(auto simp add:reflexive_Guarantee_Part)[1]
  by auto

lemma Sta_empty:
  "i < Sys_Config.procs conf \<Longrightarrow> \<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub> execute_service i sat [{}, Rely_part i, Guarantee_part i, {},UNIV]"
  unfolding execute_service_def Let_def
  apply(rule If)
     apply(auto simp add:Sta_def Rely_part_def Rely_time_def)[1]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_time_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
  unfolding get_systime_def Let_def
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_time_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply auto[1]
  apply(rule If)
     apply (auto simp add:Sta_def Rely_part_def Rely_time_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
   apply(rule Call)
      apply(auto simp add:Sta_def Rely_part_def Rely_time_def)[1]
     apply(auto simp add:reflexive_Guarantee_Part)[1]
    apply(auto simp add: body)[2]
  unfolding get_exetime_def Let_def
   apply(rule Basic)
      apply (auto simp add:Sta_def Rely_part_def Rely_time_def)[2]
    apply(auto simp add:reflexive_Guarantee_Part)[1]
  apply auto[1]
  apply(rule conseqPre)
   apply(rule Skip)
    apply (auto simp add:Sta_def Rely_part_def Rely_time_def)[1]
  by(auto simp add:reflexive_Guarantee_Part)

lemma exetime_consistency_parallel:
  "\<Gamma>,{} \<turnstile>\<^bsub>/{}\<^esub>
    (COBEGIN SCHEME [0 \<le> i < procs conf]
      (execute_service i,
      \<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter> \<lbrace>j < procs conf\<rbrace> \<inter>
      \<lbrace>(i = j) \<longrightarrow>
        evnt (\<acute>locals ! j) = Get_Partition_Time \<and>
        length(fst((schedule_order conf)!j)) > 0 \<and>
        (\<forall>m < length(fst((schedule_order conf)!j)). \<forall>n < length(fst((schedule_order conf)!j)).
          m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!j))!m)) < fst(snd((fst((schedule_order conf)!j))!n))) \<and>
        schedule (\<acute>locals!j) < length(fst((schedule_order conf)!j)) \<and>
        (core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j)) \<ge> fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))) \<and>
        ((length(fst((schedule_order conf)!j)) > Suc 0 \<and> schedule (\<acute>locals ! j) < length(fst((schedule_order conf)!j)) - Suc 0) \<longrightarrow>
          (core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j)) < fst(snd((fst((schedule_order conf)!j))!(Suc (schedule (\<acute>locals!j)))))) \<and>
        (core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j)) < snd((schedule_order conf)!j) \<and>
        \<acute>timer \<ge> (vcpu_get_sched \<acute>vcpus (snd(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))))) \<and>
        \<acute>timer - (vcpu_get_sched \<acute>vcpus (snd(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))))) =
          ((core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j))) - (fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))))\<rbrace>,
      Rely_part i,
      Guarantee_part i,
      \<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter> \<lbrace>j < procs conf\<rbrace> \<inter>
      \<lbrace>(i = j) \<longrightarrow>
        evnt (\<acute>locals ! j) = Get_Partition_Time \<and>
        ret_t (\<acute>locals!j) = (vcpu_get_acc \<acute>vcpus (snd(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))))) +
                            (((core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j))) - (fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j))))))\<rbrace>,UNIV)
    COEND)
    SAT [\<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter>
         \<lbrace>j < procs conf \<and>
          evnt (\<acute>locals ! j) = Get_Partition_Time \<and>
          length(fst((schedule_order conf)!j)) > 0 \<and>
          (\<forall>m < length(fst((schedule_order conf)!j)). \<forall>n < length(fst((schedule_order conf)!j)).
            m < n \<longrightarrow> fst(snd((fst((schedule_order conf)!j))!m)) < fst(snd((fst((schedule_order conf)!j))!n))) \<and>
          schedule (\<acute>locals!j) < length(fst((schedule_order conf)!j)) \<and>
          (core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j)) \<ge> fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))) \<and>
          ((length(fst((schedule_order conf)!j)) > Suc 0 \<and> schedule (\<acute>locals ! j) < length(fst((schedule_order conf)!j)) - Suc 0) \<longrightarrow>
            (core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j)) < fst(snd((fst((schedule_order conf)!j))!(Suc (schedule (\<acute>locals!j)))))) \<and>
          (core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j)) < snd((schedule_order conf)!j) \<and>
          \<acute>timer \<ge> (vcpu_get_sched \<acute>vcpus (snd(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))))) \<and>
          \<acute>timer - (vcpu_get_sched \<acute>vcpus (snd(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))))) =
          ((core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j))) - (fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))))\<rbrace>,
        Id, {(x,y). \<exists>x1 y1. x = Normal x1 \<and> y = Normal y1},
        \<lbrace>procs conf = length \<acute>locals\<rbrace> \<inter>
        \<lbrace>j < procs conf \<and>
         evnt (\<acute>locals ! j) = Get_Partition_Time \<and>
         ret_t (\<acute>locals!j) = (vcpu_get_acc \<acute>vcpus (snd(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j)))))) +
                             (((core_timer (\<acute>locals!j)) mod (snd((schedule_order conf)!j))) - (fst(snd((fst((schedule_order conf)!j))!(schedule (\<acute>locals!j))))))\<rbrace>,UNIV]"
  apply(subgoal_tac "procs conf > 0")
   apply(rule Parallel)
        apply(auto simp add:Id_def Rely_def Guar_def)[1]
         apply(simp add:Rely_part_def Rely_time_def)[1]
        apply(simp add:Guar_Imp_Rely)[1]
       apply(simp add:Guar_def)[1]
       apply(auto simp add:Guarantee_part_def Guarantee_time_def)[1]
      apply(auto simp add:Pre_def)[1]
     apply(auto simp add:Post_def)[1]
    apply(auto simp add:Abr_def)[1]
   apply(auto simp add:Pre_def Rely_def Com_def Guar_def Post_def Abr_def)[1]
    apply(auto intro:conseqPrePost[OF exetime_consistency_execute_service])[1]
  apply(auto intro:Sta_empty)
  by(auto intro:n_n)

end