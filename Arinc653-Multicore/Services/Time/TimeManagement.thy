theory TimeManagement
  imports "../ArincMultiCoreState"
begin

definition Rely_time
  where "Rely_time i x1 y1 \<equiv>
    length (locals_' x1) = length (locals_' y1) \<and>
    (locals_' x1)!i = (locals_' y1)!i \<and>
    (\<forall>j\<noteq>i. evnt ((locals_' x1)!j) = evnt ((locals_' y1)!j)) \<and>
    timer_' x1  = timer_' y1"

definition Guarantee_time
  where "Guarantee_time i x1 y1 \<equiv>
    length (locals_' x1) = length (locals_' y1) \<and>
    evnt ((locals_' x1)!i) = evnt ((locals_' y1)!i) \<and>
    (\<forall>j\<noteq>i. (locals_' x1)!j = (locals_' y1)!j) \<and>
    timer_' x1 = timer_' y1"

definition Guarantee_part
  where "Guarantee_part i \<equiv>
    {(x,y).
      (\<exists>x1 y1.
      x= Normal x1 \<and> y = Normal y1 \<and>
      (evnt ((locals_' x1) ! i) = Get_System_Time \<longrightarrow> Guarantee_time i x1 y1) \<and>
      (evnt ((locals_' x1) ! i) = Get_Partition_Time \<longrightarrow> Guarantee_time i x1 y1) \<and>
      (((evnt ((locals_' x1) ! i) \<noteq> Get_System_Time) \<and> (evnt ((locals_' x1) ! i) \<noteq> Get_Partition_Time)) \<longrightarrow> x1 = y1)
    )}"

definition Rely_part
  where "Rely_part i \<equiv>
    {(x,y).
      (\<exists>x1 y1.
      x = Normal x1 \<and> y = Normal y1 \<and>
      Rely_time i x1 y1 \<or> (x = y)
    )}"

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

lemma Guar_Imp_Rely:
  "i < n \<Longrightarrow>
   x < n \<Longrightarrow>
   x \<noteq> i \<Longrightarrow>
   procs conf = n \<Longrightarrow>
   (a, b) \<in> Guarantee_part x \<Longrightarrow> 
   (a, b) \<in> Rely_part i"
  unfolding Guarantee_part_def Rely_part_def
  apply simp
  by(metis Guar_Imp_Rely_systemtime Guar_Imp_Rely_exetime)

definition get_systime:: "nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com"
  where "get_systime i \<equiv>
        \<acute>locals :== \<acute>locals[i:= (\<acute>locals!i)\<lparr>ret_t:= \<acute>timer,
                                            ret_n:= 1\<rparr>]"

definition get_exetime:: "nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com"
  where "get_exetime i \<equiv>
         let cur_vcpu = (\<lambda>l. snd(snd((fst((schedule_order conf)!i))!(schedule l)))) in
        \<acute>locals :== \<acute>locals[i:= (\<acute>locals!i)\<lparr>ret_t:= (vcpu_get_acc \<acute>vcpus (cur_vcpu (\<acute>locals!i))) + \<acute>timer - (vcpu_get_sched \<acute>vcpus (cur_vcpu (\<acute>locals!i))),
                                            ret_n:= 1\<rparr>]"

primrec events:: "Evnt \<Rightarrow> nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com"
  where "events Get_System_Time m = (get_systime m)" |
        "events Get_Partition_Time m = (get_exetime m)"

definition execute_service:: "nat \<Rightarrow> (vars_vcpu,(Evnt\<times>nat),Faults,Events) com"
  where "execute_service i \<equiv>
         IF evnt ((\<acute>locals)!i) = Get_System_Time THEN Call (Get_System_Time,i)
            ELSE IF evnt ((\<acute>locals)!i) = Get_Partition_Time THEN Call (Get_Partition_Time,i)
            FI
         FI"

definition \<Gamma>:: "(Evnt\<times>nat) \<Rightarrow> ((vars_vcpu,(Evnt\<times>nat),Faults,Events) com) option"
  where "\<Gamma> \<equiv> (\<lambda>(s,m). if (m<procs conf) then Some (events s m) else None)"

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

definition estimate_exetime:: "nat \<Rightarrow> timer"
  where "estimate_exetime i \<equiv>
        let cur_vcpu = (\<lambda>l. snd(snd((fst((schedule_order conf)!i))!(schedule l)))) in
        ((vcpu_get_acc \<acute>vcpus (cur_vcpu (\<acute>locals!i))) +
        (fst(snd((fst((schedule_order conf)!i))!(schedule (\<acute>locals!i))))) - (vcpu_get_sched \<acute>vcpus (cur_vcpu (\<acute>locals!i))))"

end