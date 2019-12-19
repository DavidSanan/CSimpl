(*
A refinement based formal specification and information flow security proofs 
for ARINC 653 compliant separation kernels
created by Yongwang ZHAO
School of Computer Science and Engineering, Nanyang Technological University, Singapore
School of Computer Science and Engineering, Beihang University, China
zhaoyongwang@gmail.com, ywzhao@ntu.edu.sg, zhaoyw@buaa.edu.cn
*)

section {* Second-level specification and security proofs *}

theory SK_L2Spec
imports SK_SecurityModel SK_TopSpec

begin

subsection {* Definitions *}

subsubsection {* Data type, basic components, and state *}

type_synonym process_id = nat
datatype process_state =  DORMANT | READY | WAITING | SUSPEND | RUNNING

type_synonym proc_priority_type = nat

record Proc_State = state :: process_state
                    priority :: proc_priority_type
record StateR = State +
                procs :: "partition_id \<rightharpoonup> (process_id set)"
                cur_proc_part :: "partition_id \<rightharpoonup> process_id"
                proc_state :: "partition_id \<times> process_id \<rightharpoonup> Proc_State"

definition abstract_state :: "StateR \<Rightarrow> State" ("\<Up>_" [50]) 
  where "abstract_state r = \<lparr>current = current r,
                            partitions = partitions r,
                            comm = comm r,
                            part_ports = part_ports r
                           \<rparr>"

definition abstract_state_rev :: "StateR \<Rightarrow> State \<Rightarrow> StateR" ("_\<Down>_" [50])
  where "abstract_state_rev r' r = r'\<lparr>current := current r,
                            partitions := partitions r,
                            comm := comm r,
                            part_ports := part_ports r\<rparr>"
subsubsection {* Events *}

datatype Hypercall' = Create_Sampling_Port port_name
                     | Write_Sampling_Message port_id Message
                     | Read_Sampling_Message port_id
                     | Get_Sampling_Portid port_name
                     | Get_Sampling_Portstatus port_id
                     | Create_Queuing_Port port_name
                     | Send_Queuing_Message port_id Message
                     | Receive_Queuing_Message port_id
                     | Get_Queuing_Portid port_name
                     | Get_Queuing_Portstatus port_id
                     | Clear_Queuing_Port port_id
                     | Set_Partition_Mode partition_mode_type
                     | Get_Partition_Status
                     | Create_Process proc_priority_type
                     | Start_Process process_id
                     | Stop_Process process_id
                     | Resume_Process process_id
                     | Suspend_Process process_id
                     | Set_Priority process_id proc_priority_type
                     | Get_Process_Status process_id

datatype System_EventR = Schedule
                        | Transfer_Sampling_Message Channel_Type
                        | Transfer_Queuing_Message Channel_Type
                        | Schedule_Process

datatype EventR = hyperc' Hypercall' | sys' System_EventR 

subsubsection{* Event specification *}

definition create_sampling_portR :: "Sys_Config \<Rightarrow> StateR \<Rightarrow> port_name \<Rightarrow> (StateR \<times> port_id option)" where
  "create_sampling_portR sc s p \<equiv> let s'= (create_sampling_port sc (\<Up>s) p) in (s\<Down>(fst s'),snd s')"

definition write_sampling_messageR :: "StateR \<Rightarrow> port_id \<Rightarrow> Message \<Rightarrow> (StateR \<times> bool)" where
  "write_sampling_messageR s p m \<equiv> let s'= (write_sampling_message (\<Up>s) p m) in (s\<Down>(fst s'),snd s')"

definition read_sampling_messageR :: "StateR \<Rightarrow> port_id \<Rightarrow> (StateR \<times> Message option)" where
  "read_sampling_messageR s pid \<equiv> let s'= (read_sampling_message (\<Up>s) pid) in (s\<Down>(fst s'),snd s')"

definition get_sampling_port_idR :: "Sys_Config \<Rightarrow> StateR \<Rightarrow> port_name \<Rightarrow> (StateR \<times> port_id option)" where
  "get_sampling_port_idR sc s pname \<equiv> let s'= (get_sampling_port_id sc (\<Up>s) pname) in (s\<Down>(fst s'),snd s')"

definition get_sampling_port_statusR :: "Sys_Config \<Rightarrow> StateR \<Rightarrow> port_id \<Rightarrow> (StateR \<times> Port_Type option)" where
  "get_sampling_port_statusR sc s pid \<equiv> let s'= (get_sampling_port_status sc (\<Up>s) pid) in (s\<Down>(fst s'),snd s')"

definition create_queuing_portR :: "Sys_Config \<Rightarrow> StateR \<Rightarrow> port_name \<Rightarrow> (StateR \<times> port_id option)" where
  "create_queuing_portR sc s p \<equiv> let s'= (create_queuing_port sc (\<Up>s) p) in (s\<Down>(fst s'),snd s')"

definition send_queuing_message_maylostR :: "Sys_Config \<Rightarrow> StateR \<Rightarrow> port_id \<Rightarrow> Message \<Rightarrow> (StateR \<times> bool)" where
  "send_queuing_message_maylostR sc s p m \<equiv> 
        let s'= (send_queuing_message_maylost sc (\<Up>s) p m) in (s\<Down>(fst s'),snd s')"

definition receive_queuing_messageR :: "StateR \<Rightarrow> port_id \<Rightarrow> (StateR \<times> Message option)" where
  "receive_queuing_messageR s pid \<equiv> let s'= (receive_queuing_message (\<Up>s) pid) in (s\<Down>(fst s'),snd s')"

definition get_queuing_port_idR :: "Sys_Config \<Rightarrow> StateR \<Rightarrow> port_name \<Rightarrow> (StateR \<times> port_id option)" where
  "get_queuing_port_idR sc s pname \<equiv> let s'= (get_queuing_port_id sc (\<Up>s) pname) in (s\<Down>(fst s'),snd s')"

definition get_queuing_port_statusR :: "Sys_Config \<Rightarrow> StateR \<Rightarrow> port_id \<Rightarrow> (StateR \<times> Port_Type option)" where
  "get_queuing_port_statusR sc s pid \<equiv> let s'= (get_queuing_port_status sc (\<Up>s) pid) in (s\<Down>(fst s'),snd s')"

definition clear_queuing_portR :: "StateR \<Rightarrow> port_id \<Rightarrow> StateR" where
  "clear_queuing_portR s pid \<equiv> let s'= (clear_queuing_port (\<Up>s) pid) in (s\<Down>s')"

definition setRun2Ready :: "StateR \<Rightarrow> StateR" where
  "setRun2Ready s \<equiv> if is_a_partition sysconf (current s) \<and> cur_proc_part s (current s) \<noteq> None then
                      let prs = proc_state s;
                          cur = the ((cur_proc_part s) (current s));
                          stt = the (prs (current s, cur)) in
                       s\<lparr>cur_proc_part := ((cur_proc_part s)) (current s := None),proc_state := prs((current s, cur) := Some (stt\<lparr>state:=READY\<rparr>))\<rparr>
                     else s"

definition schedule_process :: "StateR \<Rightarrow> StateR set" where
  "schedule_process s \<equiv> if is_a_partition sysconf (current s) 
                            \<and> part_mode (the ((partitions s) (current s))) = NORMAL then
                          (let s' = setRun2Ready s;
                              readyprs = {p. p\<in>the (procs s' (current s')) \<and> 
                                 state (the (proc_state s' (current s',p))) = READY};
                              selp = SOME p. p\<in>{x. state (the (proc_state s' (current s',x))) = READY \<and>
                                                   (\<forall>y\<in>readyprs. priority (the (proc_state s' (current s',x))) \<ge>
                                                                priority (the (proc_state s' (current s',y))))};
                              st = the ((proc_state s') (current s', selp));
                              proc_st = proc_state s';
                              cur_pr = cur_proc_part s' in
                                  {s'\<lparr>proc_state := proc_st ((current s', selp) := Some (st\<lparr>state := RUNNING\<rparr>)),
                                     cur_proc_part := cur_pr(current s' := Some selp)\<rparr>})
                         else
                          {s}"

definition scheduleR :: "Sys_Config \<Rightarrow> StateR \<Rightarrow> StateR set" where
  "scheduleR sc s \<equiv> \<Union>s'\<in>schedule sc (\<Up>s). {s\<Down>s'}" 

definition get_partition_statusR :: "Sys_Config \<Rightarrow> StateR \<Rightarrow> (StateR \<times> (Partition_Conf option) \<times> (Partition_State_Type option))" where
  "get_partition_statusR sc s \<equiv> let s'= (get_partition_status sc (\<Up>s)) in (s\<Down>(fst s'),snd s')"

definition remove_partition_resources :: "StateR \<Rightarrow> partition_id \<Rightarrow> StateR" where
  "remove_partition_resources s part \<equiv> 
          let proc_state' = (\<lambda>(pt, p). if pt = part then None else (proc_state s) (pt,p));
              procs' = (procs s)(part := None) in
                s\<lparr>procs := procs', proc_state:=proc_state'\<rparr>" 

definition set_procs_to_normal :: "StateR \<Rightarrow> partition_id \<Rightarrow> StateR" where
  "set_procs_to_normal s part \<equiv> if is_a_partition sysconf part then
                                    let prs = proc_state s;
                                        proc_state' = (\<lambda>(pt, p). 
                                              (let pst = prs (pt,p) in
                                                if pt = part \<and> state (the pst) = WAITING 
                                                then Some ((the pst)\<lparr>state:=READY\<rparr>)
                                                else prs (pt,p))) in
                                     s\<lparr>proc_state := proc_state'\<rparr>
                                   else s"

definition set_partition_modeR :: "Sys_Config \<Rightarrow> StateR \<Rightarrow> partition_mode_type \<Rightarrow> StateR" where
  "set_partition_modeR sc s m \<equiv> 
      (if (partconf sc) (current s) \<noteq> None \<and> (partitions s) (current s) \<noteq> None \<and>
          \<not> (part_mode (the ((partitions s) (current s))) = COLD_START \<and> m = WARM_START) then
        let pts = partitions s;
            pstate = the (pts (current s));
            s' = (if m = NORMAL then 
                    set_procs_to_normal s (current s) 
                  else if part_mode (the ((partitions s) (current s))) = NORMAL then
                    remove_partition_resources s (current s) 
                  else s )
        in s'\<lparr>partitions := pts(current s' := Some (pstate\<lparr>part_mode := m\<rparr>))\<rparr>
      else
        s)"


definition transf_sampling_msgR :: "StateR \<Rightarrow> Channel_Type \<Rightarrow> StateR" where
  "transf_sampling_msgR s c \<equiv> 
          let s'= (transf_sampling_msg (\<Up>s) c) in (s\<Down>s')"

definition transf_queuing_msg_maylostR :: "Sys_Config \<Rightarrow> StateR \<Rightarrow> Channel_Type \<Rightarrow> StateR" where
  "transf_queuing_msg_maylostR sc s c \<equiv>
          let s'= (transf_queuing_msg_maylost sc (\<Up>s) c) in (s\<Down>s')"

definition create_process :: "StateR \<Rightarrow> proc_priority_type \<Rightarrow> (StateR \<times> process_id option)" where
  "create_process s pri \<equiv> if part_mode (the ((partitions s) (current s))) = WARM_START 
                            \<or> part_mode (the ((partitions s) (current s))) = COLD_START
                           then 
                            let pid = (SOME p. p \<notin> the ((procs s) (current s)));
                                procs' = (procs s) ((current s) := Some ((the ((procs s) (current s))) \<union> {pid}));
                                proc_state' = (proc_state s) ((current s,pid) := Some \<lparr>state = DORMANT, priority = pri\<rparr>) in
                            (s\<lparr>procs:=procs', proc_state:=proc_state'\<rparr>, Some pid)
                           else (s, None)"

definition set_process_priority :: "StateR \<Rightarrow> process_id \<Rightarrow> proc_priority_type \<Rightarrow> StateR" where
  "set_process_priority s p pri \<equiv> 
        if (proc_state s) (current s, p) \<noteq> None \<and> (state (the ((proc_state s) (current s, p)))) \<noteq> DORMANT then
            let st = state (the ((proc_state s) (current s, p)));
                proc_state' = (proc_state s) ((current s,p) := Some \<lparr>state = st, priority = pri\<rparr>) in
                s\<lparr>proc_state:=proc_state'\<rparr>
         else s"

definition start_process :: "StateR \<Rightarrow> process_id \<Rightarrow> StateR" where
  "start_process s p \<equiv> if p \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, p) \<noteq> None 
                        \<and> (state (the ((proc_state s) (current s, p)))) = DORMANT then
                          let st = (if part_mode (the ((partitions s) (current s))) = NORMAL
                                    then READY 
                                    else WAITING);
                              pst = (the ((proc_state s) (current s, p)));
                              proc_state' = (proc_state s) ((current s, p) := Some (pst \<lparr>state := st\<rparr>)) in
                                s\<lparr>proc_state:=proc_state'\<rparr>
                        else s"

definition stop_process :: "StateR \<Rightarrow> process_id \<Rightarrow> StateR" where 
  "stop_process s p \<equiv> if p \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, p) \<noteq> None 
                        \<and> (state (the ((proc_state s) (current s, p)))) \<noteq> DORMANT then
                         let pri = priority (the ((proc_state s) (current s, p)));
                             proc_state' = (proc_state s) ((current s, p) := Some \<lparr>state = DORMANT,priority = pri\<rparr>) in
                                s\<lparr>proc_state:=proc_state'\<rparr>
                       else s"

definition suspend_process :: "StateR \<Rightarrow> process_id \<Rightarrow> StateR" where 
  "suspend_process s p \<equiv> if p \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, p) \<noteq> None 
                           \<and> (state (the ((proc_state s) (current s, p)))) \<noteq> DORMANT
                           \<and> (state (the ((proc_state s) (current s, p)))) \<noteq> SUSPEND then
                           let pri = priority (the ((proc_state s) (current s, p)));
                             proc_state' = (proc_state s) ((current s, p) := Some \<lparr>state = SUSPEND,priority = pri\<rparr>) in
                                s\<lparr>proc_state:=proc_state'\<rparr>
                          else s"

definition resume_process :: "StateR \<Rightarrow> process_id \<Rightarrow> StateR" where 
  "resume_process s p \<equiv> if p \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, p) \<noteq> None 
                           \<and> (state (the ((proc_state s) (current s, p)))) = SUSPEND then
                           let pri = priority (the ((proc_state s) (current s, p)));
                               proc_state' = (proc_state s) ((current s, p) := Some \<lparr>state = READY,priority = pri\<rparr>) in
                                  s\<lparr>proc_state:=proc_state'\<rparr>
                          else s"

definition get_process_status :: "StateR \<Rightarrow> process_id \<Rightarrow> (StateR \<times> (Proc_State option))" where
  "get_process_status s p \<equiv> (s,(proc_state s) (current s, p))"

definition system_initR :: "Sys_Config \<Rightarrow> StateR"
  where "system_initR sc \<equiv> let s0 = system_init sc in 
                              \<lparr>current = current s0,
                                partitions = partitions s0,
                                comm = comm s0,
                                part_ports = part_ports s0,
                                procs = (\<lambda> x. None),
                                cur_proc_part = (\<lambda> x. None),
                                proc_state = (\<lambda> x. None)
                               \<rparr>"

subsection{* Instantiation and Its Proofs of Security Model  *}

axiomatization s0r where s0r_init: "s0r = system_initR sysconf"

primrec event_enabledR :: "StateR \<Rightarrow> EventR \<Rightarrow> bool"
    where event_enabledR_hc: "event_enabledR s (hyperc' h) = (is_a_partition sysconf (current s) 
                                        \<and> part_mode (the (partitions s (current s))) \<noteq> IDLE)" |
          event_enabledR_sys: "event_enabledR s (sys' h) =  (case h of Schedule \<Rightarrow> True |
                                                 Transfer_Sampling_Message c \<Rightarrow> (current s = transmitter sysconf) |
                                                 Transfer_Queuing_Message c \<Rightarrow> (current s = transmitter sysconf) |
                                                 Schedule_Process \<Rightarrow> (is_a_partition sysconf (current s) 
                                                              \<and> part_mode (the (partitions s (current s))) = NORMAL))" 


definition exec_eventR :: "EventR \<Rightarrow> (StateR \<times> StateR) set" where
  "exec_eventR e = {(s,s'). s'\<in> (if event_enabledR s e then (
      case e of hyperc' (Create_Sampling_Port pname) \<Rightarrow> {fst (create_sampling_portR sysconf s pname)} |
                hyperc' (Write_Sampling_Message p m) \<Rightarrow> {fst (write_sampling_messageR s p m)} |
                hyperc' (Read_Sampling_Message p) \<Rightarrow> {fst (read_sampling_messageR s p)} |
                hyperc' (Get_Sampling_Portid pname) \<Rightarrow> {fst (get_sampling_port_idR sysconf s pname)} |
                hyperc' (Get_Sampling_Portstatus p) \<Rightarrow> {fst (get_sampling_port_statusR sysconf s p)} |
                hyperc' (Create_Queuing_Port pname) \<Rightarrow> {fst (create_queuing_portR sysconf s pname)} |
                hyperc' (Send_Queuing_Message p m) \<Rightarrow> {fst (send_queuing_message_maylostR sysconf s p m)} |
                hyperc' (Receive_Queuing_Message p) \<Rightarrow> {fst (receive_queuing_messageR s p)} |
                hyperc' (Get_Queuing_Portid pname) \<Rightarrow> {fst (get_queuing_port_idR sysconf s pname)} |
                hyperc' (Get_Queuing_Portstatus p) \<Rightarrow> {fst (get_queuing_port_statusR sysconf s p)} |
                hyperc' (Clear_Queuing_Port p) \<Rightarrow> {clear_queuing_portR s p} |
                hyperc' (Set_Partition_Mode m) \<Rightarrow> {set_partition_modeR sysconf s m} |
                hyperc' (Get_Partition_Status) \<Rightarrow> {fst (get_partition_statusR sysconf s)} |
                hyperc' (Create_Process pri) \<Rightarrow> {fst (create_process s pri)} |
                hyperc' (Start_Process p) \<Rightarrow> {start_process s p} |
                hyperc' (Stop_Process p) \<Rightarrow> {stop_process s p} |
                hyperc' (Resume_Process p) \<Rightarrow> {resume_process s p} |
                hyperc' (Suspend_Process p) \<Rightarrow> {suspend_process s p} |
                hyperc' (Set_Priority p pri) \<Rightarrow> {set_process_priority s p pri} |
                hyperc' (Get_Process_Status p) \<Rightarrow> {fst (get_process_status s p)} |
                sys' Schedule \<Rightarrow> scheduleR sysconf s |
                sys' (Transfer_Sampling_Message c) \<Rightarrow> {transf_sampling_msgR s c} |
                sys' (Transfer_Queuing_Message c) \<Rightarrow> {transf_queuing_msg_maylostR sysconf s c} |
                sys' (Schedule_Process) \<Rightarrow> schedule_process s )
                    else {s})}"

definition eR :: "EventR \<Rightarrow> Event option" where
  "eR e \<equiv> 
      case e of hyperc' (Create_Sampling_Port pname) \<Rightarrow> Some (hyperc (Hypercall.Create_Sampling_Port pname)) |
                hyperc' (Write_Sampling_Message p m) \<Rightarrow> Some (hyperc (Hypercall.Write_Sampling_Message p m)) |
                hyperc' (Read_Sampling_Message p) \<Rightarrow> Some (hyperc (Hypercall.Read_Sampling_Message p)) |
                hyperc' (Get_Sampling_Portid pname) \<Rightarrow> Some (hyperc (Hypercall.Get_Sampling_Portid pname)) |
                hyperc' (Get_Sampling_Portstatus p) \<Rightarrow> Some (hyperc (Hypercall.Get_Sampling_Portstatus p)) |
                hyperc' (Create_Queuing_Port pname) \<Rightarrow> Some (hyperc (Hypercall.Create_Queuing_Port pname)) |
                hyperc' (Send_Queuing_Message p m) \<Rightarrow> Some (hyperc (Hypercall.Send_Queuing_Message p m)) |
                hyperc' (Receive_Queuing_Message p) \<Rightarrow> Some (hyperc (Hypercall.Receive_Queuing_Message p)) |
                hyperc' (Get_Queuing_Portid pname) \<Rightarrow> Some (hyperc (Hypercall.Get_Queuing_Portid pname)) |
                hyperc' (Get_Queuing_Portstatus p) \<Rightarrow> Some (hyperc (Hypercall.Get_Queuing_Portstatus p)) |
                hyperc' (Clear_Queuing_Port p) \<Rightarrow> Some (hyperc (Hypercall.Clear_Queuing_Port p)) |
                hyperc' (Set_Partition_Mode m) \<Rightarrow> Some (hyperc (Hypercall.Set_Partition_Mode m)) |
                hyperc' (Get_Partition_Status) \<Rightarrow> Some (hyperc (Hypercall.Get_Partition_Status)) |
                hyperc' (Create_Process pri) \<Rightarrow> None |
                hyperc' (Start_Process p) \<Rightarrow> None |
                hyperc' (Stop_Process p) \<Rightarrow> None |
                hyperc' (Resume_Process p) \<Rightarrow> None |
                hyperc' (Suspend_Process p) \<Rightarrow> None |
                hyperc' (Set_Priority p pri) \<Rightarrow> None |
                hyperc' (Get_Process_Status p) \<Rightarrow> None |
                sys' Schedule \<Rightarrow>  Some (sys (System_Event.Schedule)) |
                sys' (Transfer_Sampling_Message c) \<Rightarrow> Some (sys (System_Event.Transfer_Sampling_Message c)) |
                sys' (Transfer_Queuing_Message c) \<Rightarrow> Some (sys (System_Event.Transfer_Queuing_Message c)) |
                sys' (Schedule_Process) \<Rightarrow> None "

primrec domain_of_eventR :: "StateR \<Rightarrow> EventR \<Rightarrow> domain_id"
  where domain_of_eventR_hc: "domain_of_eventR s (hyperc' h) = current s" |
        domain_of_eventR_sys: "domain_of_eventR s (sys' h) =  (case h of Schedule \<Rightarrow> scheduler sysconf |
                                                 Transfer_Sampling_Message c \<Rightarrow> transmitter sysconf |
                                                 Transfer_Queuing_Message c \<Rightarrow> transmitter sysconf |
                                                 Schedule_Process \<Rightarrow> current s )" 

lemma domain_domainR : "eR e \<noteq> None \<Longrightarrow> domain_of_eventR s e = domain_of_event (\<Up>s) (the (eR e))"
  proof(induct e)
    case (hyperc' x) then show ?case
      proof(induct x)
        case (Create_Sampling_Port y) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Write_Sampling_Message x1 y) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Read_Sampling_Message y) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Get_Sampling_Portid y) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Get_Sampling_Portstatus y) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Create_Queuing_Port y) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Send_Queuing_Message x1 y1) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
         case (Receive_Queuing_Message x1) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Get_Queuing_Portid x1) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Get_Queuing_Portstatus x1) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Clear_Queuing_Port x1) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Set_Partition_Mode x1) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Get_Partition_Status) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Create_Process x1) show ?case using Create_Process.prems eR_def by auto
      next
        case (Start_Process x1) show ?case using Start_Process.prems eR_def by auto
      next
        case (Stop_Process x1) show ?case using Stop_Process.prems eR_def by auto
      next
        case (Resume_Process x1) show ?case using Resume_Process.prems eR_def by auto
      next
        case (Suspend_Process x1) show ?case using Suspend_Process.prems eR_def by auto
      next
        case (Set_Priority x1 y1) show ?case using Set_Priority.prems eR_def by auto
      next
        case (Get_Process_Status x1) show ?case using Get_Process_Status.prems eR_def by auto
      qed
  next
    case (sys' x) then show ?case 
      proof(induct x)
        case (Schedule) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Transfer_Sampling_Message x1) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Transfer_Queuing_Message x1) show ?case 
          using eR_def domain_of_eventR_def domain_of_event_def abstract_state_def by simp
      next
        case (Schedule_Process) show ?case using Schedule_Process.prems eR_def by auto
    qed
  qed
    
definition vpeq_part_procs :: "StateR \<Rightarrow> domain_id \<Rightarrow> StateR \<Rightarrow> bool" ("(_ \<sim>. _ .\<sim>\<^sub>\<Delta> _)")
  where "vpeq_part_procs s d t \<equiv> if is_a_partition sysconf d then 
                                      ((procs s) d = (procs t) d) \<and>
                                      (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p)) \<and>
                                      (cur_proc_part s) d = (cur_proc_part t) d 
                                  else True" 

lemma vpeq_part_procs_transitive_lemma : 
  "\<forall> s t r d. (vpeq_part_procs s d t) \<and> (vpeq_part_procs t d r) \<longrightarrow> (vpeq_part_procs s d r)"
  using vpeq_part_procs_def by auto
  
lemma vpeq_part_procs_symmetric_lemma : "\<forall> s t d. (vpeq_part_procs s d t) \<longrightarrow> (vpeq_part_procs t d s)"
  using vpeq_part_procs_def by auto

lemma vpeq_part_procs_reflexive_lemma : "\<forall> s d. (vpeq_part_procs s d s)"
  using vpeq_part_procs_def by auto

definition vpeqR :: "StateR \<Rightarrow> domain_id \<Rightarrow> StateR \<Rightarrow> bool" ("(_ \<sim>. _ .\<sim> _)")
  where "vpeqR s d t \<equiv>  ((\<Up>s) \<sim>d\<sim> (\<Up>t)) \<and> (s\<sim>.d.\<sim>\<^sub>\<Delta>t)"

lemma vpeqR_transitive_lemma : "\<forall> s t r d. (vpeqR s d t) \<and> (vpeqR t d r) \<longrightarrow> (vpeqR s d r)"
    apply(clarsimp simp:vpeqR_def)
    using vpeq1_transitive_lemma vpeq_part_procs_transitive_lemma by blast

lemma vpeqR_symmetric_lemma : "\<forall> s t d. (vpeqR s d t) \<longrightarrow> (vpeqR t d s)"
  apply(clarsimp simp:vpeqR_def)
  using vpeq1_symmetric_lemma vpeq_part_procs_symmetric_lemma by blast

lemma vpeqR_reflexive_lemma : "\<forall> s d. (vpeqR s d s)"
  apply(clarsimp simp:vpeqR_def)
  using vpeq1_reflexive_lemma vpeq_part_procs_reflexive_lemma by blast

lemma vpeqR_vpeq1 : "vpeqR s d t \<Longrightarrow> vpeq1 (\<Up>s) d (\<Up>t)"
  by (simp add: vpeqR_def)

lemma sched_currentR_lemma : "\<forall>s t a. vpeqR s (scheduler sysconf) t \<longrightarrow> (domain_of_eventR s a) = (domain_of_eventR t a)"
  using vpeqR_def vpeq1_def abstract_state_def vpeq_sched_def domain_of_eventR_def
  by (metis (no_types, lifting) EventR.exhaust State.select_convs(1) domain_of_eventR.simps) 

lemma scheproc_hasnexts: "schedule_process s \<noteq> {}"
  apply(case_tac "is_a_partition sysconf (current s) \<and> part_mode (the ((partitions s) (current s))) = NORMAL")
  prefer 2
  apply(clarsimp simp:schedule_process_def)
  proof -
    assume a0: "is_a_partition sysconf (current s) \<and> part_mode (the ((partitions s) (current s))) = NORMAL"
    let ?s' = "setRun2Ready s"
    let ?readyprs = "{p. p\<in>the (procs ?s' (current ?s')) \<and> 
                            state (the (proc_state ?s' (current ?s',p))) = READY}"
    let ?selp = "SOME p. p\<in>{x. state (the (proc_state ?s' (current ?s',x))) = READY \<and>
                                                   (\<forall>y\<in>?readyprs. priority (the (proc_state ?s' (current ?s',x))) \<ge>
                                                                priority (the (proc_state ?s' (current ?s',y))))}"
    let ?st = "the ((proc_state ?s') (current ?s', ?selp))"
    let ?proc_st = "proc_state ?s'"
    let ?cur_pr = "cur_proc_part ?s'"
    from a0 have "schedule_process s = {?s'\<lparr>proc_state := ?proc_st ((current ?s', ?selp) := Some (?st\<lparr>state := RUNNING\<rparr>)),
                                     cur_proc_part := ?cur_pr(current ?s' := Some ?selp)\<rparr>}"
      using schedule_process_def [of s] by smt
    then show "schedule_process s \<noteq> {}" by auto
  qed
    
lemma reachable_l2: "\<forall>s a. (SM.reachable0 s0r exec_eventR) s \<longrightarrow> (\<exists>s'. (s, s') \<in> exec_eventR a)"
  proof -
  {
    fix s a
    assume p0: "(SM.reachable0 s0r exec_eventR) s"
    have "\<exists>s'. (s, s') \<in> exec_eventR a"
      proof(induct a)
        case (hyperc' x) show ?case 
          proof(induct x)
            case (Create_Sampling_Port y) show ?case by (simp add:exec_eventR_def)
            case (Write_Sampling_Message x y) show ?case by (simp add:exec_eventR_def)
            case (Read_Sampling_Message x) show ?case by (simp add:exec_eventR_def)
            case (Get_Sampling_Portid x) show ?case by (simp add:exec_eventR_def)
            case (Get_Sampling_Portstatus x) show ?case by (simp add:exec_eventR_def)
            case (Create_Queuing_Port x) show ?case by (simp add:exec_eventR_def)
            case (Send_Queuing_Message x y) show ?case by (simp add:exec_eventR_def)
            case (Receive_Queuing_Message x) show ?case by (simp add:exec_eventR_def)
            case (Get_Queuing_Portid x) show ?case by (simp add:exec_eventR_def)
            case (Get_Queuing_Portstatus x) show ?case by (simp add:exec_eventR_def)
            case (Clear_Queuing_Port x) show ?case by (simp add:exec_eventR_def)
            case (Set_Partition_Mode x) show ?case by (simp add:exec_eventR_def)
            case (Get_Partition_Status) show ?case by (simp add:exec_eventR_def)
            case (Create_Process x) show ?case by (simp add:exec_eventR_def)
            case (Start_Process x) show ?case by (simp add:exec_eventR_def)
            case (Stop_Process x) show ?case by (simp add:exec_eventR_def)
            case (Resume_Process x) show ?case by (simp add:exec_eventR_def)
            case (Suspend_Process x) show ?case by (simp add:exec_eventR_def)
            case (Set_Priority x1a x2) show ?case by (simp add:exec_eventR_def)
            case (Get_Process_Status x) show ?case by (simp add:exec_eventR_def)
          qed
        next
        case (sys' x) then show ?case
          proof(induct x)
            case (Schedule) show ?case using exec_eventR_def scheduleR_def schedule_def by simp
            case (Transfer_Sampling_Message c) show ?case by (simp add:exec_eventR_def)
            case (Transfer_Queuing_Message c) show ?case by (simp add:exec_eventR_def)
            case (Schedule_Process) show ?case using exec_eventR_def scheproc_hasnexts by fastforce
          qed
      qed        
  }
  then show ?thesis by auto
  qed


interpretation SM_enabled 
    s0r exec_eventR domain_of_eventR "scheduler sysconf" vpeqR interference1
  using vpeqR_transitive_lemma vpeqR_symmetric_lemma vpeqR_reflexive_lemma sched_currentR_lemma
        schedeler_intf_all_help no_intf_sched_help reachable_l2
        SM.intro[of vpeqR "scheduler sysconf" domain_of_eventR interference1]
        SM_enabled_axioms.intro [of s0r exec_eventR]
        SM_enabled.intro[of domain_of_eventR "scheduler sysconf" vpeqR interference1 s0r exec_eventR] by blast

subsection{* unwinding conditions on new state variables *}
  definition weak_step_consistent_new :: "bool" where
    "weak_step_consistent_new \<equiv> \<forall>a d s t. reachable0 s \<and> reachable0 t \<longrightarrow> (s \<sim>. d .\<sim> t) \<and> (s \<sim>. (scheduler sysconf) .\<sim> t) \<and> 
                            ((domain_of_eventR s a) \<leadsto> d) \<and> (s \<sim>. (domain_of_eventR s a) .\<sim> t) \<longrightarrow>
                            (\<forall> s' t'. (s,s') \<in> exec_eventR a \<and> (t,t') \<in> exec_eventR a \<longrightarrow> (s' \<sim>.d.\<sim>\<^sub>\<Delta> t'))"

  definition local_respect_new :: "bool" where
    "local_respect_new \<equiv> \<forall> a d s s'. reachable0 s \<longrightarrow> ((domain_of_eventR s a) \<setminus>\<leadsto> d) \<and> (s,s')\<in>exec_eventR a 
                                    \<longrightarrow> (s \<sim>. d .\<sim>\<^sub>\<Delta> s')"

  definition weak_step_consistent_new_e :: "EventR \<Rightarrow> bool" where
    "weak_step_consistent_new_e a \<equiv> \<forall>d s t. reachable0 s \<and> reachable0 t \<longrightarrow> (s \<sim>. d .\<sim> t) \<and> (s \<sim>. (scheduler sysconf) .\<sim> t) \<and> 
                            ((domain_of_eventR s a) \<leadsto> d) \<and> (s \<sim>. (domain_of_eventR s a) .\<sim> t) \<longrightarrow>
                            (\<forall> s' t'. (s,s') \<in> exec_eventR a \<and> (t,t') \<in> exec_eventR a \<longrightarrow> (s' \<sim>.d.\<sim>\<^sub>\<Delta> t'))"

  definition local_respect_new_e :: "EventR \<Rightarrow> bool" where
    "local_respect_new_e a \<equiv> \<forall>d s s'. reachable0 s \<longrightarrow> ((domain_of_eventR s a) \<setminus>\<leadsto> d) \<and> (s,s')\<in>exec_eventR a 
                                    \<longrightarrow> (s \<sim>. d .\<sim>\<^sub>\<Delta> s')"

  lemma weak_step_consistent_new_all_evt : "weak_step_consistent_new = (\<forall>a. weak_step_consistent_new_e a)"
    by (simp add:weak_step_consistent_new_def weak_step_consistent_new_e_def)

  lemma local_respect_new_all_evt : "local_respect_new = (\<forall>a. local_respect_new_e a)"
    by (simp add:local_respect_new_def local_respect_new_e_def)

subsection{* proofs of refinement *}

subsubsection{* refinement of existing events at upper level *}

  lemma create_sampling_port_ref_lemma: "\<forall>s. fst (create_sampling_port sc (\<Up>s) p) = \<Up>(fst (create_sampling_portR sc s p))"
    using create_sampling_portR_def abstract_state_def abstract_state_rev_def create_sampling_port_def
    by (smt State.cases State.select_convs(1) State.select_convs(2) State.select_convs(3) 
      State.select_convs(4) State.surjective State.update_convs(1) State.update_convs(2) 
      State.update_convs(3) State.update_convs(4) fstI) 

  lemma write_sampling_message_ref_lemma: "\<forall>s. fst (write_sampling_message (\<Up>s) p m) = \<Up>(fst (write_sampling_messageR s p m))"
    using write_sampling_messageR_def abstract_state_def abstract_state_rev_def 
      write_sampling_message_def by simp
  
  lemma read_sampling_message_ref_lemma: "\<forall>s. fst (read_sampling_message (\<Up>s) p) = \<Up>(fst (read_sampling_messageR s p))"
    using read_sampling_messageR_def abstract_state_def abstract_state_rev_def 
      read_sampling_message_def by simp

  lemma get_sampling_port_id_ref_lemma: "\<forall>s. fst (get_sampling_port_id sc (\<Up>s) p) = \<Up>(fst (get_sampling_port_idR sc s p))"
    using get_sampling_port_idR_def abstract_state_def abstract_state_rev_def 
      get_sampling_port_id_def by simp

  lemma get_sampling_port_status_ref_lemma: "\<forall>s. fst (get_sampling_port_status sc (\<Up>s) p) = \<Up>(fst (get_sampling_port_statusR sc s p))"
    using get_sampling_port_statusR_def abstract_state_def abstract_state_rev_def 
      get_sampling_port_status_def by simp
  
  lemma create_queuing_port_ref_lemma: "\<forall>s. fst (create_queuing_port sc (\<Up>s) p) = \<Up>(fst (create_queuing_portR sc s p))"
    using create_queuing_portR_def abstract_state_def abstract_state_rev_def create_queuing_port_def
      by (smt State.select_convs(1) State.select_convs(2) State.select_convs(3) 
          State.select_convs(4) State.surjective State.update_convs(1) State.update_convs(2) 
          State.update_convs(3) State.update_convs(4) fst_conv old.unit.exhaust) 

  lemma send_queuing_message_maylost_ref_lemma: 
    "\<forall>s. fst (send_queuing_message_maylost sc (\<Up>s) p m) = \<Up>(fst (send_queuing_message_maylostR sc s p m))"
    using send_queuing_message_maylostR_def abstract_state_def abstract_state_rev_def 
      send_queuing_message_maylost_def by simp 

  lemma receive_queuing_message_ref_lemma: 
    "\<forall>s. fst (receive_queuing_message (\<Up>s) p) = \<Up>(fst (receive_queuing_messageR s p))"
      using receive_queuing_messageR_def abstract_state_def abstract_state_rev_def receive_queuing_message_def
        by (smt Pair_inject State.ext_inject State.surjective State.update_convs(1) 
            State.update_convs(2) State.update_convs(3) State.update_convs(4) 
            old.unit.exhaust prod.exhaust_sel)

  lemma get_queuing_port_id_ref_lemma: 
    "\<forall>s. fst (get_queuing_port_id sc (\<Up>s) p) = \<Up>(fst (get_queuing_port_idR sc s p))"
      using get_queuing_port_idR_def abstract_state_def abstract_state_rev_def 
        get_queuing_port_id_def by simp

  lemma get_queuing_port_status_ref_lemma: 
    "\<forall>s. fst (get_queuing_port_status sc (\<Up>s) p) = \<Up>(fst (get_queuing_port_statusR sc s p))"
      using get_queuing_port_statusR_def abstract_state_def abstract_state_rev_def 
        get_queuing_port_status_def by simp

  lemma clear_queuing_port_ref_lemma: 
    "\<forall>s. clear_queuing_port (\<Up>s) p = \<Up>(clear_queuing_portR s p)"
      using clear_queuing_portR_def abstract_state_def abstract_state_rev_def clear_queuing_port_def
      using State.ext_inject State.surjective State.update_convs(1) State.update_convs(2) 
        State.update_convs(3) State.update_convs(4) by fastforce 

  lemma schedule_ref_lemma: "\<forall>s s'. (s' \<in> scheduleR sc s) \<longrightarrow> (\<Up>s') \<in> (schedule sc (\<Up>s))"
    using scheduleR_def abstract_state_def abstract_state_rev_def schedule_def by simp

  lemma get_partition_status_ref_lemma: 
    "\<forall>s. fst (get_partition_status sc (\<Up>s)) = \<Up>(fst (get_partition_statusR sc s))"
        using get_partition_statusR_def abstract_state_def abstract_state_rev_def get_partition_status_def by simp

  lemma set_partition_mode_ref_lemma: "\<forall>s. set_partition_mode sc (\<Up>s) m = \<Up>(set_partition_modeR sc s m)"
    proof -
    {
      fix s
      let ?s' = "set_partition_modeR sc s m"
      let ?us' = "\<Up>(?s')"
      let ?t = "\<Up>s"
      let ?t' = "set_partition_mode sc ?t m"
      have a0: "current ?t' = current ?us'" 
        using set_partition_modeR_def abstract_state_def abstract_state_rev_def set_partition_mode_def 
              set_procs_to_normal_def remove_partition_resources_def
           by (smt State.select_convs(1) State.update_convs(2) StateR.surjective 
              StateR.update_convs(1) StateR.update_convs(3)) 
      moreover
      have "partitions ?t' = partitions ?us'"
        proof -
          have b0: "partitions s = partitions ?t \<and> current s = current ?t"
            using abstract_state_def by simp
          {
            fix p
            have "partitions ?t' p = partitions ?us' p"
              proof(cases "(partconf sc) (current s) \<noteq> None \<and> (partitions s) (current s) \<noteq> None \<and>
                    \<not> (part_mode (the ((partitions s) (current s))) = COLD_START \<and> m = WARM_START)")
                assume c0: "(partconf sc) (current s) \<noteq> None \<and> (partitions s) (current s) \<noteq> None \<and>
                    \<not> (part_mode (the ((partitions s) (current s))) = COLD_START \<and> m = WARM_START)"
                with b0 have c1: "(partconf sc) (current ?t) \<noteq> None \<and> (partitions ?t) (current ?t) \<noteq> None \<and>
                    \<not> (part_mode (the ((partitions ?t) (current ?t))) = COLD_START \<and> m = WARM_START)"
                  by simp
                show ?thesis 
                  proof(cases "current ?t = p")
                    assume d0: "current ?t = p"
                    with c1 have "partitions ?t' p = Some ((the (partitions ?t p)) \<lparr>part_mode := m\<rparr>)" 
                      using set_partition_mode_def [of sc ?t m] State.ext_inject State.surjective 
                        State.update_convs(2) fun_upd_apply by auto 
                    moreover
                    from b0 c0 d0 have "partitions ?s' p = Some ((the (partitions s p)) \<lparr>part_mode := m\<rparr>)"
                      using set_partition_modeR_def [of sc s m] State.ext_inject State.update_convs(2) 
                        StateR.surjective StateR.update_convs(1) StateR.update_convs(3) fun_upd_eqD 
                        fun_upd_triv remove_partition_resources_def set_procs_to_normal_def by force 
                    ultimately show ?thesis by (simp add: abstract_state_def) 
                  next
                    assume d0: "current ?t \<noteq> p"
                    with c1 have "partitions ?t' p = partitions ?t p" 
                      using set_partition_mode_def [of sc ?t m] State.ext_inject State.surjective 
                        State.update_convs(2) fun_upd_apply by auto 
                    moreover
                    from b0 c0 d0 have "partitions ?s' p = partitions s p"
                      using set_partition_modeR_def [of sc s m] State.ext_inject State.update_convs(2) 
                        StateR.surjective StateR.update_convs(1) StateR.update_convs(3) fun_upd_eqD 
                        fun_upd_triv remove_partition_resources_def set_procs_to_normal_def by force 
                    ultimately show ?thesis by (simp add: abstract_state_def) 
                  qed
              next
                assume c0: "\<not> ((partconf sc) (current s) \<noteq> None \<and> (partitions s) (current s) \<noteq> None \<and>
                    \<not> (part_mode (the ((partitions s) (current s))) = COLD_START \<and> m = WARM_START))"
                with b0 have c1: "\<not> ((partconf sc) (current ?t) \<noteq> None \<and> (partitions ?t) (current ?t) \<noteq> None \<and>
                    \<not> (part_mode (the ((partitions ?t) (current ?t))) = COLD_START \<and> m = WARM_START))"
                  by simp
                from c0 have "?s' = s" using set_partition_modeR_def by auto
                moreover
                from c1 have "?t' = ?t" using set_partition_mode_def by auto
                ultimately show ?thesis by simp
              qed
                  
          }
          then show ?thesis by auto
          qed
      moreover
      have "comm ?t' = comm ?us'" 
        using set_partition_modeR_def abstract_state_def abstract_state_rev_def set_partition_mode_def 
              set_procs_to_normal_def remove_partition_resources_def
           by (smt State.select_convs(3) State.update_convs(2) StateR.surjective 
             StateR.update_convs(1) StateR.update_convs(3)) 
      moreover
      have "part_ports ?t' = part_ports ?us'"
        using set_partition_modeR_def abstract_state_def abstract_state_rev_def set_partition_mode_def 
              set_procs_to_normal_def remove_partition_resources_def
           by (smt State.select_convs(4) State.update_convs(2) StateR.surjective 
             StateR.update_convs(1) StateR.update_convs(3)) 
      ultimately have "?t' = ?us'" by simp
    }
    then show ?thesis by auto
    qed


  lemma transf_sampling_msg_ref_lemma: "\<forall>s. transf_sampling_msg (\<Up>s) c = \<Up>(transf_sampling_msgR s c)"
    using transf_sampling_msgR_def abstract_state_def abstract_state_rev_def transf_sampling_msg_def
    using State.ext_inject State.surjective State.update_convs(1) State.update_convs(2) 
      State.update_convs(3) State.update_convs(4) old.unit.exhaust by fastforce 

  lemma transf_queuing_msg_maylost_ref_lemma: 
    "\<forall>s. transf_queuing_msg_maylost sc (\<Up>s) c = \<Up>(transf_queuing_msg_maylostR sc s c)"
      using transf_queuing_msg_maylostR_def abstract_state_def abstract_state_rev_def transf_queuing_msg_maylost_def
      using State.ext_inject State.surjective State.update_convs(1) State.update_convs(2) 
          State.update_convs(3) State.update_convs(4) old.unit.exhaust by fastforce

subsubsection{* new events introduced at this level dont change abstract state *}
  lemma setrun2ready_nchastate_lemma: 
    "s' = setRun2Ready s \<Longrightarrow> (\<Up>s) = (\<Up>s')" 
    proof -
      assume p0: "s' = setRun2Ready s"
      then show ?thesis using setRun2Ready_def abstract_state_def
              by (metis (no_types, lifting) State.ext_inject StateR.surjective 
                StateR.update_convs(2) StateR.update_convs(3)) 
    qed

  lemma schedule_process_nchastate_lemma: 
    "\<forall>s'\<in>(schedule_process s). (\<Up>s) = (\<Up>s')" 
     proof -
     {
       fix s'
       assume p0: "s'\<in>(schedule_process s)"
       
       let ?s' = "setRun2Ready s"
        let ?readyprs = "{p. p\<in>the (procs ?s' (current ?s')) \<and> 
                                state (the (proc_state ?s' (current ?s',p))) = READY}"
        have "(\<Up>s) = (\<Up>s')"
          proof(cases "is_a_partition sysconf (current s)  \<and> part_mode (the ((partitions s) (current s))) = NORMAL")
            assume a0: "is_a_partition sysconf (current s)  \<and> part_mode (the ((partitions s) (current s))) = NORMAL"
            let ?s' = "setRun2Ready s"
            have b2: "(\<Up>s) = (\<Up>?s')" using setrun2ready_nchastate_lemma by blast
            have b3: "(\<Up>?s') = (\<Up>s')" using abstract_state_def
              by (smt State.ext_inject StateR.surjective StateR.update_convs(2) 
                StateR.update_convs(3) a0 p0 schedule_process_def singletonD) 
            with b2 show ?thesis by (simp add: abstract_state_def) 
        next
          assume a0: "\<not> (is_a_partition sysconf (current s)  \<and> part_mode (the ((partitions s) (current s))) = NORMAL)"
          then show ?thesis using schedule_process_def abstract_state_def
            using p0 singletonD by auto
        qed
    }
    then show ?thesis by auto
    qed


  lemma create_process_nchastate_lemma: 
    "\<forall>s. (\<Up>s) = \<Up>(fst (create_process s pri))" 
      using create_process_def abstract_state_def
        by (smt State.ext_inject StateR.surjective StateR.update_convs(1) 
            StateR.update_convs(3) eq_fst_iff) 

  lemma set_process_priority_nchastate_lemma: 
    "\<forall>s. (\<Up>s) = \<Up>(set_process_priority s p pri)" 
      using set_process_priority_def abstract_state_def by simp

  lemma start_process_nchastate_lemma: 
    "\<forall>s. (\<Up>s) = \<Up>(start_process s p)" 
      using start_process_def abstract_state_def by simp

  lemma stop_process_nchastate_lemma: 
    "\<forall>s. (\<Up>s) = \<Up>(stop_process s p)" 
      using stop_process_def abstract_state_def by simp

  lemma suspend_process_nchastate_lemma: 
    "\<forall>s. (\<Up>s) = \<Up>(suspend_process s p)" 
      using suspend_process_def abstract_state_def by simp
  
  lemma resume_process_nchastate_lemma: 
    "\<forall>s. (\<Up>s) = \<Up>(resume_process s p)" 
      using resume_process_def abstract_state_def by simp

  lemma get_process_status_nchastate_lemma: 
    "\<forall>s. (\<Up>s) = \<Up>(fst (get_process_status s p))" 
      using get_process_status_def abstract_state_def by simp

subsubsection{* proof of refinement *}
  
  lemma s0_ref_lemma : "(\<Up>s0r) = s0t" 
    by (simp add: abstract_state_def s0t_init s0r_init system_initR_def system_init_def) 
    
  lemma refine_exec_event : "(s,t)\<in>exec_eventR e \<Longrightarrow> (eR e = None \<longrightarrow> (\<Up>s) = (\<Up>t)) \<and> (eR e \<noteq> None \<longrightarrow> (\<Up>s,\<Up>t)\<in>exec_event (the (eR e)))"
    proof -
      assume p0: "(s,t)\<in>exec_eventR e"
      then show "(eR e = None \<longrightarrow> (\<Up>s) = (\<Up>t)) \<and> (eR e \<noteq> None \<longrightarrow> (\<Up>s,\<Up>t)\<in>exec_event (the (eR e)))"
        proof(induct e)
          case (hyperc' x) then show ?case
            proof(induct x)
              case (Create_Sampling_Port y) 
                let ?e = "Hypercall.Create_Sampling_Port y"
                let ?er = "Create_Sampling_Port y"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using create_sampling_port_ref_lemma exec_eventR_def exec_event_def 
                    Create_Sampling_Port.prems Event.simps(5) EventR.simps(5) 
                    Hypercall'.simps(400) Hypercall.simps(169) insert_iff mem_Collect_eq 
                    old.prod.case singletonD by auto 
                then show ?case using eR_def by auto
            next
              case (Write_Sampling_Message x1 y)
                let ?e = "Hypercall.Write_Sampling_Message x1 y"
                let ?er = "Write_Sampling_Message x1 y"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using write_sampling_message_ref_lemma exec_eventR_def exec_event_def 
                       Write_Sampling_Message.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Read_Sampling_Message y)
                let ?e = "Hypercall.Read_Sampling_Message y"
                let ?er = "Read_Sampling_Message y"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using read_sampling_message_ref_lemma exec_eventR_def exec_event_def 
                       Read_Sampling_Message.prems case_prod_conv emptyE insertCI 
                       insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Get_Sampling_Portid y)
                let ?e = "Hypercall.Get_Sampling_Portid y"
                let ?er = "Get_Sampling_Portid y"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using get_sampling_port_id_ref_lemma exec_eventR_def exec_event_def 
                       Get_Sampling_Portid.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Get_Sampling_Portstatus y)
                let ?e = "Hypercall.Get_Sampling_Portstatus y"
                let ?er = "Get_Sampling_Portstatus y"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using get_sampling_port_status_ref_lemma exec_eventR_def exec_event_def 
                       Get_Sampling_Portstatus.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Create_Queuing_Port y)
                let ?e = "Hypercall.Create_Queuing_Port y"
                let ?er = "Create_Queuing_Port y"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using create_queuing_port_ref_lemma exec_eventR_def exec_event_def 
                       Create_Queuing_Port.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Send_Queuing_Message x1 y1)
                let ?e = "Hypercall.Send_Queuing_Message x1 y1"
                let ?er = "Send_Queuing_Message x1 y1"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using send_queuing_message_maylost_ref_lemma exec_eventR_def exec_event_def 
                       Send_Queuing_Message.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
               case (Receive_Queuing_Message x1)
                let ?e = "Hypercall.Receive_Queuing_Message x1"
                let ?er = "Receive_Queuing_Message x1"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using receive_queuing_message_ref_lemma exec_eventR_def exec_event_def 
                       Receive_Queuing_Message.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Get_Queuing_Portid x1)
                let ?e = "Hypercall.Get_Queuing_Portid x1"
                let ?er = "Get_Queuing_Portid x1"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using get_queuing_port_id_ref_lemma exec_eventR_def exec_event_def 
                       Get_Queuing_Portid.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Get_Queuing_Portstatus x1)
                let ?e = "Hypercall.Get_Queuing_Portstatus x1"
                let ?er = "Get_Queuing_Portstatus x1"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using get_queuing_port_status_ref_lemma exec_eventR_def exec_event_def 
                       Get_Queuing_Portstatus.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Clear_Queuing_Port x1)
                let ?e = "Hypercall.Clear_Queuing_Port x1"
                let ?er = "Clear_Queuing_Port x1"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using clear_queuing_port_ref_lemma exec_eventR_def exec_event_def 
                       Clear_Queuing_Port.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Set_Partition_Mode x1)
                let ?e = "Hypercall.Set_Partition_Mode x1"
                let ?er = "Set_Partition_Mode x1"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using set_partition_mode_ref_lemma exec_eventR_def exec_event_def 
                       Set_Partition_Mode.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Get_Partition_Status)
                let ?e = "Hypercall.Get_Partition_Status"
                let ?er = "Get_Partition_Status"
                have "event_enabledR s (hyperc' ?er) = event_enabled (\<Up>s) (hyperc ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (hyperc ?e)" 
                    using get_partition_status_ref_lemma exec_eventR_def exec_event_def 
                       Get_Partition_Status.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Create_Process x1) 
                let ?er = "Create_Process x1"
                show ?case using eR_def exec_eventR_def Create_Process.prems create_process_nchastate_lemma
                  by (metis (no_types, lifting) EventR.simps(5) Hypercall'.simps(413) 
                      mem_Collect_eq old.prod.case singletonD)
            next
              case (Start_Process x1)
                let ?er = "Start_Process x1"
                show ?case using eR_def exec_eventR_def Start_Process.prems start_process_nchastate_lemma
                  by (metis (no_types, lifting) EventR.simps(5) Hypercall'.simps(414) 
                      mem_Collect_eq old.prod.case singletonD)
            next
              case (Stop_Process x1)
                let ?er = "Stop_Process x1"
                show ?case using eR_def exec_eventR_def Stop_Process.prems stop_process_nchastate_lemma
                  by (metis (no_types, lifting) EventR.simps(5) Hypercall'.simps(415) 
                      mem_Collect_eq old.prod.case singletonD)
            next
              case (Resume_Process x1)
                let ?er = "Resume_Process x1"
                show ?case using eR_def exec_eventR_def Resume_Process.prems resume_process_nchastate_lemma
                  by (metis (no_types, lifting) EventR.simps(5) Hypercall'.simps(416) 
                      mem_Collect_eq old.prod.case singletonD)
            next
              case (Suspend_Process x1)
                let ?er = "Suspend_Process x1"
                show ?case using eR_def exec_eventR_def Suspend_Process.prems suspend_process_nchastate_lemma
                  by (metis (no_types, lifting) EventR.simps(5) Hypercall'.simps(417) 
                      mem_Collect_eq old.prod.case singletonD)
            next
              case (Set_Priority x1 y1)
                let ?er = "Set_Priority x1 y1"
                show ?case using eR_def exec_eventR_def Set_Priority.prems set_process_priority_nchastate_lemma
                  by (metis (no_types, lifting) EventR.simps(5) Hypercall'.simps(418) 
                      mem_Collect_eq old.prod.case singletonD)
            next
              case (Get_Process_Status x1)
                let ?er = "Get_Process_Status x1"
                show ?case using eR_def exec_eventR_def Get_Process_Status.prems get_process_status_nchastate_lemma
                  by (metis (no_types, lifting) EventR.simps(5) Hypercall'.simps(419) 
                      mem_Collect_eq old.prod.case singletonD)
            qed
        next
          case (sys' x) then show ?case 
            proof(induct x)
              case (Schedule)
                let ?e = "System_Event.Schedule"
                let ?er = "Schedule"
                have "event_enabledR s (sys' ?er) = event_enabled (\<Up>s) (sys ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (sys ?e)" 
                    using schedule_ref_lemma exec_eventR_def exec_event_def 
                       Schedule.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Transfer_Sampling_Message x1)
                let ?e = "System_Event.Transfer_Sampling_Message x1"
                let ?er = "Transfer_Sampling_Message x1"
                have "event_enabledR s (sys' ?er) = event_enabled (\<Up>s) (sys ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (sys ?e)" 
                    using transf_sampling_msg_ref_lemma exec_eventR_def exec_event_def 
                       Transfer_Sampling_Message.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Transfer_Queuing_Message x1)
                let ?e = "System_Event.Transfer_Queuing_Message x1"
                let ?er = "Transfer_Queuing_Message x1"
                have "event_enabledR s (sys' ?er) = event_enabled (\<Up>s) (sys ?e)"
                  using event_enabled_def abstract_state_def by auto
                then have "((\<Up>s),(\<Up>t)) \<in> exec_event (sys ?e)" 
                    using transf_queuing_msg_maylost_ref_lemma exec_eventR_def exec_event_def 
                       Transfer_Queuing_Message.prems case_prod_conv emptyE insertCI insertE mem_Collect_eq by auto 
                then show ?case using eR_def by auto
            next
              case (Schedule_Process)
                let ?er = "Schedule_Process"
                show ?case using eR_def exec_eventR_def Schedule_Process.prems schedule_process_nchastate_lemma
                  by (metis (no_types, lifting) EventR.simps(6) System_EventR.simps(18) 
                      case_prod_conv mem_Collect_eq singletonD) 
          qed
        qed
    qed

lemma reachR_reach1: "\<forall>s as s'. SK_TopSpec.reachable0 (\<Up>s) \<and> reachable0 s \<and> s'\<in>execute as s
                        \<longrightarrow> SK_TopSpec.reachable0 (\<Up>s')"
  proof -
  {
    fix as
    have "\<forall>s s'. SK_TopSpec.reachable0 (\<Up>s) \<and> reachable0 s \<and> s'\<in>execute as s
                        \<longrightarrow> SK_TopSpec.reachable0 (\<Up>s')"
      proof(induct as)
        case Nil show ?case by (simp add:execute_def)
      next
        case (Cons b bs)
        assume a0: "\<forall>s s'. SK_TopSpec.reachable0 (\<Up>s) \<and> reachable0 s \<and> s'\<in>execute bs s
                        \<longrightarrow> SK_TopSpec.reachable0 (\<Up>s')"
        show ?case 
          proof -
          {
            fix s s'
            assume b0: "SK_TopSpec.reachable0 (\<Up>s) \<and> reachable0 s \<and> s'\<in>execute (b # bs) s"
            have b2: "current s = current (\<Up>s) \<and> partitions s = partitions (\<Up>s)" by (simp add:abstract_state_def)
            have b3: "\<forall>s1. (s,s1)\<in>exec_eventR b \<longrightarrow> SK_TopSpec.reachable0 (\<Up>s1)"
              proof -
              {
                fix s1
                assume c0: "(s,s1)\<in>exec_eventR b"
                then have "SK_TopSpec.reachable0 (\<Up>s1)"
                  using SK_TopSpec.reachableStep b0 refine_exec_event by fastforce 
              }
              then show ?thesis by auto
            qed
            from b0 have "\<exists>s1. (s,s1)\<in>exec_eventR b \<and> (s1,s')\<in>run bs" using execute_def 
              by (simp add: relcomp.simps)
            then obtain s1 where b4: "(s,s1)\<in>exec_eventR b \<and> (s1,s')\<in>run bs" by auto
            with b3 have b5: "SK_TopSpec.reachable0 (\<Up>s1)" by simp
            have b6: "SK_L2Spec.reachable0 s1" using SK_L2Spec.reachableStep b0 b4 by blast 
            with b4 b5 a0 have "SK_TopSpec.reachable0 (\<Up>s')" using execute_def by auto
          }
          then show ?thesis by auto
          qed
      qed
  }
  then show ?thesis by auto
  qed


lemma reachR_reach: "reachable0 s \<Longrightarrow> SK_TopSpec.reachable0 (\<Up>s)" 
  using reachR_reach1 SK_L2Spec.reachable0_def SK_L2Spec.reachable_s0 SK_TopSpec.reachable_s0 s0_ref_lemma
  proof -
    assume "SK_L2Spec.reachable0 s"
    then obtain ees :: "(StateR \<Rightarrow> EventR \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (StateR \<Rightarrow> nat \<Rightarrow> StateR \<Rightarrow> bool) \<Rightarrow> 
      (nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> (EventR \<Rightarrow> (StateR \<times> StateR) set) \<Rightarrow> StateR \<Rightarrow> StateR \<Rightarrow> EventR list" where
      "(s0r, s) \<in> SK_L2Spec.run (ees domain_of_eventR (scheduler sysconf) vpeqR interference1 exec_eventR s0r s)"
      by (meson SM.reachable_def SK_L2Spec.SM_axioms SK_L2Spec.reachable0_def)
    then have "s \<in> SK_L2Spec.execute (ees domain_of_eventR (scheduler sysconf) vpeqR interference1 exec_eventR s0r s) s0r"
      using SK_L2Spec.execute_def by auto
    then show ?thesis
      by (metis SK_L2Spec.reachable_s0 SK_TopSpec.reachable_s0 reachR_reach1 s0_ref_lemma)
  qed

primrec rmtau :: "'a option list => 'a list"
  where "rmtau [] = []" |
        "rmtau (a#as) = (if a \<noteq> None then
                          the a # rmtau as
                         else rmtau as)"

lemma refine_sound_helper: "\<forall>es st sr. st = \<Up>sr \<longrightarrow> 
          (image abstract_state (execute es sr)) \<subseteq> (SK_TopSpec.execute (rmtau (map eR es)) st)"
  proof -
  {
    fix es
    have "\<forall>st sr. st = \<Up>sr \<longrightarrow> 
          (image abstract_state (execute es sr)) \<subseteq> (SK_TopSpec.execute (rmtau (map eR es)) st)"
      proof(induct es)
        case Nil show ?case
        proof -
        {
          fix st sr
          assume a0: "st = \<Up>sr"
          then have "abstract_state ` SK_L2Spec.execute [] sr = {st}"
            by (simp add: SK_L2Spec.execute_def) 
          moreover
          from a0 have "SK_TopSpec.execute (rmtau (map eR [])) st = {st}" 
            using SK_TopSpec.execute_def SK_L2Spec.run.run_Nil rmtau_def eR_def by simp
          ultimately have "abstract_state ` SK_L2Spec.execute [] sr \<subseteq> SK_TopSpec.execute (rmtau (map eR [])) st" 
            by auto
        }
        then show ?thesis by auto qed
      next
        case (Cons a as)
        assume a0: "\<forall>st sr. st = \<Up>sr \<longrightarrow> 
              abstract_state ` SK_L2Spec.execute as sr \<subseteq> SK_TopSpec.execute (rmtau (map eR as)) st"
        show ?case
        proof -
        {
          fix st sr
          assume b0: "st = \<Up>sr"
          have b1: "SK_L2Spec.execute (a # as) sr = Image (exec_eventR a O run as) {sr}" 
            using SK_L2Spec.execute_def SK_L2Spec.run.run_Cons by simp
          
          have "abstract_state ` SK_L2Spec.execute (a # as) sr \<subseteq> SK_TopSpec.execute (rmtau (map eR (a # as))) st"
            proof(cases "eR a = None")
              assume c0: "eR a = None"
              then have c1:"rmtau (map eR (a # as)) = rmtau (map eR as)" 
                using rmtau_def by simp
              let ?nextsr = "SK_L2Spec.next_states sr a"
              have c2:"Image (exec_eventR a O run as) {sr} = Image (run as) ?nextsr" 
                using SK_L2Spec.next_states_def by auto
              {
                fix s
                assume d0: "s\<in>abstract_state ` SK_L2Spec.execute (a # as) sr"
                with b1 c2 have "\<exists>s'\<in>?nextsr. s\<in>abstract_state ` Image (run as) {s'}"
                  using Image_singleton_iff SK_L2Spec.next_states_def imageE 
                    image_eqI mem_Collect_eq relcomp.cases by auto  
                then obtain s' where d1:"s'\<in>?nextsr \<and> s\<in>abstract_state ` Image (run as) {s'}" by auto
                from c0 d1 have d2: "st = \<Up>s'" using refine_exec_event SK_L2Spec.next_states_def 
                  b0 mem_Collect_eq by blast 
                with a0 have "abstract_state ` SK_L2Spec.execute as s' \<subseteq> SK_TopSpec.execute (rmtau (map eR as)) st"
                  by simp
                with c1 d1 have "s\<in>SK_TopSpec.execute (rmtau (map eR (a # as))) st" 
                  using SK_L2Spec.execute_def subsetCE by auto 
              }
              then show ?thesis by auto
            next
              assume c0: "eR a \<noteq> None"
              then have c1:"rmtau (map eR (a # as)) = (the (eR a)) # (rmtau (map eR as))" 
                using rmtau_def by simp
              let ?nextsr = "SK_L2Spec.next_states sr a"
              let ?nextst = "SK_TopSpec.next_states st (the (eR a))"
              have c2:"Image (exec_eventR a O run as) {sr} = Image (run as) ?nextsr" 
                using SK_L2Spec.next_states_def by auto
              have c3:"Image (exec_event (the (eR a)) O SK_TopSpec.run (rmtau (map eR as))) {st} 
                    = Image (SK_TopSpec.run (rmtau (map eR as))) ?nextst" 
                using SK_TopSpec.next_states_def by auto
              {
                fix s
                assume d0: "s\<in>abstract_state ` SK_L2Spec.execute (a # as) sr"
                with b1 c2 have "\<exists>s'\<in>?nextsr. s\<in>abstract_state ` Image (run as) {s'}"
                  using Image_singleton_iff SK_L2Spec.next_states_def imageE 
                    image_eqI mem_Collect_eq relcomp.cases by auto
                then obtain s' where d1:"s'\<in>?nextsr \<and> s\<in>abstract_state ` Image (run as) {s'}" by auto
                from c0 d1 have "\<exists>st'\<in>?nextst. st' = \<Up>s'" using refine_exec_event SK_L2Spec.next_states_def 
                  b0 by (simp add: SK_TopSpec.next_states_def) 
                then obtain st' where d2: "st'\<in>?nextst \<and> st' = \<Up>s'" by auto
                from a0 d1 d2 have "abstract_state ` SK_L2Spec.execute as s' \<subseteq> SK_TopSpec.execute (rmtau (map eR as)) st'"
                  by simp
                with c1 c2 c3 d1 d2 have "s\<in>SK_TopSpec.execute (rmtau (map eR (a # as))) st" 
                  using SK_L2Spec.execute_def ImageI Image_singleton_iff SK_TopSpec.execute_def 
                    SK_TopSpec.run.run_Cons subsetCE by auto  
              }
              then show ?thesis by auto
            qed
        }
        then show ?thesis by auto
        qed
      qed
    }
    then show ?thesis by auto
    qed

theorem refine_sound: "(image abstract_state (execute es s0r)) \<subseteq> (SK_TopSpec.execute (rmtau (map eR es)) s0t)"
  using refine_sound_helper s0_ref_lemma by fastforce 

subsubsection{* unwinding conditions of refinement*}

  lemma abs_sc_new_imp: "\<lbrakk>SK_TopSpec.weak_step_consistent; weak_step_consistent_new\<rbrakk> 
        \<Longrightarrow> SK_L2Spec.weak_step_consistent"
    proof -
      assume p0: "SK_TopSpec.weak_step_consistent"
        and  p1: "weak_step_consistent_new"
      then have a0: "\<forall>a d s t. SK_TopSpec.reachable0 s \<and> SK_TopSpec.reachable0 t 
                            \<longrightarrow> (s \<sim> d \<sim> t) \<and> (s \<sim> (scheduler sysconf) \<sim> t) \<and> 
                              ((domain_of_event s a) \<leadsto> d) \<and> (s \<sim> (domain_of_event s a) \<sim> t) \<longrightarrow>
                              (\<forall> s' t'. (s,s') \<in> exec_event a \<and> (t,t') \<in> exec_event a \<longrightarrow> (s' \<sim>d\<sim> t'))" 
        using SK_TopSpec.weak_step_consistent_def by blast
      from p1 have a1: "\<forall>a d s t. reachable0 s \<and> reachable0 t \<longrightarrow> (s \<sim>. d .\<sim> t) \<and> (s \<sim>. (scheduler sysconf) .\<sim> t) \<and> 
                            ((domain_of_eventR s a) \<leadsto> d) \<and> (s \<sim>. (domain_of_eventR s a) .\<sim> t) \<longrightarrow>
                            (\<forall> s' t'. (s,s') \<in> exec_eventR a \<and> (t,t') \<in> exec_eventR a \<longrightarrow> (s' \<sim>.d.\<sim>\<^sub>\<Delta> t'))"
        using weak_step_consistent_new_def by simp
      have "\<forall>a d s t. reachable0 s \<and> reachable0 t 
                            \<longrightarrow> (s \<sim>. d .\<sim> t) \<and> (s \<sim>. (scheduler sysconf) .\<sim> t) \<and> 
                              ((domain_of_eventR s a) \<leadsto> d) \<and> (s \<sim>. (domain_of_eventR s a) .\<sim> t) \<longrightarrow>
                              (\<forall> s' t'. (s,s') \<in> exec_eventR a \<and> (t,t') \<in> exec_eventR a \<longrightarrow> (s' \<sim>.d.\<sim> t'))"
        proof -
        {
          fix a d s t
          assume b0: "reachable0 s \<and> reachable0 t"
            and  b1: "(s \<sim>. d .\<sim> t) \<and> (s \<sim>. (scheduler sysconf) .\<sim> t) \<and> 
                      ((domain_of_eventR s a) \<leadsto> d) \<and> (s \<sim>. (domain_of_eventR s a) .\<sim> t)"
          have "\<forall> s' t'. (s,s') \<in> exec_eventR a \<and> (t,t') \<in> exec_eventR a \<longrightarrow> (s' \<sim>.d.\<sim> t')"
            proof -
            {
              fix s' t'
              assume c0: "(s,s') \<in> exec_eventR a \<and> (t,t') \<in> exec_eventR a"
              from a1 b0 b1 c0 have r1: "s' \<sim>.d.\<sim>\<^sub>\<Delta> t'" by auto
              have "s' \<sim>.d.\<sim> t'"
                proof(cases "eR a = None")
                  assume d0: "eR a = None"
                  with c0 have "(\<Up>s) = (\<Up>s') \<and> (\<Up>t) = (\<Up>t')" using refine_exec_event by auto
                  with b1 have "(\<Up>s') \<sim>d\<sim> (\<Up>t')" using vpeqR_def by simp
                  with r1 show ?thesis using vpeqR_def by simp
                next
                  assume d0: "eR a \<noteq> None"
                  with c0 have "(\<Up>s,\<Up>s')\<in>exec_event (the (eR a))" using refine_exec_event by auto
                  moreover
                  from c0 d0 have "(\<Up>t,\<Up>t')\<in>exec_event (the (eR a))" using refine_exec_event by auto
                  moreover
                  from b0 have "SK_TopSpec.reachable0 (\<Up>s)" using reachR_reach by blast 
                  moreover
                  from b0 have "SK_TopSpec.reachable0 (\<Up>t)" using reachR_reach by blast 
                  moreover
                  from b1 have "(\<Up>s) \<sim>d\<sim> (\<Up>t)" using vpeqR_def by simp
                  moreover
                  from b1 have "(\<Up>s) \<sim>(scheduler sysconf)\<sim> (\<Up>t)" using vpeqR_def by simp
                  moreover
                  from b1 d0 have "(SK_TopSpec.domain_of_event (\<Up>s) (the (eR a))) \<leadsto> d" 
                    using domain_domainR by simp
                  moreover
                  from b1 d0 have "(\<Up>s) \<sim>(SK_TopSpec.domain_of_event (\<Up>s) (the (eR a)))\<sim> (\<Up>t)" 
                    using domain_domainR vpeqR_def by simp
                  ultimately have "(\<Up>s') \<sim>d\<sim> (\<Up>t')" using a0 by blast
                  with r1 show ?thesis using vpeqR_def by simp
                qed
            }
            then show ?thesis by auto
            qed
        }
        then show ?thesis by blast
        qed
      then show ?thesis using SK_L2Spec.weak_step_consistent_def by blast
    qed
  

  lemma abs_lr_new_imp: "\<lbrakk>SK_TopSpec.local_respect; local_respect_new\<rbrakk> \<Longrightarrow> SK_L2Spec.local_respect"
    proof -
      assume p0: "SK_TopSpec.local_respect"
        and  p1: "local_respect_new"
      then have a0: "\<forall> a d s s'. SK_TopSpec.reachable0 s 
            \<longrightarrow> ((domain_of_event s a) \<setminus>\<leadsto> d) \<and> (s,s')\<in>exec_event a \<longrightarrow> (s \<sim> d \<sim> s')"
      using SK_TopSpec.local_respect_def SK_TopSpec.non_interference_def non_interference1_def by blast 
      from p1 have a1: "\<forall> a d s s'. reachable0 s \<longrightarrow> ((domain_of_eventR s a) \<setminus>\<leadsto> d) \<and> (s,s')\<in>exec_eventR a 
                                    \<longrightarrow> (s \<sim>. d .\<sim>\<^sub>\<Delta> s')"
        by (simp add:local_respect_new_def)
      have "\<forall> a d s s'. reachable0 s \<longrightarrow> ((domain_of_eventR s a) \<setminus>\<leadsto> d) \<and> (s,s')\<in>exec_eventR a \<longrightarrow> (s \<sim>. d .\<sim> s')"
        proof -
        {  
          fix a d s s'
          assume b0: "reachable0 s"
            and  b1: "((domain_of_eventR s a) \<setminus>\<leadsto> d) \<and> (s,s')\<in>exec_eventR a"
          with a1 have r1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" by simp
          have "s \<sim>.d.\<sim> s'"
            proof(cases "eR a = None")
              assume d0: "eR a = None"
              with b1 have "(\<Up>s) = (\<Up>s')" using refine_exec_event by auto
              with r1 show ?thesis using vpeqR_def vpeqR_reflexive_lemma by auto
            next
              assume d0: "eR a \<noteq> None"
              from b0 have "SK_TopSpec.reachable0 (\<Up>s)" using reachR_reach by blast 
              moreover
              from b1 d0 have "(SK_TopSpec.domain_of_event (\<Up>s) (the (eR a))) \<setminus>\<leadsto> d" 
                    using domain_domainR by simp
              moreover
              from b1 d0 have "((\<Up>s),(\<Up>s'))\<in>exec_event (the (eR a))" using refine_exec_event by auto
              ultimately have "(\<Up>s) \<sim>d\<sim> (\<Up>s')" using a0 by blast
              with r1 show ?thesis using vpeqR_def by simp
            qed
        }
        then show ?thesis by auto
        qed
      then show ?thesis
        by (simp add: SK_L2Spec.local_respect_def SK_TopSpec.non_interference_def non_interference1_def)
    qed

  lemma weak_step_consistent_new_evt_ref: 
    "\<forall>e. eR e = None \<and> weak_step_consistent_new_e e \<longrightarrow> SK_L2Spec.weak_step_consistent_e e"
      by (metis SK_L2Spec.weak_step_consistent_e_def refine_exec_event vpeqR_def weak_step_consistent_new_e_def)
    
  lemma local_respect_new_evt_ref: 
    "\<forall>e. eR e = None \<and> local_respect_new_e e \<longrightarrow> SK_L2Spec.local_respect_e e"
      using SK_L2Spec.local_respect_e_def SK_TopSpec.non_interference_def local_respect_new_e_def non_interference1_def refine_exec_event vpeqR_def vpeqR_reflexive_lemma by auto
    
  lemma weak_step_consistent_evt_ref: 
    "\<forall>e. eR e \<noteq> None \<and> SK_TopSpec.weak_step_consistent_e (the (eR e)) 
          \<and> weak_step_consistent_new_e e \<longrightarrow> SK_L2Spec.weak_step_consistent_e e"
    by (smt SK_L2Spec.weak_step_consistent_e_def SK_TopSpec.step_consistent_def 
        SK_TopSpec.weak_with_step_cons domain_domainR local_respect reachR_reach 
        refine_exec_event vpeqR_def vpeqR_vpeq1 weak_step_consistent weak_step_consistent_new_e_def)
    
  lemma local_respect_evt_ref: 
    "\<forall>e. eR e \<noteq> None \<and> SK_TopSpec.local_respect_e (the (eR e)) 
          \<and> local_respect_new_e e \<longrightarrow> SK_L2Spec.local_respect_e e"
    by (simp add: SK_L2Spec.local_respect_e_def SK_TopSpec.local_respect_e_def 
          SK_TopSpec.non_interference_def domain_domainR local_respect_new_e_def 
          non_interference1_def reachR_reach refine_exec_event vpeqR_def)
  
  theorem noninfl_refinement: "\<lbrakk>SK_TopSpec.local_respect; SK_TopSpec.weak_step_consistent; 
              weak_step_consistent_new; local_respect_new\<rbrakk> \<Longrightarrow> noninfluence_gen"
    by (simp add: SK_L2Spec.UnwindingTheorem1 abs_lr_new_imp abs_sc_new_imp)
    
subsection{* existing events preserve "local respect" on new state variables *} 

subsubsection{*proving "create sampling port"*}

  lemma crt_smpl_portR_presrv_lcrsp_new:
      assumes p3:"s' = fst (create_sampling_portR sysconf s pname)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof - 
      from p3 show ?thesis using create_sampling_portR_def create_sampling_port_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        proof -
          have "\<forall>p. p = (fst p::StateR, snd p::nat option)"
            using prod.exhaust_sel by blast
          then have "fst (create_sampling_portR sysconf s pname) = 
                \<lparr>current = current (fst (create_sampling_port sysconf (\<Up>s) pname)), 
                partitions = partitions (fst (create_sampling_port sysconf (\<Up>s) pname)), 
                comm = comm (fst (create_sampling_port sysconf (\<Up>s) pname)), 
                part_ports = part_ports (fst (create_sampling_port sysconf \<Up>s pname)), 
                procs = procs s, cur_proc_part = cur_proc_part s, proc_state = proc_state s, \<dots> = StateR.more s\<rparr>"
            by (metis (no_types) Pair_inject State.update_convs(1) State.update_convs(2) 
                State.update_convs(3) State.update_convs(4) StateR.surjective 
                abstract_state_rev_def create_sampling_portR_def)
          then have "vpeq_part_procs s d (fst (create_sampling_portR sysconf s pname))"
            by (simp add: vpeq_part_procs_def)
          then show ?thesis
            by (metis p3)
        qed
    qed
      
  lemma crt_smpl_portR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Create_Sampling_Port pn))"
    using crt_smpl_portR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def 
      using EventR.simps Hypercall'.case vpeq_part_procs_def by fastforce 

subsubsection{*proving "write sampling message"*}

  lemma write_smpl_msgR_presrv_lcrsp_new:
      assumes p3:"s' = fst (write_sampling_messageR s pid m)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using write_sampling_messageR_def write_sampling_message_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        Collect_cong Pair_inject State.update_convs(1) State.update_convs(2) State.update_convs(3) 
        State.update_convs(4) StateR.select_convs(1) StateR.select_convs(3) 
        StateR.surjective p3 prod.collapse by fastforce 
    qed

  lemma write_smpl_msgR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Write_Sampling_Message p m))"
    using write_smpl_msgR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def 
      using EventR.simps Hypercall'.case vpeq_part_procs_def by fastforce 

subsubsection{*proving "read sampling message"*}

  lemma read_smpl_msgR_presrv_lcrsp_new:
      assumes p3:"s' = fst (read_sampling_messageR s pid)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using read_sampling_messageR_def read_sampling_message_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        Collect_cong Pair_inject State.update_convs(1) State.update_convs(2) State.update_convs(3) 
        State.update_convs(4) StateR.select_convs(1) StateR.select_convs(3) 
        StateR.surjective p3 prod.collapse by fastforce 
    qed

  lemma read_smpl_msgR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Read_Sampling_Message p))"
    using read_smpl_msgR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def 
      using EventR.simps Hypercall'.case vpeq_part_procs_def by fastforce

subsubsection{*proving "get sampling portid"*}

  lemma get_smpl_pidR_presrv_lcrsp_new:
      assumes p3:"s' = fst (get_sampling_port_idR sysconf s pname)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using get_sampling_port_idR_def get_sampling_port_id_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        Collect_cong Pair_inject State.update_convs(1) State.update_convs(2) State.update_convs(3) 
        State.update_convs(4) StateR.select_convs(1) StateR.select_convs(3) 
        StateR.surjective p3 prod.collapse by force 
    qed

  lemma get_smpl_pidR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Get_Sampling_Portid p))"
    using get_smpl_pidR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def 
      using EventR.simps Hypercall'.case vpeq_part_procs_def by fastforce

subsubsection{*proving "get sampling port status"*}
  lemma get_smpl_pstsR_presrv_lcrsp_new:
      assumes p3:"s' = fst (get_sampling_port_statusR sysconf s pid)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using get_sampling_port_statusR_def get_sampling_port_status_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        Collect_cong Pair_inject State.update_convs(1) State.update_convs(2) State.update_convs(3) 
        State.update_convs(4) StateR.select_convs(1) StateR.select_convs(3) 
        StateR.surjective p3 prod.collapse by force 
    qed

  lemma get_smpl_pstsR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Get_Sampling_Portstatus p))"
    using get_smpl_pstsR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def 
      using EventR.simps Hypercall'.case vpeq_part_procs_def by fastforce

subsubsection{*proving "create queuing port"*}
  lemma crt_que_portR_presrv_lcrsp_new:
      assumes p3:"s' = fst (create_queuing_portR sysconf s pname)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using create_queuing_portR_def create_queuing_port_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        proof -
          have "fst (create_queuing_portR sysconf s pname) = 
                    \<lparr>current = current (fst (create_queuing_port sysconf \<Up>s pname)), 
                    partitions = partitions (fst (create_queuing_port sysconf \<Up>s pname)), 
                    comm = comm (fst (create_queuing_port sysconf \<Up>s pname)), 
                    part_ports = part_ports (fst (create_queuing_port sysconf \<Up>s pname)), 
                    procs = procs s, cur_proc_part = cur_proc_part s, proc_state = proc_state s, \<dots> = StateR.more s\<rparr>"
            by (metis (no_types) Pair_inject State.update_convs(1) State.update_convs(2) 
                State.update_convs(3) State.update_convs(4) StateR.surjective 
                abstract_state_rev_def create_queuing_portR_def prod.collapse)
          then have "vpeq_part_procs s d (fst (create_queuing_portR sysconf s pname))"
            by (simp add: vpeq_part_procs_def)
          then show ?thesis
            using p3 by blast
        qed 
    qed

  lemma crt_que_portR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Create_Queuing_Port p))"
    using crt_que_portR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def 
      using EventR.simps Hypercall'.case vpeq_part_procs_def by fastforce

subsubsection{*proving "send queuing message(may lost)"*}
  lemma snd_que_msg_lstR_presrv_lcrsp_new:
      assumes p3:"s' = fst (send_queuing_message_maylostR sysconf s pid m)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using send_queuing_message_maylostR_def send_queuing_message_maylost_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        Collect_cong Pair_inject State.update_convs(1) State.update_convs(2) State.update_convs(3) 
        State.update_convs(4) StateR.select_convs(1) StateR.select_convs(3) 
        StateR.surjective p3 prod.collapse by force 
    qed

  lemma snd_que_msg_lstR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Send_Queuing_Message p m))"
    using snd_que_msg_lstR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def 
      using EventR.simps Hypercall'.case vpeq_part_procs_def by fastforce

subsubsection{*proving "receive queuing message"*}
  lemma rec_que_msgR_presrv_lcrsp_new:
      assumes p3:"s' = fst (receive_queuing_messageR s pid)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using receive_queuing_messageR_def receive_queuing_message_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def 
        proof -
          have f1: "fst (receive_queuing_messageR s pid) = 
                \<lparr>current = current (fst (receive_queuing_message \<Up>s pid)), 
                partitions = partitions (fst (receive_queuing_message \<Up>s pid)), 
                comm = comm (fst (receive_queuing_message \<Up>s pid)), 
                part_ports = part_ports (fst (receive_queuing_message \<Up>s pid)), 
                procs = procs s, cur_proc_part = cur_proc_part s, proc_state = proc_state s, \<dots> = StateR.more s\<rparr>"
            by (metis (no_types) Pair_inject State.simps(8) State.update_convs(1) State.update_convs(2) 
                State.update_convs(4) StateR.surjective abstract_state_rev_def prod.collapse receive_queuing_messageR_def)
          obtain nn :: "StateR \<Rightarrow> nat \<Rightarrow> StateR \<Rightarrow> nat" where
            "(\<not> vpeq_part_procs s d (fst (receive_queuing_messageR s pid)) 
            \<or> procs s d = procs (fst (receive_queuing_messageR s pid)) d 
            \<and> (\<forall>n. proc_state s (d, n) = proc_state (fst (receive_queuing_messageR s pid)) (d, n)) 
            \<and> cur_proc_part s d = cur_proc_part (fst (receive_queuing_messageR s pid)) d) 
            \<and> (vpeq_part_procs s d (fst (receive_queuing_messageR s pid)) 
            \<or> procs s d \<noteq> procs (fst (receive_queuing_messageR s pid)) d 
            \<or> proc_state s (d, nn (fst (receive_queuing_messageR s pid)) d s) 
              \<noteq> proc_state (fst (receive_queuing_messageR s pid)) (d, nn (fst (receive_queuing_messageR s pid)) d s) 
              \<or> cur_proc_part s d \<noteq> cur_proc_part (fst (receive_queuing_messageR s pid)) d)"
              by (simp add: f1 vpeq_part_procs_def)
          then have "vpeq_part_procs s d (fst (receive_queuing_messageR s pid))"
            using f1 by simp
          then show ?thesis
            by (metis p3)
        qed 
    qed

  lemma rec_que_msgR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Receive_Queuing_Message p))"
    using rec_que_msgR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def 
      using EventR.simps Hypercall'.case vpeq_part_procs_def by fastforce

subsubsection{*proving "get queuing portid"*}
  lemma get_que_pidR_presrv_lcrsp_new:
      assumes p3:"s' = fst (get_queuing_port_idR sysconf s pname)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using get_queuing_port_idR_def get_queuing_port_id_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        Collect_cong Pair_inject State.update_convs(1) State.update_convs(2) State.update_convs(3) 
        State.update_convs(4) StateR.select_convs(1) StateR.select_convs(3) 
        StateR.surjective p3 prod.collapse by force 
    qed

  lemma get_que_pidR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Get_Queuing_Portid p))"
    using get_que_pidR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def 
      using EventR.simps Hypercall'.case vpeq_part_procs_def by fastforce

subsubsection{*proving "get queuing port status"*}
  lemma get_que_pstsR_presrv_lcrsp_new:
      assumes p3:"s' = fst (get_queuing_port_statusR sysconf s pid)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using get_queuing_port_statusR_def get_queuing_port_status_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        Collect_cong Pair_inject State.update_convs(1) State.update_convs(2) State.update_convs(3) 
        State.update_convs(4) StateR.select_convs(1) StateR.select_convs(3) 
        StateR.surjective p3 prod.collapse by force 
    qed

  lemma get_que_pstsR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Get_Queuing_Portstatus p))"
    using get_que_pstsR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def 
      using EventR.simps Hypercall'.case vpeq_part_procs_def by fastforce

subsubsection{*proving "clear queuing port"*}
  lemma clr_que_portR_presrv_lcrsp_new:
      assumes p3:"s' = clear_queuing_portR s pid"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using clear_queuing_portR_def clear_queuing_port_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        State.update_convs(1) State.update_convs(2) State.update_convs(3) State.update_convs(4) 
        StateR.select_convs(1) StateR.select_convs(2) StateR.select_convs(3) StateR.surjective p3 by fastforce
    qed

  lemma clr_que_portR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Clear_Queuing_Port p))"
    using clr_que_portR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def 
      using EventR.simps Hypercall'.case vpeq_part_procs_def by fastforce

subsubsection{*proving "get partition statue"*}
  lemma get_part_statusR_presrv_lcrsp_new:
      assumes p3:"s' = fst (get_partition_statusR sysconf s)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using get_partition_statusR_def get_partition_status_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        Collect_cong Pair_inject State.update_convs(1) State.update_convs(2) State.update_convs(3) 
        State.update_convs(4) StateR.select_convs(1) StateR.select_convs(3) 
        StateR.surjective p3 prod.collapse by force 
    qed

  lemma get_part_statusR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' Get_Partition_Status)"
    using get_part_statusR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv exec_eventR_def
      EventR.simps Hypercall'.simps(412) mem_Collect_eq singletonD vpeq_part_procs_reflexive_lemma by auto 

subsubsection{*proving "set partition mode"*}
  lemma set_procs_to_normal_presrv_lcrsp_new:
    assumes p3: "current s \<noteq> d"
      and   p4: "s' = set_procs_to_normal s (current s)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
      using p3 p4 set_procs_to_normal_def vpeq_part_procs_def by auto 


  lemma remove_partition_resources_presrv_lcrsp_new:
    assumes p3: "current s \<noteq> d"
      and   p4: "s' = remove_partition_resources s (current s)"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" 
      using p3 p4 remove_partition_resources_def vpeq_part_procs_def by auto 

  lemma set_part_modeR_presrv_lcrsp_new:
    assumes p0: "reachable0 s"
      and   p1: "is_a_partition sysconf (current s)"
      and   p2: "is_a_partition sysconf d"
      and   p3: "current s \<noteq> d"
      and   p4: "s' = set_partition_modeR sysconf s m"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof(cases "(partconf sysconf) (current s) \<noteq> None \<and> (partitions s) (current s) \<noteq> None \<and>
          \<not> (part_mode (the ((partitions s) (current s))) = COLD_START \<and> m = WARM_START)")
      assume a0: "(partconf sysconf) (current s) \<noteq> None \<and> (partitions s) (current s) \<noteq> None \<and>
          \<not> (part_mode (the ((partitions s) (current s))) = COLD_START \<and> m = WARM_START)"
      then have a1: "s' = (let pts = partitions s;
                          pstate = the (pts (current s));
                          s' = (if m = NORMAL then 
                                  set_procs_to_normal s (current s) 
                                else if part_mode (the ((partitions s) (current s))) = NORMAL then
                                  remove_partition_resources s (current s) 
                                else s )
                           in s'\<lparr>partitions := pts(current s' := Some (pstate\<lparr>part_mode := m\<rparr>))\<rparr>)"
        using set_partition_modeR_def Partition_State_Type.fold_congs(1) 
          State.update_convs(2) StateR.surjective p4 by auto 
      show ?thesis
        proof(cases "m = NORMAL")
          assume b0: "m = NORMAL"
          let ?s1 = "set_procs_to_normal s (current s)"
          from a1 b0 have b1: "s' = ?s1\<lparr>partitions := (partitions s) (current ?s1 := 
              Some ((the ((partitions s) (current s)))\<lparr>part_mode := m\<rparr>))\<rparr>"
            by (smt State.select_convs(1) State.update_convs(2) StateR.surjective) 
          have "s \<sim>. d .\<sim>\<^sub>\<Delta> ?s1" using set_procs_to_normal_presrv_lcrsp_new
            using p0 p1 p2 p3 by blast 
          with b1 show ?thesis using vpeq_part_procs_def
            by (metis (no_types, lifting) State.update_convs(2) StateR.select_convs(1) 
                StateR.select_convs(2) StateR.select_convs(3) StateR.surjective) 
        next
          assume b0: "m \<noteq> NORMAL"
          show ?thesis
            proof(cases "part_mode (the ((partitions s) (current s))) = NORMAL")
              assume c0: "part_mode (the ((partitions s) (current s))) = NORMAL"
              let ?s1 = "remove_partition_resources s (current s)"
              from a0 a1 b0 c0 have c1: "s' = ?s1\<lparr>partitions := (partitions s) (current ?s1 := 
                  Some ((the ((partitions s) (current s)))\<lparr>part_mode := m\<rparr>))\<rparr>"
                  by (smt State.select_convs(1) State.update_convs(2) StateR.surjective) 
              have "s \<sim>. d .\<sim>\<^sub>\<Delta> ?s1" using remove_partition_resources_presrv_lcrsp_new
                using p0 p1 p2 p3 by blast 
              with c1 show ?thesis using vpeq_part_procs_def
                by (metis (no_types, lifting) State.update_convs(2) StateR.select_convs(1) 
                    StateR.select_convs(2) StateR.select_convs(3) StateR.surjective) 
            next
              assume c0: "\<not> (part_mode (the ((partitions s) (current s))) = NORMAL)"
              from a0 a1 b0 c0 have c1: "s' = s\<lparr>partitions := (partitions s) (current s := 
                  Some ((the ((partitions s) (current s)))\<lparr>part_mode := m\<rparr>))\<rparr>"
                  by (smt State.select_convs(1) State.update_convs(2) StateR.surjective) 
              then show ?thesis using vpeq_part_procs_def
                by (metis (no_types, lifting) State.update_convs(2) StateR.select_convs(1) 
                    StateR.select_convs(2) StateR.select_convs(3) StateR.surjective) 
            qed
        qed
    next
      assume a0: "\<not> ((partconf sysconf) (current s) \<noteq> None \<and> (partitions s) (current s) \<noteq> None \<and>
          \<not> (part_mode (the ((partitions s) (current s))) = COLD_START \<and> m = WARM_START))"
      with p4 have "s' = s" using set_partition_modeR_def by auto
      then show ?thesis by (simp add: vpeq_part_procs_reflexive_lemma) 
    qed

  lemma set_part_modeR_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Set_Partition_Mode p))"
    using set_part_modeR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv 
      exec_eventR_def nintf_neq EventR.simps Hypercall'.simps(411) 
      domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by auto 

subsubsection{*proving "schedule" *}
  lemma scheduleR_presrv_lcrsp_new:
      assumes p2:"(scheduler sysconf) \<setminus>\<leadsto> d"
        and   p3:"s' \<in> scheduleR sysconf s"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    using non_interference1_def p2 schedeler_intf_all_help by auto

  lemma scheduleR_presrv_lcrsp_new_e: "local_respect_new_e (sys' Schedule)"
    using scheduleR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv 
      exec_eventR_def nintf_neq EventR.simps Hypercall'.simps(411) 
      domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by auto 

subsubsection{*proving "Transfer_Sampling_Message"*}
  lemma trans_smpl_msgR_presrv_lcrsp_new:
      assumes p3:"s' = transf_sampling_msgR s c"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using transf_sampling_msgR_def transf_sampling_msg_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        State.update_convs(1) State.update_convs(2) State.update_convs(3) State.update_convs(4) 
        StateR.select_convs(1) StateR.select_convs(2) StateR.select_convs(3) StateR.surjective p3 by fastforce 
    qed

  lemma trans_smpl_msgR_presrv_lcrsp_new_e: "local_respect_new_e (sys' (Transfer_Sampling_Message c))"
    using trans_smpl_msgR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv 
      exec_eventR_def nintf_neq EventR.simps System_EventR.simps
      domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by fastforce 

subsubsection{*proving "Transfer_Queuing_Message"*}
  lemma trans_que_msg_mlostR_presrv_lcrsp_new:
      assumes p3:"s' = transf_queuing_msg_maylostR sysconf s c"
      shows   "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
    proof -
      show ?thesis using transf_queuing_msg_maylostR_def transf_queuing_msg_maylost_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def 
        State.update_convs(1) State.update_convs(2) State.update_convs(3) State.update_convs(4) 
        StateR.select_convs(1) StateR.select_convs(2) StateR.select_convs(3) StateR.surjective p3 by fastforce 
    qed

  lemma trans_que_msg_mlostR_presrv_lcrsp_new_e: "local_respect_new_e (sys' (Transfer_Queuing_Message c))"
    using trans_que_msg_mlostR_presrv_lcrsp_new local_respect_new_e_def case_prod_conv 
      exec_eventR_def nintf_neq EventR.simps System_EventR.simps
      domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by fastforce 

subsection{* new events preserve "local respect" on new state variables *} 
lemma create_process_vpeq_part_procs:
    assumes p0: "reachable0 s"
      and   p1: "is_a_partition sysconf (current s)"
      and   p2: "is_a_partition sysconf d"
      and   p3: "current s \<noteq> d"
      and  p4: "s' = fst (create_process s pri)"
    shows "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" 
    proof(clarsimp simp:vpeq_part_procs_def, rule conjI)
      from p3 p4 show "procs s d = procs s' d" using create_process_def 
        by (smt StateR.select_convs(1) StateR.surjective StateR.update_convs(1) 
          StateR.update_convs(3) eq_fst_iff fun_upd_apply) 
    next
      show "(\<forall>p. proc_state s (d, p) = proc_state s' (d, p)) \<and> cur_proc_part s d = cur_proc_part s' d"
        proof(rule conjI)
          from p3 p4 show "\<forall>p. proc_state s (d, p) = proc_state s' (d, p)" using create_process_def
            by (smt Pair_inject StateR.select_convs(3) StateR.surjective StateR.update_convs(3) fstI fun_upd_apply)
          from p3 p4 show "cur_proc_part s d = cur_proc_part s' d" using create_process_def
            by (metis (no_types, lifting) StateR.select_convs(2) StateR.surjective 
              StateR.update_convs(1) StateR.update_convs(3) fstI)
        qed
    qed

lemma create_process_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Create_Process p))"
  using create_process_vpeq_part_procs local_respect_new_e_def case_prod_conv 
    exec_eventR_def nintf_neq EventR.simps Hypercall'.simps(411) 
    domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by auto 

lemma set_process_priority_vpeq_part_procs:
    assumes p0: "reachable0 s"
      and   p1: "is_a_partition sysconf (current s)"
      and   p2: "is_a_partition sysconf d"
      and   p3: "current s \<noteq> d"
      and  p4: "s' = set_process_priority s p pri"
    shows "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" 
    proof(clarsimp simp:vpeq_part_procs_def, rule conjI)
      from p3 p4 show "procs s d = procs s' d" using set_process_priority_def by simp
    next
      show "(\<forall>p. proc_state s (d, p) = proc_state s' (d, p)) \<and> cur_proc_part s d = cur_proc_part s' d"
        proof(rule conjI)
          from p3 p4 show "\<forall>p. proc_state s (d, p) = proc_state s' (d, p)"
            using set_process_priority_def by simp
          from p3 p4 show "cur_proc_part s d = cur_proc_part s' d" using create_process_def
            using set_process_priority_def by simp
        qed
    qed

lemma set_process_priority_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Set_Priority p pri))"
  using set_process_priority_vpeq_part_procs local_respect_new_e_def case_prod_conv 
    exec_eventR_def nintf_neq EventR.simps Hypercall'.simps(411) 
    domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by auto

lemma start_process_vpeq_part_procs:
    assumes p0: "reachable0 s"
      and   p1: "is_a_partition sysconf (current s)"
      and   p2: "is_a_partition sysconf d"
      and   p3: "current s \<noteq> d"
      and  p4: "s' = start_process s p"
    shows "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" 
    proof(clarsimp simp:vpeq_part_procs_def, rule conjI)
      from p3 p4 show "procs s d = procs s' d" using start_process_def by simp
    next
      show "(\<forall>p. proc_state s (d, p) = proc_state s' (d, p)) \<and> cur_proc_part s d = cur_proc_part s' d"
        proof(rule conjI)
          from p3 p4 show "\<forall>p. proc_state s (d, p) = proc_state s' (d, p)"
            using start_process_def by simp
          from p3 p4 show "cur_proc_part s d = cur_proc_part s' d" using create_process_def
            using start_process_def by simp
        qed
    qed

lemma start_process_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Start_Process p))"
  using start_process_vpeq_part_procs local_respect_new_e_def case_prod_conv 
    exec_eventR_def nintf_neq EventR.simps Hypercall'.simps(411) 
    domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by auto

lemma stop_process_vpeq_part_procs:
    assumes p0: "reachable0 s"
      and   p1: "is_a_partition sysconf (current s)"
      and   p2: "is_a_partition sysconf d"
      and   p3: "current s \<noteq> d"
      and  p4: "s' = stop_process s p"
    shows "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" 
    proof(clarsimp simp:vpeq_part_procs_def, rule conjI)
      from p3 p4 show "procs s d = procs s' d" using stop_process_def by simp
    next
      show "(\<forall>p. proc_state s (d, p) = proc_state s' (d, p)) \<and> cur_proc_part s d = cur_proc_part s' d"
        proof(rule conjI)
          from p3 p4 show "\<forall>p. proc_state s (d, p) = proc_state s' (d, p)"
            using stop_process_def by simp
          from p3 p4 show "cur_proc_part s d = cur_proc_part s' d" using create_process_def
            using stop_process_def by simp
        qed
    qed

lemma stop_process_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Stop_Process p))"
  using stop_process_vpeq_part_procs local_respect_new_e_def case_prod_conv 
    exec_eventR_def nintf_neq EventR.simps Hypercall'.simps(411) 
    domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by auto

lemma suspend_process_vpeq_part_procs:
    assumes p0: "reachable0 s"
      and   p1: "is_a_partition sysconf (current s)"
      and   p2: "is_a_partition sysconf d"
      and   p3: "current s \<noteq> d"
      and  p4: "s' = suspend_process s p"
    shows "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" 
    proof(clarsimp simp:vpeq_part_procs_def, rule conjI)
      from p3 p4 show "procs s d = procs s' d" using suspend_process_def by simp
    next
      show "(\<forall>p. proc_state s (d, p) = proc_state s' (d, p)) \<and> cur_proc_part s d = cur_proc_part s' d"
        proof(rule conjI)
          from p3 p4 show "\<forall>p. proc_state s (d, p) = proc_state s' (d, p)"
            using suspend_process_def by simp
          from p3 p4 show "cur_proc_part s d = cur_proc_part s' d" using create_process_def
            using suspend_process_def by simp
        qed
    qed

lemma suspend_process_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Suspend_Process p))"
  using suspend_process_vpeq_part_procs local_respect_new_e_def case_prod_conv 
    exec_eventR_def nintf_neq EventR.simps Hypercall'.simps(411) 
    domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by auto

lemma resume_process_vpeq_part_procs:
    assumes p0: "reachable0 s"
      and   p1: "is_a_partition sysconf (current s)"
      and   p2: "is_a_partition sysconf d"
      and   p3: "current s \<noteq> d"
      and  p4: "s' = resume_process s p"
    shows "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" 
    proof(clarsimp simp:vpeq_part_procs_def, rule conjI)
      from p3 p4 show "procs s d = procs s' d" using resume_process_def by simp
    next
      show "(\<forall>p. proc_state s (d, p) = proc_state s' (d, p)) \<and> cur_proc_part s d = cur_proc_part s' d"
        proof(rule conjI)
          from p3 p4 show "\<forall>p. proc_state s (d, p) = proc_state s' (d, p)"
            using resume_process_def by simp
          from p3 p4 show "cur_proc_part s d = cur_proc_part s' d" using create_process_def
            using resume_process_def by simp
        qed
    qed

lemma resume_process_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Resume_Process p))"
  using resume_process_vpeq_part_procs local_respect_new_e_def case_prod_conv 
    exec_eventR_def nintf_neq EventR.simps Hypercall'.simps(411) 
    domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by auto

lemma get_process_status_vpeq_part_procs:
    assumes p0: "reachable0 s"
      and   p1: "is_a_partition sysconf (current s)"
      and   p2: "is_a_partition sysconf d"
      and   p3: "current s \<noteq> d"
      and  p4: "s' = fst (get_process_status s p)"
    shows "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" 
    proof(clarsimp simp:vpeq_part_procs_def, rule conjI)
      from p3 p4 show "procs s d = procs s' d" using get_process_status_def by simp
    next
      show "(\<forall>p. proc_state s (d, p) = proc_state s' (d, p)) \<and> cur_proc_part s d = cur_proc_part s' d"
        proof(rule conjI)
          from p3 p4 show "\<forall>p. proc_state s (d, p) = proc_state s' (d, p)"
            using get_process_status_def by simp
          from p3 p4 show "cur_proc_part s d = cur_proc_part s' d" using create_process_def
            using get_process_status_def by simp
        qed
    qed

lemma get_process_status_presrv_lcrsp_new_e: "local_respect_new_e (hyperc' (Get_Process_Status p))"
  using get_process_status_vpeq_part_procs local_respect_new_e_def case_prod_conv 
    exec_eventR_def nintf_neq EventR.simps Hypercall'.simps(411) 
    domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by auto


lemma schedule_process_vpeq_part_procs:
    assumes p0: "reachable0 s"
      and   p1: "is_a_partition sysconf (current s)"
      and   p2: "is_a_partition sysconf d"
      and   p3: "current s \<noteq> d"
      and  p4: "s' \<in> schedule_process s"
    shows "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" 
    proof -
      let ?s' = "setRun2Ready s"
      let ?readyprs = "{p. p\<in>the (procs ?s' (current ?s')) \<and> 
                              state (the (proc_state ?s' (current ?s',p))) = READY}"
      show ?thesis
        proof(cases "is_a_partition sysconf (current s) \<and> part_mode (the ((partitions s) (current s))) = NORMAL")
          assume a0: "is_a_partition sysconf (current s) \<and> part_mode (the ((partitions s) (current s))) = NORMAL"
          let ?s' = "setRun2Ready s"
          let ?readyprs = "{p. p\<in>the (procs ?s' (current ?s')) \<and> 
                                  state (the (proc_state ?s' (current ?s',p))) = READY}"
          let ?selp = "SOME p. p\<in>{x. state (the (proc_state ?s' (current ?s',x))) = READY \<and>
                                                         (\<forall>y\<in>?readyprs. priority (the (proc_state ?s' (current ?s',x))) \<ge>
                                                                      priority (the (proc_state ?s' (current ?s',y))))}"
          let ?st = "the ((proc_state ?s') (current ?s', ?selp))"
          let ?proc_st = "proc_state ?s'"
          let ?cur_pr = "cur_proc_part ?s'"
          from a0 have a1: "schedule_process s = {?s'\<lparr>proc_state := ?proc_st ((current ?s', ?selp) := Some (?st\<lparr>state := RUNNING\<rparr>)),
                                           cur_proc_part := ?cur_pr(current ?s' := Some ?selp)\<rparr>}"
            using schedule_process_def [of s] by smt
          from p2 have b2: "vpeq_part_procs s d ?s'" using setRun2Ready_def vpeq_part_procs_def
            proof -
              obtain nn :: "StateR \<Rightarrow> nat \<Rightarrow> StateR \<Rightarrow> nat" where
                f1: "\<forall>s n sa. (\<not> (s \<sim>. n .\<sim>\<^sub>\<Delta> sa) \<or> \<not> is_a_partition sysconf n \<or> procs s n = procs sa n 
                  \<and> (\<forall>na. proc_state s (n, na) = proc_state sa (n, na)) \<and> cur_proc_part s n = cur_proc_part sa n) 
                  \<and> (s \<sim>. n .\<sim>\<^sub>\<Delta> sa \<or> is_a_partition sysconf n \<and> (procs s n \<noteq> procs sa n 
                  \<or> proc_state s (n, nn sa n s) \<noteq> proc_state sa (n, nn sa n s) \<or> cur_proc_part s n \<noteq> cur_proc_part sa n))"
                using vpeq_part_procs_def by moura
              have f2: "\<forall>s. if \<not> is_a_partition sysconf (current s) \<or> cur_proc_part s (current s) = None 
                then setRun2Ready s = s else setRun2Ready s = s \<lparr>cur_proc_part := (cur_proc_part s)(current s := None), 
                proc_state := proc_state s ((current s, the (cur_proc_part s (current s))) 
                \<mapsto> the (proc_state s (current s, the (cur_proc_part s (current s)))) \<lparr>state := READY\<rparr>)\<rparr>"
                by (metis (no_types) setRun2Ready_def)
              { assume "setRun2Ready s \<noteq> s"
                then have "is_a_partition sysconf (current s) \<and> cur_proc_part s (current s) \<noteq> None"
                  using f2 by metis
                then have "\<not> is_a_partition sysconf d \<or> procs s d = procs (setRun2Ready s) d 
                  \<and> proc_state s (d, nn (setRun2Ready s) d s) = proc_state (setRun2Ready s) (d, nn (setRun2Ready s) d s) 
                  \<and> cur_proc_part s d = cur_proc_part (setRun2Ready s) d"
                  using f2 p3 by auto }
              then have "\<not> is_a_partition sysconf d \<or> procs s d = procs (setRun2Ready s) d 
                  \<and> proc_state s (d, nn (setRun2Ready s) d s) = proc_state (setRun2Ready s) (d, nn (setRun2Ready s) d s) 
                  \<and> cur_proc_part s d = cur_proc_part (setRun2Ready s) d"
                by (metis (no_types))
              then show ?thesis
                using f1 by auto
            qed 
           
          have b4: "current s = current ?s'" using setRun2Ready_def
            by (metis (no_types, lifting) State.ext_inject StateR.surjective
              StateR.update_convs(2) StateR.update_convs(3))
          with p3 a1 have b3: "vpeq_part_procs ?s' d s'"
            apply(clarsimp simp:vpeq_part_procs_def)
            apply(rule conjI)
            proof -
              show "procs ?s' d = procs s' d"
                by (smt StateR.select_convs(1) StateR.surjective StateR.update_convs(2) 
                    StateR.update_convs(3) a0 p4 schedule_process_def singletonD) 
              show "(\<forall>p. proc_state ?s' (d, p) = proc_state s' (d, p)) \<and> cur_proc_part ?s' d = cur_proc_part s' d"
                proof(rule conjI)
                  show "\<forall>p. proc_state ?s' (d, p) = proc_state s' (d, p)"
                    by (smt StateR.select_convs(3) StateR.surjective StateR.update_convs(2) 
                        StateR.update_convs(3) b4 a0 fun_upd_other p3 p4 prod.inject schedule_process_def singletonD) 
                  show "cur_proc_part ?s' d = cur_proc_part s' d"
                    by (smt StateR.select_convs(2) StateR.surjective StateR.update_convs(2) 
                      StateR.update_convs(3) a0 b4 fun_upd_apply p3 p4 schedule_process_def singletonD) 
                qed
            qed
          with b2 show ?thesis using vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma by blast 
      next
        assume a0: "\<not> (is_a_partition sysconf (current s) \<and> part_mode (the ((partitions s) (current s))) = NORMAL)"
        then show ?thesis using schedule_process_def p4 singletonD vpeq_part_procs_reflexive_lemma by auto
      qed
  qed

lemma schedule_process_presrv_lcrsp_new_e: "local_respect_new_e (sys' Schedule_Process)"
  using schedule_process_vpeq_part_procs local_respect_new_e_def case_prod_conv 
    exec_eventR_def nintf_neq EventR.simps Hypercall'.simps(411) 
    domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeq_part_procs_def by auto


subsection{* Concrete unwinding condition of "local respect" *}    
subsubsection{*proving "create sampling port" satisfying the "local respect" property*}

  lemma crt_smpl_portR_presrv_lcrsp_e: "local_respect_e (hyperc' (Create_Sampling_Port pn))"
    using crt_smpl_portR_presrv_lcrsp_new_e local_respect_evt_ref crt_smpl_port_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "write sampling message" satisfying the "local respect" property*}

  lemma write_smpl_msgR_presrv_lcrsp_e: "local_respect_e (hyperc' (Write_Sampling_Message p m))"
    using write_smpl_msgR_presrv_lcrsp_new_e local_respect_evt_ref write_smpl_msg_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "read sampling message" satisfying the "local respect" property*}

  lemma read_smpl_msgR_presrv_lcrsp_e: "local_respect_e (hyperc' (Read_Sampling_Message p))"
    using read_smpl_msgR_presrv_lcrsp_new_e local_respect_evt_ref read_smpl_msg_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "get sampling portid" satisfying the "local respect" property*}

  lemma get_smpl_pidR_presrv_lcrsp_e: "local_respect_e (hyperc' (Get_Sampling_Portid p))"
    using get_smpl_pidR_presrv_lcrsp_new_e local_respect_evt_ref get_smpl_pid_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "get sampling port status" satisfying the "local respect" property*}

  lemma get_smpl_pstsR_presrv_lcrsp_e: "local_respect_e (hyperc' (Get_Sampling_Portstatus p))"
    using get_smpl_pstsR_presrv_lcrsp_new_e local_respect_evt_ref get_smpl_psts_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "create queuing port" satisfying the "local respect" property*}

  lemma crt_que_portR_presrv_lcrsp_e: "local_respect_e (hyperc' (Create_Queuing_Port p))"
    using crt_que_portR_presrv_lcrsp_new_e local_respect_evt_ref crt_que_port_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "send queuing message(may lost)" satisfying the "local respect" property*}
  
  lemma snd_que_msg_lstR_presrv_lcrsp_e: "local_respect_e (hyperc' (Send_Queuing_Message p m))"
    using snd_que_msg_lstR_presrv_lcrsp_new_e local_respect_evt_ref snd_que_msg_lst_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "receive queuing message" satisfying the "local respect" property*}

  lemma rec_que_msgR_presrv_lcrsp_e: "local_respect_e (hyperc' (Receive_Queuing_Message p))"
    using rec_que_msgR_presrv_lcrsp_new_e local_respect_evt_ref rec_que_msg_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "get queuing portid" satisfying the "local respect" property*}

  lemma get_que_pidR_presrv_lcrsp_e: "local_respect_e (hyperc' (Get_Queuing_Portid p))"
    using get_que_pidR_presrv_lcrsp_new_e local_respect_evt_ref get_que_pid_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "get queuing port status" satisfying the "local respect" property*}

  lemma get_que_pstsR_presrv_lcrsp_e: "local_respect_e (hyperc' (Get_Queuing_Portstatus p))"
    using get_que_pstsR_presrv_lcrsp_new_e local_respect_evt_ref get_que_psts_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "clear queuing port" satisfying the "local respect" property*}

  lemma clr_que_portR_presrv_lcrsp_e: "local_respect_e (hyperc' (Clear_Queuing_Port p))"
    using clr_que_portR_presrv_lcrsp_new_e local_respect_evt_ref clr_que_port_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "get partition statue" satisfying the "local respect" property*}

  lemma get_part_statusR_presrv_lcrsp_e: "local_respect_e (hyperc' Get_Partition_Status)"
    using get_part_statusR_presrv_lcrsp_new_e local_respect_evt_ref get_part_status_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "set partition mode" satisfying the "local respect" property*}

  lemma set_part_modeR_presrv_lcrsp_e: "local_respect_e (hyperc' (Set_Partition_Mode p))"
    using set_part_modeR_presrv_lcrsp_new_e local_respect_evt_ref set_part_mode_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "schedule" satisfying the "local respect" property*}

  lemma scheduleR_presrv_lcrsp_e: "local_respect_e (sys' Schedule)"
    using scheduleR_presrv_lcrsp_new_e local_respect_evt_ref schedule_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "Transfer_Sampling_Message" satisfying the "local respect" property*}

  lemma trans_smpl_msgR_presrv_lcrsp_e: "local_respect_e (sys' (Transfer_Sampling_Message c))"
    using trans_smpl_msgR_presrv_lcrsp_new_e local_respect_evt_ref trans_smpl_msg_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "Transfer_Queuing_Message" satisfying the "local respect" property*}

  lemma trans_que_msg_mlostR_presrv_lcrsp_e: "local_respect_e (sys' (Transfer_Queuing_Message c))"
    using trans_que_msg_mlostR_presrv_lcrsp_new_e local_respect_evt_ref trans_que_msg_mlost_presrv_lcrsp_e eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "Create_process" satisfying the "local respect" property*}

  lemma create_process_presrv_lcrsp_e: "local_respect_e (hyperc' (Create_Process p))"
    using create_process_presrv_lcrsp_new_e local_respect_evt_ref eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "Set_Process_Priority" satisfying the "local respect" property*}
  
  lemma set_process_priority_presrv_lcrsp_e: "local_respect_e (hyperc' (Set_Priority p pri))"
    using set_process_priority_presrv_lcrsp_new_e local_respect_evt_ref eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "Start_Process" satisfying the "local respect" property*}
  
  lemma start_process_presrv_lcrsp_e: "local_respect_e (hyperc' (Start_Process p))"
    using start_process_presrv_lcrsp_new_e local_respect_evt_ref eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "Stop_Process" satisfying the "local respect" property*}
  
  lemma stop_process_presrv_lcrsp_e: "local_respect_e (hyperc' (Stop_Process p))"
    using stop_process_presrv_lcrsp_new_e local_respect_evt_ref eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "Suspend_Process" satisfying the "local respect" property*}
  
  lemma suspend_process_presrv_lcrsp_e: "local_respect_e (hyperc' (Suspend_Process p))"
    using suspend_process_presrv_lcrsp_new_e local_respect_evt_ref eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "Resume_Process" satisfying the "local respect" property*}
  
  lemma resume_process_presrv_lcrsp_e: "local_respect_e (hyperc' (Resume_Process p))"
    using resume_process_presrv_lcrsp_new_e local_respect_evt_ref eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "Get_Process_Status" satisfying the "local respect" property*}
  
  lemma get_process_status_presrv_lcrsp_e: "local_respect_e (hyperc' (Get_Process_Status p))"
    using get_process_status_presrv_lcrsp_new_e local_respect_evt_ref eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving "Schedule_process" satisfying the "local respect" property*}
  
  lemma schedule_process_presrv_lcrsp_e: "local_respect_e (sys' Schedule_Process)"
    using schedule_process_presrv_lcrsp_new_e local_respect_evt_ref eR_def
      SK_TopSpec.local_respect_all_evt local_respect local_respect_new_evt_ref by blast

subsubsection{*proving the "local respect" property*}
  theorem local_respect:local_respect
  proof -
      {
        fix e
        have "local_respect_e e"
        proof(induct e)
          case (hyperc' x) show ?case 
          proof(induct x)
            case (Create_Sampling_Port x) show ?case
              by (simp add: crt_smpl_portR_presrv_lcrsp_e) 
            case (Write_Sampling_Message x y) show ?case
              by (simp add: write_smpl_msgR_presrv_lcrsp_e) 
            case (Read_Sampling_Message x) show ?case
              by (simp add: read_smpl_msgR_presrv_lcrsp_e) 
            case (Get_Sampling_Portid x) show ?case 
              by (simp add: get_smpl_pidR_presrv_lcrsp_e)
            case (Get_Sampling_Portstatus x) show ?case
              by (simp add: get_smpl_pstsR_presrv_lcrsp_e)
            case (Create_Queuing_Port x) show ?case 
              by (simp add: crt_que_portR_presrv_lcrsp_e)
            case (Send_Queuing_Message x y) show ?case
              by (simp add: snd_que_msg_lstR_presrv_lcrsp_e)
            case (Receive_Queuing_Message x) show ?case
              by (simp add: rec_que_msgR_presrv_lcrsp_e)
            case (Get_Queuing_Portid x) show ?case
              by (simp add: get_que_pidR_presrv_lcrsp_e)
            case (Get_Queuing_Portstatus x) show ?case
              by (simp add: get_que_pstsR_presrv_lcrsp_e)
            case (Clear_Queuing_Port x) show ?case
              by (simp add: clr_que_portR_presrv_lcrsp_e)
            case (Set_Partition_Mode x) show ?case
              by (simp add: set_part_modeR_presrv_lcrsp_e)
            case (Get_Partition_Status) show ?case
              by (simp add: get_part_statusR_presrv_lcrsp_e)
            case (Create_Process x) show ?case
              by (simp add: create_process_presrv_lcrsp_e)
            case (Start_Process x1) show ?case
              by (simp add: start_process_presrv_lcrsp_e)
            case (Stop_Process x1) show ?case
              by (simp add: stop_process_presrv_lcrsp_e)
            case (Resume_Process x1) show ?case
              by (simp add: resume_process_presrv_lcrsp_e)
            case (Suspend_Process x1) show ?case
              by (simp add: suspend_process_presrv_lcrsp_e)
            case (Set_Priority x1 y1) show ?case
              by (simp add: set_process_priority_presrv_lcrsp_e)
            case (Get_Process_Status x1) show ?case
              by (simp add: get_process_status_presrv_lcrsp_e)
          qed
        case (sys' x) show ?case
          proof(induct x)
            case (Schedule) show ?case
              by (simp add: scheduleR_presrv_lcrsp_e) 
            case (Transfer_Sampling_Message c) show ?case
              by (simp add: trans_smpl_msgR_presrv_lcrsp_e)
            case (Transfer_Queuing_Message c) show ?case
              by (simp add: trans_que_msg_mlostR_presrv_lcrsp_e) 
            case (Schedule_Process) show ?case
              by (simp add: schedule_process_presrv_lcrsp_e) 
          qed
        qed
      }
      then show ?thesis using local_respect_all_evt by simp
    qed

subsection{* existing events preserve "step consistent" on new state variables *} 

  lemma crt_smpl_portR_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = fst (create_sampling_portR sysconf s pname)"
        and   p8:"t' = fst (create_sampling_portR sysconf t pname)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'" 
    proof -
      from p7 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" using create_sampling_portR_def create_sampling_port_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        crt_smpl_portR_presrv_lcrsp_new by blast 
      moreover
      from p8 have pp2:  "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" using crt_smpl_portR_presrv_lcrsp_new by blast 
      with pp1 show ?thesis 
        by (meson p3 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma) 
    qed

  lemma crt_smpl_portR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Create_Sampling_Port pn))"
    using crt_smpl_portR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case Hypercall'.case State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma wrt_smpl_msgR_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = fst (write_sampling_messageR s pid m)"
        and   p8:"t' = fst (write_sampling_messageR t pid m)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p7 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" using write_smpl_msgR_presrv_lcrsp_new by presburger
      moreover
      from p8 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" using write_smpl_msgR_presrv_lcrsp_new by presburger
      with pp1 show ?thesis 
        by (meson p3 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma) 
    qed

  lemma wrt_smpl_msgR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Write_Sampling_Message p m))"
    using wrt_smpl_msgR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(2) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma read_smpl_msgR_presrv_wk_stp_cons_new:
      assumes p1:"s \<sim>. d .\<sim> t"
        and   p2:"s' = fst (read_sampling_messageR s pid)"
        and   p3:"t' = fst (read_sampling_messageR t pid)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"  
    proof -
      from p2 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" using read_smpl_msgR_presrv_lcrsp_new by presburger
      moreover
      from p3 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" using read_smpl_msgR_presrv_lcrsp_new by presburger
      with pp1 show ?thesis 
        by (meson p1 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma) 
    qed

  lemma read_smpl_msgR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Read_Sampling_Message p))"
    using read_smpl_msgR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(3) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma get_smpl_pidR_presrv_wk_stp_cons_new:
      assumes p1:"s \<sim>. d .\<sim> t"
        and   p2:"s' = fst (get_sampling_port_idR sysconf s pname)"
        and   p3:"t' = fst (get_sampling_port_idR sysconf t pname)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'" 
    proof -
      from p2 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" using get_smpl_pidR_presrv_lcrsp_new by presburger
      moreover
      from p3 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" using get_smpl_pidR_presrv_lcrsp_new by presburger
      with pp1 show ?thesis 
        by (meson p1 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma get_smpl_pidR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Get_Sampling_Portid p))"
    using get_smpl_pidR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(4) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma get_smpl_pstsR_presrv_wk_stp_cons_new:
      assumes p1:"s \<sim>. d .\<sim> t"
        and   p2:"s' = fst (get_sampling_port_statusR sysconf s pid)"
        and   p3:"t' = fst (get_sampling_port_statusR sysconf t pid)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p2 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" 
        by (simp add: get_smpl_pstsR_presrv_lcrsp_new)
      moreover
      from p3 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'"
        by (simp add: get_smpl_pstsR_presrv_lcrsp_new)
      with pp1 show ?thesis 
        by (meson p1 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma get_smpl_pstsR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Get_Sampling_Portstatus p))"
    using get_smpl_pstsR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(5) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma crt_que_portR_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = fst (create_queuing_portR sysconf s pname)"
        and   p8:"t' = fst (create_queuing_portR sysconf t pname)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
   proof -
      from p7 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
        by (simp add: crt_que_portR_presrv_lcrsp_new)
      moreover
      from p8 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" by (simp add: crt_que_portR_presrv_lcrsp_new)
      with pp1 show ?thesis 
        by (meson p3 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma crt_que_portR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Create_Queuing_Port p))"
    using crt_que_portR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(6) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma snd_que_msg_lstR_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = fst (send_queuing_message_maylostR sysconf s pid m)"
        and   p8:"t' = fst (send_queuing_message_maylostR sysconf t pid m)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p7 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
        by (simp add: snd_que_msg_lstR_presrv_lcrsp_new)
      moreover
      from p8 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" by (simp add: snd_que_msg_lstR_presrv_lcrsp_new)
      with pp1 show ?thesis 
        by (meson p3 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma snd_que_msg_lstR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Send_Queuing_Message p m))"
    using snd_que_msg_lstR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(7) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma rec_que_msgR_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = fst (receive_queuing_messageR s pid)"
        and   p8:"t' = fst (receive_queuing_messageR t pid)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p7 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
        using rec_que_msgR_presrv_lcrsp_new by blast
      moreover
      from p8 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" 
        using rec_que_msgR_presrv_lcrsp_new by blast
      with pp1 show ?thesis 
        by (meson p3 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma rec_que_msgR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Receive_Queuing_Message p))"
    using rec_que_msgR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(8) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma get_que_pidR_presrv_wk_stp_cons_new:
      assumes p1:"s \<sim>. d .\<sim> t"
        and   p2:"s' = fst (get_queuing_port_idR sysconf s pname)"
        and   p3:"t' = fst (get_queuing_port_idR sysconf t pname)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p2 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
        by (simp add: get_que_pidR_presrv_lcrsp_new)
      moreover
      from p3 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" 
        by (simp add: get_que_pidR_presrv_lcrsp_new)
      with pp1 show ?thesis 
        by (meson p1 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma get_que_pidR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Get_Queuing_Portid p))"
    using get_que_pidR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(9) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma get_que_pstsR_presrv_wk_stp_cons_new:
      assumes p1:"s \<sim>. d .\<sim> t"
        and   p2:"s' = fst (get_queuing_port_statusR sysconf s pid)"
        and   p3:"t' = fst (get_queuing_port_statusR sysconf t pid)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p2 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
        by (simp add: get_que_pstsR_presrv_lcrsp_new)
      moreover
      from p3 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" 
        by (simp add: get_que_pstsR_presrv_lcrsp_new)
      with pp1 show ?thesis 
        by (meson p1 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma get_que_pstsR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Get_Queuing_Portstatus p))"
    using get_que_pstsR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(10) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma clr_que_portR_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = clear_queuing_portR s pid"
        and   p8:"t' = clear_queuing_portR t pid"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p7 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
        by (simp add: clr_que_portR_presrv_lcrsp_new)
      moreover
      from p8 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'"
        by (simp add: clr_que_portR_presrv_lcrsp_new)
      with pp1 show ?thesis 
        by (meson p3 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma clr_que_portR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Clear_Queuing_Port p))"
    using clr_que_portR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(11) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma get_part_statusR_presrv_wk_stp_cons_new:
      assumes p1:"s \<sim>. d .\<sim> t"
        and   p2:"s' = fst (get_partition_statusR sysconf s)"
        and   p3:"t' = fst (get_partition_statusR sysconf t)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p2 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
        by (simp add: get_part_statusR_presrv_lcrsp_new)
      moreover
      from p3 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" 
        by (simp add: get_part_statusR_presrv_lcrsp_new)
      with pp1 show ?thesis 
        by (meson p1 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma get_part_statusR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' Get_Partition_Status)"
    using get_part_statusR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(13) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

  lemma scheduleR_presrv_wk_stp_cons_new:
      assumes p1:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p5:"(scheduler sysconf) \<leadsto> d"
        and   p6:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p7:"s' \<in> scheduleR sysconf s"
        and   p8:"t' \<in> scheduleR sysconf t"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p7 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'" using scheduleR_def schedule_def
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def 
        Collect_cong Pair_inject State.update_convs(1) State.update_convs(2) State.update_convs(3) 
        State.update_convs(4) StateR.select_convs(1) StateR.select_convs(3) 
        StateR.surjective p3 prod.collapse by fastforce 
      moreover
      from p8 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" using scheduleR_def schedule_def 
        abstract_state_def abstract_state_rev_def vpeqR_def vpeq_part_procs_def
        Collect_cong Pair_inject State.update_convs(1) State.update_convs(2) State.update_convs(3) 
        State.update_convs(4) StateR.select_convs(1) StateR.select_convs(3) 
        StateR.surjective p3 prod.collapse by fastforce 
      with pp1 show ?thesis 
        by (meson p3 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma scheduleR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (sys' Schedule)"
    using scheduleR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(2) System_EventR.case(1) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_sys event_enabledR_sys mem_Collect_eq singletonD vpeqR_def)

  lemma trans_smpl_msgR_presrv_wk_stp_cons_new:
      assumes p1:"is_a_transmitter sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = transf_sampling_msgR s c"
        and   p8:"t' = transf_sampling_msgR t c"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p7 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
        by (simp add: trans_smpl_msgR_presrv_lcrsp_new) 
      moreover
      from p8 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" 
        by (simp add: trans_smpl_msgR_presrv_lcrsp_new) 
      with pp1 show ?thesis 
        by (meson p3 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma trans_smpl_msgR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (sys' (Transfer_Sampling_Message c))"
    using trans_smpl_msgR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode 
      is_a_transmitter_def vpeq1_def vpeq_sched_def
      by (smt EventR.case(2) System_EventR.case(2) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_sys event_enabledR_sys mem_Collect_eq singletonD vpeqR_def)

  lemma trans_que_msg_mlostR_presrv_wk_stp_cons_new:
      assumes p1:"is_a_transmitter sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = transf_queuing_msg_maylostR sysconf s c"
        and   p8:"t' = transf_queuing_msg_maylostR sysconf t c"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p7 have pp1: "s \<sim>. d .\<sim>\<^sub>\<Delta> s'"
        by (simp add: trans_que_msg_mlostR_presrv_lcrsp_new)
      moreover
      from p8 have pp2: "t \<sim>. d .\<sim>\<^sub>\<Delta> t'" 
        by (simp add: trans_que_msg_mlostR_presrv_lcrsp_new)
      with pp1 show ?thesis 
        by (meson p3 vpeqR_def vpeq_part_procs_symmetric_lemma vpeq_part_procs_transitive_lemma)
    qed

  lemma trans_que_msg_mlostR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (sys' (Transfer_Queuing_Message c))"
    using trans_que_msg_mlostR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode 
      is_a_transmitter_def vpeq1_def vpeq_sched_def
      by (smt EventR.case(2) System_EventR.case(3) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_sys event_enabledR_sys mem_Collect_eq singletonD vpeqR_def)

  lemma set_procs_to_normal_presrv_wk_stp_cons_new:
    assumes p1:"is_a_partition sysconf d"
      and   p2:"reachable0 s \<and> reachable0 t"
      and   p3:"s \<sim>. d .\<sim> t"
      and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
      and   p5:"(current s) = d"
      and   p7:"s' = set_procs_to_normal s (current s)"
      and   p8:"t' = set_procs_to_normal t (current t)"
    shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'" 
    proof -
      from p1 p3 have a0: "(partitions s) d = (partitions t) d" 
         using vpeqR_def vpeq1_def vpeq_part_def abstract_state_def 
         by (metis (mono_tags, lifting) State.select_convs(2) is_a_scheduler_def 
             is_a_transmitter_def sche_imp_not_part trans_imp_not_part) 
      from p3 have a1: "vpeq_part_procs s d t" by (simp add: vpeqR_def)
      with p1 have a2: "(procs s) d = (procs t) d \<and>
                     (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p))" 
        by (simp add:vpeq_part_procs_def)
      from p4 have a3: "current s = current t" using vpeqR_def vpeq1_def
        by (simp add: abstract_state_def vpeq_sched_def) 
      from a2 p7 p8 have r1: "procs s' d = procs t' d" 
        using set_procs_to_normal_def by simp
      moreover
      have r2: "\<forall>p. (proc_state s') (d,p) = (proc_state t') (d,p)"
        proof -
        {
          fix p
          let ?psts = "the ((proc_state s) (d,p))"
          let ?pstt = "the ((proc_state t) (d,p))"
          let ?psts' = "the ((proc_state s') (d,p))"
          let ?pstt' = "the ((proc_state t') (d,p))"
          have "(proc_state s') (d,p) = (proc_state t') (d,p)"
            proof(cases "state ?psts = WAITING")
              assume c0: "state ?psts = WAITING"
              then have c1: "state ?pstt = WAITING"
                by (simp add: a2) 
              from p1 p5 p7 c0 have "?psts' = ?psts\<lparr>state:=READY\<rparr>" 
                using set_procs_to_normal_def StateR.select_convs(3) StateR.surjective 
                  StateR.update_convs(3) case_prod_conv option.sel by auto 
              moreover
              from p1 p5 p8 a3 c1 have "?pstt' = ?pstt\<lparr>state:=READY\<rparr>" 
                using set_procs_to_normal_def StateR.select_convs(3) StateR.surjective 
                  StateR.update_convs(3) case_prod_conv option.sel by auto 
              ultimately show ?thesis by (simp add: a2 a3 p7 p8 set_procs_to_normal_def) 
            next
              assume c0: "state ?psts \<noteq> WAITING"
              then have c1: "state ?pstt \<noteq> WAITING"
                by (simp add: a2) 
              from p1 p5 p7 c0 have "?psts' = ?psts" 
                using set_procs_to_normal_def by (simp add: StateR.surjective)
              moreover
              from p1 p5 p8 a3 c1 have "?pstt' = ?pstt" 
                using set_procs_to_normal_def by (simp add: StateR.surjective)
              ultimately show ?thesis by (simp add: a2 a3 p7 p8 set_procs_to_normal_def) 
            qed
        }
        then show ?thesis by auto
        qed
      moreover from p1 p3 p4 p5 p7 p8 a1 have "(cur_proc_part s') d = (cur_proc_part t') d" 
        using set_procs_to_normal_def StateR.select_convs(2) StateR.surjective 
        StateR.update_convs(3) vpeq_part_procs_def by auto
      ultimately show ?thesis using vpeqR_def
        by (simp add: vpeq_part_procs_def) 
    qed


  lemma remove_partition_resources_presrv_wk_stp_cons_new:
    assumes p1:"is_a_partition sysconf d"
      and   p2:"reachable0 s \<and> reachable0 t"
      and   p3:"s \<sim>. d .\<sim> t"
      and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
      and   p5:"(current s) = d"
      and   p7:"s' = remove_partition_resources s (current s)"
      and   p8:"t' = remove_partition_resources t (current t)"
    shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'" 
    proof -
      from p1 p3 have a0: "(partitions s) d = (partitions t) d" 
         using vpeqR_def vpeq1_def vpeq_part_def abstract_state_def 
         by (metis (mono_tags, lifting) State.select_convs(2) is_a_scheduler_def 
             is_a_transmitter_def sche_imp_not_part trans_imp_not_part) 
      from p3 have a1: "vpeq_part_procs s d t" by (simp add: vpeqR_def)
      with p1 have a2: "(procs s) d = (procs t) d \<and>
                     (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p))" 
        by (simp add:vpeq_part_procs_def)
      from p4 have a3: "current s = current t" using vpeqR_def vpeq1_def 
        by (simp add: abstract_state_def vpeq_sched_def) 
      from a2 p7 p8 have r1: "procs s' d = procs t' d" 
        using remove_partition_resources_def by (simp add: StateR.surjective a3 fun_upd_def) 
      moreover
      have r2: "\<forall>p. (proc_state s') (d,p) = (proc_state t') (d,p)" using remove_partition_resources_def
        using StateR.select_convs(3) StateR.surjective StateR.update_convs(3) a3 old.prod.case p5 p7 p8 by auto 
      moreover from p1 p3 p4 p5 p7 p8 a1 have "(cur_proc_part s') d = (cur_proc_part t') d"
        by (simp add: StateR.surjective remove_partition_resources_def vpeq_part_procs_def) 
      ultimately show ?thesis using vpeqR_def
        by (simp add: vpeq_part_procs_def) 
    qed

  lemma set_part_modeR_presrv_wk_stp_cons_new:
    assumes p1:"is_a_partition sysconf (current s)"
      and   p2:"reachable0 s \<and> reachable0 t"
      and   p3:"s \<sim>. d .\<sim> t"
      and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
      and   p5:"(current s) \<leadsto> d"
      and   p6:"s \<sim>. (current s) .\<sim> t"
      and   p7:"s' = set_partition_modeR sysconf s m"
      and   p8:"t' = set_partition_modeR sysconf t m"
    shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof(cases "is_a_partition sysconf d")
      assume a0:"is_a_partition sysconf d"
      from p3 have a1: "current s = current t"
            by (metis domain_of_eventR.simps(1) p4 sched_currentR_lemma) 
      show ?thesis
        proof(cases "current s = d")
          assume b0: "current s = d"
          with p3 a0 have b1: "(partitions s) d = (partitions t) d" 
            using vpeqR_def vpeq1_def vpeq_part_def abstract_state_def
            by (metis (mono_tags, lifting) State.select_convs(2) is_a_scheduler_def 
                is_a_transmitter_def sche_imp_not_part trans_imp_not_part) 
          from p3 a0 have b2: "vpeq_part_procs s d t" by (simp add: vpeqR_def)
          with p1 b0 have b3: "(procs s) d = (procs t) d \<and>
                         (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p))" by (simp add:vpeq_part_procs_def)
          let ?ps = "SOME p. p \<notin> the (procs s (current s))"
          let ?pt = "SOME p. p \<notin> the (procs t (current t))"
          show ?thesis
            proof(cases "(partconf sysconf) (current s) \<noteq> None \<and> (partitions s) (current s) \<noteq> None \<and>
                        \<not> (part_mode (the ((partitions s) (current s))) = COLD_START \<and> m = WARM_START)")
              assume c0: "(partconf sysconf) (current s) \<noteq> None \<and> (partitions s) (current s) \<noteq> None \<and>
                  \<not> (part_mode (the ((partitions s) (current s))) = COLD_START \<and> m = WARM_START)"
              with a1 b0 b1 have c1: "(partconf sysconf) (current t) \<noteq> None \<and> (partitions t) (current t) \<noteq> None \<and>
                  \<not> (part_mode (the ((partitions t) (current t))) = COLD_START \<and> m = WARM_START)"
                 by simp
              from c0 have c2: "s' = (let pts = partitions s;
                                  pstate = the (pts (current s));
                                  s' = (if m = NORMAL then 
                                          set_procs_to_normal s (current s) 
                                        else if part_mode (the ((partitions s) (current s))) = NORMAL then
                                          remove_partition_resources s (current s) 
                                        else s )
                                   in s'\<lparr>partitions := pts(current s' := Some (pstate\<lparr>part_mode := m\<rparr>))\<rparr>)"
                using set_partition_modeR_def Partition_State_Type.fold_congs(1) 
                  State.update_convs(2) StateR.surjective p7 by auto 
              from c1 have c3: "t' = (let pts = partitions t;
                                  pstate = the (pts (current t));
                                  s' = (if m = NORMAL then 
                                          set_procs_to_normal t (current t) 
                                        else if part_mode (the ((partitions t) (current t))) = NORMAL then
                                          remove_partition_resources t (current t) 
                                        else t )
                                   in s'\<lparr>partitions := pts(current s' := Some (pstate\<lparr>part_mode := m\<rparr>))\<rparr>)"
                using set_partition_modeR_def Partition_State_Type.fold_congs(1) 
                  State.update_convs(2) StateR.surjective p8 by auto 
              show ?thesis
                proof(cases "m = NORMAL")
                  assume d0: "m = NORMAL"
                  let ?s1 = "set_procs_to_normal s (current s)"
                  let ?t1 = "set_procs_to_normal t (current t)"
                  from c2 b0 d0 have d1: "s' = ?s1\<lparr>partitions := (partitions s) (current ?s1 := 
                      Some ((the ((partitions s) (current s)))\<lparr>part_mode := m\<rparr>))\<rparr>" 
                    by (smt State.select_convs(1) State.update_convs(2) StateR.surjective) 
                  from c3 b1 d0 have d2: "t' = ?t1\<lparr>partitions := (partitions t) (current ?t1 := 
                      Some ((the ((partitions t) (current t)))\<lparr>part_mode := m\<rparr>))\<rparr>" 
                    by (smt State.select_convs(1) State.update_convs(2) StateR.surjective) 
                  have "?s1 \<sim>. d .\<sim>\<^sub>\<Delta> ?t1" using set_procs_to_normal_presrv_wk_stp_cons_new
                    using b0 p1 p2 p4 p6 by blast 
                  with d1 d2 show ?thesis using vpeq_part_procs_def
                    by (simp add: StateR.surjective) 
                next
                  assume d0: "m \<noteq> NORMAL"
                  show ?thesis
                    proof(cases "part_mode (the ((partitions s) (current s))) = NORMAL")
                      assume e0: "part_mode (the ((partitions s) (current s))) = NORMAL"
                      with a1 b0 b1 have e1: "part_mode (the ((partitions t) (current t))) = NORMAL" 
                        by simp
                      let ?s1 = "remove_partition_resources s (current s)"
                      let ?t1 = "remove_partition_resources t (current t)"
                      from c2 b0 d0 e0 have e2: "s' = ?s1\<lparr>partitions := (partitions s) (current ?s1 := 
                          Some ((the ((partitions s) (current s)))\<lparr>part_mode := m\<rparr>))\<rparr>" 
                        by (smt State.select_convs(1) State.update_convs(2) StateR.surjective) 
                      from c3 b1 d0 e0 have e3: "t' = ?t1\<lparr>partitions := (partitions t) (current ?t1 := 
                          Some ((the ((partitions t) (current t)))\<lparr>part_mode := m\<rparr>))\<rparr>"
                          by (smt State.update_convs(2) StateR.surjective e1) 
                      have "?s1 \<sim>. d .\<sim>\<^sub>\<Delta> ?t1" using remove_partition_resources_presrv_wk_stp_cons_new
                        using b0 p1 p2 p4 p6 by blast 
                      with e2 e3 show ?thesis using vpeq_part_procs_def
                        by (simp add: StateR.surjective) 
                    next
                      assume e0: "\<not> (part_mode (the ((partitions s) (current s))) = NORMAL)"
                      with a1 b0 b1 have e1: "\<not> (part_mode (the ((partitions t) (current t))) = NORMAL)" 
                        by simp
                      from  c0 c2 d0 e0 have e2: "s' = s\<lparr>partitions := (partitions s) (current s := 
                        Some ((the ((partitions s) (current s)))\<lparr>part_mode := m\<rparr>))\<rparr>"
                        by (smt State.select_convs(1) State.update_convs(2) StateR.surjective)
                      from  c1 c3 d0 e1 have e3: "t' = t\<lparr>partitions := (partitions t) (current t := 
                        Some ((the ((partitions t) (current t)))\<lparr>part_mode := m\<rparr>))\<rparr>"
                        by (smt State.select_convs(1) State.update_convs(2) StateR.surjective)
                      with e2 show ?thesis using vpeq_part_procs_def State.update_convs(2) 
                          StateR.select_convs(1) StateR.select_convs(2) StateR.select_convs(3) 
                          StateR.surjective a0 b2 by auto 
                    qed
                qed
            next
              assume c0: "\<not> ((partconf sysconf) (current s) \<noteq> None \<and> (partitions s) (current s) \<noteq> None \<and>
                  \<not> (part_mode (the ((partitions s) (current s))) = COLD_START \<and> m = WARM_START))"
              with a1 b0 b1 have c1: "\<not> ((partconf sysconf) (current t) \<noteq> None \<and> (partitions t) (current t) \<noteq> None \<and>
                  \<not> (part_mode (the ((partitions t) (current t))) = COLD_START \<and> m = WARM_START))"
                 by simp
              from p7 c0 have "s' = s" using set_partition_modeR_def by auto
              moreover
              from p8 c1 have "t' = t" using set_partition_modeR_def by auto
              ultimately
              show ?thesis by (simp add: b2)  
            qed
        next
          assume b0: "current s \<noteq> d"
          with p1 p2 p7 a0 have b1: "vpeq_part_procs s d s'"
            by (simp add: set_part_modeR_presrv_lcrsp_new) 
          from p1 p2 p8 a0 a1 b0 have b2: "vpeq_part_procs t d t'"
            by (simp add: set_part_modeR_presrv_lcrsp_new) 
          from p3 b1 a0 b2 show ?thesis using vpeqR_def
            by (simp add: vpeq_part_procs_def) 
        qed
    next
      assume b1:"\<not> is_a_partition sysconf d"
      show ?thesis by (simp add: b1 vpeqR_def vpeq_part_procs_def)
    qed
            
  lemma set_part_modeR_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Set_Partition_Mode p))"
    using set_part_modeR_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq 
      by (smt EventR.case(1) Hypercall'.case(12) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

subsection{* new events preserve "step consistent" on new state variables *} 
subsubsection{*proving "Create_process"*}
  lemma create_process_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = fst (create_process s pri)"
        and   p8:"t' = fst (create_process t pri)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
      proof(cases "is_a_partition sysconf d")
        assume a0:"is_a_partition sysconf d"
        from p3 have a1: "current s = current t"
              by (metis domain_of_eventR.simps(1) p4 sched_currentR_lemma) 
        show ?thesis
          proof(cases "current s = d")
            assume b0: "current s = d"
            with p3 a0 have b1: "(partitions s) d = (partitions t) d" 
              using vpeqR_def vpeq1_def vpeq_part_def abstract_state_def
              by (metis (mono_tags, lifting) State.select_convs(2) is_a_scheduler_def 
                  is_a_transmitter_def sche_imp_not_part trans_imp_not_part) 
            from p3 a0 have b2: "vpeq_part_procs s d t" by (simp add: vpeqR_def)
            with p1 b0 have b3: "(procs s) d = (procs t) d \<and>
                           (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p))" by (simp add:vpeq_part_procs_def)
            let ?ps = "SOME p. p \<notin> the (procs s (current s))"
            let ?pt = "SOME p. p \<notin> the (procs t (current t))"
            show ?thesis
              proof(cases "part_mode (the (partitions s (current s))) = WARM_START \<or>
                            part_mode (the (partitions s (current s))) = COLD_START")
                assume c0: "part_mode (the (partitions s (current s))) = WARM_START \<or>
                            part_mode (the (partitions s (current s))) = COLD_START"
                with a1 b0 b1 have c1: "part_mode (the (partitions t (current t))) = WARM_START \<or>
                            part_mode (the (partitions t (current t))) = COLD_START"
                   by simp
                from p7 b0 c0 have "(procs s') = procs s(current s \<mapsto> the (procs s (current s)) \<union> {?ps})"
                  by (metis (no_types, lifting) create_process_def StateR.select_convs(1) 
                      StateR.surjective StateR.update_convs(1) StateR.update_convs(3) fstI)
                with b0 have c2: "procs s' d = Some (the (procs s (current s)) \<union> {SOME p. p \<notin> the (procs s (current s))})" 
                  by simp
                from p8 b0 c1 have "(procs t') = procs t(current t \<mapsto> the (procs t (current t)) \<union> {?pt})"
                  by (metis (no_types, lifting) create_process_def StateR.select_convs(1) 
                      StateR.surjective StateR.update_convs(1) StateR.update_convs(3) fstI)
                with a1 b0 have c3: "procs t' d = Some (the (procs t (current t)) \<union> {SOME p. p \<notin> the (procs t (current t))})"
                  by simp
                with a1 b0 b3 c2 have r1: "procs s' d = procs t' d" by simp
                moreover
                have r2: "\<forall>p. (proc_state s') (d,p) = (proc_state t') (d,p)"
                  proof -
                  {
                    fix p
                    from p7 c0 have d1: "proc_state s' = (proc_state s) ((current s,?ps) \<mapsto> \<lparr>state = DORMANT, priority = pri\<rparr>)"
                      by (metis (no_types, lifting) create_process_def StateR.select_convs(3) StateR.surjective StateR.update_convs(3) fstI)
                    from p8 c1 have d2: "proc_state t' = (proc_state t) ((current t,?pt) \<mapsto> \<lparr>state = DORMANT, priority = pri\<rparr>)"
                      by (metis (no_types, lifting) create_process_def StateR.select_convs(3) StateR.surjective StateR.update_convs(3) fstI)
                    with a1 b0 b3 d1 d2  have "(proc_state s') (d,p) = (proc_state t') (d,p)"  by simp
                  }
                  then show ?thesis by auto
                  qed
                moreover from p3 p4 p7 p8 b0 have "(cur_proc_part s') d = (cur_proc_part t') d" 
                  using create_process_def
                    proof -
                      have "\<And>f fa. cur_proc_part (proc_state_update f (procs_update fa t)) = cur_proc_part t"
                        by fastforce
                      then have f1: "t' = t \<or> cur_proc_part t' = cur_proc_part t"
                        by (metis create_process_def fstI p8)
                      have "\<And>f fa. cur_proc_part (proc_state_update f (procs_update fa s)) = cur_proc_part s"
                        by simp
                      then have "s' = s \<or> cur_proc_part s' = cur_proc_part s"
                        by (metis create_process_def fstI p7)
                      then show ?thesis
                        using f1 b2 p1 b0 vpeq_part_procs_def by force
                    qed

                ultimately show ?thesis using vpeqR_def 
                  by (simp add: vpeq_part_procs_def) 
              next
                assume c0: "\<not>(part_mode (the (partitions s (current s))) = WARM_START \<or>
                            part_mode (the (partitions s (current s))) = COLD_START)"
                with a1 b0 b1 have c1: "\<not>(part_mode (the (partitions t (current t))) = WARM_START \<or>
                            part_mode (the (partitions t (current t))) = COLD_START)" by simp
                from p7 c0 have "s' = s" using create_process_def by (simp add: fstI) 
                moreover
                from p8 c1 have "t' = t"  using create_process_def by (simp add: fstI) 
                ultimately show ?thesis using p3 by (simp add: b2) 
              qed
          next
            assume b0: "current s \<noteq> d"
            with p1 p2 p7 a0 have b1: "vpeq_part_procs s d s'" 
              using create_process_vpeq_part_procs by simp
            from p1 p2 p8 a0 a1 b0 have b2: "vpeq_part_procs t d t'"
              using create_process_vpeq_part_procs by simp
            from p3 b1 a0 b2 show ?thesis  using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          qed
      next
        assume b1:"\<not> is_a_partition sysconf d"
        show ?thesis by (simp add: b1 vpeqR_def vpeq_part_procs_def)
      qed

  lemma create_process_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Create_Process p))"
    using create_process_presrv_wk_stp_cons_new weak_step_consistent_new_e_def exec_eventR_def 
      EventR.case Hypercall'.case domain_of_eventR.simps event_enabledR.simps same_part_mode sched_vpeq
      by (smt State.select_convs(1) State.simps(2) abstract_state_def case_prodD mem_Collect_eq singletonD vpeqR_def)

subsubsection{*proving "set_process_priority"*}
  lemma set_process_priority_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = set_process_priority s pr pri"
        and   p8:"t' = set_process_priority t pr pri"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
      proof(cases "is_a_partition sysconf d")
        assume a0:"is_a_partition sysconf d"
        from p3 have a1: "current s = current t"
              by (metis domain_of_eventR.simps(1) p4 sched_currentR_lemma) 
        show ?thesis
          proof(cases "current s = d")
            assume b0: "current s = d"
            with p3 a0 have b1: "(partitions s) d = (partitions t) d" 
              using vpeqR_def vpeq1_def vpeq_part_def abstract_state_def
              by (metis (mono_tags, lifting) State.select_convs(2) is_a_scheduler_def 
                  is_a_transmitter_def sche_imp_not_part trans_imp_not_part) 
            from p3 a0 have b2: "vpeq_part_procs s d t" by (simp add: vpeqR_def)
            with p1 b0 have b3: "(procs s) d = (procs t) d \<and>
                           (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p))" 
              by (simp add:vpeq_part_procs_def)
            with p7 p8 have r1: "procs s' d = procs t' d" 
              using set_process_priority_def by simp
            moreover
            have r2: "\<forall>p. (proc_state s') (d,p) = (proc_state t') (d,p)"
              proof -
              {
                fix p
                let ?sts = "state (the ((proc_state s) (current s, p)))"
                let ?stt = "state (the ((proc_state t) (current t, p)))"
                have "(proc_state s') (d,p) = (proc_state t') (d,p)"
                  proof(cases "p = pr")
                    assume c0: "p = pr"
                    show ?thesis 
                      proof(cases "proc_state s (current s, p) \<noteq> None \<and> 
                                    state (the (proc_state s (current s, p))) \<noteq> DORMANT")
                        assume d0: "proc_state s (current s, p) \<noteq> None \<and> 
                                    state (the (proc_state s (current s, p))) \<noteq> DORMANT"
                        with a1 b0 b3 have d1: "proc_state t (current t, p) \<noteq> None \<and> 
                                    state (the (proc_state t (current t, p))) \<noteq> DORMANT" by simp
                        from p7 d0 c0 have d2: "proc_state s' = (proc_state s) ((current s,p) \<mapsto> \<lparr>state = ?sts, priority = pri\<rparr>)"
                          using set_process_priority_def by simp
                        from p8 c0 d1 have d3: "proc_state t' = (proc_state t) ((current t,p) \<mapsto> \<lparr>state = ?stt, priority = pri\<rparr>)"
                          using set_process_priority_def by simp
                        show ?thesis using a1 b3 d2 d3 by auto
                      next
                        assume d0: "\<not>(proc_state s (current s, p) \<noteq> None \<and> 
                                    state (the (proc_state s (current s, p))) \<noteq> DORMANT)"
                        with a1 b0 b3 have d1: "\<not>(proc_state t (current t, p) \<noteq> None \<and> 
                                    state (the (proc_state t (current t, p))) \<noteq> DORMANT)" by simp
                        from p7 c0 d0 have "s' = s" using set_process_priority_def by auto
                        moreover
                        from p8 c0 d1 have "t' = t" using set_process_priority_def by auto
                        ultimately show ?thesis by (simp add: b3) 
                      qed
                  next
                    assume c0: "p \<noteq> pr"
                    with p7 p8 b3 show ?thesis using set_process_priority_def by simp
                  qed
              }
              then show ?thesis by auto
              qed
            moreover from p1 p3 p4 p7 p8 b0 have "(cur_proc_part s') d = (cur_proc_part t') d" 
              using set_process_priority_def StateR.select_convs(2) StateR.surjective 
              StateR.update_convs(3) b2 vpeq_part_procs_def by auto

            ultimately show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          next
            assume b0: "current s \<noteq> d"
            with p1 p2 p7 a0 have b1: "vpeq_part_procs s d s'" 
              using set_process_priority_vpeq_part_procs by simp
            from p1 p2 p8 a0 a1 b0 have b2: "vpeq_part_procs t d t'"
              using set_process_priority_vpeq_part_procs by simp
            from p3 b1 a0 b2 show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          qed
      next
        assume b1:"\<not> is_a_partition sysconf d"
        show ?thesis by (simp add: b1 vpeqR_def vpeq_part_procs_def)
      qed

  lemma set_process_priority_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Set_Priority p pri))"
    using set_process_priority_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq
      by (smt EventR.case(1) Hypercall'.case(19) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

subsubsection{*proving "start_process"*}
  lemma start_process_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = start_process s pr"
        and   p8:"t' = start_process t pr"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
      proof(cases "is_a_partition sysconf d")
        assume a0:"is_a_partition sysconf d"
        from p3 have a1: "current s = current t"
              by (metis domain_of_eventR.simps(1) p4 sched_currentR_lemma) 
        show ?thesis
          proof(cases "current s = d")
            assume b0: "current s = d"
            with p3 a0 have b1: "(partitions s) d = (partitions t) d" 
              using vpeqR_def vpeq1_def vpeq_part_def abstract_state_def
              by (metis (mono_tags, lifting) State.select_convs(2) is_a_scheduler_def 
                  is_a_transmitter_def sche_imp_not_part trans_imp_not_part) 
            from p3 a0 have b2: "vpeq_part_procs s d t" by (simp add: vpeqR_def)
            with p1 b0 have b3: "(procs s) d = (procs t) d \<and>
                           (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p))" 
              by (simp add:vpeq_part_procs_def)
            with p7 p8 have r1: "procs s' d = procs t' d" 
              using start_process_def by simp
            moreover
            have r2: "\<forall>p. (proc_state s') (d,p) = (proc_state t') (d,p)"
              proof -
              {
                fix p
                let ?sts = "if part_mode (the ((partitions s) (current s))) = NORMAL
                                  then READY 
                                  else WAITING"
                let ?stt = "if part_mode (the ((partitions t) (current t))) = NORMAL
                                  then READY 
                                  else WAITING"
                let ?prios = "priority (the ((proc_state s) (current s, pr)))"
                let ?priot = "priority (the ((proc_state t) (current t, pr)))"
                have "(proc_state s') (d,p) = (proc_state t') (d,p)"
                  proof(cases "p = pr")
                    assume c0: "p = pr"
                    show ?thesis 
                      proof(cases "pr \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, pr) \<noteq> None 
                                  \<and> (state (the ((proc_state s) (current s, pr)))) = DORMANT")
                        assume d0: "pr \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, pr) \<noteq> None 
                                  \<and> (state (the ((proc_state s) (current s, pr)))) = DORMANT"
                        with a1 b0 b3 have d1: "pr \<in> the ((procs t) (current t)) \<and> (proc_state t) (current t, pr) \<noteq> None 
                                  \<and> (state (the ((proc_state t) (current t, pr)))) = DORMANT" by simp
                        from p7 d0 c0 have d2: "proc_state s' = (proc_state s) ((current s,p) \<mapsto> (the ((proc_state s) (current s, pr))) \<lparr>state := ?sts\<rparr>)"
                          using start_process_def by simp
                        from p8 c0 d1 have d3: "proc_state t' = (proc_state t) ((current t,p) \<mapsto> (the ((proc_state t) (current t, pr))) \<lparr>state := ?stt\<rparr>)"
                          using start_process_def by simp
                        show ?thesis using a1 b1 b3 d2 d3 by auto 
                      next
                        assume d0: "\<not>(pr \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, pr) \<noteq> None 
                                  \<and> (state (the ((proc_state s) (current s, pr)))) = DORMANT)"
                        with a1 b0 b3 have d1: "\<not>(pr \<in> the ((procs t) (current t)) \<and> (proc_state t) (current t, pr) \<noteq> None 
                                  \<and> (state (the ((proc_state t) (current t, pr)))) = DORMANT)" by simp
                        from p7 c0 d0 have "s' = s" using start_process_def by auto
                        moreover
                        from p8 c0 d1 have "t' = t" using start_process_def by auto
                        ultimately show ?thesis by (simp add: b3) 
                      qed
                  next
                    assume c0: "p \<noteq> pr"
                    with p7 p8 b3 show ?thesis using start_process_def by simp
                  qed
              }
              then show ?thesis by auto
              qed
            moreover from p1 p3 p4 p7 p8 b0 have "(cur_proc_part s') d = (cur_proc_part t') d" 
              using start_process_def StateR.select_convs(2) StateR.surjective 
              StateR.update_convs(3) b2 vpeq_part_procs_def by auto
            ultimately show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          next
            assume b0: "current s \<noteq> d"
            with p1 p2 p7 a0 have b1: "vpeq_part_procs s d s'" 
              using start_process_vpeq_part_procs by simp
            from p1 p2 p8 a0 a1 b0 have b2: "vpeq_part_procs t d t'"
              using start_process_vpeq_part_procs by simp
            from p3 b1 a0 b2 show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          qed
      next
        assume b1:"\<not> is_a_partition sysconf d"
        show ?thesis by (simp add: b1 vpeqR_def vpeq_part_procs_def)
      qed

  lemma start_process_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Start_Process p))"
    using start_process_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq
      by (smt EventR.case(1) Hypercall'.case(15) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

subsubsection{*proving "stop_process"*}
  lemma stop_process_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = stop_process s pr"
        and   p8:"t' = stop_process t pr"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
      proof(cases "is_a_partition sysconf d")
        assume a0:"is_a_partition sysconf d"
        from p3 have a1: "current s = current t"
              by (metis domain_of_eventR.simps(1) p4 sched_currentR_lemma) 
        show ?thesis
          proof(cases "current s = d")
            assume b0: "current s = d"
            with p3 a0 have b1: "(partitions s) d = (partitions t) d" 
              using vpeqR_def vpeq1_def vpeq_part_def abstract_state_def
              by (metis (mono_tags, lifting) State.select_convs(2) is_a_scheduler_def 
                  is_a_transmitter_def sche_imp_not_part trans_imp_not_part) 
            from p3 a0 have b2: "vpeq_part_procs s d t" by (simp add: vpeqR_def)
            with p1 b0 have b3: "(procs s) d = (procs t) d \<and>
                           (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p))" 
              by (simp add:vpeq_part_procs_def)
            with p7 p8 have r1: "procs s' d = procs t' d" 
              using stop_process_def by simp
            moreover
            have r2: "\<forall>p. (proc_state s') (d,p) = (proc_state t') (d,p)"
              proof -
              {
                fix p
                let ?prios = "priority (the ((proc_state s) (current s, pr)))"
                let ?priot = "priority (the ((proc_state t) (current t, pr)))"
                have "(proc_state s') (d,p) = (proc_state t') (d,p)"
                  proof(cases "p = pr")
                    assume c0: "p = pr"
                    show ?thesis 
                      proof(cases "pr \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, pr) \<noteq> None 
                                  \<and> (state (the ((proc_state s) (current s, pr)))) \<noteq> DORMANT")
                        assume d0: "pr \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, pr) \<noteq> None 
                                  \<and> (state (the ((proc_state s) (current s, pr)))) \<noteq> DORMANT"
                        with a1 b0 b3 have d1: "pr \<in> the ((procs t) (current t)) \<and> (proc_state t) (current t, pr) \<noteq> None 
                                  \<and> (state (the ((proc_state t) (current t, pr)))) \<noteq> DORMANT " by simp
                        from p7 d0 c0 have d2: "proc_state s' = (proc_state s) ((current s,p) \<mapsto> \<lparr>state = DORMANT, priority = ?prios\<rparr>)"
                          using stop_process_def by simp
                        from p8 c0 d1 have d3: "proc_state t' = (proc_state t) ((current t,p) \<mapsto> \<lparr>state = DORMANT, priority = ?priot\<rparr>)"
                          using stop_process_def by simp
                        show ?thesis using a1 b1 b3 d2 d3 by auto 
                      next
                        assume d0: "\<not>(pr \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, pr) \<noteq> None 
                                  \<and> (state (the ((proc_state s) (current s, pr)))) \<noteq> DORMANT)"
                        with a1 b0 b3 have d1: "\<not>(pr \<in> the ((procs t) (current t)) \<and> (proc_state t) (current t, pr) \<noteq> None 
                                  \<and> (state (the ((proc_state t) (current t, pr)))) \<noteq> DORMANT)" by simp
                        from p7 c0 d0 have "s' = s" using stop_process_def by auto
                        moreover
                        from p8 c0 d1 have "t' = t" using stop_process_def by auto
                        ultimately show ?thesis by (simp add: b3) 
                      qed
                  next
                    assume c0: "p \<noteq> pr"
                    with p7 p8 b3 show ?thesis using stop_process_def by simp
                  qed
              }
              then show ?thesis by auto
              qed
            moreover from p1 p3 p4 p7 p8 b0 have "(cur_proc_part s') d = (cur_proc_part t') d" 
              using stop_process_def StateR.select_convs(2) StateR.surjective 
              StateR.update_convs(3) b2 vpeq_part_procs_def by auto
            ultimately show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          next
            assume b0: "current s \<noteq> d"
            with p1 p2 p7 a0 have b1: "vpeq_part_procs s d s'" 
              using stop_process_vpeq_part_procs by simp
            from p1 p2 p8 a0 a1 b0 have b2: "vpeq_part_procs t d t'"
              using stop_process_vpeq_part_procs by simp
            from p3 b1 a0 b2 show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          qed
      next
        assume b1:"\<not> is_a_partition sysconf d"
        show ?thesis by (simp add: b1 vpeqR_def vpeq_part_procs_def)
      qed

  lemma stop_process_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Stop_Process p))"
    using stop_process_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq
      by (smt EventR.case(1) Hypercall'.case(16) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

subsubsection{*proving "suspend_process"*}
  lemma suspend_process_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = suspend_process s pr"
        and   p8:"t' = suspend_process t pr"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
      proof(cases "is_a_partition sysconf d")
        assume a0:"is_a_partition sysconf d"
        from p3 have a1: "current s = current t"
              by (metis domain_of_eventR.simps(1) p4 sched_currentR_lemma) 
        show ?thesis
          proof(cases "current s = d")
            assume b0: "current s = d"
            with p3 a0 have b1: "(partitions s) d = (partitions t) d" 
              using vpeqR_def vpeq1_def vpeq_part_def abstract_state_def
              by (metis (mono_tags, lifting) State.select_convs(2) is_a_scheduler_def 
                  is_a_transmitter_def sche_imp_not_part trans_imp_not_part) 
            from p3 a0 have b2: "vpeq_part_procs s d t" by (simp add: vpeqR_def)
            with p1 b0 have b3: "(procs s) d = (procs t) d \<and>
                           (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p))" 
              by (simp add:vpeq_part_procs_def)
            with p7 p8 have r1: "procs s' d = procs t' d" 
              using suspend_process_def by simp
            moreover
            have r2: "\<forall>p. (proc_state s') (d,p) = (proc_state t') (d,p)"
              proof -
              {
                fix p
                let ?prios = "priority (the ((proc_state s) (current s, pr)))"
                let ?priot = "priority (the ((proc_state t) (current t, pr)))"
                have "(proc_state s') (d,p) = (proc_state t') (d,p)"
                  proof(cases "p = pr")
                    assume c0: "p = pr"
                    show ?thesis 
                      proof(cases "p \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, p) \<noteq> None 
                                     \<and> (state (the ((proc_state s) (current s, p)))) \<noteq> DORMANT
                                     \<and> (state (the ((proc_state s) (current s, p)))) \<noteq> SUSPEND")
                        assume d0: "p \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, p) \<noteq> None 
                                     \<and> (state (the ((proc_state s) (current s, p)))) \<noteq> DORMANT
                                     \<and> (state (the ((proc_state s) (current s, p)))) \<noteq> SUSPEND"
                        with a1 b0 b3 have d1: "p \<in> the ((procs t) (current t)) \<and> (proc_state t) (current t, p) \<noteq> None 
                                     \<and> (state (the ((proc_state t) (current t, p)))) \<noteq> DORMANT
                                     \<and> (state (the ((proc_state t) (current t, p)))) \<noteq> SUSPEND" by simp
                        from p7 d0 c0 have d2: "proc_state s' = (proc_state s) ((current s,p) \<mapsto> \<lparr>state = SUSPEND, priority = ?prios\<rparr>)"
                          using suspend_process_def by simp
                        from p8 c0 d1 have d3: "proc_state t' = (proc_state t) ((current t,p) \<mapsto> \<lparr>state = SUSPEND, priority = ?priot\<rparr>)"
                          using suspend_process_def by simp
                        show ?thesis using a1 b1 b3 d2 d3 by auto 
                      next
                        assume d0: "\<not>(p \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, p) \<noteq> None 
                                     \<and> (state (the ((proc_state s) (current s, p)))) \<noteq> DORMANT
                                     \<and> (state (the ((proc_state s) (current s, p)))) \<noteq> SUSPEND)"
                        with a1 b0 b3 have d1: "\<not>(p \<in> the ((procs t) (current t)) \<and> (proc_state t) (current t, p) \<noteq> None 
                                     \<and> (state (the ((proc_state t) (current t, p)))) \<noteq> DORMANT
                                     \<and> (state (the ((proc_state t) (current t, p)))) \<noteq> SUSPEND)" by simp
                        from p7 c0 d0 have "s' = s" using suspend_process_def by auto
                        moreover
                        from p8 c0 d1 have "t' = t" using suspend_process_def by auto
                        ultimately show ?thesis by (simp add: b3) 
                      qed
                  next
                    assume c0: "p \<noteq> pr"
                    with p7 p8 b3 show ?thesis using suspend_process_def by simp
                  qed
              }
              then show ?thesis by auto
              qed
            moreover from p1 p3 p4 p7 p8 b0 have "(cur_proc_part s') d = (cur_proc_part t') d" 
              using suspend_process_def StateR.select_convs(2) StateR.surjective 
              StateR.update_convs(3) b2 vpeq_part_procs_def by auto
            ultimately show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          next
            assume b0: "current s \<noteq> d"
            with p1 p2 p7 a0 have b1: "vpeq_part_procs s d s'" 
              using suspend_process_vpeq_part_procs by simp
            from p1 p2 p8 a0 a1 b0 have b2: "vpeq_part_procs t d t'"
              using suspend_process_vpeq_part_procs by simp
            from p3 b1 a0 b2 show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          qed
      next
        assume b1:"\<not> is_a_partition sysconf d"
        show ?thesis by (simp add: b1 vpeqR_def vpeq_part_procs_def)
      qed

  lemma suspend_process_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Suspend_Process p))"
    using suspend_process_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq
      by (smt EventR.case(1) Hypercall'.case(18) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

subsubsection{*proving "resume_process"*}
  lemma resume_process_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = resume_process s pr"
        and   p8:"t' = resume_process t pr"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
      proof(cases "is_a_partition sysconf d")
        assume a0:"is_a_partition sysconf d"
        from p3 have a1: "current s = current t"
              by (metis domain_of_eventR.simps(1) p4 sched_currentR_lemma) 
        show ?thesis
          proof(cases "current s = d")
            assume b0: "current s = d"
            with p3 a0 have b1: "(partitions s) d = (partitions t) d" 
              using vpeqR_def vpeq1_def vpeq_part_def abstract_state_def
              by (metis (mono_tags, lifting) State.select_convs(2) is_a_scheduler_def 
                  is_a_transmitter_def sche_imp_not_part trans_imp_not_part) 
            from p3 a0 have b2: "vpeq_part_procs s d t" by (simp add: vpeqR_def)
            with p1 b0 have b3: "(procs s) d = (procs t) d \<and>
                           (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p))" 
              by (simp add:vpeq_part_procs_def)
            with p7 p8 have r1: "procs s' d = procs t' d" 
              using resume_process_def by simp
            moreover
            have r2: "\<forall>p. (proc_state s') (d,p) = (proc_state t') (d,p)"
              proof -
              {
                fix p
                let ?prios = "priority (the ((proc_state s) (current s, pr)))"
                let ?priot = "priority (the ((proc_state t) (current t, pr)))"
                have "(proc_state s') (d,p) = (proc_state t') (d,p)"
                  proof(cases "p = pr")
                    assume c0: "p = pr"
                    show ?thesis 
                      proof(cases "p \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, p) \<noteq> None 
                         \<and> (state (the ((proc_state s) (current s, p)))) = SUSPEND")
                        assume d0: "p \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, p) \<noteq> None 
                         \<and> (state (the ((proc_state s) (current s, p)))) = SUSPEND"
                        with a1 b0 b3 have d1: "p \<in> the ((procs t) (current t)) \<and> (proc_state t) (current t, p) \<noteq> None 
                         \<and> (state (the ((proc_state t) (current t, p)))) = SUSPEND" by simp
                        from p7 d0 c0 have d2: "proc_state s' = (proc_state s) ((current s,p) \<mapsto> \<lparr>state = READY, priority = ?prios\<rparr>)"
                          using resume_process_def by simp
                        from p8 c0 d1 have d3: "proc_state t' = (proc_state t) ((current t,p) \<mapsto> \<lparr>state = READY, priority = ?priot\<rparr>)"
                          using resume_process_def by simp
                        show ?thesis using a1 b1 b3 d2 d3 by auto 
                      next
                        assume d0: "\<not>(p \<in> the ((procs s) (current s)) \<and> (proc_state s) (current s, p) \<noteq> None 
                         \<and> (state (the ((proc_state s) (current s, p)))) = SUSPEND)"
                        with a1 b0 b3 have d1: "\<not>(p \<in> the ((procs t) (current t)) \<and> (proc_state t) (current t, p) \<noteq> None 
                         \<and> (state (the ((proc_state t) (current t, p)))) = SUSPEND)" by simp
                        from p7 c0 d0 have "s' = s" using resume_process_def by auto
                        moreover
                        from p8 c0 d1 have "t' = t" using resume_process_def by auto
                        ultimately show ?thesis by (simp add: b3) 
                      qed
                  next
                    assume c0: "p \<noteq> pr"
                    with p7 p8 b3 show ?thesis using resume_process_def by simp
                  qed
              }
              then show ?thesis by auto
              qed
            moreover from p1 p3 p4 p7 p8 b0 have "(cur_proc_part s') d = (cur_proc_part t') d" 
              using resume_process_def StateR.select_convs(2) StateR.surjective 
              StateR.update_convs(3) b2 vpeq_part_procs_def by auto
            ultimately show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          next
            assume b0: "current s \<noteq> d"
            with p1 p2 p7 a0 have b1: "vpeq_part_procs s d s'" 
              using resume_process_vpeq_part_procs by simp
            from p1 p2 p8 a0 a1 b0 have b2: "vpeq_part_procs t d t'"
              using resume_process_vpeq_part_procs by simp
            from p3 b1 a0 b2 show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          qed
      next
        assume b1:"\<not> is_a_partition sysconf d"
        show ?thesis by (simp add: b1 vpeqR_def vpeq_part_procs_def)
      qed

  lemma resume_process_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Resume_Process p))"
    using resume_process_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq
      by (smt EventR.case(1) Hypercall'.case(17) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

subsubsection{*proving "get_process_status"*}
  lemma get_process_status_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' = fst (get_process_status s pr)"
        and   p8:"t' = fst (get_process_status t pr)"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      have a0:"s' = s" by (simp add: p7 get_process_status_def) 
      have a1:"t' = t" by (simp add: p8 get_process_status_def) 
      then show ?thesis using a0 p3 vpeqR_def by auto
    qed

  lemma get_process_status_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (hyperc' (Get_Process_Status p))"
    using get_process_status_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq
      by (smt EventR.case(1) Hypercall'.case(20) State.select_convs(1) State.select_convs(2) 
          abstract_state_def case_prodD domain_of_eventR_hc event_enabledR_hc mem_Collect_eq singletonD vpeqR_def)

subsubsection{*proving "schedule_process"*}
  lemma setrun2ready_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf d"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"current s = d"
        and   p7:"s' = setRun2Ready s"
        and   p8:"t' = setRun2Ready t"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
    proof -
      from p3 p7 p8 have pp: "vpeq1 (\<Up>s') d (\<Up>t')" 
        using setrun2ready_nchastate_lemma vpeqR_vpeq1 by fastforce
      from p1 p3 have b2: "vpeq_part_procs s d t" by (simp add: vpeqR_def)
      with p1 have b3: "(procs s) d = (procs t) d \<and>
                     (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p))\<and>
                     (cur_proc_part s) d = (cur_proc_part t) d" 
        by (simp add:vpeq_part_procs_def)
      with p7 p8 have r1: "procs s' d = procs t' d" 
        using schedule_process_def by (smt StateR.select_convs(1) StateR.surjective 
          StateR.update_convs(2) StateR.update_convs(3) setRun2Ready_def singletonD) 
      from p3 have a1: "current s = current t"
                by (metis domain_of_eventR.simps(1) p4 sched_currentR_lemma) 
      with p5 p7 p8 b3 have r2: "(cur_proc_part s') d = (cur_proc_part t') d" 
        using setRun2Ready_def by (smt StateR.select_convs(2) StateR.surjective 
                          StateR.update_convs(2) StateR.update_convs(3) fun_upd_apply) 
      have r3: "\<forall>p. (proc_state s') (d,p) = (proc_state t') (d,p)"
        proof -
        {
          fix p 
          from p5 p7 p8 b3 a1 have "(proc_state s') (d,p) = (proc_state t') (d,p)" using setRun2Ready_def
            proof -
              have f1: "\<forall>s. if \<not> is_a_partition sysconf (current s) \<or> cur_proc_part s (current s) = None 
                            then setRun2Ready s = s 
                            else setRun2Ready s = s \<lparr>cur_proc_part := (cur_proc_part s)(current s := None), 
                                  proc_state := proc_state s ((current s, the (cur_proc_part s (current s))) 
                                  \<mapsto> the (proc_state s (current s, the (cur_proc_part s (current s)))) \<lparr>state := READY\<rparr>)\<rparr>"
                by (metis (no_types) setRun2Ready_def)
              have f2: "cur_proc_part t (current t) = cur_proc_part s (current s)"
                using a1 b3 p5 by auto
              { assume "proc_state s' (d, p) \<noteq> proc_state t' (d, p)"
                moreover
                { assume "proc_state s' (d, p) \<noteq> proc_state t (d, p)"
                  then have "s \<noteq> s'"
                    by (metis b3)
                  then have "is_a_partition sysconf (current t) \<and> cur_proc_part t (current t) \<noteq> None"
                    using f2 f1 by (metis (no_types) a1 p7) }
                ultimately have "is_a_partition sysconf (current t) \<and> cur_proc_part t (current t) \<noteq> None"
                  using f1 by (metis (no_types) p8)
                then have ?thesis
                  using f1 a1 b3 p5 p7 p8 by auto }
              then show ?thesis
                by blast
            qed
        }
        then show ?thesis by auto
        qed

      from r1 r2 r3 pp show ?thesis using vpeqR_def vpeq_part_procs_def by simp
    qed

  lemma schedule_process_presrv_wk_stp_cons_new:
      assumes p1:"is_a_partition sysconf (current s)"
        and   p2:"reachable0 s \<and> reachable0 t"
        and   p3:"s \<sim>. d .\<sim> t"
        and   p4:"s \<sim>. (scheduler sysconf) .\<sim> t"
        and   p5:"(current s) \<leadsto> d"
        and   p6:"s \<sim>. (current s) .\<sim> t"
        and   p7:"s' \<in> schedule_process s"
        and   p8:"t' \<in> schedule_process t"
      shows   "s' \<sim>. d .\<sim>\<^sub>\<Delta> t'"
      proof(cases "is_a_partition sysconf d")
        assume a0:"is_a_partition sysconf d"
        from p3 have a1: "current s = current t"
              by (metis domain_of_eventR.simps(1) p4 sched_currentR_lemma) 
        show ?thesis
          proof(cases "current s = d")
            assume b0: "current s = d"
            with p3 a0 have b1: "(partitions s) d = (partitions t) d" 
              using vpeqR_def vpeq1_def vpeq_part_def abstract_state_def
              by (metis (mono_tags, lifting) State.select_convs(2) is_a_scheduler_def 
                  is_a_transmitter_def sche_imp_not_part trans_imp_not_part) 
            from p3 a0 have b2: "vpeq_part_procs s d t" by (simp add: vpeqR_def)
            with p1 b0 have b3: "(procs s) d = (procs t) d \<and>
                           (\<forall>p. (proc_state s) (d,p) = (proc_state t) (d,p))\<and>
                           (cur_proc_part s) d = (cur_proc_part t) d" 
              by (simp add:vpeq_part_procs_def)
            with p7 p8 have r1: "procs s' d = procs t' d" 
              using schedule_process_def by (smt StateR.select_convs(1) StateR.surjective 
                StateR.update_convs(2) StateR.update_convs(3) setRun2Ready_def singletonD) 
            moreover
            have r2: "(cur_proc_part s') d = (cur_proc_part t') d \<and> (\<forall>p. (proc_state s') (d,p) = (proc_state t') (d,p))"
              proof -
                let ?cons = "is_a_partition sysconf (current s) 
                          \<and> part_mode (the ((partitions s) (current s))) = NORMAL"
                let ?cont = "is_a_partition sysconf (current t) 
                          \<and> part_mode (the ((partitions t) (current t))) = NORMAL"
                have b9: "?cons = ?cont" using a1 b0 b1 by auto 
                show ?thesis
                  proof(cases "?cons")
                    assume c0: "?cons"
                    then have c1: "?cont" using b9 by simp
                    let ?s' = "setRun2Ready s"
                    let ?readyprs = "{p. p\<in>the (procs ?s' (current ?s')) \<and> 
                                            state (the (proc_state ?s' (current ?s',p))) = READY}"
                    let ?selp = "SOME p. p\<in>{x. state (the (proc_state ?s' (current ?s',x))) = READY \<and>
                                                                   (\<forall>y\<in>?readyprs. priority (the (proc_state ?s' (current ?s',x))) \<ge>
                                                                                priority (the (proc_state ?s' (current ?s',y))))}"
                    let ?st = "the ((proc_state ?s') (current ?s', ?selp))"
                    let ?proc_st = "proc_state ?s'"
                    let ?cur_pr = "cur_proc_part ?s'"
                    from c0 have c2: "schedule_process s = {?s'\<lparr>proc_state := ?proc_st ((current ?s', ?selp) := Some (?st\<lparr>state := RUNNING\<rparr>)),
                                                     cur_proc_part := ?cur_pr(current ?s' := Some ?selp)\<rparr>}"
                      using schedule_process_def [of s] by smt
                    
                    let ?t' = "setRun2Ready t"
                    let ?readyprst = "{p. p\<in>the (procs ?t' (current ?t')) \<and> 
                                            state (the (proc_state ?t' (current ?t',p))) = READY}"
                    let ?selpt = "SOME p. p\<in>{x. state (the (proc_state ?t' (current ?t',x))) = READY \<and>
                                                                   (\<forall>y\<in>?readyprst. priority (the (proc_state ?t' (current ?t',x))) \<ge>
                                                                                priority (the (proc_state ?t' (current ?t',y))))}"
                    let ?stt = "the ((proc_state ?t') (current ?t', ?selpt))"
                    let ?proc_stt = "proc_state ?t'"
                    let ?cur_prt = "cur_proc_part ?t'"
                    from c1 have c3: "schedule_process t = {?t'\<lparr>proc_state := ?proc_stt ((current ?t', ?selpt) := Some (?stt\<lparr>state := RUNNING\<rparr>)),
                                                     cur_proc_part := ?cur_prt(current ?t' := Some ?selpt)\<rparr>}"
                      using schedule_process_def [of t] by smt
                    have c4: "?s' \<sim>. d .\<sim>\<^sub>\<Delta> ?t'"
                      using b0 p1 p2 p4 p6 setrun2ready_presrv_wk_stp_cons_new by blast 
                    then have c5: "((procs ?s') d = (procs ?t') d) \<and>
                                (\<forall>p. (proc_state ?s') (d,p) = (proc_state ?t') (d,p)) \<and>
                                (cur_proc_part ?s') d = (cur_proc_part ?t') d"
                      by (simp add: a0 vpeqR_def vpeq_part_procs_def) 
                    
                    then have c6: "?readyprs = ?readyprst"
                      by (metis (no_types, lifting) Collect_cong State.ext_inject a1 
                        abstract_state_def b0 setrun2ready_nchastate_lemma) 
                    have c7: "current ?s' = current ?t'" using setRun2Ready_def
                      by (metis State.select_convs(1) a1 abstract_state_def setrun2ready_nchastate_lemma) 
                    have c8: "current s = current ?s'"
                      by (metis State.select_convs(1) abstract_state_def setrun2ready_nchastate_lemma) 
                    from b0 c5 c6 c7 c8 have c9:"?selp = ?selpt" by simp
                    have c12:"?st = ?stt" using b0 c5 c7 c8 by auto 
                    from p7 b0 c2 c8 have c10: "(cur_proc_part s') d = Some (?selp)" by simp
                    from p8 b0 c3 c7 c8 have c11: "(cur_proc_part t') d = Some (?selpt)" by simp
                    from c9 c10 c11 have r1: "(cur_proc_part s') d = (cur_proc_part t') d" by simp
                    have r2: "\<forall>p. (proc_state s') (d,p) = (proc_state t') (d,p)"
                      proof -
                      {
                        fix p
                        from p7 p8 b0 c2 c3 c5 c7 c8 c9 c12 have "(proc_state s') (d,p) = (proc_state t') (d,p)"
                          by simp
                      }
                      then show ?thesis by auto
                      qed
                   from r1 r2 show ?thesis by simp
                 next
                   assume c0: "\<not> ?cons"
                   then have c1: "\<not> ?cont" using b9 by simp
                   from c0 have "s' = s" using schedule_process_def
                    using p7 singletonD by auto 
                   moreover
                   from c1 have "t' = t" using schedule_process_def
                    using p8 singletonD by auto 
                   ultimately show ?thesis using p3 vpeqR_def vpeq_part_procs_def b3 by blast 
                 qed
              
              qed

            ultimately show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          next
            assume b0: "current s \<noteq> d"
            with p1 p2 p7 a0 have b1: "vpeq_part_procs s d s'" 
              using schedule_process_vpeq_part_procs by simp
            from p1 p2 p8 a0 a1 b0 have b2: "vpeq_part_procs t d t'"
              using schedule_process_vpeq_part_procs by simp
            from p3 b1 a0 b2 show ?thesis using vpeqR_def
              by (simp add: vpeq_part_procs_def) 
          qed
      next
        assume b1:"\<not> is_a_partition sysconf d"
        show ?thesis by (simp add: b1 vpeqR_def vpeq_part_procs_def)
      qed

  lemma schedule_process_presrv_wk_stp_cons_new_e: "weak_step_consistent_new_e (sys' Schedule_Process)"
    using schedule_process_presrv_wk_stp_cons_new weak_step_consistent_new_e_def 
      exec_eventR_def domain_of_eventR_def event_enabledR_def same_part_mode sched_vpeq
      by (smt EventR.simps(6) System_EventR.simps(18) case_prodD domain_of_eventR_sys 
          event_enabledR_sys mem_Collect_eq schedule_process_def singletonD vpeqR_def) 

subsection{* Concrete unwinding condition of "step consistent" *}    

subsubsection{*proving "create sampling port" satisfying the "step consistent" property*}

  lemma crt_smpl_portR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Create_Sampling_Port pn))"
    using crt_smpl_portR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "write sampling message" satisfying the "step consistent" property*}

  lemma write_smpl_msgR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Write_Sampling_Message p m))"
    using wrt_smpl_msgR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "read sampling message" satisfying the "step consistent" property*}

  lemma read_smpl_msgR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Read_Sampling_Message p))"
    using read_smpl_msgR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "get sampling portid" satisfying the "step consistent" property*}

  lemma get_smpl_pidR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Get_Sampling_Portid p))"
    using get_smpl_pidR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "get sampling port status" satisfying the "step consistent" property*}

  lemma get_smpl_pstsR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Get_Sampling_Portstatus p))"
    using get_smpl_pstsR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "create queuing port" satisfying the "step consistent" property*}

  lemma crt_que_portR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Create_Queuing_Port p))"
    using crt_que_portR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "send queuing message(may lost)" satisfying the "step consistent" property*}
  
  lemma snd_que_msg_lstR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Send_Queuing_Message p m))"
    using snd_que_msg_lstR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "receive queuing message" satisfying the "step consistent" property*}

  lemma rec_que_msgR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Receive_Queuing_Message p))"
    using rec_que_msgR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "get queuing portid" satisfying the "step consistent" property*}

  lemma get_que_pidR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Get_Queuing_Portid p))"
    using get_que_pidR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "get queuing port status" satisfying the "step consistent" property*}

  lemma get_que_pstsR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Get_Queuing_Portstatus p))"
    using get_que_pstsR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "clear queuing port" satisfying the "step consistent" property*}

  lemma clr_que_portR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Clear_Queuing_Port p))"
    using clr_que_portR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "get partition statue" satisfying the "step consistent" property*}

  lemma get_part_statusR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' Get_Partition_Status)"
    using get_part_statusR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "set partition mode" satisfying the "step consistent" property*}

  lemma set_part_modeR_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Set_Partition_Mode p))"
    using set_part_modeR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "schedule" satisfying the "step consistent" property*}

  lemma scheduleR_presrv_wk_stp_cons_e: "weak_step_consistent_e (sys' Schedule)"
    using scheduleR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "Transfer_Sampling_Message" satisfying the "step consistent" property*}

  lemma trans_smpl_msgR_presrv_wk_stp_cons_e: "weak_step_consistent_e (sys' (Transfer_Sampling_Message c))"
    using trans_smpl_msgR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "Transfer_Queuing_Message" satisfying the "step consistent" property*}

  lemma trans_que_msg_mlostR_presrv_wk_stp_cons_e: "weak_step_consistent_e (sys' (Transfer_Queuing_Message c))"
    using trans_que_msg_mlostR_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "Create_process" satisfying the "step consistent" property*}

  lemma create_process_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Create_Process p))"
    using create_process_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "Set_Process_Priority" satisfying the "step consistent" property*}
  
  lemma set_process_priority_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Set_Priority p pri))"
    using set_process_priority_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "Start_Process" satisfying the "step consistent" property*}
  
  lemma start_process_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Start_Process p))"
    using start_process_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "Stop_Process" satisfying the "step consistent" property*}
  
  lemma stop_process_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Stop_Process p))"
    using stop_process_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast  

subsubsection{*proving "Suspend_Process" satisfying the "step consistent" property*}
  
  lemma suspend_process_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Suspend_Process p))"
    using suspend_process_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "Resume_Process" satisfying the "step consistent" property*}
  
  lemma resume_process_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Resume_Process p))"
    using resume_process_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "Get_Process_Status" satisfying the "step consistent" property*}
  
  lemma get_process_status_presrv_wk_stp_cons_e: "weak_step_consistent_e (hyperc' (Get_Process_Status p))"
    using get_process_status_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving "Schedule_process" satisfying the "step consistent" property*}
  
  lemma schedule_process_presrv_wk_stp_cons_e: "weak_step_consistent_e (sys' Schedule_Process)"
    using schedule_process_presrv_wk_stp_cons_new_e weak_step_consistent_evt_ref eR_def
      SK_TopSpec.weak_step_consistent_all_evt weak_step_consistent weak_step_consistent_new_evt_ref by blast

subsubsection{*proving the "step consistent" property*}
  theorem weak_step_consistent:weak_step_consistent
    proof -
      {
        fix e
        have "weak_step_consistent_e e"
        proof(induct e)
          case (hyperc' x) show ?case 
          proof(induct x)
            case (Create_Sampling_Port x) show ?case
              by (simp add: crt_smpl_portR_presrv_wk_stp_cons_e) 
            case (Write_Sampling_Message x y) show ?case
              by (simp add: write_smpl_msgR_presrv_wk_stp_cons_e) 
            case (Read_Sampling_Message x) show ?case
              by (simp add: read_smpl_msgR_presrv_wk_stp_cons_e) 
            case (Get_Sampling_Portid x) show ?case 
              by (simp add: get_smpl_pidR_presrv_wk_stp_cons_e)
            case (Get_Sampling_Portstatus x) show ?case
              by (simp add: get_smpl_pstsR_presrv_wk_stp_cons_e)
            case (Create_Queuing_Port x) show ?case 
              by (simp add: crt_que_portR_presrv_wk_stp_cons_e)
            case (Send_Queuing_Message x y) show ?case
              by (simp add: snd_que_msg_lstR_presrv_wk_stp_cons_e)
            case (Receive_Queuing_Message x) show ?case
              by (simp add: rec_que_msgR_presrv_wk_stp_cons_e)
            case (Get_Queuing_Portid x) show ?case
              by (simp add: get_que_pidR_presrv_wk_stp_cons_e)
            case (Get_Queuing_Portstatus x) show ?case
              by (simp add: get_que_pstsR_presrv_wk_stp_cons_e)
            case (Clear_Queuing_Port x) show ?case
              by (simp add: clr_que_portR_presrv_wk_stp_cons_e)
            case (Set_Partition_Mode x) show ?case
              by (simp add: set_part_modeR_presrv_wk_stp_cons_e)
            case (Get_Partition_Status) show ?case
              by (simp add: get_part_statusR_presrv_wk_stp_cons_e)
            case (Create_Process x) show ?case
              by (simp add: create_process_presrv_wk_stp_cons_e)
            case (Start_Process x1) show ?case
              by (simp add: start_process_presrv_wk_stp_cons_e)
            case (Stop_Process x1) show ?case
              by (simp add: stop_process_presrv_wk_stp_cons_e)
            case (Resume_Process x1) show ?case
              by (simp add: resume_process_presrv_wk_stp_cons_e)
            case (Suspend_Process x1) show ?case
              by (simp add: suspend_process_presrv_wk_stp_cons_e)
            case (Set_Priority x1 y1) show ?case
              by (simp add: set_process_priority_presrv_wk_stp_cons_e)
            case (Get_Process_Status x1) show ?case
              by (simp add: get_process_status_presrv_wk_stp_cons_e)
          qed
        case (sys' x) show ?case
          proof(induct x)
            case (Schedule) show ?case
              by (simp add: scheduleR_presrv_wk_stp_cons_e) 
            case (Transfer_Sampling_Message c) show ?case
              by (simp add: trans_smpl_msgR_presrv_wk_stp_cons_e)
            case (Transfer_Queuing_Message c) show ?case
              by (simp add: trans_que_msg_mlostR_presrv_wk_stp_cons_e) 
            case (Schedule_Process) show ?case
              by (simp add: schedule_process_presrv_wk_stp_cons_e) 
          qed
        qed
      }
      then show ?thesis using weak_step_consistent_all_evt by simp
    qed

subsection{* Information flow security of second-level specification *}
  theorem noninfluence_gen_sat : noninfluence_gen 
    by (simp add: UnwindingTheorem1 local_respect weak_step_consistent)

  theorem strong_noninfluence_sat :strong_noninfluence
    by (simp add: noninfluence_gen_sat thm12)

  theorem noninfluence_sat :noninfluence
    by (simp add: local_respect noninf_impl_weak strong_noninfluence_sat weak_step_consistent weak_with_step_cons)
    
  theorem nonleakage_sat :nonleakage
    by (simp add: strong_noninfluence_sat thm8) 
  
  theorem noninterference_r_sat :noninterference_r
    by (simp add: strong_noninfluence_sat thm6)
    
  theorem noninterference_sat :noninterference
    by (simp add: noninterference_r_sat thm4)
    
  theorem weak_noninterference_r_sat :weak_noninterference_r
    by (simp add: noninfluence_sat thm11)
    
  theorem weak_noninterference_sat :weak_noninterference
    by (simp add: noninterference_sat thm2)   

end
