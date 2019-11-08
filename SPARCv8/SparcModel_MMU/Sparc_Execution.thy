\<comment> \<open>* Copyright 2016, NTU
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * Author: Zhe Hou, David Sanan.\<close>

theory Sparc_Execution
imports Main Sparc_Instruction Sparc_State Sparc_Types 
"HOL-Eisbach.Eisbach_Tools"
begin

primrec sum :: "nat \<Rightarrow> nat" where
"sum 0 = 0" |
"sum (Suc n) = Suc n + sum n"

definition select_trap :: "('a,Trap) sparc_state_monad"
where "select_trap \<equiv>
  do
    traps \<leftarrow> gets (\<lambda>s. (get_trap_set s));
    rt_val \<leftarrow> gets (\<lambda>s. (reset_trap_val s));
    psr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PSR s));
    et_val \<leftarrow> gets (\<lambda>s. (get_ET psr_val));
    modify (\<lambda>s. (emp_trap_set s));
    if rt_val = True then \<comment> \<open> ignore ET, and leave tt unchaged \<close>
      return (reset)
    else if et_val = 0 then \<comment> \<open> go to error mode, machine needs reset \<close>
      do                
        set_exe_mode False;
        fail
      od
    \<comment>\<open> By the SPARCv8 manual only 1 of the following traps could be in traps. \<close>
    else if data_store_error \<in> traps  then
      do
        write_cpu_tt (0b00101011::word8);
        return (data_store_error)
      od
    else if instruction_access_error \<in> traps then
      do
        write_cpu_tt (0b00100001::word8);
        return (instruction_access_error)
      od
    else if r_register_access_error \<in> traps then
      do
        write_cpu_tt (0b00100000::word8);
        return (r_register_access_error)
      od
    else if instruction_access_exception \<in> traps then
      do
        write_cpu_tt (0b00000001::word8);
        return (instruction_access_exception)
      od
    else if privileged_instruction \<in> traps then  
      do
        write_cpu_tt (0b00000011::word8);
        return (privileged_instruction)
      od
    else if illegal_instruction \<in> traps then
      do
        write_cpu_tt (0b00000010::word8);
        return (illegal_instruction)
      od
    else if fp_disabled \<in> traps then
      do
        write_cpu_tt (0b00000100::word8);
        return (fp_disabled)
      od
    else if cp_disabled \<in> traps then
      do
        write_cpu_tt (0b00100100::word8);
        return (cp_disabled)
      od
    else if unimplemented_FLUSH \<in> traps then
      do
        write_cpu_tt (0b00100101::word8);
        return (unimplemented_FLUSH)
      od
    else if window_overflow \<in> traps then
      do
        write_cpu_tt (0b00000101::word8);
        return (window_overflow)
      od
    else if window_underflow \<in> traps then
      do
        write_cpu_tt (0b00000110::word8);
        return (window_underflow)
      od  
    else if mem_address_not_aligned \<in> traps then
      do
        write_cpu_tt (0b00000111::word8);
        return (mem_address_not_aligned)
      od
    else if fp_exception \<in> traps then
      do  
        write_cpu_tt (0b00001000::word8);
        return (fp_exception)
      od
    else if cp_exception \<in> traps then
      do
        write_cpu_tt (0b00101000::word8);
        return (cp_exception)
      od
    else if data_access_error \<in> traps then
      do
        write_cpu_tt (0b00101001::word8);
        return (data_access_error)
      od
    else if data_access_exception \<in> traps then
      do
        write_cpu_tt (0b00001001::word8);
        return (data_access_exception)
      od  
    else if tag_overflow \<in> traps then
      do
        write_cpu_tt (0b00001010::word8);
        return (tag_overflow)
      od
    else if division_by_zero \<in> traps then
      do
        write_cpu_tt (0b00101010::word8);
        return (division_by_zero)
      od
    else if trap_instruction \<in> traps then
      do 
        ticc_trap_type \<leftarrow> gets (\<lambda>s. (ticc_trap_type_val s));
        write_cpu_tt (word_cat (1::word1) ticc_trap_type);
        return (trap_instruction)
      od
    \<comment> \<open>else if interrupt_level > 0 then \<close>
    \<comment> \<open> We don't consider interrupt_level \<close>
    else return (No_Trap)
  od"

definition exe_trap_st_pc :: "unit \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "exe_trap_st_pc _ \<equiv>
  do
    annul \<leftarrow> gets (\<lambda>s. (annul_val s));
    pc_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PC s));
    npc_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val nPC s));
    curr_win \<leftarrow> get_curr_win();
    if annul = False then
      do
        write_reg pc_val curr_win (word_of_int 17);
        write_reg npc_val curr_win (word_of_int 18);
        return ()
      od
    else \<comment>\<open> annul = True \<close> 
      do
        write_reg npc_val curr_win (word_of_int 17);
        write_reg (npc_val + 4) curr_win (word_of_int 18);
        set_annul False;
        return ()
      od
  od"

definition exe_trap_wr_pc :: "unit \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "exe_trap_wr_pc _ \<equiv>
  do
    psr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PSR s));
    new_psr_val \<leftarrow> gets (\<lambda>s. (update_S (1::word1) psr_val));
    write_cpu new_psr_val PSR;
    reset_trap \<leftarrow> gets (\<lambda>s. (reset_trap_val s));
    tbr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val TBR s));
    if reset_trap = False then
      do
        write_cpu tbr_val PC;
        write_cpu (tbr_val + 4) nPC;
        return ()
      od
    else \<comment>\<open> reset_trap = True \<close>
      do
        write_cpu 0 PC;
        write_cpu 4 nPC;
        set_reset_trap False;
        return ()
      od
  od"
  
definition execute_trap :: "('a::len0,Trap option) sparc_state_monad"
where "execute_trap \<equiv>
  do
    trap \<leftarrow> select_trap; 
    err_mode \<leftarrow> gets (\<lambda>s. (err_mode_val s));
    if err_mode = True then 
      \<comment> \<open> The SparcV8 manual doesn't say what to do. \<close>
      return None
    else
      do 
        psr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PSR s));
        s_val \<leftarrow> gets (\<lambda>s. ((ucast (get_S psr_val))::word1));
        curr_win \<leftarrow> get_curr_win();
        new_cwp \<leftarrow> gets (\<lambda>s. ((word_of_int (((uint curr_win) - 1) mod NWINDOWS)))::word5);
        new_psr_val \<leftarrow> gets (\<lambda>s. (update_PSR_exe_trap new_cwp (0::word1) s_val psr_val));
        write_cpu new_psr_val PSR;          
        exe_trap_st_pc();         
        exe_trap_wr_pc();
        return (Some trap)
     od 
  od"

definition dispatch_instruction :: "instruction \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "dispatch_instruction instr \<equiv> 
  let instr_name = fst instr in
  do
    traps \<leftarrow> gets (\<lambda>s. (get_trap_set s));
    if traps = {} then 
      if instr_name \<in> {load_store_type LDSB,load_store_type LDUB,
        load_store_type LDUBA,load_store_type LDUH,load_store_type LD,
        load_store_type LDA,load_store_type LDD} then
        load_instr instr
      else if instr_name \<in> {load_store_type STB,load_store_type STH,
        load_store_type ST,load_store_type STA,load_store_type STD} then
        store_instr instr
      else if instr_name \<in> {sethi_type SETHI} then
        sethi_instr instr
      else if instr_name \<in> {nop_type NOP} then
        nop_instr instr
      else if instr_name \<in> {logic_type ANDs,logic_type ANDcc,logic_type ANDN,
        logic_type ANDNcc,logic_type ORs,logic_type ORcc,logic_type ORN,
        logic_type XORs,logic_type XNOR} then
        logical_instr instr
      else if instr_name \<in> {shift_type SLL,shift_type SRL,shift_type SRA} then
        shift_instr instr
      else if instr_name \<in> {arith_type ADD,arith_type ADDcc,arith_type ADDX} then
        add_instr instr
      else if instr_name \<in> {arith_type SUB,arith_type SUBcc,arith_type SUBX} then
        sub_instr instr
      else if instr_name \<in> {arith_type UMUL,arith_type SMUL,arith_type SMULcc} then
        mul_instr instr
      else if instr_name \<in> {arith_type UDIV,arith_type UDIVcc,arith_type SDIV} then
        div_instr instr
      else if instr_name \<in> {ctrl_type SAVE,ctrl_type RESTORE} then
        save_restore_instr instr
      else if instr_name \<in> {call_type CALL} then
        call_instr instr
      else if instr_name \<in> {ctrl_type JMPL} then
        jmpl_instr instr
      else if instr_name \<in> {ctrl_type RETT} then
        rett_instr instr
      else if instr_name \<in> {sreg_type RDY,sreg_type RDPSR,sreg_type RDWIM,
        sreg_type RDTBR} then
        read_state_reg_instr instr
      else if instr_name \<in> {sreg_type WRY,sreg_type WRPSR,sreg_type WRWIM,
        sreg_type WRTBR} then 
        write_state_reg_instr instr
      else if instr_name \<in> {load_store_type FLUSH} then
        flush_instr instr
      else if instr_name \<in> {bicc_type BE,bicc_type BNE,bicc_type BGU,
        bicc_type BLE,bicc_type BL,bicc_type BGE,bicc_type BNEG,bicc_type BG,
        bicc_type BCS,bicc_type BLEU,bicc_type BCC,bicc_type BA,bicc_type BN} then
        branch_instr instr
      else if instr_name \<in> {load_store_type CASA, load_store_type CASXA} then
        comp_swap_instr instr
      else fail 
    else return ()
  od"

definition supported_instruction :: "sparc_operation \<Rightarrow> bool"
where "supported_instruction instr \<equiv>
  if instr \<in> {load_store_type LDSB,load_store_type LDUB,load_store_type LDUBA,
              load_store_type LDUH,load_store_type LD,load_store_type LDA,
              load_store_type LDD,
              load_store_type STB,load_store_type STH,load_store_type ST,
              load_store_type STA,load_store_type STD,
              sethi_type SETHI,
              nop_type NOP,
              logic_type ANDs,logic_type ANDcc,logic_type ANDN,logic_type ANDNcc,
              logic_type ORs,logic_type ORcc,logic_type ORN,logic_type XORs,
              logic_type XNOR,
              shift_type SLL,shift_type SRL,shift_type SRA,
              arith_type ADD,arith_type ADDcc,arith_type ADDX,
              arith_type SUB,arith_type SUBcc,arith_type SUBX,
              arith_type UMUL,arith_type SMUL,arith_type SMULcc,
              arith_type UDIV,arith_type UDIVcc,arith_type SDIV,
              ctrl_type SAVE,ctrl_type RESTORE,
              call_type CALL,
              ctrl_type JMPL,
              ctrl_type RETT,
              sreg_type RDY,sreg_type RDPSR,sreg_type RDWIM,sreg_type RDTBR,
              sreg_type WRY,sreg_type WRPSR,sreg_type WRWIM,sreg_type WRTBR,
              load_store_type FLUSH,
              bicc_type BE,bicc_type BNE,bicc_type BGU,bicc_type BLE,
              bicc_type BL,bicc_type BGE,bicc_type BNEG,bicc_type BG,
              bicc_type BCS,bicc_type BLEU,bicc_type BCC,bicc_type BA,
              bicc_type BN,
              load_store_type CASA, load_store_type CASXA} 
    then True
  else False
"

definition execute_instr_sub1 :: "instruction \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "execute_instr_sub1 instr \<equiv>
  do
    instr_name \<leftarrow> gets (\<lambda>s. (fst instr));
    traps2 \<leftarrow> gets (\<lambda>s. (get_trap_set s));
    if traps2 = {} \<and> instr_name \<notin> {call_type CALL,ctrl_type RETT,ctrl_type JMPL,
                                   bicc_type BE,bicc_type BNE,bicc_type BGU,
                                   bicc_type BLE,bicc_type BL,bicc_type BGE,
                                   bicc_type BNEG,bicc_type BG,
                                   bicc_type BCS,bicc_type BLEU,bicc_type BCC,
                                   bicc_type BA,bicc_type BN} then
    do
      npc_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val nPC s));
      write_cpu npc_val PC;
      write_cpu (npc_val + 4) nPC;
      return ()
    od
    else return ()
  od"

definition execute_instruction :: " ('a::len0,(instruction + Trap) option) sparc_state_monad"
  where "execute_instruction \<equiv> 
  do
    traps \<leftarrow> gets (\<lambda>s. (get_trap_set s));
    if traps = {} then      
    do
      exe_mode \<leftarrow> gets (\<lambda>s. (exe_mode_val s));
      if exe_mode = True then
      do      
        modify (\<lambda>s. (delayed_pool_write s));
        fetch_result \<leftarrow> gets (\<lambda>s. (fetch_instruction s));
        case fetch_result of 
        Inl e1 \<Rightarrow> (do \<comment> \<open> Memory address in PC is not aligned. \<close>
                      \<comment> \<open> Actually, SparcV8 manual doens't check alignment here. \<close>
                    raise_trap instruction_access_exception;
                    return (Some (Inr add_instruction_access_exception))
                  od) 
        | Inr v1 \<Rightarrow> (do
          dec \<leftarrow> gets (\<lambda>s. (decode_instruction v1));
          case dec of 
            Inl e2 \<Rightarrow> ( \<comment> \<open> Instruction is ill-formatted. \<close>
                        fail
                      )
            | Inr v2 \<Rightarrow> (do
              instr \<leftarrow> gets (\<lambda>s. (v2));
              annul \<leftarrow> gets (\<lambda>s. (annul_val s));
              if annul = False then 
              do
                dispatch_instruction instr;
                execute_instr_sub1 instr;
                return (Some (Inl instr))
              od
              else \<comment> \<open> annul \<noteq> False \<close>
              do
                set_annul False;
                npc_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val nPC s));
                write_cpu npc_val PC;
                write_cpu (npc_val + 4) nPC;
                return (Some (Inr Annul))
              od
            od)
        od) 
      od     
      else return None \<comment> \<open> Not in execute_mode. \<close> 
    od
    else \<comment> \<open> traps is not empty, which means trap = 1. \<close>
    do             
      trap \<leftarrow> execute_trap;
      if trap = None then 
        return None 
      else
        return (Some (Inr (the trap)))
    od
 od"

definition NEXT :: "('a::len0)sparc_state \<Rightarrow> ('a)sparc_state option"
where "NEXT s \<equiv> case execute_instruction s of (_,True) \<Rightarrow> None
| (s',False) \<Rightarrow> Some (snd (THE x. x\<in>s'))" 

definition good_context :: "('a::len0) sparc_state \<Rightarrow> bool"
where "good_context s \<equiv> 
  let traps = get_trap_set s;
      psr_val = cpu_reg_val PSR s;
      et_val = get_ET psr_val;
      rt_val = reset_trap_val s
  in
  if traps \<noteq> {} \<and> rt_val = False \<and> et_val = 0 then False \<comment> \<open> enter error_mode in select_traps. \<close>
  else
    let s' = delayed_pool_write s in
    case fetch_instruction s' of
    \<comment> \<open> instruction_access_exception is handled in the next state. \<close>
    Inl _ \<Rightarrow> True 
    |Inr v \<Rightarrow> (
      case decode_instruction v of 
      Inl _ \<Rightarrow> False 
      |Inr instr \<Rightarrow> (
        let annul = annul_val s' in
        if annul = True then True
        else \<comment> \<open> annul = False \<close>
          if supported_instruction (fst instr) then
            \<comment> \<open> The only instruction that could fail is RETT. \<close>
            if (fst instr) = ctrl_type RETT then
              let curr_win_r = (get_CWP (cpu_reg_val PSR s'));
                  new_cwp_int_r = (((uint curr_win_r) + 1) mod NWINDOWS);
                  wim_val_r = cpu_reg_val WIM s';
                  psr_val_r = cpu_reg_val PSR s';
                  et_val_r = get_ET psr_val_r;
                  s_val_r = (ucast (get_S psr_val_r))::word1;
                  op_list_r = snd instr;
                  addr_r = get_addr (snd instr) s'
              in
              if et_val_r = 1 then True
              else if s_val_r = 0 then False
              else if (get_WIM_bit (nat new_cwp_int_r) wim_val_r) \<noteq> 0 then False
              else if (bitAND addr_r (0b00000000000000000000000000000011::word32)) \<noteq> 0 then False
              else True
            else True
          else False \<comment> \<open> Unsupported instruction. \<close>
      )  
    )
"


type_synonym ('a)config = "((instruction + Trap) list \<times> 'a sparc_state) \<times> bool"

\<comment> \<open> inductive seq_exec_i:: "('a::len0) config \<Rightarrow>('a::len0) config \<Rightarrow> bool"
("\<turnstile> (_ \<rightarrow>/ _)" [81,81] 100) 
  where "seq_exec_i 0 l ((i, s),v)"
  |"seq_exec_i n l ((i, s),True)"
  |"l\<noteq>[]  \<Longrightarrow> last l = (load_store_type u,ops) \<Longrightarrow> seq_exec_i n l ((i, s),v)"
  | "\<lbrakk>seq_exec_i (n+1) l ((i, s),False); l=[] \<or> last l \<noteq> (load_store_type u,ops);       
      ((Some i1, s1),v) = (execute_instruction1  s) \<rbrakk> \<Longrightarrow> seq_exec_i n (l@[i1]) ((i, s1),v)" \<close>


definition mem_access :: "(instruction + Trap) \<Rightarrow> bool"
  where "mem_access evnt \<equiv> 
  case evnt of Inr t \<Rightarrow> False
| Inl (inst,ops) \<Rightarrow> 
  (let ASI_mem = uint (get_operand_asi (ops !((length ops)-2))) = 10 \<or> 
                uint (get_operand_asi (ops !((length ops)-2))) = 11 in
  case inst of (load_store_type lst) \<Rightarrow>                               
    (case lst of LDUBA  \<Rightarrow> ASI_mem     
               | LDA    \<Rightarrow> ASI_mem    
               | STA     \<Rightarrow> ASI_mem  
               | LDSBA   \<Rightarrow> ASI_mem 
               | LDSHA    \<Rightarrow> ASI_mem
               | LDUHA    \<Rightarrow> ASI_mem
               | LDDA     \<Rightarrow> ASI_mem
               | STBA     \<Rightarrow> ASI_mem
               | STHA    \<Rightarrow> ASI_mem
               | STDA     \<Rightarrow> ASI_mem               
               | LDSTUBA  \<Rightarrow> ASI_mem
               | SWAPA    \<Rightarrow> ASI_mem
               | CASA     \<Rightarrow> ASI_mem
               | CASXA  \<Rightarrow> ASI_mem
               | _ \<Rightarrow> True)
  | _ \<Rightarrow> False)"


inductive seq_exec_ind:: "word32 set \<Rightarrow> ('a::len0) config \<Rightarrow>('a::len0) config \<Rightarrow> bool"
("_ \<turnstile> (_ \<rightarrow>/ _)" [81,81] 100) for \<Gamma>::"word32 set"
where                      
 arch_step: "\<lbrakk>\<alpha>=[] \<or>  \<not> mem_access (last \<alpha>) ; cpu_reg_val PC \<sigma> \<notin> \<Gamma>;
             (Some i, \<sigma>')\<in>\<sigma>'s ; (\<sigma>'s,v) = (execute_instruction  \<sigma>) \<rbrakk> \<Longrightarrow> 
  \<Gamma> \<turnstile> ((\<alpha>,\<sigma>),False) \<rightarrow>  ((\<alpha>@[i], \<sigma>'),v)"

lemma 
  assumes a0:"({(Some (Inl (ins,opns)), \<sigma>')},v) = (execute_instruction  \<sigma>)" and
          a1:"\<nexists>i. ins = load_store_type i"        
        shows "mem \<sigma>' = mem \<sigma>"
  using a0 unfolding execute_instruction_def  \<comment> \<open> apply wp \<close>
  sorry        

abbreviation 
 "step_rtrancl" :: "[word32 set, ('a::len0) config,('a::len0) config] \<Rightarrow> bool"
                                ("_\<turnstile>(_ \<rightarrow>\<^sup>+/ _)" [81,81] 100)
 where                                
  "\<Gamma>\<turnstile>cf0 \<rightarrow>\<^sup>+ cf1 \<equiv> ((CONST seq_exec_ind \<Gamma>))\<^sup>+\<^sup>+ cf0 cf1" 

definition final_cfg::"word32 set \<Rightarrow> ('a::len0) config \<Rightarrow> bool"
  where
"final_cfg \<Gamma> cfg \<equiv> \<nexists>cfg'. \<Gamma> \<turnstile> cfg \<rightarrow>  cfg'"

abbreviation 
 "step_rtrancl_f" :: "[word32 set, ('a::len0) config,('a::len0) config] \<Rightarrow> bool"
                                ("_\<turnstile>\<^sub>f(_ \<rightarrow>\<^sup>+/ _)" [81,81] 100)
 where                                
  "\<Gamma>\<turnstile>\<^sub>f cf0 \<rightarrow>\<^sup>+ cf1 \<equiv> (\<Gamma>\<turnstile>cf0 \<rightarrow>\<^sup>+ cf1) \<and> final_cfg \<Gamma> cf1" 

inductive_set cptn\<^sub>s::"(word32 set \<times> ((instruction + Trap) list) list \<times> (('a::len0) sparc_state \<times> bool) list) set"
  where 
single:"(\<Gamma>,[],[cfg]) \<in> cptn\<^sub>s"
|steps:"\<lbrakk>\<Gamma> \<turnstile>\<^sub>f (([],\<sigma>),st) \<rightarrow>\<^sup>+  ((\<alpha>', \<sigma>'),st'); (\<Gamma>, (\<alpha>, ((\<sigma>',st')#xs))) \<in> cptn\<^sub>s \<rbrakk> \<Longrightarrow> 
           (\<Gamma>,\<alpha>'#\<alpha>,(\<sigma>,st)#((\<sigma>',st')#xs)) \<in> cptn\<^sub>s"

consts max_proc :: nat 

type_synonym proc = nat


record (overloaded) ('a) sparc_state_multi = 
 cpus:: "('a) sparc_local_state list"
 memg:: mem_context

definition sparc_multi_to_seq::"nat \<Rightarrow> ('a::len0) sparc_state_multi \<Rightarrow> ('a::len0) sparc_state"
  where
"sparc_multi_to_seq i mst \<equiv> sparc_local_state.extend ((cpus mst)!i) (sparc_state.fields (memg mst))"
                                                                       
definition sparc_seq_to_local::"('a::len0) sparc_state \<Rightarrow> ('a::len0) sparc_local_state"
  where
"sparc_seq_to_local st \<equiv> sparc_local_state.truncate st"

inductive par_exec:: "(nat \<Rightarrow> word32 set) \<Rightarrow> (((instruction + Trap) list) list \<times>  ('a::len0) sparc_state_multi) \<times> bool \<Rightarrow> 
                        (((instruction + Trap) list) list \<times> ('a::len0) sparc_state_multi) \<times> bool \<Rightarrow> bool"
("_ \<turnstile>\<^sub>p (_ \<rightarrow>/ _)" [81,81] 100) for \<Gamma>::"nat \<Rightarrow> word32 set"
where   
 arch_step: "\<lbrakk>i<max_proc; 
              (\<Gamma> i)\<turnstile>\<^sub>f (([],(sparc_multi_to_seq i \<sigma>)),val) \<rightarrow>\<^sup>+ ((\<alpha>\<^sub>l,\<sigma>\<^sub>l'),val')  \<rbrakk> \<Longrightarrow> 
              \<Gamma> \<turnstile>\<^sub>p ((\<alpha>,\<sigma>),val) \<rightarrow> ((\<alpha>[i:=\<alpha>!i@\<alpha>\<^sub>l],\<lparr>cpus = (cpus \<sigma>)[i:= sparc_seq_to_local \<sigma>\<^sub>l'], memg = (mem \<sigma>\<^sub>l')\<rparr>),val')"

inductive_cases 
par_exec_ind_cases: "\<Gamma> \<turnstile>\<^sub>p ((\<alpha>,\<sigma>),st) \<rightarrow> ((\<alpha>', \<sigma>'),st')"


lemma par_exec_trace_i:
  assumes a0:"length \<alpha> = max_proc" and
              a1:"\<Gamma> \<turnstile>\<^sub>p ((\<alpha>,\<sigma>),st) \<rightarrow> ((\<alpha>', \<sigma>'),st')"
  shows "\<exists>i. i<length \<alpha> \<and> (\<forall>j. j\<noteq>i \<longrightarrow> \<alpha>'!j = \<alpha>!j) \<and> (\<exists>e. \<alpha>'!i = \<alpha>!i@e)" 
proof-
  obtain i e where "i< length \<alpha>  \<and> \<alpha>' = \<alpha>[i := \<alpha> ! i @ e]" 
    using par_exec_ind_cases[OF a1] a0 by fastforce  
  then have "i< length \<alpha>" and "\<alpha>'!i = \<alpha>!i@e"  and "\<forall>j. j\<noteq>i \<longrightarrow> \<alpha>'!j = \<alpha>!j"  by auto
  then show ?thesis by blast
qed

lemma par_exec_state_i:
  assumes a0:"length (cpus \<sigma>) = max_proc" and
              a1:"\<Gamma> \<turnstile>\<^sub>p ((\<alpha>,\<sigma>),st) \<rightarrow> ((\<alpha>', \<sigma>'),st')"
            shows "\<exists>i \<sigma>\<^sub>l' \<alpha>\<^sub>l. ((\<Gamma> i)\<turnstile>\<^sub>f (([],(sparc_multi_to_seq i \<sigma>)),st) \<rightarrow>\<^sup>+ ((\<alpha>\<^sub>l,\<sigma>\<^sub>l'),st')) \<and> 
                           memg \<sigma>' = mem \<sigma>\<^sub>l' \<and> 
                           (\<forall>j. j\<noteq>i \<longrightarrow> (cpus \<sigma>')!j = (cpus \<sigma>)!j) \<and> 
                           (cpus \<sigma>')!i = sparc_seq_to_local \<sigma>\<^sub>l'" 
proof-
  obtain i \<sigma>\<^sub>l' \<alpha>\<^sub>l where "i< length (cpus \<sigma>)  \<and> 
                        ((\<Gamma> i)\<turnstile>\<^sub>f (([],(sparc_multi_to_seq i \<sigma>)),st) \<rightarrow>\<^sup>+ ((\<alpha>\<^sub>l,\<sigma>\<^sub>l'),st')) \<and> 
                        \<sigma>' = \<lparr>cpus = (cpus \<sigma>)[i := sparc_seq_to_local \<sigma>\<^sub>l'], memg = mem \<sigma>\<^sub>l'\<rparr> " 
    using par_exec_ind_cases[OF a1] a0 by fastforce 
  moreover have "memg \<sigma>' = mem \<sigma>\<^sub>l'" and 
                "(cpus \<sigma>')!i = sparc_seq_to_local \<sigma>\<^sub>l'"  and "(\<forall>j. j\<noteq>i \<longrightarrow> (cpus \<sigma>')!j = (cpus \<sigma>)!j)"
    using calculation  by auto
  ultimately show ?thesis by blast
qed

lemma par_exec_i:
  assumes a0:"length \<alpha> = max_proc" and a0':"length (cpus \<sigma>) = max_proc" and
              a1:"\<Gamma> \<turnstile>\<^sub>p ((\<alpha>,\<sigma>),st) \<rightarrow> ((\<alpha>', \<sigma>'),st')"
            shows "\<exists>i \<sigma>\<^sub>l' \<alpha>\<^sub>l. i<length \<alpha> \<and> (\<forall>j. j\<noteq>i \<longrightarrow> \<alpha>'!j = \<alpha>!j) \<and>  \<alpha>'!i = \<alpha>!i@\<alpha>\<^sub>l \<and>
                     ((\<Gamma> i)\<turnstile>\<^sub>f (([],(sparc_multi_to_seq i \<sigma>)),st) \<rightarrow>\<^sup>+ ((\<alpha>\<^sub>l,\<sigma>\<^sub>l'),st')) \<and> 
                           memg \<sigma>' = mem \<sigma>\<^sub>l' \<and> 
                           (\<forall>j. j\<noteq>i \<longrightarrow> (cpus \<sigma>')!j = (cpus \<sigma>)!j) \<and> 
                           (cpus \<sigma>')!i = sparc_seq_to_local \<sigma>\<^sub>l'" 
proof-
  obtain i \<sigma>\<^sub>l' \<alpha>\<^sub>l where "i< max_proc  \<and> \<alpha>' = \<alpha>[i := \<alpha> ! i @ \<alpha>\<^sub>l] \<and>
                        ((\<Gamma> i)\<turnstile>\<^sub>f (([],(sparc_multi_to_seq i \<sigma>)),st) \<rightarrow>\<^sup>+ ((\<alpha>\<^sub>l,\<sigma>\<^sub>l'),st')) \<and> 
                        \<sigma>' = \<lparr>cpus = (cpus \<sigma>)[i := sparc_seq_to_local \<sigma>\<^sub>l'], memg = mem \<sigma>\<^sub>l'\<rparr> " 
    by (auto intro:par_exec_ind_cases[OF a1] )
  moreover have "i< length \<alpha>" and "\<alpha>'!i = \<alpha>!i@\<alpha>\<^sub>l"  and "\<forall>j. j\<noteq>i \<longrightarrow> \<alpha>'!j = \<alpha>!j" and 
                "memg \<sigma>' = mem \<sigma>\<^sub>l'" and "(cpus \<sigma>')!i = sparc_seq_to_local \<sigma>\<^sub>l'"  and 
                "(\<forall>j. j\<noteq>i \<longrightarrow> (cpus \<sigma>')!j = (cpus \<sigma>)!j)"
    using a0 a0' calculation  by auto
  ultimately show ?thesis by blast
qed

  

inductive_set cptn::"((nat \<Rightarrow> word32 set) \<times>  (((instruction + Trap) list) list) \<times> (nat\<times>('a::len0) sparc_state_multi \<times> bool) list) set"
  where 
cptn1:"\<lbrakk>length \<alpha> = max_proc\<rbrakk> \<Longrightarrow> (\<Gamma>,\<alpha>,[cfg]) \<in> cptn "
|cptns:"\<lbrakk>\<Gamma> \<turnstile>\<^sub>p ((\<alpha>,\<sigma>),st) \<rightarrow> ((\<alpha>', \<sigma>'),st'); (\<Gamma>, (\<alpha>, ((j,\<sigma>',st')#xs))) \<in> cptn  \<rbrakk> \<Longrightarrow> 
            (\<Gamma>,\<alpha>',(i,\<sigma>,st)#((j,\<sigma>',st')#xs)) \<in> cptn"



type_synonym leon3_state = "(5) sparc_state"

type_synonym ('e) leon3_state_monad = "(leon3_state, 'e) nondet_monad"

\<comment> \<open> definition execute_leon3_instruction:: " (unit) leon3_state_monad"
where "execute_leon3_instruction \<equiv> execute_instruction"

definition seq_exec_leon3:: "nat \<Rightarrow> (unit) leon3_state_monad"
where "seq_exec_leon3 \<equiv> seq_exec" \<close>

end
