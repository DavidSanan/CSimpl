\<comment>\<open>
 * Copyright 2016, NTU
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * Author: Zhe Hou, David Sanan.
 \<close>

text \<open>SPARC instruction model\<close>
text \<open>This file takes the instructions represented as monads in Sparc\_Instructions  
       and provides wp rules for each of them\<close>
theory Sparc_VCG
imports Main Sparc_Types Sparc_Instruction "Lib.NonDetMonadVCG" Word_Lib.Word_Lemmas_32 Word_Lib.WordSetup
begin
                                          
lemma get_curr_win_wp:"\<lbrace>(\<lambda>\<sigma>. Q (ucast (get_CWP (cpu_reg_val PSR \<sigma>))) \<sigma>)  \<rbrace> 
        ((get_curr_win ())::(('a::len0) sparc_state, 'a word) nondet_monad) 
 \<lbrace> Q \<rbrace>"
  unfolding get_curr_win_def 
  by auto

lemma write_cpu_wp:"\<lbrace>(\<lambda>\<sigma>. Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(cr := w))\<rparr>))    \<rbrace> 
        ((write_cpu w cr)) 
 \<lbrace> Q \<rbrace>"     
  unfolding write_cpu_def cpu_reg_mod_def
  by wp


lemma write_reg_wp':"     
      r = 0 \<longrightarrow> P = (\<lambda>\<sigma>. Q () \<sigma>) \<Longrightarrow>
      0 < r \<and> r < 8 \<longrightarrow> P = (\<lambda>\<sigma>. Q () (\<sigma>\<lparr>user_reg:= ((fst (user_reg \<sigma>))((scast r):= v), snd (user_reg \<sigma>))\<rparr>))  \<Longrightarrow>
      7 < r \<and> r < 16 \<longrightarrow> P = (\<lambda>\<sigma>. Q () (\<sigma>\<lparr>user_reg:= (fst (user_reg \<sigma>),
                                                     (snd (user_reg \<sigma>))((w - 1):= 
                                                        (((snd (user_reg \<sigma>)) (w - 1))
                                                              ((scast (r - 8)):= v))))\<rparr>)) \<Longrightarrow>
      15 < r \<and> r < 24 \<longrightarrow> P = (\<lambda>\<sigma>. Q () (\<sigma>\<lparr>user_reg:= (fst (user_reg \<sigma>),
                                                     (snd (user_reg \<sigma>))(w:= 
                                                        (((snd (user_reg \<sigma>)) w)
                                                              ((scast (r - 16)):= v))))\<rparr>)) \<Longrightarrow>
      23 < r \<and> r \<le> 31 \<longrightarrow> P = (\<lambda>\<sigma>. Q () (\<sigma>\<lparr>user_reg:= (fst (user_reg \<sigma>),
                                                     (snd (user_reg \<sigma>))(w + 1:= 
                                                        (((snd (user_reg \<sigma>)) (w + 1))
                                                              ((scast (r - 24)):= v))))\<rparr>)) \<Longrightarrow>
      \<lbrace> P \<rbrace>((write_reg v w r)::(('a::len0) sparc_state, unit) nondet_monad) \<lbrace> Q \<rbrace>"     
  unfolding write_reg_def user_reg_mod_def modify_reg_def modify_window_def
  apply wp 
  apply (cases "r=0") apply simp 
  apply (cases "r<8") apply (auto simp add: word_gt_0)[1]
  apply (cases "r<16") apply (simp add: word_gt_0 word_less_nat_alt)[1]
  apply (cases "r<24") apply (simp add: word_gt_0 word_less_nat_alt)[1] 
  apply (cases "r\<le>31")  apply (simp add: word_gt_0 word_less_nat_alt)[1]
  apply (subgoal_tac "(31::5 word) = max_word") 
  apply auto
  unfolding max_word_def by auto
  
lemma write_reg_wp:"     
      \<lbrace> (\<lambda>\<sigma>. Q () (\<sigma>\<lparr>user_reg:= user_reg_mod v w r (user_reg \<sigma>) \<rparr>))\<rbrace>
       ((write_reg v w r)::(('a::len0) sparc_state, unit) nondet_monad) 
      \<lbrace> Q \<rbrace>"     
  unfolding write_reg_def 
  by wp


text \<open>Operational semantics for CALL\<close>
lemma call_instr_wp:
 "\<lbrace>(\<lambda>\<sigma>.  m = ((ucast (get_operand_w30 (snd inst!0)))::word32) << 2 \<and>
         Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (cpu_reg_val PC \<sigma>) (ucast (get_CWP (cpu_reg_val PSR \<sigma>))) 
                            (word_of_int 15) (user_reg \<sigma>), 
                cpu_reg := ((cpu_reg \<sigma>)(PC := (cpu_reg_val nPC \<sigma>), 
                                        nPC :=(cpu_reg_val PC \<sigma>) + m))
               \<rparr>))\<rbrace> 
   ((call_instr inst)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace>"
  unfolding call_instr_def Let_def 
  apply (wp add: write_cpu_wp write_reg_wp get_curr_win_wp)
  by auto
  

text \<open>Operational semantics for Branching insturctions. 
        Return exception or a bool value for annulment. 
        If the bool value is 1, then the delay instruciton 
        is not executed, otherwise the delay instruction
        is executed.\<close>

lemma set_annul_wp : 
 "\<lbrace>(\<lambda>\<sigma>. Q () (\<sigma>\<lparr>state_var := (state_var \<sigma>)\<lparr>annul:= b\<rparr>\<rparr>))\<rbrace> 
   ((set_annul b)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace>"
unfolding  Let_def set_annul_def annul_mod_def write_annul_def
  by wp


lemma jmp_jmp_annul_wp:
 "\<lbrace>(\<lambda>\<sigma>. (((fst instr) = bicc_type BA)) \<and> get_operand_flag ((snd instr)!0) = 1 \<and>(branch_instr_sub1 (fst instr) \<sigma> = 1 \<and>
        Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(PC := (cpu_reg_val nPC \<sigma>),
                                        nPC :=(cpu_reg_val PC \<sigma>) + (sign_ext24 (((ucast(get_operand_w22 (snd instr!1)))::word24) << 2)))),
                state_var := (state_var \<sigma>)\<lparr>annul:= True\<rparr>
               \<rparr>)))\<rbrace> 
   ((branch_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace>"
  unfolding branch_instr_def Let_def
  apply (wp add: write_cpu_wp write_reg_wp set_annul_wp)
  by auto

lemma jmp_jmp_not_annul_wp:
 "\<lbrace>(\<lambda>\<sigma>. \<not> ((((fst instr) = bicc_type BA)) \<and> get_operand_flag ((snd instr)!0) = 1) \<and> (branch_instr_sub1 (fst instr) \<sigma> = 1 \<and>
        Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(PC := (cpu_reg_val nPC \<sigma>),
                                        nPC :=(cpu_reg_val PC \<sigma>) + (sign_ext24 (((ucast(get_operand_w22 (snd instr!1)))::word24) << 2))))
               \<rparr>)))\<rbrace> 
   ((branch_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace>"
  unfolding branch_instr_def Let_def 
  apply (wp add: write_cpu_wp write_reg_wp set_annul_wp)
  by auto

lemma jmp_no_jump_annul_wp:
 "\<lbrace>(\<lambda>\<sigma>. get_operand_flag ((snd instr)!0) = 1 \<and>
        (branch_instr_sub1 (fst instr) \<sigma> = 0 \<and>
        Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(PC := (cpu_reg_val nPC \<sigma>),
                                        nPC :=(cpu_reg_val nPC \<sigma>)+ 4)),
                state_var := (state_var \<sigma>)\<lparr>annul:= True\<rparr>
               \<rparr>)))\<rbrace> 
   ((branch_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace>"
  unfolding branch_instr_def Let_def 
  apply (wp add: write_cpu_wp write_reg_wp set_annul_wp)
  by auto


lemma jmp_instr_no_jump_no_annul_wp:
 "\<lbrace>(\<lambda>\<sigma>. get_operand_flag ((snd instr)!0) = 0 \<and> (branch_instr_sub1 (fst instr) \<sigma> = 0 \<and>
        Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(PC := (cpu_reg_val nPC \<sigma>),
                                        nPC :=(cpu_reg_val nPC \<sigma>)+ 4))
               \<rparr>)))\<rbrace> 
   ((branch_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace>"
  unfolding branch_instr_def Let_def 
  apply (wp add: write_cpu_wp write_reg_wp set_annul_wp)
  by auto



text \<open>Operational semantics for NOP\<close>
lemma noop_wp:
 "\<lbrace>(\<lambda>\<sigma>. Q () \<sigma>)\<rbrace>
 ((nop_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding nop_instr_def by wp


text \<open>Operational semantics for SETHI\<close>

lemma sethi_wp:
 "\<lbrace> (\<lambda>\<sigma>. Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (((ucast (get_operand_w22 (snd(instr)!0)))::word32)<<10) 
                                  ((ucast (get_CWP (cpu_reg_val PSR \<sigma>)))) (get_operand_w5 (snd(instr)!1)) (user_reg \<sigma>) \<rparr>))\<rbrace>
 ((sethi_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding sethi_instr_def Let_def 
  by (wp add: write_reg_wp get_curr_win_wp)

text \<open>Operational semantics for JMPL\<close>


abbreviation three_bin where "three_bin \<equiv> 0b00000000000000000000000000000011"


lemma raisetrap_wp:
 "\<lbrace> (\<lambda>\<sigma>. Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {t}\<rparr>) )\<rbrace>
 ((raise_trap t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding raise_trap_def add_trap_set_def Let_def 
  by wp


lemma jmpl_wp:   
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  shows "\<lbrace> (\<lambda>\<sigma>. ((bitAND (get_addr (snd instr) \<sigma>) three_bin) \<noteq>0 \<and> 
          Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {mem_address_not_aligned}\<rparr>)) \<or>
       ((bitAND (get_addr (snd instr) \<sigma>) three_bin) =0 \<and> 
          Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (cpu_reg_val PC \<sigma>) (CWP \<sigma>) 
                            (get_operand_w5 ((snd instr)!3)) (user_reg \<sigma>),
                  cpu_reg := ((cpu_reg \<sigma>)(PC := (cpu_reg_val nPC \<sigma>),
                                        nPC :=(get_addr (snd instr) \<sigma>)))
               \<rparr>)))\<rbrace>
 ((jmpl_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "  
   unfolding jmpl_instr_def Let_def    
  apply (wp add: raisetrap_wp write_reg_wp write_cpu_wp get_curr_win_wp)
  by (auto simp add: cpu_reg_val_def CWP_def)

text \<open>Operational semantics for RETT\<close>


lemma ret_instr_wp:
  defines "ET \<sigma> \<equiv> ((ucast (get_ET (cpu_reg_val PSR \<sigma>)))::word1)" and
          "S \<sigma> \<equiv> ((ucast (get_S (cpu_reg_val PSR \<sigma>)))::word1)" and          
          "CWP \<sigma> \<equiv> (get_CWP (cpu_reg_val PSR \<sigma>))" 
  defines  "new_cwp \<sigma> \<equiv> (word_of_int (((uint (CWP \<sigma>)) + 1) mod NWINDOWS))" and
           "PS \<sigma> \<equiv>  ((ucast (get_PS  (cpu_reg_val PSR \<sigma>)))::word1)"
  shows "\<lbrace> (\<lambda>\<sigma>. ((ET \<sigma>) = 1 \<and>  (S \<sigma>) = 0 \<and>
          Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {privileged_instruction}\<rparr>)) \<or>
         ((ET \<sigma>) =1 \<and>  (S \<sigma>) = 1 \<and> 
          Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {illegal_instruction}\<rparr>)) \<or>
         ((ET \<sigma>) \<noteq> 1 \<and>  (S \<sigma>) \<noteq> 0 \<and>         
          Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(PC := (cpu_reg_val nPC \<sigma>),
                                          nPC :=(get_addr (snd instr) \<sigma>),
                                           PSR := (update_PSR_rett (new_cwp \<sigma>) 
                                                                 1 (PS \<sigma>) (cpu_reg_val PSR \<sigma>))))
               \<rparr>)))\<rbrace>
 ((rett_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
   unfolding rett_instr_def Let_def 
  apply (wp add: raisetrap_wp write_reg_wp write_cpu_wp get_curr_win_wp)
   by (auto simp add:  get_S_def ET_def S_def new_cwp_def CWP_def PS_def)


lemma save_retore_sub1_wp:
 "\<lbrace> (\<lambda>\<sigma>. Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(PSR := ((update_CWP n_cwp (cpu_reg_val PSR \<sigma>))))),
                  user_reg:= user_reg_mod r (ucast n_cwp) rd (user_reg \<sigma>)
               \<rparr>))\<rbrace>
 ((save_retore_sub1 r n_cwp rd)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace>"
   unfolding save_retore_sub1_def Let_def 
   apply (wp add:  write_reg_wp write_cpu_wp )
   by auto

 text \<open>Operational semantics for SAVE and RESTORE.\<close>

lemma save_restore_instr_wp1:
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "CWP' \<sigma> \<equiv> (((word_of_int (((uint ((CWP \<sigma>)::'a::len0 word)) - 1) mod NWINDOWS)))::word5)"
  shows "\<lbrace> (\<lambda>\<sigma>. ( fst instr = ctrl_type SAVE \<and> 
           get_WIM_bit (unat (CWP' \<sigma>)) (cpu_reg_val WIM \<sigma>)  \<noteq> 0) \<and>           
             Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {window_overflow}\<rparr>) )\<rbrace>
 ((save_restore_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "                   
   unfolding save_restore_instr_def Let_def 
   apply (wp add: raisetrap_wp  get_curr_win_wp save_retore_sub1_wp)
   by (auto simp add: cpu_reg_val_def CWP'_def CWP_def) 

lemma save_restore_instr_wp2:
defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
defines "CWP' \<sigma> \<equiv> (((word_of_int (((uint ((CWP \<sigma>)::'a::len0 word)) - 1) mod NWINDOWS)))::word5)"
shows "\<lbrace> (\<lambda>\<sigma>. ( fst instr = ctrl_type SAVE \<and> 
           get_WIM_bit (unat (CWP' \<sigma>)) (cpu_reg_val WIM \<sigma>)  = 0) \<and>           
             Q () (\<sigma>\<lparr>cpu_reg := (cpu_reg \<sigma>)(PSR := update_CWP (CWP' \<sigma>) (cpu_reg_val PSR \<sigma>)),
                     user_reg:= user_reg_mod (get_addr (snd instr) \<sigma>) (ucast (CWP' \<sigma>)) (get_operand_w5 ((snd instr)!3)) (user_reg \<sigma>)\<rparr>) )\<rbrace>
 ((save_restore_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "                   
   unfolding save_restore_instr_def Let_def 
   apply (wp add: raisetrap_wp  get_curr_win_wp save_retore_sub1_wp)
   by (auto simp add: cpu_reg_val_def CWP'_def CWP_def) 

lemma save_restore_instr_wp3:
defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
defines "CWP' \<sigma> \<equiv> (((word_of_int (((uint ((CWP \<sigma>)::'a::len0 word)) + 1) mod NWINDOWS)))::word5)"
shows "\<lbrace> (\<lambda>\<sigma>. ( fst instr \<noteq> ctrl_type SAVE \<and> 
           get_WIM_bit (unat (CWP' \<sigma>)) (cpu_reg_val WIM \<sigma>)  \<noteq> 0) \<and>           
             Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {window_underflow}\<rparr>) )\<rbrace>
 ((save_restore_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "                   
   unfolding save_restore_instr_def Let_def 
   apply (wp add: raisetrap_wp  get_curr_win_wp save_retore_sub1_wp)
   by (auto simp add: cpu_reg_val_def CWP'_def CWP_def) 

lemma save_restore_instr_wp4:
defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
defines "CWP' \<sigma> \<equiv> (((word_of_int (((uint ((CWP \<sigma>)::'a::len0 word)) + 1) mod NWINDOWS)))::word5)"
shows "\<lbrace> (\<lambda>\<sigma>. ( fst instr \<noteq> ctrl_type SAVE \<and> 
                get_WIM_bit (unat (CWP' \<sigma>)) (cpu_reg_val WIM \<sigma>)  = 0) \<and>           
             Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(PSR := ((update_CWP (CWP' \<sigma>) (cpu_reg_val PSR \<sigma>))))),
                     user_reg:= user_reg_mod ((get_addr (snd instr) \<sigma>))(ucast (CWP' \<sigma>)) 
                                                (get_operand_w5 ((snd instr)!3)) (user_reg \<sigma>)\<rparr>) )\<rbrace>
 ((save_restore_instr instr)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "                   
   unfolding save_restore_instr_def Let_def 
   apply (wp add: raisetrap_wp  get_curr_win_wp save_retore_sub1_wp)
   by (auto simp add: cpu_reg_val_def CWP'_def CWP_def) 
   
\<comment>\<open> definition flush_cache_line :: "word32 \<Rightarrow> ('a,unit) sparc_state_monad"
where "flush_cache_line \<equiv> undefined"

definition flush_Ibuf_and_pipeline :: "word32 \<Rightarrow> ('a,unit) sparc_state_monad"
where "flush_Ibuf_and_pipeline \<equiv> undefined" \<close>

text \<open>Operational semantics for FLUSH. 
        Flush the all the caches.\<close>

lemma flush_instr_wp:
 "\<lbrace> (\<lambda>\<sigma>. Q () (\<sigma>\<lparr>cache := ((cache \<sigma>)\<lparr>icache := empty_cache, dcache := empty_cache\<rparr>)\<rparr>) )\<rbrace>
 ((flush_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding flush_instr_def Let_def flush_cache_all_def
  by wp


lemma read_state_reg_instr_wp1:
  defines "S \<sigma> \<equiv> (ucast (get_S (cpu_reg_val PSR \<sigma>)))::word1"
  shows "\<lbrace> (\<lambda>\<sigma>. (fst t \<in> {sreg_type RDPSR,sreg_type RDWIM,sreg_type RDTBR} \<or> 
        (instr_name = sreg_type RDASR \<and> privileged_ASR rs1)) \<and> S \<sigma> = 0 \<and> 
       Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {privileged_instruction}\<rparr>) )\<rbrace>
 ((read_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding S_def read_state_reg_instr_def Let_def flush_cache_all_def privileged_ASR_def 
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp)
  by auto

lemma read_state_reg_instr_wp2:
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  
shows "\<lbrace> (\<lambda>\<sigma>. \<not>((fst t \<in> {sreg_type RDPSR,sreg_type RDWIM,sreg_type RDTBR} \<or> 
        (fst t = sreg_type RDASR \<and> privileged_ASR rs1))) \<and>
       (fst t = sreg_type RDY) \<and>
        Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (cpu_reg_val Y \<sigma>) (CWP \<sigma>) (get_operand_w5 (snd t!1)) (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((read_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def read_state_reg_instr_def Let_def flush_cache_all_def 
          privileged_ASR_def illegal_instruction_ASR_def
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp)
  by auto


lemma read_state_reg_instr_wp3:
  fixes t
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  
  defines "asr \<equiv> (ASR (get_operand_w5 (snd t!0)))"
 shows "\<lbrace> (\<lambda>\<sigma>. \<not>((fst t \<in> {sreg_type RDPSR,sreg_type RDWIM,sreg_type RDTBR} \<or> 
        (fst t = sreg_type RDASR \<and> privileged_ASR rs1))) \<and> (fst t = sreg_type RDASR) \<and>
        Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (cpu_reg_val asr \<sigma>) (CWP \<sigma>) (get_operand_w5 (snd t!1)) (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((read_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  asr_def CWP_def read_state_reg_instr_def Let_def flush_cache_all_def privileged_ASR_def illegal_instruction_ASR_def
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp)
  by auto

lemma read_state_reg_instr_wp4:
 defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  
 shows "\<lbrace> (\<lambda>\<sigma>. \<not>((fst t \<in> {sreg_type RDPSR,sreg_type RDWIM,sreg_type RDTBR} \<or> 
        (fst t = sreg_type RDASR \<and> privileged_ASR rs1)) 
       \<and> ((ucast (get_S (cpu_reg_val PSR \<sigma>)))::word1) = 0) \<and> (fst t =sreg_type RDPSR) \<and>
        Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (cpu_reg_val PSR \<sigma>) (CWP \<sigma>) (get_operand_w5 (snd t!1)) (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((read_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def read_state_reg_instr_def Let_def flush_cache_all_def privileged_ASR_def illegal_instruction_ASR_def
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp)
  by auto

lemma read_state_reg_instr_wp5:
defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  
shows "\<lbrace> (\<lambda>\<sigma>. \<not>((fst t \<in> {sreg_type RDPSR,sreg_type RDWIM,sreg_type RDTBR} \<or> 
        (fst t = sreg_type RDASR \<and> privileged_ASR rs1)) 
       \<and> ((ucast (get_S (cpu_reg_val PSR \<sigma>)))::word1) = 0) \<and>
       (fst t =sreg_type RDWIM) \<and>
        Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (cpu_reg_val WIM \<sigma>) (CWP \<sigma>) (get_operand_w5 (snd t!1)) (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((read_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def read_state_reg_instr_def Let_def flush_cache_all_def privileged_ASR_def illegal_instruction_ASR_def
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp)
  by auto


lemma read_state_reg_instr_wp6:
defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))" 
shows "\<lbrace> (\<lambda>\<sigma>. \<not>((fst t \<in> {sreg_type RDPSR,sreg_type RDWIM,sreg_type RDTBR} \<or> 
        (fst t = sreg_type RDASR \<and> privileged_ASR rs1)) 
       \<and> ((ucast (get_S (cpu_reg_val PSR \<sigma>)))::word1) = 0) \<and>
       (fst t =sreg_type RDTBR) \<and>
        Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (cpu_reg_val TBR \<sigma>) (CWP \<sigma>) (get_operand_w5 (snd t!1)) (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((read_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def read_state_reg_instr_def Let_def flush_cache_all_def 
         privileged_ASR_def illegal_instruction_ASR_def
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp)
  by auto

lemma write_state_reg_instr_WRY_wp1:
  fixes t
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))" 
  defines "bXOR \<sigma> \<equiv> bitXOR (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!1)) \<sigma>) (get_operand2 (snd t) \<sigma>)"
shows "\<lbrace> (\<lambda>\<sigma>. (fst t =sreg_type WRY \<and> DELAYNUM = 0) \<and>
        Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(Y := bXOR \<sigma>))\<rparr>)) \<rbrace>
 ((write_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding bXOR_def CWP_def write_state_reg_instr_def Let_def delayed_pool_add_def 
 privileged_ASR_def illegal_instruction_ASR_def cpu_reg_mod_def 
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp write_cpu_wp) 
  by auto

lemma write_state_reg_instr_WRY_wp2:
fixes t
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))" 
  defines "bXOR \<sigma> \<equiv> bitXOR (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!1)) \<sigma>) (get_operand2 (snd t) \<sigma>)"
  shows "\<lbrace> (\<lambda>\<sigma>. (fst t =sreg_type WRY \<and> DELAYNUM \<noteq> 0) \<and>
        Q () (\<sigma>\<lparr>dwrite := (dwrite \<sigma>)@[(DELAYNUM, bXOR \<sigma> , Y)]\<rparr> )) \<rbrace>
 ((write_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding bXOR_def CWP_def write_state_reg_instr_def Let_def get_delayed_pool_def 
           delayed_pool_add_def privileged_ASR_def illegal_instruction_ASR_def cpu_reg_mod_def 
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp write_cpu_wp) 
  by auto

lemma write_state_reg_instr_WRASR_wp1:
fixes t
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))" 
  defines "bXOR \<sigma> \<equiv> bitXOR (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!1)) \<sigma>) (get_operand2 (snd t) \<sigma>)"
  shows "\<lbrace> (\<lambda>\<sigma>. (fst t =sreg_type WRASR \<and> DELAYNUM = 0) \<and>
        Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)((ASR (get_operand_w5 (snd t!3))) := bXOR \<sigma>))\<rparr>)) \<rbrace>
 ((write_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding bXOR_def CWP_def write_state_reg_instr_def Let_def delayed_pool_add_def 
          privileged_ASR_def illegal_instruction_ASR_def cpu_reg_mod_def 
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp write_cpu_wp) 
  by auto

lemma write_state_reg_instr_WRASR_wp2:
fixes t
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))" 
  defines "bXOR \<sigma> \<equiv> bitXOR (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!1)) \<sigma>) (get_operand2 (snd t) \<sigma>)"
  shows  "\<lbrace> (\<lambda>\<sigma>. (fst t =sreg_type WRASR \<and> DELAYNUM \<noteq> 0) \<and>
        Q () (\<sigma>\<lparr>dwrite := (dwrite \<sigma>)@[(DELAYNUM, bXOR \<sigma>, (ASR (get_operand_w5 (snd t!3))))]\<rparr> )) \<rbrace>
 ((write_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding bXOR_def CWP_def write_state_reg_instr_def Let_def get_delayed_pool_def 
           delayed_pool_add_def privileged_ASR_def illegal_instruction_ASR_def cpu_reg_mod_def 
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp write_cpu_wp) 
  by auto

lemma write_state_reg_instr_WRPSR_wp1:
 "\<lbrace> (\<lambda>\<sigma>. (fst t =sreg_type WRPSR \<and> (get_S ((cpu_reg \<sigma>) PSR)) = 0) \<and>
        Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {privileged_instruction}\<rparr>))\<rbrace>
 ((write_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding write_state_reg_instr_def Let_def get_delayed_pool_def cpu_reg_val_def
           delayed_pool_add_def privileged_ASR_def illegal_instruction_ASR_def cpu_reg_mod_def 
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp write_cpu_wp) 
  by auto

lemma write_state_reg_instr_WRPSR:
fixes t  
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))" 
  defines "bXOR \<sigma> \<equiv> bitXOR (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!1)) \<sigma>) (get_operand2 (snd t) \<sigma>)"
  defines "PIL \<sigma> \<equiv> get_PIL (bXOR \<sigma>)" and "ET \<sigma> \<equiv>  get_ET (bXOR \<sigma>)"         
  defines "PSR' \<sigma> \<equiv> update_PSR_et_pil (ET \<sigma>) (PIL \<sigma>) (cpu_reg_val PSR \<sigma>)"
  shows  "\<lbrace> (\<lambda>\<sigma>. ((fst t =sreg_type WRPSR \<and> (get_S ((cpu_reg \<sigma>) PSR)) = 0) \<and>
                     Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {privileged_instruction}\<rparr>)) \<or>
                 ((fst t =sreg_type WRPSR \<and> \<not> ((get_S ((cpu_reg \<sigma>) PSR)) = 0) \<and> 
                  (uint ((ucast (bXOR \<sigma>))::word5)) \<ge> NWINDOWS) \<and>
                    Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {illegal_instruction}\<rparr>)) \<or>
                 (fst t =sreg_type WRPSR \<and> \<not> ((get_S ((cpu_reg \<sigma>) PSR)) = 0) \<and> 
                  \<not>((uint ((ucast (bXOR \<sigma>))::word5)) \<ge> NWINDOWS) \<and> DELAYNUM = 0 \<and>
                    Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(PSR := bXOR \<sigma>))\<rparr>)) \<or> 
                 (fst t =sreg_type WRPSR \<and> \<not> ((get_S ((cpu_reg \<sigma>) PSR)) = 0) \<and> 
                 \<not>((uint ((ucast (bXOR \<sigma>))::word5)) \<ge> NWINDOWS) \<and> \<not> (DELAYNUM = 0) \<and>
                    Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(PSR := PSR' \<sigma>))\<rparr> 
                      \<lparr>dwrite := (dwrite \<sigma>)@[(DELAYNUM, bXOR \<sigma>, PSR)]\<rparr>)))\<rbrace>
 ((write_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def bXOR_def PIL_def ET_def PSR'_def write_state_reg_instr_def Let_def get_delayed_pool_def  
           delayed_pool_add_def privileged_ASR_def illegal_instruction_ASR_def cpu_reg_mod_def 
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp write_cpu_wp)   
  by (auto simp add: cpu_reg_val_def get_PIL_def get_ET_def update_PSR_et_pil_def delayed_pool_add_def)

lemma write_state_reg_instr_WRWIM:
fixes t  
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))" 
  defines "bXOR \<sigma> \<equiv> bitXOR (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!1)) \<sigma>) (get_operand2 (snd t) \<sigma>)"         
  defines "WIM' \<sigma> \<equiv> (bXOR \<sigma> << nat (32 - NWINDOWS)) >> nat (32 - NWINDOWS)"
  shows  "\<lbrace> (\<lambda>\<sigma>. ((fst t =sreg_type WRWIM \<and> (get_S ((cpu_reg \<sigma>) PSR)) = 0) \<and>
                     Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {privileged_instruction}\<rparr>)) \<or>                 
                 (fst t =sreg_type WRWIM \<and> \<not> ((get_S ((cpu_reg \<sigma>) PSR)) = 0) \<and>  DELAYNUM = 0 \<and>
                    Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(WIM := WIM' \<sigma>))\<rparr>)) \<or> 
                 (fst t =sreg_type WRWIM \<and> \<not> ((get_S ((cpu_reg \<sigma>) PSR)) = 0) \<and> \<not> (DELAYNUM = 0) \<and>
                    Q () (\<sigma>\<lparr>dwrite := (dwrite \<sigma>)@[(DELAYNUM, WIM' \<sigma>, WIM)]\<rparr>)))\<rbrace>
 ((write_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def bXOR_def WIM'_def write_state_reg_instr_def Let_def get_delayed_pool_def  
           delayed_pool_add_def privileged_ASR_def illegal_instruction_ASR_def cpu_reg_mod_def 
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp write_cpu_wp)   
  by (auto simp add: cpu_reg_val_def get_PIL_def get_ET_def update_PSR_et_pil_def delayed_pool_add_def)

lemma write_state_reg_instr_WRTBR:
fixes t  
defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"       
defines "bXOR \<sigma> \<equiv> bitXOR (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!1)) \<sigma>) (get_operand2 (snd t) \<sigma>)"         
defines "tbr1 \<sigma> \<equiv> bitAND (cpu_reg_val TBR \<sigma>) 0b00000000000000000000111111111111" and
        "bXOR' \<sigma> \<equiv> bitAND (bXOR \<sigma>) 0b11111111111111111111000000000000"
  defines "TBR' \<sigma> \<equiv> bitOR (tbr1 \<sigma>) (bXOR' \<sigma>)"
  shows  "\<lbrace> (\<lambda>\<sigma>. ((fst t =sreg_type WRTBR \<and> (get_S ((cpu_reg \<sigma>) PSR)) = 0) \<and>
                     Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {privileged_instruction}\<rparr>)) \<or>                 
                 (fst t =sreg_type WRTBR \<and> \<not> ((get_S ((cpu_reg \<sigma>) PSR)) = 0) \<and>  DELAYNUM = 0 \<and>
                    Q () (\<sigma>\<lparr>cpu_reg := ((cpu_reg \<sigma>)(TBR := TBR' \<sigma>))\<rparr>)) \<or> 
                 (fst t =sreg_type WRTBR \<and> \<not> ((get_S ((cpu_reg \<sigma>) PSR)) = 0) \<and> \<not> (DELAYNUM = 0) \<and>
                    Q () (\<sigma>\<lparr>dwrite := (dwrite \<sigma>)@[(DELAYNUM,TBR' \<sigma>, TBR)]\<rparr>)))\<rbrace>
 ((write_state_reg_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def bXOR_def  tbr1_def bXOR'_def  TBR'_def write_state_reg_instr_def Let_def get_delayed_pool_def  
           delayed_pool_add_def privileged_ASR_def illegal_instruction_ASR_def cpu_reg_mod_def 
  apply (wp add: raisetrap_wp write_reg_wp get_curr_win_wp write_cpu_wp)   
  by (auto simp add: cpu_reg_val_def get_PIL_def get_ET_def update_PSR_et_pil_def delayed_pool_add_def)

lemma logical_wp:
fixes t  
defines "CWP \<sigma> \<equiv> ucast (get_CWP (cpu_reg_val PSR \<sigma>))"   
defines "rs1 \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!1)) \<sigma>"
defines "OP \<sigma> \<equiv> logical_result (fst t) (rs1 \<sigma>) (get_operand2 (snd t) \<sigma>)"
shows  "\<lbrace> (\<lambda>\<sigma>. ((fst t) \<in> {logic_type ANDcc,logic_type ANDNcc,logic_type ORcc,
                             logic_type ORNcc,logic_type XORcc,logic_type XNORcc} \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>),
                  cpu_reg:= (cpu_reg \<sigma>)(PSR := (logical_new_psr_val (OP \<sigma>) \<sigma>)) \<rparr>)) \<or> 
              ((fst t) \<notin> {logic_type ANDcc,logic_type ANDNcc,logic_type ORcc,
                             logic_type ORNcc,logic_type XORcc,logic_type XNORcc} \<and>
           Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((logical_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def OP_def rs1_def logical_instr_def Let_def logical_instr_sub1_def
            logical_new_psr_val_def delayed_pool_add_def privileged_ASR_def 
            illegal_instruction_ASR_def cpu_reg_mod_def 
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  apply (cases "(fst t) \<in> {logic_type ANDcc,logic_type ANDNcc,logic_type ORcc,
                             logic_type ORNcc,logic_type XORcc,logic_type XNORcc}") 
  by (auto simp add: cpu_reg_val_def)

lemma logical_AND_wp:
fixes t  
defines "CWP \<sigma> \<equiv> ucast (get_CWP (cpu_reg_val PSR \<sigma>))"   
defines "rs1 \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!1)) \<sigma>"
defines "OP \<sigma> \<equiv>  bitAND (rs1 \<sigma>) (get_operand2 (snd t) \<sigma>)"
shows  "\<lbrace> (\<lambda>\<sigma>. (((fst t) = logic_type ANDcc) \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>),
                      cpu_reg:= (cpu_reg \<sigma>)(PSR := (logical_new_psr_val (OP \<sigma>) \<sigma>)) \<rparr>)) \<or>
          (((fst t) = logic_type ANDs) \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((logical_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def OP_def rs1_def   logical_instr_sub1_def 
  apply (wp add:  logical_wp)     
  by (auto simp add:  logical_result_def)

lemma logical_ANDN_wp:
fixes t  
defines "CWP \<sigma> \<equiv> ucast (get_CWP (cpu_reg_val PSR \<sigma>))"   
defines "rs1 \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!1)) \<sigma>"
defines "OP \<sigma> \<equiv>  bitAND (rs1 \<sigma>) (bitNOT (get_operand2 (snd t) \<sigma>))"
shows  "\<lbrace> (\<lambda>\<sigma>. (((fst t) = logic_type ANDNcc) \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>),
                      cpu_reg:= (cpu_reg \<sigma>)(PSR := (logical_new_psr_val (OP \<sigma>) \<sigma>)) \<rparr>)) \<or>
          (((fst t) = logic_type ANDN) \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((logical_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def OP_def rs1_def   logical_instr_sub1_def 
  apply (wp add:  logical_wp)     
  by (auto simp add:  logical_result_def)

lemma logical_OR_wp:
fixes t  
defines "CWP \<sigma> \<equiv> ucast (get_CWP (cpu_reg_val PSR \<sigma>))"   
defines "rs1 \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!1)) \<sigma>"
defines "OP \<sigma> \<equiv>  bitOR (rs1 \<sigma>) (get_operand2 (snd t) \<sigma>)"
shows  "\<lbrace> (\<lambda>\<sigma>. ((fst t) = logic_type ORcc \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR := (logical_new_psr_val (OP \<sigma>) \<sigma>)) \<rparr>)) \<or> 
              ((fst t) = logic_type ORs \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((logical_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def OP_def rs1_def   logical_instr_sub1_def 
  apply (wp add:  logical_wp)     
  by (auto simp add:  logical_result_def)

lemma logical_ORN_wp:
fixes t  
defines "CWP \<sigma> \<equiv> ucast (get_CWP (cpu_reg_val PSR \<sigma>))"   
defines "rs1 \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!1)) \<sigma>"
defines "OP \<sigma> \<equiv>  bitOR (rs1 \<sigma>) (bitNOT (get_operand2 (snd t) \<sigma>))"
shows  "\<lbrace> (\<lambda>\<sigma>. ((fst t) = logic_type ORNcc \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR := (logical_new_psr_val (OP \<sigma>) \<sigma>)) \<rparr>)) \<or> 
              ((fst t) = logic_type ORN \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((logical_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def OP_def rs1_def   logical_instr_sub1_def 
  apply (wp add:  logical_wp)     
  by (auto simp add:  logical_result_def)

lemma logical_XORwp:
fixes t  
defines "CWP \<sigma> \<equiv> ucast (get_CWP (cpu_reg_val PSR \<sigma>))"   
defines "rs1 \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!1)) \<sigma>"
defines "OP \<sigma> \<equiv>  bitXOR (rs1 \<sigma>) (get_operand2 (snd t) \<sigma>)"
shows  "\<lbrace> (\<lambda>\<sigma>. (((fst t) = logic_type XORcc) \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>),
                     cpu_reg:= (cpu_reg \<sigma>)(PSR := (logical_new_psr_val (OP \<sigma>) \<sigma>)) \<rparr>)) \<or>
              ((fst t) = logic_type XORs \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((logical_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def OP_def rs1_def   logical_instr_sub1_def 
  apply (wp add:  logical_wp)     
  by (auto simp add:  logical_result_def)

lemma logical_XNORwp:
  fixes t   
defines "CWP \<sigma> \<equiv> ucast (get_CWP (cpu_reg_val PSR \<sigma>))"   
defines "rs1 \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!1)) \<sigma>"
defines "OP \<sigma> \<equiv>  bitXOR (rs1 \<sigma>) (bitNOT (get_operand2 (snd t) \<sigma>))"
shows  "\<lbrace> (\<lambda>\<sigma>. (((fst t) = logic_type XNORcc) \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>),
                  cpu_reg:= (cpu_reg \<sigma>)(PSR := (logical_new_psr_val (OP \<sigma>) \<sigma>)) \<rparr>)) \<or>
              ((fst t) = logic_type XNOR \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (OP \<sigma>) (CWP \<sigma>) (get_operand_w5 ((snd t)!3)) (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((logical_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding CWP_def OP_def rs1_def   logical_instr_sub1_def 
  apply (wp add:  logical_wp)     
  by (auto simp add:  logical_result_def)

lemma shift_LL_wp:
  fixes t  
  defines "flag \<equiv> get_operand_flag (snd t!0)" and
           "rs1 \<equiv> get_operand_w5 (snd t!1)" and
          "rs2_shcnt \<equiv> get_operand_w5 (snd t!2)" and
          "rd \<equiv> get_operand_w5 (snd t!3)"
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"     
  defines "val_0 \<sigma> \<equiv> (user_reg_val (CWP \<sigma>) rs1 \<sigma>) << (unat ((ucast (user_reg_val (CWP \<sigma>) rs2_shcnt \<sigma>))::5 word))" and
          "val_1 \<sigma> \<equiv> (user_reg_val (CWP \<sigma>) rs1 \<sigma>) << (unat rs2_shcnt )"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = shift_type SLL \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (val_0 \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)) \<or> 
              (flag \<noteq> 0 \<and> fst t = shift_type SLL \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (val_1 \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((shift_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding   CWP_def rs1_def Let_def flag_def rs1_def rs2_shcnt_def val_0_def val_1_def rd_def
            shift_instr_def               
  apply (wp add:  write_reg_wp get_curr_win_wp )   
  by auto

lemma shift_RL_wp:
  fixes t  
  defines "flag \<equiv> get_operand_flag (snd t!0)" and
           "rs1 \<equiv> get_operand_w5 (snd t!1)" and
          "rs2_shcnt \<equiv> get_operand_w5 (snd t!2)" and
          "rd \<equiv> get_operand_w5 (snd t!3)"
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"     
  defines "val_0 \<sigma> \<equiv> (user_reg_val (CWP \<sigma>) rs1 \<sigma>) >> (unat ((ucast (user_reg_val (CWP \<sigma>) rs2_shcnt \<sigma>))::5 word))" and
          "val_1 \<sigma> \<equiv> (user_reg_val (CWP \<sigma>) rs1 \<sigma>) >> (unat rs2_shcnt )"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = shift_type SRL \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (val_0 \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)) \<or> 
              (flag \<noteq> 0 \<and> fst t = shift_type SRL \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (val_1 \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((shift_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding   CWP_def rs1_def Let_def flag_def rs1_def rs2_shcnt_def val_0_def val_1_def rd_def
            shift_instr_def               
  apply (wp add:  write_reg_wp get_curr_win_wp )   
  by auto

lemma shift_RA_wp:
  fixes t  
  defines "flag \<equiv> get_operand_flag (snd t!0)" and
           "rs1 \<equiv> get_operand_w5 (snd t!1)" and
          "rs2_shcnt \<equiv> get_operand_w5 (snd t!2)" and
          "rd \<equiv> get_operand_w5 (snd t!3)"
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"     
  defines "val_0 \<sigma> \<equiv> (user_reg_val (CWP \<sigma>) rs1 \<sigma>) >>> (unat ((ucast (user_reg_val (CWP \<sigma>) rs2_shcnt \<sigma>))::5 word))" and
          "val_1 \<sigma> \<equiv> (user_reg_val (CWP \<sigma>) rs1 \<sigma>) >>> (unat rs2_shcnt )"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = shift_type SRA \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (val_0 \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)) \<or> 
              (flag \<noteq> 0 \<and> fst t = shift_type SRA \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (val_1 \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((shift_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding   CWP_def rs1_def Let_def flag_def rs1_def rs2_shcnt_def val_0_def val_1_def rd_def
            shift_instr_def               
  apply (wp add:  write_reg_wp get_curr_win_wp )   
  by auto


lemma false_shift:"i > ((size x) - 1) -n \<Longrightarrow> 
      \<not>((x::('a::len) word) >> n)!! i"
  by (smt add.commute add_diff_cancel_right' less_diff_conv2 less_imp_diff_less nat_less_cases' 
       nat_less_le nth_shiftr order.asym test_bit_size)

lemma lt_half_power_not_msb_eq:assumes a0:"(v <  2^(((size v) - 1)))" 
        shows"\<not> ((v::('a::len) word)!! ((size v) - 1))"
proof-
  {assume a00: "((v::('a::len) word)!! ((size v) - 1))"
    have "v\<ge>  2^(((size v) - 1))" using a00
      using bang_is_le by blast
    then have  ?thesis using a0 by auto
  } thus ?thesis by auto 
qed


lemma not_msb_eq_lt_half_power1:assumes a0:"\<not> ((v::('a::len) word)!! ((size v) - 1))" 
  shows "v \<le>  2^((size v) - 1) - 1"
proof -  
  have f2: "size v = Suc (size v - 1)"  
    by (meson Suc_pred' word_size_gt_0)
  moreover have f3: "size (mask (size v - 1)::'a word) = size v"
    by (simp add: word_size)
  moreover have  f4: "set_bit v (size v - 1) False = v"
    by (metis (full_types) a0 word_set_nth)
  moreover have "mask ((size v) - 1)  = 2^((size v) - 1) - 1"
    using mask_2pm1 by blast
  moreover have "v\<le> mask ((size v) - 1)" 
    by (metis (full_types) assms le_mask_iff msb_nth msb_shift wsst_TYs(3))
  ultimately show ?thesis
    using  nat_neq_iff  
    by metis  
qed

lemma  not_msb_eq_lt_half_power:assumes a0:"\<not> ((v::('a::len) word)!! ((size v) - 1))" 
  shows "(v <  2^(((size v) - 1)))"
using  not_msb_eq_lt_half_power1[OF a0] by (simp add: le_less_trans power_2_ge_iff wsst_TYs(3))

  
lemma not_msb_nat_eq_lt_half_power:"\<not> ((v::('a::len) word)!! ((size v) - 1)) = (v <  2^(((size v) - 1)))"
  using not_msb_eq_lt_half_power lt_half_power_not_msb_eq by auto

lemma not_msb_nat_lt_half_power:"(\<not>(x::('a::len) word) !! ((size x)-1)) =
       (unat x < 2^((size x)-1))" 
proof-
  note nth_is_and_neq_0[of x "((size x)-1)"]
  then have "(\<not>(x::('a::len) word) !! ((size x)-1)) = (x < 2^((size x)-1))"
      using not_msb_nat_eq_lt_half_power by auto
  then show ?thesis
    by (simp add: word_less_nat_alt wsst_TYs(3))
qed 

lemma neg_res:"(((((x::('a::len) word) + (NOT 0)) AND (NOT x)))) >> ((size x) -1)  = 
       (if x = 0 then 1 else 0)"
proof-  
  {assume a00:"x=0"       
    have "(((NOT (0::('a::len) word)) >> ((size x) -1))) !! 0"
      by (simp add: nth_shiftr wsst_TYs(3))
    moreover have "\<forall>n>0. (((NOT (0::('a::len) word)) >> ((size x) -1))) !! n = False"    
      by (simp add: false_shift wsst_TYs(3))
    ultimately have "(((NOT (0::('a::len) word)) >> ((size x) -1))) = 1"
      by (metis (full_types) nat_neq_iff not_less_zero test_bit_1 word_eq_iff)
    then have ?thesis using a00 by auto
  }  
  moreover { assume a00:"x\<noteq>0"
    have not:"\<forall>i< (size x). (NOT x)!!i = (\<not> (x!!i))"
      by (simp add: word_ops_nth_size)             
    { assume a01:"x!!((size x)-1)" and
             a02:"(x-1)!!((size x)-1)"
      then have "\<not>(NOT x)!!((size x)-1)" using not
        by (metis (no_types) One_nat_def a01 msb1 wsst_TYs(3))      
      then have "\<not> (((x::('a::len) word) + (NOT 0)) AND (NOT x))!!((size x)-1)" 
        using a02 by (simp add: msb1 wsst_TYs(3))
      then have "\<not>((((x::('a::len) word) + (NOT 0)) AND (NOT x)) >> ((size x)-1))!!0"
        by (simp add: nth_shiftr)
      moreover have "\<forall>n>0. \<not>((((x::('a::len) word) + (NOT 0)) AND (NOT x)) >> ((size x)-1))!!n"
        using false_shift
        by (simp add: false_shift wsst_TYs(3)) 
      ultimately have "((((x::('a::len) word) + (NOT 0)) AND (NOT x)) >> ((size x)-1)) = 0"
        by (metis neq0_conv nth_0 word_eqI)
      then have ?thesis using a00 by auto
    }
    moreover { assume a01:"x!!((size x)-1)" and
             a02:"\<not>(x-1)!!((size x)-1)"
      then have "\<not>(NOT x)!!((size x)-1)" using not
        by (metis (no_types) One_nat_def a01 msb1 wsst_TYs(3))      
      then have "\<not> (((x::('a::len) word) + (NOT 0)) AND (NOT x))!!((size x)-1)" 
        using a02 by (simp add: msb1 wsst_TYs(3))
      then have "\<not>((((x::('a::len) word) + (NOT 0)) AND (NOT x)) >> ((size x)-1))!!0"
        by (simp add: nth_shiftr)
      moreover have "\<forall>n>0. \<not>((((x::('a::len) word) + (NOT 0)) AND (NOT x)) >> ((size x)-1))!!n"
        using false_shift
        by (simp add: false_shift wsst_TYs(3)) 
      ultimately have "((((x::('a::len) word) + (NOT 0)) AND (NOT x)) >> ((size x)-1)) = 0"
        by (metis neq0_conv nth_0 word_eqI)
      then have ?thesis using a00 by auto
    }
    moreover { assume a01:"\<not> x!!((size x)-1)" and
             a02:"\<not>(x-1)!!((size x)-1)"
      then have "(NOT x)!!((size x)-1)" using not
        by (metis (no_types) One_nat_def a01 msb1 wsst_TYs(3))      
      then have "\<not> (((x::('a::len) word) + (NOT 0)) AND (NOT x))!!((size x)-1)" 
        using a02 by (simp add: max_word_minus msb1 wsst_TYs(3))
      then have "\<not>((((x::('a::len) word) + (NOT 0)) AND (NOT x)) >> ((size x)-1))!!0"
        by (simp add: nth_shiftr)
      moreover have "\<forall>n>0. \<not>((((x::('a::len) word) + (NOT 0)) AND (NOT x)) >> ((size x)-1))!!n"
        using false_shift
        by (simp add: false_shift wsst_TYs(3)) 
      ultimately have "((((x::('a::len) word) + (NOT 0)) AND (NOT x)) >> ((size x)-1)) = 0"
        by (metis neq0_conv nth_0 word_eqI)
      then have ?thesis using a00 by auto
    }
    moreover { assume a01:"\<not> x!!((size x)-1)" and
             a02:"(x-1)!!((size x)-1)"       
       have eq_size:"size x = size (x-1)"
         by (simp add: wsst_TYs(3))
       then have "x=0" 
       proof-
         { assume a03:"unat x\<noteq>0"
            have "unat x < 2^((size x)-1)" using not_msb_nat_lt_half_power a01 by auto
            then have "unat (x - 1) < 2^((size x)-1)" using a03
              by (simp add: a00 unat_minus_one) 
            then have "\<not>(x-1)!!((size x)-1)" using not_msb_nat_lt_half_power eq_size by auto
            then have ?thesis using a02 by auto
          } 
          moreover {assume "unat x = 0"
            then have ?thesis
              using unat_eq_zero by blast
          }
          ultimately show ?thesis by auto
        qed
        then have ?thesis using a00 by auto
    } ultimately have ?thesis by fastforce
  } ultimately show ?thesis by auto
qed

lemma check_zero:"NOT (((((x::('a::len) word) + (NOT 0)) AND (NOT x)))) >> ((size x) -1)  = 
       (if x = 0 then 0 else 1)"
proof-
  {assume "x=0"
    then have ?thesis by auto
  }
  moreover {assume a00:"x\<noteq>0"
    then have "\<And>w. (1::'a word) && (w >> len_of (TYPE('a)::'a itself) - Suc 0) = w >> len_of (TYPE('a)::'a itself) - Suc 0"       
      by (metis (no_types) One_nat_def add.left_neutral neg_res shiftr_over_and_dist 
             word_bool_alg.compl_zero word_bool_alg.conj_one_left wsst_TYs(3))
    then have ?thesis
      by (metis (no_types) One_nat_def a00 add.left_neutral msb1 neg_res nth_shiftr 
         word_and_1 word_bool_alg.compl_zero word_bw_comms(1) wsst_TYs(3))    
  } ultimately show ?thesis by auto
qed


lemma add_ADD_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type ADD \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + rs2_val \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)) \<or> 
              (flag \<noteq> 0 \<and> fst t = arith_type ADD \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + ext_sim13) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((add_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            add_instr_def get_operand2_def add_instr_sub1_def                   
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)  
  by fastforce


lemma add_ADDcc_flag_0_wp':
  fixes t  
  defines 
          "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"
  defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  if res = 0 then 1::word1 else 0::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (shift_31 (rs2_val \<sigma>))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> + rs2_val \<sigma>))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (bitNOT (shift_31 (rs2_val \<sigma>))) 
                                                      (shift_31 (rs1_val \<sigma> + rs2_val \<sigma>)))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (shift_31 (rs2_val \<sigma>))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma> + rs2_val \<sigma>))) 
                                              (bitOR (shift_31 (rs1_val \<sigma>)) 
                                                      (shift_31 (rs2_val \<sigma>)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> + rs2_val \<sigma>))
                                            (new_z_val (rs1_val \<sigma> + rs2_val \<sigma>))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type ADDcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + rs2_val \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>) \<rparr>)))\<rbrace>
 ((add_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def new_z_val_def new_v_val_def new_c_val_def 
            new_psr_def add_instr_def get_operand2_def add_instr_sub1_def                   
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)    
  by (fastforce simp add: cpu_reg_val_def)

lemma add_ADDcc_flag_0_wp:
  fixes t  
  defines 
          "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"
  defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>   (ucast (((((res + (NOT 0)) AND (NOT res)))) >> ((size res) -1)))::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (shift_31 (rs2_val \<sigma>))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> + rs2_val \<sigma>))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (bitNOT (shift_31 (rs2_val \<sigma>))) 
                                                      (shift_31 (rs1_val \<sigma> + rs2_val \<sigma>)))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (shift_31 (rs2_val \<sigma>))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma> + rs2_val \<sigma>))) 
                                              (bitOR (shift_31 (rs1_val \<sigma>)) 
                                                      (shift_31 (rs2_val \<sigma>)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> + rs2_val \<sigma>))
                                            (new_z_val (rs1_val \<sigma> + rs2_val \<sigma>))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type ADDcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + rs2_val \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>) \<rparr>)))\<rbrace>
 ((add_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def  new_v_val_def new_c_val_def 
            new_psr_def using add_ADDcc_flag_0_wp'
  by (fastforce) 
qed

lemma add_ADDcc_flag_1_wp':
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"
  defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  if res = 0 then 1::word1 else 0::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (shift_31 (ext_sim13))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> + ext_sim13))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (bitNOT (shift_31 (ext_sim13))) 
                                                      (shift_31 (rs1_val \<sigma> + ext_sim13)))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (shift_31 (ext_sim13))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma> +ext_sim13))) 
                                              (bitOR (shift_31 (rs1_val \<sigma>)) 
                                                      (shift_31 (ext_sim13)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> + ext_sim13))
                                            (new_z_val (rs1_val \<sigma> + ext_sim13))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type ADDcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + ext_sim13) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>) \<rparr>)))\<rbrace>
 ((add_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def new_z_val_def new_v_val_def new_c_val_def 
            new_psr_def add_instr_def get_operand2_def add_instr_sub1_def                   
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)    
  by (fastforce simp add: cpu_reg_val_def) 

lemma add_ADDcc_flag_1_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"
  defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  (ucast (((((res + (NOT 0)) AND (NOT res)))) >> ((size res) -1)))::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (shift_31 (ext_sim13))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> + ext_sim13))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (bitNOT (shift_31 (ext_sim13))) 
                                                      (shift_31 (rs1_val \<sigma> + ext_sim13)))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (shift_31 (ext_sim13))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma> +ext_sim13))) 
                                              (bitOR (shift_31 (rs1_val \<sigma>)) 
                                                      (shift_31 (ext_sim13)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> + ext_sim13))
                                            (new_z_val (rs1_val \<sigma> + ext_sim13))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type ADDcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + ext_sim13) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>) \<rparr>)))\<rbrace>
 ((add_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> " 
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def  new_v_val_def new_c_val_def 
            new_psr_def using add_ADDcc_flag_1_wp'
  by (fastforce) 
qed
 

lemma add_ADDx_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type ADDX \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)) \<or> 
              (flag \<noteq> 0 \<and> fst t = arith_type ADDX \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + ext_sim13 + (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((add_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            add_instr_def get_operand2_def add_instr_sub1_def  cpu_reg_val_def               
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)    
  by (fastforce simp add: cpu_reg_val_def)


lemma add_ADDxcc_flag0_wp':
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  if res = 0 then 1::word1 else 0::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (shift_31 (rs2_val \<sigma>))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>))))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (bitNOT (shift_31 (rs2_val \<sigma>))) 
                                                      (shift_31 (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>)))))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (shift_31 (rs2_val \<sigma>))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>))))) 
                                              (bitOR (shift_31 (rs1_val \<sigma>)) 
                                                      (shift_31 (rs2_val \<sigma>)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>))))
                                            (new_z_val (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>))))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type ADDXcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((add_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def new_z_val_def new_v_val_def new_c_val_def 
            new_psr_def add_instr_def get_operand2_def add_instr_sub1_def               
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)    
  by (fastforce simp add: cpu_reg_val_def)

lemma add_ADDxcc_flag0_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv> (ucast (((((res + (NOT 0)) AND (NOT res)))) >> ((size res) -1)))::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (shift_31 (rs2_val \<sigma>))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>))))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (bitNOT (shift_31 (rs2_val \<sigma>))) 
                                                      (shift_31 (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>)))))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (shift_31 (rs2_val \<sigma>))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>))))) 
                                              (bitOR (shift_31 (rs1_val \<sigma>)) 
                                                      (shift_31 (rs2_val \<sigma>)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>))))
                                            (new_z_val (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>))))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type ADDXcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + rs2_val \<sigma> + (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((add_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def  new_v_val_def new_c_val_def 
            new_psr_def using add_ADDxcc_flag0_wp'
  by (fastforce) 
qed

lemma add_ADDxcc_flag1_wp':
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>   if res = 0 then 1::word1 else 0::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (shift_31 (ext_sim13))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> + ext_sim13 + (ucast (c_val \<sigma>))))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (bitNOT (shift_31 (ext_sim13))) 
                                                      (shift_31 (rs1_val \<sigma> + ext_sim13 + (ucast (c_val \<sigma>)))))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (shift_31 (ext_sim13))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma> +ext_sim13 + (ucast (c_val \<sigma>))))) 
                                              (bitOR (shift_31 (rs1_val \<sigma>)) 
                                                      (shift_31 (ext_sim13)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> + ext_sim13 + (ucast (c_val \<sigma>))))
                                            (new_z_val (rs1_val \<sigma> + ext_sim13 + (ucast (c_val \<sigma>))))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type ADDXcc \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + ext_sim13 + (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((add_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def new_z_val_def new_v_val_def new_c_val_def 
            new_psr_def add_instr_def get_operand2_def add_instr_sub1_def               
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)    
  by (fastforce simp add: cpu_reg_val_def)


lemma add_ADDxcc_flag1_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  (ucast (((((res + (NOT 0)) AND (NOT res)))) >> ((size res) -1)))::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (shift_31 (ext_sim13))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> + ext_sim13 + (ucast (c_val \<sigma>))))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (bitNOT (shift_31 (ext_sim13))) 
                                                      (shift_31 (rs1_val \<sigma> + ext_sim13 + (ucast (c_val \<sigma>)))))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (shift_31 (ext_sim13))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma> +ext_sim13 + (ucast (c_val \<sigma>))))) 
                                              (bitOR (shift_31 (rs1_val \<sigma>)) 
                                                      (shift_31 (ext_sim13)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> + ext_sim13 + (ucast (c_val \<sigma>))))
                                            (new_z_val (rs1_val \<sigma> + ext_sim13 + (ucast (c_val \<sigma>))))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type ADDXcc \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> + ext_sim13 + (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((add_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def  new_v_val_def new_c_val_def 
            new_psr_def using add_ADDxcc_flag1_wp'
  by (fastforce) 
qed


lemma SUB_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type SUB \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - rs2_val \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)) \<or> 
              (flag \<noteq> 0 \<and> fst t = arith_type SUB \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - ext_sim13) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((sub_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            sub_instr_def get_operand2_def sub_instr_sub1_def                   
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)  
  by fastforce


lemma SUBcc_flag_0_wp':
  fixes t  
  defines 
          "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"
  defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  if res = 0 then 1::word1 else 0::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (bitNOT (shift_31 (rs2_val \<sigma>)))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> - rs2_val \<sigma>))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (shift_31 (rs2_val \<sigma>))
                                                      (shift_31 (rs1_val \<sigma> - rs2_val \<sigma>)))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (bitNOT (shift_31 (rs1_val \<sigma>)))
                                              (shift_31 (rs2_val \<sigma>))) 
                                      (bitAND ( shift_31 (rs1_val \<sigma> - rs2_val \<sigma>))
                                              (bitOR (bitNOT (shift_31 (rs1_val \<sigma>)))
                                                      (shift_31 (rs2_val \<sigma>)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> - rs2_val \<sigma>))
                                            (new_z_val (rs1_val \<sigma> - rs2_val \<sigma>))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type SUBcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - rs2_val \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>) \<rparr>)))\<rbrace>
 ((sub_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def new_z_val_def new_v_val_def new_c_val_def 
            new_psr_def sub_instr_def get_operand2_def sub_instr_sub1_def                   
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)    
  by (fastforce simp add: cpu_reg_val_def)

lemma SUBcc_flag_0_wp:
   fixes t  
  defines 
          "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"
  defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  if res = 0 then 1::word1 else 0::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (bitNOT (shift_31 (rs2_val \<sigma>)))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> - rs2_val \<sigma>))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (shift_31 (rs2_val \<sigma>))
                                                      (shift_31 (rs1_val \<sigma> - rs2_val \<sigma>)))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (bitNOT (shift_31 (rs1_val \<sigma>)))
                                              (shift_31 (rs2_val \<sigma>))) 
                                      (bitAND ( shift_31 (rs1_val \<sigma> - rs2_val \<sigma>))
                                              (bitOR (bitNOT (shift_31 (rs1_val \<sigma>)))
                                                      (shift_31 (rs2_val \<sigma>)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> - rs2_val \<sigma>))
                                            (new_z_val (rs1_val \<sigma> - rs2_val \<sigma>))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type SUBcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - rs2_val \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>) \<rparr>)))\<rbrace>
 ((sub_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def  new_v_val_def new_c_val_def 
            new_psr_def using SUBcc_flag_0_wp'
  by (fastforce) 
qed

lemma SUBcc_flag_1_wp':
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"
  defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  if res = 0 then 1::word1 else 0::word1" and
        "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (bitNOT (shift_31 ext_sim13))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> - ext_sim13))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (shift_31 ext_sim13)
                                                      (shift_31 (rs1_val \<sigma> - ext_sim13)))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (bitNOT (shift_31 (rs1_val \<sigma>)))
                                              (shift_31 ext_sim13)) 
                                      (bitAND ( shift_31 (rs1_val \<sigma> -ext_sim13))
                                              (bitOR (bitNOT (shift_31 (rs1_val \<sigma>)))
                                                      (shift_31 ext_sim13))))" 
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> - ext_sim13))
                                            (new_z_val (rs1_val \<sigma> - ext_sim13))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type SUBcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - ext_sim13) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>) \<rparr>)))\<rbrace>
 ((sub_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def new_z_val_def new_v_val_def new_c_val_def 
            new_psr_def sub_instr_def get_operand2_def sub_instr_sub1_def                   
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)    
  by (fastforce simp add: cpu_reg_val_def) 

lemma SUBcc_flag_1_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"
  defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  if res = 0 then 1::word1 else 0::word1" and
        "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (bitNOT (shift_31 ext_sim13))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> - ext_sim13))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (shift_31 ext_sim13)
                                                      (shift_31 (rs1_val \<sigma> - ext_sim13)))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (bitNOT (shift_31 (rs1_val \<sigma>)))
                                              (shift_31 ext_sim13)) 
                                      (bitAND ( shift_31 (rs1_val \<sigma> -ext_sim13))
                                              (bitOR (bitNOT (shift_31 (rs1_val \<sigma>)))
                                                      (shift_31 ext_sim13))))" 
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> - ext_sim13))
                                            (new_z_val (rs1_val \<sigma> - ext_sim13))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type SUBcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - ext_sim13) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>) \<rparr>)))\<rbrace>
 ((sub_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def  new_v_val_def new_c_val_def 
            new_psr_def using SUBcc_flag_1_wp'
  by (fastforce) 
qed
 

lemma SUBx_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type ADDX \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)) \<or> 
              (flag \<noteq> 0 \<and> fst t = arith_type ADDX \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((sub_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            sub_instr_def get_operand2_def sub_instr_sub1_def  cpu_reg_val_def               
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)    
  by (fastforce simp add: cpu_reg_val_def)


lemma SUBxcc_flag0_wp':
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  if res = 0 then 1::word1 else 0::word1" and
"new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (bitNOT (shift_31 (rs2_val \<sigma>)))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>))))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (shift_31 (rs2_val \<sigma>))
                                                      (shift_31 (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>)))))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (bitNOT (shift_31 (rs1_val \<sigma>)))
                                              (shift_31 (rs2_val \<sigma>))) 
                                      (bitAND ( shift_31 (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>))))
                                              (bitOR (bitNOT (shift_31 (rs1_val \<sigma>)))
                                                      (shift_31 (rs2_val \<sigma>)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>))))
                                            (new_z_val (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>))))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type SUBXcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((sub_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def new_z_val_def new_v_val_def new_c_val_def 
            new_psr_def sub_instr_def get_operand2_def sub_instr_sub1_def               
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)    
  by (fastforce simp add: cpu_reg_val_def)

lemma SUBxcc_flag0_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
  defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv> (ucast (((((res + (NOT 0)) AND (NOT res)))) >> ((size res) -1)))::word1" and
"new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (bitNOT (shift_31 (rs2_val \<sigma>)))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>))))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (shift_31 (rs2_val \<sigma>))
                                                      (shift_31 (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>)))))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (bitNOT (shift_31 (rs1_val \<sigma>)))
                                              (shift_31 (rs2_val \<sigma>))) 
                                      (bitAND ( shift_31 (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>))))
                                              (bitOR (bitNOT (shift_31 (rs1_val \<sigma>)))
                                                      (shift_31 (rs2_val \<sigma>)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>))))
                                            (new_z_val (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>))))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type SUBXcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - rs2_val \<sigma> - (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((sub_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def  new_v_val_def new_c_val_def 
            new_psr_def using SUBxcc_flag0_wp'
  by (fastforce) 
qed

lemma SUBxcc_flag1_wp':
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>   if res = 0 then 1::word1 else 0::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (bitNOT (shift_31 (ext_sim13)))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>))))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (shift_31 (ext_sim13))
                                                      (shift_31 (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>)))))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (bitNOT (shift_31 (rs1_val \<sigma>)))
                                              (shift_31 (ext_sim13))) 
                                      (bitAND (shift_31 (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>))))
                                              (bitOR (bitNOT (shift_31 (rs1_val \<sigma>)))
                                                      (shift_31 (ext_sim13)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>))))
                                            (new_z_val (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>))))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type SUBXcc \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((sub_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def new_z_val_def new_v_val_def new_c_val_def 
            new_psr_def sub_instr_def get_operand2_def sub_instr_sub1_def               
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)    
  by (fastforce simp add: cpu_reg_val_def)


lemma SUBxcc_flag1_wp:
 fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv> (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
defines "shift_31 v \<equiv> (ucast (v >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>   (ucast (((((res + (NOT 0)) AND (NOT res)))) >> ((size res) -1)))::word1" and
          "new_v_val \<sigma>  \<equiv> (bitOR (bitAND (shift_31 (rs1_val \<sigma>))
                                              (bitAND (bitNOT (shift_31 (ext_sim13)))
                                                      (bitNOT (shift_31 (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>))))))) 
                                      (bitAND (bitNOT (shift_31 (rs1_val \<sigma>))) 
                                              (bitAND (shift_31 (ext_sim13))
                                                      (shift_31 (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>)))))))" and
           "new_c_val \<sigma>  \<equiv> (bitOR (bitAND (bitNOT (shift_31 (rs1_val \<sigma>)))
                                              (shift_31 (ext_sim13))) 
                                      (bitAND (shift_31 (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>))))
                                              (bitOR (bitNOT (shift_31 (rs1_val \<sigma>)))
                                                      (shift_31 (ext_sim13)))))"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>))))
                                            (new_z_val (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>))))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type SUBXcc \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (rs1_val \<sigma> - ext_sim13 - (ucast (c_val \<sigma>))) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR := new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((sub_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            shift_31_def new_n_val_def  new_v_val_def new_c_val_def 
            new_psr_def using SUBxcc_flag1_wp'
  by (fastforce) 
qed

declare[[show_types,show_sorts]]


lemma UMUL_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  uint (sign_ext13 (get_operand_simm13 (snd t!2)))"
  defines "rs1_val \<sigma> \<equiv> uint (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> uint (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>)" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type UMUL \<and>
                Q () (\<sigma>\<lparr>cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64) >> 32) ),
                        user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)) \<or> 
              (flag \<noteq> 0 \<and> fst t = arith_type UMUL \<and>
               Q () (\<sigma>\<lparr>cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> *  ext_sim13))::word64) >> 32) ),
                       user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((mul_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            mul_instr_def get_operand2_def mul_instr_sub1_def  cpu_reg_val_def               
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)       
  by (auto simp add: cpu_reg_val_def)

lemma UMULcc_flag_0_wp':
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  uint (sign_ext13 (get_operand_simm13 (snd t!2)))"
  defines "rs1_val \<sigma> \<equiv> uint (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> uint (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>)" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)" 
defines "shift_31 v \<equiv> (ucast ((v::word32) >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>   if res = 0 then 1::word1 else 0::word1" and
          "new_v_val \<sigma>  \<equiv> 0" and
           "new_c_val \<sigma>  \<equiv> 0"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)))
                                            (new_z_val (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type UMULcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>), 
                        cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64) >> 32),
                                              PSR:= new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((mul_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            mul_instr_def get_operand2_def mul_instr_sub1_def  cpu_reg_val_def shift_31_def new_n_val_def new_z_val_def
            new_v_val_def new_c_val_def new_psr_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  by  (auto simp add: cpu_reg_val_def)

lemma UMULcc_flag_0_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  uint (sign_ext13 (get_operand_simm13 (snd t!2)))"
  defines "rs1_val \<sigma> \<equiv> uint (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> uint (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>)" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)" 
defines "shift_31 v \<equiv> (ucast ((v::word32) >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  (ucast (((((res + (NOT 0)) AND (NOT res)))) >> ((size res) -1)))::word1" and
          "new_v_val \<sigma>  \<equiv> 0" and
           "new_c_val \<sigma>  \<equiv> 0"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)))
                                            (new_z_val (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type UMULcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>), 
                        cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64) >> 32),
                                              PSR:= new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((mul_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            mul_instr_def get_operand2_def mul_instr_sub1_def  cpu_reg_val_def shift_31_def new_n_val_def new_z_val_def
            new_v_val_def new_c_val_def new_psr_def     
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  by  (auto simp add: cpu_reg_val_def)
qed

lemma UMULcc_flag_1_wp':
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  uint (sign_ext13 (get_operand_simm13 (snd t!2)))"
  defines "rs1_val \<sigma> \<equiv> uint (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> uint (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>)" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)" 
defines "shift_31 v \<equiv> (ucast ((v::word32) >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>   if res = 0 then 1::word1 else 0::word1" and
          "new_v_val \<sigma>  \<equiv> 0" and
           "new_c_val \<sigma>  \<equiv> 0"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)))
                                            (new_z_val (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type UMULcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>), 
                        cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64) >> 32),
                                              PSR:= new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((mul_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            mul_instr_def get_operand2_def mul_instr_sub1_def  cpu_reg_val_def shift_31_def new_n_val_def new_z_val_def
            new_v_val_def new_c_val_def new_psr_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  by  (auto simp add: cpu_reg_val_def)

lemma UMULcc_flag_1_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  uint (sign_ext13 (get_operand_simm13 (snd t!2)))"
  defines "rs1_val \<sigma> \<equiv> uint (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> uint (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>)" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)" 
defines "shift_31 v \<equiv> (ucast ((v::word32) >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  (ucast (((((res + (NOT 0)) AND (NOT res)))) >> ((size res) -1)))::word1" and
          "new_v_val \<sigma>  \<equiv> 0" and
           "new_c_val \<sigma>  \<equiv> 0"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)))
                                            (new_z_val (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type UMULcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>), 
                        cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64) >> 32),
                                              PSR:= new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((mul_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            mul_instr_def get_operand2_def mul_instr_sub1_def  cpu_reg_val_def shift_31_def new_n_val_def new_z_val_def
            new_v_val_def new_c_val_def new_psr_def     
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  by  (auto simp add: cpu_reg_val_def)
qed

lemma SMUL_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sint (sign_ext13 (get_operand_simm13 (snd t!2)))"
  defines "rs1_val \<sigma> \<equiv> sint (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> sint (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>)" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)"  
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type SMUL \<and>
                Q () (\<sigma>\<lparr>cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64) >> 32) ),
                        user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)) \<or> 
              (flag \<noteq> 0 \<and> fst t = arith_type SMUL \<and>
               Q () (\<sigma>\<lparr>cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> *  ext_sim13))::word64) >> 32) ),
                       user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>)\<rparr>)))\<rbrace>
 ((mul_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            mul_instr_def get_operand2_def mul_instr_sub1_def  cpu_reg_val_def               
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)       
  by (auto simp add: cpu_reg_val_def)
  
lemma SMULcc_flag_0_wp':
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sint (sign_ext13 (get_operand_simm13 (snd t!2)))"
  defines "rs1_val \<sigma> \<equiv> sint (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> sint (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>)" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)" 
defines "shift_31 v \<equiv> (ucast ((v::word32) >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>   if res = 0 then 1::word1 else 0::word1" and
          "new_v_val \<sigma>  \<equiv> 0" and
           "new_c_val \<sigma>  \<equiv> 0"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)))
                                            (new_z_val (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type SMULcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>), 
                        cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64) >> 32),
                                              PSR:= new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((mul_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            mul_instr_def get_operand2_def mul_instr_sub1_def  cpu_reg_val_def shift_31_def new_n_val_def new_z_val_def
            new_v_val_def new_c_val_def new_psr_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  by  (auto simp add: cpu_reg_val_def)

lemma SMULcc_flag_0_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sint (sign_ext13 (get_operand_simm13 (snd t!2)))"
  defines "rs1_val \<sigma> \<equiv> sint (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> sint (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>)" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)" 
defines "shift_31 v \<equiv> (ucast ((v::word32) >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  (ucast (((((res + (NOT 0)) AND (NOT res)))) >> ((size res) -1)))::word1" and
          "new_v_val \<sigma>  \<equiv> 0" and
           "new_c_val \<sigma>  \<equiv> 0"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)))
                                            (new_z_val (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> fst t = arith_type SMULcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>), 
                        cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> * rs2_val \<sigma>))::word64) >> 32),
                                              PSR:= new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((mul_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            mul_instr_def get_operand2_def mul_instr_sub1_def  cpu_reg_val_def shift_31_def new_n_val_def new_z_val_def
            new_v_val_def new_c_val_def new_psr_def     
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  by  (auto simp add: cpu_reg_val_def)
qed

lemma SMULcc_flag_1_wp':
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sint (sign_ext13 (get_operand_simm13 (snd t!2)))"
  defines "rs1_val \<sigma> \<equiv> sint (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> sint (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>)" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)" 
defines "shift_31 v \<equiv> (ucast ((v::word32) >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>   if res = 0 then 1::word1 else 0::word1" and
          "new_v_val \<sigma>  \<equiv> 0" and
           "new_c_val \<sigma>  \<equiv> 0"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)))
                                            (new_z_val (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type SMULcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>), 
                        cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64) >> 32),
                                              PSR:= new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((mul_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            mul_instr_def get_operand2_def mul_instr_sub1_def  cpu_reg_val_def shift_31_def new_n_val_def new_z_val_def
            new_v_val_def new_c_val_def new_psr_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  by  (auto simp add: cpu_reg_val_def)

lemma SMULcc_flag_1_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>  sint (sign_ext13 (get_operand_simm13 (snd t!2)))"
  defines "rs1_val \<sigma> \<equiv> sint (user_reg_val (CWP \<sigma>)rs1 \<sigma>)" and   
          "rs2_val \<sigma> \<equiv> sint (user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>)" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)" 
defines "shift_31 v \<equiv> (ucast ((v::word32) >> 31))::word1" 
defines "new_n_val res \<equiv> shift_31 res" and
          "new_z_val res \<equiv>  (ucast (((((res + (NOT 0)) AND (NOT res)))) >> ((size res) -1)))::word1" and
          "new_v_val \<sigma>  \<equiv> 0" and
           "new_c_val \<sigma>  \<equiv> 0"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (new_n_val (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)))
                                            (new_z_val (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)))
                                            (new_v_val \<sigma> )
                                             (new_c_val \<sigma> ) ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> fst t = arith_type SMULcc \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (ucast ((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64)) (CWP \<sigma>) rd (user_reg \<sigma>), 
                        cpu_reg:= (cpu_reg \<sigma>)(Y := ucast (((word_of_int ((rs1_val) \<sigma> * ext_sim13))::word64) >> 32),
                                              PSR:= new_psr \<sigma>)\<rparr>)))\<rbrace>
 ((mul_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
proof-
  have "\<And>res. new_z_val res = ((if res = 0 then 1 else 0)::word1)"
    unfolding new_z_val_def using neg_res
    by (metis ucast_0 ucast_1)
  thus ?thesis  unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            mul_instr_def get_operand2_def mul_instr_sub1_def  cpu_reg_val_def shift_31_def new_n_val_def new_z_val_def
            new_v_val_def new_c_val_def new_psr_def     
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  by  (auto simp add: cpu_reg_val_def)
qed

lemma div_0_wp:
  fixes t  
  defines "rs1 \<equiv> get_operand_w5 (snd t!1)" and          
          "rd \<equiv> get_operand_w5 (snd t!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" and
          "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"  and
          "ext_sim13 \<equiv>   sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "rs1_val \<sigma> \<equiv>  user_reg_val (CWP \<sigma>)rs1 \<sigma>" and   
          "rs2_val \<sigma> \<equiv>  user_reg_val (CWP \<sigma>) (get_operand_w5 (snd t!2)) \<sigma>" and  
          "c_val \<sigma> \<equiv> get_icc_C ((cpu_reg \<sigma>) PSR)" 
defines "shift_31 v \<equiv> (ucast ((v::word32) >> 31))::word1" 
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> (rs2_val \<sigma>) = 0 \<or> flag = 1 \<and> ext_sim13 = 0) \<and>
                Q () (\<sigma>\<lparr>traps := (traps \<sigma>) \<union> {division_by_zero}\<rparr>))\<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def rs1_def Let_def flag_def rd_def ext_sim13_def rs1_val_def rs2_val_def c_val_def
            div_instr_def get_operand2_def div_comp_def div_write_new_val_def cpu_reg_val_def shift_31_def                
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by fastforce

lemma div_write_wp:
  fixes t r tv   
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (r >> 31)) 
                                      (ucast (((((r + (NOT 0)) AND (NOT r)))) >> ((size r) -1))) 
                                       tv 0 ((cpu_reg \<sigma>) PSR))"
  shows "\<lbrace> (\<lambda>\<sigma>. ((fst t = arith_type UDIVcc \<or> fst t = arith_type SDIVcc)  \<and> 
                Q () (\<sigma>\<lparr>cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>))) \<rbrace>
 ((div_write_new_val t r tv)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
  unfolding div_write_new_val_def new_psr_def
  apply (wp add: write_cpu_wp)  
  apply (auto simp add:  cpu_reg_val_def)
  by (metis One_nat_def add.left_neutral neg_res ucast_0 ucast_1 word_bool_alg.compl_zero 
     word_bool_alg.conj_one_left)+
  


lemma div_comp_udiv_div_y_0_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
shows  "\<lbrace> (\<lambda>\<sigma>. (fst t = arith_type UDIV \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32) = 0 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>))) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_comp_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  by  (auto simp add: cpu_reg_val_def)

lemma div_comp_udiv_div_y_1_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"   
  defines "result \<sigma> \<equiv> (0b11111111111111111111111111111111::word32)"
shows  "\<lbrace> (\<lambda>\<sigma>. (fst t = arith_type UDIV \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32)= 1 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>))) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def   temp_64bit_def result_def div_comp_temp_64bit_def
            div_comp_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)     
  by  (auto simp add: cpu_reg_val_def)

lemma div_comp_sdiv_div_y_0_dif_sign_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint op2\<bar>))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
shows  "\<lbrace> (\<lambda>\<sigma>. fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint op2)) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_comp_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  by  (auto simp add: cpu_reg_val_def)

lemma div_comp_sdiv_div_y_1_dif_sign_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint op2\<bar>))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
shows  "\<lbrace> (\<lambda>\<sigma>. fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint op2)) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>                                        
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_comp_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  apply  (auto simp add: cpu_reg_val_def)
  by (metis shiftr_0 ucast_0 word_neq_0_conv)

lemma div_comp_sdiv_div_y_0_eq_sign_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
shows  "\<lbrace> (\<lambda>\<sigma>. fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint op2)) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_comp_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  by  (auto simp add: cpu_reg_val_def)

lemma div_comp_sdiv_div_y_1_eq_sign_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv>  (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
shows  "\<lbrace> (\<lambda>\<sigma>. fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint op2)) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and> 
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_comp_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp)   
  apply  (auto simp add: cpu_reg_val_def)
  by (metis shiftr_0 ucast_0 word_neq_0_conv)


lemma div_comp_udivcc_div_y_0_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       0 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (fst t = arith_type UDIVcc \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32) = 0 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>))) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def new_psr_def
            div_comp_def    cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp div_write_wp)   
  by  (auto simp add: cpu_reg_val_def)
  
lemma div_comp_udivcc_div_y_1_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"   
  defines "result \<sigma> \<equiv> (0b11111111111111111111111111111111::word32)"
  defines "shift_31 v \<equiv> (ucast ((v::word32) >> 31))::word1" 
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       1 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (fst t = arith_type UDIVcc \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32)= 1 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                        cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>))) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def   temp_64bit_def result_def div_comp_temp_64bit_def new_psr_def
            div_comp_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp div_write_wp)     
  by  (auto simp add: cpu_reg_val_def)

lemma div_comp_sdivcc_div_y_0_dif_sign_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint op2\<bar>))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       0 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint op2)) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def new_psr_def
            div_comp_def    cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp div_write_wp)   
  by  (auto simp add: cpu_reg_val_def)

lemma div_comp_sdivcc_div_y_1_dif_sign_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint op2\<bar>))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       1 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint op2)) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>                                        
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def new_psr_def
            div_comp_def    cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp div_write_wp)   
  apply  (auto simp add: cpu_reg_val_def )
  by (metis shiftr_0 ucast_def uint_eq_0 word_0_wi word_neq_0_conv)

lemma div_comp_sdivcc_div_y_0_eq_sign_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       0 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint op2)) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def new_psr_def
            div_comp_def    cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp div_write_wp)   
  by  (auto simp add: cpu_reg_val_def)

lemma div_comp_sdivcc_div_y_1_eq_sign_wp:
  fixes t rs1 rd op2
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv>  (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
 defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       1 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint op2)) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and> 
               Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_comp t rs1 rd op2)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def new_psr_def
            div_comp_def    cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add:  write_reg_wp get_curr_win_wp write_cpu_wp div_write_wp)   
  apply  (auto simp add: cpu_reg_val_def )
  by (metis shiftr_0 ucast_def uint_eq_0 word_0_wi word_neq_0_conv)

lemma div_udiv_y_1_flag_0_wp:
  fixes t
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>" 
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint (op2 \<sigma>))))" 
  defines "result \<sigma> \<equiv> (0b11111111111111111111111111111111::word32)"
defines "shift_31 v \<equiv> (ucast ((v::word32) >> 31))::word1" 
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> op2 \<sigma> \<noteq> 0 \<and> fst t = arith_type UDIV \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32)= 1 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>))) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  get_operand2_def rd_def flag_def CWP_def y_rs1_def Let_def   temp_64bit_def result_def div_comp_temp_64bit_def op2_def
              div_write_new_val_def  cpu_reg_val_def div_instr_def    div_comp_temp_V_def div_comp_result_def rs1_def
  apply (wp add:  div_comp_udiv_div_y_1_wp write_reg_wp raisetrap_wp get_curr_win_wp write_cpu_wp)     
  by  (auto simp add: cpu_reg_val_def)

lemma div_udiv_y_0_flag_0_wp:
  fixes t
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>" 
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint (op2 \<sigma>))))"  
  defines "result \<sigma> \<equiv>  ((ucast (temp_64bit \<sigma>))::word32)" 
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> op2 \<sigma> \<noteq> 0 \<and> fst t = arith_type UDIV \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32)= 0 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>))) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  get_operand2_def rd_def flag_def CWP_def y_rs1_def Let_def   temp_64bit_def result_def div_comp_temp_64bit_def op2_def
              div_write_new_val_def  cpu_reg_val_def div_instr_def    div_comp_temp_V_def div_comp_result_def rs1_def
  apply (wp add:  div_comp_udiv_div_y_0_wp write_reg_wp raisetrap_wp get_curr_win_wp write_cpu_wp)     
  by  (auto simp add: cpu_reg_val_def uint_0_iff)
  
lemma div_udiv_y_1_flag_1_wp:
  fixes t
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))" 
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))" 
  defines "result \<sigma> \<equiv> (0b11111111111111111111111111111111::word32)" 
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> op2  \<noteq> 0 \<and> fst t = arith_type UDIV \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32)= 1 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>))) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  get_operand2_def rd_def flag_def CWP_def y_rs1_def Let_def   temp_64bit_def result_def div_comp_temp_64bit_def op2_def
              div_write_new_val_def  cpu_reg_val_def div_instr_def    div_comp_temp_V_def div_comp_result_def rs1_def
  apply (wp add:  div_comp_udiv_div_y_1_wp write_reg_wp raisetrap_wp get_curr_win_wp write_cpu_wp)     
  by  (auto simp add: cpu_reg_val_def)

lemma div_udiv_y_0_flag_1_wp:
  fixes t
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))"  
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"  
  defines "result \<sigma> \<equiv>  ((ucast (temp_64bit \<sigma>))::word32)" 
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> op2 \<noteq> 0 \<and> fst t = arith_type UDIV \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32)= 0 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>))) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  get_operand2_def rd_def flag_def CWP_def y_rs1_def Let_def   temp_64bit_def result_def div_comp_temp_64bit_def op2_def
              div_write_new_val_def  cpu_reg_val_def div_instr_def    div_comp_temp_V_def div_comp_result_def rs1_def
  apply (wp add:  div_comp_udiv_div_y_0_wp write_reg_wp raisetrap_wp get_curr_win_wp write_cpu_wp)     
  by  (auto simp add: cpu_reg_val_def uint_0_iff)

lemma div_udivcc_y_1_flag_0_wp:
  fixes t
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>" 
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint (op2 \<sigma>))))" 
  defines "result \<sigma> \<equiv> (0b11111111111111111111111111111111::word32)" 
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       1 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> op2 \<sigma> \<noteq> 0 \<and> fst t = arith_type UDIVcc \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32)= 1 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>))  \<rparr>))) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  get_operand2_def rd_def flag_def CWP_def y_rs1_def Let_def   temp_64bit_def result_def div_comp_temp_64bit_def op2_def
              div_write_new_val_def  cpu_reg_val_def div_instr_def    div_comp_temp_V_def div_comp_result_def rs1_def new_psr_def
  apply (wp add:   write_reg_wp raisetrap_wp get_curr_win_wp write_cpu_wp div_comp_udivcc_div_y_1_wp)     
  by  (auto simp add: cpu_reg_val_def)

lemma div_udivcc_y_0_flag_0_wp:
  fixes t
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma> \<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>" 
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint (op2 \<sigma>))))"  
  defines "result \<sigma> \<equiv>  ((ucast (temp_64bit \<sigma>))::word32)" 
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       0 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 0 \<and> op2 \<sigma> \<noteq> 0 \<and> fst t = arith_type UDIVcc \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32)= 0 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>))   \<rparr>))) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  new_psr_def get_operand2_def rd_def flag_def CWP_def y_rs1_def Let_def   temp_64bit_def result_def div_comp_temp_64bit_def op2_def
              div_write_new_val_def  cpu_reg_val_def div_instr_def    div_comp_temp_V_def div_comp_result_def rs1_def
  apply (wp add:  div_comp_udivcc_div_y_0_wp write_reg_wp raisetrap_wp get_curr_win_wp write_cpu_wp)     
  by  (auto simp add: cpu_reg_val_def uint_0_iff)
  
lemma div_udivcc_y_1_flag_1_wp:
  fixes t
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))" 
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))" 
  defines "result \<sigma> \<equiv> (0b11111111111111111111111111111111::word32)" 
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       1 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> op2  \<noteq> 0 \<and> fst t = arith_type UDIVcc \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32)= 1 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>))  \<rparr>))) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  new_psr_def get_operand2_def rd_def flag_def CWP_def y_rs1_def Let_def   temp_64bit_def result_def div_comp_temp_64bit_def op2_def
              div_write_new_val_def  cpu_reg_val_def div_instr_def    div_comp_temp_V_def div_comp_result_def rs1_def
  apply (wp add:  div_comp_udivcc_div_y_1_wp write_reg_wp raisetrap_wp get_curr_win_wp write_cpu_wp)     
  by  (auto simp add: cpu_reg_val_def)

lemma div_udivcc_y_0_flag_1_wp:
  fixes t
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))"  
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"  
  defines "result \<sigma> \<equiv>  ((ucast (temp_64bit \<sigma>))::word32)" 
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       0 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. (flag = 1 \<and> op2 \<noteq> 0 \<and> fst t = arith_type UDIVcc \<and> ((ucast (((temp_64bit \<sigma>)::word64) >> 32))::word32)= 0 \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>))  \<rparr>))) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  new_psr_def get_operand2_def rd_def flag_def CWP_def y_rs1_def Let_def   temp_64bit_def result_def div_comp_temp_64bit_def op2_def
              div_write_new_val_def  cpu_reg_val_def div_instr_def    div_comp_temp_V_def div_comp_result_def rs1_def
  apply (wp add:  div_comp_udivcc_div_y_0_wp write_reg_wp raisetrap_wp get_curr_win_wp write_cpu_wp)     
  by  (auto simp add: cpu_reg_val_def uint_0_iff)


lemma div_sdiv_div_y_0_dif_sign_flag_0_wp:
  fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma>\<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint (op2 \<sigma>)\<bar>))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 0 \<and> op2 \<sigma> \<noteq> 0  \<and> fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint (op2 \<sigma>))) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding   op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdiv_div_y_0_dif_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)
  

lemma div_sdiv_div_y_1_dif_sign_flag_0_wp:
   fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma>\<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint (op2 \<sigma>)\<bar>))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 0 \<and> op2 \<sigma> \<noteq> 0  \<and> fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint (op2 \<sigma>))) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>                                        
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
  ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding   op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdiv_div_y_1_dif_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)

lemma div_sdiv_div_y_0_eq_sign_flag_0_wp:
 fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma>\<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint (op2 \<sigma>))))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 0 \<and> op2 \<sigma> \<noteq> 0  \<and> fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint (op2 \<sigma>))) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding   op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdiv_div_y_0_eq_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)

lemma div_sdiv_div_y_1_eq_sign_flag_0_wp:
  fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma>\<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv>  (word_of_int ((uint (y_rs1 \<sigma>)) div (uint (op2 \<sigma>))))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 0 \<and> op2 \<sigma> \<noteq> 0  \<and> fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint (op2 \<sigma>))) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and> 
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding   op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdiv_div_y_1_eq_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)


lemma div_sdiv_div_y_0_dif_sign_flag_1_wp:
  fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint op2\<bar>))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 1 \<and> op2  \<noteq> 0  \<and> fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint op2)) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding   op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdiv_div_y_0_dif_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)
  

lemma div_sdiv_div_y_1_dif_sign_flag_1_wp:
   fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint op2\<bar>))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 1 \<and> op2 \<noteq> 0  \<and> fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint op2)) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>                                        
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
  ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding   op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdiv_div_y_1_dif_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)

lemma div_sdiv_div_y_0_eq_sign_flag_1_wp:
 fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2 )))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 1 \<and> op2  \<noteq> 0  \<and> fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint op2)) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding   op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdiv_div_y_0_eq_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)

lemma div_sdiv_div_y_1_eq_sign_flag_1_wp:
  fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv>  (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2 )))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 1 \<and> op2  \<noteq> 0  \<and> fst t = arith_type SDIV \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint op2 )) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and> 
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding   op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdiv_div_y_1_eq_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)

lemma div_sdivcc_div_y_0_dif_sign_flag_0_wp:
  fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma>\<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint (op2 \<sigma>)\<bar>))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       0 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 0 \<and> op2 \<sigma> \<noteq> 0  \<and> fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint (op2 \<sigma>))) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  new_psr_def op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdivcc_div_y_0_dif_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)
  

lemma div_sdivc_div_y_1_dif_sign_flag_0_wp:
   fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma>\<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint (op2 \<sigma>)\<bar>))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       1 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 0 \<and> op2 \<sigma> \<noteq> 0  \<and> fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint (op2 \<sigma>))) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>                                        
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  new_psr_def op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdivcc_div_y_1_dif_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)

lemma div_sdivcc_div_y_0_eq_sign_flag_0_wp:
 fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma>\<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint (op2 \<sigma>))))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       0 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 0 \<and> op2 \<sigma> \<noteq> 0  \<and> fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint (op2 \<sigma>))) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  new_psr_def op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdivcc_div_y_0_eq_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)

lemma div_sdivcc_div_y_1_eq_sign_flag_0_wp:
  fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<sigma>\<equiv> user_reg_val (CWP \<sigma>) (get_operand_w5 ((snd t)!2)) \<sigma>"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv>  (word_of_int ((uint (y_rs1 \<sigma>)) div (uint (op2 \<sigma>))))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
 defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       1 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 0 \<and> op2 \<sigma> \<noteq> 0  \<and> fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint (op2 \<sigma>))) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and> 
              Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  new_psr_def op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdivcc_div_y_1_eq_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)

lemma div_sdivcc_div_y_0_dif_sign_flag_1_wp:
  fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint op2\<bar>))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       0 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 1 \<and> op2  \<noteq> 0  \<and> fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint op2)) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  new_psr_def op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdivcc_div_y_0_dif_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)
  

lemma div_sdivc_div_y_1_dif_sign_flag_1_wp:
   fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> word_of_int (- (\<bar>sint  (y_rs1 \<sigma>)\<bar> div \<bar>sint op2\<bar>))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       1 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 1 \<and> op2 \<noteq> 0  \<and> fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) \<noteq> sgn (sint op2)) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>                                        
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  new_psr_def op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdivcc_div_y_1_dif_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)

lemma div_sdivcc_div_y_0_eq_sign_flag_1_wp:
 fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv> (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"   
  defines "result \<sigma> \<equiv> ((ucast (temp_64bit \<sigma>))::word32)"
  defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       0 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 1 \<and> op2  \<noteq> 0  \<and> fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint op2)) \<and>
                                      ((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and>
                Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  new_psr_def op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdivcc_div_y_0_eq_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)


lemma div_sdivcc_div_y_1_eq_sign_flag_1_wp:
  fixes t 
  defines "rs1 \<equiv> get_operand_w5 ((snd t)!1)" and
          "rd \<equiv> get_operand_w5 ((snd t)!3)" and
          "flag \<equiv> get_operand_flag (snd t!0)" 
  defines "CWP \<sigma> \<equiv> (ucast (get_CWP (cpu_reg_val PSR \<sigma>)))"
  defines "op2 \<equiv> sign_ext13 (get_operand_simm13 (snd t!2))"
  defines "y_rs1 \<sigma> \<equiv> (word_cat ((cpu_reg \<sigma>) Y) (user_reg_val (CWP \<sigma>)rs1 \<sigma>))::word64"  
  defines  "temp_64bit \<sigma> \<equiv>  (word_of_int ((uint (y_rs1 \<sigma>)) div (uint op2)))"   
  defines "result \<sigma> \<equiv> 0b01111111111111111111111111111111::word32"
 defines "new_psr \<sigma>  \<equiv> (update_PSR_icc (ucast (result \<sigma> >> 31)) 
                                      (ucast (((((result \<sigma> + (NOT 0)) AND (NOT (result \<sigma>))))) >> ((size (result \<sigma>)) -1))) 
                                       1 0 ((cpu_reg \<sigma>) PSR))"
shows  "\<lbrace> (\<lambda>\<sigma>. flag = 1 \<and> op2  \<noteq> 0  \<and> fst t = arith_type SDIVcc \<and> (sgn (sint (y_rs1 \<sigma>)) = sgn (sint op2)) \<and>
                                      \<not>((((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 0) \<or> 
                                             ((ucast (((temp_64bit \<sigma>)::word64) >> 31))::word33) = 
                                                  (0b111111111111111111111111111111111::word33)) \<and> 
              Q () (\<sigma>\<lparr>user_reg:= user_reg_mod (result \<sigma>) (CWP \<sigma>) rd (user_reg \<sigma>),
                       cpu_reg:= (cpu_reg \<sigma>)(PSR:=(new_psr \<sigma>)) \<rparr>)) \<rbrace>
 ((div_instr t)::(('a::len0) sparc_state, unit) nondet_monad) 
 \<lbrace> Q \<rbrace> "
unfolding  new_psr_def op2_def get_operand2_def rd_def flag_def rs1_def CWP_def y_rs1_def Let_def  temp_64bit_def result_def div_comp_temp_64bit_def
            div_instr_def  div_write_new_val_def  cpu_reg_val_def    div_comp_temp_V_def  div_comp_result_def
  apply (wp add: div_comp_sdivcc_div_y_1_eq_sign_wp write_reg_wp get_curr_win_wp write_cpu_wp raisetrap_wp)   
  by  (auto simp add: cpu_reg_val_def uint_0_iff)
\<comment>\<open>Semantics for memory access instructions models the MMU, making difficult to 
reason about them. We need an abstraction of the MMU to be able to provide rules for these 
instructions.
  An option can be to distinguish between memory operations modifying the mmu area, which will 
be straightforward, and those modifying the mmu area, which will require to change
the abstracted MMU
\<close>
definition ld_word0 :: "instruction \<Rightarrow> word32 \<Rightarrow> virtua_address \<Rightarrow>  word32"
where "ld_word0 instr data_word address \<equiv>
  if (fst instr) \<in> {load_store_type LDSB,load_store_type LDUB,
    load_store_type LDUBA,load_store_type LDSBA} then                                     
    let byte = if (uint ((ucast address)::word2)) = 0 then
                 (ucast (data_word >> 24))::word8
               else if (uint ((ucast address)::word2)) = 1 then
                 (ucast (data_word >> 16))::word8
               else if (uint ((ucast address)::word2)) = 2 then
                 (ucast (data_word >> 8))::word8
               else \<comment>\<open> Must be 3. \<close> 
                 (ucast data_word)::word8
    in
    if (fst instr) = load_store_type LDSB \<or> (fst instr) = load_store_type LDSBA then
      sign_ext8 byte
    else 
      zero_ext8 byte
  else if (fst instr) = load_store_type LDUH \<or> (fst instr) = load_store_type LDSH \<or> 
          (fst instr) = load_store_type LDSHA \<or> (fst instr) = load_store_type LDUHA
       then  
    let halfword = if (uint ((ucast address)::word2)) = 0 then
                     (ucast (data_word >> 16))::word16
                   else \<comment>\<open> Must be 2. \<close> 
                     (ucast data_word)::word16
    in
    if (fst instr) = load_store_type LDSH \<or> (fst instr) = load_store_type LDSHA then
      sign_ext16 halfword
    else
      zero_ext16 halfword
  else \<comment>\<open> Must be LDD\<close> 
    data_word
"

definition ld_asi :: "instruction \<Rightarrow> word1 \<Rightarrow> asi_type"
where "ld_asi instr s_val \<equiv>
  if (fst instr) \<in> {load_store_type LDD,load_store_type LD,load_store_type LDUH,
    load_store_type LDSB,load_store_type LDUB,load_store_type LDSH} then
    if s_val = 0 then (word_of_int 10)::asi_type
    else (word_of_int 11)::asi_type
  else \<comment>\<open> Must be LDA, LDUBA, LDSBA, LDSHA, LDUHA, or LDDA. \<close>
    get_operand_asi ((snd instr)!3)
"

definition load_sub2 :: "virtua_address \<Rightarrow> asi_type \<Rightarrow> word5 \<Rightarrow> 
  ('a::len0) window_size \<Rightarrow> word32 \<Rightarrow> ('a,unit) sparc_state_monad"
where "load_sub2 address asi rd curr_win word0 \<equiv>
  do
    write_reg word0 curr_win (bitAND rd 0b11110);
    (result1,new_state1) \<leftarrow> gets (\<lambda>s. (memory_read asi (address + 4) s));
    if result1 = None then
    do
      raise_trap data_access_exception;
      return ()
    od
    else
    do
      word1 \<leftarrow> gets (\<lambda>s. (case result1 of Some v \<Rightarrow> v));
      modify (\<lambda>s. (new_state1));
      write_reg word1 curr_win (bitOR rd 1);
      return ()                                       
    od
  od"

definition load_sub3 :: "instruction \<Rightarrow> ('a::len0) window_size \<Rightarrow>
  word5 \<Rightarrow> asi_type \<Rightarrow> virtua_address \<Rightarrow>
  ('a::len0,unit) sparc_state_monad"
where "load_sub3 instr curr_win rd asi address \<equiv>
  do
    (result,new_state) \<leftarrow> gets (\<lambda>s. (memory_read asi address s));
    if result = None then
    do
      raise_trap data_access_exception;
      return ()
    od
    else
    do
      data_word \<leftarrow> gets (\<lambda>s. (case result of Some v \<Rightarrow> v));
      modify (\<lambda>s. (new_state));
      word0 \<leftarrow> gets (\<lambda>s. (ld_word0 instr data_word address));
      if rd \<noteq> 0 \<and> (fst instr) \<in> {load_store_type LD,load_store_type LDA,
        load_store_type LDUH,load_store_type LDSB,load_store_type LDUB,
        load_store_type LDUBA,load_store_type LDSH,load_store_type LDSHA,
        load_store_type LDUHA,load_store_type LDSBA} then
      do
        write_reg word0 curr_win rd;
        return ()
      od
      else \<comment>\<open> Must be LDD or LDDA \<close>
        load_sub2 address asi rd curr_win word0
    od
  od"

definition load_sub1 :: "instruction \<Rightarrow> word5 \<Rightarrow> word1 \<Rightarrow>
  ('a::len0,unit) sparc_state_monad"
where "load_sub1 instr rd s_val \<equiv>
  do
    curr_win \<leftarrow> get_curr_win();
    address \<leftarrow> gets (\<lambda>s. (get_addr (snd instr) s));
    asi \<leftarrow> gets (\<lambda>s. (ld_asi instr s_val));
    if (((fst instr) = load_store_type LDD \<or> (fst instr) = load_store_type LDDA) 
       \<and> ((ucast address)::word3) \<noteq> 0) 
         \<or> ((fst instr) \<in> {load_store_type LD,load_store_type LDA} 
            \<and> ((ucast address)::word2) \<noteq> 0)
         \<or> (((fst instr) = load_store_type LDUH \<or> (fst instr) = load_store_type LDUHA 
             \<or> (fst instr) = load_store_type LDSH \<or> (fst instr) = load_store_type LDSHA) 
            \<and> ((ucast address)::word1) \<noteq> 0)
    then
    do
      raise_trap mem_address_not_aligned;
      return ()
    od
    else
      load_sub3 instr curr_win rd asi address
  od"

text \<open>Operational semantics for Load instructions.\<close>
definition load_instr :: "instruction \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "load_instr instr \<equiv>
  let instr_name = fst instr;
      op_list = snd instr;
      flagi = get_operand_flag (op_list!0);
      rd = if instr_name \<in> {load_store_type LDUBA,load_store_type LDA,
        load_store_type LDSBA,load_store_type LDSHA,
        load_store_type LDSHA,load_store_type LDDA} then \<comment>\<open> rd is member 4 \<close>
            get_operand_w5 (op_list!4)
           else \<comment>\<open> rd is member 3\<close>      
            get_operand_w5 (op_list!3)
  in  
  do
    psr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PSR s));
    s_val \<leftarrow> gets (\<lambda>s. (get_S psr_val));
    if instr_name \<in> {load_store_type LDA,load_store_type LDUBA,
      load_store_type LDSBA,load_store_type LDSHA,
      load_store_type LDUHA,load_store_type LDDA} \<and> s_val = 0 then 
      do
        raise_trap privileged_instruction;
        return ()
      od
    else if instr_name \<in> {load_store_type LDA,load_store_type LDUBA,
      load_store_type LDSBA,load_store_type LDSHA,load_store_type LDUHA,
      load_store_type LDDA} \<and> flagi = 1 then
      do
        raise_trap illegal_instruction;
        return ()
      od
    else
      load_sub1 instr rd s_val        
  od"

definition st_asi :: "instruction \<Rightarrow> word1 \<Rightarrow> asi_type"
where "st_asi instr s_val \<equiv>
  if (fst instr) \<in> {load_store_type STD,load_store_type ST,
    load_store_type STH,load_store_type STB} then
    if s_val = 0 then (word_of_int 10)::asi_type
    else (word_of_int 11)::asi_type
  else \<comment>\<open> Must be STA, STBA, STHA, STDA. \<close>
    get_operand_asi ((snd instr)!3)
"

definition st_byte_mask :: "instruction \<Rightarrow> virtua_address \<Rightarrow> word4"
where "st_byte_mask instr address \<equiv>
  if (fst instr) \<in> {load_store_type STD,load_store_type ST,
    load_store_type STA,load_store_type STDA} then 
    (0b1111::word4)
  else if (fst instr) \<in> {load_store_type STH,load_store_type STHA} then
    if ((ucast address)::word2) = 0 then
      (0b1100::word4)
    else \<comment>\<open> Must be 2 . \<close>
      (0b0011::word4)
  else \<comment>\<open> Must be STB or STBA. \<close>
    if ((ucast address)::word2) = 0 then 
      (0b1000::word4)
    else if ((ucast address)::word2) = 1 then 
      (0b0100::word4)
    else if ((ucast address)::word2) = 2 then 
      (0b0010::word4)
    else \<comment>\<open> Must be 3. \<close>
      (0b0001::word4)
"

definition st_data0 :: "instruction \<Rightarrow> ('a::len0) window_size \<Rightarrow> 
  word5 \<Rightarrow> virtua_address \<Rightarrow> ('a) sparc_state \<Rightarrow> reg_type"
where "st_data0 instr curr_win rd address s \<equiv>
  if (fst instr) \<in> {load_store_type STD,load_store_type STDA} then 
    user_reg_val curr_win (bitAND rd 0b11110) s
  else if (fst instr) \<in> {load_store_type ST,load_store_type STA} then 
    user_reg_val curr_win rd s
  else if (fst instr) \<in> {load_store_type STH,load_store_type STHA} then
    if ((ucast address)::word2) = 0 then 
      (user_reg_val curr_win rd s) << 16
    else \<comment>\<open> Must be 2. \<close>
      user_reg_val curr_win rd s
  else \<comment>\<open> Must be STB or STBA. \<close>
    if ((ucast address)::word2) = 0 then 
       (user_reg_val curr_win rd s) << 24
    else if ((ucast address)::word2) = 1 then
       (user_reg_val curr_win rd s) << 16
    else if ((ucast address)::word2) = 2 then
        (user_reg_val curr_win rd s) << 8
    else \<comment>\<open> Must be 3. \<close> 
        user_reg_val curr_win rd s
"

definition store_sub2 :: "instruction \<Rightarrow> ('a::len0) window_size \<Rightarrow>
  word5 \<Rightarrow> asi_type \<Rightarrow> virtua_address \<Rightarrow> 
  ('a::len0,unit) sparc_state_monad"
where "store_sub2 instr curr_win rd asi address \<equiv>
  do
    byte_mask \<leftarrow> gets (\<lambda>s. (st_byte_mask instr address));
    data0 \<leftarrow> gets (\<lambda>s. (st_data0 instr curr_win rd address s));
    result0 \<leftarrow> gets (\<lambda>s. (memory_write asi address byte_mask data0 s));
    if result0 = None then
    do
      raise_trap data_access_exception;
      return ()
    od
    else 
    do
      new_state \<leftarrow> gets (\<lambda>s. (case result0 of Some v \<Rightarrow> v));
      modify (\<lambda>s. (new_state));
      if (fst instr) \<in> {load_store_type STD,load_store_type STDA} then  
      do
        data1 \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win (bitOR rd 0b00001) s));
        result1 \<leftarrow> gets (\<lambda>s. (memory_write asi (address + 4) (0b1111::word4) data1 s));
        if result1 = None then
        do
          raise_trap data_access_exception;
          return ()
        od
        else 
          do
          new_state1 \<leftarrow> gets (\<lambda>s. (case result1 of Some v \<Rightarrow> v));
          modify (\<lambda>s. (new_state1));
          return ()
          od
      od
      else
        return ()
    od
  od"

definition store_sub1 :: "instruction \<Rightarrow> word5 \<Rightarrow> word1 \<Rightarrow> 
  ('a::len0,unit) sparc_state_monad"
where "store_sub1 instr rd s_val \<equiv>
  do
    curr_win \<leftarrow> get_curr_win();
    address \<leftarrow> gets (\<lambda>s. (get_addr (snd instr) s));
    asi \<leftarrow> gets (\<lambda>s. (st_asi instr s_val));
    \<comment>\<open> The following code is intentionally long to match the definitions in SPARCv8. \<close>
    if ((fst instr) = load_store_type STH \<or> (fst instr) = load_store_type STHA) 
       \<and> ((ucast address)::word1) \<noteq> 0 then
    do  
      raise_trap mem_address_not_aligned;
      return ()
    od
    else if (fst instr) \<in> {load_store_type ST,load_store_type STA} 
            \<and> ((ucast address)::word2) \<noteq> 0 then
    do  
      raise_trap mem_address_not_aligned;
      return ()
    od
    else if (fst instr) \<in> {load_store_type STD,load_store_type STDA} 
            \<and> ((ucast address)::word3) \<noteq> 0 then
    do  
      raise_trap mem_address_not_aligned;
      return ()
    od
    else 
      store_sub2 instr curr_win rd asi address
  od"

text \<open>Operational semantics for Store instructions.\<close>
definition store_instr :: "instruction \<Rightarrow> 
  ('a::len0,unit) sparc_state_monad"
where "store_instr instr \<equiv>
  let instr_name = fst instr;
      op_list = snd instr;
      flagi = get_operand_flag (op_list!0);
      rd = if instr_name \<in> {load_store_type STA,load_store_type STBA,
            load_store_type STHA,load_store_type STDA} then \<comment>\<open> rd is member 4 \<close>
            get_operand_w5 (op_list!4)
           else \<comment>\<open> rd is member 3\<close>      
            get_operand_w5 (op_list!3)
  in
  do   
    psr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PSR s));
    s_val \<leftarrow> gets (\<lambda>s. (get_S psr_val));
    if instr_name \<in> {load_store_type STA,load_store_type STDA,
      load_store_type STHA,load_store_type STBA} \<and> s_val = 0 then
      do
        raise_trap privileged_instruction;
        return ()
      od
    else if instr_name \<in> {load_store_type STA,load_store_type STDA,
      load_store_type STHA,load_store_type STBA} \<and> flagi = 1 then
      do
        raise_trap illegal_instruction;
        return ()
      od
    else
      store_sub1 instr rd s_val
  od"

text \<open>The instructions below are not used by Xtratum and they are 
  not tested.\<close>

definition ldst_asi :: "instruction \<Rightarrow> word1 \<Rightarrow> asi_type"
where "ldst_asi instr s_val \<equiv>
  if (fst instr) \<in> {load_store_type LDSTUB} then
    if s_val = 0 then (word_of_int 10)::asi_type
    else (word_of_int 11)::asi_type
  else \<comment>\<open> Must be LDSTUBA. \<close>
    get_operand_asi ((snd instr)!3)
"

definition ldst_word0 :: "instruction \<Rightarrow> word32 \<Rightarrow> virtua_address \<Rightarrow>  word32"
where "ldst_word0 instr data_word address \<equiv>                                 
  let byte = if (uint ((ucast address)::word2)) = 0 then
                 (ucast (data_word >> 24))::word8
               else if (uint ((ucast address)::word2)) = 1 then
                 (ucast (data_word >> 16))::word8
               else if (uint ((ucast address)::word2)) = 2 then
                 (ucast (data_word >> 8))::word8
               else \<comment>\<open> Must be 3. \<close> 
                 (ucast data_word)::word8
  in
  zero_ext8 byte
"

definition ldst_byte_mask :: "instruction \<Rightarrow> virtua_address \<Rightarrow> word4"
where "ldst_byte_mask instr address \<equiv>
    if ((ucast address)::word2) = 0 then 
      (0b1000::word4)
    else if ((ucast address)::word2) = 1 then 
      (0b0100::word4)
    else if ((ucast address)::word2) = 2 then 
      (0b0010::word4)
    else \<comment>\<open> Must be 3. \<close>
      (0b0001::word4)
"

definition load_store_sub1 :: "instruction \<Rightarrow> word5 \<Rightarrow> word1 \<Rightarrow>
  ('a::len0,unit) sparc_state_monad"
where "load_store_sub1 instr rd s_val \<equiv>
  do
    curr_win \<leftarrow> get_curr_win();
    address \<leftarrow> gets (\<lambda>s. (get_addr (snd instr) s));
    asi \<leftarrow> gets (\<lambda>s. (ldst_asi instr s_val));
    \<comment>\<open> wait for locks to be lifted. \<close>
    \<comment>\<open> an implementation actually need only block when another LDSTUB or SWAP
      is pending on the same byte in memory as the one addressed by this LDSTUB\<close>
    \<comment>\<open> Should wait when block_type = 1 \<or> block_word = 1 \<close>
    \<comment>\<open> until another processes write both to be 0. \<close>
    \<comment>\<open> We implement this as setting pc as npc when the instruction 
      is blocked. This way, in the next iteration, we will still execution
      the current instruction. \<close>
    block_byte \<leftarrow> gets (\<lambda>s. (pb_block_ldst_byte_val address s));
    block_word \<leftarrow> gets (\<lambda>s. (pb_block_ldst_word_val address s));
    if block_byte \<or> block_word then 
    do
      pc_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PC s));
      write_cpu pc_val nPC;
      return ()
    od  
    else 
    do
      modify (\<lambda>s. (pb_block_ldst_byte_mod address True s));
      (result,new_state) \<leftarrow> gets (\<lambda>s. (memory_read asi address s));
      if result = None then
      do
        raise_trap data_access_exception;
        return ()
      od
      else
      do
        data_word \<leftarrow> gets (\<lambda>s. (case result of Some v \<Rightarrow> v));
        modify (\<lambda>s. (new_state));
        byte_mask \<leftarrow> gets (\<lambda>s. (ldst_byte_mask instr address));
        data0 \<leftarrow> gets (\<lambda>s. (0b11111111111111111111111111111111::word32));
        result0 \<leftarrow> gets (\<lambda>s. (memory_write asi address byte_mask data0 s));  
        modify (\<lambda>s. (pb_block_ldst_byte_mod address False s));
        if result0 = None then
        do
          raise_trap data_access_exception;
          return ()
        od
        else
        do
          new_state1 \<leftarrow> gets (\<lambda>s. (case result0 of Some v \<Rightarrow> v));
          modify (\<lambda>s. (new_state1));
          word0 \<leftarrow> gets (\<lambda>s. (ldst_word0 instr data_word address));
          if rd \<noteq> 0 then
          do
            write_reg word0 curr_win rd;
            return ()
          od
          else 
            return ()
        od
      od
    od
  od"

text \<open>Operational semantics for atomic load-store.\<close>
definition load_store_instr :: "instruction \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "load_store_instr instr \<equiv>
  let instr_name = fst instr;
      op_list = snd instr;
      flagi = get_operand_flag (op_list!0);
      rd = if instr_name \<in> {load_store_type LDSTUBA} then \<comment>\<open> rd is member 4 \<close>
            get_operand_w5 (op_list!4)
           else \<comment>\<open> rd is member 3\<close>      
            get_operand_w5 (op_list!3)
  in
  do
    psr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PSR s));
    s_val \<leftarrow> gets (\<lambda>s. (get_S psr_val));
    if instr_name \<in> {load_store_type LDSTUBA} \<and> s_val = 0 then 
      do
        raise_trap privileged_instruction;
        return ()
      od
    else if instr_name \<in> {load_store_type LDSTUBA} \<and> flagi = 1 then
      do
        raise_trap illegal_instruction;
        return ()
      od
    else
      load_store_sub1 instr rd s_val
  od"

definition swap_sub1 :: "instruction \<Rightarrow> word5 \<Rightarrow> word1 \<Rightarrow>
  ('a::len0,unit) sparc_state_monad"
where "swap_sub1 instr rd s_val \<equiv>
  do
    curr_win \<leftarrow> get_curr_win();
    address \<leftarrow> gets (\<lambda>s. (get_addr (snd instr) s));
    asi \<leftarrow> gets (\<lambda>s. (ldst_asi instr s_val));    
    temp \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rd s));
    \<comment>\<open> wait for locks to be lifted. \<close>
    \<comment>\<open> an implementation actually need only block when another LDSTUB or SWAP
      is pending on the same byte in memory as the one addressed by this LDSTUB\<close>
    \<comment>\<open> Should wait when block_type = 1 \<or> block_word = 1 \<close>
    \<comment>\<open> until another processes write both to be 0. \<close>
    \<comment>\<open> We implement this as setting pc as npc when the instruction 
      is blocked. This way, in the next iteration, we will still execution
      the current instruction. \<close>
    block_byte \<leftarrow> gets (\<lambda>s. (pb_block_ldst_byte_val address s));
    block_word \<leftarrow> gets (\<lambda>s. (pb_block_ldst_word_val address s));
    if block_byte \<or> block_word then 
    do
      pc_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PC s));
      write_cpu pc_val nPC;
      return ()
    od  
    else 
    do  
      modify (\<lambda>s. (pb_block_ldst_word_mod address True s));
      (result,new_state) \<leftarrow> gets (\<lambda>s. (memory_read asi address s));
      if result = None then
      do
        raise_trap data_access_exception;
        return ()
      od
      else
      do
        word \<leftarrow> gets (\<lambda>s. (case result of Some v \<Rightarrow> v));
        modify (\<lambda>s. (new_state));
        byte_mask \<leftarrow> gets (\<lambda>s. (0b1111::word4));
        result0 \<leftarrow> gets (\<lambda>s. (memory_write asi address byte_mask temp s)); 
        modify (\<lambda>s. (pb_block_ldst_word_mod address False s));
        if result0 = None then
        do
          raise_trap data_access_exception;
          return ()
        od
        else
        do
          new_state1 \<leftarrow> gets (\<lambda>s. (case result0 of Some v \<Rightarrow> v));
          modify (\<lambda>s. (new_state1));
          if rd \<noteq> 0 then
          do
            write_reg word curr_win rd;
            return ()
          od
          else 
            return ()
        od
      od
    od
  od"

text \<open>Operational semantics for swap.\<close>
definition swap_instr :: "instruction \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "swap_instr instr \<equiv>
  let instr_name = fst instr;
      op_list = snd instr;
      flagi = get_operand_flag (op_list!0);
      rd = if instr_name \<in> {load_store_type SWAPA} then \<comment>\<open> rd is member 4 \<close>
            get_operand_w5 (op_list!4)
           else \<comment>\<open> rd is member 3\<close>      
            get_operand_w5 (op_list!3)
  in
  do
    psr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PSR s));
    s_val \<leftarrow> gets (\<lambda>s. (get_S psr_val));
    if instr_name \<in> {load_store_type SWAPA} \<and> s_val = 0 then 
      do
        raise_trap privileged_instruction;
        return ()
      od
    else if instr_name \<in> {load_store_type SWAPA} \<and> flagi = 1 then
      do
        raise_trap illegal_instruction;
        return ()
      od
    else
      swap_sub1 instr rd s_val
  od"
  
text \<open>The following three definitions are for the CASA and CASXA instructions 
from SPARCv9. Some LEON3 processors support them, some don't. There are no
documentations of their operational semantics. The implementation below is based on
my understanding of the SPARCv9 instruction definition 
(which is just a very brief explanation in English)
on page 176 of the SPARCv9 manual
and the two webpages:
https://gcc.gnu.org/ml/gcc/2014-04/msg00241.html
http://lists.llvm.org/pipermail/llvm-commits/Week-of-Mon-20160516/356670.html
\<close>  
  
definition comp_swap_sub2 :: "virtua_address \<Rightarrow> asi_type \<Rightarrow> word5 \<Rightarrow> word5 \<Rightarrow>
  ('a::len0) window_size \<Rightarrow> word32 \<Rightarrow> ('a,unit) sparc_state_monad"
where "comp_swap_sub2 address asi rs2 rd curr_win word0 \<equiv>
  do        
    (result1,new_state1) \<leftarrow> gets (\<lambda>s. (memory_read asi (address + 4) s));
    if result1 = None then
    do
      raise_trap data_access_exception;
      return ()
    od
    else
    do
      word1 \<leftarrow> gets (\<lambda>s. (case result1 of Some v \<Rightarrow> v));
      modify (\<lambda>s. (new_state1));
      rs2_val0 \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win (bitAND rs2 0b11110) s));
      rs2_val1 \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win (bitOR rs2 0b00001) s));
      rd_val0 \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win (bitAND rd 0b11110) s));
      rd_val1 \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win (bitOR rd 0b00001) s));
      if word0 = rs2_val0 \<and> word1 = rs2_val1 then \<comment>\<open> swap the values in address and rd \<close>
      do
        byte_mask \<leftarrow> gets (\<lambda>s. (0b1111::word4));
        result0 \<leftarrow> gets (\<lambda>s. (memory_write asi address byte_mask rd_val0 s));        
        if result0 = None then 
        do
          raise_trap data_access_exception;
          return ()
        od
        else 
        do
          new_state0 \<leftarrow> gets (\<lambda>s. (case result0 of Some v \<Rightarrow> v));
          modify (\<lambda>s. (new_state0));
          result1 \<leftarrow> gets (\<lambda>s. (memory_write asi (address + 4) byte_mask rd_val1 s));
          if result1 = None then 
          do
            raise_trap data_access_exception;
            return ()
          od
          else 
          do
            new_state1 \<leftarrow> gets (\<lambda>s. (case result1 of Some v \<Rightarrow> v));
            modify (\<lambda>s. (new_state1));
            write_reg word1 curr_win (bitOR rd 0b00001);
            if rd \<noteq> 0 then
            do
              write_reg word0 curr_win (bitAND rd 0b11110);
              return ()
            od
            else return ()
          od
        od
      od  
      else \<comment>\<open> only write the values in address to rd \<close>
      do
        write_reg word1 curr_win (bitOR rd 0b00001);
        if rd \<noteq> 0 then
        do
          write_reg word0 curr_win (bitAND rd 0b11110);
          return ()
        od
        else return ()
      od                                        
    od
  od"  
  
definition comp_swap_sub1 :: "instruction \<Rightarrow> word5 \<Rightarrow> word5 \<Rightarrow> word5 \<Rightarrow> word1 \<Rightarrow> word8 \<Rightarrow> 
  ('a::len0,unit) sparc_state_monad"
  where "comp_swap_sub1 instr rs1 rs2 rd s_val asi \<equiv>
  do
    curr_win \<leftarrow> get_curr_win();
    address \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rs1 s));    
    if ((fst instr) = load_store_type CASXA \<and> ((ucast address)::word3) \<noteq> 0) 
         \<or> ((fst instr) = load_store_type CASA \<and> ((ucast address)::word2) \<noteq> 0)
    then
    do
      raise_trap mem_address_not_aligned;
      return ()
    od
    else
    do      
      \<comment>\<open> SPARCv9 manual says CASA and CASXA don't involve memory barrier semantics. \<close>
      (result,new_state) \<leftarrow> gets (\<lambda>s. (memory_read asi address s));
      if result = None then
      do
        raise_trap data_access_exception;
        return ()
      od
      else
      do
        word \<leftarrow> gets (\<lambda>s. (case result of Some v \<Rightarrow> v));
        modify (\<lambda>s. (new_state));
        rs2_val \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rs2 s));
        rd_val \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rd s)); 
        if (fst instr) = load_store_type CASA then
          if word = rs2_val then \<comment>\<open> swap the value in memory address and rd \<close>
          do
            byte_mask \<leftarrow> gets (\<lambda>s. (0b1111::word4));
            result0 \<leftarrow> gets (\<lambda>s. (memory_write asi address byte_mask rd_val s));
            if result0 = None then
            do
              raise_trap data_access_exception;
              return ()
            od
            else
            do
              new_state1 \<leftarrow> gets (\<lambda>s. (case result0 of Some v \<Rightarrow> v));
              modify (\<lambda>s. (new_state1));
              if rd \<noteq> 0 then 
              do
                write_reg word curr_win rd;
                return ()
              od
              else 
                return ()
            od
          od
          else \<comment>\<open> only write the value in memory address to rd \<close>
            if rd \<noteq> 0 then 
            do
              write_reg word curr_win rd;
              return ()
            od
            else 
              return () 
        else \<comment>\<open> CASXA \<close>
          comp_swap_sub2 address asi rs2 rd curr_win word 
      od
    od
  od"  
  
text \<open>Operational semantics for Compare and Swap.\<close>
definition comp_swap_instr :: "instruction \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "comp_swap_instr instr \<equiv>
  let instr_name = fst instr;
      op_list = snd instr;
      flagi = get_operand_flag (op_list!0);
      rs1 = get_operand_w5 ((snd instr)!1);
      rs2 = get_operand_w5 ((snd instr)!2);
      rd = get_operand_w5 (op_list!4)           
  in
  do
    psr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PSR s));
    s_val \<leftarrow> gets (\<lambda>s. (get_S psr_val));
    asi \<leftarrow> gets (\<lambda>s. (ldst_asi instr s_val)); 
    if asi \<noteq> 10 \<and> s_val = 0 then \<comment>\<open> We require that if the instruction is executed in user mode, the ASI must be 10/0xA (user data). \<close>
      do
        raise_trap privileged_instruction;
        return ()
      od
    else if flagi = 1 then \<comment>\<open> SPARCv9 uses ASI register when i = 1. There are no ASI registers 
    for SPARCv8 processors, so we forbid this case. \<close>
      do
        raise_trap illegal_instruction;
        return ()
      od
    else
      comp_swap_sub1 instr rs1 rs2 rd s_val asi
  od"  

definition bit2_zero :: "word2 \<Rightarrow> word1"
where "bit2_zero w2 \<equiv> if w2 \<noteq> 0 then 1 else 0"

text \<open>Operational semantics for tagged add instructions.\<close>
definition tadd_instr :: "instruction \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "tadd_instr instr \<equiv>
  let instr_name = fst instr;
      op_list = snd instr;
      rs1 = get_operand_w5 (op_list!1);
      rd = get_operand_w5 (op_list!3)
  in
  do
    operand2 \<leftarrow> gets (\<lambda>s. (get_operand2 op_list s));
    curr_win \<leftarrow> get_curr_win();
    rs1_val \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rs1 s));
    psr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PSR s));
    c_val \<leftarrow> gets (\<lambda>s. (get_icc_C psr_val));
    result \<leftarrow> gets (\<lambda>s. (rs1_val + operand2));
    result_31 \<leftarrow> gets (\<lambda>s. ((ucast (result >> 31))::word1));
    rs1_val_31 \<leftarrow> gets (\<lambda>s. ((ucast (rs1_val >> 31))::word1));
    operand2_31 \<leftarrow> gets (\<lambda>s. ((ucast (operand2 >> 31))::word1));
    rs1_val_2 \<leftarrow> gets (\<lambda>s. (bit2_zero ((ucast rs1_val)::word2)));
    operand2_2 \<leftarrow> gets (\<lambda>s. (bit2_zero ((ucast operand2)::word2)));
    temp_V \<leftarrow> gets (\<lambda>s. (bitOR (bitOR (bitAND rs1_val_31 
                                              (bitAND operand2_31 
                                                      (bitNOT result_31))) 
                                      (bitAND (bitNOT rs1_val_31) 
                                              (bitAND (bitNOT operand2_31) 
                                                      result_31)))
                               (bitOR rs1_val_2 operand2_2)));
    if instr_name = arith_type TADDccTV \<and> temp_V = 1 then 
    do
      raise_trap tag_overflow;
      return ()
    od
    else 
    do
      rd_val \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rd s));
      new_rd_val \<leftarrow> gets (\<lambda>s. (if rd \<noteq> 0 then result else rd_val));
      write_reg new_rd_val curr_win rd;      
      new_n_val \<leftarrow> gets (\<lambda>s. (result_31));
      new_z_val \<leftarrow> gets (\<lambda>s. (if result = 0 then 1::word1 else 0::word1));
      new_v_val \<leftarrow> gets (\<lambda>s. temp_V);
      new_c_val \<leftarrow> gets (\<lambda>s. (bitOR (bitAND rs1_val_31 
                                              operand2_31) 
                                      (bitAND (bitNOT result_31) 
                                              (bitOR rs1_val_31 
                                                     operand2_31))));
      new_psr_val \<leftarrow> gets (\<lambda>s. (update_PSR_icc new_n_val 
                                                 new_z_val 
                                                 new_v_val 
                                                 new_c_val psr_val));
      write_cpu new_psr_val PSR;
      rd_val \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rd s));
      new_rd_val \<leftarrow> gets (\<lambda>s. (if rd \<noteq> 0 then result else rd_val));
      write_reg new_rd_val curr_win rd;
      return ()
    od
  od"

text \<open>Operational semantics for tagged add instructions.\<close>
definition tsub_instr :: "instruction \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "tsub_instr instr \<equiv>
  let instr_name = fst instr;
      op_list = snd instr;
      rs1 = get_operand_w5 (op_list!1);
      rd = get_operand_w5 (op_list!3)
  in
  do
    operand2 \<leftarrow> gets (\<lambda>s. (get_operand2 op_list s));
    curr_win \<leftarrow> get_curr_win();
    rs1_val \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rs1 s));
    psr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PSR s));
    c_val \<leftarrow> gets (\<lambda>s. (get_icc_C psr_val));
    result \<leftarrow> gets (\<lambda>s. (rs1_val - operand2));
    result_31 \<leftarrow> gets (\<lambda>s. ((ucast (result >> 31))::word1));
    rs1_val_31 \<leftarrow> gets (\<lambda>s. ((ucast (rs1_val >> 31))::word1));
    operand2_31 \<leftarrow> gets (\<lambda>s. ((ucast (operand2 >> 31))::word1));
    rs1_val_2 \<leftarrow> gets (\<lambda>s. (bit2_zero ((ucast rs1_val)::word2)));
    operand2_2 \<leftarrow> gets (\<lambda>s. (bit2_zero ((ucast operand2)::word2)));
    temp_V \<leftarrow> gets (\<lambda>s. (bitOR (bitOR (bitAND rs1_val_31 
                                              (bitAND operand2_31 
                                                      (bitNOT result_31))) 
                                      (bitAND (bitNOT rs1_val_31) 
                                              (bitAND (bitNOT operand2_31) 
                                                      result_31)))
                               (bitOR rs1_val_2 operand2_2)));
    if instr_name = arith_type TSUBccTV \<and> temp_V = 1 then 
    do
      raise_trap tag_overflow;
      return ()
    od
    else 
    do
      rd_val \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rd s));
      new_rd_val \<leftarrow> gets (\<lambda>s. (if rd \<noteq> 0 then result else rd_val));
      write_reg new_rd_val curr_win rd;      
      new_n_val \<leftarrow> gets (\<lambda>s. (result_31));
      new_z_val \<leftarrow> gets (\<lambda>s. (if result = 0 then 1::word1 else 0::word1));
      new_v_val \<leftarrow> gets (\<lambda>s. temp_V);
      new_c_val \<leftarrow> gets (\<lambda>s. (bitOR (bitAND rs1_val_31 
                                              operand2_31) 
                                      (bitAND (bitNOT result_31) 
                                              (bitOR rs1_val_31 
                                                     operand2_31))));
      new_psr_val \<leftarrow> gets (\<lambda>s. (update_PSR_icc new_n_val 
                                                 new_z_val 
                                                 new_v_val 
                                                 new_c_val psr_val));
      write_cpu new_psr_val PSR;
      rd_val \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rd s));
      new_rd_val \<leftarrow> gets (\<lambda>s. (if rd \<noteq> 0 then result else rd_val));
      write_reg new_rd_val curr_win rd;
      return ()
    od
  od"

definition muls_op2 :: "inst_operand list \<Rightarrow> ('a::len0) sparc_state \<Rightarrow> word32"
where "muls_op2 op_list s \<equiv>
  let y_val = cpu_reg_val Y s in
  if ((ucast y_val)::word1) = 0 then 0
  else get_operand2 op_list s
"

text \<open>Operational semantics for multiply step instruction.\<close>
definition muls_instr :: "instruction \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "muls_instr instr \<equiv>
  let instr_name = fst instr;
      op_list = snd instr;
      rs1 = get_operand_w5 (op_list!1);
      rd = get_operand_w5 (op_list!3)
  in
  do
    curr_win \<leftarrow> get_curr_win();
    rs1_val \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rs1 s));
    psr_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PSR s));
    n_val \<leftarrow> gets (\<lambda>s. (get_icc_N psr_val));
    v_val \<leftarrow> gets (\<lambda>s. (get_icc_V psr_val));
    c_val \<leftarrow> gets (\<lambda>s. (get_icc_C psr_val));
    y_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val Y s));
    operand1 \<leftarrow> gets (\<lambda>s. (word_cat (bitXOR n_val v_val) 
                                    ((ucast (rs1_val >> 1))::word31)));
    operand2 \<leftarrow> gets (\<lambda>s. (muls_op2 op_list s));    
    result \<leftarrow> gets (\<lambda>s. (operand1 + operand2));
    new_y_val \<leftarrow> gets (\<lambda>s. (word_cat ((ucast rs1_val)::word1) ((ucast (y_val >> 1))::word31)));
    write_cpu new_y_val Y;
    rd_val \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rd s));
    new_rd_val \<leftarrow> gets (\<lambda>s. (if rd \<noteq> 0 then result else rd_val));
    write_reg new_rd_val curr_win rd;
    result_31 \<leftarrow> gets (\<lambda>s. ((ucast (result >> 31))::word1));
    operand1_31 \<leftarrow> gets (\<lambda>s. ((ucast (operand1 >> 31))::word1));
    operand2_31 \<leftarrow> gets (\<lambda>s. ((ucast (operand2 >> 31))::word1));
    new_n_val \<leftarrow> gets (\<lambda>s. (result_31));
    new_z_val \<leftarrow> gets (\<lambda>s. (if result = 0 then 1::word1 else 0::word1));
    new_v_val \<leftarrow> gets (\<lambda>s. (bitOR (bitAND operand1_31 
                                  (bitAND operand2_31 
                                     (bitNOT result_31))) 
                                  (bitAND (bitNOT operand1_31) 
                                     (bitAND (bitNOT operand2_31) 
                                             result_31))));
    new_c_val \<leftarrow> gets (\<lambda>s. (bitOR (bitAND operand1_31 
                                          operand2_31) 
                                  (bitAND (bitNOT result_31) 
                                          (bitOR operand1_31 
                                                 operand2_31))));
    new_psr_val \<leftarrow> gets (\<lambda>s. (update_PSR_icc new_n_val 
                                             new_z_val 
                                             new_v_val 
                                             new_c_val psr_val));
    write_cpu new_psr_val PSR;
    return ()
  od"

text\<open>Evaluate icc based on the bits N, Z, V, C in PSR 
       and the type of ticc instruction. 
       See Sparcv8 manual Page 182.\<close>
definition trap_eval_icc::"sparc_operation \<Rightarrow> word1 \<Rightarrow> word1 \<Rightarrow> word1 \<Rightarrow> word1 \<Rightarrow> int"
where "trap_eval_icc instr_name n_val z_val v_val c_val \<equiv>
    if instr_name = ticc_type TNE then
      if z_val = 0 then 1 else 0
    else if instr_name = ticc_type TE then 
      if z_val = 1 then 1 else 0
    else if instr_name = ticc_type TG then
      if (bitOR z_val (n_val XOR v_val)) = 0 then 1 else 0
    else if instr_name = ticc_type TLE then
      if (bitOR z_val (n_val XOR v_val)) = 1 then 1 else 0
    else if instr_name = ticc_type TGE then
      if (n_val XOR v_val) = 0 then 1 else 0
    else if instr_name = ticc_type TL then
      if (n_val XOR v_val) = 1 then 1 else 0
    else if instr_name = ticc_type TGU then
      if (c_val = 0 \<and> z_val = 0) then 1 else 0
    else if instr_name = ticc_type TLEU then
      if (c_val = 1 \<or> z_val = 1) then 1 else 0
    else if instr_name = ticc_type TCC then
      if c_val = 0 then 1 else 0
    else if instr_name = ticc_type TCS then
      if c_val = 1 then 1 else 0
    else if instr_name = ticc_type TPOS then
      if n_val = 0 then 1 else 0
    else if instr_name = ticc_type TNEG then
      if n_val = 1 then 1 else 0
    else if instr_name = ticc_type TVC then
      if v_val = 0 then 1 else 0
    else if instr_name = ticc_type TVS then
      if v_val = 1 then 1 else 0
    else if instr_name = ticc_type TA then 1
    else if instr_name = ticc_type TN then 0    
    else -1
"

text \<open>Get operand2 for ticc based on the flag i, rs1, rs2, and trap\_imm7. 
        If i = 0 then operand2 = r[rs2],
        else operand2 = sign\_ext7(trap\_imm7). 
        op\_list should be [i,rs1,rs2] or [i,rs1,trap\_imm7].\<close>
definition get_trap_op2::"inst_operand list \<Rightarrow> ('a::len0) sparc_state
  \<Rightarrow> virtua_address"
where "get_trap_op2 op_list s \<equiv>
  let flagi = get_operand_flag (op_list!0);
      curr_win = ucast (get_CWP (cpu_reg_val PSR s))
  in
  if flagi = 0 then
    let rs2 = get_operand_w5 (op_list!2);
        rs2_val = user_reg_val curr_win rs2 s
    in rs2_val
  else
    let ext_simm7 = sign_ext7 (get_operand_imm7 (op_list!2)) in
    ext_simm7
"

text \<open>Operational semantics for Ticc insturctions.\<close>
definition ticc_instr::"instruction \<Rightarrow> 
  ('a::len0,unit) sparc_state_monad"
where "ticc_instr instr \<equiv>
  let instr_name = fst instr;
      op_list = snd instr;
      rs1 = get_operand_w5 (op_list!1)
  in
  do
    n_val \<leftarrow> gets (\<lambda>s. get_icc_N ((cpu_reg s) PSR));
    z_val \<leftarrow> gets (\<lambda>s. get_icc_Z ((cpu_reg s) PSR));
    v_val \<leftarrow> gets (\<lambda>s. get_icc_V ((cpu_reg s) PSR));
    c_val \<leftarrow> gets (\<lambda>s. get_icc_C ((cpu_reg s) PSR));
    icc_val \<leftarrow> gets(\<lambda>s. (trap_eval_icc instr_name n_val z_val v_val c_val));
    curr_win \<leftarrow> get_curr_win();
    rs1_val \<leftarrow> gets (\<lambda>s. (user_reg_val curr_win rs1 s));
    trap_number \<leftarrow> gets (\<lambda>s. (rs1_val + (get_trap_op2 op_list s)));
    npc_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val nPC s));
    pc_val \<leftarrow> gets (\<lambda>s. (cpu_reg_val PC s));  
    if icc_val = 1 then 
      do
        raise_trap trap_instruction;
        trap_number7 \<leftarrow> gets (\<lambda>s. ((ucast trap_number)::word7));
        modify (\<lambda>s. (ticc_trap_type_mod trap_number7 s)); 
        return ()
      od
    else \<comment>\<open> icc_val = 0 \<close>
      do
        write_cpu npc_val PC;
        write_cpu (npc_val + 4) nPC;
        return ()
      od
  od"

text \<open>Operational semantics for store barrier.\<close>
definition store_barrier_instr::"instruction \<Rightarrow> ('a::len0,unit) sparc_state_monad"
where "store_barrier_instr instr \<equiv>
  do
    modify (\<lambda>s. (store_barrier_pending_mod True s));
    return ()
  od"

end