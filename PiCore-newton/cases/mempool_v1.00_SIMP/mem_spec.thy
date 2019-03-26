(*
Created by Yongwang Zhao (zhaoyw@buaa.edu.cn)
School of Computer Science & Engineering, Beihang University, China
*)

theory mem_spec
imports Main Heap "PiCore-SIMP.picore_SIMP_lemma" List_aux (*aux_lemma*)
begin

section \<open>data types and state\<close>

typedecl Thread

typedef mempool_ref = ref by (simp add: ref_def)

text\<open> we define memory address as nat \<close>
type_synonym mem_ref = nat

abbreviation "NULL \<equiv> 0 :: nat"

text\<open> we have a thread scheduler, thread has 3 types. BLOCKED means a thread is waiting for memory and is in wait queue \<close>
datatype Thread_State_Type = READY | RUNNING | BLOCKED

text\<open>
a memory block: a ref to a memor pool, a level index and a block index in this level, a start address ``data''. 
max number of levels is n\_level of a memory pool. So @level should be < n\_levels. 
The number of blocks at level 0 is n\_max. 
the max number of blocks at level n is $n\_max * 4 ^ n$. the block index should less then this number.
\<close>
record Mem_block = pool :: mempool_ref
                   level :: nat
                   block :: nat (* block id *)
                   data :: mem_ref
        
text\<open>
BlockState defines the bit info in bitmap. We uses different types, while not 0 or 1 in this design.
Then the blockstate could be implemented as 0 or 1, with additional information. 

basic states of memory block are ALLOCATED, FREE, DIVIDED and NOEXIST.
The levels of bitmap is actually a quad-tree of BlockState. 
ALLOCATED: the block is allocated to a thread
FREE: the block is free
DIVIDED: the block is divided, which means is was splited to 4 subblocks
NOEXIST: the block is not exist 

ALLOCACTED and FREE blocks are the leaf blocks of the quad-tree. 
DIVIDED blocks are inner nodes of the quad-tree.
Otherwise is NOEXIST.

we also introduce FREEING and ALLOCATING state to avoid a case that a FREEING block may be allocated by other threads
and a ALLOCATING block may be freed by other threads. In OS implementation, the allocating/freeing block is 
an inner block of alloc/free services, and other threads will not manipulate them.  
they are used to indicate state of the block which are going to be merged during freeing a block,
and the block which is going to be split during allocating a block. 

we may remove FREEING/ALLOCATING state later by revising alloc and free syscalls to avoid allocate or free blocks 
in freeing\_node and allocating\_node. 
\<close>
datatype BlockState = ALLOCATED | FREE | DIVIDED | NOEXIST | FREEING | ALLOCATING
(*the FREEING state means that the block is being freed (i.e. during mem_pool_free)
such that other mem_pool_free can not free the same block. Otherwise, error happens in the source code *)

text\<open>data stucture at each level, a bitmap and a free block list\<close>
record Mem_pool_lvl = (* bits :: "bool list" *) (* True: free, False: allocated*)
                      bits :: "BlockState list"
                      free_list :: "mem_ref list" 

text\<open>
a memory pool is actually a forest of @n\_max numbers of blocks with size of @max\_sz. 
A block may be split to 4 sub-blocks and so on, at most for @n\_levels times. Thus, each block may be split as a quad-tree.
a memory pool maintains a big memory block, where @buf is the start address of the memory block.
The size of a memory pool is @n\_max * @max\_sz. 
@max\_sz has a constraint. a small block at last level (level index is @n\_levels - 1) should be aligned by 4 bits,
i.e. the size of block at last level should be 4*n (n > 0). Here, we dont demand $4^n$, which is a special case of 4*n. 
Thus, @max\_sz should be $4*n*4^n\_levels$. 

@levels maintain the information at each level including a bitmap and a free block list.
@wait\_q is a list of threads, which is blocked on this memory pool. 
\<close>
record Mem_pool = buf :: mem_ref (* head address of the mem pool *)
                  max_sz :: nat (* the size of level 0 blocks *)
                  n_max :: nat (* the number of level 0 blocks *)
                  n_levels :: nat (* the max number of levels of blocks *)
                  (*max_inline_level :: nat *)
                  levels :: "Mem_pool_lvl list" 
                  wait_q :: "Thread list"

text\<open>
The state of memory management consists of thread state, memory pools, and local variables of each thread.
In monocore OSs, there is only one currently executing thread @cur, where None means the scheduler has not choose a thread.
@tick save a time for the system.
@mem\_pools maintains the refs of all memory pools.
@mem\_pool\_info shows the detailed information of each memory pool by its ref.
we assume that all memory pools are shared by all threads. This is the most relaxed case. 
The case that some memory pool is only shared by a set of thread is just a special case. 
Other fields are local vars of each thread used in alloc/free syscalls.

for each thread, we use freeing\_node to maintain the freeing node in free syscall. 
when free a block, we set it to FREEING, and check if its other 3 partner blocks are also free. 
If so, we set the 4 blocks to NOEXIST and set their parent block to FREEING, and so on. 
until that other 3 partner blocks are not all free, then set the FREEING block to FREE. 
This design avoids the FREEING node is allocated by other threads.

we use allocating\_node to maintain the allocating node in alloc syscall. 
when alloc a block, we find a free block at the nearest upper level, and set it to ALLOCATING.
if size of the block is too big, we split it into 4 child blocks. 
We set the first child block to ALLOCATING and other 3 blocks to FREE, and so on. 
until that the size of block is suitable, then set the ALLOCATING block to ALLOCATED.
This design avoids the ALLOCATING node is freed by other threads.
\<close>
record State = 
  (* threads and info *)
  cur :: "Thread option"
  tick :: nat
  thd_state :: "Thread \<Rightarrow> Thread_State_Type"
  
  (* all mem pools *)
  mem_pools :: "mempool_ref set"

  (*  k_mem_pool  *)
  mem_pool_info :: "mempool_ref \<Rightarrow> Mem_pool"

  (* local variables of threads *)
  i :: "Thread \<Rightarrow> nat"
  j :: "Thread \<Rightarrow> nat"
  ret :: "Thread \<Rightarrow> int"
  endt :: "Thread \<Rightarrow> nat"
  rf :: "Thread \<Rightarrow> bool"
  tmout :: "Thread \<Rightarrow> int"
  lsizes :: "Thread \<Rightarrow> nat list"
  alloc_l :: "Thread \<Rightarrow> int"
  free_l :: "Thread \<Rightarrow> int"
  from_l :: "Thread \<Rightarrow> int"
  blk :: "Thread \<Rightarrow> mem_ref"
  nodev :: "Thread \<Rightarrow> mem_ref"
  bn :: "Thread \<Rightarrow> nat"
  lbn :: "Thread \<Rightarrow> nat"
  lsz :: "Thread \<Rightarrow> nat"
  block2 :: "Thread \<Rightarrow> mem_ref"
  free_block_r :: "Thread \<Rightarrow> bool"
  alloc_lsize_r :: "Thread \<Rightarrow> bool"
  lvl :: "Thread \<Rightarrow> nat"
  bb :: "Thread \<Rightarrow> nat"
  block_pt :: "Thread \<Rightarrow> mem_ref"
  th :: "Thread \<Rightarrow> Thread"
  need_resched :: "Thread \<Rightarrow> bool"
  mempoolalloc_ret :: "Thread \<Rightarrow> Mem_block option"

  (* aux variables for RG *)
  freeing_node :: "Thread \<Rightarrow> Mem_block option"
  allocating_node :: "Thread \<Rightarrow> Mem_block option"


section \<open>specification of events\<close>

subsection \<open>data types\<close>

text\<open>
Since Zephyr uses fine-grained locks for shared memory pools, 
interleaving among scheduling, syscalls (alloc, free), and clock tick are allowed. 
Thus, we use 3 event systems to model scheduling, syscalls from threads, and clock tick. 
Then the whole system is the parallel composition of the three event systems. 
Actually, we have 1 scheduler, 1 timer, and n threads. 
\<close>
datatype Core = \<S> | \<T> Thread | Timer

text\<open>labels for different events\<close>
datatype EL = ScheduleE | TickE | Mem_pool_allocE | Mem_pool_freeE | Mem_pool_defineE

text\<open>data types for event parameters\<close>
datatype Parameter = Thread Thread | MPRef mempool_ref | MRef mem_ref | Block Mem_block | Natural nat | Integer int

type_synonym EventLabel = "EL \<times> (Parameter list \<times> Core)" 

definition get_evt_label :: "EL \<Rightarrow> Parameter list \<Rightarrow> Core \<Rightarrow> EventLabel" ("_ _ \<Rrightarrow> _" [30,30,30] 20)
  where "get_evt_label el ps k \<equiv> (el,(ps,k))"

text\<open>
define the waiting mode for alloc. 
FOREVER means that if allocating fails, the thread will wait forever until allocating succeed. 
NOWAIT means that if allocating fails, alloc syscall return error immediately. 
otherwise n > 0, means the thread will wait for a timeout n. 
\<close>
abbreviation "FOREVER \<equiv> (-1)::int"
abbreviation "NOWAIT \<equiv> 0::int"

text\<open>
return CODE for alloc and free syscalls.
free syscall always succeed, so it returns OK. 
alloc syscall may succeed (OK), timeout (ETIMEOUT), fails(ENOMEM), fails due to request too large size (ESIZEERR).

EAGAIN is an inner flag of alloc syscall. After it finds an available block for request, the block may be allocated immediately
by other threads. In such a case, alloc will provide EAGAIN and try to allocate again. 

We introduce ESIZEERR for Zephyr to avoid a dead loop. 
We introduce ETIMEOUT for Zephyr for robustness.
\<close>
abbreviation "EAGAIN \<equiv> (-2)::int"
abbreviation "ENOMEM \<equiv> (-3)::int"
abbreviation "ESIZEERR \<equiv> (-4)::int"
abbreviation "OK \<equiv> 0 :: int"
abbreviation "ETIMEOUT \<equiv> (-1) :: int"

text\<open>
due to fine-grained lock used by Zephyr, we use a command for each atomic statement in free/alloc syscalls.
the statements of syscalls from a thread $t$ can only be executed when $t$ is the currently executing thread by the scheduler.
We use the AWAIT statement to represent this semantics.
\<close>
definition stm :: "Thread \<Rightarrow> State com \<Rightarrow> State com" ("_ \<^enum> _" [0,0] 21)
where "stm t p = AWAIT \<acute>cur = Some t THEN p END"

subsection \<open>aux definitions for events\<close>

definition ALIGN4 :: "nat \<Rightarrow> nat"
where "ALIGN4 n \<equiv> ((n + 3) div 4) * 4"

lemma align40: "n mod 4 = 0 \<Longrightarrow> ALIGN4 n = n"
  unfolding ALIGN4_def by auto

lemma align41: "n mod 4 = 1 \<Longrightarrow> ALIGN4 n = n + 3"
  unfolding ALIGN4_def
proof -
  assume "n mod 4 = 1"
  then have "(n + 3) mod 4 = 0"
    by presburger
  then show "(n + 3) div 4 * 4 = n + 3"
    by fastforce
qed 

lemma align42: "n mod 4 = 2 \<Longrightarrow> ALIGN4 n = n + 2"
  unfolding ALIGN4_def 
proof -
  assume "n mod 4 = 2"
  then have "(n + 2) mod 4 = 0"
    using mod_add_left_eq by presburger
  then show "(n + 3) div 4 * 4 = n + 2"
    by fastforce
qed 

lemma align43: "n mod 4 = 3 \<Longrightarrow> ALIGN4 n = n + 1"
  unfolding ALIGN4_def 
proof -
  assume "n mod 4 = 3"
  then have "(n + 1) mod 4 = 0"
    using mod_add_left_eq by presburger
  then show "(n + 3) div 4 * 4 = n + 1"
    by fastforce
qed 

lemma align_mod0: "ALIGN4 n mod 4 = 0"
  unfolding ALIGN4_def by simp

lemma align4_gt: "ALIGN4 n \<ge> n \<and> ALIGN4 n \<le> n + 3"
  apply(case_tac "n mod 4 = 0")
    using align40 apply simp
  apply(case_tac "n mod 4 = 1")
    using align41 apply simp
  apply(case_tac "n mod 4 = 2")
    using align42 apply simp
  apply(case_tac "n mod 4 = 3")
    using align43 apply simp
  by auto

lemma align2_eq_align: "ALIGN4 (ALIGN4 n) = ALIGN4 n"
  unfolding ALIGN4_def by auto

text\<open>
Zephyr uses two events: reschedule for free and swap for alloc for context switch

\<close>
definition reschedule :: "State com"
where "reschedule \<equiv> 
  \<acute>thd_state := \<acute>thd_state(the \<acute>cur := READY);;
  \<acute>cur := Some (SOME t. \<acute>thd_state t = READY);;
  \<acute>thd_state := \<acute>thd_state(the \<acute>cur := RUNNING)"

definition swap :: "State com"
where "swap \<equiv> 
  IF (\<exists>t. \<acute>thd_state t = READY) THEN
    \<acute>cur := Some (SOME t. \<acute>thd_state t = READY);;
    \<acute>thd_state := \<acute>thd_state(the \<acute>cur := RUNNING)
  ELSE
    \<acute>cur := None
  FI"

definition block_num :: "Mem_pool \<Rightarrow> mem_ref \<Rightarrow> nat \<Rightarrow> nat"
where "block_num p bl sz \<equiv> (bl - (buf p)) div sz"

definition clear_free_bit :: "(mempool_ref \<Rightarrow> Mem_pool) \<Rightarrow> mempool_ref \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (mempool_ref \<Rightarrow> Mem_pool)"
where "clear_free_bit mp_info p l b \<equiv> 
        mp_info (p := (mp_info p) \<lparr>levels := (levels (mp_info p))
                [l := ((levels (mp_info p)) ! l) \<lparr>bits := (bits ((levels (mp_info p)) ! l)) [b := ALLOCATED]\<rparr>] \<rparr>)"

definition set_bit :: "(mempool_ref \<Rightarrow> Mem_pool) \<Rightarrow> mempool_ref \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> BlockState \<Rightarrow> (mempool_ref \<Rightarrow> Mem_pool)"
where "set_bit mp_info p l b st \<equiv> 
        mp_info (p := (mp_info p) \<lparr>levels := (levels (mp_info p))
                [l := ((levels (mp_info p)) ! l) \<lparr>bits := (bits ((levels (mp_info p)) ! l)) [b := st]\<rparr>] \<rparr>)"

abbreviation "set_bit_free mp_info p l b \<equiv> set_bit mp_info p l b FREE"
abbreviation "set_bit_alloc mp_info p l b \<equiv> set_bit mp_info p l b ALLOCATED"
abbreviation "set_bit_divide mp_info p l b \<equiv> set_bit mp_info p l b DIVIDED"
abbreviation "set_bit_noexist mp_info p l b \<equiv> set_bit mp_info p l b NOEXIST"
abbreviation "set_bit_freeing mp_info p l b \<equiv> set_bit mp_info p l b FREEING"
abbreviation "set_bit_allocating mp_info p l b \<equiv> set_bit mp_info p l b ALLOCATING"

definition set_bit_s :: "State \<Rightarrow> mempool_ref \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> BlockState \<Rightarrow> State"
where "set_bit_s s p l b st \<equiv> 
        s\<lparr>mem_pool_info := set_bit (mem_pool_info s) p l b st \<rparr>"

lemma set_bit_prev_len: 
"length (bits (levels (mp_info p) ! l)) = length (bits (levels ((set_bit mp_info p l b flg) p) ! l))"
  apply(simp add:set_bit_def)
  using list_updt_samelen
  by (metis (no_types, lifting) Mem_pool_lvl.select_convs(1) Mem_pool_lvl.surjective 
        Mem_pool_lvl.update_convs(1) list_update_beyond not_less nth_list_update_eq) 

lemma set_bit_prev_len2: 
"l \<noteq> t \<Longrightarrow> length (bits (levels (mp_info p) ! l)) = length (bits (levels ((set_bit mp_info p t b flg) p) ! l))"
  by(simp add:set_bit_def)

abbreviation get_bit :: "(mempool_ref \<Rightarrow> Mem_pool) \<Rightarrow> mempool_ref \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> BlockState"
where "get_bit mp_info p l b \<equiv> (bits ((levels (mp_info p)) ! l)) ! b"

abbreviation get_bit_s :: "State \<Rightarrow> mempool_ref \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> BlockState"
where "get_bit_s s p l b \<equiv> get_bit (mem_pool_info s) p l b"


lemma set_bit_get_bit_eq: 
  "l < length (levels (mp_info p)) \<Longrightarrow>  
   b < length (bits (levels (mp_info p) ! l)) \<Longrightarrow> 
   mp_info2 = set_bit mp_info p l b st \<Longrightarrow> 
   get_bit mp_info2 p l b = st"
 by (simp add:set_bit_def)
 
lemma set_bit_get_bit_eq2:
  "l < length (levels ((mem_pool_info Va) p)) \<Longrightarrow>  
   b < length (bits (levels ((mem_pool_info Va) p) ! l)) \<Longrightarrow> 
   get_bit_s (Va\<lparr> mem_pool_info := set_bit (mem_pool_info Va) p l b st\<rparr>) p l b = st"
  using set_bit_get_bit_eq
    [of l "(mem_pool_info Va)" p b " set_bit (mem_pool_info Va) p l b st" st]
by simp

lemma set_bit_get_bit_neq: 
  "p \<noteq> p1 \<or> l \<noteq> l1 \<or> b \<noteq> b1 \<Longrightarrow>
   mp_info2 = set_bit mp_info p l b st \<Longrightarrow> 
   get_bit mp_info2 p1 l1 b1 = get_bit mp_info p1 l1 b1"
  apply(simp add:set_bit_def) apply auto
  by (metis (no_types, lifting) Mem_pool_lvl.select_convs(1) Mem_pool_lvl.surjective 
      Mem_pool_lvl.update_convs(1) list_update_beyond not_less nth_list_update_eq nth_list_update_neq) 

lemma set_bit_get_bit_neq2:
  "p \<noteq> p1 \<or> l \<noteq> l1 \<or> b \<noteq> b1 \<Longrightarrow>
   get_bit_s (Va\<lparr> mem_pool_info := set_bit (mem_pool_info Va) p l b st\<rparr>) p1 l1 b1
     = get_bit_s Va p1 l1 b1"
  using set_bit_get_bit_neq
        [of p p1 l l1 b b1 "set_bit (mem_pool_info Va) p l b st" "mem_pool_info Va"]
by simp

definition buf_size :: "Mem_pool \<Rightarrow> nat"
where "buf_size m \<equiv> n_max m * max_sz m"

definition block_fits :: "Mem_pool \<Rightarrow> mem_ref \<Rightarrow> nat \<Rightarrow> bool"
where "block_fits p b bsz \<equiv> b + bsz < buf_size p + buf p + 1"

definition block_ptr :: "Mem_pool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> mem_ref"
where "block_ptr p lsize b \<equiv> buf p + lsize * b"

definition partner_bits :: "Mem_pool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
where "partner_bits p l b \<equiv> let bits = bits (levels p ! l);
                                a = (b div 4) * 4 in
                             bits!a = FREE \<and> bits!(a+1) = FREE \<and> bits!(a+2) = FREE \<and> bits!(a+3) = FREE"


lemma partbits_div4: "a div 4 = b div 4 \<Longrightarrow> partner_bits p l a = partner_bits p l b"
by(simp add:partner_bits_def)

abbreviation noexist_bits :: "Mem_pool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
where "noexist_bits mp ii jj \<equiv> (bits (levels mp ! ii)) ! jj = NOEXIST
                          \<and> (bits (levels mp ! ii)) ! (jj + 1) = NOEXIST
                          \<and> (bits (levels mp ! ii)) ! (jj + 2) = NOEXIST
                          \<and> (bits (levels mp ! ii)) ! (jj + 3) = NOEXIST"

definition level_empty :: "Mem_pool \<Rightarrow> nat \<Rightarrow> bool"
where "level_empty p n \<equiv> free_list (levels p!n) = []"

definition head_free_list :: "Mem_pool \<Rightarrow> nat \<Rightarrow> mem_ref"
where "head_free_list p l \<equiv> hd (free_list ((levels p) ! l))"

definition rmhead_free_list :: "Mem_pool \<Rightarrow> nat \<Rightarrow> Mem_pool"
where "rmhead_free_list p l \<equiv> 
    p\<lparr>levels := (levels p) 
        [l :=  ((levels p) ! l) \<lparr>free_list := tl (free_list ((levels p) ! l))\<rparr>] \<rparr>"

definition remove_free_list :: "Mem_pool \<Rightarrow> nat \<Rightarrow> mem_ref \<Rightarrow> Mem_pool"
where "remove_free_list p l b \<equiv> 
    p\<lparr>levels := (levels p) 
        [l := ((levels p) ! l) \<lparr>free_list := remove1 b (free_list ((levels p) ! l))\<rparr>] \<rparr>"

definition append_free_list :: "Mem_pool \<Rightarrow> nat \<Rightarrow> mem_ref \<Rightarrow> Mem_pool"
where "append_free_list p l b \<equiv> 
    p\<lparr>levels := (levels p) 
        [l := ((levels p) ! l) \<lparr>free_list := (free_list ((levels p) ! l)) @ [b]\<rparr>] \<rparr>"

definition in_free_list :: "mem_ref \<Rightarrow> mem_ref list \<Rightarrow> bool"
where "in_free_list v fl \<equiv> (\<exists>i<length fl. fl!i = v)"

subsection \<open>specification of events\<close>

lemma timeout_lm: "(timeout = FOREVER \<or> timeout = NOWAIT \<or> timeout > 0) = (timeout \<ge> -1)"
  by auto

definition Mem_pool_alloc :: "Thread \<Rightarrow> mempool_ref \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (EventLabel, Core, State, State com option) event"
where "Mem_pool_alloc t p sz timeout = 
  EVENT Mem_pool_allocE [MPRef p, Natural sz, Integer timeout] \<Rrightarrow> (\<T> t)
  WHEN
    p \<in> \<acute>mem_pools 
    (* \<and> \<acute>cur = Some t*) (* t is the current thread *) (** this condition is not stable on rely condition **)
    \<and> timeout \<ge> -1 (* equv to (timeout = FOREVER \<or> timeout = NOWAIT \<or> timeout > 0) *)
    (* \<and> p \<in> \<acute>pools_of_thread t *) (* the mem pool p is shared in the thread t *)
  THEN
    (t \<^enum> \<acute>tmout := \<acute>tmout(t := timeout));;
    
    (t \<^enum> \<acute>endt := \<acute>endt(t := 0));;
    (t \<^enum> IF timeout > 0 THEN 
           \<acute>endt := \<acute>endt(t := \<acute>tick + nat timeout)
         FI);;
    (t \<^enum> \<acute>mempoolalloc_ret := \<acute>mempoolalloc_ret (t := None));;
    (t \<^enum> \<acute>ret := \<acute>ret(t := ESIZEERR));;
    (t \<^enum> \<acute>rf := \<acute>rf(t := False));;
    WHILE \<not> (\<acute>rf t) DO

      (* ==== start: ret = pool_alloc(p, block, size); ======================== *)
      (*(t \<^enum> \<acute>lsizes := \<acute>lsizes(t := []));;*)
      (t \<^enum> \<acute>blk := \<acute>blk(t := NULL));;
      (t \<^enum> \<acute>alloc_lsize_r := \<acute>alloc_lsize_r(t := False));; 
      (t \<^enum> \<acute>alloc_l := \<acute>alloc_l(t := -1));;
      (t \<^enum> \<acute>free_l := \<acute>free_l(t := -1));;
      (t \<^enum> \<acute>lsizes := \<acute>lsizes(t := [ALIGN4 (max_sz (\<acute>mem_pool_info p))]));;
      (t \<^enum> \<acute>i := \<acute>i(t := 0));;
      WHILE \<acute>i t < n_levels (\<acute>mem_pool_info p) \<and> \<not> \<acute>alloc_lsize_r t DO
        IF \<acute>i t > 0 THEN
          (t \<^enum> \<acute>lsizes := \<acute>lsizes(t := \<acute>lsizes t @ [ALIGN4 (\<acute>lsizes t ! (\<acute>i t - 1) div 4)]))
        FI;;
        IF \<acute>lsizes t ! \<acute>i t < sz THEN
          (t \<^enum> \<acute>alloc_lsize_r := \<acute>alloc_lsize_r(t := True))
        ELSE
          (t \<^enum> \<acute>alloc_l := \<acute>alloc_l(t := int (\<acute>i t)));;
          IF \<not> level_empty (\<acute>mem_pool_info p) (\<acute>i t) THEN
            (t \<^enum> \<acute>free_l := \<acute>free_l(t := int (\<acute>i t)))
          FI;;
          (t \<^enum> \<acute>i := \<acute>i(t := \<acute>i t + 1))
        FI
      OD;;
      
      IF \<acute>alloc_l t < 0 THEN
        (t \<^enum> \<acute>ret := \<acute>ret(t := ESIZEERR))
      ELSE
        IF \<acute>free_l t < 0 THEN
          (* block->data = NULL; *)
          (t \<^enum> \<acute>ret := \<acute>ret(t := ENOMEM))
        ELSE 
          (* ==== start: blk = alloc_block(p, free_l, lsizes[free_l]); *)
          (t \<^enum> ATOMIC        
            (* ==== start: block = sys_dlist_get(&p->levels[l].free_list); *)
            IF level_empty (\<acute>mem_pool_info p) (nat (\<acute>free_l t)) THEN
              \<acute>blk := \<acute>blk(t := NULL)
            ELSE
              \<acute>blk := \<acute>blk(t := head_free_list (\<acute>mem_pool_info p) (nat (\<acute>free_l t)));;
    
              (* sys_dlist_remove(node); *)
              \<acute>mem_pool_info := \<acute>mem_pool_info (p := rmhead_free_list (\<acute>mem_pool_info p) (nat (\<acute>free_l t)))
              
            FI;;
            (* ==== end: block = sys_dlist_get(&p->levels[l].free_list); *)
    
            IF \<acute>blk t \<noteq> NULL THEN
              (* clear_free_bit(p, l, block_num(p, block, lsz)); *)
              \<acute>mem_pool_info := set_bit_allocating \<acute>mem_pool_info p (nat (\<acute>free_l t)) 
                                  (block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>free_l t))));;
              (* set the allocating node info of the thread *)
              \<acute>allocating_node := \<acute>allocating_node (t := Some \<lparr>pool = p, level = nat (\<acute>free_l t), 
                    block = (block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>free_l t)))), data = \<acute>blk t \<rparr>)
            FI
          END);;
          (* ==== end: blk = alloc_block(p, free_l, lsizes[free_l]); *)
  
          IF \<acute>blk t = NULL THEN
            (t \<^enum> \<acute>ret := \<acute>ret (t := EAGAIN))
          ELSE
            
            FOR (t \<^enum> \<acute>from_l := \<acute>from_l(t := \<acute>free_l t));
                (* level_empty (\<acute>mem_pool_info p) (nat (\<acute>alloc_l t)) \<and> *) \<acute>from_l t < \<acute>alloc_l t;
                (********* we remove the FOR termination condition ``level_empty'' to remove a concurrency BUG here ***********)
                (t \<^enum> \<acute>from_l := \<acute>from_l(t := \<acute>from_l t + 1)) DO
              
              (* ==== start: blk = break_block(p, blk, from_l, lsizes); *)
              (t \<^enum> ATOMIC
                \<acute>bn := \<acute>bn (t := block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>from_l t))));;
    
                \<acute>mem_pool_info := set_bit_divide \<acute>mem_pool_info p (nat (\<acute>from_l t)) (\<acute>bn t);;

                \<acute>mem_pool_info := set_bit_allocating \<acute>mem_pool_info p (nat (\<acute>from_l t + 1)) (4 * \<acute>bn t);;
                
                (* set the allocating node info of the thread *)
                \<acute>allocating_node := \<acute>allocating_node (t := Some \<lparr>pool = p, level = nat (\<acute>from_l t + 1), 
                      block = 4 * \<acute>bn t, data = \<acute>blk t \<rparr>);;

                FOR \<acute>i := \<acute>i (t := 1); 
                    \<acute>i t < 4; 
                    \<acute>i := \<acute>i (t := \<acute>i t + 1) DO
                  \<acute>lbn := \<acute>lbn (t := 4 * \<acute>bn t + \<acute>i t);;
                  \<acute>lsz := \<acute>lsz (t := (\<acute>lsizes t) ! (nat (\<acute>from_l t + 1)));;
                  \<acute>block2 := \<acute>block2(t := \<acute>lsz t * \<acute>i t + \<acute>blk t);;
    
                  (* set_free_bit(p, l + 1, lbn); *)
                  \<acute>mem_pool_info := set_bit_free \<acute>mem_pool_info p (nat (\<acute>from_l t + 1)) (\<acute>lbn t);;
    
                  IF block_fits (\<acute>mem_pool_info p) (\<acute>block2 t) (\<acute>lsz t) THEN
                    
                    (* sys_dlist_append(&p->levels[l + 1].free_list, block2); *)  
                    \<acute>mem_pool_info := \<acute>mem_pool_info (p := 
                            append_free_list (\<acute>mem_pool_info p) (nat (\<acute>from_l t + 1)) (\<acute>block2 t) )
                  FI
                ROF
              
              END)
              (* ==== end: blk = break_block(p, blk, from_l, lsizes); *)
  
            ROF;;
            
            (* finally set the node from allocating to allocated and remove the allocating node info of the thread *)
            (t \<^enum> \<acute>mem_pool_info := set_bit_alloc \<acute>mem_pool_info p (nat (\<acute>alloc_l t)) 
                                  (block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>alloc_l t))));;
                 \<acute>allocating_node := \<acute>allocating_node (t := None)
            );;

            (t \<^enum> \<acute>mempoolalloc_ret := \<acute>mempoolalloc_ret (t := 
              Some \<lparr>pool = p, level = nat (\<acute>alloc_l t), 
                    block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>alloc_l t))), 
                    data = \<acute>blk t \<rparr>));;

            (t \<^enum> \<acute>ret := \<acute>ret (t := OK))
          FI
        FI
      FI;;
      (* ==== end: ret = pool_alloc(p, block, size); ==================== *)

      (* IF \<acute>ret t = 0 \<or> timeout = NOWAIT \<or> \<acute>ret t = EAGAIN \<or> \<acute>ret t \<noteq> ENOMEM THEN *)
      (***** we change the IF condition to remove a functional BUG here *****)
      IF \<acute>ret t = OK \<or> timeout = NOWAIT \<or> \<acute>ret t = ESIZEERR THEN
        (t \<^enum> \<acute>rf := \<acute>rf(t := True));;
        IF \<acute>ret t = EAGAIN THEN (*EAGAIN should not export to users*)
          (t \<^enum> \<acute>ret := \<acute>ret(t := ENOMEM))
        FI
      ELSE
        IF \<acute>ret t = EAGAIN THEN SKIP
        ELSE
          (t \<^enum> ATOMIC
  
            (* _pend_current_thread(&p->wait_q, timeout); *)
            \<acute>thd_state := \<acute>thd_state(the \<acute>cur := BLOCKED);;
            (*\<acute>cur := None;;*)
            \<acute>mem_pool_info := \<acute>mem_pool_info(p := \<acute>mem_pool_info p\<lparr>wait_q := wait_q (\<acute>mem_pool_info p) @ [the \<acute>cur] \<rparr>);;
    
            (* _Swap(key); *)
            swap
  
          END);;
  
          IF \<acute>tmout t \<noteq> FOREVER THEN
            (t \<^enum> \<acute>tmout := \<acute>tmout (t := int (\<acute>endt t) - int \<acute>tick));;
            IF \<acute>tmout t < 0 THEN
              (t \<^enum> \<acute>rf := \<acute>rf(t := True));;
              (t \<^enum> \<acute>ret := \<acute>ret (t := ETIMEOUT))
            FI
          FI
        FI
      FI
    OD

  END"

definition Mem_pool_free :: "Thread \<Rightarrow> Mem_block \<Rightarrow> (EventLabel, Core, State, State com option) event"
where "Mem_pool_free t b = 
  EVENT Mem_pool_freeE [Block b] \<Rrightarrow> (\<T> t)
  WHEN
    pool b \<in> \<acute>mem_pools 
    \<and> level b < length (levels (\<acute>mem_pool_info (pool b)))
    \<and> block b < length (bits (levels (\<acute>mem_pool_info (pool b))!(level b)))
    \<and> data b = block_ptr (\<acute>mem_pool_info (pool b)) ((ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))) div (4 ^ (level b))) (block b)
    (*\<and> (bits ((levels (\<acute>mem_pool_info (pool b))) ! (level b))) ! (block b) = ALLOCATED
    \<and> \<acute>cur = Some t*) (* t is the current thread *)
    (* \<and> pool b \<in> \<acute>pools_of_thread t *) (* the mem pool is shared in the thread t *)
  THEN
    (* here we set the bit to FREEING, so that other thread cannot mem_pool_free the same block 
       it also requires that it can only free ALLOCATED block *)
    (t \<^enum> AWAIT (bits ((levels (\<acute>mem_pool_info (pool b))) ! (level b))) ! (block b) = ALLOCATED THEN
           \<acute>mem_pool_info := set_bit_freeing \<acute>mem_pool_info (pool b) (level b) (block b);;
           \<acute>freeing_node := \<acute>freeing_node (t := Some b) (* set the freeing node of current thread *)
         END);;

    (t \<^enum> \<acute>need_resched := \<acute>need_resched(t := False));;
    (* (t \<^enum> \<acute>lsizes := \<acute>lsizes(t := []));; *)
    (t \<^enum> \<acute>lsizes := \<acute>lsizes(t := [ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))]));;
    FOR (t \<^enum> \<acute>i := \<acute>i(t := 1)); 
        \<acute>i t \<le> level b; 
        (t \<^enum> \<acute>i := \<acute>i(t := \<acute>i t + 1)) DO
      (t \<^enum> \<acute>lsizes := \<acute>lsizes(t := \<acute>lsizes t @ [ALIGN4 (\<acute>lsizes t ! (\<acute>i t - 1) div 4)]))
    ROF;;

    (* === start: free_block(get_pool(block->id.pool), block->id.level, lsizes, block->id.block); *)
    (t \<^enum> \<acute>free_block_r := \<acute>free_block_r (t := True));;
    (t \<^enum> \<acute>bn := \<acute>bn (t := block b));;
    (t \<^enum> \<acute>lvl := \<acute>lvl (t := level b));;

    WHILE \<acute>free_block_r t DO
      (t \<^enum> \<acute>lsz := \<acute>lsz (t := \<acute>lsizes t ! (\<acute>lvl t)));;
      (t \<^enum> \<acute>blk := \<acute>blk (t := block_ptr (\<acute>mem_pool_info (pool b)) (\<acute>lsz t) (\<acute>bn t)));;
  
      (t \<^enum> ATOMIC
  
        \<acute>mem_pool_info := set_bit_free \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bn t);;
        \<acute>freeing_node := \<acute>freeing_node (t := None);;  (* remove the freeing node info of the thread *)
  
        IF \<acute>lvl t > 0 \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t) THEN
          FOR \<acute>i := \<acute>i(t := 0); 
              \<acute>i t < 4; 
              \<acute>i := \<acute>i(t := \<acute>i t + 1) DO
            \<acute>bb := \<acute>bb (t := (\<acute>bn t div 4) * 4 + \<acute>i t);;
            (*(t \<^enum> \<acute>mem_pool_info := clear_free_bit \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bb t));;*)
            \<acute>mem_pool_info := set_bit_noexist \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bb t);;
            \<acute>block_pt := \<acute>block_pt (t := block_ptr (\<acute>mem_pool_info (pool b)) (\<acute>lsz t) (\<acute>bb t));;
            IF \<acute>bn t \<noteq> \<acute>bb t \<and> block_fits (\<acute>mem_pool_info (pool b)) 
                                          (\<acute>block_pt t)
                                          (\<acute>lsz t) THEN
              
              (* sys_dlist_remove(block_ptr(p, lsz, b)); *)
              \<acute>mem_pool_info := \<acute>mem_pool_info ((pool b) := 
                      remove_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>block_pt t))
            FI
          ROF;;
          
          (
          (*\<acute>j := \<acute>j (t := \<acute>lvl t);; (* use lbn and j to store the previous lvl and bn, or can not give the post condition *)
          \<acute>lbn := \<acute>lbn (t := \<acute>bn t);; (* since the lbn and j are not used in M_pool_free *)
          \<acute>lvl := \<acute>lvl (t := \<acute>j t - 1);;
          \<acute>bn := \<acute>bn (t := \<acute>lbn t div 4);;*)
          \<acute>lvl := \<acute>lvl (t := \<acute>lvl t - 1);;
          \<acute>bn := \<acute>bn (t := \<acute>bn t div 4);;
          (* we add this statement. set the parent node from divided to freeing *)
          \<acute>mem_pool_info := set_bit_freeing \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bn t);;
          (*\<acute>freeing_node := \<acute>freeing_node (t := Some \<lparr>pool = (pool b), level = (\<acute>lvl t), 
                    block = (\<acute>bn t), data = block_ptr (\<acute>mem_pool_info (pool b)) (\<acute>lsz t) (\<acute>bn t) \<rparr>)*)
          \<acute>freeing_node := \<acute>freeing_node (t := Some \<lparr>pool = (pool b), level = (\<acute>lvl t), 
                    block = (\<acute>bn t), 
                    data = block_ptr (\<acute>mem_pool_info (pool b)) 
                            (((ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))) div (4 ^ (\<acute>lvl t)))) 
                            (\<acute>bn t) \<rparr>)
          )

        ELSE 
          IF block_fits (\<acute>mem_pool_info (pool b)) (\<acute>blk t) (\<acute>lsz t) THEN
            
            (* sys_dlist_append(&p->levels[level].free_list, block); *)
            \<acute>mem_pool_info := \<acute>mem_pool_info ((pool b) := 
                    append_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>blk t) )
          FI;;
  
          \<acute>free_block_r := \<acute>free_block_r (t := False)
        FI

      END)

    OD;;
    (* === end: free_block(get_pool(block->id.pool), block->id.level, lsizes, block->id.block); *)

    (t \<^enum> ATOMIC
          
      WHILE wait_q (\<acute>mem_pool_info (pool b)) \<noteq> [] DO 
        \<acute>th := \<acute>th (t := hd (wait_q (\<acute>mem_pool_info (pool b))));;
        (* _unpend_thread(th); *)
        \<acute>mem_pool_info := \<acute>mem_pool_info (pool b := \<acute>mem_pool_info (pool b)
                \<lparr>wait_q := tl (wait_q (\<acute>mem_pool_info (pool b)))\<rparr>);;
        (* _ready_thread(th); *)
        \<acute>thd_state := \<acute>thd_state (\<acute>th t := READY);;
        \<acute>need_resched := \<acute>need_resched(t := True)
      OD;;
  
      IF \<acute>need_resched t THEN
        reschedule
      FI
    END)
  END"

definition Schedule :: "Thread \<Rightarrow> (EventLabel, Core, State, State com option) event" 
where "Schedule t \<equiv> 
  EVENT ScheduleE [Thread t] \<Rrightarrow> \<S> 
  THEN 
    AWAIT \<acute>thd_state t = READY THEN  (* only schedule the READY threads *)
      IF (\<acute>cur \<noteq> None) THEN 
        \<acute>thd_state := \<acute>thd_state(the (\<acute>cur) := READY);;
        \<acute>cur := None
      FI;;
      \<acute>cur := Some t;;
      \<acute>thd_state := \<acute>thd_state(t := RUNNING)
    END
  END"

definition Tick :: "(EventLabel, Core, State, State com option) event" 
where "Tick \<equiv> 
  EVENT TickE [] \<Rrightarrow> Timer
  THEN 
    \<acute>tick := \<acute>tick + 1
  END"

end