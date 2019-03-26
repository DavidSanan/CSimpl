(*
Created by Yongwang Zhao (zhaoyw@buaa.edu.cn)
School of Computer Science & Engineering, Beihang University, China
*)

theory func_cor_lemma
imports rg_cond
begin

declare [[smt_timeout = 300]]

section \<open>some lemmas for functional correctness by rely guarantee proof\<close>

lemma inv_mempool_info_maxsz_mod4: 
  "inv_mempool_info s \<Longrightarrow> \<forall>p\<in>mem_pools s. max_sz (mem_pool_info s p) mod 4 = 0"
  unfolding inv_mempool_info_def 
by (metis mod_mult_left_eq mod_mult_self1_is_0 mod_mult_self2_is_0 mult_0) 

lemma inv_mempool_info_maxsz_align4: 
  "inv_mempool_info s \<Longrightarrow> \<forall>p\<in>mem_pools s. ALIGN4 (max_sz (mem_pool_info s p)) = max_sz (mem_pool_info s p)"
  using inv_mempool_info_maxsz_mod4 align40 by simp

lemma inv_maxsz_align4: 
  "inv s \<Longrightarrow> \<forall>p\<in>mem_pools s. ALIGN4 (max_sz (mem_pool_info s p)) = max_sz (mem_pool_info s p)"
  unfolding inv_def using inv_mempool_info_maxsz_align4 by simp


(*declare [[show_types]]*)
lemma lsizes_mod4: 
      assumes p0: "inv V"
        and   p1: "\<forall>ii<length ls. ls ! ii = ALIGN4 (max_sz (mem_pool_info V p)) div 4 ^ ii"
        and   p2: "length ls \<le> length (levels (mem_pool_info V p))"
        and   p3: "p \<in> mem_pools V"
shows "\<forall>ii<length ls. (ls ! ii) mod 4 = 0"
proof -
{
  fix ii
  assume a0: "ii < length ls"
  from p0 p3 have "\<exists>n>0. max_sz (mem_pool_info V p) = (4 * n) * (4 ^ (length (levels (mem_pool_info V p))))"
    apply(simp add:inv_def inv_mempool_info_def Let_def) by auto 
  then obtain n where "n > 0 \<and> max_sz (mem_pool_info V p) = (4 * n) * (4 ^ (length (levels (mem_pool_info V p))))" by auto
  hence a1: "n > 0 \<and> max_sz (mem_pool_info V p) = n * (4 ^ (length (levels (mem_pool_info V p)) + 1))" by auto

  hence "ALIGN4 (max_sz (mem_pool_info V p)) = max_sz (mem_pool_info V p)" 
    using align40 by auto
  with a0 p1 have a2: "ls ! ii = max_sz (mem_pool_info V p) div 4 ^ ii" by auto
  with a1 have "ls ! ii = n * (4 ^ (length (levels (mem_pool_info V p)) + 1)) div 4 ^ ii" by simp
  moreover
  from a0 p2 have "(4::nat) ^ (length (levels (mem_pool_info V p)) + 1) mod 4 ^ ii = 0" 
    using pow_mod_0[of ii "length (levels (mem_pool_info V p)) + 1" 4] by auto
  ultimately have a3: "ls ! ii = n * ((4 ^ (length (levels (mem_pool_info V p)) + 1)) div 4 ^ ii)" 
    using m_mod_div by auto

  from a0 p2 have "4 \<noteq> NULL \<and> ii \<le> length (levels (mem_pool_info V p)) + 1"
    by linarith 
  hence "((4::nat) ^ (length (levels (mem_pool_info V p)) + 1)) div 4 ^ ii 
                    = 4 ^ (length (levels (mem_pool_info V p)) + 1 - ii)" 
    using div2_eq_minus[of 4 ii "(length (levels (mem_pool_info V p)) + 1)"] by simp
  hence "n * (((4::nat) ^ (length (levels (mem_pool_info V p)) + 1)) div 4 ^ ii) 
                    = n * (4 ^ (length (levels (mem_pool_info V p)) + 1 - ii))" by auto
  with a3 have "ls ! ii = n * (4 ^ (length (levels (mem_pool_info V p)) + 1 - ii))" by auto 
  with a0 p2 have "ls ! ii mod 4 = 0" by auto
}
then show ?thesis by auto
qed


lemma gvars_conf_stb_inv_mpinf: "(x,y)\<in> gvars_conf_stable \<Longrightarrow> inv_mempool_info y \<Longrightarrow> inv_mempool_info x"
  apply(simp add:gvars_conf_stable_def gvars_conf_def inv_mempool_info_def)
  apply clarify 
  apply(rule conjI) apply metis apply(rule conjI) apply metis   
  apply(rule conjI) apply metis apply(rule conjI) apply metis
  apply(rule conjI) apply metis apply metis
done


lemma ref_byblkn_self: 
  "R \<ge> buf (mem_pool_info Va p) \<Longrightarrow>
  (R - buf (mem_pool_info Va p)) mod sz = 0 \<Longrightarrow>
  buf (mem_pool_info Va p) + block_num (mem_pool_info Va p) R sz * sz = R"
apply(simp add:block_num_def) 
apply(rule subst[where t="(R - buf (mem_pool_info Va p)) div sz * sz" and s="R - buf (mem_pool_info Va p)"])
by auto


lemma partnerbits_udptn_notbit_partbits:
"\<forall>jj<length lst. \<not> (let a = (jj div 4) * 4 in
                    lst!a = TAG \<and> lst!(a+1) = TAG \<and> lst!(a+2) = TAG \<and> lst!(a+3) = TAG) \<Longrightarrow>
 TAG \<noteq> TAG2 \<Longrightarrow> lst' =  list_updates_n lst ii m TAG2 \<Longrightarrow>
 \<forall>jj<length lst'. \<not> (let a = (jj div 4) * 4 in
                      lst'!a = TAG \<and> lst'!(a+1) = TAG \<and> lst'!(a+2) = TAG \<and> lst'!(a+3) = TAG) "
apply(unfold Let_def) apply(rule allI, rule impI)
apply(case_tac "lst' ! (jj div 4 * 4) = TAG \<and> lst' ! (jj div 4 * 4 + 1) = TAG 
                \<and> lst' ! (jj div 4 * 4 + 2) = TAG \<and> lst' ! (jj div 4 * 4 + 3) = TAG")
  apply(subgoal_tac "length lst = length lst'") prefer 2 apply simp
  apply(subgoal_tac "\<not> (lst ! (jj div 4 * 4) = TAG \<and> lst ! (jj div 4 * 4 + 1) = TAG 
                        \<and> lst ! (jj div 4 * 4 + 2) = TAG \<and> lst ! (jj div 4 * 4 + 3) = TAG)")
    prefer 2 apply presburger
  apply(case_tac "jj div 4 * 4 + 3 < ii") using list_updates_n_neq
    apply (smt One_nat_def add.right_neutral add_Suc_right add_lessD1 numeral_Bit1 numeral_One one_add_one plus_nat.simps(2)) 
  apply(case_tac "jj div 4 * 4 \<ge> ii + m") using list_updates_n_neq apply (smt le_add1 le_trans) 
  using list_updates_eq apply (smt One_nat_def Suc_leI add.right_neutral add_Suc_right add_lessD1 
    div_mult_mod_eq le_less_trans list_updates_n_beyond list_updates_n_eq list_updates_n_neq not_le numeral_Bit1 numeral_One one_add_one) 
by assumption


end