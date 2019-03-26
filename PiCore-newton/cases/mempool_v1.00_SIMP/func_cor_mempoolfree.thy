(*
Created by Yongwang Zhao (zhaoyw@buaa.edu.cn)
School of Computer Science & Engineering, Beihang University, China
*)

theory func_cor_mempoolfree
imports func_cor_lemma
begin

section \<open>Functional correctness of $k\_mem\_pool\_free$ \<close>

subsection \<open>intermediate conditions and their stable to rely cond\<close>

abbreviation "mp_free_precond1_ext t b \<equiv> 
  \<lbrace>pool b \<in> \<acute>mem_pools \<and> level b < length (levels (\<acute>mem_pool_info (pool b)))
    \<and> block b < length (bits (levels (\<acute>mem_pool_info (pool b))!(level b)))
    \<and> data b = block_ptr (\<acute>mem_pool_info (pool b)) ((ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))) div (4 ^ (level b))) (block b)\<rbrace>"

abbreviation "mp_free_precond1 t b \<equiv> 
  Mem_pool_free_pre t \<inter> mp_free_precond1_ext t b"

lemma mp_free_precond1_ext_stb: "stable (mp_free_precond1_ext t b) (Mem_pool_free_rely t)"
  apply(simp add:stable_def) apply clarify
  apply(rule conjI) apply(simp add:Mem_pool_free_rely_def gvars_conf_stable_def gvars_conf_def) apply metis
  apply(rule conjI) apply(simp add:Mem_pool_free_rely_def gvars_conf_stable_def) unfolding gvars_conf_def apply metis
  apply(rule conjI)
    apply(simp add:Mem_pool_free_rely_def gvars_conf_stable_def) unfolding gvars_conf_def apply metis
    apply(simp add:block_ptr_def)
    apply(simp add:Mem_pool_free_rely_def gvars_conf_stable_def gvars_conf_def) apply metis
done

lemma mp_free_precond1_stb : "stable (mp_free_precond1 t b) (Mem_pool_free_rely t)"
  apply(rule stable_int2)
  apply(simp add:mem_pool_free_pre_stb)
  apply(simp add:mp_free_precond1_ext_stb)
done


(* precond without freeding_node *)
abbreviation "mp_free_precond1_0 t b \<equiv> 
  {s. inv s \<and> allocating_node s t = None} \<inter> mp_free_precond1_ext t b"

lemma mp_free_precond1_0_stb: "stable (mp_free_precond1_0 t b)  (Mem_pool_free_rely t)"
  apply(rule stable_int2)
  apply(rule subst[where t="\<lbrace>\<acute>inv \<and> \<acute>allocating_node t = None\<rbrace>" 
        and s="\<lbrace>\<acute>inv\<rbrace> \<inter> \<lbrace>\<acute>allocating_node t = None\<rbrace>"])
    apply force
  apply(rule stable_int2)
  apply(simp add:stable_inv_free_rely1)
  apply(simp add:stable_def Mem_pool_free_rely_def) 
    apply(simp add:lvars_nochange_rel_def lvars_nochange_def) 
  apply(simp add:mp_free_precond1_ext_stb)
done

abbreviation "mp_free_precond2_ext t b \<equiv> \<lbrace>\<acute>freeing_node t = Some b\<rbrace>"

abbreviation "mp_free_precond2 t b \<equiv> 
  mp_free_precond1_0 t b \<inter> mp_free_precond2_ext t b"

lemma mp_free_precond2_ext_stb: "stable (mp_free_precond2_ext t b) (Mem_pool_free_rely t)"
  
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_free_rely_def) 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def) apply smt
done

lemma mp_free_precond2_stb: "stable (mp_free_precond2 t b) (Mem_pool_free_rely t)"
  apply(rule stable_int2)
  (*apply(rule stable_int2)
  apply(simp add:stable_inv_free_rely1)
  apply(simp add:mp_free_precond1_ext_stb)*)
  apply(simp add:mp_free_precond1_0_stb)
  apply(simp add:mp_free_precond2_ext_stb)
done

abbreviation "mp_free_precond3_ext t b \<equiv> \<lbrace>\<acute>need_resched t = False\<rbrace>"

abbreviation "mp_free_precond3 t b \<equiv> (mp_free_precond2 t b) \<inter> mp_free_precond3_ext t b"

lemma mp_free_precond3_ext_stb : "stable (mp_free_precond3_ext t b) (Mem_pool_free_rely t)"
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_free_rely_def lvars_nochange_rel_def lvars_nochange_def) by auto

lemma mp_free_precond3_stb : "stable (mp_free_precond3 t b) (Mem_pool_free_rely t)"
  apply(rule stable_int2)
  using mp_free_precond2_stb apply simp
  using mp_free_precond3_ext_stb apply simp
done
  
abbreviation "mp_free_precond4_ext t b \<equiv> \<lbrace>\<acute>lsizes t = [ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))]\<rbrace>"

abbreviation "mp_free_precond4 t b \<equiv> 
  mp_free_precond3 t b \<inter> mp_free_precond4_ext t b"

lemma mp_free_precond4_ext_stb: 
  "stable (mp_free_precond4_ext t b) (Mem_pool_free_rely t)"
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_free_rely_def ALIGN4_def) 
    apply(simp add:gvars_conf_stable_def gvars_conf_def)
    apply(case_tac "x = y") apply simp
    apply clarify apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
done
  
lemma mp_free_precond4_stb : "stable (mp_free_precond4 t b) (Mem_pool_free_rely t)"
  apply(rule stable_int2)
  using mp_free_precond3_stb apply simp
  using mp_free_precond4_ext_stb apply blast
done

abbreviation "mp_free_precond4_0_ext t b \<equiv> 
  \<lbrace>(\<forall>ii<length (\<acute>lsizes t). \<acute>lsizes t ! ii =  (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))) div (4 ^ ii)) 
                          \<and> length (\<acute>lsizes t) > 0\<rbrace>"

abbreviation "mp_free_precond4_0 t b \<equiv> mp_free_precond3 t b \<inter> mp_free_precond4_0_ext t b"

lemma mp_free_precond4_0_ext_stb: 
  "stable (mp_free_precond4_0_ext t b) (Mem_pool_free_rely t)"
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_free_rely_def ALIGN4_def) 
    apply(simp add:gvars_conf_stable_def gvars_conf_def)
    apply(case_tac "x = y") apply simp
    apply clarify apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
done

lemma mp_free_precond4_0_stb : "stable (mp_free_precond4_0 t b) (Mem_pool_free_rely t)"
apply(rule stable_int2)
  using mp_free_precond3_stb apply simp
  using mp_free_precond4_0_ext_stb apply blast
done

abbreviation "mp_free_precond4_1 t b \<equiv> 
  mp_free_precond4_0 t b \<inter> \<lbrace>length (\<acute>lsizes t) = \<acute>i t\<rbrace>"

lemma mp_free_precond4_1_stb : "stable (mp_free_precond4_1 t b) (Mem_pool_free_rely t)"
  apply(rule stable_int2)
  using mp_free_precond4_0_stb apply simp
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI)+ apply(rule impI)
  apply(simp add:Mem_pool_free_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
done

abbreviation "mp_free_precond4_2 t b \<equiv> 
  mp_free_precond4_1 t b \<inter> \<lbrace>\<acute>i t \<le> level b \<rbrace>"

lemma mp_free_precond4_2_stb : "stable (mp_free_precond4_2 t b) (Mem_pool_free_rely t)" 
  apply(rule stable_int2)
  using mp_free_precond4_1_stb apply simp
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI)+ apply(rule impI)
  apply(simp add:Mem_pool_free_rely_def lvars_nochange_rel_def lvars_nochange_def) by smt

abbreviation "mp_free_precond4_3 t b \<equiv> 
  mp_free_precond4_0 t b \<inter> (\<lbrace>\<acute>i t \<le> level b \<rbrace> \<inter> \<lbrace>length (\<acute>lsizes t) = \<acute>i t + 1\<rbrace>)"

lemma mp_free_precond4_3_stb : "stable (mp_free_precond4_3 t b) (Mem_pool_free_rely t)" 
  apply(rule stable_int2)
  using mp_free_precond4_0_stb apply simp
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI)+ apply(rule impI)
  apply(simp add:Mem_pool_free_rely_def lvars_nochange_rel_def lvars_nochange_def) by smt

abbreviation "mp_free_precond5_ext t b \<equiv>
  \<lbrace>(\<forall>ii<length (\<acute>lsizes t). \<acute>lsizes t ! ii = (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))) div (4 ^ ii))
                             \<and> length (\<acute>lsizes t) > level b\<rbrace>"


(*abbreviation "mp_free_precond5 t b \<equiv> 
  mp_free_precond3 t b \<inter> \<lbrace>(\<forall>ii<length (\<acute>lsizes t). \<acute>lsizes t ! ii = (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))) div (4 ^ ii))
                             \<and> \<acute>i t > level b \<and> length (\<acute>lsizes t) = \<acute>i t\<rbrace>"*)
abbreviation "mp_free_precond5 t b \<equiv> mp_free_precond3 t b \<inter> mp_free_precond5_ext t b"
term "mp_free_precond5 t b"

lemma mp_free_precond5_ext_stb: 
  "stable (mp_free_precond5_ext t b) (Mem_pool_free_rely t)"
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_free_rely_def ALIGN4_def) 
    apply(simp add:gvars_conf_stable_def gvars_conf_def)
    apply(case_tac "x = y") apply simp
    apply clarify apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
done

lemma mp_free_precond5_stb : "stable (mp_free_precond5 t b) (Mem_pool_free_rely t)"
apply(rule stable_int2)
  using mp_free_precond3_stb apply simp
  using mp_free_precond5_ext_stb apply blast
done
   
abbreviation "mp_free_precond6 t b \<equiv> 
  mp_free_precond5 t b \<inter> \<lbrace>\<acute>free_block_r t = True\<rbrace>"

lemma mp_free_precond6_stb : "stable (mp_free_precond6 t b) (Mem_pool_free_rely t)" 
  apply(rule stable_int2)
  using mp_free_precond5_stb apply simp
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI)+ apply(rule impI)
  apply(simp add:Mem_pool_free_rely_def lvars_nochange_rel_def lvars_nochange_def) by auto

abbreviation "mp_free_precond7 t b \<equiv> 
  mp_free_precond6 t b \<inter> \<lbrace>\<acute>bn t = block b\<rbrace>"

lemma mp_free_precond7_stb : "stable (mp_free_precond7 t b) (Mem_pool_free_rely t)" 
  apply(rule stable_int2)
  using mp_free_precond6_stb apply simp
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI)+ apply(rule impI)
  apply(simp add:Mem_pool_free_rely_def lvars_nochange_rel_def lvars_nochange_def) by smt

abbreviation "mp_free_precond8 t b \<equiv> 
  mp_free_precond1_0 t b \<inter> \<lbrace>level b < length (\<acute>lsizes t)
     \<and> (\<forall>ii<length (\<acute>lsizes t). \<acute>lsizes t ! ii = (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))) div (4 ^ ii))
     \<and> \<acute>bn t < length (bits (levels (\<acute>mem_pool_info (pool b))!(\<acute>lvl t)))
     \<and> \<acute>bn t = (block b) div (4 ^ (level b - \<acute>lvl t)) 
     \<and> \<acute>lvl t \<le> level b
     \<and> (\<acute>free_block_r t \<longrightarrow> 
          (\<exists>blk. \<acute>freeing_node t = Some blk \<and> pool blk = pool b \<and> level blk = \<acute>lvl t \<and> block blk = \<acute>bn t)
        \<and> \<acute>alloc_memblk_data_valid (pool b) (the (\<acute>freeing_node t)))
     \<and> (\<not> \<acute>free_block_r t \<longrightarrow> \<acute>freeing_node t = None)
     (*\<and> ((if \<acute>freeing_node t \<noteq> None then \<acute>lvl t + 1 else 0) > 0 
          \<longrightarrow> \<acute>free_block_r t)*) (* this cond is implied by upper conds *) \<rbrace>"

(* 
var v = (if \<acute>freeing_node t \<noteq> None 1 else 0) + \<acute>lvl t 
the v decrease in each loop
*)
(*abbreviation "mp_free_precond8_inv t b \<alpha> \<equiv> 
  mp_free_precond8 t b \<inter> \<lbrace> \<alpha> = (if \<acute>freeing_node t \<noteq> None then 1 else 0) + \<acute>lvl t \<rbrace>"*)
abbreviation "mp_free_precond8_inv t b \<alpha> \<equiv> 
  mp_free_precond8 t b \<inter> \<lbrace> \<alpha> = (if \<acute>freeing_node t \<noteq> None then \<acute>lvl t + 1 else 0) \<rbrace>"


lemma inv_\<alpha>gt0_imp_looppre: 
"mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace> \<subseteq> mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>" 
by auto

lemma looppre_imp_exist_\<alpha>gt0:
"x \<in> mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace> \<Longrightarrow> \<exists>\<alpha>. x \<in> mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>"
by clarsimp

lemma "x \<in> mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace> \<Longrightarrow> x \<in> mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>"
using inv_\<alpha>gt0_imp_looppre[of t b \<alpha>] 
      subsetI[of "mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>"
                 "mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>"]
by blast


lemma loopbody_sat_invterm_imp_inv_post:
"\<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, rely, guar, mp_free_precond8_inv t b (\<alpha> - 1)]
 \<Longrightarrow> \<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, rely, guar,mp_free_precond8 t b]"
using Conseq [of "mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>" "mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>"
          rely rely guar guar "mp_free_precond8_inv t b (\<alpha> - 1)"
          "mp_free_precond8 t b" P] by blast


lemma stm8_inv_imp_prepost: 
" (\<forall>\<alpha>. \<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, rely, guar, mp_free_precond8_inv t b (\<alpha> - 1)])
  \<Longrightarrow> \<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>, rely, guar,mp_free_precond8 t b]"

apply(rule subst[where s="\<forall>v. v\<in>mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace> \<longrightarrow> 
      \<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [{v}, rely, guar,mp_free_precond8 t b]" and 
      t="\<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>, rely, guar,mp_free_precond8 t b]"])
  using allpre_eq_pre[of "mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>"
                          P rely guar "mp_free_precond8 t b"] apply blast

apply(rule allI) apply(rule impI)
apply(subgoal_tac "\<exists>\<alpha>. v \<in> mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>")
  prefer 2 using looppre_imp_exist_\<alpha>gt0 apply blast

apply(erule exE) 

 using sat_pre_imp_allinpre[of P _ rely guar "mp_free_precond8 t b"] 
    loopbody_sat_invterm_imp_inv_post apply blast
done


lemma loopbody_sat_invterm_imp_inv_post2:
"\<exists>\<beta><\<alpha>. \<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, rely, guar, mp_free_precond8_inv t b \<beta>]
 \<Longrightarrow>  \<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, rely, guar,mp_free_precond8 t b]"
using Conseq [of "mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>" "mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>"
          rely rely guar guar "mp_free_precond8_inv t b _"
          "mp_free_precond8 t b" P] by blast

lemma stm8_inv_imp_prepost2: 
" (\<forall>\<alpha>. \<exists>\<beta><\<alpha>. \<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, rely, guar, mp_free_precond8_inv t b \<beta>])
  \<Longrightarrow> \<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>, rely, guar,mp_free_precond8 t b]"

apply(rule subst[where s="\<forall>v. v\<in>mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace> \<longrightarrow> 
      \<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [{v}, rely, guar,mp_free_precond8 t b]" and 
      t="\<Gamma> \<turnstile>\<^sub>I P sat\<^sub>p [mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>, rely, guar,mp_free_precond8 t b]"])
  using allpre_eq_pre[of "mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>"
                          P rely guar "mp_free_precond8 t b"] apply blast

apply(rule allI) apply(rule impI)
apply(subgoal_tac "\<exists>\<alpha>. v \<in> mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>")
  prefer 2 using looppre_imp_exist_\<alpha>gt0 apply blast

apply(erule exE) 

 using sat_pre_imp_allinpre[of P _ rely guar "mp_free_precond8 t b"] 
    loopbody_sat_invterm_imp_inv_post apply blast
done

lemma stm8_loopinv0: "mp_free_precond8_inv t b 0 \<subseteq> \<lbrace>\<not> \<acute>free_block_r t\<rbrace>"
by auto

lemma stm8_loopinv_\<alpha>: "\<alpha> > 0 \<Longrightarrow> mp_free_precond8_inv t b \<alpha> \<subseteq> \<lbrace>\<acute>free_block_r t\<rbrace>"
by auto

lemma inv_\<alpha>eq0_eq_looppre: 
"mp_free_precond8_inv t b 0 = mp_free_precond8 t b \<inter> \<lbrace>\<not> \<acute>free_block_r t\<rbrace>" 
by auto

term "mp_free_precond8 t b"

lemma alloc_memblk_data_valid_stb_free:
  "alloc_memblk_data_valid x (pool b) (the (freeing_node x t)) \<Longrightarrow>
     (x, y) \<in> lvars_nochange_rel t \<Longrightarrow>
     (x, y) \<in> gvars_conf_stable \<Longrightarrow>
    alloc_memblk_data_valid y (pool b) (the (freeing_node y t))"
  apply(subgoal_tac "blk x t = blk y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "buf (mem_pool_info x (pool b)) = buf (mem_pool_info y (pool b))")
    prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "lsizes x t = lsizes y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "free_l x t = free_l y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "max_sz (mem_pool_info x (pool b)) = max_sz (mem_pool_info y (pool b))")
    prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "freeing_node x t = freeing_node y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def) 
  apply (simp add: gvars_conf_def gvars_conf_stable_def) 
done

lemma mp_free_precond8_stb : "stable (mp_free_precond8 t b) (Mem_pool_free_rely t)" 
  apply(rule stable_int2) apply(rule stable_int2)

  apply(simp add:stable_def)
  apply clarify
  apply(rule conjI) 
    using stable_inv_free_rely apply blast
    apply(simp add: Mem_pool_free_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt

  apply(simp add:stable_def)
  apply clarify
  apply(rule conjI) 
    apply(simp add:Mem_pool_free_rely_def gvars_conf_stable_def gvars_conf_def) apply metis
  apply(rule conjI) 
    apply(simp add:Mem_pool_free_rely_def gvars_conf_stable_def gvars_conf_def) apply metis
  apply(rule conjI) 
    apply(simp add:Mem_pool_free_rely_def gvars_conf_stable_def gvars_conf_def) apply metis
    apply(simp add: block_ptr_def ALIGN4_def lvars_nochange_rel_def lvars_nochange_def 
          gvars_conf_stable_def gvars_conf_def)
  apply(simp add:Mem_pool_free_rely_def gvars_conf_stable_def gvars_conf_def) apply metis

  apply(simp add: Mem_pool_free_rely_def stable_def)
  apply clarify
  apply(rule conjI) apply clarify
  apply(rule conjI) 
    apply(simp add: gvars_conf_stable_def gvars_conf_def lvars_nochange_rel_def lvars_nochange_def)
  apply(rule conjI) apply(simp add: ALIGN4_def lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
  apply(rule conjI) apply(simp add: ALIGN4_def lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) apply metis
  apply(rule conjI) apply(simp add: lvars_nochange_rel_def lvars_nochange_def) apply metis
  apply(rule conjI) apply(simp add: lvars_nochange_rel_def lvars_nochange_def) 
  apply(rule conjI) apply clarify 
  apply(rule conjI) apply(simp add: lvars_nochange_rel_def lvars_nochange_def) apply metis
  apply(simp add: ALIGN4_def lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)

  apply clarify apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply clarify 

done

lemma mp_free_precond8_inv_stb : "stable (mp_free_precond8_inv t b \<alpha>) (Mem_pool_free_rely t)" 
  apply(rule stable_int2)
  using mp_free_precond8_stb apply fast
  apply(unfold stable_def) apply clarify  

  apply(subgoal_tac "lvl x t = lvl y t") prefer 2
    apply(simp add:Mem_pool_free_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "freeing_node x t = freeing_node y t") prefer 2 
    apply(simp add:Mem_pool_free_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
by simp
  

lemma mp_free_precond8_inv_presv_rely: 
"s\<in>mp_free_precond8_inv t b \<alpha> \<Longrightarrow> (s,r)\<in>Mem_pool_free_rely t \<Longrightarrow> \<exists>\<beta>\<le>\<alpha>. r\<in>mp_free_precond8_inv t b \<beta>"
apply(rule exI[where x=\<alpha>]) 
apply(rule conjI) apply fast
using mp_free_precond8_inv_stb[of t b \<alpha>] apply(unfold stable_def) apply blast
done

abbreviation "mp_free_precond8_1 t b \<alpha> \<equiv> 
  mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>"

lemma mp_free_precond8_1_imp_free_block_r:
"mp_free_precond8_1 t b \<alpha> \<subseteq> \<lbrace>\<acute>free_block_r t\<rbrace>" 
  using stm8_loopinv_\<alpha> by blast

lemma mp_free_precond8_1_stb : "stable (mp_free_precond8_1 t b \<alpha>) (Mem_pool_free_rely t)"
  apply(rule stable_int2)
  using mp_free_precond8_inv_stb apply blast
  apply(simp add:stable_def)
done

abbreviation "mp_free_precond8_1' t b \<equiv> 
  mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>"

lemma mp_free_precond8_1'_stb : "stable (mp_free_precond8_1' t b) (Mem_pool_free_rely t)"
  apply(rule stable_int2)
  using mp_free_precond8_stb apply blast
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_free_rely_def lvars_nochange_rel_def lvars_nochange_def) by smt


abbreviation "mp_free_precond8_2 t b \<alpha> \<equiv> 
  mp_free_precond8_1 t b \<alpha> \<inter> \<lbrace>\<acute>lsz t = \<acute>lsizes t ! (\<acute>lvl t)\<rbrace>"

lemma mp_free_precond8_2_stb : "stable (mp_free_precond8_2 t b \<alpha>) (Mem_pool_free_rely t)"
  apply(rule stable_int2)
  using mp_free_precond8_1_stb apply blast
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_free_rely_def lvars_nochange_rel_def lvars_nochange_def) by smt

abbreviation "mp_free_precond8_3 t b \<alpha> \<equiv> 
  mp_free_precond8_2 t b \<alpha> \<inter> \<lbrace>\<acute>blk t = block_ptr (\<acute>mem_pool_info (pool b)) (\<acute>lsz t) (\<acute>bn t)\<rbrace>"

lemma mp_free_precond8_3_stb : "stable (mp_free_precond8_3 t b \<alpha>) (Mem_pool_free_rely t)"
  apply(rule stable_int2)
  using mp_free_precond8_2_stb apply blast
  apply(simp add:stable_def block_ptr_def Mem_pool_free_rely_def) apply clarify
  apply(case_tac "x = y") apply simp apply clarsimp
  apply(subgoal_tac "blk x t =  blk y t")
  apply(subgoal_tac "lsz x t =  lsz y t")
  apply(subgoal_tac "bn x t =  bn y t")
  apply(subgoal_tac "buf (mem_pool_info x (pool b)) =  buf (mem_pool_info y (pool b))")
  apply simp
  apply(simp add: gvars_conf_stable_def gvars_conf_def)
  apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(simp add: lvars_nochange_rel_def lvars_nochange_def) apply metis
done

abbreviation "mp_free_precond9 t b \<equiv> mp_free_precond1 t b"
term "mp_free_precond1 t b"

lemma mp_free_precond9_stb : "stable (mp_free_precond9 t b) (Mem_pool_free_rely t)" 
  using mp_free_precond1_stb apply auto[1]
  done

subsection \<open>proof of each statement\<close>

lemma mempool_free_stm1_inv_mempool_info:
  "inv_mempool_info Va \<and> inv_bitmap_freelist Va \<Longrightarrow>
    block b < length (bits (levels (mem_pool_info Va (pool b)) ! level b)) \<Longrightarrow>
    level b < length (levels (mem_pool_info Va (pool b))) \<Longrightarrow>
    pool b \<in> mem_pools Va \<Longrightarrow>
    get_bit (mem_pool_info Va) (pool b) (level b) (block b) = ALLOCATED \<Longrightarrow>
    inv_mempool_info
     (Va\<lparr>mem_pool_info := (mem_pool_info Va)
           (pool b := mem_pool_info Va (pool b)
              \<lparr>levels := levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>]\<rparr>),
           freeing_node := freeing_node Va(t \<mapsto> b)\<rparr>)"
 apply(simp add:inv_mempool_info_def) 
  apply(rule conjI) apply metis
  apply(rule conjI) apply metis
  apply(rule conjI) apply metis
  apply(rule conjI) apply(simp add:inv_bitmap_freelist_def) apply (simp add:Let_def) apply auto[1]
  apply(rule conjI) apply(simp add:inv_bitmap_freelist_def) apply (simp add:Let_def)
    apply(rule allI) apply(rule impI) 
    apply(subgoal_tac "(\<forall>i<length (levels (mem_pool_info Va (pool b))). 
            length (bits (levels (mem_pool_info Va (pool b)) ! i)) = n_max (mem_pool_info Va (pool b)) * 4 ^ i)")
    apply(case_tac "i = level b")
      apply auto[1] apply auto[1]
    apply(simp add:Let_def)
done

lemma mempool_free_stm1_inv_bitmap_freelist:
  "inv_cur Va \<and> inv_thd_waitq Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va \<and> inv_bitmap Va \<and> inv_aux_vars Va \<Longrightarrow>
    block b < length (bits (levels (mem_pool_info Va (pool b)) ! level b)) \<Longrightarrow>
    level b < length (levels (mem_pool_info Va (pool b))) \<Longrightarrow>
    pool b \<in> mem_pools Va \<Longrightarrow>
    get_bit (mem_pool_info Va) (pool b) (level b) (block b) = ALLOCATED \<Longrightarrow>
    inv_bitmap_freelist
     (Va\<lparr>mem_pool_info := (mem_pool_info Va)
           (pool b := mem_pool_info Va (pool b)
              \<lparr>levels := levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>]\<rparr>),
           freeing_node := freeing_node Va(t \<mapsto> b)\<rparr>)"
  apply(simp add:inv_bitmap_freelist_def)
  apply(rule allI) apply(rule impI)+ apply(simp add:Let_def)
  apply(rule conjI) apply(rule allI) apply(rule impI)
    apply(case_tac "i = level b \<and> j = block b") apply auto[1]  apply fastforce
    apply(case_tac "i \<noteq> level b") apply auto[1]
    apply(case_tac "j \<noteq> block b") apply auto[1]
    apply auto[1]

  apply(rule conjI) apply(rule allI) apply(rule impI)
    apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
    apply(case_tac "i \<noteq> level b") apply auto[1]
    apply(case_tac "j \<noteq> block b") apply auto[1]
    apply auto[1]
  apply(simp add:distinct_def)
    apply(case_tac "i = level b") apply auto[1] 
    apply auto[1]
done

lemma mempool_free_stm1_inv_bitmap:
  "inv_cur Va \<and> inv_thd_waitq Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va \<and> inv_bitmap Va \<and> inv_aux_vars Va \<Longrightarrow>
    block b < length (bits (levels (mem_pool_info Va (pool b)) ! level b)) \<Longrightarrow>
    level b < length (levels (mem_pool_info Va (pool b))) \<Longrightarrow>
    pool b \<in> mem_pools Va \<Longrightarrow>
    get_bit (mem_pool_info Va) (pool b) (level b) (block b) = ALLOCATED \<Longrightarrow>
    inv_bitmap
     (Va\<lparr>mem_pool_info := (mem_pool_info Va)
           (pool b := mem_pool_info Va (pool b)
              \<lparr>levels := levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>]\<rparr>),
           freeing_node := freeing_node Va(t \<mapsto> b)\<rparr>)"
  apply(simp add:inv_bitmap_def)
  apply(rule allI) apply(simp add:Let_def) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(rule conjI) apply(rule impI)
    apply(rule conjI) 
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "i - 1 = level b \<and> j div 4 = block b")
      apply (metis (no_types, lifting) BlockState.distinct(3) One_nat_def Suc_pred lessI nat_neq_iff nth_list_update_neq)
      apply(rule impI) 
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (i - Suc NULL)) ! (j div 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (i - Suc NULL)) ! (j div 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              One_nat_def nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    
    apply(rule impI)
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> j * 4 = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! (j * 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! (j * 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> Suc (j * 4) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! Suc (j * 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! Suc (j * 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> Suc (Suc (j * 4)) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! Suc (Suc (j * 4))
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! Suc (Suc (j * 4))")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)

      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> (j * 4 + 3) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! (j * 4 + 3)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! (j * 4 + 3)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)

  apply(rule conjI) apply(rule impI)
    apply(rule conjI) apply(rule impI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "i - 1 = level b \<and> j div 4 = block b")
      apply (metis (no_types, lifting) BlockState.distinct(3) One_nat_def Suc_pred lessI nat_neq_iff nth_list_update_neq)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (i - Suc NULL)) ! (j div 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (i - Suc NULL)) ! (j div 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              One_nat_def nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(rule impI) 
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> j * 4 = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! (j * 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! (j * 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> Suc (j * 4) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! Suc (j * 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! Suc (j * 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> Suc (Suc (j * 4)) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! Suc (Suc (j * 4))
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! Suc (Suc (j * 4))")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)

      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> (j * 4 + 3) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! (j * 4 + 3)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! (j * 4 + 3)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)

  
  apply(rule conjI) apply(rule impI)
    apply(rule conjI) apply(rule impI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "i - 1 = level b \<and> j div 4 = block b")
      apply (metis (no_types, lifting) BlockState.distinct(3) One_nat_def Suc_pred lessI nat_neq_iff nth_list_update_neq)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (i - Suc NULL)) ! (j div 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (i - Suc NULL)) ! (j div 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              One_nat_def nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(rule impI) 
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> j * 4 = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! (j * 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! (j * 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> Suc (j * 4) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! Suc (j * 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! Suc (j * 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> Suc (Suc (j * 4)) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! Suc (Suc (j * 4))
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! Suc (Suc (j * 4))")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)

      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> (j * 4 + 3) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! (j * 4 + 3)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! (j * 4 + 3)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)

  
  apply(rule conjI) apply(rule impI)
    apply(rule conjI) apply(rule impI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "i - 1 = level b \<and> j div 4 = block b")
      apply (metis (no_types, lifting) BlockState.distinct(3) One_nat_def Suc_pred lessI nat_neq_iff nth_list_update_neq)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (i - Suc NULL)) ! (j div 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (i - Suc NULL)) ! (j div 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              One_nat_def nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(rule impI) 
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> j * 4 = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! (j * 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! (j * 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> Suc (j * 4) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! Suc (j * 4)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! Suc (j * 4)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(rule conjI)
      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> Suc (Suc (j * 4)) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! Suc (Suc (j * 4))
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! Suc (Suc (j * 4))")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)

      apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
      apply(case_tac "Suc i = level b \<and> (j * 4 + 3) = block b")
      apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                  = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! (j * 4 + 3)
                  = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! (j * 4 + 3)")
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
              length_list_update nth_list_update_eq nth_list_update_neq)
      apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
               nth_list_update_eq nth_list_update_neq)
      apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
              Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)

  apply(rule conjI)
    apply(rule impI)+
    apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
    apply(case_tac "i - 1 = level b \<and> j div 4 = block b")
    apply (metis (no_types, lifting) BlockState.distinct(3) One_nat_def Suc_pred lessI nat_neq_iff nth_list_update_neq)
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (i - Suc NULL)) ! (j div 4)
                = bits (levels (mem_pool_info Va (pool b)) ! (i - Suc NULL)) ! (j div 4)")
    apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
            length_list_update nth_list_update_eq nth_list_update_neq)
    apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
            One_nat_def nth_list_update_eq nth_list_update_neq)
    apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
            Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
  
  apply(rule conjI)
  apply(rule impI)+
  apply(rule conjI)
    apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
    apply(case_tac "Suc i = level b \<and> j * 4 = block b")
    apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! (j * 4)
                = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! (j * 4)")
    apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
            length_list_update nth_list_update_eq nth_list_update_neq)
    apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
             nth_list_update_eq nth_list_update_neq)
    apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
            Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
  apply(rule conjI)
    apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
    apply(case_tac "Suc i = level b \<and> Suc (j * 4) = block b")
    apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! Suc (j * 4)
                = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! Suc (j * 4)")
    apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
            length_list_update nth_list_update_eq nth_list_update_neq)
    apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
             nth_list_update_eq nth_list_update_neq)
    apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
            Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
  apply(rule conjI)
    apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
    apply(case_tac "Suc i = level b \<and> Suc (Suc (j * 4)) = block b")
    apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! Suc (Suc (j * 4))
                = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! Suc (Suc (j * 4))")
    apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
            length_list_update nth_list_update_eq nth_list_update_neq)
    apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
             nth_list_update_eq nth_list_update_neq)
    apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
            Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)

    apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
    apply(case_tac "Suc i = level b \<and> (j * 4 + 3) = block b")
    apply (metis BlockState.distinct(5) less_Suc_eq nth_list_update_neq order_less_irrefl)
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (Suc i)) ! (j * 4 + 3)
                = bits (levels (mem_pool_info Va (pool b)) ! (Suc i)) ! (j * 4 + 3)")
    apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
            length_list_update nth_list_update_eq nth_list_update_neq)
    apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
             nth_list_update_eq nth_list_update_neq)
    apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
            Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)

  apply(rule impI)+
    apply(case_tac "i = level b \<and> j = block b") apply auto[1] 
    apply(case_tac "i - 1 = level b \<and> j div 4 = block b") apply auto[1] 
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! i) ! j 
                = bits (levels (mem_pool_info Va (pool b)) ! i) ! j")
      prefer 2 apply (metis (no_types, lifting) Mem_pool_lvl.cases Mem_pool_lvl.simps(1) 
            Mem_pool_lvl.simps(4) nth_list_update_eq nth_list_update_neq)
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b))
               [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                  \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] ! (i - 1)) ! (j div 4)
                = bits (levels (mem_pool_info Va (pool b)) ! (i - 1)) ! (j div 4)")
      prefer 2 apply (metis Mem_pool_lvl.cases Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) 
             nth_list_update_eq nth_list_update_neq)
    apply(subgoal_tac "bits (levels (mem_pool_info Va (pool b)) ! (i - Suc NULL)) ! (j div 4) \<noteq> DIVIDED")
      prefer 2 apply(subgoal_tac "length (bits (levels (mem_pool_info Va (pool b))
                             [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                                \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>] !
                             i)) = length (bits (levels (mem_pool_info Va (pool b)) ! i))")
        prefer 2 apply(case_tac "i = level b")
          apply auto[1] apply auto[1]
        apply simp

    apply simp
done

lemma mempool_free_stm1_inv_auxvars:
  "inv_cur Va \<and> inv_thd_waitq Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va \<and> inv_bitmap Va \<and> inv_aux_vars Va \<Longrightarrow>
    block b < length (bits (levels (mem_pool_info Va (pool b)) ! level b)) \<Longrightarrow>
    level b < length (levels (mem_pool_info Va (pool b))) \<Longrightarrow>
    pool b \<in> mem_pools Va \<Longrightarrow>
    data b = block_ptr (mem_pool_info Va (pool b)) (ALIGN4 (max_sz (mem_pool_info Va (pool b))) div 4 ^ level b) (block b) \<Longrightarrow>
    get_bit (mem_pool_info Va) (pool b) (level b) (block b) = ALLOCATED \<Longrightarrow>
    allocating_node Va t = None \<Longrightarrow>
    freeing_node Va t = None \<Longrightarrow>
    inv_aux_vars
     (Va\<lparr>mem_pool_info := (mem_pool_info Va)
           (pool b := mem_pool_info Va (pool b)
              \<lparr>levels := levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>]\<rparr>),
         freeing_node := freeing_node Va(t \<mapsto> b)\<rparr>)"
  apply(unfold inv_aux_vars_def)
  apply(rule conjI) (* (\<forall>t n. freeing_node s t = Some n \<longrightarrow> get_bit (mem_pool_info s) (pool n) (level n) (block n) = FREEING) *)
    apply clarify
    apply(case_tac "ta = t") apply auto[1] 
    apply(subgoal_tac "\<not>(pool n = pool b \<and> level n = level b \<and> block n = block b)")
    apply(subgoal_tac "freeing_node
             (Va\<lparr>mem_pool_info := (mem_pool_info Va)
                   (pool b := mem_pool_info Va (pool b)
                      \<lparr>levels := levels (mem_pool_info Va (pool b))
                         [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                            \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>]\<rparr>),
                   freeing_node := freeing_node Va(t \<mapsto> b)\<rparr>) ta = freeing_node Va ta")
    apply(subgoal_tac "get_bit (mem_pool_info Va) (pool n) (level n) (block n) = FREEING")
    apply(subgoal_tac "get_bit (mem_pool_info Va) (pool n) (level n) (block n) = 
            get_bit
             (mem_pool_info
               (Va\<lparr>mem_pool_info := (mem_pool_info Va)
                     (pool b := mem_pool_info Va (pool b)
                        \<lparr>levels := levels (mem_pool_info Va (pool b))
                           [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                              \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>]\<rparr>),
                     freeing_node := freeing_node Va(t \<mapsto> b)\<rparr>))
             (pool n) (level n) (block n)")
    apply auto[1] 
      apply(case_tac "\<not> pool n = pool b") apply simp
      apply(case_tac "\<not> level n = level b") apply simp
      apply(case_tac "\<not> block n = block b") apply simp apply simp
    apply auto[1] apply auto[1] 
      
    apply(subgoal_tac "freeing_node Va ta = Some n") prefer 2 apply auto[1]
    apply fastforce
    
  apply(rule conjI) (* (\<forall>n. get_bit (mem_pool_info s) (pool n) (level n) (block n) = FREEING \<and> mem_block_addr_valid s n 
                          \<longrightarrow> (\<exists>t. freeing_node s t = Some n)) *)
    apply clarify
    apply(case_tac "\<not>(pool n = pool b \<and> level n = level b \<and> block n = block b)")
      apply(subgoal_tac "get_bit (mem_pool_info Va) (pool n) (level n) (block n) = FREEING")
        prefer 2 apply auto[1]
          using set_bit_def set_bit_get_bit_neq apply auto[1]
          using set_bit_def set_bit_get_bit_neq apply auto[1] 
      apply(subgoal_tac "mem_block_addr_valid Va n")
        prefer 2 using mem_block_addr_valid_def apply auto[1]
      apply(subgoal_tac "\<exists>t'. t' \<noteq> t \<and> freeing_node Va t' = Some n")
        prefer 2 apply (metis option.discI)
      apply auto[1]

      apply(subgoal_tac "data b = data n")
        prefer 2 apply(simp add:block_ptr_def mem_block_addr_valid_def inv_mempool_info_maxsz_align4)
        apply auto[1]

  apply(rule conjI) (* (\<forall>t n. allocating_node s t = Some n 
                          \<longrightarrow> get_bit (mem_pool_info s) (pool n) (level n) (block n) = ALLOCATING) *)
    apply clarify
    apply(case_tac "ta = t") apply auto[1] 
    apply(subgoal_tac "allocating_node Va ta = Some n")
      prefer 2 apply auto[1]
    apply(subgoal_tac "get_bit_s Va (pool n) (level n) (block n) = ALLOCATING")
      prefer 2 apply auto[1]
    apply(case_tac "\<not>(pool n = pool b \<and> level n = level b \<and> block n = block b)")
      apply(case_tac "\<not> pool n = pool b") apply simp
      apply(case_tac "\<not> level n = level b") apply force
      apply(case_tac "\<not> block n = block b") apply force apply simp
    apply fastforce
    
  apply(rule conjI) (* \<forall>n. get_bit (mem_pool_info s) (pool n) (level n) (block n) = ALLOCATING \<and> mem_block_addr_valid s n 
                        \<longrightarrow> (\<exists>t. allocating_node s t = Some n) *)
    apply clarify 
    apply(case_tac "\<not>(pool n = pool b \<and> level n = level b \<and> block n = block b)")
      apply(subgoal_tac "get_bit (mem_pool_info Va) (pool n) (level n) (block n) = ALLOCATING")
        prefer 2 apply auto[1]
          using set_bit_def set_bit_get_bit_neq apply auto[1]
          using set_bit_def set_bit_get_bit_neq apply auto[1] 
      apply(subgoal_tac "mem_block_addr_valid Va n")
        prefer 2 using mem_block_addr_valid_def apply auto[1]
      apply(subgoal_tac "\<exists>t'. t' \<noteq> t \<and> allocating_node Va t' = Some n")
        prefer 2 apply (metis option.discI)
      apply auto[1]

      apply(subgoal_tac "data b = data n")
        prefer 2 apply(simp add:block_ptr_def mem_block_addr_valid_def inv_mempool_info_maxsz_align4)
        apply auto[1]
    
  apply(rule conjI) (* \<forall>t1 t2 n1 n2. t1 \<noteq> t2 \<and> freeing_node s t1 = Some n1 \<and> freeing_node s t2 = Some n2 
                        \<longrightarrow> \<not>(pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2) *)
    apply clarify
    apply(case_tac "t1 \<noteq> t \<and> t2 \<noteq> t")
      apply auto[1]
      apply(case_tac "t1 = t")
        apply clarify
        apply(subgoal_tac "freeing_node Va t2 = Some n2")
          prefer 2 apply auto[1]
        apply(subgoal_tac "b = n1")
          prefer 2 apply auto[1]
        apply simp

      apply(case_tac "t2 = t")
        apply clarify
        apply(subgoal_tac "freeing_node Va t1 = Some n1")
          prefer 2 apply auto[1]
        apply(subgoal_tac "b = n2")
          prefer 2 apply auto[1]
        apply fastforce

      apply simp

  apply(rule conjI) (* \<forall>t1 t2 n1 n2. t1 \<noteq> t2 \<and> allocating_node s t1 = Some n1 \<and> allocating_node s t2 = Some n2 
                        \<longrightarrow> \<not>(pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2) *)
    apply clarify
    apply(case_tac "t1 \<noteq> t \<and> t2 \<noteq> t")
      apply auto[1]
      apply(case_tac "t1 = t")
        apply clarify
        apply(subgoal_tac "freeing_node Va t2 = Some n2")
          prefer 2 apply auto[1]
        apply(subgoal_tac "b = n1")
          prefer 2 apply auto[1]
        apply simp

      apply(case_tac "t2 = t")
        apply clarify
        apply(subgoal_tac "freeing_node Va t1 = Some n1")
          prefer 2 apply auto[1]
        apply(subgoal_tac "b = n2")
          prefer 2 apply auto[1]
        apply fastforce

      apply simp

  (* \<forall>t1 t2 n1 n2. allocating_node s t1 = Some n1 \<and> freeing_node s t2 = Some n2 
                        \<longrightarrow> \<not>(pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2) *)
  apply clarify
    apply(case_tac "t1 \<noteq> t \<and> t2 \<noteq> t")
      apply auto[1]
      apply(case_tac "t1 = t")
        apply clarify
        apply(subgoal_tac "freeing_node Va t2 = Some n2")
          prefer 2 apply auto[1]
        apply(subgoal_tac "b = n1")
          prefer 2 apply auto[1]
        apply simp

      apply(case_tac "t2 = t")
        apply clarify
        apply(subgoal_tac "allocating_node Va t1 = Some n1")
          prefer 2 apply auto[1]
        apply(subgoal_tac "b = n2")
          prefer 2 apply auto[1]
        apply fastforce

      apply simp
done

lemma mempool_free_stm1_inv_lvl0:
  "inv_cur Va \<and> inv_thd_waitq Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va 
   \<and> inv_bitmap Va \<and> inv_aux_vars Va \<and> inv_bitmap0 Va \<Longrightarrow>
    block b < length (bits (levels (mem_pool_info Va (pool b)) ! level b)) \<Longrightarrow>
    level b < length (levels (mem_pool_info Va (pool b))) \<Longrightarrow>
    pool b \<in> mem_pools Va \<Longrightarrow>
    data b = block_ptr (mem_pool_info Va (pool b)) (ALIGN4 (max_sz (mem_pool_info Va (pool b))) div 4 ^ level b) (block b) \<Longrightarrow>
    get_bit (mem_pool_info Va) (pool b) (level b) (block b) = ALLOCATED \<Longrightarrow>
    allocating_node Va t = None \<Longrightarrow>
    freeing_node Va t = None \<Longrightarrow>
    inv_bitmap0
     (Va\<lparr>mem_pool_info := (mem_pool_info Va)
           (pool b := mem_pool_info Va (pool b)
              \<lparr>levels := levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>]\<rparr>),
         freeing_node := freeing_node Va(t \<mapsto> b)\<rparr>)"
apply(simp add: inv_bitmap0_def Let_def)
apply clarsimp 
apply(case_tac "level b = 0") 
  apply(case_tac "block b = i") apply auto[1] apply simp
  apply simp
done
  
lemma mempool_free_stm1_inv_lvln:
  "inv_cur Va \<and> inv_thd_waitq Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va 
   \<and> inv_bitmap Va \<and> inv_aux_vars Va \<and> inv_bitmapn Va \<Longrightarrow>
    block b < length (bits (levels (mem_pool_info Va (pool b)) ! level b)) \<Longrightarrow>
    level b < length (levels (mem_pool_info Va (pool b))) \<Longrightarrow>
    pool b \<in> mem_pools Va \<Longrightarrow>
    data b = block_ptr (mem_pool_info Va (pool b)) (ALIGN4 (max_sz (mem_pool_info Va (pool b))) div 4 ^ level b) (block b) \<Longrightarrow>
    get_bit (mem_pool_info Va) (pool b) (level b) (block b) = ALLOCATED \<Longrightarrow>
    allocating_node Va t = None \<Longrightarrow>
    freeing_node Va t = None \<Longrightarrow>
    inv_bitmapn
     (Va\<lparr>mem_pool_info := (mem_pool_info Va)
           (pool b := mem_pool_info Va (pool b)
              \<lparr>levels := levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>]\<rparr>),
         freeing_node := freeing_node Va(t \<mapsto> b)\<rparr>)"
apply(simp add: inv_bitmapn_def Let_def)
apply clarsimp 
apply(case_tac "level b = length (levels (mem_pool_info Va (pool b))) - 1") 
  apply(case_tac "block b = i") apply auto[1] apply simp
  apply simp
done
  
lemma mempool_free_stm1_inv_lvls_not4free:
  "inv_cur Va \<and> inv_thd_waitq Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va 
   \<and> inv_bitmap Va \<and> inv_aux_vars Va \<and> inv_bitmap_not4free Va \<Longrightarrow>
    block b < length (bits (levels (mem_pool_info Va (pool b)) ! level b)) \<Longrightarrow>
    level b < length (levels (mem_pool_info Va (pool b))) \<Longrightarrow>
    pool b \<in> mem_pools Va \<Longrightarrow>
    data b = block_ptr (mem_pool_info Va (pool b)) (ALIGN4 (max_sz (mem_pool_info Va (pool b))) div 4 ^ level b) (block b) \<Longrightarrow>
    get_bit (mem_pool_info Va) (pool b) (level b) (block b) = ALLOCATED \<Longrightarrow>
    allocating_node Va t = None \<Longrightarrow>
    freeing_node Va t = None \<Longrightarrow>
    inv_bitmap_not4free
     (Va\<lparr>mem_pool_info := (mem_pool_info Va)
           (pool b := mem_pool_info Va (pool b)
              \<lparr>levels := levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>]\<rparr>),
         freeing_node := freeing_node Va(t \<mapsto> b)\<rparr>)"
apply(simp add: inv_bitmap_not4free_def Let_def partner_bits_def)
apply clarsimp
apply(case_tac "level b = i") prefer 2 apply auto[1]
  apply(case_tac "block b = j div 4 * 4") apply auto[1] 
  apply(case_tac "block b = j div 4 * 4 + 1") apply auto[1] 
  apply(case_tac "block b = j div 4 * 4 + 2") apply auto[1] 
  apply(case_tac "block b = j div 4 * 4 + 3") apply auto[1] 
  
  apply simp
done
  

lemma mempool_free_smt1_inv:
  "inv Va \<Longrightarrow>
    block b < length (bits (levels (mem_pool_info Va (pool b)) ! level b)) \<Longrightarrow>
    level b < length (levels (mem_pool_info Va (pool b))) \<Longrightarrow>
    pool b \<in> mem_pools Va \<Longrightarrow>
    data b = block_ptr (mem_pool_info Va (pool b)) (ALIGN4 (max_sz (mem_pool_info Va (pool b))) div 4 ^ level b) (block b) \<Longrightarrow>
    get_bit (mem_pool_info Va) (pool b) (level b) (block b) = ALLOCATED \<Longrightarrow>
    allocating_node Va t = None \<Longrightarrow>
    freeing_node Va t = None \<Longrightarrow>
    inv (Va\<lparr>mem_pool_info := (mem_pool_info Va)
           (pool b := mem_pool_info Va (pool b)
              \<lparr>levels := levels (mem_pool_info Va (pool b))
                 [level b := (levels (mem_pool_info Va (pool b)) ! level b)
                    \<lparr>bits := bits (levels (mem_pool_info Va (pool b)) ! level b)[block b := FREEING]\<rparr>]\<rparr>),
           freeing_node := freeing_node Va(t \<mapsto> b)\<rparr>)"
  apply(simp add:inv_def)
  apply(rule conjI) apply(simp add:inv_cur_def Mem_pool_free_guar_def)
  apply(rule conjI) apply(simp add:inv_thd_waitq_def) 
        apply(rule conjI) apply clarify  apply metis 
        apply clarify  apply metis 
  apply(rule conjI) using mempool_free_stm1_inv_mempool_info apply auto[1]
  apply(rule conjI) using mempool_free_stm1_inv_bitmap_freelist apply auto[1]
  apply(rule conjI) using mempool_free_stm1_inv_bitmap apply auto[1]
  apply(rule conjI) using mempool_free_stm1_inv_auxvars apply auto[1]
  apply(rule conjI) using mempool_free_stm1_inv_lvl0 apply auto[1]
  apply(rule conjI) using mempool_free_stm1_inv_lvln apply auto[1]
                    using mempool_free_stm1_inv_lvls_not4free apply auto[1]
done

lemma mempool_free_stm1_h1:
  "Mem_pool_free_pre t \<inter>
          \<lbrace>pool b \<in> \<acute>mem_pools \<and>
           level b < length (levels (\<acute>mem_pool_info (pool b))) \<and>
           block b < length (bits (levels (\<acute>mem_pool_info (pool b)) ! level b)) \<and>
           data b =
           block_ptr (\<acute>mem_pool_info (pool b)) (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ level b) (block b)\<rbrace> \<inter>
          \<lbrace>\<acute>cur = Some t\<rbrace> \<inter>
          {Va} \<inter>
          \<lbrace>\<acute>get_bit_s (pool b) (level b) (block b) = ALLOCATED\<rbrace> \<inter>
          {Va} \<noteq>
          {} \<Longrightarrow>
   \<Gamma> \<turnstile>\<^sub>I Some (\<acute>mem_pool_info := set_bit_freeing \<acute>mem_pool_info (pool b) (level b) (block b);;
             \<acute>freeing_node := \<acute>freeing_node(t \<mapsto>
             b)) sat\<^sub>p [Mem_pool_free_pre t \<inter>
                       \<lbrace>pool b \<in> \<acute>mem_pools \<and>
                        level b < length (levels (\<acute>mem_pool_info (pool b))) \<and>
                        block b < length (bits (levels (\<acute>mem_pool_info (pool b)) ! level b)) \<and>
                        data b =
                        block_ptr (\<acute>mem_pool_info (pool b)) (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ level b)
                         (block b)\<rbrace> \<inter>
                       \<lbrace>\<acute>cur = Some t\<rbrace> \<inter>
                       {Va} \<inter>
                       \<lbrace>\<acute>get_bit_s (pool b) (level b) (block b) = ALLOCATED\<rbrace> \<inter>
                       {Va}, {(x, y).
                              x = y}, UNIV, \<lbrace>\<acute>(Pair Va) \<in> Mem_pool_free_guar t\<rbrace> \<inter>
                                            (\<lbrace>\<acute>invariant.inv \<and> \<acute>allocating_node t = None\<rbrace> \<inter>
                                             \<lbrace>pool b \<in> \<acute>mem_pools \<and>
                                              level b < length (levels (\<acute>mem_pool_info (pool b))) \<and>
                                              block b < length (bits (levels (\<acute>mem_pool_info (pool b)) ! level b)) \<and>
                                              data b =
                                              block_ptr (\<acute>mem_pool_info (pool b))
                                               (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ level b) (block b)\<rbrace> \<inter>
                                             mp_free_precond2_ext t b)]"
  apply clarsimp
  apply(rule Seq[where mid="{Va\<lparr>mem_pool_info := set_bit_freeing (mem_pool_info Va) (pool b) (level b) (block b)\<rparr>}"])
  apply(rule Basic)
    apply auto[1] apply(simp add:stable_def)+
  apply(rule Basic) 
    apply(simp add: set_bit_def)
    apply(rule conjI)
      apply(simp add:Mem_pool_free_guar_def)
      apply(rule disjI1)
      apply(rule conjI) 
        apply(simp add:gvars_conf_stable_def gvars_conf_def) apply auto[1]
        apply(case_tac "i = level b") apply auto[1] apply auto[1]

      apply(rule conjI)
        using mempool_free_smt1_inv apply auto[1]
      apply(simp add:lvars_nochange_def)

      apply(rule conjI)
        using mempool_free_smt1_inv apply auto[1]
      apply(simp add:block_ptr_def)

    apply(simp add:stable_def)+
done

lemma mempool_free_stm1: 
  "\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> AWAIT bits (levels (\<acute>mem_pool_info (pool b)) ! level b) ! block b = ALLOCATED THEN 
            \<acute>mem_pool_info := set_bit_freeing \<acute>mem_pool_info (pool b) (level b) (block b);;
           \<acute>freeing_node := \<acute>freeing_node (t := Some b)
            END) sat\<^sub>p 
    [mp_free_precond1 t b, Mem_pool_free_rely t, Mem_pool_free_guar t, mp_free_precond2 t b]"
  apply(simp add:stm_def)
  apply(rule Await)
  
  using mp_free_precond1_stb apply auto[1]
  using mp_free_precond2_stb apply auto[1]

  apply(rule allI)
  apply(rule Await)
    apply(simp add:stable_def) apply(auto simp add:stable_def)
    apply(case_tac "V \<noteq> Va") apply auto[1] using Emptyprecond apply blast
    apply clarsimp
      apply(case_tac "mp_free_precond1 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va} \<inter>
                     \<lbrace>get_bit \<acute>mem_pool_info (pool b) (level b) (block b) = ALLOCATED\<rbrace> \<inter>
                     {Va} = {}")
        apply simp using Emptyprecond apply auto[1]
        using mempool_free_stm1_h1 apply force
done


lemma mempool_free_stm2: 
  "\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> \<acute>need_resched := \<acute>need_resched(t := False)) sat\<^sub>p 
    [mp_free_precond2 t b, Mem_pool_free_rely t, Mem_pool_free_guar t, mp_free_precond3 t b]"
  apply(simp add:stm_def) 
  apply(rule Await) 
  using mp_free_precond2_stb apply simp
  using mp_free_precond3_stb apply simp

  apply clarify
  apply(rule Basic)  
  apply(case_tac "mp_free_precond2 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
    apply auto[1]
    apply clarsimp
    apply(rule conjI)
      apply(simp add:Guar\<^sub>f_def gvars_conf_stable_def gvars_conf_def Mem_pool_free_guar_def)
      apply(rule disjI1)
      apply(rule conjI)
        apply(subgoal_tac "(V,V\<lparr>need_resched := (need_resched V)(t := False)\<rparr>)\<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        
        apply clarify apply(simp add: lvars_nochange_def)

      apply(subgoal_tac "(V,V\<lparr>need_resched := (need_resched V)(t := False)\<rparr>)\<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)

    apply(simp add:stable_def)+ 

done

lemma mempool_free_stm3: 
  "\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> \<acute>lsizes := \<acute>lsizes(t := [ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))])) sat\<^sub>p 
    [mp_free_precond3 t b, Mem_pool_free_rely t, Mem_pool_free_guar t, mp_free_precond4 t b]"
  apply(simp add:stm_def) 
  apply(rule Await) 
  using mp_free_precond3_stb apply simp
  using mp_free_precond4_stb apply simp

  apply clarify
  apply(rule Basic)  
  apply(case_tac "mp_free_precond3 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
    apply auto[1]
    apply clarsimp
    apply(rule conjI)
      apply(simp add:Guar\<^sub>f_def gvars_conf_stable_def gvars_conf_def Mem_pool_free_guar_def)
      apply(rule disjI1)
      apply(rule conjI)
        apply(subgoal_tac "(V,V\<lparr>lsizes := (lsizes V)(t := [ALIGN4 (max_sz (mem_pool_info V (pool b)))])\<rparr>)
                          \<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)

        apply clarify apply(simp add: lvars_nochange_def)
      apply(subgoal_tac "(V,V\<lparr>lsizes := (lsizes V)(t := [ALIGN4 (max_sz (mem_pool_info V (pool b)))])\<rparr>)
                          \<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
  apply(simp add:stable_def)+  

done

lemma mempool_free_stm41_h1_1: "(n::nat) > 0 \<and> (x::nat) mod y = 0 \<Longrightarrow> n * x mod y = 0"
by auto

lemma mempool_free_stm41_h1:
  assumes p1: "i V t \<le> level b"
    and   p2: "length (lsizes V t) = i V t"
    and   p3: "inv V"
    and   p4: "\<forall>ii<i V t. lsizes V t ! ii = ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ ii"
    and   p5: "lsizes V t \<noteq> []"
    and   p6: "pool b \<in> mem_pools V"
    and   p7: "level b < length (levels (mem_pool_info V (pool b)))"
    and   p8: "block b < length (bits (levels (mem_pool_info V (pool b)) ! level b))"
    and   p9: "ii = i V t"
  shows "(lsizes V t @ [ALIGN4 (lsizes V t ! (i V t - Suc NULL) div 4)]) ! ii 
            = ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ ii"
proof -
  from p2 p9 have a0: "(lsizes V t @ [ALIGN4 (lsizes V t ! (i V t - 1) div 4)]) ! ii
                     = ALIGN4 (lsizes V t ! (i V t - 1) div 4)"
    by (metis nth_append_length) 

  from p2 p4 p5 have "lsizes V t ! (i V t - 1) div 4 = ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ (i V t - 1) div 4"
    by (metis One_nat_def diff_less_mono2 diff_zero length_greater_0_conv zero_less_Suc)
  hence a1: "lsizes V t ! (i V t - 1) div 4 = ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ (i V t)"
    by (metis One_nat_def Suc_pred div_mult2_eq length_greater_0_conv p2 p5 
          plus_1_eq_Suc power_add power_commutes power_one_right)
  
  from p6 p3 have "\<exists>n>0. max_sz (mem_pool_info V (pool b)) 
                      = (4 * n) * (4 ^ (length (levels (mem_pool_info V (pool b)))))"
    apply(simp add:inv_def inv_mempool_info_def Let_def) by auto 
  then obtain n where "n > 0 \<and> max_sz (mem_pool_info V (pool b)) 
                        = (4 * n) * (4 ^ (length (levels (mem_pool_info V (pool b)))))" by auto
  hence a2: "n > 0 \<and> max_sz (mem_pool_info V (pool b)) 
              = n * (4 ^ (length (levels (mem_pool_info V (pool b))) + 1))" by auto
  hence "max_sz (mem_pool_info V (pool b)) mod 4 = 0" by simp 
  hence a3: "ALIGN4 (max_sz (mem_pool_info V (pool b))) = max_sz (mem_pool_info V (pool b))" 
    using align40 by auto
  with a1 have a4: "lsizes V t ! (i V t - 1) div 4 = max_sz (mem_pool_info V (pool b)) div 4 ^ (i V t)" by simp
  
  from p1 p2 p7 a2 have "(max_sz (mem_pool_info V (pool b)) div 4 ^ i V t) mod 4 = 0" 
    apply(subgoal_tac "4 ^ (length (levels (mem_pool_info V (pool b))) + 1) div 4 ^ i V t mod 4 = NULL")
      prefer 2 using pow_lt_mod0[of 4 "i V t" "length (levels (mem_pool_info V (pool b)))+1" ] apply auto[1]
    apply simp using mempool_free_stm41_h1_1
      [of n "4 * 4 ^ length (levels (mem_pool_info V (pool b))) div 4 ^ i V t" 4]
    using m_mod_div mempool_free_stm41_h1_1 pow_mod_0 by force
  with a0 a1 a3 a4 p9 show ?thesis using align40 by simp
qed    

lemma mempool_free_stm41: 
  "\<Gamma> \<turnstile>\<^sub>I Some (\<acute>lsizes := \<acute>lsizes
           (t := \<acute>lsizes t @ [ALIGN4 (\<acute>lsizes t ! (\<acute>i t - 1) div 4)])) 
      sat\<^sub>p [mp_free_precond4_2 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V}, {(s, t). s = t}, UNIV, 
            \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> (mp_free_precond2 t b \<inter> \<lbrace>\<not> \<acute>need_resched t\<rbrace> \<inter>
             \<lbrace>(\<forall>ii<length (\<acute>lsizes t).
                  \<acute>lsizes t ! ii = ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ ii) \<and> \<acute>lsizes t \<noteq> []\<rbrace> \<inter>
             (\<lbrace>\<acute>i t \<le> level b\<rbrace> \<inter> \<lbrace>length (\<acute>lsizes t) = Suc (\<acute>i t)\<rbrace>))]"
  apply(rule Basic)
  apply(case_tac "mp_free_precond4_2 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
    apply simp apply clarify apply auto[1] 
    apply(simp add:Guar\<^sub>f_def gvars_conf_stable_def gvars_conf_def Mem_pool_free_guar_def) 
    apply(rule disjI1) 
    apply(rule conjI) 
      apply(subgoal_tac "(V,V\<lparr>lsizes := (lsizes V)(t := lsizes V t @ [ALIGN4 (lsizes V t ! (i V t - Suc NULL) div 4)])\<rparr>)\<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
      apply(simp add:lvars_nochange_def) 
      apply(subgoal_tac "(V,V\<lparr>lsizes := (lsizes V)(t := lsizes V t @ [ALIGN4 (lsizes V t ! (i V t - Suc NULL) div 4)])\<rparr>)\<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)

      apply(case_tac "ii < i V t") apply (simp add: nth_append) 
      apply(case_tac "ii = i V t") 
      using mempool_free_stm41_h1 apply metis
      apply simp
  by (simp add:stable_def)+ 


lemma mempool_free_stm4: 
  "\<Gamma> \<turnstile>\<^sub>I Some (FOR (t \<^enum> \<acute>i := \<acute>i(t := 1)); 
        \<acute>i t \<le> level b; 
        (t \<^enum> \<acute>i := \<acute>i(t := \<acute>i t + 1)) DO
        (t \<^enum> \<acute>lsizes := \<acute>lsizes(t := \<acute>lsizes t @ [ALIGN4 (\<acute>lsizes t ! (\<acute>i t - 1) div 4)]))
      ROF) sat\<^sub>p [mp_free_precond4 t b, Mem_pool_free_rely t, Mem_pool_free_guar t, mp_free_precond5 t b]"
  apply(rule Seq[where mid="mp_free_precond4_1 t b"])

  (* statement: t \<^enum> \<acute>i := \<acute>i(t := 1) *)
  apply(simp add:stm_def)
  apply(rule Await)
  using mp_free_precond4_stb apply simp
  using mp_free_precond4_1_stb apply simp
  apply(rule allI)
  apply(rule Basic)
  apply(case_tac "mp_free_precond4 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
    apply auto[1]
    apply(simp add:Guar\<^sub>f_def gvars_conf_stable_def gvars_conf_def Mem_pool_free_guar_def) apply auto[1]
    apply(subgoal_tac "(V,V\<lparr>i := (i V)(t := Suc NULL)\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
    apply(simp add:lvars_nochange_def) 
    apply(subgoal_tac "(V,V\<lparr>i := (i V)(t := Suc NULL)\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
  apply(simp add:stable_def)+ 

  (* statement: WHILE \<acute>i t \<le> level b DO *)
  apply(rule While)
  using mp_free_precond4_1_stb apply simp 
  apply auto[1]
  using mp_free_precond5_stb apply simp 

  apply(rule Seq[where mid="mp_free_precond4_3 t b"])
    
    (* statement: t \<^enum> \<acute>lsizes := \<acute>lsizes(t := \<acute>lsizes t @ [ALIGN4 (\<acute>lsizes t ! (\<acute>i t - 1) div 4)]) *)
    apply(simp add:stm_def)
      apply(rule Await)
      using mp_free_precond4_2_stb apply simp
      using mp_free_precond4_3_stb apply simp
      apply(rule allI) 
      using mempool_free_stm41 apply simp

    (* statement: (t \<^enum> \<acute>i := \<acute>i(t := \<acute>i t + 1)) *)
    apply(simp add:stm_def)
      apply(rule Await)
      using mp_free_precond4_3_stb apply simp
      using mp_free_precond4_1_stb apply simp  
      apply(rule allI)
      apply(rule Basic)
        apply(case_tac "mp_free_precond4_3 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
          apply auto[1] apply clarify apply(simp add:gvars_conf_stable_def gvars_conf_def Mem_pool_free_guar_def) apply auto[1]
          apply(subgoal_tac "(V,V\<lparr>i := (i V)(t := Suc (i V t))\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
          apply(simp add:lvars_nochange_def) 
          apply(subgoal_tac "(V,V\<lparr>i := (i V)(t := Suc (i V t))\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
          apply(simp add:stable_def)+ apply(simp add:Guar\<^sub>f_def Mem_pool_free_guar_def Id_def)
  (* end of statement: WHILE \<acute>i t \<le> level b DO *)

done
  
lemma mempool_free_stm5: 
  "\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> \<acute>free_block_r := \<acute>free_block_r (t := True)) 
  sat\<^sub>p [mp_free_precond5 t b, Mem_pool_free_rely t, Mem_pool_free_guar t, mp_free_precond6 t b]"
  apply(simp add:stm_def) 
  apply(rule Await) 
  using mp_free_precond5_stb apply simp
  using mp_free_precond6_stb apply simp

  apply clarify
  apply(rule Basic)  
  apply(case_tac "mp_free_precond5 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
    apply auto[1]
    apply clarsimp
    apply(rule conjI)
      apply(simp add:Guar\<^sub>f_def gvars_conf_stable_def gvars_conf_def Mem_pool_free_guar_def)
      apply(rule disjI1)
      apply(rule conjI)
        apply(subgoal_tac "(V,V\<lparr>free_block_r := (free_block_r V)(t := True)\<rparr>) \<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)

        apply clarify apply(simp add: lvars_nochange_def)
      apply(subgoal_tac "(V,V\<lparr>free_block_r := (free_block_r V)(t := True)\<rparr>) \<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
  apply(simp add:stable_def)+  
done

lemma mempool_free_stm6: 
  "\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> \<acute>bn := \<acute>bn (t := block b)) 
  sat\<^sub>p [mp_free_precond6 t b, Mem_pool_free_rely t, Mem_pool_free_guar t, mp_free_precond7 t b]"
  apply(simp add:stm_def) 
  apply(rule Await) 
  using mp_free_precond6_stb apply simp
  using mp_free_precond7_stb apply simp

  apply clarify
  apply(rule Basic)  
  apply(case_tac "mp_free_precond6 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
    apply auto[1]
    apply clarsimp
    apply(rule conjI)
      apply(simp add:Guar\<^sub>f_def gvars_conf_stable_def gvars_conf_def Mem_pool_free_guar_def)
      apply(rule disjI1)
      apply(rule conjI)
        apply(subgoal_tac "(V,V\<lparr>bn := (bn V)(t := block b)\<rparr>) \<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)

        apply clarify apply(simp add: lvars_nochange_def)
      apply(subgoal_tac "(V,V\<lparr>bn := (bn V)(t := block b)\<rparr>) \<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
  apply(simp add:stable_def)+  
done

lemma mempool_free_stm7: 
  "\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> \<acute>lvl := \<acute>lvl (t := level b)) 
  sat\<^sub>p [mp_free_precond7 t b, Mem_pool_free_rely t, Mem_pool_free_guar t, mp_free_precond8 t b]"
  apply(unfold stm_def) 
  apply(rule Await) 
  using mp_free_precond7_stb apply simp
  using mp_free_precond8_stb[of t b] apply fast

  apply clarify
  apply(rule Basic)  
  apply(case_tac "mp_free_precond7 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
    apply auto[1]
    apply clarsimp
    apply(rule conjI)
      apply(simp add:Guar\<^sub>f_def gvars_conf_stable_def gvars_conf_def Mem_pool_free_guar_def)
      apply(rule disjI1)
      apply(rule conjI)
        apply(subgoal_tac "(V,V\<lparr>lvl := (lvl V)(t := level b)\<rparr>) \<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)

        apply clarify apply(simp add: lvars_nochange_def)
      apply(rule conjI)
      apply(subgoal_tac "(V,V\<lparr>lvl := (lvl V)(t := level b)\<rparr>) \<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)

      apply auto[1]
      apply (simp add: block_ptr_def inv_maxsz_align4)
      apply (metis inv_mempool_info_def inv_def)
  apply simp
  apply(simp add:stable_def)
  using stable_id2 apply metis
done

subsection\<open>statement 8\<close>

abbreviation "free_stm8_precond1 Va t b \<equiv> Va\<lparr>mem_pool_info := set_bit_free (mem_pool_info Va) (pool b) (lvl Va t) (bn Va t)\<rparr>"
abbreviation "free_stm8_precond2 Va t b \<equiv> (free_stm8_precond1 Va t b)\<lparr>freeing_node := (freeing_node Va)(t := None)\<rparr>"
abbreviation "free_stm8_loopinv1 Va t b \<equiv> 
  {V. let minf0 = (mem_pool_info Va)(pool b);
          lvl0 = (levels minf0) ! (lvl Va t);
          minf1 = (mem_pool_info V)(pool b);
          lvl1 = (levels minf1) ! (lvl Va t) in 
      cur V = cur Va \<and> tick V = tick Va \<and> thd_state V = thd_state Va \<and> (V,Va)\<in>gvars_conf_stable
      \<and> (\<forall>p. p \<noteq> pool b \<longrightarrow> mem_pool_info V p = mem_pool_info Va p)
      \<and> (\<forall>j. j \<noteq> lvl Va t \<longrightarrow> (levels minf0)!j = (levels minf1)!j)
      \<and> (bits lvl1 = list_updates_n (bits lvl0) ((bn Va t div 4) * 4) (i V t) NOEXIST)
      \<and> (free_list lvl1 = removes (map (\<lambda>ii. block_ptr minf0 (lsz Va t) ((bn Va t div 4) * 4 + ii)) [0..<(i V t)]) (free_list lvl0))
      \<and> (wait_q minf0 = wait_q minf1)
      \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' V Va)
      \<and> freeing_node Va t = freeing_node V t \<and> allocating_node Va t = allocating_node V t \<and> free_block_r Va t = free_block_r V t
      \<and> bn Va t = bn V t \<and> lvl Va t = lvl V t \<and> lsz Va t = lsz V t \<and> lsizes Va t = lsizes V t
      \<and> i V t \<le> 4}"

lemma V_free_stm8_loopinv1: "i V t = 0 \<Longrightarrow> V \<in> free_stm8_loopinv1 V t b"
  by(simp add:Let_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def) 

abbreviation "free_stm8_precond3 Va t b \<equiv> free_stm8_loopinv1 (free_stm8_precond2 Va t b) t b"
abbreviation "free_stm8_precond4 Va t b \<equiv> free_stm8_precond3 Va t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace>"

abbreviation "free_stm8_precond30 Va t b \<equiv> free_stm8_precond3 Va t b \<inter> \<lbrace>\<acute>i t < 4\<rbrace>"
abbreviation "free_stm8_precond31 V t b \<equiv> V\<lparr>bb := (bb V) (t:=(bn V t div 4) * 4 + i V t)\<rparr>"
abbreviation "free_stm8_precond32 V t b \<equiv> 
  let minf = mem_pool_info V (pool b) in 
    V\<lparr>mem_pool_info:= (mem_pool_info V) (pool b := minf \<lparr>levels := (levels minf) 
      [lvl V t := ((levels minf) ! (lvl V t)) \<lparr>bits := (bits ((levels minf) ! (lvl V t))) [bb V t := NOEXIST]\<rparr>] \<rparr>)\<rparr>"
abbreviation "free_stm8_precond33 V t b \<equiv> 
  V\<lparr>block_pt := (block_pt V) (t:=block_ptr (mem_pool_info V (pool b)) (lsz V t) (bb V t))\<rparr>"
abbreviation "free_stm8_precond34 V t b \<equiv> 
  let minf = mem_pool_info V (pool b) in 
    V\<lparr>mem_pool_info:= (mem_pool_info V) (pool b := minf \<lparr>levels := (levels minf) 
      [lvl V t := ((levels minf) ! (lvl V t)) \<lparr>free_list := remove1 (block_pt V t) (free_list ((levels minf) ! (lvl V t)))\<rparr>] \<rparr>)\<rparr>"

lemma mempool_free_stm8_atombody_h1:
"{free_stm8_precond1 V t b} \<subseteq> \<lbrace>\<acute>(freeing_node_update (\<lambda>_. \<acute>freeing_node(t := None))) \<in> {free_stm8_precond2 V t b}\<rbrace>"
  by fastforce


lemma block_fits0_h1: "maxsz mod mm = 0 \<Longrightarrow> aa < nmax * mm \<Longrightarrow>
    maxsz div mm * aa + maxsz div mm  < Suc (nmax * maxsz)"
  apply(subgoal_tac "maxsz div mm * aa \<le> maxsz div mm * (nmax * mm - 1)")
    prefer 2 apply auto[1]
  
  by (smt Groups.add_ac(2) Groups.mult_ac(2) Groups.mult_ac(3) One_nat_def Suc_leI distrib_left 
      le_imp_less_Suc mod_div_self mult.right_neutral mult_0_right mult_Suc_right mult_less_cancel2 mult_zero_right not_le plus_nat.simps(2))
 

lemma block_fits0_h2: "(lvlt::nat) > 0 \<Longrightarrow> lvlt \<le> lvlb \<Longrightarrow> ivt < (4::nat) \<Longrightarrow> blockb < nmax * 4 ^ lvlb \<Longrightarrow>
    blockb div 4 ^ (lvlb - lvlt) div 4 * 4 + ivt < nmax * 4 ^ lvlt"
  apply(subgoal_tac "nmax > 0") prefer 2 using mult_not_zero apply fastforce
  apply(subgoal_tac "blockb div 4 ^ (lvlb - lvlt) < (nmax * 4 ^ lvlt)") prefer 2
    apply(subgoal_tac "blockb < nmax * 4 ^ (lvlt + (lvlb - lvlt)) \<and> nmax * 4 ^ lvlt \<noteq> 0") prefer 2 apply simp
    apply(subgoal_tac "\<And>n na nb. \<not> n < na * nb \<or> n div na < nb \<or> nb = NULL") 
      prefer 2
  apply (simp add: less_mult_imp_div_less mult.commute)
    apply (metis mult.commute mult.left_commute power_add)
  apply(subgoal_tac "blockb div 4 ^ (lvlb - lvlt) div 4 * 4 + 4 \<le> nmax * 4 ^ lvlt")
    prefer 2 apply(subgoal_tac "\<And>x. x < nmax * 4 ^ lvlt \<longrightarrow> x div 4 * 4 + 4 \<le> nmax * 4 ^ lvlt")
      prefer 2 apply(case_tac "x mod 4 = 0") apply auto[1] apply(rule modn0_xy_n) apply auto[1] apply auto[1] apply auto[1] apply auto[1]
                 apply auto[1] apply(rule divn_multn_addn_le) apply auto[1] apply auto[1] apply auto[1]
  apply auto
done


lemma block_fits0:
  "V \<in> mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  vt \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t < 4\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>0 < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
  free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b 
    \<in> \<lbrace>block_fits (\<acute>mem_pool_info (pool b)) (\<acute>block_pt t) (\<acute>lsz t)\<rbrace>"
  apply(unfold block_fits_def block_ptr_def buf_size_def) apply clarsimp
  apply(rule subst[where s="lsz vt" and t="lsz (let minf = mem_pool_info vt (pool b)
         in vt\<lparr>bb := (bb vt)(t := bn vt t div 4 * 4 + i vt t), mem_pool_info := (mem_pool_info vt)
                   (pool b := minf\<lparr>levels := levels minf[lvl vt t := (levels minf ! lvl vt t)
                      \<lparr>bits := bits (levels minf ! lvl vt t)[bn vt t div 4 * 4 + i vt t := NOEXIST]\<rparr>]\<rparr>)\<rparr>)"])
    apply(simp add:Let_def)
  apply(rule subst[where s="bn vt t div 4 * 4 + i vt t" and t="bb (let minf = mem_pool_info vt (pool b)
        in vt\<lparr>bb := (bb vt)(t := bn vt t div 4 * 4 + i vt t), mem_pool_info := (mem_pool_info vt)
                  (pool b := minf\<lparr>levels := levels minf[lvl vt t := (levels minf ! lvl vt t)
                  \<lparr>bits := bits (levels minf ! lvl vt t)[bn vt t div 4 * 4 + i vt t := NOEXIST]\<rparr>]\<rparr>)\<rparr>) t"])
    apply(simp add:Let_def)
  apply(rule subst[where s="n_max (mem_pool_info vt (pool b))" and t="n_max (mem_pool_info
                   (let minf = mem_pool_info vt (pool b)
                    in vt\<lparr>bb := (bb vt)(t := bn vt t div 4 * 4 + i vt t),
                            mem_pool_info := (mem_pool_info vt)
                              (pool b := minf \<lparr>levels := levels minf[lvl vt t := (levels minf ! lvl vt t)
                          \<lparr>bits := bits (levels minf ! lvl vt t)[bn vt t div 4 * 4 + i vt t := NOEXIST]\<rparr>]\<rparr>)\<rparr>)
                   (pool b))"])
    apply(simp add:Let_def)
  apply(rule subst[where s="max_sz (mem_pool_info vt (pool b))" and t="max_sz (mem_pool_info
                    (let minf = mem_pool_info vt (pool b)
                     in vt\<lparr>bb := (bb vt)(t := bn vt t div 4 * 4 + i vt t),
                             mem_pool_info := (mem_pool_info vt)
                               (pool b := minf \<lparr>levels := levels minf[lvl vt t := (levels minf ! lvl vt t)
                          \<lparr>bits := bits (levels minf ! lvl vt t)[bn vt t div 4 * 4 + i vt t := NOEXIST]\<rparr>]\<rparr>)\<rparr>)
                    (pool b))"])
    apply(simp add:Let_def)

  apply(rule subst[where s="n_max (mem_pool_info V (pool b))" and t="n_max (mem_pool_info vt (pool b))"])
    apply(simp add:Let_def set_bit_def gvars_conf_stable_def gvars_conf_def)

  apply(rule subst[where s="max_sz (mem_pool_info V (pool b))" and t="max_sz (mem_pool_info vt (pool b))"])
    apply(simp add:Let_def set_bit_def gvars_conf_stable_def gvars_conf_def)
  apply(rule subst[where s="ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t" and t="lsz vt t"])
    apply(simp add:Let_def) apply metis
  apply(rule subst[where s="block b div 4 ^ (level b - lvl V t)" and t="bn vt t"])
    apply(simp add:Let_def) apply metis
  apply(rule subst[where s="max_sz (mem_pool_info V (pool b))" and t="ALIGN4 (max_sz (mem_pool_info V (pool b)))"])
    apply(simp add: inv_def) using inv_mempool_info_maxsz_align4[rule_format,of V "pool b"] apply metis


  apply(subgoal_tac "length (bits ((levels (mem_pool_info V (pool b))) ! level b)) = (n_max (mem_pool_info V (pool b))) * 4 ^ (level b)")
    prefer 2 apply(simp add: inv_def inv_mempool_info_def Let_def)

  apply(subgoal_tac "max_sz (mem_pool_info V (pool b)) mod 4 ^ lvl V t = 0")
    prefer 2 apply(subgoal_tac "\<exists>n. max_sz (mem_pool_info V (pool b)) = (4 * n) * (4 ^ n_levels (mem_pool_info V (pool b)))")
      prefer 2 apply(simp add:inv_def) using inv_mempool_info_def[rule_format, of V] apply meson
      apply(subgoal_tac "length (levels (mem_pool_info V (pool b))) = n_levels (mem_pool_info V (pool b))")
        prefer 2 apply(simp add:inv_def inv_mempool_info_def) apply metis
    apply(simp add: inv_def inv_mempool_info_def)
    using ge_pow_mod_0[of "lvl V t" "n_levels (mem_pool_info V (pool b))"]
    apply (metis add_diff_inverse_nat add_lessD1 ge_pow_mod_0 le_antisym nat_less_le) 

  apply(subgoal_tac "block b div 4 ^ (level b - lvl V t) div 4 * 4 + i vt t < n_max (mem_pool_info V (pool b)) * 4 ^ lvl V t")
    prefer 2 apply(rule block_fits0_h2[of "lvl V t" "level b" "i vt t" "block b" "n_max (mem_pool_info V (pool b))"])
    apply blast apply blast apply blast apply linarith 
              
  apply(rule block_fits0_h1[of "max_sz (mem_pool_info V (pool b))" "4 ^ lvl V t" 
    "block b div 4 ^ (level b - lvl V t) div 4 * 4 + i vt t" "n_max (mem_pool_info V (pool b))"])
    apply blast apply blast
done

lemma block_fits1:
  "V \<in> mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  vt \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t < 4\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
  {free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b} \<inter>
                   - \<lbrace>block_fits (\<acute>mem_pool_info (pool b)) (\<acute>block_pt t) (\<acute>lsz t)\<rbrace> = {}"
  using block_fits0[of V t b \<alpha> vt] apply fast
done

lemma mempool_free_stm8_set4partbits_while_one_h1:
  "\<not> bn (free_stm8_precond33 (free_stm8_precond32 (vt\<lparr>bb := (bb vt)(t := bn vt t div 4 * 4 + i vt t)\<rparr>) t b) t b) t \<noteq>
       bb (free_stm8_precond33 (free_stm8_precond32 (vt\<lparr>bb := (bb vt)(t := bn vt t div 4 * 4 + i vt t)\<rparr>) t b) t b) t \<Longrightarrow>
    {free_stm8_precond33 (free_stm8_precond32 (vt\<lparr>bb := (bb vt)(t := bn vt t div 4 * 4 + i vt t)\<rparr>) t b) t b}
    \<subseteq> \<lbrace>\<acute>id \<in> {let vv = free_stm8_precond33 (free_stm8_precond32 (vt\<lparr>bb := (bb vt)(t := bn vt t div 4 * 4 + i vt t)\<rparr>) t b) t b
               in if bn vv t = bb vv t then vv else free_stm8_precond34 vv t b}\<rbrace>"
  by(simp add:Let_def)
 

lemma mempool_free_stm8_set4partbits_while_one_isuc_h1_1:
"\<forall>p. (\<forall>i. length (bits (levels (mem_pool_info vt p) ! i)) =
           length (bits (levels (if p = pool b
                                 then mem_pool_info V (pool b)
                                      \<lparr>levels := levels (mem_pool_info V (pool b))
                                         [lvl vt t := (levels (mem_pool_info V (pool b)) ! lvl vt t)
                                            \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]\<rparr>]\<rparr>
                                 else mem_pool_info V p) !
                         i))) \<Longrightarrow>
  \<forall>j. j \<noteq> lvl vt t \<longrightarrow> levels (mem_pool_info V (pool b)) ! j = levels (mem_pool_info vt (pool b)) ! j \<Longrightarrow>
  length (levels (mem_pool_info V (pool b)))=length (levels (mem_pool_info vt (pool b))) \<Longrightarrow>
  length (bits (levels (mem_pool_info vt (pool b))
                [lvl vt t := (levels (mem_pool_info vt (pool b)) ! lvl vt t)
                   \<lparr>bits := list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]) (bn vt t div 4 * 4) (i vt t)
                             NOEXIST
                      [bn vt t := NOEXIST]\<rparr>] !
                ia)) =
  length (bits (levels (mem_pool_info V (pool b))
                [lvl vt t := (levels (mem_pool_info V (pool b)) ! lvl vt t)
                   \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]\<rparr>] !
                ia))"

apply(case_tac "ia < length (levels (mem_pool_info V (pool b)))") 
  apply(case_tac "ia = lvl vt t") apply auto[1]
  apply (metis (no_types, lifting) nth_list_update_neq)
by (smt list_eq_iff_nth_eq list_update_beyond not_less nth_list_update_neq)


lemma mempool_free_stm8_set4partbits_while_one_isuc_h1_2:
"\<not> free_block_r vt t \<longrightarrow> freeing_node V t = None \<Longrightarrow>
  free_block_r V t = free_block_r vt t \<Longrightarrow>
  \<alpha> = (if \<exists>y. freeing_node V t = Some y then lvl V t + 1 else NULL) \<Longrightarrow>
  block b div 4 ^ (level b - lvl vt t) = bn vt t \<Longrightarrow>
  V \<in> (if NULL < (if \<exists>y. freeing_node V t = Some y then lvl V t + 1 else NULL) then UNIV else {}) \<Longrightarrow>
  free_block_r V t"
by force


lemma mempool_free_stm8_set4partbits_while_one_isuc_h2:
"inv V \<Longrightarrow>
pool b \<in> mem_pools V \<Longrightarrow>
lvl vt t < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
bn vt t < length (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)) \<Longrightarrow>
get_bit_s V (pool b) (lvl vt t) (bn vt t) \<noteq> FREE \<Longrightarrow>
    buf (mem_pool_info V (pool b)) + max_sz (mem_pool_info V (pool b)) div 4 ^ lvl vt t * bn vt t
    \<notin> set (free_list (levels (mem_pool_info V (pool b)) ! lvl vt t))"
apply(simp add:inv_def inv_bitmap_freelist_def Let_def) 
apply(rule subst[where t="max_sz (mem_pool_info V (pool b)) div 4 ^ lvl vt t * bn vt t" and 
                      s="bn vt t * (max_sz (mem_pool_info V (pool b)) div 4 ^ lvl vt t)"])
  apply simp apply simp
done


lemma mempool_free_stm8_set4partbits_while_one_isuc_h1_3:
"\<forall>p. (\<forall>i. length (bits (levels (mem_pool_info vt p) ! i)) =
           length (bits (levels (if p = pool b
                                 then mem_pool_info V (pool b)
                                      \<lparr>levels := levels (mem_pool_info V (pool b))
                                         [lvl vt t := (levels (mem_pool_info V (pool b)) ! lvl vt t)
                                            \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]\<rparr>]\<rparr>
                                 else mem_pool_info V p) !
                         i))) \<Longrightarrow>
  \<forall>j. j \<noteq> lvl vt t \<longrightarrow> levels (mem_pool_info V (pool b)) ! j = levels (mem_pool_info vt (pool b)) ! j \<Longrightarrow>
  length (levels (mem_pool_info V (pool b)))=length (levels (mem_pool_info vt (pool b))) \<Longrightarrow>
  length (bits (levels (mem_pool_info vt (pool b))
                [lvl vt t := (levels (mem_pool_info vt (pool b)) ! lvl vt t)
                   \<lparr>bits := list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]) (bn vt t div 4 * 4) (i vt t)
                             NOEXIST
                      [bn vt t div 4 * 4 + i vt t := NOEXIST],
                      free_list :=
                        remove1 (block_ptr
                                  (mem_pool_info vt (pool b)
                                   \<lparr>levels := levels (mem_pool_info vt (pool b))
                                      [lvl vt t := (levels (mem_pool_info vt (pool b)) ! lvl vt t)
                                         \<lparr>bits := list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE])
                                                   (bn vt t div 4 * 4) (i vt t) NOEXIST
                                            [bn vt t div 4 * 4 + i vt t := NOEXIST]\<rparr>]\<rparr>)
                                  (lsz vt t) (bn vt t div 4 * 4 + i vt t))
                         (removes (map (\<lambda>ii. block_ptr
                                               (mem_pool_info V (pool b)
                                                \<lparr>levels := levels (mem_pool_info V (pool b))
                                                   [lvl vt t := (levels (mem_pool_info V (pool b)) ! lvl vt t)
                                                      \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]\<rparr>]\<rparr>)
                                               (lsz vt t) (bn vt t div 4 * 4 + ii))
                                    [NULL..<i vt t])
                           (free_list (levels (mem_pool_info V (pool b)) ! lvl vt t)))\<rparr>] !
                ia)) =
  length (bits (levels (mem_pool_info V (pool b))
                [lvl vt t := (levels (mem_pool_info V (pool b)) ! lvl vt t)
                   \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]\<rparr>] !
                ia))"

apply(case_tac "ia < length (levels (mem_pool_info V (pool b)))") 
  apply(case_tac "ia = lvl vt t") apply auto[1]
  apply (metis (no_types, lifting) nth_list_update_neq)
by (smt list_eq_iff_nth_eq list_update_beyond not_less nth_list_update_neq)

lemma mempool_free_stm8_set4partbits_while_one_isuc_h1:
"V \<in> mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  vt \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t < 4\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
    {let vv = free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b in
         if bn vv t = bb vv t then vv else free_stm8_precond34 vv t b} 
    \<subseteq> {s. s\<lparr>i := (i s) (t := Suc (i s t))\<rparr> \<in> free_stm8_precond3 V t b}"
apply(simp add:Let_def set_bit_def)
(*
apply(subgoal_tac "length (levels (mem_pool_info V (pool b)))=length (levels (mem_pool_info vt (pool b)))")
  prefer 2 apply(simp add:gvars_conf_stable_def gvars_conf_def)
*)
apply(rule conjI)
  apply clarsimp
  apply(rule conjI)
    apply(simp add: gvars_conf_stable_def gvars_conf_def)
    apply clarsimp
    apply(subgoal_tac "length (levels (mem_pool_info V (pool b)))=length (levels (mem_pool_info vt (pool b)))")
      prefer 2 apply simp
      using mempool_free_stm8_set4partbits_while_one_isuc_h1_1 apply blast
  apply(rule conjI)
    apply(subgoal_tac "length (levels (mem_pool_info V (pool b)))=length (levels (mem_pool_info vt (pool b)))")
      prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
  
    apply(rule subst[where s="list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]) (bn vt t div 4 * 4) (i vt t) NOEXIST
                [bn vt t := NOEXIST]" and t="bits (levels (mem_pool_info vt (pool b))
          [lvl vt t := (levels (mem_pool_info vt (pool b)) ! lvl vt t)
             \<lparr>bits := list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]) (bn vt t div 4 * 4) (i vt t) NOEXIST
                [bn vt t := NOEXIST]\<rparr>] !
          lvl vt t)"]) apply auto[1]
    using lst_updts_eq_updts_updt[of "Suc (i vt t)" "bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]"
                                    "bn vt t div 4 * 4" NOEXIST] apply auto[1]
  apply(rule conjI)
    apply(simp add:block_ptr_def)
    apply(rule subst[where s="free_list (levels (mem_pool_info vt (pool b)) ! lvl vt t)" and 
                          t="free_list (levels (mem_pool_info vt (pool b))
                      [lvl vt t := (levels (mem_pool_info vt (pool b)) ! lvl vt t)
                         \<lparr>bits := list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]) (bn vt t div 4 * 4) (i vt t) NOEXIST
                            [bn vt t := NOEXIST]\<rparr>] ! lvl vt t)"]) 
      apply(case_tac "lvl vt t < length (levels (mem_pool_info vt (pool b)))") apply auto[1] apply auto[1]
    apply(subgoal_tac "removes (map (\<lambda>ii. buf (mem_pool_info V (pool b)) + lsz vt t * (bn vt t div 4 * 4 + ii)) [NULL..<i vt t] @
                                   [buf (mem_pool_info V (pool b)) + lsz vt t * bn vt t])
                           (free_list (levels (mem_pool_info V (pool b)) ! lvl vt t)) =
                      removes (map (\<lambda>ii. buf (mem_pool_info V (pool b)) + lsz vt t * (bn vt t div 4 * 4 + ii)) [NULL..<i vt t])
                           (free_list (levels (mem_pool_info V (pool b)) ! lvl vt t))") apply metis 
    apply(rule rmvs_onemore_same)
    apply(simp add:inv_def inv_bitmap_freelist_def Let_def)
    apply(subgoal_tac "get_bit (mem_pool_info V) (pool b) (lvl vt t) (bn vt t) = FREEING") prefer 2
      apply(subgoal_tac "free_block_r V t") prefer 2 
        using mempool_free_stm8_set4partbits_while_one_isuc_h1_2 apply blast
      apply(subgoal_tac "\<exists>blk. freeing_node V t = Some blk \<and> pool blk = pool b \<and> level blk = lvl vt t \<and> block blk = bn vt t") 
        prefer 2 apply fast
      apply(simp add:inv_def inv_aux_vars_def) apply metis
    apply(rule subst[where s="max_sz (mem_pool_info V (pool b)) div 4 ^ lvl vt t" and t="lsz vt t"])
      using inv_maxsz_align4[rule_format, of V "pool b"] apply force
    apply(subgoal_tac "get_bit (mem_pool_info V) (pool b) (lvl vt t) (bn vt t) \<noteq> FREE") prefer 2 apply auto[1]
    apply(subgoal_tac "lvl vt t < length (levels (mem_pool_info V (pool b)))") prefer 2 apply force
    using mempool_free_stm8_set4partbits_while_one_isuc_h2 apply blast

  apply clarsimp apply(simp add:block_ptr_def lvars_nochange_def) 
  
apply clarsimp
  apply(rule conjI)
    apply(simp add: gvars_conf_stable_def gvars_conf_def)
    apply clarsimp
    apply(subgoal_tac "length (levels (mem_pool_info V (pool b)))=length (levels (mem_pool_info vt (pool b)))")
      prefer 2 apply simp
    using mempool_free_stm8_set4partbits_while_one_isuc_h1_3 apply blast
  apply(rule conjI)
    apply(subgoal_tac "length (levels (mem_pool_info V (pool b)))=length (levels (mem_pool_info vt (pool b)))")
      prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
    apply(rule subst[where s="list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]) (bn vt t div 4 * 4) (i vt t) NOEXIST
                [bn vt t div 4 * 4 + i vt t := NOEXIST]" and t="bits (levels (mem_pool_info vt (pool b))
          [lvl vt t :=
             (levels (mem_pool_info vt (pool b))
              [lvl vt t := (levels (mem_pool_info vt (pool b)) ! lvl vt t)
                 \<lparr>bits := list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]) (bn vt t div 4 * 4) (i vt t) NOEXIST
                    [bn vt t div 4 * 4 + i vt t := NOEXIST]\<rparr>] !
              lvl vt t)
             \<lparr>free_list :=
                remove1 (block_ptr
                          (mem_pool_info vt (pool b)
                           \<lparr>levels := levels (mem_pool_info vt (pool b))
                              [lvl vt t := (levels (mem_pool_info vt (pool b)) ! lvl vt t)
                                 \<lparr>bits := list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]) (bn vt t div 4 * 4) (i vt t)
                                           NOEXIST
                                    [bn vt t div 4 * 4 + i vt t := NOEXIST]\<rparr>]\<rparr>)
                          (lsz vt t) (bn vt t div 4 * 4 + i vt t))
                 (free_list
                   (levels (mem_pool_info vt (pool b))
                    [lvl vt t := (levels (mem_pool_info vt (pool b)) ! lvl vt t)
                       \<lparr>bits := list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]) (bn vt t div 4 * 4) (i vt t) NOEXIST
                          [bn vt t div 4 * 4 + i vt t := NOEXIST]\<rparr>] !
                    lvl vt t))\<rparr>] !
          lvl vt t)"]) apply auto[1]
    using lst_updts_eq_updts_updt[of "Suc (i vt t)" "bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]"
                                    "bn vt t div 4 * 4" NOEXIST] apply auto[1]

  apply(rule conjI)
    apply(simp add:block_ptr_def)
    apply(subgoal_tac "lvl vt t < length (levels (mem_pool_info vt (pool b)))") prefer 2
        apply(subgoal_tac "length (levels (mem_pool_info V (pool b)))=length (levels (mem_pool_info vt (pool b)))")
          prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
        apply force 
    apply(rule subst[where s="free_list (levels (mem_pool_info vt (pool b)) ! lvl vt t)" and 
                          t="free_list (levels (mem_pool_info vt (pool b))
                      [lvl vt t := (levels (mem_pool_info vt (pool b)) ! lvl vt t)
                         \<lparr>bits := list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]) (bn vt t div 4 * 4) (i vt t) NOEXIST
                            [bn vt t div 4 * 4 + i vt t := NOEXIST]\<rparr>] ! lvl vt t)"]) 
      apply auto[1]
    apply(rule subst[where s="remove1 (buf (mem_pool_info vt (pool b)) + lsz vt t * (bn vt t div 4 * 4 + i vt t))
                             (free_list (levels (mem_pool_info vt (pool b)) ! lvl vt t))" and 
                          t="free_list (levels (mem_pool_info vt (pool b))
                      [lvl vt t :=
                         (levels (mem_pool_info vt (pool b))
                          [lvl vt t := (levels (mem_pool_info vt (pool b)) ! lvl vt t)
                             \<lparr>bits := list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl vt t)[bn vt t := FREE]) (bn vt t div 4 * 4) (i vt t) NOEXIST
                                [bn vt t div 4 * 4 + i vt t := NOEXIST]\<rparr>] !
                          lvl vt t)
                         \<lparr>free_list :=
                            remove1 (buf (mem_pool_info vt (pool b)) + lsz vt t * (bn vt t div 4 * 4 + i vt t))
                             (free_list (levels (mem_pool_info vt (pool b)) ! lvl vt t))\<rparr>] !
                      lvl vt t)"]) 
      apply auto[1] 
    apply(subgoal_tac "buf (mem_pool_info vt (pool b)) = buf (mem_pool_info V (pool b))") prefer 2 
      apply(simp add: gvars_conf_stable_def gvars_conf_def)
    using rmvs_rev[of "(map (\<lambda>ii. buf (mem_pool_info V (pool b)) + lsz vt t * (bn vt t div 4 * 4 + ii)) [NULL..<i vt t])" 
                      "buf (mem_pool_info V (pool b)) + lsz vt t * (bn vt t div 4 * 4 + i vt t)"
                      "free_list (levels (mem_pool_info V (pool b)) ! lvl vt t)" ] apply simp

  apply clarsimp apply(simp add:block_ptr_def lvars_nochange_def) 
done



lemma mempool_free_stm8_set4partbits_while_one_isuc:
" V = Va \<Longrightarrow>
  V \<in> mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  vt \<in> free_stm8_precond3 Va t b \<inter> \<lbrace>\<acute>i t < 4\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
    \<Gamma> \<turnstile>\<^sub>I Some (\<acute>i := \<acute>i(t := Suc (\<acute>i t))) 
    sat\<^sub>p [{let vv = free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b in
           if bn vv t = bb vv t then vv else free_stm8_precond34 vv t b}, {(s, t). s = t}, UNIV, free_stm8_precond3 Va t b]"
  apply(rule Basic)
  defer 1
  apply fast using stable_id2 apply fast using stable_id2 apply fast
  (* pre \<subseteq> {s. f s \<in> post} *)
  using mempool_free_stm8_set4partbits_while_one_isuc_h1[of Va t b \<alpha> vt] apply fast
done

lemma mempool_free_stm8_set4partbits_while_one:
" V = Va \<Longrightarrow>
  V \<in> mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  vt \<in> free_stm8_precond3 Va t b \<inter> \<lbrace>\<acute>i t < 4\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
    \<Gamma> \<turnstile>\<^sub>I Some (\<acute>bb := \<acute>bb(t := \<acute>bn t div 4 * 4 + \<acute>i t);; 
      \<acute>mem_pool_info := set_bit_noexist \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bb t);; 
       \<acute>block_pt := \<acute>block_pt (t := block_ptr (\<acute>mem_pool_info (pool b)) (\<acute>lsz t) (\<acute>bb t));;
       IF \<acute>bn t \<noteq> \<acute>bb t \<and> block_fits (\<acute>mem_pool_info (pool b)) (\<acute>block_pt t) (\<acute>lsz t) THEN 
          \<acute>mem_pool_info := \<acute>mem_pool_info(pool b := remove_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>block_pt t)) 
        FI;;
       \<acute>i := \<acute>i(t := Suc (\<acute>i t))) 
    sat\<^sub>p [{vt}, {(s, t). s = t}, UNIV, free_stm8_precond3 Va t b]"
 apply(rule Seq[where mid="{let vv = free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b in
                              if bn vv t = bb vv t then vv else free_stm8_precond34 vv t b}"])
  apply(rule Seq[where mid="{free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b}"])
  apply(rule Seq[where mid="{free_stm8_precond32 (free_stm8_precond31 vt t b) t b}"])
  apply(rule Seq[where mid="{free_stm8_precond31 vt t b}"])
  
  (* \<acute>bb := \<acute>bb(t := \<acute>bn t div 4 * 4 + \<acute>i t);;  *)
  apply(rule Basic)
    apply fast apply fast using stable_id2 apply fast using stable_id2 apply fast

  (* \<acute>mem_pool_info := set_bit_noexist \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bb t);;  *)
  apply(rule Basic)
    apply(simp add:Let_def set_bit_def)
    apply fast using stable_id2 apply fast using stable_id2 apply fast

  (* \<acute>block_pt := \<acute>block_pt (t := block_ptr (\<acute>mem_pool_info (pool b)) (\<acute>lsz t) (\<acute>bb t));; *)
  apply(rule Basic)
    apply fast apply fast using stable_id2 apply fast using stable_id2 apply fast

  (* IF \<acute>bn t \<noteq> \<acute>bb t \<and> block_fits (\<acute>mem_pool_info (pool b))  *)
  apply(rule Cond)
    using stable_id2 apply fast

    (* IF body *)
    apply(rule Basic)
      apply(simp add:Let_def remove_free_list_def) apply auto[1]
      apply fast using stable_id2 apply fast using stable_id2 apply fast

    (* ELSE body: SKIP *)
    apply(case_tac "bn (free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b) t
                 \<noteq> bb (free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b) t")
      apply(rule subst[where s="{free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b} \<inter>
                   - \<lbrace>block_fits (\<acute>mem_pool_info (pool b)) (\<acute>block_pt t) (\<acute>lsz t)\<rbrace>" 
                    and t="{free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b} \<inter>
                   - \<lbrace>\<acute>bn t \<noteq> \<acute>bb t \<and> block_fits (\<acute>mem_pool_info (pool b)) (\<acute>block_pt t) (\<acute>lsz t)\<rbrace>"]) apply fast
      apply(rule subst[where s="{}" and t="{free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b} \<inter>
                   - \<lbrace>block_fits (\<acute>mem_pool_info (pool b)) (\<acute>block_pt t) (\<acute>lsz t)\<rbrace>"])
        using block_fits1[of V t b \<alpha> vt] apply fast
      using Emptyprecond apply fast

      apply(rule subst[where s="{free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b}" 
                    and t="{free_stm8_precond33 (free_stm8_precond32 (free_stm8_precond31 vt t b) t b) t b} \<inter>
                   - \<lbrace>\<acute>bn t \<noteq> \<acute>bb t \<and> block_fits (\<acute>mem_pool_info (pool b)) (\<acute>block_pt t) (\<acute>lsz t)\<rbrace>"]) 
        apply fast

      apply(unfold Skip_def)
      apply(rule Basic)
        using mempool_free_stm8_set4partbits_while_one_h1 apply fast
        apply fast
        using stable_id2 apply fast
        using stable_id2 apply fast

    apply fast
    
  (* \<acute>i := \<acute>i(t := \<acute>i t + 1) *)
  using mempool_free_stm8_set4partbits_while_one_isuc[of V Va t b \<alpha> vt] apply fast
done
  

lemma mempool_free_stm8_set4partbits_while:
" V = Va \<Longrightarrow>
  V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
    \<Gamma> \<turnstile>\<^sub>I Some(\<acute>bb := \<acute>bb(t := \<acute>bn t div 4 * 4 + \<acute>i t);; 
      \<acute>mem_pool_info := set_bit_noexist \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bb t);; 
       \<acute>block_pt := \<acute>block_pt (t := block_ptr (\<acute>mem_pool_info (pool b)) (\<acute>lsz t) (\<acute>bb t));;
       IF \<acute>bn t \<noteq> \<acute>bb t \<and> block_fits (\<acute>mem_pool_info (pool b)) (\<acute>block_pt t) (\<acute>lsz t) THEN 
          \<acute>mem_pool_info := \<acute>mem_pool_info(pool b := remove_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>block_pt t)) 
        FI;;
       \<acute>i := \<acute>i(t := Suc (\<acute>i t)))
    sat\<^sub>p [free_stm8_precond3 Va t b \<inter> \<lbrace>\<acute>i t < 4\<rbrace>, {(s, t). s = t}, UNIV, free_stm8_precond3 Va t b]"
  using mempool_free_stm8_set4partbits_while_one[of V Va t b \<alpha>]
  Allprecond[where U="free_stm8_precond3 Va t b \<inter> \<lbrace>\<acute>i t < 4\<rbrace>" and
                   P="Some (\<acute>bb := \<acute>bb(t := \<acute>bn t div 4 * 4 + \<acute>i t);; 
                      \<acute>mem_pool_info := set_bit_noexist \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bb t);; 
                       \<acute>block_pt := \<acute>block_pt (t := block_ptr (\<acute>mem_pool_info (pool b)) (\<acute>lsz t) (\<acute>bb t));;
                       IF \<acute>bn t \<noteq> \<acute>bb t \<and> block_fits (\<acute>mem_pool_info (pool b)) (\<acute>block_pt t) (\<acute>lsz t) THEN 
                          \<acute>mem_pool_info := \<acute>mem_pool_info(pool b := remove_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>block_pt t)) 
                        FI;;
                       \<acute>i := \<acute>i(t := Suc (\<acute>i t)))" and
                      rely="{(x, y). x = y}" and 
                      guar= UNIV and post= "free_stm8_precond3 Va t b"]
apply meson
done


term "free_stm8_precond3 Va t b"


abbreviation "free_stm8_atombody_rest_cond1 V t b \<equiv> V\<lparr>lvl := (lvl V)(t := lvl V t - 1)\<rparr>"
abbreviation "free_stm8_atombody_rest_cond2 V t b \<equiv> V\<lparr>bn := (bn V)(t := bn V t div 4)\<rparr>"
abbreviation "free_stm8_atombody_rest_cond3 V t b \<equiv> 
  let minf = mem_pool_info V (pool b) in 
    V\<lparr>mem_pool_info:= (mem_pool_info V) (pool b := minf \<lparr>levels := (levels minf) 
      [lvl V t := ((levels minf) ! (lvl V t)) \<lparr>bits := (bits ((levels minf) ! (lvl V t))) [bn V t := FREEING]\<rparr>] \<rparr>)\<rparr>"

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_cur:
"V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  (* {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow> *)
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  y = x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr> \<Longrightarrow>
  inv_cur y"
apply(rule subst[where s="inv_cur x" and t="inv_cur y"])
apply(simp add:block_ptr_def inv_cur_def)

apply(simp add:Let_def inv_def inv_cur_def)
apply(subgoal_tac "thd_state V t = RUNNING") prefer 2 apply fast
apply clarsimp
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_thd_waitq:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  (* {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow> *)
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  y = x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr> \<Longrightarrow>
  inv_thd_waitq y"
apply(rule subst[where s="inv_thd_waitq x" and t="inv_thd_waitq y"])
apply(simp add:block_ptr_def inv_thd_waitq_def)

apply(simp add:Let_def inv_def inv_thd_waitq_def)
apply(simp add:set_bit_def) 
apply(subgoal_tac "mem_pools V = mem_pools V2") 
  prefer 2 apply(simp add:gvars_conf_stable_def gvars_conf_def)

apply(rule conjI)
  apply clarify apply metis

apply(rule conjI)
  apply clarify apply metis

apply(rule conjI)
  apply clarify apply metis
apply metis
done


lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_mempool_info_h1:
"\<forall>p. buf (mem_pool_info V2 p) =
       buf (if p = pool b
            then mem_pool_info V (pool b)
                 \<lparr>levels := levels (mem_pool_info V (pool b))
                    [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)\<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>]\<rparr>
            else mem_pool_info V p) \<and>
       max_sz (mem_pool_info V2 p) =
       max_sz (if p = pool b
               then mem_pool_info V (pool b)
                    \<lparr>levels := levels (mem_pool_info V (pool b))
                       [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                          \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>]\<rparr>
               else mem_pool_info V p) \<and>
       n_max (mem_pool_info V2 p) =
       n_max (if p = pool b
              then mem_pool_info V (pool b)
                   \<lparr>levels := levels (mem_pool_info V (pool b))
                      [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                         \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>]\<rparr>
              else mem_pool_info V p) \<and>
       n_levels (mem_pool_info V2 p) =
       n_levels (if p = pool b
                 then mem_pool_info V (pool b)
                      \<lparr>levels := levels (mem_pool_info V (pool b))
                         [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                            \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>]\<rparr>
                 else mem_pool_info V p) \<and>
       length (levels (mem_pool_info V2 p)) =
       length (levels (if p = pool b
                       then mem_pool_info V (pool b)
                            \<lparr>levels := levels (mem_pool_info V (pool b))
                               [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                  \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>]\<rparr>
                       else mem_pool_info V p)) \<and>
       (\<forall>i. length (bits (levels (mem_pool_info V2 p) ! i)) =
            length (bits (levels (if p = pool b
                                  then mem_pool_info V (pool b)
                                       \<lparr>levels := levels (mem_pool_info V (pool b))
                                          [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                             \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>]\<rparr>
                                  else mem_pool_info V p) !
                          i))) \<Longrightarrow>
   ia < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
   length (bits (levels (mem_pool_info V (pool b)) ! ia)) = length (bits (levels (mem_pool_info V2 (pool b)) ! ia))"
apply auto
apply(case_tac "lvl V t = ia") apply auto[1] apply auto[1]
done


lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_mempool_info_h2:
"ia < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  length (bits (levels (mem_pool_info V2 (pool b))
     [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
        \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
     ia)) = length (bits (levels (mem_pool_info V2 (pool b)) ! ia))"
apply(case_tac "lvl V2 t - Suc NULL = ia") 
  apply(case_tac "ia < length (levels (mem_pool_info V2 (pool b)))") apply auto
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_mempool_info_h3:
" mem_pools V = mem_pools V2 \<Longrightarrow>
  p \<in> mem_pools V2 \<Longrightarrow>
  \<forall>p\<in>mem_pools V2.
     NULL < buf (mem_pool_info V p) \<and>
     (\<exists>n>NULL. max_sz (mem_pool_info V p) = 4 * n * 4 ^ n_levels (mem_pool_info V p)) \<and>
     NULL < n_max (mem_pool_info V p) \<and>
     NULL < n_levels (mem_pool_info V p) \<and>
     n_levels (mem_pool_info V p) = length (levels (mem_pool_info V p)) \<and>
     (\<forall>i<length (levels (mem_pool_info V p)). length (bits (levels (mem_pool_info V p) ! i)) = n_max (mem_pool_info V p) * 4 ^ i) \<Longrightarrow>
  mem_pools V = mem_pools V2 \<Longrightarrow>
  pool b \<in> mem_pools V2 \<Longrightarrow> levels (mem_pool_info V p) \<noteq> []"
apply auto
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_h1_1':
"\<forall>j. j \<noteq> lvl V t \<longrightarrow>
     levels (mem_pool_info V (pool b))
     [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
        \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
     j =
     levels (mem_pool_info V2 (pool b)) ! j \<Longrightarrow>
 bits (levels (mem_pool_info V2 (pool b)) ! lvl V t) =
 list_updates_n
  (bits (levels (mem_pool_info V (pool b))
         [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
            \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
         lvl V t))
  (block b div 4 ^ (level b - lvl V t) div 4 * 4) 4 NOEXIST \<Longrightarrow>
 length (bits (levels (mem_pool_info V (pool b)) ! ia)) =
 length (bits (levels (mem_pool_info V2 (pool b))
               [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                  \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
               ia))"
apply(rule subst[where s="length (bits (levels (mem_pool_info V2 (pool b))!ia))" and t="length (bits (levels (mem_pool_info V2 (pool b))
                     [lvl V2 t - Suc 0 := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0))
                        \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0))[bn V2 t div 4 := FREEING]\<rparr>] !
                     ia))"])
  apply(case_tac "ia = lvl V2 t - Suc 0")
    apply(case_tac "ia < length (levels (mem_pool_info V2 (pool b)))")
      apply auto[1] apply auto[1] apply auto[1]

apply(case_tac "ia = lvl V t") 
  apply(subgoal_tac "length (list_updates_n
     (bits (levels (mem_pool_info V (pool b))
            [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
               \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
            ia))
     (block b div 4 ^ (level b - lvl V t) div 4 * 4) 4 NOEXIST) = length (bits (levels (mem_pool_info V (pool b))
            [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
               \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
            ia))")
    prefer 2 using length_list_update_n apply fast
  apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b))
                  [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                     \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
                  ia)) = length (bits (levels (mem_pool_info V (pool b)) ! ia))")
    prefer 2 apply(case_tac "ia = lvl V t ")
    apply(case_tac "ia < length (levels (mem_pool_info V (pool b)))")
      apply auto[1] apply auto[1] apply auto[1]
  apply auto[1]

  (* ia \<noteq> lvl V t *)
  apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b))
    [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
       \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
    ia)) = length (bits (levels (mem_pool_info V (pool b)) ! ia))") 
    prefer 2 apply(case_tac "ia = lvl V t") apply(case_tac "ia < length (levels (mem_pool_info V (pool b)))")
      apply auto[1] apply auto[1] apply auto[1]
  apply(subgoal_tac "levels (mem_pool_info V (pool b))
        [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
           \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
        ia = levels (mem_pool_info V2 (pool b)) ! ia")
    prefer 2 apply fast
  apply auto
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_h1_1:
"\<forall>j. j \<noteq> lvl V t \<longrightarrow>
     levels (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) ! j 
      = levels (mem_pool_info V2 (pool b)) ! j \<Longrightarrow>
 bits (levels (mem_pool_info V2 (pool b)) ! lvl V t) =
 list_updates_n (bits (levels (set_bit_free (mem_pool_info V) (pool b) (lvl V t) 
    (block b div 4 ^ (level b - lvl V t)) (pool b)) ! lvl V t))
  (block b div 4 ^ (level b - lvl V t) div 4 * 4) 4 NOEXIST \<Longrightarrow>
 length (bits (levels (mem_pool_info V (pool b)) ! ia)) =
 length (bits (levels (mem_pool_info V2 (pool b))
               [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                  \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
               ia))"
apply(rule subst[where s="length (bits (levels (mem_pool_info V2 (pool b))!ia))" and t="length (bits (levels (mem_pool_info V2 (pool b))
                     [lvl V2 t - Suc 0 := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0))
                        \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0))[bn V2 t div 4 := FREEING]\<rparr>] !
                     ia))"])
  apply(case_tac "ia = lvl V2 t - Suc 0")
    apply(case_tac "ia < length (levels (mem_pool_info V2 (pool b)))")
      apply auto[1] apply auto[1] apply auto[1]

apply(simp add:set_bit_def)
apply(case_tac "ia = lvl V t") 
  apply(subgoal_tac "length (list_updates_n
     (bits (levels (mem_pool_info V (pool b))
            [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
               \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
            ia))
     (block b div 4 ^ (level b - lvl V t) div 4 * 4) 4 NOEXIST) = length (bits (levels (mem_pool_info V (pool b))
            [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
               \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
            ia))")
    prefer 2 using length_list_update_n apply fast
  apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b))
                  [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                     \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
                  ia)) = length (bits (levels (mem_pool_info V (pool b)) ! ia))")
    prefer 2 apply(case_tac "ia = lvl V t ")
    apply(case_tac "ia < length (levels (mem_pool_info V (pool b)))")
      apply auto[1] apply auto[1] apply auto[1]
  apply auto[1]

  (* ia \<noteq> lvl V t *)
  apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b))
    [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
       \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
    ia)) = length (bits (levels (mem_pool_info V (pool b)) ! ia))") 
    prefer 2 apply(case_tac "ia = lvl V t") apply(case_tac "ia < length (levels (mem_pool_info V (pool b)))")
      apply auto[1] apply auto[1] apply auto[1]
  apply(subgoal_tac "levels (mem_pool_info V (pool b))
        [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
           \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
        ia = levels (mem_pool_info V2 (pool b)) ! ia")
    prefer 2 apply auto[1]
  apply auto
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_mempool_info:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  (* {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow> *)
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  y = x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr> \<Longrightarrow>
  inv_mempool_info y"
apply(rule subst[where s="inv_mempool_info x" and t="inv_mempool_info y"])
apply(simp add:block_ptr_def inv_mempool_info_def)

apply(simp add:Let_def inv_def inv_mempool_info_def)
apply(simp add:set_bit_def) 
apply(simp add:gvars_conf_stable_def gvars_conf_def)

apply(subgoal_tac "mem_pools V = mem_pools V2") 
  prefer 2 apply simp

apply clarify 
apply(rule conjI) apply clarify 
  apply(rule conjI) apply metis 
  apply(rule conjI) 
    apply(subgoal_tac "length (levels (mem_pool_info V (pool b))) > 0") prefer 2 apply metis apply fast
    apply clarify 
    apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b)) ! ia)) 
      = length (bits (levels (mem_pool_info V2 (pool b)) ! ia))")
      prefer 2 using mempool_free_stm8_atombody_rest_one_finalstm_inv_mempool_info_h1 apply blast
    apply(subgoal_tac "length (bits (levels (mem_pool_info V2 (pool b))
                     [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                        \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                            [bn V2 t div 4 := FREEING]\<rparr>] !
                     ia)) = length (bits (levels (mem_pool_info V2 (pool b)) ! ia))")
      prefer 2 using mempool_free_stm8_atombody_rest_one_finalstm_inv_mempool_info_h2 apply blast
    apply metis

apply clarify
apply(rule conjI)
  apply metis 
  using mempool_free_stm8_atombody_rest_one_finalstm_inv_mempool_info_h3 apply blast
done


lemma free_stm8_atombody_rest_one_finalstm_VV2_len: 
"\<forall>p. length (levels (mem_pool_info V2 p)) =
             length (levels (if p = pool b
                             then mem_pool_info V (pool b)
                                  \<lparr>levels := levels (mem_pool_info V (pool b))
                                     [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                        \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>]\<rparr>
                             else mem_pool_info V p)) \<Longrightarrow>
length (levels (mem_pool_info V p)) = length (levels (mem_pool_info V2 p))"
by auto


lemma free_stm8_atombody_rest_one_finalstm_bits_len:
"lvl V t = lvl V2 t \<Longrightarrow>
 p = pool b \<Longrightarrow>
 length (bits (levels (if p = pool b
                        then mem_pool_info V (pool b)
                             \<lparr>levels := levels (mem_pool_info V (pool b))
                                [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                   \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)
                                      [block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>]\<rparr>
                        else mem_pool_info V p) !
                (lvl V2 t) )) = length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t))" 
apply(case_tac "lvl V2 t < length (levels (mem_pool_info V (pool b)))") 
apply auto
done


lemma free_stm8_atombody_rest_one_finalstm_ltlen: 
"lvl V2 t > 0 \<Longrightarrow>
 lvl V2 t = lvl V t \<Longrightarrow>
 length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t))
                   = (n_max (mem_pool_info V (pool b))) * 4 ^ lvl V2 t \<Longrightarrow>
 block b div 4 ^ (level b - lvl V2 t) < length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t)) \<Longrightarrow>
 block b div 4 ^ (level b - lvl V2 t) div 4 * 4 + 4 
                    \<le> length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t))"
apply(rule divn_multn_addn_le[of 4 "length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t))"
      " block b div 4 ^ (level b - lvl V2 t)"])
  apply simp apply simp apply simp
done

lemma free_stm8_atombody_rest_one_finalstm_jj:
"lvl V2 t > 0 \<Longrightarrow>
 lvl V2 t = lvl V t \<Longrightarrow>
 length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t))
                   = (n_max (mem_pool_info V (pool b))) * 4 ^ lvl V2 t \<Longrightarrow>
 block b div 4 ^ (level b - lvl V2 t) < length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t)) \<Longrightarrow>
 jj \<in> {block b div 4 ^ (level b - lvl V t) div 4 * 4 ..< 
       block b div 4 ^ (level b - lvl V t) div 4 * 4 + 4} \<Longrightarrow>
 jj < length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t))"
apply clarsimp
apply(subgoal_tac "block b div 4 ^ (level b - lvl V2 t) div 4 * 4 + 4 
                    \<le> length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t))") prefer 2
apply(rule free_stm8_atombody_rest_one_finalstm_ltlen)
apply simp+
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_bitmap'_h1:
"bits (levels (mem_pool_info V2 (pool b)) ! lvl V t) =
  list_updates_n
   (bits (levels (mem_pool_info V (pool b))
          [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
             \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
          lvl V t))
   (block b div 4 ^ (level b - lvl V t) div 4 * 4) (i V2 t) NOEXIST \<Longrightarrow>
i V2 t = 4 \<Longrightarrow>
level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
lvl V t = lvl V2 t \<Longrightarrow>
lvl V2 t \<le> level b \<Longrightarrow>
ia = lvl V t \<Longrightarrow>
ia > 0 \<Longrightarrow>
p = pool b \<Longrightarrow>
block b div 4 ^ (level b - lvl V2 t) < length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t)) \<Longrightarrow>
length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t))
    = (n_max (mem_pool_info V (pool b))) * 4 ^ lvl V2 t \<Longrightarrow>
length (levels (mem_pool_info V (pool b)))=length (levels (mem_pool_info V2 (pool b))) \<Longrightarrow>
jj \<in> {block b div 4 ^ (level b - lvl V t) div 4 * 4 ..< 
      block b div 4 ^ (level b - lvl V t) div 4 * 4 + 4} \<Longrightarrow>
get_bit_s (V2\<lparr>mem_pool_info := (mem_pool_info V2)
        (pool b := mem_pool_info V2 (pool b)
           \<lparr>levels := levels (mem_pool_info V2 (pool b))
              [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                 \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                    [bn V2 t div 4 := FREEING]\<rparr>]\<rparr>)\<rparr>) p ia jj = NOEXIST"
apply(rule subst[where s="get_bit_s V2 p ia jj"])
apply(subgoal_tac "list_updates_n
   (bits (levels (mem_pool_info V (pool b))
          [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
             \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
          lvl V t))
   (block b div 4 ^ (level b - lvl V t) div 4 * 4) (i V2 t) NOEXIST !
  jj =
  NOEXIST") prefer 2
  apply(rule list_updates_n_eq[of "block b div 4 ^ (level b - lvl V t) div 4 * 4" jj 
        "bits (levels (mem_pool_info V (pool b))
              [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                 \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
              lvl V t)" "i V2 t" NOEXIST])
    apply fastforce
    apply(rule subst[where s="length (bits (levels (mem_pool_info V (pool b)) ! lvl V t))" 
                       and t="length (bits (levels (mem_pool_info V (pool b))
                       [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                          \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)
                             [block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
                       lvl V t))"]) apply force
    apply(rule free_stm8_atombody_rest_one_finalstm_jj)
      apply fast apply fast apply presburger apply argo 
    apply fast apply force 

apply argo
by fastforce


lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_bitmap'_h2:
"get_bit_s
        (V2\<lparr>mem_pool_info := (mem_pool_info V2)
              (pool b := mem_pool_info V2 (pool b)
                 \<lparr>levels := levels (mem_pool_info V2 (pool b))
                    [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                       \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                          [bn V2 t div 4 := FREEING]\<rparr>]\<rparr>)\<rparr>)
        p ia jj =
       FREE \<or>
       get_bit_s
        (V2\<lparr>mem_pool_info := (mem_pool_info V2)
              (pool b := mem_pool_info V2 (pool b)
                 \<lparr>levels := levels (mem_pool_info V2 (pool b))
                    [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                       \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                          [bn V2 t div 4 := FREEING]\<rparr>]\<rparr>)\<rparr>)
        p ia jj =
       FREEING \<or>
       get_bit_s
        (V2\<lparr>mem_pool_info := (mem_pool_info V2)
              (pool b := mem_pool_info V2 (pool b)
                 \<lparr>levels := levels (mem_pool_info V2 (pool b))
                    [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                       \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                          [bn V2 t div 4 := FREEING]\<rparr>]\<rparr>)\<rparr>)
        p ia jj =
       ALLOCATED \<or>
       get_bit_s
        (V2\<lparr>mem_pool_info := (mem_pool_info V2)
              (pool b := mem_pool_info V2 (pool b)
                 \<lparr>levels := levels (mem_pool_info V2 (pool b))
                    [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                       \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                          [bn V2 t div 4 := FREEING]\<rparr>]\<rparr>)\<rparr>)
        p ia jj =
       ALLOCATING \<Longrightarrow>
       get_bit_s
        (V2\<lparr>mem_pool_info := (mem_pool_info V2)
              (pool b := mem_pool_info V2 (pool b)
                 \<lparr>levels := levels (mem_pool_info V2 (pool b))
                    [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                       \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                          [bn V2 t div 4 := FREEING]\<rparr>]\<rparr>)\<rparr>)
        p ia jj =
       NOEXIST \<Longrightarrow>
       get_bit_s
        (V2\<lparr>mem_pool_info := (mem_pool_info V2)
              (pool b := mem_pool_info V2 (pool b)
                 \<lparr>levels := levels (mem_pool_info V2 (pool b))
                    [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                       \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                          [bn V2 t div 4 := FREEING]\<rparr>]\<rparr>)\<rparr>)
        p (ia - 1) (jj div 4) =
       DIVIDED"
by force


axiomatization where mempool_free_stm8_atombody_rest_one_finalstm_inv_bitmap:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  (* {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow> *)
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  y = x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr> \<Longrightarrow>
  inv_bitmap y"


axiomatization where mempool_free_stm8_atombody_rest_one_finalstm_inv_bitmap_freelist:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  (* {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow> *)
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  y = x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr> \<Longrightarrow>
  inv_bitmap_freelist y"


(* mempool_free_stm8_atombody_rest_one_finalstm_inv_aux_vars_h1 *)
lemma mempool_free_stm8_atombody_rest_one_finalstm_len_bits1:
"\<forall>j. j \<noteq> lvl V t \<longrightarrow> levels (mem_pool_info V (pool b)) ! j = levels (mem_pool_info V2 (pool b)) ! j \<Longrightarrow>
 bits (levels (mem_pool_info V2 (pool b)) ! lvl V t) =
 list_updates_n
  (bits (levels (mem_pool_info V (pool b))
         [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
            \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
         lvl V t))
  (block b div 4 ^ (level b - lvl V t) div 4 * 4) (i V2 t) NOEXIST \<Longrightarrow>
 (i V2 t) = 4 \<Longrightarrow>
 length (bits (levels (mem_pool_info V (pool b)) ! (lvl V2 t - Suc NULL))) 
   = length (bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL)))"
apply(rule subst[where s="length (bits (levels (mem_pool_info V2 (pool b))
                [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                   \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
                (lvl V2 t - Suc NULL)))" and t="length (bits (levels (mem_pool_info V (pool b)) ! (lvl V2 t - Suc NULL)))"])
 using mempool_free_stm8_atombody_rest_one_finalstm_h1_1'[of V t b V2 "lvl V2 t - Suc NULL"] apply auto[1]
apply(case_tac "lvl V2 t - Suc NULL < length (levels (mem_pool_info V2 (pool b)))")
  apply auto
done

lemma lm11: 
"lvl V2 t \<le> level b \<and> level b > 0 \<and> level b < length (levels (mem_pool_info V (pool b))) \<and>
  0 < lvl V2 t  \<Longrightarrow>
  block b < n_max (mem_pool_info V (pool b)) * 4 ^ level b \<Longrightarrow>
  block b div 4 ^ (level b - lvl V2 t) = bn V2 t \<Longrightarrow>
  bn V2 t div 4 < n_max (mem_pool_info V (pool b)) * 4 ^ (lvl V2 t - Suc NULL)"
apply(rule subst[where s="block b div 4 ^ (level b - lvl V2 t) div 4" and t="bn V2 t div 4"])
  apply simp

apply(rule subst[where s="n_max (mem_pool_info V (pool b)) * 4 ^ level b div 4 ^ (level b - lvl V2 t) div 4" 
                    and t="n_max (mem_pool_info V (pool b)) * 4 ^ (lvl V2 t - Suc NULL)"])
  apply (smt Groups.mult_ac(2) Groups.mult_ac(3) One_nat_def add_diff_cancel_left' div_mult_self1_is_m 
              le_Suc_ex power_add power_minus_mult zero_less_numeral zero_less_power)

apply(subgoal_tac "n_max (mem_pool_info V (pool b)) * 4 ^ level b mod 4 ^ (level b - lvl V2 t) = 0")
  prefer 2 using mod_minus_0[of "lvl V2 t" "level b" "n_max (mem_pool_info V (pool b))"] apply fast

apply(subgoal_tac "block b div 4 ^ (level b - lvl V2 t) < n_max (mem_pool_info V (pool b)) * 4 ^ level b div 4 ^ (level b - lvl V2 t)")
  prefer 2 using mod_div_gt[of "block b" "n_max (mem_pool_info V (pool b)) * 4 ^ level b" "4 ^ (level b - lvl V2 t)"]
            apply fast
apply(subgoal_tac "n_max (mem_pool_info V (pool b)) * 4 ^ level b div 4 ^ (level b - lvl V2 t) mod 4 = 0")
  prefer 2 using mod_minus_div_4[of "lvl V2 t" "level b" "n_max (mem_pool_info V (pool b))"] apply fast

using mod_div_gt[of "block b div 4 ^ (level b - lvl V2 t)" 
    "n_max (mem_pool_info V (pool b)) * 4 ^ level b div 4 ^ (level b - lvl V2 t)" "4"]
apply fast
done


lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_aux_vars_h2:
"pool b \<in> mem_pools V \<Longrightarrow>
 inv_mempool_info V \<Longrightarrow>
 level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
 block b div 4 ^ (level b - lvl V t) = bn V2 t \<Longrightarrow>
 block b < length (bits (levels (mem_pool_info V (pool b)) ! level b)) \<Longrightarrow>
 lvl V t = lvl V2 t \<Longrightarrow>
 lvl V2 t \<le> level b \<Longrightarrow>
 0 < lvl V2 t  \<Longrightarrow>
  length (levels (mem_pool_info V (pool b))) = length (levels (mem_pool_info V2 (pool b))) \<Longrightarrow>
  length (bits (levels (mem_pool_info V (pool b)) ! (lvl V2 t - Suc NULL))) 
      = length (bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))) \<Longrightarrow>
  bits (levels (mem_pool_info V2 (pool b))
                     [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                        \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
                     (lvl V2 t - Suc NULL)) !
               (bn V2 t div 4) =
               FREEING"
apply(subgoal_tac "lvl V2 t - Suc 0 < length (levels (mem_pool_info V2 (pool b)))") prefer 2 apply auto[1]
apply(subgoal_tac "bn V2 t div 4 < length (bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL)))")
  prefer 2 
    (*apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b)) ! level b)) 
            = (n_max (mem_pool_info V (pool b))) * 4 ^ level b")
      prefer 2 apply(simp add: inv_mempool_info_def Let_def) apply auto[1]*)
    apply(subgoal_tac "level b > 0") prefer 2 apply auto[1]
    apply(subgoal_tac "n_max (mem_pool_info V (pool b)) * 4 ^ (lvl V2 t - Suc NULL) 
                        = length (bits (levels (mem_pool_info V (pool b)) ! (lvl V2 t - Suc NULL)))")
      prefer 2 apply(simp add:inv_mempool_info_def Let_def) 
  apply (metis inv_mempool_info_def lm11)
apply auto
done

(* mempool_free_stm8_atombody_rest_one_finalstm_inv_lvln_case1_h1 *)
lemma mempool_free_stm8_atombody_rest_one_finalstm_len_lvls: 
"(V2, V\<lparr>mem_pool_info := (mem_pool_info V)
             (pool b := mem_pool_info V (pool b)
                \<lparr>levels := levels (mem_pool_info V (pool b))
                   [lvl V2 t := (levels (mem_pool_info V (pool b)) ! lvl V2 t)
                      \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V2 t)[bn V2 t := FREE]\<rparr>]\<rparr>),
             freeing_node := (freeing_node V)(t := None)\<rparr>)
    \<in> gvars_conf_stable \<Longrightarrow>
    length (levels (mem_pool_info V2 (pool b))) = length (levels (mem_pool_info V (pool b)))"
apply(simp add:gvars_conf_stable_def gvars_conf_def)
done


axiomatization where mempool_free_stm8_atombody_rest_one_finalstm_inv_aux_vars:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
   {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow> 
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  y = x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr> \<Longrightarrow>
  inv_aux_vars y"


lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvl0_case1_h1:
"NULL < length (levels (mem_pool_info V2 (pool b))) \<Longrightarrow>
  bits (levels (mem_pool_info V2 (pool b)) ! NULL)[ia := FREEING] =
  bits (levels (mem_pool_info V2 (pool b))
        [NULL := (levels (mem_pool_info V2 (pool b)) ! NULL)
           \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! NULL)[ia := FREEING]\<rparr>] !
        NULL)"
by auto

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvl0_case1: 
"pool b \<in> mem_pools V2 \<Longrightarrow>
  inv V \<Longrightarrow>
  NULL < lvl V2 t \<Longrightarrow>
  pool b \<in> mem_pools V \<Longrightarrow>
  (*(V2, V\<lparr>mem_pool_info := set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t), 
        freeing_node := (freeing_node V)(t := None)\<rparr>)
  \<in> gvars_conf_stable \<Longrightarrow>
  \<forall>p. p \<noteq> pool b \<longrightarrow> mem_pool_info V2 p = set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) p \<Longrightarrow>*)
  \<forall>j. j \<noteq> lvl V2 t \<longrightarrow>
      levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) (pool b)) ! j =
      levels (mem_pool_info V2 (pool b)) ! j \<Longrightarrow>
  lvl V2 t \<le> level b \<Longrightarrow>
  lvl V t = lvl V2 t \<Longrightarrow>
  \<forall>i<length (bits (levels (mem_pool_info V (pool b)) ! NULL)). get_bit_s V (pool b) NULL i \<noteq> NOEXIST \<Longrightarrow>
  ia < length (bits (levels (mem_pool_info V2 (pool b))
                     [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                        \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! 
                          (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
                     NULL)) \<Longrightarrow>
  bits (levels (mem_pool_info V2 (pool b))
        [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
           \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
        NULL) !
  ia =
  NOEXIST \<Longrightarrow>
  False"
apply(simp add:set_bit_def) 
apply(subgoal_tac "levels (mem_pool_info V (pool b)) ! (lvl V2 t - 1) 
                      = levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - 1)") prefer 2
  apply(subgoal_tac "levels (mem_pool_info V (pool b))
        [lvl V2 t := (levels (mem_pool_info V (pool b)) ! lvl V2 t)
           \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V2 t)[bn V2 t := FREE]\<rparr>] ! (lvl V2 t - 1) 
                        = levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - 1)") prefer 2 apply auto[1]
    apply auto[1]
  apply auto[1]

apply(case_tac "lvl V2 t - Suc 0 = 0")
  apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b)) ! 0)) 
                    = length (bits (levels (mem_pool_info V2 (pool b)) ! 0))") prefer 2 apply auto[1]
  apply(subgoal_tac "length (levels (mem_pool_info V2 (pool b)))>0") prefer 2 apply auto[1]
  apply(subgoal_tac "ia < length (bits (levels (mem_pool_info V (pool b)) ! 0))") prefer 2 
    apply(rule subst[where s="length (bits (levels (mem_pool_info V2 (pool b)) ! NULL))" and 
                                    t="length (bits (levels (mem_pool_info V (pool b)) ! NULL))"])
      apply auto[1] 
    apply(rule subst[where t="length (bits (levels (mem_pool_info V2 (pool b)) ! NULL))" and 
                                    s="length (bits (levels (mem_pool_info V2 (pool b))
                       [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                          \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
                       NULL)) "]) 
      apply auto[1]
    apply auto[1]

  apply(case_tac "ia = bn V2 t div 4") 
    apply(subgoal_tac "bits (levels (mem_pool_info V2 (pool b))
          [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
             \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
          NULL) ! ia = FREEING") prefer 2 
      apply(rule subst[where s="0" and t="lvl V2 t - Suc 0"]) apply metis 
      apply(rule subst[where s="ia" and t="bn V2 t div 4"]) apply metis 
      apply(rule subst[where s="bits (levels (mem_pool_info V2 (pool b)) ! NULL)[ia := FREEING]" and 
                             t="bits (levels (mem_pool_info V2 (pool b))
          [NULL := (levels (mem_pool_info V2 (pool b)) ! NULL)\<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! NULL)
                    [ia := FREEING]\<rparr>] ! NULL)"]) apply auto[1] apply auto[1]
  apply (metis BlockState.distinct(25)) 

  (* ia \<noteq> bn V2 t div 4 *)
  apply(subgoal_tac "bits (levels (mem_pool_info V2 (pool b))
          [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
             \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
          NULL) ! ia \<noteq> NOEXIST") prefer 2 
    apply(rule subst[where s="0" and t="lvl V2 t - Suc 0"]) apply metis       
    apply(rule subst[where s="bits (levels (mem_pool_info V2 (pool b)) ! NULL)[bn V2 t div 4 := FREEING]" and 
                           t="bits (levels (mem_pool_info V2 (pool b))
          [NULL := (levels (mem_pool_info V2 (pool b)) ! NULL)\<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! NULL)
                    [bn V2 t div 4 := FREEING]\<rparr>] ! NULL)"]) apply auto[1] apply auto[1]
  apply fast

(* lvl V2 t - Suc 0 \<noteq> 0 *)
apply(subgoal_tac "bits (levels (mem_pool_info V2 (pool b))
          [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
             \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
          NULL) ! ia \<noteq> NOEXIST") prefer 2 
  apply(rule subst[where s="levels (mem_pool_info V2 (pool b)) ! NULL" and t="levels (mem_pool_info V2 (pool b))
          [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
             \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
          NULL"]) apply simp
  apply(subgoal_tac "length (bits (levels (mem_pool_info V2 (pool b)) ! NULL)) = length (bits (levels (mem_pool_info V2 (pool b))
                       [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                          \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
                       NULL)) ") prefer 2 apply simp
  apply presburger
apply fast
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvl0_case2:
"p \<in> mem_pools V2 \<Longrightarrow>
  inv V \<Longrightarrow>
  NULL < lvl V2 t \<Longrightarrow>
  pool b \<in> mem_pools V \<Longrightarrow>
  (V2, V\<lparr>mem_pool_info := set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t),
                     freeing_node := (freeing_node V)(t := None)\<rparr>)
            \<in> gvars_conf_stable \<Longrightarrow>
  \<forall>p. p \<noteq> pool b \<longrightarrow> mem_pool_info V2 p = set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) p \<Longrightarrow>
  level b < length (lsizes V2 t) \<Longrightarrow>
  p \<noteq> pool b \<Longrightarrow>
  ia < length (bits (levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) p) ! NULL)) \<Longrightarrow>
  get_bit (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t)) p NULL ia = NOEXIST \<Longrightarrow> False"
apply(simp add:set_bit_def) 
apply(subgoal_tac "\<forall>i<length (bits (levels (mem_pool_info V p) ! 0)). (bits (levels (mem_pool_info V p) ! 0)) ! i \<noteq> NOEXIST")
  prefer 2 apply(subgoal_tac "mem_pools V2 =  mem_pools V") prefer 2 apply(simp add:gvars_conf_stable_def gvars_conf_def)
  apply(simp add:inv_def inv_bitmap0_def Let_def)
apply auto
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvl0: 
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
   {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow> 
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  y = x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
        data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr> \<Longrightarrow>
  inv_bitmap0 y"
apply(simp add:inv_bitmap0_def Let_def)
apply clarify

apply(rule conjI)
  apply clarsimp
  apply(subgoal_tac "\<forall>i<length (bits (levels (mem_pool_info V (pool b)) ! 0)). 
                      (bits (levels (mem_pool_info V (pool b)) ! 0)) ! i \<noteq> NOEXIST")
  prefer 2 apply(simp add:inv_def inv_bitmap0_def Let_def)
  apply(subgoal_tac "levels (mem_pool_info V (pool b)) ! (lvl V2 t - 1) 
                        = levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - 1)") prefer 2
    apply(subgoal_tac "levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) (pool b)) ! (lvl V2 t - 1) 
                          = levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - 1)") prefer 2 apply auto[1]
    apply(simp add:set_bit_def)

  using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvl0_case1 apply blast

  apply clarsimp
  using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvl0_case2 apply blast
done

term "mp_free_precond8_3 t b \<alpha>"
term "free_stm8_precond2 V t b"
term "free_stm8_precond3 V t b"


lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvln_case1:
"pool b \<in> mem_pools V2 \<Longrightarrow>
  inv V \<Longrightarrow>
  NULL < lvl V2 t \<Longrightarrow>
  pool b \<in> mem_pools V \<Longrightarrow>
  level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  (V2, V\<lparr>mem_pool_info := set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t),
           freeing_node := (freeing_node V)(t := None)\<rparr>)
  \<in> gvars_conf_stable \<Longrightarrow>
  \<forall>j. j \<noteq> lvl V2 t \<longrightarrow>
      levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) (pool b)) ! j =
      levels (mem_pool_info V2 (pool b)) ! j \<Longrightarrow>
  bits (levels (mem_pool_info V2 (pool b)) ! lvl V2 t) =
          list_updates_n (bits (levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) (pool b)) ! lvl V2 t))
                         (bn V2 t div 4 * 4) 4 NOEXIST \<Longrightarrow>          
  lvl V2 t \<le> level b \<Longrightarrow>
  ia < length (bits (levels (mem_pool_info V2 (pool b))
                     [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                        \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                           [bn V2 t div 4 := FREEING]\<rparr>] !
                     (length (levels (mem_pool_info V2 (pool b))) - Suc NULL))) \<Longrightarrow>
  bits (levels (mem_pool_info V2 (pool b))
        [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
           \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
        (length (levels (mem_pool_info V2 (pool b))) - Suc NULL)) ! ia = DIVIDED \<Longrightarrow>
  False"
apply(simp add:set_bit_def)
apply(subgoal_tac "length (levels (mem_pool_info V2 (pool b))) 
                    = length (levels (mem_pool_info V (pool b)))") prefer 2 
  using mempool_free_stm8_atombody_rest_one_finalstm_len_lvls apply blast

apply(subgoal_tac "let bitsn = bits ((levels (mem_pool_info V (pool b)) ! (length (levels (mem_pool_info V (pool b))) - 1)))
                   in \<forall>i<length bitsn. bitsn ! i \<noteq> DIVIDED") prefer 2
  apply(simp add:inv_def inv_bitmapn_def)

apply(case_tac "lvl V2 t = length (levels (mem_pool_info V2 (pool b))) - Suc 0")
  apply(subgoal_tac "bits (levels (mem_pool_info V2 (pool b))
        [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
           \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
        (length (levels (mem_pool_info V2 (pool b))) - Suc NULL)) ! ia \<noteq> DIVIDED") 
    apply auto[1]
    apply(rule subst[where s="bits (levels (mem_pool_info V2 (pool b)) ! (length (levels (mem_pool_info V2 (pool b))) - Suc NULL))" 
                      and t="bits (levels (mem_pool_info V2 (pool b)) 
                              [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                                 \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
                              (length (levels (mem_pool_info V2 (pool b))) - Suc NULL))"])
      apply auto[1]
    apply(unfold Let_def)[1]
    apply(subgoal_tac "\<forall>i<length (bits (levels (mem_pool_info V2 (pool b)) ! lvl V2 t)). get_bit_s V2 (pool b) (lvl V2 t) i \<noteq> DIVIDED") 
    apply auto[1] 

    apply(rule list_neq_udpt_neq[of "bits (levels (mem_pool_info V (pool b)) ! lvl V2 t)" DIVIDED
                              "bits (levels (mem_pool_info V2 (pool b)) ! lvl V2 t)" "(bn V2 t div 4 * 4)" 4 NOEXIST])
      apply auto[1]
      using lst_udptn_set_eq[of 4 "bits (levels (mem_pool_info V (pool b)) ! lvl V2 t)" "bn V2 t" FREE NOEXIST]
        apply auto[1]
      apply blast

(* "lvl V2 t \<noteq> length (levels (mem_pool_info V2 (pool b))) - Suc 0" *)
apply(subgoal_tac "bits (levels (mem_pool_info V2 (pool b))
        [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
           \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
        (length (levels (mem_pool_info V2 (pool b))) - Suc NULL)) ! ia \<noteq> DIVIDED") 
  apply fast
  apply(rule subst[where s="levels (mem_pool_info V2 (pool b)) !
          (length (levels (mem_pool_info V2 (pool b))) - Suc NULL)" and t="levels (mem_pool_info V2 (pool b))
          [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
             \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
          (length (levels (mem_pool_info V2 (pool b))) - Suc NULL)"])
    apply auto[1]
  apply(unfold Let_def)[1]
  apply(subgoal_tac "levels (mem_pool_info V (pool b)) ! (length (levels (mem_pool_info V (pool b))) - 1) =
                      levels (mem_pool_info V2 (pool b)) ! (length (levels (mem_pool_info V (pool b))) - 1)")
    prefer 2 apply (metis One_nat_def)
by (metis One_nat_def Suc_diff_1 inv_mempool_info_def invariant.inv_def not_less nth_list_update_neq) 

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvln_case2:
"p \<in> mem_pools V2 \<Longrightarrow>
  inv V \<Longrightarrow>
  NULL < lvl V2 t \<Longrightarrow>
  level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  (V2, V\<lparr>mem_pool_info := set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t),
           freeing_node := (freeing_node V)(t := None)\<rparr>)
  \<in> gvars_conf_stable \<Longrightarrow>
  \<forall>p. p \<noteq> pool b \<longrightarrow> mem_pool_info V2 p = set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) p \<Longrightarrow>
  lvl V2 t \<le> level b \<Longrightarrow>
  p \<noteq> pool b \<Longrightarrow>
  ia < length (bits (levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) p) !
                     (length (levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) p)) - Suc NULL))) \<Longrightarrow>
  get_bit (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t)) p
   (length (levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) p)) - Suc NULL) ia =
  DIVIDED \<Longrightarrow>
  False"
apply(simp add:set_bit_def) 
apply(subgoal_tac "\<forall>i<length (bits ((levels (mem_pool_info V p) ! (length (levels (mem_pool_info V p)) - 1)))). 
                        bits ((levels (mem_pool_info V p) ! (length (levels (mem_pool_info V p)) - 1))) ! i \<noteq> DIVIDED")
  prefer 2 apply(subgoal_tac "mem_pools V2 =  mem_pools V") prefer 2 apply(simp add:gvars_conf_stable_def gvars_conf_def)
  apply(simp add:inv_def inv_bitmapn_def Let_def)
apply auto
done


lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvln:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
   {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow> 
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  y = x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr> \<Longrightarrow>
  inv_bitmapn y"
apply(simp add:inv_bitmapn_def Let_def)
apply clarify

apply(rule conjI)
  apply clarsimp
  using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvln_case1 apply blast

  apply clarsimp
  using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvln_case2 apply blast

done

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free_case1_h1:
"lvl V2 t - Suc NULL = ia \<Longrightarrow>
    lvl V2 t - Suc NULL < length (levels (mem_pool_info V2 (pool b))) \<Longrightarrow>
    bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING] =
    bits (levels (mem_pool_info V2 (pool b)
                  \<lparr>levels := levels (mem_pool_info V2 (pool b))
                     [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                        \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>]\<rparr>) !
          ia)"
by simp


lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free_case1_h2: 
"ia < length (levels (mem_pool_info V2 (pool b))) \<Longrightarrow>
  jj < length (bits (levels (mem_pool_info V2 (pool b))
                     [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                        \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
                     ia)) \<Longrightarrow>
  NULL < ia \<Longrightarrow>
  length (levels (mem_pool_info V2 (pool b))) = length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  length (bits (levels (mem_pool_info V2 (pool b)) ! ia)) = length (bits (levels (mem_pool_info V (pool b)) ! ia)) \<Longrightarrow>
  \<forall>jj<length (bits (levels (mem_pool_info V2 (pool b)) ! ia)).
     \<not> (let bits = bits (levels (mem_pool_info V (pool b)) ! ia); a = jj div 4 * 4
         in bits ! a = FREE \<and> bits ! (a + 1) = FREE \<and> bits ! (a + 2) = FREE \<and> bits ! (a + 3) = FREE) \<Longrightarrow>
  lvl V2 t - Suc NULL = ia \<Longrightarrow>
  levels (mem_pool_info V (pool b)) ! (lvl V2 t - Suc NULL) = levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL) \<Longrightarrow>
  \<not> (let bits = bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]; a = jj div 4 * 4
      in bits ! a = FREE \<and> bits ! (a + 1) = FREE \<and> bits ! (a + 2) = FREE \<and> bits ! (a + 3) = FREE)"
apply(unfold Let_def)
apply(rule subst[where s="list_updates_n (bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))) (bn V2 t div 4) 1 FREEING" and 
                       t="bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]"])
  using lst_updt1_eq_upd apply fast
apply(subgoal_tac "length (list_updates_n (bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))) (bn V2 t div 4) 1 FREEING) 
                  = length (bits (levels (mem_pool_info V2 (pool b)) ! ia))")
  prefer 2 using length_list_update_n apply fast
apply(subgoal_tac "\<forall>jj<length (list_updates_n (bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))) (bn V2 t div 4) 1 FREEING).
     \<not> (let a = jj div 4 * 4
         in list_updates_n (bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))) (bn V2 t div 4) 1 FREEING ! a = FREE \<and>
            list_updates_n (bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))) (bn V2 t div 4) 1 FREEING ! (a + 1) = FREE \<and>
            list_updates_n (bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))) (bn V2 t div 4) 1 FREEING ! (a + 2) = FREE \<and>
            list_updates_n (bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))) (bn V2 t div 4) 1 FREEING ! (a + 3) = FREE)") 
  prefer 2
  apply(rule partnerbits_udptn_notbit_partbits[of "bits (levels (mem_pool_info V2 (pool b)) ! ia)" FREE FREEING 
          "list_updates_n (bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))) (bn V2 t div 4) 1 FREEING" "(bn V2 t div 4)" 1])
    apply(unfold Let_def)[1] apply metis
    apply blast 
    apply fast
  apply(unfold Let_def)
  apply(subgoal_tac "length (bits (levels (mem_pool_info V2 (pool b))
                         [lvl V2 t - Suc 0 := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0))
                            \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0))[bn V2 t div 4 := FREEING]\<rparr>] !
                         ia)) = length (bits (levels (mem_pool_info V2 (pool b)) ! ia))") prefer 2
    using mempool_free_stm8_atombody_rest_one_finalstm_inv_mempool_info_h2 apply fast
by metis


lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free_case1_h3:
"lvl V2 t - Suc NULL \<noteq> ia \<Longrightarrow>
    bits (levels (mem_pool_info V2 (pool b)) ! ia) =
    bits (levels (mem_pool_info V2 (pool b)
                  \<lparr>levels := levels (mem_pool_info V2 (pool b))
                     [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                        \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>]\<rparr>) !
          ia)"
by auto

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free_case1: 
"pool b \<in> mem_pools V2 \<Longrightarrow>
  inv V \<Longrightarrow>
  NULL < lvl V2 t \<Longrightarrow>
  partner_bits (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) (pool b)) (lvl V2 t) (bn V2 t) \<Longrightarrow>
  pool b \<in> mem_pools V \<Longrightarrow>
  level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  (V2, V\<lparr>mem_pool_info := set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t),
           freeing_node := (freeing_node V)(t := None)\<rparr>)
  \<in> gvars_conf_stable \<Longrightarrow>
  block b < length (bits (levels (mem_pool_info V (pool b)) ! level b)) \<Longrightarrow>
  \<forall>j. j \<noteq> lvl V2 t \<longrightarrow>
      levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) (pool b)) ! j =
      levels (mem_pool_info V2 (pool b)) ! j \<Longrightarrow>
  level b < length (lsizes V2 t) \<Longrightarrow>
  bits (levels (mem_pool_info V2 (pool b)) ! lvl V2 t) =
  list_updates_n (bits (levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) (pool b)) ! lvl V2 t))
   (bn V2 t div 4 * 4) 4 NOEXIST \<Longrightarrow>
  lvl V2 t \<le> level b \<Longrightarrow>
  ia < length (levels (mem_pool_info V2 (pool b))) \<Longrightarrow>
  jj < length (bits (levels (mem_pool_info V2 (pool b))
                    [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                       \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                          [bn V2 t div 4 := FREEING]\<rparr>] !
                    ia)) \<Longrightarrow>
  NULL < ia \<Longrightarrow>
  partner_bits
   (mem_pool_info V2 (pool b)
    \<lparr>levels := levels (mem_pool_info V2 (pool b))
       [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
          \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>]\<rparr>)
   ia jj \<Longrightarrow>
  False"
apply(simp add:set_bit_def)
apply(subgoal_tac "length (levels (mem_pool_info V2 (pool b))) 
                    = length (levels (mem_pool_info V (pool b)))") prefer 2 
  using mempool_free_stm8_atombody_rest_one_finalstm_len_lvls apply blast

apply(subgoal_tac "\<not> partner_bits (mem_pool_info V2 (pool b) \<lparr>levels := levels (mem_pool_info V2 (pool b))
         [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
            \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>]\<rparr>)
     ia jj") apply fast 

apply(subgoal_tac "length (bits (levels (mem_pool_info V2 (pool b)) ! ia)) = length (bits (levels (mem_pool_info V (pool b)) ! ia))")
  prefer 2 apply(case_tac "lvl V2 t = ia") apply(simp add:set_bit_def) apply presburger
apply(subgoal_tac "\<forall>jj<length (bits (levels (mem_pool_info V2 (pool b)) ! ia)).  \<not> partner_bits (mem_pool_info V (pool b)) ia jj")
  prefer 2 apply(simp add:inv_def inv_bitmap_not4free_def Let_def)

apply(case_tac "lvl V2 t = ia")
  apply(rule subst[where s="partner_bits (mem_pool_info V2 (pool b)) ia jj" and 
        t="partner_bits (mem_pool_info V2 (pool b) \<lparr>levels := levels (mem_pool_info V2 (pool b))
         [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
            \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>]\<rparr>)
     ia jj"]) apply(simp add:partner_bits_def Let_def)

  apply(subgoal_tac "bits (levels (mem_pool_info V2 (pool b)) ! lvl V2 t) =
    list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t)) (bn V2 t div 4 * 4) 4 NOEXIST") prefer 2
    using lst_udptn_set_eq[of 4 "bits (levels (mem_pool_info V (pool b)) ! lvl V2 t)" "bn V2 t" FREE NOEXIST] apply simp

  apply(unfold partner_bits_def)[1]
  apply(subgoal_tac "\<not> (let a = jj div 4 * 4
      in list_updates_n (bits (levels (mem_pool_info V (pool b)) ! ia)) (bn V2 t div 4 * 4) 4 NOEXIST ! a = FREE \<and>
         list_updates_n (bits (levels (mem_pool_info V (pool b)) ! ia)) (bn V2 t div 4 * 4) 4 NOEXIST ! (a + 1) = FREE \<and>
         list_updates_n (bits (levels (mem_pool_info V (pool b)) ! ia)) (bn V2 t div 4 * 4) 4 NOEXIST ! (a + 2) = FREE \<and>
         list_updates_n (bits (levels (mem_pool_info V (pool b)) ! ia)) (bn V2 t div 4 * 4) 4 NOEXIST ! (a + 3) = FREE)")
    prefer 2
    apply(rule partnerbits_udptn_notbit_partbits[rule_format, of "bits (levels (mem_pool_info V (pool b)) ! ia)" FREE NOEXIST
          "list_updates_n (bits (levels (mem_pool_info V (pool b)) ! ia)) (bn V2 t div 4 * 4) 4 NOEXIST" 
          "bn V2 t div 4 * 4" 4 jj])
      apply(unfold Let_def)[1] apply presburger
      apply blast apply fast apply force 
  apply(unfold Let_def)[1] apply presburger

(* lvl V2 t \<noteq> ia *)
(* lvl V2 t - Suc 0 = ia *)
apply(case_tac "lvl V2 t - Suc 0 = ia")
  apply(unfold partner_bits_def)
  apply(rule subst[where s="bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0))[bn V2 t div 4 := FREEING]" 
                     and t="bits (levels (mem_pool_info V2 (pool b)
                                 \<lparr>levels := levels (mem_pool_info V2 (pool b))
                                    [lvl V2 t - Suc 0 := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0))
                                       \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0))[bn V2 t div 4 := FREEING]\<rparr>]\<rparr>) !
                         ia)"])
    apply(subgoal_tac "lvl V2 t - Suc NULL < length (levels (mem_pool_info V2 (pool b)))") prefer 2 apply blast
    using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free_case1_h1 apply blast

  apply(subgoal_tac "levels (mem_pool_info V (pool b)) ! (lvl V2 t - Suc 0) = levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0)")
    prefer 2 apply presburger
  using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free_case1_h2 apply blast

(* lvl V2 t \<noteq> ia *)
(* lvl V2 t - Suc 0 \<noteq> ia *)
apply(rule subst[where s="bits (levels (mem_pool_info V2 (pool b)) ! ia)" and 
                       t="bits (levels (mem_pool_info V2 (pool b)
                                 \<lparr>levels := levels (mem_pool_info V2 (pool b))
                                    [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                                       \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>]\<rparr>) !
                         ia)"])
  using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free_case1_h3 apply blast

apply(rule subst[where s="levels (mem_pool_info V (pool b)) ! ia" and t="levels (mem_pool_info V2 (pool b)) ! ia"])
  apply metis
apply(unfold Let_def)

apply(subgoal_tac "length (bits (levels (mem_pool_info V2 (pool b))
                  [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                     \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
                  ia)) =
    length (bits (levels (mem_pool_info V2 (pool b)) ! ia))") prefer 2 
  using mempool_free_stm8_atombody_rest_one_finalstm_inv_mempool_info_h2 apply blast
by metis

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free_case2:
"p \<in> mem_pools V2 \<Longrightarrow>
  inv V \<Longrightarrow>
  NULL < lvl V2 t \<Longrightarrow>
  partner_bits (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) (pool b)) (lvl V2 t) (bn V2 t) \<Longrightarrow>
  pool b \<in> mem_pools V \<Longrightarrow>
  level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  (V2, V\<lparr>mem_pool_info := set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t),
           freeing_node := (freeing_node V)(t := None)\<rparr>)
  \<in> gvars_conf_stable \<Longrightarrow>
  lvl V2 t \<le> level b \<Longrightarrow>
  \<forall>p. p \<noteq> pool b \<longrightarrow> mem_pool_info V2 p = set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) p \<Longrightarrow>
  p \<noteq> pool b \<Longrightarrow>
  ia < length (levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) p)) \<Longrightarrow>
  jj < length (bits (levels (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) p) ! ia)) \<Longrightarrow>
  NULL < ia \<Longrightarrow> partner_bits (set_bit_free (mem_pool_info V) (pool b) (lvl V2 t) (bn V2 t) p) ia jj \<Longrightarrow> False"
apply(simp add:set_bit_def)
apply(subgoal_tac "length (levels (mem_pool_info V2 (pool b))) 
                    = length (levels (mem_pool_info V (pool b)))") prefer 2 
  using mempool_free_stm8_atombody_rest_one_finalstm_len_lvls apply blast

apply(subgoal_tac "\<not> partner_bits (mem_pool_info V p) ia jj") apply fast 

apply(subgoal_tac "p \<in> mem_pools V") prefer 2 apply(simp add:gvars_conf_stable_def gvars_conf_def)
apply(subgoal_tac "\<forall>jj<length (bits (levels (mem_pool_info V p) ! ia)).  \<not> partner_bits (mem_pool_info V p) ia jj")
  prefer 2 apply(simp add:inv_def inv_bitmap_not4free_def Let_def)

by blast

lemma mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
   {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow> 
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  y = x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
         data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr> \<Longrightarrow>
  inv_bitmap_not4free y"
apply(simp add:inv_bitmap_not4free_def Let_def)
apply clarify
apply(rule conjI)
  apply clarsimp
  using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free_case1 apply blast

  apply clarsimp
  using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free_case2 apply blast
done


lemma mempool_free_stm8_atombody_rest_one_finalstm_inv':
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
   {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow> 
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  y = x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr> \<Longrightarrow>
  inv y"
apply(rule subst[where s="inv_cur y \<and> inv_thd_waitq y \<and> inv_mempool_info y 
              \<and> inv_bitmap_freelist y \<and> inv_bitmap y \<and> inv_aux_vars y 
              \<and> inv_bitmap0 y \<and> inv_bitmapn y \<and> inv_bitmap_not4free y" and t="inv y"])
using inv_def[of y] apply fast

apply(rule conjI) using mempool_free_stm8_atombody_rest_one_finalstm_inv_cur[of V t b \<alpha> V2 x y] apply fast
apply(rule conjI) using mempool_free_stm8_atombody_rest_one_finalstm_inv_thd_waitq[of V t b \<alpha> V2 x y] apply fast
apply(rule conjI) using mempool_free_stm8_atombody_rest_one_finalstm_inv_mempool_info[of V t b \<alpha> V2 x y] apply fast
apply(rule conjI) using mempool_free_stm8_atombody_rest_one_finalstm_inv_bitmap_freelist[of V t b \<alpha> V2 x y] apply fast
apply(rule conjI) using mempool_free_stm8_atombody_rest_one_finalstm_inv_bitmap[of V t b \<alpha> V2 x y] apply fast
apply(rule conjI) using mempool_free_stm8_atombody_rest_one_finalstm_inv_aux_vars[of V t b \<alpha> V2 x y] apply fast
apply(rule conjI) using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvl0[of V t b \<alpha> V2 x y] apply fast
apply(rule conjI) using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvln[of V t b \<alpha> V2 x y] apply fast
                  using mempool_free_stm8_atombody_rest_one_finalstm_inv_lvls_not4free[of V t b \<alpha> V2 x y] apply fast

done


lemma mempool_free_stm8_atombody_rest_one_finalstm_inv:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr>
                  \<in> \<lbrace>\<acute>inv\<rbrace>"
using mempool_free_stm8_atombody_rest_one_finalstm_inv'[of V t b \<alpha> V2 x
        "x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
           data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr>"] apply fast
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_h2:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr>
                  \<in> \<lbrace>\<acute>allocating_node t = None\<rbrace>"
by (simp add:Let_def block_ptr_def)


lemma mempool_free_stm8_atombody_rest_one_finalstm_h1_2:
"V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  y = x\<lparr>freeing_node := freeing_node x(t \<mapsto>
      \<lparr>pool = pool b, level = lvl x t, block = bn x t,
         data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr> \<Longrightarrow>
  y \<in> \<lbrace>\<acute>(Pair V)
      \<in> {(s, r). (cur s \<noteq> Some t \<longrightarrow> gvars_nochange s r \<and> lvars_nochange t s r) \<and>
                  (cur s = Some t \<longrightarrow> invariant.inv s \<longrightarrow> invariant.inv r) \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' s r)}\<rbrace>"
apply(subgoal_tac "(cur V \<noteq> Some t \<longrightarrow> gvars_nochange V y \<and> lvars_nochange t V y) \<and>
                  (cur V = Some t \<longrightarrow> invariant.inv V \<longrightarrow> invariant.inv y) \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' V y)")
  prefer 2 
  apply(rule conjI)
    apply(subgoal_tac "cur V = Some t") prefer 2 apply fast apply fast
  apply(rule conjI)
    apply(rule impI)+ using mempool_free_stm8_atombody_rest_one_finalstm_inv'[of V t b \<alpha> V2 x y] apply fast
  apply(rule allI) apply(rule impI) apply(simp add:lvars_nochange_def Let_def)

apply fast
done


lemma mempool_free_stm8_atombody_rest_one_finalstm_h1_h1:
"\<forall>j. j \<noteq> lvl V t \<longrightarrow> levels (mem_pool_info V (pool b)) ! j = levels (mem_pool_info V2 (pool b)) ! j \<Longrightarrow>
          bits (levels (mem_pool_info V2 (pool b)) ! lvl V t) =
          list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE])
           (block b div 4 ^ (level b - lvl V t) div 4 * 4) 4 NOEXIST \<Longrightarrow>
 length (bits (levels (mem_pool_info V (pool b)) ! ia)) =
 length (bits (levels (mem_pool_info V2 (pool b))
               [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                  \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
               ia))"
apply(rule subst[where s="length (bits (levels (mem_pool_info V2 (pool b))!ia))" and t="length (bits (levels (mem_pool_info V2 (pool b))
                     [lvl V2 t - Suc 0 := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0))
                        \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc 0))[bn V2 t div 4 := FREEING]\<rparr>] !
                     ia))"])
  apply(case_tac "ia = lvl V2 t - Suc 0")
    apply(case_tac "ia < length (levels (mem_pool_info V2 (pool b)))")
      apply auto[1] apply auto[1] apply auto[1]

apply(case_tac "ia = lvl V t") 
  apply(subgoal_tac "length (list_updates_n
     (bits (levels (mem_pool_info V (pool b))
            [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
               \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
            ia))
     (block b div 4 ^ (level b - lvl V t) div 4 * 4) 4 NOEXIST) = length (bits (levels (mem_pool_info V (pool b))
            [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
               \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
            ia))")
    prefer 2 using length_list_update_n apply fast
  apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b))
                  [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                     \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
                  ia)) = length (bits (levels (mem_pool_info V (pool b)) ! ia))")
    prefer 2 apply(case_tac "ia = lvl V t ")
    apply(case_tac "ia < length (levels (mem_pool_info V (pool b)))")
      apply auto[1] apply auto[1] apply auto[1]
  apply auto[1]

  (* ia \<noteq> lvl V t *)
  apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b))
    [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
       \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
    ia)) = length (bits (levels (mem_pool_info V (pool b)) ! ia))") 
    prefer 2 apply(case_tac "ia = lvl V t") apply(case_tac "ia < length (levels (mem_pool_info V (pool b)))")
      apply auto[1] apply auto[1] apply auto[1]
apply auto[1]
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_h1:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b \<Longrightarrow>
  x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr>
                  \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace>"
apply(unfold Mem_pool_free_guar_def)
apply(rule pairv_rId)
apply(rule pairv_IntI) apply(rule pairv_IntI)

(* gvars_conf_stable *) 
apply(unfold gvars_conf_stable_def gvars_conf_def)[1]
apply clarify apply(simp add:Let_def set_bit_def) 
  apply clarify using mempool_free_stm8_atombody_rest_one_finalstm_h1_h1[of V t b V2] apply blast


(* {(s, r). (cur s \<noteq> Some t \<longrightarrow> gvars_nochange s r \<and> lvars_nochange t s r) \<and>
                    (cur s = Some t \<longrightarrow> invariant.inv s \<longrightarrow> invariant.inv r) \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' s r)} *)
using mempool_free_stm8_atombody_rest_one_finalstm_h1_2[of V t b \<alpha> V2 x
      "x\<lparr>freeing_node := freeing_node x(t \<mapsto>
           \<lparr>pool = pool b, level = lvl x t, block = bn x t,
              data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t)
                      (bn x t)\<rparr>)\<rparr>"] apply fast

(* \<lbrace>\<ordmasculine>tick = \<ordfeminine>tick\<rbrace> *)
apply(simp add:Let_def)
done


lemma mempool_free_stm8_atombody_rest_one_finalstm_I1: 
  "x\<in>\<lbrace>\<acute>invariant.inv\<rbrace> \<Longrightarrow>
       x\<in>\<lbrace>\<acute>allocating_node t = None\<rbrace> \<Longrightarrow>
       x\<in>\<lbrace>\<acute>invariant.inv \<and> \<acute>allocating_node t = None\<rbrace>"
by auto

lemma mempool_free_stm8_atombody_rest_one_finalstm_h3_h1:
"inv V \<and>
  pool b \<in> mem_pools V2 \<and>
  level b < length (levels (mem_pool_info V (pool b))) \<and> lvl V2 t \<le> level b \<and> NULL < lvl V2 t \<Longrightarrow>
  mem_pools V = mem_pools V2 \<and>
  lvl V t = lvl V2 t \<Longrightarrow>
  n_max (mem_pool_info V (pool b)) * 4 ^ (lvl V2 t - Suc NULL) =
  length (bits (levels (mem_pool_info V (pool b)) ! (lvl V2 t - Suc NULL)))"
apply(simp add:inv_def inv_mempool_info_def Let_def)  apply auto[1]
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_h3:
" invariant.inv V \<and>
   pool b \<in> mem_pools V2 \<and>
   level b < length (levels (mem_pool_info V (pool b))) \<and>
   block b < length (bits (levels (mem_pool_info V (pool b)) ! level b)) \<and>
   level b < length (lsizes V2 t) \<and>
   bn V t < length (bits (levels (mem_pool_info V (pool b)) ! lvl V2 t)) \<and>
   lvl V2 t \<le> level b \<and>
   NULL < lvl V2 t  \<Longrightarrow>
   mem_pools V = mem_pools V2 \<and>
   (\<forall>p. 
        (\<forall>i. length (bits (levels (mem_pool_info V2 p) ! i)) =
             length (bits (levels (if p = pool b
                                   then mem_pool_info V (pool b)
                                        \<lparr>levels := levels (mem_pool_info V (pool b))
                                           [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                              \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>]\<rparr>
                                   else mem_pool_info V p) !
                           i)))) \<and>
   (\<forall>p. p \<noteq> pool b \<longrightarrow> mem_pool_info V2 p = mem_pool_info V p) \<and>
   (\<forall>j. j \<noteq> lvl V t \<longrightarrow> levels (mem_pool_info V (pool b)) ! j = levels (mem_pool_info V2 (pool b)) ! j) \<and>
         bits (levels (mem_pool_info V2 (pool b)) ! lvl V t) =
         list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE])
          (block b div 4 ^ (level b - lvl V t) div 4 * 4) (i V2 t) NOEXIST \<and>
   
   block b div 4 ^ (level b - lvl V t) = bn V2 t \<and>
   lvl V t = lvl V2 t \<and> ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t = lsz V2 t \<and> lsizes V t = lsizes V2 t \<and> i V2 t \<le> 4 \<and> i V2 t = 4 \<Longrightarrow>
   x = V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - Suc NULL), bn := (bn V2)(t := bn V2 t div 4),
            mem_pool_info := (mem_pool_info V2)
              (pool b := mem_pool_info V2 (pool b)
                 \<lparr>levels := levels (mem_pool_info V2 (pool b))
                    [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                       \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>]\<rparr>)\<rparr> \<Longrightarrow>
   bn V2 t div 4
   < length (bits (levels (mem_pool_info V2 (pool b))
                   [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                      \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
                   (lvl V2 t - Suc NULL)))"
apply(rule subst[where s= "length (bits (levels (mem_pool_info V (pool b)) ! (lvl V2 t - Suc NULL)))" and t = 
                      "length (bits (levels (mem_pool_info V2 (pool b))
                                 [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                                    \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
                                 (lvl V2 t - Suc NULL))) "])
  apply(subgoal_tac "\<forall>j. j \<noteq> lvl V t \<longrightarrow> levels (mem_pool_info V (pool b)) ! j = levels (mem_pool_info V2 (pool b)) ! j") 
    prefer 2 apply fast
    apply(subgoal_tac "bits (levels (mem_pool_info V2 (pool b)) ! lvl V t) = 
          list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE])
          (block b div 4 ^ (level b - lvl V t) div 4 * 4) (i V2 t) NOEXIST")
      prefer 2 apply fast 
    using mempool_free_stm8_atombody_rest_one_finalstm_h1_h1[of V t b V2 "(lvl V2 t - Suc NULL)"] apply auto[1]

apply(rule subst[where s="(n_max (mem_pool_info V (pool b))) * 4 ^  (lvl V2 t - Suc 0)" 
                   and t="length (bits (levels (mem_pool_info V (pool b)) ! (lvl V2 t - Suc 0)))"])
  using mempool_free_stm8_atombody_rest_one_finalstm_h3_h1 apply fast

apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b)) ! level b)) 
        = (n_max (mem_pool_info V (pool b))) * 4 ^ level b")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def Let_def)

apply(rule lm11[of V2 t b V]) apply simp apply simp apply metis
done

lemma mempool_free_stm8_atombody_rest_one_finalstm_h4:
"(\<not> free_block_r V2 t \<longrightarrow> freeing_node V t = None) \<and>
         \<alpha> = (if \<exists>y. freeing_node V t = Some y then lvl V t + 1 else NULL) \<and>
         V \<in> (if NULL < \<alpha> then UNIV else {}) \<Longrightarrow> free_block_r V2 t"
apply auto
done

lemma mempool_free_stm8_atombody_rest_one_finalstm:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
  {free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b}
    \<subseteq> \<lbrace>\<acute>(freeing_node_update
           (\<lambda>_. \<acute>freeing_node(t \<mapsto>
               \<lparr>pool = pool b, level = \<acute>lvl t, block = \<acute>bn t,
                  data = block_ptr (\<acute>mem_pool_info (pool b)) (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ \<acute>lvl t) (\<acute>bn t)\<rparr>)))
        \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> mp_free_precond8_inv t b (\<alpha> - 1)\<rbrace>"

apply(rule subsetI)
apply(subgoal_tac "x = free_stm8_atombody_rest_cond3 (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1), bn := (bn V2)(t := bn V2 t div 4)\<rparr>) t b")
  prefer 2 apply fast
apply(subgoal_tac "x\<lparr>freeing_node := (freeing_node x) (t := Some \<lparr>pool = pool b, level = lvl x t, block = bn x t,
                  data = block_ptr (mem_pool_info x (pool b)) (ALIGN4 (max_sz (mem_pool_info x (pool b))) div 4 ^ lvl x t) (bn x t)\<rparr>)\<rparr>
                  \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> mp_free_precond8_inv t b (\<alpha>-1)")
  apply blast

apply(rule IntI)
(* \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> *)
using mempool_free_stm8_atombody_rest_one_finalstm_h1[of V t b \<alpha> V2] apply meson

apply(rule IntI)
apply(rule IntI)
apply(rule IntI)

(* \<in> \<lbrace>\<acute>invariant.inv \<and> \<acute>allocating_node t = None\<rbrace> *)
apply(rule mempool_free_stm8_atombody_rest_one_finalstm_I1)
  using mempool_free_stm8_atombody_rest_one_finalstm_inv[of V t b \<alpha> V2] apply meson
  using mempool_free_stm8_atombody_rest_one_finalstm_h2[of V t b \<alpha> V2] apply meson

(* \<lbrace>pool b \<in> \<acute>mem_pools \<and> level b < length (levels (\<acute>mem_pool_info (pool b)))
    \<and> block b < length (bits (levels (\<acute>mem_pool_info (pool b))!(level b)))
    \<and> data b = block_ptr (\<acute>mem_pool_info (pool b)) ((ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))) div (4 ^ (level b))) (block b)\<rbrace> *)
apply(simp add:Let_def gvars_conf_stable_def gvars_conf_def block_ptr_def set_bit_def)
apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b)) ! level b)) = 
                      length (bits (levels (mem_pool_info V2 (pool b))
                                 [lvl V2 t - Suc NULL := (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))
                                    \<lparr>bits := bits (levels (mem_pool_info V2 (pool b)) ! (lvl V2 t - Suc NULL))[bn V2 t div 4 := FREEING]\<rparr>] !
                                 level b)) ")
  prefer 2 apply(subgoal_tac "\<forall>j. j \<noteq> lvl V t \<longrightarrow> levels (mem_pool_info V (pool b)) ! j 
                  = levels (mem_pool_info V2 (pool b)) ! j") prefer 2 apply fast
    apply(subgoal_tac "bits (levels (mem_pool_info V2 (pool b)) ! lvl V t) =
         list_updates_n (bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE])
          (block b div 4 ^ (level b - lvl V t) div 4 * 4) (i V2 t) NOEXIST")
      prefer 2 apply fast
    using mempool_free_stm8_atombody_rest_one_finalstm_h1_h1[of V t b V2 "level b"] apply argo
apply auto[1]

(* \<lbrace>level b < length (\<acute>lsizes t)
     \<and> (\<forall>ii<length (\<acute>lsizes t). \<acute>lsizes t ! ii = (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b)))) div (4 ^ ii))
     \<and> \<acute>bn t < length (bits (levels (\<acute>mem_pool_info (pool b))!(\<acute>lvl t)))
     \<and> \<acute>bn t = (block b) div (4 ^ (level b - \<acute>lvl t)) 
     \<and> \<acute>lvl t \<le> level b
     \<and> (\<acute>free_block_r t \<longrightarrow> 
          (\<exists>blk. \<acute>freeing_node t = Some blk \<and> pool blk = pool b \<and> level blk = \<acute>lvl t \<and> block blk = \<acute>bn t)
        \<and> \<acute>alloc_memblk_data_valid (pool b) (the (\<acute>freeing_node t)))
     \<and> (\<not> \<acute>free_block_r t \<longrightarrow> \<acute>freeing_node t = None) \<rbrace> *)
apply(simp add:Let_def gvars_conf_stable_def gvars_conf_def block_ptr_def set_bit_def)
apply(rule conjI)
  using mempool_free_stm8_atombody_rest_one_finalstm_h3 apply blast

apply(rule conjI)
  apply(rule subst[where s="lvl V t" and t="lvl V2 t"]) apply fast
  apply (metis Nat.add_diff_assoc div_mult2_eq plus_1_eq_Suc power_add power_commutes power_one_right)

apply(rule conjI)
  apply (metis Suc_pred le_imp_less_Suc nat_le_linear not_less)

apply(rule conjI) 
  apply(rule subst[where s="max_sz (mem_pool_info V (pool b))" and t="ALIGN4 (max_sz (mem_pool_info V (pool b)))"])
    using inv_maxsz_align4 apply auto[1]
  apply clarify apply(rule conjI)
  apply fast

  apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b)) ! level b)) = (n_max (mem_pool_info V (pool b))) * 4 ^ level b")
    prefer 2 apply(simp add:inv_def inv_mempool_info_def Let_def) 
  apply(subgoal_tac "level b > 0 ") prefer 2 apply auto[1]
  apply(subgoal_tac "block b < n_max (mem_pool_info V (pool b)) * 4 ^ level b") prefer 2 apply argo
  apply(subgoal_tac "block b div 4 ^ (level b - lvl V2 t) = bn V2 t") prefer 2 apply metis
  using lm11[of V2 t b V] apply meson

  using mempool_free_stm8_atombody_rest_one_finalstm_h4[of V2 t V] apply fast

apply(simp add:Let_def)
apply clarsimp
apply auto
done

term "free_stm8_precond2 V t b"

lemma mempool_free_stm8_atombody_rest_one:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
  V2 \<in> free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace> \<Longrightarrow>
   \<Gamma> \<turnstile>\<^sub>I Some (\<acute>lvl := \<acute>lvl(t := \<acute>lvl t - 1);; 
      \<acute>bn := \<acute>bn(t := \<acute>bn t div 4);; 
      \<acute>mem_pool_info := set_bit_freeing \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bn t);;
       \<acute>freeing_node := \<acute>freeing_node(t \<mapsto>\<lparr>pool = pool b, level = \<acute>lvl t, block = \<acute>bn t,
          data = block_ptr (\<acute>mem_pool_info (pool b)) (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ \<acute>lvl t) (\<acute>bn t)\<rparr>)) 
  sat\<^sub>p [{V2}, {(s, t). s = t}, UNIV, 
        \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> mp_free_precond8_inv t b (\<alpha>-1)]"
apply(rule Seq[where mid="{free_stm8_atombody_rest_cond3 (free_stm8_atombody_rest_cond2 (free_stm8_atombody_rest_cond1 V2 t b) t b) t b}"])
apply(rule Seq[where mid="{free_stm8_atombody_rest_cond2 (free_stm8_atombody_rest_cond1 V2 t b) t b}"])
apply(rule Seq[where mid="{free_stm8_atombody_rest_cond1 V2 t b}"])

(* \<acute>lvl := \<acute>lvl(t := \<acute>lvl t - 1);; *)
apply(rule Basic)
  apply fast apply fast using stable_id2 apply fast using stable_id2 apply fast

(* \<acute>bn := \<acute>bn(t := \<acute>bn t div 4);;  *)
apply(rule Basic)
  apply fast apply fast using stable_id2 apply fast using stable_id2 apply fast

(* \<acute>mem_pool_info := set_bit_freeing \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bn t);; *)
apply(rule Basic)
  apply(simp add:set_bit_def Let_def) apply fast using stable_id2 apply fast using stable_id2 apply fast

(* \<acute>freeing_node := \<acute>freeing_node(t \<mapsto>\<lparr>pool = pool b, level = \<acute>lvl t, block = \<acute>bn t,
          data = block_ptr (\<acute>mem_pool_info (pool b)) (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ \<acute>lvl t) (\<acute>bn t)\<rparr>) *)
apply(rule Basic)
  apply(rule subst[where s="bn V2" and t="bn (V2\<lparr>lvl := (lvl V2)(t := lvl V2 t - 1)\<rparr>)"])
    apply auto[1]
  using mempool_free_stm8_atombody_rest_one_finalstm[of V t b \<alpha> V2] apply meson
  apply fast using stable_id2 apply fast using stable_id2 apply fast
done

lemma mempool_free_stm8_atombody_rest:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
    \<Gamma> \<turnstile>\<^sub>I Some (\<acute>lvl := \<acute>lvl(t := \<acute>lvl t - 1);; 
      \<acute>bn := \<acute>bn(t := \<acute>bn t div 4);; 
      \<acute>mem_pool_info := set_bit_freeing \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bn t);;
       \<acute>freeing_node := \<acute>freeing_node(t \<mapsto>\<lparr>pool = pool b, level = \<acute>lvl t, block = \<acute>bn t,
          data = block_ptr (\<acute>mem_pool_info (pool b)) (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ \<acute>lvl t) (\<acute>bn t)\<rparr>)) 
  sat\<^sub>p [free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace>, {(s, t). s = t}, UNIV, 
        \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> mp_free_precond8_inv t b (\<alpha> - 1)]"
using mempool_free_stm8_atombody_rest_one[of V t b \<alpha>]
  Allprecond[where U="free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace>" and
                   P="Some (\<acute>lvl := \<acute>lvl(t := \<acute>lvl t - 1);; 
                  \<acute>bn := \<acute>bn(t := \<acute>bn t div 4);; 
                  \<acute>mem_pool_info := set_bit_freeing \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bn t);;
                   \<acute>freeing_node := \<acute>freeing_node(t \<mapsto>\<lparr>pool = pool b, level = \<acute>lvl t, block = \<acute>bn t,
                      data = block_ptr (\<acute>mem_pool_info (pool b)) (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ \<acute>lvl t) (\<acute>bn t)\<rparr>)) " and
                      rely="{(x, y). x = y}" and 
                      guar= UNIV and post= "\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> mp_free_precond8_inv t b (\<alpha> - 1)"]
apply meson
done


abbreviation "free_stm8_bd2_cond1 V t b \<equiv> V\<lparr>j := (j V)(t := lvl V t)\<rparr>"
abbreviation "free_stm8_bd2_cond2 V t b \<equiv> V\<lparr>lbn := (lbn V)(t := bn V t)\<rparr>"
abbreviation "free_stm8_bd2_cond3 V t b \<equiv> V\<lparr>lvl := (lvl V)(t := j V t - 1)\<rparr>"
abbreviation "free_stm8_bd2_cond4 V t b \<equiv> V\<lparr>bn := (bn V)(t := lbn V t div 4)\<rparr>"
abbreviation "free_stm8_bd2_cond5 V t b \<equiv> 
  let minf = mem_pool_info V (pool b) in 
    V\<lparr>mem_pool_info:= (mem_pool_info V) (pool b := minf \<lparr>levels := (levels minf) 
      [lvl V t := ((levels minf) ! (lvl V t)) \<lparr>bits := (bits ((levels minf) ! (lvl V t))) [bn V t := FREEING]\<rparr>] \<rparr>)\<rparr>"

lemma mempool_free_stm8_atombody_else_blockfit:
  "V \<in> mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  free_stm8_precond2 V t b \<in> \<lbrace>block_fits (\<acute>mem_pool_info (pool b)) (\<acute>blk t) (\<acute>lsz t)\<rbrace>"
  apply(simp add:block_fits_def block_ptr_def buf_size_def set_bit_def)
  apply(rule subst[where s="max_sz (mem_pool_info V (pool b))" and t="ALIGN4 (max_sz (mem_pool_info V (pool b)))"])
    apply(simp add: inv_def) using inv_mempool_info_maxsz_align4[rule_format,of V "pool b"] apply metis

  apply(subgoal_tac "length (bits ((levels (mem_pool_info V (pool b))) ! level b)) = (n_max (mem_pool_info V (pool b))) * 4 ^ (level b)")
    prefer 2 apply(simp add: inv_def inv_mempool_info_def Let_def)

  apply(subgoal_tac "max_sz (mem_pool_info V (pool b)) mod 4 ^ lvl V t = 0")
    prefer 2 apply(subgoal_tac "\<exists>n. max_sz (mem_pool_info V (pool b)) = (4 * n) * (4 ^ n_levels (mem_pool_info V (pool b)))")
      prefer 2 apply(simp add:inv_def) using inv_mempool_info_def[rule_format, of V] apply meson
      apply(subgoal_tac "length (levels (mem_pool_info V (pool b))) = n_levels (mem_pool_info V (pool b))")
        prefer 2 apply(simp add:inv_def inv_mempool_info_def) apply metis
    apply(simp add: inv_def inv_mempool_info_def)
    using ge_pow_mod_0[of "lvl V t" "n_levels (mem_pool_info V (pool b))"]
    apply (metis add_diff_inverse_nat add_lessD1 ge_pow_mod_0 le_antisym nat_less_le) 

  apply(subgoal_tac "block b div 4 ^ (level b - lvl V t) < n_max (mem_pool_info V (pool b)) * 4 ^ lvl V t")
    prefer 2 apply (metis (no_types, lifting) add_lessD1 inv_mempool_info_def invariant.inv_def le_Suc_ex)

  apply(rule block_fits0_h1[of "max_sz (mem_pool_info V (pool b))" "4 ^ lvl V t" 
    "block b div 4 ^ (level b - lvl V t)" "n_max (mem_pool_info V (pool b))"])
    apply blast apply blast
done

lemma mempool_free_stm8_atombody_else_inv_mempool_info:
"inv_mempool_info V \<Longrightarrow>
    inv_mempool_info
     (V\<lparr>freeing_node := (freeing_node V)(t := None),
          mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
            (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                        (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
          free_block_r := (free_block_r V)(t := False)\<rparr>)"
  apply(simp add:inv_mempool_info_def append_free_list_def set_bit_def) apply clarify
  apply(rule conjI) apply meson
  apply(rule conjI) apply meson
  apply(rule conjI) apply meson
  apply(rule conjI) apply meson
  apply(rule conjI) apply meson
  apply clarify 
  apply(subgoal_tac "(\<forall>i<length (levels (mem_pool_info V (pool b))). 
              length (bits (levels (mem_pool_info V (pool b)) ! i)) = n_max (mem_pool_info V (pool b)) * 4 ^ i)")
    prefer 2 apply(simp add:Let_def)
  apply(case_tac "i = lvl V t") 
by auto


lemma mempool_free_stm8_atombody_else_inv_bitmap_freelist:
"inv_mempool_info V \<and> inv_bitmap_freelist V \<and> inv_aux_vars V \<Longrightarrow>
 level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  block b < length (bits (levels (mem_pool_info V (pool b)) ! level b)) \<Longrightarrow>
  block b div 4 ^ (level b - lvl V t) < length (bits (levels (mem_pool_info V (pool b)) ! lvl V t)) \<Longrightarrow>
  lvl V t \<le> level b \<Longrightarrow>
  freeing_node V t = Some blka \<Longrightarrow>
  pool blka = pool b \<Longrightarrow>
  level blka = lvl V t \<Longrightarrow>
  block blka = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
  inv_bitmap_freelist
   (V\<lparr>freeing_node := (freeing_node V)(t := None),
        mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
          (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                      (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
        free_block_r := (free_block_r V)(t := False)\<rparr>)"
  apply(simp add:inv_bitmap_freelist_def append_free_list_def set_bit_def block_ptr_def) apply clarify
  apply(simp add:Let_def) 
  apply(rule subst[where s="max_sz (mem_pool_info V (pool b))" and t="ALIGN4 (max_sz (mem_pool_info V (pool b)))"])
    apply (metis inv_mempool_info_maxsz_align4)

  (* \<forall>j < length bts. bts ! j = FREE \<longleftrightarrow> buf mp + j * (max_sz mp div (4 ^ i)) \<in> set fl *)
  apply(rule conjI) apply clarify apply(rename_tac "ii" "jj")
    apply(case_tac "ii \<noteq> lvl V t") apply force
    apply(case_tac "jj = block b div 4 ^ (level b - lvl V t)")
      apply clarsimp

      apply(subgoal_tac "bits (levels (mem_pool_info V (pool b)) ! ii) ! jj = bits (levels (mem_pool_info V (pool b))
                  [lvl V t := (levels (mem_pool_info V (pool b))
                      [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                         \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] ! lvl V t)
                     \<lparr>free_list := free_list (levels (mem_pool_info V (pool b)) [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                             \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] ! lvl V t) @
                        [buf (mem_pool_info V (pool b)) + ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] !
                  ii) ! jj")
        prefer 2 apply fastforce
      apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b))!ii)) = length (bits (levels (mem_pool_info V (pool b))
                                [lvl V t :=  (levels (mem_pool_info V (pool b)) [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                       \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] ! lvl V t)
                                   \<lparr>free_list := free_list (levels (mem_pool_info V (pool b)) [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                      \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] ! lvl V t) @
                                      [buf (mem_pool_info V (pool b)) + max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] ! ii))")
            prefer 2 apply fastforce
      apply(subgoal_tac "free_list (levels (mem_pool_info V (pool b)) ! ii) @
                                        [buf (mem_pool_info V (pool b)) +
                                         max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]  = free_list (levels (mem_pool_info V (pool b))
                                  [lvl V t :=  (levels (mem_pool_info V (pool b))
                                      [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                         \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
                                      lvl V t)
                                     \<lparr>free_list := free_list (levels (mem_pool_info V (pool b)) [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                             \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !  lvl V t) @
                                        [buf (mem_pool_info V (pool b)) +
                                         max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] ! ii)")
          prefer 2 apply clarsimp
      apply(case_tac "bits (levels (mem_pool_info V (pool b)) ! ii) ! jj = FREE")
        apply(subgoal_tac "(buf (mem_pool_info V (pool b)) + jj * (max_sz (mem_pool_info V (pool b)) div 4 ^ ii) 
                              \<in> set (free_list (levels (mem_pool_info V (pool b)) ! ii)))")
          prefer 2 apply simp
        apply clarsimp

        apply(subgoal_tac "(buf (mem_pool_info V (pool b)) + jj * (max_sz (mem_pool_info V (pool b)) div 4 ^ ii) 
                              \<notin> set (free_list (levels (mem_pool_info V (pool b)) ! ii)))")
          prefer 2 apply simp
        apply(subgoal_tac "buf (mem_pool_info V (pool b)) + max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))
                          \<noteq> buf (mem_pool_info V (pool b)) + jj * (max_sz (mem_pool_info V (pool b)) div 4 ^ ii)")
          prefer 2 apply(subgoal_tac "max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t > 0") 
                    prefer 2 apply(simp add:inv_mempool_info_def Let_def)
                      apply(subgoal_tac "\<exists>n>NULL. max_sz (mem_pool_info V (pool b)) = 4 * n * 4 ^ n_levels (mem_pool_info V (pool b))")
                        prefer 2 apply auto[1]
                      apply(subgoal_tac "lvl V t < n_levels (mem_pool_info V (pool b))")
                        prefer 2 apply auto[1]
                      apply(metis divisors_zero ge_pow_mod_0 gr0I mod0_div_self mult_0_right power_not_zero zero_neq_numeral)
            apply auto[1]
        
        apply(subgoal_tac "buf (mem_pool_info V (pool b)) + jj * (max_sz (mem_pool_info V (pool b)) div 4 ^ ii) 
                              \<notin> set (free_list (levels (mem_pool_info V (pool b)) ! ii) @
                                        [buf (mem_pool_info V (pool b)) +
                                         max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))])")
          prefer 2 apply auto[1]

        apply auto[1]
      
  (* \<forall>j < length fl. (\<exists>n. n < n_max mp * (4 ^ i) \<and> fl ! j = buf mp + n * (max_sz mp div (4 ^ i))) *)
  apply(rule conjI) 
    apply clarify apply(rename_tac "ii" "jj")
      apply(case_tac "ii \<noteq> lvl V t") apply force
      apply(subgoal_tac "free_list (levels (mem_pool_info V (pool b)) ! ii) @
                                        [buf (mem_pool_info V (pool b)) +
                                         max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]  = free_list (levels (mem_pool_info V (pool b))
                                  [lvl V t :=  (levels (mem_pool_info V (pool b))
                                      [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                         \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
                                      lvl V t)
                                     \<lparr>free_list := free_list (levels (mem_pool_info V (pool b)) [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                             \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !  lvl V t) @
                                        [buf (mem_pool_info V (pool b)) +
                                         max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] ! ii)")
          prefer 2 apply clarsimp
      apply(case_tac "jj < length (free_list (levels (mem_pool_info V (pool b)) ! ii))")
        apply (simp add: nth_append)
      apply(case_tac "jj = length (free_list (levels (mem_pool_info V (pool b)) ! ii))")
        apply(subgoal_tac "(free_list (levels (mem_pool_info V (pool b)) ! ii) @
                            [buf (mem_pool_info V (pool b)) +
                             max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]) ! jj 
                          = buf (mem_pool_info V (pool b)) +
                             max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))")
          prefer 2 apply clarsimp
        apply(subgoal_tac "block b div 4 ^ (level b - lvl V t) < n_max (mem_pool_info V (pool b)) * 4 ^ ii")
          prefer 2 apply (metis inv_mempool_info_def) 
          apply auto[1]
      apply auto[1]

  (* distinct fl *)
  apply(subgoal_tac "distinct (free_list (levels (mem_pool_info V (pool b)) ! i))")
    prefer 2 apply auto[1] apply(rename_tac "ii")
  apply(case_tac "ii \<noteq> lvl V t") apply force
  apply(subgoal_tac "free_list (levels (mem_pool_info V (pool b)) ! ii) @
                                  [buf (mem_pool_info V (pool b)) +
                                   max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]  = free_list (levels (mem_pool_info V (pool b))
                            [lvl V t :=  (levels (mem_pool_info V (pool b))
                                [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                   \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !
                                lvl V t)
                               \<lparr>free_list := free_list (levels (mem_pool_info V (pool b)) [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                       \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]\<rparr>] !  lvl V t) @
                                  [buf (mem_pool_info V (pool b)) +
                                   max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] ! ii)")
    prefer 2 apply clarsimp
  
  apply(subgoal_tac "buf (mem_pool_info V (pool b)) +
                      max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t)) 
                    \<notin> set (free_list (levels (mem_pool_info V (pool b)) ! ii))")
    prefer 2 apply(subgoal_tac "get_bit (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) = FREEING")
               prefer 2 apply(simp add:inv_aux_vars_def) apply metis
    apply (metis BlockState.distinct(15) semiring_normalization_rules(7))
  apply auto
done 

lemma 
  "pool b \<in> mem_pools V \<Longrightarrow>
    lvl V t \<le> level b \<Longrightarrow>
    level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
    block b div 4 ^ (level b - lvl V t) < length (bits (levels (mem_pool_info V (pool b)) ! lvl V t)) \<Longrightarrow>
    V2 = V\<lparr>freeing_node := (freeing_node V)(t := None),
          mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
            (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                        (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
          free_block_r := (free_block_r V)(t := False)\<rparr> \<Longrightarrow>
      \<exists>lv bl. bits (levels (mem_pool_info V2 (pool b)) ! lv) = bits (levels (mem_pool_info V (pool b)) ! lv) [bl := FREE] 
          \<and> (\<forall>lv'. lv \<noteq> lv' \<longrightarrow>  bits (levels (mem_pool_info V2 (pool b)) ! lv') =  bits (levels (mem_pool_info V (pool b)) ! lv') )"
apply(simp add:append_free_list_def set_bit_def block_ptr_def)
apply(subgoal_tac "bits (levels (mem_pool_info V2 (pool b)) ! lvl V t) = bits (levels (mem_pool_info V (pool b)) ! lvl V t) [block b div 4 ^ (level b - lvl V t) := FREE] ")
  prefer 2 apply auto[1]
apply(subgoal_tac "\<forall>lv'. lvl V t \<noteq> lv' \<longrightarrow>  bits (levels (mem_pool_info V2 (pool b)) ! lv') =  bits (levels (mem_pool_info V (pool b)) ! lv')")
  prefer 2 apply clarify apply auto[1]
apply(rule exI[where x="lvl V t"],auto)
done

lemma mempool_free_stm8_atombody_else_inv_bitmap:
"inv_bitmap V \<and> inv_aux_vars V \<Longrightarrow>
    pool b \<in> mem_pools V \<Longrightarrow>
    level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
    block b < length (bits (levels (mem_pool_info V (pool b)) ! level b)) \<Longrightarrow>
    block b div 4 ^ (level b - lvl V t) < length (bits (levels (mem_pool_info V (pool b)) ! lvl V t)) \<Longrightarrow>
    lvl V t \<le> level b \<Longrightarrow>
    freeing_node V t = Some blka \<Longrightarrow>
    pool blka = pool b \<Longrightarrow>
    level blka = lvl V t \<Longrightarrow>
    block blka = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
    V2 = V\<lparr>freeing_node := (freeing_node V)(t := None),
          mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
            (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                        (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
          free_block_r := (free_block_r V)(t := False)\<rparr> \<Longrightarrow>
    inv_bitmap V2"
apply(unfold inv_bitmap_def) apply clarify

apply(case_tac "p = pool b")
  apply(subgoal_tac "\<exists>lv bl. bits (levels (mem_pool_info V (pool b)) ! lv) ! bl = FREEING 
            \<and> bits (levels (mem_pool_info V2 (pool b)) ! lv) = bits (levels (mem_pool_info V (pool b)) ! lv) [bl := FREE] 
            \<and> (\<forall>lv'. lv \<noteq> lv' \<longrightarrow>  bits (levels (mem_pool_info V2 (pool b)) ! lv') =  bits (levels (mem_pool_info V (pool b)) ! lv') )")
    prefer 2 apply(simp add:append_free_list_def set_bit_def block_ptr_def)
    apply(subgoal_tac "bits (levels (mem_pool_info V (pool b)) ! lvl V t) ! (block b div 4 ^ (level b - lvl V t)) = FREEING ")
      prefer 2 apply(simp add:inv_aux_vars_def) apply metis
    apply(subgoal_tac "bits (levels (mem_pool_info V2 (pool b)) ! lvl V t) = bits (levels (mem_pool_info V (pool b)) ! lvl V t) [block b div 4 ^ (level b - lvl V t) := FREE] ")
      prefer 2 apply auto[1]
    apply(subgoal_tac "\<forall>lv'. lvl V t \<noteq> lv' \<longrightarrow>  bits (levels (mem_pool_info V2 (pool b)) ! lv') =  bits (levels (mem_pool_info V (pool b)) ! lv')")
      prefer 2 apply clarify apply auto[1]
    apply(rule exI[where x="lvl V t"]) apply auto[1]
  
  apply(subgoal_tac "length (levels (mem_pool_info V (pool b))) = length (levels (mem_pool_info V2 (pool b)))")
    prefer 2 apply(simp add:append_free_list_def set_bit_def block_ptr_def)
  
  apply(subgoal_tac "inv_bitmap_mp V (pool b)") prefer 2 apply(simp add:inv_bitmap_def)
  
  apply(rule subst[where s="V2" and t="V\<lparr>freeing_node := (freeing_node V)(t := None),
            mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
              (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                          (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
            free_block_r := (free_block_r V)(t := False)\<rparr>"]) apply fast
  
  using inv_bitmap_freeing2free[of V "pool b" V2] apply fast

  (* p \<noteq> pool b *)
  apply(subgoal_tac "mem_pool_info V p = mem_pool_info
                   (V\<lparr>freeing_node := (freeing_node V)(t := None),
                        mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
                          (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                                      (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
                        free_block_r := (free_block_r V)(t := False)\<rparr>) p")
    prefer 2 apply(simp add:append_free_list_def set_bit_def block_ptr_def)
  apply(subgoal_tac "mem_pools V = mem_pools (V\<lparr>freeing_node := (freeing_node V)(t := None),
                             mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
                               (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                                           (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
                             free_block_r := (free_block_r V)(t := False)\<rparr>)")
    prefer 2 apply(simp add:append_free_list_def set_bit_def block_ptr_def)
  by (smt BlockState.distinct(13))


lemma mempool_free_stm8_atombody_else_inv_aux_vars:
"inv_mempool_info V \<and> inv_aux_vars V \<Longrightarrow>
  allocating_node V t = None \<Longrightarrow>
  pool b \<in> mem_pools V \<Longrightarrow>
  level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  block b < length (bits (levels (mem_pool_info V (pool b)) ! level b)) \<Longrightarrow>
  block b div 4 ^ (level b - lvl V t) < length (bits (levels (mem_pool_info V (pool b)) ! lvl V t)) \<Longrightarrow>
  bn V t = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
  lvl V t \<le> level b \<Longrightarrow>
  freeing_node V t = Some blka \<Longrightarrow>
  pool blka = pool b \<Longrightarrow>
  level blka = lvl V t \<Longrightarrow>
  block blka = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
  inv_aux_vars
   (V\<lparr>freeing_node := (freeing_node V)(t := None),
        mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
          (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                      (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
        free_block_r := (free_block_r V)(t := False)\<rparr>)"
  apply(simp add:inv_aux_vars_def append_free_list_def set_bit_def block_ptr_def) apply clarify
  apply(rule subst[where s="max_sz (mem_pool_info V (pool b))" and t="ALIGN4 (max_sz (mem_pool_info V (pool b)))"])
    apply (metis inv_mempool_info_maxsz_align4)

  (* \<forall>t n. freeing_node s t = Some n \<longrightarrow> get_bit (mem_pool_info s) (pool n) (level n) (block n) = FREEING *)
  apply(rule conjI) apply clarify 
    apply(subgoal_tac "\<not>(pool n = pool blka \<and> level n = level blka \<and> block n = block blka)")
      prefer 2 apply blast
    apply(case_tac "pool n \<noteq> pool blka") apply auto[1] 
    apply(case_tac "level n \<noteq> level blka") apply (metis (no_types, lifting) nth_list_update_neq) 
    apply(case_tac "block n \<noteq> block blka") 
      apply(subgoal_tac "bits (levels (mem_pool_info V (pool b))
                  [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                     \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE],
                        free_list :=
                          free_list (levels (mem_pool_info V (pool b)) ! lvl V t) @
                          [buf (mem_pool_info V (pool b)) +
                           max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] !
                  level n) !
            block n = bits (levels (mem_pool_info V (pool b)) ! level n) ! block n")
        prefer 2 apply(subgoal_tac "bits (levels (mem_pool_info V (pool b))
                  [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                     \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE],
                        free_list :=
                          free_list (levels (mem_pool_info V (pool b)) ! lvl V t) @
                          [buf (mem_pool_info V (pool b)) +
                           max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] !
                  level n) = bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE]")
                  prefer 2 apply auto[1] apply auto[1]
          apply metis
    apply fast

  (* \<forall>n. get_bit (mem_pool_info s) (pool n) (level n) (block n) = FREEING \<and> mem_block_addr_valid s n 
                \<longrightarrow> (\<exists>t. freeing_node s t = Some n) *)
  apply(rule conjI) apply clarify
    apply(rule conjI) apply clarify
      apply(subgoal_tac "bits (levels (mem_pool_info V (pool b)) ! level n) ! block n = FREEING
                        \<and> (lvl V t \<noteq> level n \<or> block b div 4 ^ (level b - lvl V t) \<noteq> block n)")
        prefer 2 apply(case_tac "lvl V t = level n") apply(case_tac "block b div 4 ^ (level b - lvl V t) = block n") 
          apply clarsimp apply clarsimp apply clarsimp
      apply(subgoal_tac "mem_block_addr_valid V n")
        prefer 2 apply(simp add:mem_block_addr_valid_def)
      apply(subgoal_tac "blka \<noteq> n")
        prefer 2 apply metis 
      apply (metis option.inject) 
    apply clarify 
      apply(subgoal_tac "mem_block_addr_valid V n")
        prefer 2 apply(simp add:mem_block_addr_valid_def)
      apply (metis option.inject)
  
  (* \<forall>t n. allocating_node s t = Some n \<longrightarrow> get_bit (mem_pool_info s) (pool n) (level n) (block n) = ALLOCATING *)
  apply(rule conjI) apply clarify
    apply(subgoal_tac "get_bit_s V (pool n) (level n) (block n) = ALLOCATING") prefer 2 apply blast
    apply(case_tac "lvl V t = level n") apply(case_tac "block b div 4 ^ (level b - lvl V t) = block n") 
      apply metis apply clarsimp apply clarsimp

  apply clarify
  apply(rule conjI) apply clarify (* \<forall>n. get_bit (mem_pool_info s) (pool n) (level n) (block n) = ALLOCATING \<and> mem_block_addr_valid s n 
                \<longrightarrow> (\<exists>t. allocating_node s t = Some n) *)
    apply(subgoal_tac "bits (levels (mem_pool_info V (pool b)) ! level n) ! block n = ALLOCATING")
      prefer 2 apply(case_tac "lvl V t = level n") apply(case_tac "block b div 4 ^ (level b - lvl V t) = block n") 
        apply clarsimp apply clarsimp apply clarsimp
    apply(subgoal_tac "mem_block_addr_valid V n")
      prefer 2 apply(simp add:mem_block_addr_valid_def)
    apply metis

  apply clarify
  apply(subgoal_tac "mem_block_addr_valid V n")
      prefer 2 apply(simp add:mem_block_addr_valid_def)
  apply metis
done

lemma mempool_free_stm8_atombody_else_inv_bitmap0:
"inv_mempool_info V \<and> inv_bitmap0 V \<Longrightarrow>
  allocating_node V t = None \<Longrightarrow>
  pool b \<in> mem_pools V \<Longrightarrow>
  level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  block b < length (bits (levels (mem_pool_info V (pool b)) ! level b)) \<Longrightarrow>
  block b div 4 ^ (level b - lvl V t) < length (bits (levels (mem_pool_info V (pool b)) ! lvl V t)) \<Longrightarrow>
  bn V t = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
  lvl V t \<le> level b \<Longrightarrow>
  freeing_node V t = Some blka \<Longrightarrow>
  pool blka = pool b \<Longrightarrow>
  level blka = lvl V t \<Longrightarrow>
  block blka = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
  inv_bitmap0
   (V\<lparr>freeing_node := (freeing_node V)(t := None),
        mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
          (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                      (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
        free_block_r := (free_block_r V)(t := False)\<rparr>)"
apply(simp add:inv_bitmap0_def inv_mempool_info_def append_free_list_def set_bit_def block_ptr_def ALIGN4_def Let_def) apply clarsimp
apply(subgoal_tac "get_bit_s V (pool b) 0 i \<noteq> NOEXIST") prefer 2 
  apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b))
                           [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                              \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE],
                                 free_list :=
                                   free_list (levels (mem_pool_info V (pool b)) ! lvl V t) @
                                   [buf (mem_pool_info V (pool b)) +
                                    (max_sz (mem_pool_info V (pool b)) + 3) div 4 * 4 div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] !
                           0)) = length (bits (levels (mem_pool_info V (pool b)) ! 0))") prefer 2 
    apply(case_tac "lvl V t = 0") apply clarsimp 
    apply(rule subst[where s="bits (levels (mem_pool_info V (pool b)) ! 0)[block b div 4 ^ (level b - lvl V t) := FREE]" 
                       and t="bits (levels (mem_pool_info V (pool b))
                       [0 := (levels (mem_pool_info V (pool b)) ! 0)
                          \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! NULL)[block b div 4 ^ level b := FREE],
                             free_list :=
                               free_list (levels (mem_pool_info V (pool b)) ! NULL) @
                               [buf (mem_pool_info V (pool b)) + (max_sz (mem_pool_info V (pool b)) + 3) div 4 * 4 * (block b div 4 ^ level b)]\<rparr>] !
                       0)"]) apply auto[1] apply auto[1]
    apply auto[1]
  apply auto[1]

apply(case_tac "lvl V t = 0") 
  apply(case_tac "i = block b div 4 ^ (level b - lvl V t)") 
apply auto[1] apply auto[1] apply auto[1]
done

lemma mempool_free_stm8_atombody_else_inv_bitmapn:
"inv_mempool_info V \<and> inv_bitmapn V \<Longrightarrow>
  allocating_node V t = None \<Longrightarrow>
  pool b \<in> mem_pools V \<Longrightarrow>
  level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  block b < length (bits (levels (mem_pool_info V (pool b)) ! level b)) \<Longrightarrow>
  block b div 4 ^ (level b - lvl V t) < length (bits (levels (mem_pool_info V (pool b)) ! lvl V t)) \<Longrightarrow>
  bn V t = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
  lvl V t \<le> level b \<Longrightarrow>
  freeing_node V t = Some blka \<Longrightarrow>
  pool blka = pool b \<Longrightarrow>
  level blka = lvl V t \<Longrightarrow>
  block blka = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
  inv_bitmapn
   (V\<lparr>freeing_node := (freeing_node V)(t := None),
        mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
          (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                      (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
        free_block_r := (free_block_r V)(t := False)\<rparr>)"
apply(simp add:inv_bitmapn_def inv_mempool_info_def append_free_list_def set_bit_def block_ptr_def ALIGN4_def Let_def) apply clarsimp

apply(subgoal_tac "get_bit_s V (pool b) (length (levels (mem_pool_info V (pool b))) - Suc 0) i \<noteq> DIVIDED") prefer 2 
  apply(subgoal_tac "length (bits (levels (mem_pool_info V (pool b))
                           [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                              \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE],
                                 free_list :=
                                   free_list (levels (mem_pool_info V (pool b)) ! lvl V t) @
                                   [buf (mem_pool_info V (pool b)) +
                                    (max_sz (mem_pool_info V (pool b)) + 3) div 4 * 4 div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] !
                           (length (levels (mem_pool_info V (pool b))) - Suc 0))) 
                      = length (bits (levels (mem_pool_info V (pool b)) ! (length (levels (mem_pool_info V (pool b))) - Suc 0)))") prefer 2 
    apply(case_tac "lvl V t = (length (levels (mem_pool_info V (pool b))) - Suc 0)") apply clarsimp 
    apply(rule subst[where s="bits (levels (mem_pool_info V (pool b)) ! (length (levels (mem_pool_info V (pool b))) - Suc 0))
                                [block b div 4 ^ (level b - lvl V t) := FREE]" 
                       and t="bits (levels (mem_pool_info V (pool b))
                       [(length (levels (mem_pool_info V (pool b))) - Suc 0) := 
                          (levels (mem_pool_info V (pool b)) ! (length (levels (mem_pool_info V (pool b))) - Suc 0))
                          \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! NULL)[block b div 4 ^ level b := FREE],
                             free_list :=
                               free_list (levels (mem_pool_info V (pool b)) ! NULL) @
                               [buf (mem_pool_info V (pool b)) + (max_sz (mem_pool_info V (pool b)) + 3) div 4 * 4 * (block b div 4 ^ level b)]\<rparr>] !
                       (length (levels (mem_pool_info V (pool b))) - Suc 0))"]) apply auto[1] apply auto[1]
    apply auto[1]

apply(case_tac "lvl V t = (length (levels (mem_pool_info V (pool b))) - Suc 0)") 
  apply(case_tac "i = block b div 4 ^ (level b - lvl V t)") 
apply auto[1] apply auto[1] apply auto[1]
done

lemma mempool_free_stm8_atombody_else_inv_bitmap_not4free:
"lvl V t = NULL \<or>
    \<not> partner_bits (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
        (block b div 4 ^ (level b - lvl V t)) \<Longrightarrow>
  inv_mempool_info V \<and> inv_bitmap_not4free V \<Longrightarrow>
  allocating_node V t = None \<Longrightarrow>
  pool b \<in> mem_pools V \<Longrightarrow>
  level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  block b < length (bits (levels (mem_pool_info V (pool b)) ! level b)) \<Longrightarrow>
  block b div 4 ^ (level b - lvl V t) < length (bits (levels (mem_pool_info V (pool b)) ! lvl V t)) \<Longrightarrow>
  bn V t = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
  lvl V t \<le> level b \<Longrightarrow>
  freeing_node V t = Some blka \<Longrightarrow>
  pool blka = pool b \<Longrightarrow>
  level blka = lvl V t \<Longrightarrow>
  block blka = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
  inv_bitmap_not4free
   (V\<lparr>freeing_node := (freeing_node V)(t := None),
        mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
          (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                      (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
        free_block_r := (free_block_r V)(t := False)\<rparr>)"
apply(simp add:inv_bitmap_not4free_def inv_mempool_info_def append_free_list_def 
                set_bit_def block_ptr_def ALIGN4_def Let_def) 
apply clarsimp

apply(case_tac "lvl V t = 0") 
apply clarsimp
apply(simp add:partner_bits_def Let_def) apply auto[1]

(* lvl V t \<noteq> 0 *)
apply clarsimp 
apply(case_tac "i = lvl V t")
  apply(simp add:partner_bits_def Let_def)
  apply clarsimp 
  apply(case_tac "j div 4 = block b div 4 ^ (level b - lvl V t) div 4")
    apply auto[1]
    apply auto[1]

(* i \<noteq> lvl V t *)
apply(simp add:partner_bits_def Let_def)
apply clarsimp 
done

lemma mempool_free_stm8_atombody_else_inv:
"lvl V t = NULL \<or>
  \<not> partner_bits (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
      (block b div 4 ^ (level b - lvl V t)) \<Longrightarrow>
  inv V \<Longrightarrow>
  allocating_node V t = None \<Longrightarrow>
  pool b \<in> mem_pools V \<Longrightarrow>
  level b < length (levels (mem_pool_info V (pool b))) \<Longrightarrow>
  block b < length (bits (levels (mem_pool_info V (pool b)) ! level b)) \<Longrightarrow>
  data b = block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ level b) (block b) \<Longrightarrow>
  level b < length (lsizes V t) \<Longrightarrow>
  \<forall>ii<length (lsizes V t). lsizes V t ! ii = ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ ii \<Longrightarrow>
  block b div 4 ^ (level b - lvl V t) < length (bits (levels (mem_pool_info V (pool b)) ! lvl V t)) \<Longrightarrow>
  bn V t = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
  lvl V t \<le> level b \<Longrightarrow>
  free_block_r V t \<Longrightarrow>
  lsz V t = ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t \<Longrightarrow>
  blk V t = block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)) \<Longrightarrow>
  cur V = Some t \<Longrightarrow>
  data blka = buf (mem_pool_info V (pool b)) + block b div 4 ^ (level b - lvl V t) * (max_sz (mem_pool_info V (pool b)) div 4 ^ lvl V t) \<Longrightarrow>
  block b div 4 ^ (level b - lvl V t) < n_max (mem_pool_info V (pool b)) * 4 ^ lvl V t \<Longrightarrow>
  freeing_node V t = Some y \<Longrightarrow>
  pool y = pool b \<Longrightarrow>
  level y = lvl V t \<Longrightarrow>
  block y = block b div 4 ^ (level b - lvl V t) \<Longrightarrow>
  inv
   (V\<lparr>freeing_node := (freeing_node V)(t := None),
        mem_pool_info := (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)))
          (pool b := append_free_list (set_bit_free (mem_pool_info V) (pool b) (lvl V t) (block b div 4 ^ (level b - lvl V t)) (pool b)) (lvl V t)
                      (block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t) (block b div 4 ^ (level b - lvl V t)))),
        free_block_r := (free_block_r V)(t := False)\<rparr>)"
  apply(simp add:inv_def)
  apply(rule conjI) apply(simp add:inv_cur_def Mem_pool_free_guar_def)
  apply(rule conjI) apply(simp add:inv_thd_waitq_def append_free_list_def set_bit_def) apply smt
  apply(rule conjI) using mempool_free_stm8_atombody_else_inv_mempool_info apply blast
  apply(rule conjI) using mempool_free_stm8_atombody_else_inv_bitmap_freelist apply blast
  apply(rule conjI) using mempool_free_stm8_atombody_else_inv_bitmap apply blast
  apply(rule conjI) using mempool_free_stm8_atombody_else_inv_aux_vars apply blast
  apply(rule conjI) using mempool_free_stm8_atombody_else_inv_bitmap0 apply blast
  apply(rule conjI) using mempool_free_stm8_atombody_else_inv_bitmapn apply blast
                    using mempool_free_stm8_atombody_else_inv_bitmap_not4free apply blast
done

lemma mp_free_stm8_intI: 
"{V} \<subseteq> \<lbrace>\<acute>(free_block_r_update (\<lambda>_. \<acute>free_block_r(t := False))) \<in> A\<rbrace> \<Longrightarrow>
      {V} \<subseteq> \<lbrace>\<acute>(free_block_r_update (\<lambda>_. \<acute>free_block_r(t := False))) \<in> B\<rbrace> \<Longrightarrow>
      {V} \<subseteq> \<lbrace>\<acute>(free_block_r_update (\<lambda>_. \<acute>free_block_r(t := False))) \<in> A \<inter> B\<rbrace>"
by auto

lemma mempool_free_stm8_atombody_else_h1: 
"V\<in> \<lbrace>\<acute>free_block_r t\<rbrace> \<inter> mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> - \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
  {let V2 = free_stm8_precond2 V t b in V2\<lparr>mem_pool_info := (mem_pool_info V2)
              (pool b := append_free_list (mem_pool_info V2 (pool b)) (lvl V2 t) (blk V2 t))\<rparr>}
  \<subseteq> \<lbrace>\<acute>(free_block_r_update (\<lambda>_. \<acute>free_block_r(t := False)))
      \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> mp_free_precond8_inv t b 0\<rbrace>"
apply(rule mp_free_stm8_intI)

apply(simp add:Mem_pool_free_guar_def)
apply(rule disjI1) apply(rule conjI)
  apply(simp add:gvars_conf_stable_def gvars_conf_def append_free_list_def set_bit_def block_ptr_def) apply clarify 
  apply(rename_tac "ii" "blk")
  apply(case_tac "lvl V t = ii") 
    apply(subgoal_tac "bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE] = 
                      bits (levels (mem_pool_info V (pool b))
                      [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                         \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE],
                            free_list := free_list (levels (mem_pool_info V (pool b)) ! lvl V t) @
                              [buf (mem_pool_info V (pool b)) + ALIGN4 (max_sz (mem_pool_info V (pool b))) 
                                    div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] !
                      ii)")
      prefer 2 apply auto[1]
    apply (metis length_list_update) 
    apply(subgoal_tac "bits (levels (mem_pool_info V (pool b)) ! ii) = 
                      bits (levels (mem_pool_info V (pool b))
                      [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                         \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE],
                            free_list := free_list (levels (mem_pool_info V (pool b)) ! lvl V t) @
                              [buf (mem_pool_info V (pool b)) + ALIGN4 (max_sz (mem_pool_info V (pool b))) 
                                  div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] !
                      ii)")
      prefer 2 apply auto[1]
    apply auto[1]
apply(rule conjI) (* inv *) apply clarsimp
  using mempool_free_stm8_atombody_else_inv[of V t b ] apply metis

apply clarify apply(simp add:lvars_nochange_def)

apply(rule mp_free_stm8_intI)
apply clarsimp
apply(rule conjI) (* inv *) 
  using mempool_free_stm8_atombody_else_inv[of V t b ] apply metis
apply(rule conjI) 
  apply(simp add:append_free_list_def set_bit_def block_ptr_def)
apply(rule conjI) 
  apply(simp add:append_free_list_def set_bit_def block_ptr_def)
  apply(case_tac "lvl V t = level b") 
    apply(subgoal_tac "bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE] = 
                      bits (levels (mem_pool_info V (pool b))
                              [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                 \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE],
                                    free_list :=
                                      free_list (levels (mem_pool_info V (pool b)) ! lvl V t) @
                                      [buf (mem_pool_info V (pool b)) +
                                       ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] !
                              level b)")
      prefer 2 apply auto[1]
    apply (metis length_list_update) 
    apply(subgoal_tac "bits (levels (mem_pool_info V (pool b)) ! level b) = 
                      bits (levels (mem_pool_info V (pool b))
                              [lvl V t := (levels (mem_pool_info V (pool b)) ! lvl V t)
                                 \<lparr>bits := bits (levels (mem_pool_info V (pool b)) ! lvl V t)[block b div 4 ^ (level b - lvl V t) := FREE],
                                    free_list :=
                                      free_list (levels (mem_pool_info V (pool b)) ! lvl V t) @
                                      [buf (mem_pool_info V (pool b)) +
                                       ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t * (block b div 4 ^ (level b - lvl V t))]\<rparr>] !
                              level b)")
      prefer 2 apply auto[1]
   apply metis
  apply(rule conjI) 
    apply(simp add:append_free_list_def set_bit_def block_ptr_def)
  apply(rule conjI) 
    apply(simp add:append_free_list_def set_bit_def block_ptr_def)
    apply(simp add:append_free_list_def set_bit_def block_ptr_def)

apply clarsimp
done

lemma mempool_free_stm8_atombody_else':
  "V\<in> \<lbrace>\<acute>free_block_r t\<rbrace> \<inter> mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  \<Gamma> \<turnstile>\<^sub>I Some (IF block_fits (\<acute>mem_pool_info (pool b)) (\<acute>blk t) (\<acute>lsz t) THEN 
      \<acute>mem_pool_info := \<acute>mem_pool_info(pool b := append_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>blk t)) 
    FI;;
    \<acute>free_block_r := \<acute>free_block_r (t := False)) 
  sat\<^sub>p [{free_stm8_precond2 V t b} \<inter> - \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace>, 
                          {(s, t). s = t}, UNIV, \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> mp_free_precond8_inv t b 0]"
apply(case_tac "{free_stm8_precond2 V t b} \<inter> - \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> = {}")
  using Emptyprecond[of "Some (IF block_fits (\<acute>mem_pool_info (pool b)) (\<acute>blk t) (\<acute>lsz t) THEN 
      \<acute>mem_pool_info := \<acute>mem_pool_info(pool b := append_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>blk t)) 
    FI;;
    \<acute>free_block_r := \<acute>free_block_r (t := False) )" "{(s, t). s = t}" 
  UNIV "\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> mp_free_precond8_inv t b 0"] apply metis

apply(rule Seq[where mid="{let V2 = free_stm8_precond2 V t b in V2\<lparr>mem_pool_info := (mem_pool_info V2)
      (pool b := append_free_list (mem_pool_info V2 (pool b)) (lvl V2 t) (blk V2 t))\<rparr>}"])

apply(rule Cond)
  using stable_id2 apply fast
  
  apply(rule subst[where s="{}" and t="{free_stm8_precond2 V t b} \<inter> - \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<inter>
                   - \<lbrace>block_fits (\<acute>mem_pool_info (pool b)) (\<acute>blk t)
                       (\<acute>lsz t)\<rbrace>"])
    using mempool_free_stm8_atombody_else_blockfit[of V t b \<alpha>] apply fast

  apply(rule Basic) apply(simp add:Let_def)
    apply auto[1] apply fast using stable_id2 apply fast using stable_id2 apply fast

  apply(rule subst[where s="{}" and t="{free_stm8_precond2 V t b} \<inter> - \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<inter>
                   - \<lbrace>block_fits (\<acute>mem_pool_info (pool b)) (\<acute>blk t)
                       (\<acute>lsz t)\<rbrace>"])
    using mempool_free_stm8_atombody_else_blockfit[of V t b \<alpha>] apply fast
  using Emptyprecond apply blast

  apply fast

apply(rule Basic) 
  using mempool_free_stm8_atombody_else_h1[of V t b \<alpha>] apply fast

  apply fast
  using stable_id2 apply fast using stable_id2 apply fast
done


lemma mempool_free_stm8_atombody_else:
  "V\<in> mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  \<Gamma> \<turnstile>\<^sub>I Some (IF block_fits (\<acute>mem_pool_info (pool b)) (\<acute>blk t) (\<acute>lsz t) THEN 
      \<acute>mem_pool_info := \<acute>mem_pool_info(pool b := append_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>blk t)) 
    FI;;
    \<acute>free_block_r := \<acute>free_block_r (t := False) )
  sat\<^sub>p [{free_stm8_precond2 V t b} \<inter> - \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace>, 
                          {(s, t). s = t}, UNIV, \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> mp_free_precond8_inv t b 0]"
apply(subgoal_tac "V\<in>\<lbrace>\<acute>free_block_r t\<rbrace> \<inter> mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>") 
  prefer 2 apply(subgoal_tac "mp_free_precond8_1 t b \<alpha> = \<lbrace>\<acute>free_block_r t\<rbrace> \<inter> mp_free_precond8_1 t b \<alpha>")
    prefer 2 using mp_free_precond8_1_imp_free_block_r[of t b \<alpha>] Int_absorb1[of "mp_free_precond8_1 t b \<alpha>" "\<lbrace>\<acute>free_block_r t\<rbrace>"] apply metis
  apply auto[1]
  using mempool_free_stm8_atombody_else'[of V t b \<alpha>] apply metis
done


lemma mempool_free_stm8_atombody_rest_extpost:
  "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  {free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> \<noteq> {} \<Longrightarrow>
   \<Gamma> \<turnstile>\<^sub>I Some (\<acute>lvl := \<acute>lvl(t := \<acute>lvl t - 1);; 
      \<acute>bn := \<acute>bn(t := \<acute>bn t div 4);; 
      \<acute>mem_pool_info := set_bit_freeing \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bn t);;
       \<acute>freeing_node := \<acute>freeing_node(t \<mapsto>\<lparr>pool = pool b, level = \<acute>lvl t, block = \<acute>bn t,
          data = block_ptr (\<acute>mem_pool_info (pool b)) (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ \<acute>lvl t) (\<acute>bn t)\<rparr>) )
  sat\<^sub>p [free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace>, {(s, t). s = t}, UNIV, 
        \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> (mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0)]"
apply(rule Conseq[of "free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace>" "free_stm8_precond3 V t b \<inter> \<lbrace>\<acute>i t = 4\<rbrace>"
                "{(s, t). s = t}" "{(s, t). s = t}" UNIV UNIV
                "\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> mp_free_precond8_inv t b (\<alpha> - 1)"
                "\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> (mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0)"
                "Some (\<acute>lvl := \<acute>lvl(t := \<acute>lvl t - 1);; 
                \<acute>bn := \<acute>bn(t := \<acute>bn t div 4);; 
                \<acute>mem_pool_info := set_bit_freeing \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bn t);;
                 \<acute>freeing_node := \<acute>freeing_node(t \<mapsto>\<lparr>pool = pool b, level = \<acute>lvl t, block = \<acute>bn t,
                    data = block_ptr (\<acute>mem_pool_info (pool b)) (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ \<acute>lvl t) (\<acute>bn t)\<rparr>))"])
apply fast apply fast apply fast apply auto[1]
using mempool_free_stm8_atombody_rest apply blast
done

lemma mempool_free_stm8_atombody_else_extpost:
  "V\<in> mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  \<Gamma> \<turnstile>\<^sub>I Some (IF block_fits (\<acute>mem_pool_info (pool b)) (\<acute>blk t) (\<acute>lsz t) THEN 
      \<acute>mem_pool_info := \<acute>mem_pool_info(pool b := append_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>blk t)) 
    FI;;
    \<acute>free_block_r := \<acute>free_block_r (t := False) )
  sat\<^sub>p [{free_stm8_precond2 V t b} \<inter> - \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace>, 
                          {(s, t). s = t}, UNIV, \<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> 
          \<inter> (mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0)]"
apply(rule Conseq[of "{free_stm8_precond2 V t b} \<inter> - \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace>"
                     "{free_stm8_precond2 V t b} \<inter> - \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace>"
                     "{(s, t). s = t}" "{(s, t). s = t}" UNIV UNIV
                "\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> mp_free_precond8_inv t b 0"
                "\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> (mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0)"
                "Some (IF block_fits (\<acute>mem_pool_info (pool b)) (\<acute>blk t) (\<acute>lsz t) THEN 
                  \<acute>mem_pool_info := \<acute>mem_pool_info(pool b := append_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>blk t)) 
                FI;;
                \<acute>free_block_r := \<acute>free_block_r (t := False) )"])
apply fast apply fast apply fast apply auto[1]
using mempool_free_stm8_atombody_else apply blast
done

lemma mempool_free_stm8_atombody:
" \<Gamma> \<turnstile>\<^sub>I Some (\<acute>mem_pool_info := set_bit_free \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bn t);; 
    \<acute>freeing_node := \<acute>freeing_node(t := None);;
    IF NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)
    THEN \<acute>i := \<acute>i(t := 0);;
         WHILE \<acute>i t < 4 
         DO \<acute>bb := \<acute>bb(t := \<acute>bn t div 4 * 4 + \<acute>i t);;
            \<acute>mem_pool_info := set_bit_noexist \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bb t);;
            \<acute>block_pt := \<acute>block_pt(t := block_ptr (\<acute>mem_pool_info (pool b)) (\<acute>lsz t) (\<acute>bb t));;
            IF \<acute>bn t \<noteq> \<acute>bb t \<and>
               block_fits (\<acute>mem_pool_info (pool b)) (\<acute>block_pt t)
                (\<acute>lsz t) THEN \<acute>mem_pool_info := \<acute>mem_pool_info
                              (pool b := remove_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>block_pt t)) FI;;
            \<acute>i := \<acute>i(t := Suc (\<acute>i t)) 
         OD;;
         (\<acute>lvl := \<acute>lvl(t := \<acute>lvl t - 1);; \<acute>bn := \<acute>bn(t := \<acute>bn t div 4);;
          \<acute>mem_pool_info := set_bit_freeing \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bn t);;
          \<acute>freeing_node := \<acute>freeing_node(t \<mapsto>
          \<lparr>pool = pool b, level = \<acute>lvl t, block = \<acute>bn t,
             data = block_ptr (\<acute>mem_pool_info (pool b)) (ALIGN4 (max_sz (\<acute>mem_pool_info (pool b))) div 4 ^ \<acute>lvl t) (\<acute>bn t)\<rparr>))
    ELSE IF block_fits (\<acute>mem_pool_info (pool b)) (\<acute>blk t)
             (\<acute>lsz t) THEN \<acute>mem_pool_info := \<acute>mem_pool_info
                           (pool b := append_free_list (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>blk t)) FI;;
         \<acute>free_block_r := \<acute>free_block_r(t := False)
    FI) sat\<^sub>p [mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter> UNIV \<inter> {Va}, {(s, t). s = t}, UNIV, 
            \<lbrace>\<acute>(Pair Va) \<in> UNIV\<rbrace> \<inter> (\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> 
            \<inter> (mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0))]"
(* prepare some new assumptions and simplify the lemma *)
  apply(rule subst[where s="mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter> {Va}" 
      and t="mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter> UNIV \<inter> {Va}"])
  apply blast
  apply(rule subst[where s="\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> (mp_free_precond8_inv t b (\<alpha> - 1))" 
      and t="\<lbrace>\<acute>(Pair Va) \<in> UNIV\<rbrace> \<inter> (\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> (mp_free_precond8_inv t b (\<alpha> - 1)))"])
  apply blast
  
  apply(case_tac "V \<noteq> Va") 
    apply(rule subst[where s="{}" and t="mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter> {Va}"])
    apply fast using Emptyprecond[of _ "{(s, t). s = t}" UNIV 
      "\<lbrace>\<acute>(Pair Va) \<in> UNIV\<rbrace> \<inter> (\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> \<inter> (mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0))"] apply auto[1]
  
  apply(case_tac "mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter> {Va} = {}")
    using Emptyprecond apply metis

  (*apply(subgoal_tac "V = Va") prefer 2 apply force*)
  apply(rule subst[where s="{V}" and t="mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter> {Va}"])
    using two_int_one[of "mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>" V Va] apply fast
  apply(subgoal_tac "V\<in>mp_free_precond8_3 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>")
    prefer 2 apply fast

(* start proof *)
  apply(rule Seq[where mid="{free_stm8_precond2 V t b}"])
  apply(rule Seq[where mid="{free_stm8_precond1 V t b}"])

  (* \<acute>mem_pool_info := set_bit_free \<acute>mem_pool_info (pool b) (\<acute>lvl t) (\<acute>bn t) *)
  apply(rule Basic)
    apply force
    apply fast using stable_id2 apply fast using stable_id2 apply fast
  
  (* \<acute>freeing_node := \<acute>freeing_node(t := None) *)
  apply(rule Basic)
    using mempool_free_stm8_atombody_h1 apply fast
    using stable_id2 apply fast using stable_id2 apply fast using stable_id2 apply fast
  
  (* IF \<acute>lvl t > 0 \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t) THEN *)
  apply(rule Cond)
    using stable_id2 apply fast
    apply(case_tac "{free_stm8_precond2 V t b} \<inter> \<lbrace>NULL < \<acute>lvl t \<and> partner_bits (\<acute>mem_pool_info (pool b)) (\<acute>lvl t) (\<acute>bn t)\<rbrace> = {}")
      using Emptyprecond apply metis
  
    apply(rule Seq[where mid="free_stm8_precond4 Va t b"])
    apply(rule Seq[where mid="free_stm8_precond3 Va t b"])
    
    apply(rule Basic) (* \<acute>i := \<acute>i(t := NULL);; *)
      apply simp apply(simp add:gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
      apply fast using stable_id2 apply fast using stable_id2 apply fast
  
    apply(rule While)
      using stable_id2 apply fast apply(simp add:Let_def) apply auto[1] using stable_id2 apply fast
      using mempool_free_stm8_set4partbits_while[of V Va t b \<alpha>] apply fast
      apply fast

    apply(rule subst[where s="\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> 
                                \<inter> (mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0)" 
                      and t="\<lbrace>\<acute>(Pair Va) \<in> UNIV\<rbrace> \<inter> (\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> 
                                \<inter> (mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0))"])
      apply auto[1]
    using mempool_free_stm8_atombody_rest_extpost[of V t b \<alpha>] apply fast 
    apply(rule subst[where s="\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> 
                                \<inter> (mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0)" 
                      and t="\<lbrace>\<acute>(Pair Va) \<in> UNIV\<rbrace> \<inter> (\<lbrace>\<acute>(Pair V) \<in> Mem_pool_free_guar t\<rbrace> 
                                \<inter> (mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0))"])
      apply auto[1]
    using mempool_free_stm8_atombody_else_extpost[of V t b \<alpha>] apply fast
    
    apply fast
done

lemma "{(s,t). s = t} = Id" by auto

abbreviation "st8_while_body t b \<equiv> 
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
"

lemma mp_free_precond8_inv_0_stb : 
"stable (mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0) (Mem_pool_free_rely t)" 
  apply(rule stable_un2)
  using mp_free_precond8_inv_stb[of t b "\<alpha> - 1"] apply fast
  using mp_free_precond8_inv_stb[of t b 0] apply fast
done

lemma mempool_free_stm8_body_terminate: 
"\<Gamma> \<turnstile>\<^sub>I Some (st8_while_body t b)
  sat\<^sub>p [mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, Mem_pool_free_rely t, Mem_pool_free_guar t, 
        mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0]"
apply(rule Seq[where mid="mp_free_precond8_3 t b \<alpha>"])
apply(rule Seq[where mid="mp_free_precond8_2 t b \<alpha>"])

(* statement: (t \<^enum> \<acute>lsz := \<acute>lsz (t := \<acute>lsizes t ! (\<acute>lvl t)));; *)
apply(unfold stm_def)[1]
apply(rule Await) 
using mp_free_precond8_1_stb[of t b \<alpha>] apply blast
using mp_free_precond8_2_stb[of t b \<alpha>] apply blast

apply(rule allI)
  apply(rule Basic)  
  apply(case_tac "mp_free_precond8_1 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
  apply auto[1] apply clarsimp apply(rule conjI)
    apply(simp add:Guar\<^sub>f_def gvars_conf_stable_def gvars_conf_def Mem_pool_free_guar_def)
    apply(rule disjI1)
    apply(rule conjI)
    apply(subgoal_tac "(V,V\<lparr>lsz := (lsz V)(t := lsizes V t ! (lvl V t))\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
    apply(simp add:lvars_nochange_def) 
    apply(subgoal_tac "(V,V\<lparr>lsz := (lsz V)(t := lsizes V t ! (lvl V t))\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
  apply fast using stable_id2 apply fast using stable_id2 apply fast

(* statement: (t \<^enum> \<acute>blk := \<acute>blk (t := block_ptr (\<acute>mem_pool_info (pool b)) (\<acute>lsz t) (\<acute>bn t)));; *)
apply(unfold stm_def)[1]
apply(rule Await) 
using mp_free_precond8_2_stb apply blast
using mp_free_precond8_3_stb apply blast
apply(rule allI)
  apply(rule Basic)  
  apply(case_tac "mp_free_precond8_2 t b \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
  apply auto[1] apply clarsimp apply(rule conjI)
  apply(simp add:Guar\<^sub>f_def gvars_conf_stable_def gvars_conf_def Mem_pool_free_guar_def)
    apply(rule disjI1)
    apply(rule conjI)
    apply(subgoal_tac "(V,V\<lparr>blk := (blk V)
           (t := block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t)
                  (block b div 4 ^ (level b - lvl V t)))\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
    apply(simp add:lvars_nochange_def) 
    apply(subgoal_tac "(V,V\<lparr>blk := (blk V)
           (t := block_ptr (mem_pool_info V (pool b)) (ALIGN4 (max_sz (mem_pool_info V (pool b))) div 4 ^ lvl V t)
                  (block b div 4 ^ (level b - lvl V t)))\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
  apply fast using stable_id2 apply fast using stable_id2 apply fast

(* statement: (t \<^enum> ATOMIC ...  *)
apply(unfold stm_def)[1]
apply(rule Await)
using mp_free_precond8_3_stb apply blast
using mp_free_precond8_inv_0_stb[of t b \<alpha>] apply fast
apply(rule allI)
apply(rule Await)
using stable_id2 apply blast using stable_id2 apply blast
apply clarify using mempool_free_stm8_atombody[of b t \<alpha>] apply auto[1]

(* end of statement: (t \<^enum> ATOMIC ...  *)
done

lemma loopbody_sat_invterm_imp_inv_post':
"\<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, rely, guar, mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0]
 \<Longrightarrow>  \<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, rely, guar,mp_free_precond8 t b]"
using Conseq [of "mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>" "mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>"
          rely rely guar guar "mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0"
          "mp_free_precond8 t b" "Some P"] by blast

lemma stm8_inv_imp_prepost2': 
" (\<forall>\<alpha>. \<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, rely, guar, 
                          mp_free_precond8_inv t b (\<alpha> - 1) \<union> mp_free_precond8_inv t b 0])
  \<Longrightarrow> \<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>, rely, guar,mp_free_precond8 t b]"

apply(rule subst[where s="\<forall>v. v\<in>mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace> \<longrightarrow> 
      \<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [{v}, rely, guar,mp_free_precond8 t b]" and 
      t="\<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>, rely, guar,mp_free_precond8 t b]"])
  using allpre_eq_pre[of "mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>"
                          "Some P" rely guar "mp_free_precond8 t b"] apply blast

apply(rule allI) apply(rule impI)
apply(subgoal_tac "\<exists>\<alpha>. v \<in> mp_free_precond8_inv t b \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>")
  prefer 2 using looppre_imp_exist_\<alpha>gt0 apply blast

apply(erule exE) 

 using sat_pre_imp_allinpre[of "Some P" _ rely guar "mp_free_precond8 t b"] 
    loopbody_sat_invterm_imp_inv_post'  apply blast
done

lemma mempool_free_stm8_body: 
  "\<Gamma> \<turnstile>\<^sub>I Some (st8_while_body t b)
  sat\<^sub>p [mp_free_precond8 t b \<inter> \<lbrace>\<acute>free_block_r t\<rbrace>, Mem_pool_free_rely t, Mem_pool_free_guar t, mp_free_precond8 t b]"

using stm8_inv_imp_prepost2'[of "(st8_while_body t b)" t b "Mem_pool_free_rely t" "Mem_pool_free_guar t"]
      mempool_free_stm8_body_terminate[of t b] apply fast
done

lemma mempool_free_stm8: 
  "\<Gamma> \<turnstile>\<^sub>I Some (WHILE \<acute>free_block_r t DO
       st8_while_body t b
     OD) 
  sat\<^sub>p [mp_free_precond8 t b, Mem_pool_free_rely t, Mem_pool_free_guar t, mp_free_precond9 t b]"
apply(rule While)
  using mp_free_precond8_stb[of t b] apply blast
  apply simp_inv apply auto[1]
  using mp_free_precond9_stb[of t b ] apply auto[1]

  using mempool_free_stm8_body[of t b] apply fast

  apply(simp add: Mem_pool_free_guar_def)
    
done

subsection\<open>statement 9\<close>

abbreviation "stm9_precond_while Va t b 
  \<equiv> {V. inv V \<and> cur V = cur Va \<and> tick V = tick Va \<and> (V,Va)\<in>gvars_conf_stable 
        \<and> freeing_node V t = freeing_node Va t \<and> allocating_node V t = allocating_node Va t
        \<and> (\<forall>p. levels (mem_pool_info V p) = levels (mem_pool_info Va p))
        \<and> (\<forall>p. p \<noteq> pool b \<longrightarrow> mem_pool_info V p = mem_pool_info Va p)
        \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' V Va)}"

lemma va_precond_while: "inv Va \<Longrightarrow> Va \<in> stm9_precond_while Va t b" 
  by (simp add:gvars_conf_stable_def gvars_conf_def lvars_nochange_def)

lemma mempool_free_stm9_resch_inv_help: 
  "cur V = Some t \<Longrightarrow>  thd_state V t = RUNNING \<Longrightarrow>
    (SOME ta. ta \<noteq> t \<longrightarrow> thd_state V ta = READY) = t \<Longrightarrow>
    V = V\<lparr>cur := Some (SOME ta. ta \<noteq> t \<longrightarrow> thd_state V ta = READY),
            thd_state := (thd_state V)(t := READY, SOME ta. ta \<noteq> t \<longrightarrow> thd_state V ta = READY := RUNNING)\<rparr>"
apply auto
proof -
  assume a1: "thd_state V t = RUNNING"
  assume a2: "cur V = Some t"
  have "(thd_state V)(t := RUNNING) = thd_state V"
    using a1 by (metis fun_upd_triv)
  then show "V = V\<lparr>cur := Some t, thd_state := (thd_state V)(t := RUNNING)\<rparr>"
    using a2 by simp
qed 

lemma mempool_free_stm9_resch_inv: 
  "cur V = Some t \<Longrightarrow> inv V \<Longrightarrow> inv (V\<lparr>cur := Some (SOME ta. ta \<noteq> t \<longrightarrow> thd_state V ta = READY),
          thd_state := (thd_state V)(t := READY, SOME ta. ta \<noteq> t \<longrightarrow> thd_state V ta = READY := RUNNING)\<rparr>)"
apply(subgoal_tac "thd_state V t = RUNNING") 
  apply(case_tac "(SOME ta. ta \<noteq> t \<longrightarrow> thd_state V ta = READY) = t")
    apply(subgoal_tac "V = V\<lparr>cur := Some (SOME ta. ta \<noteq> t \<longrightarrow> thd_state V ta = READY),
    thd_state := (thd_state V)(t := READY, SOME ta. ta \<noteq> t \<longrightarrow> thd_state V ta = READY := RUNNING)\<rparr>")
    apply simp using mempool_free_stm9_resch_inv_help[of V t] apply auto[1]
    apply(subgoal_tac "thd_state V (SOME ta. ta \<noteq> t \<longrightarrow> thd_state V ta = READY) = READY")
    apply(simp add:inv_def)
    apply(rule conjI) apply(simp add:inv_cur_def) apply auto[1]
    apply(rule conjI) apply(simp add:inv_thd_waitq_def) apply auto[1]
    apply(rule conjI) apply(simp add:inv_mempool_info_def)
    apply(rule conjI) apply(simp add:inv_bitmap_freelist_def)
    apply(rule conjI) apply(simp add:inv_bitmap_def)
    apply(rule conjI) apply(simp add: inv_aux_vars_def mem_block_addr_valid_def)
    apply(rule conjI) apply(simp add:inv_bitmap0_def)
    apply(rule conjI) apply(simp add:inv_bitmapn_def)
                      apply(simp add:inv_bitmap_not4free_def)

    apply (metis (mono_tags, lifting) someI_ex)
    
    apply(simp add:inv_def inv_cur_def) apply auto[1]
done

lemma mempool_free_stm9_ifpart_one: 
  "Va \<in> mp_free_precond9 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
    V \<in> stm9_precond_while Va t b \<inter> \<lbrace>wait_q (\<acute>mem_pool_info (pool b)) = []\<rbrace> \<Longrightarrow>
    \<Gamma> \<turnstile>\<^sub>I Some (IF \<acute>need_resched t THEN reschedule FI )
    sat\<^sub>p [{V}, {(x, y). x = y}, UNIV, \<lbrace>\<acute>(Pair Va) \<in> Mem_pool_free_guar t\<rbrace> \<inter> Mem_pool_free_post t]"
  apply(rule Cond)
    apply(simp add:stable_def)

    (* reschedule sat\<^sub>p []*)
    apply(simp add:reschedule_def)
    apply(rule Seq[where mid="{V\<lparr>thd_state := (thd_state V)(the (cur V) := READY)\<rparr>
              \<lparr>cur := Some (SOME t. (thd_state (V\<lparr>thd_state := (thd_state V)(the (cur V) := READY)\<rparr>)) t = READY)\<rparr>}"])
    apply(rule Seq[where mid="{V\<lparr>thd_state := (thd_state V)(the (cur V) := READY)\<rparr>}"])
    apply(rule Basic)
      apply auto[1] apply(simp add:stable_def)+
    apply(rule Basic)
      apply auto[1] apply(simp add:stable_def)+
    apply(rule Basic)
      apply auto[1] apply(simp add:Mem_pool_free_guar_def) apply(rule disjI1)
      apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
      apply(rule conjI) using mempool_free_stm9_resch_inv apply auto[1]
      apply(simp add:lvars_nochange_def) apply(simp add:Mem_pool_free_post_def)
        using mempool_free_stm9_resch_inv apply auto[1] apply auto[1] apply(simp add:stable_def)+

    apply(simp add:Skip_def)
    apply(rule Basic) apply auto[1] apply(simp add:Mem_pool_free_guar_def)
      apply(rule disjI1) apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
      apply(simp add:lvars_nochange_def)
      apply(simp add:Mem_pool_free_post_def)
      apply(simp add:stable_def)+
done

lemma mempool_free_stm9_ifpart: 
  "Va \<in> mp_free_precond9 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
    \<Gamma> \<turnstile>\<^sub>I Some (IF \<acute>need_resched t THEN reschedule FI )
      sat\<^sub>p [stm9_precond_while Va t b \<inter> \<lbrace>wait_q (\<acute>mem_pool_info (pool b)) = []\<rbrace>, 
            {(x, y). x = y}, UNIV, \<lbrace>\<acute>(Pair Va) \<in> Mem_pool_free_guar t\<rbrace> \<inter> Mem_pool_free_post t]"
  using mempool_free_stm9_ifpart_one[of Va t b]
    Allprecond[where U="stm9_precond_while Va t b \<inter> \<lbrace>wait_q (\<acute>mem_pool_info (pool b)) = []\<rbrace>" and
                      P= "Some (IF \<acute>need_resched t THEN reschedule FI)" and rely="{(x, y). x = y}" and 
                      guar= UNIV and post= "\<lbrace>\<acute>(Pair Va) \<in> Mem_pool_free_guar t\<rbrace> \<inter> Mem_pool_free_post t"] 
  by blast

lemma mempool_free_stm9_loopbody_one:
  "Va \<in> mp_free_precond9 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
   Vb \<in> stm9_precond_while Va t b \<inter> \<lbrace>wait_q (\<acute>mem_pool_info (pool b)) \<noteq> []\<rbrace> \<Longrightarrow>
    \<Gamma> \<turnstile>\<^sub>I Some (\<acute>th := \<acute>th(t := hd (wait_q (\<acute>mem_pool_info (pool b))));;
          \<acute>mem_pool_info := \<acute>mem_pool_info
          (pool b := \<acute>mem_pool_info (pool b)\<lparr>wait_q := tl (wait_q (\<acute>mem_pool_info (pool b)))\<rparr>);;
          \<acute>thd_state := \<acute>thd_state(\<acute>th t := READY);;
          \<acute>need_resched := \<acute>need_resched(t := True) )
   sat\<^sub>p [{Vb},{(x, y). x = y}, UNIV, stm9_precond_while Va t b]"
apply(rule Seq[where mid="{Vb\<lparr>th := (th Vb) (t := hd (wait_q ((mem_pool_info Vb) (pool b))))\<rparr>
                           \<lparr>mem_pool_info := (mem_pool_info Vb) 
                            (pool b := (mem_pool_info Vb) (pool b)\<lparr>wait_q := tl (wait_q ((mem_pool_info Vb) (pool b)))\<rparr>)\<rparr>
                           \<lparr>thd_state := (thd_state Vb)(hd (wait_q ((mem_pool_info Vb) (pool b))) := READY) \<rparr>}"])

apply(rule Seq[where mid="{Vb\<lparr>th := (th Vb) (t := hd (wait_q ((mem_pool_info Vb) (pool b))))\<rparr>
                             \<lparr>mem_pool_info := (mem_pool_info Vb) 
                              (pool b := (mem_pool_info Vb) (pool b)\<lparr>wait_q := tl (wait_q ((mem_pool_info Vb) (pool b)))\<rparr>)\<rparr>}"])

apply(rule Seq[where mid="{Vb\<lparr>th := (th Vb) (t := hd (wait_q ((mem_pool_info Vb) (pool b))))\<rparr>}"])

apply(rule Basic) apply auto[1] apply simp apply(simp add:stable_def)+
apply(rule Basic) apply auto[1] apply simp apply(simp add:stable_def)+
apply(rule Basic) apply auto[1] apply simp apply(simp add:stable_def)+

apply(rule Basic) apply clarify apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def) 
  apply(simp add:inv_def)
  apply(rule conjI) apply(simp add:inv_cur_def inv_thd_waitq_def)
  apply(rule conjI) apply(simp add: inv_thd_waitq_def) apply clarify 
    apply(rule conjI) apply clarify apply (rule conjI) apply clarify apply(rule conjI) apply clarify 
      apply (smt List.nth_tl Nitpick.size_list_simp(2) Suc_mono gr_implies_not0 
              hd_conv_nth in_set_conv_nth length_pos_if_in_set lessI list.set_sel(1))
    apply clarify apply (meson list.set_sel(2)) apply clarify apply (metis list.set_sel(1)) 
    apply(rule conjI) apply clarify apply (metis hd_Cons_tl set_ConsD)
    apply(rule conjI) apply clarify apply (metis (no_types, lifting) List.nth_tl Nitpick.size_list_simp(2) 
                                            One_nat_def Suc_mono length_tl nat.inject) 
    apply clarify apply(rule conjI) apply clarify apply (metis list.set_sel(2)) 
    apply clarify apply(rule conjI) apply clarify apply (metis list.set_sel(2)) 
    apply clarify apply metis
  apply(rule conjI) apply(simp add: inv_mempool_info_def) apply auto[1]
  apply(rule conjI) apply(simp add: inv_bitmap_freelist_def) 
  apply(rule conjI) apply(simp add: inv_bitmap_def)
  apply(rule conjI) apply(simp add:inv_aux_vars_def mem_block_addr_valid_def)
    apply(rule conjI) apply metis apply metis
  apply(rule conjI) apply(simp add:inv_bitmap0_def)
  apply(rule conjI) apply(simp add:inv_bitmapn_def)
                    apply(simp add:inv_bitmap_not4free_def partner_bits_def)

  apply(rule conjI) apply auto[1]
  apply(rule conjI) apply auto[1]
  apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
  apply(rule conjI) apply auto[1]
  apply(rule conjI) apply force
  apply(rule conjI) 
  apply clarify apply(simp add:lvars_nochange_def)
  apply(simp add:lvars_nochange_def)
by (simp add:stable_def)+


lemma mempool_free_stm9_loopbody:
  "Va \<in> mp_free_precond9 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
    \<Gamma> \<turnstile>\<^sub>I Some (\<acute>th := \<acute>th(t := hd (wait_q (\<acute>mem_pool_info (pool b))));;
          \<acute>mem_pool_info := \<acute>mem_pool_info
          (pool b := \<acute>mem_pool_info (pool b)\<lparr>wait_q := tl (wait_q (\<acute>mem_pool_info (pool b)))\<rparr>);;
          \<acute>thd_state := \<acute>thd_state(\<acute>th t := READY);;
          \<acute>need_resched := \<acute>need_resched(t := True) )
   sat\<^sub>p [stm9_precond_while Va t b \<inter> \<lbrace>wait_q (\<acute>mem_pool_info (pool b)) \<noteq> []\<rbrace>, 
        {(x, y). x = y}, UNIV, stm9_precond_while Va t b]"
  using mempool_free_stm9_loopbody_one 
        Allprecond[where U="stm9_precond_while Va t b \<inter> \<lbrace>wait_q (\<acute>mem_pool_info (pool b)) \<noteq> []\<rbrace>" and
          P= "Some (\<acute>th := \<acute>th(t := hd (wait_q (\<acute>mem_pool_info (pool b))));;
             \<acute>mem_pool_info := \<acute>mem_pool_info(pool b := \<acute>mem_pool_info (pool b)\<lparr>wait_q := tl (wait_q (\<acute>mem_pool_info (pool b)))\<rparr>);;
             \<acute>thd_state := \<acute>thd_state(\<acute>th t := READY);;
             \<acute>need_resched := \<acute>need_resched (t := True))" 
        and rely="{(x, y). x = y}" and guar= UNIV and post= "stm9_precond_while Va t b"] 
  by blast


lemma mempool_free_stm9_body_loopinv:
  "Va \<in> mp_free_precond9 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
    \<Gamma> \<turnstile>\<^sub>I Some (WHILE wait_q (\<acute>mem_pool_info (pool b)) \<noteq> [] 
       DO \<acute>th := \<acute>th(t := hd (wait_q (\<acute>mem_pool_info (pool b))));;
          \<acute>mem_pool_info := \<acute>mem_pool_info
          (pool b := \<acute>mem_pool_info (pool b)\<lparr>wait_q := tl (wait_q (\<acute>mem_pool_info (pool b)))\<rparr>);;
          \<acute>thd_state := \<acute>thd_state(\<acute>th t := READY);;
          \<acute>need_resched := \<acute>need_resched(t := True) 
       OD;;
       IF \<acute>need_resched t THEN reschedule FI )
   sat\<^sub>p [stm9_precond_while Va t b, {(x, y). x = y}, UNIV, {s. (Va,s)\<in>Mem_pool_free_guar t} \<inter> Mem_pool_free_post t]"
  apply(rule Seq[where mid="stm9_precond_while Va t b \<inter> \<lbrace> wait_q (\<acute>mem_pool_info (pool b)) = []\<rbrace> "])
  apply(rule While)
    apply(simp add:stable_def)
    apply auto[1]
    apply(simp add:stable_def)
    using mempool_free_stm9_loopbody[of Va t b] apply simp
  apply simp
  
  using mempool_free_stm9_ifpart by blast

lemma mempool_free_stm9_body:
  " mp_free_precond9 t b \<inter> \<lbrace>\<acute>inv\<rbrace> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va} \<noteq> {} \<Longrightarrow>
    \<Gamma> \<turnstile>\<^sub>I Some (WHILE wait_q (\<acute>mem_pool_info (pool b)) \<noteq> [] 
       DO \<acute>th := \<acute>th(t := hd (wait_q (\<acute>mem_pool_info (pool b))));;
          \<acute>mem_pool_info := \<acute>mem_pool_info(pool b := \<acute>mem_pool_info (pool b)\<lparr>wait_q := tl (wait_q (\<acute>mem_pool_info (pool b)))\<rparr>);;
          \<acute>thd_state := \<acute>thd_state(\<acute>th t := READY);;
          \<acute>need_resched := \<acute>need_resched(t := True) 
       OD;;
       IF \<acute>need_resched t THEN reschedule FI )
    sat\<^sub>p [mp_free_precond9 t b \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va}, 
          {(s, t). s = t}, UNIV, \<lbrace>\<acute>(Pair Va) \<in> Mem_pool_free_guar t\<rbrace> \<inter> Mem_pool_free_post t]"
  apply(subgoal_tac "inv Va") prefer 2 apply simp
  apply(subgoal_tac "Va \<in> mp_free_precond9 t b \<inter> \<lbrace>\<acute>inv\<rbrace> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>") prefer 2 apply simp 
  using mempool_free_stm9_body_loopinv[of Va t b] va_precond_while[of Va t b]
    Conseq[where pre="{Va}" and pre'="stm9_precond_while Va t b" and rely="{(x, y). x = y}" and rely'="{(x, y). x = y}"
            and guar=UNIV and guar'=UNIV and post'="\<lbrace>\<acute>(Pair Va) \<in> Mem_pool_free_guar t\<rbrace> \<inter> Mem_pool_free_post t"
            and post="\<lbrace>\<acute>(Pair Va) \<in> Mem_pool_free_guar t\<rbrace> \<inter> Mem_pool_free_post t" 
            and P="Some (WHILE wait_q (\<acute>mem_pool_info (pool b)) \<noteq> [] 
             DO \<acute>th := \<acute>th(t := hd (wait_q (\<acute>mem_pool_info (pool b))));;
                \<acute>mem_pool_info := \<acute>mem_pool_info
                (pool b := \<acute>mem_pool_info (pool b)\<lparr>wait_q := tl (wait_q (\<acute>mem_pool_info (pool b)))\<rparr>);;
                \<acute>thd_state := \<acute>thd_state(\<acute>th t := READY);;
                \<acute>need_resched := \<acute>need_resched(t := True) 
             OD;;
             IF \<acute>need_resched t THEN reschedule FI )"] 
  apply force
done

lemma mempool_free_stm9: 
  "\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> ATOMIC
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
  sat\<^sub>p [mp_free_precond9 t b, Mem_pool_free_rely t, Mem_pool_free_guar t, Mem_pool_free_post t]"
  apply(simp add:stm_def)
  apply(rule Await)
  using mp_free_precond9_stb apply auto[1]
  apply (simp add: mem_pool_free_post_stb)

  apply(rule allI)
  apply(rule Await)
  apply(simp add:stable_def) apply(simp add:stable_def)
  apply(rule allI)
    apply(case_tac "V = Va") apply simp
    apply(case_tac "mp_free_precond9 t b \<inter> \<lbrace>\<acute>inv\<rbrace> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va} = {}") 
      apply simp apply (simp add: Emptyprecond stable_id2)
      apply clarify using mempool_free_stm9_body apply force
      apply simp apply (simp add: Emptyprecond stable_id2)
done

subsection\<open>final proof\<close>

lemma Mempool_free_satRG: "\<Gamma> (Mem_pool_free t b) \<turnstile> Mem_pool_free_RGCond t b"
  apply(simp add:Evt_sat_RG_def) 
  apply(simp add:body_def Pre\<^sub>f_def Post\<^sub>f_def guard_def
                  Rely\<^sub>f_def Guar\<^sub>f_def getrgformula_def)
  apply (simp add: Mem_pool_free_def Mem_pool_free_RGCond_def)
  apply(rule BasicEvt)
    apply(simp add:body_def Pre\<^sub>f_def Post\<^sub>f_def guard_def
                  (*Rely\<^sub>f_def Guar\<^sub>f_def*) getrgformula_def)
  apply(rule Seq[where mid="mp_free_precond9 t b"])
  apply(rule Seq[where mid="mp_free_precond8 t b"])
  apply(rule Seq[where mid="mp_free_precond7 t b"])
  apply(rule Seq[where mid="mp_free_precond6 t b"])
  apply(rule Seq[where mid="mp_free_precond5 t b"])
  apply(rule Seq[where mid="mp_free_precond4 t b"])
  apply(rule Seq[where mid="mp_free_precond3 t b"])
  apply(rule Seq[where mid="mp_free_precond2 t b"])

  using mempool_free_stm1[of t b] apply fast
  using mempool_free_stm2[of t b] apply fast
  using mempool_free_stm3[of t b] apply fast
  using mempool_free_stm4[of t b] apply force
  using mempool_free_stm5[of t b] apply fast
  using mempool_free_stm6[of t b] apply fast
  using mempool_free_stm7[of t b] apply fast
  using mempool_free_stm8[of t b] apply force
  using mempool_free_stm9[of t b] apply force
  
  (* stable of post condition wrt the rely cond *)
  apply(simp add:body_def Pre\<^sub>f_def Post\<^sub>f_def guard_def
                  Rely\<^sub>f_def Guar\<^sub>f_def getrgformula_def)
  using mem_pool_free_pre_stb apply fast
  
  apply(simp add:getrgformula_def Mem_pool_free_guar_def)
done


end