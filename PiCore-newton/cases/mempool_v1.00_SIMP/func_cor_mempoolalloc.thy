(*
Created by Yongwang Zhao (zhaoyw@buaa.edu.cn)
School of Computer Science & Engineering, Beihang University, China
*)

theory func_cor_mempoolalloc
imports func_cor_lemma
begin

section \<open>Functional correctness of $k\_mem\_pool\_alloc$ \<close>

subsection \<open>intermediate conditions and their stable to rely cond\<close>
abbreviation "mp_alloc_precond1 t p tm \<equiv> 
  Mem_pool_alloc_pre t \<inter> \<lbrace>p \<in> \<acute>mem_pools \<and> tm \<ge> -1\<rbrace>"

lemma mp_alloc_precond1_ext_stb: "stable (\<lbrace>p \<in> \<acute>mem_pools \<and> tm \<ge> -1\<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def) 
    apply(simp add:gvars_conf_stable_def)
    unfolding gvars_conf_def apply metis 
done

lemma mp_alloc_precond1_stb: "stable (mp_alloc_precond1 t p tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  apply(simp add:mem_pool_alloc_pre_stb)
  apply(simp add:mp_alloc_precond1_ext_stb)
done

abbreviation "mp_alloc_precond2 t p tm \<equiv> 
  mp_alloc_precond1 t p tm \<inter> \<lbrace>\<acute>tmout t = tm\<rbrace>"

lemma mp_alloc_precond2_ext_stb: "stable (\<lbrace>\<acute>tmout t = tm\<rbrace>) (Mem_pool_alloc_rely t)"
apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def) 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def) apply smt
done

lemma mp_alloc_precond2_stb: "stable (mp_alloc_precond2 t p tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  apply(simp add:mp_alloc_precond1_stb)
  apply(simp add:mp_alloc_precond2_ext_stb)
done
  
abbreviation "mp_alloc_precond3 t p tm \<equiv> 
  mp_alloc_precond2 t p tm \<inter> \<lbrace>\<acute>endt t = 0\<rbrace>"

lemma mp_alloc_precond3_ext_stb: "stable (\<lbrace>\<acute>endt t = 0\<rbrace>) (Mem_pool_alloc_rely t)" 
apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def) 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def) apply smt
done

lemma mp_alloc_precond3_stb: "stable (mp_alloc_precond3 t p tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  apply(simp add:mp_alloc_precond2_stb)
  apply(simp add:mp_alloc_precond3_ext_stb)
done
  
abbreviation "mp_alloc_precond4 t p tm \<equiv>
  mp_alloc_precond2 t p tm \<inter> \<lbrace>\<acute>endt t \<ge> 0\<rbrace>"

lemma mp_alloc_precond4_ext_stb: "stable (\<lbrace>\<acute>endt t \<ge> 0\<rbrace>) (Mem_pool_alloc_rely t)"
apply(simp add:stable_def)
done

lemma mp_alloc_precond4_stb: "stable (mp_alloc_precond4 t p tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  apply(simp add:mp_alloc_precond2_stb)
  using mp_alloc_precond4_ext_stb apply auto
done

abbreviation "mp_alloc_precond5 t p tm \<equiv> 
  mp_alloc_precond4 t p tm \<inter> \<lbrace>\<acute>mempoolalloc_ret t = None\<rbrace>"

lemma mp_alloc_precond5_ext_stb: "stable (\<lbrace>\<acute>mempoolalloc_ret t = None\<rbrace>) (Mem_pool_alloc_rely t)"
apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def) 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def) apply smt
done

lemma mp_alloc_precond5_stb: "stable (mp_alloc_precond5 t p tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond4_stb apply auto[1]
  apply(simp add:mp_alloc_precond5_ext_stb)
done

abbreviation "mp_alloc_precond6 t p tm \<equiv> 
  mp_alloc_precond5 t p tm \<inter> \<lbrace>\<acute>ret t = ESIZEERR\<rbrace>"

lemma mp_alloc_precond6_ext_stb: "stable (\<lbrace>\<acute>ret t = ESIZEERR\<rbrace>) (Mem_pool_alloc_rely t)"
apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def) 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def) apply smt
done

lemma mp_alloc_precond6_stb: "stable (mp_alloc_precond6 t p tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond5_stb apply auto[1]
  apply(simp add:mp_alloc_precond6_ext_stb)
done

(* 
precondition of "WHILE \<not> (\<acute>rf t) DO" 
i.e. loop invariant
*)
abbreviation "mp_alloc_precond7_ext t p sz timeout \<equiv> 
  {s. (rf s t \<longrightarrow> (timeout = FOREVER \<longrightarrow> (ret s t = ESIZEERR \<and> mempoolalloc_ret s t = None 
                                \<or> ret s t = OK \<and> (\<exists>mblk. mempoolalloc_ret s t = Some mblk \<and> alloc_memblk_valid s p sz mblk)))
          \<and> (timeout = NOWAIT \<longrightarrow> ((ret s t = ENOMEM \<or> ret s t = ESIZEERR) \<and> mempoolalloc_ret s t = None)
                                  \<or> (ret s t = OK \<and> (\<exists>mblk. mempoolalloc_ret s t = Some mblk \<and> alloc_memblk_valid s p sz mblk)))
          \<and> (timeout > 0 \<longrightarrow> ((ret s t = ETIMEOUT \<or> ret s t = ESIZEERR) \<and> mempoolalloc_ret s t = None)
                             \<or> (ret s t = OK \<and> (\<exists>mblk. mempoolalloc_ret s t = Some mblk \<and> alloc_memblk_valid s p sz mblk))))
      \<and> (\<not>rf s t \<longrightarrow> mempoolalloc_ret s t = None)
      \<and> (timeout = FOREVER \<longrightarrow> tmout s t = FOREVER)}"

abbreviation "mp_alloc_precond7 t p sz timeout \<equiv> 
  mp_alloc_precond1 t p timeout \<inter> mp_alloc_precond7_ext t p sz timeout"

abbreviation "mp_alloc_precond7_inv t p sz timeout \<alpha> \<equiv> 
  mp_alloc_precond7 t p sz timeout 
    \<inter> \<lbrace> \<alpha> = (if \<acute>rf t \<or> \<acute>mempoolalloc_ret t \<noteq> None then 0  (* if timeout = 0 (NOWAIT), rf is true *)
             else if timeout > 0 then \<acute>endt t - \<acute>tick
                  (* in rely cond, tick' \<ge> tick, thus convergent \<beta> \<le> \<alpha>, not < \<alpha>, thus not absolutely convergent *)
                  else 1) 
                  (* cannot find convergent \<alpha> for FOREVER, so just set 1 *)\<rbrace>"

lemma mp_alloc_precond7_ext_stb: "stable (mp_alloc_precond7_ext t p sz timeout) (Mem_pool_alloc_rely t)"
apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  using mp_alloc_post_stb 
  apply(simp add:Mem_pool_alloc_rely_def) 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def)
  apply(case_tac "x = y") 
    apply simp apply clarify 
    apply(simp add:alloc_memblk_valid_def gvars_conf_def gvars_conf_stable_def)
done

lemma mp_alloc_precond7_stb: "stable (mp_alloc_precond7 t p sz timeout) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_stb apply auto[1]
  apply(simp add:mp_alloc_precond7_ext_stb)
done

abbreviation "mp_alloc_precond1_0 t p sz tm \<equiv> 
  mp_alloc_precond7 t p sz tm \<inter> \<lbrace>\<not> \<acute>rf t\<rbrace>"

lemma mp_alloc_precond1_0_ext_stb: "stable \<lbrace>\<not> \<acute>rf t\<rbrace> (Mem_pool_alloc_rely t)"
apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def) 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def) apply smt
done

lemma mp_alloc_precond1_0_stb: "stable (mp_alloc_precond1_0 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond7_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_0_ext_stb)
done

abbreviation "mp_alloc_precond1_1 t p sz tm \<equiv> 
  mp_alloc_precond1_0 t p sz tm (*\<inter> \<lbrace>\<acute>blk t = 0\<rbrace>*)"

lemma mp_alloc_precond1_1_stb: "stable (mp_alloc_precond1_1 t p sz tm) (Mem_pool_alloc_rely t)"
  using mp_alloc_precond1_0_stb by simp
  (*apply(rule stable_int2)
  using mp_alloc_precond1_0_stb apply auto[1]
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def) 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def) apply metis
done*)

abbreviation "mp_alloc_precond1_2 t p sz tm \<equiv> 
  mp_alloc_precond1_1 t p sz tm \<inter> \<lbrace>\<acute>alloc_lsize_r t = False\<rbrace>"

lemma mp_alloc_precond1_2_stb: "stable (mp_alloc_precond1_2 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_1_stb apply auto[1]
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def) 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def) apply smt
done

abbreviation "mp_alloc_precond1_3 t p sz tm \<equiv> 
  mp_alloc_precond1_2 t p sz tm \<inter> \<lbrace>\<acute>alloc_l t = -1\<rbrace>"

lemma mp_alloc_precond1_3_ext_stb: "stable \<lbrace>\<acute>alloc_l t = -1\<rbrace> (Mem_pool_alloc_rely t)"
apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def) 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def) apply smt
done

lemma mp_alloc_precond1_3_stb: "stable (mp_alloc_precond1_3 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_2_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_3_ext_stb)
done

abbreviation "mp_alloc_precond1_4 t p sz tm \<equiv> 
  mp_alloc_precond1_3 t p sz tm \<inter> \<lbrace>\<acute>free_l t = -1\<rbrace>"

lemma mp_alloc_precond1_4_ext_stb: "stable \<lbrace>\<acute>free_l t = -1\<rbrace> (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def) 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def) apply smt
done

lemma mp_alloc_precond1_4_stb: "stable (mp_alloc_precond1_4 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_3_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_4_ext_stb)
done

abbreviation "mp_alloc_precond1_5 t p sz tm \<equiv> 
  mp_alloc_precond1_4 t p sz tm \<inter> \<lbrace>\<acute>lsizes t = [ALIGN4 (max_sz (\<acute>mem_pool_info p))]\<rbrace>"

lemma mp_alloc_precond1_5_ext_stb: "stable \<lbrace>\<acute>lsizes t = [ALIGN4 (max_sz (\<acute>mem_pool_info p))]\<rbrace> (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply simp apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
done

lemma mp_alloc_precond1_5_stb: "stable (mp_alloc_precond1_5 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_4_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_5_ext_stb)
done

(*
precondition of "WHILE \<acute>i t < n_levels (\<acute>mem_pool_info p) \<and> \<not> \<acute>alloc_lsize_r t DO"
i.e. loop invariant
*)
abbreviation "mp_alloc_precond1_6_ext t p sz tm \<equiv> 
  \<lbrace>(\<forall>ii<length (\<acute>lsizes t). \<acute>lsizes t ! ii = (ALIGN4 (max_sz (\<acute>mem_pool_info p))) div (4 ^ ii)) 
     \<and> length (\<acute>lsizes t) \<le> n_levels (\<acute>mem_pool_info p)
     \<and> (\<acute>i t = 0 \<longrightarrow> \<acute>alloc_l t = -1 \<and> \<acute>free_l t = -1 \<and> length (\<acute>lsizes t) = 1) 
     \<and> \<acute>i t \<le> n_levels (\<acute>mem_pool_info p) 
     \<and> -1 \<le> \<acute>free_l t \<and> \<acute>free_l t \<le>  int (\<acute>i t) - 1 \<and> \<acute>free_l t \<le> \<acute>alloc_l t
     \<and> \<acute>alloc_l t = int (\<acute>i t) - 1
     \<and> (\<acute>alloc_l t \<ge> 0 \<longrightarrow> (\<forall>ii. ii \<le> nat (\<acute>alloc_l t) \<longrightarrow> \<acute>lsizes t ! ii \<ge> sz))
     \<and> (\<not> \<acute>alloc_lsize_r t \<longrightarrow> (\<acute>i t = 0 \<longrightarrow> length (\<acute>lsizes t) = 1) \<and> (\<acute>i t > 0 \<longrightarrow> length (\<acute>lsizes t) = \<acute>i t ))
     \<and> (\<acute>alloc_lsize_r t \<longrightarrow> length (\<acute>lsizes t) = \<acute>i t + 1 \<and> \<acute>i t < n_levels (\<acute>mem_pool_info p) \<and> \<acute>lsizes t ! (\<acute>i t) < sz)\<rbrace>"


abbreviation "mp_alloc_precond1_6 t p sz tm \<equiv> 
  mp_alloc_precond1_1 t p sz tm \<inter> mp_alloc_precond1_6_ext t p sz tm"

abbreviation "mp_alloc_lsizeloop_\<alpha>_cond t p \<alpha> \<equiv> 
  \<lbrace>\<alpha> = (if \<acute>alloc_lsize_r t (*\<acute>lsizes t ! (\<acute>i t) < sz *)
        then 0 else n_levels (\<acute>mem_pool_info p) - \<acute>i t) \<rbrace>"

abbreviation "mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<equiv> 
  mp_alloc_precond1_6 t p sz tm \<inter> mp_alloc_lsizeloop_\<alpha>_cond t p \<alpha>"

abbreviation "mp_alloc_lsizestm_loopcond t p \<equiv> \<lbrace> \<acute>i t < n_levels (\<acute>mem_pool_info p) \<and> \<not> \<acute>alloc_lsize_r t \<rbrace>"

lemma lsizestm_loopinv_imp_precond: 
"mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<subseteq> mp_alloc_precond1_6 t p sz tm"
by auto

lemma lsizestm_loopinv_\<alpha>gt0_imp_loopcond:
"mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace> \<subseteq> mp_alloc_lsizestm_loopcond t p"
by clarsimp

lemma lsizestm_loopinv_\<alpha>eq0_imp_notloopcond:
"mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<inter> \<lbrace>\<alpha> = 0\<rbrace> \<subseteq> - mp_alloc_lsizestm_loopcond t p"
by clarsimp

lemma lsizestm_loopinv_\<alpha>eq0_imp_notloopcond2:
"mp_alloc_lsizestm_loopinv t p sz tm 0 \<subseteq> - mp_alloc_lsizestm_loopcond t p"
by clarsimp

lemma lsizestm_pre_loopcond_imp_loopinv_\<alpha>gt0:
"x\<in>mp_alloc_precond1_6 t p sz tm \<inter> mp_alloc_lsizestm_loopcond t p \<Longrightarrow> 
  \<exists>\<alpha>. x\<in>mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>"
by clarsimp

lemma lsizestm_pre_notloopcond_imp_loopinv_\<alpha>eq0:
"x\<in>mp_alloc_precond1_6 t p sz tm \<inter> - mp_alloc_lsizestm_loopcond t p \<Longrightarrow> 
  x\<in>mp_alloc_lsizestm_loopinv t p sz tm 0"
apply clarsimp 
apply(rule conjI) 
  apply clarify apply simp 
  apply clarify apply simp
done

lemma lsizestm_pre_notloopcond_imp_loopinv_\<alpha>eq0':
"mp_alloc_precond1_6 t p sz tm \<inter> - mp_alloc_lsizestm_loopcond t p 
        \<subseteq> mp_alloc_lsizestm_loopinv t p sz tm 0"
apply clarsimp 
apply(rule conjI) apply clarify 
apply(rule conjI) apply clarify
apply(rule conjI) apply clarify
apply(rule conjI) apply clarify
apply(rule conjI) apply clarify
apply clarify apply simp
done

lemma lsizestm_pre_notloopcond_eq_loopinv_\<alpha>eq0:
"mp_alloc_precond1_6 t p sz tm \<inter> - mp_alloc_lsizestm_loopcond t p 
        = mp_alloc_lsizestm_loopinv t p sz tm 0"
apply(rule subset_antisym)
using lsizestm_pre_notloopcond_imp_loopinv_\<alpha>eq0'[of t p tm sz] apply blast
apply(rule Int_greatest)
using lsizestm_loopinv_imp_precond[of t p tm sz 0] apply blast
using lsizestm_loopinv_\<alpha>eq0_imp_notloopcond2[of t p tm sz] apply blast
done

lemma lsizeloop_inv_cond_eq_\<alpha>gt0: 
"mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<inter> mp_alloc_lsizestm_loopcond t p 
        = mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>"
apply(rule subset_antisym)
apply(rule Int_greatest)
  apply fast
  apply clarify apply auto[1]
apply(rule Int_greatest)
  apply fast
  apply clarsimp
done

lemma mp_alloc_precond1_6_ext_stb: "stable (mp_alloc_precond1_6_ext t p sz tm) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
  apply(rule conjI) apply clarify apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
  apply clarify apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
done

lemma mp_alloc_precond1_6_stb: "stable (mp_alloc_precond1_6 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_1_stb apply auto[1]
  using mp_alloc_precond1_6_ext_stb apply auto
done

lemma mp_alloc_lsizeloop_\<alpha>_cond_stb: "stable (mp_alloc_lsizeloop_\<alpha>_cond t p \<alpha>) (Mem_pool_alloc_rely t)"
apply(simp add:stable_def) apply clarify
apply(simp add:Mem_pool_alloc_rely_def) apply auto
apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)+
done

lemma mp_alloc_lsizestm_loopinv_stb: "stable (mp_alloc_lsizestm_loopinv t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
apply(rule stable_int2)
using mp_alloc_precond1_6_stb apply fast
using mp_alloc_lsizeloop_\<alpha>_cond_stb apply fast
done

lemma mp_alloc_lsizestm_loopinv_presv_rely: 
"s\<in>mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<Longrightarrow> (s,r)\<in>Mem_pool_alloc_rely t \<Longrightarrow> \<exists>\<beta>\<le>\<alpha>. r\<in>mp_alloc_lsizestm_loopinv t p sz tm \<beta>"
apply(rule exI[where x=\<alpha>]) 
apply(rule conjI) apply fast
using mp_alloc_lsizestm_loopinv_stb[of t p tm sz \<alpha>] apply(unfold stable_def) apply meson
done

abbreviation "mp_alloc_precond1_6_1 t p sz tm \<alpha> \<equiv> 
  mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<inter> mp_alloc_lsizestm_loopcond t p"

lemma mp_alloc_precond1_6_1_ext_stb: "stable (mp_alloc_lsizestm_loopcond t p) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
done

lemma mp_alloc_precond1_6_1_stb: "stable (mp_alloc_precond1_6_1 t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_lsizestm_loopinv_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_6_1_ext_stb)
done

abbreviation "mp_alloc_precond1_6_10 t p sz tm \<alpha> \<equiv> 
  mp_alloc_precond1_6_1 t p sz tm \<alpha> \<inter> \<lbrace>\<acute>i t > 0\<rbrace>"

lemma mp_alloc_precond1_6_10_ext_stb: "stable (\<lbrace>\<acute>i t > 0\<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
done

lemma mp_alloc_precond1_6_10_stb: "stable (mp_alloc_precond1_6_10 t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_6_1_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_6_10_ext_stb)
done

abbreviation "mp_alloc_precond1_6_11 t p sz tm \<alpha> \<equiv> 
  mp_alloc_precond1_6_1 t p sz tm \<alpha> \<inter> - \<lbrace>\<acute>i t > 0\<rbrace>"

lemma mp_alloc_precond1_6_11_ext_stb: "stable (- \<lbrace>\<acute>i t > 0\<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply(rule allI) apply(rule impI) apply(rule allI) apply(rule impI)
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
done

lemma mp_alloc_precond1_6_11_stb: "stable (mp_alloc_precond1_6_11 t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_6_1_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_6_11_ext_stb)
done

abbreviation "mp_alloc_precond1_6_2_ext t p sz tm \<alpha> \<equiv> 
  \<lbrace>(\<forall>ii<length (\<acute>lsizes t). \<acute>lsizes t ! ii = (ALIGN4 (max_sz (\<acute>mem_pool_info p))) div (4 ^ ii)) 
     \<and> length (\<acute>lsizes t) \<le> n_levels (\<acute>mem_pool_info p)
     \<and> (\<acute>i t = 0 \<longrightarrow> \<acute>alloc_l t = -1 \<and> \<acute>free_l t = -1 \<and> length (\<acute>lsizes t) = 1) 
     \<and> \<acute>i t \<le> n_levels (\<acute>mem_pool_info p) 
     \<and> -1 \<le> \<acute>free_l t \<and> \<acute>free_l t \<le>  int (\<acute>i t) - 1 \<and> \<acute>free_l t \<le> \<acute>alloc_l t
     \<and> \<acute>alloc_l t = int (\<acute>i t) - 1
     \<and> (\<acute>alloc_l t \<ge> 0 \<longrightarrow> (\<forall>ii. ii \<le> nat (\<acute>alloc_l t) \<longrightarrow> \<acute>lsizes t ! ii \<ge> sz))
     \<and> (\<not> \<acute>alloc_lsize_r t \<longrightarrow> (\<acute>i t = 0 \<longrightarrow> length (\<acute>lsizes t) = 1) \<and> (\<acute>i t > 0 \<longrightarrow> length (\<acute>lsizes t) = \<acute>i t + 1)) 
      (* here \<acute>i t + 1 is different from  mp_alloc_precond1_6_ext, *)
     \<and> (\<acute>alloc_lsize_r t \<longrightarrow> length (\<acute>lsizes t) = \<acute>i t + 1 \<and> \<acute>i t < n_levels (\<acute>mem_pool_info p) \<and> \<acute>lsizes t ! (\<acute>i t) < sz)\<rbrace>
  \<inter> mp_alloc_lsizeloop_\<alpha>_cond t p \<alpha>"

abbreviation "mp_alloc_precond1_6_2 t p sz tm \<alpha> \<equiv> 
  mp_alloc_precond1_2 t p sz tm \<inter> mp_alloc_precond1_6_2_ext t p sz tm \<alpha>"

lemma mp_alloc_precond1_6_2_ext_stb: "stable (mp_alloc_precond1_6_2_ext t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
apply(rule stable_int2)
apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
  apply(rule conjI) apply clarify apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
  apply clarify apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
using mp_alloc_lsizeloop_\<alpha>_cond_stb apply fast
done

lemma mp_alloc_precond1_6_2_stb: "stable (mp_alloc_precond1_6_2 t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_2_stb apply auto[1]
  using mp_alloc_precond1_6_2_ext_stb apply auto
done

abbreviation "mp_alloc_precond1_6_20 t p sz tm \<alpha> \<equiv> 
  mp_alloc_precond1_6_2 t p sz tm \<alpha> \<inter> \<lbrace>\<acute>lsizes t ! \<acute>i t < sz\<rbrace>"

lemma mp_alloc_precond1_6_20_ext_stb: "stable (\<lbrace>\<acute>lsizes t ! \<acute>i t < sz\<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

lemma mp_alloc_precond1_6_20_stb: "stable (mp_alloc_precond1_6_20 t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_6_2_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_6_20_ext_stb)
done

abbreviation "mp_alloc_precond1_6_21 t p sz tm \<alpha> \<equiv> 
  mp_alloc_precond1_6_2 t p sz tm \<alpha> \<inter> - \<lbrace>\<acute>lsizes t ! \<acute>i t < sz\<rbrace>"

lemma mp_alloc_precond1_6_21_ext_stb: "stable (- \<lbrace>\<acute>lsizes t ! \<acute>i t < sz\<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

lemma mp_alloc_precond1_6_21_stb: "stable (mp_alloc_precond1_6_21 t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_6_2_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_6_21_ext_stb)
done

abbreviation "mp_alloc_precond1_6_21_1_ext t p sz tm \<alpha> \<equiv> 
    \<lbrace>(\<forall>ii<length (\<acute>lsizes t). \<acute>lsizes t ! ii = (ALIGN4 (max_sz (\<acute>mem_pool_info p))) div (4 ^ ii)) 
     \<and> length (\<acute>lsizes t) \<le> n_levels (\<acute>mem_pool_info p)
     \<and> (\<acute>i t = 0 \<longrightarrow> \<acute>alloc_l t = 0 \<and> \<acute>free_l t = -1 \<and> length (\<acute>lsizes t) = 1) 
     \<and> \<acute>i t \<le> n_levels (\<acute>mem_pool_info p) 
     \<and> -1 \<le> \<acute>free_l t \<and> \<acute>free_l t \<le>  int (\<acute>i t) - 1 \<and> \<acute>free_l t \<le> \<acute>alloc_l t
     \<and> \<acute>alloc_l t = int (\<acute>i t)
     \<and> (\<acute>alloc_l t \<ge> 0 \<longrightarrow> (\<forall>ii. ii < nat (\<acute>alloc_l t) \<longrightarrow> \<acute>lsizes t ! ii \<ge> sz))
     \<and> (\<not> \<acute>alloc_lsize_r t \<longrightarrow> (\<acute>i t = 0 \<longrightarrow> length (\<acute>lsizes t) = 1) \<and> (\<acute>i t > 0 \<longrightarrow> length (\<acute>lsizes t) = \<acute>i t + 1))
     \<and> (\<acute>alloc_lsize_r t \<longrightarrow> length (\<acute>lsizes t) = \<acute>i t + 1 \<and> \<acute>i t < n_levels (\<acute>mem_pool_info p) \<and> \<acute>lsizes t ! (\<acute>i t) < sz)
     \<and> \<not> \<acute>lsizes t ! \<acute>i t < sz\<rbrace> \<inter> mp_alloc_lsizeloop_\<alpha>_cond t p \<alpha>"

abbreviation "mp_alloc_precond1_6_21_1 t p sz tm \<alpha> \<equiv> 
  mp_alloc_precond1_2 t p sz tm \<inter> mp_alloc_precond1_6_21_1_ext t p sz tm \<alpha>"

lemma mp_alloc_precond1_6_21_1_ext_stb: "stable (mp_alloc_precond1_6_21_1_ext t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
apply(rule stable_int2)
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
  apply clarify apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
using mp_alloc_lsizeloop_\<alpha>_cond_stb apply fast
done

lemma mp_alloc_precond1_6_21_1_stb: "stable (mp_alloc_precond1_6_21_1 t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_2_stb apply auto[1]
  using mp_alloc_precond1_6_21_1_ext_stb apply auto
done

abbreviation "mp_alloc_precond1_6_21_2_ext t p sz tm \<alpha> \<equiv> 
    \<lbrace>(\<forall>ii<length (\<acute>lsizes t). \<acute>lsizes t ! ii = (ALIGN4 (max_sz (\<acute>mem_pool_info p))) div (4 ^ ii)) 
     \<and> length (\<acute>lsizes t) \<le> n_levels (\<acute>mem_pool_info p)
     \<and> (\<acute>i t = 0 \<longrightarrow> \<acute>alloc_l t = 0 \<and> length (\<acute>lsizes t) = 1) 
     \<and> \<acute>i t \<le> n_levels (\<acute>mem_pool_info p) 
     \<and> -1 \<le> \<acute>free_l t \<and> \<acute>free_l t \<le>  int (\<acute>i t) \<and> \<acute>free_l t \<le> \<acute>alloc_l t
     \<and> \<acute>alloc_l t = int (\<acute>i t)
     \<and> (\<acute>alloc_l t \<ge> 0 \<longrightarrow> (\<forall>ii. ii < nat (\<acute>alloc_l t) \<longrightarrow> \<acute>lsizes t ! ii \<ge> sz))
     \<and> (\<not> \<acute>alloc_lsize_r t \<longrightarrow> (\<acute>i t = 0 \<longrightarrow> length (\<acute>lsizes t) = 1) \<and> (\<acute>i t > 0 \<longrightarrow> length (\<acute>lsizes t) = \<acute>i t + 1))
     \<and> (\<acute>alloc_lsize_r t \<longrightarrow> length (\<acute>lsizes t) = \<acute>i t + 1 \<and> \<acute>i t < n_levels (\<acute>mem_pool_info p) \<and> \<acute>lsizes t ! (\<acute>i t) < sz)
     \<and> \<not> \<acute>lsizes t ! \<acute>i t < sz\<rbrace> \<inter> mp_alloc_lsizeloop_\<alpha>_cond t p \<alpha>"

abbreviation "mp_alloc_precond1_6_21_2 t p sz tm \<alpha> \<equiv> 
    mp_alloc_precond1_2 t p sz tm \<inter> mp_alloc_precond1_6_21_2_ext t p sz tm \<alpha>"

lemma mp_alloc_precond1_6_21_2_ext_stb: "stable (mp_alloc_precond1_6_21_2_ext t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
apply(rule stable_int2)
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
  apply clarify apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
using mp_alloc_lsizeloop_\<alpha>_cond_stb apply fast
done

lemma mp_alloc_precond1_6_21_2_stb: "stable (mp_alloc_precond1_6_21_2 t p sz tm \<alpha>) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_2_stb apply auto[1]
  using mp_alloc_precond1_6_21_2_ext_stb apply auto
done

abbreviation "mp_alloc_precond1_7 t p sz tm \<equiv> 
  mp_alloc_precond1_6 t p sz tm \<inter> \<lbrace>\<acute>i t \<ge> n_levels (\<acute>mem_pool_info p) \<or> \<acute>alloc_lsize_r t \<rbrace>"

lemma mp_alloc_precond1_7_ext_stb: "stable (\<lbrace>\<acute>i t \<ge> n_levels (\<acute>mem_pool_info p) \<or> \<acute>alloc_lsize_r t \<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify 
  apply(rule conjI)
    apply clarify 
    apply(simp add:Mem_pool_alloc_rely_def)
    apply(case_tac "x=y") apply simp apply clarify
    apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 

    apply clarify 
    apply(simp add:Mem_pool_alloc_rely_def)
    apply(case_tac "x=y") apply simp apply clarify
    apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

lemma mp_alloc_precond1_7_stb: "stable (mp_alloc_precond1_7 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_6_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_7_ext_stb) 
done

abbreviation "mp_alloc_precond1_70_ext t p sz tm \<equiv> 
     \<lbrace>(\<forall>ii<length (\<acute>lsizes t). \<acute>lsizes t ! ii = (ALIGN4 (max_sz (\<acute>mem_pool_info p))) div (4 ^ ii)) 
       \<and> length (\<acute>lsizes t) \<le> n_levels (\<acute>mem_pool_info p)
       \<and> \<acute>alloc_l t < int (n_levels (\<acute>mem_pool_info p))
       \<and> -1 \<le> \<acute>free_l t \<and> \<acute>free_l t \<le> \<acute>alloc_l t
       \<and> (\<acute>alloc_l t = -1 \<and> \<acute>free_l t = -1 \<and> length (\<acute>lsizes t) = 1
           \<or> (\<acute>alloc_l t \<ge> 0 \<and> (\<forall>ii. ii \<le> nat (\<acute>alloc_l t) \<longrightarrow> \<acute>lsizes t ! ii \<ge> sz)
              \<and> ((\<acute>alloc_l t = int (length (\<acute>lsizes t)) - 1) \<and> length (\<acute>lsizes t) = n_levels (\<acute>mem_pool_info p)
                  \<or> \<acute>alloc_l t = int (length (\<acute>lsizes t)) - 2 \<and> \<acute>lsizes t ! nat (\<acute>alloc_l t + 1) < sz)))\<rbrace>"

abbreviation "mp_alloc_precond1_70 t p sz tm \<equiv> 
  mp_alloc_precond1_1 t p sz tm \<inter> mp_alloc_precond1_70_ext t p sz tm"

lemma mp_alloc_precond1_70_ext_stb: "stable (mp_alloc_precond1_70_ext t p sz tm) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

lemma mp_alloc_precond1_70_stb: "stable (mp_alloc_precond1_70 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_1_stb apply auto[1]
  using mp_alloc_precond1_70_ext_stb apply auto
done

lemma precnd17_bl_170: "mp_alloc_precond1_7 t p sz tm \<subseteq> mp_alloc_precond1_70 t p sz tm" 
  apply clarify apply(case_tac "i x t = 0")
    apply clarify apply auto[1]
    apply clarify 
    apply(rule IntI) apply auto[1] apply clarify
    apply(rule conjI) apply simp
    apply(rule conjI) apply simp
    apply(rule conjI) apply simp
    apply simp
    apply(case_tac "alloc_lsize_r x t") apply auto 
done

abbreviation "mp_alloc_precond1_70_1 t p sz tm \<equiv> 
  mp_alloc_precond1_70 t p sz tm \<inter> \<lbrace>\<acute>alloc_l t < 0\<rbrace>"

lemma mp_alloc_precond1_70_1_ext_stb: "stable (\<lbrace>\<acute>alloc_l t < 0\<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

lemma mp_alloc_precond1_70_1_stb: "stable (mp_alloc_precond1_70_1 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_70_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_70_1_ext_stb) 
done

abbreviation "mp_alloc_precond1_70_2 t p sz tm \<equiv> 
  mp_alloc_precond1_70 t p sz tm \<inter> - \<lbrace>\<acute>alloc_l t < 0\<rbrace>"

lemma mp_alloc_precond1_70_2_ext_stb: "stable (- \<lbrace>\<acute>alloc_l t < 0\<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

lemma mp_alloc_precond1_70_2_stb: "stable (mp_alloc_precond1_70_2 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_70_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_70_2_ext_stb)
done

abbreviation "mp_alloc_precond1_70_2_1 t p sz tm \<equiv> 
  mp_alloc_precond1_70_2 t p sz tm \<inter> \<lbrace>\<acute>free_l t < 0\<rbrace>"

lemma mp_alloc_precond1_70_2_1_ext_stb: "stable (\<lbrace>\<acute>free_l t < 0\<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

lemma mp_alloc_precond1_70_2_1_stb: "stable (mp_alloc_precond1_70_2_1 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_70_2_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_70_2_1_ext_stb)
done

abbreviation "mp_alloc_precond1_70_2_2 t p sz tm \<equiv> 
  mp_alloc_precond1_70_2 t p sz tm \<inter> - \<lbrace>\<acute>free_l t < 0\<rbrace>"

lemma mp_alloc_precond1_70_2_2_ext_stb: "stable (- \<lbrace>\<acute>free_l t < 0\<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

lemma mp_alloc_precond1_70_2_2_stb: "stable (mp_alloc_precond1_70_2_2 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_70_2_stb apply auto[1]
  apply(simp add:mp_alloc_precond1_70_2_2_ext_stb)
done

lemma alloc_memblk_data_valid_stb:
  "blk x t = buf (mem_pool_info x p) +
   block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (free_l x t)) *
   (max_sz (mem_pool_info x p) div 4 ^ nat (free_l x t)) \<Longrightarrow>
   block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (free_l x t)) < n_max (mem_pool_info x p) * 4 ^ nat (free_l x t) \<Longrightarrow>
   allocating_node x t =
   Some \<lparr>pool = p, level = nat (free_l x t), block = block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (free_l x t)),
           data = blk x t\<rparr> \<Longrightarrow>
   (x, y) \<in> lvars_nochange_rel t \<Longrightarrow>
   (x, y) \<in> gvars_conf_stable \<Longrightarrow>
   alloc_memblk_data_valid y p (the (allocating_node y t))"
  apply(subgoal_tac "blk x t = blk y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "buf (mem_pool_info x p) = buf (mem_pool_info y p)")
    prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "lsizes x t = lsizes y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "free_l x t = free_l y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "max_sz (mem_pool_info x p) = max_sz (mem_pool_info y p)")
    prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "allocating_node x t = allocating_node y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply (simp add: gvars_conf_def gvars_conf_stable_def)
done

abbreviation "mp_alloc_precond2_1_ext t p sz tm \<equiv> 
  \<lbrace>(\<acute>blk t = NULL \<and> \<acute>allocating_node t = None) 
   \<or> (\<acute>blk t > NULL \<and> \<acute>alloc_memblk_data_valid p (the (\<acute>allocating_node t))
         \<and> \<acute>allocating_node t = Some \<lparr>pool = p, level = nat (\<acute>free_l t), 
                                      block = (block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>free_l t)))), 
                                      data = \<acute>blk t \<rparr>
        \<and> (\<exists>n. n < n_max (\<acute>mem_pool_info p) * (4 ^ (nat (\<acute>free_l t))) 
                \<and> \<acute>blk t = buf (\<acute>mem_pool_info p) + n * (max_sz (\<acute>mem_pool_info p) div (4 ^ (nat (\<acute>free_l t))))))\<rbrace>"

abbreviation "mp_alloc_precond2_1 t p sz tm \<equiv> 
  {s. inv s} \<inter> \<lbrace>\<acute>freeing_node t = None\<rbrace> \<inter> \<lbrace>p \<in> \<acute>mem_pools \<and> tm \<ge> -1\<rbrace> \<inter> mp_alloc_precond7_ext t p sz tm \<inter> \<lbrace>\<not> \<acute>rf t\<rbrace> 
  \<inter> mp_alloc_precond1_70_ext t p sz tm \<inter> - \<lbrace>\<acute>alloc_l t < 0\<rbrace> 
  \<inter> - \<lbrace>\<acute>free_l t < 0\<rbrace> \<inter> mp_alloc_precond2_1_ext t p sz tm"

term "mp_alloc_precond2_1 t p sz tm"

lemma mp_alloc_freenode_stb:
  "stable \<lbrace>\<acute>freeing_node t = None\<rbrace> (Mem_pool_alloc_rely t)"
apply(simp add:stable_def Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def)
done

lemma mp_alloc_precond2_1_ext_stb: "stable (mp_alloc_precond2_1_ext t p sz tm) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify 
  apply(rule conjI) apply clarify apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
    apply smt
  apply(rule impI)+ apply(rule allI) apply(rule impI) apply(rule disjI2)
  apply(subgoal_tac "buf (mem_pool_info x p) = buf (mem_pool_info y p)")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def) apply metis
  apply(subgoal_tac "free_l x t = free_l y t")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "max_sz (mem_pool_info x p) = max_sz (mem_pool_info y p)")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def) apply smt
  apply(subgoal_tac "blk x t = blk y t")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "allocating_node x t = allocating_node y t")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "lsizes x t = lsizes y t")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "n_max (mem_pool_info x p) = n_max (mem_pool_info y p)")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def) apply smt
  apply(subgoal_tac "block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (free_l x t))
                      = block_num (mem_pool_info y p) (blk y t) (lsizes y t ! nat (free_l y t))")
    prefer 2 apply(simp add: block_num_def Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
  apply smt
done

lemma mp_alloc_precond2_1_stb: "stable (mp_alloc_precond2_1 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  apply (simp add: stable_inv_alloc_rely1)
  apply (simp add: mp_alloc_freenode_stb)
  apply (simp add: mp_alloc_precond1_ext_stb)
  apply (simp add: mp_alloc_precond7_ext_stb)
  apply (simp add: mp_alloc_precond1_0_ext_stb)
  using mp_alloc_precond1_70_ext_stb apply blast
  apply (simp add: mp_alloc_precond1_70_2_ext_stb)
  apply (simp add: mp_alloc_precond1_70_2_2_ext_stb)
  using mp_alloc_precond2_1_ext_stb by blast

abbreviation "mp_alloc_precond2_1_0 t p sz tm \<equiv> 
  mp_alloc_precond2_1 t p sz tm \<inter> \<lbrace>\<acute>blk t = NULL\<rbrace>"

lemma mp_alloc_precond2_1_0_ext_stb: "stable (\<lbrace>\<acute>blk t = NULL\<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

lemma mp_alloc_precond2_1_0_stb: "stable (mp_alloc_precond2_1_0 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond2_1_stb apply auto[1] 
  apply(simp add:mp_alloc_precond2_1_0_ext_stb) 
done

abbreviation "mp_alloc_precond2_1_1 t p sz tm \<equiv> 
  mp_alloc_precond2_1 t p sz tm \<inter> -\<lbrace>\<acute>blk t = NULL\<rbrace>"

term "mp_alloc_precond2_1_1 t p sz tm"

lemma mp_alloc_precond2_1_1_ext_stb: "stable (-\<lbrace>\<acute>blk t = NULL\<rbrace>) (Mem_pool_alloc_rely t)"
  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

lemma mp_alloc_precond2_1_1_stb: "stable (mp_alloc_precond2_1_1 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond2_1_stb apply auto[1] 
  apply(simp add:mp_alloc_precond2_1_1_ext_stb)
done

abbreviation "mp_alloc_precond2_1_1_loopinv_ext t p sz tm \<equiv> 
  -\<lbrace>\<acute>blk t = NULL\<rbrace> \<inter> \<lbrace>\<acute>from_l t \<le> \<acute>alloc_l t \<and> \<acute>from_l t \<ge> \<acute>free_l t \<and> \<acute>allocating_node t = Some \<lparr>pool = p, level = nat (\<acute>from_l t), 
                            block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>from_l t))), 
                            data = \<acute>blk t \<rparr> 
        \<and> \<acute>alloc_memblk_data_valid p (the (\<acute>allocating_node t))
        \<and> (\<exists>n. n < n_max (\<acute>mem_pool_info p) * (4 ^ (nat (\<acute>from_l t))) 
              \<and> \<acute>blk t = buf (\<acute>mem_pool_info p) + n * (max_sz (\<acute>mem_pool_info p) div (4 ^ (nat (\<acute>from_l t))))) \<rbrace>"
(*
abbreviation "mp_alloc_precond2_1_1_loopinv t p sz tm \<equiv> 
  mp_alloc_precond1_70_2_2 t p sz tm \<inter> mp_alloc_precond2_1_1_loopinv_ext t p sz tm"
*)
abbreviation "mp_alloc_precond2_1_1_loopinv t p sz tm \<equiv> 
  {s. inv s} \<inter> \<lbrace>\<acute>freeing_node t = None\<rbrace> \<inter> \<lbrace>p \<in> \<acute>mem_pools \<and> tm \<ge> -1\<rbrace> \<inter> mp_alloc_precond7_ext t p sz tm \<inter> \<lbrace>\<not> \<acute>rf t\<rbrace> 
  \<inter> mp_alloc_precond1_70_ext t p sz tm \<inter> - \<lbrace>\<acute>alloc_l t < 0\<rbrace> 
  \<inter> - \<lbrace>\<acute>free_l t < 0\<rbrace> \<inter> mp_alloc_precond2_1_1_loopinv_ext t p sz tm"


lemma alloc_memblk_data_valid_stb2:
  "blk x t = buf (mem_pool_info x p) +
       block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (from_l x t)) *
       (max_sz (mem_pool_info x p) div 4 ^ nat (from_l x t)) \<Longrightarrow>
  block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (from_l x t)) < n_max (mem_pool_info x p) * 4 ^ nat (from_l x t) \<Longrightarrow>
   allocating_node x t =
   Some \<lparr>pool = p, level = nat (from_l x t), block = block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (from_l x t)),
           data = blk x t\<rparr> \<Longrightarrow>
   (x, y) \<in> lvars_nochange_rel t \<Longrightarrow>
   (x, y) \<in> gvars_conf_stable \<Longrightarrow>
   alloc_memblk_data_valid y p (the (allocating_node y t))"
  apply(subgoal_tac "blk x t = blk y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "buf (mem_pool_info x p) = buf (mem_pool_info y p)")
    prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "lsizes x t = lsizes y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "from_l x t = from_l y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "max_sz (mem_pool_info x p) = max_sz (mem_pool_info y p)")
    prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "allocating_node x t = allocating_node y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply (simp add: gvars_conf_def gvars_conf_stable_def)
done

lemma mp_alloc_precond2_1_1_loopinv_ext_stb: "stable (mp_alloc_precond2_1_1_loopinv_ext t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  apply (simp add: mp_alloc_precond2_1_1_ext_stb) 
  
  apply(simp add:stable_def) apply clarify 
  apply(subgoal_tac "buf (mem_pool_info x p) = buf (mem_pool_info y p)")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def) apply metis
  apply(subgoal_tac "from_l x t = from_l y t")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "max_sz (mem_pool_info x p) = max_sz (mem_pool_info y p)")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def) apply smt
  apply(subgoal_tac "blk x t = blk y t")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "allocating_node x t = allocating_node y t")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "lsizes x t = lsizes y t")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "n_max (mem_pool_info x p) = n_max (mem_pool_info y p)")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def) apply smt
  apply(subgoal_tac "block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (from_l x t))
                      = block_num (mem_pool_info y p) (blk y t) (lsizes y t ! nat (from_l y t))")
    prefer 2 apply(simp add: block_num_def Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
  apply(case_tac "x=y") apply auto[1]
  apply(simp add:Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def lvars_nochange_rel_def lvars_nochange_def) 
    apply smt
  
done

lemma mp_alloc_precond2_1_1_loopinv_stb: "stable (mp_alloc_precond2_1_1_loopinv t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  
  apply (simp add: stable_inv_alloc_rely1)
  apply (simp add: mp_alloc_freenode_stb)
  apply (simp add: mp_alloc_precond1_ext_stb)
  apply (simp add: mp_alloc_precond7_ext_stb)
  apply (simp add: mp_alloc_precond1_0_ext_stb)
  using mp_alloc_precond1_70_ext_stb apply blast
  apply (simp add: mp_alloc_precond1_70_2_ext_stb)
  apply (simp add: mp_alloc_precond1_70_2_2_ext_stb)
  using mp_alloc_precond2_1_1_loopinv_ext_stb apply auto[1]
done

(*abbreviation "mp_alloc_precond2_1_2 t p sz tm \<equiv> 
  mp_alloc_precond1_70_2_2 t p sz tm \<inter> -\<lbrace>\<acute>blk t = NULL\<rbrace> 
    \<inter> \<lbrace>\<acute>allocating_node t = Some \<lparr>pool = p, level = nat (\<acute>alloc_l t), 
                            block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>alloc_l t))), 
                            data = \<acute>blk t \<rparr> \<and> \<acute>alloc_memblk_data_valid p (the (\<acute>allocating_node t)) \<rbrace>"*)
abbreviation "mp_alloc_precond2_1_2 t p sz tm \<equiv> 
  {s. inv s} \<inter> \<lbrace>\<acute>freeing_node t = None\<rbrace> \<inter> \<lbrace>p \<in> \<acute>mem_pools \<and> tm \<ge> -1\<rbrace> \<inter> mp_alloc_precond7_ext t p sz tm \<inter> \<lbrace>\<not> \<acute>rf t\<rbrace> 
  \<inter> mp_alloc_precond1_70_ext t p sz tm \<inter> - \<lbrace>\<acute>alloc_l t < 0\<rbrace> \<inter> - \<lbrace>\<acute>free_l t < 0\<rbrace> \<inter> -\<lbrace>\<acute>blk t = NULL\<rbrace> 
    \<inter> \<lbrace>\<acute>allocating_node t = Some \<lparr>pool = p, level = nat (\<acute>alloc_l t), 
                            block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>alloc_l t))), 
                            data = \<acute>blk t \<rparr> \<and> \<acute>alloc_memblk_data_valid p (the (\<acute>allocating_node t)) \<rbrace>"


term "mp_alloc_precond2_1_1_loopinv t p sz tm"
term "mp_alloc_precond2_1_2 t p sz tm"

lemma alloc_memblk_data_valid_stb3:
  "blk x t = buf (mem_pool_info x p) +
   block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (alloc_l x t)) *
   (max_sz (mem_pool_info x p) div 4 ^ nat (alloc_l x t)) \<Longrightarrow>
   block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (alloc_l x t)) < n_max (mem_pool_info x p) * 4 ^ nat (alloc_l x t) \<Longrightarrow>
   allocating_node x t =
   Some \<lparr>pool = p, level = nat (alloc_l x t), block = block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (alloc_l x t)),
           data = blk x t\<rparr> \<Longrightarrow>
   (x, y) \<in> lvars_nochange_rel t \<Longrightarrow>
   (x, y) \<in> gvars_conf_stable \<Longrightarrow>
   alloc_memblk_data_valid y p (the (allocating_node y t))"
  apply(subgoal_tac "blk x t = blk y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "buf (mem_pool_info x p) = buf (mem_pool_info y p)")
    prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "lsizes x t = lsizes y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "alloc_l x t = alloc_l y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "max_sz (mem_pool_info x p) = max_sz (mem_pool_info y p)")
    prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "allocating_node x t = allocating_node y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply (simp add: gvars_conf_def gvars_conf_stable_def)
done

lemma mp_alloc_precond2_1_2_stb: "stable (mp_alloc_precond2_1_2 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  apply (simp add: stable_inv_alloc_rely1)
  apply (simp add: mp_alloc_freenode_stb)
  apply (simp add: mp_alloc_precond1_ext_stb)
  apply (simp add: mp_alloc_precond7_ext_stb)
  apply (simp add: mp_alloc_precond1_0_ext_stb)
  using mp_alloc_precond1_70_ext_stb apply blast
  apply (simp add: mp_alloc_precond1_70_2_ext_stb)
  apply (simp add: mp_alloc_precond1_70_2_2_ext_stb)
  apply (simp add: mp_alloc_precond2_1_1_ext_stb)
  
  apply(simp add:stable_def) apply clarify 
  apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
  apply(case_tac "x=y") apply auto[1] apply clarify 
    apply(simp add: block_num_def lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
    apply(subgoal_tac "blk x t = blk y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "buf (mem_pool_info x p) = buf (mem_pool_info y p)")
    prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "lsizes x t = lsizes y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "alloc_l x t = alloc_l y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "max_sz (mem_pool_info x p) = max_sz (mem_pool_info y p)")
    prefer 2 apply(simp add: gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "allocating_node x t = allocating_node y t")
    prefer 2 apply(simp add: lvars_nochange_rel_def lvars_nochange_def)
  apply(subgoal_tac "n_max (mem_pool_info x p) = n_max (mem_pool_info y p)")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def) 
  apply(subgoal_tac "block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (alloc_l x t))
                      = block_num (mem_pool_info y p) (blk y t) (lsizes y t ! nat (alloc_l y t))")
    prefer 2 apply(simp add: block_num_def Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def)
  by (metis Mem_block.select_convs(2) Mem_block.select_convs(3) Mem_block.select_convs(4) option.sel) 


(*abbreviation "mp_alloc_precond2_1_3 t p sz tm \<equiv> 
  mp_alloc_precond2_1_2 t p sz tm \<inter> \<lbrace>\<acute>allocating_node t = None\<rbrace>"*)
(*abbreviation "mp_alloc_precond2_1_3 t p sz tm \<equiv> 
  mp_alloc_precond1_70_2_2 t p sz tm \<inter> -\<lbrace>\<acute>blk t = NULL\<rbrace> \<inter> \<lbrace>\<acute>allocating_node t = None\<rbrace>"*)
abbreviation "mp_alloc_precond2_1_3 t p sz tm \<equiv> 
  mp_alloc_precond1_70_2_2 t p sz tm \<inter> -\<lbrace>\<acute>blk t = NULL\<rbrace> 
    \<inter> \<lbrace>\<acute>alloc_blk_valid p (nat (\<acute>alloc_l t)) (block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>alloc_l t))))
          (\<acute>blk t) \<and> \<acute>allocating_node t = None\<rbrace>"

lemma mp_alloc_precond2_1_3_stb: "stable (mp_alloc_precond2_1_3 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2) apply(rule stable_int2)
  using mp_alloc_precond1_70_2_2_stb apply auto[1]

  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 

  apply(simp add:stable_def) apply clarify
  apply(simp add:Mem_pool_alloc_rely_def)
  apply(case_tac "x=y") apply auto[1] apply clarify 
  apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def block_num_def) 
done

(*
abbreviation "mp_alloc_precond2_1_4 t p sz tm \<equiv> 
  mp_alloc_precond2_1_3 t p sz tm \<inter> \<lbrace>\<exists>mblk. \<acute>mempoolalloc_ret t = Some mblk \<and> \<acute>alloc_memblk_valid p sz mblk\<rbrace>"
*)
abbreviation "mp_alloc_precond2_1_4 t p sz tm \<equiv> 
mp_alloc_precond1 t p tm \<inter> \<lbrace>\<not>\<acute>rf t\<rbrace> \<inter> \<lbrace> (tm = FOREVER \<longrightarrow> \<acute>tmout t = FOREVER) \<rbrace>
    \<inter> {s. (\<exists>mblk. mempoolalloc_ret s t = Some mblk \<and> alloc_memblk_valid s p sz mblk)}"

lemma mp_alloc_precond2_1_4_stb: "stable (mp_alloc_precond2_1_4 t p sz tm) (Mem_pool_alloc_rely t)"
apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  using mp_alloc_precond1_stb apply auto[1]
  apply(simp add:stable_def Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def)
  apply(simp add:stable_def Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply auto[1]
  apply(simp add:stable_def) apply clarify 
      apply(simp add:Mem_pool_alloc_rely_def)
      apply(case_tac "x=y") apply simp apply clarify
      apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
      apply(case_tac "x=y") apply simp apply clarify
      apply(simp add:alloc_memblk_valid_def lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
      apply metis
done

abbreviation "mp_alloc_precond1_8 t p sz tm \<equiv> 
  mp_alloc_precond1 t p tm \<inter> \<lbrace>\<not>\<acute>rf t\<rbrace> \<inter> \<lbrace> (tm = FOREVER \<longrightarrow> \<acute>tmout t = FOREVER) \<rbrace>
    \<inter> {s. (ret s t = OK \<and> (\<exists>mblk. mempoolalloc_ret s t = Some mblk \<and> alloc_memblk_valid s p sz mblk)) 
        \<or> ((ret s t = ESIZEERR \<or> ret s t = EAGAIN \<or> ret s t = ENOMEM) \<and> mempoolalloc_ret s t = None) }"

lemma mp_alloc_precond1_8_stb: "stable (mp_alloc_precond1_8 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  using mp_alloc_precond1_stb apply auto[1]
  apply(simp add:stable_def Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def)
  apply (smt mem_Collect_eq mp_alloc_precond2_ext_stb stable_def)
  (*apply(simp add:stable_def Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply auto[1]*)
  apply(simp add:stable_def) apply clarify 
  apply(rule conjI)
    apply clarify 
    apply(rule conjI)
      apply(simp add:Mem_pool_alloc_rely_def)
      apply(case_tac "x=y") apply simp apply clarify
      apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
      apply(simp add:Mem_pool_alloc_rely_def)
      apply(case_tac "x=y") apply simp apply clarify
      apply(simp add:alloc_memblk_valid_def lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
      apply metis
    apply clarify 
    apply(simp add:Mem_pool_alloc_rely_def)
    apply(case_tac "x=y") apply simp apply clarify
    apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

abbreviation "mp_alloc_precond1_8_0 t p sz tm \<equiv> 
  mp_alloc_precond1 t p tm \<inter> \<lbrace> (tm = FOREVER \<longrightarrow> \<acute>tmout t = FOREVER) \<rbrace>
    \<inter> {s. (ret s t = OK \<and> (\<exists>mblk. mempoolalloc_ret s t = Some mblk \<and> alloc_memblk_valid s p sz mblk)) 
        \<or> ((ret s t = ESIZEERR \<or> ret s t = EAGAIN \<or> ret s t = ENOMEM) \<and> mempoolalloc_ret s t = None) }"

lemma mp_alloc_precond1_8_0_stb: "stable (mp_alloc_precond1_8_0 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2) apply(rule stable_int2)
  using mp_alloc_precond1_stb apply auto[1]
  apply (smt mem_Collect_eq mp_alloc_precond2_ext_stb stable_def)
  (*apply(simp add:stable_def Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply auto[1]*)
  apply(simp add:stable_def) apply clarify 
  apply(rule conjI)
    apply clarify 
    apply(rule conjI)
      apply(simp add:Mem_pool_alloc_rely_def)
      apply(case_tac "x=y") apply simp apply clarify
      apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
      apply(simp add:Mem_pool_alloc_rely_def)
      apply(case_tac "x=y") apply simp apply clarify
      apply(simp add:alloc_memblk_valid_def lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
      apply metis
    apply clarify 
    apply(simp add:Mem_pool_alloc_rely_def)
    apply(case_tac "x=y") apply simp apply clarify
    apply(simp add:lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def) 
done

abbreviation "mp_alloc_precond1_8_1 t p sz tm \<equiv> 
  mp_alloc_precond1_8 t p sz tm
    \<inter> \<lbrace>\<acute>ret t = OK \<or> tm = NOWAIT \<or> \<acute>ret t = ESIZEERR\<rbrace>"

lemma mp_alloc_precond1_8_1_stb: "stable (mp_alloc_precond1_8_1 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_8_stb apply auto[1]
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
  apply auto
done

abbreviation "mp_alloc_precond1_8_1_1 t p sz tm \<equiv> 
  mp_alloc_precond1_8_0 t p sz tm \<inter> \<lbrace>\<acute>ret t = OK \<or> tm = NOWAIT \<or> \<acute>ret t = ESIZEERR\<rbrace> \<inter> \<lbrace>\<acute>rf t = True\<rbrace>"

lemma mp_alloc_precond1_8_1_1_stb: "stable (mp_alloc_precond1_8_1_1 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2) apply(rule stable_int2)
  using mp_alloc_precond1_8_0_stb apply auto[1]
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def)  
    apply auto[1]
  apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
done

abbreviation "mp_alloc_precond1_8_1_2 t p sz tm \<equiv> 
  mp_alloc_precond1_8_1_1 t p sz tm \<inter> \<lbrace>\<acute>ret t = EAGAIN\<rbrace>"

lemma mp_alloc_precond1_8_1_2_stb: "stable (mp_alloc_precond1_8_1_2 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_8_1_1_stb apply auto[1]
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
done

abbreviation "mp_alloc_precond1_8_1_3 t p sz tm \<equiv> 
  mp_alloc_precond1_8_1_1 t p sz tm \<inter> -\<lbrace>\<acute>ret t = EAGAIN\<rbrace>"

lemma mp_alloc_precond1_8_1_3_stb: "stable (mp_alloc_precond1_8_1_3 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_8_1_1_stb apply auto[1]
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
done

abbreviation "mp_alloc_precond1_8_2 t p sz tm \<equiv> 
  mp_alloc_precond1_8 t p sz tm
    \<inter> -\<lbrace>\<acute>ret t = OK \<or> tm = NOWAIT \<or> \<acute>ret t = ESIZEERR\<rbrace>"

lemma mp_alloc_precond1_8_2_stb: "stable (mp_alloc_precond1_8_2 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_8_stb apply auto[1]
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
done

abbreviation "mp_alloc_precond1_8_2_1 t p sz tm \<equiv> 
  mp_alloc_precond1_8_2 t p sz tm \<inter> \<lbrace>\<acute>ret t = EAGAIN\<rbrace>"

lemma mp_alloc_precond1_8_2_1_stb: "stable (mp_alloc_precond1_8_2_1 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_8_2_stb apply auto[1]
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
done

abbreviation "mp_alloc_precond1_8_2_2 t p sz tm \<equiv> 
  mp_alloc_precond1_8_2 t p sz tm \<inter> -\<lbrace>\<acute>ret t = EAGAIN\<rbrace>"

lemma mp_alloc_precond1_8_2_2_stb: "stable (mp_alloc_precond1_8_2_2 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_8_2_stb apply auto[1]
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
done

abbreviation "mp_alloc_precond1_8_2_3 t p sz tm \<equiv> 
  mp_alloc_precond1_8_2_2 t p sz tm \<inter> \<lbrace>\<acute>tmout t \<noteq> FOREVER\<rbrace> \<inter> \<lbrace>tm > 0\<rbrace>"

lemma mp_pred1823_eq: "mp_alloc_precond1_8_2_3 t p sz tm = mp_alloc_precond1_8_2_2 t p sz tm \<inter> \<lbrace>\<acute>tmout t \<noteq> FOREVER\<rbrace>"
  by auto

lemma mp_alloc_precond1_8_2_3_stb: "stable (mp_alloc_precond1_8_2_3 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2) apply(rule stable_int2)
  using mp_alloc_precond1_8_2_2_stb apply auto[1]
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
    apply simp
done

abbreviation "mp_alloc_precond1_8_2_20 t p sz tm \<equiv> 
  mp_alloc_precond1_8_2_2 t p sz tm \<inter> -\<lbrace>\<acute>tmout t \<noteq> FOREVER\<rbrace>"

lemma mp_alloc_precond1_8_2_20_stb: "stable (mp_alloc_precond1_8_2_20 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2) 
  using mp_alloc_precond1_8_2_2_stb apply auto[1]
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
done

abbreviation "mp_alloc_precond1_8_2_4 t p sz tm \<equiv> mp_alloc_precond1_8_2_2 t p sz tm \<inter> \<lbrace>tm > 0\<rbrace>"
lemma mp_alloc_precond1_8_2_4_stb: "stable (mp_alloc_precond1_8_2_4 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_8_2_2_stb apply auto[1]
  apply(unfold stable_def) apply simp
done

abbreviation "mp_alloc_precond1_8_2_40 t p sz tm \<equiv> 
  mp_alloc_precond1_8_2_4 t p sz tm \<inter> \<lbrace>\<acute>tmout t < 0\<rbrace>"

lemma mp_alloc_precond1_8_2_40_stb: "stable (mp_alloc_precond1_8_2_40 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_8_2_4_stb apply blast
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
done

term "mp_alloc_precond1_8_2_40 t p sz tm"

abbreviation "mp_alloc_precond1_8_2_41 t p sz tm \<equiv> 
  mp_alloc_precond1_8_2_4 t p sz tm \<inter> -\<lbrace>\<acute>tmout t < 0\<rbrace>"

lemma mp_alloc_precond1_8_2_41_stb: "stable (mp_alloc_precond1_8_2_41 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond1_8_2_4_stb apply blast
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
done

abbreviation "mp_alloc_precond1_8_2_5 t p sz tm \<equiv> 
  mp_alloc_precond1_8_0 t p sz tm \<inter> \<lbrace>tm > 0\<rbrace> \<inter> -\<lbrace>\<acute>ret t = OK \<or> tm = NOWAIT \<or> \<acute>ret t = ESIZEERR\<rbrace> \<inter> -\<lbrace>\<acute>ret t = EAGAIN\<rbrace>
    \<inter> \<lbrace>\<acute>tmout t < 0\<rbrace> \<inter> \<lbrace>\<acute>rf t\<rbrace>"
term "mp_alloc_precond1_8_2_5 t p sz tm"

lemma mp_alloc_precond1_8_2_5_stb: "stable (mp_alloc_precond1_8_2_5 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  using mp_alloc_precond1_8_0_stb apply blast
  apply(unfold stable_def) apply(simp add:Mem_pool_alloc_rely_def)
  apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def)
  apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def)
  apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def)
  apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
done

subsection \<open>proof of each statement\<close>
subsection\<open>stm1\<close>
lemma mp_alloc_stm1_lm0:
  "cur V = Some t \<Longrightarrow> inv V \<Longrightarrow>
     V\<lparr>lsizes := (lsizes V)(t := lsizes V t @ [ALIGN4 (lsizes V t ! (i V t - Suc NULL) div 4)])\<rparr>
           \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace>"
  apply auto apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
  apply(rule disjI1)
  apply(subgoal_tac "(V,V\<lparr>lsizes := (lsizes V)(t := lsizes V t @ [ALIGN4 (lsizes V t ! (i V t - Suc NULL) div 4)])\<rparr>)\<in>lvars_nochange1_4all")
  using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
done

lemma mp_alloc_stm1_lm1: "mp_alloc_precond1_6_10 t p sz timeout \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V}
         \<subseteq> \<lbrace>\<acute>(lsizes_update (\<lambda>_. \<acute>lsizes(t := \<acute>lsizes t @ [ALIGN4 (\<acute>lsizes t ! (\<acute>i t - Suc NULL) div 4)])))
             \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter>
                mp_alloc_precond1_6_2 t p sz timeout \<alpha>\<rbrace>"
  apply clarify 
  apply(rule IntI) using mp_alloc_stm1_lm0 apply blast
  apply(rule IntI) prefer 2 apply clarsimp
  apply(subgoal_tac "lsizes (V\<lparr>lsizes := (lsizes V)(t := lsizes V t @ [ALIGN4 (lsizes V t ! (i V t - Suc NULL) div 4)])\<rparr>) t
                        = lsizes V t @ [ALIGN4 (lsizes V t ! (i V t - Suc NULL) div 4)]")
    prefer 2 apply auto[1]
    apply(simp add: subst[where s="lsizes (V\<lparr>lsizes := (lsizes V)(t := lsizes V t @ [ALIGN4 (lsizes V t ! (i V t - Suc NULL) div 4)])\<rparr>) t"
                      and t="lsizes V t @ [ALIGN4 (lsizes V t ! (i V t - Suc NULL) div 4)]"])
    
    apply(rule conjI) apply clarify
      apply(case_tac "ii < length (lsizes V t)") apply (metis nth_append) 
      apply(case_tac "ii = length (lsizes V t)") 
        apply(subgoal_tac "(lsizes V t @ [ALIGN4 (ALIGN4 (max_sz (mem_pool_info V p)) div 4 ^ (i V t - Suc NULL) div 4)]) ! ii 
                            = ALIGN4 (ALIGN4 (max_sz (mem_pool_info V p)) div 4 ^ (i V t - Suc NULL) div 4)")
        prefer 2 apply (meson nth_append_length) 
        apply(subgoal_tac "ALIGN4 (max_sz (mem_pool_info V p)) div 4 ^ (i V t - Suc NULL) div 4 
                          = ALIGN4 (max_sz (mem_pool_info V p)) div 4 ^ ii")
          prefer 2 apply (metis Divides.div_mult2_eq One_nat_def power_minus_mult zero_le_numeral) 
          apply(subgoal_tac "(ALIGN4 (max_sz (mem_pool_info V p)) div 4 ^ ii) mod 4 = 0")
            prefer 2 apply(subgoal_tac "\<exists>n>0. max_sz (mem_pool_info V p) = (4 * n) * (4 ^ n_levels (mem_pool_info V p))")
              prefer 2 apply(simp add:inv_def inv_mempool_info_def) apply metis
            apply (metis (no_types, lifting) inv_maxsz_align4 less_imp_le_nat 
                        m_mod_div mod_mult_self1_is_0 mult.assoc pow_mod_0)
            apply (metis align40)
          apply linarith
      apply (simp add: le_nat_iff nth_append)
      
  apply(rule IntI) prefer 2 apply clarify apply auto[1]
  apply(rule IntI) prefer 2 apply clarify apply auto[1]
  apply(rule IntI) prefer 2 apply clarify apply auto[1]
  apply(rule IntI) apply simp apply simp_inv apply metis
  apply simp 
done

lemma mp_alloc_stm1_lm:
   "\<Gamma> \<turnstile>\<^sub>I Some (IF \<acute>i t > 0 THEN
          (t \<^enum> \<acute>lsizes := \<acute>lsizes(t := \<acute>lsizes t @ [ALIGN4 (\<acute>lsizes t ! (\<acute>i t - 1) div 4)]))
        FI) sat\<^sub>p [mp_alloc_precond1_6_1 t p sz timeout \<alpha>, Mem_pool_alloc_rely t, 
                  Mem_pool_alloc_guar t, mp_alloc_precond1_6_2 t p sz timeout \<alpha>]"
  apply(rule Cond)
  using mp_alloc_precond1_6_1_stb apply simp
  
  apply(unfold stm_def)
  apply(rule Await) 
    using mp_alloc_precond1_6_10_stb[of t p timeout sz \<alpha>] apply fast
    using mp_alloc_precond1_6_2_stb apply simp
    apply(rule allI)
    apply(rule Basic)  
      apply(case_tac "mp_alloc_precond1_6_10 t p sz timeout \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
      apply auto[1]
      using mp_alloc_stm1_lm1[of t p timeout sz \<alpha>] apply auto[1]
      apply simp using stable_id2 apply auto[1] 
      using stable_id2 apply auto[1]
    
    apply(unfold Skip_def)
    apply(rule Basic) apply clarify 
      apply simp
      apply(simp add:Mem_pool_alloc_guar_def) apply auto[1]
      using mp_alloc_precond1_6_11_stb[of t p timeout sz \<alpha>] apply fast
      using mp_alloc_precond1_6_2_stb apply fast
  apply(simp add:Mem_pool_alloc_guar_def)
done

subsection\<open>stm2\<close>

lemma mp_alloc_stm2_lm2_1:
  "cur V = Some t \<Longrightarrow> inv V \<Longrightarrow>  V\<lparr>alloc_lsize_r := (alloc_lsize_r V)(t := True)\<rparr> \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace>"
  apply auto apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
  apply(rule disjI1)
  apply(subgoal_tac "(V,V\<lparr>alloc_lsize_r := (alloc_lsize_r V)(t := True)\<rparr>)\<in>lvars_nochange1_4all")
  using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
done

lemma mp_alloc_stm2_lm2:
  "mp_alloc_precond1_6_20 t p sz timeout \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V}
         \<subseteq> \<lbrace>\<acute>(alloc_lsize_r_update (\<lambda>_. \<acute>alloc_lsize_r(t := True)))
             \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_lsizestm_loopinv t p sz timeout 0 \<rbrace>"
  apply clarify 
  apply(rule IntI)
    using mp_alloc_stm2_lm2_1 apply simp
  apply(rule IntI) prefer 2 
    apply(case_tac "i V t = 0") apply(simp add:inv_def inv_mempool_info_def) apply simp
  apply(rule IntI) prefer 2 apply auto[1]
  apply(rule IntI) prefer 2 apply simp
  apply(rule IntI) prefer 2 apply(simp add:alloc_memblk_valid_def) 
  apply simp apply(subgoal_tac "(V,V\<lparr>alloc_lsize_r := (alloc_lsize_r V)(t := True)\<rparr>)\<in>lvars_nochange1_4all")
  using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
done

lemma mp_alloc_stm2_lm4_1:
  "cur V = Some t \<Longrightarrow> inv V \<Longrightarrow> V\<lparr>alloc_l := (alloc_l V)(t := int (i V t))\<rparr> \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace>"
  apply auto apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
  apply(rule disjI1)
  apply(subgoal_tac "(V,V\<lparr>alloc_l := (alloc_l V)(t := int (i V t))\<rparr>)\<in>lvars_nochange1_4all")
  using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
done

lemma mp_alloc_stm2_lm4:
  "mp_alloc_precond1_6_21 t p sz timeout \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V}
         \<subseteq> \<lbrace>\<acute>(alloc_l_update (\<lambda>_. \<acute>alloc_l(t := int (\<acute>i t))))
             \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter>
                mp_alloc_precond1_6_21_1 t p sz timeout \<alpha>\<rbrace>"
  apply clarify 
  apply(rule IntI)
    using mp_alloc_stm2_lm4_1 apply simp
  apply(rule IntI) prefer 2 
    apply(case_tac "i V t = 0") apply simp apply simp 
  apply(rule IntI) prefer 2 apply simp
  apply(rule IntI) prefer 2 apply simp
  apply(rule IntI) prefer 2 apply(simp add:alloc_memblk_valid_def)
  apply simp
  (*apply(rule conjI)*) apply(subgoal_tac "(V,V\<lparr>alloc_l := (alloc_l V)(t := int (i V t))\<rparr>)\<in>lvars_nochange1_4all")
    using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
  (*apply(simp add:alloc_memblk_valid_def)*)
done

lemma mp_alloc_stm2_lm5_1_1:
  "cur V = Some t \<Longrightarrow> inv V \<Longrightarrow>  V\<lparr>free_l := (free_l V)(t := int (i V t))\<rparr> \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace>"
  apply auto apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
  apply(rule disjI1)
  apply(subgoal_tac "(V,V\<lparr>free_l := (free_l V)(t := int (i V t))\<rparr>)\<in>lvars_nochange1_4all")
  using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
done

lemma mp_alloc_stm2_lm5_1:
  "mp_alloc_precond1_6_21_1 t p sz timeout \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V}
         \<subseteq> \<lbrace>\<acute>(free_l_update (\<lambda>_. \<acute>free_l(t := int (\<acute>i t))))
             \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter>
                mp_alloc_precond1_6_21_2 t p sz timeout \<alpha>\<rbrace>"
  apply clarify 
  apply(rule IntI)
    using mp_alloc_stm2_lm5_1_1 apply simp
  apply(rule IntI) prefer 2 
    apply(case_tac "i V t = 0") apply simp apply simp 
  apply(rule IntI) prefer 2 apply simp
  apply(rule IntI) prefer 2 apply simp
  apply(rule IntI) prefer 2 apply(simp add:alloc_memblk_valid_def)
  apply simp
  (*apply(rule conjI)*) apply(subgoal_tac "(V,V\<lparr>free_l := (free_l V)(t := int (i V t))\<rparr>)\<in>lvars_nochange1_4all")
    using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
  (*apply(simp add:alloc_memblk_valid_def)*)
done

lemma mp_alloc_stm2_lm5:
  "\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> \<acute>free_l := \<acute>free_l (t := int (\<acute>i t))) 
    sat\<^sub>p [mp_alloc_precond1_6_21_1 t p sz timeout \<alpha>, Mem_pool_alloc_rely t, 
          Mem_pool_alloc_guar t, mp_alloc_precond1_6_21_2 t p sz timeout \<alpha>]"
  apply(unfold stm_def)
  apply(rule Await) 
    using mp_alloc_precond1_6_21_1_stb apply simp
    using mp_alloc_precond1_6_21_2_stb apply simp
    apply(rule allI)
    apply(rule Basic) 
      apply(case_tac "mp_alloc_precond1_6_21_1 t p sz timeout \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] using mp_alloc_stm2_lm5_1[of t p timeout sz \<alpha>] apply auto[1]
      apply simp using stable_id2 apply auto[1] 
      using stable_id2 apply auto[1]
done

lemma mp_alloc_stm2_lm6:
  "\<Gamma> \<turnstile>\<^sub>I Some SKIP sat\<^sub>p [mp_alloc_precond1_6_21_1 t p sz timeout \<alpha>, Mem_pool_alloc_rely t, 
                  Mem_pool_alloc_guar t, mp_alloc_precond1_6_21_2 t p sz timeout \<alpha>]"
  apply(unfold Skip_def)
  apply(rule Basic)
    apply clarify apply(rule IntI) apply(rule IntI) apply(rule IntI) apply(rule IntI) apply(rule IntI) (*apply(rule IntI)*)
    apply simp+ apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def) apply auto[1]
    using mp_alloc_precond1_6_21_1_stb apply simp
    using mp_alloc_precond1_6_21_2_stb apply simp
done

lemma mp_alloc_stm2_lm7_1:
  "cur V = Some t \<Longrightarrow> inv V \<Longrightarrow> V\<lparr>i := (i V)(t := (i V t) + 1)\<rparr> \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace>"
  apply auto apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
  apply(rule disjI1)
  apply(subgoal_tac "(V,V\<lparr>i := (i V)(t := (i V t) + 1)\<rparr>)\<in>lvars_nochange1_4all")
  using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
done

lemma mp_alloc_stm2_lm7:
  "mp_alloc_precond1_6_21_2 t p sz timeout \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V}
         \<subseteq> \<lbrace>\<acute>(i_update (\<lambda>_. \<acute>i(t := Suc (\<acute>i t))))
             \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter>
                mp_alloc_lsizestm_loopinv t p sz timeout (\<alpha> - 1)\<rbrace>"
  apply clarify 
  apply(rule IntI)
    using mp_alloc_stm2_lm7_1 apply simp
  apply(rule IntI) prefer 2 
    apply(case_tac "i V t = 0") apply simp 
    apply(simp add:inv_def inv_mempool_info_def)
  apply(rule IntI) apply(rule IntI) apply(rule IntI) apply(rule IntI)
    apply clarsimp apply(subgoal_tac "(V,V\<lparr>i := (i V)(t := (i V t) + 1)\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
    apply clarsimp 
    apply clarsimp 
    apply clarsimp 
    apply clarsimp 
    apply(rule conjI) apply auto[1]
    apply(rule conjI) apply clarify apply(case_tac "ii < i V t") apply auto[1]
      apply(case_tac "ii = i V t") apply simp apply simp
    apply clarsimp
done

lemma subset_un_I1[intro]: "A \<subseteq> B \<Longrightarrow> A \<subseteq> B \<union> C" by auto
lemma subset_un_I2[intro]: "A \<subseteq> C \<Longrightarrow> A \<subseteq> B \<union> C" by auto

lemma mp_alloc_stm2_lm8:
  "P \<subseteq> \<lbrace>\<acute>(alloc_lsize_r_update (\<lambda>_. \<acute>alloc_lsize_r(t := True)))
             \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> B \<rbrace> \<Longrightarrow>
  P \<subseteq> \<lbrace>\<acute>(alloc_lsize_r_update (\<lambda>_. \<acute>alloc_lsize_r(t := True)))
             \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> (A \<union> B) \<rbrace>"
apply auto
done

lemma mp_alloc_stm2_lm9:
  "P \<subseteq> \<lbrace>\<acute>(i_update (\<lambda>_. \<acute>i(t := Suc (\<acute>i t))))
             \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> A\<rbrace> \<Longrightarrow>
  P \<subseteq> \<lbrace>\<acute>(i_update (\<lambda>_. \<acute>i(t := Suc (\<acute>i t))))
             \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> (A \<union> B)\<rbrace>"
by auto

lemma mp_alloc_stm2_lm:
  "\<Gamma> \<turnstile>\<^sub>I Some (IF \<acute>lsizes t ! \<acute>i t < sz THEN 
       t \<^enum> \<acute>alloc_lsize_r := \<acute>alloc_lsize_r(t := True)
     ELSE (t \<^enum> \<acute>alloc_l := \<acute>alloc_l(t := int (\<acute>i t)));;
       IF \<not> level_empty (\<acute>mem_pool_info p) (\<acute>i t) THEN 
          t \<^enum> \<acute>free_l := \<acute>free_l(t := int (\<acute>i t)) 
       FI;;
       (t \<^enum> \<acute>i := \<acute>i(t := Suc (\<acute>i t)))
     FI) sat\<^sub>p [mp_alloc_precond1_6_2 t p sz timeout \<alpha>, Mem_pool_alloc_rely t, 
              Mem_pool_alloc_guar t, mp_alloc_lsizestm_loopinv t p sz timeout (\<alpha> - 1) 
                                      \<union> mp_alloc_lsizestm_loopinv t p sz timeout 0]"
apply(rule Cond)
  using mp_alloc_precond1_6_2_stb apply simp
  
  (* (t \<^enum> \<acute>alloc_lsize_r := \<acute>alloc_lsize_r(t := True)) *)
  apply(unfold stm_def)[1]
  apply(rule Await) 
    using mp_alloc_precond1_6_20_stb apply simp
    apply(rule stable_un2)
      using mp_alloc_lsizestm_loopinv_stb apply fast
      using mp_alloc_lsizestm_loopinv_stb apply fast
    apply(rule allI)
    apply(rule Basic)  
      apply(case_tac "mp_alloc_precond1_6_20 t p sz timeout \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] 
        apply(rule mp_alloc_stm2_lm8[of _ t _ "mp_alloc_lsizestm_loopinv t p sz timeout 0" "mp_alloc_lsizestm_loopinv t p sz timeout (\<alpha> - 1)"])
        using mp_alloc_stm2_lm2[of t p timeout sz \<alpha>] apply meson
      apply simp using stable_id2 apply auto[1] 
      using stable_id2 apply auto[1]

  apply(rule Seq[where mid="mp_alloc_precond1_6_21_2 t p sz timeout \<alpha>"])
  apply(rule Seq[where mid="mp_alloc_precond1_6_21_1 t p sz timeout \<alpha>"])

  (* (t \<^enum> \<acute>alloc_l := \<acute>alloc_l(t := int (\<acute>i t)));; *)
  apply(unfold stm_def)[1]
  apply(rule Await) 
    using mp_alloc_precond1_6_21_stb apply simp
    using mp_alloc_precond1_6_21_1_stb apply simp
    apply(rule allI)
    apply(rule Basic)  
      apply(case_tac "mp_alloc_precond1_6_21 t p sz timeout \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] using mp_alloc_stm2_lm4[of t p timeout sz] apply presburger
      apply simp using stable_id2 apply fast 
      using stable_id2 apply fast
  
  (* IF \<not> level_empty (\<acute>mem_pool_info p) (\<acute>i t) THEN
        (t \<^enum> \<acute>free_l := \<acute>free_l(t := int (\<acute>i t)))
      FI;;*)
  apply(rule Cond)
    using mp_alloc_precond1_6_21_1_stb apply simp 
    (*********************************************** 
    here, since ``level_empty (\<acute>mem_pool_info p) (\<acute>i t)'' is not stable on rely, we relax the precondition.
    actually, remove the ``level_empty (\<acute>mem_pool_info p) (\<acute>i t)'' from the precondition. 
    ************************************************)
    using Conseq[where pre="mp_alloc_precond1_6_21_1 t p sz timeout \<alpha> \<inter> \<lbrace>\<not> level_empty (\<acute>mem_pool_info p) (\<acute>i t)\<rbrace>"
      and pre'="mp_alloc_precond1_6_21_1 t p sz timeout \<alpha>" and rely="Mem_pool_alloc_rely t" 
      and rely'="Mem_pool_alloc_rely t" and guar="Mem_pool_alloc_guar t" and guar'="Mem_pool_alloc_guar t"
      and post="mp_alloc_precond1_6_21_2 t p sz timeout \<alpha>" and post'="mp_alloc_precond1_6_21_2 t p sz timeout \<alpha>"
      and P="Some (t \<^enum> \<acute>free_l := \<acute>free_l (t := int (\<acute>i t)))"]
     mp_alloc_stm2_lm5[of t p timeout sz] apply fast
    using Conseq[where pre="mp_alloc_precond1_6_21_1 t p sz timeout \<alpha> \<inter> - \<lbrace>\<not> level_empty (\<acute>mem_pool_info p) (\<acute>i t)\<rbrace>"
      and pre'="mp_alloc_precond1_6_21_1 t p sz timeout \<alpha>" and rely="Mem_pool_alloc_rely t" 
      and rely'="Mem_pool_alloc_rely t" and guar="Mem_pool_alloc_guar t" and guar'="Mem_pool_alloc_guar t"
      and post="mp_alloc_precond1_6_21_2 t p sz timeout \<alpha>" and post'="mp_alloc_precond1_6_21_2 t p sz timeout \<alpha>"
      and P="Some SKIP"]
      mp_alloc_stm2_lm6[of t p timeout sz] apply fast
    apply(simp add:Mem_pool_alloc_guar_def)

  (* (t \<^enum> \<acute>i := \<acute>i(t := \<acute>i t + 1)) *)
  apply(unfold stm_def)[1]
  apply(rule Await) 
    using mp_alloc_precond1_6_21_2_stb apply simp
    apply(rule stable_un2)
      using mp_alloc_lsizestm_loopinv_stb apply fast
      using mp_alloc_lsizestm_loopinv_stb apply fast
    apply(rule allI)
    apply(rule Basic)  
      apply(case_tac "mp_alloc_precond1_6_21_2 t p sz timeout \<alpha> \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] 
        apply(rule mp_alloc_stm2_lm9[of _ t _ "mp_alloc_lsizestm_loopinv t p sz timeout (\<alpha> - 1)" "mp_alloc_lsizestm_loopinv t p sz timeout 0"])
        using mp_alloc_stm2_lm7[of t p timeout sz \<alpha>] apply meson
      apply simp using stable_id2 apply fast 
      using stable_id2 apply fast

  apply(simp add:Mem_pool_alloc_guar_def)
done

term "\<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1 t p sz timeout"

subsection \<open>lsize while loop\<close>

abbreviation "alloc_lsize_loopbody t p sz \<equiv>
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
  FI"



lemma lsize_loop_body_terminate: 
"\<Gamma> \<turnstile>\<^sub>I Some (alloc_lsize_loopbody t p sz)
  sat\<^sub>p [mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, Mem_pool_alloc_rely t, Mem_pool_alloc_guar t, 
        mp_alloc_lsizestm_loopinv t p sz tm (\<alpha> - 1) \<union> mp_alloc_lsizestm_loopinv t p sz tm 0]"

apply(rule Seq[where mid="mp_alloc_precond1_6_2 t p sz tm \<alpha>"])
  
  (* IF \<acute>i t > 0 THEN
      (t \<^enum> \<acute>lsizes := \<acute>lsizes(t := \<acute>lsizes t @ [ALIGN4 (\<acute>lsizes t ! (\<acute>i t - 1) div 4)]))
    FI;; *)
  apply(rule subst[where s="mp_alloc_precond1_6_1 t p sz tm \<alpha>" and 
                          t="mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>"])
    using lsizeloop_inv_cond_eq_\<alpha>gt0[of t p tm sz \<alpha>] apply fast
  using mp_alloc_stm1_lm[of t p tm sz \<alpha>] apply blast      

  (* IF \<acute>lsizes t ! \<acute>i t < sz THEN *)
  using mp_alloc_stm2_lm apply simp

done

lemma lsizeloopbody_sat_invterm_imp_inv_post:
"\<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [pre, rely, guar, 
           mp_alloc_lsizestm_loopinv t p sz tm (\<alpha> - 1) \<union> mp_alloc_lsizestm_loopinv t p sz tm 0]
 \<Longrightarrow>  \<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [pre, rely, guar,mp_alloc_precond1_6 t p sz tm]"
apply(rule Conseq [of "pre" "pre"
          rely rely guar guar "mp_alloc_lsizestm_loopinv t p sz tm (\<alpha> - 1) \<union> mp_alloc_lsizestm_loopinv t p sz tm 0"
          "mp_alloc_precond1_6 t p sz tm" "Some P"])
apply fast+
done

lemma lsizeloopbody_term_imp_prepost: 
" (\<forall>\<alpha>. \<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>, rely, guar, 
        mp_alloc_lsizestm_loopinv t p sz tm (\<alpha> - 1) \<union> mp_alloc_lsizestm_loopinv t p sz tm 0])
  \<Longrightarrow> \<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [mp_alloc_precond1_6 t p sz tm \<inter> mp_alloc_lsizestm_loopcond t p, 
                rely, guar, mp_alloc_precond1_6 t p sz tm]"

apply(rule subst[where s="\<forall>v. v\<in>mp_alloc_precond1_6 t p sz tm \<inter> mp_alloc_lsizestm_loopcond t p \<longrightarrow> 
      \<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [{v}, rely, guar, mp_alloc_precond1_6 t p sz tm]" and 
      t="\<Gamma> \<turnstile>\<^sub>I Some P sat\<^sub>p [mp_alloc_precond1_6 t p sz tm \<inter> mp_alloc_lsizestm_loopcond t p, 
                rely, guar, mp_alloc_precond1_6 t p sz tm]"])
  using allpre_eq_pre[of "mp_alloc_precond1_6 t p sz tm \<inter> mp_alloc_lsizestm_loopcond t p"
                          "Some P" rely guar "mp_alloc_precond1_6 t p sz tm"]
    apply meson

apply(rule allI) apply(rule impI)
apply(subgoal_tac "\<exists>\<alpha>. v \<in> mp_alloc_lsizestm_loopinv t p sz tm \<alpha> \<inter> \<lbrace>\<alpha> > 0\<rbrace>")
  prefer 2 using lsizestm_pre_loopcond_imp_loopinv_\<alpha>gt0[of _ t p tm sz] apply meson

apply(erule exE) 
using sat_pre_imp_allinpre[of "Some P" _ rely guar "mp_alloc_precond1_6 t p sz tm"]
      lsizeloopbody_sat_invterm_imp_inv_post[of P _ rely guar t p tm sz] apply meson
done

lemma lsize_loop_body_satprepost: 
"\<Gamma> \<turnstile>\<^sub>I Some (alloc_lsize_loopbody t p sz)
  sat\<^sub>p [mp_alloc_precond1_6 t p sz timeout \<inter> mp_alloc_lsizestm_loopcond t p, 
        Mem_pool_alloc_rely t, Mem_pool_alloc_guar t, mp_alloc_precond1_6 t p sz timeout]"
using lsizeloopbody_term_imp_prepost[of "alloc_lsize_loopbody t p sz" t p timeout sz
        "Mem_pool_alloc_rely t" "Mem_pool_alloc_guar t"]
      lsize_loop_body_terminate[of t sz p timeout] apply fast
done


lemma lsize_loop_stm:
"\<Gamma> \<turnstile>\<^sub>I Some (WHILE \<acute>i t < n_levels (\<acute>mem_pool_info p) \<and> \<not> \<acute>alloc_lsize_r t DO
     alloc_lsize_loopbody t p sz
   OD) sat\<^sub>p [mp_alloc_precond1_6 t p sz timeout, Mem_pool_alloc_rely t, 
              Mem_pool_alloc_guar t, mp_alloc_precond1_7 t p sz timeout]"
apply(rule While)
  using mp_alloc_precond1_6_stb apply simp
  apply(rule Int_greatest) apply(rule Int_greatest) apply(rule Int_greatest) apply(rule Int_greatest)
  apply(rule Int_greatest) (*apply(rule Int_greatest) *)
  apply force+
  using mp_alloc_precond1_7_stb apply simp
  
  using lsize_loop_body_satprepost[of t sz p timeout] apply fast
    
  apply(simp add:Mem_pool_alloc_guar_def)
done

subsection\<open>stm3\<close>

lemma mp_alloc_stm3_lm3_1: "ii < n_levels mp \<Longrightarrow>
    length (levels mp) = n_levels mp \<Longrightarrow>
    free_list (levels mp ! ii) = [] \<Longrightarrow>
    rmhead_free_list mp ii = mp"
  apply(simp add:rmhead_free_list_def)
  by (metis Mem_pool.surjective Mem_pool.update_convs(5) Mem_pool_lvl.surjective 
      Mem_pool_lvl.update_convs(2) list_update_id)

lemma mp_alloc_stm3_lm3_2:
  "head_free_list mp ii = NULL \<Longrightarrow>
    ii < n_levels mp \<Longrightarrow>
    NULL < buf mp \<Longrightarrow>
    \<forall>i<n_levels mp.
       \<forall>j<length (free_list (levels mp ! i)).
          buf mp \<le> free_list (levels mp ! i) ! j \<Longrightarrow>
    length (levels mp) = n_levels mp \<Longrightarrow>
    free_list (levels mp ! ii) \<noteq> [] \<Longrightarrow>
    False"
  apply(simp add:head_free_list_def)
  apply(subgoal_tac "hd (free_list (levels mp ! ii)) \<noteq> NULL")
    apply simp
  using hd_conv_nth by force


lemma mp_alloc_stm3_lm3:
  "Va \<in> mp_alloc_precond1_70_2_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
    (if level_empty (mem_pool_info Va p) (nat (free_l Va t)) then 
       {V. V = Va\<lparr>blk:=(blk Va)(t:=NULL)\<rparr> \<and> level_empty (mem_pool_info Va p) (nat (free_l Va t))}
     else
       {V. V = Va\<lparr>blk:=(blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
        mem_pool_info := (mem_pool_info Va)(p:=rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr>
         \<and> \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))}) \<inter>
    - \<lbrace>\<acute>blk t \<noteq> NULL\<rbrace>
    \<subseteq> \<lbrace>\<acute>id \<in> \<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1 t p sz timeout\<rbrace>"
  apply clarsimp apply meson 

  apply(unfold Mem_pool_alloc_guar_def)[1] apply(rule UnI1) apply simp
  apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
  apply(rule conjI) 
    apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
    apply(simp add:lvars_nochange_def)

  apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)

  apply clarsimp
  apply(subgoal_tac "nat (free_l Va t) \<ge> 0 \<and> nat (free_l Va t) < n_levels (mem_pool_info Va p)")
  prefer 2 apply linarith
  apply(subgoal_tac "buf (mem_pool_info Va p) > 0") 
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) apply meson 
  apply(subgoal_tac "\<forall>i<length (levels (mem_pool_info Va p)). 
        \<forall>j<length (free_list (levels (mem_pool_info Va p) ! i)). 
            buf (mem_pool_info Va p) \<le> (free_list (levels (mem_pool_info Va p) ! i)) ! j")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def Let_def) 
    apply clarify apply (metis Suc_leI lessI not_le trans_le_add1)
  apply(subgoal_tac "length (levels (mem_pool_info Va p)) = n_levels (mem_pool_info Va p)")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) apply metis 
  apply(subgoal_tac "\<forall>j<length (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t))).
          buf (mem_pool_info Va p) \<le> free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! j")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) 
  apply(rule conjI) 
    apply(unfold Mem_pool_alloc_guar_def)[1] apply(rule UnI1) apply clarsimp
    apply(rule conjI) 
      apply(simp add:gvars_conf_stable_def gvars_conf_def rmhead_free_list_def) apply clarsimp 
      apply(case_tac "nat (free_l Va t) \<noteq> i") apply simp apply simp
    apply(rule conjI) 
      apply(case_tac "free_list ((levels (mem_pool_info Va p)) ! (nat (free_l Va t))) = []")
        apply(subgoal_tac "rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)) = mem_pool_info Va p")
        apply simp apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
          using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        using mp_alloc_stm3_lm3_1[of "nat (free_l Va t)" "mem_pool_info Va p"] apply meson
        using mp_alloc_stm3_lm3_2[of "mem_pool_info Va p" "nat (free_l Va t)"] apply meson
  apply(simp add:lvars_nochange_def)
  apply(rule conjI)
    apply(case_tac "free_list ((levels (mem_pool_info Va p)) ! (nat (free_l Va t))) = []")
      apply(subgoal_tac "rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)) = mem_pool_info Va p")
      apply simp apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
      using mp_alloc_stm3_lm3_1[of "nat (free_l Va t)" "mem_pool_info Va p"] apply meson
      using mp_alloc_stm3_lm3_2[of "mem_pool_info Va p" "nat (free_l Va t)"] apply metis
  apply(rule conjI) apply(simp add:rmhead_free_list_def)
  apply(rule conjI) apply(simp add:rmhead_free_list_def)
  apply(rule conjI) apply(simp add:rmhead_free_list_def) apply(simp add:rmhead_free_list_def)




  apply(unfold Mem_pool_alloc_guar_def)[1] apply(rule UnI1) apply simp
  apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
  apply(rule conjI) 
    apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
    apply(simp add:lvars_nochange_def)

  apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)

  apply clarsimp
  apply(subgoal_tac "nat (free_l Va t) \<ge> 0 \<and> nat (free_l Va t) < n_levels (mem_pool_info Va p)")
  prefer 2 apply linarith
  apply(subgoal_tac "buf (mem_pool_info Va p) > 0") 
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) apply meson 
  apply(subgoal_tac "\<forall>i<length (levels (mem_pool_info Va p)). 
        \<forall>j<length (free_list (levels (mem_pool_info Va p) ! i)). 
            buf (mem_pool_info Va p) \<le> (free_list (levels (mem_pool_info Va p) ! i)) ! j")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def Let_def) 
    apply clarify apply (metis Suc_leI lessI not_less trans_le_add1)
  apply(subgoal_tac "length (levels (mem_pool_info Va p)) = n_levels (mem_pool_info Va p)")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) apply metis 
  apply(subgoal_tac "\<forall>j<length (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t))).
          buf (mem_pool_info Va p) \<le> free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! j")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) 
  apply(rule conjI) 
    apply(unfold Mem_pool_alloc_guar_def)[1] apply(rule UnI1) apply clarsimp
    apply(rule conjI) 
      apply(simp add:gvars_conf_stable_def gvars_conf_def rmhead_free_list_def) apply clarsimp 
      apply(case_tac "nat (free_l Va t) \<noteq> i") apply simp apply simp
    apply(rule conjI) 
      apply(case_tac "free_list ((levels (mem_pool_info Va p)) ! (nat (free_l Va t))) = []")
        apply(subgoal_tac "rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)) = mem_pool_info Va p")
        apply simp apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
          using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        using mp_alloc_stm3_lm3_1[of "nat (free_l Va t)" "mem_pool_info Va p"] apply meson
        using mp_alloc_stm3_lm3_2[of "mem_pool_info Va p" "nat (free_l Va t)"] apply meson
  apply(simp add:lvars_nochange_def)
  apply(rule conjI)
    apply(case_tac "free_list ((levels (mem_pool_info Va p)) ! (nat (free_l Va t))) = []")
      apply(subgoal_tac "rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)) = mem_pool_info Va p")
      apply simp apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
      using mp_alloc_stm3_lm3_1[of "nat (free_l Va t)" "mem_pool_info Va p"] apply meson
      using mp_alloc_stm3_lm3_2[of "mem_pool_info Va p" "nat (free_l Va t)"] apply metis
  apply(rule conjI) apply(simp add:rmhead_free_list_def)
  apply(rule conjI) apply(simp add:rmhead_free_list_def)
  apply(rule conjI) apply(simp add:rmhead_free_list_def) apply(simp add:rmhead_free_list_def)




  apply(unfold Mem_pool_alloc_guar_def)[1] apply(rule UnI1) apply simp
  apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
  apply(rule conjI) 
    apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
    apply(simp add:lvars_nochange_def)

  apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)

  apply clarsimp
  apply(subgoal_tac "nat (free_l Va t) \<ge> 0 \<and> nat (free_l Va t) < n_levels (mem_pool_info Va p)")
  prefer 2 apply linarith
  apply(subgoal_tac "buf (mem_pool_info Va p) > 0") 
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) apply meson 
  apply(subgoal_tac "\<forall>i<length (levels (mem_pool_info Va p)). 
        \<forall>j<length (free_list (levels (mem_pool_info Va p) ! i)). 
            buf (mem_pool_info Va p) \<le> (free_list (levels (mem_pool_info Va p) ! i)) ! j")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def Let_def) 
    apply clarify apply (metis Suc_leI lessI not_less trans_le_add1)
  apply(subgoal_tac "length (levels (mem_pool_info Va p)) = n_levels (mem_pool_info Va p)")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) apply metis 
  apply(subgoal_tac "\<forall>j<length (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t))).
          buf (mem_pool_info Va p) \<le> free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! j")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) 
  apply(rule conjI) 
    apply(unfold Mem_pool_alloc_guar_def)[1] apply(rule UnI1) apply clarsimp
    apply(rule conjI) 
      apply(simp add:gvars_conf_stable_def gvars_conf_def rmhead_free_list_def) apply clarsimp 
      apply(case_tac "nat (free_l Va t) \<noteq> i") apply simp apply simp
    apply(rule conjI) 
      apply(case_tac "free_list ((levels (mem_pool_info Va p)) ! (nat (free_l Va t))) = []")
        apply(subgoal_tac "rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)) = mem_pool_info Va p")
        apply simp apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
          using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        using mp_alloc_stm3_lm3_1[of "nat (free_l Va t)" "mem_pool_info Va p"] apply meson
        using mp_alloc_stm3_lm3_2[of "mem_pool_info Va p" "nat (free_l Va t)"] apply meson
  apply(simp add:lvars_nochange_def)
  apply(rule conjI)
    apply(case_tac "free_list ((levels (mem_pool_info Va p)) ! (nat (free_l Va t))) = []")
      apply(subgoal_tac "rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)) = mem_pool_info Va p")
      apply simp apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
      using mp_alloc_stm3_lm3_1[of "nat (free_l Va t)" "mem_pool_info Va p"] apply meson
      using mp_alloc_stm3_lm3_2[of "mem_pool_info Va p" "nat (free_l Va t)"] apply metis
  apply(rule conjI) apply(simp add:rmhead_free_list_def)
  apply(rule conjI) apply(simp add:rmhead_free_list_def)
  apply(simp add:rmhead_free_list_def) 





  apply(unfold Mem_pool_alloc_guar_def)[1] apply(rule UnI1) apply simp
  apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
  apply(rule conjI) 
    apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
    apply(simp add:lvars_nochange_def)

  apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
      using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)

  apply clarsimp
  apply(subgoal_tac "nat (free_l Va t) \<ge> 0 \<and> nat (free_l Va t) < n_levels (mem_pool_info Va p)")
  prefer 2 apply linarith
  apply(subgoal_tac "buf (mem_pool_info Va p) > 0") 
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) apply meson 
  apply(subgoal_tac "\<forall>i<length (levels (mem_pool_info Va p)). 
        \<forall>j<length (free_list (levels (mem_pool_info Va p) ! i)). 
            buf (mem_pool_info Va p) \<le> (free_list (levels (mem_pool_info Va p) ! i)) ! j")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def Let_def) 
    apply clarify apply (metis Suc_leI lessI not_less trans_le_add1)
  apply(subgoal_tac "length (levels (mem_pool_info Va p)) = n_levels (mem_pool_info Va p)")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) apply metis 
  apply(subgoal_tac "\<forall>j<length (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t))).
          buf (mem_pool_info Va p) \<le> free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! j")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def inv_bitmap_freelist_def) 
  apply(rule conjI) 
    apply(unfold Mem_pool_alloc_guar_def)[1] apply(rule UnI1) apply clarsimp
    apply(rule conjI) 
      apply(simp add:gvars_conf_stable_def gvars_conf_def rmhead_free_list_def) apply clarsimp 
      apply(case_tac "nat (free_l Va t) \<noteq> i") apply simp apply simp
    apply(rule conjI) 
      apply(case_tac "free_list ((levels (mem_pool_info Va p)) ! (nat (free_l Va t))) = []")
        apply(subgoal_tac "rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)) = mem_pool_info Va p")
        apply simp apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
          using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        using mp_alloc_stm3_lm3_1[of "nat (free_l Va t)" "mem_pool_info Va p"] apply meson
        using mp_alloc_stm3_lm3_2[of "mem_pool_info Va p" "nat (free_l Va t)"] apply meson
  apply(simp add:lvars_nochange_def)
  apply(rule conjI)
    apply(case_tac "free_list ((levels (mem_pool_info Va p)) ! (nat (free_l Va t))) = []")
      apply(subgoal_tac "rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)) = mem_pool_info Va p")
      apply simp apply(subgoal_tac "(Va,Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
      using mp_alloc_stm3_lm3_1[of "nat (free_l Va t)" "mem_pool_info Va p"] apply meson
      using mp_alloc_stm3_lm3_2[of "mem_pool_info Va p" "nat (free_l Va t)"] apply metis
  apply(rule conjI) apply(simp add:rmhead_free_list_def)
  apply(rule conjI) apply(simp add:rmhead_free_list_def) apply(simp add:rmhead_free_list_def)

done
(*
lemma mp_alloc_stm3_lm2_1:
  "ii < length (levels mp) \<Longrightarrow>
    length (bits (levels mp ! ii)) =
    length (bits (levels mp [ii := (levels mp [ii := (levels mp ! ii) \<lparr>free_list := fl\<rparr>] ! ii)
                     \<lparr>bits := bits (levels mp [ii := (levels mp ! ii) \<lparr>free_list := fl\<rparr>] ! ii)
                        [jj := ALLOCATING]\<rparr>] ! ii))"
by simp*)

lemma mp_alloc_stm3_lm2_1:
  "length (bits (levels mp ! ii)) =
    length (bits (levels mp [ii := (levels mp [ii := (levels mp ! ii) \<lparr>free_list := fl\<rparr>] ! ii)
                     \<lparr>bits := bits (levels mp [ii := (levels mp ! ii) \<lparr>free_list := fl\<rparr>] ! ii)
                        [jj := ALLOCATING]\<rparr>] ! ii))"
apply(case_tac "ii < length (levels mp)")
  apply simp
  apply auto
done

(*
lemma mp_alloc_stm3_lm2_2:
  "ii < length (levels mp) \<Longrightarrow>
    length (bits (levels mp ! ii)) =
    length (bits (levels mp [ii := (levels mp ! ii) \<lparr>free_list := fl, bits := bits (levels mp ! ii) [jj := ALLOCATING]\<rparr>] ! ii))"
by simp*)

lemma mp_alloc_stm3_lm2_2:
  "length (bits (levels mp ! ii)) =
    length (bits (levels mp [ii := (levels mp ! ii) \<lparr>free_list := fl, bits := bits (levels mp ! ii) [jj := ALLOCATING]\<rparr>] ! ii))"
  apply(case_tac "ii < length (levels mp)") 
    apply simp apply auto
done

lemma mp_alloc_stm3_body_meminfo:
  "pa \<noteq> p \<Longrightarrow>
    set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
              (nat (free_l Va t))
              (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
              pa = (mem_pool_info Va) pa"
  by(simp add: set_bit_def)


lemma mp_alloc_stm3_body_minf_buf:
  "buf (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                 (nat (free_l Va t))
                 (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                 p) = buf (mem_pool_info Va p)"
  by (simp add: set_bit_def rmhead_free_list_def) 

lemma mp_alloc_stm3_body_minf_maxsz:
  "max_sz (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                 (nat (free_l Va t))
                 (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                 p) = max_sz (mem_pool_info Va p)"
  by (simp add: set_bit_def rmhead_free_list_def) 

lemma mp_alloc_stm3_body_minf_nmax:
  "n_max (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                 (nat (free_l Va t))
                 (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                 p) = n_max (mem_pool_info Va p)"
  by (simp add: set_bit_def rmhead_free_list_def) 

lemma mp_alloc_stm3_body_minf_nlvls:
  "n_levels (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                 (nat (free_l Va t))
                 (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                 p) = n_levels (mem_pool_info Va p)"
  by (simp add: set_bit_def rmhead_free_list_def) 

lemma mp_alloc_stm3_body_len_lvls:
  "length (levels (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
         (nat (free_l Va t))
         (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
           (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
         p)) = length (levels (mem_pool_info Va p))"
  by(simp add: set_bit_def rmhead_free_list_def) 

lemma mp_alloc_stm3_body_len_bits:
  "length (bits (levels (set_bit_allocating
             ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
             (nat (free_l Va t))
             (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
               (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
             p) !
    ii)) = length (bits ((levels (mem_pool_info Va p))!ii))"
  apply(simp add: set_bit_def rmhead_free_list_def block_num_def head_free_list_def)
  by (smt Mem_pool_lvl.select_convs(1) Mem_pool_lvl.surjective Mem_pool_lvl.update_convs(1) 
      Mem_pool_lvl.update_convs(2) list_update_beyond list_updt_samelen not_less nth_list_update_eq nth_list_update_neq)

lemma mp_alloc_stm3_body_frlst_otherlvl: 
"ii \<noteq> nat (free_l Va t) \<Longrightarrow>
  free_list (levels (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                          (nat (free_l Va t))
                          (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                            (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                            (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                          p) ! ii) = free_list (levels (mem_pool_info Va p) ! ii)"
by(simp add: set_bit_def rmhead_free_list_def block_num_def head_free_list_def)

lemma mp_alloc_stm3_body_frlst_samelvl: 
"ii < length (levels (mem_pool_info Va p)) \<Longrightarrow> ii = nat (free_l Va t) \<Longrightarrow>
  free_list (levels (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                          (nat (free_l Va t))
                          (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                            (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                            (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                          p) ! ii) = tl (free_list (levels (mem_pool_info Va p) ! ii))"
by(simp add: set_bit_def rmhead_free_list_def block_num_def head_free_list_def)

lemma mp_alloc_stm3_lm2_inv_1_1: "(jj::nat) \<noteq> (a - b) div c \<Longrightarrow>
    (a - b) mod c = 0 \<Longrightarrow>
    c \<noteq> 0 \<Longrightarrow>
    b + jj * c \<noteq> a" by auto


lemma mp_alloc_stm3_lm2_inv_1_2:
"\<exists>n>0. (a::nat) = 4 * n * 4 ^ b \<Longrightarrow>
    ii < b \<Longrightarrow> 0 < a div 4 ^ ii"
  by (smt div_eq_0_iff divisors_zero less_imp_le_nat m_mod_div mod_if not_gr0 pow_mod_0 power_not_zero zero_neq_numeral) 

lemma mp_alloc_stm3_lm2_inv_1:
"\<not> level_empty (mem_pool_info Va p) ii \<Longrightarrow> p \<in> mem_pools Va \<Longrightarrow>
  inv_mempool_info Va \<Longrightarrow>
   \<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii \<Longrightarrow>
   \<forall>p\<in>mem_pools Va.
      \<forall>i<length (levels (mem_pool_info Va p)).
         (\<forall>j<length (bits (levels (mem_pool_info Va p) ! i)).
             (get_bit_s Va p i j = FREE) =
             (buf (mem_pool_info Va p) + j * (max_sz (mem_pool_info Va p) div 4 ^ i)
              \<in> set (free_list (levels (mem_pool_info Va p) ! i)))) \<and>
         (\<forall>j<length (free_list (levels (mem_pool_info Va p) ! i)).
             \<exists>n<n_max (mem_pool_info Va p) * 4 ^ i.
                free_list (levels (mem_pool_info Va p) ! i) ! j =
                buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ i)) \<and>
         distinct (free_list (levels (mem_pool_info Va p) ! i)) \<Longrightarrow>
   length (lsizes Va t) \<le> length (levels (mem_pool_info Va p)) \<Longrightarrow>
   ii < length (lsizes Va t) \<Longrightarrow>
   length (bits (levels (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) ii)) p ii
                          ((head_free_list (mem_pool_info Va p) ii - buf (rmhead_free_list (mem_pool_info Va p) ii)) div
                           lsizes Va t ! ii)
                          p) !
                 ii)) =
   length (bits (levels (mem_pool_info Va p) ! ii)) \<Longrightarrow>
   jj < length (bits (levels (set_bit_allocating
                               (\<lambda>a. if a = p then rmhead_free_list (mem_pool_info Va p) ii else mem_pool_info Va a) p ii
                               ((head_free_list (mem_pool_info Va p) ii - buf (rmhead_free_list (mem_pool_info Va p) ii)) div
                                lsizes Va t ! ii)
                               p) !
                      ii)) \<Longrightarrow>
   nat (free_l Va t) = ii \<Longrightarrow>
   jj \<noteq> (head_free_list (mem_pool_info Va p) ii - buf (rmhead_free_list (mem_pool_info Va p) ii)) div lsizes Va t ! ii \<Longrightarrow>
   buf (mem_pool_info Va p) + jj * (max_sz (mem_pool_info Va p) div 4 ^ ii) \<noteq> head_free_list (mem_pool_info Va p) ii"
apply(subgoal_tac "buf (rmhead_free_list (mem_pool_info Va p) ii) = buf (mem_pool_info Va p)")
  prefer 2 apply(simp add:rmhead_free_list_def)
apply(subgoal_tac "lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii") 
  prefer 2 apply metis
apply(subgoal_tac "ALIGN4 (max_sz (mem_pool_info Va p)) = max_sz (mem_pool_info Va p)")
  prefer 2 using inv_mempool_info_maxsz_align4 apply blast 
apply(subgoal_tac "(head_free_list (mem_pool_info Va p) ii - buf (rmhead_free_list (mem_pool_info Va p) ii)) mod lsizes Va t ! ii = 0")
  prefer 2 apply(simp add:inv_mempool_info_def head_free_list_def Let_def)
  apply(subgoal_tac "\<exists>n. hd (free_list (levels (mem_pool_info Va p) ! ii)) =
                  buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ ii)")
    prefer 2 apply(simp add:level_empty_def)
    apply(subgoal_tac "\<forall>j<length (free_list (levels (mem_pool_info Va p) ! ii)).
            (\<exists>n<n_max (mem_pool_info Va p) * 4 ^ ii. free_list (levels (mem_pool_info Va p) ! ii) ! j =
                 buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ ii))") 
    prefer 2 apply (simp add: linorder_not_less)
      apply (metis (full_types, hide_lams) hd_conv_nth length_greater_0_conv)
  apply (metis (no_types, hide_lams) add_diff_cancel_left' mod_mult_self2_is_0) 
    
apply(subgoal_tac "lsizes Va t ! ii \<noteq> 0")
  prefer 2 apply(simp add:inv_mempool_info_def Let_def)
  apply(subgoal_tac "\<exists>n>0. max_sz (mem_pool_info Va p) = 4 * n * 4 ^ n_levels (mem_pool_info Va p)")
    prefer 2 apply blast 
  apply(subgoal_tac "length (levels (mem_pool_info Va p)) = n_levels (mem_pool_info Va p)")
    prefer 2 apply simp 
  using mp_alloc_stm3_lm2_inv_1_2[of "max_sz (mem_pool_info Va p)" "n_levels (mem_pool_info Va p)" ii]
  apply (metis (no_types, lifting) add_lessD1 le_eq_less_or_eq less_imp_add_positive)

using mp_alloc_stm3_lm2_inv_1_1[of jj "head_free_list (mem_pool_info Va p) ii" "buf (rmhead_free_list (mem_pool_info Va p) ii)" "lsizes Va t ! ii"]
apply auto[1]
done

lemma mp_alloc_stm3_lm2_inv_2:
  "(a::nat) + jj * b \<noteq> c \<Longrightarrow> \<exists>n. a + n * b = c \<Longrightarrow>
       (c - a) div b \<noteq> jj" by auto

lemma mp_alloc_stm3_lm2_inv_thd_waitq:
"inv_thd_waitq Va \<Longrightarrow>
inv_thd_waitq
 (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
       mem_pool_info :=
         set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
          (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
            (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
       allocating_node := allocating_node Va(t \<mapsto>
         \<lparr>pool = p, level = nat (free_l Va t),
            block = block_num
                     (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
                       (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                         (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                       p)
                     (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
            data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)"
apply(simp add:inv_thd_waitq_def) 
apply(rule conjI) apply(simp add: rmhead_free_list_def 
                          head_free_list_def set_bit_def block_num_def)
apply(rule conjI) apply(simp add: rmhead_free_list_def 
                          head_free_list_def set_bit_def block_num_def) apply metis
apply(rule conjI) apply(simp add: rmhead_free_list_def 
                          head_free_list_def set_bit_def block_num_def)
apply(simp add: rmhead_free_list_def 
           head_free_list_def set_bit_def block_num_def) apply metis
done

lemma mp_alloc_stm3_lm2_inv_aux_vars_1:
  "\<not> (pool n = p \<and> level n = nat (free_l Va t) \<and> block n =
          block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
           (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
           (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))) \<Longrightarrow>
        get_bit_s (Va\<lparr>mem_pool_info :=
                   set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                    (nat (free_l Va t))
                    (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>)
             (pool n) (level n) (block n) = get_bit_s Va (pool n) (level n) (block n)"
(*apply(unfold set_bit_allocating_def set_bit_def)*)
apply(rule subst[where t= "get_bit_s
     (Va\<lparr>mem_pool_info :=
           set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
            (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
              (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>)
     (pool n) (level n) (block n)" and s="get_bit_s
     (Va\<lparr>mem_pool_info :=
           set_bit_allocating (mem_pool_info Va) p (nat (free_l Va t))
            (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
              (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>)
     (pool n) (level n) (block n)"])
  apply(simp add:rmhead_free_list_def set_bit_def)
  apply (smt Mem_pool_lvl.select_convs(1) Mem_pool_lvl.simps(4) Mem_pool_lvl.surjective 
          Mem_pool_lvl.update_convs(2) linorder_not_less list_update_beyond nth_list_update_eq nth_list_update_neq) 
  apply(simp add:rmhead_free_list_def set_bit_def)
  apply (smt Mem_pool_lvl.select_convs(1) Mem_pool_lvl.simps(4) Mem_pool_lvl.surjective 
          Mem_pool_lvl.update_convs(2) linorder_not_less list_update_beyond nth_list_update_eq nth_list_update_neq) 
done

lemma mp_alloc_stm3_lm2_inv_aux_vars_2:
"inv_mempool_info Va \<Longrightarrow> 
    \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t)) \<Longrightarrow>
    p \<in> mem_pools Va \<Longrightarrow>
      pool n = p \<and>
       level n = nat (free_l Va t) \<and>
       block n =
       block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) \<Longrightarrow>
  get_bit_s (Va\<lparr>mem_pool_info :=
              set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
               (nat (free_l Va t))
               (block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
                 (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t)))\<rparr>)
        (pool n) (level n) (block n) =
       get_bit
        (set_bit_allocating (mem_pool_info Va) p (nat (free_l Va t))
          (block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
            (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t))))
        p (nat (free_l Va t))
        (block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
          (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t)))"
apply(rule subst[where t="p" and s="pool n"]) apply simp
apply(rule subst[where t="nat (free_l Va t)" and s="level n"]) apply simp
apply(rule subst[where t="(block_num (mem_pool_info Va (pool n)) (free_list (levels (mem_pool_info Va (pool n)) ! level n) ! NULL)
       (max_sz (mem_pool_info Va (pool n)) div 4 ^ level n))" and s="block n"])
  apply(simp add:level_empty_def block_num_def rmhead_free_list_def head_free_list_def)
  apply (metis hd_conv_nth inv_mempool_info_maxsz_align4) 
apply(rule subst[where t="get_bit_s
     (Va\<lparr>mem_pool_info :=
           set_bit_allocating ((mem_pool_info Va)(pool n := rmhead_free_list (mem_pool_info Va (pool n)) (level n))) (pool n) (level n)
            (block n)\<rparr>)
     (pool n) (level n) (block n)" and 
    s="get_bit (set_bit_allocating ((mem_pool_info Va)(pool n := rmhead_free_list (mem_pool_info Va (pool n)) (level n))) (pool n) (level n)
            (block n)) (pool n) (level n) (block n)"]) apply auto[1] 
apply(simp add:rmhead_free_list_def set_bit_def) 
apply(case_tac "level n \<ge> length (levels (mem_pool_info Va (pool n)))") 
apply auto
done

lemma mp_alloc_stm3_lm2_inv_aux_vars:
"\<not> level_empty (mem_pool_info Va p) (nat (free_l Va t)) \<Longrightarrow>
    allocating_node Va t = None \<Longrightarrow>
    freeing_node Va t = None \<Longrightarrow>
    inv_cur Va \<and> inv_thd_waitq Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va \<and> inv_bitmap Va \<and> inv_aux_vars Va \<Longrightarrow>
    p \<in> mem_pools Va \<Longrightarrow>
    ETIMEOUT \<le> timeout \<Longrightarrow>
    timeout = ETIMEOUT \<longrightarrow> tmout Va t = ETIMEOUT \<Longrightarrow>
    \<not> rf Va t \<Longrightarrow>
    \<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii \<Longrightarrow>
    length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<Longrightarrow>
    alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<Longrightarrow>
    free_l Va t \<le> alloc_l Va t \<Longrightarrow>
    \<not> free_l Va t < OK \<Longrightarrow>
    alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
    alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz \<Longrightarrow>
    length (lsizes Va t) \<le> length (levels (mem_pool_info Va p)) \<Longrightarrow>
    nat (free_l Va t) < length (lsizes Va t) \<Longrightarrow>
    inv_aux_vars
     (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
           mem_pool_info :=
             set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
              (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
           allocating_node := allocating_node Va(t \<mapsto>
             \<lparr>pool = p, level = nat (free_l Va t),
                block = block_num
                         (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                           (nat (free_l Va t))
                           (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                             (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                             (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                           p)
                         (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                         (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)"
apply(unfold inv_aux_vars_def)
apply(rule conjI)
  (* (\<forall>t n. freeing_node s t = Some n \<longrightarrow> get_bit (mem_pool_info s) (pool n) (level n) (block n) = FREEING) *)
  apply clarify
  apply(subgoal_tac "freeing_node
           (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                 mem_pool_info :=
                   set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                    (nat (free_l Va t))
                    (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
                 allocating_node := allocating_node Va(t \<mapsto>
                   \<lparr>pool = p, level = nat (free_l Va t),
                      block = block_num
                               (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))))
                                 p (nat (free_l Va t))
                                 (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                 p)
                               (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                               (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                      data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>) = freeing_node Va")
    prefer 2 apply simp
  apply(subgoal_tac "get_bit_s Va (pool n) (level n) (block n) = FREEING")
    prefer 2 apply auto[1]
  apply(case_tac "(pool n) = p \<and> (level n) = nat (free_l Va t) 
        \<and> (block n) = (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))")
    apply(subgoal_tac "get_bit_s Va p (nat (free_l Va t)) (block_num (mem_pool_info Va p)
                             ((free_list ((levels (mem_pool_info Va p)) ! (nat (free_l Va t)))) ! 0)
                             (max_sz (mem_pool_info Va p) div 4 ^ (nat (free_l Va t)))) = FREE")
      prefer 2 apply(simp add:level_empty_def) using inv_bitmap_freelist_fl_FREE apply auto[1]
    apply(subgoal_tac "block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
           (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
           (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) = (block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
             (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t)))")
      prefer 2 apply(simp add:rmhead_free_list_def head_free_list_def block_num_def level_empty_def)
        apply (metis hd_conv_nth inv_mempool_info_maxsz_align4)
    apply simp
    
    (* case: \<not> ((pool n) = p \<and> (level n) = nat (free_l Va t) 
        \<and> (block n) = (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))) *)
    apply(subgoal_tac "get_bit_s
           (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                 mem_pool_info :=
                   set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                    (nat (free_l Va t))
                    (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
                 allocating_node := allocating_node Va(t \<mapsto>
                   \<lparr>pool = p, level = nat (free_l Va t),
                      block = block_num
                               (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))))
                                 p (nat (free_l Va t))
                                 (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                 p)
                               (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                               (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                      data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)
           (pool n) (level n) (block n) = get_bit_s Va (pool n) (level n) (block n)")
      apply simp
      apply(subgoal_tac "get_bit_s
           (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                 mem_pool_info :=
                   set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                    (nat (free_l Va t))
                    (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
                 allocating_node := allocating_node Va(t \<mapsto>
                   \<lparr>pool = p, level = nat (free_l Va t),
                      block = block_num
                               (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))))
                                 p (nat (free_l Va t))
                                 (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                 p)
                               (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                               (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                      data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>) (pool n) (level n) (block n)
             = get_bit_s (Va\<lparr> mem_pool_info :=
                   set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                    (nat (free_l Va t))
                    (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>) (pool n) (level n) (block n)")
        prefer 2 apply force
      apply(frule mp_alloc_stm3_lm2_inv_aux_vars_1) apply simp

  apply(rule conjI)
  (* (\<forall>n. get_bit (mem_pool_info s) (pool n) (level n) (block n) = FREEING \<and> mem_block_addr_valid s n \<longrightarrow> (\<exists>t. freeing_node s t = Some n)) *)
  apply clarify
  apply(subgoal_tac "get_bit_s
           (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                 mem_pool_info :=
                   set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                    (nat (free_l Va t))
                    (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
                 allocating_node := allocating_node Va(t \<mapsto>
                   \<lparr>pool = p, level = nat (free_l Va t),
                      block = block_num
                               (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))))
                                 p (nat (free_l Va t))
                                 (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                 p)
                               (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                               (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                      data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>) (pool n) (level n) (block n)
             = get_bit_s (Va\<lparr> mem_pool_info :=
                   set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                    (nat (free_l Va t))
                    (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>) (pool n) (level n) (block n)")
        prefer 2 apply force
  apply(case_tac "(pool n) = p \<and> (level n) = nat (free_l Va t) 
        \<and> (block n) = (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))")
    apply(subgoal_tac "get_bit_s (Va\<lparr> mem_pool_info :=
                   set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                    (nat (free_l Va t))
                    (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>) (pool n) (level n) (block n) = ALLOCATING")
    apply simp
    apply(subgoal_tac "get_bit (set_bit_allocating (mem_pool_info Va) p (nat (free_l Va t))
                                 (block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
                                   (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t))))
                         p (nat (free_l Va t))
                         (block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
                           (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t))) = ALLOCATING")
      prefer 2 
      apply(rule set_bit_get_bit_eq[of "nat (free_l Va t)" "mem_pool_info Va" p
                      "block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
       (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t))" "set_bit_allocating (mem_pool_info Va) p (nat (free_l Va t))
       (block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
         (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t)))"])
        apply simp apply(simp add:level_empty_def) using inv_bitmap_freelist_fl_bnum_in[of Va p "nat (free_l Va t)" 0]
          apply (meson le_trans length_greater_0_conv linorder_not_less) apply simp 

      apply(subgoal_tac "get_bit_s (Va\<lparr> mem_pool_info :=
                   set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                    (nat (free_l Va t))
                    (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>) (pool n) (level n) (block n)
             = get_bit (set_bit_allocating (mem_pool_info Va) p (nat (free_l Va t))
                                 (block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
                                   (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t))))
                         p (nat (free_l Va t))
                         (block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
                           (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t)))")

      apply simp
      apply(rule subst[where t="block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))" 
                      and s="block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
                           (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t))"])
        apply(simp add:level_empty_def block_num_def rmhead_free_list_def head_free_list_def)
        apply (metis hd_conv_nth inv_mempool_info_maxsz_align4) 
      using mp_alloc_stm3_lm2_inv_aux_vars_2[of Va p t] apply blast

    (* case: \<not> ((pool n) = p \<and> (level n) = nat (free_l Va t) 
        \<and> (block n) = (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))))*)
    apply(subgoal_tac "get_bit (mem_pool_info Va) (pool n) (level n) (block n) = FREEING")
      prefer 2 
      apply(subgoal_tac "get_bit_s
          (Va\<lparr>mem_pool_info :=
                set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                 (nat (free_l Va t))
                 (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>)
          (pool n) (level n) (block n) = get_bit (mem_pool_info Va) (pool n) (level n) (block n)")
        prefer 2 using mp_alloc_stm3_lm2_inv_aux_vars_1[of _ p Va t] apply blast
      apply simp
    apply(subgoal_tac "mem_block_addr_valid Va n")
      prefer 2 apply(simp add:mem_block_addr_valid_def)
      apply (metis mp_alloc_stm3_body_meminfo mp_alloc_stm3_body_minf_buf mp_alloc_stm3_body_minf_maxsz)
    apply(subgoal_tac "\<exists>t. freeing_node Va t = Some n") prefer 2 apply metis
    apply(subgoal_tac "\<forall>ta. freeing_node Va ta = freeing_node
               (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                     mem_pool_info :=
                       set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                        (nat (free_l Va t))
                        (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                          (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                          (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
                     allocating_node := allocating_node Va(t \<mapsto>
                       \<lparr>pool = p, level = nat (free_l Va t),
                          block = block_num
                                   (set_bit_allocating
                                     ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                                     (nat (free_l Va t))
                                     (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                     p)
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                          data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>) ta")
      prefer 2 apply force
    apply metis

  apply(rule conjI)
  (* \<forall>t n. allocating_node s t = Some n \<longrightarrow> get_bit (mem_pool_info s) (pool n) (level n) (block n) = ALLOCATING *)
  apply clarify
  apply(subgoal_tac "get_bit_s
             (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                   mem_pool_info :=
                     set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                      (nat (free_l Va t))
                      (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                        (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
                   allocating_node := allocating_node Va(t \<mapsto>
                     \<lparr>pool = p, level = nat (free_l Va t),
                        block = block_num
                                 (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))))
                                   p (nat (free_l Va t))
                                   (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                     (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                     (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                   p)
                                 (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                 (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                        data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)
             (pool n) (level n) (block n)
         = get_bit_s (Va\<lparr> mem_pool_info :=
               set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                (nat (free_l Va t))
                (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                  (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>) (pool n) (level n) (block n)")
    prefer 2 apply force
  apply(subgoal_tac "get_bit_s (Va\<lparr> mem_pool_info :=
               set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                (nat (free_l Va t))
                (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                  (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>) (pool n) (level n) (block n)
                = get_bit_s (Va\<lparr> mem_pool_info := set_bit_allocating (mem_pool_info Va) p
                (nat (free_l Va t))
                (block_num (mem_pool_info Va p)
                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                  (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>) (pool n) (level n) (block n)")
    prefer 2 apply(simp add:rmhead_free_list_def set_bit_def block_num_def) 
      apply (smt Mem_pool_lvl.select_convs(1) Mem_pool_lvl.simps(4) Mem_pool_lvl.surjective 
                linorder_not_less list_update_beyond nth_list_update_eq nth_list_update_neq) 
  apply(subgoal_tac "get_bit_s (Va\<lparr> mem_pool_info := set_bit_allocating (mem_pool_info Va) p
                (nat (free_l Va t))
                (block_num (mem_pool_info Va p)
                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                  (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>) (pool n) (level n) (block n) = ALLOCATING")
    apply simp
  apply(case_tac "t = ta") 
    (* case: t = ta *)
    apply(subgoal_tac "(pool n) = p \<and> (level n) = nat (free_l Va t) 
        \<and> (block n) = block_num (mem_pool_info Va p)
                                 (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                 (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))")
      prefer 2 apply(rule conjI) apply auto[1] apply(rule conjI) apply auto[1] 
        apply(subgoal_tac "(block n) = block_num (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))))
                                       p (nat (free_l Va t))
                                       (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                         (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                         (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                       p)
                                     (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                     (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))")
          prefer 2 apply auto[1]
        apply(subgoal_tac "block_num (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))))
                                       p (nat (free_l Va t))
                                       (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                         (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                         (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                       p)
                                     (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                     (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) 
                        = block_num (mem_pool_info Va p)
                                     (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                     (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))")
          prefer 2 apply(simp add:level_empty_def block_num_def set_bit_def rmhead_free_list_def)
          apply simp
        apply(subgoal_tac "nat (free_l Va t) < length (levels (mem_pool_info Va p))")
          prefer 2 apply simp
        apply(subgoal_tac "block_num (mem_pool_info Va p) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                               (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))
                              < length (bits (levels (mem_pool_info Va p) ! nat (free_l Va t)))")
          prefer 2 apply(rule subst[where t="ALIGN4 (max_sz (mem_pool_info Va p))" and s="max_sz (mem_pool_info Va p)"])
            apply (metis inv_mempool_info_maxsz_align4)
          apply(frule inv_bitmap_freelist_fl_bnum_in[of Va p "nat (free_l Va t)" 0])
            apply simp apply simp apply simp apply(simp add:level_empty_def) 
            apply(simp add:level_empty_def head_free_list_def) apply (metis hd_conv_nth)

        using set_bit_get_bit_eq2[of "nat (free_l Va t)" Va p "block_num (mem_pool_info Va p)
                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                  (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))" ALLOCATING] apply metis
          
    (* case: \<not> (t = ta) *)
    apply(subgoal_tac "allocating_node
             (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                   mem_pool_info :=
                     set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                      (nat (free_l Va t))
                      (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                        (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
                   allocating_node := allocating_node Va(t \<mapsto>
                     \<lparr>pool = p, level = nat (free_l Va t),
                        block = block_num
                                 (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))))
                                   p (nat (free_l Va t))
                                   (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                     (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                     (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                   p)
                                 (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                 (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                        data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)
             ta = allocating_node Va ta") prefer 2 apply force
    apply(subgoal_tac "get_bit (mem_pool_info Va) (pool n) (level n) (block n) = ALLOCATING")
      prefer 2 apply metis
    apply(subgoal_tac "block_num (mem_pool_info Va p)
                             ((free_list ((levels (mem_pool_info Va p)) ! (nat (free_l Va t)))) ! 0)
                             (max_sz (mem_pool_info Va p) div 4 ^ (nat (free_l Va t))) 
                        = block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                        (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))")
        prefer 2 apply(simp add:block_num_def rmhead_free_list_def head_free_list_def)
          apply (simp add: hd_conv_nth inv_mempool_info_maxsz_align4 level_empty_def)
    apply(case_tac "(pool n) = p \<and> (level n) = nat (free_l Va t) 
                          \<and> (block n) = (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                        (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))")
      apply(subgoal_tac "get_bit_s Va p (nat (free_l Va t)) (block_num (mem_pool_info Va p)
                             ((free_list ((levels (mem_pool_info Va p)) ! (nat (free_l Va t)))) ! 0)
                             (max_sz (mem_pool_info Va p) div 4 ^ (nat (free_l Va t)))) = FREE")
        prefer 2 apply(simp add:level_empty_def) using inv_bitmap_freelist_fl_FREE[of Va p "nat (free_l Va t)" 0] 
          apply auto[1]
      
      apply simp

      apply(subgoal_tac "get_bit_s (Va\<lparr>mem_pool_info :=
         set_bit_allocating (mem_pool_info Va) p (nat (free_l Va t))
          (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
            (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>)
            (pool n) (level n) (block n) = get_bit_s Va (pool n) (level n) (block n)")
        prefer 2 apply (metis set_bit_get_bit_neq2) 
      apply(rule subst[where t="ALIGN4 (max_sz (mem_pool_info Va p))" and s="max_sz (mem_pool_info Va p)"])
        apply (metis inv_mempool_info_maxsz_align4)
      apply (simp add: hd_conv_nth level_empty_def)
        apply (smt nat_less_iff nth_equalityI set_bit_get_bit_eq set_bit_get_bit_neq set_bit_prev_len zle_int) 

  apply(rule conjI)
  (* \<forall>n. get_bit (mem_pool_info s) (pool n) (level n) (block n) = ALLOCATING \<and> mem_block_addr_valid s n \<longrightarrow> (\<exists>t. allocating_node s t = Some n) *)
  apply clarify
  apply(case_tac "(pool n) = p \<and> (level n) = nat (free_l Va t) 
                \<and> (block n) = (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))")
    apply(subgoal_tac "allocating_node
               (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                     mem_pool_info :=
                       set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                        (nat (free_l Va t))
                        (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                          (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                          (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
                     allocating_node := allocating_node Va(t \<mapsto>
                       \<lparr>pool = p, level = nat (free_l Va t),
                          block = block_num
                                   (set_bit_allocating
                                     ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                                     (nat (free_l Va t))
                                     (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                     p)
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                          data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>) t =
              Some n")
      prefer 2 apply(rule subst[where t="allocating_node
               (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                     mem_pool_info :=
                       set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                        (nat (free_l Va t))
                        (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                          (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                          (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
                     allocating_node := allocating_node Va(t \<mapsto>
                       \<lparr>pool = p, level = nat (free_l Va t),
                          block = block_num
                                   (set_bit_allocating
                                     ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                                     (nat (free_l Va t))
                                     (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                     p)
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                          data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>) t" and s="Some \<lparr>pool = p, level = nat (free_l Va t),
                          block = block_num
                                   (set_bit_allocating
                                     ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                                     (nat (free_l Va t))
                                     (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                     p)
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                          data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>"])
        apply force
      apply(rule subst[where t="block_num
                                   (set_bit_allocating
                                     ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                                     (nat (free_l Va t))
                                     (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                     p)
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))" 
                              and s="block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))"])
        apply(simp add: set_bit_def rmhead_free_list_def block_num_def) 
      apply(simp add:mem_block_addr_valid_def)
      apply(subgoal_tac " buf (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
               (nat (free_l Va t))
               (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                 (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                 (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
               p) +
         block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
          (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) *
         (max_sz (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                   (nat (free_l Va t))
                   (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                     (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                     (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                   p) div
          4 ^ nat (free_l Va t)) = head_free_list (mem_pool_info Va p) (nat (free_l Va t))")
      apply auto[1]
      apply(rule subst[where t="buf (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
               (nat (free_l Va t))
               (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                 (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                 (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
               p)" and s="buf (mem_pool_info Va p)"])
        apply(simp add:set_bit_def block_num_def rmhead_free_list_def)
      apply(rule subst[where t="block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) 
                                          (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                          ((ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))" 
            and s="block_num (mem_pool_info Va p) 
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) 
                              ((ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))"])
        apply(simp add:set_bit_def block_num_def rmhead_free_list_def)
      apply(rule subst[where t="max_sz (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                   (nat (free_l Va t))
                   (block_num (mem_pool_info Va p) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                     (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                   p)" and s="max_sz (mem_pool_info Va p)"])
        apply(simp add:set_bit_def block_num_def rmhead_free_list_def)
      apply(rule subst[where t="ALIGN4 (max_sz (mem_pool_info Va p))" and s="max_sz (mem_pool_info Va p)"])
        apply (metis inv_mempool_info_maxsz_align4)
        
      apply(rule ref_byblkn_self[of Va p "head_free_list (mem_pool_info Va p) (nat (free_l Va t))" "(max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t))"])
        apply(simp add:level_empty_def head_free_list_def) 
        using inv_buf_le_fl[of Va p "nat (free_l Va t)" 0]
          apply (smt hd_conv_nth length_greater_0_conv nat_less_iff zle_int) 
        apply(simp add:level_empty_def head_free_list_def) 
        using inv_fl_mod_sz0[of Va p "nat (free_l Va t)" 0]
        apply (smt hd_conv_nth le_eq_less_or_eq le_trans length_greater_0_conv nat_eq_iff nat_less_iff)  
    apply auto[1]
    
    (* case "\<not> (pool n) = p \<and> (level n) = nat (free_l Va t) 
                \<and> (block n) = (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))") *)
    apply(subgoal_tac "get_bit (mem_pool_info Va) (pool n) (level n) (block n) = ALLOCATING")
      prefer 2 
      apply(subgoal_tac "get_bit_s
          (Va\<lparr>mem_pool_info :=
                set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                 (nat (free_l Va t))
                 (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>)
          (pool n) (level n) (block n) = get_bit (mem_pool_info Va) (pool n) (level n) (block n)")
        prefer 2 using mp_alloc_stm3_lm2_inv_aux_vars_1[of _ p Va t] apply blast
      apply force

    apply(subgoal_tac "\<exists>ta. ta \<noteq> t \<and> allocating_node Va ta = Some n")
      prefer 2 apply(subgoal_tac "mem_block_addr_valid Va n") apply metis 
      apply(simp add:mem_block_addr_valid_def)
      apply (metis mp_alloc_stm3_body_meminfo mp_alloc_stm3_body_minf_buf mp_alloc_stm3_body_minf_maxsz) 
    apply auto[1]

  apply(rule conjI)
  (* \<forall>t1 t2 n1 n2. t1 \<noteq> t2 \<and> freeing_node s t1 = Some n1 \<and> freeing_node s t2 = Some n2 
                        \<longrightarrow> \<not>(pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2) *)
  apply clarify
    apply(subgoal_tac "\<forall>t. freeing_node
        (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
              mem_pool_info :=
                set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                 (nat (free_l Va t))
                 (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
              allocating_node := allocating_node Va(t \<mapsto>
                \<lparr>pool = p, level = nat (free_l Va t),
                   block = block_num
                            (set_bit_allocating
                              ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                              (nat (free_l Va t))
                              (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                              p)
                            (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                            (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                   data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)
        t = freeing_node Va t")
    prefer 2 apply force
    apply auto[1]

  apply(rule conjI)
  (* \<forall>t1 t2 n1 n2. t1 \<noteq> t2 \<and> allocating_node s t1 = Some n1 \<and> allocating_node s t2 = Some n2 
                        \<longrightarrow> \<not>(pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2) *)
  apply clarify
  apply(case_tac "t = t1")
    apply(subgoal_tac "get_bit_s Va (pool n1) (level n1) (block n1) = FREE")
      prefer 2 
      apply(subgoal_tac "pool n1 = p \<and> level n1 = nat (free_l Va t) \<and> block n1 = block_num
                              (set_bit_allocating
                                ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                                (nat (free_l Va t))
                                (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                  (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                p)
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))")
        prefer 2 apply auto[1]
      apply(subgoal_tac "block_num
                                   (set_bit_allocating
                                     ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                                     (nat (free_l Va t))
                                     (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                     p)
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) = block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))")
        prefer 2 apply(simp add: set_bit_def rmhead_free_list_def block_num_def) 
      apply(subgoal_tac "block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) 
                                          (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                          ((ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))) = 
                        block_num (mem_pool_info Va p) 
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) 
                              ((ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))")
        prefer 2 apply(simp add:set_bit_def block_num_def rmhead_free_list_def)
      apply(simp add:level_empty_def head_free_list_def)
      using inv_bitmap_freelist_fl_FREE[of Va p "nat (free_l Va t)" 0]
        apply (smt hd_conv_nth inv_mempool_info_maxsz_align4 le_trans length_greater_0_conv linorder_not_less) 
    apply(subgoal_tac "get_bit_s Va (pool n2) (level n2) (block n2) = ALLOCATING")
      prefer 2 apply auto[1]
    apply auto[1]

  apply(case_tac "t = t2")
    apply(subgoal_tac "get_bit_s Va (pool n2) (level n2) (block n2) = FREE")
      prefer 2 
      apply(subgoal_tac "pool n2 = p \<and> level n2 = nat (free_l Va t) \<and> block n2 = block_num
                              (set_bit_allocating
                                ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                                (nat (free_l Va t))
                                (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                  (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                p)
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))")
        prefer 2 apply auto[1]
      apply(subgoal_tac "block_num
                                   (set_bit_allocating
                                     ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                                     (nat (free_l Va t))
                                     (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                     p)
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) = block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))")
        prefer 2 apply(simp add: set_bit_def rmhead_free_list_def block_num_def) 
      apply(subgoal_tac "block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) 
                                          (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                          ((ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))) = 
                        block_num (mem_pool_info Va p) 
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) 
                              ((ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))")
        prefer 2 apply(simp add:set_bit_def block_num_def rmhead_free_list_def)
      apply(unfold level_empty_def head_free_list_def)[1]
      using inv_bitmap_freelist_fl_FREE[of Va p "nat (free_l Va t)" 0]
        apply (smt hd_conv_nth inv_mempool_info_maxsz_align4 le_trans length_greater_0_conv linorder_not_less) 
    apply(subgoal_tac "get_bit_s Va (pool n1) (level n1) (block n1) = ALLOCATING")
      prefer 2 apply(subgoal_tac "allocating_node Va t1 = Some n1") prefer 2 apply auto[1]
      apply blast
    apply auto[1]

    (* case: t \<noteq> t1 \<and> t \<noteq> t2 *)
    apply(subgoal_tac "allocating_node Va t1 = Some n1")
      prefer 2 apply auto[1]
    apply(subgoal_tac "allocating_node Va t2 = Some n2")
      prefer 2 apply auto[1]
    apply auto[1]

  (* \<forall>t1 t2 n1 n2. allocating_node s t1 = Some n1 \<and> freeing_node s t2 = Some n2 
                        \<longrightarrow> \<not>(pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2) *)
  apply clarify
  apply(case_tac "t = t1")
  apply(subgoal_tac "get_bit_s Va (pool n1) (level n1) (block n1) = FREE")
      prefer 2 
      apply(subgoal_tac "pool n1 = p \<and> level n1 = nat (free_l Va t) \<and> block n1 = block_num
                              (set_bit_allocating
                                ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                                (nat (free_l Va t))
                                (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                  (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                p)
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))")
        prefer 2 apply auto[1] 
      apply(subgoal_tac "block_num
                                   (set_bit_allocating
                                     ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                                     (nat (free_l Va t))
                                     (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                       (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                                     p)
                                   (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                   (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) = block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))")
        prefer 2 apply(simp add: set_bit_def rmhead_free_list_def block_num_def) 
      apply(subgoal_tac "block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) 
                                          (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                          ((ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))) = 
                        block_num (mem_pool_info Va p) 
                              (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) 
                              ((ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))")
        prefer 2 apply(simp add:set_bit_def block_num_def rmhead_free_list_def)
      apply(simp add:level_empty_def head_free_list_def)
      using inv_bitmap_freelist_fl_FREE[of Va p "nat (free_l Va t)" 0]
        apply (smt hd_conv_nth inv_mempool_info_maxsz_align4 le_trans length_greater_0_conv linorder_not_less) 
    apply(subgoal_tac "get_bit_s Va (pool n2) (level n2) (block n2) = FREEING")
      prefer 2 apply auto[1]
    apply auto[1]
  
    apply(subgoal_tac "allocating_node Va t1 = Some n1")
      prefer 2 apply auto[1]
    apply(subgoal_tac "allocating_node Va t2 = Some n2")
      prefer 2 apply auto[1]
    apply auto[1]
done

lemma mp_alloc_stm3_lm2_inv_bitmap0:
"inv_mempool_info Va \<and> inv_bitmap0 Va \<Longrightarrow>
    p \<in> mem_pools Va \<Longrightarrow>
    inv_bitmap0
     (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
           mem_pool_info :=
             set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
              (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
           allocating_node := allocating_node Va(t \<mapsto>
             \<lparr>pool = p, level = nat (free_l Va t),
                block = block_num
                         (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
                           (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                             (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                           p)
                         (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)"
apply(simp add:set_bit_def)
apply(rule subst[where s="inv_bitmap0
     (Va\<lparr>mem_pool_info := (mem_pool_info Va)
             (p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))
                \<lparr>levels := levels (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   [nat (free_l Va t) :=
                      (levels (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) ! nat (free_l Va t))
                      \<lparr>bits := bits (levels (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) !
                                     nat (free_l Va t))
                         [block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                           (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                           (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) :=
                            ALLOCATING]\<rparr>]\<rparr>)\<rparr>)"])
  apply(simp add:inv_bitmap0_def)
apply(subgoal_tac "length (levels (mem_pool_info Va p)) > 0") prefer 2
  apply(simp add:inv_def inv_mempool_info_def Let_def) apply fastforce

apply(subgoal_tac "\<forall>i<length (bits (levels (mem_pool_info Va p) ! 0)). 
                      (bits (levels (mem_pool_info Va p) ! 0)) ! i \<noteq> NOEXIST")
  prefer 2 apply(simp add:inv_def inv_bitmap0_def) apply metis

apply(case_tac "nat (free_l Va t) = 0")
  apply(simp add:inv_bitmap0_def Let_def rmhead_free_list_def block_num_def)
  apply clarsimp
  apply(case_tac "i = (head_free_list (mem_pool_info Va p) NULL - buf (mem_pool_info Va p)) div
                      ALIGN4 (max_sz (mem_pool_info Va p))")
    apply(subgoal_tac "bits (levels (mem_pool_info Va p)
               [NULL := (levels (mem_pool_info Va p)
                         [NULL := (levels (mem_pool_info Va p) ! NULL)
                            \<lparr>free_list := tl (free_list (levels (mem_pool_info Va p) ! NULL))\<rparr>] !
                         NULL)
                  \<lparr>bits := bits (levels (mem_pool_info Va p)
                                 [NULL := (levels (mem_pool_info Va p) ! NULL)
                                    \<lparr>free_list := tl (free_list (levels (mem_pool_info Va p) ! NULL))\<rparr>] !
                                 NULL)
                     [(head_free_list (mem_pool_info Va p) NULL - buf (mem_pool_info Va p)) div
                      ALIGN4 (max_sz (mem_pool_info Va p)) :=
                        ALLOCATING]\<rparr>] ! NULL) ! i = ALLOCATING") prefer 2
      apply(rule subst[where s="(bits (levels (mem_pool_info Va p) ! 0))
                        [(head_free_list (mem_pool_info Va p) NULL - buf (mem_pool_info Va p)) div
                      ALIGN4 (max_sz (mem_pool_info Va p)) := ALLOCATING]"])
        apply fastforce
      apply simp
    apply force

  (* i \<noteq> (head_free_list (mem_pool_info Va p) NULL - buf (mem_pool_info Va p)) div
                      ALIGN4 (max_sz (mem_pool_info Va p)) *)
  apply(subgoal_tac "bits (levels (mem_pool_info Va p) ! NULL)
         [(head_free_list (mem_pool_info Va p) NULL - buf (mem_pool_info Va p)) div
          ALIGN4 (max_sz (mem_pool_info Va p)) := ALLOCATING] ! i \<noteq> NOEXIST") prefer 2
    apply force
  apply simp

(* nat (free_l Va t) \<noteq> 0 *)
apply(simp add:inv_bitmap0_def Let_def rmhead_free_list_def block_num_def)
done

lemma mp_alloc_stm3_lm2_inv_bitmapn:
"inv_mempool_info Va \<and> inv_bitmapn Va \<Longrightarrow>
  p \<in> mem_pools Va \<Longrightarrow>
  inv_bitmapn
   (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
         mem_pool_info :=
           set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
            (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
         allocating_node := allocating_node Va(t \<mapsto>
           \<lparr>pool = p, level = nat (free_l Va t),
              block = block_num
                       (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
                         (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                           (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                         p)
                       (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
              data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)"
apply(simp add:set_bit_def)
apply(rule subst[where s="inv_bitmapn
     (Va\<lparr>mem_pool_info := (mem_pool_info Va)
             (p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))
                \<lparr>levels := levels (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                   [nat (free_l Va t) :=
                      (levels (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) ! nat (free_l Va t))
                      \<lparr>bits := bits (levels (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) !
                                     nat (free_l Va t))
                         [block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                           (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                           (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) :=
                            ALLOCATING]\<rparr>]\<rparr>)\<rparr>)"])
  apply(simp add:inv_bitmapn_def)
apply(subgoal_tac "length (levels (mem_pool_info Va p)) > 0") prefer 2
  apply(simp add:inv_def inv_mempool_info_def Let_def) apply fastforce

apply(subgoal_tac "\<forall>i<length (bits (levels (mem_pool_info Va p) ! (length (levels (mem_pool_info Va p)) - Suc 0))). 
                      (bits (levels (mem_pool_info Va p) ! (length (levels (mem_pool_info Va p)) - Suc 0))) ! i \<noteq> DIVIDED")
  prefer 2 apply(simp add:inv_def inv_bitmapn_def) apply metis

apply(case_tac "nat (free_l Va t) = length (levels (mem_pool_info Va p)) - Suc 0")
  apply(simp add:inv_bitmapn_def Let_def rmhead_free_list_def block_num_def)
  apply clarsimp
  apply(case_tac "i = (head_free_list (mem_pool_info Va p) (length (levels (mem_pool_info Va p)) - Suc NULL) -
           buf (mem_pool_info Va p)) div
          (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ (length (levels (mem_pool_info Va p)) - Suc NULL))")
    apply(subgoal_tac " bits (levels (mem_pool_info Va p) ! (length (levels (mem_pool_info Va p)) - Suc NULL))
         [(head_free_list (mem_pool_info Va p) (length (levels (mem_pool_info Va p)) - Suc NULL) -
           buf (mem_pool_info Va p)) div
          (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ (length (levels (mem_pool_info Va p)) - Suc NULL)) :=
            ALLOCATING] ! i \<noteq> DIVIDED") prefer 2
      apply(rule subst[where s="(bits (levels (mem_pool_info Va p) ! 0))
                        [(head_free_list (mem_pool_info Va p) NULL - buf (mem_pool_info Va p)) div
                      ALIGN4 (max_sz (mem_pool_info Va p)) := ALLOCATING]"])
        apply fastforce
      apply simp
    apply force

  (* i \<noteq> (head_free_list (mem_pool_info Va p) (length (levels (mem_pool_info Va p)) - Suc NULL) -
           buf (mem_pool_info Va p)) div
          (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ (length (levels (mem_pool_info Va p)) - Suc NULL)) *)
  apply(subgoal_tac "bits (levels (mem_pool_info Va p) ! NULL)
         [(head_free_list (mem_pool_info Va p) NULL - buf (mem_pool_info Va p)) div
          ALIGN4 (max_sz (mem_pool_info Va p)) := ALLOCATING] ! i \<noteq> DIVIDED") prefer 2
    apply force
  apply simp

(* nat (free_l Va t) = length (levels (mem_pool_info Va p)) - Suc 0 *)
apply(simp add:inv_bitmapn_def Let_def rmhead_free_list_def block_num_def)
done

lemma mp_alloc_stm3_lm2_inv_bitmap_not4free:
"inv_mempool_info Va \<and> inv_bitmap_not4free Va \<Longrightarrow>
    p \<in> mem_pools Va \<Longrightarrow>
   inv_bitmap_not4free
     (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
           mem_pool_info :=
             set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
              (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
           allocating_node := allocating_node Va(t \<mapsto>
             \<lparr>pool = p, level = nat (free_l Va t),
                block = block_num
                         (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
                           (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                             (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                           p)
                         (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)"
apply(rule subst[where s="inv_bitmap_not4free (Va\<lparr>mem_pool_info :=
             set_bit_allocating ((mem_pool_info Va)(p := 
                rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t)) 
                (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))\<rparr>)"])
apply(simp add: inv_bitmap_not4free_def Let_def partner_bits_def set_bit_def rmhead_free_list_def block_num_def)



apply(simp add: inv_bitmap_not4free_def Let_def partner_bits_def set_bit_def rmhead_free_list_def block_num_def)
apply clarsimp
apply(case_tac "nat (free_l Va t) = i") prefer 2 apply auto[1]

apply(subgoal_tac "bits (levels (mem_pool_info Va p)
                 [nat (free_l Va t) :=
                    (levels (mem_pool_info Va p)
                     [nat (free_l Va t) := (levels (mem_pool_info Va p) ! nat (free_l Va t))
                        \<lparr>free_list := tl (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)))\<rparr>] !
                     nat (free_l Va t))
                    \<lparr>bits := bits (levels (mem_pool_info Va p)
                                   [nat (free_l Va t) := (levels (mem_pool_info Va p) ! nat (free_l Va t))
                                      \<lparr>free_list := tl (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)))\<rparr>] !
                                   nat (free_l Va t))
                       [(head_free_list (mem_pool_info Va p) (nat (free_l Va t)) - buf (mem_pool_info Va p)) div
                        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) :=
                          ALLOCATING]\<rparr>] !
                 i) = bits (levels (mem_pool_info Va p) ! i) [(head_free_list (mem_pool_info Va p) (nat (free_l Va t)) - buf (mem_pool_info Va p)) div
                        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) :=
                          ALLOCATING]") prefer 2 apply simp
apply simp
apply(case_tac "(head_free_list (mem_pool_info Va p) (nat (free_l Va t)) - buf (mem_pool_info Va p)) div
                        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) = j div 4 * 4") 
    apply auto[1] 
  apply(case_tac "(head_free_list (mem_pool_info Va p) (nat (free_l Va t)) - buf (mem_pool_info Va p)) div
                        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) = Suc (j div 4 * 4)") 
    apply(subgoal_tac "Suc (j div 4 * 4) < length (bits (levels (mem_pool_info Va p) ! i))") prefer 2
      apply (metis list_update_beyond not_less)
    apply auto[1] 
  apply(case_tac "(head_free_list (mem_pool_info Va p) (nat (free_l Va t)) - buf (mem_pool_info Va p)) div
                        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) = j div 4 * 4 + 2") 
    apply(subgoal_tac "j div 4 * 4 + 2 < length (bits (levels (mem_pool_info Va p) ! i))") prefer 2
      apply (metis list_update_beyond not_less)
    apply auto[1] 
  apply(case_tac "(head_free_list (mem_pool_info Va p) (nat (free_l Va t)) - buf (mem_pool_info Va p)) div
                        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) = j div 4 * 4 + 3") 
    apply(subgoal_tac "j div 4 * 4 + 3 < length (bits (levels (mem_pool_info Va p) ! i))") prefer 2
      apply (metis list_update_beyond not_less)
    apply auto[1] 
  
apply simp
done

lemma mp_alloc_stm3_lm2_inv_mempool_info: 
"inv_mempool_info Va \<and>
  p \<in> mem_pools Va \<Longrightarrow>
  \<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii \<Longrightarrow>
  length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<Longrightarrow>
  \<not> free_l Va t < OK \<Longrightarrow>
  nat (free_l Va t) < length (lsizes Va t) \<Longrightarrow>
  inv_mempool_info
   (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
         mem_pool_info :=
           set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
            (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
         allocating_node := allocating_node Va(t \<mapsto>
           \<lparr>pool = p, level = nat (free_l Va t),
              block = block_num
                       (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
                         (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                           (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                         p)
                       (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
              data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)"
apply(simp add:inv_mempool_info_def)
apply(simp add: rmhead_free_list_def 
           head_free_list_def set_bit_def block_num_def)
apply(rule conjI) apply metis
apply(rule conjI) apply metis
apply(rule conjI) apply metis
apply(rule conjI) apply metis 
  apply clarsimp apply(simp add:Let_def) (*apply clarify *)
  apply(case_tac "nat (free_l Va t) = i")
    apply(subgoal_tac "length (bits (levels (mem_pool_info Va p) ! (nat (free_l Va t)))) 
                          = n_max (mem_pool_info Va p) * 4 ^ (nat (free_l Va t))")
      prefer 2 apply metis
    using mp_alloc_stm3_lm2_2[where ii="nat (free_l Va t)" and mp="mem_pool_info Va p" and
      fl="tl (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)))" and
      jj="(hd (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t))) - buf (mem_pool_info Va p)) div
                        lsizes Va t ! nat (free_l Va t)"] apply metis
  apply simp
done

lemma mp_alloc_stm3_lm2_inv_bitmap_freelist: 
"\<not> level_empty (mem_pool_info Va p) (nat (free_l Va t)) \<Longrightarrow>
    inv_bitmap_freelist Va \<and> inv_mempool_info Va \<Longrightarrow>
    p \<in> mem_pools Va \<Longrightarrow>
    \<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii \<Longrightarrow>
    length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<Longrightarrow>
    alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<Longrightarrow>
    free_l Va t \<le> alloc_l Va t \<Longrightarrow>
    \<not> free_l Va t < OK \<Longrightarrow>
    length (lsizes Va t) \<le> length (levels (mem_pool_info Va p)) \<Longrightarrow>
    nat (free_l Va t) < length (lsizes Va t) \<Longrightarrow>
    inv_bitmap_freelist
     (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
           mem_pool_info :=
             set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
              (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
           allocating_node := allocating_node Va(t \<mapsto>
             \<lparr>pool = p, level = nat (free_l Va t),
                block = block_num
                         (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
                           (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                             (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                           p)
                         (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)"
apply(simp add:inv_bitmap_freelist_def)
apply clarify
apply(case_tac "pa \<noteq> p") apply(simp add:Let_def)
  using mp_alloc_stm3_body_meminfo apply smt
apply(simp add:Let_def)
apply(rule subst[where t="length (levels (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                         (nat (free_l Va t))
                         (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                           (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                         p))" and s="length (levels (mem_pool_info Va p))"])
  using mp_alloc_stm3_body_len_lvls apply metis
apply(rule subst[where t="buf (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                (nat (free_l Va t))
                (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                p)" and s="buf (mem_pool_info Va p)"])
  using mp_alloc_stm3_body_minf_buf apply metis
apply(rule subst[where t="n_max (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                (nat (free_l Va t))
                (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                p)" and s="n_max (mem_pool_info Va p)"])
  using mp_alloc_stm3_body_minf_nmax apply metis
apply(rule subst[where t="max_sz (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                (nat (free_l Va t))
                (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                p)" and s="max_sz (mem_pool_info Va p)"])
  using mp_alloc_stm3_body_minf_maxsz apply metis

apply clarify apply(rename_tac pa ii)
apply(subgoal_tac "length (bits (levels (set_bit_allocating
                               ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                               (nat (free_l Va t))
                               (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                 (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                               p) ! ii))=length (bits ((levels (mem_pool_info Va p))!ii))")
  prefer 2 using mp_alloc_stm3_body_len_bits apply metis

apply(rule conjI) (* (\<forall>j < length bts. bts ! j = FREE \<longleftrightarrow> buf mp + j * (max_sz mp div (4 ^ i)) \<in> set fl)  *)
  apply clarify apply(rule iffI) apply(rename_tac pa ii jj)
  (* bts ! j = FREE \<Longrightarrow>  buf mp + j * (max_sz mp div (4 ^ i)) \<in> set fl) *)
  apply(case_tac "nat (free_l Va t) = ii")
    (* case: nat (free_l Va t) = ii *)
    apply(case_tac "jj = (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))")
    (* case: jj = (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))*)
    apply(subgoal_tac "get_bit (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
                        (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                          (lsizes Va t ! nat (free_l Va t))))
                      p ii jj = ALLOCATING")
    prefer 2 apply(simp add: set_bit_def rmhead_free_list_def)
    apply (metis BlockState.distinct(17)) 
    (* case: jj \<noteq> (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                      (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))*)
    apply(subgoal_tac "get_bit (mem_pool_info Va) p ii jj = FREE")
      prefer 2 apply(simp add: set_bit_def rmhead_free_list_def)
    apply(subgoal_tac "buf (mem_pool_info Va p) + jj * (max_sz (mem_pool_info Va p) div 4 ^ ii)
                            \<in> set (free_list (levels (mem_pool_info Va p) ! ii))")
      prefer 2 apply (metis mp_alloc_stm3_body_len_lvls) 
    apply(subgoal_tac "buf (mem_pool_info Va p) + jj * (max_sz (mem_pool_info Va p) div 4 ^ ii) 
                      \<noteq> head_free_list (mem_pool_info Va p) (nat (free_l Va t))")
      prefer 2 apply(simp add:block_num_def) using mp_alloc_stm3_lm2_inv_1 apply simp
    apply(simp add: set_bit_def rmhead_free_list_def head_free_list_def)
    using list_nhd_in_tl_set apply metis

    (* case: nat (free_l Va t) \<noteq> ii *)
    apply(subgoal_tac "get_bit (mem_pool_info Va) p ii jj = FREE")
      prefer 2 apply(simp add: set_bit_def rmhead_free_list_def)
    apply(subgoal_tac "buf (mem_pool_info Va p) + jj * (max_sz (mem_pool_info Va p) div 4 ^ ii)
                          \<in> set (free_list (levels (mem_pool_info Va p) ! ii))")
      prefer 2 apply (metis mp_alloc_stm3_body_len_lvls) 
    apply(simp add: set_bit_def rmhead_free_list_def head_free_list_def)
   
  (* buf mp + j * (max_sz mp div (4 ^ i)) \<in> set fl) \<Longrightarrow> bts ! j = FREE *)
  apply(rename_tac pa ii jj)
  apply(subgoal_tac "length (levels (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                         (nat (free_l Va t))
                         (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                           (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                         p)) = length (levels (mem_pool_info Va p))")
      prefer 2 using mp_alloc_stm3_body_len_lvls apply metis
  apply(case_tac "nat (free_l Va t) = ii")
    (* case: nat (free_l Va t) = ii *)
    apply(subgoal_tac "buf (mem_pool_info Va p) + jj * (max_sz (mem_pool_info Va p) div 4 ^ ii)
                              \<in> set (tl (free_list (levels (mem_pool_info Va p) ! ii)))")
      prefer 2 using mp_alloc_stm3_body_minf_buf mp_alloc_stm3_body_minf_maxsz mp_alloc_stm3_body_frlst_samelvl apply metis
    apply(subgoal_tac "buf (mem_pool_info Va p) + jj * (max_sz (mem_pool_info Va p) div 4 ^ ii)
                              \<in> set (free_list (levels (mem_pool_info Va p) ! ii))")
      prefer 2 apply(metis list.set_sel(2) tl_Nil) 
    apply(subgoal_tac "get_bit (mem_pool_info Va) p ii jj = FREE")
      prefer 2 apply metis
    apply(subgoal_tac "block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) 
                                (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)) \<noteq> jj")
      prefer 2 
      apply(subgoal_tac "buf (mem_pool_info Va p) + jj * (max_sz (mem_pool_info Va p) div 4 ^ ii) 
                          \<noteq> head_free_list (mem_pool_info Va p) (nat (free_l Va t))")
        prefer 2 apply(subgoal_tac "distinct (free_list (levels (mem_pool_info Va p) ! ii))")
          prefer 2 apply metis
        apply(simp add:head_free_list_def) 
        using dist_hd_nin_tl apply (metis (mono_tags, hide_lams) le_eq_less_or_eq le_trans linorder_not_less) 
      apply(simp add:block_num_def)
      apply(subgoal_tac "buf (rmhead_free_list (mem_pool_info Va p) ii) = buf (mem_pool_info Va p)")
        prefer 2 apply(simp add:rmhead_free_list_def)
      apply(subgoal_tac "\<exists>n. head_free_list (mem_pool_info Va p) ii =
                    buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ ii)")
        prefer 2 apply(simp add:head_free_list_def level_empty_def)
        apply (smt add_lessD1 hd_conv_nth le_eq_less_or_eq length_greater_0_conv less_imp_add_positive)
      using mp_alloc_stm3_lm2_inv_2 apply (metis inv_mempool_info_maxsz_align4)
    apply(simp add: set_bit_def rmhead_free_list_def head_free_list_def)
    
    (* case: nat (free_l Va t) \<noteq> ii *)
    apply(subgoal_tac "buf (mem_pool_info Va p) + jj * (max_sz (mem_pool_info Va p) div 4 ^ ii)
                          \<in> set (free_list (levels (mem_pool_info Va p) ! ii))")
      prefer 2 apply (metis mp_alloc_stm3_body_frlst_otherlvl mp_alloc_stm3_body_minf_buf mp_alloc_stm3_body_minf_maxsz) 
    apply(subgoal_tac "get_bit (mem_pool_info Va) p ii jj = FREE")
      prefer 2 apply(simp add: set_bit_def rmhead_free_list_def)
    apply(simp add: set_bit_def rmhead_free_list_def head_free_list_def)

apply(rule conjI) 
  (* \<forall>j < length fl. (\<exists>n. fl ! j = buf mp + n * (max_sz mp div (4 ^ i))) 
                            \<and> fl ! j < buf mp + n_max mp * max_sz mp *)
  apply clarify
  apply(rename_tac pa ii jj)
  apply(subgoal_tac "length (levels (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                         (nat (free_l Va t))
                         (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                           (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                         p)) = length (levels (mem_pool_info Va p))")
      prefer 2 using mp_alloc_stm3_body_len_lvls apply metis
  apply(case_tac "nat (free_l Va t) = ii")
    (* case: nat (free_l Va t) = ii *)
    apply(subgoal_tac "(free_list
             (levels (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                       (nat (free_l Va t))
                       (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                         (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                         (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                       p) ! ii)) = (tl (free_list (levels (mem_pool_info Va p) ! ii)))")
      prefer 2 apply(simp add:level_empty_def set_bit_def rmhead_free_list_def head_free_list_def)
    

    apply(subgoal_tac "tl (free_list (levels (mem_pool_info Va p) ! ii)) ! jj = (free_list (levels (mem_pool_info Va p) ! ii)) ! Suc jj")
      prefer 2 apply(rule List.nth_tl)
        apply(subgoal_tac "length (tl (free_list (levels (mem_pool_info Va p) ! ii))) = length (free_list
             (levels (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                       (nat (free_l Va t))
                       (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                         (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                         (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                       p) ! ii))")
          prefer 2 apply simp
      apply metis
    apply(subgoal_tac "(\<exists>n. n < n_max (mem_pool_info Va p) * (4 ^ ii) \<and> (free_list (levels (mem_pool_info Va p) ! ii)) ! Suc jj =
                buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ ii))") 

      using mp_alloc_stm3_body_minf_buf mp_alloc_stm3_body_minf_nmax mp_alloc_stm3_body_minf_maxsz apply metis
      apply(subgoal_tac "Suc jj < length (free_list (levels (mem_pool_info Va p) ! ii))")
        prefer 2 apply(subgoal_tac "jj < length (tl (free_list (levels (mem_pool_info Va p) ! ii)))")
          prefer 2 apply metis
        apply(simp add:level_empty_def)
      apply metis
    
    (* case: nat (free_l Va t) \<noteq> ii *)  
    using mp_alloc_stm3_body_minf_buf mp_alloc_stm3_body_minf_maxsz mp_alloc_stm3_body_minf_nmax
         mp_alloc_stm3_body_frlst_otherlvl apply metis

  (* distinct fl *)
  apply(case_tac "nat (free_l Va t) = ii")
    apply(subgoal_tac "(free_list
             (levels (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                       (nat (free_l Va t))
                       (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                         (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                         (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                       p) ! ii)) = (tl (free_list (levels (mem_pool_info Va p) ! ii)))")
      prefer 2 apply(simp add:level_empty_def set_bit_def rmhead_free_list_def head_free_list_def)
    apply(subgoal_tac "distinct (free_list (levels (mem_pool_info Va p) ! ii))")
      prefer 2 apply simp 
    using distinct_tl apply metis

    apply(subgoal_tac "distinct (free_list (levels (mem_pool_info Va p) ! ii))")
      prefer 2 apply (metis mp_alloc_stm3_body_len_lvls)  
    using mp_alloc_stm3_body_frlst_otherlvl apply metis
done

lemma mp_alloc_stm3_lm2_inv_bitmap:
"\<not> level_empty (mem_pool_info Va p) (nat (free_l Va t)) \<Longrightarrow>
  inv_mempool_info Va \<and> inv_bitmap_freelist Va \<and> inv_bitmap Va \<Longrightarrow>
  p \<in> mem_pools Va \<Longrightarrow>
  length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<Longrightarrow>
  alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<Longrightarrow>
  free_l Va t \<le> alloc_l Va t \<Longrightarrow>
  \<not> free_l Va t < OK \<Longrightarrow>
  length (lsizes Va t) \<le> length (levels (mem_pool_info Va p)) \<Longrightarrow>
  nat (free_l Va t) < length (lsizes Va t) \<Longrightarrow>
  inv_bitmap
   (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
         mem_pool_info :=
           set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
            (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
              (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
         allocating_node := allocating_node Va(t \<mapsto>
           \<lparr>pool = p, level = nat (free_l Va t),
              block = block_num
                       (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
                         (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                           (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                         p)
                       (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
              data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)"
apply(subgoal_tac "inv_bitmap (set_bit_s Va p (nat (free_l Va t))
       (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
         (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
       ALLOCATING)")
  prefer 2
  apply(subgoal_tac "get_bit_s Va p (nat (free_l Va t)) 
                      (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                  (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                                  (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))) = FREE")
  prefer 2 apply(simp add:level_empty_def) 
    apply(subgoal_tac "(block_num (mem_pool_info Va p) (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) ! NULL)
                                (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t))) 
    = (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) 
        (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
        (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))")
    using inv_bitmap_freelist_fl_FREE[of Va p "nat (free_l Va t)" 0] apply simp 
  apply(simp add:block_num_def rmhead_free_list_def head_free_list_def)
    apply (simp add: hd_conv_nth inv_mempool_info_maxsz_align4) 
using inv_bitmap_presv_setbit[of Va p "(nat (free_l Va t))" 
        "(block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                    (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                    (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))" ALLOCATING "set_bit_s Va p (nat (free_l Va t))
       (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
         (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
       ALLOCATING"] apply simp

apply(rule inv_bitmap_presv_mpls_mpi2[of "(set_bit_s Va p (nat (free_l Va t))
       (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t))) (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
         (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
       ALLOCATING)" "(Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
           mem_pool_info :=
             set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
              (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t))),
           allocating_node := allocating_node Va(t \<mapsto>
             \<lparr>pool = p, level = nat (free_l Va t),
                block = block_num
                         (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                           (nat (free_l Va t))
                           (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                             (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                             (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)))
                           p)
                         (head_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                         (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (free_l Va t)),
                data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)"])
apply(simp add: set_bit_s_def set_bit_def block_num_def rmhead_free_list_def head_free_list_def)
apply(simp add: set_bit_s_def set_bit_def block_num_def rmhead_free_list_def head_free_list_def)
apply clarsimp apply(simp add: set_bit_s_def set_bit_def block_num_def rmhead_free_list_def head_free_list_def)
  apply (smt Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) Mem_pool_lvl.surjective Mem_pool_lvl.update_convs(2) 
          linorder_not_less list_update_beyond nth_list_update_eq nth_list_update_neq)
by simp


lemma mp_alloc_stm3_lm2_inv:
  "(*NULL < head_free_list (mem_pool_info Va p) (nat (free_l Va t)) \<Longrightarrow>*)
    \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t)) \<Longrightarrow>
    inv Va \<Longrightarrow>
    allocating_node Va t = None \<Longrightarrow>
    freeing_node Va t = None \<Longrightarrow>
    p \<in> mem_pools Va \<Longrightarrow>
    ETIMEOUT \<le> timeout \<Longrightarrow>
    timeout = ETIMEOUT \<longrightarrow> tmout Va t = ETIMEOUT \<Longrightarrow>
    \<not> rf Va t \<Longrightarrow>
    \<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii \<Longrightarrow>
    length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<Longrightarrow>
    alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<Longrightarrow>
    free_l Va t \<le> alloc_l Va t \<Longrightarrow> 
    \<not> free_l Va t < 0 \<Longrightarrow>
    alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
    alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz \<Longrightarrow>
    inv (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
           mem_pool_info :=
             set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
              (nat (free_l Va t))
              (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t))),
           allocating_node := allocating_node Va(t \<mapsto>
             \<lparr>pool = p, level = nat (free_l Va t),
                block = block_num
                         (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
                           (nat (free_l Va t))
                           (block_num (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))
                             (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)))
                           p)
                         (head_free_list (mem_pool_info Va p) (nat (free_l Va t))) (lsizes Va t ! nat (free_l Va t)),
                data = head_free_list (mem_pool_info Va p) (nat (free_l Va t))\<rparr>)\<rparr>)"
  apply(subgoal_tac "nat (free_l Va t) < length (levels (mem_pool_info Va p))")
    prefer 2 apply(simp add:inv_def inv_mempool_info_def Let_def)
  apply(subgoal_tac "length (lsizes Va t) \<le> length (levels (mem_pool_info Va p))")
    prefer 2 apply(simp add:inv_def inv_mempool_info_def Let_def)
  apply(subgoal_tac "nat (free_l Va t) < length (lsizes Va t)")
    prefer 2 apply linarith 
  apply(simp add:inv_def) 
  apply(rule conjI) (* inv_cur *)
    apply(simp add:inv_cur_def) 
  apply(rule conjI) (* inv_thd_waitq *)
    using mp_alloc_stm3_lm2_inv_thd_waitq apply fast
  apply(rule conjI) (* inv_mempool_info *)
    using mp_alloc_stm3_lm2_inv_mempool_info apply fast
  apply(rule conjI) (* inv_bitmap_freelist *)
    using mp_alloc_stm3_lm2_inv_bitmap_freelist apply fast
  apply(rule conjI) using mp_alloc_stm3_lm2_inv_bitmap apply simp
  apply(rule conjI) using mp_alloc_stm3_lm2_inv_aux_vars apply simp
  apply(rule conjI) using mp_alloc_stm3_lm2_inv_bitmap0 apply simp
  apply(rule conjI) using mp_alloc_stm3_lm2_inv_bitmapn apply simp
  using mp_alloc_stm3_lm2_inv_bitmap_not4free apply simp
done


lemma mp_alloc_stm3_lm2_3_1:
"(a::nat) mod b = 0 \<Longrightarrow> c * b * (a div b) = c * a" by auto


lemma mp_alloc_stm3_lm2_3: 
"\<not> level_empty (mem_pool_info Va p) (nat (free_l Va t)) \<Longrightarrow>
    inv Va \<Longrightarrow>
    alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<Longrightarrow>
    free_l Va t \<le> alloc_l Va t \<Longrightarrow>
    p \<in> mem_pools Va \<Longrightarrow>
    \<not> free_l Va t < 0 \<Longrightarrow>
    max_sz (mem_pool_info Va p) = ALIGN4 (max_sz (mem_pool_info Va p)) \<Longrightarrow>
    let fl = hd (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t))); mp = mem_pool_info Va p
    in \<exists>n<n_max mp * 4 ^ nat (free_l Va t). fl = buf mp + n * (max_sz mp div 4 ^ nat (free_l Va t)) \<Longrightarrow>
    hd (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)))
    < buf (mem_pool_info Va p) + n_max (mem_pool_info Va p) * max_sz (mem_pool_info Va p)" 
apply(subgoal_tac "nat (free_l Va t) < length (levels (mem_pool_info Va p))")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def Let_def)
apply(subgoal_tac "hd (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t))) \<ge> buf (mem_pool_info Va p)")
  prefer 2 apply(simp add: inv_def) using inv_buf_le_fl[of Va p "nat (free_l Va t)" 0]
    apply (simp add: hd_conv_nth level_empty_def)
apply (simp add: hd_conv_nth level_empty_def Let_def)
apply clarify

apply(subgoal_tac "max_sz (mem_pool_info Va p) mod (4 ^ nat (free_l Va t)) = 0")
  prefer 2 apply (metis ge_pow_mod_0 inv_mempool_info_def inv_def)
apply(subgoal_tac "n * (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t)) 
  < n_max (mem_pool_info Va p) * max_sz (mem_pool_info Va p)")
  prefer 2 apply(subgoal_tac "n_max (mem_pool_info Va p) * 4 ^ nat (free_l Va t) * (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t)) 
                      = n_max (mem_pool_info Va p) * max_sz (mem_pool_info Va p)") prefer 2
        using mp_alloc_stm3_lm2_3_1[of "max_sz (mem_pool_info Va p)" "4 ^ nat (free_l Va t)" "n_max (mem_pool_info Va p)"] apply auto[1]
  apply(subgoal_tac "n * (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t))
                     < (n_max (mem_pool_info Va p) * 4 ^ nat (free_l Va t)) * (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t))")
    prefer 2 apply (metis inv_mempool_info_def inv_def mp_alloc_stm3_lm2_inv_1_2 mult_less_mono1)
        apply linarith 
  
apply simp
done


lemma mp_alloc_stm3_lm2_5: 
  "\<not> level_empty (mem_pool_info Va p) (nat (free_l Va t)) \<Longrightarrow>
  inv Va \<Longrightarrow>
  alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<Longrightarrow>
  free_l Va t \<le> alloc_l Va t \<Longrightarrow>
  p \<in> mem_pools Va \<Longrightarrow>
  \<not> free_l Va t < 0 \<Longrightarrow>
  (hd (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t))) - buf (mem_pool_info Va p)) div
    (max_sz (mem_pool_info Va p) div 4 ^ nat (free_l Va t))
    < n_max (mem_pool_info Va p) * 4 ^ nat (free_l Va t)"
apply(subgoal_tac "nat (free_l Va t) < length (levels (mem_pool_info Va p))")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def Let_def)
apply(subgoal_tac "hd (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t))) \<ge> buf (mem_pool_info Va p)")
  prefer 2 apply(simp add: inv_def) using inv_buf_le_fl[of Va p "nat (free_l Va t)" 0]
  apply (simp add: hd_conv_nth level_empty_def)
apply (simp add: hd_conv_nth level_empty_def)
by (metis block_num_def inv_bitmap_freelist_fl_bnum_in inv_mempool_info_def length_greater_0_conv inv_def)

lemma mp_alloc_stm3_lm2_4:
  "inv Va \<and>
    p \<in> mem_pools Va \<and>
    free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)) \<noteq> [] \<Longrightarrow>
    nat (free_l Va t) < length (levels (mem_pool_info Va p)) \<Longrightarrow> NULL < hd (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)))"
using inv_imp_fl_lt0 apply(simp add:Let_def)
  by (simp add: hd_conv_nth)


lemma mp_alloc_stm3_lm2:
  "Va \<in> mp_alloc_precond1_70_2_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
    (*head_free_list (mem_pool_info Va p) (nat (free_l Va t)) \<noteq> NULL \<Longrightarrow>*)
    \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t)) \<Longrightarrow>
    (*{Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>, Va \<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
        mem_pool_info := (mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr>} \<inter>
    \<lbrace>NULL < \<acute>blk t\<rbrace> =
    {Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
          mem_pool_info := (mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr>} \<Longrightarrow>*)
    \<lbrace>let vb = Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                   mem_pool_info := (mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr>
     in \<acute>(=) (vb\<lparr>mem_pool_info :=
                    set_bit_allocating (mem_pool_info vb) p (nat (free_l vb t))
                     (block_num (mem_pool_info vb p) (blk vb t) (lsizes vb t ! nat (free_l vb t)))\<rparr>) \<and>
        \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))\<rbrace>
    \<subseteq> \<lbrace>\<acute>(allocating_node_update
           (\<lambda>_. \<acute>allocating_node(t \<mapsto>
               \<lparr>pool = p, level = nat (\<acute>free_l t), block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) (\<acute>lsizes t ! nat (\<acute>free_l t)),
                  data = \<acute>blk t\<rparr>)))
        \<in> \<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1 t p sz timeout\<rbrace>"
  apply(subgoal_tac "head_free_list (mem_pool_info Va p) (nat (free_l Va t)) \<noteq> NULL")
   prefer 2
   apply(subgoal_tac "(nat (free_l Va t)) < length (levels (mem_pool_info Va p))")
     prefer 2 apply(simp add:inv_def inv_mempool_info_def Let_def) apply force 
   apply(simp add:head_free_list_def level_empty_def) using mp_alloc_stm3_lm2_4 apply simp 
   
  apply clarsimp                                          
  apply(rule conjI) (* (Va, Va...) \<in> Mem_pool_alloc_guar t *)
    apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def)
    apply(rule disjI1)
    apply(rule conjI)
      apply clarify 
      apply(rule conjI) apply(simp add: rmhead_free_list_def head_free_list_def set_bit_def)
      apply(rule conjI) apply(simp add: rmhead_free_list_def head_free_list_def set_bit_def)
      apply(rule conjI) apply(simp add: rmhead_free_list_def head_free_list_def set_bit_def)
      apply(rule conjI) apply(simp add: rmhead_free_list_def head_free_list_def set_bit_def)
      apply(rule conjI) apply(simp add: rmhead_free_list_def head_free_list_def set_bit_def)
      apply clarify apply(simp add: rmhead_free_list_def head_free_list_def set_bit_def block_num_def)
        apply(case_tac "nat (free_l Va t) = i")
          using mp_alloc_stm3_lm2_1[of "mem_pool_info Va p" "nat (free_l Va t)" 
            "tl (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)))"
            "(hd (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t))) - buf (mem_pool_info Va p)) div
                                 lsizes Va t ! nat (free_l Va t)"] apply meson
          apply simp
    apply(rule conjI) (* invariant *)
      using mp_alloc_stm3_lm2_inv apply simp

      (* (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' s r) *)
      apply clarsimp apply(simp add:lvars_nochange_def)

  apply(rule conjI) (* invariant *)
    using mp_alloc_stm3_lm2_inv apply simp

  apply(rule conjI) apply clarsimp apply(simp add: rmhead_free_list_def head_free_list_def set_bit_def)
  apply(rule conjI) apply(simp add: rmhead_free_list_def head_free_list_def set_bit_def)
  apply(rule conjI) apply(simp add: rmhead_free_list_def head_free_list_def set_bit_def)
  apply(rule conjI) apply(simp add: rmhead_free_list_def head_free_list_def set_bit_def)
                        
  
  apply(simp add:block_num_def)
  apply(rule subst[where t="buf (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p (nat (free_l Va t))
          ((head_free_list (mem_pool_info Va p) (nat (free_l Va t)) -
            buf (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) div
           lsizes Va t ! nat (free_l Va t))
          p)" and s="buf (mem_pool_info Va p)"])
  apply(simp add:head_free_list_def rmhead_free_list_def set_bit_def) 
  apply(rule subst[where t="max_sz (set_bit_allocating ((mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) p
              (nat (free_l Va t))
              ((head_free_list (mem_pool_info Va p) (nat (free_l Va t)) -
                buf (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) div
               lsizes Va t ! nat (free_l Va t))
              p)" and s="max_sz (mem_pool_info Va p)"])
  apply(simp add:head_free_list_def rmhead_free_list_def set_bit_def) 
  apply(simp add:head_free_list_def)
  apply(subgoal_tac "lsizes Va t ! nat (free_l Va t) = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ (nat (free_l Va t))")
  prefer 2 apply auto[1]
  apply(subgoal_tac "max_sz (mem_pool_info Va p) = ALIGN4 (max_sz (mem_pool_info Va p))")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def Let_def)
    apply (metis align40 mod_mult_self1_is_0 semiring_normalization_rules(17)) 
  apply(subgoal_tac "let fl = hd (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t)));
                         mp = (mem_pool_info Va p) in
                      (\<exists>n.  n < n_max mp * (4 ^ (nat (free_l Va t))) 
                            \<and> fl = buf mp + n * (max_sz mp div (4 ^ (nat (free_l Va t)))))")
    prefer 2 apply(simp add:inv_def inv_bitmap_freelist_def level_empty_def Let_def)
    apply(subgoal_tac "(nat (free_l Va t)) < length (levels (mem_pool_info Va p))") 
    prefer 2 apply (simp add: inv_mempool_info_def Let_def) apply (smt in_set_conv_nth list.set_sel(1))
  apply(rule conjI) 
    apply (metis add_diff_cancel_left' div_mult_self_is_m mult_is_0 neq0_conv)
    
  apply(rule subst[where t="n_max (set_bit_allocating (\<lambda>a. if a = p then rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)) else mem_pool_info Va a)
              p (nat (free_l Va t))
              ((hd (free_list (levels (mem_pool_info Va p) ! nat (free_l Va t))) -
                buf (rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))) div
               lsizes Va t ! nat (free_l Va t))
              p)" and s="n_max (mem_pool_info Va p)"]) 
      apply(simp add:rmhead_free_list_def set_bit_def)

  apply(rule conjI) 
    using mp_alloc_stm3_lm2_5 apply metis
  using mp_alloc_stm3_lm2_3 apply(simp add:Let_def)
done


lemma "head_free_list (mem_pool_info Va p) (nat (free_l Va t)) \<noteq> NULL \<Longrightarrow> 
    {Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>, Va \<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
        mem_pool_info := (mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr>} \<inter>
    \<lbrace>NULL < \<acute>blk t\<rbrace> =
    {Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
          mem_pool_info := (mem_pool_info Va)(p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr>}"
by simp

lemma mp_alloc_stm3_lm1_1:
  "inv Va \<Longrightarrow> p \<in> mem_pools Va \<Longrightarrow> nat (free_l Va t) < length (levels (mem_pool_info Va p)) \<Longrightarrow>
  \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t)) \<Longrightarrow>
  {V. V = Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                mem_pool_info := (mem_pool_info Va)
                  (p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr> 
         \<and> blk V t \<noteq> NULL}
  ={V. V = Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                mem_pool_info := (mem_pool_info Va)
                  (p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr>}"
  apply(rule equalityI) apply(rule subsetI)
   apply clarsimp
  apply(rule subsetI)
  apply clarsimp 
  apply(simp add: head_free_list_def)
  by (simp add: level_empty_def mp_alloc_stm3_lm2_4)

lemma mp_alloc_stm3_lm1:
  "mp_alloc_precond1_70_2_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va} = {Va}
    \<Longrightarrow>  \<Gamma> \<turnstile>\<^sub>I Some (IF level_empty (\<acute>mem_pool_info p) (nat (\<acute>free_l t)) THEN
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
            FI) sat\<^sub>p [mp_alloc_precond1_70_2_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va}, 
                  {(s, t). s = t}, UNIV, \<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1 t p sz timeout]"
  (*apply simp *)
  apply(subgoal_tac "Va\<in>mp_alloc_precond1_70_2_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>")
    prefer 2 apply auto[1]
  apply(rule Seq[where mid="
    if level_empty (mem_pool_info Va p) (nat (free_l Va t)) then 
       {V. V = Va\<lparr>blk:=(blk Va)(t:=NULL)\<rparr> \<and> level_empty (mem_pool_info Va p) (nat (free_l Va t))}
     else
       {V. V = Va\<lparr>blk:=(blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
        mem_pool_info := (mem_pool_info Va)(p:=rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr>
         \<and> \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))}"])

  (* IF level_empty (\<acute>mem_pool_info p) (nat (\<acute>free_l t)) THEN
        \<acute>blk := \<acute>blk(t := NULL)
      ELSE *)
  apply(rule Cond)
    apply(simp add:stable_def) 

    (* \<acute>blk := \<acute>blk(t := NULL) *)
    apply(rule Basic)
      apply auto[1] apply simp apply(simp add:stable_def) apply(simp add:stable_def)

    (* ELSE ... *)
    apply(rule Seq[where mid="{V. V = Va\<lparr>blk:=(blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr> 
                                    \<and> \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))}"])
    apply(rule Basic)
      apply auto[1] apply simp apply(simp add:stable_def) apply(simp add:stable_def)
    apply(rule Basic)
      apply clarify 
      (* apply(subgoal_tac "\<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))")
        prefer 2 apply(simp add:level_empty_def) *)
      apply auto[1] apply simp apply(simp add:stable_def) apply(simp add:stable_def)

    apply simp

  (* IF \<acute>blk t \<noteq> NULL THEN ....... *)
  apply(rule Cond)
    apply(simp add:stable_def) 
    apply(case_tac "\<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))")
      prefer 2
      apply(subgoal_tac "{Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>, Va
                                  \<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                                     mem_pool_info := (mem_pool_info Va)
                                       (p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr>} \<inter>
                                 \<lbrace>\<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))\<rbrace> = {}")
      prefer 2 apply auto[1]
      using Emptyprecond[where P="Some (\<acute>mem_pool_info := set_bit_allocating \<acute>mem_pool_info p (nat (\<acute>free_l t)) 
                                (block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>free_l t))));;
            (* set the allocating node info of the thread *)
            \<acute>allocating_node := \<acute>allocating_node (t := Some \<lparr>pool = p, level = nat (\<acute>free_l t), 
                  block = (block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>free_l t)))), data = \<acute>blk t \<rparr>))"
                and rely="{(x,y). x=y}" and guar=UNIV 
                and post="\<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1 t p sz timeout"] 
        apply meson apply auto[1]

      apply(rule subst[where t= "(if level_empty (mem_pool_info Va p) (nat (free_l Va t))
                                  then \<lbrace>\<acute>(=) (Va\<lparr>blk := (blk Va)(t := NULL)\<rparr>) \<and> level_empty (mem_pool_info Va p) (nat (free_l Va t))\<rbrace>
                                  else \<lbrace>\<acute>(=) (Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                                                    mem_pool_info := (mem_pool_info Va)
                                                      (p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr>) \<and>
                                        \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))\<rbrace>) \<inter>
                                 \<lbrace>\<acute>blk t \<noteq>
                                  NULL\<rbrace>" and s = "{V. V = Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                                                    mem_pool_info := (mem_pool_info Va)
                                                      (p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr> 
                                             \<and> \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))
                                             \<and> blk V t \<noteq> NULL}"])
        apply auto[1]
      apply(rule subst[where t= "{V. V = Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                                                    mem_pool_info := (mem_pool_info Va)
                                                      (p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr> 
                                             \<and> \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))
                                             \<and> blk V t \<noteq> NULL}" and s = "{V. V = Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                                                    mem_pool_info := (mem_pool_info Va)
                                                      (p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr> 
                                             \<and> \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))}"])
      apply(subgoal_tac "(nat (free_l Va t)) < length (levels (mem_pool_info Va p))")
          prefer 2 apply(simp add:inv_def inv_mempool_info_def Let_def) apply force 
      apply simp
      using mp_alloc_stm3_lm1_1 apply force
      (*apply simp*)
      apply(rule Seq[where mid="
        {V. let vb = Va\<lparr>blk := (blk Va)(t := head_free_list (mem_pool_info Va p) (nat (free_l Va t))),
                        mem_pool_info := (mem_pool_info Va) (p := rmhead_free_list (mem_pool_info Va p) (nat (free_l Va t)))\<rparr> 
            in V = vb\<lparr> mem_pool_info := set_bit_allocating (mem_pool_info vb) p (nat (free_l vb t))
                           (block_num (mem_pool_info vb p) (blk vb t) ((lsizes vb t)!(nat (free_l vb t))))\<rparr>
               \<and> \<not> level_empty (mem_pool_info Va p) (nat (free_l Va t))}"])
      apply(rule Basic) apply clarsimp
        apply simp apply(simp add:stable_def) apply(simp add:stable_def)
      apply(rule Basic)
        using mp_alloc_stm3_lm2 apply meson
        apply simp apply(simp add:stable_def) 
          using stable_id2[of "\<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1 t p sz timeout"]
          apply meson

    apply(unfold Skip_def)
    apply(rule Basic) 
      using mp_alloc_stm3_lm3 apply meson
      apply simp apply(simp add:stable_def)
        using stable_id2[of "\<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1 t p sz timeout"]
          apply meson
      apply simp
      
done


lemma mp_alloc_stm3_lm:
"\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> ATOMIC        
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
        END) 
      sat\<^sub>p [mp_alloc_precond1_70_2_2 t p sz timeout, Mem_pool_alloc_rely t, Mem_pool_alloc_guar t, 
            mp_alloc_precond2_1 t p sz timeout]"
  apply(simp add:stm_def)
  apply(rule Await)
    using mp_alloc_precond1_70_2_2_stb apply simp
    using mp_alloc_precond2_1_stb apply simp
    apply(clarify)
    apply(rule Await)
      using stable_id2 apply fast using stable_id2 apply fast
      
      apply clarify 
      apply(case_tac "V = Va") prefer 2 apply simp using Emptyprecond apply auto[1] 
      apply simp
      apply(case_tac "mp_alloc_precond1_70_2_2 t p sz timeout 
        \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va} = {}")
        using Emptyprecond apply auto[1]
        apply(subgoal_tac "mp_alloc_precond1_70_2_2 t p sz timeout 
                            \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va} = {Va}") 
          prefer 2 using int1_eq[where P="mp_alloc_precond1_70_2_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>"] apply meson
        using mp_alloc_stm3_lm1[of t p timeout sz] apply auto[1]
done

term "mp_alloc_precond1_70_2_2 t p sz timeout"
term "mp_alloc_precond2_1 t p sz timeout"

subsection\<open>stm4\<close>

abbreviation "mp_alloc_precond2_1_1_loopinv_0 t p sz tm \<equiv> 
  mp_alloc_precond2_1_1_loopinv t p sz tm \<inter> \<lbrace>\<acute>from_l t < \<acute>alloc_l t\<rbrace>"

(*abbreviation "mp_alloc_precond2_1_1_loopinv_0' t p sz tm \<equiv> 
  mp_alloc_precond1_70_2_2 t p sz tm  \<inter> -\<lbrace>\<acute>blk t = NULL\<rbrace> 
    \<inter> \<lbrace>\<acute>from_l t \<le> \<acute>alloc_l t \<and> \<acute>allocating_node t = Some \<lparr>pool = p, level = nat (\<acute>from_l t), 
                            block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>from_l t))), 
                            data = \<acute>blk t \<rparr> \<rbrace> \<inter> \<lbrace>\<acute>from_l t < \<acute>alloc_l t\<rbrace>"
*)


(* mp_alloc_precond1_70_2_2 t p sz tm  *)

lemma mp_alloc_precond2_1_1_loopinv_0_stb: "stable (mp_alloc_precond2_1_1_loopinv_0 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond2_1_1_loopinv_stb apply auto[1]
  apply(simp add:stable_def) apply clarify 
  apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
  apply(case_tac "x=y") apply auto[1] apply clarify 
    apply(simp add: block_num_def lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
done

abbreviation "mp_alloc_precond2_1_1_loopinv_1' t p sz tm \<equiv> 
  mp_alloc_precond2_1_1 t p sz tm \<inter> \<lbrace>\<acute>from_l t \<le> \<acute>alloc_l t \<and> \<acute>from_l t \<ge> \<acute>free_l t
          \<and> \<acute>allocating_node t = Some \<lparr>pool = p, level = nat (\<acute>from_l t + 1), 
                                  block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>from_l t + 1))), 
                                  data = \<acute>blk t \<rparr> \<rbrace>"

abbreviation "mp_alloc_precond2_1_1_loopinv_1 t p sz tm \<equiv> 
  {s. inv s} \<inter> \<lbrace>\<acute>freeing_node t = None\<rbrace> \<inter> \<lbrace>p \<in> \<acute>mem_pools \<and> tm \<ge> -1\<rbrace> \<inter> mp_alloc_precond7_ext t p sz tm \<inter> \<lbrace>\<not> \<acute>rf t\<rbrace> 
  \<inter> mp_alloc_precond1_70_ext t p sz tm \<inter> - \<lbrace>\<acute>alloc_l t < 0\<rbrace> 
  \<inter> - \<lbrace>\<acute>free_l t < 0\<rbrace> \<inter> -\<lbrace>\<acute>blk t = NULL\<rbrace> \<inter> \<lbrace>\<acute>from_l t < \<acute>alloc_l t\<rbrace> 
  \<inter> \<lbrace>\<acute>from_l t \<le> \<acute>alloc_l t \<and> \<acute>from_l t \<ge> \<acute>free_l t
          \<and> \<acute>allocating_node t = Some \<lparr>pool = p, level = nat (\<acute>from_l t + 1), 
                                  block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>from_l t + 1))), 
                                  data = \<acute>blk t \<rparr>
    \<and> \<acute>alloc_memblk_data_valid p (the (\<acute>allocating_node t))
        \<and> (\<exists>n. n < n_max (\<acute>mem_pool_info p) * (4 ^ (nat (\<acute>from_l t + 1))) 
              \<and> \<acute>blk t = buf (\<acute>mem_pool_info p) + n * (max_sz (\<acute>mem_pool_info p) div (4 ^ (nat (\<acute>from_l t + 1))))) \<rbrace>"

term "mp_alloc_precond2_1_1_loopinv_0 t p sz tm"
term "mp_alloc_precond2_1_1_loopinv_1 t p sz tm"
term "mp_alloc_precond2_1_1_loopinv_1' t p sz tm"


lemma mp_alloc_precond2_1_1_loopinv_1'_stb: "stable (mp_alloc_precond2_1_1_loopinv_1' t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2)
  using mp_alloc_precond2_1_1_stb apply auto[1]
  apply(simp add:stable_def) apply clarify 
  apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
  apply(case_tac "x=y") apply auto[1] apply clarify 
    apply(simp add: block_num_def lvars_nochange_rel_def lvars_nochange_def gvars_conf_stable_def gvars_conf_def)
done

lemma mp_alloc_precond2_1_1_loopinv_1_stb: "stable (mp_alloc_precond2_1_1_loopinv_1 t p sz tm) (Mem_pool_alloc_rely t)"
  apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  apply(rule stable_int2) apply(rule stable_int2) apply(rule stable_int2)
  apply(rule stable_int2)
  apply (simp add: stable_inv_alloc_rely1)
  apply (simp add: mp_alloc_freenode_stb)
  apply (simp add: mp_alloc_precond1_ext_stb)
  apply (simp add: mp_alloc_precond7_ext_stb)
  apply (simp add: mp_alloc_precond1_0_ext_stb)
  using mp_alloc_precond1_70_ext_stb apply blast
  apply (simp add: mp_alloc_precond1_70_2_ext_stb)
  apply (simp add: mp_alloc_precond1_70_2_2_ext_stb) 
  using mp_alloc_precond2_1_1_ext_stb apply blast 
  apply(simp add:stable_def) apply clarify 
  apply(simp add:Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt

  apply(simp add:stable_def) apply clarify 
  apply(subgoal_tac "buf (mem_pool_info x p) = buf (mem_pool_info y p)")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def) apply metis
  apply(subgoal_tac "from_l x t + 1 = from_l y t + 1")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "max_sz (mem_pool_info x p) = max_sz (mem_pool_info y p)")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def) apply metis
  apply(subgoal_tac "blk x t = blk y t")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "allocating_node x t = allocating_node y t")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "lsizes x t = lsizes y t")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) apply smt
  apply(subgoal_tac "n_max (mem_pool_info x p) = n_max (mem_pool_info y p)")
    prefer 2 apply(simp add: Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def) apply metis
  apply(subgoal_tac "block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (from_l x t + 1))
                      = block_num (mem_pool_info y p) (blk y t) (lsizes y t ! nat (from_l y t + 1))")
    prefer 2 apply(simp add: block_num_def Mem_pool_alloc_rely_def lvars_nochange_rel_def lvars_nochange_def) 
  apply(case_tac "x=y") apply auto[1]
  apply(simp add:Mem_pool_alloc_rely_def gvars_conf_stable_def gvars_conf_def lvars_nochange_rel_def lvars_nochange_def) 
    apply smt
    
done

abbreviation "mp_alloc_stm4_pre_precond1 Va t p \<equiv> 
  Va\<lparr>bn := (bn Va) (t := block_num (mem_pool_info Va p) (blk Va t) ((lsizes Va t)!(nat (from_l Va t))))\<rparr>"
abbreviation "mp_alloc_stm4_pre_precond2 Va t p \<equiv> 
  Va\<lparr>mem_pool_info := set_bit_divide (mem_pool_info Va) p (nat (from_l Va t)) (bn Va t)\<rparr>"
abbreviation "mp_alloc_stm4_pre_precond3 Va t p \<equiv> 
  Va\<lparr>mem_pool_info := set_bit_allocating (mem_pool_info Va) p (nat (from_l Va t + 1)) (4 * bn Va t)\<rparr>"
abbreviation "mp_alloc_stm4_pre_precond4 Va t p \<equiv> 
  Va\<lparr>allocating_node := (allocating_node Va)(t := Some \<lparr>pool = p, level = nat (from_l Va t + 1), 
            block = 4 * bn Va t, data = blk Va t \<rparr>)\<rparr>"
abbreviation "mp_alloc_stm4_pre_precond5 Va t p \<equiv> Va\<lparr>i := (i Va) (t := 1)\<rparr>"

definition "mp_alloc_stm4_pre_precond_f Va t p  (* we use definition here. abbreviation leads slow parsing in lemmas *)
   \<equiv> mp_alloc_stm4_pre_precond5 
      (mp_alloc_stm4_pre_precond4 
      (mp_alloc_stm4_pre_precond3 
      (mp_alloc_stm4_pre_precond2 
      (mp_alloc_stm4_pre_precond1 Va t p) t p) t p) t p) t p"

abbreviation "mp_alloc_stm4_loopinv Va t mp
  \<equiv> {V. cur V = cur Va \<and> tick V = tick Va \<and> thd_state V = thd_state Va \<and> (V,Va)\<in>gvars_conf_stable 
        \<and> (\<forall>p. p \<noteq> mp \<longrightarrow> mem_pool_info V p = mem_pool_info Va p)
        \<and> wait_q (mem_pool_info V mp) = wait_q (mem_pool_info Va mp)
        \<and> (\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' V Va)
        \<and> (\<forall>jj. jj \<noteq> nat (from_l Va t + 1) \<longrightarrow> levels (mem_pool_info V mp) ! jj = levels (mem_pool_info Va mp) ! jj)
        \<and> (bits (levels (mem_pool_info V mp) ! nat (from_l Va t + 1)) 
            = list_updates_n (bits (levels (mem_pool_info Va mp) ! nat (from_l Va t + 1))) (bn Va t * 4 + 1) (i V t - 1) FREE)
        \<and> (free_list (levels (mem_pool_info V mp) ! nat (from_l Va t + 1)) 
            = inserts (map (\<lambda>ii. (lsizes Va t) ! (nat (from_l Va t + 1))  * ii + blk V t) [1..<i V t]) 
                (free_list (levels (mem_pool_info Va mp) ! nat (from_l Va t + 1))))      
        \<and> j V = j Va \<and> ret V = ret Va \<and> endt V = endt Va \<and> rf V = rf Va \<and> tmout V = tmout Va
        \<and> lsizes V = lsizes Va \<and> alloc_l V = alloc_l Va \<and> free_l V = free_l Va 
        \<and> from_l V = from_l Va \<and> blk V = blk Va \<and> nodev V = nodev Va 
        \<and> bn V = bn Va \<and> alloc_lsize_r V = alloc_lsize_r Va \<and> lvl V = lvl Va \<and> bb V = bb Va
        \<and> block_pt V = block_pt Va \<and> th V = th Va \<and> need_resched V = need_resched Va
        \<and> mempoolalloc_ret V = mempoolalloc_ret Va \<and> freeing_node V = freeing_node Va 
        \<and> allocating_node V = allocating_node Va
        \<and> i V t > 0 \<and> i V t \<le> 4}"

lemma in_mp_alloc_stm4_loopinv: "i V t = 1 \<Longrightarrow> V \<in> mp_alloc_stm4_loopinv V t mp"
  apply simp
  apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
  apply(rule conjI) apply(simp add:lvars_nochange_def)
  apply(simp add:inserts_def)
done

abbreviation "mp_alloc_stm4_while_precond1 V t p \<equiv> 
  V\<lparr>lbn := (lbn V) (t := 4 * bn V t + i V t)\<rparr>"
abbreviation "mp_alloc_stm4_while_precond2 V t p \<equiv> 
  V\<lparr>lsz := (lsz V) (t := lsizes V t ! nat (from_l V t + 1))\<rparr>"
abbreviation "mp_alloc_stm4_while_precond3 V t p \<equiv> 
  V\<lparr>block2 := (block2 V) (t := lsz V t * i V t + blk V t)\<rparr>"
abbreviation "mp_alloc_stm4_while_precond4 V t p \<equiv> 
  V\<lparr>mem_pool_info := set_bit_free (mem_pool_info V) p (nat (from_l V t + 1)) (lbn V t)\<rparr>"
abbreviation "mp_alloc_stm4_while_precond5 V t p \<equiv> 
  V\<lparr>mem_pool_info := (mem_pool_info V) (p := append_free_list (mem_pool_info V p) (nat (from_l V t + 1)) (block2 V t))\<rparr>"

lemma mp_alloc_stm4_pre_in:
  "{mp_alloc_stm4_while_precond4 
    (mp_alloc_stm4_while_precond3 
    (mp_alloc_stm4_while_precond2 
    (mp_alloc_stm4_while_precond1 V t p) t p) t p) t p} \<inter>
      \<lbrace>block_fits (\<acute>mem_pool_info p) (\<acute>block2 t) (\<acute>lsz t)\<rbrace>
    \<subseteq> \<lbrace>\<acute>mp_alloc_stm4_while_precond5 t p
        \<in> {mp_alloc_stm4_while_precond5 
            (mp_alloc_stm4_while_precond4 
            (mp_alloc_stm4_while_precond3 
            (mp_alloc_stm4_while_precond2 
            (mp_alloc_stm4_while_precond1 V t p) t p) t p) t p) t p}\<rbrace>"
by auto

lemma mp_alloc_stm4_lsizes: "lsizes Va t = lsizes (mp_alloc_stm4_pre_precond_f Va t p) t"
  by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_pre_froml: "from_l Va t = from_l (mp_alloc_stm4_pre_precond_f Va t p) t"
  by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_pre_buf: "buf (mem_pool_info Va q) = buf (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) q)"
  by (simp add:mp_alloc_stm4_pre_precond_f_def set_bit_def)

lemma mp_alloc_stm4_nmax: "n_max (mem_pool_info Va q) = n_max (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) q)"
  by (simp add:mp_alloc_stm4_pre_precond_f_def set_bit_def)

lemma mp_alloc_stm4_pre_maxsz: "max_sz (mem_pool_info Va q) = max_sz (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) q)"
  by (simp add:mp_alloc_stm4_pre_precond_f_def set_bit_def)

lemma mp_alloc_stm4_blk: "blk Va = blk (mp_alloc_stm4_pre_precond_f Va t p)"
  by (simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_blockfit_help_1:
  "p \<in> mem_pools Va \<Longrightarrow> inv Va \<Longrightarrow> 
  (\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii) \<Longrightarrow>
  length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<Longrightarrow> 
  ALIGN4 (max_sz (mem_pool_info Va p)) = max_sz (mem_pool_info Va p) \<Longrightarrow>
  Suc (nat (from_l Va t)) < length (lsizes Va t) \<Longrightarrow>
  max_sz (mem_pool_info Va p) = 4 ^ nat (from_l Va t) * lsizes Va t ! nat (from_l Va t)"
  apply(simp add:inv_def inv_mempool_info_def) 
  apply(subgoal_tac "\<exists>n>0. max_sz (mem_pool_info Va p) = 4 * n * 4 ^ n_levels (mem_pool_info Va p)")
    prefer 2 apply meson
  apply(subgoal_tac "max_sz (mem_pool_info Va p) mod (4 ^ nat (from_l Va t)) = 0")
    prefer 2 apply clarsimp using ge_pow_mod_0[of "nat (from_l Va t)" "n_levels (mem_pool_info Va p)"] apply auto[1]
  using mod0_div_self[of "max_sz (mem_pool_info Va p)" "4 ^ nat (from_l Va t)"] apply simp
done

lemma mp_alloc_stm4_blockfit_help_2:
  "ii \<ge> 0 \<Longrightarrow> (a::nat) mod 4 ^ nat (ii+1) = 0 \<Longrightarrow> a div 4 ^ nat (ii+1) * 4 = a div 4 ^ (nat ii)"
  apply(subgoal_tac "nat (ii+1) = nat ii + 1") prefer 2 apply auto[1]
  by auto


lemma mp_alloc_stm4_blockfit_help3:
  "inv Va \<Longrightarrow> 
    p \<in> mem_pools Va \<Longrightarrow>
    nmax > 0 \<Longrightarrow>
    maxsz mod frml = 0 \<Longrightarrow>
    n < nmax * frml \<Longrightarrow>
       blk Va t = buf (mem_pool_info Va p) + n * (maxsz div frml) \<Longrightarrow>
       maxsz div frml + blk Va t
       \<le> nmax * maxsz + buf (mem_pool_info Va p)"
apply(case_tac "n = 0")
apply (metis (no_types, lifting) Nat.add_0_right add_le_mono1 div_le_dividend div_mult_self1_is_m le_trans mult_is_0)

apply(subgoal_tac "blk Va t \<le> buf (mem_pool_info Va p) + (nmax * frml - 1) * (maxsz div frml)")
  prefer 2 apply auto[1]
by (smt add.left_commute add_diff_cancel_left' le_diff_conv mp_alloc_stm3_lm2_3_1 mult_eq_if nat_add_left_cancel_le not_less_zero) 
 

lemma mp_alloc_stm4_blockfit_help4:
"inv Va \<and>
  p \<in> mem_pools Va \<and>
  length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<and>
  alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<and>
  from_l Va t < alloc_l Va t \<and>
  \<not> free_l Va t < OK \<and>
  free_l Va t \<le> from_l Va t \<Longrightarrow>
  ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t + 1) * 4 = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t)"
apply(subgoal_tac "ALIGN4 (max_sz (mem_pool_info Va p)) mod 4 ^ nat (from_l Va t + 1) = 0")
prefer 2  
  apply(rule subst[where t="ALIGN4 (max_sz (mem_pool_info Va p))" and s="max_sz (mem_pool_info Va p)"])
  apply (metis inv_maxsz_align4)  
  apply(subgoal_tac "nat (from_l Va t + 1) < n_levels (mem_pool_info Va p)") 
    prefer 2  apply (smt nat_less_iff)  
apply(simp add:inv_def inv_mempool_info_def Let_def)
apply(subgoal_tac "n_levels (mem_pool_info Va p) = length (levels (mem_pool_info Va p))") 
  prefer 2 apply simp 
apply (metis ge_pow_mod_0)
apply(rule mp_alloc_stm4_blockfit_help_2)
apply (metis int_nat_eq linorder_not_less nat_int neq0_conv zless_nat_conj) 
apply simp
done

lemma mp_alloc_stm4_blockfit_help:
  "Va \<in> mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<and> ii < 4
    \<Longrightarrow> block_fits (mem_pool_info Va p) (lsizes Va t ! nat (from_l Va t + 1) * ii + blk Va t) 
                   (lsizes Va t ! nat (from_l Va t + 1))"
  apply(simp add:block_fits_def block_num_def buf_size_def)

  apply(case_tac "alloc_l Va t = ETIMEOUT \<and> free_l Va t = ETIMEOUT \<and> length (lsizes Va t) = Suc NULL")
    apply simp apply simp

  apply(subgoal_tac "lsizes Va t ! nat (from_l Va t + 1) = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t + 1)")
    prefer 2 apply(subgoal_tac "nat (from_l Va t + 1) < length (lsizes Va t)")
        prefer 2 apply (smt nat_less_iff) 
      apply simp
  apply(subgoal_tac "lsizes Va t ! nat (from_l Va t) = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t)")
    prefer 2 apply(subgoal_tac "nat (from_l Va t) < length (lsizes Va t)")
        prefer 2 apply (smt nat_less_iff) 
      apply simp

  apply(rule subst[where t="lsizes Va t ! nat (from_l Va t + 1) * ii + blk Va t + lsizes Va t ! nat (from_l Va t + 1)"
                        and s="ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t + 1) * ii + blk Va t + ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t + 1)"])
    apply simp
  apply(subgoal_tac "(blk Va t - buf (mem_pool_info Va p)) div lsizes Va t ! nat (from_l Va t) 
                    < n_max (mem_pool_info Va p) * 4 ^  nat (from_l Va t)")
    prefer 2 apply force
  apply(subgoal_tac "blk Va t \<ge> buf (mem_pool_info Va p)") 
    prefer 2 apply force
  apply(subgoal_tac "(blk Va t - buf (mem_pool_info Va p)) mod (ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t)) = 0")
    prefer 2 apply (metis diff_add_inverse inv_maxsz_align4 mod_mult_self2_is_0) 
  
  apply(subgoal_tac "ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t + 1) * ii + blk Va t +
    ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t + 1) 
    \<le> ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t + 1) * 4 + blk Va t")
    prefer 2 apply simp

  apply(subgoal_tac "ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t + 1) * 4
                       = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t)")
    prefer 2 using mp_alloc_stm4_blockfit_help4 apply simp

  apply(subgoal_tac "ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t) + blk Va t 
                    \<le> n_max (mem_pool_info Va p) * max_sz (mem_pool_info Va p) + buf (mem_pool_info Va p)")
    apply simp
  apply clarify
  apply(subgoal_tac "n_max (mem_pool_info Va p) > 0")
    prefer 2 apply (metis gr0I mult_is_0 not_less_zero) 
  apply(subgoal_tac "max_sz (mem_pool_info Va p) mod 4 ^ nat (from_l Va t) = 0")
    prefer 2 apply(subgoal_tac "\<exists>n>0. max_sz (mem_pool_info Va p) = (4 * n) * (4 ^ n_levels (mem_pool_info Va p))")
      prefer 2 apply (metis inv_mempool_info_def inv_def)
    apply (smt ge_pow_mod_0 of_nat_less_imp_less zless_nat_conj zless_nat_eq_int_zless) 
  
  using mp_alloc_stm4_blockfit_help3[of Va p "n_max (mem_pool_info Va p)" "max_sz (mem_pool_info Va p)" "4 ^ nat (from_l Va t)" _ t]
  by (metis inv_maxsz_align4)



lemma "a \<ge> b \<Longrightarrow> c * d \<ge> e \<Longrightarrow> (a::nat) - b \<le> c * d - e \<Longrightarrow> a + e - b \<le> c * d"
  by (simp add: Nat.le_diff_conv2)

lemma "a + b > c \<Longrightarrow> a + b - c \<le> d \<Longrightarrow> e + f < b \<Longrightarrow> e + a + f - Suc c < d"
  by simp


lemma "(x::nat) > y \<Longrightarrow> \<exists>n. (4::nat) ^ x = 4 ^ y * n" 
  apply(subgoal_tac "4 ^ x = 4 ^ y * 4 ^ (x - y)") prefer 2 apply auto
  by (metis add_diff_inverse_nat less_imp_le_nat not_less power_add)



lemma int_empt1: "(\<forall>v. v \<in> P \<longrightarrow> v \<notin> Q) \<Longrightarrow> P \<inter> Q = {}" by auto

lemma mp_alloc_stm4_blockfit1_1:
  "allocating_node Va t =
    Some \<lparr>pool = p, level = nat (from_l Va t), block = block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)),
            data = blk Va t\<rparr> \<and> data (the (allocating_node Va t)) = buf (mem_pool_info Va p) +
    block (the (allocating_node Va t)) * (max_sz (mem_pool_info Va p) div 4 ^ level (the (allocating_node Va t)))
  \<and> block (the (allocating_node Va t)) < n_max (mem_pool_info Va p) * 4 ^ level (the (allocating_node Va t)) \<Longrightarrow>
  alloc_blk_valid Va p (nat (from_l Va t)) (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) (blk Va t)"
  apply(simp add:block_num_def) apply auto
done

lemma mp_alloc_stm4_blockfit1:
  "Va \<in> mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
   V \<in> mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p \<inter> \<lbrace>\<acute>i t < 4\<rbrace> \<Longrightarrow>
   \<forall>v. v \<in> {mp_alloc_stm4_while_precond4 
        (mp_alloc_stm4_while_precond3 
        (mp_alloc_stm4_while_precond2 
        (mp_alloc_stm4_while_precond1 V t p) t p) t p) t p} \<longrightarrow>
      v \<notin> - \<lbrace>block_fits (\<acute>mem_pool_info p) (\<acute>block2 t) (\<acute>lsz t)\<rbrace>"
apply simp
  apply(simp add:block_fits_def buf_size_def set_bit_def)
  apply(subgoal_tac "lsizes (mp_alloc_stm4_pre_precond_f Va t p) t = lsizes Va t")
    prefer 2 using mp_alloc_stm4_lsizes apply metis
  apply(subgoal_tac "from_l (mp_alloc_stm4_pre_precond_f Va t p) t = from_l Va t") 
    prefer 2 using mp_alloc_stm4_pre_froml apply metis
  apply(subgoal_tac "buf (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) = buf (mem_pool_info Va p)") 
    prefer 2 using mp_alloc_stm4_pre_buf apply metis
  apply(subgoal_tac "n_max (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) = n_max (mem_pool_info Va p)") 
    prefer 2 using mp_alloc_stm4_nmax apply metis
  apply(subgoal_tac "max_sz (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) = max_sz (mem_pool_info Va p)") 
    prefer 2 using mp_alloc_stm4_pre_maxsz apply metis
  apply(subgoal_tac "blk (mp_alloc_stm4_pre_precond_f Va t p) = blk Va") 
    prefer 2 using mp_alloc_stm4_blk apply metis
  
  apply(subgoal_tac "buf (mem_pool_info V p) = buf (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p)")
    prefer 2 apply (simp add:gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "n_max (mem_pool_info V p) = n_max (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p)")
    prefer 2 apply (simp add:gvars_conf_stable_def gvars_conf_def)
  apply(subgoal_tac "max_sz (mem_pool_info V p) = max_sz (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p)")
    prefer 2 apply (simp add:gvars_conf_stable_def gvars_conf_def)
  
  apply(rule subst[where t="buf (mem_pool_info V p)" and s="buf (mem_pool_info Va p)"]) apply simp
  apply(rule subst[where t="n_max (mem_pool_info V p)" and s="n_max (mem_pool_info Va p)"]) apply simp
  apply(rule subst[where t="max_sz (mem_pool_info V p)" and s="max_sz (mem_pool_info Va p)"]) apply simp
  apply(rule subst[where t="lsizes (mp_alloc_stm4_pre_precond_f Va t p) t" and s="lsizes Va t"]) apply simp
  apply(rule subst[where t="from_l (mp_alloc_stm4_pre_precond_f Va t p) t" and s="from_l Va t"]) apply simp
  apply(rule subst[where t="blk (mp_alloc_stm4_pre_precond_f Va t p)" and s="blk Va"]) apply simp

  using mp_alloc_stm4_blockfit_help [of Va t p timeout sz "i V t"] apply(unfold block_fits_def buf_size_def) apply simp
  apply(case_tac "alloc_l Va t = ETIMEOUT \<and> free_l Va t = ETIMEOUT \<and> length (lsizes Va t) = Suc NULL")
    apply simp
  apply simp 
  apply(subgoal_tac "alloc_blk_valid Va p (nat (from_l Va t)) (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) (blk Va t)")
    prefer 2 using mp_alloc_stm4_blockfit1_1[of Va t p] apply argo apply metis
done

(* axiomatization where mp_alloc_stm4_blockfit: *)
lemma mp_alloc_stm4_blockfit:
  "Va \<in> mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
   V \<in> mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p \<inter> \<lbrace>\<acute>i t < 4\<rbrace> \<Longrightarrow>
      {mp_alloc_stm4_while_precond4 
        (mp_alloc_stm4_while_precond3 
        (mp_alloc_stm4_while_precond2 
        (mp_alloc_stm4_while_precond1 V t p) t p) t p) t p} \<inter>
            - \<lbrace>block_fits (\<acute>mem_pool_info p) (\<acute>block2 t) (\<acute>lsz t)\<rbrace> = {}"
  using mp_alloc_stm4_blockfit1[of Va t p timeout sz V] 
  int_empt1[of "{mp_alloc_stm4_while_precond4 
        (mp_alloc_stm4_while_precond3 
        (mp_alloc_stm4_while_precond2 
        (mp_alloc_stm4_while_precond1 V t p) t p) t p) t p}" "- \<lbrace>block_fits (\<acute>mem_pool_info p) (\<acute>block2 t) (\<acute>lsz t)\<rbrace>"]
  apply meson
  
done

term "mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>"

term "mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>"
term "mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p \<inter> \<lbrace>\<acute>i t < 4\<rbrace>"
term "{mp_alloc_stm4_while_precond4 
        (mp_alloc_stm4_while_precond3 
        (mp_alloc_stm4_while_precond2 
        (mp_alloc_stm4_while_precond1 V t p) t p) t p) t p} \<inter>
            - \<lbrace>block_fits (\<acute>mem_pool_info p) (\<acute>block2 t) (\<acute>lsz t)\<rbrace>"


lemma mp_alloc_stm4_inv_mif_buf: "buf (mem_pool_info Va pa) = buf (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa)"
  apply(simp add:mp_alloc_stm4_pre_precond_f_def)
  apply(simp add: set_bit_def)
done

lemma mp_alloc_stm4_inv_mif_mxsz: "max_sz (mem_pool_info Va pa) = max_sz (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa)"
  apply(simp add:mp_alloc_stm4_pre_precond_f_def)
  apply(simp add: set_bit_def)
done

lemma mp_alloc_stm4_inv_mif_nmax: "n_max (mem_pool_info Va pa) = n_max (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa)"
  apply(simp add:mp_alloc_stm4_pre_precond_f_def)
  apply(simp add: set_bit_def)
done

lemma mp_alloc_stm4_inv_mif_nlvls: "n_levels (mem_pool_info Va pa) = n_levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa)"
  apply(simp add:mp_alloc_stm4_pre_precond_f_def)
  apply(simp add: set_bit_def)
done

lemma mp_alloc_stm4_inv_mif_len: "length (levels (mem_pool_info Va pa)) = length (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa))"
  apply(simp add:mp_alloc_stm4_pre_precond_f_def)
  apply(simp add: set_bit_def)
done

lemma mp_alloc_stm4_inv_bits_len: "length (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa) ! ii))
        = length (bits (levels (mem_pool_info Va pa) ! ii))"
  
  apply(simp add:mp_alloc_stm4_pre_precond_f_def)
  apply(case_tac "p \<noteq> pa") apply(simp add: set_bit_def)
  apply simp
  apply(case_tac "nat (from_l Va t) = ii") apply simp
    apply (metis set_bit_prev_len set_bit_prev_len2)
  by (metis set_bit_prev_len set_bit_prev_len2)


lemma inserts_comm:
"inserts ilst lst @ [v] = inserts (ilst @ [v]) lst"
  by (simp add: inserts_def)


lemma mp_alloc_stm4_while_isucc'':
"nat (from_l Vb t + 1) < length (levels (mem_pool_info Vb p)) \<Longrightarrow>
  V \<in> mp_alloc_stm4_loopinv Vb t p \<inter> \<lbrace>\<acute>i t < 4\<rbrace> \<Longrightarrow>
  i V t > 0 \<Longrightarrow>
  \<Gamma> \<turnstile>\<^sub>I Some (\<acute>i := \<acute>i(t := Suc (\<acute>i t))) sat\<^sub>p 
    [{mp_alloc_stm4_while_precond5 
      (mp_alloc_stm4_while_precond4 
      (mp_alloc_stm4_while_precond3 
      (mp_alloc_stm4_while_precond2 
      (mp_alloc_stm4_while_precond1 V t p) t p) t p) t p) t p}, 
    {(s, t). s = t}, UNIV, mp_alloc_stm4_loopinv Vb t p]"
apply(rule Basic)

apply clarsimp
apply(rule conjI)
  apply(simp add:gvars_conf_stable_def gvars_conf_def) apply clarsimp
  apply(rule conjI) apply clarsimp
    apply(rule conjI) apply(simp add:append_free_list_def set_bit_def)
    apply(rule conjI) apply(simp add:append_free_list_def set_bit_def)
    apply(rule conjI) apply(simp add:append_free_list_def set_bit_def)
    apply(rule conjI) apply(simp add:append_free_list_def set_bit_def)
    apply(rule conjI) apply(simp add:append_free_list_def set_bit_def)
      apply clarsimp  apply(simp add:append_free_list_def set_bit_def)
      apply(case_tac "ia \<noteq> nat (from_l Vb t + 1)") apply auto[1]
      apply(case_tac "ia < length (levels (mem_pool_info Vb p))") apply fastforce apply fastforce
  apply clarsimp
    apply(rule conjI) apply(simp add:append_free_list_def set_bit_def)
    apply(rule conjI) apply(simp add:append_free_list_def set_bit_def)
    apply(rule conjI) apply(simp add:append_free_list_def set_bit_def)
    apply(rule conjI) apply(simp add:append_free_list_def set_bit_def)
    apply(rule conjI) apply(simp add:append_free_list_def set_bit_def)
      apply clarsimp  apply(simp add:append_free_list_def set_bit_def)
apply(rule conjI)
  apply(simp add:append_free_list_def set_bit_def)
apply(rule conjI)
  apply(simp add:append_free_list_def set_bit_def)
apply(rule conjI)
  apply clarsimp 
  apply(simp add:append_free_list_def set_bit_def lvars_nochange_def)
apply(rule conjI)
  apply(simp add:append_free_list_def set_bit_def)
apply(subgoal_tac "length (levels (mem_pool_info Vb p)) = length (levels (mem_pool_info V p))")
  prefer 2 apply(simp add:gvars_conf_stable_def gvars_conf_def)
apply(subgoal_tac "nat (from_l Vb t + 1) < length (levels (mem_pool_info Vb p))")
  prefer 2 apply(simp add:inv_mempool_info_def) 
apply(rule conjI) 
  apply(simp add:append_free_list_def set_bit_def)
  using lst_updts_eq_updts_updt[of "i V t" "bits (levels (mem_pool_info Vb p) ! nat (from_l Vb t + 1))"
                                 "Suc (bn Vb t * 4)" FREE] 
  apply (simp add: semiring_normalization_rules(7))
  apply(simp add:append_free_list_def set_bit_def)
    using inserts_comm apply fast

apply fast using stable_id2 apply fast using stable_id2 apply fast 
done

lemma mp_alloc_stm4_while_isucc:
"Va \<in> mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
    V \<in> mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p \<inter> \<lbrace>\<acute>i t < 4\<rbrace> \<Longrightarrow>
   \<Gamma> \<turnstile>\<^sub>I Some (\<acute>i := \<acute>i(t := Suc (\<acute>i t))) sat\<^sub>p 
    [{mp_alloc_stm4_while_precond5 
      (mp_alloc_stm4_while_precond4 
      (mp_alloc_stm4_while_precond3 
      (mp_alloc_stm4_while_precond2 
      (mp_alloc_stm4_while_precond1 V t p) t p) t p) t p) t p}, 
    {(s, t). s = t}, UNIV, mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p]"
apply(rule mp_alloc_stm4_while_isucc'')
  apply clarsimp
  apply(rule subst[where s="from_l Va t" and t="from_l (mp_alloc_stm4_pre_precond_f Va t p) t"])
    using mp_alloc_stm4_pre_froml apply blast
  apply(rule subst[where s="length (levels (mem_pool_info Va p))" and 
                    t="length (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p))"])
    using mp_alloc_stm4_inv_mif_len apply blast
  apply(subgoal_tac "n_levels (mem_pool_info Va p) = length (levels (mem_pool_info Va p))")
    prefer 2 apply(simp add:inv_def inv_mempool_info_def) apply metis
  apply linarith

  apply assumption
  
  apply clarsimp
done

lemma mp_alloc_stm4_while_help:
  "Va \<in> mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  V \<in> mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p \<inter> \<lbrace>\<acute>i t < 4\<rbrace> \<Longrightarrow>
  \<Gamma> \<turnstile>\<^sub>I Some (\<acute>lbn := \<acute>lbn(t := 4 * \<acute>bn t + \<acute>i t);; 
     \<acute>lsz := \<acute>lsz(t := \<acute>lsizes t ! nat (\<acute>from_l t + 1));;
     \<acute>block2 := \<acute>block2(t := \<acute>lsz t * \<acute>i t + \<acute>blk t);;
     \<acute>mem_pool_info := set_bit_free \<acute>mem_pool_info p (nat (\<acute>from_l t + 1)) (\<acute>lbn t);;
     IF block_fits (\<acute>mem_pool_info p) (\<acute>block2 t) (\<acute>lsz t) THEN 
       \<acute>mem_pool_info := \<acute>mem_pool_info(p := append_free_list (\<acute>mem_pool_info p) (nat (\<acute>from_l t + 1)) (\<acute>block2 t)) 
     FI;;
     \<acute>i := \<acute>i(t := Suc (\<acute>i t)) )
  sat\<^sub>p [{V}, {(s, t). s = t}, UNIV, mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p]"
  apply(rule Seq[where mid="{mp_alloc_stm4_while_precond5 
                            (mp_alloc_stm4_while_precond4 
                            (mp_alloc_stm4_while_precond3 
                            (mp_alloc_stm4_while_precond2 
                            (mp_alloc_stm4_while_precond1 V t p) t p) t p) t p) t p}"])
  apply(rule Seq[where mid="{mp_alloc_stm4_while_precond4 
                            (mp_alloc_stm4_while_precond3 
                            (mp_alloc_stm4_while_precond2 
                            (mp_alloc_stm4_while_precond1 V t p) t p) t p) t p}"])
  apply(rule Seq[where mid="{mp_alloc_stm4_while_precond3 
                            (mp_alloc_stm4_while_precond2 
                            (mp_alloc_stm4_while_precond1 V t p) t p) t p}"])
  apply(rule Seq[where mid="{mp_alloc_stm4_while_precond2 
                            (mp_alloc_stm4_while_precond1 V t p) t p}"])
  apply(rule Seq[where mid="{mp_alloc_stm4_while_precond1 V t p}"])

  apply(rule Basic) (* \<acute>lbn := \<acute>lbn (t := 4 * \<acute>bn t + \<acute>i t);; *)
    apply simp apply simp apply(simp add:stable_def) apply(simp add:stable_def)

  apply(rule Basic) (* \<acute>lsz := \<acute>lsz(t := \<acute>lsizes t ! nat (\<acute>from_l t + 1));; *)
    apply simp apply simp apply(simp add:stable_def) apply(simp add:stable_def)

  apply(rule Basic) (* \<acute>block2 := \<acute>block2(t := \<acute>lsz t * \<acute>i t + \<acute>blk t);; *)
    apply simp apply simp apply(simp add:stable_def) apply(simp add:stable_def)

  apply(rule Basic) (* \<acute>mem_pool_info := set_bit_free \<acute>mem_pool_info p (nat (\<acute>from_l t + 1)) (\<acute>lbn t);; *)
    apply simp apply simp apply(simp add:stable_def) apply(simp add:stable_def)

  apply(rule Cond)
    apply(simp add:stable_def)
    apply(rule Basic) (* \<acute>mem_pool_info := \<acute>mem_pool_info(p := append_free_list (\<acute>mem_pool_info p) (nat (\<acute>from_l t + 1)) (\<acute>block2 t)) *)
     using mp_alloc_stm4_pre_in apply blast apply simp apply(simp add:stable_def) apply(simp add:stable_def)
    
    apply(unfold Skip_def) (* ELSE body *)
    apply(rule subst[where t="{mp_alloc_stm4_while_precond4 
        (mp_alloc_stm4_while_precond3 
        (mp_alloc_stm4_while_precond2 
        (mp_alloc_stm4_while_precond1 V t p) t p) t p) t p} \<inter>
            - \<lbrace>block_fits (\<acute>mem_pool_info p) (\<acute>block2 t) (\<acute>lsz t)\<rbrace>" and s="{}"])
    using mp_alloc_stm4_blockfit[of Va t p timeout sz V] apply metis
    using Emptyprecond apply metis
    apply simp

  (* \<acute>i := \<acute>i(t := Suc (\<acute>i t))  *)
  using mp_alloc_stm4_while_isucc[of Va t p timeout sz V] apply fast
done


lemma mp_alloc_stm4_while_1: "\<lbrace>4 \<le> \<acute>i t\<rbrace> = - \<lbrace>\<acute>i t < 4\<rbrace>" by auto

term "mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>"

lemma mp_alloc_stm4_while: 
  "Va \<in> mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  \<Gamma> \<turnstile>\<^sub>I Some (WHILE \<acute>i t < 4 DO 
       \<acute>lbn := \<acute>lbn (t := 4 * \<acute>bn t + \<acute>i t);;
        \<acute>lsz := \<acute>lsz (t := (\<acute>lsizes t) ! (nat (\<acute>from_l t + 1)));;
        \<acute>block2 := \<acute>block2(t := \<acute>lsz t * \<acute>i t + \<acute>blk t);;

        (* set_free_bit(p, l + 1, lbn); *)
        \<acute>mem_pool_info := set_bit_free \<acute>mem_pool_info p (nat (\<acute>from_l t + 1)) (\<acute>lbn t);;

        IF block_fits (\<acute>mem_pool_info p) (\<acute>block2 t) (\<acute>lsz t) THEN
          
          (* sys_dlist_append(&p->levels[l + 1].free_list, block2); *)  
          \<acute>mem_pool_info := \<acute>mem_pool_info (p := 
                  append_free_list (\<acute>mem_pool_info p) (nat (\<acute>from_l t + 1)) (\<acute>block2 t) )
        FI;;
        \<acute>i := \<acute>i(t := Suc (\<acute>i t)) 
     OD) sat\<^sub>p [mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p, {(s, t). s = t}, UNIV,
              mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p \<inter> \<lbrace>\<acute>i t \<ge> 4\<rbrace>]"
  apply(rule While)
    apply(simp add:stable_def) 
    apply(rule subst[where t="- \<lbrace>\<acute>i t < 4\<rbrace>" and s="\<lbrace>4 \<le> \<acute>i t\<rbrace>"]) using mp_alloc_stm4_while_1[of t] apply simp
    apply simp
    apply(simp add:stable_def)
    using mp_alloc_stm4_while_help[of Va t p timeout sz ] 
      Allprecond[of "mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p \<inter>\<lbrace>\<acute>i t < 4\<rbrace>"
        "Some (\<acute>lbn := \<acute>lbn(t := 4 * \<acute>bn t + \<acute>i t);; 
         \<acute>lsz := \<acute>lsz(t := \<acute>lsizes t ! nat (\<acute>from_l t + 1));;
         \<acute>block2 := \<acute>block2(t := \<acute>lsz t * \<acute>i t + \<acute>blk t);;
         \<acute>mem_pool_info := set_bit_free \<acute>mem_pool_info p (nat (\<acute>from_l t + 1)) (\<acute>lbn t);;
         IF block_fits (\<acute>mem_pool_info p) (\<acute>block2 t)
             (\<acute>lsz t) THEN \<acute>mem_pool_info := \<acute>mem_pool_info
                           (p := append_free_list (\<acute>mem_pool_info p) (nat (\<acute>from_l t + 1)) (\<acute>block2 t)) FI;;
         \<acute>i := \<acute>i(t := Suc (\<acute>i t)))" "{(s, t). s = t}" UNIV
        "mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p"] apply clarsimp
    apply force
done


lemma mp_alloc_stm4_pre_precond_f_in_mp_alloc_stm4_loopinv:
  "mp_alloc_stm4_pre_precond_f Va t p \<in> mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p"
    apply(subgoal_tac "i (mp_alloc_stm4_pre_precond_f Va t p) t = 1")
    using in_mp_alloc_stm4_loopinv apply meson
    apply(simp add:mp_alloc_stm4_pre_precond_f_def)
done


lemma mp_alloc_stm4_mempools: "(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow> mem_pools x = mem_pools Va"
  by (simp add:mp_alloc_stm4_pre_precond_f_def gvars_conf_stable_def gvars_conf_def)

lemma mp_alloc_stm4_mempools2: "mem_pools (mp_alloc_stm4_pre_precond_f Va t p) = mem_pools x \<Longrightarrow> mem_pools x = mem_pools Va"
  by (simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_inv_cur: 
  "cur Va = Some t \<Longrightarrow> \<forall>ta. (t = ta) = (thd_state Va ta = RUNNING) \<Longrightarrow>
            (cur (mp_alloc_stm4_pre_precond_f Va t p) = Some ta) = (thd_state (mp_alloc_stm4_pre_precond_f Va t p) ta = RUNNING)"
  by (simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_inv_thd_state: "(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow>
      thd_state x = thd_state (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
         \<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa \<Longrightarrow>
         wait_q (mem_pool_info x p) = wait_q (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) \<Longrightarrow>
        inv_thd_waitq Va \<Longrightarrow> inv_thd_waitq x"
  apply(subgoal_tac "\<forall>q\<in>mem_pools x. wait_q (mem_pool_info x q) 
        = wait_q (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) q)")
    prefer 2 apply clarify apply(case_tac "q = p") apply simp apply simp
  apply(subgoal_tac "\<forall>q\<in>mem_pools Va. wait_q (mem_pool_info Va q) 
      = wait_q (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) q)")
    prefer 2 apply clarify apply(simp add:mp_alloc_stm4_pre_precond_f_def)
      apply(simp add: set_bit_def)
  apply(subgoal_tac "thd_state (mp_alloc_stm4_pre_precond_f Va t p) = thd_state Va")
    prefer 2 apply (simp add:mp_alloc_stm4_pre_precond_f_def)
  apply(subgoal_tac "mem_pools x = mem_pools Va")
    prefer 2 apply (simp add:mp_alloc_stm4_pre_precond_f_def gvars_conf_stable_def gvars_conf_def)
  apply(simp add:inv_thd_waitq_def) 
    apply clarify 
by blast 

lemma inv_mpinfo_inv_mpinfo_stm4: 
  "inv_mempool_info Va \<Longrightarrow> inv_mempool_info (mp_alloc_stm4_pre_precond_f Va t p)"
  apply(simp add:inv_mempool_info_def mp_alloc_stm4_pre_precond_f_def) 
  apply(simp add:Let_def) apply clarify 
  apply(rule conjI) 
    apply(simp add: set_bit_def) apply auto[1]
  apply(rule conjI) 
    apply(simp add: set_bit_def) 
    apply(rule conjI) apply clarify apply auto[1] apply clarify apply auto[1]
  apply(rule conjI) apply(simp add: set_bit_def) apply auto[1]
  apply(rule conjI) apply(simp add: set_bit_def) apply auto[1]
  apply(rule conjI) apply(simp add: set_bit_def) apply auto[1]
  apply clarify apply(rename_tac pa ii)
  apply(subgoal_tac "length (bits (levels ((set_bit_divide (mem_pool_info Va) p (nat (from_l Va t))
                                      (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))) pa) !
                           ii)) = length (bits (levels (mem_pool_info Va pa) ! ii))")
    prefer 2 apply (metis (no_types, lifting) fun_upd_apply set_bit_def 
                 set_bit_prev_len set_bit_prev_len2) 
  apply(subgoal_tac "length (bits (levels (set_bit_allocating
                                    (set_bit_divide (mem_pool_info Va) p (nat (from_l Va t))
                                      (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))
                                    p (nat (from_l Va t + 1))
                                    (4 * block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) pa) !
                           ii)) = length (bits (levels ((set_bit_divide (mem_pool_info Va) p (nat (from_l Va t))
                                      (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))) pa) !
                           ii))")
    prefer 2 apply(case_tac "ii = nat (from_l Va t + 1)")
      using set_bit_prev_len set_bit_def apply auto[1]
      using set_bit_def apply auto[1] 
  apply(subgoal_tac "n_max (set_bit_allocating
                     (set_bit_divide (mem_pool_info Va) p (nat (from_l Va t))
                       (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))
                     p (nat (from_l Va t + 1)) (4 * block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) pa) *
             4 ^ ii =  n_max (mem_pool_info Va pa) * 4 ^ ii") 
    prefer 2 apply(simp add: set_bit_def)
  apply(subgoal_tac "length (levels (set_bit_allocating
                                   (set_bit_divide (mem_pool_info Va) p (nat (from_l Va t))
                                     (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))
                                   p (nat (from_l Va t + 1))
                                   (4 * block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) pa))
                    = length (levels (mem_pool_info Va pa))")
    prefer 2 apply(simp add: set_bit_def)
  apply metis
done


lemma mp_alloc_stm4_inv_mempool_info:
  "(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow>
        inv_mempool_info Va \<Longrightarrow> inv_mempool_info x"
  apply(subgoal_tac "inv_mempool_info (mp_alloc_stm4_pre_precond_f Va t p)")
    prefer 2 using  inv_mpinfo_inv_mpinfo_stm4 apply simp
  using gvars_conf_stb_inv_mpinf apply simp
done

lemma mp_alloc_stm4_lvl_len:
  "p \<in> mem_pools Va \<Longrightarrow> (x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow>
      length (levels (mem_pool_info x pa)) = length (levels (mem_pool_info Va pa))"
  apply(simp add:mp_alloc_stm4_pre_precond_f_def gvars_conf_stable_def gvars_conf_def) 
  apply(simp add: set_bit_def)
done

lemma mp_alloc_stm4_maxsz:
  "p \<in> mem_pools Va \<Longrightarrow> (x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow>
      max_sz (mem_pool_info x pa) = max_sz (mem_pool_info Va pa)"
  apply(simp add:mp_alloc_stm4_pre_precond_f_def gvars_conf_stable_def gvars_conf_def) 
  apply(simp add: set_bit_def)
done

lemma mp_alloc_stm4_buf:
  "p \<in> mem_pools Va \<Longrightarrow> (x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow>
      buf (mem_pool_info x pa) = buf (mem_pool_info Va pa)"
  apply(simp add:mp_alloc_stm4_pre_precond_f_def gvars_conf_stable_def gvars_conf_def) 
  apply(simp add: set_bit_def)
done

lemma mp_alloc_stm4_pres_mpinfo: 
"pa \<noteq> p \<longrightarrow> mem_pool_info Va pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa"
apply(simp add:mp_alloc_stm4_pre_precond_f_def set_bit_def)
done

lemma mp_alloc_stm4_froml:
  "from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
   from_l x = from_l Va"
  apply(simp add:mp_alloc_stm4_pre_precond_f_def gvars_conf_stable_def gvars_conf_def) 
done


lemma mp_alloc_stm4_pre_precond_f_lvars_nochange:
"t' \<noteq> t \<Longrightarrow> lvars_nochange t' Va (mp_alloc_stm4_pre_precond_f Va t p)"
apply(simp add:lvars_nochange_def mp_alloc_stm4_pre_precond_f_def)
done
  
lemma mp_alloc_stm4_pre_precond_f_tick:
"tick Va = tick (mp_alloc_stm4_pre_precond_f Va t p)"
  by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_pre_precond_f_def_frnode: 
"freeing_node Va = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)"
by(simp add:mp_alloc_stm4_pre_precond_f_def)


lemma mp_alloc_stm4_pre_precond_f_mpls:
"p \<in> mem_pools Va \<Longrightarrow> (x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow> p \<in> mem_pools x"
apply(simp add:mp_alloc_stm4_pre_precond_f_def gvars_conf_stable_def gvars_conf_def)
done

lemma mp_alloc_stm4_pre_precond_f_rf:
"rf (mp_alloc_stm4_pre_precond_f Va t p) t \<Longrightarrow> rf Va t"
 by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_pre_precond_f_ret:
"mempoolalloc_ret Va = mempoolalloc_ret (mp_alloc_stm4_pre_precond_f Va t p)"
by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_pre_precond_f_tmout:
"tmout Va = tmout (mp_alloc_stm4_pre_precond_f Va t p)"
by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_pre_precond_f_lsz: 
"lsizes (mp_alloc_stm4_pre_precond_f Va t p) = lsizes Va"
by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_pre_precond_f_allocl:
"alloc_l (mp_alloc_stm4_pre_precond_f Va t p) = alloc_l Va"
  by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_pre_precond_f_froml:
"from_l (mp_alloc_stm4_pre_precond_f Va t p) = from_l Va"
  by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_pre_precond_f_freel:
"free_l (mp_alloc_stm4_pre_precond_f Va t p) = free_l Va"
  by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma mp_alloc_stm4_pre_precond_f_blk:
"blk (mp_alloc_stm4_pre_precond_f Va t p) = blk Va"
by(simp add:mp_alloc_stm4_pre_precond_f_def)


lemma same_level_set_bit_l:"i1\<noteq>i' \<Longrightarrow>              
       levels ((set_bit mp_info p i' j' b) p)!i1 = levels (mp_info p)!i1"
  unfolding set_bit_def
  by auto

lemma same_bit_set_bit_l:"i1\<noteq>i' \<Longrightarrow>              
       bits (levels ((set_bit mp_info p i' j' b) p)!i1) = bits (levels (mp_info p)!i1)"
  using same_level_set_bit_l
  by auto 
  
lemma same_bit_set_bit_j:"
       j1\<noteq>j' \<Longrightarrow>       
       bits (levels ((set_bit mp_info p i' j' b) p)!i1)!j1 = bits (levels (mp_info p)!i1)!j1"
  apply(simp add: set_bit_get_bit_neq set_bit_def)
  by (metis (no_types, lifting) Mem_pool_lvl.select_convs(1) Mem_pool_lvl.surjective Mem_pool_lvl.update_convs(1) 
list_update_beyond not_less nth_list_update_eq nth_list_update_neq)

lemma set_bit_set_bit:
  "l1\<noteq>l2 \<or> b1\<noteq>b2 \<Longrightarrow>
   set_bit_s (set_bit_s Va p l1 b1 st1) p l2 b2 st2 = 
     set_bit_s ((set_bit_s Va p l2 b2 st2)) p l1 b1 st1"
  unfolding set_bit_s_def set_bit_def
  apply auto 
  apply (cases "b1=b2") apply auto
    apply (simp add: list_update_swap)
   apply (simp add: list_update_swap)
  apply (cases "l1=l2") apply auto
  apply (cases "l1< length (levels (mem_pool_info Va p))")
  by (auto simp add: list_update_swap)

lemma get_bit_set_bit_set_bit:
  assumes a0:"l1\<noteq>l2 \<or> b1\<noteq>b2" and
        a1:"l1 < length (levels ((mem_pool_info Va) p))" and  
        a2:"b1 < length (bits (levels ((mem_pool_info Va) p) ! l1))"
      shows "get_bit_s (set_bit_s (set_bit_s Va p l1 b1 st1) p l2 b2 st2) p l1 b1 = st1"
proof- 
  have a1':"l1 < length (levels ((mem_pool_info (set_bit_s Va p l2 b2 st2)) p))"
    using a1  unfolding set_bit_s_def set_bit_def by auto
  have a2':"b1 < length (bits (levels ((mem_pool_info (set_bit_s Va p l2 b2 st2)) p) ! l1))"
    using a2 unfolding set_bit_s_def set_bit_def apply auto
    by (metis (no_types, lifting) Mem_pool_lvl.select_convs(1) Mem_pool_lvl.surjective Mem_pool_lvl.update_convs(1) a1 
       length_list_update nth_list_update_eq nth_list_update_neq)
  show ?thesis using set_bit_get_bit_eq2[OF a1' a2'] set_bit_set_bit[OF a0] unfolding set_bit_s_def by auto 
qed



lemma mp_alloc_stm4_pre_precond_f_same_bits:assumes 
       a0:"i1=(nat (from_l Va t))" and      
       a1:"i2 = (nat (from_l Va t + 1))" and       
       a2:"Va' = mp_alloc_stm4_pre_precond_f Va t p"         
     shows "\<forall>i j. \<not>((i=i1) \<or>(i=i2)) \<longrightarrow> 
        get_bit (mem_pool_info Va') p i j  = get_bit (mem_pool_info Va) p i j"
  using a0 a1 a2 set_bit_get_bit_neq unfolding mp_alloc_stm4_pre_precond_f_def   
  by auto

lemma same_bit_mp_alloc_stm4_pre_precond_f:
       "i1=(nat (from_l Va t)) \<Longrightarrow>
       j1= (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) \<Longrightarrow>
       i2 = (nat (from_l Va t + 1)) \<Longrightarrow>
       j2 = (4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) \<Longrightarrow>
       Va' = mp_alloc_stm4_pre_precond_f Va t p \<Longrightarrow>       
      \<forall>i j. \<not>((i=i1 \<and> j=j1) \<or>(i=i2 \<and> j=j2)) \<longrightarrow> 
             get_bit (mem_pool_info Va') p i j  = get_bit (mem_pool_info Va) p i j"    
  using set_bit_get_bit_neq  
  apply (auto simp add:mp_alloc_stm4_pre_precond_f_def)   
  by metis+

lemma same_bit_mp_alloc_stm4_pre_precond_f1:
  assumes 
      a1:"\<not>((l=(nat (from_l Va t)) \<and> b=(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))) \<or>
                   (l=(nat (from_l Va t + 1)) \<and> b=(4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))))"
  shows "(get_bit_s Va p l b = get_bit_s (mp_alloc_stm4_pre_precond_f Va t p) p l b)"
  using a1 same_bit_mp_alloc_stm4_pre_precond_f by metis

lemma same_bit_mp_alloc_stm4_pre_precond_f11:
  assumes a0:"(l=(nat (from_l Va t)) \<and> b=(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))" and
          a1:"l \<ge> length (levels (mem_pool_info Va p)) \<or> 
               b\<ge>length (bits (levels (mem_pool_info Va p) ! l))"         
        shows "get_bit_s Va p l b = get_bit_s (mp_alloc_stm4_pre_precond_f Va t p) p l b"
  using a0 a1  unfolding mp_alloc_stm4_pre_precond_f_def set_bit_def
  apply auto
  by (metis (no_types, lifting) Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) Mem_pool_lvl.surjective 
     list_update_beyond not_less nth_list_update_eq nth_list_update_neq)

lemma same_bit_mp_alloc_stm4_pre_precond_f12:
  assumes a0:"(l=(nat (from_l Va t + 1)) \<and> b=4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))" and
          a1:"l \<ge> length (levels (mem_pool_info Va p)) \<or> 
               b\<ge>length (bits (levels (mem_pool_info Va p) ! l))"          
        shows "get_bit_s Va p l b = get_bit_s (mp_alloc_stm4_pre_precond_f Va t p) p l b"
  using a0 a1 unfolding mp_alloc_stm4_pre_precond_f_def set_bit_def
  apply auto
  apply (metis list_update_beyond nth_list_update_neq)
  by (smt Mem_pool_lvl.simps(1) Mem_pool_lvl.simps(4) Mem_pool_lvl.surjective length_list_update list_update_beyond 
     not_less nth_list_update_eq nth_list_update_neq)

lemma same_bit_mp_alloc_stm4_pre_precond_f2:
  assumes a1:"l \<ge> length (levels (mem_pool_info Va p)) \<or> 
               b\<ge>length (bits (levels (mem_pool_info Va p) ! l))"
        shows "get_bit_s Va p l b = get_bit_s (mp_alloc_stm4_pre_precond_f Va t p) p l b "
  apply (cases "\<not> ((l=(nat (from_l Va t + 1)) \<and> 
                 b=4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))) \<or> 
               (l=(nat (from_l Va t)) \<and> b=(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))))")   
  using same_bit_mp_alloc_stm4_pre_precond_f1 apply fast
  using a1  by (auto intro: same_bit_mp_alloc_stm4_pre_precond_f11 same_bit_mp_alloc_stm4_pre_precond_f12)

lemma same_bit_mp_alloc_stm4_pre_precond_divided:
  assumes a0:"(l=(nat (from_l Va t)) \<and> b=(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))" and
          a1:"l < length (levels (mem_pool_info Va p))" and
          a2:"b<length (bits (levels (mem_pool_info Va p) ! l))" and
          a3:"(from_l Va t) \<ge> 0"
        shows "get_bit_s (mp_alloc_stm4_pre_precond_f Va t p) p l b = DIVIDED"
proof-
  have "l \<noteq> nat (from_l Va t + 1) \<or> b \<noteq> 4*b" using a0 a3 by fastforce
  then show ?thesis   using a0 a1 a2 a3 set_bit_get_bit_eq2
      unfolding mp_alloc_stm4_pre_precond_f_def 
      using  set_bit_get_bit_neq by auto  
  qed

lemma same_bit_mp_alloc_stm4_pre_precond_allocating:
  assumes a0:"(l=(nat (from_l Va t + 1)) \<and> b=4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))" and
          a1:"l < length (levels (mem_pool_info Va p))" and
          a2:"b<length (bits (levels (mem_pool_info Va p) ! l))" and
          a3:"(from_l Va t) \<ge> 0"
        shows "get_bit_s (mp_alloc_stm4_pre_precond_f Va t p) p l b = ALLOCATING"
proof-
  let ?Va = "set_bit_s Va p (nat (from_l Va t))
         (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) DIVIDED"
  have a1':"l < length (levels (mem_pool_info ?Va p))" 
    using a1 unfolding set_bit_s_def set_bit_def by auto
  moreover have a2':"b<length (bits (levels (mem_pool_info ?Va p) ! l))" 
    using a2 unfolding set_bit_s_def set_bit_def
    by (simp add: a0 a3 eq_nat_nat_iff)
  ultimately show ?thesis 
    using a0 set_bit_get_bit_eq2 a3
    unfolding mp_alloc_stm4_pre_precond_f_def set_bit_s_def 
    using  set_bit_get_bit_eq by auto  
qed

lemma eq_free_list_set_bit_l:"      
       free_list (levels ((set_bit mp_info p i' j' b) p)!i1) = free_list (levels (mp_info p)!i1)"
  unfolding set_bit_def
  apply (cases "i'< length (levels (mp_info p))"; auto)
  by (metis (no_types, lifting) Mem_pool_lvl.select_convs(2) Mem_pool_lvl.surjective Mem_pool_lvl.update_convs(1) nth_list_update_eq nth_list_update_neq)
 

lemma eq_free_list_mp_alloc_stm4_pre_precond_f:
  "free_list (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! l) = 
       free_list (levels (mem_pool_info Va p) ! l)"
  unfolding mp_alloc_stm4_pre_precond_f_def using eq_free_list_set_bit_l
  by auto

lemma mp_alloc_stm4_pre_precond_f_i:"(i  (mp_alloc_stm4_pre_precond_f Va t p)) t = Suc 0 \<and>
       (\<forall>t'. t'\<noteq>t \<longrightarrow> (i  (mp_alloc_stm4_pre_precond_f Va t p)) t' = (i Va) t')" 
  unfolding mp_alloc_stm4_pre_precond_f_def by force

lemma mp_alloc_stm4_pre_precond_f_bn:
  "(bn (mp_alloc_stm4_pre_precond_f Va t p)) t = 
       block_num (mem_pool_info Va p) (blk Va t) ((lsizes Va t)!(nat (from_l Va t)))"
  unfolding mp_alloc_stm4_pre_precond_f_def by force

lemma mp_alloc_stm4_pre_precond_f_allocating:"
(allocating_node  (mp_alloc_stm4_pre_precond_f Va t p)) t = 
  Some \<lparr>pool = p, level = nat (from_l Va t + 1), 
        block = 4 * block_num (mem_pool_info Va p) (blk Va t) ((lsizes Va t)!(nat (from_l Va t))), 
        data = blk Va t \<rparr> "
  unfolding mp_alloc_stm4_pre_precond_f_def 
  by auto

lemma get_bit_x_l_b:
    assumes a0:"(l=(nat (from_l (Va::State) t )) \<and> b=(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))" and
      a1:"(from_l Va t) \<ge> 0" and
      a2:"\<forall>jj. jj \<noteq> nat (from_l Va t + 1) \<longrightarrow>
         levels (mem_pool_info x p) ! jj = 
         levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj " and     
       a4:"l < length (levels (mem_pool_info Va p))" and
       a5:"b<length (bits (levels (mem_pool_info Va p) ! l))" 
     shows "get_bit_s x p l b = DIVIDED" 
  using a0 a2 a1 a4 a5 same_bit_mp_alloc_stm4_pre_precond_divided by auto
  

lemma get_bit_x_l1_b4:
    assumes a0:"(l=(nat (from_l (Va::State) t + 1)) \<and> b=4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))" and
      a1:"(from_l Va t) \<ge> 0" and      
      a3:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
        list_updates_n
          (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
               nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
          (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
       a4:"l < length (levels (mem_pool_info Va p))" and
       a5:"b<length (bits (levels (mem_pool_info Va p) ! l))" 
     shows "get_bit_s x p l b = ALLOCATING"
  using a0 a1 a3 a4 a5 same_bit_mp_alloc_stm4_pre_precond_allocating 
       mp_alloc_stm4_pre_precond_f_bn
       mp_alloc_stm4_pre_froml
  by (metis lessI list_updates_n_neq mult.commute)
  

lemma get_bit_x_l1_b41:
  assumes a0:"l=(nat (from_l (Va::State) t + 1)) \<and> 
               (b=Suc(4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))) \<or>
                b=Suc(Suc(4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))) \<or>
                b=Suc(Suc(Suc(4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))))))" and
      a1:"(from_l Va t) \<ge> 0" and
      a2:"\<forall>jj. jj \<noteq> nat (from_l Va t + 1) \<longrightarrow>
         levels (mem_pool_info x p) ! jj = 
         levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj " and
      a3:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
        list_updates_n
          (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
               nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
          (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
       a4:"l < length (levels (mem_pool_info Va p))" and
      a5: "b<length (bits (levels (mem_pool_info Va p) ! l))" 
     shows "get_bit_s x p l b = FREE"
  using a0 a1 a3 a4 a5         
  apply auto  
 using mp_alloc_stm4_pre_precond_f_bn
       mp_alloc_stm4_pre_froml mp_alloc_stm4_inv_bits_len Suc_numeral add_2_eq_Suc add_Suc_right
  by (smt add.commute lessI less_add_same_cancel2 
             list_updates_n_eq mult.commute nat_less_le neq0_conv not_le semiring_norm(5))+

lemma get_bit_x_l1_b41':
  assumes a0:"l=(nat (from_l (Va::State) t + 1)) \<and> 
               (b=(4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))) + 1 \<or>
                b=(4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))+2 \<or>
                b=(4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))+3)" and
      a1:"(from_l Va t) \<ge> 0" and
      a2:"\<forall>jj. jj \<noteq> nat (from_l Va t + 1) \<longrightarrow>
         levels (mem_pool_info x p) ! jj = 
         levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj " and
      a3:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
        list_updates_n
          (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
               nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
          (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
       a4:"l < length (levels (mem_pool_info Va p))" and
      a5: "b<length (bits (levels (mem_pool_info Va p) ! l))" 
     shows "get_bit_s x p l b = FREE"
  using a0 a1 a3 a4 a5         
  apply auto  
 using mp_alloc_stm4_pre_precond_f_bn
       mp_alloc_stm4_pre_froml mp_alloc_stm4_inv_bits_len
  apply (metis add.right_neutral less_not_refl list_updates_n_eq mult.commute nat_add_left_cancel_less not_less zero_less_numeral)
  by (smt add.commute add_Suc less_Suc_eq less_add_same_cancel2 list_updates_n_eq mp_alloc_stm4_inv_bits_len mp_alloc_stm4_pre_froml mp_alloc_stm4_pre_precond_f_bn mult.commute nat_less_le numeral_3_eq_3) +
  
lemma get_bit_x_stm4_pre_eq:
  assumes       
      a0:"\<forall>jj. jj \<noteq> nat (from_l (Va::State) t + 1) \<longrightarrow>
         levels (mem_pool_info x p) ! jj = 
         levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj " and
      a1:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
        list_updates_n
          (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
               nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
          (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
       a2:"l = nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)" and
      a3: "b1 = (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4))" and
      a4:"b2 = Suc (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4))" and
      a5:"b3  = Suc (Suc (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)))" 
    shows "\<forall>i j. \<not>((i=l \<and> j=b1) \<or>(i=l \<and> j=b2) \<or> (i=l \<and> j=b3)) \<longrightarrow> 
    get_bit_s x p i j = get_bit_s (mp_alloc_stm4_pre_precond_f Va t p) p i j"  
  using  a0 a1 a2 a3 a4 a5  apply clarsimp
  apply (auto simp add: mp_alloc_stm4_pre_precond_f_froml)
  by (metis (no_types) add_2_eq_Suc' add_Suc_right eval_nat_numeral(3) 
     less_Suc_eq list_updates_n_neq not_less)   
 

lemma same_bit_mp_alloc_stm4_pre_precond_f_x:
  assumes a0:"\<forall>jj. jj \<noteq> nat (from_l (Va::State) t + 1) \<longrightarrow>
         levels (mem_pool_info x p) ! jj = 
         levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
      a1:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
        list_updates_n
          (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
               nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
          (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
     a2:"i1=(nat (from_l Va t))" and
     a3:"j1= (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
     a4:"i2 = nat (from_l Va t + 1)" and
     a5:"j2 = (4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
     a6:"j3 = Suc(4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))" and
     a7:"j4 = Suc(Suc(4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))))" and
     a8:"j5 = Suc(Suc(Suc(4*(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))))"
   shows "\<forall>i j. \<not>((i=i1 \<and> j=j1) \<or>(i=i2 \<and> j=j2) \<or> (i=i2 \<and> j=j3)\<or> (i=i2 \<and> j=j4)\<or> (i=i2 \<and> j=j5)) \<longrightarrow> 
             get_bit_s x p i j  = get_bit_s Va p i j" 
  using a0 a1 a2 a4 a4 a5 a6 a7 a8  get_bit_x_stm4_pre_eq 
        same_bit_mp_alloc_stm4_pre_precond_f  
proof-
  {fix i j
    assume a00:"\<not>((i=i1 \<and> j=j1) \<or>(i=i2 \<and> j=j2) \<or> (i=i2 \<and> j=j3)\<or> (i=i2 \<and> j=j4)\<or> (i=i2 \<and> j=j5))"
    then have "get_bit_s Va p i j = 
         get_bit_s (mp_alloc_stm4_pre_precond_f Va t p) p i j"
      using same_bit_mp_alloc_stm4_pre_precond_f1 a2 a3 a4 a5 
      by auto    
    also have "get_bit_s x p i j = 
         get_bit_s (mp_alloc_stm4_pre_precond_f Va t p) p i j"
      using a00 a0 a1 a2 a4 a4 a5 a6 a7 a8  get_bit_x_stm4_pre_eq[OF a0 a1] 
           mp_alloc_stm4_pre_precond_f_bn
      by (metis  mult.commute)
    finally have "get_bit_s x p i j = get_bit_s Va p i j " .
  } thus ?thesis by fastforce
qed


lemma same_bit_mp_alloc_x_va:
  assumes
       a0:"\<forall>jj. jj \<noteq> nat (from_l Va t + 1) \<longrightarrow>
         levels (mem_pool_info x p) ! jj = 
         levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj " and
     a1: "bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
        list_updates_n
          (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
               nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
          (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
      a2:"\<not>((l=(nat (from_l Va t)) \<and> b=(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))) \<or>
           (l=(nat (from_l Va t + 1)) \<and> b=(4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))) \<or>
           (l=(nat (from_l Va t + 1)) \<and> b=Suc((4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))) \<or>
           (l=(nat (from_l Va t + 1)) \<and> b=Suc(Suc((4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))))\<or>
           (l=(nat (from_l Va t + 1)) \<and> b=Suc(Suc(Suc((4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))))))))"
    shows "(get_bit_s x p l b = get_bit_s Va p l b)" 
  using same_bit_mp_alloc_stm4_pre_precond_f_x[OF a0 a1] a2
  by auto



lemma free_list_x:
  assumes a0:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))"
  shows"
  free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) = (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))@
        [lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             1 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             2 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,
             lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             3 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t]"
using a0 
  by (simp add: numeral_3_eq_3 numeral_Bit0 inserts_def)
lemma listx1:"
jj =  length (free_list (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! 
        nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1))) \<Longrightarrow>
free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) = 
 (free_list (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! 
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))@
        [lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 1 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,
         lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 2 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,
          lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 3 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t] \<Longrightarrow> 
 free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1))! jj = 
  lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 1 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t" 
  by auto



lemma listx3:"
jj =  Suc(Suc (length (free_list (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! 
        nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1))))) \<Longrightarrow>
free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) = 
 (free_list (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! 
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))@
        [lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 1 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,
         lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 2 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,
          lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 3 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t] \<Longrightarrow> 
 free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1))! jj = 
  lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 3 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t"  
  by (simp add: nth_append)

lemma set_free_x_va: assumes a0:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" 
  shows  "set (free_list (levels (mem_pool_info x p) ! nat (from_l Va t + 1))) = 
          set (free_list (levels (mem_pool_info Va p) ! nat (from_l Va t + 1))) \<union>
          {lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             1 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             2 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,
             lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             3 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t}"
proof-
  have "free_list (levels (mem_pool_info x p) ! nat (from_l Va t + 1)) = 
         (free_list
    (levels (mem_pool_info Va p) !
     nat (from_l Va t + 1)))@
        [lsizes Va t !
             nat (from_l Va t + 1) *
             1 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l Va t + 1) *
             2 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,
             lsizes Va t !
             nat (from_l Va t + 1) *
             3 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t]"
  using free_list_x[OF a0]
  by (metis eq_free_list_mp_alloc_stm4_pre_precond_f mp_alloc_stm4_pre_froml mp_alloc_stm4_pre_precond_f_lsz)
  then show ?thesis using  mp_alloc_stm4_pre_froml mp_alloc_stm4_pre_precond_f_lsz
    by (metis empty_set list.simps(15) set_append) 
qed

lemma free_list_x_subset_va:
  assumes a0:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" 
shows "set (free_list (levels (mem_pool_info Va p) ! nat (from_l Va t + 1))) \<subseteq>
        set (free_list (levels (mem_pool_info x p) ! nat (from_l Va t + 1)))"
proof-  
  have  "free_list (levels (mem_pool_info x p) ! nat (from_l Va t + 1)) = 
         (free_list
    (levels (mem_pool_info Va p) !
     nat (from_l Va t + 1)))@
        [lsizes Va t !
             nat (from_l Va t + 1) *
             1 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l Va t + 1) *
             2 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,
             lsizes Va t !
             nat (from_l Va t + 1) *
             3 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t]"
  using free_list_x[OF a0]
  by (metis eq_free_list_mp_alloc_stm4_pre_precond_f mp_alloc_stm4_pre_froml mp_alloc_stm4_pre_precond_f_lsz)
  then show ?thesis by auto
qed

lemma  free_level_x_va:
  assumes
    a0:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = 
       levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj " 
shows "\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow> 
      free_list (levels (mem_pool_info x p) !jj) = free_list (levels (mem_pool_info Va p)! jj)"
  by (simp add: assms eq_free_list_mp_alloc_stm4_pre_precond_f)

lemma mp_alloc_stm4_pre_precond_f_bitmap_not_free:
  assumes a0:"(get_bit_s Va p l b \<noteq> FREE)" and
              a1:"l < length (levels (mem_pool_info Va p))" and
              a2:"b<length (bits (levels (mem_pool_info Va p) ! l))" and
              a3:"(from_l Va t) \<ge> 0"
            shows "(get_bit_s (mp_alloc_stm4_pre_precond_f Va t p) p l b \<noteq> FREE)"
  using a0 a1 a2 a3  same_bit_mp_alloc_stm4_pre_precond_divided same_bit_mp_alloc_stm4_pre_precond_allocating
        same_bit_mp_alloc_stm4_pre_precond_f1 BlockState.distinct(11) BlockState.distinct(17)     
proof-                      
  let ?i1="(nat (from_l Va t))" and
      ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
      ?i2 = "(nat (from_l Va t + 1))" and
      ?j2 = "(4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))"  
  have i1orj1:"?i1 \<noteq> ?i2 \<or> ?j1 \<noteq> ?j2" using a3 by auto
  {assume a00:"\<not>((l=?i1 \<and> b=?j1) \<or>(l=?i2 \<and> b=?j2))"
    then have ?thesis using same_bit_mp_alloc_stm4_pre_precond_f1 a0      
      by auto
  }
  moreover {assume a00:"(l=?i1 \<and> b=?j1)"     
    have ?thesis
    using same_bit_mp_alloc_stm4_pre_precond_divided[OF a00 a1 a2 a3]      
       by auto                    
  }
  moreover {assume a00:"(l=?i2 \<and> b=?j2)"  
    have ?thesis
    using same_bit_mp_alloc_stm4_pre_precond_allocating[OF a00 a1 a2 a3]      
       by auto
  }
  ultimately show ?thesis by auto
qed



lemma mp_alloc_stm4_pre_inv_nmax: "n_max (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa) * 4 ^ ii = 
       n_max (mem_pool_info Va pa) * 4 ^ ii"  
  unfolding mp_alloc_stm4_pre_precond_f_def set_bit_def
  by auto



lemma allocating_next_notexists:"inv_bitmap Va \<Longrightarrow>      
       p\<in>mem_pools Va \<Longrightarrow> 
      ii < length (levels (mem_pool_info Va p)) \<Longrightarrow> 
      jj < length (bits (levels (mem_pool_info Va p) ! ii)) \<Longrightarrow> 
      get_bit_s Va p ii jj = ALLOCATING \<Longrightarrow>
      ii < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii + 1) (jj * 4)"
  unfolding inv_bitmap_def  inv_mempool_info_def Let_def   
  by auto

lemma block_n:  
  assumes
    a0:"lsizes Va t ! nat (from_l Va t) = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ nat (from_l Va t)" and
    a1:"p \<in> mem_pools Va" and
    a2:"inv_mempool_info Va" and
    a3:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and            
    a4:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
    a5:"from_l Va t < alloc_l Va t" and
    a6:"OK \<le> from_l Va t"  
  shows "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) = n"
proof-
  have "(\<exists>n>NULL. max_sz (mem_pool_info Va p) = 4 * n * 4 ^ n_levels (mem_pool_info Va p)) \<and>
        NULL < n_max (mem_pool_info Va p) \<and>
        NULL < n_levels (mem_pool_info Va p) \<and> n_levels (mem_pool_info Va p) = length (levels (mem_pool_info Va p))"
    using a2 a1 unfolding inv_mempool_info_def Let_def by auto
  then show ?thesis using assms mp_alloc_stm3_lm2_inv_1_2 inv_mempool_info_maxsz_align4[OF a2]  nat_less_iff
  unfolding block_num_def  Let_def apply auto
  by (smt less_numeral_extra(3))
qed


definition addr::"nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"
  where "addr m_size init l n \<equiv> init + n *(m_size div 4 ^ l)"

definition next_addr :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"
  where "next_addr m_size c_addr l n \<equiv> (m_size div 4 ^ (l + 1))*n + c_addr" 


lemma next_level_addr:
  assumes 
   a0:"\<exists>m. m_size = m*4^ p" and
   a1:"p > l+1" 
 shows "next_addr m_size (addr m_size init l n) l ch = addr m_size init (l+1) (n*4 + ch)"
 unfolding next_addr_def addr_def    
  proof(induct ch)
    case 0
    then show ?case
      apply auto
      by (smt One_nat_def a0 a1 dvd_mult_div_cancel dvd_triv_right less_imp_le_nat mult.commute mult.left_commute nonzero_mult_div_cancel_left power_Suc0_right 
           power_add power_le_dvd power_not_zero zero_neq_numeral) 
  next
    case (Suc ch)   
    obtain m where "m_size = m*(4::nat) ^ p" using a0 by auto
    then show ?case  using Suc a1 by auto
  qed 

lemma next_level_addr_eq1:
  assumes 
   a0:"\<exists>m. m_size = m*4^ p" and
   a1:"p > l+1" 
 shows "next_addr m_size (addr m_size init l n) l 0 = addr m_size init l n"
  using next_level_addr[OF a0 a1] unfolding next_addr_def addr_def
  by linarith

lemma next_level_addr_eq:
  assumes 
   a0:"\<exists>m. m_size = m*4^ p" and
   a1:"p > l+1" 
 shows " addr m_size init (l + 1) (n * 4) = addr m_size init l n"
  using  next_level_addr[OF a0 a1] next_level_addr_eq1[OF a0 a1]
  by auto 

lemma diff_n_m_addr: assumes a0:"n\<noteq>m " and a1:"m_size \<ge> 4^l"
  shows "addr m_size init l n \<noteq> addr m_size init l m "
  using a0 a1 unfolding addr_def
  by (auto simp add: Euclidean_Division.div_eq_0_iff) 

lemma lsizes_addr:
  assumes a0:"p \<in> mem_pools Va" and 
  a1:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
  a2:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
  a3:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" and
a4:"l+1 <length (lsizes Va t)" 
shows "\<forall>j. (lsizes Va t ! (l+1)) * j + 
           (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ l)) =
       addr (max_sz (mem_pool_info Va p)) (buf (mem_pool_info Va p)) (l + 1) 
        ((block_num (mem_pool_info Va p) (buf (mem_pool_info Va p) + 
                  n * (max_sz (mem_pool_info Va p) div 4 ^ l))
       (lsizes Va t ! l))*4 + j)"
proof-
  {fix j  
    let ?blk = "(buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ l))"
    obtain m where max_sz:"max_sz (mem_pool_info Va p) = 4 * m * 4 ^ n_levels (mem_pool_info Va p)"
      using a3 a0  unfolding inv_mempool_info_def Let_def by auto      
    have b1:"?blk = 
       addr (max_sz (mem_pool_info Va p)) (buf (mem_pool_info Va p)) l 
            (block_num (mem_pool_info Va p) ?blk (lsizes Va t ! l))"
      using    a4   a0 a1  a3
      unfolding addr_def block_num_def apply auto
      by (metis  add.commute add_lessD1 div_mult_self_is_m 
            inv_mempool_info_maxsz_align4 plus_1_eq_Suc)
    have b2:"(lsizes Va t ! (l+1)) * j + ?blk =
                   addr (max_sz (mem_pool_info Va p)) (buf (mem_pool_info Va p)) (l+1) 
                          ((block_num (mem_pool_info Va p) ?blk (lsizes Va t ! l))*4 + j)"
      using assms a4 inv_mempool_info_maxsz_align4 max_sz b1 next_level_addr
      unfolding next_addr_def
      by (smt le_eq_less_or_eq le_less_trans)       
  }thus ?thesis by auto
qed


lemma free_list_updates_inv1:
  assumes a0:"p \<in> mem_pools Va" and 
 a1:"\<not> free_l Va t < OK" and
 a2:"free_l Va t \<le> from_l Va t" and
 a3:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a4:"from_l Va t < alloc_l Va t" and
a5:"alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
 alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz " and
 a6:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a7:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a8:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable" and
 a9:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a10:"freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a11:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a12:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a13:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj "and
a14:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
a15:"i x t = 4" and
a16:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
a17:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
a18:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
a19:
"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a20:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a21:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" and
  a22:"ii < length (levels (mem_pool_info x p))"   and
a23:"blk x = blk (mp_alloc_stm4_pre_precond_f Va t p)" and
a24:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)"
shows " \<forall>j<length (bits (levels (mem_pool_info x p) ! ii)).
       (get_bit_s x p ii j = FREE) =
       (buf (mem_pool_info x p) + j * (max_sz (mem_pool_info x p) div 4 ^ ii)
        \<in> set (free_list (levels (mem_pool_info x p) ! ii)))"
proof-
{ 
 let ?i1="(nat (from_l Va t))" and
      ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
      ?i2 = "(nat (from_l Va t + 1))" and
      ?j2 = "(4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" 
  fix j  
  let ?mp = "mem_pool_info x p"
  let  ?bts = "bits (levels ?mp ! ii)" and ?fl = "free_list (levels ?mp ! ii)"   
  assume a00:"j<length ?bts"
  then have a00':"j < length (bits (levels (mem_pool_info Va p) ! ii))"    
    using mp_alloc_stm4_inv_bits_len
    by (metis a13 a18 length_list_update_n)
  have inv_bitmap1:"(\<forall>j<length (bits (levels (mem_pool_info Va p) ! ii)).
           (get_bit_s Va p ii j = FREE) =
             (buf (mem_pool_info Va p) + j * (max_sz (mem_pool_info Va p) div 4 ^ ii)
                \<in> set (free_list (levels (mem_pool_info Va p) ! ii))))" 
    using a21 a0  a22  mp_alloc_stm4_lvl_len[OF a0 a8] 
    unfolding Let_def inv_bitmap_freelist_def 
    by fastforce+  
  have from_l_gt0:"0 \<le> from_l Va t" using a1 a2 by linarith    
  have len_levels:"length (levels (mem_pool_info x p)) = length (levels (mem_pool_info Va p))"
    using mp_alloc_stm4_lvl_len[OF a0 a8] by simp
  have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
    using mp_alloc_stm4_maxsz[OF a0 a8] by simp
  have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
    using mp_alloc_stm4_buf[OF a0 a8] by simp
  have from_l:"from_l x = from_l Va" 
    using mp_alloc_stm4_froml[OF a9] by auto
  have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a8] by auto
  have lsizes_x_va:"lsizes x  = lsizes Va"
    by (simp add: a16 mp_alloc_stm4_pre_precond_f_lsz)
  have len_eq:"length (bits (levels (mem_pool_info x p) ! ii)) = 
      length (bits (levels (mem_pool_info Va p) ! ii))" 
  using a22 a8 mp_alloc_stm4_inv_bits_len
  unfolding gvars_conf_stable_def gvars_conf_def
  by fastforce  
  then have get_bits_va:"(get_bit_s Va p ii j = FREE) =
               (buf (mem_pool_info Va p) + j * (max_sz (mem_pool_info Va p) div 4 ^ ii)
                  \<in> set (free_list (levels (mem_pool_info Va p) ! ii)))"
    using inv_bitmap1  a00 by auto   
  have "inv_mempool_info_mp Va p"        
    using a21 mem_pools a0 unfolding inv_mempool_info_def by auto
  note inv_mempool=this[simplified Let_def]
  have a19':"ii < length (levels (mem_pool_info Va p))"
    using a22 mp_alloc_stm4_inv_mif_len
    by (simp add: len_levels)
  { assume a03:"ii\<noteq>?i1 \<and> ii\<noteq>?i2"
    then have eq_get_bit_i_j:"get_bit_s x p ii j  = get_bit_s Va p ii j"                            
      using same_bit_mp_alloc_x_va[OF a13[simplified a9[simplified mp_alloc_stm4_froml[OF a9], THEN sym]] a18] by fast  
    moreover have "free_list (levels (mem_pool_info x p) ! ii) = 
                 free_list (levels (mem_pool_info Va p) ! ii)" 
      using free_level_x_va[OF a13]  a03 a9 from_l by metis
    ultimately have  "(?bts ! j = FREE) = (buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<in> set ?fl)"
      using get_bits_va eq_get_bit_i_j 
      by (simp add: buf maxsz)     
  }
  moreover { assume a03:"ii=?i1" 
    then have free:"free_list (levels (mem_pool_info x p) ! ii) = 
                 free_list (levels (mem_pool_info Va p) ! ii)" 
      using free_level_x_va[OF a13]  a03 a9 from_l from_l_gt0 by auto
    { assume a04:"j\<noteq>?j1"
      then have eq_get_bit_i_j:"get_bit_s x p ii j  = get_bit_s Va p ii j"                            
        using same_bit_mp_alloc_x_va[OF a13[simplified a9[simplified from_l, THEN sym]] a18] 
               a03 from_l_gt0
        by (simp add: eq_nat_nat_iff)  
      then have "(?bts ! j = FREE) = (buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<in> set ?fl)" 
        using free  by (simp add: buf  get_bits_va maxsz)
    }
    moreover { assume a04:"j=?j1"                        
      then have "(?bts ! j = DIVIDED)"
      using get_bit_x_l_b a03 a13 a00 a22  len_levels
             len_eq a13   from_l from_l_gt0
      by (simp add: a9 )                            
      moreover have "buf (mem_pool_info Va p) + j * (max_sz (mem_pool_info Va p) div 4 ^ ii) \<notin> 
           set (free_list (levels (mem_pool_info Va p) ! ii))"
        using get_bits_va  a03 a20 a21 a04 a7 unfolding inv_aux_vars_def
        by (metis BlockState.distinct(17) Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3))                                       
      ultimately have "(?bts ! j = FREE) = (buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<in> set ?fl)"
        by (simp add: buf free maxsz)                
    } 
    ultimately have  "(?bts ! j = FREE) = (buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<in> set ?fl)" 
      by auto               
  }
  moreover { assume a03:"ii=?i2"
    then have block_n:"(block_num (mem_pool_info Va p) 
                   (blk Va t) (lsizes Va t ! nat (from_l Va t))) = n"
    proof-
      have "lsizes Va t ! nat (from_l Va t) = 
                 ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ 
                   (nat (from_l Va t))"
        using a14 lsizes_x_va a16 a1 a2 a4 a5 a9 from_l by auto
      thus ?thesis using block_n a21 a0 a0  a7   a3 a4 from_l_gt0                 
        by blast                
    qed
    obtain m where max_sz:"max_sz (mem_pool_info Va p) = 4 * m * 4 ^ n_levels (mem_pool_info Va p)"
      using a21 a0  unfolding inv_mempool_info_def Let_def by auto
    have ls:"4 ^ ii dvd 4 * m * 4 ^ n_levels (mem_pool_info Va p)" using a03 a22
      by (metis dvd_triv_right  inv_mempool len_levels less_imp_le_nat power_le_dvd)
    have b0:"buf (mem_pool_info Va p) + j * (max_sz (mem_pool_info Va p) div 4 ^ ii) = 
          addr (max_sz (mem_pool_info Va p)) (buf (mem_pool_info Va p)) ii j"
        unfolding addr_def by auto              
    have suc_from_l_lt_lsize:"(nat (from_l Va t)) + 1< length (lsizes Va t)"
      using a4 a5 from_l_gt0 by linarith
    have b2:"\<forall>j. (lsizes Va t ! nat (from_l Va t + 1)) * j + blk Va t =
                   addr (max_sz (mem_pool_info Va p)) (buf (mem_pool_info Va p)) (nat (from_l Va t + 1)) 
                          ((block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))*4 + j)"
      using lsizes_addr[OF a0 a14 a17 a21 suc_from_l_lt_lsize] a7 from_l_gt0 block_n
      by (simp add: Suc_nat_eq_nat_zadd1 add.commute )
    then have b2:"\<forall>j. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t ! 
                      nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * j +
                        blk (mp_alloc_stm4_pre_precond_f Va t p) t =
                   addr (max_sz (mem_pool_info Va p)) (buf (mem_pool_info Va p)) (nat (from_l Va t + 1)) 
                          ((block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))*4 + j)"
      by (metis mp_alloc_stm4_blk mp_alloc_stm4_pre_precond_f_froml mp_alloc_stm4_pre_precond_f_lsz)
    { assume a04:"j\<noteq>?j2 \<and> j\<noteq>Suc ?j2 \<and> j\<noteq>Suc (Suc ?j2) \<and> j\<noteq>Suc (Suc (Suc ?j2))"                              
      then have eq_get_bit_i_j:"get_bit_s x p ii j  = get_bit_s Va p ii j"                            
        using same_bit_mp_alloc_x_va[OF a13[simplified a9[simplified from_l, THEN sym]] a18] 
               a03 from_l_gt0
        by (simp add: eq_nat_nat_iff)                                                                                           
      { assume " get_bit_s Va p ii j = FREE" 
        then have  "(buf (mem_pool_info Va p) + j * (max_sz (mem_pool_info Va p) div 4 ^ ii)
                  \<in> set (free_list (levels (mem_pool_info Va p) ! ii)))"
          using  get_bits_va by blast
        then have  "(buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<in> set ?fl)" 
          using free_list_x_subset_va[OF a19] a03 buf maxsz by fastforce
      }
      moreover {
        assume "get_bit_s Va p ii j \<noteq> FREE"
        then have not_in_free_Va: "(buf (mem_pool_info Va p) + j * (max_sz (mem_pool_info Va p) div 4 ^ ii)
                  \<notin> set (free_list (levels (mem_pool_info Va p) ! ii)))"
          using  get_bits_va by blast        
        then have  "(buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<notin> set ?fl)"
        proof-   
          have "\<forall>k. k<4 \<longrightarrow> (buf ?mp + j * (max_sz ?mp div 4 ^ ii)) \<noteq>
                   lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
                             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * k +
                            blk (mp_alloc_stm4_pre_precond_f Va t p) t"
            using diff_n_m_addr b2 b0  a03 a04 Euclidean_Division.div_eq_0_iff buf inv_mempool
                 ls max_sz maxsz
            by (smt Groups.mult_ac(2) add.right_neutral add_2_eq_Suc' add_Suc_right  
               dvd_div_mult_self less_2_cases less_Suc_eq div_greater_zero_iff
               mult_is_0 neq0_conv numeral_Bit0 power_not_zero)                                                       
          then show ?thesis using buf maxsz not_in_free_Va set_free_x_va[OF a19, simplified] a03
            apply auto
            by presburger                 
        qed
        then have  "(buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<notin> set ?fl)" 
          using  a03 buf maxsz a04  set_free_x_va[OF a19] by auto                 
      } ultimately have "(?bts ! j = FREE) = (buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<in> set ?fl)" 
        using eq_get_bit_i_j  by auto
    }
    moreover { assume a04:"j=?j2"
      then have a03':"ii = nat (from_l x t + 1) \<and>
                    j = 4*block_num (mem_pool_info x p) (blk x t) (lsizes x t ! nat (from_l x t))"
        using a22 a23 a24 from_l buf from_l a03                                
        unfolding block_num_def
        by (simp add: mp_alloc_stm4_pre_precond_f_blk mp_alloc_stm4_pre_precond_f_lsz)                        
      have "(?bts ! j = ALLOCATING)"
        using from_l_gt0  a22 a00 a03  len_levels a04 a18 from_l get_bit_x_l1_b4 len_eq
        by (metis a04 a18 get_bit_x_l1_b4 len_eq)      
      then have bts_j_not_free:"(?bts ! j \<noteq> FREE)"
        by auto
      moreover have not_in_free_Va:"buf (mem_pool_info Va p) + j * (max_sz (mem_pool_info Va p) div 4 ^ ii) \<notin>
               set (free_list (levels (mem_pool_info Va p) ! ii))"                   
      proof-
        have alloc_i1_j1:"get_bit_s Va p ?i1 ?j1 = ALLOCATING"
          using  a20 a21 a7 unfolding inv_aux_vars_def  
          by (metis (no_types) Mem_block.select_convs(1) 
           Mem_block.select_convs(2) Mem_block.select_convs(3))   
        have "noexist_bits (mem_pool_info Va p) (?i1 + 1) (?j1 * 4)"
        proof-
          have "?i1 < length (levels (mem_pool_info Va p))-1" 
            using a19' from_l_gt0 a3 a4 inv_mempool by auto 
          moreover have "?j1 <  length (bits (levels (mem_pool_info Va p) ! ?i1))" 
            using calculation  
            by (simp add: a6 a7 inv_mempool)
          ultimately show ?thesis
            using alloc_i1_j1 a21 a19'   a00'  a0  a03 a04  
            unfolding Let_def inv_bitmap_def
            by (smt One_nat_def Suc_pred inv_mempool less_Suc_eq)                                           
        qed
        then have "(get_bit_s Va p ii j = NOEXIST)" 
          using a03 a04 from_l_gt0 
          by (simp add: mult.commute nat_add_distrib)
        then show ?thesis using get_bits_va
          by simp                
      qed
      have  "(buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<notin> set ?fl)"
      proof-   
        have "\<forall>k. k>0 \<and> k<4 \<longrightarrow> (buf ?mp + j * (max_sz ?mp div 4 ^ ii)) \<noteq>
                 lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
                           nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * k +
                          blk (mp_alloc_stm4_pre_precond_f Va t p) t"
          using diff_n_m_addr b2 b0  a03 a04 buf inv_mempool
                maxsz
          by (metis a19' add_cancel_right_right div_greater_zero_iff 
                 mp_alloc_stm3_lm2_inv_1_2 mult.commute neq0_conv)                                                                
        then show ?thesis using buf maxsz not_in_free_Va set_free_x_va[OF a19, simplified] a03
          by auto                           
      qed
      then have "(?bts ! j = FREE) = (buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<in> set ?fl)" 
        using bts_j_not_free  by auto
    }
    moreover {
      assume a04:"j=Suc ?j2 \<or> j = Suc (Suc ?j2) \<or> j = Suc (Suc (Suc ?j2))"
      then have a04':"j=(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)) * 4 + 1) \<or>
                      j = (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)) * 4 + 2) \<or>
                     j = (block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)) * 4 + 3)"
        by auto
      have  "(?bts ! j = FREE)" 
        using get_bit_x_l1_b41[OF conjI[OF a03 a04] from_l_gt0 _ a18 a19' a00' ]
        using a13 a9 from_l by auto      
      moreover have "buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<in> set ?fl"
        using a03  a04'[simplified] set_free_x_va[OF a19, simplified b2 buf[THEN sym] maxsz[THEN sym] ]         
        using b0[simplified buf[THEN sym] maxsz[THEN sym] a03] by auto
      ultimately have "(?bts ! j = FREE) = (buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<in> set ?fl)" by auto
    } ultimately have "(?bts ! j = FREE) = (buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<in> set ?fl)" 
      by auto
  } ultimately have "(?bts ! j = FREE) = (buf ?mp + j * (max_sz ?mp div 4 ^ ii) \<in> set ?fl)" by auto
} then show ?thesis by auto
qed

lemma free_list_updates_inv2:
  assumes a0:"p \<in> mem_pools Va" and 
 a1:"\<not> free_l Va t < OK" and
 a2:"free_l Va t \<le> from_l Va t" and
 a3:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a4:"from_l Va t < alloc_l Va t" and
a5: "alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
 alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz " and
 a6:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a7:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a8:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable" and
 a9:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a10:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj "and
a11:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
a12:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
a13:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
a14:
"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and 
 a15:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" and
 a16:"ii < length (levels (mem_pool_info x p))"   and
 a17:"blk x = blk (mp_alloc_stm4_pre_precond_f Va t p)" and
 a18:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)"
shows " \<forall>j<length (free_list (levels (mem_pool_info x p) ! ii)).
       \<exists>n<n_max (mem_pool_info x p) * 4 ^ ii.
          free_list (levels (mem_pool_info x p) ! ii) ! j =
          buf (mem_pool_info x p) + n * (max_sz (mem_pool_info x p) div 4 ^ ii)"

 proof-
 { let ?i1="(nat (from_l Va t))" and
      ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
      ?i2 = "(nat (from_l Va t + 1))" and
      ?j2 = "(4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))"
   let  ?mp = "mem_pool_info x p" 
   let  ?bts = "bits (levels ?mp ! ii)" and ?fl = "free_list (levels ?mp ! ii)"           
  fix j
  assume a00:"j<length ?fl"
  have inv_bitmap2:"(\<forall>j<length (free_list (levels (mem_pool_info Va p) ! ii)).
             \<exists>n<n_max (mem_pool_info Va p) * 4 ^ ii.
               free_list (levels (mem_pool_info Va p) ! ii) ! j =
                 buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ ii))"        
    using a15 a0  a16  mp_alloc_stm4_lvl_len[OF a0 a8] 
    unfolding Let_def inv_bitmap_freelist_def 
    by fastforce+  
  have from_l_gt0:"0 \<le> from_l Va t" using a1 a2 by linarith    
  have len_levels:"length (levels (mem_pool_info x p)) = length (levels (mem_pool_info Va p))"
    using mp_alloc_stm4_lvl_len[OF a0 a8] by simp
  have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
    using mp_alloc_stm4_maxsz[OF a0 a8] by simp
  have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
    using mp_alloc_stm4_buf[OF a0 a8] by simp
  have from_l:"from_l x = from_l Va" 
    using mp_alloc_stm4_froml[OF a9] by auto
  have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a8] by auto
  have lsizes_x_va:"lsizes x  = lsizes Va"
    by (simp add: a12 mp_alloc_stm4_pre_precond_f_lsz)
  have len_eq:"length (bits (levels (mem_pool_info x p) ! ii)) = 
      length (bits (levels (mem_pool_info Va p) ! ii))" 
  using a16 a8 mp_alloc_stm4_inv_bits_len
  unfolding gvars_conf_stable_def gvars_conf_def
  by fastforce    
  have "inv_mempool_info_mp Va p"        
    using a15 mem_pools a0 unfolding inv_mempool_info_def by auto
  note inv_mempool=this[simplified Let_def]
  have a15':"ii < length (levels (mem_pool_info Va p))"
    using a16 mp_alloc_stm4_inv_mif_len
    by (simp add: len_levels)    
 have nmax: "n_max (mem_pool_info x p) = n_max (mem_pool_info Va p)"
       using a8 unfolding gvars_conf_stable_def gvars_conf_def apply auto
       by (metis mp_alloc_stm4_nmax) 
  { assume a03:"ii\<noteq> ?i2"
    then have " \<exists>n<n_max ?mp * 4 ^ ii. ?fl ! j = buf ?mp + n * (max_sz ?mp div 4 ^ ii)" 
      using a0 a00  a10 buf eq_free_list_mp_alloc_stm4_pre_precond_f  
            inv_bitmap2 maxsz nmax 
      by (simp add: eq_free_list_mp_alloc_stm4_pre_precond_f mp_alloc_stm4_pre_precond_f_froml )
  }
  moreover {
    assume a03:"ii= ?i2"
    then have suc_from_l_lt_lsize:"(nat (from_l Va t)) + 1< length (lsizes Va t)"
      using a4 a5 from_l_gt0 by linarith
    then have lsize_i:"lsizes Va t ! nat (from_l Va t) = 
                 ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ 
                   (nat (from_l Va t))"
        using a11 add_lessD1 suc_from_l_lt_lsize by blast
    then have block_n:"(block_num (mem_pool_info Va p) 
                   (blk Va t) (lsizes Va t ! nat (from_l Va t))) = n"    
      using block_n a0 a3 a4 from_l_gt0 a15 a7 by blast                
    have lsize_ii:"lsizes Va t ! ii = 
                 ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii"
      using a11 from_l_gt0  suc_from_l_lt_lsize
      by (simp add: a03)
    {assume a04:"j< length (free_list (levels (mem_pool_info Va p) ! ii))"      
      then have "free_list (levels (mem_pool_info Va p) ! ii) ! j = ?fl ! j"
        using a14[simplified  mp_alloc_stm4_pre_precond_f_froml eq_free_list_mp_alloc_stm4_pre_precond_f] a03    
        unfolding inserts_def         
        by (simp add: nth_append) 
      moreover have "\<exists>n<n_max (mem_pool_info Va p) * 4 ^ ii.
       free_list (levels (mem_pool_info Va p) ! ii) ! j =
       buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ ii)"
        using a04 inv_bitmap2 by fastforce
      ultimately have " \<exists>n<n_max ?mp * 4 ^ ii. ?fl ! j = buf ?mp + n * (max_sz ?mp div 4 ^ ii)"
        using   buf maxsz nmax by auto
    }
    moreover { assume a04:"j =  length (free_list (levels (mem_pool_info Va p) ! ii))"    
       then have fl_lsizes:"?fl ! j = lsizes Va t ! nat (from_l Va t + 1) * 1 + blk Va t"          
         using free_list_x[OF a14]  a03 a9   eq_free_list_mp_alloc_stm4_pre_precond_f 
         nth_append_length
         by (metis (no_types, lifting) a18 from_l lsizes_x_va mp_alloc_stm4_blk) 
       let ?nb = "(block_num (mem_pool_info Va p)
        (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
        (lsizes Va t ! nat (from_l Va t)) *  4 + 1)" 
       have eq_suc_from_l:"nat (from_l Va t + 1) = nat (from_l Va t) + 1" using from_l_gt0 by auto     
       from fl_lsizes[simplified a7 this] have "?fl ! j = 
             addr (max_sz (mem_pool_info Va p)) (buf (mem_pool_info Va p)) (nat (from_l Va t) + 1)
     (block_num (mem_pool_info Va p)
       (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
       (lsizes Va t ! nat (from_l Va t)) * 4 + 1)"
         using  spec[OF lsizes_addr[OF a0 a11 a13 a15 suc_from_l_lt_lsize], of 1] 
         by auto  
       moreover have "length (bits (levels (mem_pool_info x p) ! ii)) = 
                       n_max (mem_pool_info x p) * 4 ^ ii" using a15 a0
         unfolding inv_mempool_info_def Let_def
         by (simp add: a15' len_eq nmax) 
       moreover have "?nb < n_max (mem_pool_info x p) * 4 ^ ii" 
         using  a6 a03  a0 nmax  lsize_ii lsize_i eq_suc_from_l  
                inv_mempool_info_maxsz_align4[OF conjunct1[OF conjunct2[OF conjunct2[OF a15]]], simplified a0]
         unfolding block_num_def 
         by auto
       ultimately have 
        "?nb < n_max ?mp * 4 ^ ii \<and> ?fl ! j = buf ?mp + ?nb * (max_sz ?mp div 4 ^ ii)"
         using block_n a7 buf nmax maxsz a6 a03 eq_suc_from_l unfolding addr_def 
         by auto 
       then have "\<exists>n<n_max ?mp * 4 ^ ii. ?fl ! j = buf ?mp + n * (max_sz ?mp div 4 ^ ii)" by auto
     }
     moreover { assume a04:"j =  Suc (length (free_list (levels (mem_pool_info Va p) ! ii)))"    
       then have fl_lsizes:"?fl ! j = lsizes Va t ! nat (from_l Va t + 1) * 2 + blk Va t"          
         using free_list_x[OF a14]  a03 a9   eq_free_list_mp_alloc_stm4_pre_precond_f 
         nth_append_length a18 from_l lsizes_x_va mp_alloc_stm4_blk
         by (metis add.right_neutral add_Suc_right nth_Cons_Suc nth_append_length_plus)
       let ?nb = "(block_num (mem_pool_info Va p)
        (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
        (lsizes Va t ! nat (from_l Va t)) *  4 + 2)" 
       have eq_suc_from_l:"nat (from_l Va t + 1) = nat (from_l Va t) + 1" using from_l_gt0 by auto     
       from fl_lsizes[simplified a7 this] have "?fl ! j = 
             addr (max_sz (mem_pool_info Va p)) (buf (mem_pool_info Va p)) (nat (from_l Va t) + 1)
     (block_num (mem_pool_info Va p)
       (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
       (lsizes Va t ! nat (from_l Va t)) * 4 + 2)"
         using  spec[OF lsizes_addr[OF a0 a11 a13 a15 suc_from_l_lt_lsize], of 2 n] 
         by fastforce  
       moreover have "length (bits (levels (mem_pool_info x p) ! ii)) = 
                       n_max (mem_pool_info x p) * 4 ^ ii" using a15 a0
         unfolding inv_mempool_info_def Let_def
         by (simp add: a15' len_eq nmax) 
       moreover have "?nb < n_max (mem_pool_info x p) * 4 ^ ii" 
         using  a6 a03  a0 nmax  lsize_ii lsize_i  eq_suc_from_l
                inv_mempool_info_maxsz_align4[OF conjunct1[OF conjunct2[OF conjunct2[OF a15]]], simplified a0]
         unfolding block_num_def 
         by auto
       ultimately have 
        "?nb < n_max ?mp * 4 ^ ii \<and> ?fl ! j = buf ?mp + ?nb * (max_sz ?mp div 4 ^ ii)"
         using block_n a7 buf nmax maxsz a6 a03 eq_suc_from_l unfolding addr_def 
         by auto 
       then have "\<exists>n<n_max ?mp * 4 ^ ii. ?fl ! j = buf ?mp + n * (max_sz ?mp div 4 ^ ii)" by auto
     }
     moreover { assume a04:"j =  Suc (Suc (length (free_list (levels (mem_pool_info Va p) ! ii))))"    
       then have fl_lsizes:"?fl ! j = lsizes Va t ! nat (from_l Va t + 1) * 3 + blk Va t"          
         using free_list_x[OF a14]  a03 a9   eq_free_list_mp_alloc_stm4_pre_precond_f 
         nth_append_length a18 from_l lsizes_x_va mp_alloc_stm4_blk 
         by (metis add.right_neutral add_Suc_right nth_Cons_Suc nth_append_length_plus)
       let ?nb = "(block_num (mem_pool_info Va p)
        (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
        (lsizes Va t ! nat (from_l Va t)) *  4 + 3)" 
       have eq_suc_from_l:"nat (from_l Va t + 1) = nat (from_l Va t) + 1" using from_l_gt0 by auto     
       from fl_lsizes[simplified a7 this] have "?fl ! j = 
             addr (max_sz (mem_pool_info Va p)) (buf (mem_pool_info Va p)) (nat (from_l Va t) + 1)
     (block_num (mem_pool_info Va p)
       (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
       (lsizes Va t ! nat (from_l Va t)) * 4 + 3)"
         using  spec[OF lsizes_addr[OF a0 a11 a13 a15 suc_from_l_lt_lsize], of 3 n] 
         by fastforce  
       moreover have "length (bits (levels (mem_pool_info x p) ! ii)) = 
                       n_max (mem_pool_info x p) * 4 ^ ii" using a15 a0
         unfolding inv_mempool_info_def Let_def
         by (simp add: a15' len_eq nmax) 
       moreover have "?nb < n_max (mem_pool_info x p) * 4 ^ ii" 
         using  a6 a03  a0 nmax  lsize_ii lsize_i  eq_suc_from_l
                inv_mempool_info_maxsz_align4[OF conjunct1[OF conjunct2[OF conjunct2[OF a15]]], simplified a0]
         unfolding block_num_def 
         by auto
       ultimately have 
        "?nb < n_max ?mp * 4 ^ ii \<and> ?fl ! j = buf ?mp + ?nb * (max_sz ?mp div 4 ^ ii)"
         using block_n a7 buf nmax maxsz a6 a03 eq_suc_from_l unfolding addr_def 
         by auto 
       then have "\<exists>n<n_max ?mp * 4 ^ ii. ?fl ! j = buf ?mp + n * (max_sz ?mp div 4 ^ ii)" by auto
     }  ultimately have "\<exists>n<n_max ?mp * 4 ^ ii. ?fl ! j = buf ?mp + n * (max_sz ?mp div 4 ^ ii)" 
       using a00 free_list_x[OF a14, 
                             simplified eq_free_list_mp_alloc_stm4_pre_precond_f mp_alloc_stm4_pre_precond_f_froml] a03   
         by fastforce
    } ultimately have " \<exists>n<n_max ?mp * 4 ^ ii. ?fl ! j = buf ?mp + n * (max_sz ?mp div 4 ^ ii)"
      by auto
  } then show ?thesis by auto            
qed

lemma next_block_less_length_bits:
assumes 
  a0:"n < length (bits (levels pi ! ii))" and
  a1:"(ii+1) < length (levels pi)" and
  a2:"(\<forall>i<length (levels pi).
        length (bits (levels pi ! i)) = n_max pi * 4 ^ i)"
shows "4*n + 3 < length (bits (levels pi ! (ii+1)))" 
proof-
  have  "n< n_max pi * 4 ^ ii" using a0 a1 a2 by auto
  moreover have "length (bits (levels pi!(ii+1))) = n_max pi * 4 ^(ii+1)" using a1 a2 by auto
  ultimately show ?thesis by auto
qed


lemma distinct_lists: assumes 
a0:"distinct l1" and
a1:"distinct l2" and
a2:"\<forall>e\<in>set l2. e \<notin> set l1"
shows "distinct (l1 @ l2)"
  using assms 
  by(induct l1, auto)

lemma free_list_updates_inv3:
  assumes a0:"p \<in> mem_pools Va" and 
 a1:"\<not> free_l Va t < OK" and
 a2:"free_l Va t \<le> from_l Va t" and
 a3:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a4:"from_l Va t < alloc_l Va t" and
a5:"alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
 alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz " and
 a6:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a7:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a8:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable" and
 a9:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a10:"freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a11:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a12:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a13:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj "and
a14:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
a15:"i x t = 4" and
a16:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
a17:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
a18:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
a19:
"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a20:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a21:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" and
  a22:"ii < length (levels (mem_pool_info x p))"   and
a23:"blk x = blk (mp_alloc_stm4_pre_precond_f Va t p)" and
a24:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)"
shows "distinct (free_list (levels (mem_pool_info x p) ! ii))"
proof-
{ 
 let ?i1="(nat (from_l Va t))" and
      ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
      ?i2 = "(nat (from_l Va t + 1))" and
      ?j2 = "(4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))"  
  let ?mp = "mem_pool_info x p"
  let  ?bts = "bits (levels ?mp ! ii)" and ?fl = "free_list (levels ?mp ! ii)"       
  have inv_bitmap1:"(\<forall>j<length (bits (levels (mem_pool_info Va p) ! ii)).
           (get_bit_s Va p ii j = FREE) =
             (buf (mem_pool_info Va p) + j * (max_sz (mem_pool_info Va p) div 4 ^ ii)
                \<in> set (free_list (levels (mem_pool_info Va p) ! ii))))" and
      inv_bitmap2:"(\<forall>j<length (free_list (levels (mem_pool_info Va p) ! ii)).
             \<exists>n<n_max (mem_pool_info Va p) * 4 ^ ii.
               free_list (levels (mem_pool_info Va p) ! ii) ! j =
                 buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ ii))" and
         inv_bitmap3:"distinct (free_list (levels (mem_pool_info Va p) ! ii))"
    using a21 a0  a22  mp_alloc_stm4_lvl_len[OF a0 a8] 
    unfolding Let_def inv_bitmap_freelist_def 
    by fastforce+  
  have from_l_gt0:"0 \<le> from_l Va t" using a1 a2 by linarith    
  have len_levels:"length (levels (mem_pool_info x p)) = length (levels (mem_pool_info Va p))"
    using mp_alloc_stm4_lvl_len[OF a0 a8] by simp
  have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
    using mp_alloc_stm4_maxsz[OF a0 a8] by simp
  have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
    using mp_alloc_stm4_buf[OF a0 a8] by simp
  have from_l:"from_l x = from_l Va" 
    using mp_alloc_stm4_froml[OF a9] by auto
  have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
    using from_l_gt0 by auto
  have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a8] by auto
  have lsizes_x_va:"lsizes x  = lsizes Va"
    by (simp add: a16 mp_alloc_stm4_pre_precond_f_lsz)
  have len_eq:"length (bits (levels (mem_pool_info x p) ! ii)) = 
      length (bits (levels (mem_pool_info Va p) ! ii))" 
  using a22 a8 mp_alloc_stm4_inv_bits_len
  unfolding gvars_conf_stable_def gvars_conf_def
  by fastforce  
  have "inv_mempool_info_mp Va p"        
    using a21 mem_pools a0 unfolding inv_mempool_info_def by auto
  note inv_mempool=this[simplified Let_def]
  have a22':"ii < length (levels (mem_pool_info Va p))"
    using a22 mp_alloc_stm4_inv_mif_len
    by (simp add: len_levels)
  { assume a03:"ii\<noteq>?i2"  
    have "free_list (levels (mem_pool_info x p) ! ii) = 
                 free_list (levels (mem_pool_info Va p) ! ii)" 
      using free_level_x_va[OF a13]  a03 a9 from_l by metis
    then have  "distinct (free_list (levels (mem_pool_info x p) ! ii))"
      using  inv_bitmap3 by auto         
  } 
  moreover { assume a03:"ii=?i2"    
    then have block_n:"(block_num (mem_pool_info Va p) 
                   (blk Va t) (lsizes Va t ! nat (from_l Va t))) = n"
    proof-
      have "lsizes Va t ! nat (from_l Va t) = 
                 ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ 
                   (nat (from_l Va t))"
        using a14 lsizes_x_va a16 a1 a2 a4 a5 a9 from_l by auto
      thus ?thesis using block_n a21 a0 a0  a7   a3 a4 from_l_gt0                 
        by blast                
    qed    
    then have "get_bit_s Va p ( nat (from_l Va t )) n = ALLOCATING"
      using a20 a13 a21 a7 unfolding inv_aux_vars_def
      by (metis Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3))
    moreover have n_len: "n< length (bits (levels (mem_pool_info Va p) ! nat (from_l Va t )))"
      using a03 a22' a6 a7 inv_mempool local.block_n by auto        
    ultimately have "noexist_bits (mem_pool_info Va p) ii (n * 4)"
      using allocating_next_notexists[OF conjunct1[OF conjunct2[OF a21]] a0 _ ] a21 a0 a03 a21 a0 a22'
       from_l_gt0 from_l_suc inv_mempool by auto               
    then have "get_bit_s Va p ii (n*4 + 1) \<noteq> FREE \<and>
               get_bit_s Va p ii (n*4 + 2) \<noteq> FREE \<and>
               get_bit_s Va p ii (n*4 + 3) \<noteq> FREE"
      by (simp add: mult.commute)
    moreover have  "n*4 + 3 < length (bits (levels (mem_pool_info Va p) ! nat (from_l Va t + 1)))"  
      using a03 a22' n_len inv_mempool from_l_gt0 next_block_less_length_bits from_l_suc
      by simp
    ultimately have not_in_freelist:"(buf (mem_pool_info Va p) + (n*4 + 1) * (max_sz (mem_pool_info Va p) div 4 ^ ii)
        \<notin> set (free_list (levels (mem_pool_info Va p) ! ii))) \<and>
          (buf (mem_pool_info Va p) + (n*4 + 2) * (max_sz (mem_pool_info Va p) div 4 ^ ii)
        \<notin> set (free_list (levels (mem_pool_info Va p) ! ii))) \<and>
          (buf (mem_pool_info Va p) + (n*4 + 3) * (max_sz (mem_pool_info Va p) div 4 ^ ii)
        \<notin> set (free_list (levels (mem_pool_info Va p) ! ii)))" 
      using inv_bitmap1 a03
      by (metis (no_types, lifting) add_lessD1 numeral_3_eq_3 
          one_add_one plus_1_eq_Suc semiring_normalization_rules(21)) 
    obtain m where max_sz:"max_sz (mem_pool_info Va p) = 4 * m * 4 ^ n_levels (mem_pool_info Va p)"
      using a21 a0  unfolding inv_mempool_info_def Let_def by auto
    have ls:"4 ^ ii dvd 4 * m * 4 ^ n_levels (mem_pool_info Va p)" using a03 a22
      by (metis dvd_triv_right  inv_mempool len_levels less_imp_le_nat power_le_dvd)         
    have suc_from_l_lt_lsize:"(nat (from_l Va t)) + 1< length (lsizes Va t)"
      using a4 a5 from_l_gt0 by linarith
    have b2:"\<forall>j. (lsizes Va t ! nat (from_l Va t + 1)) * j + blk Va t =
                   addr (max_sz (mem_pool_info Va p)) (buf (mem_pool_info Va p)) (nat (from_l Va t + 1)) 
                          ((block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))*4 + j)"
      using lsizes_addr[OF a0 a14 a17 a21 suc_from_l_lt_lsize] a7 from_l_gt0 block_n 
      by (simp add: Suc_nat_eq_nat_zadd1 add.commute )
    then have b2:"\<forall>j. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t ! 
                      nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * j +
                        blk (mp_alloc_stm4_pre_precond_f Va t p) t =
                   addr (max_sz (mem_pool_info Va p)) (buf (mem_pool_info Va p)) (nat (from_l Va t + 1)) 
                          ((block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))*4 + j)"
      by (metis mp_alloc_stm4_blk mp_alloc_stm4_pre_precond_f_froml mp_alloc_stm4_pre_precond_f_lsz)    
    then  have  "distinct (free_list (levels (mem_pool_info x p) ! ii))" 
    proof-
      have h1:"distinct [lsizes (mp_alloc_stm4_pre_precond_f Va t p) t ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 1 +
     blk (mp_alloc_stm4_pre_precond_f Va t p) t,
     lsizes (mp_alloc_stm4_pre_precond_f Va t p) t ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 2 +
     blk (mp_alloc_stm4_pre_precond_f Va t p) t,
     lsizes (mp_alloc_stm4_pre_precond_f Va t p) t ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 3 +
     blk (mp_alloc_stm4_pre_precond_f Va t p) t]" using b2 a03 a22' inv_mempool mp_alloc_stm3_lm2_inv_1_2  unfolding addr_def
        by (smt add_diff_cancel_left' distinct_length_2_or_more 
               distinct_singleton mult_cancel_right nat_less_le num.distinct(3) num.distinct(5) 
             numeral_eq_iff numeral_eq_one_iff semiring_norm(85))
      have h2:"\<forall>e\<in>set [lsizes (mp_alloc_stm4_pre_precond_f Va t p) t ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 1 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,
             lsizes (mp_alloc_stm4_pre_precond_f Va t p) t ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 2 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t,
             lsizes (mp_alloc_stm4_pre_precond_f Va t p) t ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) * 3 +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t].
       e \<notin> set (free_list (levels (mem_pool_info Va p) ! ii))" 
        using b2 a03 not_in_freelist local.block_n unfolding addr_def apply auto 
         by (metis (no_types) not_in_freelist semiring_normalization_rules(12))
      show ?thesis 
        
        using distinct_lists[OF inv_bitmap3 h1 h2] free_list_x[OF a19] 
         by (metis a03 eq_free_list_mp_alloc_stm4_pre_precond_f mp_alloc_stm4_pre_froml) 
     qed
   } ultimately have "distinct (free_list (levels (mem_pool_info x p) ! ii))" 
      by auto
 
} then show ?thesis by auto
qed




lemma mp_alloc_stm4_inv_bitmap_freelist:
  assumes a0:"p \<in> mem_pools Va" and 
 a1:"\<not> free_l Va t < OK" and
 a2:"free_l Va t \<le> from_l Va t" and
 a3:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a4:"from_l Va t < alloc_l Va t" and
a4':"alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
 alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz " and
 a5:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a6:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a7:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable" and
 a8:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a9:"freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a10:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a11:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a12:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj "and
a12':"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
a12'':"i x t = 4" and
a12''':"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
a12'''':"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
a13:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
a14:
"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a15:" inv_mempool_info Va" and 
 a16:"inv_bitmap_freelist Va " and
 a17:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a18:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" and
a19:"blk x = blk (mp_alloc_stm4_pre_precond_f Va t p)"                                              
shows"inv_bitmap_freelist x"
proof-
  { fix p' 
    assume a00:"p'\<in>mem_pools x"                            
    {assume "p\<noteq>p'"
      moreover have "mem_pool_info x p' = mem_pool_info Va p'"
        using mp_alloc_stm4_pres_mpinfo
        by (metis a11 calculation)
      ultimately have "inv_bitmap_freelist_mp x p'"
        using a18 a00  mp_alloc_stm4_lvl_len[OF a0 a7] mp_alloc_stm4_maxsz[OF a0 a7] 
        mp_alloc_stm4_buf[OF a0 a7] mp_alloc_stm4_froml[OF a8]  mp_alloc_stm4_mempools[OF a7]
        by(simp add: inv_bitmap_freelist_def Let_def) 
    }
    moreover { assume eq_p:"p=p'"               
      let ?mp = "mem_pool_info x p'"            
      have "inv_mempool_info_mp Va p'"
        using a15 eq_p mp_alloc_stm4_mempools[OF a7] a00 unfolding inv_mempool_info_def by auto
      note inv_mempool=this[simplified Let_def]
      {fix i 
        assume a01:"i<length (levels ?mp)" 
        then have inv_bitmap1:"(\<forall>j<length (bits (levels (mem_pool_info Va p') ! i)).
                     (get_bit_s Va p' i j = FREE) =
                       (buf (mem_pool_info Va p') + j * (max_sz (mem_pool_info Va p') div 4 ^ i)
                          \<in> set (free_list (levels (mem_pool_info Va p') ! i))))" and
                   inv_bitmap2:"(\<forall>j<length (free_list (levels (mem_pool_info Va p') ! i)).
                       \<exists>n<n_max (mem_pool_info Va p') * 4 ^ i.
                         free_list (levels (mem_pool_info Va p') ! i) ! j =
                           buf (mem_pool_info Va p') + n * (max_sz (mem_pool_info Va p') div 4 ^ i))" and
                   inv_bitmap3:"distinct (free_list (levels (mem_pool_info Va p') ! i))"
          using a16 eq_p mp_alloc_stm4_mempools[OF a7] a00  a01   mp_alloc_stm4_lvl_len[OF a0 a7] 
          unfolding Let_def inv_bitmap_freelist_def 
          by fastforce+
        let  ?bts = "bits (levels ?mp ! i)" and ?fl = "free_list (levels ?mp ! i)"
        have f1:"(\<forall>j<length ?bts. (?bts ! j = FREE) = (buf ?mp + j * (max_sz ?mp div 4 ^ i) \<in> set ?fl))"
          using assms free_list_updates_inv1 a00 a01 eq_p by blast                
        have f2:" (\<forall>j<length ?fl. \<exists>n<n_max ?mp * 4 ^ i. ?fl ! j = buf ?mp + n * (max_sz ?mp div 4 ^ i))"
          using assms free_list_updates_inv2 a00 a01 eq_p by blast
        have f3:"distinct ?fl" using assms free_list_updates_inv3 a00 a01 eq_p by blast          
        note conjI[OF f1 conjI[OF f2 f3]]
      } then  have "inv_bitmap_freelist_mp x p'"  by auto      
    } 
    ultimately have "inv_bitmap_freelist_mp x p'" by auto
  }
  thus ?thesis unfolding inv_bitmap_freelist_def by auto
qed

lemma noexists_eq_bits: assumes
  a0:"\<forall>j. j\<ge> jj \<and> j\<le> Suc(Suc (Suc jj)) \<longrightarrow>
         get_bit_s x p ii j = get_bit_s Va p ii j" and
  a1:"noexist_bits (mem_pool_info Va p) ii jj"
shows "noexist_bits (mem_pool_info x p) ii jj"
  using a0 a1
  by simp

lemma mp_alloc_stm4_inv_bitmap1: 
  assumes 
 a0:"inv Va" and 
 a1:"p \<in> mem_pools Va" and 
 a2:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
 a4:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a5:"\<not> free_l Va t < OK" and 
 a6:"free_l Va t \<le> from_l Va t" and
 a7:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a8:"n = block_num (mem_pool_info Va p)
      (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
      (lsizes Va t ! nat (from_l Va t)) \<or>
 max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) = NULL" and
 a9:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a10:"from_l Va t < alloc_l Va t" and
 
 a11:"n < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a12:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and 
 a13:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a14:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a15:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a16:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a17:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a18:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a01:"ii < length (levels (mem_pool_info x p))" and
 a02:"jj < length (bits (levels (mem_pool_info x p) ! ii))" 
shows "(get_bit_s x p ii jj = FREE \<or> get_bit_s x p ii jj = FREEING \<or> get_bit_s x p ii jj = ALLOCATED \<or> get_bit_s x p ii jj = ALLOCATING \<longrightarrow>
        (NULL < ii \<longrightarrow> get_bit_s x p (ii - 1) (jj div 4) = DIVIDED) \<and>
        (ii < length (levels (mem_pool_info x p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info x p) (ii + 1) (jj * 4)))"
proof-   
  let ?mp = "mem_pool_info x p"
  have inv:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" 
    using a0 unfolding inv_def by auto
  have from_l_gt0:"0 \<le> from_l Va t" using a6 a5 by linarith    
  have len_levels:"length (levels (mem_pool_info x p)) = length (levels (mem_pool_info Va p))"
    using mp_alloc_stm4_lvl_len[OF a1 a13] by simp
  have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
    using mp_alloc_stm4_maxsz[OF a1 a13] by simp
  have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
    using mp_alloc_stm4_buf[OF a1 a13] by simp
  have from_l:"from_l x = from_l Va" 
    using mp_alloc_stm4_froml[OF a18] by auto
  have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
    using from_l_gt0 by auto
  have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a13] by auto
  have lsizes_x_va:"lsizes x  = lsizes Va" using mp_alloc_stm4_pre_precond_f_lsz a17
    by auto
  let ?i1="(nat (from_l Va t))" and
  ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
  ?i2 = "(nat (from_l Va t + 1))" and
  ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)" and
  ?i1' = "(nat (from_l Va t)) - 1" and
  ?j1' = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) div 4" and
  ?i2' = "(nat (from_l Va t)) + 2"
  let ?j20' = "?j2 * 4" and ?j21' = "(?j2+1) * 4" and ?j22' = "(?j2+2)*4" and 
      ?j23' = "(?j2+3)*4" and ?j24' = "(?j2+4)*4"
  let ?mp = "mem_pool_info x p"
  have "inv_mempool_info_mp Va p"
    using a1  mem_pools inv unfolding inv_mempool_info_def by auto
  note inv_mempool=this[simplified Let_def]  
  have i1_len:"?i1 < length (levels (mem_pool_info Va p))"
    using a10 a1 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
    by auto
  have  i2_len:"?i2 < length (levels (mem_pool_info Va p))"
    using a10 a1 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
    by auto
  have j1_len:"?j1 < length (bits (levels (mem_pool_info Va p) ! ?i1))"
    by (metis i1_len a9 a12 a1 inv inv_mempool_info_def)
  have j2_len:"Suc (Suc (Suc ?j2)) < length (bits (levels (mem_pool_info Va p) ! ?i2))"
    using i1_len i2_len j1_len  inv_mempool  from_l_suc         
    by simp  
  let ?bts = "bits (levels ?mp ! ii)"
  let ?btsva = "(bits (levels (mem_pool_info Va p) ! ii))"
  have a01':"ii < length (levels (mem_pool_info Va p))"          
    using a01 len_levels by auto
  then have inv_bitmap1:
   "\<forall>j < length (bits (levels (mem_pool_info Va p) ! ii)). 
            (?btsva ! j = FREE \<or> ?btsva ! j = FREEING \<or> ?btsva ! j = ALLOCATED \<or> ?btsva ! j = ALLOCATING \<longrightarrow> 
                  (ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) = DIVIDED)
                  \<and> (ii < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (j*4) ))
          \<and> (?btsva ! j = DIVIDED \<longrightarrow> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) = DIVIDED)
          \<and> (?btsva ! j = NOEXIST \<longrightarrow> ii < length (levels (mem_pool_info Va p)) - 1 
                \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (j*4))
          \<and> (?btsva ! j = NOEXIST \<and> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) \<noteq> DIVIDED)"
    using inv  mem_pools a1 
    unfolding Let_def inv_bitmap_def 
    by blast
  have alloc_i1_j1:"get_bit_s Va p ?i1 ?j1 = ALLOCATING"
    using   a7 a0 a12 unfolding inv_aux_vars_def invariant.inv_def 
    by (metis (no_types) Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3))  
  then have alloc_predi1_j1:"?i1 > 0 \<longrightarrow> get_bit_s Va p (?i1 - 1) (?j1 div 4) = DIVIDED"
    using inv_bitmap1 i1_len j1_len inv a1 unfolding Let_def inv_bitmap_def by blast
  have  nexisti2:"noexist_bits (mem_pool_info Va p) ?i2 ?j2" 
   using a1  conjunct1[OF conjunct2[OF inv], simplified Let_def inv_bitmap_def] i1_len j1_len
         alloc_i1_j1 from_l_suc  i2_len i1_len j1_len a1
   by (smt One_nat_def Suc_pred add.commute inv_mempool nat_add_left_cancel_less plus_1_eq_Suc)
  have nexisti3:"?i2 < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> 
        noexist_bits (mem_pool_info Va p) ?i2' ?j20' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j21' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j22' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j23'"    
  proof-  
    { assume "?i2 < length (levels (mem_pool_info Va p)) - 1"    
      then have a00:"\<forall>j<length (bits (levels (mem_pool_info Va p) ! ?i2)).
                get_bit_s Va p ?i2 j = NOEXIST \<longrightarrow> noexist_bits (mem_pool_info Va p) ?i2' (j * 4)"      
        using a1  conjunct1[OF conjunct2[OF inv], simplified Let_def inv_bitmap_def] i2_len
           from_l_suc by auto    
      then have  "noexist_bits (mem_pool_info Va p) ?i2' ?j20' \<and>
                 noexist_bits (mem_pool_info Va p) ?i2' ?j21' \<and>
                 noexist_bits (mem_pool_info Va p) ?i2' ?j22' \<and> 
                 noexist_bits (mem_pool_info Va p) ?i2' ?j23'"
      using j2_len nexisti2 Suc_lessD
      by (smt One_nat_def add.commute add_2_eq_Suc' add_Suc_right numeral_3_eq_3 plus_1_eq_Suc)
    }
    thus ?thesis by fastforce    
  qed    
  let  ?bts = "bits (levels ?mp ! ii)" and ?fl = "free_list (levels ?mp ! ii)"
  have a02':"jj < length (bits (levels (mem_pool_info Va p) ! ii))"
    using a02 a13 unfolding gvars_conf_def gvars_conf_stable_def
    by (simp add: mp_alloc_stm4_inv_bits_len)             
  have eq_len:"length (bits (levels (mem_pool_info x p) ! ii)) = 
        length (bits (levels (mem_pool_info Va p) ! ii))" 
    using mp_alloc_stm4_inv_bits_len  a14 a15 length_list_update_n
    by metis 
  have inv_va:"(?btsva ! jj = FREE \<or> ?btsva ! jj = FREEING \<or> ?btsva ! jj = ALLOCATED \<or> ?btsva ! jj = ALLOCATING \<longrightarrow> 
                (ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) = DIVIDED)
                \<and> (ii < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (jj*4) ))
        \<and> (?btsva ! jj = DIVIDED \<longrightarrow> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) = DIVIDED)
        \<and> (?btsva ! jj = NOEXIST \<longrightarrow> ii < length (levels (mem_pool_info Va p)) - 1 
              \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (jj*4))
        \<and> (?btsva ! jj = NOEXIST \<and> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) \<noteq> DIVIDED)"
    using inv_bitmap1 a02' by auto
  { assume a05:"\<not>((ii=?i1 \<and> jj=?j1) \<or>
                 (ii=?i2 \<and> jj\<ge> ?j2 \<and> jj< ?j2+4) \<or> 
                 (ii=?i2' \<and> jj\<ge> ?j20' \<and> jj< ?j24') \<or> 
                 (?i1 >0 \<and> ii = (?i1 - 1) \<and> jj = ?j1 div 4))"
    then have  a050':"\<not>(ii=?i1 \<and> jj=?j1)" and 
               a051': "\<not>(ii=?i2 \<and> jj\<ge> ?j2 \<and> jj<?j2 + 4)" and 
               a052':"\<not>(ii=?i2' \<and> jj\<ge> ?j20' \<and> jj< ?j24')" and 
               a053':" \<not>(?i1 >0 \<and> ii = (?i1 - 1) \<and> jj = ?j1 div 4)"
      by force+       
    have eq_get_bit_i_j:"get_bit_s x p ii jj  = get_bit_s Va p ii jj"
      using same_bit_mp_alloc_x_va[OF a14[simplified a18[simplified mp_alloc_stm4_froml[OF a18], THEN sym]] a15, of ii jj]
      using a050' a051' by auto 
    have  eq_get_bit_i1_j1:"ii>0 \<longrightarrow> get_bit_s x p (ii-1) (jj div 4) = get_bit_s Va p (ii-1) (jj div 4)"    
    proof-
    { assume a06:"ii>0" 
      then have  " \<not>((ii - 1) = ?i1 \<and> jj div 4 = ?j1)"      
        using a050' a051'  from_l_suc by fastforce    
      moreover have "\<forall>j. j\<ge> ?j2 \<and> j\<le> ?j2+3 \<longrightarrow> \<not>((ii - 1) = ?i2 \<and> jj div 4 = j)"
        using a051' a052' from_l_gt0 by fastforce 
      ultimately have "get_bit_s x p (ii-1) (jj div 4) = get_bit_s Va p (ii-1) (jj div 4)"
       using same_bit_mp_alloc_x_va[OF a14[simplified a18[simplified mp_alloc_stm4_froml[OF a18], THEN sym]] a15, 
         of "ii -1" "jj div 4"] by auto
    } thus ?thesis by auto qed   
    have  eq_get_bit_i2_j2:"\<forall>j. j\<ge> (jj * 4) \<and> j\<le> Suc(Suc (Suc (jj * 4))) \<longrightarrow>
           get_bit_s x p (ii+1) j = get_bit_s Va p (ii+1) j"
    proof-      
      { fix j
        assume a00:"j\<ge> (jj * 4) \<and> j\<le> (jj * 4)+3"
        then have  n1:"\<not>((ii + 1) = ?i1 \<and> j = ?j1)"      
          using a053' from_l_suc by auto                     
        have n2:"\<forall>j. j\<ge> ?j2 \<and> j\<le> ?j2+3 \<longrightarrow> \<not>((ii + 1) = ?i2 \<and> jj * 4 = j)"
        using a050' from_l_gt0 by fastforce
        have "get_bit_s x p (ii+1) j = get_bit_s Va p (ii+1) j" 
          using same_bit_mp_alloc_x_va[OF a14[simplified a18[simplified mp_alloc_stm4_froml[OF a18], THEN sym]] a15, 
         of "ii + 1" "j"] n1 n2 a00 
          apply (cases "j=jj*4") by auto
      } thus ?thesis by auto 
    qed    
    { assume a06: "get_bit_s x p ii jj = FREE \<or>
                 get_bit_s x p ii jj = FREEING \<or> 
                 get_bit_s x p ii jj = ALLOCATED \<or> 
                 get_bit_s x p ii jj = ALLOCATING"
      { assume a07: "NULL < ii" 
        then have  "get_bit_s x p (ii - 1) (jj div 4) = DIVIDED" 
          using a06 a07 eq_get_bit_i1_j1  eq_get_bit_i_j
          using inv_va by auto
      }
      moreover {
        assume a07:"ii < length (levels (mem_pool_info x p)) - 1"
        then have  ilen:"ii < length (levels (mem_pool_info Va p)) - 1"
          by (simp add: len_levels)
        have "get_bit_s Va p ii jj = FREE \<or>
                 get_bit_s Va p ii jj = FREEING \<or> 
                 get_bit_s Va p ii jj = ALLOCATED \<or> 
                 get_bit_s Va p ii jj = ALLOCATING" using eq_get_bit_i_j a06 by auto 
        then have "noexist_bits (mem_pool_info Va p) (ii + 1) (jj * 4)"
          using ilen  inv_va
          by simp 
        then have "noexist_bits (mem_pool_info x p) (ii + 1) (jj * 4)" 
          using eq_get_bit_i2_j2 by (simp add: numeral_3_eq_3)
      }
      ultimately have ?thesis by auto
    } then have ?thesis by auto
  }
  moreover { 
    assume a06:"(ii=?i1 \<and> jj=?j1)"
    then have  "get_bit_s x p ii jj = DIVIDED"
      using get_bit_x_l_b a14 a18 from_l from_l_gt0 i1_len j1_len by presburger 
    then have ?thesis by auto 
  }
  moreover { 
    assume a06: "(ii=?i2 \<and> jj\<ge> ?j2 \<and> jj<?j2+4)" 
    then have a06':"jj=?j2 \<or> jj=?j2+1 \<or> jj=?j2+2 \<or> jj =?j2 + 3" by auto
    { assume a07:"NULL < ii"
      { assume a08:"jj=?j2"
        then have  get_bit:"get_bit_s x p ii jj = ALLOCATING"
        using a02 a06 a15 eq_len get_bit_x_l1_b4 i2_len from_l_gt0 i1_len j1_len
        by (metis  mult.commute)    
        then have "get_bit_s x p (ii-1) (jj div 4) = DIVIDED"
          using a06 a08 get_bit_x_l_b a14 a18 from_l from_l_gt0 i1_len j1_len
          by (simp add: a18  i1_len j1_len from_l_suc)                   
      }
      moreover { 
        assume a07:"jj\<noteq>?j2"
        have  a07':"jj div 4 = ?j1" using a06 a07 by auto      
        have  "get_bit_s x p ii jj = FREE"
          using  a06 a02 a15  a07  from_l mp_alloc_stm4_inv_bits_len a18 mp_alloc_stm4_pre_precond_f_bn
          by (auto simp add:   mp_alloc_stm4_pre_precond_f_bn)
        have "get_bit_s x p (ii-1) (jj div 4) = DIVIDED"
          using a06 a07' a14 a18 from_l from_l_gt0 i1_len j1_len                  
          by (simp add: a18 get_bit_x_l_b i1_len j1_len from_l_suc)
      } 
      ultimately have "get_bit_s x p (ii-1) (jj div 4) = DIVIDED" by fastforce
    }
    moreover { assume a07:"ii < length (levels (mem_pool_info x p)) - 1 "
      then have get_s:"\<forall>j. j\<ge> (jj * 4) \<and> j\<le> Suc(Suc (Suc (jj * 4))) \<longrightarrow>
                   get_bit_s x p (ii+1) j = get_bit_s Va p (ii+1) j"
        using same_bit_mp_alloc_x_va[OF a14[simplified a18[simplified mp_alloc_stm4_froml[OF a18], 
                                     THEN sym]] a15, of "ii + 1" "jj*4"]  a06 
        by (metis Suc_1 Suc_eq_plus1 a14 a18 add.right_neutral add_Suc_right add_left_cancel 
                  from_l from_l_suc same_bit_mp_alloc_stm4_pre_precond_f1 zero_neq_numeral)
      then have "noexist_bits (mem_pool_info x p) (ii + 1) (jj*4)"
        using a07[simplified len_levels]  a06 inv_va nexisti2  
                noexists_eq_bits[OF get_s] a06'
        by fastforce                    
    } 
    ultimately have ?thesis by fastforce      
  }
  moreover { 
    assume a06: "(ii=?i2' \<and> jj\<ge> ?j20' \<and> jj< ?j24')"
    then have a06':"jj=?j20' \<or> jj=?j20'+1 \<or> jj=?j20'+2 \<or> jj=?j20'+3 \<or>
                   jj=?j21' \<or> jj=?j21'+1 \<or> jj=?j21'+2 \<or> jj=?j21'+3 \<or>
                   jj=?j22' \<or> jj=?j22'+1 \<or> jj=?j22'+2 \<or> jj=?j22'+3 \<or>
                   jj=?j23' \<or> jj=?j23'+1 \<or> jj=?j23'+2 \<or> jj=?j23' + 3"      
      by presburger
    then have  eq_get_bit_i_j:"get_bit_s x p ii jj  = get_bit_s Va p ii jj"
      using same_bit_mp_alloc_x_va[OF a14[simplified a18[simplified mp_alloc_stm4_froml[OF a18], 
                                                         THEN sym]] a15, of ii jj] using a06
      by (simp add: from_l_suc)
    have i2_lt_length:"?i2 < length (levels (mem_pool_info Va p)) - 1" using a06 a01
      by (simp add: len_levels)
   { assume a07: "get_bit_s x p ii jj = FREE \<or>
                 get_bit_s x p ii jj = FREEING \<or> 
                 get_bit_s x p ii jj = ALLOCATED \<or> 
                 get_bit_s x p ii jj = ALLOCATING"
      have  "get_bit_s Va p ii jj = NOEXIST"         
        using a07 a06 inv_va  nexisti3[simplified i2_lt_length] a06'  
        by auto
      then have  "get_bit_s x p ii jj = NOEXIST" using  eq_get_bit_i_j by auto     
    } then have ?thesis by auto
  }
  moreover { 
    assume a06:" (?i1 >0 \<and> ii = (?i1 - 1) \<and> jj = ?j1 div 4)"    
    then have  eq_get_bit_i_j:"get_bit_s x p ii jj  = get_bit_s Va p ii jj"
      using same_bit_mp_alloc_x_va[OF a14[simplified a18[simplified mp_alloc_stm4_froml[OF a18], 
                                                         THEN sym]] a15, of ii jj]       
      by linarith    
    then have get_bit_divided:"get_bit_s x p ii jj = DIVIDED"  using a06  alloc_predi1_j1 by simp
    { assume a06: "get_bit_s x p ii jj = FREE \<or> get_bit_s x p ii jj = FREEING \<or> 
                 get_bit_s x p ii jj = ALLOCATED \<or> get_bit_s x p ii jj = ALLOCATING"
      then have ?thesis using get_bit_divided by auto
    } then have ?thesis by fastforce
  }
  ultimately show ?thesis  by fastforce
qed

lemma mp_alloc_stm4_inv_bitmap2: 
  assumes 
 a0:"inv Va" and
 a1:"p \<in> mem_pools Va" and 
 a2:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
 a3:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
 a4:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a5:"\<not> free_l Va t < OK" and
 a6:"free_l Va t \<le> from_l Va t" and
 a7:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a8:"n = block_num (mem_pool_info Va p)
      (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
      (lsizes Va t ! nat (from_l Va t)) \<or>
 max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) = NULL" and
 a9:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a10:"from_l Va t < alloc_l Va t" and
 a11:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a12:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a13:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a14:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a15:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a16:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a17:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a01:"ii < length (levels (mem_pool_info x p))" and
 a02:"jj < length (bits (levels (mem_pool_info x p) ! ii))" and 
 a03:"get_bit_s x p ii jj = DIVIDED" and
 a04:"0 < ii"
shows "get_bit_s x p (ii - 1) (jj div 4) = DIVIDED"
proof-   
  let ?mp = "mem_pool_info x p"
  have inv:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" 
    using a0 unfolding inv_def by auto
  have from_l_gt0:"0 \<le> from_l Va t" using a6 a5 by linarith    
  have len_levels:"length (levels (mem_pool_info x p)) = length (levels (mem_pool_info Va p))"
    using mp_alloc_stm4_lvl_len[OF a1 a12] by simp
  have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
    using mp_alloc_stm4_maxsz[OF a1 a12] by simp
  have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
    using mp_alloc_stm4_buf[OF a1 a12] by simp
  have from_l:"from_l x = from_l Va" 
    using mp_alloc_stm4_froml[OF a17] by auto
  have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
    using from_l_gt0 by auto
  have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a12] by auto
  have lsizes_x_va:"lsizes x  = lsizes Va" using mp_alloc_stm4_pre_precond_f_lsz a16
    by auto
  let ?i1="(nat (from_l Va t))" and
  ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
  ?i2 = "(nat (from_l Va t + 1))" and
  ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)" and
  ?i1' = "(nat (from_l Va t)) - 1" and
  ?j1' = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) div 4" and
  ?i2' = "(nat (from_l Va t)) + 2"
  let ?j20' = "?j2 * 4" and ?j21' = "(?j2+1) * 4" and ?j22' = "(?j2+2)*4" and 
      ?j23' = "(?j2+3)*4" and ?j24' = "(?j2+4)*4"
  let ?mp = "mem_pool_info x p"
  have "inv_mempool_info_mp Va p"
    using a1  mem_pools inv unfolding inv_mempool_info_def by auto
  note inv_mempool=this[simplified Let_def]  
  have i1_len:"?i1 < length (levels (mem_pool_info Va p))"
    using a10 a1 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
    by auto
  have  i2_len:"?i2 < length (levels (mem_pool_info Va p))"
    using a10 a1 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
    by auto
  have j1_len:"?j1 < length (bits (levels (mem_pool_info Va p) ! ?i1))"
    by (metis i1_len a9 a11 a1 inv inv_mempool_info_def)
  have j2_len:"Suc (Suc (Suc ?j2)) < length (bits (levels (mem_pool_info Va p) ! ?i2))"
    using i1_len i2_len j1_len  inv_mempool  from_l_suc         
    by simp  
  let ?bts = "bits (levels ?mp ! ii)"
  let ?btsva = "(bits (levels (mem_pool_info Va p) ! ii))"
  have a01':"ii < length (levels (mem_pool_info Va p))"          
    using a01 len_levels by auto
  then have inv_bitmap1:
   "\<forall>j < length (bits (levels (mem_pool_info Va p) ! ii)). 
            (?btsva ! j = FREE \<or> ?btsva ! j = FREEING \<or> ?btsva ! j = ALLOCATED \<or> ?btsva ! j = ALLOCATING \<longrightarrow> 
                  (ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) = DIVIDED)
                  \<and> (ii < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (j*4) ))
          \<and> (?btsva ! j = DIVIDED \<longrightarrow> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) = DIVIDED)
          \<and> (?btsva ! j = NOEXIST \<longrightarrow> ii < length (levels (mem_pool_info Va p)) - 1 
                \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (j*4))
          \<and> (?btsva ! j = NOEXIST \<and> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) \<noteq> DIVIDED)"
    using inv  mem_pools a1 
    unfolding Let_def inv_bitmap_def 
    by blast
  have alloc_i1_j1:"get_bit_s Va p ?i1 ?j1 = ALLOCATING"
    using   a7 a0 a11 unfolding inv_aux_vars_def invariant.inv_def 
    by (metis (no_types) Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3))  
  then have alloc_predi1_j1:"?i1 > 0 \<longrightarrow> get_bit_s Va p (?i1 - 1) (?j1 div 4) = DIVIDED"
    using inv_bitmap1 i1_len j1_len inv a1 unfolding Let_def inv_bitmap_def by blast
  have  nexisti2:"noexist_bits (mem_pool_info Va p) ?i2 ?j2" 
   using a1  conjunct1[OF conjunct2[OF inv], simplified Let_def inv_bitmap_def] i1_len j1_len
         alloc_i1_j1 from_l_suc  i2_len i1_len j1_len a1
   by (smt One_nat_def Suc_pred add.commute inv_mempool nat_add_left_cancel_less plus_1_eq_Suc)
  have nexisti3:"?i2 < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> 
        noexist_bits (mem_pool_info Va p) ?i2' ?j20' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j21' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j22' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j23'"    
  proof-  
    { assume "?i2 < length (levels (mem_pool_info Va p)) - 1"    
      then have a00:"\<forall>j<length (bits (levels (mem_pool_info Va p) ! ?i2)).
                get_bit_s Va p ?i2 j = NOEXIST \<longrightarrow> noexist_bits (mem_pool_info Va p) ?i2' (j * 4)"      
        using a1  conjunct1[OF conjunct2[OF inv], simplified Let_def inv_bitmap_def] i2_len
           from_l_suc by auto    
      then have  "noexist_bits (mem_pool_info Va p) ?i2' ?j20' \<and>
                 noexist_bits (mem_pool_info Va p) ?i2' ?j21' \<and>
                 noexist_bits (mem_pool_info Va p) ?i2' ?j22' \<and> 
                 noexist_bits (mem_pool_info Va p) ?i2' ?j23'"
      using j2_len nexisti2 Suc_lessD
      by (smt One_nat_def add.commute add_2_eq_Suc' add_Suc_right numeral_3_eq_3 plus_1_eq_Suc)
    }
    thus ?thesis by fastforce    
  qed    
  let  ?bts = "bits (levels ?mp ! ii)" and ?fl = "free_list (levels ?mp ! ii)"
  have a02':"jj < length (bits (levels (mem_pool_info Va p) ! ii))"
    using a02 a12 unfolding gvars_conf_def gvars_conf_stable_def
    by (simp add: mp_alloc_stm4_inv_bits_len)             
  have eq_len:"length (bits (levels (mem_pool_info x p) ! ii)) = 
        length (bits (levels (mem_pool_info Va p) ! ii))" 
    using mp_alloc_stm4_inv_bits_len  a13 a14 length_list_update_n
    by metis 
  have inv_va:"(?btsva ! jj = FREE \<or> ?btsva ! jj = FREEING \<or> ?btsva ! jj = ALLOCATED \<or> ?btsva ! jj = ALLOCATING \<longrightarrow> 
                (ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) = DIVIDED)
                \<and> (ii < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (jj*4) ))
        \<and> (?btsva ! jj = DIVIDED \<longrightarrow> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) = DIVIDED)
        \<and> (?btsva ! jj = NOEXIST \<longrightarrow> ii < length (levels (mem_pool_info Va p)) - 1 
              \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (jj*4))
        \<and> (?btsva ! jj = NOEXIST \<and> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) \<noteq> DIVIDED)"
    using inv_bitmap1 a02' by auto
  { assume a05:"\<not>((ii=?i1 \<and> jj=?j1) \<or>
                 (ii=?i2 \<and> jj\<ge> ?j2 \<and> jj< ?j2+4) \<or> 
                 (ii=?i2' \<and> jj\<ge> ?j20' \<and> jj< ?j24') \<or> 
                 (?i1 >0 \<and> ii = (?i1 - 1) \<and> jj = ?j1 div 4))"
    then have  a050':"\<not>(ii=?i1 \<and> jj=?j1)" and 
               a051': "\<not>(ii=?i2 \<and> jj\<ge> ?j2 \<and> jj<?j2 + 4)" and 
               a052':"\<not>(ii=?i2' \<and> jj\<ge> ?j20' \<and> jj< ?j24')" and 
               a053':" \<not>(?i1 >0 \<and> ii = (?i1 - 1) \<and> jj = ?j1 div 4)"
      by force+       
    have eq_get_bit_i_j:"get_bit_s x p ii jj  = get_bit_s Va p ii jj"
      using same_bit_mp_alloc_x_va[OF a13[simplified a17[simplified mp_alloc_stm4_froml[OF a17], THEN sym]] a14, of ii jj]
      using a050' a051' by auto 
    have  eq_get_bit_i1_j1:"ii>0 \<longrightarrow> get_bit_s x p (ii-1) (jj div 4) = get_bit_s Va p (ii-1) (jj div 4)"    
    proof-
    { assume a06:"ii>0" 
      then have  " \<not>((ii - 1) = ?i1 \<and> jj div 4 = ?j1)"      
        using a050' a051'  from_l_suc by fastforce    
      moreover have "\<forall>j. j\<ge> ?j2 \<and> j\<le> ?j2+3 \<longrightarrow> \<not>((ii - 1) = ?i2 \<and> jj div 4 = j)"
        using a051' a052' from_l_gt0 by fastforce 
      ultimately have "get_bit_s x p (ii-1) (jj div 4) = get_bit_s Va p (ii-1) (jj div 4)"
       using same_bit_mp_alloc_x_va[OF a13[simplified a17[simplified mp_alloc_stm4_froml[OF a17], THEN sym]] a14, 
         of "ii -1" "jj div 4"] by auto
    } thus ?thesis by auto qed   
    have  eq_get_bit_i2_j2:"\<forall>j. j\<ge> (jj * 4) \<and> j\<le> Suc(Suc (Suc (jj * 4))) \<longrightarrow>
           get_bit_s x p (ii+1) j = get_bit_s Va p (ii+1) j"
    proof-      
      { fix j
        assume a00:"j\<ge> (jj * 4) \<and> j\<le> (jj * 4)+3"
        then have  n1:"\<not>((ii + 1) = ?i1 \<and> j = ?j1)"      
          using a053' from_l_suc by auto                     
        have n2:"\<forall>j. j\<ge> ?j2 \<and> j\<le> ?j2+3 \<longrightarrow> \<not>((ii + 1) = ?i2 \<and> jj * 4 = j)"
        using a050' from_l_gt0 by fastforce
        have "get_bit_s x p (ii+1) j = get_bit_s Va p (ii+1) j" 
          using same_bit_mp_alloc_x_va[OF a13[simplified a17[simplified mp_alloc_stm4_froml[OF a17], THEN sym]] a14, 
         of "ii + 1" "j"] n1 n2 a00 
          apply (cases "j=jj*4") by auto
      } thus ?thesis by auto 
    qed
    then have ?thesis
      using a03 a04 eq_get_bit_i1_j1 eq_get_bit_i_j inv_va by auto
  }
  moreover { 
    assume a06:"(ii=?i1 \<and> jj=?j1)"     
    then have ?thesis using a03 a04
      by (metis Suc_eq_plus1 Suc_pred a13 a17 
               add.commute add_2_eq_Suc' add_cancel_right_right 
               alloc_predi1_j1 from_l from_l_suc 
             same_bit_mp_alloc_stm4_pre_precond_f zero_neq_numeral)     
  }
  moreover { 
    assume a06: "(ii=?i2 \<and> jj\<ge> ?j2 \<and> jj<?j2+4)"     
    then have a06':"jj=?j2 \<or> jj=?j2+1 \<or> jj=?j2+2 \<or> jj =?j2 + 3" by auto
    have l1:"(ii - 1) = ?i1 \<and> (jj div 4) = ?j1" 
      using a2 a03 a04 a01 a02  a02' a06 a13 a14 a06' 
            from_l_gt0 from_l_suc 
      by (metis add.commute add_mult_distrib2 
              diff_add_inverse2 div_nat_eqI mult.commute 
               nat_mult_1_right plus_1_eq_Suc)    
    then have ?thesis using get_bit_x_l_b[OF l1]  a13 
       from_l from_l_gt0 from_l_suc i1_len       
      by (simp add: a17 j1_len l1)
  }
  moreover { 
    assume a06: "(ii=?i2' \<and> jj\<ge> ?j20' \<and> jj< ?j24')"
    then have a06':"jj=?j20' \<or> jj=?j20'+1 \<or> jj=?j20'+2 \<or> jj=?j20'+3 \<or>
                   jj=?j21' \<or> jj=?j21'+1 \<or> jj=?j21'+2 \<or> jj=?j21'+3 \<or>
                   jj=?j22' \<or> jj=?j22'+1 \<or> jj=?j22'+2 \<or> jj=?j22'+3 \<or>
                   jj=?j23' \<or> jj=?j23'+1 \<or> jj=?j23'+2 \<or> jj=?j23' + 3"      
      by presburger
    then have  eq_get_bit_i_j:"get_bit_s x p ii jj  = get_bit_s Va p ii jj"
      using same_bit_mp_alloc_x_va[OF a13[simplified a17[simplified mp_alloc_stm4_froml[OF a17], 
                                                         THEN sym]] a14, of ii jj] using a06
      by (simp add: from_l_suc)
    moreover have i2_lt_length:"?i2 < length (levels (mem_pool_info Va p)) - 1" using 
      a06[simplified len_levels] a01[simplified len_levels]
      by simp   
    then have  "get_bit_s Va p ii jj = NOEXIST"         
      using a06 a01 a06 inv_va  nexisti3 a06'  a06[simplified len_levels] a01[simplified len_levels]
      by auto
    ultimately have  ?thesis 
      using  a03 by auto         
  }
  moreover { 
    assume a06:" (?i1 >0 \<and> ii = (?i1 - 1) \<and> jj = ?j1 div 4)"    
    then have  eq_get_bit_i_j:"get_bit_s x p ii jj  = get_bit_s Va p ii jj"
      using same_bit_mp_alloc_x_va[OF a13[simplified a17[simplified mp_alloc_stm4_froml[OF a17], 
                                                         THEN sym]] a14, of ii jj]       
      by linarith    
    have ?thesis using a03 a04 a13 a17 from_l inv_va same_bit_mp_alloc_stm4_pre_precond_f1
                       calculation(1) calculation(2) calculation(3) calculation(4)
      by (smt Suc_pred add_diff_cancel_left' int_nat_eq inv_va of_nat_Suc plus_1_eq_Suc) 
  }
  ultimately show ?thesis  by fastforce
qed

lemma mp_alloc_stm4_inv_bitmap3: 
  assumes 
 a0:"inv Va" and 
 a1:"p \<in> mem_pools Va" and 
 a2:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
 a4:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a5:"\<not> free_l Va t < OK" and 
 a6:"free_l Va t \<le> from_l Va t" and
 a7:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a8:"n = block_num (mem_pool_info Va p)
      (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
      (lsizes Va t ! nat (from_l Va t)) \<or>
 max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) = NULL" and
 a9:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a10:"from_l Va t < alloc_l Va t" and
 
 a11:"n < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a12:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and 
 a13:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a14:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a15:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a16:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a17:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a18:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a01:"ii < length (levels (mem_pool_info x p))" and
 a02:"jj < length (bits (levels (mem_pool_info x p) ! ii))" and 
 a03:"get_bit_s x p ii jj = NOEXIST" and
 a04:"ii < length (levels (mem_pool_info x p)) - 1 "
shows "noexist_bits (mem_pool_info x p) (ii + 1) (jj * 4)"
proof-   
  let ?mp = "mem_pool_info x p"
  have inv:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" 
    using a0 unfolding inv_def by auto
  have from_l_gt0:"0 \<le> from_l Va t" using a6 a5 by linarith    
  have len_levels:"length (levels (mem_pool_info x p)) = length (levels (mem_pool_info Va p))"
    using mp_alloc_stm4_lvl_len[OF a1 a13] by simp
  have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
    using mp_alloc_stm4_maxsz[OF a1 a13] by simp
  have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
    using mp_alloc_stm4_buf[OF a1 a13] by simp
  have from_l:"from_l x = from_l Va" 
    using mp_alloc_stm4_froml[OF a18] by auto
  have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
    using from_l_gt0 by auto
  have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a13] by auto
  have lsizes_x_va:"lsizes x  = lsizes Va" using mp_alloc_stm4_pre_precond_f_lsz a17
    by auto
  let ?i1="(nat (from_l Va t))" and
  ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
  ?i2 = "(nat (from_l Va t + 1))" and
  ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)" and
  ?i1' = "(nat (from_l Va t)) - 1" and
  ?j1' = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) div 4" and
  ?i2' = "(nat (from_l Va t)) + 2"
  let ?j20' = "?j2 * 4" and ?j21' = "(?j2+1) * 4" and ?j22' = "(?j2+2)*4" and 
      ?j23' = "(?j2+3)*4" and ?j24' = "(?j2+4)*4"
  let ?mp = "mem_pool_info x p"
  have "inv_mempool_info_mp Va p"
    using a1  mem_pools inv unfolding inv_mempool_info_def by auto
  note inv_mempool=this[simplified Let_def]  
  have i1_len:"?i1 < length (levels (mem_pool_info Va p))"
    using a10 a1 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
    by auto
  have  i2_len:"?i2 < length (levels (mem_pool_info Va p))"
    using a10 a1 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
    by auto
  have j1_len:"?j1 < length (bits (levels (mem_pool_info Va p) ! ?i1))"
    by (metis i1_len a9 a12 a1 inv inv_mempool_info_def)
  have j2_len:"Suc (Suc (Suc ?j2)) < length (bits (levels (mem_pool_info Va p) ! ?i2))"
    using i1_len i2_len j1_len  inv_mempool  from_l_suc         
    by simp  
  let ?bts = "bits (levels ?mp ! ii)"
  let ?btsva = "(bits (levels (mem_pool_info Va p) ! ii))"
  have a01':"ii < length (levels (mem_pool_info Va p))"          
    using a01 len_levels by auto
  then have inv_bitmap1:
   "\<forall>j < length (bits (levels (mem_pool_info Va p) ! ii)). 
            (?btsva ! j = FREE \<or> ?btsva ! j = FREEING \<or> ?btsva ! j = ALLOCATED \<or> ?btsva ! j = ALLOCATING \<longrightarrow> 
                  (ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) = DIVIDED)
                  \<and> (ii < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (j*4) ))
          \<and> (?btsva ! j = DIVIDED \<longrightarrow> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) = DIVIDED)
          \<and> (?btsva ! j = NOEXIST \<longrightarrow> ii < length (levels (mem_pool_info Va p)) - 1 
                \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (j*4))
          \<and> (?btsva ! j = NOEXIST \<and> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) \<noteq> DIVIDED)"
    using inv  mem_pools a1 
    unfolding Let_def inv_bitmap_def 
    by blast
  have alloc_i1_j1:"get_bit_s Va p ?i1 ?j1 = ALLOCATING"
    using   a7 a0 a12 unfolding inv_aux_vars_def invariant.inv_def 
    by (metis (no_types) Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3))  
  then have alloc_predi1_j1:"?i1 > 0 \<longrightarrow> get_bit_s Va p (?i1 - 1) (?j1 div 4) = DIVIDED"
    using inv_bitmap1 i1_len j1_len inv a1 unfolding Let_def inv_bitmap_def by blast
  have  nexisti2:"noexist_bits (mem_pool_info Va p) ?i2 ?j2" 
   using a1  conjunct1[OF conjunct2[OF inv], simplified Let_def inv_bitmap_def] i1_len j1_len
         alloc_i1_j1 from_l_suc  i2_len i1_len j1_len a1
   by (smt One_nat_def Suc_pred add.commute inv_mempool nat_add_left_cancel_less plus_1_eq_Suc)
  have nexisti3:"?i2 < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> 
        noexist_bits (mem_pool_info Va p) ?i2' ?j20' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j21' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j22' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j23'"    
  proof-  
    { assume "?i2 < length (levels (mem_pool_info Va p)) - 1"    
      then have a00:"\<forall>j<length (bits (levels (mem_pool_info Va p) ! ?i2)).
                get_bit_s Va p ?i2 j = NOEXIST \<longrightarrow> noexist_bits (mem_pool_info Va p) ?i2' (j * 4)"      
        using a1  conjunct1[OF conjunct2[OF inv], simplified Let_def inv_bitmap_def] i2_len
           from_l_suc by auto    
      then have  "noexist_bits (mem_pool_info Va p) ?i2' ?j20' \<and>
                 noexist_bits (mem_pool_info Va p) ?i2' ?j21' \<and>
                 noexist_bits (mem_pool_info Va p) ?i2' ?j22' \<and> 
                 noexist_bits (mem_pool_info Va p) ?i2' ?j23'"
      using j2_len nexisti2 Suc_lessD
      by (smt One_nat_def add.commute add_2_eq_Suc' add_Suc_right numeral_3_eq_3 plus_1_eq_Suc)
    }
    thus ?thesis by fastforce    
  qed    
  let  ?bts = "bits (levels ?mp ! ii)" and ?fl = "free_list (levels ?mp ! ii)"
  have a02':"jj < length (bits (levels (mem_pool_info Va p) ! ii))"
    using a02 a13 unfolding gvars_conf_def gvars_conf_stable_def
    by (simp add: mp_alloc_stm4_inv_bits_len)             
  have eq_len:"length (bits (levels (mem_pool_info x p) ! ii)) = 
        length (bits (levels (mem_pool_info Va p) ! ii))" 
    using mp_alloc_stm4_inv_bits_len  a14 a15 length_list_update_n
    by metis 
  have inv_va:"(?btsva ! jj = FREE \<or> ?btsva ! jj = FREEING \<or> ?btsva ! jj = ALLOCATED \<or> ?btsva ! jj = ALLOCATING \<longrightarrow> 
                (ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) = DIVIDED)
                \<and> (ii < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (jj*4) ))
        \<and> (?btsva ! jj = DIVIDED \<longrightarrow> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) = DIVIDED)
        \<and> (?btsva ! jj = NOEXIST \<longrightarrow> ii < length (levels (mem_pool_info Va p)) - 1 
              \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (jj*4))
        \<and> (?btsva ! jj = NOEXIST \<and> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) \<noteq> DIVIDED)"
    using inv_bitmap1 a02' by auto
  { assume a05:"\<not>((ii=?i1 \<and> jj=?j1) \<or>
                 (ii=?i2 \<and> jj\<ge> ?j2 \<and> jj< ?j2+4) \<or>                   
                 (?i1 >0 \<and> ii = (?i1 - 1) \<and> jj = ?j1 div 4))"
    then have  a050':"\<not>(ii=?i1 \<and> jj=?j1)" and 
               a051': "\<not>(ii=?i2 \<and> jj\<ge> ?j2 \<and> jj<?j2 + 4)" and  
               a053':" \<not>(?i1 >0 \<and> ii = (?i1 - 1) \<and> jj = ?j1 div 4)"
      by force+       
    have eq_get_bit_i_j:"get_bit_s x p ii jj  = get_bit_s Va p ii jj"
      using same_bit_mp_alloc_x_va[OF a14[simplified a18[simplified mp_alloc_stm4_froml[OF a18], THEN sym]] a15, of ii jj]
      using a050' a051' by auto     
    have  eq_get_bit_i2_j2:"\<forall>j. j\<ge> (jj * 4) \<and> j\<le> Suc(Suc (Suc (jj * 4))) \<longrightarrow>
           get_bit_s x p (ii+1) j = get_bit_s Va p (ii+1) j"
    proof-      
      { fix j
        assume a00:"j\<ge> (jj * 4) \<and> j\<le> (jj * 4)+3"
        then have  n1:"\<not>((ii + 1) = ?i1 \<and> j = ?j1)"      
          using a053' from_l_suc by auto                     
        have n2:"\<forall>j. j\<ge> ?j2 \<and> j\<le> ?j2+3 \<longrightarrow> \<not>((ii + 1) = ?i2 \<and> jj * 4 = j)"
        using a050' from_l_gt0 by fastforce
        have "get_bit_s x p (ii+1) j = get_bit_s Va p (ii+1) j" 
          using same_bit_mp_alloc_x_va[OF a14[simplified a18[simplified mp_alloc_stm4_froml[OF a18], THEN sym]] a15, 
         of "ii + 1" "j"] n1 n2 a00 
          apply (cases "j=jj*4") by auto
      } thus ?thesis by auto 
    qed                   
    then have ?thesis 
      using a04 len_levels eq_get_bit_i_j a03 inv_va by (simp add: numeral_3_eq_3)
  }
  moreover { 
    assume a06:"(ii=?i1 \<and> jj=?j1)"
    then have  "get_bit_s x p ii jj = DIVIDED"
      using get_bit_x_l_b a14 a18 from_l from_l_gt0 i1_len j1_len by presburger 
    then have ?thesis using a03 by auto 
  }
  moreover { 
    assume a06: "(ii=?i2 \<and> jj\<ge> ?j2 \<and> jj<?j2+4)" 
    then have a06':"jj=?j2 \<or> jj=?j2+1 \<or> jj=?j2+2 \<or> jj =?j2 + 3" by auto 
    then have get_s:"\<forall>j. j\<ge> (jj * 4) \<and> j\<le> Suc(Suc (Suc (jj * 4))) \<longrightarrow>
                 get_bit_s x p (ii+1) j = get_bit_s Va p (ii+1) j"
      using same_bit_mp_alloc_x_va[OF a14[simplified a18[simplified mp_alloc_stm4_froml[OF a18], 
                                   THEN sym]] a15, of "ii + 1" "jj*4"]  a06 
      by (metis Suc_1 Suc_eq_plus1 a14 a18 add.right_neutral add_Suc_right add_left_cancel 
                from_l from_l_suc same_bit_mp_alloc_stm4_pre_precond_f1 zero_neq_numeral)
    then have ?thesis
      using a04[simplified len_levels]  a06 inv_va nexisti2  
              noexists_eq_bits[OF get_s] a06'
      by fastforce      
  }  
  moreover { 
    assume a06:" (?i1 >0 \<and> ii = (?i1 - 1) \<and> jj = ?j1 div 4)"    
    then have  eq_get_bit_i_j:"get_bit_s x p ii jj  = get_bit_s Va p ii jj"
      using same_bit_mp_alloc_x_va[OF a14[simplified a18[simplified mp_alloc_stm4_froml[OF a18], 
                                                         THEN sym]] a15, of ii jj]       
      by linarith    
    then have get_bit_divided:"get_bit_s x p ii jj = DIVIDED"  using a06  alloc_predi1_j1 by simp
    then have ?thesis using get_bit_divided a03 by auto    
  }
  ultimately show ?thesis  by fastforce
qed

lemma mp_alloc_stm4_inv_bitmap4: 
  assumes 
 a0:"inv Va" and
 a1:"p \<in> mem_pools Va" and 
 a2:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
 a3:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
 a4:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a5:"\<not> free_l Va t < OK" and
 a6:"free_l Va t \<le> from_l Va t" and
 a7:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a8:"n = block_num (mem_pool_info Va p)
      (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
      (lsizes Va t ! nat (from_l Va t)) \<or>
 max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) = NULL" and
 a9:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a10:"from_l Va t < alloc_l Va t" and
 a11:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a12:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a13:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a14:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a15:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a16:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a17:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a01:"ii < length (levels (mem_pool_info x p))" and
 a02:"jj < length (bits (levels (mem_pool_info x p) ! ii))" and 
 a03:"get_bit_s x p ii jj = NOEXIST" and
 a04:"0 < ii"
shows "get_bit_s x p (ii - 1) (jj div 4) \<noteq> DIVIDED"
proof-   
  let ?mp = "mem_pool_info x p"
  have inv:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" 
    using a0 unfolding inv_def by auto
  have from_l_gt0:"0 \<le> from_l Va t" using a6 a5 by linarith    
  have len_levels:"length (levels (mem_pool_info x p)) = length (levels (mem_pool_info Va p))"
    using mp_alloc_stm4_lvl_len[OF a1 a12] by simp
  have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
    using mp_alloc_stm4_maxsz[OF a1 a12] by simp
  have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
    using mp_alloc_stm4_buf[OF a1 a12] by simp
  have from_l:"from_l x = from_l Va" 
    using mp_alloc_stm4_froml[OF a17] by auto
  have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
    using from_l_gt0 by auto
  have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a12] by auto
  have lsizes_x_va:"lsizes x  = lsizes Va" using mp_alloc_stm4_pre_precond_f_lsz a16
    by auto
  let ?i1="(nat (from_l Va t))" and
  ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
  ?i2 = "(nat (from_l Va t + 1))" and
  ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)" and
  ?i1' = "(nat (from_l Va t)) - 1" and
  ?j1' = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) div 4" and
  ?i2' = "(nat (from_l Va t)) + 2"
  let ?j20' = "?j2 * 4" and ?j21' = "(?j2+1) * 4" and ?j22' = "(?j2+2)*4" and 
      ?j23' = "(?j2+3)*4" and ?j24' = "(?j2+4)*4"
  let ?mp = "mem_pool_info x p"
  have "inv_mempool_info_mp Va p"
    using a1  mem_pools inv unfolding inv_mempool_info_def by auto
  note inv_mempool=this[simplified Let_def]  
  have i1_len:"?i1 < length (levels (mem_pool_info Va p))"
    using a10 a1 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
    by auto
  have  i2_len:"?i2 < length (levels (mem_pool_info Va p))"
    using a10 a1 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
    by auto
  have j1_len:"?j1 < length (bits (levels (mem_pool_info Va p) ! ?i1))"
    by (metis i1_len a9 a11 a1 inv inv_mempool_info_def)
  have j2_len:"Suc (Suc (Suc ?j2)) < length (bits (levels (mem_pool_info Va p) ! ?i2))"
    using i1_len i2_len j1_len  inv_mempool  from_l_suc         
    by simp  
  let ?bts = "bits (levels ?mp ! ii)"
  let ?btsva = "(bits (levels (mem_pool_info Va p) ! ii))"
  have a01':"ii < length (levels (mem_pool_info Va p))"          
    using a01 len_levels by auto
  then have inv_bitmap1:
   "\<forall>j < length (bits (levels (mem_pool_info Va p) ! ii)). 
            (?btsva ! j = FREE \<or> ?btsva ! j = FREEING \<or> ?btsva ! j = ALLOCATED \<or> ?btsva ! j = ALLOCATING \<longrightarrow> 
                  (ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) = DIVIDED)
                  \<and> (ii < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (j*4) ))
          \<and> (?btsva ! j = DIVIDED \<longrightarrow> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) = DIVIDED)
          \<and> (?btsva ! j = NOEXIST \<longrightarrow> ii < length (levels (mem_pool_info Va p)) - 1 
                \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (j*4))
          \<and> (?btsva ! j = NOEXIST \<and> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (j div 4) \<noteq> DIVIDED)"
    using inv  mem_pools a1 
    unfolding Let_def inv_bitmap_def 
    by blast
  have alloc_i1_j1:"get_bit_s Va p ?i1 ?j1 = ALLOCATING"
    using   a7 a0 a11 unfolding inv_aux_vars_def invariant.inv_def 
    by (metis (no_types) Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3))  
  then have alloc_predi1_j1:"?i1 > 0 \<longrightarrow> get_bit_s Va p (?i1 - 1) (?j1 div 4) = DIVIDED"
    using inv_bitmap1 i1_len j1_len inv a1 unfolding Let_def inv_bitmap_def by blast
  have  nexisti2:"noexist_bits (mem_pool_info Va p) ?i2 ?j2" 
   using a1  conjunct1[OF conjunct2[OF inv], simplified Let_def inv_bitmap_def] i1_len j1_len
         alloc_i1_j1 from_l_suc  i2_len i1_len j1_len a1
   by (smt One_nat_def Suc_pred add.commute inv_mempool nat_add_left_cancel_less plus_1_eq_Suc)
  have nexisti3:"?i2 < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> 
        noexist_bits (mem_pool_info Va p) ?i2' ?j20' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j21' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j22' \<and>
        noexist_bits (mem_pool_info Va p) ?i2' ?j23'"    
  proof-  
    { assume "?i2 < length (levels (mem_pool_info Va p)) - 1"    
      then have a00:"\<forall>j<length (bits (levels (mem_pool_info Va p) ! ?i2)).
                get_bit_s Va p ?i2 j = NOEXIST \<longrightarrow> noexist_bits (mem_pool_info Va p) ?i2' (j * 4)"      
        using a1  conjunct1[OF conjunct2[OF inv], simplified Let_def inv_bitmap_def] i2_len
           from_l_suc by auto    
      then have  "noexist_bits (mem_pool_info Va p) ?i2' ?j20' \<and>
                 noexist_bits (mem_pool_info Va p) ?i2' ?j21' \<and>
                 noexist_bits (mem_pool_info Va p) ?i2' ?j22' \<and> 
                 noexist_bits (mem_pool_info Va p) ?i2' ?j23'"
      using j2_len nexisti2 Suc_lessD
      by (smt One_nat_def add.commute add_2_eq_Suc' add_Suc_right numeral_3_eq_3 plus_1_eq_Suc)
    }
    thus ?thesis by fastforce    
  qed    
  let  ?bts = "bits (levels ?mp ! ii)" and ?fl = "free_list (levels ?mp ! ii)"
  have a02':"jj < length (bits (levels (mem_pool_info Va p) ! ii))"
    using a02 a12 unfolding gvars_conf_def gvars_conf_stable_def
    by (simp add: mp_alloc_stm4_inv_bits_len)             
  have eq_len:"length (bits (levels (mem_pool_info x p) ! ii)) = 
        length (bits (levels (mem_pool_info Va p) ! ii))" 
    using mp_alloc_stm4_inv_bits_len  a13 a14 length_list_update_n
    by metis 
  have inv_va:"(?btsva ! jj = FREE \<or> ?btsva ! jj = FREEING \<or> ?btsva ! jj = ALLOCATED \<or> ?btsva ! jj = ALLOCATING \<longrightarrow> 
                (ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) = DIVIDED)
                \<and> (ii < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (jj*4) ))
        \<and> (?btsva ! jj = DIVIDED \<longrightarrow> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) = DIVIDED)
        \<and> (?btsva ! jj = NOEXIST \<longrightarrow> ii < length (levels (mem_pool_info Va p)) - 1 
              \<longrightarrow> noexist_bits (mem_pool_info Va p) (ii+1) (jj*4))
        \<and> (?btsva ! jj = NOEXIST \<and> ii > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (ii - 1))) ! (jj div 4) \<noteq> DIVIDED)"
    using inv_bitmap1 a02' by auto
  { assume a05:"\<not>((ii=?i1 \<and> jj=?j1) \<or>
                 (ii=?i2 \<and> jj\<ge> ?j2 \<and> jj< ?j2+4) \<or> 
                 (ii=?i2' \<and> jj\<ge> ?j20' \<and> jj< ?j24'))"
    then have  a050':"\<not>(ii=?i1 \<and> jj=?j1)" and 
               a051': "\<not>(ii=?i2 \<and> jj\<ge> ?j2 \<and> jj<?j2 + 4)" and 
               a052':"\<not>(ii=?i2' \<and> jj\<ge> ?j20' \<and> jj< ?j24')" 
      by force+       
    have eq_get_bit_i_j:"get_bit_s x p ii jj  = get_bit_s Va p ii jj"
      using same_bit_mp_alloc_x_va[OF a13[simplified a17[simplified mp_alloc_stm4_froml[OF a17], THEN sym]] a14, of ii jj]
      using a050' a051' by auto 
    have  eq_get_bit_i1_j1:"ii>0 \<longrightarrow> get_bit_s x p (ii-1) (jj div 4) = get_bit_s Va p (ii-1) (jj div 4)"    
    proof-
    { assume a06:"ii>0" 
      then have  " \<not>((ii - 1) = ?i1 \<and> jj div 4 = ?j1)"      
        using a050' a051'  from_l_suc by fastforce    
      moreover have "\<forall>j. j\<ge> ?j2 \<and> j\<le> ?j2+3 \<longrightarrow> \<not>((ii - 1) = ?i2 \<and> jj div 4 = j)"
        using a051' a052' from_l_gt0 by fastforce 
      ultimately have "get_bit_s x p (ii-1) (jj div 4) = get_bit_s Va p (ii-1) (jj div 4)"
       using same_bit_mp_alloc_x_va[OF a13[simplified a17[simplified mp_alloc_stm4_froml[OF a17], THEN sym]] a14, 
         of "ii -1" "jj div 4"] by auto
    } thus ?thesis by auto qed   
    then have ?thesis
      using a03 a04 eq_get_bit_i1_j1 eq_get_bit_i_j inv_va by auto
  }
  moreover { 
    assume a06:"(ii=?i1 \<and> jj=?j1)"     
   then have  "get_bit_s x p ii jj = DIVIDED"
      using get_bit_x_l_b a13 a17 from_l from_l_gt0 i1_len j1_len by presburger 
    then have ?thesis using a03 by auto     
  }
  moreover { 
    assume a06: "(ii=?i2 \<and> jj\<ge> ?j2 \<and> jj<?j2+4)"     
    then have a06':"jj=?j2 \<or> jj=?j2+1 \<or> jj=?j2+2 \<or> jj =?j2 + 3" by auto
    { assume a08:"jj=?j2"
      then have  get_bit:"get_bit_s x p ii jj = ALLOCATING"
        using a02 a06 a14 eq_len get_bit_x_l1_b4 a04 i2_len from_l_gt0 i1_len j1_len      
        by (metis mult.commute)      
      then have ?thesis using a03 by auto                   
    }
    moreover { 
      assume a07:"jj\<noteq>?j2"
      have  a07':"jj div 4 = ?j1" using a06 a07 by auto      
      have  "get_bit_s x p ii jj = FREE"
        using  a06 a02 a14  a07  from_l mp_alloc_stm4_inv_bits_len a17 mp_alloc_stm4_pre_precond_f_bn
        by (auto simp add:   mp_alloc_stm4_pre_precond_f_bn)
      then have ?thesis using a03 by auto
    } 
    ultimately have ?thesis using a06 by fastforce
  }
  moreover { 
    assume a06: "(ii=?i2' \<and> jj\<ge> ?j20' \<and> jj< ?j24')"
    then have a06':"jj=?j20' \<or> jj=?j20'+1 \<or> jj=?j20'+2 \<or> jj=?j20'+3 \<or>
                   jj=?j21' \<or> jj=?j21'+1 \<or> jj=?j21'+2 \<or> jj=?j21'+3 \<or>
                   jj=?j22' \<or> jj=?j22'+1 \<or> jj=?j22'+2 \<or> jj=?j22'+3 \<or>
                   jj=?j23' \<or> jj=?j23'+1 \<or> jj=?j23'+2 \<or> jj=?j23' + 3"      
      by presburger
    have ij:"(ii-1 = ?i2 \<and> (jj div 4)\<ge> ?j2 \<and> (jj div 4) \<le> ?j2 + 3)"
      using a04 a06 from_l_gt0 by auto
    { assume a08:"(jj div 4)=?j2"
      then have  get_bit:"get_bit_s x p (ii-1) (jj div 4) = ALLOCATING"
        using ij a02 a14 eq_len get_bit_x_l1_b4 a04 i2_len from_l_gt0 i1_len j1_len
        by (metis Suc_lessD j2_len mult.commute)
      then have ?thesis using a03 by auto                   
    }
    moreover { 
      assume a07:"(jj div 4)\<noteq>?j2" 
      then have  "ii-1 = ?i2 \<and> (jj div 4 = Suc ?j2 \<or> jj div 4 = Suc (Suc ?j2) \<or> jj div 4 = Suc (Suc (Suc?j2)))"
        using ij by auto
      then have  "get_bit_s x p (ii-1) (jj div 4) = FREE"
        using ij a01 a02 i2_len j2_len
              get_bit_x_l1_b41[OF _ from_l_gt0[simplified from_l a17] 
                                  a13[simplified a17[THEN sym] from_l] a14,of "ii-1" "jj div 4"]
        by (metis Suc_lessD  mult.commute)        
      then have ?thesis using a03 by auto
    } 
    ultimately have ?thesis using a06 by fastforce         
  }  
  ultimately show ?thesis  by fastforce
qed

lemma mp_alloc_stm4_inv_bitmap: 
  assumes 
 a0:"inv Va" and
 a1:"freeing_node Va t = None" and
 a2:"p \<in> mem_pools Va" and
 a3:"ETIMEOUT \<le> timeout" and
 a4:"timeout = ETIMEOUT \<longrightarrow> tmout Va t = ETIMEOUT" and
 a5:"\<not> rf Va t" and
 a6:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
 a7:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
 a8:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a9:"\<not> free_l Va t < OK" and
 a10:"NULL < buf (mem_pool_info Va p) \<or> NULL < n \<and> NULL < max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)" and
 a11:"free_l Va t \<le> from_l Va t" and
 a12:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a13:"n = block_num (mem_pool_info Va p)
      (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
      (lsizes Va t ! nat (from_l Va t)) \<or>
 max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) = NULL" and
 a14:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a15:"from_l Va t < alloc_l Va t" and
 a16:"cur Va = Some t" and
 a17:"n < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a18:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a19:"mempoolalloc_ret Va t = None" and
 a20:"\<forall>ii\<le>nat (alloc_l Va t). sz \<le> lsizes Va t ! ii" and
 a21:"alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
 alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz " and
 a22:"i x t = 4 " and
 a23:"cur x = cur (mp_alloc_stm4_pre_precond_f Va t p)" and
 a24:"tick x = tick (mp_alloc_stm4_pre_precond_f Va t p)" and
 a25:"thd_state x = thd_state (mp_alloc_stm4_pre_precond_f Va t p)" and
 a26:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a27:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a28:"wait_q (mem_pool_info x p) = wait_q (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p)" and
 a29:"\<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' x (mp_alloc_stm4_pre_precond_f Va t p)" and
 a30:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a31:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a32:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a33:"j x = j (mp_alloc_stm4_pre_precond_f Va t p)" and
 a34:"ret x = ret (mp_alloc_stm4_pre_precond_f Va t p)" and
 a35:"endt x = endt (mp_alloc_stm4_pre_precond_f Va t p)" and
 a36:"rf x = rf (mp_alloc_stm4_pre_precond_f Va t p)" and
 a37:"tmout x = tmout (mp_alloc_stm4_pre_precond_f Va t p)" and
 a38:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a39:"alloc_l x = alloc_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a40:"free_l x = free_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a41:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a42:"blk x = blk (mp_alloc_stm4_pre_precond_f Va t p)" and
 a43:"nodev x = nodev (mp_alloc_stm4_pre_precond_f Va t p)" and
 a44:"bn x = bn (mp_alloc_stm4_pre_precond_f Va t p)" and
 a45:"alloc_lsize_r x = alloc_lsize_r (mp_alloc_stm4_pre_precond_f Va t p)" and
 a46:"lvl x = lvl (mp_alloc_stm4_pre_precond_f Va t p)" and
 a47:"bb x = bb (mp_alloc_stm4_pre_precond_f Va t p) " and
 a48:"block_pt x = block_pt (mp_alloc_stm4_pre_precond_f Va t p)" and
 a49:"th x = th (mp_alloc_stm4_pre_precond_f Va t p)" and
 a50:"need_resched x = need_resched (mp_alloc_stm4_pre_precond_f Va t p)" and
 a51:"mempoolalloc_ret x = mempoolalloc_ret (mp_alloc_stm4_pre_precond_f Va t p)" and
 a52:"freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a53:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" 
shows "inv_bitmap x"
proof- 
  let ?mp = "mem_pool_info x p"
  have inv:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" 
    using a0 unfolding inv_def by auto
  have from_l_gt0:"0 \<le> from_l Va t" using a11 a9 by linarith    
  have len_levels:"length (levels (mem_pool_info x p)) = length (levels (mem_pool_info Va p))"
    using mp_alloc_stm4_lvl_len[OF a2 a26] by simp
  have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
    using mp_alloc_stm4_maxsz[OF a2 a26] by simp
  have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
    using mp_alloc_stm4_buf[OF a2 a26] by simp
  have from_l:"from_l x = from_l Va" 
    using mp_alloc_stm4_froml[OF a41] by auto
  have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a26] by auto
  have lsizes_x_va:"lsizes x  = lsizes Va" using mp_alloc_stm4_pre_precond_f_lsz a38
    by auto
  have from_l_gt0:"OK \<le> from_l Va t" using a11 a9 by linarith 
  { fix p' 
    assume a00:"p'\<in>mem_pools x"
    let ?i1="(nat (from_l Va t))" and
        ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
        ?i2 = "(nat (from_l Va t + 1))" and
        ?j2 = "(4*block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
        ?i1' = "(nat (from_l Va t)) - 1" and
        ?j1' = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) div 4" and
        ?i2' = "(nat (from_l Va t)) + 2" and
        ?j2' = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))) * 16"
    
    have alloc_i1_j1:"get_bit_s Va p ?i1 ?j1 = ALLOCATING"
      using   a12 a0 a18 unfolding inv_aux_vars_def invariant.inv_def 
      by (metis (no_types) Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3))     
    {assume "p\<noteq>p'"
      moreover have "mem_pool_info x p' = mem_pool_info Va p'"
        using mp_alloc_stm4_pres_mpinfo
        by (metis a27 calculation)        
      ultimately have "inv_bitmap_mp x p'"
        using  a00 inv len_levels maxsz buf from_l  mem_pools
        by(simp add: inv_bitmap_def Let_def) 
    }
    moreover { assume eq_p:"p=p'"               
      let ?mp = "mem_pool_info x p"            
      have "inv_mempool_info_mp Va p"
        using  eq_p mem_pools a00 inv unfolding inv_mempool_info_def by auto
      note inv_mempool=this[simplified Let_def]
      {fix i 
        assume a01:"i<length (levels ?mp)" 
        let ?bts = "bits (levels ?mp ! i)"
        let ?btsva = "(bits (levels (mem_pool_info Va p) ! i))"
        have a01':"i < length (levels (mem_pool_info Va p))"          
          using a01 len_levels by auto
        then have inv_bitmap1:
         "\<forall>j < length (bits (levels (mem_pool_info Va p) ! i)). 
                  (?btsva ! j = FREE \<or> ?btsva ! j = FREEING \<or> ?btsva ! j = ALLOCATED \<or> ?btsva ! j = ALLOCATING \<longrightarrow> 
                        (i > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (i - 1))) ! (j div 4) = DIVIDED)
                        \<and> (i < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info Va p) (i+1) (j*4) ))
                \<and> (?btsva ! j = DIVIDED \<longrightarrow> i > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (i - 1))) ! (j div 4) = DIVIDED)
                \<and> (?btsva ! j = NOEXIST \<longrightarrow> i < length (levels (mem_pool_info Va p)) - 1 
                      \<longrightarrow> noexist_bits (mem_pool_info Va p) (i+1) (j*4))
                \<and> (?btsva ! j = NOEXIST \<and> i > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (i - 1))) ! (j div 4) \<noteq> DIVIDED)"
          using inv eq_p mem_pools a00   
          unfolding Let_def inv_bitmap_def 
          by blast
        let  ?bts = "bits (levels ?mp ! i)" and ?fl = "free_list (levels ?mp ! i)"
        have f1:"\<forall>j < length ?bts. 
                  (?bts ! j = FREE \<or> ?bts ! j = FREEING \<or> ?bts ! j = ALLOCATED \<or> ?bts ! j = ALLOCATING \<longrightarrow> 
                        (i > 0 \<longrightarrow> (bits (levels (mem_pool_info x p) ! (i - 1))) ! (j div 4) = DIVIDED)
                        \<and> (i < length (levels (mem_pool_info x p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info x p) (i+1) (j*4) ))
                \<and> (?bts ! j = DIVIDED \<longrightarrow> i > 0 \<longrightarrow> (bits (levels (mem_pool_info x p) ! (i - 1))) ! (j div 4) = DIVIDED)
                \<and> (?bts ! j = NOEXIST \<longrightarrow> i < length (levels (mem_pool_info x p)) - 1 
                      \<longrightarrow> noexist_bits (mem_pool_info x p) (i+1) (j*4))
                \<and> (?bts ! j = NOEXIST \<and> i > 0 \<longrightarrow> (bits (levels (mem_pool_info x p) ! (i - 1))) ! (j div 4) \<noteq> DIVIDED)"         
        proof-
        { fix j
          assume a02:"j<length ?bts"
          then have a02':"j < length (bits (levels (mem_pool_info Va p) ! i))"
            using a26 unfolding gvars_conf_def gvars_conf_stable_def
            by (simp add: mp_alloc_stm4_inv_bits_len)             
          have eq_len:"length (bits (levels (mem_pool_info x p) ! i)) = 
                length (bits (levels (mem_pool_info Va p) ! i))" 
            using mp_alloc_stm4_inv_bits_len  a30 a31 length_list_update_n
            by metis 
          have inv_va:"(?btsva ! j = FREE \<or> ?btsva ! j = FREEING \<or> ?btsva ! j = ALLOCATED \<or> ?btsva ! j = ALLOCATING \<longrightarrow> 
                        (i > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (i - 1))) ! (j div 4) = DIVIDED)
                        \<and> (i < length (levels (mem_pool_info Va p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info Va p) (i+1) (j*4) ))
                \<and> (?btsva ! j = DIVIDED \<longrightarrow> i > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (i - 1))) ! (j div 4) = DIVIDED)
                \<and> (?btsva ! j = NOEXIST \<longrightarrow> i < length (levels (mem_pool_info Va p)) - 1 
                      \<longrightarrow> noexist_bits (mem_pool_info Va p) (i+1) (j*4))
                \<and> (?btsva ! j = NOEXIST \<and> i > 0 \<longrightarrow> (bits (levels (mem_pool_info Va p) ! (i - 1))) ! (j div 4) \<noteq> DIVIDED)"
            using inv_bitmap1 a02' eq_p by auto    
          let ?goal1 = "(?bts ! j = FREE \<or> ?bts ! j = FREEING \<or> ?bts ! j = ALLOCATED \<or> ?bts ! j = ALLOCATING \<longrightarrow> 
                        (i > 0 \<longrightarrow> (bits (levels (mem_pool_info x p) ! (i - 1))) ! (j div 4) = DIVIDED)
                        \<and> (i < length (levels (mem_pool_info x p)) - 1 \<longrightarrow> noexist_bits (mem_pool_info x p) (i+1) (j*4) ))"
          let ?goal2 ="(?bts ! j = DIVIDED \<longrightarrow> i > 0 \<longrightarrow> (bits (levels (mem_pool_info x p) ! (i - 1))) ! (j div 4) = DIVIDED)"
          let ?goal3 ="(?bts ! j = NOEXIST \<longrightarrow> i < length (levels (mem_pool_info x p)) - 1 
                      \<longrightarrow> noexist_bits (mem_pool_info x p) (i+1) (j*4))"
          let ?goal4 = "(?bts ! j = NOEXIST \<and> i > 0 \<longrightarrow> (bits (levels (mem_pool_info x p) ! (i - 1))) ! (j div 4) \<noteq> DIVIDED)"
          have ?goal1 using eq_p 
             mp_alloc_stm4_inv_bitmap1[OF a0 a2 a6 a8 a9 a11 a12 a13 a14 a15 a17 a18 a26 a30 a31 a32 a38 a41 a01 a02] 
            by auto
          moreover have ?goal2 
            using mp_alloc_stm4_inv_bitmap2[OF a0 a2 a6 a7 a8 a9 a11 a12 a13 a14 a15 a18 a26 a30 a31 a32 a38 a41 a01 a02] 
            by auto
          moreover have ?goal3
            using mp_alloc_stm4_inv_bitmap3[OF a0 a2 a6 a8 a9 a11 a12 a13 a14 a15 a17 a18 a26 a30 a31 a32 a38 a41 a01 a02] 
            by auto
          moreover have ?goal4 using mp_alloc_stm4_inv_bitmap4[OF a0 a2 a6 a7 a8 a9 a11 a12 a13 a14 a15 a18 a26 a30 a31 a32 a38 a41 a01 a02] 
            by auto
          ultimately have "?goal1 \<and> ?goal2 \<and> ?goal3 \<and> ?goal4"
            by blast
       } thus ?thesis by auto            
      qed
     } then have  "inv_bitmap_mp x p'" using eq_p by auto
   } ultimately have "inv_bitmap_mp x p'" by fastforce
 } then show ?thesis unfolding inv_bitmap_def by auto
qed


lemma mp_alloc_stm4_inv_aux_vars1: 
  assumes 
 a0:"inv Va" and
 a1:"freeing_node Va t = None" and
 a2:"p \<in> mem_pools Va" and
 a3:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
 a4:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
 a5:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a6:"\<not> free_l Va t < OK" and
 a7:"free_l Va t \<le> from_l Va t" and
 a8:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a9:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a10:"from_l Va t < alloc_l Va t" and
 a11:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a12:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a13:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a14:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a15:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a16:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a17:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a18:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a19:"freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a20:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a21:"freeing_node x t' = Some m"
shows "get_bit_s x (pool m) (level m) (block m) = FREEING"
proof-
  have inv:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" 
    using a0 unfolding inv_def by auto
  have from_l_gt0:"0 \<le> from_l Va t" using a7 a6 by linarith    
  have inv_aux_va:"(\<forall>t n. freeing_node Va t = Some n \<longrightarrow> 
        get_bit (mem_pool_info Va) (pool n) (level n) (block n) = FREEING)"
    using a0 unfolding inv_def inv_aux_vars_def
    by blast 
  let ?i1="(nat (from_l Va t))" and
  ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
  ?i2 = "(nat (from_l Va t + 1))" and
  ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)"
  have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a12] by auto
  have "inv_mempool_info_mp Va p"
    using a2 mem_pools inv unfolding inv_mempool_info_def Let_def by auto
  note inv_mempool=this[simplified Let_def]  
  have from_l:"from_l x = from_l Va" 
    using mp_alloc_stm4_froml[OF a18] by auto
  have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
    using from_l_gt0 by auto
  have i1_len:"?i1 < length (levels (mem_pool_info Va p))"
    using a10 a2 a5 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
     by auto      
  have  i2_len:"?i2 < length (levels (mem_pool_info Va p))"
    using a10 a2 a5 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
    by auto
  have j1_len:"?j1 < length (bits (levels (mem_pool_info Va p) ! ?i1))"      
    by (metis a0 a2 a9 a11 i1_len inv_mempool_info_def invariant.inv_def)      
  have j2_len:"Suc (Suc (Suc ?j2)) < length (bits (levels (mem_pool_info Va p) ! ?i2))"
    using i1_len i2_len j1_len  inv_mempool  from_l_suc         
    by simp
  have lsizes_x_va:"lsizes x  = lsizes Va" using mp_alloc_stm4_pre_precond_f_lsz a17
    by auto
  { assume "t'= t"
    then have ?thesis 
    using a1 a19 a21
    by (metis mp_alloc_stm4_pre_precond_f_def_frnode option.distinct(1))
 }
  moreover {assume a00:"t'\<noteq>t"
    then have "freeing_node (mp_alloc_stm4_pre_precond_f Va t p) t' =  freeing_node Va t'"
      unfolding mp_alloc_stm4_pre_precond_f_def by auto
    then have eq_alloc:"freeing_node Va t' = freeing_node x t'"
      using a19 by auto    
    then have t2_same_allocating_node_Va:"freeing_node Va t' = Some m"
      using  a0  a21 a19  
      unfolding mp_alloc_stm4_pre_precond_f_def invariant.inv_def  inv_aux_vars_def 
      by auto
    then have diff_t:"\<not>(pool m = p \<and> level m = ?i1 \<and> block m = ?j1)" 
      using a00 a21 a8 inv unfolding inv_aux_vars_def
      by (metis Mem_block.simps(1) Mem_block.simps(2) Mem_block.simps(3) a11)
    {
      assume "pool m \<noteq> p" 
      then have ?thesis using a0 a13 a21 eq_alloc  mp_alloc_stm4_pres_mpinfo
        unfolding inv_aux_vars_def invariant.inv_def
        by metis        
    } note not_pool_p_allocating = this
    moreover {
      assume a01:"pool m = p" 
      have bit_m_va_alloc:"get_bit (mem_pool_info Va) (pool m) (level m) (block m) = FREEING"
        using a21 eq_alloc inv_aux_va by presburger        
      have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
        using mp_alloc_stm4_maxsz[OF a2 a12] by simp
      have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
        using mp_alloc_stm4_buf[OF a2 a12] by simp
      have alloc_i1_j1:"get_bit_s Va p ?i1 ?j1 = ALLOCATING"
        using a8 a0 a11 unfolding inv_aux_vars_def invariant.inv_def 
        by (metis (no_types) Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3))  
      have  nexisti2:"noexist_bits (mem_pool_info Va p) ?i2 ?j2" 
        using a2  conjunct1[OF conjunct2[OF inv], simplified Let_def inv_bitmap_def] i1_len j1_len
        alloc_i1_j1 from_l_suc  i2_len i1_len j1_len a1
        by (smt One_nat_def Suc_pred add.commute inv_mempool nat_add_left_cancel_less plus_1_eq_Suc)
      { assume a02:"(level m = ?i1 \<and> block m = ?j1)"
        then have ?thesis using diff_t a01 by auto
      }
      moreover { 
        assume a02:"\<not>(level m = ?i1 \<and> block m = ?j1)"
        { assume a03:"\<not>(level m = ?i2 \<and> (block m)\<ge> ?j2 \<and> (block m)<?j2 + 4)"
          then have eq_get_bit_i_j:"get_bit_s x p (level m) (block m)  = 
                                     get_bit_s Va p (level m) (block m)"
            using same_bit_mp_alloc_x_va[OF a14[simplified 
              a18[simplified mp_alloc_stm4_froml[OF a18], THEN sym]] a15, of "level m" "block m"]
             a01 a02 by auto
          then have ?thesis using a01 a20 inv_aux_va not_pool_p_allocating
              a21 eq_alloc inv_aux_va by force 
        }
        moreover { 
          assume a03:"(level m = ?i2 \<and> (block m)\<ge> ?j2 \<and> (block m)<?j2 + 4)"
          then have  "block m = ?j2 \<or> block m = ?j2 + 1 \<or> block m = ?j2 + 2 \<or> block m = ?j2 + 3"
            by auto
          then have ?thesis using bit_m_va_alloc nexisti2 a01 a03 by auto            
        } ultimately have ?thesis by fastforce
      } ultimately have ?thesis by fastforce      
    } ultimately have ?thesis by fastforce
  } ultimately show ?thesis by auto
qed
 

lemma mp_alloc_stm4_inv_aux_vars2: 
  assumes 
 a0:"inv Va" and
 a1:"freeing_node Va t = None" and
 a2:"p \<in> mem_pools Va" and
 a3:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a4:"\<not> free_l Va t < OK" and
 a5:"free_l Va t \<le> from_l Va t" and
 a6:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a7:"from_l Va t < alloc_l Va t" and
 a8:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a9:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a10:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a11:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a12:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a13:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a14:"freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)" and
a54:"get_bit_s x (pool m) (level m) (block m) = FREEING \<and> mem_block_addr_valid x m"
shows "(\<exists>t. freeing_node x t = Some m)"
proof-  
  have inv:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" 
    using a0 unfolding inv_def by auto
  have from_l_gt0:"0 \<le> from_l Va t" using a5 a4 by linarith  
  have block_valid_va:"mem_block_addr_valid Va m"
    using a2 a9 a54  mp_alloc_stm4_buf mp_alloc_stm4_maxsz
    unfolding mem_block_addr_valid_def by auto 
  have inv_aux_va:"(\<forall>n. get_bit (mem_pool_info Va) (pool n) (level n) (block n) = FREEING \<and> mem_block_addr_valid Va n 
                \<longrightarrow> (\<exists>t. freeing_node Va t = Some n))"
    using a0 unfolding inv_def inv_aux_vars_def
    by blast 
  {assume "(pool m) \<noteq> p "
    then have "get_bit_s Va (pool m) (level m) (block m) = get_bit_s x (pool m) (level m) (block m)"
      using a10
      by (metis mp_alloc_stm4_pres_mpinfo)
    then have ?thesis using a54 inv_aux_va block_valid_va a14 mp_alloc_stm4_pre_precond_f_def_frnode
      by metis      
  }
  moreover{
    assume a01:"pool m = p"
    let ?i1="(nat (from_l Va t))" and
    ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
    ?i2 = "(nat (from_l Va t + 1))" and
    ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)"
    have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a9] by auto
    have "inv_mempool_info_mp Va p"
      using a2 mem_pools inv unfolding inv_mempool_info_def Let_def by auto
    note inv_mempool=this[simplified Let_def]  
    have from_l:"from_l x = from_l Va" 
      using mp_alloc_stm4_froml[OF a13] by auto
    have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
      using from_l_gt0 by auto
    have i1_len:"?i1 < length (levels (mem_pool_info Va p))"
      using a7 a2 a3 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
       by auto      
    have  i2_len:"?i2 < length (levels (mem_pool_info Va p))"
      using a7 a2 a3 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
      by auto
    have j1_len:"?j1 < length (bits (levels (mem_pool_info Va p) ! ?i1))"      
      by (metis a0 a2 a6 a8 i1_len inv_mempool_info_def invariant.inv_def)      
    have j2_len:"Suc (Suc (Suc ?j2)) < length (bits (levels (mem_pool_info Va p) ! ?i2))"
      using i1_len i2_len j1_len  inv_mempool  from_l_suc         
      by simp
    { assume a02:"\<not>(((level m)=?i1 \<and> (block m)=?j1) \<or>
                 ((level m)=?i2 \<and> (block m)\<ge> ?j2 \<and> (block m)< ?j2+4))"
      then have  a020':"\<not>((level m)=?i1 \<and> (block m)=?j1)" and 
                a021': "\<not>((level m)=?i2 \<and> (block m)\<ge> ?j2 \<and> (block m)<?j2 + 4)"
        by force+
      then have eq_get_bit_i_j:"get_bit_s x p (level m) (block m)  = get_bit_s Va p (level m) (block m)"
        using same_bit_mp_alloc_x_va[OF a11[simplified 
              a13[simplified mp_alloc_stm4_froml[OF a13], THEN sym]] a12, of "level m" "block m"]
        using a020' a021' by auto
      then have ?thesis using a01 a54 inv_aux_va 
        block_valid_va a14 mp_alloc_stm4_pre_precond_f_def_frnode
        by metis
    }
    moreover{ 
      assume a02:"((level m)=?i1 \<and> (block m)=?j1)"
      then have "get_bit_s x p ?i1 ?j1 = DIVIDED"
        by (simp add: a11 from_l_gt0 from_l_suc i1_len j1_len mp_alloc_stm4_pre_precond_f_froml 
                     same_bit_mp_alloc_stm4_pre_precond_divided)        
      then have ?thesis using a54 a02 a01 by auto
    }
    moreover{ 
      assume a02:"(level m)=?i2 \<and> (block m)\<ge> ?j2 \<and> (block m)< ?j2+4"
      then have "get_bit_s x p ?i2 ?j2 = ALLOCATING"
        using i2_len j2_len  a12 get_bit_x_l1_b4[OF _ from_l_gt0 a12, of ?i2 ?j2]
        by (metis (no_types, lifting) add_2_eq_Suc' add_Suc_right add_lessD1 mult.commute)
      moreover { 
        assume a07:"(block m)\<noteq>?j2" 
        then have  "(level m) = ?i2 \<and> ((block m) = Suc ?j2 \<or> 
                   (block m) = Suc (Suc ?j2) \<or> (block m) = Suc (Suc (Suc?j2)))"
          using a02 by auto
        then have  "get_bit_s x p (level m) (block m) = FREE"
          using a02 i2_len j2_len
              get_bit_x_l1_b41[OF _ from_l_gt0[simplified from_l a13] 
                                  a11[simplified a13[THEN sym] from_l] a12,of "level m" "block m"]
          by (metis Suc_lessD mult.commute)                
      }          
      ultimately have ?thesis using a54 a02 a01 by fastforce
    } ultimately have ?thesis by auto
  } ultimately show ?thesis by auto
qed

lemma mp_alloc_stm4_inv_aux_vars3: 
  assumes 
 a0:"inv Va" and
 a1:"freeing_node Va t = None" and
 a2:"p \<in> mem_pools Va" and
 a3:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a4:"\<not> free_l Va t < OK" and
 a5:"free_l Va t \<le> from_l Va t" and
 a6:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a7:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a8:"from_l Va t < alloc_l Va t" and
 a9:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a10:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a11:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a12:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a13:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a14:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a15:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a16:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a17:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" and
a18:"allocating_node x t' = Some m"
shows "get_bit_s x (pool m) (level m) (block m) = ALLOCATING"
proof-  
  have inv:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" 
    using a0 unfolding inv_def by auto
  have from_l_gt0:"0 \<le> from_l Va t" using a5 a4 by linarith    
  have inv_aux_va:"(\<forall>t n. allocating_node Va t = Some n \<longrightarrow> 
        get_bit (mem_pool_info Va) (pool n) (level n) (block n) = ALLOCATING)"
    using a0 unfolding inv_def inv_aux_vars_def
    by blast 
  let ?i1="(nat (from_l Va t))" and
  ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
  ?i2 = "(nat (from_l Va t + 1))" and
  ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)"
  have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a10] by auto
  have "inv_mempool_info_mp Va p"
    using a2 mem_pools inv unfolding inv_mempool_info_def Let_def by auto
  note inv_mempool=this[simplified Let_def]  
  have from_l:"from_l x = from_l Va" 
    using mp_alloc_stm4_froml[OF a16] by auto
  have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
    using from_l_gt0 by auto
  have i1_len:"?i1 < length (levels (mem_pool_info Va p))"
    using a8 a2 a3 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
     by auto      
  have  i2_len:"?i2 < length (levels (mem_pool_info Va p))"
    using a8 a2 a3 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
    by auto
  have j1_len:"?j1 < length (bits (levels (mem_pool_info Va p) ! ?i1))"      
    by (metis a0 a2 a7 a9 i1_len inv_mempool_info_def invariant.inv_def)      
  have j2_len:"Suc (Suc (Suc ?j2)) < length (bits (levels (mem_pool_info Va p) ! ?i2))"
    using i1_len i2_len j1_len  inv_mempool  from_l_suc         
    by simp
  have lsizes_x_va:"lsizes x  = lsizes Va" using mp_alloc_stm4_pre_precond_f_lsz a15
    by auto
  {assume a00:"t' \<noteq> t" 
    then have "allocating_node (mp_alloc_stm4_pre_precond_f Va t p) t' =  allocating_node Va t'"
      unfolding mp_alloc_stm4_pre_precond_f_def by auto
    then have eq_alloc:"allocating_node Va t' = allocating_node x t'"
      using a17 by auto    
    then have diff_t:"\<not>(pool m = p \<and> level m = ?i1 \<and> block m = ?j1)" 
      using a00 a18 a6 inv unfolding inv_aux_vars_def
      by (metis Mem_block.simps(1) Mem_block.simps(2) Mem_block.simps(3) a9)
    {
      assume "pool m \<noteq> p" 
      then have ?thesis
        by (metis a11 a18 eq_alloc inv_aux_va mp_alloc_stm4_pres_mpinfo) 
    } note not_pool_p_allocating = this
    moreover {      
      assume a01:"pool m = p" 
      have bit_m_va_alloc:"get_bit (mem_pool_info Va) (pool m) (level m) (block m) = ALLOCATING"
        using a18 eq_alloc inv_aux_va by presburger        
      have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
        using mp_alloc_stm4_maxsz[OF a2 a10] by simp
      have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
        using mp_alloc_stm4_buf[OF a2 a10] by simp
      have alloc_i1_j1:"get_bit_s Va p ?i1 ?j1 = ALLOCATING"
        using a6 a0 a9 unfolding inv_aux_vars_def invariant.inv_def 
        by (metis (no_types) Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3))  
      have  nexisti2:"noexist_bits (mem_pool_info Va p) ?i2 ?j2" 
        using a2  conjunct1[OF conjunct2[OF inv], simplified Let_def inv_bitmap_def] i1_len j1_len
        alloc_i1_j1 from_l_suc  i2_len i1_len j1_len a1
        by (smt One_nat_def Suc_pred add.commute inv_mempool nat_add_left_cancel_less plus_1_eq_Suc)
      { assume a02:"(level m = ?i1 \<and> block m = ?j1)"
        then have ?thesis using diff_t a01 by auto
      }
      moreover { 
        assume a02:"\<not>(level m = ?i1 \<and> block m = ?j1)"
        { assume a03:"\<not>(level m = ?i2 \<and> (block m)\<ge> ?j2 \<and> (block m)<?j2 + 4)"
          then have eq_get_bit_i_j:"get_bit_s x p (level m) (block m)  = 
                                     get_bit_s Va p (level m) (block m)"
            using same_bit_mp_alloc_x_va[OF a12[simplified 
              a16[simplified mp_alloc_stm4_froml[OF a16], THEN sym]] a13, of "level m" "block m"]
             a01 a02 by auto
          then have ?thesis using a01 a17 inv_aux_va not_pool_p_allocating
              a18 eq_alloc inv_aux_va by force 
        }
        moreover { 
          assume a03:"(level m = ?i2 \<and> (block m)\<ge> ?j2 \<and> (block m)<?j2 + 4)"
          then have  "block m = ?j2 \<or> block m = ?j2 + 1 \<or> block m = ?j2 + 2 \<or> block m = ?j2 + 3"
            by auto
          then have ?thesis using bit_m_va_alloc nexisti2 a01 a03 by auto            
        }
        ultimately have ?thesis by fastforce      
      } ultimately have ?thesis by fastforce       
    } ultimately have ?thesis by auto
  }
  moreover {
    assume "t'=t"
    then have "(pool m) = p \<and> (level m) = ?i2 \<and> (block m) = ?j2"
      by (metis Mem_block.simps(1) Mem_block.simps(2) Mem_block.simps(3) a17 a18 
                mp_alloc_stm4_pre_precond_f_allocating mult.commute option.sel)
    then have ?thesis using get_bit_x_l1_b4[OF _ from_l_gt0 a13 i2_len ] j2_len      
      by (metis Suc_lessD mult.commute)  
  }
  ultimately show ?thesis by auto
qed

lemma mp_alloc_stm4_inv_aux_vars4: 
  assumes 
 a0:"inv Va" and
 a1:"freeing_node Va t = None" and
 a2:"p \<in> mem_pools Va" and
 a3:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
 a4:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a5:"\<not> free_l Va t < OK" and
 a6:"free_l Va t \<le> from_l Va t" and
 a7:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a8:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a9:"from_l Va t < alloc_l Va t" and
 a10:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a11:"alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
 alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz " and
 a12:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a13:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a14:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a15:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a16:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a17:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a18:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a19:"blk x = blk (mp_alloc_stm4_pre_precond_f Va t p)" and
 a20:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a21:"get_bit_s x (pool m) (level m) (block m) = ALLOCATING \<and> mem_block_addr_valid x m"
shows "(\<exists>t. allocating_node x t = Some m)"
proof-
  have inv:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" 
    using a0 unfolding inv_def by auto
  have from_l_gt0:"0 \<le> from_l Va t" using a6 a5 by linarith  
  have block_valid_va:"mem_block_addr_valid Va m"
    using a2 a12 a21  mp_alloc_stm4_buf mp_alloc_stm4_maxsz
    unfolding mem_block_addr_valid_def by auto 
  have data_m:"data m = 
              buf (mem_pool_info x (pool m)) + (block m) * ((max_sz (mem_pool_info x (pool m))) div (4 ^ (level m)))"
    using a21 unfolding mem_block_addr_valid_def by auto
  have inv_aux_va:"(\<forall>n. get_bit (mem_pool_info Va) (pool n) (level n) (block n) = ALLOCATING \<and> mem_block_addr_valid Va n 
                \<longrightarrow> (\<exists>t. allocating_node Va t = Some n))"
    using a0 unfolding inv_def inv_aux_vars_def
    by blast 
  { assume a00:"(pool m) \<noteq> p"
    then obtain t' where "allocating_node Va t' = Some m" using inv_aux_va
      by (metis a13 a21 block_valid_va mp_alloc_stm4_pres_mpinfo)    
    moreover have "t'\<noteq>t" using a2 unfolding inv_def inv_aux_vars_def
      using a00 a7 calculation by auto
    then have "allocating_node (mp_alloc_stm4_pre_precond_f Va t p) t' =  allocating_node Va t'"
      unfolding mp_alloc_stm4_pre_precond_f_def by auto
    then have eq_alloc:"allocating_node Va t' = allocating_node x t'"
      using a20 by auto 
    ultimately have ?thesis by auto
  }
  moreover{
    assume a01:"pool m = p"
    let ?i1="(nat (from_l Va t))" and
    ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
    ?i2 = "(nat (from_l Va t + 1))" and
    ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)"
    have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a12] by auto
    have "inv_mempool_info_mp Va p"
      using a2 mem_pools inv unfolding inv_mempool_info_def Let_def by auto
    note inv_mempool=this[simplified Let_def]  
    have from_l:"from_l x = from_l Va" 
      using mp_alloc_stm4_froml[OF a18] by auto
    have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
      using from_l_gt0 by auto
    have i1_len:"?i1 < length (levels (mem_pool_info Va p))"
      using a9 a2 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
       by auto      
    have  i2_len:"?i2 < length (levels (mem_pool_info Va p))"
      using a9 a2 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
      by auto
    have j1_len:"?j1 < length (bits (levels (mem_pool_info Va p) ! ?i1))"      
      by (metis a0 a2 a8 a10 i1_len inv_mempool_info_def invariant.inv_def)      
    have j2_len:"Suc (Suc (Suc ?j2)) < length (bits (levels (mem_pool_info Va p) ! ?i2))"
      using i1_len i2_len j1_len  inv_mempool  from_l_suc         
      by simp
    have lsizes_x_va:"lsizes x  = lsizes Va"
      by (simp add: a17 mp_alloc_stm4_pre_precond_f_lsz)
    have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
      using mp_alloc_stm4_buf[OF a2 a12] by simp
    have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
      using mp_alloc_stm4_maxsz[OF a2 a12] by simp
    { assume a02:"\<not>(((level m)=?i1 \<and> (block m)=?j1) \<or>
                 ((level m)=?i2 \<and> (block m)\<ge> ?j2 \<and> (block m)< ?j2+4))"
      then have  a020':"\<not>((level m)=?i1 \<and> (block m)=?j1)" and 
                a021': "\<not>((level m)=?i2 \<and> (block m)\<ge> ?j2 \<and> (block m)<?j2 + 4)"
        by force+
      then have eq_get_bit_i_j:"get_bit_s x p (level m) (block m)  = get_bit_s Va p (level m) (block m)"
        using same_bit_mp_alloc_x_va[OF a14[simplified 
              a18[simplified mp_alloc_stm4_froml[OF a18], THEN sym]] a15, of "level m" "block m"]
        using a020' a021' by auto
      then have "get_bit_s Va (pool m) (level m) (block m) = ALLOCATING \<and> mem_block_addr_valid Va m" 
        using a01 a21 block_valid_va by auto
      then obtain t' where "allocating_node Va t' = Some m" using inv_aux_va by auto
      moreover have "t'\<noteq>t" using a02 a7 a10 calculation by auto
      then have "allocating_node (mp_alloc_stm4_pre_precond_f Va t p) t' =  allocating_node Va t'"
        unfolding mp_alloc_stm4_pre_precond_f_def by auto
      then have eq_alloc:"allocating_node Va t' = allocating_node x t'"
        using a20 by auto    
      ultimately have ?thesis  by auto                 
    }
    moreover{ 
      assume a02:"((level m)=?i1 \<and> (block m)=?j1)"
      then have "get_bit_s x p ?i1 ?j1 = DIVIDED"
        by (simp add: a14 from_l_gt0 from_l_suc i1_len j1_len mp_alloc_stm4_pre_precond_f_froml 
                     same_bit_mp_alloc_stm4_pre_precond_divided)        
      then have ?thesis using a21 a02 a01 by auto
    }
    moreover{ 
      assume a02:"(level m)=?i2 \<and> (block m)\<ge> ?j2 \<and> (block m)< ?j2+4"   
      then have block_n:"(block_num (mem_pool_info Va p) 
                   (blk Va t) (lsizes Va t ! nat (from_l Va t))) = n"
      proof-
        have "lsizes Va t ! nat (from_l Va t) = 
                 ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ 
                   (nat (from_l Va t))"
          using a3 lsizes_x_va  a5 a6 a9 a11 a5 from_l by auto
        thus ?thesis using block_n inv a2  a10   a4 a9 from_l_gt0                 
          by blast                
      qed
      then have "get_bit_s x p ?i2 ?j2 = ALLOCATING"
        using i2_len j2_len  a15 get_bit_x_l1_b4[OF _ from_l_gt0 a15, of ?i2 ?j2]
        by (metis (no_types, lifting) add_2_eq_Suc' add_Suc_right add_lessD1 mult.commute) 
      { assume a03:"block m = ?j2"
        then have "m = \<lparr>pool = p, level = ?i2, block = ?j2, 
                           data = buf (mem_pool_info x p) + 
                                   ?j2 * (max_sz (mem_pool_info x p) div 4 ^ ?i2) 
                          \<rparr>" using data_m a03 a02 a01 by auto
       moreover have  "blk x t = buf (mem_pool_info x p) + 
                                   ?j1 * ((max_sz (mem_pool_info x p) div 4 ^ ?i1))"
         using a10[simplified buf[THEN sym] maxsz[THEN sym]] block_n a19 mp_alloc_stm4_blk 
         by metis 
        then have "allocating_node x t = Some \<lparr>pool = p, level = ?i2, block = ?j2, 
                                            data = buf (mem_pool_info x p) + 
                                                  ?j1 *  (max_sz (mem_pool_info x p) div 4 ^ ?i1)\<rparr>"
          using a20 a19 mp_alloc_stm4_blk mp_alloc_stm4_pre_precond_f_allocating 
          by (metis mult.commute) 
        ultimately have  ?thesis using buf maxsz next_level_addr_eq unfolding addr_def
          by (metis from_l_suc i2_len inv_mempool) 
      }     
      moreover { 
        assume a07:"(block m)\<noteq>?j2" 
        then have  "(level m) = ?i2 \<and> ((block m) = Suc ?j2 \<or> 
                   (block m) = Suc (Suc ?j2) \<or> (block m) = Suc (Suc (Suc?j2)))"
          using a02 by auto
        then have  "get_bit_s x p (level m) (block m) = FREE"
          using a02 i2_len j2_len
              get_bit_x_l1_b41[OF _ from_l_gt0[simplified from_l a18] 
                                  a14[simplified a18[THEN sym] from_l] a15,of "level m" "block m"]
          by (metis Suc_lessD mult.commute)
        then have ?thesis using a21 a01 by auto
      }          
      ultimately have ?thesis by auto
    }
    ultimately have ?thesis by auto
  } ultimately show ?thesis by auto
qed

lemma mp_alloc_stm4_inv_aux_vars5: 
  assumes 
 a0:"inv Va" and
 a1:"freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a2:" t1 \<noteq> t2 \<and> freeing_node x t1 = Some n1 \<and> freeing_node x t2 = Some n2"
shows "\<not> (pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2)" 
proof-  
  have "t1 \<noteq> t2 \<and> freeing_node Va t1 = Some n1 \<and> freeing_node Va t2 = Some n2"
    using a1 a2
    by (metis mp_alloc_stm4_pre_precond_f_def_frnode) 
  then have  "\<not> (pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2)"
    using a0 unfolding inv_def inv_aux_vars_def by auto
  then show ?thesis
    by blast
qed

lemma mp_alloc_stm4_inv_aux_vars6: 
  assumes 
 a0:"inv Va" and
 a1:"freeing_node Va t = None" and
 a2:"p \<in> mem_pools Va" and
 a3:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
 a4:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a5:"\<not> free_l Va t < OK" and
 a6:"free_l Va t \<le> from_l Va t" and
 a7:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a8:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a9:"from_l Va t < alloc_l Va t" and
 a10:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a11:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a12:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a13:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a14:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a15:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a16:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a17:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a18:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a19:"t1 \<noteq> t2 \<and> allocating_node x t1 = Some n1 \<and> allocating_node x t2 = Some n2"
shows "\<not> (pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2)" 
proof-
  have inv:"inv_aux_vars Va \<and> inv_bitmap Va \<and> inv_mempool_info Va \<and> inv_bitmap_freelist Va" 
    using a0 unfolding inv_def by auto
  have from_l_gt0:"0 \<le> from_l Va t" using a6 a5 by linarith  
  let ?i1="(nat (from_l Va t))" and
         ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
         ?i2 = "(nat (from_l Va t + 1))" and
         ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)"
  have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a11] by auto
  have "inv_mempool_info_mp Va p"
    using a2 mem_pools inv unfolding inv_mempool_info_def Let_def by auto
  note inv_mempool=this[simplified Let_def]  
  have from_l:"from_l x = from_l Va" 
    using mp_alloc_stm4_froml[OF a17] by auto
  have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
    using from_l_gt0 by auto
  have i1_len:"?i1 < length (levels (mem_pool_info Va p))"
    using a9 a2 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
     by auto      
  have  i2_len:"?i2 < length (levels (mem_pool_info Va p))"
    using a9 a2 a4 from_l_gt0 inv unfolding inv_mempool_info_def Let_def
    by auto
  have j1_len:"?j1 < length (bits (levels (mem_pool_info Va p) ! ?i1))"      
    by (metis a0 a2 a8 a10 i1_len inv_mempool_info_def invariant.inv_def)      
  have j2_len:"Suc (Suc (Suc ?j2)) < length (bits (levels (mem_pool_info Va p) ! ?i2))"
    using i1_len i2_len j1_len  inv_mempool  from_l_suc         
    by simp
  have lsizes_x_va:"lsizes x  = lsizes Va" using mp_alloc_stm4_pre_precond_f_lsz a16
    by auto
  have maxsz:"max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)"
    using mp_alloc_stm4_maxsz[OF a2 a11] by simp
  have buf:"buf (mem_pool_info x p) = buf (mem_pool_info Va p)"
    using mp_alloc_stm4_buf[OF a2 a11] by simp
  have alloc_i1_j1:"get_bit_s Va p ?i1 ?j1 = ALLOCATING"
    using a7 a0 a10 unfolding inv_aux_vars_def invariant.inv_def 
    by (metis (no_types) Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3))  
  have  nexisti2:"noexist_bits (mem_pool_info Va p) ?i2 ?j2" 
    using a2  conjunct1[OF conjunct2[OF inv], simplified Let_def inv_bitmap_def] i1_len j1_len
    alloc_i1_j1 from_l_suc  i2_len i1_len j1_len a1
    by (smt One_nat_def Suc_pred add.commute inv_mempool nat_add_left_cancel_less plus_1_eq_Suc)
  { assume "t\<noteq>t1" and "t\<noteq>t2"    
    then have ?thesis
      using  a0 a19 a18 inv_aux_vars_def 
      unfolding mp_alloc_stm4_pre_precond_f_def invariant.inv_def  by force 
  }
  moreover {
    assume a00:"t=t1"
    then have "t2\<noteq>t" using a19 by auto
    then have t2_same_allocating_node_Va:"allocating_node Va t2 = Some n2"
      using  a0 a19 a18
      unfolding mp_alloc_stm4_pre_precond_f_def invariant.inv_def  inv_aux_vars_def  by force 
    then have get_bit_n2:"get_bit_s Va (pool n2) (level n2) (block n2) = ALLOCATING" 
      using  a0 a19 a18 inv_aux_vars_def 
      unfolding mp_alloc_stm4_pre_precond_f_def invariant.inv_def  by force 
    have "\<not> (pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2) = 
          (pool n1 = pool n2 \<longrightarrow> \<not>(level n1 = level n2 \<and> block n1 = block n2))"
      by auto
    moreover { 
      assume a02:"pool n1 = pool n2"           
      have "n1 = \<lparr>pool = p, level = ?i2, block = ?j2, 
                           data = blk Va t
                          \<rparr>" using a19
        by (simp add: a00 a18 mp_alloc_stm4_pre_precond_f_allocating mult.commute) 
      then have "\<not>(level n1 = level n2 \<and> block n1 = block n2)"
        using get_bit_n2 a02 nexisti2 by auto
    }
    then have ?thesis by auto
  }
  moreover {
    assume a00:"t=t2"
   then have "t1\<noteq>t" using a19 by auto
    then have t2_same_allocating_node_Va:"allocating_node Va t1 = Some n1"
      using  a0 a19 a18 inv_aux_vars_def 
      unfolding mp_alloc_stm4_pre_precond_f_def invariant.inv_def  by force 
    then have get_bit_n2:"get_bit_s Va (pool n1) (level n1) (block n1) = ALLOCATING" 
      using  a0 a19 a18 inv_aux_vars_def 
      unfolding mp_alloc_stm4_pre_precond_f_def invariant.inv_def  by force 
    have "\<not> (pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2) = 
          (pool n1 = pool n2 \<longrightarrow> \<not>(level n1 = level n2 \<and> block n1 = block n2))"
      by auto
    moreover { 
      assume a02:"pool n1 = pool n2"           
      have "n2 = \<lparr>pool = p, level = ?i2, block = ?j2, 
                           data = blk Va t
                          \<rparr>" using a19
        by (simp add: a00 a18 mp_alloc_stm4_pre_precond_f_allocating mult.commute) 
      then have "\<not>(level n1 = level n2 \<and> block n1 = block n2)"
        using get_bit_n2 a02 nexisti2 by auto
    }
    then have ?thesis by auto
  }
  ultimately show ?thesis by auto
qed

lemma mp_alloc_stm4_inv_aux_vars7: 
  assumes 
 a0:"inv Va" and
 a1:"freeing_node Va t = None" and
 a2:"p \<in> mem_pools Va" and
 a3:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
 a4:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
 a5:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a6:"\<not> free_l Va t < OK" and
 a7:"free_l Va t \<le> from_l Va t" and
 a8:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a9:"n = block_num (mem_pool_info Va p)
      (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
      (lsizes Va t ! nat (from_l Va t)) \<or>
 max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) = NULL" and
 a10:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a11:"from_l Va t < alloc_l Va t" and
 a12:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a23:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a14:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a15:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a16:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a17:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a18:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a19:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a20:"freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a21:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a22:"allocating_node x t1 = Some n1 \<and> freeing_node x t2 = Some n2"
shows "\<not> (pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2)"          
proof-
  {assume "pool n1 = pool n2" 
    moreover have  "get_bit_s x (pool n1) (level n1) (block n1) = ALLOCATING"
      using mp_alloc_stm4_inv_aux_vars3 assms by blast
    moreover have  "get_bit_s x (pool n2) (level n2) (block n2) = FREEING"
      using mp_alloc_stm4_inv_aux_vars1 assms by blast
    ultimately  have ?thesis by auto
  } thus ?thesis by auto
qed

lemma mp_alloc_stm4_inv_aux_vars: 
  assumes 
 a0:"inv Va" and
 a1:"freeing_node Va t = None" and
 a2:"p \<in> mem_pools Va" and
 a3:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
 a4:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
 a5:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a6:"\<not> free_l Va t < OK" and
 a7:"free_l Va t \<le> from_l Va t" and
 a8:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a9:"n = block_num (mem_pool_info Va p)
      (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
      (lsizes Va t ! nat (from_l Va t)) \<or>
 max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) = NULL" and
 a10:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a11:"from_l Va t < alloc_l Va t" and
 a12:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a13:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a14:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a15:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a16:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a17:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a18:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a19:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a20:"freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a21:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a22:"alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
 alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz " and
 a23:"blk x = blk (mp_alloc_stm4_pre_precond_f Va t p)" 
shows "inv_aux_vars x" unfolding inv_aux_vars_def
  using 
    mp_alloc_stm4_inv_aux_vars1[OF assms(1-9,11-22)] 
    mp_alloc_stm4_inv_aux_vars2[OF assms(1-3,6-8,11-17,20-21)] 
    mp_alloc_stm4_inv_aux_vars3[OF assms(1-3,6-7,8-9,11-20,22)]
    mp_alloc_stm4_inv_aux_vars4[OF assms(1-4,6-9,11-13,23,14-20,24,22)] 
mp_alloc_stm4_inv_aux_vars5[OF assms(1,21)] 
mp_alloc_stm4_inv_aux_vars6[OF assms(1-3,5-9,11-20,22)] mp_alloc_stm4_inv_aux_vars7[OF assms(1-22)]
  by auto

lemma mp_alloc_stm4_inv_bitmap0: 
  assumes 
 a0:"inv Va" and
 a1:"freeing_node Va t = None" and
 a2:"p \<in> mem_pools Va" and
 a3:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
 a4:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
 a5:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a6:"\<not> free_l Va t < OK" and
 a7:"free_l Va t \<le> from_l Va t" and
 a8:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a9:"n = block_num (mem_pool_info Va p)
      (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
      (lsizes Va t ! nat (from_l Va t)) \<or>
 max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) = NULL" and
 a10:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a11:"from_l Va t < alloc_l Va t" and
 a12:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a13:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a14:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a15:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a16:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a17:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a18:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a19:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a20:"freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a21:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a22:"alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
 alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz " and
 a23:"blk x = blk (mp_alloc_stm4_pre_precond_f Va t p)" 
shows "inv_bitmap0 x"
proof(simp add: inv_bitmap0_def Let_def )
{ fix p' j
  assume a00:"p' \<in> mem_pools x"
  assume a01:"j<length (bits (levels (mem_pool_info x p') ! NULL))"       
  { assume "p'\<noteq> p"
    then have "get_bit_s x p' NULL j \<noteq> NOEXIST"
      by (metis a0 a00 a01 a13 a14 inv_bitmap0_def 
         invariant.inv_def mp_alloc_stm4_mempools mp_alloc_stm4_pres_mpinfo)
  }
  moreover { assume a02:"p' = p"
    let ?i1="(nat (from_l Va t))" and
    ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
    ?i2 = "(nat (from_l Va t + 1))" and
    ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)"
    have from_l_gt0:"(nat (from_l Va t + 1)) > 0"
      using a6 a7 by linarith
    have zero_lt_len_levels:"0 < length (levels (mem_pool_info x p))"
      by (metis a0 a13 a2 inv_mempool_info_def invariant.inv_def mp_alloc_stm4_lvl_len)
    then have len_eq:"length (bits (levels (mem_pool_info x p) ! 0)) = 
      length (bits (levels (mem_pool_info Va p) ! 0))" 
      using a13 mp_alloc_stm4_inv_bits_len
       unfolding gvars_conf_stable_def gvars_conf_def
       by fastforce
     have from_l_gt0:"0 \<le> from_l Va t" using  a7 a6 by linarith           
     { assume a04:"j = ?j1"
       then have  "get_bit_s x p' NULL j \<noteq> NOEXIST" using a00 a01 a02
          get_bit_x_l_b a13  
           mp_alloc_stm4_lvl_len[OF a2 a13] len_eq mp_alloc_stm4_froml[OF a19]
          from_l_gt0 a19 a0 a15 a2 same_bit_mp_alloc_stm4_pre_precond_divided
         unfolding inv_bitmap0_def inv_def apply auto
         using mp_alloc_stm4_pre_precond_f_same_bits zero_lt_len_levels
         by (smt BlockState.distinct(19)  nat_0_iff  )
     }
     moreover {
      assume a04:"j\<noteq>?j1" 
      then have eq_get_bit_i_j:"get_bit_s x p 0 j  = get_bit_s Va p 0 j"                            
        using same_bit_mp_alloc_x_va[OF a15[simplified a19[simplified mp_alloc_stm4_froml[OF a19], THEN sym]] a16, of 0 j]
        using from_l_gt0 by auto            
      then have "get_bit_s x p' NULL j \<noteq> NOEXIST" 
        using a0 unfolding inv_def inv_bitmap0_def a00 a01
        by (metis a01 a02 a2 len_eq)
    } ultimately have "get_bit_s x p' NULL j \<noteq> NOEXIST" by auto
  }  ultimately have "get_bit_s x p' NULL j \<noteq> NOEXIST" by auto      
} then show "\<forall>p\<in>mem_pools x. 
             \<forall>i<length (bits (levels (mem_pool_info x p) ! NULL)). 
               get_bit_s x p NULL i \<noteq> NOEXIST" by auto 
qed

lemma mp_alloc_stm4_inv_bitmapn: 
  assumes 
 a0:"inv Va" and
 a1:"p \<in> mem_pools Va" and
 a2:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a3:"\<not> free_l Va t < OK" and
 a4:"free_l Va t \<le> from_l Va t" and
 a5:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a6:"from_l Va t < alloc_l Va t" and
 a7:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a8:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a9:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a10:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a11:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a12:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a13:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)"  
shows "inv_bitmapn x"
proof(simp add: inv_bitmapn_def Let_def )
  { fix p' j
    let ?k = "(length (levels (mem_pool_info x p')) - Suc 0)"
  assume a00:"p' \<in> mem_pools x"
  assume a01:"j<length (bits (levels (mem_pool_info x p') ! ?k))"       
  { assume "p'\<noteq> p"
    then have "get_bit_s x p' ?k j \<noteq> DIVIDED"
      using a00 a01 a0 a8 a9 mp_alloc_stm4_mempools mp_alloc_stm4_pres_mpinfo 
      unfolding inv_bitmapn_def inv_def
      by (metis One_nat_def)
  }
  moreover { assume a02:"p' = p"
    let ?i1="(nat (from_l Va t))" and
    ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
    ?i2 = "(nat (from_l Va t + 1))" and
    ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)"
    have from_l_gt0:"(nat (from_l Va t + 1)) > 0"
      using a3 a4 by linarith
    have zero_lt_len_levels:"0 < length (levels (mem_pool_info x p))"
      by (metis a0 a8 a1 inv_mempool_info_def invariant.inv_def mp_alloc_stm4_lvl_len)
    then have len_eq:"length (bits (levels (mem_pool_info x p) ! 0)) = 
      length (bits (levels (mem_pool_info Va p) ! 0))" 
      using a8 mp_alloc_stm4_inv_bits_len
       unfolding gvars_conf_stable_def gvars_conf_def
       by fastforce
    have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a8] by auto
    have "inv_mempool_info_mp Va p"
    using a1 mem_pools a0 unfolding inv_def inv_mempool_info_def Let_def by auto
    note inv_mempool=this[simplified Let_def]  
    have from_l:"from_l x = from_l Va" 
      using mp_alloc_stm4_froml[OF a13] by auto
    have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
      using from_l_gt0 by auto
    have i1_len:"?i1 < length (levels (mem_pool_info Va p))"
      using a6 a1 a2 from_l_gt0 a0 unfolding inv_def inv_mempool_info_def Let_def
       by auto      
    have  i2_len:"?i2 < length (levels (mem_pool_info Va p))"
      using a0 a6 a1 a2 from_l_gt0 unfolding inv_def inv_mempool_info_def Let_def
      by auto
    have j1_len:"?j1 < length (bits (levels (mem_pool_info Va p) ! ?i1))"      
      by (metis a0 a1 a5 a7 i1_len inv_mempool_info_def invariant.inv_def)      
    have j2_len:"Suc (Suc (Suc ?j2)) < length (bits (levels (mem_pool_info Va p) ! ?i2))"
      using i1_len i2_len j1_len  inv_mempool  from_l_suc         
      by simp     
    have from_l_gt0:"0 \<le> from_l Va t" using  a4 a3 by linarith
    { assume a03:"?i2 = ?k"
      { assume a04:"j\<ge> ?j2 \<and> j<?j2+4"
        { assume a05:"j=?j2" 
          then have  "get_bit_s x p' ?i2 j = ALLOCATING" using a00 a01 a02 a03
            get_bit_x_l1_b4[OF _ from_l_gt0 a11 i2_len,of ?j2] a8 zero_lt_len_levels
             mp_alloc_stm4_lvl_len[OF a1 a8] len_eq mp_alloc_stm4_froml[OF a13]
            from_l_gt0 a13 j2_len
            by (meson Suc_lessD mult.commute)
          then have "get_bit_s x p' ?i2 j \<noteq> DIVIDED" by auto
        }
        moreover {
          assume a05:"j\<ge> ?j2 + 1 \<and> j<?j2+4"
           then have  "get_bit_s x p' ?i2 j = FREE" using a00 a01 a02 a03
            get_bit_x_l1_b41[OF _ from_l_gt0 a10[simplified from_l a13[THEN sym]] a11 i2_len,of ?j2] a8 zero_lt_len_levels
             mp_alloc_stm4_lvl_len[OF a1 a8] len_eq mp_alloc_stm4_froml[OF a13]
            from_l_gt0 a13 j2_len a11 mp_alloc_stm4_pre_precond_f_bn
             by (smt One_nat_def  add.commute add_Suc_shift length_list_update_n list_updates_n_eq  
               numeral_2_eq_2 numeral_3_eq_3 numeral_Bit0 plus_1_eq_Suc)             
          then have "get_bit_s x p' ?i2 j \<noteq> DIVIDED" by auto
        } ultimately have "get_bit_s x p' ?i2 j \<noteq> DIVIDED" using a04 by fastforce
      }  
      moreover{
        assume "\<not>(j\<ge> ?j2 \<and> j<?j2+4)" 
        moreover have eq_get_bit_i_j:"get_bit_s x p ?i2 j  = get_bit_s Va p ?i2 j"     
          using a03 from_l_suc same_bit_mp_alloc_x_va[OF 
            a10[simplified a13[simplified mp_alloc_stm4_froml[OF a13], THEN sym]] a11, of ?i2 j]
          from_l_gt0 calculation
          by force        
        ultimately have "get_bit_s x p' ?i2 j \<noteq> DIVIDED"
          using a0 a02 a03 unfolding inv_def inv_bitmapn_def Let_def
          by (metis One_nat_def a01 a8 a10 a11 a1 length_list_update_n 
               mp_alloc_stm4_inv_bits_len mp_alloc_stm4_lvl_len)
      } ultimately have "get_bit_s x p' ?k j \<noteq> DIVIDED" using a03 by auto
    }
    moreover {
      assume "?i2 \<noteq> ?k"
      moreover  have  "?i2<?k"
        using calculation a00 a02 a8 i2_len mem_pools mp_alloc_stm4_lvl_len by auto
      then have "?i1\<noteq>?k"
        by linarith
      ultimately have eq_get_bit_i_j:"get_bit_s x p ?k j  = get_bit_s Va p ?k j"     
          using  from_l_suc same_bit_mp_alloc_x_va[OF 
            a10[simplified a13[simplified mp_alloc_stm4_froml[OF a13], THEN sym]] a11, of ?i2 j]
          from_l_gt0
          by (metis a10 a13 from_l same_bit_mp_alloc_stm4_pre_precond_f1)
      then have "get_bit_s x p' ?k j \<noteq> DIVIDED"
          using a0 a02  unfolding inv_def inv_bitmapn_def Let_def
          by (metis One_nat_def a01 a8 a10 a11 a1 length_list_update_n 
               mp_alloc_stm4_inv_bits_len mp_alloc_stm4_lvl_len)
    } ultimately have "get_bit_s x p' ?k j \<noteq> DIVIDED" by auto
  } ultimately have "get_bit_s x p' ?k j \<noteq> DIVIDED" by auto 
}
  then show " \<forall>p\<in>mem_pools x.
       \<forall>i<length (bits (levels (mem_pool_info x p) ! (length (levels (mem_pool_info x p)) - Suc NULL))).
          get_bit_s x p (length (levels (mem_pool_info x p)) - Suc NULL) i \<noteq> DIVIDED" by auto
 
qed

lemma mp_alloc_stm4_inv_bitmap4free: 
  assumes 
 a0:"inv Va" and
 a1:"freeing_node Va t = None" and
 a2:"p \<in> mem_pools Va" and
 a3:"\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii" and
 a4:"length (lsizes Va t) \<le> n_levels (mem_pool_info Va p)" and
 a5:"alloc_l Va t < int (n_levels (mem_pool_info Va p))" and
 a6:"\<not> free_l Va t < OK" and
 a7:"free_l Va t \<le> from_l Va t" and
 a8:"allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr>" and
 a9:"n = block_num (mem_pool_info Va p)
      (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
      (lsizes Va t ! nat (from_l Va t)) \<or>
 max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) = NULL" and
 a10:"block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t)" and
 a11:"from_l Va t < alloc_l Va t" and
 a12:"blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and
 a13:"(x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable " and
 a14:"\<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa" and
 a15:"\<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj" and
 a16:"bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE" and
 a17:"free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))" and
 a18:"lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p)" and
 a19:"from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p)" and
 a20:"freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a21:"allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p)" and
 a22:"alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
 alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz " and
 a23:"blk x = blk (mp_alloc_stm4_pre_precond_f Va t p)" 
shows "inv_bitmap_not4free x"
proof-
  { fix p' i j
    assume a00:"p' \<in> mem_pools x" and
            a01:"i<length (levels (mem_pool_info x p'))" and
            a02:"j<length (bits (levels (mem_pool_info x p') ! i))"    
    { assume a03:"0 < i" and
            a04:"get_bit_s x p' i (Suc (Suc (j div 4 * 4))) = FREE" and
            a05:"get_bit_s x p' i  (Suc (j div 4 * 4)) = FREE" and
            a06:"get_bit_s x p' i   (j div 4 * 4) = FREE"      
      { assume "p'\<noteq> p"
        then have "get_bit_s x p' i (j div 4 * 4 + 3) \<noteq> FREE "
          using a00 a01 a0 a8 using a00 a01 a0 a8 a9 mp_alloc_stm4_mempools mp_alloc_stm4_pres_mpinfo 
          unfolding inv_bitmap_not4free_def inv_def
          by (metis a02 a03 a04 a05 a06 a13 a14 add.commute 
               add_2_eq_Suc' partner_bits_def plus_1_eq_Suc)         
      } note not_p = this
      moreover{
        assume a07:"p' = p"
        let ?i1="(nat (from_l Va t))" and
        ?j1= "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t)))" and
        ?i2 = "(nat (from_l Va t + 1))" and
        ?j2 = "(block_num (mem_pool_info Va p) (blk Va t) (lsizes Va t ! nat (from_l Va t))*4)"       
        have from_l_gt0:"(nat (from_l Va t + 1)) > 0"
          using a6 a7 by linarith
        have zero_lt_len_levels:"0 < length (levels (mem_pool_info x p))"
          using a0 a2 mp_alloc_stm4_lvl_len unfolding inv_mempool_info_def inv_def
          using a01 a07 gr_implies_not0 by blast          
        then have len_eq:"length (bits (levels (mem_pool_info x p) ! 0)) = 
          length (bits (levels (mem_pool_info Va p) ! 0))" 
          using a13 mp_alloc_stm4_inv_bits_len
           unfolding gvars_conf_stable_def gvars_conf_def
           by fastforce
         have mem_pools:"mem_pools x = mem_pools Va" using mp_alloc_stm4_mempools[OF a13] by auto
         have "inv_mempool_info_mp Va p"
           using a2 mem_pools a0 unfolding inv_def inv_mempool_info_def Let_def by auto
         note inv_mempool=this[simplified Let_def]  
         have from_l:"from_l x = from_l Va" 
           using mp_alloc_stm4_froml[OF a19] by auto
         have from_l_suc:"nat (from_l Va t + 1) = nat(from_l Va t) + 1"
           using from_l_gt0 by auto
         have i1_len:"?i1 < length (levels (mem_pool_info Va p))"
           using a2 a11 a5  from_l_gt0 a0 unfolding inv_def inv_mempool_info_def Let_def
           by auto                
         have  i2_len:"?i2 < length (levels (mem_pool_info Va p))"
           using a0 a5 a2 a11 from_l_gt0 unfolding inv_def inv_mempool_info_def Let_def
           by auto
         have j1_len:"?j1 < length (bits (levels (mem_pool_info Va p) ! ?i1))"
           using assms(11) assms(13) i1_len inv_mempool by presburger      
         have j2_len:"Suc (Suc (Suc ?j2)) < length (bits (levels (mem_pool_info Va p) ! ?i2))"
           using i1_len i2_len j1_len  inv_mempool  from_l_suc         
           by simp     

         have from_l_gt0:"0 \<le> from_l Va t"
           using a6 a7 by linarith 
         { assume a08:"i\<noteq>?i1 \<and> i\<noteq>?i2"
           then have eq_get_bit_i_j:"get_bit_s x p i (j div 4 * 4 + 3)  = get_bit_s Va p i (j div 4 * 4 + 3)"     
             using same_bit_mp_alloc_x_va
                      [OF a15[simplified a19[simplified mp_alloc_stm4_froml[OF a19], 
                               THEN sym]] a16, of i "(j div 4 * 4 + 3)"]
                   from_l_gt0 by auto                   
           moreover have eq_get_bit_i_j:"get_bit_s x p i (j div 4 * 4)  = get_bit_s Va p i (j div 4 * 4)"     
             using same_bit_mp_alloc_x_va
                      [OF a15[simplified a19[simplified mp_alloc_stm4_froml[OF a19], 
                               THEN sym]] a16, of i "(j div 4 * 4)"] a08
                from_l_gt0 by auto
          moreover have eq_get_bit_i_j:"get_bit_s x p i (Suc (j div 4 * 4))  = get_bit_s Va p i (Suc (j div 4 * 4))"     
            using same_bit_mp_alloc_x_va
                      [OF a15[simplified a19[simplified mp_alloc_stm4_froml[OF a19], 
                               THEN sym]] a16, of i "(Suc (j div 4 * 4))"] a08
               from_l_gt0 by auto                 
          moreover have eq_get_bit_i_j:"get_bit_s x p i (Suc (Suc (j div 4 * 4)))  = get_bit_s Va p i (Suc (Suc (j div 4 * 4)))"     
            using same_bit_mp_alloc_x_va
                      [OF a15[simplified a19[simplified mp_alloc_stm4_froml[OF a19], 
                               THEN sym]] a16, of i "(Suc (Suc (j div 4 * 4)))"] a08
               from_l_gt0 by auto                 
          ultimately have "get_bit_s x p' i (j div 4 * 4 + 3) \<noteq> FREE "
            using a07 a03 a04 a05 a06 a01 a02 a0 a13 a15 a16 a2 mp_alloc_stm4_inv_bits_len
                  mp_alloc_stm4_lvl_len
            unfolding inv_bitmap_not4free_def inv_def Let_def partner_bits_def
            by (metis add.commute add_2_eq_Suc' length_list_update_n  plus_1_eq_Suc)            
        }    
        moreover { assume "i=?i1"
          then have "get_bit_s x p' i (j div 4 * 4 + 3) \<noteq> FREE "
            using not_p a0 a02 a03 a04 a05 a06 a15 a19 a2  from_l from_l_gt0 from_l_suc i1_len  j1_len
                  mp_alloc_stm4_inv_bits_len mp_alloc_stm4_pre_precond_f_bitmap_not_free
                  same_bit_mp_alloc_stm4_pre_precond_f1
            unfolding inv_bitmap_not4free_def invariant.inv_def partner_bits_def 
            by (smt   add_2_eq_Suc' add_eq_self_zero le_zero_eq  nat_int_add not_one_le_zero  
                 plus_1_eq_Suc )            
        }note i1= this
        moreover { 
          assume a08:"i=?i2"
          { assume "j \<ge> ?j2 \<and> j \<le> ?j2 + 3"
            then have "j = ?j2 \<or> j= ?j2 + 1 \<or> j= ?j2 + 2 \<or> j = ?j2 + 3"
              by auto
            then have "j div 4 * 4 = ?j2" by auto      
            moreover have "get_bit_s x p' i ?j2 = ALLOCATING"
              using get_bit_x_l1_b4[OF _ from_l_gt0 a16 i2_len ] a08  a07 mult.commute j2_len                     
              by (metis Suc_lessD)
            ultimately have "get_bit_s x p' i (j div 4 * 4 + 3) \<noteq> FREE" using a06 by auto
          }        
          moreover {
            assume "\<not>(j\<ge>?j2 \<and> j\<le> ?j2 + 3)"
            then have "j < ?j2 \<or> j > ?j2 + 3"
              by auto
            moreover { assume "j<?j2"
              then have "j div 4 * 4 + 3 < ?j2" 
                by presburger              
              moreover have "get_bit_s x p i (j div 4*4)  = get_bit_s Va p i (j div 4*4)"
                using same_bit_mp_alloc_x_va[OF   a15[simplified from_l a19[THEN sym]] a16, of i "(j div 4*4)"]                    
                     a01 a02 a03 a04 a05 a06 a07 a08 a00 calculation
                     a0 a16 a19 a2 from_l i2_len mp_alloc_stm4_inv_bits_len from_l_suc
                by (auto simp add: a16)
              moreover have "get_bit_s x p i (j div 4*4+1)  = get_bit_s Va p i (j div 4*4+1)"
                using same_bit_mp_alloc_x_va[OF   a15[simplified from_l a19[THEN sym]] a16, of i "(j div 4*4+1)"]                    
                     a01 a02 a03 a04 a05 a06 a07 a08 a00 calculation
                     a0 a16 a19 a2 from_l i2_len mp_alloc_stm4_inv_bits_len from_l_suc
                by (auto simp add: a16)
              moreover have "get_bit_s x p i (j div 4*4+2)  = get_bit_s Va p i (j div 4*4+2)"
                using same_bit_mp_alloc_x_va[OF   a15[simplified from_l a19[THEN sym]] a16, of i "(j div 4*4+2)"]                    
                     a01 a02 a03 a04 a05 a06 a07 a08 a00 calculation
                     a0 a16 a19 a2 from_l i2_len mp_alloc_stm4_inv_bits_len from_l_suc
                by (auto simp add: a16)
              moreover have "get_bit_s x p i (j div 4*4+3)  = get_bit_s Va p i (j div 4*4+3)"
                using same_bit_mp_alloc_x_va[OF   a15[simplified from_l a19[THEN sym]] a16, of i "(j div 4*4+3)"]                    
                     a01 a02 a03 a04 a05 a06 a07 a08 a00 calculation
                     a0 a16 a19 a2 from_l i2_len mp_alloc_stm4_inv_bits_len from_l_suc
                by (auto simp add: a16)
              ultimately have "get_bit_s x p' i (j div 4 * 4 + 3) \<noteq> FREE" 
                using same_bit_mp_alloc_x_va[OF  _ a16] a15 a01 a02 a03 a04 a05 a06 a07 a08 a00
                     a0 a16 a19 a2 from_l i2_len mp_alloc_stm4_inv_bits_len i1
                unfolding inv_def inv_bitmap_not4free_def partner_bits_def                
                by (smt add.commute add_2_eq_Suc' length_list_update_n plus_1_eq_Suc)                
            }
            moreover{
              assume "j>?j2 + 3"
              then have " j div 4 * 4 > ?j2 + 3" 
                by presburger
              moreover have "get_bit_s x p i (j div 4*4)  = get_bit_s Va p i (j div 4*4)"
                using same_bit_mp_alloc_x_va[OF   a15[simplified from_l a19[THEN sym]] a16, of i "(j div 4*4)"]                    
                     a01 a02 a03 a04 a05 a06 a07 a08 a00 calculation
                     a0 a16 a19 a2 from_l i2_len mp_alloc_stm4_inv_bits_len from_l_suc
                by (auto simp add: a16)
              moreover have "get_bit_s x p i (j div 4*4+1)  = get_bit_s Va p i (j div 4*4+1)"
                using same_bit_mp_alloc_x_va[OF   a15[simplified from_l a19[THEN sym]] a16, of i "(j div 4*4+1)"]                    
                     a01 a02 a03 a04 a05 a06 a07 a08 a00 calculation
                     a0 a16 a19 a2 from_l i2_len mp_alloc_stm4_inv_bits_len from_l_suc
                by (auto simp add: a16)
              moreover have "get_bit_s x p i (j div 4*4+2)  = get_bit_s Va p i (j div 4*4+2)"
                using same_bit_mp_alloc_x_va[OF   a15[simplified from_l a19[THEN sym]] a16, of i "(j div 4*4+2)"]                    
                     a01 a02 a03 a04 a05 a06 a07 a08 a00 calculation
                     a0 a16 a19 a2 from_l i2_len mp_alloc_stm4_inv_bits_len from_l_suc
                by (auto simp add: a16)
              moreover have "get_bit_s x p i (j div 4*4+3)  = get_bit_s Va p i (j div 4*4+3)"
                using same_bit_mp_alloc_x_va[OF   a15[simplified from_l a19[THEN sym]] a16, of i "(j div 4*4+3)"]                    
                     a01 a02 a03 a04 a05 a06 a07 a08 a00 calculation
                     a0 a16 a19 a2 from_l i2_len mp_alloc_stm4_inv_bits_len from_l_suc
                by (auto simp add: a16)
              ultimately have "get_bit_s x p' i (j div 4 * 4 + 3) \<noteq> FREE" 
                using same_bit_mp_alloc_x_va[OF  _ a16] a15 a01 a02 a03 a04 a05 a06 a07 a08 a00
                     a0 a16 a19 a2 from_l i2_len mp_alloc_stm4_inv_bits_len i1
                unfolding inv_def inv_bitmap_not4free_def partner_bits_def                
                by (smt add.commute add_2_eq_Suc' length_list_update_n plus_1_eq_Suc)
            }            
            ultimately have "get_bit_s x p' i (j div 4 * 4 + 3) \<noteq> FREE " by auto
        } ultimately have "get_bit_s x p' i (j div 4 * 4 + 3) \<noteq> FREE " by auto
      } ultimately have "get_bit_s x p' i (j div 4 * 4 + 3) \<noteq> FREE " by auto
     } ultimately have "get_bit_s x p' i (j div 4 * 4 + 3) \<noteq> FREE " by auto
   }
 } then show "inv_bitmap_not4free x"
     unfolding inv_bitmap_not4free_def Let_def partner_bits_def 
     by auto 
 qed

lemma mp_alloc_stm4_whlpst_in_post_inv:
"inv Va \<Longrightarrow>
 freeing_node Va t = None \<Longrightarrow>
 p \<in> mem_pools Va \<Longrightarrow>
 ETIMEOUT \<le> timeout \<Longrightarrow>
 timeout = ETIMEOUT \<longrightarrow> tmout Va t = ETIMEOUT \<Longrightarrow>
 \<not> rf Va t \<Longrightarrow>
 \<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii \<Longrightarrow>
 length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<Longrightarrow>
 alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<Longrightarrow>
 \<not> free_l Va t < OK \<Longrightarrow>
 NULL < buf (mem_pool_info Va p) \<or> NULL < n \<and> NULL < max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) \<Longrightarrow>
 free_l Va t \<le> from_l Va t \<Longrightarrow>
 allocating_node Va t =
 Some \<lparr>pool = p, level = nat (from_l Va t),
         block = block_num (mem_pool_info Va p)
                  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
                  (lsizes Va t ! nat (from_l Va t)),
         data = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))\<rparr> \<Longrightarrow>
 n = block_num (mem_pool_info Va p)
      (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
      (lsizes Va t ! nat (from_l Va t)) \<or>
 max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) = NULL \<Longrightarrow>
 block_num (mem_pool_info Va p)
  (buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))
  (lsizes Va t ! nat (from_l Va t))
 < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t) \<Longrightarrow>
 from_l Va t < alloc_l Va t \<Longrightarrow>
 cur Va = Some t \<Longrightarrow>
 n < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t) \<Longrightarrow>
 blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)) \<Longrightarrow>
 mempoolalloc_ret Va t = None \<Longrightarrow>
 \<forall>ii\<le>nat (alloc_l Va t). sz \<le> lsizes Va t ! ii \<Longrightarrow>
 alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
 alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz \<Longrightarrow>
 i x t = 4 \<Longrightarrow>
 cur x = cur (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 tick x = tick (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 thd_state x = thd_state (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 (x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow>
 \<forall>pa. pa \<noteq> p \<longrightarrow> mem_pool_info x pa = mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) pa \<Longrightarrow>
 wait_q (mem_pool_info x p) = wait_q (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) \<Longrightarrow>
 \<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' x (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 \<forall>jj. jj \<noteq> nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) \<longrightarrow>
      levels (mem_pool_info x p) ! jj = levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) ! jj \<Longrightarrow>
 bits (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 list_updates_n
  (bits (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))
  (Suc (bn (mp_alloc_stm4_pre_precond_f Va t p) t * 4)) 3 FREE \<Longrightarrow>
 free_list (levels (mem_pool_info x p) ! nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)) =
 inserts
  (map (\<lambda>ii. lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
             nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1) *
             ii +
             blk (mp_alloc_stm4_pre_precond_f Va t p) t)
    [Suc NULL..<4])
  (free_list
    (levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) !
     nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1))) \<Longrightarrow>
 j x = j (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 ret x = ret (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 endt x = endt (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 rf x = rf (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 tmout x = tmout (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 lsizes x = lsizes (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 alloc_l x = alloc_l (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 free_l x = free_l (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 from_l x = from_l (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 blk x = blk (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 nodev x = nodev (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 bn x = bn (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 alloc_lsize_r x = alloc_lsize_r (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 lvl x = lvl (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 bb x = bb (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 block_pt x = block_pt (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 th x = th (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 need_resched x = need_resched (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 mempoolalloc_ret x = mempoolalloc_ret (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 freeing_node x = freeing_node (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow>
 allocating_node x = allocating_node (mp_alloc_stm4_pre_precond_f Va t p) \<Longrightarrow> inv x"
  apply(simp add:inv_def)
apply(rule conjI) apply(simp add:inv_cur_def) apply clarify using mp_alloc_stm4_inv_cur apply metis
apply(rule conjI) using mp_alloc_stm4_inv_thd_state apply metis 
apply(rule conjI) using mp_alloc_stm4_inv_mempool_info apply metis
  apply(rule conjI) using mp_alloc_stm4_inv_bitmap_freelist apply blast
  apply(rule conjI) using mp_alloc_stm4_inv_bitmap unfolding inv_def apply blast
  apply(rule conjI) using mp_alloc_stm4_inv_aux_vars unfolding inv_def apply blast
  apply(rule conjI) using mp_alloc_stm4_inv_bitmap0 unfolding inv_def apply blast
  apply (rule conjI) using mp_alloc_stm4_inv_bitmapn unfolding inv_def apply blast
  using mp_alloc_stm4_inv_bitmap4free unfolding inv_def by blast


lemma mp_alloc_stm4_whlpst_in_post_h1:
"p \<in> mem_pools Va \<Longrightarrow>
 inv Va \<Longrightarrow>
 alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<Longrightarrow>
 from_l Va t < alloc_l Va t \<Longrightarrow>
 \<not> free_l Va t < 0 \<Longrightarrow>
 free_l Va t \<le> from_l Va t \<Longrightarrow>
 \<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii \<Longrightarrow>
 length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<Longrightarrow>
 alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
    alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz \<Longrightarrow>
 blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)) \<Longrightarrow>
 (x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow>
   allocating_node (mp_alloc_stm4_pre_precond_f Va t p) t =
       Some \<lparr>pool = p, level = nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1),
               block = block_num (mem_pool_info x p) (blk (mp_alloc_stm4_pre_precond_f Va t p) t)
                        (lsizes (mp_alloc_stm4_pre_precond_f Va t p) t !
                         nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)),
               data = blk (mp_alloc_stm4_pre_precond_f Va t p) t\<rparr>"
apply(simp add:mp_alloc_stm4_pre_precond_f_def block_num_def)
apply(rule subst[where s="buf (mem_pool_info Va p)" and t="buf (mem_pool_info x p)"])
  apply(simp add:gvars_conf_stable_def gvars_conf_def set_bit_def)

apply(rule subst[where s="n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and t="buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)) -
     buf (mem_pool_info Va p)"])
  apply arith

apply(subgoal_tac "\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = (max_sz (mem_pool_info Va p)) div 4 ^ ii")
  prefer 2 using inv_maxsz_align4[of Va] apply metis

apply(rule subst[where s="lsizes Va t ! nat (from_l Va t) div 4" and t="lsizes Va t ! nat (from_l Va t + 1)"])
  apply (smt div_mult_self1_is_m mp_alloc_stm4_blockfit_help4 nat_less_iff 
            semiring_normalization_rules(7) zero_less_numeral)
  by (smt div_eq_0_iff m_mod_div mod_mult_self2_is_0 mp_alloc_stm4_blockfit_help4
        nat_less_iff nonzero_mult_div_cancel_right semiring_normalization_rules(7))
  

lemma mp_alloc_stm4_whlpst_in_post_h2:
"p \<in> mem_pools Va \<Longrightarrow>
 inv Va \<Longrightarrow>
 alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<Longrightarrow>
 from_l Va t < alloc_l Va t \<Longrightarrow>
 \<not> free_l Va t < 0 \<Longrightarrow>
 free_l Va t \<le> from_l Va t \<Longrightarrow>
 \<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii \<Longrightarrow>
 length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<Longrightarrow>
 alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
    alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz \<Longrightarrow>
 blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)) \<Longrightarrow>
 (x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow>
 data (the (allocating_node (mp_alloc_stm4_pre_precond_f Va t p) t)) =
   buf (mem_pool_info x p) +
   block (the (allocating_node (mp_alloc_stm4_pre_precond_f Va t p) t)) *
   (max_sz (mem_pool_info x p) div 4 ^ level (the (allocating_node (mp_alloc_stm4_pre_precond_f Va t p) t)))"
apply(simp add:mp_alloc_stm4_pre_precond_f_def block_num_def)

apply(rule subst[where s="buf (mem_pool_info Va p)" and t="buf (mem_pool_info x p)"])
  apply(simp add:gvars_conf_stable_def gvars_conf_def set_bit_def)

apply(rule subst[where s="n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t))" and t="buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)) -
     buf (mem_pool_info Va p)"])
  apply arith

apply(subgoal_tac "\<forall>ii<length (lsizes Va t). lsizes Va t ! ii = (max_sz (mem_pool_info Va p)) div 4 ^ ii")
  prefer 2 using inv_maxsz_align4[of Va] apply metis

apply(rule subst[where s="lsizes Va t ! nat (from_l Va t) div 4" and t="lsizes Va t ! nat (from_l Va t + 1)"])
  apply (smt div_mult_self1_is_m mp_alloc_stm4_blockfit_help4 nat_less_iff 
            semiring_normalization_rules(7) zero_less_numeral)
apply(rule subst[where s="max_sz (mem_pool_info Va p)" and t="max_sz (mem_pool_info x p)"])
  apply(simp add:gvars_conf_stable_def gvars_conf_def set_bit_def)
apply(rule subst[where s="max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t) div 4" 
                    and t="max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t + 1)"])
  apply (metis inv_maxsz_align4 mp_alloc_stm4_blockfit_help4 nonzero_mult_div_cancel_right zero_neq_numeral)
apply(rule subst[where s="max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)" 
                    and t="lsizes Va t ! nat (from_l Va t)"])
  apply (smt nat_less_iff)
apply(subgoal_tac "\<exists>m>0. max_sz (mem_pool_info Va p) = (4 * m) * (4 ^ n_levels (mem_pool_info Va p))")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def Let_def) apply metis
  by (smt add_left_cancel inv_maxsz_align4 mp_alloc_stm4_blockfit_help4 mult.assoc mult_is_0 nonzero_mult_div_cancel_left semiring_normalization_rules(7))


lemma mp_alloc_stm4_whlpst_in_post_h3_1: 
"from_l Va t \<ge>0 \<Longrightarrow>  n < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t) \<Longrightarrow>
         4 * n < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t + 1)"
  by (smt  mult.assoc Divides.div_mult2_eq Suc_nat_eq_nat_zadd1 div_eq_0_iff 
      div_mult_mult1_if gr_implies_not0 mult.commute mult_eq_0_iff power_Suc 
      semiring_normalization_rules(7) zero_less_numeral)

lemma mp_alloc_stm4_whlpst_in_post_h3:
"p \<in> mem_pools Va \<Longrightarrow>
 inv Va \<Longrightarrow>
 alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<Longrightarrow>
 from_l Va t < alloc_l Va t \<Longrightarrow>
 \<not> free_l Va t < 0 \<Longrightarrow>
 free_l Va t \<le> from_l Va t \<Longrightarrow>
 \<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii \<Longrightarrow>
 length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<Longrightarrow>
 alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
    alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz \<Longrightarrow>
 n < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t) \<Longrightarrow>
 (x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow>
 blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)) \<Longrightarrow>
 block (the (allocating_node (mp_alloc_stm4_pre_precond_f Va t p) t))
           < n_max (mem_pool_info x p) * 4 ^ level (the (allocating_node (mp_alloc_stm4_pre_precond_f Va t p) t))"
apply(simp add:mp_alloc_stm4_pre_precond_f_def block_num_def)
apply(rule subst[where s="max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)" 
                   and t="lsizes Va t ! nat (from_l Va t)"])
  using inv_maxsz_align4 apply auto[1] 
apply(rule subst[where s="n_max (mem_pool_info Va p)" and t="n_max (mem_pool_info x p)"])
  apply(simp add:mp_alloc_stm4_pre_precond_f_def set_bit_def gvars_conf_stable_def gvars_conf_def)
apply(subgoal_tac "\<exists>m>0. max_sz (mem_pool_info Va p) = (4 * m) * (4 ^ n_levels (mem_pool_info Va p))")
  prefer 2 apply(simp add:inv_def inv_mempool_info_def Let_def) apply metis
apply(subgoal_tac "nat (from_l Va t) < n_levels (mem_pool_info Va p)") prefer 2 apply linarith

apply(rule subst[where s="n" and t="(n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)) div
         (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)))"])
  apply (simp add: mp_alloc_stm3_lm2_inv_1_2) 
apply clarsimp

apply(rule mp_alloc_stm4_whlpst_in_post_h3_1)
  apply arith apply blast

done

lemma mp_alloc_stm4_whlpst_in_post_h4:
"p \<in> mem_pools Va \<Longrightarrow>
 inv Va \<Longrightarrow>
 alloc_l Va t < int (n_levels (mem_pool_info Va p)) \<Longrightarrow>
 from_l Va t < alloc_l Va t \<Longrightarrow>
 \<not> free_l Va t < 0 \<Longrightarrow>
 free_l Va t \<le> from_l Va t \<Longrightarrow>
 \<forall>ii<length (lsizes Va t). lsizes Va t ! ii = ALIGN4 (max_sz (mem_pool_info Va p)) div 4 ^ ii \<Longrightarrow>
 length (lsizes Va t) \<le> n_levels (mem_pool_info Va p) \<Longrightarrow>
 alloc_l Va t = int (length (lsizes Va t)) - 1 \<and> length (lsizes Va t) = n_levels (mem_pool_info Va p) \<or>
    alloc_l Va t = int (length (lsizes Va t)) - 2 \<and> lsizes Va t ! nat (alloc_l Va t + 1) < sz \<Longrightarrow>
 n < n_max (mem_pool_info Va p) * 4 ^ nat (from_l Va t) \<Longrightarrow>
 blk Va t = buf (mem_pool_info Va p) + n * (max_sz (mem_pool_info Va p) div 4 ^ nat (from_l Va t)) \<Longrightarrow>
 (x, mp_alloc_stm4_pre_precond_f Va t p) \<in> gvars_conf_stable \<Longrightarrow>
 (\<exists>n<n_max (mem_pool_info x p) * 4 ^ nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1).
     blk (mp_alloc_stm4_pre_precond_f Va t p) t =
     buf (mem_pool_info x p) +
     n * (max_sz (mem_pool_info x p) div 4 ^ nat (from_l (mp_alloc_stm4_pre_precond_f Va t p) t + 1)))"
apply(rule subst[where s="n_max (mem_pool_info Va p)" and t="n_max (mem_pool_info x p)"])
  apply(simp add:gvars_conf_stable_def gvars_conf_def mp_alloc_stm4_pre_precond_f_def set_bit_def) 
apply(rule subst[where s="buf (mem_pool_info Va p)" and t="buf (mem_pool_info x p)"])
  apply(simp add:gvars_conf_stable_def gvars_conf_def mp_alloc_stm4_pre_precond_f_def set_bit_def)
apply(rule subst[where s="from_l Va" and t="from_l (mp_alloc_stm4_pre_precond_f Va t p)"])
  apply(simp add:mp_alloc_stm4_pre_precond_f_def)
apply(rule subst[where s="blk Va" and t="blk (mp_alloc_stm4_pre_precond_f Va t p)"])
  apply(simp add:mp_alloc_stm4_pre_precond_f_def)
apply(rule subst[where s="max_sz (mem_pool_info Va p)" and t="max_sz (mem_pool_info x p)"])
  apply(simp add:gvars_conf_stable_def gvars_conf_def mp_alloc_stm4_pre_precond_f_def set_bit_def) 
apply(rule exI[where x="4 * n"])
by (smt inv_maxsz_align4 mp_alloc_stm4_blockfit_help4 mp_alloc_stm4_whlpst_in_post_h3_1 
      mult.assoc semiring_normalization_rules(7))
    

lemma mp_alloc_stm4_whlpst_in_post:
"Va \<in> mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p \<inter> \<lbrace>\<acute>i t \<ge> 4\<rbrace> 
  \<subseteq> \<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1_1_loopinv_1 t p sz timeout"
apply clarsimp
apply(rule conjI) (* \<subseteq> \<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> *)
  apply(simp add:Mem_pool_alloc_guar_def) apply clarsimp
  apply(rule conjI) (* \<in> gvars_conf_stable *)
    apply(simp add:gvars_conf_stable_def gvars_conf_def)
    apply(rule conjI) using mp_alloc_stm4_mempools2 apply metis 
    apply clarify 
    apply(rule conjI) using mp_alloc_stm4_inv_mif_buf apply metis
    apply(rule conjI) using mp_alloc_stm4_inv_mif_mxsz apply metis
    apply(rule conjI) using mp_alloc_stm4_inv_mif_nmax apply metis
    apply(rule conjI) using mp_alloc_stm4_inv_mif_nlvls apply metis
    apply(rule conjI) using mp_alloc_stm4_inv_mif_len apply metis
        apply clarify using mp_alloc_stm4_inv_bits_len apply metis
  apply(rule conjI) (* inv Va \<Longrightarrow> inv x *)
    using mp_alloc_stm4_whlpst_in_post_inv[of Va t p timeout _ sz _] apply auto[1]
  apply(rule conjI) (* \<forall>t'. t' \<noteq> t \<longrightarrow> lvars_nochange t' Va x *)
    apply clarsimp 
    apply(subgoal_tac "lvars_nochange t' x (mp_alloc_stm4_pre_precond_f Va t p)")
      prefer 2 apply metis
    apply(subgoal_tac "lvars_nochange t' Va (mp_alloc_stm4_pre_precond_f Va t p)")
      prefer 2 using mp_alloc_stm4_pre_precond_f_lvars_nochange[of _ t Va p] apply metis
    using lvars_nochange_trans[of _ Va "mp_alloc_stm4_pre_precond_f Va t p" _] 
          lvars_nochange_sym apply metis
  using mp_alloc_stm4_pre_precond_f_tick apply metis

apply(rule conjI) (* \<subseteq> Collect invariant.inv *)
  apply clarsimp
  using mp_alloc_stm4_whlpst_in_post_inv[of Va t p timeout _ sz _] apply auto[1]

apply(rule conjI)
  apply clarsimp
  using mp_alloc_stm4_pre_precond_f_def_frnode apply metis

apply(rule conjI)
  apply clarsimp
  using mp_alloc_stm4_pre_precond_f_mpls apply metis

apply(rule conjI)
  apply clarsimp
  apply(rule conjI) apply clarsimp
    apply(subgoal_tac "rf Va t") prefer 2 using mp_alloc_stm4_pre_precond_f_rf apply metis
    apply fast
  apply(rule conjI) apply clarsimp
    using mp_alloc_stm4_pre_precond_f_ret apply metis
  apply clarsimp using mp_alloc_stm4_pre_precond_f_tmout apply metis

apply(rule conjI)
  apply clarsimp
  apply(subgoal_tac "rf Va t") prefer 2 using mp_alloc_stm4_pre_precond_f_rf apply metis
  apply fast

apply(rule conjI)
  apply clarsimp
  apply(rule conjI)
    apply clarsimp 
    apply(subgoal_tac "max_sz (mem_pool_info x p) = max_sz (mem_pool_info Va p)")
      prefer 2 apply(subgoal_tac "max_sz (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) 
                  = max_sz (mem_pool_info Va p)")
      prefer 2 using mp_alloc_stm4_pre_maxsz apply metis
      apply(simp add:gvars_conf_stable_def gvars_conf_def)
    apply(subgoal_tac "lsizes (mp_alloc_stm4_pre_precond_f Va t p) t = lsizes Va t")
      prefer 2 using mp_alloc_stm4_pre_precond_f_lsz apply metis
    apply metis
  apply(subgoal_tac "n_levels (mem_pool_info x p) = n_levels (mem_pool_info Va p)")
    prefer 2 apply(subgoal_tac "n_levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) 
                = n_levels (mem_pool_info Va p)")
    prefer 2 using mp_alloc_stm4_inv_mif_nlvls apply metis
    apply(simp add:gvars_conf_stable_def gvars_conf_def)
  apply(rule conjI)
    apply(subgoal_tac "lsizes (mp_alloc_stm4_pre_precond_f Va t p) t = lsizes Va t")
      prefer 2 using mp_alloc_stm4_pre_precond_f_lsz apply metis
    apply metis
  apply(rule conjI)
    apply(subgoal_tac "alloc_l (mp_alloc_stm4_pre_precond_f Va t p) t = alloc_l Va t") 
      prefer 2 using mp_alloc_stm4_pre_precond_f_allocl apply metis
    apply metis
  apply(rule conjI)
    apply(rule subst[where t= "free_l (mp_alloc_stm4_pre_precond_f Va t p) t" and s=" free_l Va t"]) 
      using mp_alloc_stm4_pre_precond_f_freel apply metis 
    apply linarith
  apply(rule conjI)
    apply(subgoal_tac "alloc_l (mp_alloc_stm4_pre_precond_f Va t p) t = alloc_l Va t") 
      prefer 2 using mp_alloc_stm4_pre_precond_f_allocl apply metis
    apply(rule subst[where t= "free_l (mp_alloc_stm4_pre_precond_f Va t p) t" and s=" free_l Va t"]) 
      using mp_alloc_stm4_pre_precond_f_freel apply metis 
    apply linarith
  
  apply(rule disjI2)
  apply(rule subst[where s="alloc_l Va" and t="alloc_l (mp_alloc_stm4_pre_precond_f Va t p)"])
    using mp_alloc_stm4_pre_precond_f_allocl apply metis
  apply(rule subst[where s="lsizes Va" and t="lsizes (mp_alloc_stm4_pre_precond_f Va t p)"])
    using mp_alloc_stm4_pre_precond_f_lsz apply metis
  apply(rule conjI) apply linarith
  apply(rule conjI) apply blast
  apply(subgoal_tac "n_levels (mem_pool_info x p) = n_levels (mem_pool_info Va p)")
    prefer 2 apply(subgoal_tac "n_levels (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p) p) 
                = n_levels (mem_pool_info Va p)")
    prefer 2 using mp_alloc_stm4_inv_mif_nlvls apply metis
    apply(simp add:gvars_conf_stable_def gvars_conf_def)
  apply metis
   
apply(rule conjI)
  apply clarsimp 
  apply(subgoal_tac "alloc_l (mp_alloc_stm4_pre_precond_f Va t p) t = alloc_l Va t") 
    prefer 2 using mp_alloc_stm4_pre_precond_f_allocl apply metis
  apply arith

apply(rule conjI)
  apply clarsimp 
  apply(subgoal_tac "free_l (mp_alloc_stm4_pre_precond_f Va t p) t = free_l Va t") 
    prefer 2 using mp_alloc_stm4_pre_precond_f_freel apply metis
  apply arith

apply(rule conjI)
  apply clarsimp
  apply(subgoal_tac "blk Va t > 0") prefer 2
    apply(simp add:inv_def inv_mempool_info_def) 
  apply(subgoal_tac "blk (mp_alloc_stm4_pre_precond_f Va t p) t = blk Va t") 
    prefer 2 using mp_alloc_stm4_pre_precond_f_blk apply metis
  apply arith

apply(rule conjI)
  apply clarsimp
  apply(subgoal_tac "alloc_l (mp_alloc_stm4_pre_precond_f Va t p) t = alloc_l Va t") 
    prefer 2 using mp_alloc_stm4_pre_precond_f_allocl apply metis
  apply(subgoal_tac "from_l (mp_alloc_stm4_pre_precond_f Va t p) t = from_l Va t") 
    prefer 2 using mp_alloc_stm4_pre_precond_f_froml apply metis
  apply arith

apply clarsimp
apply(rule conjI)
  apply(subgoal_tac "alloc_l (mp_alloc_stm4_pre_precond_f Va t p) t = alloc_l Va t") 
    prefer 2 using mp_alloc_stm4_pre_precond_f_allocl apply metis
  apply(subgoal_tac "from_l (mp_alloc_stm4_pre_precond_f Va t p) t = from_l Va t") 
    prefer 2 using mp_alloc_stm4_pre_precond_f_froml apply metis
  apply arith

apply(rule conjI)
  apply(subgoal_tac "from_l (mp_alloc_stm4_pre_precond_f Va t p) t = from_l Va t") 
    prefer 2 using mp_alloc_stm4_pre_precond_f_froml apply metis
  apply(subgoal_tac "free_l (mp_alloc_stm4_pre_precond_f Va t p) t = free_l Va t") 
    prefer 2 using mp_alloc_stm4_pre_precond_f_freel apply metis
  apply arith

apply(rule conjI)
  using mp_alloc_stm4_whlpst_in_post_h1 apply blast

apply(rule conjI)
  using mp_alloc_stm4_whlpst_in_post_h2 apply blast

apply(rule conjI)
  using mp_alloc_stm4_whlpst_in_post_h3 apply blast

  using mp_alloc_stm4_whlpst_in_post_h4 apply blast
done


lemma "thd_state (mp_alloc_stm4_pre_precond_f Va t p) = thd_state Va"
  by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma "thd_state (mp_alloc_stm4_pre_precond_f Va t p) = thd_state Va"
  by(simp add:mp_alloc_stm4_pre_precond_f_def)

lemma "\<forall>p\<in>mem_pools Va. wait_q (mem_pool_info Va p) = wait_q (mem_pool_info (mp_alloc_stm4_pre_precond_f Va t p1) p)"
  apply clarify
  apply(simp add:mp_alloc_stm4_pre_precond_f_def)
  apply(simp add: set_bit_def)
done

term "mp_alloc_precond2_1_1_loopinv_0 t p sz timeout"
term "mp_alloc_precond2_1_1_loopinv_1 t p sz timeout"

lemma mp_alloc_stm4_lm1_1:
  "Va \<in> mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<Longrightarrow>
  \<Gamma> \<turnstile>\<^sub>I Some (\<acute>bn := \<acute>bn (t := block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>from_l t))));;    
      \<acute>mem_pool_info := set_bit_divide \<acute>mem_pool_info p (nat (\<acute>from_l t)) (\<acute>bn t);;
      \<acute>mem_pool_info := set_bit_allocating \<acute>mem_pool_info p (nat (\<acute>from_l t + 1)) (4 * \<acute>bn t);;
      \<acute>allocating_node := \<acute>allocating_node (t := Some \<lparr>pool = p, level = nat (\<acute>from_l t + 1), 
            block = 4 * \<acute>bn t, data = \<acute>blk t \<rparr>);;
      FOR \<acute>i := \<acute>i (t := Suc 0); 
          \<acute>i t < 4; 
          \<acute>i := \<acute>i (t := Suc (\<acute>i t)) DO
        \<acute>lbn := \<acute>lbn (t := 4 * \<acute>bn t + \<acute>i t);;
        \<acute>lsz := \<acute>lsz (t := (\<acute>lsizes t) ! (nat (\<acute>from_l t + 1)));;
        \<acute>block2 := \<acute>block2(t := \<acute>lsz t * \<acute>i t + \<acute>blk t);;
        \<acute>mem_pool_info := set_bit_free \<acute>mem_pool_info p (nat (\<acute>from_l t + 1)) (\<acute>lbn t);;

        IF block_fits (\<acute>mem_pool_info p) (\<acute>block2 t) (\<acute>lsz t) THEN
          \<acute>mem_pool_info := \<acute>mem_pool_info (p := 
                  append_free_list (\<acute>mem_pool_info p) (nat (\<acute>from_l t + 1)) (\<acute>block2 t) )
        FI
      ROF) sat\<^sub>p [{Va}, {(s, t). s = t}, UNIV, 
        \<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1_1_loopinv_1 t p sz timeout]"
  (*apply simp*)
  apply(rule Seq[where mid="{mp_alloc_stm4_pre_precond4 
                            (mp_alloc_stm4_pre_precond3 
                            (mp_alloc_stm4_pre_precond2 
                            (mp_alloc_stm4_pre_precond1 Va t p) t p) t p) t p}"])
  apply(rule Seq[where mid="{mp_alloc_stm4_pre_precond3 
                            (mp_alloc_stm4_pre_precond2 
                            (mp_alloc_stm4_pre_precond1 Va t p) t p) t p}"])
  apply(rule Seq[where mid="{mp_alloc_stm4_pre_precond2 
                            (mp_alloc_stm4_pre_precond1 Va t p) t p}"])
  apply(rule Seq[where mid="{mp_alloc_stm4_pre_precond1 Va t p}"])
  
  apply(rule Basic) (* \<acute>bn := \<acute>bn (t := block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>from_l t))));; *)
    apply simp apply simp apply(simp add:stable_def) apply(simp add:stable_def)

  apply(rule Basic) (* \<acute>mem_pool_info := set_bit_divide \<acute>mem_pool_info p (nat (\<acute>from_l t)) (\<acute>bn t);; *)
    apply simp apply simp apply(simp add:stable_def) apply(simp add:stable_def)
  
  apply(rule Basic) (* \<acute>mem_pool_info := set_bit_allocating \<acute>mem_pool_info p (nat (\<acute>from_l t + 1)) (4 * \<acute>bn t);; *)
    apply simp apply simp apply(simp add:stable_def) apply(simp add:stable_def)

  apply(rule Basic) (* \<acute>allocating_node := \<acute>allocating_node (t := Some \<lparr>pool = p, level = nat (\<acute>from_l t + 1), 
                      block = 4 * \<acute>bn t, data = \<acute>blk t \<rparr>);; *)
    apply simp apply simp apply(simp add:stable_def) apply(simp add:stable_def)

  apply(rule Seq[where mid="{mp_alloc_stm4_pre_precond_f Va t p}"])
  apply(rule Basic) (* \<acute>i := \<acute>i (t := 1);  *)
    apply(simp add:mp_alloc_stm4_pre_precond_f_def) apply simp apply(simp add:stable_def) apply(simp add:stable_def)

  apply(rule Conseq[where pre="{mp_alloc_stm4_pre_precond_f Va t p}" 
                      and pre'="mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p"
                      and rely="{(s, t).s = t}" and rely'="{(s, t).s = t}" and guar=UNIV and guar'=UNIV
                      (* and post="\<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1_1_loopinv_1 t p sz timeout"*)
                      and post'="mp_alloc_stm4_loopinv (mp_alloc_stm4_pre_precond_f Va t p) t p \<inter> \<lbrace>\<acute>i t \<ge> 4\<rbrace>"])
    using mp_alloc_stm4_pre_precond_f_in_mp_alloc_stm4_loopinv apply auto[1] 
    apply simp apply simp using mp_alloc_stm4_whlpst_in_post[of Va t p timeout sz] apply argo
    using mp_alloc_stm4_while[of Va t p timeout sz] apply fastforce
done

term "mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>"
term "mp_alloc_precond2_1_1_loopinv_1 t p sz timeout"
term "\<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1_1_loopinv_1 t p sz timeout"

lemma mp_alloc_stm4_lm1:
  "mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va} = {Va} \<Longrightarrow>
   \<Gamma> \<turnstile>\<^sub>I Some (\<acute>bn := \<acute>bn(t := block_num (\<acute>mem_pool_info p) (\<acute>blk t) (\<acute>lsizes t ! nat (\<acute>from_l t)));;
       \<acute>mem_pool_info := set_bit_divide \<acute>mem_pool_info p (nat (\<acute>from_l t)) (\<acute>bn t);;
       \<acute>mem_pool_info := set_bit_allocating \<acute>mem_pool_info p (nat (\<acute>from_l t + 1)) (4 * \<acute>bn t);;
       \<acute>allocating_node := \<acute>allocating_node(t \<mapsto> \<lparr>pool = p, level = nat (\<acute>from_l t + 1), block = 4 * \<acute>bn t, data = \<acute>blk t\<rparr>);;
       (\<acute>i := \<acute>i(t := Suc NULL);;
        WHILE \<acute>i t < 4 
        DO \<acute>lbn := \<acute>lbn(t := 4 * \<acute>bn t + \<acute>i t);; \<acute>lsz := \<acute>lsz(t := \<acute>lsizes t ! nat (\<acute>from_l t + 1));;
           \<acute>block2 := \<acute>block2(t := \<acute>lsz t * \<acute>i t + \<acute>blk t);;
           \<acute>mem_pool_info := set_bit_free \<acute>mem_pool_info p (nat (\<acute>from_l t + 1)) (\<acute>lbn t);;
           IF block_fits (\<acute>mem_pool_info p) (\<acute>block2 t)
               (\<acute>lsz t) THEN \<acute>mem_pool_info := \<acute>mem_pool_info
                             (p := append_free_list (\<acute>mem_pool_info p) (nat (\<acute>from_l t + 1)) (\<acute>block2 t)) FI;;
           \<acute>i := \<acute>i(t := Suc (\<acute>i t)) 
        OD)) sat\<^sub>p [mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va}, 
                    {(s, t). s = t}, UNIV, 
                  \<lbrace>\<acute>(Pair Va) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1_1_loopinv_1 t p sz timeout]"
  apply(rule subst[where t="mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va}" and s="{Va}"])
  apply metis
  apply(subgoal_tac "Va \<in> mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>")
    prefer 2 apply auto[1]
  using mp_alloc_stm4_lm1_1 apply meson
done

term "mp_alloc_precond2_1_1_loopinv t p sz timeout"
term "mp_alloc_precond2_1_2 t p sz timeout"

lemma mp_alloc_stm4_lm:
  "\<Gamma> \<turnstile>\<^sub>I Some (WHILE \<acute>from_l t < \<acute>alloc_l t DO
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
      
      END);;
      (t \<^enum> \<acute>from_l := \<acute>from_l(t := \<acute>from_l t + 1))
    OD) sat\<^sub>p [mp_alloc_precond2_1_1_loopinv t p sz timeout, Mem_pool_alloc_rely t, Mem_pool_alloc_guar t, 
              mp_alloc_precond2_1_2 t p sz timeout]"
  apply(rule While)
    using mp_alloc_precond2_1_1_loopinv_stb apply simp
    apply(rule Int_greatest) apply(rule Int_greatest) apply(rule Int_greatest)
    apply(rule Int_greatest) apply(rule Int_greatest) apply(rule Int_greatest)
    apply(rule Int_greatest) apply(rule Int_greatest)
    apply auto[1] apply auto[1] apply auto[1] apply auto[1] apply auto[1] 
    apply auto[1] apply auto[1] apply auto[1] apply clarify apply auto[1] apply auto[1] 
    apply(rule subst[where t="\<lbrace>\<acute>from_l t \<le> \<acute>alloc_l t \<and> \<acute>allocating_node t =
     Some \<lparr>pool = p, level = nat (\<acute>from_l t), block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) (\<acute>lsizes t ! nat (\<acute>from_l t)),
             data = \<acute>blk t\<rparr>\<rbrace>" and s="\<lbrace>\<acute>from_l t \<le> \<acute>alloc_l t\<rbrace> \<inter> \<lbrace>\<acute>allocating_node t =
     Some \<lparr>pool = p, level = nat (\<acute>from_l t), block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) (\<acute>lsizes t ! nat (\<acute>from_l t)),
             data = \<acute>blk t\<rparr>\<rbrace>"]) apply auto[1]
    
    using mp_alloc_precond2_1_2_stb apply simp
    
    apply(rule Seq[where mid="mp_alloc_precond2_1_1_loopinv_1 t p sz timeout"])

    apply(unfold stm_def)[1]
    apply(rule Await)
      using mp_alloc_precond2_1_1_loopinv_0_stb apply auto[1]
      using mp_alloc_precond2_1_1_loopinv_1_stb apply simp
      apply clarify 
      apply(rule Await)
        using stable_id2 apply fast using stable_id2 apply fast
        apply clarify 
        apply(case_tac "V = Va") prefer 2 apply simp using Emptyprecond apply auto[1] 
        apply simp
        apply(case_tac "mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va} = {}")
          using Emptyprecond[of _ "{(s, t). s = t}" UNIV ] apply auto[1]
          apply(subgoal_tac "mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {Va} = {Va}") 
            prefer 2 using int1_eq[where P="mp_alloc_precond2_1_1_loopinv_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>"] apply meson
        using mp_alloc_stm4_lm1[of t p timeout sz] apply auto[1]

    (* (t \<^enum> \<acute>from_l := \<acute>from_l(t := \<acute>from_l t + 1)) *)
    apply(unfold stm_def)
    apply(rule Await)
      using mp_alloc_precond2_1_1_loopinv_1_stb apply simp
      using mp_alloc_precond2_1_1_loopinv_stb apply auto[1]
      apply clarify
      apply(rule Basic)
        apply(case_tac "mp_alloc_precond2_1_1_loopinv_1 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
          apply auto[1] 
          apply(subgoal_tac "mp_alloc_precond2_1_1_loopinv_1 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {V}") 
            prefer 2 using int1_eq[where P="mp_alloc_precond2_1_1_loopinv_1 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>"] apply meson
          apply simp
          apply(rule conjI) apply(simp add:Mem_pool_alloc_guar_def) apply(rule disjI1)
          apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
          apply(rule conjI) apply(subgoal_tac "(V,V\<lparr>from_l := (from_l V)(t := from_l V t + 1)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
            apply(simp add:lvars_nochange_def)
          apply(rule conjI) apply(subgoal_tac "(V,V\<lparr>from_l := (from_l V)(t := from_l V t + 1)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
          apply(rule conjI) apply auto[1]
          apply(rule conjI) apply (metis less_minus_one_simps(1))
          apply(rule conjI) apply smt
            apply (metis (no_types, hide_lams) Mem_block.simps(2) Mem_block.simps(3) Mem_block.simps(4) option.sel)

        apply simp using stable_id2 apply blast using stable_id2 apply blast

  apply(simp add:Mem_pool_alloc_guar_def)
done

subsection\<open>stm5\<close>

lemma mp_alloc_stm5_lm_1_inv_mempool_info: 
"free_l V t \<le> alloc_l V t \<Longrightarrow>
  alloc_l V t < int (n_levels (mem_pool_info V p)) \<Longrightarrow>
  p \<in> mem_pools V \<Longrightarrow>
  inv_mempool_info V \<Longrightarrow>
  \<not> free_l V t < OK \<Longrightarrow>
  NULL < blk V t \<Longrightarrow>
  inv_mempool_info
   (V\<lparr>mem_pool_info := (mem_pool_info V)
        (p := mem_pool_info V p
           \<lparr>levels := levels (mem_pool_info V p)
              [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                 \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                    [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>),
        allocating_node := (allocating_node V)(t := None)\<rparr>)"
apply(simp add:inv_mempool_info_def)
apply(rule conjI) apply metis
apply(rule conjI) apply metis
apply(rule conjI) apply metis
apply(rule conjI) apply metis
apply clarify apply(rename_tac ii) apply(subgoal_tac "length (bits (levels (mem_pool_info V p)
                   [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                      \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                         [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>] !
                   ii))=length (bits (levels (mem_pool_info V p) ! ii))")
  prefer 2 apply(case_tac "ii = nat (alloc_l V t)") apply force apply force
apply metis
done


lemma mp_alloc_stm5_lm_1_inv_bitmap_h1:
"allocating_node V t =
    Some \<lparr>pool = p, level = nat (alloc_l V t), block = (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t), data = blk V t\<rparr> \<Longrightarrow>
    \<forall>t n. allocating_node V t = Some n \<longrightarrow> get_bit_s V (pool n) (level n) (block n) = ALLOCATING \<Longrightarrow>
    get_bit_s V p (nat (alloc_l V t)) ((blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)) = ALLOCATING"
by fastforce


lemma mp_alloc_stm5_lm_1_inv_bitmap_freelist:
"allocating_node V t =
  Some \<lparr>pool = p, level = nat (alloc_l V t), block = (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t), data = blk V t\<rparr> \<Longrightarrow>
  alloc_l V t < int (n_levels (mem_pool_info V p)) \<Longrightarrow>
  p \<in> mem_pools V \<Longrightarrow>
  inv_mempool_info V \<and> inv_aux_vars V \<and> inv_bitmap_freelist V \<Longrightarrow>
  inv_bitmap_freelist
   (V\<lparr>mem_pool_info := (mem_pool_info V)
        (p := mem_pool_info V p
           \<lparr>levels := levels (mem_pool_info V p)
              [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                 \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                    [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>),
        allocating_node := (allocating_node V)(t := None)\<rparr>)"
apply(rule subst[where s="inv_bitmap_freelist
   (V\<lparr>mem_pool_info := (mem_pool_info V)
        (p := mem_pool_info V p
           \<lparr>levels := levels (mem_pool_info V p)
              [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                 \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                    [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>)\<rparr>)"])
  apply(simp add:inv_bitmap_freelist_def)
apply(rule subst[where s="inv_bitmap_freelist (set_bit_s V p (nat (alloc_l V t)) 
    ((blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)) ALLOCATED)"])
  apply(unfold set_bit_s_def set_bit_def)[1] apply blast
apply(subgoal_tac "get_bit_s V p (nat (alloc_l V t)) 
                    ((blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)) = ALLOCATING") prefer 2
  apply(subgoal_tac "\<forall>t n. allocating_node V t = Some n \<longrightarrow> get_bit_s V (pool n) (level n) (block n) = ALLOCATING") prefer 2
    apply(simp add:inv_aux_vars_def Let_def)
  using mp_alloc_stm5_lm_1_inv_bitmap_h1 apply blast

using inv_bitmap_freelist_presv_setbit_notfree[of p V ALLOCATED "nat (alloc_l V t)" 
    "(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)"]
  apply fastforce
done


lemma mp_alloc_stm5_lm_1_inv_bitmap:
"allocating_node V t =
  Some \<lparr>pool = p, level = nat (alloc_l V t), block = (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t), data = blk V t\<rparr> \<Longrightarrow>
  p \<in> mem_pools V \<Longrightarrow>
  inv_bitmap V \<and> inv_aux_vars V \<Longrightarrow>
  inv_bitmap
   (V\<lparr>mem_pool_info := (mem_pool_info V)
        (p := mem_pool_info V p
           \<lparr>levels := levels (mem_pool_info V p)
              [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                 \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                    [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>),
        allocating_node := (allocating_node V)(t := None)\<rparr>)"
apply(rule subst[where s="inv_bitmap
   (V\<lparr>mem_pool_info := (mem_pool_info V)
        (p := mem_pool_info V p
           \<lparr>levels := levels (mem_pool_info V p)
              [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                 \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                    [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>)\<rparr>)"])
  apply(simp add:inv_bitmap_def)

apply(rule subst[where s="inv_bitmap (set_bit_s V p (nat (alloc_l V t)) 
    ((blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)) ALLOCATED)"])
  apply(unfold set_bit_s_def set_bit_def)[1] apply blast

apply(subgoal_tac "get_bit_s V p (nat (alloc_l V t)) 
                    ((blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)) = ALLOCATING") prefer 2
  apply(subgoal_tac "\<forall>t n. allocating_node V t = Some n \<longrightarrow> get_bit_s V (pool n) (level n) (block n) = ALLOCATING") prefer 2
    apply(simp add:inv_aux_vars_def Let_def)
  using mp_alloc_stm5_lm_1_inv_bitmap_h1 apply blast

using inv_bitmap_presv_setbit[of V p "nat (alloc_l V t)" "(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)"
        ALLOCATED "set_bit_s V p (nat (alloc_l V t)) ((blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)) ALLOCATED"]
apply blast
done

lemma mp_alloc_stm5_lm_1_inv_aux_vars:
"(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) < n_max (mem_pool_info V p) * 4 ^ nat (alloc_l V t) \<Longrightarrow>
    blk V t =
    buf (mem_pool_info V p) +
    (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) * (max_sz (mem_pool_info V p) div 4 ^ nat (alloc_l V t)) \<Longrightarrow>
  0 < blk V t \<Longrightarrow>
  allocating_node V t =
  Some \<lparr>pool = p, level = nat (alloc_l V t), block = (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t), 
          data = blk V t\<rparr> \<Longrightarrow>
  alloc_l V t < int (n_levels (mem_pool_info V p)) \<Longrightarrow>
  p \<in> mem_pools V \<Longrightarrow>
  inv_mempool_info V \<and> inv_aux_vars V \<Longrightarrow>
  \<forall>ii<length (lsizes V t). lsizes V t ! ii = ALIGN4 (max_sz (mem_pool_info V p)) div 4 ^ ii \<Longrightarrow>
  inv_aux_vars
   (V\<lparr>mem_pool_info := (mem_pool_info V)
        (p := mem_pool_info V p
           \<lparr>levels := levels (mem_pool_info V p)
              [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                 \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                    [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>),
        allocating_node := (allocating_node V)(t := None)\<rparr>)"
apply(unfold inv_aux_vars_def)
apply(subgoal_tac "get_bit_s V p (nat (alloc_l V t)) 
                    ((blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)) = ALLOCATING") prefer 2
  using mp_alloc_stm5_lm_1_inv_bitmap_h1 apply presburger

apply(subgoal_tac "mem_block_addr_valid V (\<lparr>pool = p, level = nat (alloc_l V t), 
                    block = (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t), data = blk V t\<rparr>)") prefer 2
  apply(simp add:mem_block_addr_valid_def)

apply(rule conjI) (* \<forall>t n. freeing_node s t = Some n \<longrightarrow> get_bit (mem_pool_info s) (pool n) (level n) (block n) = FREEING *)
apply clarify
apply(subgoal_tac "freeing_node V ta = Some n") prefer 2 apply force

apply(subgoal_tac "\<not>(pool n = p \<and> level n = nat (alloc_l V t) 
        \<and> block n = (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t))")
 prefer 2 apply metis
apply(subgoal_tac "get_bit_s V (pool n) (level n) (block n) = FREEING") prefer 2 apply presburger
apply(subgoal_tac "get_bit_s V (pool n) (level n) (block n) = get_bit_s
             (V\<lparr>mem_pool_info := (mem_pool_info V)
                  (p := mem_pool_info V p
                     \<lparr>levels := levels (mem_pool_info V p)
                        [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                           \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                              [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>),
                  allocating_node := (allocating_node V)(t := None)\<rparr>) (pool n) (level n) (block n)") prefer 2 
  apply(case_tac "pool n \<noteq> p") apply force
  apply(case_tac "level n \<noteq> nat (alloc_l V t)") apply force
  apply(case_tac "block n \<noteq> (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)") 
    apply(case_tac "level n \<ge> length (levels (mem_pool_info V (pool n)))") apply fastforce
  apply force  apply blast
apply argo

apply(rule conjI) (* \<forall>n. get_bit (mem_pool_info s) (pool n) (level n) (block n) = FREEING \<and> mem_block_addr_valid s n 
                \<longrightarrow> (\<exists>t. freeing_node s t = Some n) *)
apply clarify
apply(subgoal_tac "\<exists>ta. freeing_node V ta = Some n") prefer 2
  apply(subgoal_tac "get_bit_s V (pool n) (level n) (block n) = FREEING") prefer 2 
    apply(case_tac "pool n \<noteq> p") apply force
    apply(case_tac "level n \<noteq> nat (alloc_l V t)") apply force
    apply(case_tac "block n \<noteq> (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)") 
      apply(case_tac "level n \<ge> length (levels (mem_pool_info V (pool n)))") 
      apply fastforce apply force 
    apply(case_tac "level n \<ge> length (levels (mem_pool_info V (pool n)))") 
      apply fastforce 
      apply(case_tac "block n \<ge> length (bits (levels (mem_pool_info V p) ! nat (alloc_l V t)))") 
        apply fastforce apply fastforce
  apply(subgoal_tac "mem_block_addr_valid V n") prefer 2
    apply(simp add:mem_block_addr_valid_def)
  apply blast
apply force

apply(rule conjI) (* \<forall>t n. allocating_node s t = Some n \<longrightarrow> 
                    get_bit (mem_pool_info s) (pool n) (level n) (block n) = ALLOCATING*)
apply clarify
apply(subgoal_tac "t \<noteq> ta") prefer 2 apply fastforce
apply(subgoal_tac "allocating_node V ta = Some n") prefer 2 apply force

apply(subgoal_tac "\<not>(pool n = p \<and> level n = nat (alloc_l V t) 
        \<and> block n = (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t))")
 prefer 2 apply (metis Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3))
apply(subgoal_tac "get_bit_s V (pool n) (level n) (block n) = ALLOCATING") prefer 2 apply presburger
apply(subgoal_tac "get_bit_s V (pool n) (level n) (block n) = get_bit_s
             (V\<lparr>mem_pool_info := (mem_pool_info V)
                  (p := mem_pool_info V p
                     \<lparr>levels := levels (mem_pool_info V p)
                        [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                           \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                              [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>),
                  allocating_node := (allocating_node V)(t := None)\<rparr>) (pool n) (level n) (block n)") prefer 2 
  apply(case_tac "pool n \<noteq> p") apply force
  apply(case_tac "level n \<noteq> nat (alloc_l V t)") apply force
  apply(case_tac "block n \<noteq> (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)") 
    apply(case_tac "level n \<ge> length (levels (mem_pool_info V (pool n)))") apply fastforce
  apply force  apply blast
apply argo

apply(rule conjI) (* \<forall>n. get_bit (mem_pool_info s) (pool n) (level n) (block n) = ALLOCATING \<and> mem_block_addr_valid s n 
                \<longrightarrow> (\<exists>t. allocating_node s t = Some n) *)
apply clarify
apply(subgoal_tac "nat (alloc_l V t) < length (levels (mem_pool_info V p))") prefer 2 
  apply(simp add:inv_mempool_info_def Let_def)
  apply (metis int_nat_eq of_nat_0_less_iff of_nat_less_imp_less) 
apply(subgoal_tac "(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) 
                    < length (bits (levels (mem_pool_info V p) ! nat (alloc_l V t)))") prefer 2
  apply(simp add:inv_mempool_info_def Let_def)
apply(subgoal_tac "\<not>(pool n = p \<and> level n = nat (alloc_l V t) 
        \<and> block n = (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t))")
  prefer 2 
  apply(case_tac "pool n \<noteq> p") apply fastforce
  apply(case_tac "level n \<noteq> nat (alloc_l V t)") apply fastforce
  apply(case_tac "block n \<noteq> (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)") apply fastforce
  apply simp

apply(subgoal_tac "\<exists>ta. ta \<noteq> t \<and> allocating_node V ta = Some n") prefer 2
  apply(subgoal_tac "get_bit_s V (pool n) (level n) (block n) = ALLOCATING") prefer 2 
    apply(case_tac "pool n \<noteq> p") apply force
    apply(case_tac "level n \<noteq> nat (alloc_l V t)") apply force
    apply(case_tac "block n \<noteq> (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)") 
      apply(case_tac "level n \<ge> length (levels (mem_pool_info V (pool n)))") 
      apply fastforce apply force 
    apply(case_tac "level n \<ge> length (levels (mem_pool_info V (pool n)))") 
      apply fastforce 
      apply(case_tac "block n \<ge> length (bits (levels (mem_pool_info V p) ! nat (alloc_l V t)))") 
        apply fastforce apply fastforce
  apply(subgoal_tac "mem_block_addr_valid V n") prefer 2
    apply(simp add:mem_block_addr_valid_def)
  apply (metis Mem_block.select_convs(1) Mem_block.select_convs(2) Mem_block.select_convs(3) option.sel)
  
apply auto[1]

apply(rule conjI) (* \<forall>t1 t2 n1 n2. t1 \<noteq> t2 \<and> freeing_node s t1 = Some n1 \<and> freeing_node s t2 = Some n2 
                        \<longrightarrow> \<not>(pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2) *)
apply clarify
apply auto[1]

apply(rule conjI) (* \<forall>t1 t2 n1 n2. t1 \<noteq> t2 \<and> allocating_node s t1 = Some n1 \<and> allocating_node s t2 = Some n2 
                        \<longrightarrow> \<not>(pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2) *)
apply clarify
apply(subgoal_tac "allocating_node V t1 = Some n1") prefer 2 
  apply(case_tac "t = t1") apply force apply force
apply(subgoal_tac "allocating_node V t2 = Some n1") prefer 2 
  apply(case_tac "t = t2") apply force apply force
apply metis

(* \<forall>t1 t2 n1 n2. allocating_node s t1 = Some n1 \<and> freeing_node s t2 = Some n2 
                        \<longrightarrow> \<not>(pool n1 = pool n2 \<and> level n1 = level n2 \<and> block n1 = block n2) *)
apply clarify
apply(subgoal_tac "allocating_node V t1 = Some n1") prefer 2 
  apply(case_tac "t = t1") apply force apply force
apply(subgoal_tac "freeing_node V t2 = Some n1") prefer 2 apply force
apply metis
done

lemma mp_alloc_stm5_lm_1_inv_bitmap0:
"p \<in> mem_pools V \<Longrightarrow>
    inv_mempool_info V \<and> inv_bitmap0 V  \<Longrightarrow>
    inv_bitmap0
     (V\<lparr>mem_pool_info := (mem_pool_info V)
          (p := mem_pool_info V p
             \<lparr>levels := levels (mem_pool_info V p)
                [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                   \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                      [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>),
          allocating_node := (allocating_node V)(t := None)\<rparr>)"
apply(simp add:inv_bitmap0_def Let_def)
apply clarsimp
apply(subgoal_tac "length (levels (mem_pool_info V p)) > 0") prefer 2 
  apply(simp add:inv_mempool_info_def Let_def) apply fastforce

apply(case_tac "nat (alloc_l V t) = 0")
  apply(case_tac "i = (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)")
    apply fastforce  apply force
by fastforce

lemma mp_alloc_stm5_lm_1_inv_bitmapn:
"p \<in> mem_pools V \<Longrightarrow>
  inv_mempool_info V \<and> inv_bitmapn V  \<Longrightarrow>
  inv_bitmapn
   (V\<lparr>mem_pool_info := (mem_pool_info V)
        (p := mem_pool_info V p
           \<lparr>levels := levels (mem_pool_info V p)
              [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                 \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                    [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>),
        allocating_node := (allocating_node V)(t := None)\<rparr>)"
apply(simp add:inv_bitmapn_def Let_def)
apply clarsimp
apply(subgoal_tac "length (levels (mem_pool_info V p)) > 0") prefer 2 
  apply(simp add:inv_mempool_info_def Let_def) apply fastforce

apply(case_tac "nat (alloc_l V t) = length (levels (mem_pool_info V p)) - Suc 0")
  apply(case_tac "i = (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t)")
    apply fastforce  apply force
by fastforce

lemma mp_alloc_stm5_lm_1_inv_bitmap_not4free:
"(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) < n_max (mem_pool_info V p) * 4 ^ nat (alloc_l V t) \<Longrightarrow>
  alloc_l V t < int (n_levels (mem_pool_info V p)) \<Longrightarrow>
  p \<in> mem_pools V \<Longrightarrow>
  inv_mempool_info V \<and> inv_bitmap_not4free V \<Longrightarrow>
  inv_bitmap_not4free
   (V\<lparr>mem_pool_info := (mem_pool_info V)
        (p := mem_pool_info V p
           \<lparr>levels := levels (mem_pool_info V p)
              [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                 \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                    [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>),
        allocating_node := (allocating_node V)(t := None)\<rparr>)"
apply(subgoal_tac "length (levels (mem_pool_info V p)) > 0") prefer 2 
  apply(simp add:inv_mempool_info_def Let_def) apply fastforce
apply(subgoal_tac "nat (alloc_l V t) < length (levels (mem_pool_info V p))") prefer 2 
  apply(simp add:inv_mempool_info_def Let_def)
  apply (metis int_nat_eq of_nat_0_less_iff of_nat_less_imp_less) 

apply(simp add:inv_bitmap_not4free_def partner_bits_def Let_def)
apply clarsimp

apply(subgoal_tac "(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) 
                    < length (bits (levels (mem_pool_info V p) ! nat (alloc_l V t)))") prefer 2
  apply(simp add:inv_mempool_info_def Let_def)

apply(case_tac "nat (alloc_l V t) < length (levels (mem_pool_info V p))")
  apply(case_tac "i = nat (alloc_l V t)")
    apply(case_tac "(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) = j div 4 * 4")
    apply fastforce 
    apply(case_tac "(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) = Suc (j div 4 * 4)")
    apply fastforce
    apply(case_tac "(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) = Suc (Suc (j div 4 * 4))")
    apply fastforce
    apply(case_tac "(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) = j div 4 * 4 + 3")
    apply fastforce 
    apply fastforce
  apply force
by blast

lemma mp_alloc_stm5_lm_1_inv:
  "(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) < n_max (mem_pool_info V p) * 4 ^ nat (alloc_l V t) \<Longrightarrow>
    blk V t = buf (mem_pool_info V p) + (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) *
        (max_sz (mem_pool_info V p) div 4 ^ nat (alloc_l V t)) \<Longrightarrow>
    allocating_node V t =
    Some \<lparr>pool = p, level = nat (alloc_l V t), block = (blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t),
            data = blk V t\<rparr> \<Longrightarrow>
    free_l V t \<le> alloc_l V t \<Longrightarrow>
    alloc_l V t < int (n_levels (mem_pool_info V p)) \<Longrightarrow>
    length (lsizes V t) \<le> n_levels (mem_pool_info V p) \<Longrightarrow>
    p \<in> mem_pools V \<Longrightarrow>
    inv V \<Longrightarrow>
    \<forall>ii<length (lsizes V t). lsizes V t ! ii = ALIGN4 (max_sz (mem_pool_info V p)) div 4 ^ ii \<Longrightarrow>
    \<not> free_l V t < OK \<Longrightarrow>
    NULL < blk V t \<Longrightarrow>
    \<forall>ii\<le>nat (alloc_l V t). sz \<le> lsizes V t ! ii \<Longrightarrow>
    alloc_l V t = int (length (lsizes V t)) - 1 \<and> length (lsizes V t) = n_levels (mem_pool_info V p) \<or>
    alloc_l V t = int (length (lsizes V t)) - 2 \<and> lsizes V t ! nat (int (length (lsizes V t)) - 1) < sz \<Longrightarrow>
    inv (V\<lparr>mem_pool_info := (mem_pool_info V)
          (p := mem_pool_info V p
             \<lparr>levels := levels (mem_pool_info V p)
                [nat (alloc_l V t) := (levels (mem_pool_info V p) ! nat (alloc_l V t))
                   \<lparr>bits := bits (levels (mem_pool_info V p) ! nat (alloc_l V t))
                      [(blk V t - buf (mem_pool_info V p)) div lsizes V t ! nat (alloc_l V t) := ALLOCATED]\<rparr>]\<rparr>),
          allocating_node := (allocating_node V)(t := None)\<rparr>)"
  apply(simp add:inv_def)
  apply(rule conjI) apply(simp add:inv_cur_def)
  apply(rule conjI) apply(simp add:inv_thd_waitq_def)
    apply(rule conjI) apply metis apply metis
  apply(rule conjI) using mp_alloc_stm5_lm_1_inv_mempool_info apply blast
  apply(rule conjI) using mp_alloc_stm5_lm_1_inv_bitmap_freelist apply blast
  apply(rule conjI) using mp_alloc_stm5_lm_1_inv_bitmap apply blast
  apply(rule conjI) using mp_alloc_stm5_lm_1_inv_aux_vars apply blast
  apply(rule conjI) using mp_alloc_stm5_lm_1_inv_bitmap0 apply blast
  apply(rule conjI) using mp_alloc_stm5_lm_1_inv_bitmapn apply blast
                    using mp_alloc_stm5_lm_1_inv_bitmap_not4free apply blast
done

term "mp_alloc_precond2_1_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>"

lemma mp_alloc_stm5_lm_1:
  "mp_alloc_precond2_1_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<noteq> {} \<Longrightarrow>
   \<Gamma> \<turnstile>\<^sub>I Some (\<acute>mem_pool_info :=
      set_bit_alloc \<acute>mem_pool_info p (nat (\<acute>alloc_l t)) (block_num (\<acute>mem_pool_info p) (\<acute>blk t) (\<acute>lsizes t ! nat (\<acute>alloc_l t)));;
      \<acute>allocating_node := \<acute>allocating_node (t := None) )
   sat\<^sub>p [mp_alloc_precond2_1_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V}, 
        {(s, t). s = t}, UNIV,\<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter> mp_alloc_precond2_1_3 t p sz timeout]"
  apply(subgoal_tac "mp_alloc_precond2_1_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V}={V}") 
  prefer 2 using int1_eq[where P="mp_alloc_precond2_1_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace>"] apply meson

  apply simp

  apply(rule Seq[where mid="{V\<lparr>mem_pool_info := set_bit_alloc (mem_pool_info V) p (nat (alloc_l V t)) 
        (block_num ((mem_pool_info V) p) (blk V t) (lsizes V t ! nat (alloc_l V t)))\<rparr>}"])

  apply(rule Basic) (* \<acute>mem_pool_info := set_bit_alloc \<acute>mem_pool_info p (nat (\<acute>alloc_l t)) 
                                  (block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>alloc_l t))));; *)
    apply simp apply simp apply(simp add:stable_def) apply(simp add:stable_def)

  apply(rule Basic) (* \<acute>allocating_node := \<acute>allocating_node (t := None) *)
    apply clarsimp apply(simp add: set_bit_def block_num_def)
    apply(rule conjI) (* \<in> Mem_pool_alloc_guar t *)
      apply(simp add:Mem_pool_alloc_guar_def) apply(rule disjI1)
      apply(rule conjI) 
        apply(simp add:gvars_conf_stable_def gvars_conf_def) apply clarsimp 
        apply(case_tac "i = nat (alloc_l V t)") apply(case_tac "i < length (levels (mem_pool_info V p))") 
          apply auto[1] apply auto[1] apply auto[1]
      apply(rule conjI) using mp_alloc_stm5_lm_1_inv apply clarsimp 
        apply(simp add:lvars_nochange_def)
    apply(rule conjI) using mp_alloc_stm5_lm_1_inv apply clarsimp
      apply(case_tac "alloc_l V t = int (length (lsizes V t)) - 1 \<and> length (lsizes V t) = n_levels (mem_pool_info V p)")
         apply simp apply simp

    apply simp apply(simp add:stable_def) using stable_id2 apply metis
done

lemma mp_alloc_stm5_lm: 
  "\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> \<acute>mem_pool_info := set_bit_alloc \<acute>mem_pool_info p (nat (\<acute>alloc_l t)) 
                            (block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>alloc_l t))));;
           \<acute>allocating_node := \<acute>allocating_node (t := None)
      ) sat\<^sub>p [mp_alloc_precond2_1_2 t p sz timeout, Mem_pool_alloc_rely t, Mem_pool_alloc_guar t, 
              mp_alloc_precond2_1_3 t p sz timeout]"
  apply(simp add:stm_def)
  apply(rule Await)
    using mp_alloc_precond2_1_2_stb apply auto[1]
    using mp_alloc_precond2_1_3_stb apply auto[1]
  
    apply clarify
    apply(case_tac "mp_alloc_precond2_1_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
      apply simp using Emptyprecond apply metis
      using mp_alloc_stm5_lm_1[of t p timeout sz] apply clarsimp
done

term "mp_alloc_precond2_1_2 t p sz timeout"
term "mp_alloc_precond2_1_3 t p sz timeout"

subsection\<open>stm6\<close>

lemma mp_alloc_stm6_lm: 
  "\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> \<acute>mempoolalloc_ret := \<acute>mempoolalloc_ret (t := 
        Some \<lparr>pool = p, level = nat (\<acute>alloc_l t), 
              block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>alloc_l t))), 
              data = \<acute>blk t \<rparr>)) 
  sat\<^sub>p [mp_alloc_precond2_1_3 t p sz timeout, Mem_pool_alloc_rely t, Mem_pool_alloc_guar t, 
              mp_alloc_precond2_1_4 t p sz timeout]"
  apply(simp add:stm_def)
  apply(rule Await)
  using mp_alloc_precond2_1_3_stb apply simp
  using mp_alloc_precond2_1_4_stb apply simp
  apply clarify 
  apply(rule Basic)
    apply clarsimp
    apply(rule conjI) 
      apply(simp add:Mem_pool_alloc_guar_def) apply(rule disjI1)
      apply(rule conjI)  
        apply(simp add:gvars_conf_stable_def gvars_conf_def)
      apply(rule conjI) 
        apply(subgoal_tac "(V,V\<lparr>mempoolalloc_ret := mempoolalloc_ret V(t \<mapsto>
           \<lparr>pool = p, level = nat (alloc_l V t), block = block_num (mem_pool_info V p) (blk V t) (lsizes V t ! nat (alloc_l V t)),
              data = blk V t\<rparr>)\<rparr>)\<in>lvars_nochange1_4all")
        using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
            apply(simp add:lvars_nochange_def)
      apply(rule conjI) 
        apply(subgoal_tac "(V,V\<lparr>mempoolalloc_ret := mempoolalloc_ret V(t \<mapsto>
         \<lparr>pool = p, level = nat (alloc_l V t), block = block_num (mem_pool_info V p) (blk V t) (lsizes V t ! nat (alloc_l V t)),
            data = blk V t\<rparr>)\<rparr>)\<in>lvars_nochange1_4all")
          using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
      apply(simp add:alloc_memblk_valid_def)
      apply(rule conjI)
        apply (smt int_nat_eq inv_maxsz_align4 less_imp_le_nat not_less of_nat_less_iff) 
      apply clarify
        apply(subgoal_tac "\<not>(alloc_l V t = int (length (lsizes V t)) - 1 \<and> length (lsizes V t) = n_levels (mem_pool_info V p))")
          prefer 2 apply auto[1]
        apply simp apply (smt Suc_nat_eq_nat_zadd1 inv_maxsz_align4 lessI nat_int power_Suc)

    apply simp using stable_id2 apply metis using stable_id2 apply metis
done

subsection\<open>stm7\<close>

abbreviation "mp_alloc_stm7_precond1 Va \<equiv> Va\<lparr>thd_state := (thd_state Va)(the (cur Va) := BLOCKED)\<rparr>"
abbreviation "mp_alloc_stm7_precond3 Va t p \<equiv> 
  Va\<lparr>mem_pool_info := (mem_pool_info Va)(p := (mem_pool_info Va p)\<lparr>wait_q := (wait_q (mem_pool_info Va p))@ [the (cur Va)]\<rparr>)\<rparr>"


lemma mp_alloc_stm7_lm_2_1: "(\<lambda>a. if a = p then mem_pool_info Va p\<lparr>wait_q := wait_q (mem_pool_info Va p) @ [t]\<rparr>
           else mem_pool_info (Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED)\<rparr>) a) x
        = (\<lambda>a. if a = p then mem_pool_info Va p\<lparr>wait_q := wait_q (mem_pool_info Va p) @ [t]\<rparr>
           else mem_pool_info Va a) x"
  apply(case_tac "x = p")
    apply auto
done

lemma mp_alloc_stm7_lm_2_2: 
  "cur Va = Some t \<Longrightarrow>
    (\<lambda>a. if a = p
         then mem_pool_info Va p\<lparr>wait_q := wait_q (mem_pool_info Va p) @ [the (cur (Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED)\<rparr>))]\<rparr>
         else mem_pool_info (Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED)\<rparr>) a) =
    (\<lambda>a. if a = p then mem_pool_info Va p\<lparr>wait_q := wait_q (mem_pool_info Va p) @ [t]\<rparr> else mem_pool_info Va a)"
  using mp_alloc_stm7_lm_2_1 by auto

lemma mp_alloc_stm7_lm_2:
  "cur Va = Some t \<Longrightarrow>
    (\<lambda>a. if a = p then 
          mem_pool_info (Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED)\<rparr>) p
                    \<lparr>wait_q := wait_q (mem_pool_info (Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED)\<rparr>) p) 
                      @ [the (cur (Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED)\<rparr>))]\<rparr>
         else mem_pool_info (Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED)\<rparr>) a) =
    (mem_pool_info Va)(p := mem_pool_info Va p\<lparr>wait_q := wait_q (mem_pool_info Va p) @ [t]\<rparr>)"
  apply(rule subst[where t="mem_pool_info (Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED)\<rparr>) p"
          and s="mem_pool_info Va p"]) apply simp
  apply(simp add:fun_upd_def)
  using mp_alloc_stm7_lm_2_2 apply auto
done


lemma mp_alloc_stm7_swap_ifbody_inv:
  "p \<in> mem_pools Va \<Longrightarrow>
    inv Va \<Longrightarrow>
    cur Va = Some t \<Longrightarrow>
    (if ta = t then BLOCKED else thd_state Va ta) = READY \<Longrightarrow>
    inv (mp_alloc_stm7_precond3 Va t p
            \<lparr>cur := Some (SOME ta. ta \<noteq> t \<and> (ta \<noteq> t \<longrightarrow> thd_state Va ta = READY)),
               thd_state :=
                 \<lambda>x. if x = (SOME ta. ta \<noteq> t \<and> (ta \<noteq> t \<longrightarrow> thd_state Va ta = READY)) then RUNNING
                     else thd_state
                           (Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED),
                                 mem_pool_info := (mem_pool_info Va)
                                   (p := mem_pool_info Va p\<lparr>wait_q := wait_q (mem_pool_info Va p) @ [t]\<rparr>),
                                 cur := Some (SOME ta. (ta = t \<longrightarrow> BLOCKED = READY) \<and> (ta \<noteq> t \<longrightarrow> thd_state Va ta = READY))\<rparr>)
                           x\<rparr>)"
  apply(subgoal_tac "thd_state Va t = RUNNING")
    prefer 2 apply(simp add:inv_def inv_cur_def) apply auto[1]
  apply(subgoal_tac "ta \<noteq> t \<and> thd_state Va ta = READY")
    prefer 2 apply auto[1] using Thread_State_Type.distinct(3) apply presburger 
  apply(subgoal_tac "(SOME ta. ta \<noteq> t \<and> (ta \<noteq> t \<longrightarrow> thd_state Va ta = READY)) \<noteq> t")
    prefer 2 using exE_some[where P="\<lambda>tb. tb \<noteq> t \<and> (tb \<noteq> t \<longrightarrow> thd_state Va tb = READY)"
                    and c="SOME tb. tb \<noteq> t \<and> (tb \<noteq> t \<longrightarrow> thd_state Va tb = READY)"] apply auto[1]
  apply(subgoal_tac "thd_state Va (SOME ta. ta \<noteq> t \<and> (ta \<noteq> t \<longrightarrow> thd_state Va ta = READY)) = READY")
    prefer 2 using exE_some[where P="\<lambda>tb. tb \<noteq> t \<and> (tb \<noteq> t \<longrightarrow> thd_state Va tb = READY)"
                    and c="SOME tb. tb \<noteq> t \<and> (tb \<noteq> t \<longrightarrow> thd_state Va tb = READY)"] apply auto[1]

  apply(simp add:inv_def)
  apply(rule conjI) apply(simp add:inv_cur_def) apply auto[1]
  apply(rule conjI) apply(simp add:inv_thd_waitq_def) 
    apply(rule conjI) apply auto[1]
    apply(rule conjI) apply auto[1]
    apply(rule conjI) apply (metis (no_types, lifting) Thread_State_Type.distinct(5) diff_is_0_eq' 
                        less_Suc_eq less_Suc_eq_le nth_Cons_0 nth_append nth_mem)
    apply auto[1]
  apply(rule conjI) apply(simp add:inv_mempool_info_def) apply meson
  apply(rule conjI) apply(simp add:inv_bitmap_freelist_def) apply meson
  apply(rule conjI) apply(simp add:inv_bitmap_def) apply(simp add:Let_def) 
  apply(rule conjI) apply(simp add: inv_aux_vars_def mem_block_addr_valid_def) apply meson
  apply(rule conjI) apply(simp add:inv_bitmap0_def)
  apply(rule conjI) apply(simp add:inv_bitmapn_def)
                    apply(simp add:inv_bitmap_not4free_def partner_bits_def) apply meson
done


lemma mp_alloc_stm7_swap_elsebody_inv:
  "p \<in> mem_pools Va \<Longrightarrow>
    inv Va \<Longrightarrow>
    cur Va = Some t \<Longrightarrow>
    (if ta = t then BLOCKED else thd_state Va ta) \<noteq> READY \<Longrightarrow>
    inv (cur_update Map.empty
       (Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED),
             mem_pool_info := (mem_pool_info Va)(p := mem_pool_info Va p\<lparr>wait_q := wait_q (mem_pool_info Va p) @ [t]\<rparr>)\<rparr>))"
  apply(subgoal_tac "thd_state Va t = RUNNING")
    prefer 2 apply(simp add:inv_def inv_cur_def) apply auto[1]
  
  apply(simp add:inv_def)
  apply(rule conjI) apply(simp add:inv_cur_def) apply auto[1]
  apply(rule conjI) apply(simp add:inv_thd_waitq_def) 
    apply(rule conjI) apply auto[1]
    apply(rule conjI) apply (metis Thread_State_Type.distinct(6) diff_is_0_eq' less_Suc_eq 
                              less_Suc_eq_le nth_Cons_0 nth_append nth_mem)
    apply (metis (no_types, lifting) Thread_State_Type.distinct(5))
  apply(rule conjI) apply(simp add:inv_mempool_info_def) apply meson
  apply(rule conjI) apply(simp add:inv_bitmap_freelist_def) apply meson
  apply(rule conjI) apply(simp add:inv_bitmap_def) apply(simp add:Let_def) 
  apply(rule conjI) apply(simp add: inv_aux_vars_def mem_block_addr_valid_def) apply meson
  apply(rule conjI) apply(simp add:inv_bitmap0_def)
  apply(rule conjI) apply(simp add:inv_bitmapn_def)
                    apply(simp add:inv_bitmap_not4free_def partner_bits_def) apply meson

done

lemma mp_alloc_stm7_lm_1:
  "mp_alloc_precond1_8_2_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter> UNIV \<inter> {Va} \<noteq> {} \<Longrightarrow>
  \<Gamma> \<turnstile>\<^sub>I Some (\<acute>thd_state := \<acute>thd_state(the \<acute>cur := BLOCKED);;
    \<acute>mem_pool_info := \<acute>mem_pool_info(p := \<acute>mem_pool_info p\<lparr>wait_q := wait_q (\<acute>mem_pool_info p) @ [the \<acute>cur] \<rparr>);;
    swap )
  sat\<^sub>p [mp_alloc_precond1_8_2_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter> UNIV \<inter> {Va}, 
      {(s, t). s = t}, UNIV, \<lbrace>\<acute>(Pair Va) \<in> UNIV\<rbrace> \<inter> (\<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace> \<inter>
                                       (mp_alloc_precond1_8_2_2 t p sz timeout))]"
  apply(subgoal_tac "V = Va")
    prefer 2 apply simp
  apply(subgoal_tac "mp_alloc_precond1_8_2_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter> UNIV \<inter> {Va} = {Va}")
    prefer 2 apply auto[1]
  apply(rule subst[where t="mp_alloc_precond1_8_2_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter> UNIV \<inter> {Va}" and s="{V}"])
    apply simp
  apply clarsimp

  apply(rule Seq[where mid="{mp_alloc_stm7_precond3 (mp_alloc_stm7_precond1 Va) t p}"])
  apply(rule Seq[where mid="{mp_alloc_stm7_precond1 Va}"])
  
  apply(rule Basic) (* \<acute>thd_state := \<acute>thd_state(the \<acute>cur := BLOCKED);; *)
    apply(simp add:fun_upd_def)
    apply simp apply(simp add:stable_def) apply(simp add:stable_def)

  apply(rule Basic) (* \<acute>mem_pool_info := \<acute>mem_pool_info(p := \<acute>mem_pool_info p\<lparr>wait_q := wait_q (\<acute>mem_pool_info p) @ [t] \<rparr>);; *)
    apply simp using mp_alloc_stm7_lm_2[of Va t p] apply metis
    apply simp apply(simp add:stable_def) apply(simp add:stable_def)
    
  apply(simp add:swap_def) (* swap *) 
  apply(rule Cond)
    apply(simp add:stable_def)
    
    (* IF (\<exists>t. \<acute>thd_state t = READY) THEN
        \<acute>cur := Some (SOME t. \<acute>thd_state t = READY);;
        \<acute>thd_state := \<acute>thd_state(the \<acute>cur := RUNNING) *)
    apply(case_tac "{Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED),
                                mem_pool_info := (mem_pool_info Va)
                                  (p := mem_pool_info Va p\<lparr>wait_q := wait_q (mem_pool_info Va p) @ [t]\<rparr>)\<rparr>} \<inter>
                          \<lbrace>\<exists>t. \<acute>thd_state t = READY\<rbrace> = {}")
      apply simp using Emptyprecond apply metis
      apply(rule subst[where t="{Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED),
                                mem_pool_info := (mem_pool_info Va)
                                  (p := mem_pool_info Va p\<lparr>wait_q := wait_q (mem_pool_info Va p) @ [t]\<rparr>)\<rparr>} \<inter>
                          \<lbrace>\<exists>t. \<acute>thd_state t = READY\<rbrace>" and s="{Va\<lparr>thd_state := (thd_state Va)(t := BLOCKED),
                                mem_pool_info := (mem_pool_info Va)
                                  (p := mem_pool_info Va p\<lparr>wait_q := wait_q (mem_pool_info Va p) @ [t]\<rparr>)\<rparr>}"])
        apply simp
      apply(rule Seq[where mid="{let V = mp_alloc_stm7_precond3 (mp_alloc_stm7_precond1 Va) t p in
                                V\<lparr>cur := Some (SOME t. (thd_state V) t = READY)\<rparr>}"])

      apply(rule Basic) (* swap: \<acute>thd_state := \<acute>thd_state(the \<acute>cur := READY);; *)
        apply auto[1] apply simp apply(simp add:stable_def) apply(simp add:stable_def)

      apply(rule Basic) (* swap: \<acute>thd_state := \<acute>thd_state(the \<acute>cur := RUNNING) *)
        apply auto[1] 
        apply(simp add:Mem_pool_alloc_guar_def)  (* \<in> Mem_pool_alloc_guar t *)
        apply(rule disjI1)
        apply(rule conjI)
          apply(simp add:gvars_conf_stable_def gvars_conf_def)
        apply(rule conjI)
          using mp_alloc_stm7_swap_ifbody_inv apply auto[1]
          apply(simp add:lvars_nochange_def)
          using mp_alloc_stm7_swap_ifbody_inv apply auto[1]
        apply(simp add:Mem_pool_alloc_guar_def)  (* \<in> Mem_pool_alloc_guar t *)
        apply(rule disjI1)
        apply(rule conjI)
          apply(simp add:gvars_conf_stable_def gvars_conf_def)
        apply(rule conjI)
          using mp_alloc_stm7_swap_ifbody_inv apply auto[1]
          apply(simp add:lvars_nochange_def)
          using mp_alloc_stm7_swap_ifbody_inv apply auto[1]


        apply simp apply(simp add:stable_def) using stable_id2 apply metis

    (* ELSE
        \<acute>cur := None
      FI *)
    apply(rule Basic)
      apply auto[1]
      apply(simp add:Mem_pool_alloc_guar_def)  (* \<in> Mem_pool_alloc_guar t *)
        apply(rule disjI1)
        apply(rule conjI)
          apply(simp add:gvars_conf_stable_def gvars_conf_def)
        apply(rule conjI)
          using mp_alloc_stm7_swap_elsebody_inv apply auto[1]
        apply(simp add:lvars_nochange_def)
      using mp_alloc_stm7_swap_elsebody_inv apply auto[1]
      apply(simp add:Mem_pool_alloc_guar_def)  (* \<in> Mem_pool_alloc_guar t *)
        apply(rule disjI1)
        apply(rule conjI)
          apply(simp add:gvars_conf_stable_def gvars_conf_def)
        apply(rule conjI)
          using mp_alloc_stm7_swap_elsebody_inv apply auto[1]
        apply(simp add:lvars_nochange_def)
        using mp_alloc_stm7_swap_elsebody_inv apply auto[1]

    apply simp apply(simp add:stable_def) using stable_id2 apply metis
  apply simp
        
done


lemma mp_alloc_stm7_lm: 
  "\<Gamma> \<turnstile>\<^sub>I Some (t \<^enum> ATOMIC
          \<acute>thd_state := \<acute>thd_state(the \<acute>cur := BLOCKED);;
          \<acute>mem_pool_info := \<acute>mem_pool_info(p := \<acute>mem_pool_info p\<lparr>wait_q := wait_q (\<acute>mem_pool_info p) @ [the \<acute>cur] \<rparr>);;
          swap
        END) sat\<^sub>p [mp_alloc_precond1_8_2_2 t p sz timeout, Mem_pool_alloc_rely t, Mem_pool_alloc_guar t, 
              mp_alloc_precond1_8_2_2 t p sz timeout]"
  apply(simp add:stm_def)
  apply(rule Await)
  using mp_alloc_precond1_8_2_2_stb apply simp
  using mp_alloc_precond1_8_2_2_stb apply simp
  apply clarify 
  apply(rule Await)
    using stable_id2 apply metis
    using stable_id2 apply metis
    apply clarify
    apply(case_tac "mp_alloc_precond1_8_2_2 t p sz timeout \<inter>
                          \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter> UNIV \<inter> {Va} = {}")
      using Emptyprecond apply metis
    using mp_alloc_stm7_lm_1 apply meson
done

term "mp_alloc_precond1_8_2_2 t p sz timeout"

subsection\<open>final proof\<close>

lemma mp_alloc_stm8_guar:
  "cur V = Some t \<Longrightarrow> inv V \<Longrightarrow> V\<lparr>rf := (rf V)(t := True)\<rparr> \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace>"
  apply auto apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
  apply(rule disjI1)
  apply(subgoal_tac "(V,V\<lparr>rf := (rf V)(t := True)\<rparr>)\<in>lvars_nochange1_4all")
  using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
done

lemma mp_alloc_stm9_guar:
  "cur V = Some t \<Longrightarrow> inv V \<Longrightarrow> V\<lparr>ret := (ret V)(t := ETIMEOUT)\<rparr> \<in> \<lbrace>\<acute>(Pair V) \<in> Mem_pool_alloc_guar t\<rbrace>"
  apply auto apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
  apply(rule disjI1)
  apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := ETIMEOUT)\<rparr>)\<in>lvars_nochange1_4all")
  using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
done


lemma Mempool_alloc_satRG: "\<Gamma> (Mem_pool_alloc t p sz timeout) \<turnstile> Mem_pool_alloc_RGCond t p sz timeout"
  apply(simp add: Mem_pool_alloc_RGCond_def getrgformula_def) 
  apply(simp add:Evt_sat_RG_def Pre\<^sub>f_def Post\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def) 
  apply(unfold Mem_pool_alloc_def)
  apply(rule BasicEvt)
  apply(unfold body_def guard_def snd_conv fst_conv)
  
  apply(rule Seq[where mid="mp_alloc_precond7 t p sz timeout"])
  apply(rule Seq[where mid="mp_alloc_precond6 t p timeout"])
  apply(rule Seq[where mid="mp_alloc_precond5 t p timeout"])
  apply(rule Seq[where mid="mp_alloc_precond4 t p timeout"])
  apply(rule Seq[where mid="mp_alloc_precond3 t p timeout"])
  apply(rule Seq[where mid="mp_alloc_precond2 t p timeout"])

  (* (t \<^enum> \<acute>tmout := \<acute>tmout(t := timeout));; *)
  apply(simp add:stm_def)
  apply(rule Await) 
    using mp_alloc_precond1_stb apply auto[1]
    using mp_alloc_precond2_stb apply simp
    apply(rule allI)
      apply(rule Basic)  
      apply(case_tac "mp_alloc_precond1 t p timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply simp 
        apply(rule conjI) 
          apply(simp add:Mem_pool_alloc_guar_def) apply(rule disjI1)
          apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
          apply(rule conjI) 
            apply(subgoal_tac "(V,V\<lparr>tmout := (tmout V)(t := timeout)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
            apply(simp add:lvars_nochange_def)
          apply(subgoal_tac "(V,V\<lparr>tmout := (tmout V)(t := timeout)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply(simp add:stable_def)+

  (* (t \<^enum> \<acute>endt := \<acute>endt(t := 0));; *)
  apply(simp add:stm_def)
  apply(rule Await) 
    using mp_alloc_precond2_stb apply simp
    using mp_alloc_precond3_stb apply simp
    apply(rule allI)
      apply(rule Basic)  
      apply(case_tac "mp_alloc_precond2 t p timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply simp 
        apply(rule conjI) 
          apply(simp add:Mem_pool_alloc_guar_def) apply(rule disjI1)
          apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
          apply(rule conjI) 
            apply(subgoal_tac "(V,V\<lparr>endt := (endt V)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
            apply(simp add:lvars_nochange_def)
          apply(subgoal_tac "(V,V\<lparr>endt := (endt V)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply simp apply(simp add:stable_def) apply(simp add:stable_def) 

  (* (t \<^enum> IF timeout > 0 THEN 
           \<acute>endt := \<acute>endt(t := \<acute>tick + nat timeout)
         FI);; *)
  apply(unfold stm_def)[1]
  apply(rule Await) 
  using mp_alloc_precond3_stb apply simp 
  using mp_alloc_precond4_stb apply simp
  apply clarify 
  apply(rule Cond) 
    apply(simp add:stable_def)
    apply(rule Basic)  
      apply(case_tac "mp_alloc_precond3 t p timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply auto[1] 
        apply(simp add:Mem_pool_alloc_guar_def) apply auto[1]
        apply(simp add:gvars_conf_stable_def gvars_conf_def)
        apply(subgoal_tac "(V,V\<lparr>endt := (endt V)(t := tick V + nat (tmout V t))\<rparr>)\<in>lvars_nochange1_4all")
          using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply(simp add:lvars_nochange_def) 
        apply(subgoal_tac "(V,V\<lparr>endt := (endt V)(t := tick V + nat (tmout V t))\<rparr>)\<in>lvars_nochange1_4all")
          using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply simp apply(simp add:stable_def) apply(simp add:stable_def)

    apply(unfold Skip_def)[1]
    apply(rule Basic)
      apply(case_tac "mp_alloc_precond3 t p timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} \<inter>
         - \<lbrace>OK < timeout\<rbrace> = {}")
        apply auto[1] apply auto[1] 
          apply(simp add:Mem_pool_alloc_guar_def)+
          apply(simp add:stable_def)+

  (* (t \<^enum> \<acute>mempoolalloc_ret := \<acute>mempoolalloc_ret (t := None));; *)
  apply(simp add:stm_def)
  apply(rule Await) 
    using mp_alloc_precond4_stb apply simp
    using mp_alloc_precond5_stb apply simp
    apply(rule allI)
      apply(rule Basic)  
      apply(case_tac "mp_alloc_precond2 t p timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply simp 
        apply(rule conjI) 
          apply(simp add:Mem_pool_alloc_guar_def) apply(rule disjI1)
          apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
          apply(rule conjI) 
            apply(subgoal_tac "(V,V\<lparr>mempoolalloc_ret := (mempoolalloc_ret V)(t := None)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
            apply(simp add:lvars_nochange_def)
          apply(subgoal_tac "(V,V\<lparr>mempoolalloc_ret := (mempoolalloc_ret V)(t := None)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply(simp add:stable_def)+

  (* (t \<^enum> \<acute>ret := \<acute>ret(t := ESIZEERR));; *)
  apply(simp add:stm_def)
  apply(rule Await) 
    using mp_alloc_precond5_stb apply simp
    using mp_alloc_precond6_stb apply simp
    apply(rule allI)
      apply(rule Basic)  
      apply(case_tac "mp_alloc_precond5 t p timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply simp 
        apply(rule conjI) 
          apply(simp add:Mem_pool_alloc_guar_def) apply(rule disjI1)
          apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
          apply(rule conjI) 
            apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := ESIZEERR)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
            apply(simp add:lvars_nochange_def)
          apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := ESIZEERR)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply(simp add:stable_def)+

  (* (t \<^enum> \<acute>rf := \<acute>rf(t := False));; *)
  apply(simp add:stm_def)
  apply(rule Await) 
    using mp_alloc_precond6_stb apply simp
    using mp_alloc_precond7_stb apply simp
    apply(rule allI)
      apply(rule Basic)  
      apply(case_tac "mp_alloc_precond6 t p timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply simp 
        apply(rule conjI) 
          apply(simp add:Mem_pool_alloc_guar_def) apply(rule disjI1)
          apply(rule conjI) apply(simp add:gvars_conf_stable_def gvars_conf_def)
          apply(rule conjI) 
            apply(subgoal_tac "(V,V\<lparr>rf := (rf V)(t := False)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
            apply(simp add:lvars_nochange_def)
          apply(subgoal_tac "(V,V\<lparr>rf := (rf V)(t := False)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply(simp add:stable_def)+

  (* WHILE \<not> (\<acute>rf t) DO *)
  apply(rule While)
    using mp_alloc_precond7_stb apply simp
    apply(simp add:Mem_pool_alloc_post_def) apply auto[1]
    using mp_alloc_post_stb apply simp
    
    prefer 2 apply(simp add:Mem_pool_alloc_guar_def)
    prefer 2 apply (simp add: mem_pool_alloc_pre_stb) 
    prefer 2 apply(simp add:Mem_pool_alloc_guar_def)
  

    apply(rule Seq[where mid="mp_alloc_precond1_8 t p sz timeout"])
    apply(rule Seq2[where mida="mp_alloc_precond1_7 t p sz timeout" and midb="mp_alloc_precond1_70 t p sz timeout"])
    (*apply(rule Seq[where mid="mp_alloc_precond1_7 t p sz timeout"])*)
    apply(rule Seq[where mid="mp_alloc_precond1_6 t p sz timeout"])
    apply(rule Seq[where mid="mp_alloc_precond1_5 t p sz timeout"])
    apply(rule Seq[where mid="mp_alloc_precond1_4 t p sz timeout"])
    apply(rule Seq[where mid="mp_alloc_precond1_3 t p sz timeout"]) 
    apply(rule Seq[where mid="mp_alloc_precond1_2 t p sz timeout"]) 
    apply(rule Seq[where mid="mp_alloc_precond1_1 t p sz timeout"]) 

    (* (t \<^enum> \<acute>blk := \<acute>blk(t := NULL));; *)
    apply(simp add:stm_def)
    apply(rule Await) 
      using mp_alloc_precond1_0_stb apply simp
      using mp_alloc_precond1_1_stb apply simp
      apply(rule allI)
      apply(rule Basic)  
        apply(case_tac "mp_alloc_precond1_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply clarify
          apply(rule IntI) apply auto[1]
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>blk := (blk V)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
              apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>blk := (blk V)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
              apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
          apply(simp add:alloc_memblk_valid_def) 
          apply(subgoal_tac "(V,V\<lparr>blk := (blk V)(t := NULL)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply(simp add:stable_def)+

    (* (t \<^enum> \<acute>alloc_lsize_r := \<acute>alloc_lsize_r(t := False));; *)
    apply(simp add:stm_def)
    apply(rule Await) 
      using mp_alloc_precond1_1_stb apply simp
      using mp_alloc_precond1_2_stb apply simp
      apply(rule allI)
      apply(rule Basic)  
        apply(case_tac "mp_alloc_precond1_1 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply clarify
          apply(rule IntI) apply auto[1]
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>alloc_lsize_r := (alloc_lsize_r V)(t := False)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
              apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>alloc_lsize_r := (alloc_lsize_r V)(t := False)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
              apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
          apply(simp add:alloc_memblk_valid_def) 
          apply(subgoal_tac "(V,V\<lparr>alloc_lsize_r := (alloc_lsize_r V)(t := False)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply(simp add:stable_def)+
    
    (* (t \<^enum> \<acute>alloc_l := \<acute>alloc_l(t := -1));; *)
    apply(simp add:stm_def)
    apply(rule Await) 
      using mp_alloc_precond1_2_stb apply simp
      using mp_alloc_precond1_3_stb apply simp
      apply(rule allI)
      apply(rule Basic)  
        apply(case_tac "mp_alloc_precond1_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply clarify
          apply(rule IntI) apply auto[1]
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>alloc_l := (alloc_l V)(t := ETIMEOUT)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
              apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>alloc_l := (alloc_l V)(t := ETIMEOUT)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
              apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
          apply(simp add:alloc_memblk_valid_def) 
          apply(subgoal_tac "(V,V\<lparr>alloc_l := (alloc_l V)(t := ETIMEOUT)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply(simp add:stable_def)+

    (* (t \<^enum> \<acute>free_l := \<acute>free_l(t := -1));; *)
    apply(simp add:stm_def)
    apply(rule Await) 
      using mp_alloc_precond1_3_stb apply simp
      using mp_alloc_precond1_4_stb apply simp
      apply(rule allI)
      apply(rule Basic)  
        apply(case_tac "mp_alloc_precond1_3 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply clarify
          apply(rule IntI) apply auto[1]
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>free_l := (free_l V)(t := ETIMEOUT)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
              apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>free_l := (free_l V)(t := ETIMEOUT)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
              apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
          apply(simp add:alloc_memblk_valid_def) 
          apply(subgoal_tac "(V,V\<lparr>free_l := (free_l V)(t := ETIMEOUT)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply(simp add:stable_def)+

    (* (t \<^enum> \<acute>lsizes := \<acute>lsizes(t := [ALIGN4 (max_sz (\<acute>mem_pool_info p))]));; *)
    apply(simp add:stm_def)
    apply(rule Await) 
      using mp_alloc_precond1_4_stb apply simp
      using mp_alloc_precond1_5_stb apply simp
      apply(rule allI)
      apply(rule Basic)  
        apply(case_tac "mp_alloc_precond1_4 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply clarify
          apply(rule IntI) apply auto[1]
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>lsizes := (lsizes V)(t := [ALIGN4 (max_sz (mem_pool_info V p))])\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
              apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>lsizes := (lsizes V)(t := [ALIGN4 (max_sz (mem_pool_info V p))])\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
              apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
          apply(simp add:alloc_memblk_valid_def) 
          apply(subgoal_tac "(V,V\<lparr>lsizes := (lsizes V)(t := [ALIGN4 (max_sz (mem_pool_info V p))])\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply(simp add:stable_def)+

    (* (t \<^enum> \<acute>i := \<acute>i(t := 0)) *)
    apply(simp add:stm_def)
    apply(rule Await) 
      using mp_alloc_precond1_5_stb apply simp
      using mp_alloc_precond1_6_stb apply simp
      apply(rule allI)
      apply(rule Basic)  
        apply(case_tac "mp_alloc_precond1_5 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
        apply auto[1] apply clarify
          apply(rule IntI) apply auto[1]
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>i := (i V)(t := 0)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
              apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
            apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                  gvars_conf_stable_def gvars_conf_def)
            apply(subgoal_tac "(V,V\<lparr>i := (i V)(t := 0)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] 
            apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
          apply(simp add:alloc_memblk_valid_def) 
          apply(rule conjI)
            apply(subgoal_tac "(V,V\<lparr>i := (i V)(t := 0)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
            apply(simp add:inv_def inv_mempool_info_def) apply (meson Suc_leI) 
        apply simp apply(simp add:stable_def) using stable_id2 apply auto[1] 

    (*  WHILE \<acute>i t < n_levels (\<acute>mem_pool_info p) \<and> \<not> \<acute>alloc_lsize_r t DO *)
    using lsize_loop_stm[of t p sz timeout] apply clarsimp

    using precnd17_bl_170 apply simp

    
    (* IF \<acute>alloc_l t < 0 THEN
        (t \<^enum> \<acute>ret := \<acute>ret(t := ESIZEERR))
      ELSE
        IF \<acute>free_l t < 0 THEN ..... *)
    apply(rule Cond)
      using mp_alloc_precond1_70_stb apply simp

      (* (t \<^enum> \<acute>ret := \<acute>ret(t := ESIZEERR)) *)
      apply(simp add:stm_def)
      apply(rule Await) 
        using mp_alloc_precond1_70_1_stb apply simp
        using mp_alloc_precond1_8_stb apply auto[1]
        
        apply(rule allI)
        apply(rule Basic)  
        apply(case_tac "mp_alloc_precond1_70_1 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
          apply auto[1] apply clarify
          apply(rule IntI) apply simp 
            apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
            apply(rule disjI1)
            apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := ESIZEERR)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
          apply(rule IntI) prefer 2 
            apply(case_tac "i V t = 0") apply(simp add:inv_def inv_mempool_info_def) apply simp
          apply(rule IntI) prefer 2 apply simp
          apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := ESIZEERR)\<rparr>)\<in>lvars_nochange1_4all")
            using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
        apply simp using stable_id2 apply auto[1] using stable_id2 apply auto[1] 

      (* IF \<acute>free_l t < 0 THEN
          (* block->data = NULL; *)
          (t \<^enum> \<acute>ret := \<acute>ret(t := ENOMEM))
        ELSE ... *)
      apply(rule Cond)
        using mp_alloc_precond1_70_2_stb apply simp

        (* (t \<^enum> \<acute>ret := \<acute>ret(t := ENOMEM)) *)
        apply(simp add:stm_def)
        apply(rule Await) 
          using mp_alloc_precond1_70_2_1_stb apply simp
          using mp_alloc_precond1_8_stb apply auto[1]
          
          apply(rule allI)
          apply(rule Basic)  
          apply(case_tac "mp_alloc_precond1_70_2_1 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
            apply auto[1] apply clarify
            apply(rule IntI) apply simp 
              apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
              apply(rule disjI1)
              apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := ENOMEM)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
            apply(rule IntI) prefer 2 
              apply(case_tac "i V t = 0") apply(simp add:inv_def inv_mempool_info_def) apply simp
            apply(rule IntI) prefer 2 apply simp
            apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := ENOMEM)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
          apply simp using stable_id2 apply auto[1] using stable_id2 apply auto[1] 

        (* ELSE ... *)
        apply(rule Seq[where mid="mp_alloc_precond2_1 t p sz timeout"])
        
        using mp_alloc_stm3_lm apply simp

        (* IF \<acute>blk t = NULL THEN
            (t \<^enum> \<acute>ret := \<acute>ret (t := EAGAIN))
          ELSE *)
        apply(rule Cond)
          using mp_alloc_precond2_1_stb apply simp
  
          (* (t \<^enum> \<acute>ret := \<acute>ret (t := EAGAIN)) *)
          apply(simp add:stm_def)
          apply(rule Await) 
            using mp_alloc_precond2_1_0_stb apply simp
            using mp_alloc_precond1_8_stb apply auto[1]
            
            apply(rule allI)
            apply(rule Basic)  
            apply(case_tac "mp_alloc_precond2_1_0 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
              apply auto[1] apply clarify
              apply(rule IntI) apply simp 
                apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
                apply(rule disjI1)
                apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := EAGAIN)\<rparr>)\<in>lvars_nochange1_4all")
                using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
              apply(rule IntI) prefer 2 
                apply(case_tac "i V t = 0") apply(simp add:inv_def inv_mempool_info_def) apply simp
              apply(rule IntI) prefer 2 apply simp
              apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := EAGAIN)\<rparr>)\<in>lvars_nochange1_4all")
                using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
            apply simp using stable_id2 apply auto[1] using stable_id2 apply auto[1] 

          (* ELSE ... *)
          apply(rule Seq[where mid="mp_alloc_precond2_1_4 t p sz timeout"])
          apply(rule Seq[where mid="mp_alloc_precond2_1_3 t p sz timeout"])
          apply(rule Seq[where mid="mp_alloc_precond2_1_2 t p sz timeout"])
          apply(rule Seq[where mid="mp_alloc_precond2_1_1_loopinv t p sz timeout"])

          (* t \<^enum> \<acute>from_l := \<acute>from_l(t := \<acute>free_l t)) *)
          apply(simp add:stm_def)
          apply(rule Await) 
            using mp_alloc_precond2_1_1_stb apply simp
            using mp_alloc_precond2_1_1_loopinv_stb apply simp
            
            apply(rule allI)
            apply(rule Basic)  
            apply(case_tac "mp_alloc_precond2_1_1 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
              apply auto[1] apply clarify
              apply(rule IntI) apply simp 
                apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
                apply(rule disjI1)
                apply(subgoal_tac "(V,V\<lparr>from_l := (from_l V)(t := free_l V t)\<rparr>)\<in>lvars_nochange1_4all")
                using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
              apply(rule IntI) prefer 2 
                apply(case_tac "i V t = 0") apply(simp add:inv_def inv_mempool_info_def) apply simp
              apply(rule IntI) prefer 2 apply simp
              apply(subgoal_tac "(V,V\<lparr>from_l := (from_l V)(t := free_l V t)\<rparr>)\<in>lvars_nochange1_4all")
                using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
            apply simp using stable_id2 apply auto[1] using stable_id2 apply auto[1] 

          (* FOR (t \<^enum> \<acute>from_l := \<acute>from_l(t := \<acute>free_l t));
                 \<acute>from_l t < \<acute>alloc_l t;
                (t \<^enum> \<acute>from_l := \<acute>from_l(t := \<acute>from_l t + 1)) DO *)
          using mp_alloc_stm4_lm apply simp

          (* (t \<^enum> \<acute>mem_pool_info := set_bit_alloc \<acute>mem_pool_info p (nat (\<acute>alloc_l t)) 
                                  (block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>alloc_l t))));;
                 \<acute>allocating_node := \<acute>allocating_node (t := None)
            ) *)
          using mp_alloc_stm5_lm apply simp

          (* (t \<^enum> \<acute>mempoolalloc_ret := \<acute>mempoolalloc_ret (t := 
              Some \<lparr>pool = p, level = nat (\<acute>alloc_l t), 
                    block = block_num (\<acute>mem_pool_info p) (\<acute>blk t) ((\<acute>lsizes t)!(nat (\<acute>alloc_l t))), 
                    data = \<acute>blk t \<rparr>));; *)
          using mp_alloc_stm6_lm apply simp

          (* (t \<^enum> \<acute>ret := \<acute>ret (t := OK)) *)
          apply(simp add:stm_def)
          apply(rule Await) 
            using mp_alloc_precond2_1_4_stb apply simp
            using mp_alloc_precond1_8_stb apply auto[1]
            
            apply(rule allI)
            apply(rule Basic)  
            apply(case_tac "mp_alloc_precond2_1_4 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
              apply auto[1] apply clarify
              apply(rule IntI) apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
                apply(rule disjI1) 
                apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := OK)\<rparr>)\<in>lvars_nochange1_4all")
                using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
              apply(rule IntI) apply(rule IntI) apply(rule IntI) apply(rule IntI)
                apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := OK)\<rparr>)\<in>lvars_nochange1_4all")
                using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
                apply auto[1] apply auto[1] apply auto[1]
              apply auto[1] apply(simp add:alloc_memblk_valid_def) apply auto[1]
                apply(simp add:alloc_memblk_valid_def) apply auto[1]
            apply simp using stable_id2 apply auto[1] using stable_id2 apply auto[1] 

          apply(simp add:Mem_pool_alloc_guar_def)
        apply(simp add:Mem_pool_alloc_guar_def)
      apply(simp add:Mem_pool_alloc_guar_def)

    (* IF \<acute>ret t = OK \<or> timeout = NOWAIT \<or> \<acute>ret t = ESIZEERR THEN
        (t \<^enum> \<acute>rf := \<acute>rf(t := True));;
        IF \<acute>ret t = EAGAIN THEN \<acute>ret := \<acute>ret(t := ENOMEM) FI  (*EAGAIN should not export to users*)
      ELSE *)
    apply(rule Cond)
      using mp_alloc_precond1_8_stb apply simp
      
      apply(rule Seq[where mid="mp_alloc_precond1_8_1_1 t p sz timeout"])

      (* (t \<^enum> \<acute>rf := \<acute>rf(t := True));; *)
      apply(simp add:stm_def)
      apply(rule Await) 
        using mp_alloc_precond1_8_1_stb apply auto[1]
        using mp_alloc_precond1_8_1_1_stb apply auto[1]
        apply(rule allI)
        apply(rule Basic)  
          apply(case_tac "mp_alloc_precond1_8_1 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
          apply auto[1] apply clarify
            apply(rule IntI) 
              apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                    gvars_conf_stable_def gvars_conf_def) apply(rule disjI1)
              apply(subgoal_tac "(V,V\<lparr>rf := (rf V)(t := True)\<rparr>)\<in>lvars_nochange1_4all")
                using glnochange_inv0 apply auto[1] 
                apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
            apply(rule IntI) apply(rule IntI) apply(rule IntI) 
              apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                    gvars_conf_stable_def gvars_conf_def)
              apply(subgoal_tac "(V,V\<lparr>rf := (rf V)(t := True)\<rparr>)\<in>lvars_nochange1_4all")
                using glnochange_inv0 apply auto[1] 
                apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
            apply simp
            apply(simp add:alloc_memblk_valid_def) apply simp
          apply(simp add:stable_def)+

      (* IF \<acute>ret t = EAGAIN THEN (*EAGAIN should not export to users*)
          (t \<^enum> \<acute>ret := \<acute>ret(t := ENOMEM))
        FI *)
      apply(rule Cond)
        using mp_alloc_precond1_8_1_1_stb apply auto[1]
        
        (* (t \<^enum> \<acute>ret := \<acute>ret(t := ENOMEM)) *)
        apply(simp add:stm_def)
        apply(rule Await) 
          using mp_alloc_precond1_8_1_2_stb apply auto[1]
          using mp_alloc_precond7_stb apply auto[1]
          apply(rule allI)
          apply(rule Basic)  
            apply(case_tac "mp_alloc_precond1_8_1_2 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
            apply auto[1] apply auto[1] 
              apply(simp add:Mem_pool_alloc_guar_def gvars_conf_stable_def gvars_conf_def lvars_nochange_def)
              apply(rule disjI1)
              apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := ENOMEM)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
              apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := ENOMEM)\<rparr>)\<in>lvars_nochange1_4all")
              using glnochange_inv0 apply auto[1] apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def)
              apply simp
            apply(simp add:stable_def) apply auto[1] 
            apply(simp add:stable_def)

        (* ELSE SKIP *)
        apply(simp add:Skip_def)
        apply(rule Basic) 
          apply auto[1] apply(simp add:Mem_pool_alloc_guar_def) apply auto[1]

          using mp_alloc_precond1_8_1_3_stb apply auto[1]
          using mp_alloc_precond7_stb apply auto[1]

        apply(simp add:Mem_pool_alloc_guar_def)

      (* ELSE
          IF \<acute>ret t = EAGAIN THEN SKIP
          ELSE ... *)
      apply(rule Cond)
        using mp_alloc_precond1_8_2_stb apply simp
        
        apply(simp add:Skip_def)
        apply(rule Basic) apply auto[1] 
          apply(simp add:Mem_pool_alloc_guar_def) apply auto[1]
          using mp_alloc_precond1_8_2_1_stb apply simp 
          using mp_alloc_precond7_stb apply simp

        apply(rule Seq[where mid="mp_alloc_precond1_8_2_2 t p sz timeout"])
        
        using mp_alloc_stm7_lm apply simp

        (* IF \<acute>tmout t \<noteq> FOREVER THEN
            (t \<^enum> \<acute>tmout := \<acute>tmout (t := int (\<acute>endt t) - int \<acute>tick));;
            IF \<acute>tmout t < 0 THEN
              (t \<^enum> \<acute>rf := \<acute>rf(t := True));;
              (t \<^enum> \<acute>ret := \<acute>ret (t := ETIMEOUT))
            FI
          FI *)
        apply(rule Cond)
          using mp_alloc_precond1_8_2_2_stb apply auto[1]
          apply(rule Seq[where mid="mp_alloc_precond1_8_2_4 t p sz timeout"])

          (* (t \<^enum> \<acute>tmout := \<acute>tmout (t := int (\<acute>endt t) - int \<acute>tick));; *)
          apply(unfold stm_def)[1]
          apply(rule Await) 
            using mp_alloc_precond1_8_2_3_stb mp_pred1823_eq apply auto[1]
            using mp_alloc_precond1_8_2_4_stb apply blast
            apply(rule allI)
            apply(rule Basic) 
              apply(case_tac "mp_alloc_precond1_8_2_3 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
              apply auto[1] apply auto[1] 
                apply(simp add:Mem_pool_alloc_guar_def) apply(rule disjI1) 
                apply(simp add:Mem_pool_alloc_guar_def lvars_nochange1_def lvars_nochange_def 
                        gvars_conf_stable_def gvars_conf_def)
                apply(subgoal_tac "(V,V\<lparr>tmout := (tmout V)(t := int (endt V t) - int (tick V))\<rparr>)\<in>lvars_nochange1_4all")
                  using glnochange_inv0 apply auto[1] 
                apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
                apply(subgoal_tac "(V,V\<lparr>tmout := (tmout V)(t := int (endt V t) - int (tick V))\<rparr>)\<in>lvars_nochange1_4all")
                  using glnochange_inv0 apply auto[1] 
                apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def) apply auto[1]
              apply(simp add:stable_def) apply auto[1] apply(simp add:stable_def)
            apply auto[1] 
          (* IF \<acute>tmout t < 0 THEN
                (t \<^enum> \<acute>rf := \<acute>rf(t := True));;
                (t \<^enum> \<acute>ret := \<acute>ret (t := ETIMEOUT))
              FI *) 
          apply(rule Cond)
            using mp_alloc_precond1_8_2_4_stb apply blast
            
            apply(rule Seq[where mid="mp_alloc_precond1_8_2_5 t p sz timeout"])

            apply(unfold stm_def)[1]
            apply(rule Await) 
              using mp_alloc_precond1_8_2_40_stb apply blast
              using mp_alloc_precond1_8_2_5_stb apply blast
              apply(rule allI)
              apply(rule Basic) 
                apply(case_tac "mp_alloc_precond1_8_2_40 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
                apply auto[1] apply auto[1] 
                using mp_alloc_stm8_guar apply simp
                apply(subgoal_tac "(V,V\<lparr>rf := (rf V)(t := True)\<rparr>)\<in>lvars_nochange1_4all")
                  using glnochange_inv0 apply auto[1] 
                apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
                using mp_alloc_stm8_guar apply simp
                apply(subgoal_tac "(V,V\<lparr>rf := (rf V)(t := True)\<rparr>)\<in>lvars_nochange1_4all")
                  using glnochange_inv0 apply auto[1] 
                apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
                using mp_alloc_stm8_guar apply simp
                apply simp apply(simp add:stable_def) apply auto[1] apply(simp add:stable_def) apply auto[1]

            apply(unfold stm_def)[1]
            apply(rule Await) 
              using mp_alloc_precond1_8_2_5_stb apply blast
              using mp_alloc_precond7_stb apply blast
              apply(rule allI)
              apply(rule Basic) 
                apply(case_tac "mp_alloc_precond1_8_2_5 t p sz timeout \<inter> \<lbrace>\<acute>cur = Some t\<rbrace> \<inter> {V} = {}")
                apply auto[1] apply auto[1] 
                using mp_alloc_stm9_guar apply simp
                apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := ETIMEOUT)\<rparr>)\<in>lvars_nochange1_4all")
                  using glnochange_inv0 apply auto[1] 
                apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
                using mp_alloc_stm9_guar apply simp
                apply(subgoal_tac "(V,V\<lparr>ret := (ret V)(t := ETIMEOUT)\<rparr>)\<in>lvars_nochange1_4all")
                  using glnochange_inv0 apply auto[1] 
                apply(simp add:lvars_nochange1_4all_def lvars_nochange1_def lvars_nochange_def)
                apply simp apply(simp add:stable_def) apply auto[1] apply(simp add:stable_def)

            apply(unfold Skip_def)[1]
            apply(rule Basic)
              apply auto[1] 
              prefer 2 using mp_alloc_precond1_8_2_41_stb apply fast
              prefer 2 using mp_alloc_precond7_stb apply blast 
              apply(simp add:Mem_pool_alloc_guar_def) apply auto[1]
            
            apply(simp add:Mem_pool_alloc_guar_def)

          (* ELSE SKIP \<dots> *)
          apply(unfold Skip_def)[1]
            apply(rule Basic)
              apply auto[1] 
              apply(simp add:Mem_pool_alloc_guar_def) apply auto[1]
              using mp_alloc_precond1_8_2_20_stb apply fast
              using mp_alloc_precond7_stb apply blast 

    apply(simp add:Mem_pool_alloc_guar_def)+
done

end