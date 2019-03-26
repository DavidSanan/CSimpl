theory mbus
imports "PiCore.PiCore_RG_Invariant"
begin

(******************************************************
         a message bus framework

    --------      -------      ------
    | s1   |      |  s2 |      | s3 |
    |______|      |_____|      |____|
        \<parallel>            \<parallel>            \<parallel>
        \<parallel>            \<parallel>            \<parallel>
<=======b1=====b2=====b3====b4====b5===========> message bus
               \<parallel>            \<parallel>
               \<parallel>            \<parallel>
           --------      -------      
           | s4   |      |  s5 |     
           |______|      |_____|     

buffer: 1-writer-n-readers

******************************************************)

(*
(* definition of a message-based system *)
record ('buf,'sys,'l,'k,'s,'prog) mbus_sys = 
  buf_writer :: "'buf \<Rightarrow> 'sys"                       (* configured writer of each buf *)
  buf_readers :: "'buf \<Rightarrow> 'sys set"                  (* configured readers of each buf *)
  sys_cond :: "'sys \<Rightarrow> ('l,'k,'s,'prog) rgformula_es"   (* RG spec of each system *)
  inv :: "'s \<Rightarrow> bool"                                (* the invariant that the system should preserve *)
*)

locale msg_bus = event_hoare ptran petran fin_com cpts_p cpts_of_p prog_validity assume_p commit_p rghoare_p
for ptran :: "'Env \<Rightarrow> (('prog \<times> 's) \<times> 'prog \<times> 's) set" 
and petran :: "'Env \<Rightarrow> ('s,'prog) pconf \<Rightarrow> ('s,'prog) pconf \<Rightarrow> bool" 
and fin_com :: "'prog"
and cpts_p :: "'Env \<Rightarrow> ('s,'prog) pconfs set"
and cpts_of_p :: "'Env \<Rightarrow> 'prog \<Rightarrow> 's \<Rightarrow> (('s,'prog) pconfs) set"
and prog_validity :: "'Env \<Rightarrow> 'prog \<Rightarrow> 's set \<Rightarrow> ('s \<times> 's) set \<Rightarrow> ('s \<times> 's) set \<Rightarrow> 's set \<Rightarrow> bool" 
and assume_p :: "'Env \<Rightarrow> ('s set \<times> ('s \<times> 's) set) \<Rightarrow> (('s,'prog) pconfs) set"
and commit_p :: "'Env \<Rightarrow> (('s \<times> 's) set \<times> 's set) \<Rightarrow> (('s,'prog) pconfs) set"
and rghoare_p :: "'Env \<Rightarrow> ['prog, 's set, ('s \<times> 's) set, ('s \<times> 's) set, 's set] \<Rightarrow> bool"
+
fixes buf_writer :: "'buf \<Rightarrow> 'sys"          (* configured writer of each buf *)
fixes buf_readers :: "'buf \<Rightarrow> 'sys set"     (* configured readers of each buf *)
fixes whole_sys_spec :: "'sys \<Rightarrow> ('l,'sys,'s,'prog) rgformula_es"   (* RG spec of each system *)
fixes buf_msg :: "'s \<Rightarrow> ('buf \<Rightarrow> 'm)"       (* state of bufs: the msg in each buf. 'm is the type of messages *)
fixes local_vars :: "'s \<Rightarrow> 'sys \<Rightarrow> 'v"      (* local vars of each system. 'v is the type of local vars *)
fixes inv :: "'s \<Rightarrow> bool"                   (* the invariant that the system should preserve *)
begin

definition "get_wrt_bufs sys \<equiv> {b. buf_writer b = sys}"

definition "get_rd_bufs sys \<equiv> {b. sys \<in> buf_readers b}"

definition buf_stb :: "'buf \<Rightarrow> ('s \<times> 's) set"
where "buf_stb b \<equiv> {(s,t). \<forall>b'\<noteq>b. buf_msg s b' = buf_msg t b'}"

definition bufs_stb :: "'buf set \<Rightarrow> ('s \<times> 's) set"
where "bufs_stb bs \<equiv> {(s,t). \<forall>b'. b' \<in> bs \<longrightarrow> buf_msg s b' = buf_msg t b'}"

definition bufs_stb_cpl :: "'buf set \<Rightarrow> ('s \<times> 's) set"
where "bufs_stb_cpl bs \<equiv> {(s,t). \<forall>b'. b' \<notin> bs \<longrightarrow> buf_msg s b' = buf_msg t b'}"

definition assm_bufs_stb_sys :: "'sys \<Rightarrow> ('s \<times> 's) set"
where "assm_bufs_stb_sys sys \<equiv> bufs_stb (get_wrt_bufs sys)"

definition guar_bufs_stb_sys :: "'sys \<Rightarrow> ('s \<times> 's) set"
where "guar_bufs_stb_sys sys \<equiv> bufs_stb_cpl (get_wrt_bufs sys)"

definition assm_lvars_stb_sys :: "'sys \<Rightarrow> ('s \<times> 's) set"
where "assm_lvars_stb_sys sys \<equiv> {(s,t). local_vars s sys = local_vars t sys}"

definition guar_lvars_stb_sys :: "'sys \<Rightarrow> ('s \<times> 's) set"
where "guar_lvars_stb_sys sys \<equiv> {(s,t). \<forall>sys'\<noteq>sys. local_vars s sys' = local_vars t sys'}"

(*
definition inv_stb :: "('s \<times> 's) set"
where "inv_stb \<equiv> {(s,t). inv s \<longrightarrow> inv t}"
*)

lemma guar_in_rely_bufs: "sys1 \<noteq> sys2 \<Longrightarrow> guar_bufs_stb_sys sys1 \<subseteq> assm_bufs_stb_sys sys2"
apply(simp add:assm_bufs_stb_sys_def guar_bufs_stb_sys_def bufs_stb_def bufs_stb_cpl_def get_wrt_bufs_def)
by auto

lemma guar_in_rely_lvars: "sys1 \<noteq> sys2 \<Longrightarrow> guar_lvars_stb_sys sys1 \<subseteq> assm_lvars_stb_sys sys2"
apply(simp add:assm_lvars_stb_sys_def guar_lvars_stb_sys_def)
by auto

end (* end of locale msg_bus *)

locale msg_bus_rg = msg_bus ptran petran fin_com cpts_p cpts_of_p prog_validity 
  assume_p commit_p rghoare_p buf_writer buf_readers whole_sys_spec buf_msg local_vars inv
for ptran :: "'Env \<Rightarrow> (('prog \<times> 's) \<times> 'prog \<times> 's) set" 
and petran :: "'Env \<Rightarrow> ('s,'prog) pconf \<Rightarrow> ('s,'prog) pconf \<Rightarrow> bool" 
and fin_com :: "'prog"
and cpts_p :: "'Env \<Rightarrow> ('s,'prog) pconfs set"
and cpts_of_p :: "'Env \<Rightarrow> 'prog \<Rightarrow> 's \<Rightarrow> (('s,'prog) pconfs) set"
and prog_validity :: "'Env \<Rightarrow> 'prog \<Rightarrow> 's set \<Rightarrow> ('s \<times> 's) set \<Rightarrow> ('s \<times> 's) set \<Rightarrow> 's set \<Rightarrow> bool" 
and assume_p :: "'Env \<Rightarrow> ('s set \<times> ('s \<times> 's) set) \<Rightarrow> (('s,'prog) pconfs) set"
and commit_p :: "'Env \<Rightarrow> (('s \<times> 's) set \<times> 's set) \<Rightarrow> (('s,'prog) pconfs) set"
and rghoare_p :: "'Env \<Rightarrow> ['prog, 's set, ('s \<times> 's) set, ('s \<times> 's) set, 's set] \<Rightarrow> bool"
and buf_writer :: "'buf \<Rightarrow> 'sys"          (* configured writer of each buf *)
and buf_readers :: "'buf \<Rightarrow> 'sys set"     (* configured readers of each buf *)
and whole_sys_spec :: "'sys \<Rightarrow> ('l,'sys,'s,'prog) rgformula_es"   (* RG spec of each system *)
and buf_msg :: "'s \<Rightarrow> ('buf \<Rightarrow> 'm)"       (* state of bufs: the msg in each buf. 'm is the type of messages *)
and local_vars :: "'s \<Rightarrow> 'sys \<Rightarrow> 'v"      (* local vars of each system. 'v is the type of local vars *)
and inv :: "'s \<Rightarrow> bool"                   (* the invariant that the system should preserve *)
+
fixes init :: "'s set"
assumes gcond : "\<forall>sys. Guar\<^sub>e\<^sub>s (whole_sys_spec sys) \<subseteq> (guar_bufs_stb_sys sys \<inter> guar_lvars_stb_sys sys)"
assumes rcond : "\<forall>sys. (assm_bufs_stb_sys sys \<inter> assm_lvars_stb_sys sys) \<subseteq> Rely\<^sub>e\<^sub>s (whole_sys_spec sys)"
assumes syssat: "\<forall>sys. \<Gamma> \<turnstile> fst (whole_sys_spec sys) sat\<^sub>s 
                            [Pre\<^sub>e\<^sub>s  (whole_sys_spec sys), 
                             Rely\<^sub>e\<^sub>s (whole_sys_spec sys), 
                             Guar\<^sub>e\<^sub>s (whole_sys_spec sys), 
                             Post\<^sub>e\<^sub>s (whole_sys_spec sys)]"
assumes inv_stb_rely: "\<forall>sys. stable_e (Collect inv) (Rely\<^sub>e\<^sub>s (whole_sys_spec sys))"
assumes inv_stb_guar: "\<forall>sys. stable_e (Collect inv) (Guar\<^sub>e\<^sub>s (whole_sys_spec sys))"
assumes init: "\<forall>sys. init \<subseteq> Pre\<^sub>e\<^sub>s  (whole_sys_spec sys)"
assumes init_inv: "init \<subseteq> (Collect inv)"
begin

definition "P \<equiv> (\<Inter>sys. Pre\<^sub>e\<^sub>s  (whole_sys_spec sys))"
definition "R \<equiv> (\<Inter>sys. Rely\<^sub>e\<^sub>s (whole_sys_spec sys))"
definition "G \<equiv> (\<Union>sys. Guar\<^sub>e\<^sub>s (whole_sys_spec sys))"
definition "Q \<equiv> (\<Union>sys. Post\<^sub>e\<^sub>s (whole_sys_spec sys))"

lemma inv_stb_R: "stable_e (Collect inv) R"
  apply(simp add:R_def) using rcond inv_stb_rely 
by(simp add: stable_e_def)

lemma inv_stb_G: "stable_e (Collect inv) G"
  apply(simp add:G_def) using gcond inv_stb_guar 
  apply(simp add: stable_e_def) 
by auto

lemma wholesys_sat_RG: "\<Gamma> \<turnstile> whole_sys_spec SAT [P, R, G, Q]"
apply(rule ParallelESys)
  using syssat apply fast
  apply(simp add:P_def) apply auto[1]
  apply(simp add:R_def) apply auto[1]
  using gcond rcond guar_in_rely_bufs guar_in_rely_lvars apply fast
  apply(simp add:G_def) apply auto[1]
  apply(simp add:Q_def) apply auto[1]
done

lemma "invariant_presv_pares \<Gamma> inv (paresys_spec whole_sys_spec) init R"
apply(rule invariant_theorem[of \<Gamma> whole_sys_spec init R G Q inv])
  using wholesys_sat_RG[of \<Gamma> ] ParallelESys_conseq[of init P R R G G Q Q \<Gamma> whole_sys_spec] init P_def apply auto[1]
  using inv_stb_R apply fast
  using inv_stb_G apply fast
  using init_inv apply fast
done

end (* end of locale msg_bus *)

end