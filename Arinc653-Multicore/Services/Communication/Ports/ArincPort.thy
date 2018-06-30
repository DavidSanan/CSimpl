theory ArincPort
  imports "../../ArincMultiCoreState"
begin
subsection {* Ports *}
text {*
Definition on ports *}


  
   
section {* Rely Guarantee Specification*}   

    
definition Guarantee_port
where
"Guarantee_port i \<equiv>    
  {(x,y). \<exists>x1 y1. 
    x=Normal x1 \<and> y=Normal y1 \<and>
    length (locals_' x1) = length (locals_' y1) \<and>   
    evnt (locals_' x1 !i) = evnt (locals_' y1 !i) \<and> 
    pt (locals_' x1 !i) =  pt (locals_' y1 !i) \<and>
    port_name_' (locals_' x1 !i) = port_name_' (locals_' y1 !i) \<and>
    a_que_aux (locals_' x1 !i) = a_que_aux (locals_' y1 !i) \<and> 
    r_que_aux (locals_' x1 !i) = r_que_aux (locals_' y1 !i) \<and>
    schedule (locals_' x1 !i) =  schedule (locals_' y1 !i) \<and>    
    (* partitions_' x1 = partitions_' y1 \<and> *)
    state_conf x1 = state_conf y1 \<and> 
    timer_' x1 = timer_' y1 \<and>
    (\<forall>j. j\<noteq>i \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and>
    chans (communication_' x1) = chans (communication_' y1) \<and>
    (ports (communication_' x1)\<noteq>ports (communication_' y1) \<longrightarrow> 
      ports_mut (communication_' x1) = i + 1 \<or> ports_mut (communication_' y1) = i + 1) \<and>
    (ports_mut (communication_' x1) \<noteq> ports_mut (communication_' y1) \<longrightarrow>
      (ports_mut (communication_' x1) = 0 \<or> ports_mut (communication_' y1) = 0) \<and>
      (ports_mut (communication_' x1) = i+1 \<or> ports_mut (communication_' y1) = i+1)) \<and>
    (ports (communication_' x1) \<noteq> ports (communication_' y1) \<longrightarrow>
      portid (the ((ports (communication_' x1)) (port_name_' (locals_' x1!i)))) = None \<and>
          ((ports (communication_' y1)) (port_name_' (locals_' x1!i))) = 
            Some \<lparr>portid= Some (fresh_port_id (communication_' x1)),  
                  timer = snd (msg ((locals_' x1)!i))\<rparr>) \<and>
    (\<forall>s. s\<noteq>(port_name_' (locals_' x1!i)) \<longrightarrow> 
         (ports (communication_' x1)) s = (ports (communication_' y1)) s) }      
"   


definition Rely_port
  where
"Rely_port i \<equiv> {(x,y). (\<exists>x1 y1. 
    x=Normal x1 \<and> y = Normal y1 \<and>
    (locals_' x1)!i = (locals_' y1)!i \<and> 
     length (locals_' x1) = length (locals_' y1) \<and>
     (* partitions_' x1 = partitions_' y1 \<and> *)
     (\<forall>j.  (evnt (locals_' x1 !j) = evnt (locals_' y1 !j)) \<and>
            (pt (locals_' x1 !j) = pt (locals_' y1 !j)) \<and> 
            port_name_' (locals_' x1 !j) = port_name_' (locals_' y1 !j) \<and>
            a_que_aux (locals_' x1 !j) = a_que_aux (locals_' y1 !j) \<and> 
            r_que_aux (locals_' x1 !j) = r_que_aux (locals_' y1 !j) \<and>
            schedule (locals_' x1 !j) =  schedule (locals_' y1 !j)) \<and>  
     timer_' x1 = timer_' y1 \<and> 
     state_conf x1 = state_conf y1 \<and>
     chans (communication_' x1) = chans (communication_' y1) \<and>     
    (ports_mut (communication_' x1) = i+1 \<or> ports_mut (communication_' y1) = i+1 \<longrightarrow>
       ports (communication_' x1) = ports (communication_' y1) \<and> 
       ports_mut (communication_' x1) = ports_mut (communication_' y1)) \<and>
     (ports (communication_' x1) \<noteq> ports (communication_' y1) \<longrightarrow>
      (\<exists>j. j\<noteq>i \<and> 
           portid (the((ports (communication_' x1)) (port_name_' (locals_' x1!j)))) = None \<and>
          ((ports (communication_' y1)) (port_name_' (locals_' x1!j))) = 
             Some \<lparr>portid= Some (fresh_port_id (communication_' x1)),  
              timer = snd (msg ((locals_' x1)!j))\<rparr> \<and> 
            (\<forall>s. s\<noteq>(port_name_' (locals_' x1!j)) \<longrightarrow> 
                 (ports (communication_' x1)) s = (ports (communication_' y1)) s  )))   \<and>
    (\<forall>s. (\<nexists>j. j<procs conf \<and> s = (port_name_' (locals_' x1!j))) \<longrightarrow> 
        ports (communication_' x1) s = ports (communication_' y1) s)) \<or> x=y
}    
 "  
  
subsection {*Guarantee is in Rely*}
text{* we prove that Guarantee j is in Rely i for $j\<noteq>i$ *}
 
lemma Guar_Rely_Send_ReceiveP:
"i < n \<Longrightarrow> 
 x < n \<Longrightarrow> x \<noteq> i \<Longrightarrow>
 procs conf = n \<Longrightarrow>
 (a, b) \<in> Guarantee_port x  \<Longrightarrow> 
 (a, b) \<in> Rely_port i"
  proof-
  assume a0:"i<n" and
         a1:"x<n" and
         a2:"x\<noteq>i" and a2':" procs conf = n" and
         a3:"(a,b) \<in> Guarantee_port x"         
 then obtain x1 y1 where
 a3a:"a = Normal x1" and
 a3b:"b = Normal y1" and
  a30:"length (locals_' x1) = length (locals_' y1)" and   
  a3':"evnt (locals_' x1 !x) = evnt (locals_' y1 !x) \<and> 
       pt (locals_' x1 !x) =  pt (locals_' y1 !x) \<and> (* partitions_' x1 = partitions_' y1 \<and>  *)
       a_que_aux (locals_' x1 !x) = a_que_aux (locals_' y1 !x) \<and> 
       r_que_aux (locals_' x1 !x) = r_que_aux (locals_' y1 !x) \<and>
       schedule (locals_' x1 !x) =  schedule (locals_' y1 !x) \<and>  
       port_name_' (locals_' x1 !x) = port_name_' (locals_' y1 !x) \<and>   
       state_conf x1 = state_conf y1 \<and> 
       timer_' x1 = timer_' y1 \<and> 
       chans (communication_' x1) = chans (communication_' y1)" and
  a3c: "(\<forall>j. (j\<noteq>x) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j)"
   unfolding Guarantee_port_def by blast        
  have a3d1:
    "(ports (communication_' x1)\<noteq>ports (communication_' y1) \<longrightarrow> 
       ports_mut (communication_' x1) = x + 1 \<or> ports_mut (communication_' y1) = x + 1)" and
    a3d2:"(ports_mut (communication_' x1) \<noteq> ports_mut (communication_' y1) \<longrightarrow>
      (ports_mut (communication_' x1) = 0 \<or> ports_mut (communication_' y1) = 0) \<and>
      (ports_mut (communication_' x1) = x+1 \<or> ports_mut (communication_' y1) = x+1))" and
    a3d3:"(ports (communication_' x1) \<noteq> ports (communication_' y1) \<longrightarrow>
      portid (the((ports (communication_' x1)) (port_name_' (locals_' x1!x)))) = None \<and>
          ((ports (communication_' y1)) (port_name_' (locals_' x1!x))) = 
             Some \<lparr>portid= Some (fresh_port_id (communication_' x1)),  
              timer = snd (msg ((locals_' x1)!x))\<rparr>) \<and>
    (\<forall>s. s\<noteq>(port_name_' (locals_' x1!x)) \<longrightarrow> 
         (ports (communication_' x1)) s = (ports (communication_' y1)) s)"
    using a3 a3a a3b unfolding Guarantee_port_def by auto    
  then have r1: "
    (locals_' x1)!i = (locals_' y1)!i \<and> 
     length (locals_' x1) = length (locals_' y1) \<and> (* partitions_' x1 = partitions_' y1 \<and>*)
     (\<forall>j.  (evnt (locals_' x1 !j) = evnt (locals_' y1 !j)) \<and>
            (pt (locals_' x1 !j) = pt (locals_' y1 !j)) \<and>
            port_name_' (locals_' x1 !j) = port_name_' (locals_' y1 !j) \<and>
            a_que_aux (locals_' x1 !j) = a_que_aux (locals_' y1 !j) \<and> 
            r_que_aux (locals_' x1 !j) = r_que_aux (locals_' y1 !j) \<and>
            schedule (locals_' x1 !j) =  schedule (locals_' y1 !j)) \<and>  
     timer_' x1 = timer_' y1 \<and> 
     state_conf x1 = state_conf y1 \<and>
     chans (communication_' x1) = chans (communication_' y1)"
    using a30 a3' a3c a2 by metis
  have r2:"(ports_mut (communication_' x1) = i+1 \<or> ports_mut (communication_' y1) = i+1 \<longrightarrow>
       ports (communication_' x1) = ports (communication_' y1) \<and> 
       ports_mut (communication_' x1) = ports_mut (communication_' y1)) "
    using  a2 a3d2 a3d1 by fastforce  
  note r2 = conjI[OF r1 r2]
  have "ports (communication_' x1) \<noteq> ports (communication_' y1) \<longrightarrow>
      (\<exists>j. j\<noteq>i \<and> 
           portid (the((ports (communication_' x1)) (port_name_' (locals_' x1!j)))) = None \<and>
          ((ports (communication_' y1)) (port_name_' (locals_' x1!j))) = 
             Some \<lparr>portid= Some (fresh_port_id (communication_' x1)),  
              timer = snd (msg ((locals_' x1)!j))\<rparr> \<and> 
            (\<forall>s. s\<noteq>(port_name_' (locals_' x1!j)) \<longrightarrow> 
                 (ports (communication_' x1)) s = (ports (communication_' y1)) s  ))"
    using a3d3 a2 by blast
  note r3 = conjI[OF r2 this]
  have "(\<forall>s. (\<nexists>j. j<procs conf \<and> s = (port_name_' (locals_' x1!j))) \<longrightarrow> 
        ports (communication_' x1) s = ports (communication_' y1) s) "
    by (simp add: a1 a2' a3d3)
  note r3 = conjI[OF r3 this]
  then show ?thesis using a3a a3b a3d3 a2 unfolding Rely_port_def      
    by blast
qed

lemma reflexive_Guarantee_Port:
  "i < n \<Longrightarrow>  
     (Normal s, Normal s) \<in> Guarantee_port i"
  unfolding Guarantee_port_def 
  by auto  

  
section {* Property Definitions *}

  
definition Invariant_port 
where
"Invariant_port i p \<equiv>                                         
  {s. state_conf s} \<inter> 
  {s. (\<exists>v.  portid (the(ports (communication_' s) (port_name_' (locals_' s!i)))) = Some v \<and>
            ports (communication_' s) (port_name_' (locals_' s!i)) = Some p)}
"  

definition Create_Port_Some_Value_Pre 
where
"Create_Port_Some_Value_Pre i \<equiv>
   {s. state_conf s} \<inter>  {s. ((snd (msg (locals_' s!i)) > 0) \<and> 
       port_in_part conf (schedule (locals_' s!i)) (port_name_' (locals_' s!i)) \<and>
       evnt (locals_' s!i) = Create_Port) }"

definition Create_Port_Some_Value_Post 
where
"Create_Port_Some_Value_Post i \<equiv>
   {s. state_conf s} \<inter> 
   {s. (\<exists>v p.  portid (the(ports (communication_' s) (port_name_' (locals_' s!i)))) = Some v \<and>
               ports (communication_' s) (port_name_' (locals_' s!i)) = Some p)}"

definition Invariant_port_not_i
where 
   "Invariant_port_not_i p p_n\<equiv>
     {s. state_conf s} \<inter> 
     {s. (\<nexists>j. j<procs conf \<and> p_n=port_name_' (locals_' s!j)) \<longrightarrow>
         (\<exists>v.  portid (the (ports (communication_' s) p_n)) = Some v \<and>
            ports (communication_' s) p_n = Some p) }"
   
definition Invariant_port_comp
  where "Invariant_port_comp p \<equiv> 
  {s. state_conf s} \<inter> 
  {s. \<forall>p_n. (\<exists>v.  portid (the(ports (communication_' s) p_n)) = Some v \<and>
            ports (communication_' s) p_n = Some p)} "

subsection {* lemmas on stability and reflexivity of Rely_port*}
lemma sta_uni:"LocalRG_HoareDef.Sta UNIV (Rely_port i)"
  unfolding Sta_def Rely_port_def by blast
  
lemma sta_ev:"Sta \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace> (Rely_port i)" 
  unfolding Rely_port_def Sta_def by fastforce  
  
lemma sta_invariant_rely_port:       
 "i<procs conf \<Longrightarrow> Sta (Invariant_port i p) (Rely_port i)"
  unfolding Invariant_port_def Rely_port_def Sta_def
  apply clarify
    apply auto
  apply (case_tac "ports (communication_' x') = ports (communication_' y1)")   
    apply auto
  apply (metis Port_data.select_convs(1) option.sel) 
  by (metis option.distinct(1) option.sel) 
    
lemma Sta_inv_ev:"i < Sys_Config.procs conf \<Longrightarrow> 
  Sta ( Invariant_port i p \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace>) (Rely_port i)"
using sta_ev sta_invariant_rely_port by (fastforce intro: Sta_intro)    

lemma Sta_cond:
"Sta (\<lbrace>snd (msg (\<acute>locals ! i)) = 0 \<or> \<not> port_in_part conf (schedule (\<acute>locals ! i)) (port_name_' (\<acute>locals ! i))\<rbrace>)
    (Rely_port i)"
unfolding Sta_def Rely_port_def by force
  
lemma Sta_inv_cond:
"i < Sys_Config.procs conf \<Longrightarrow>
    LocalRG_HoareDef.Sta
     (Invariant_port i p \<inter> \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace> \<inter>
      \<lbrace>snd (msg (\<acute>locals ! i)) = 0 \<or> \<not> port_in_part conf (schedule (\<acute>locals ! i)) (port_name_' (\<acute>locals ! i))\<rbrace>)
     (Rely_port i)"  
using Sta_cond Sta_inv_ev by (fastforce intro: Sta_intro)
    
lemma Sta_not_cond:
 "i < Sys_Config.procs conf \<Longrightarrow> 
  LocalRG_HoareDef.Sta
     (- \<lbrace>snd (msg (\<acute>locals ! i)) = 0 \<or> \<not> port_in_part conf (schedule (\<acute>locals ! i)) (port_name_' (\<acute>locals ! i))\<rbrace>)
     (Rely_port i)"
 unfolding Sta_def Rely_port_def by fastforce  
  
lemma Sta_inv_not_cond:
 "i < Sys_Config.procs conf \<Longrightarrow> 
  LocalRG_HoareDef.Sta
     (Invariant_port i p \<inter> \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace> \<inter>
      - \<lbrace>snd (msg (\<acute>locals ! i)) = 0 \<or> \<not> port_in_part conf (schedule (\<acute>locals ! i)) (port_name_' (\<acute>locals ! i))\<rbrace>)
     (Rely_port i)"
  using Sta_not_cond Sta_inv_ev by (fastforce intro: Sta_intro)

lemma Sta_mut:"i < Sys_Config.procs conf \<Longrightarrow>
    LocalRG_HoareDef.Sta (\<lbrace>ports_mut \<acute>communication = Suc i\<rbrace>) (Rely_port i)"    
 unfolding Sta_def Rely_port_def by fastforce
    
lemma Sta_inv_cond_inv_mut:"i < Sys_Config.procs conf \<Longrightarrow>
    LocalRG_HoareDef.Sta
     (Invariant_port i p \<inter> \<lbrace>evnt (\<acute>locals ! i) = Create_Port\<rbrace> \<inter>
      - \<lbrace>snd (msg (\<acute>locals ! i)) = 0 \<or> \<not> port_in_part conf (schedule (\<acute>locals ! i)) (port_name_' (\<acute>locals ! i))\<rbrace> \<inter>
      \<lbrace>ports_mut \<acute>communication = Suc i\<rbrace>)
     (Rely_port i)"  
  using Sta_not_cond Sta_inv_ev Sta_mut by (fastforce intro: Sta_intro)
    
lemma procs:"i<procs conf \<Longrightarrow>
       state_conf s \<Longrightarrow>
       i<length (locals_' s)"
  unfolding state_conf_def by auto
    
lemma sta_invariant_rely_port_not_i:       
 "i<procs conf \<Longrightarrow> Sta (Invariant_port_not_i p_n p) (Rely_port i)"
  unfolding Invariant_port_not_i_def Rely_port_def Sta_def
  by auto

lemma Sta_inv_ev_not_i:"i < Sys_Config.procs conf \<Longrightarrow> 
  Sta ( Invariant_port_not_i p_n p \<inter> \<lbrace>evnt (\<acute>locals ! i) = ev\<rbrace>) (Rely_port i)"
using sta_ev sta_invariant_rely_port_not_i by (fastforce intro: Sta_intro)    

lemma Sta_inv_cond_not_i:
"i < Sys_Config.procs conf \<Longrightarrow>
    LocalRG_HoareDef.Sta
     (Invariant_port_not_i p_n p \<inter> \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace> \<inter>
      \<lbrace>snd (msg (\<acute>locals ! i)) = 0 \<or> \<not> port_in_part conf (schedule (\<acute>locals ! i)) (port_name_' (\<acute>locals ! i))\<rbrace>)
     (Rely_port i)"  
using Sta_cond Sta_inv_ev_not_i by (fastforce intro: Sta_intro)  
 
lemma Sta_inv_not_cond_not_i:
 "i < Sys_Config.procs conf \<Longrightarrow> 
  LocalRG_HoareDef.Sta
     (Invariant_port_not_i p_n p \<inter> \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace> \<inter>
      - \<lbrace>snd (msg (\<acute>locals ! i)) = 0 \<or> \<not> port_in_part conf (schedule (\<acute>locals ! i)) (port_name_' (\<acute>locals ! i))\<rbrace>)
     (Rely_port i)"
  using Sta_not_cond Sta_inv_ev_not_i by (fastforce intro: Sta_intro)

lemma Sta_inv_cond_inv_mut_not_i:"i < Sys_Config.procs conf \<Longrightarrow>
    LocalRG_HoareDef.Sta
     (Invariant_port_not_i p_n p \<inter> \<lbrace>evnt (\<acute>locals ! i) = Create_Port\<rbrace> \<inter>
      - \<lbrace>snd (msg (\<acute>locals ! i)) = 0 \<or> \<not> port_in_part conf (schedule (\<acute>locals ! i)) (port_name_' (\<acute>locals ! i))\<rbrace> \<inter>
      \<lbrace>ports_mut \<acute>communication = Suc i\<rbrace>)
     (Rely_port i)"  
  using Sta_not_cond Sta_inv_ev_not_i Sta_mut by (fastforce intro: Sta_intro)    
  
end
  