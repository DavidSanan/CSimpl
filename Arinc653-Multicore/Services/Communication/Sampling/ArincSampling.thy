theory ArincSampling
  imports "../../ArincMultiCoreState"
begin
subsection {* channel messages *}



subsection {*definitions and lemmas on constrainings over local and comm fields
             to preserve channel spec*}
text{* preserves\_locals\_constr establishes local variables to the component and the enviroment
       that cannot modified for correctness of the specification 
       locals: evnt (event being executed); pt (port where the operation is carried out);
               and aux_msg (auxiliary variable to verify the queue. This does not have necessary 
               to be for all i'. i\<noteq>i') as reflected by preserves_locals_constr'*}
definition preserves_locals_constr
where
"preserves_locals_constr  \<equiv> 
    {(x,x',i). length (locals_' x) =  length (locals_' x') \<and>
               (\<forall>i'. evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
                                pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                                
                                (a_que_aux ((locals_' x)!i') = a_que_aux ((locals_' x')!i')) \<and>
                                (r_que_aux ((locals_' x)!i') = r_que_aux ((locals_' x')!i')))
   }
"


lemma preserves_locals_D1:
  "(x,x',i)\<in> preserves_locals_constr \<Longrightarrow> 
    length (locals_' x) =  length (locals_' x')
  "
 unfolding preserves_locals_constr_def by auto

lemma preserves_locals_D2:
  "(x,x',i)\<in> preserves_locals_constr \<Longrightarrow> 
     \<forall>i'. evnt ((locals_' x)!i') = evnt ((locals_' x')!i') \<and>
          pt ((locals_' x)!i') = pt ((locals_' x')!i') \<and>                    
           a_que_aux ((locals_' x)!i')  = a_que_aux ((locals_' x')!i') \<and>
           r_que_aux ((locals_' x)!i')  = r_que_aux ((locals_' x')!i') 
  "
unfolding preserves_locals_constr_def by fastforce

lemma preserves_locals_D3:
  "(x,x',i)\<in> preserves_locals_constr \<Longrightarrow> 
     evnt ((locals_' x)!i) = evnt ((locals_' x')!i) \<and>
     pt ((locals_' x)!i) = pt ((locals_' x')!i) 
  "
unfolding preserves_locals_constr_def by auto

lemma preserv_locals_sim_a1: 
  "(x,x',i) \<in> preserves_locals_constr \<Longrightarrow>
   (x',x,i) \<in> preserves_locals_constr"
  unfolding preserves_locals_constr_def by auto


lemma preserv_locals_sim: 
     "(x,x',i) \<in> preserves_locals_constr \<longleftrightarrow>
      (x',x,i) \<in> preserves_locals_constr"
  using preserv_locals_sim_a1 by metis

definition preserves_globals
where
"preserves_globals  \<equiv> 
   {(x,x',ch). (\<forall>ch'. ch\<noteq>ch' \<longrightarrow> (chans (communication_' x) ch') = 
                                  (chans (communication_' x') ch')) \<and>
                ports (communication_' x) = ports (communication_' x') \<and>
                timer_' x = timer_' x'}
"

lemma preserv_globals_a1: 
    "(x,x',ch) \<in> preserves_globals \<Longrightarrow>
     (x',x,ch) \<in> preserves_globals"
  unfolding preserves_globals_def by auto
    
lemma preserv_comm_sim:
   "(x',x,ch) \<in> preserves_globals \<longleftrightarrow>
    (x,x',ch) \<in> preserves_globals"
using preserv_globals_a1
by metis 

lemma preserves_comm_D2:"
       (x,x',ch_id)\<in> preserves_globals \<Longrightarrow>
       \<forall>ch_id'. ch_id\<noteq>ch_id' \<longrightarrow> (chans (communication_' x)) ch_id' =  
                                 (chans (communication_' x')) ch_id'"
unfolding preserves_globals_def
by auto

lemma preserves_comm_D3:"
       (x,x',ch_id)\<in> preserves_globals \<Longrightarrow>
       ports (communication_' x) = ports (communication_' x')"
unfolding preserves_globals_def
  by auto

lemma preserves_comm_D4:"
       (x,x',ch_id)\<in> preserves_globals \<Longrightarrow>
       timer_' x = timer_' x'"
unfolding preserves_globals_def
  by auto    
    

text{* lemmas on modifying the auxiliar set of messages*}

subsection {* Specification of the Rely Guarantee *}

section {* Rely Guarantee Specification*}   

definition "Guarantee_sampling_chan"
where
"Guarantee_sampling_chan x y j \<equiv>    
  let ch = (port_channel conf  (communication_' x) (pt (locals_' x !j))) in
  (channel_get_messages (the (chans (communication_' x) ch)) \<noteq>
    channel_get_messages (the (chans (communication_' y) ch))  \<longrightarrow>   
       p_source conf (communication_' x) (pt (locals_' x !j)) \<and> 
       port_open (communication_' x) (pt (locals_' x !j)) \<and>
       channel_get_messages (the (chans (communication_' y) ch)) =            
         {#msg (locals_' x !j)#} \<and> 
    snd (msg (locals_' x !j)) \<le>   channel_msg_size (get_channel conf ch))                  
"   

definition Guarantee_sampling_com
where
"Guarantee_sampling_com i   \<equiv> 
{(x,y). 
    let pch_id = port_channel conf (communication_' x) (pt (locals_' x !i)) in
    ports (communication_' x) = ports (communication_' y)  \<and>
   ({ch. chans (communication_' x) ch = None} = {ch. chans (communication_' y) ch = None}) \<and>
    ({ch. \<exists>ch1. chans (communication_' x) ch = Some ch1} = 
      {ch. \<exists>ch1. chans (communication_' y) ch = Some ch1}) \<and>
   ((\<exists>ch. chans (communication_' x) pch_id =  Some ch \<and> chan_queuing ch) \<longrightarrow>
     (\<exists>ch. chans (communication_' y) pch_id =  Some ch \<and> chan_queuing ch)) \<and>     
   (\<forall>ch_id. ch_id\<noteq>pch_id \<longrightarrow>
            chans (communication_' x) ch_id = chans (communication_' y) ch_id) \<and>       
     (* in the rely: no one changes the share variable with the mutex *)    
    (chans (communication_' x) pch_id\<noteq> chans (communication_' y) pch_id \<longrightarrow>
      (mut (the (chans (communication_' x) pch_id)) = i + 1 \<or> 
       mut (the (chans (communication_' y) pch_id)) = i + 1) \<and>
       p_sampling conf (communication_' x) (pt (locals_' x !i)) (* \<and>
       port_open (communication_' x) (pt (locals_' x !i)) *)) \<and> 
   (mut (the (chans (communication_' x) pch_id)) \<noteq> 
     mut (the (chans (communication_' y) pch_id)) \<longrightarrow>
      (mut (the (chans (communication_' x) pch_id)) = 0 \<or> 
      mut (the (chans (communication_' y) pch_id)) = 0)) \<and>   
   (* in the rely: preserves changes of shared variables when the mutex is zero or becomes zero*)    
   Guarantee_sampling_chan  x y i   
   }         
"

definition Guarantee_sampling
where
"Guarantee_sampling i   \<equiv> 
 {(x,y). (\<exists>x1 y1.      
    x=Normal x1 \<and> y=Normal y1 \<and> 
    length (locals_' x1) = length (locals_' y1) \<and>   
    (* partitions_' x1 = partitions_' y1 \<and> *)
    evnt (locals_' x1 !i) = evnt (locals_' y1 !i) \<and> 
    pt (locals_' x1 !i) =  pt (locals_' y1 !i) \<and>
    a_que_aux (locals_' x1 !i) = a_que_aux (locals_' y1 !i) \<and> 
    r_que_aux (locals_' x1 !i) = r_que_aux (locals_' y1 !i) \<and>
    schedule (locals_' x1 !i) =  schedule (locals_' y1 !i) \<and>
    (\<forall>j. (j\<noteq>i) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j) \<and>  
    timer_' x1 = timer_' y1 \<and>
    state_conf x1 = state_conf y1 \<and>                                 
    (x1,y1)\<in> Guarantee_sampling_com i    
  )                  
 }  
"

definition Rely_sampling_chan
  where
"Rely_sampling_chan x y i \<equiv>
let ch = (port_channel conf  (communication_' x) (pt (locals_' x !i))) in
    (channel_get_messages (the (chans (communication_' x) ch)) \<noteq>
      channel_get_messages (the (chans (communication_' y) ch))) \<and>
     p_sampling conf  (communication_' x) (pt (locals_' x !i)) \<longrightarrow>      
     (\<exists>j<procs conf. 
        port_open (communication_' x) (pt (locals_' x !j)) \<and>
        p_source conf (communication_' x) (pt (locals_' x !j)) \<and>
        ch =  (port_channel conf (communication_' x) (pt (locals_' x !j))) \<and>
        channel_get_messages (the (chans (communication_' y) ch)) =            
         {#msg (locals_' x !j)#} \<and> 
         snd (msg (locals_' x !j)) \<le>   channel_msg_size (get_channel conf ch) 
        \<and> (\<forall>k. k\<noteq>j \<longrightarrow> locals_' x !k = locals_' y !k))
 "  
                 
definition Rely_sampling_com:: "nat \<Rightarrow> ('b vars_scheme \<times> 'b vars_scheme) set"
where
"Rely_sampling_com i   \<equiv>
 {(x,y).  
   let pch_id = port_channel conf (communication_' x) (pt (locals_' x !i)) in
   Rely_sampling_chan x y i  \<and>
   ports (communication_' x) = ports (communication_' y) \<and>
   {ch. chans (communication_' x) ch = None} = 
     {ch. chans (communication_' y) ch = None} \<and>
   {ch. \<exists>ch1. chans (communication_' x) ch = Some ch1} = 
     {ch. \<exists>ch1. chans (communication_' y) ch = Some ch1} \<and>  
  (\<forall>ch_id.
    ((\<exists>ch. chans (communication_' x) ch_id =  Some ch \<and> chan_queuing ch) \<longrightarrow>
     (\<exists>ch. chans (communication_' y) ch_id =  Some ch \<and> chan_queuing ch))) \<and>            
  ((mut (the (chans (communication_' x) pch_id)) = i + 1 \<or> 
   mut (the (chans (communication_' y) pch_id)) = i + 1)  \<longrightarrow>
      chans (communication_' x) pch_id = chans (communication_' y) pch_id                             
   ) \<and>    
   (\<forall>ch_id. 
      (\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (communication_' x) (pt (locals_' x !j))) \<or>
      ch_id_queuing conf ch_id \<longrightarrow> 
      chans (communication_' x) ch_id = chans (communication_' y) ch_id) \<and>       
   (mut (the (chans (communication_' x) pch_id)) \<noteq> i + 1 \<longrightarrow>
      mut (the (chans (communication_' y) pch_id)) \<noteq> i + 1)
    
 }
"

definition Rely_sampling :: " nat \<Rightarrow> (('c vars_scheme, 'a) xstate \<times> ('c vars_scheme, 'a) xstate) set"
where
"Rely_sampling i   \<equiv>
  {(x,y). ((\<exists>x1 y1. 
           x=Normal x1 \<and> y = Normal y1 \<and>
           (locals_' x1)!i = (locals_' y1)!i \<and> 
           (* (partitions_' x1) = (partitions_' y1) \<and> *)
           length (locals_' x1) = length (locals_' y1) \<and>
           (\<forall>j.  (evnt (locals_' x1 !j) = evnt (locals_' y1 !j)) \<and>
                  (pt (locals_' x1 !j) = pt (locals_' y1 !j)) \<and>
                  a_que_aux (locals_' x1 !i) = a_que_aux (locals_' y1 !i) \<and> 
                  r_que_aux (locals_' x1 !i) = r_que_aux (locals_' y1 !i)) \<and>  
           timer_' x1 = timer_' y1 \<and> 
            state_conf x1 = state_conf y1 \<and>                   
           ((x1,y1)\<in> Rely_sampling_com i)
          ) \<or> x = y)
  }"

      
lemma rely_eq_ports:"(Normal x1, Normal y1) \<in> Rely_sampling i \<Longrightarrow>
       ports (communication_' x1) = ports (communication_' y1) \<and>
       pt (locals_' x1 !i) = pt (locals_' y1 !i)"   
  unfolding Rely_sampling_def Rely_sampling_com_def Let_def by auto

lemma rely_eq_ports1:"(Normal x1,  y) \<in> Rely_sampling i \<Longrightarrow>
       \<exists>y1. y=Normal y1 \<and> ports (communication_' x1) = ports (communication_' y1) \<and>
       pt (locals_' x1 !i) = pt (locals_' y1 !i)"   
  unfolding Rely_sampling_def Rely_sampling_com_def Let_def by auto
    

lemma rely_eq_queue:"
          (p_queuing conf (communication_' x1) (pt (locals_' x1 ! i))) \<Longrightarrow>         
          mut (the (chans (communication_' x1) (port_channel conf (communication_' x1) (pt (locals_' x1 !i))))) = Suc i \<Longrightarrow>  
          (Normal x1, Normal y1) \<in> Rely_sampling i  \<Longrightarrow>
          chans (communication_' x1) (port_channel conf (communication_' x1) (pt (locals_' x1 !i))) = 
          chans (communication_' y1) (port_channel conf (communication_' y1) (pt (locals_' x1 !i)))"
proof-
  assume a0: "(p_queuing conf (communication_' x1) (pt (locals_' x1 ! i)))" and
        a1:"mut (the (chans (communication_' x1) (port_channel conf (communication_' x1) (pt (locals_' x1 !i))))) = Suc i" and
        a2:"(Normal x1, Normal y1) \<in> Rely_sampling i "        
  thus ?thesis unfolding Rely_sampling_def Rely_sampling_com_def Let_def    
    apply simp       
    by (metis (no_types, lifting) port_channl_eq_ports)
qed
  
subsection {* lemmas on reflexivity of Rely_Send*}
  
lemma reflexive_Guarantee_Send:
  "i < n \<Longrightarrow>  
     (Normal s, Normal s) \<in> Guarantee_sampling i"
  unfolding Guarantee_sampling_def Guarantee_sampling_com_def 
            Guarantee_sampling_chan_def
  by auto


  
subsection {*Guarantee is in Rely*}
text{* we prove that Guarantee j is in Rely i for $j\<noteq>i$ *}

lemma Guar_in_Rely_i1:
"i < n \<Longrightarrow>
 x < n \<Longrightarrow>
 x \<noteq> i \<Longrightarrow>
 a = Normal x1 \<Longrightarrow>
 b = Normal y1 \<Longrightarrow>
 \<forall>j<n. x \<noteq> j \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow>
  (locals_' x1)!i = (locals_' y1)!i"
by auto

lemma Guar_in_Rely_i2:
"i < n \<Longrightarrow>
 x < n \<Longrightarrow>
 x \<noteq> i \<Longrightarrow>
 a = Normal x1 \<Longrightarrow>
 b = Normal y1 \<Longrightarrow>
 \<forall>j<n. x \<noteq> j \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow>
 ports (communication_' x1) = ports (communication_' y1) \<Longrightarrow> 
 ports (communication_' x1) =  ports (communication_' y1)
"
by auto

lemma Guar_in_Rely_i3:
"x \<noteq> i \<Longrightarrow> 
 \<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow>   
  (a_que_aux (locals_' x1 !x) ch1 \<noteq> 
   a_que_aux (locals_' y1 !x) ch1 \<or>
   r_que_aux (locals_' x1 !x) ch1 \<noteq> 
   r_que_aux (locals_' y1 !x) ch1 \<longrightarrow>
    mut (the (chans (communication_' x1) ch1)) = x + 1 \<or>
    mut (the (chans (communication_' y1) ch1)) = x + 1 ) \<Longrightarrow>  
 (chans (communication_' x1) ch1\<noteq> 
  chans (communication_' y1) ch1 \<longrightarrow>
      mut (the (chans (communication_' x1) ch1)) = x + 1 \<or> 
      mut (the (chans (communication_' y1) ch1)) = x + 1 ) \<Longrightarrow>    
    (mut (the (chans (communication_' x1) ch1)) \<noteq>
     mut (the (chans (communication_' y1) ch1))) \<longrightarrow>
      (mut (the (chans (communication_' x1) ch1)) = 0 \<or> 
      mut (the (chans (communication_' y1) ch1)) = 0) \<Longrightarrow>  
  ((mut (the (chans (communication_' x1) ch1)) = i + 1 \<or> 
   mut (the (chans (communication_' y1) ch1)) = i + 1)  \<longrightarrow>
      chans (communication_' x1) ch1 =
      chans (communication_' y1) ch1 \<and>
      (\<forall>j. (a_que_aux (locals_' x1 !j) ch1) =  
                   (a_que_aux(locals_' y1 !j)) ch1 \<and>
                   (r_que_aux (locals_' x1 !j) ch1) =  
                   (r_que_aux(locals_' y1 !j)) ch1)                         
           )
"
proof(clarify)
  assume 
         a2:"x \<noteq> i" and                  
         a5:"\<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j" and                             
         a9:"(chans (communication_' x1) ch1\<noteq> 
              chans (communication_' y1) ch1 \<longrightarrow>
                mut (the (chans (communication_' x1) ch1)) = x + 1 \<or> 
                mut (the (chans (communication_' y1) ch1)) = x + 1 )" and
         a10:"(mut (the (chans (communication_' x1) ch1)) \<noteq>
               mut (the (chans (communication_' y1) ch1))) \<longrightarrow>
                  (mut (the (chans (communication_' x1) ch1)) = 0 \<or> 
                   mut (the (chans (communication_' y1) ch1)) = 0)" and 
         a11:" a_que_aux (locals_' x1 ! x) ch1 \<noteq>
               a_que_aux (locals_' y1 ! x) ch1 \<or>
               r_que_aux (locals_' x1 ! x) ch1 \<noteq>
               r_que_aux (locals_' y1 ! x) ch1 \<longrightarrow>
                 mut (the (chans (communication_' x1) ch1)) = x + 1 \<or>
                 mut (the (chans (communication_' y1) ch1)) = x + 1 " and
         a12:"mut (the (chans (communication_' x1) ch1)) = i + 1 \<or>
              mut (the (chans (communication_' y1) ch1)) = i + 1"    
  have "chans (communication_' x1) ch1 = chans (communication_' y1) ch1"
    using   a2   a9 a10  a12 by force  
  also have "(\<forall>j. a_que_aux (locals_' x1 ! j) ch1 = a_que_aux (locals_' y1 ! j) ch1 \<and>
                    r_que_aux (locals_' x1 ! j) ch1 = r_que_aux (locals_' y1 ! j) ch1)"
    using  a2  a5 a11 a12 calculation by auto   
  ultimately show 
   "chans (communication_' x1) ch1 = chans (communication_' y1) ch1 \<and>
    (\<forall>j. a_que_aux (locals_' x1 ! j) ch1 = a_que_aux (locals_' y1 ! j) ch1 \<and>
          r_que_aux (locals_' x1 ! j) ch1 = r_que_aux (locals_' y1 ! j) ch1)" by auto
qed

 lemma guar_in_rely_i5:           
   assumes a0:"j\<noteq>i" and a0':"ch = port_channel conf (communication_' x) (pt (locals_' x !j))" and
     a1:"Guarantee_sampling_chan x y j" and 
     a1':"ports (communication_' x) = ports (communication_' y)" and
    a2:"(chans (communication_' x) ch\<noteq> chans (communication_' y) ch \<longrightarrow>
          (mut (the (chans (communication_' x) ch)) = j + 1 \<or> 
           mut (the (chans (communication_' y) ch)) = j + 1))" and
    a3:"(\<forall>ch_id. ch_id\<noteq>ch \<longrightarrow>
            chans (communication_' x) ch_id = chans (communication_' y) ch_id)" and    
    a5:"\<forall>k. k\<noteq>j \<longrightarrow> locals_' x!k =locals_' y!k" and
    a6:"j<procs conf" 
  shows "Rely_sampling_chan x y i"     
 proof-
   let ?ch_rel = "port_channel conf (communication_' x) (pt (locals_' x !i))"
  {
    assume eq_chan:"
      channel_get_messages (the (chans (communication_' x) ?ch_rel)) \<noteq>
      channel_get_messages (the (chans (communication_' y) ?ch_rel))" and
          p_sampling:"p_sampling conf (communication_' x) (pt (locals_' x !i))"          
   then have eq_port:"port_channel conf (communication_' x) (pt (locals_' x !i)) = 
                      port_channel conf (communication_' x) (pt (locals_' x !j))"
     using a3 a0' by auto 
   have p_q:"p_sampling conf  (communication_' x) (pt (locals_' x !j))" 
     using eq_port p_sampling p_sampling_def by auto       
   then have "
          port_open (communication_' x) (pt (locals_' x ! j)) \<and>
          p_source conf (communication_' x) (pt (locals_' x !j)) \<and>
           ch =  (port_channel conf (communication_' x) (pt (locals_' x !j))) \<and>
        channel_get_messages (the (chans (communication_' y) ch)) =            
         {#msg (locals_' x !j)#} \<and> 
         snd (msg (locals_' x !j)) \<le>   channel_msg_size (get_channel conf ch) 
        \<and> (\<forall>k. k\<noteq>j \<longrightarrow> locals_' x !k = locals_' y !k)"
     using a1 eq_chan p_sampling eq_port p_q  a0' a5
     unfolding Guarantee_sampling_chan_def Let_def by auto   
   note x = this[simplified a0' eq_port[THEN sym]]
   then have ?thesis using  eq_chan p_sampling a5   a6 a0' eq_port 
     unfolding Rely_sampling_chan_def Let_def
     by blast                        
  } thus ?thesis unfolding Rely_sampling_chan_def by fastforce       
qed  
  
lemma Guar_in_Rely_i4:
"i < n \<Longrightarrow>
 x < n \<Longrightarrow>
 x \<noteq> i \<Longrightarrow>
 a = Normal x1 \<Longrightarrow>
 b = Normal y1 \<Longrightarrow>
 \<forall>j. j \<noteq> x \<longrightarrow> locals_' x1 ! j = locals_' y1 ! j \<Longrightarrow> 
 (\<forall>ch. ch \<noteq> ch1 \<longrightarrow>
      chans (communication_' x1) ch = chans (communication_' y1) ch) \<Longrightarrow>
 ((\<exists>ch. chans (communication_' x1) ch1 =  Some ch \<and> chan_queuing ch) \<longrightarrow>
  (\<exists>ch. chans (communication_' y1) ch1 =  Some ch \<and> chan_queuing ch)) \<Longrightarrow>
 (\<forall>ch_id.
     ((\<exists>ch. chans (communication_' x1) ch_id =  Some ch \<and> chan_queuing ch) \<longrightarrow>
      (\<exists>ch. chans (communication_' y1) ch_id =  Some ch \<and> chan_queuing ch)))"
  by metis
 
    
lemma Guarantee_samplingQ:
"i < n \<Longrightarrow> 
 x < n \<Longrightarrow> x \<noteq> i \<Longrightarrow>
 procs conf = n \<Longrightarrow>
 (a, b) \<in> Guarantee_sampling x  \<Longrightarrow> 
 (a, b) \<in> Rely_sampling i"
  proof-
  assume a0:"i<n" and
         a1:"x<n" and
         a2:"x\<noteq>i" and a2':" procs conf = n" and
         a3:"(a,b) \<in> Guarantee_sampling x"         
 then obtain x1 y1 where
a3a:"a = Normal x1" and
 a3b:"b = Normal y1" and
  a30:"length (locals_' x1) = length (locals_' y1)" and   
  a3':"evnt (locals_' x1 !x) = evnt (locals_' y1 !x) \<and> 
       pt (locals_' x1 !x) =  pt (locals_' y1 !x) \<and>
       timer_' x1 = timer_' y1  \<and> (* partitions_' x1 = partitions_' y1 \<and> *)
       a_que_aux (locals_' x1 !i) = a_que_aux (locals_' y1 !i) \<and> 
       r_que_aux (locals_' x1 !i) = r_que_aux (locals_' y1 !i) \<and>
       schedule (locals_' x1 !i) =  schedule (locals_' y1 !i) \<and>
       state_conf x1 = state_conf y1 " and
  a3c: "(\<forall>j. (j\<noteq>x) \<longrightarrow> (locals_' x1)!j = (locals_' y1)!j)"
   unfolding Guarantee_sampling_def by fastforce     
  then have a3'':"(x1,y1)\<in> Guarantee_sampling_com x"
    using  a3 unfolding Guarantee_sampling_def by auto
  let ?pch_id = "(port_channel conf (communication_' x1) (pt (locals_' x1 !x)))"
  note g1 = case_prodD[OF CollectD[OF a3''[simplified Guarantee_sampling_com_def Let_def]]]
  then have
  g1:"\<forall>ch_id. ch_id\<noteq>(port_channel conf (communication_' x1) (pt (locals_' x1 !x))) \<longrightarrow>
            chans (communication_' x1) ch_id = chans (communication_' y1) ch_id" and     
  g2:"(\<forall>ch_id. ch_id\<noteq>?pch_id \<longrightarrow>
         chans (communication_' x1) ch_id = chans (communication_' y1) ch_id) \<and>                
    (chans (communication_' x1) ?pch_id\<noteq> chans (communication_' y1) ?pch_id \<longrightarrow>
      (mut (the (chans (communication_' x1) ?pch_id)) = x + 1 \<or> 
       mut (the (chans (communication_' y1) ?pch_id)) = x + 1) \<and>
       p_sampling conf (communication_' x1) (pt (locals_' x1 !x)) (* \<and>
       port_open (communication_' x1) (pt (locals_' x1 !x))*)) \<and> 
   (mut (the (chans (communication_' x1) ?pch_id)) \<noteq> 
     mut (the (chans (communication_' y1) ?pch_id)) \<longrightarrow>
      (mut (the (chans (communication_' x1) ?pch_id)) = 0 \<or> 
      mut (the (chans (communication_' y1) ?pch_id)) = 0))" 
    unfolding Guarantee_sampling_com_def Let_def
    by auto      
   have"ports (communication_' x1) = ports (communication_' y1) \<and>
   ({ch. chans (communication_' x1) ch = None} = 
      {ch. chans (communication_' y1) ch = None}) \<and>
    ({ch. \<exists>ch1. chans (communication_' x1) ch = Some ch1} = 
      {ch. \<exists>ch1. chans (communication_' y1) ch = Some ch1})"    
    using  a3'' unfolding Guarantee_sampling_com_def Let_def
    by clarify
   moreover have eq_port_channel:"(port_channel conf (communication_' x1) (pt (locals_' x1 !x))) =
                         (port_channel conf (communication_' y1) (pt (locals_' x1 !x)))"
   using calculation by (simp add: port_channl_eq_ports)
   moreover have 
    "(\<forall>ch_id.
      ((\<exists>ch. chans (communication_' x1) ch_id =  Some ch \<and> chan_queuing ch) \<longrightarrow>
      (\<exists>ch. chans (communication_' y1) ch_id =  Some ch \<and> chan_queuing ch)))"
    using a3 a3' a3'' Guar_in_Rely_i4[OF a0 a1 a2 a3a a3b a3c] 
    unfolding Guarantee_sampling_com_def Let_def by auto
  moreover have "(mut (the (chans (communication_' x1) (port_channel conf (communication_' x1) (pt (locals_' x1 !i))))) = i + 1 \<or> 
   mut (the (chans (communication_' y1) (port_channel conf (communication_' x1) (pt (locals_' x1 !i))))) = i + 1)  \<longrightarrow>
      chans (communication_' x1) (port_channel conf (communication_' x1) (pt (locals_' x1 !i))) =
      chans (communication_' y1) (port_channel conf (communication_' x1) (pt (locals_' x1 !i)))
   " using g1 g2 a2 a3c
    by (metis (no_types, lifting) add_right_cancel zero_eq_add_iff_both_eq_0 zero_neq_one)
  moreover have "(\<forall>ch_id. 
      (\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (communication_' x1) (pt (locals_' x1 !j))  (* \<and> 
           port_open (communication_' x) (pt (locals_' x ! j)) *) ) \<or>
      ch_id_queuing conf ch_id \<longrightarrow> 
      chans (communication_' x1) ch_id = chans (communication_' y1) ch_id)"
    unfolding Guarantee_sampling_com_def Let_def  
    by (metis a1 a2' g2 not_ch_queuing_sampling p_sampling_def) 
  moreover have G:"Guarantee_sampling_chan x1  y1 x" using a3'' 
    unfolding Guarantee_sampling_com_def Let_def
    by clarsimp
  then have "Rely_sampling_chan x1 y1 i" 
    unfolding Guarantee_sampling_chan_def  Let_def using a2 G a3c g1 g2 a2' 
      eq_port_channel a1 guar_in_rely_i5[OF a2 _  G _  _ _ a3c] g1 g2  calculation(1)
    by simp  
  moreover have 
    "(mut (the (chans (communication_' x1) (port_channel conf (communication_' x1) (pt (locals_' x1 ! i))))) \<noteq>
         i + 1 \<longrightarrow>
     mut (the (chans (communication_' y1) (port_channel conf (communication_' x1) (pt (locals_' x1 ! i))))) \<noteq>
     i + 1)"
    using calculation(4) g1 by metis
  ultimately have "(x1,y1)\<in>Rely_sampling_com i"
    unfolding Rely_sampling_com_def Let_def by fastforce    
  thus ?thesis using a2 a3a a3b a30 a3' a3c   unfolding Rely_sampling_def
   by auto
qed
    
section {* Property Definitions *}
 

subsection {* lemmas on stability and reflexivity of Rely_Send*}

lemma rely_state_conf:
  assumes a1:"(Normal x', Normal y') \<in> Rely_sampling i" and
          a2:"state_conf x'" 
        shows"state_conf y'"
  using  a1 a2 unfolding state_conf_def Rely_sampling_def  by auto
    


 lemma pre_state_com:
   "\<forall>ch_id. ch_id\<noteq> ch \<longrightarrow>
      chans (communication_' s) ch_id  = chans (communication_' s') ch_id  \<Longrightarrow> 
    (chans (communication_' s) ch \<noteq> chans (communication_' s') ch) \<longrightarrow>
     (\<forall>chs. chans (communication_' s) ch = Some chs \<longrightarrow>
       (\<exists>chs'. chans (communication_' s') ch = Some chs' \<and> chan_queuing chs = chan_queuing chs')) \<Longrightarrow>
    ports (communication_' s) = ports (communication_' s')  \<Longrightarrow>
   length (locals_' s) =  length (locals_' s') \<Longrightarrow>   
    state_conf s \<Longrightarrow>
    state_conf  s'"    
  unfolding  state_conf_def port_exists_def
  apply auto
     apply metis
    apply(case_tac "(channel_id cha) = ch")
    by auto
    
    
 subsection {* Stability *} 
lemma sta_uni:"LocalRG_HoareDef.Sta UNIV (Rely_sampling i)"
  unfolding Sta_def Rely_sampling_def by blast
    
lemma stable_state_conf:"i < Sys_Config.procs conf \<Longrightarrow>      
      LocalRG_HoareDef.Sta {s. state_conf s}  (Rely_sampling i)"
  unfolding state_conf_def Rely_sampling_def Sta_def
  by fastforce
    
definition samp_spec
where
"samp_spec ch_id s \<equiv> 
   \<exists>ch. chans (communication_' s) ch_id = Some ch \<and> 
        ch_id_sampling conf ch_id \<and> (\<not> channel_empty (communication_' s) ch_id)       
"

definition Invariant_samp_spec
where
"Invariant_samp_spec  i \<equiv>                                         
  {s. state_conf s} \<inter> {s. samp_spec (port_channel conf (communication_' s) (pt (locals_' s !i))) s}
" 

definition Invariant_samp_spec_not_i
where 
   "Invariant_samp_spec_not_i ch_id\<equiv>
     {s. state_conf s} \<inter> 
     {s. (\<nexists>j. j<procs conf \<and> 
              ch_id = port_channel conf (communication_' s) (pt (locals_' s !j))) \<longrightarrow>
         samp_spec ch_id s }"
    
definition pre_s_ev_read
  where
"pre_s_ev_read i \<equiv> \<lbrace>evnt (\<acute>locals ! i) = Read_Message_S\<rbrace> \<inter> Invariant_samp_spec i"

definition pre_s_ev_write
  where
"pre_s_ev_write i \<equiv> \<lbrace>evnt (\<acute>locals ! i) = Write_Message_S\<rbrace>"

definition pre_s_write
  where
"pre_s_write i \<equiv> 
   \<lbrace>evnt (\<acute>locals ! i) = Write_Message_S \<and> 
      ((\<not> (p_sampling conf \<acute>communication (pt (\<acute>locals!i)))) \<or>  
       (\<not> (p_source conf \<acute>communication (pt (\<acute>locals!i)))) \<or>
       (\<not> port_id_in_part conf \<acute>communication (current (schedule (\<acute>locals!i))) (pt (\<acute>locals!i))) \<or> 
       ( \<not> port_open \<acute>communication (pt (\<acute>locals!i))) \<or>
       ( \<not> (snd (msg (\<acute>locals!i)) \<le> port_max_size conf \<acute>communication (pt (\<acute>locals!i)))) \<or>   
       ( \<not> (snd (msg (\<acute>locals!i)) > 0)))\<rbrace>"

definition pre_s_read
  where
"pre_s_read i \<equiv> 
   \<lbrace>evnt (\<acute>locals ! i) = Read_Message_S \<and> 
      ((\<not> (p_queuing conf \<acute>communication (pt (\<acute>locals!i)))) \<or>  
       (\<not> (p_destination conf \<acute>communication (pt (\<acute>locals!i)))) \<or>
       (\<not> port_id_in_part conf \<acute>communication (current (schedule (\<acute>locals!i))) (pt (\<acute>locals!i))) \<or> 
       ( \<not> port_open \<acute>communication (pt (\<acute>locals!i)))  \<or>
       \<acute>timer - (port_get_msg_tim  conf \<acute>communication (pt (\<acute>locals!i))) > 
          port_refresh_tim conf \<acute>communication (pt (\<acute>locals!i)))\<rbrace>"

definition Inv_QueCom
where
"Inv_QueCom   \<equiv> {s. state_conf s}   \<inter> {s. \<forall>ch_id. samp_spec ch_id s}"

definition post_msg_not_empty
  where
"post_msg_not_empty i \<equiv> {s. s \<in> Invariant_samp_spec i}"    
  
 
lemma sta_ev:"Sta \<lbrace>evnt (\<acute>locals ! i) = x\<rbrace> (Rely_sampling i)" 
  unfolding Rely_sampling_def Sta_def by auto

lemma sta_invariant_rely_send:       
 "i<procs conf \<Longrightarrow> Sta (Invariant_samp_spec  i) (Rely_sampling i)"
unfolding Invariant_samp_spec_def Sta_def 
proof clarify  
  fix y x'    
  let ?ch_id = "port_channel conf (communication_' (x'::'a vars_scheme)) (pt (locals_' x' ! i))"
  assume a0':"i< procs conf" and a0: "state_conf x'" and         
         a2:"samp_spec ?ch_id x'" and         
         a3:"(Normal x', (y::('a vars_scheme, 'b) xstate)) \<in> Rely_sampling i"   
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_sampling_def by auto 
  have i_len:"i<length (locals_' x')" 
    using a0 a0' a2 unfolding state_conf_def by fastforce   
  have procs_len:"procs conf = length (locals_' x')"
        using a0 a0' a2  unfolding state_conf_def by fastforce
  have len:"length (locals_' x') = length (locals_' y')" 
    using y a3 unfolding Rely_sampling_def by auto
  have pt:"pt ((locals_' x')!i) = pt ((locals_' y')!i)"
    using y a3 unfolding Rely_sampling_def by auto
  have eq_port:"?ch_id  = port_channel conf (communication_' y') (pt (locals_' x' ! i))"
    using a3 y port_channl_eq_ports unfolding Rely_sampling_def Rely_sampling_com_def Let_def
    by auto 
  have chan:"(channel_get_messages (the (chans (communication_' x') ?ch_id)) \<noteq>
      channel_get_messages (the (chans (communication_' y') ?ch_id))) \<and>
        p_sampling conf  (communication_' x') (pt (locals_' x' !i)) \<longrightarrow>
        (\<exists>j. channel_get_messages (the (chans (communication_' y') ?ch_id)) =            
            {#msg (locals_' x' !j)#})"
    using a3 y unfolding Rely_sampling_def Rely_sampling_com_def Rely_sampling_chan_def Let_def
    by blast  
  have "samp_spec (port_channel conf (communication_' y') (pt (locals_' y' ! i))) y'"    
  proof-
    {     
      have b0:"\<exists>ch'. chans (communication_' y') (port_channel conf (communication_' y') (pt (locals_' y' ! i))) = Some ch'"
        using a2 a0 a3 y eq_port pt unfolding samp_spec_def 
          
        apply auto
        apply (frule rely_state_conf,assumption)
        using ch_id_sampling_def state_conf_def by fastforce                  
    have b1:"ch_id_sampling conf (port_channel conf (communication_' y') (pt (locals_' y' ! i)))"
      using a2 unfolding samp_spec_def
      by (metis eq_port pt)      
    have b2:" \<not> channel_empty (communication_' y') (port_channel conf (communication_' y') (pt (locals_' y' ! i)))"
      using a3 a2 eq_port pt chan
      unfolding samp_spec_def channel_empty_def channel_get_bufsize_def  p_sampling_def
        by fastforce        
    have ?thesis using conjI[OF conjI[OF b0 b1] b2] unfolding samp_spec_def by auto
   } thus ?thesis by auto
 qed   
 then show "\<exists>y'. y = Normal y' \<and>
            y' \<in> Collect state_conf \<inter> 
           {s. samp_spec (port_channel conf (communication_' s) (pt (locals_' s ! i))) s}" 
    using a0 a3 y rely_state_conf  state_conf_def by blast
qed
  
lemma sta_invariant_samp_spec_not_i:       
 "i<procs conf \<Longrightarrow> Sta (Invariant_samp_spec_not_i  ch_id) (Rely_sampling i)"
unfolding Invariant_samp_spec_not_i_def Sta_def 
proof clarify  
  fix y x'      
  assume a0':"i< procs conf" and a0: "state_conf x'" and         
         a2:"\<not> (\<exists>j<Sys_Config.procs conf. ch_id = port_channel conf (communication_' x') (pt (locals_' x' ! j))) \<longrightarrow>
              samp_spec ch_id x'" and         
         a3:"(Normal x', (y::('a vars_scheme, 'b) xstate)) \<in> Rely_sampling i"   
  then obtain y' where y:"y=Normal y'" 
    unfolding Rely_sampling_def by auto 
  then have eq_ports: "ports (communication_' x') = ports (communication_' y')" 
    using a3 unfolding Rely_sampling_def Rely_sampling_com_def Let_def by auto   
  have "state_conf y'"
    using a0 a3 rely_state_conf y by auto
  moreover {
    assume "\<not> (\<exists>j<Sys_Config.procs conf.
                ch_id = port_channel conf (communication_' y') (pt (locals_' y' ! j)))"
    then have no_j_x:"(\<nexists>j. j<procs conf \<and> ch_id = port_channel conf (communication_' x') (pt (locals_' x' !j)))" 
      using y a3 port_channl_eq_ports[OF eq_ports] 
      unfolding Rely_sampling_def by auto
    then have "chans (communication_' x') ch_id = chans (communication_' y') ch_id"
      using a3 y port_channl_eq_ports[OF eq_ports] 
      unfolding Rely_sampling_def Rely_sampling_com_def Let_def by blast
    then have "samp_spec ch_id y'" using a2 no_j_x y a3 port_channl_eq_ports[OF eq_ports]  
      unfolding samp_spec_def Rely_sampling_def
      by (simp add: channel_empty_def)        
  }      
  ultimately show 
    "\<exists>y'. y = Normal y' \<and>
          y' \<in> Collect state_conf \<inter>
               {s. \<not> (\<exists>j<Sys_Config.procs conf.
                             ch_id = port_channel conf (communication_' s) (pt (locals_' s ! j))) \<longrightarrow>
                      samp_spec ch_id s}"
    by (simp add: y)    
qed  
  
lemma sta_not_event:"LocalRG_HoareDef.Sta (-\<lbrace>evnt (\<acute>locals ! i) = x\<rbrace>) (Rely_sampling i)"
  unfolding Rely_sampling_def Rely_sampling_com_def Sta_def
  by fastforce    
    
lemma sta_not_event_inv:
  "i < Sys_Config.procs conf \<Longrightarrow>
    LocalRG_HoareDef.Sta (Invariant_samp_spec i \<inter> -\<lbrace>evnt (\<acute>locals ! i) = x\<rbrace>) (Rely_sampling i) "   
   using sta_not_event sta_invariant_rely_send by (fastforce intro:Sta_intro)
  
end
  