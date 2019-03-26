(*
Created by Yongwang Zhao (zhaoyongwang@gmail.com, zhaoyw@buaa.edu.cn)
School of Computer Science & Engineering, Beihang University, China
*)

section \<open>Formal Specification and Reasoning of an Interruptable Controller for Stepper Motor\<close>

theory IRQStepperMotor
imports "../../Adapter_SIMP/picore_SIMP_lemma"
begin

subsection \<open>functional specification\<close>

datatype Device = Ctrl | Radar | PIC

datatype Irq = C | R

record State = stack :: "Irq list"
               iflag :: bool
               car_pos :: int
               obstacle_pos :: "int list"
               i :: int
               pos_aux :: int
               obst_pos_aux :: "int list"
               

datatype EL = ForwardH | BackwardH | ObstacleH | IRQsE

print_theorems

datatype Parameter = Irq Irq | Integer int | Str string | Natural nat


type_synonym EventLabel = "EL \<times> (Parameter list \<times> Device)"

definition get_evt_label :: "EL \<Rightarrow> Parameter list \<Rightarrow> Device \<Rightarrow> EventLabel" ("_ _ @ _" [0,0,0] 20)
  where "get_evt_label el ps k \<equiv> (el,(ps,k))"

definition iret :: "State com" 
  where "iret \<equiv> \<acute>stack := tl \<acute>stack"

definition push :: "Irq \<Rightarrow> State com" 
  where "push d \<equiv> \<acute>stack := d # (\<acute>stack)"

definition cli :: "State com" 
  where "cli \<equiv> \<acute>iflag := False"

definition sti :: "State com" 
  where "sti \<equiv> \<acute>iflag := True"

definition stm :: "Irq \<Rightarrow> State com \<Rightarrow> State com" ("_ \<^enum> _")
  where "stm d p \<equiv> AWAIT hd \<acute>stack = d THEN p END"

definition willcollide :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool"
  where "willcollide s t l \<equiv> find (\<lambda>x. s \<le> x \<and> x \<le> t) l = None"

definition collide :: "'a \<Rightarrow> 'a list \<Rightarrow> bool"
  where "collide pos l \<equiv> find (\<lambda>x. x = pos) l \<noteq> None"

(*
simulating the interrupt happening to PIC 
*)
definition IRQs :: "Irq \<Rightarrow> (EventLabel, Device, State, State com option) event" 
  where "IRQs d \<equiv> 
    EVENT IRQsE [Irq d] @ PIC
    THEN 
      ATOMIC
        (*the interrupt is the one being handled have to be delayed(skipped)
          the interrupt should not be the PIC *)
        IF hd \<acute>stack \<noteq> d THEN push d FI
      END
    END"

(*
application on top of OSs drives the car forward by invoking this service.
int v is the value how far the app want to move the car forward.
*)
definition forward :: "nat \<Rightarrow> (EventLabel, Device, State, State com option) event" 
  where "forward v \<equiv> 
    EVENT ForwardH [Natural v] @ Ctrl
    THEN 
      (C \<^enum> \<acute>i := 0);;
      (C \<^enum> \<acute>pos_aux := \<acute>car_pos);;
      WHILE \<acute>i \<noteq> int v \<and> \<not>collide (\<acute>car_pos + 1) \<acute>obstacle_pos DO
        (C \<^enum> ATOMIC 
                IF \<not>collide (\<acute>car_pos + 1) \<acute>obstacle_pos THEN 
                  \<acute>car_pos := \<acute>car_pos + 1 
                FI
              END);; 
        (C \<^enum> \<acute>i := \<acute>i + 1)
      OD;;
      (C \<^enum> iret)
    END"

(*
application on top of OSs drives the car backward by invoking this service.
int v is the value how far the app want to move the car backward. 
*)
definition backward :: "nat \<Rightarrow> (EventLabel, Device, State, State com option) event" 
  where "backward v \<equiv> 
    EVENT BackwardH [Natural v] @ Ctrl
    THEN 
      (C \<^enum> \<acute>i := 0);;
      (C \<^enum> \<acute>pos_aux := \<acute>car_pos);;
      WHILE \<acute>i \<noteq> int v \<and> \<not>collide (\<acute>car_pos - 1) \<acute>obstacle_pos DO
        (C \<^enum> ATOMIC 
                IF \<not>collide (\<acute>car_pos - 1) \<acute>obstacle_pos THEN 
                  \<acute>car_pos := \<acute>car_pos - 1 
                FI 
              END);; 
        (C \<^enum> \<acute>i := \<acute>i + 1)
      OD;;      
      (C \<^enum> iret)
    END"

(* 
The radar monitoring: an obstacle occurs at one position of the axis.
the position should not be the car position now. Or else accident happens directly.
*)
definition obstacle :: "int \<Rightarrow> (EventLabel, Device, State, State com option) event" 
  where "obstacle v \<equiv> 
    EVENT ObstacleH [Integer v] @ Radar
    THEN 
      (R \<^enum> \<acute>obst_pos_aux :=  \<acute>obstacle_pos);;
      (R \<^enum> IF v \<noteq> \<acute>car_pos \<and> v \<noteq> \<acute>car_pos + 1 \<and> v \<noteq> \<acute>car_pos - 1 THEN
              \<acute>obstacle_pos :=  v # \<acute>obstacle_pos
           FI);;
      (R \<^enum> iret)  
    END"

subsection \<open>Rely-guarantee condition of events\<close>

abbreviation "forward_rely \<equiv> \<lbrace>\<ordfeminine>car_pos = \<ordmasculine>car_pos \<and> \<ordfeminine>i = \<ordmasculine>i \<and> \<ordfeminine>pos_aux = \<ordmasculine>pos_aux 
            \<and> (hd \<ordmasculine>stack \<noteq> C \<longrightarrow> ((\<ordfeminine>stack = tl \<ordmasculine>stack \<or> \<ordfeminine>obst_pos_aux = \<ordmasculine>obstacle_pos 
                                  \<or> \<ordfeminine>stack = C # \<ordmasculine>stack) \<and> \<ordfeminine>obstacle_pos = \<ordmasculine>obstacle_pos)
                                  \<or> (set \<ordmasculine>obstacle_pos \<subseteq> set \<ordfeminine>obstacle_pos
                                      \<and> collide (\<ordmasculine>car_pos + 1) \<ordmasculine>obstacle_pos = collide (\<ordfeminine>car_pos + 1) \<ordfeminine>obstacle_pos))
            \<and> (hd \<ordmasculine>stack = C \<longrightarrow> \<ordmasculine>obstacle_pos = \<ordfeminine>obstacle_pos \<and> \<ordfeminine>stack = R # \<ordmasculine>stack
                                \<and> \<ordmasculine>obst_pos_aux = \<ordfeminine>obst_pos_aux)\<rbrace> \<union> Id"

abbreviation "forward_guar \<equiv> \<lbrace>hd \<ordmasculine>stack = C \<and> (((\<ordfeminine>i = 0 \<or> \<ordfeminine>i = \<ordmasculine>i + 1 \<or> \<ordfeminine>stack = tl \<ordmasculine>stack) \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos) \<or> 
            (\<not>collide (\<ordmasculine>car_pos + 1) \<ordmasculine>obstacle_pos \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos + 1))
            \<and> \<ordfeminine>obstacle_pos = \<ordmasculine>obstacle_pos \<and> \<ordfeminine>obst_pos_aux = \<ordmasculine>obst_pos_aux\<rbrace> \<union> Id"

abbreviation "forward_post v \<equiv> \<lbrace>\<acute>car_pos = \<acute>pos_aux + \<acute>i \<and> 
            (\<acute>i = int v \<or> collide (\<acute>pos_aux + \<acute>i + 1) \<acute>obstacle_pos) \<rbrace>"

definition forward_RGCond :: "nat \<Rightarrow> (State) PiCore_Hoare.rgformula"
  where "forward_RGCond v \<equiv> 
          RG[\<lbrace>True\<rbrace>, forward_rely, forward_guar, forward_post v]"

abbreviation "backward_rely \<equiv> \<lbrace>\<ordfeminine>car_pos = \<ordmasculine>car_pos \<and> \<ordfeminine>i = \<ordmasculine>i \<and> \<ordfeminine>pos_aux = \<ordmasculine>pos_aux 
            \<and> (hd \<ordmasculine>stack \<noteq> C \<longrightarrow> ((\<ordfeminine>stack = tl \<ordmasculine>stack \<or> \<ordfeminine>obst_pos_aux = \<ordmasculine>obstacle_pos 
                                  \<or> \<ordfeminine>stack = C # \<ordmasculine>stack) \<and> \<ordfeminine>obstacle_pos = \<ordmasculine>obstacle_pos)
                                  \<or> (set \<ordmasculine>obstacle_pos \<subseteq> set \<ordfeminine>obstacle_pos
                                      \<and> collide (\<ordmasculine>car_pos - 1) \<ordmasculine>obstacle_pos = collide (\<ordfeminine>car_pos - 1) \<ordfeminine>obstacle_pos))
            \<and> (hd \<ordmasculine>stack = C \<longrightarrow> \<ordmasculine>obstacle_pos = \<ordfeminine>obstacle_pos \<and> \<ordfeminine>stack = R # \<ordmasculine>stack
                                \<and> \<ordmasculine>obst_pos_aux = \<ordfeminine>obst_pos_aux)\<rbrace> \<union> Id"

abbreviation "backward_guar \<equiv> \<lbrace>hd \<ordmasculine>stack = C \<and> (((\<ordfeminine>i = 0 \<or> \<ordfeminine>i = \<ordmasculine>i + 1 \<or> \<ordfeminine>stack = tl \<ordmasculine>stack) \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos) \<or> 
            (\<not>collide (\<ordmasculine>car_pos - 1) \<ordmasculine>obstacle_pos \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos - 1))
            \<and> \<ordfeminine>obstacle_pos = \<ordmasculine>obstacle_pos \<and> \<ordfeminine>obst_pos_aux = \<ordmasculine>obst_pos_aux\<rbrace> \<union> Id"

abbreviation "backward_post v \<equiv> \<lbrace>\<acute>car_pos = \<acute>pos_aux - \<acute>i \<and> 
            (\<acute>i = int v \<or> collide (\<acute>pos_aux - \<acute>i - 1) \<acute>obstacle_pos) \<rbrace>"

definition backward_RGCond :: "nat \<Rightarrow> (State) PiCore_Hoare.rgformula"
  where "backward_RGCond v \<equiv> 
          RG[\<lbrace>True\<rbrace>, backward_rely, backward_guar, backward_post v]"

abbreviation "obstacle_rely \<equiv> \<lbrace>\<ordfeminine>obstacle_pos = \<ordmasculine>obstacle_pos \<and> \<ordfeminine>obst_pos_aux = \<ordmasculine>obst_pos_aux \<and>
           (hd \<ordmasculine>stack \<noteq> R \<longrightarrow> \<ordfeminine>i = 0 \<or> \<ordfeminine>i = \<ordmasculine>i + 1 \<or> \<ordfeminine>stack = tl \<ordmasculine>stack 
              \<or> (\<not>collide (\<ordmasculine>car_pos + 1) \<ordmasculine>obstacle_pos \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos + 1) 
              \<or> (\<not>collide (\<ordmasculine>car_pos - 1) \<ordmasculine>obstacle_pos \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos - 1)
              \<or> \<ordfeminine>stack = R # \<ordmasculine>stack) \<and>
           (hd \<ordmasculine>stack = R \<longrightarrow> \<ordmasculine>car_pos = \<ordfeminine>car_pos \<and> \<ordmasculine>i = \<ordfeminine>i \<and> \<ordfeminine>pos_aux = \<ordmasculine>pos_aux 
                                \<and> \<ordfeminine>stack = C # \<ordmasculine>stack) \<rbrace> \<union> Id"

abbreviation "obstacle_guar \<equiv> 
  \<lbrace>hd \<ordmasculine>stack = R \<and> (((\<ordfeminine>stack = tl \<ordmasculine>stack \<or> \<ordfeminine>obst_pos_aux = \<ordmasculine>obstacle_pos) \<and> \<ordfeminine>obstacle_pos = \<ordmasculine>obstacle_pos) 
                                \<or> (set \<ordmasculine>obstacle_pos \<subseteq> set \<ordfeminine>obstacle_pos
                                    \<and> collide (\<ordmasculine>car_pos - 1) \<ordmasculine>obstacle_pos = collide (\<ordfeminine>car_pos - 1) \<ordfeminine>obstacle_pos
                                    \<and> collide \<ordmasculine>car_pos \<ordmasculine>obstacle_pos = collide \<ordfeminine>car_pos \<ordfeminine>obstacle_pos
                                    \<and> collide (\<ordmasculine>car_pos + 1) \<ordmasculine>obstacle_pos = collide (\<ordfeminine>car_pos + 1) \<ordfeminine>obstacle_pos))
            \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos \<and> \<ordfeminine>i = \<ordmasculine>i \<and> \<ordfeminine>pos_aux = \<ordmasculine>pos_aux \<rbrace> \<union> Id"

abbreviation "obstacle_post v \<equiv> \<lbrace>\<acute>obstacle_pos = v # \<acute>obst_pos_aux \<or> \<acute>obstacle_pos = \<acute>obst_pos_aux\<rbrace>"

definition obstacle_RGCond :: "int \<Rightarrow> (State) PiCore_Hoare.rgformula"
  where "obstacle_RGCond v \<equiv> 
          RG[\<lbrace>True\<rbrace>, obstacle_rely, obstacle_guar, obstacle_post v]"

abbreviation "IRQs_guar d \<equiv> 
  \<lbrace>hd \<ordmasculine>stack \<noteq> d \<and> \<ordfeminine>stack = d # \<ordmasculine>stack \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos 
    \<and> \<ordfeminine>i = \<ordmasculine>i \<and> \<ordfeminine>pos_aux = \<ordmasculine>pos_aux \<and> \<ordfeminine>obstacle_pos = \<ordmasculine>obstacle_pos 
    \<and> \<ordfeminine>obst_pos_aux = \<ordmasculine>obst_pos_aux\<rbrace> \<union> Id"

definition IRQs_RGCond :: "Irq \<Rightarrow> (State) PiCore_Hoare.rgformula"
  where "IRQs_RGCond d \<equiv> 
          RG[\<lbrace>True\<rbrace>, \<lbrace>True\<rbrace>, IRQs_guar d, \<lbrace>True\<rbrace>]"


definition forward_RGF :: "nat \<Rightarrow> (EventLabel, Device, State, State com option) rgformula_e"
  where "forward_RGF v \<equiv> (forward v, forward_RGCond v)"

definition backward_RGF :: "nat \<Rightarrow> (EventLabel, Device, State, State com option) rgformula_e"
  where "backward_RGF v \<equiv> (backward v, backward_RGCond v)"

definition obstacle_RGF :: "int \<Rightarrow> (EventLabel, Device, State, State com option) rgformula_e"
  where "obstacle_RGF v \<equiv> (obstacle v, obstacle_RGCond v)"

definition IRQs_RGF :: "Irq \<Rightarrow> (EventLabel, Device, State, State com option) rgformula_e"
  where "IRQs_RGF r \<equiv> (IRQs r, IRQs_RGCond r)"


definition EvtSys_on_Motor_RGF :: "(EventLabel, Device, State, State com option) rgformula_es"
  where "EvtSys_on_Motor_RGF  \<equiv> 
          (rgf_EvtSys ((\<Union>v.{forward_RGF v}) \<union>
                          (\<Union>v. {backward_RGF v})),
               RG[\<lbrace>True\<rbrace>, (forward_rely \<inter> backward_rely), (forward_guar \<union> backward_guar),
                  (\<Union>v. forward_post v \<union> backward_post v)])"

definition EvtSys_on_Radar_RGF :: "(EventLabel, Device, State, State com option) rgformula_es"
  where "EvtSys_on_Radar_RGF  \<equiv> 
          (rgf_EvtSys (\<Union>v.{obstacle_RGF v}),
               RG[\<lbrace>True\<rbrace>, obstacle_rely, obstacle_guar, (\<Union>v. obstacle_post v)])"

definition EvtSys_on_PIC_RGF :: "(EventLabel, Device, State, State com option) rgformula_es"
  where "EvtSys_on_PIC_RGF  \<equiv> 
          (rgf_EvtSys (\<Union>d. {IRQs_RGF d}),
               RG[\<lbrace>True\<rbrace>, \<lbrace>True\<rbrace>, (\<Union>d. IRQs_guar d), \<lbrace>True\<rbrace>])"


definition Carsystem_Spec :: "(EventLabel, Device, State, State com option) rgformula_par"
  where "Carsystem_Spec k \<equiv> case k of Ctrl \<Rightarrow> EvtSys_on_Motor_RGF
                                    | Radar \<Rightarrow> EvtSys_on_Radar_RGF
                                    | PIC \<Rightarrow> EvtSys_on_PIC_RGF"


definition init :: "State"
  where "init \<equiv> \<lparr>stack = [], iflag = True, car_pos = 0,
                 obstacle_pos = [], i = 0, 
                 pos_aux = 0, obst_pos_aux = []\<rparr>"


consts s0::State
definition s0_witness::"State"
  where "s0_witness \<equiv> init"

specification (s0) 
  s0_init: "s0 \<equiv> init"
  by simp


subsection \<open>Functional correctness by rely guarantee proof\<close>


lemma collide_subset: "set a \<subseteq> set b \<Longrightarrow> collide x a \<Longrightarrow> collide x b"
  unfolding collide_def   by (simp add: find_None_iff subset_eq) 

lemma forward_satRG: "\<Gamma> (forward v) \<turnstile> forward_RGCond v"
  apply(simp add:Evt_sat_RG_def) 
  apply (simp add: forward_def forward_RGCond_def)
    apply(rule BasicEvt)
      apply(simp add:body_def Pre\<^sub>f_def Post\<^sub>f_def guard_def
                  Rely\<^sub>f_def Guar\<^sub>f_def getrgformula_def)

      apply(rule Seq[where mid="\<lbrace>\<acute>car_pos = \<acute>pos_aux + \<acute>i \<and> (int v = \<acute>i \<or> collide (\<acute>car_pos + 1) \<acute>obstacle_pos) \<rbrace>"])
       apply(rule Seq[where mid="\<lbrace>\<acute>car_pos = \<acute>pos_aux + \<acute>i\<rbrace>"])
        apply(rule Seq[where mid="\<lbrace>\<acute>i = 0\<rbrace>"])

          apply(simp add:stm_def)
          apply(rule Await)
            apply(simp add:stable_def)+
            apply(rule allI)
            apply(rule Basic)
              apply auto[1]
              apply(simp add:stable_def)+  apply auto[1]

          apply(simp add:stm_def)
          apply(rule Await)
            apply(simp add:stable_def)+
            apply(rule allI)
            apply(rule Basic)
              apply auto[1]
              apply(simp add:stable_def)+ apply auto[1]

          apply(rule While)
            apply(simp add:stable_def) 
            apply(simp add: collide_def) apply auto[1]              
            apply(simp add:stable_def) apply(rule allI) apply(rule impI)+ apply(rule allI)
              apply(case_tac "int v = i x") 
                apply auto[1]
                apply simp apply (metis collide_subset) 
                                
            apply(rule Seq[where mid="\<lbrace>\<acute>car_pos = \<acute>pos_aux + \<acute>i + 1\<rbrace>"])
              apply(simp add:stm_def)  
              apply(rule Await)
                apply(simp add:stable_def) apply metis
                apply(simp add:stable_def) 
                  apply(rule allI)
                  apply(rule Await)
                    apply(simp add:stable_def) apply auto[1]
                    apply(simp add:stable_def) apply auto[1]
                    apply(rule allI)
                    apply(rule Cond)
                      apply(simp add:stable_def) apply auto[1]
                        apply(case_tac "V = Va")
                          apply simp                          
                          apply(rule Basic)
                            apply auto[1]
                            apply(simp add:stable_def)
                            apply(simp add:stable_def) apply auto[1]
                            apply(simp add:stable_def) apply auto[1]
                          apply simp
                          apply(rule Basic)
                            apply simp+
                            apply(simp add:stable_def)+ apply auto[1]
                      apply (simp add:Skip_def)
                      apply(rule Basic)
                        apply auto[1]
                        apply simp
                        apply(simp add:stable_def) apply auto[1]
                        apply(simp add:stable_def) apply auto[1]
                        apply simp
              apply(simp add:stm_def)  
              apply(rule Await)
                apply(simp add:stable_def)+
                apply(rule allI)
                apply(rule Basic)
                  apply auto[1]
                  apply(simp add:stable_def)+ apply auto[1]
              apply simp
              apply(simp add:stm_def)  
              apply(rule Await)
                apply(simp add:stable_def) apply(rule allI) apply(rule impI)+ 
                  apply(case_tac "int v = i x") 
                    apply simp apply (metis collide_subset)

                apply(simp add:stable_def) apply(rule allI) apply(rule impI)+ 
                  apply(case_tac "int v = i x") 
                    apply simp
                    apply simp apply (metis collide_subset)
                apply(rule allI)
                apply(simp add:iret_def)
                apply(rule Basic)
                  apply auto[1]
                  apply(simp add:stable_def)+ apply auto[1]
                  apply(simp add:stable_def) apply auto[1]
      apply(simp add: stable_def Pre\<^sub>f_def getrgformula_def Rely\<^sub>f_def)
      apply(simp add: Guar\<^sub>f_def getrgformula_def)
  done

lemma backward_satRG: "\<Gamma> (backward v) \<turnstile> backward_RGCond v"
  apply(simp add:Evt_sat_RG_def) 
  apply (simp add: backward_def backward_RGCond_def)
    apply(rule BasicEvt) 
      apply(simp add:body_def Pre\<^sub>f_def Post\<^sub>f_def guard_def
                  Rely\<^sub>f_def Guar\<^sub>f_def getrgformula_def)

      apply(rule Seq[where mid="\<lbrace>\<acute>car_pos = \<acute>pos_aux - \<acute>i \<and> (int v = \<acute>i \<or> collide (\<acute>car_pos - 1) \<acute>obstacle_pos) \<rbrace>"])
       apply(rule Seq[where mid="\<lbrace>\<acute>car_pos = \<acute>pos_aux - \<acute>i\<rbrace>"])
        apply(rule Seq[where mid="\<lbrace>\<acute>i = 0\<rbrace>"])

          apply(simp add:stm_def)
          apply(rule Await)
            apply(simp add:stable_def)+
            apply(rule allI)
            apply(rule Basic)
              apply auto[1]
              apply(simp add:stable_def)+  apply auto[1]

          apply(simp add:stm_def)
          apply(rule Await)
            apply(simp add:stable_def)+
            apply(rule allI)
            apply(rule Basic)
              apply auto[1]
              apply(simp add:stable_def)+  apply auto[1]

          apply(rule While)
            apply(simp add:stable_def) 
            apply(simp add: collide_def) apply auto[1]              
            apply(simp add:stable_def) apply(rule allI) apply(rule impI)+ apply(rule allI)
              apply(case_tac "int v = i x") 
                apply auto[1]
                apply simp apply (metis collide_subset) 
                                
            apply(rule Seq[where mid="\<lbrace>\<acute>car_pos = \<acute>pos_aux - \<acute>i - 1\<rbrace>"])
              apply(simp add:stm_def)  
              apply(rule Await)
                apply(simp add:stable_def) apply metis
                apply(simp add:stable_def) 
                  apply(rule allI)
                  apply(rule Await)
                    apply(simp add:stable_def) apply auto[1]
                    apply(simp add:stable_def) apply auto[1]
                    apply(rule allI)
                    apply(rule Cond)
                      apply(simp add:stable_def) apply auto[1]
                        apply(case_tac "V = Va")
                          apply simp                          
                          apply(rule Basic)
                            apply auto[1]
                            apply(simp add:stable_def)
                            apply(simp add:stable_def) apply auto[1]
                            apply(simp add:stable_def) apply auto[1]
                          apply simp
                          apply(rule Basic)
                            apply simp+
                            apply(simp add:stable_def)+ apply auto[1]
                      apply (simp add:Skip_def)
                      apply(rule Basic)
                        apply auto[1]
                        apply simp
                        apply(simp add:stable_def) apply auto[1]
                        apply(simp add:stable_def) apply auto[1]
                        apply simp
              apply(simp add:stm_def)  
              apply(rule Await)
                apply(simp add:stable_def)+
                apply(rule allI)
                apply(rule Basic)
                  apply auto[1]
                  apply(simp add:stable_def)+ apply auto[1]
              apply simp
              apply(simp add:stm_def)  
              apply(rule Await)
                apply(simp add:stable_def) apply(rule allI) apply(rule impI)+ 
                  apply(case_tac "int v = i x") 
                    apply simp apply (metis collide_subset)

                apply(simp add:stable_def) apply(rule allI) apply(rule impI)+ 
                  apply(case_tac "int v = i x") 
                    apply simp
                    apply simp apply (metis collide_subset)
                apply(rule allI)
                apply(simp add:iret_def)
                apply(rule Basic)
                  apply auto[1]
                  apply(simp add:stable_def)+ apply auto[1]
                  apply(simp add:stable_def) apply auto[1]
      apply(simp add: stable_def Pre\<^sub>f_def getrgformula_def Rely\<^sub>f_def)
      apply(simp add: Guar\<^sub>f_def getrgformula_def)
  done

lemma obstacle_satRG: "\<Gamma> (obstacle v) \<turnstile> obstacle_RGCond v"
  apply(simp add:Evt_sat_RG_def) 
  apply (simp add: obstacle_def obstacle_RGCond_def)
  apply(rule BasicEvt) 
    apply(simp add:body_def Pre\<^sub>f_def Post\<^sub>f_def guard_def
                  Rely\<^sub>f_def Guar\<^sub>f_def getrgformula_def)
    apply(rule Seq[where mid="\<lbrace>\<acute>obstacle_pos = v # \<acute>obst_pos_aux \<or> \<acute>obstacle_pos = \<acute>obst_pos_aux\<rbrace>"])
      apply(rule Seq[where mid="\<lbrace>\<acute>obst_pos_aux = \<acute>obstacle_pos\<rbrace>"])

          apply(simp add:stm_def)
          apply(rule Await)
            apply(simp add:stable_def)+
            apply(rule allI)
            apply(case_tac "hd (stack V) = R")
              apply simp
              apply(rule Basic)
                apply simp+
                apply(simp add:stable_def)+ apply auto[1]
              apply simp
              apply(rule Basic)
                apply(simp add:stable_def)+

          apply(simp add:stm_def)
          apply(rule Await)
            apply(simp add:stable_def)+
            apply(rule allI)
            apply(rule Cond)
              apply(simp add:stable_def)
              apply(case_tac "obst_pos_aux V = obstacle_pos V \<and> hd (stack V) = R \<and> v \<noteq> car_pos V \<and>
                                     v \<noteq> car_pos V + 1 \<and>
                                     v \<noteq> car_pos V -1")
                  apply simp
                  apply(rule Basic) 
                    apply(simp add:collide_def) 
                    apply auto[1] 
                    apply auto[1]
                    apply(simp add:stable_def)+
                  apply(rule Basic) 
                    apply(simp add:collide_def) 
                    apply auto[1] 
                    apply auto[1]
                    apply(simp add:stable_def)+
                  
              apply(simp add:Skip_def)
              apply(rule Basic)
                apply auto[1]
                apply(simp add:stable_def)+
           apply(simp add:stm_def)
             apply(rule Await)
             apply(simp add:stable_def)+
             apply(rule allI)
             apply(simp add:iret_def)
             apply(rule Basic)
               apply auto[1]
               apply simp
               apply(simp add:stable_def)+
      apply(simp add: stable_def Pre\<^sub>f_def getrgformula_def Rely\<^sub>f_def)
      apply(simp add: Guar\<^sub>f_def getrgformula_def)
  done

lemma Interrupt_satRG: "\<Gamma> (IRQs d) \<turnstile> IRQs_RGCond d"
  apply(simp add:Evt_sat_RG_def) 
  apply (simp add: IRQs_def IRQs_RGCond_def)
  apply(rule BasicEvt)
    apply(simp add:body_def Pre\<^sub>f_def Post\<^sub>f_def guard_def
                  Rely\<^sub>f_def Guar\<^sub>f_def getrgformula_def)
    apply(rule Await)
      apply(simp add:stable_def)+
      apply(rule allI)
      apply(rule Cond)
        apply(simp add:stable_def)
        apply(simp add:push_def)
        apply(rule Basic)
          apply auto[1]
          apply(simp add:stable_def)+

        apply(simp add:Skip_def)
        apply(rule Basic)
          apply auto[1]
          apply(simp add:stable_def)+
    
    apply(simp add:stable_def Pre\<^sub>f_def Rely\<^sub>f_def getrgformula_def)
    by(simp add:Guar\<^sub>f_def getrgformula_def)

lemma EvtSys_on_Motor_SatRG: 
  "\<Gamma> \<turnstile> fst (EvtSys_on_Motor_RGF) sat\<^sub>s 
              [Pre\<^sub>f (snd (EvtSys_on_Motor_RGF)), 
               Rely\<^sub>f (snd (EvtSys_on_Motor_RGF)), 
               Guar\<^sub>f (snd (EvtSys_on_Motor_RGF)), 
               Post\<^sub>f (snd (EvtSys_on_Motor_RGF))]"
    apply(simp add:EvtSys_on_Motor_RGF_def Pre\<^sub>f_def Rely\<^sub>f_def 
                Guar\<^sub>f_def Post\<^sub>f_def getrgformula_def)
    apply(rule EvtSys_h)

  apply clarify
  apply(case_tac "(a,b)\<in> (\<Union>v. {forward_RGF v})")
    using forward_satRG forward_RGF_def Evt_sat_RG_def E\<^sub>e_def Pre\<^sub>e_def Rely\<^sub>e_def Guar\<^sub>e_def Post\<^sub>e_def 
      Guar\<^sub>f_def Post\<^sub>f_def Pre\<^sub>f_def Rely\<^sub>f_def snd_conv fst_conv UN_E singletonD apply smt
  apply(case_tac "(a,b)\<in> (\<Union>v. {backward_RGF v})")
    using backward_satRG backward_RGF_def Evt_sat_RG_def E\<^sub>e_def Pre\<^sub>e_def Rely\<^sub>e_def Guar\<^sub>e_def Post\<^sub>e_def 
      Guar\<^sub>f_def Post\<^sub>f_def Pre\<^sub>f_def Rely\<^sub>f_def snd_conv fst_conv UN_E singletonD apply smt
    apply blast

  apply clarify
  apply(case_tac "(a,b)\<in> (\<Union>v. {forward_RGF v})")
    apply(simp add: forward_RGF_def E\<^sub>e_def Pre\<^sub>e_def forward_RGCond_def getrgformula_def)
      apply fastforce
    apply(case_tac "(a,b)\<in> (\<Union>v. {backward_RGF v})")
      apply(simp add: backward_RGF_def E\<^sub>e_def Pre\<^sub>e_def backward_RGCond_def getrgformula_def)
        apply fastforce
    apply blast
  
  unfolding Ball_def apply(rule allI) apply(rule impI)
  apply(case_tac "x\<in> (\<Union>v. {forward_RGF v})")
    apply (simp add:forward_RGF_def forward_RGCond_def Rely\<^sub>e_def getrgformula_def) 
    apply (erule exE) apply auto[1]
    apply (simp add:backward_RGF_def backward_RGCond_def Rely\<^sub>e_def getrgformula_def) 
    apply (erule exE) apply auto[1]
 
  apply(rule allI) apply(rule impI)
  apply(case_tac "x\<in> (\<Union>v. {forward_RGF v})")
    apply (simp add:forward_RGF_def forward_RGCond_def Guar\<^sub>e_def getrgformula_def) 
    apply (erule exE) apply auto[1]
    apply (simp add:backward_RGF_def backward_RGCond_def Guar\<^sub>e_def getrgformula_def) 
    apply (erule exE) apply auto[1]

  apply(rule allI) apply(rule impI)
  apply(case_tac "x\<in> (\<Union>v. {forward_RGF v})")
    apply (simp add:forward_RGF_def forward_RGCond_def Post\<^sub>e_def getrgformula_def) 
    apply (erule exE) apply auto[1]
    apply (simp add:backward_RGF_def backward_RGCond_def Post\<^sub>e_def getrgformula_def) 
    apply (erule exE) apply auto[1]

  apply auto[1]
    apply (simp add:forward_RGF_def forward_RGCond_def backward_RGF_def 
        backward_RGCond_def Pre\<^sub>e_def Post\<^sub>e_def getrgformula_def)+

  apply(simp add:stable_def)
  by simp

lemma EvtSys_on_Radar_SatRG: 
  "\<Gamma> \<turnstile> fst (EvtSys_on_Radar_RGF) sat\<^sub>s 
              [Pre\<^sub>f (snd (EvtSys_on_Radar_RGF)), 
               Rely\<^sub>f (snd (EvtSys_on_Radar_RGF)), 
               Guar\<^sub>f (snd (EvtSys_on_Radar_RGF)), 
               Post\<^sub>f (snd (EvtSys_on_Radar_RGF))]"
  apply(simp add:EvtSys_on_Radar_RGF_def Pre\<^sub>f_def Rely\<^sub>f_def 
              Guar\<^sub>f_def Post\<^sub>f_def getrgformula_def)
  apply(rule EvtSys_h)

  apply auto[1]
  apply(simp add:E\<^sub>e_def obstacle_RGF_def)
    using obstacle_satRG
    apply (simp add: Evt_sat_RG_def Guar\<^sub>e_def Guar\<^sub>f_def Post\<^sub>e_def Post\<^sub>f_def 
        Pre\<^sub>e_def Pre\<^sub>f_def Rely\<^sub>e_def Rely\<^sub>f_def) 

  apply(simp add:Pre\<^sub>e_def obstacle_RGF_def obstacle_RGCond_def getrgformula_def) apply fastforce
  apply(simp add: Rely\<^sub>e_def obstacle_RGF_def obstacle_RGCond_def getrgformula_def Pre\<^sub>e_def)
  apply(simp add: Guar\<^sub>e_def obstacle_RGF_def obstacle_RGCond_def getrgformula_def Rely\<^sub>e_def)
  apply(simp add: Post\<^sub>e_def obstacle_RGF_def obstacle_RGCond_def getrgformula_def Guar\<^sub>e_def) 
  apply(simp add: Post\<^sub>e_def Pre\<^sub>e_def obstacle_RGF_def obstacle_RGCond_def getrgformula_def) apply fastforce
  apply(simp add: Post\<^sub>e_def Pre\<^sub>e_def obstacle_RGF_def obstacle_RGCond_def getrgformula_def) apply fastforce
  apply(simp add:stable_def)
  by simp

lemma EvtSys_on_PIC_SatRG: 
  "\<Gamma> \<turnstile> fst (EvtSys_on_PIC_RGF) sat\<^sub>s 
              [Pre\<^sub>f (snd (EvtSys_on_PIC_RGF)), 
               Rely\<^sub>f (snd (EvtSys_on_PIC_RGF)), 
               Guar\<^sub>f (snd (EvtSys_on_PIC_RGF)), 
               Post\<^sub>f (snd (EvtSys_on_PIC_RGF))]"
  apply(simp add:EvtSys_on_PIC_RGF_def Pre\<^sub>f_def Rely\<^sub>f_def 
              Guar\<^sub>f_def Post\<^sub>f_def getrgformula_def)
  apply(rule EvtSys_h)

  apply auto[1]
  apply(simp add:E\<^sub>e_def IRQs_RGF_def)
    using Interrupt_satRG
    apply (simp add: Evt_sat_RG_def Guar\<^sub>e_def Guar\<^sub>f_def Post\<^sub>e_def Post\<^sub>f_def 
        Pre\<^sub>e_def Pre\<^sub>f_def Rely\<^sub>e_def Rely\<^sub>f_def) 

  apply(simp add:Pre\<^sub>e_def IRQs_RGF_def IRQs_RGCond_def getrgformula_def) apply fastforce
  apply(simp add: Rely\<^sub>e_def IRQs_RGF_def IRQs_RGCond_def getrgformula_def Pre\<^sub>e_def) 
  apply(simp add: Guar\<^sub>e_def IRQs_RGF_def IRQs_RGCond_def getrgformula_def Rely\<^sub>e_def )
  apply(simp add: Guar\<^sub>e_def IRQs_RGF_def IRQs_RGCond_def getrgformula_def Rely\<^sub>e_def) apply auto[1]
  apply(simp add: Post\<^sub>e_def IRQs_RGF_def IRQs_RGCond_def getrgformula_def) apply auto[1]
  apply(simp add: Post\<^sub>e_def Pre\<^sub>e_def IRQs_RGF_def IRQs_RGCond_def getrgformula_def) 
  apply(simp add:stable_def)
  by simp


definition "sys_guar \<equiv> (forward_guar \<union> backward_guar) \<union> obstacle_guar \<union> (\<Union>d. IRQs_guar d)"

lemma esys_guar_in_sys: "Guar\<^sub>e\<^sub>s (Carsystem_Spec k) \<subseteq> sys_guar"
apply(induct k)
apply(simp add:Guar\<^sub>e\<^sub>s_def Carsystem_Spec_def EvtSys_on_Motor_RGF_def getrgformula_def sys_guar_def) 
  apply fast
apply(simp add:Guar\<^sub>e\<^sub>s_def Carsystem_Spec_def EvtSys_on_Radar_RGF_def getrgformula_def sys_guar_def) 
  apply fast
apply(simp add:Guar\<^sub>e\<^sub>s_def Carsystem_Spec_def EvtSys_on_PIC_RGF_def getrgformula_def sys_guar_def) 
done

lemma esys_sat: "\<Gamma> \<turnstile>  fst (Carsystem_Spec k) 
  sat\<^sub>s [Pre\<^sub>e\<^sub>s (Carsystem_Spec k), 
        Rely\<^sub>e\<^sub>s (Carsystem_Spec k), 
        Guar\<^sub>e\<^sub>s (Carsystem_Spec k), 
        Post\<^sub>e\<^sub>s (Carsystem_Spec k)]"
  apply(induct k)
    apply(simp add:Carsystem_Spec_def Pre\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def Guar\<^sub>e\<^sub>s_def Post\<^sub>e\<^sub>s_def 
            getrgformula_def)
    using EvtSys_on_Motor_SatRG apply(simp add:Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def) apply fast
    
    apply(simp add:Carsystem_Spec_def Pre\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def Guar\<^sub>e\<^sub>s_def Post\<^sub>e\<^sub>s_def 
            getrgformula_def)
    using EvtSys_on_Radar_SatRG apply(simp add:Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def) apply fast

    apply(simp add:Carsystem_Spec_def Pre\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def Guar\<^sub>e\<^sub>s_def Post\<^sub>e\<^sub>s_def 
            getrgformula_def)
    using EvtSys_on_PIC_SatRG apply(simp add:Pre\<^sub>f_def Rely\<^sub>f_def Guar\<^sub>f_def Post\<^sub>f_def) apply fast
done

lemma functional_correctness: "\<Gamma> \<turnstile> Carsystem_Spec SAT  [{s0}, {}, sys_guar, \<lbrace>True\<rbrace>]"
apply (rule ParallelESys)
  apply(simp add:Carsystem_Spec_def) 
  apply(rule allI)
    using EvtSys_on_Motor_SatRG EvtSys_on_Radar_SatRG EvtSys_on_PIC_SatRG
  apply (simp add: Guar\<^sub>e\<^sub>s_def Guar\<^sub>f_def Post\<^sub>e\<^sub>s_def Post\<^sub>f_def Pre\<^sub>e\<^sub>s_def Pre\<^sub>f_def Rely\<^sub>e\<^sub>s_def Rely\<^sub>f_def)
    apply (smt Device.exhaust Device.simps(7) Device.simps(8) Device.simps(9) 
            EvtSys_on_Motor_SatRG EvtSys_on_PIC_SatRG EvtSys_on_Radar_SatRG Guar\<^sub>f_def Post\<^sub>f_def Pre\<^sub>f_def Rely\<^sub>f_def)

  apply(simp add:Carsystem_Spec_def EvtSys_on_Motor_RGF_def EvtSys_on_Radar_RGF_def 
          EvtSys_on_PIC_RGF_def Pre\<^sub>e\<^sub>s_def getrgformula_def)
  apply auto[1] 
  apply(case_tac "k = Ctrl")
    apply (simp add:EvtSys_on_Motor_RGF_def getrgformula_def)
  apply(case_tac "k = Radar")
    apply (simp add:EvtSys_on_Radar_RGF_def getrgformula_def)
  apply(case_tac "k = PIC")
    apply (simp add:EvtSys_on_PIC_RGF_def getrgformula_def)
    using Device.exhaust apply blast

  apply simp

  apply(simp add:Carsystem_Spec_def EvtSys_on_Motor_RGF_def EvtSys_on_Radar_RGF_def 
          EvtSys_on_PIC_RGF_def Guar\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def getrgformula_def)
  apply auto[1]
    apply(case_tac "j = Ctrl")
      apply(case_tac "k = Ctrl")
        apply simp
        apply(case_tac "k = Radar")
          apply auto[1]
          apply(simp add: EvtSys_on_Motor_RGF_def EvtSys_on_Radar_RGF_def getrgformula_def)
          apply auto[1]
          apply(case_tac "k = PIC")
            apply(simp add: EvtSys_on_Motor_RGF_def EvtSys_on_PIC_RGF_def getrgformula_def)
            using Device.exhaust apply blast
    apply(case_tac "j = Radar")
      apply(case_tac "k = Radar")
        apply simp
          apply(case_tac "k = Ctrl")
            apply auto[1]
            apply(simp add: EvtSys_on_Motor_RGF_def EvtSys_on_Radar_RGF_def getrgformula_def)
              apply auto[1]
          apply(case_tac "k = PIC")
            apply(simp add: EvtSys_on_PIC_RGF_def getrgformula_def)
            using Device.exhaust apply blast
    apply(case_tac "j = PIC")
      apply(case_tac "k = PIC")
        apply simp
          apply(case_tac "k = Ctrl")
            apply auto[1]
            apply(simp add: EvtSys_on_Motor_RGF_def EvtSys_on_PIC_RGF_def getrgformula_def)
            apply (metis (full_types) Irq.exhaust)
          apply(case_tac "k = Radar")
            apply auto[1]
            apply(simp add: EvtSys_on_Radar_RGF_def EvtSys_on_PIC_RGF_def getrgformula_def)
              apply(case_tac "a = b")
              apply simp
              apply simp
              apply (erule exE) 
              apply(case_tac "x = R")
                using Irq.exhaust apply auto[1]
                using Irq.exhaust apply auto[1]
          using Device.exhaust apply blast
    using Device.exhaust apply blast

  apply(simp add:Carsystem_Spec_def EvtSys_on_Motor_RGF_def EvtSys_on_Radar_RGF_def 
          EvtSys_on_PIC_RGF_def Guar\<^sub>e\<^sub>s_def Rely\<^sub>e\<^sub>s_def getrgformula_def sys_guar_def)
  apply(rule allI)
  apply(case_tac "k = PIC") apply clarsimp
    apply(simp add:  EvtSys_on_PIC_RGF_def getrgformula_def) apply blast
  apply(case_tac "k = Radar") 
    apply(simp add:  EvtSys_on_Radar_RGF_def getrgformula_def) apply auto[1]
  apply(case_tac "k = Ctrl")
    apply(simp add:  EvtSys_on_Motor_RGF_def getrgformula_def) apply auto[1]
  apply (meson Device.exhaust)

  by(simp add:Carsystem_Spec_def EvtSys_on_Motor_RGF_def EvtSys_on_Radar_RGF_def 
          EvtSys_on_PIC_RGF_def Post\<^sub>e\<^sub>s_def getrgformula_def)
  
subsection \<open>Invariant proof\<close>


definition invariant :: "(State) invariant"
  where "invariant s \<equiv> \<not> collide (car_pos s) (obstacle_pos s)"

lemma init_sat_inv: "invariant s0" 
  by(simp add:s0_init init_def invariant_def collide_def)

lemma stb_guar_interrupt: "stable (Collect invariant) (\<lbrace>hd \<ordmasculine>stack \<noteq> d \<and> \<ordfeminine>stack = d # \<ordmasculine>stack \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos 
              \<and> \<ordfeminine>i = \<ordmasculine>i \<and> \<ordfeminine>pos_aux = \<ordmasculine>pos_aux \<and> \<ordfeminine>obstacle_pos = \<ordmasculine>obstacle_pos 
              \<and> \<ordfeminine>obst_pos_aux = \<ordmasculine>obst_pos_aux\<rbrace> \<union> Id)"
  unfolding stable_def invariant_def collide_def
  apply clarify
  apply simp 
  by auto

lemma stb_guar_forward: "stable (Collect invariant) 
      (\<lbrace>hd \<ordmasculine>stack = M \<and> (((\<ordfeminine>i = 0 \<or> \<ordfeminine>i = \<ordmasculine>i + 1 \<or> \<ordfeminine>stack = tl \<ordmasculine>stack) \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos) \<or> 
            (\<not>collide (\<ordmasculine>car_pos + 1) \<ordmasculine>obstacle_pos \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos + 1))
            \<and> \<ordfeminine>obstacle_pos = \<ordmasculine>obstacle_pos \<and> \<ordfeminine>obst_pos_aux = \<ordmasculine>obst_pos_aux\<rbrace> \<union> Id)"
  unfolding stable_def invariant_def collide_def
  apply clarify
  apply simp 
  by auto

lemma stb_guar_backward: "stable (Collect invariant) 
      (\<lbrace>hd \<ordmasculine>stack = M \<and> (((\<ordfeminine>i = 0 \<or> \<ordfeminine>i = \<ordmasculine>i + 1 \<or> \<ordfeminine>stack = tl \<ordmasculine>stack) \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos) \<or> 
            (\<not>collide (\<ordmasculine>car_pos - 1) \<ordmasculine>obstacle_pos \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos - 1))
            \<and> \<ordfeminine>obstacle_pos = \<ordmasculine>obstacle_pos \<and> \<ordfeminine>obst_pos_aux = \<ordmasculine>obst_pos_aux\<rbrace> \<union> Id)"
  unfolding stable_def invariant_def collide_def
  apply clarify
  apply simp 
  by auto

lemma stb_guar_obstacle: "stable (Collect invariant) 
    (\<lbrace>hd \<ordmasculine>stack = R \<and> (((\<ordfeminine>stack = tl \<ordmasculine>stack \<or> \<ordfeminine>obst_pos_aux = \<ordmasculine>obstacle_pos) \<and> \<ordfeminine>obstacle_pos = \<ordmasculine>obstacle_pos) 
                          \<or> (set \<ordmasculine>obstacle_pos \<subseteq> set \<ordfeminine>obstacle_pos
                              \<and> collide (\<ordmasculine>car_pos - 1) \<ordmasculine>obstacle_pos = collide (\<ordfeminine>car_pos - 1) \<ordfeminine>obstacle_pos
                              \<and> collide \<ordmasculine>car_pos \<ordmasculine>obstacle_pos = collide \<ordfeminine>car_pos \<ordfeminine>obstacle_pos
                              \<and> collide (\<ordmasculine>car_pos + 1) \<ordmasculine>obstacle_pos = collide (\<ordfeminine>car_pos + 1) \<ordfeminine>obstacle_pos))
            \<and> \<ordfeminine>car_pos = \<ordmasculine>car_pos \<and> \<ordfeminine>i = \<ordmasculine>i \<and> \<ordfeminine>pos_aux = \<ordmasculine>pos_aux \<rbrace> \<union> Id)"
  unfolding stable_def invariant_def collide_def
  apply clarify
  apply simp
  by auto

theorem "invariant_presv_pares \<Gamma> invariant (paresys_spec Carsystem_Spec) {s0} {}"
apply(rule invariant_theorem[where G="sys_guar" and pst = UNIV])
  using functional_correctness apply fastforce
  apply(simp add:stable_def)
  apply(simp add:sys_guar_def)
    apply(rule stable_un_R) apply(rule stable_un_R) apply(rule stable_un_R)
    using stb_guar_forward apply fast
    using stb_guar_backward apply fast
    using stb_guar_obstacle apply fast
    using stb_guar_interrupt
    apply (metis (no_types, lifting) SUP_empty UN_simps(2) stable_id 
            stable_un_S sup_bot.right_neutral sup_commute) 
    using init_sat_inv apply simp 
done

end
