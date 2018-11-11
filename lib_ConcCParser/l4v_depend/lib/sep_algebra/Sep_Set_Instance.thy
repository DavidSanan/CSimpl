

(* Author: David Sanan 2015
           sanan@ntu.edu.sg
*)

chapter "Sets as an Instance of Separation Algebra"

theory Sep_Set_Instance
imports Separation_Algebra_Base
begin

text {*
  Instantiation of a the separation algebra to a set, i.e.\ a
  function from any type to bool.
*}

text{* 
The separation algebra class is defined as an associative/commutative monoid. It requires the 
definition of  a @{term zero} element defining the identity element 
of the datatype where separation is applied over, 
a @{term plus} operation defining the sum of two elements, and a @{term sep_disj} operation 
defining the separation disjunction. Additionally assumes 7 lemmas specifying to check the monoid
properties: commutativity for @{term plus} and @{term sep_disj}, 
@{term zero} is the identity element for @{term plus} operation,
associativity of @{term plus}, and distribution of  @{term plus} and @{term sep_disj}.
*}

text{*
@{term zero} operation is defined as a the empty set.
*}
instantiation "set" :: (type) zero
begin
  definition zero_set_def: "0 \<equiv> {}"
  instance ..
end
text{*
@{term plus} operation is defined as a the union of sets.
*}
instantiation "set" :: (type) plus
begin
  definition plus_set_def: "m1 + m2 \<equiv> m1 \<union> m2"
  instance ..
end

instantiation "set" :: (type) sep_algebra
begin

text{*
@{term sep_disj} is defined as a boolean equation checking that the intersection 
of two sets is empty.
*}
definition
  sep_disj_set_def: "sep_disj m1 m2 \<equiv> m1 \<inter> m2 = {}"

instance
  apply standard
        apply (simp add: sep_disj_set_def zero_set_def)
       apply (fastforce simp: sep_disj_set_def)
      apply (simp add: plus_set_def zero_set_def)
     apply (simp add: plus_set_def sep_disj_set_def)
     apply fastforce     
    apply (simp add: plus_set_def)
    apply fastforce
  apply (simp add: sep_disj_set_def plus_set_def)
  apply fastforce
apply (simp add: sep_disj_set_def plus_set_def)
apply fastforce  
done

end

text {*
  For the actual type @{text "+"} are
   @{text "\<union>"}:
*}


lemma plus_set_conv: "a + b = a \<union> b"
  by (auto simp: plus_set_def)

lemmas set_convs = plus_set_conv

text {*
  Any set can now act as a separation set without further work:
*}
lemma
  fixes h :: "'foo set"
  shows "(P ** Q ** H) h = (Q ** H ** P) h"
  by (simp add: sep_conj_ac)

end
