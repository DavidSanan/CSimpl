theory Foo

imports ArincQueuing

begin

find_theorems Sta

thm lrghoare.Basic

lemma "Sta ( {s. \<forall>s'. (Normal s, s') \<in> rtrancl R \<longrightarrow> s' \<in> Normal ` Q}) R"
  apply (clarsimp simp add: Sta_def)
  by (metis (no_types, hide_lams) converse_rtrancl_into_rtrancl imageE rtrancl.rtrancl_refl)
  

end