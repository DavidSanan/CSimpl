theory ParallelMonad
imports Main "../../../l4v_without_imports/lib/Monad_WP/NonDetMonad"
begin


type_synonym ('s, 'a, 'b) p_monad = "('s, ('a\<times>'b)) nondet_monad"

definition bind_p :: "('s, 'a) nondet_monad \<Rightarrow> ('s, 'b) nondet_monad  \<Rightarrow> (('s, 'a, 'b) p_monad)"
where
"bind_p f g \<equiv> (\<lambda>s. ({((r'  ,q'),s''). \<exists>s'. (r',s') \<in> fst (f s) \<and> (q', s'') \<in> fst (g s')},
                     (\<exists>s' r'. snd (f s) \<or> (r',s') \<in> fst (f s) \<and> snd (g s')))) 
"

definition
  bind_pl :: "('s, 'a, 'b) p_monad  \<Rightarrow> ('a \<Rightarrow> ('s, 'c) nondet_monad) \<Rightarrow> 
           ('s, 'c) nondet_monad" (infixl ">>=l" 60)
  where
  "bind_pl p f \<equiv> \<lambda>s. (\<Union>(fst ` split f `(\<lambda>x. (fst (fst x), snd x)) ` fst (p s)),
                   True \<in> snd ` split f `(\<lambda>x. (fst (fst x), snd x)) ` fst (p s) \<or> snd (p s))"

definition
  bind_pr :: "('s, 'a, 'b) p_monad  \<Rightarrow> ('b \<Rightarrow> ('s, 'c) nondet_monad) \<Rightarrow> 
           ('s, 'c) nondet_monad" (infixl ">>=r" 60)
  where
  "bind_pr p f \<equiv> \<lambda>s. (\<Union>(fst ` split f `(\<lambda>x. (snd (fst x), snd x)) ` fst (p s)),
                   True \<in> snd ` split f `(\<lambda>x. (snd (fst x), snd x)) ` fst (p s) \<or> snd (p s))"
                   
definition independent:: "('s,'a) nondet_monad \<Rightarrow> ('s,'b) nondet_monad \<Rightarrow> bool"
where
"
independent f g \<equiv> \<forall>s. fst (bind_p f g s) = (\<lambda>((a,b),c). ((b,a),c)) `fst (bind_p g f s)
                      \<and> snd (bind_p f g s) = snd (bind_p g f s) 
"

definition bind_rel :: "(('s, 'a) nondet_monad \<times> ('s, 'b) nondet_monad) set"
where
"bind_rel \<equiv> {(a,b). (\<exists>c. a = b>>=c)}  
"
declare disj_cong [fundef_cong]

lemma "\<exists>x y. y=0"
apply (rule exI)
apply (rule exI [where x="0"])
apply (rule)
done

function par_monad :: "('s, 'a) nondet_monad \<times> nat \<Rightarrow> ('s, 'b) nondet_monad \<times> nat \<Rightarrow> (('s, 'a, 'b) p_monad) set"
where
"
par_monad (f,n) (g,m) = 
  {s'.\<exists>f' f'' g' g'' sf sg.          
    (n=0 \<or> (n>0 \<and> f=f'>>=f'' \<and> sf \<in>  par_monad (f',n - 1) (g,m)) ) \<and> 
    (m=0 \<or> (m>0 \<and> g=g'>>=g'' \<and> sg \<in>  par_monad (f,n) (g',m - 1))) \<and>  
    s'=(\<lambda>s.(fst (bind_p f g s) \<union> 
       (\<lambda>((a,b),c). ((b,a),c)) ` fst (bind_p g f s) \<union> (* invert a,b pair with a map *)
       { ((r',q'),s''). n>0 \<and> (r',s'') \<in> fst ((sf >>=l f'') s) \<and>
                        q' \<in> (\<lambda>x. (snd (fst x))) ` (fst (sf s)) } \<union> 
       { ((r',q'),s''). m>0 \<and> (q',s'') \<in> fst ((sg >>=r g'') s) \<and>
                        r' \<in> (\<lambda>x. (fst (fst x))) ` (fst (sg s))},
       snd (bind_p f g s) \<or>   
       snd (bind_p g f s) \<or>               
       (n > 0 \<and> snd ((sf >>=l f'') s)) \<or> 
       (m > 0 \<and> snd ((sg >>=r g'') s))))}
" 
by auto
termination  
proof
let ?R = "(\<lambda>p. size (snd (snd p))) <*mlex*> (\<lambda>p. size (snd (fst p))) <*mlex*> {}"
show "wf ?R" by (metis wf_empty wf_mlex)
fix n m:: "nat" and f xa ::"'a \<Rightarrow> ('b \<times> 'a) set \<times> bool" and g::"'a \<Rightarrow> ('c \<times> 'a) set \<times> bool"  
assume "(~(n=0))"
then show "(((xa, n - 1), g, m), (f, n), g, m) \<in> ?R"
by (metis (erased, lifting) One_nat_def diff_less fst_conv linorder_not_less mlex_leq mlex_less not_gr0 size_nat snd_conv zero_less_Suc) 
fix n m:: "nat" and f ::"'a \<Rightarrow> ('b \<times> 'a) set \<times> bool" and xc g::"'a \<Rightarrow> ('c \<times> 'a) set \<times> bool"  
assume "(~(m=0))"
then show "(((f, n), xc, m - 1), (f, n), g, m) \<in> ?R"
by (metis (erased, lifting) One_nat_def diff_less mlex_less not_gr0 size_nat snd_conv zero_less_Suc)
qed
(*
lemma par_monad_0: "par_monad (f,0) (g,0) = 
      {\<lambda>s.(fst (bind_p f g s) \<union> (\<lambda>((a,b),c). ((b,a),c)) ` fst (bind_p g f s),
           snd (bind_p f g s) \<or> snd (bind_p g f s))}"


lemma par_monad_eq: "independent f g \<Longrightarrow> par_monad (f,0) (g,0) = par_monad (g,0) (f,0)" *)


(* function (domintros) par_monadx :: "('s, 'a) nondet_monad \<Rightarrow> ('s, 'b) nondet_monad \<Rightarrow> ('s, 'a, 'b) p_monad"
where
"
par_monadx f g = 
(\<lambda>s.({((r'  ,q'),s''). \<exists>s'. (r',s') \<in> fst (f s) \<and> (q', s'') \<in> fst (g s')}
\<union> {((r',q'),s''). \<exists>s'. (q',s') \<in> fst (g s) \<and> (r', s'') \<in> fst (f s')}  
\<union> { ((r',q'),s''). \<exists>f' f''.  f= f' >>= f'' \<and>
                       (r',s'') \<in> fst (((par_monadx f' g) >>=l f'') s) \<and>
                       q' \<in> (\<lambda>x. (snd (fst x))) ` (fst ((par_monadx f' g) s)) }
\<union> { ((r',q'),s''). \<exists>g' g''.  g= g' >>= g'' \<and>
                       (q',s'') \<in> fst (((par_monadx f g') >>=r g'') s) \<and>
                       r' \<in> (\<lambda>x. (fst (fst x))) ` (fst ((par_monadx f g') s))},
                       snd (f s) \<or> 
                       (\<exists>s' r'. (r',s') \<in> fst (f s) \<and> snd (g s'))
                       \<or> (\<exists>f' f''.  f= f' >>= f'' \<and> ((f s) \<noteq> (f' s)) \<and>
                          snd (((par_monadx f' g) >>=l f'') s))
                       \<or> (\<exists>g' g''.  g= g' >>= g'' \<and>  ((g s) \<noteq> (g' s)) \<and>
                          snd (((par_monadx f g') >>=r g'') s))
                       ))
"
apply (metis prod.collapse)
by auto

declare disj_cong [fundef_cong del] *)
end