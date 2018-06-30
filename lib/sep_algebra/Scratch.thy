theory Scratch
imports Main Nat_Transfer Lifting "Separation_Algebra"
"Sep_Heap_Instance"
                
keywords "sep_record" :: thy_decl
begin
notation fcomp (infixl "\<circ>>" 60)
notation scomp (infixl "\<circ>\<rightarrow>" 60)




subsection {* Auxiliary functions *}


 declare [[show_types]]
  declare [[show_sorts]]
  declare [[show_consts]]


(* 
value "Record.iso_tuple_fst foo_ext_Tuple_Iso  \<lparr>uno=None,dos=None\<rparr>"
find_theorems "sta_ext"

thm foo.simps foo.select_defs foo.defs foo.surjective foo.equality foo.fold_congs foo.unfold_congs foo.ext_induct foo.extend_def
thm uno_def dos_def   foo_ext_Tuple_Iso_def tuple_iso_tuple_def
thm foo_ext_def  Rep_foo_ext tuple_iso_tuple  Record.tuple_iso_tuple_def 
thm foo.fields_def 
*)
record 'a a = uno :: "'a "
record ('a,'b) a1 = "'a a" + tres::"(nat \<Rightarrow> ('b option))"


instantiation a_ext::("{sep_algebra}","{sep_algebra}") sep_algebra
begin                             
definition zero_a_ext_def : "0 \<equiv> \<lparr>a.uno= 0,  \<dots>  = 0 \<rparr>"
definition plus_a_ext_def: "p1  + p2  \<equiv> \<lparr>a.uno= ((a.uno p1) +  (a.uno p2)),  \<dots> = (a.more p1)+(a.more p2)\<rparr>"
definition sep_disj_a_ext_def: "p1 ## p2 \<equiv> (((a.uno p1) ## (a.uno p2)) \<and>  ((a.more p1) ## (a.more p2)))"

instance
  apply default        
        apply (simp add: sep_disj_a_ext_def zero_a_ext_def)
       apply (simp add: sep_disj_commute sep_disj_a_ext_def)       
      apply (simp add: zero_a_ext_def  plus_a_ext_def)
     apply (simp add: plus_a_ext_def sep_disj_a_ext_def sep_disj_commute sep_add_commute )     
    apply (simp add: plus_a_ext_def sep_add_assoc sep_disj_a_ext_def)    
   apply (simp add: sep_disj_a_ext_def plus_a_ext_def)
   apply (fastforce intro:sep_disj_addD1)
  apply (simp add: sep_disj_a_ext_def prod_def plus_a_ext_def sep_disj_addI1)  
  done
end 
 
instantiation a1_ext::(type,sep_algebra) sep_algebra
begin                             
definition zero_a1_ext_def: "0 \<equiv> \<lparr>a1.tres = 0, \<dots>  = 0 \<rparr>"
definition
 plus_a1_ext_def  : " p1  + p2 \<equiv> 
       \<lparr>a1.tres = ((a1.tres (a.extend (SOME (y::('a list) a). True) p1)) +  (a1.tres (a.extend (SOME (y::('a list) a). True) p2))),
          \<dots> = (a1.more (a.extend (SOME (y::('a list) a). True) p1))+(a1.more (a.extend (SOME (y::('a list) a). True) p2))\<rparr>"
definition sep_disj_a1_ext_def: " p1 ##  p2 \<equiv> 
  (( (a1.tres (a.extend (SOME (y::('a list) a). True) p1)) ##  (a1.tres (a.extend (SOME (y::('a list) a). True) p2))) \<and> 
   ((a1.more (a.extend (SOME (y::('a list) a). True) p1)) ## (a1.more (a.extend (SOME (y::('a list) a). True) p2))))"

instance 
  apply default        
          apply (simp add: sep_disj_a1_ext_def zero_a1_ext_def a.extend_def)
        apply (simp add: sep_disj_a1_ext_def zero_a1_ext_def sep_disj_commute)
       apply (simp add: plus_a1_ext_def zero_a1_ext_def a.extend_def ) 
       apply (metis  a1.select_convs a1.ext_surjective)
      apply (simp add: zero_a1_ext_def  plus_a1_ext_def sep_disj_a1_ext_def sep_disj_commute sep_add_commute)
     apply (simp add: plus_a1_ext_def sep_disj_a1_ext_def sep_disj_commute sep_add_commute a.extend_def sep_add_assoc)     
    apply (simp add: plus_a1_ext_def sep_add_assoc sep_disj_a1_ext_def a.extend_def) 
    apply (fastforce dest:sep_disj_addD)
   apply (simp add: sep_disj_a1_ext_def plus_a1_ext_def a.extend_def prod_def sep_disj_addI1)      
  done  
end

thm plus_a1_ext_def

record foo = uno :: "(nat option)"
             dos :: "(nat option)"
record sta = foo + tres::"(nat\<Rightarrow>nat option)"
record sta1 = sta + cuatro::"(nat\<Rightarrow>nat option)"

record foo1 = tres::"(nat\<Rightarrow>nat option)"

ML {*
open Record
*}

ML {*
val u = implode
val x = @{const_name "Trueprop"}
val bool_type = Type (@{type_name bool},[])
val bool_type1 = @{typ nat}
val bool_type = Type (@{type_name bool},[bool_type,bool_type])
val fun_type = Type ("Scratch.a1_scheme",[bool_type,bool_type])
val record_type = Type(@{type_name a1_ext},[bool_type,bool_type])
val record_info = (Record.get_hierarchy @{theory} ("Scratch.a1",[ @{typ bool},@{typ bool}]));
val list_sorts = Sign.all_classes @{theory}
val record_name = @{term "a::(('a,'b) Scratch.a1)"}
val rec_type = @{typ "((nat option,unit,unit) Scratch.a1_scheme)"}
val x = Sign.of_sort @{theory} (rec_type,@{sort sep_algebra})
val y =  @{type_name foo_ext}
(* val record_info = (Record.the_info @{theory} "Scratch.a");
val record_info = (Record.the_info @{theory} "Scratch.sta1");
val fields = #fields record_info;
val parent = #parent record_info;
*)

fun proof_sep_record rec_name types thy = 
  let val s = (@{make_string} x); 
      val record_name = @{type_name foo_ext} in 
      thy |> Class.instantiation ([rec_name],[("'a", @{sort sep_algebra})], @{sort sep_algebra}) 
  end;


val _ =
  Outer_Syntax.command @{command_keyword sep_record} "proof separation on a record"
    (Parse.type_const -- Scan.option (Scan.repeat1 Parse.const)
    >> (fn (x,xs) =>  (proof_sep_record x xs) |> 
                 Toplevel.begin_local_theory true #> Toplevel.end_local_theory));

*}

sep_record Scratcfoo_ext


locale x =
 fixes f::"nat \<Rightarrow> nat"
 assumes a1:"f x = 0"
 notes a1 
thm x_def
context x
begin 

end



instantiation foo_ext::(sep_algebra) sep_algebra
begin                             
definition zero_foo_ext_def : "0 \<equiv> \<lparr>foo.uno= 0, foo.dos=0, \<dots>  = 0 \<rparr>"
definition plus_foo_ext_def: "plus_foo_ext p1  p2  \<equiv> \<lparr>foo.uno= ((foo.uno p1) +  (foo.uno p2)), foo.dos = (foo.dos p1)+(foo.dos p2), \<dots> = (foo.more p1)+(foo.more p2)\<rparr>"
definition sep_disj_foo_ext_def: "sep_disj_foo_ext p1 p2 \<equiv> (((foo.uno p1) ## (foo.uno p2)) \<and> ((foo.dos p1) ## (foo.dos p2)) \<and> ((foo.more p1) ## (foo.more p2)))"

instance
  apply default        
        apply (simp add: sep_disj_foo_ext_def zero_foo_ext_def)
       apply (simp add: sep_disj_commute sep_disj_foo_ext_def)       
      apply (simp add: zero_foo_ext_def  plus_foo_ext_def)
     apply (simp add: plus_foo_ext_def sep_disj_foo_ext_def sep_disj_commute sep_add_commute )     
    apply (simp add: plus_foo_ext_def sep_add_assoc sep_disj_foo_ext_def)    
   apply (simp add: sep_disj_foo_ext_def plus_foo_ext_def)
   apply (fastforce intro:sep_disj_addD1)
  apply (simp add: sep_disj_foo_ext_def prod_def plus_foo_ext_def sep_disj_addI1)  
  done
end 




record foo1a = tres::"Scratch.sta"

definition extend1:: "foo \<Rightarrow> 'b foo1_ext \<Rightarrow> ('b foo1_ext) foo_ext"
where
"extend1 f1 f2 \<equiv> foo.extend f1 f2
"



instantiation sta_ext::(sep_algebra) sep_algebra
begin                             
definition zero_sta_ext_def: "0 \<equiv> \<lparr>sta.tres = 0, \<dots>  = 0 \<rparr>"
definition
 plus_sta_ext_def  : "p1 + p2 \<equiv> 
       \<lparr>sta.tres = ((sta.tres (foo.extend (SOME y. True) p1)) +  (sta.tres (foo.extend (SOME y. True) p2))), \<dots> = (sta.more (foo.extend (SOME y. True) p1))+(sta.more (foo.extend (SOME y. True) p2))\<rparr>"
definition sep_disj_sta_ext_def: "p1 ##  p2 \<equiv> 
  (( (sta.tres (foo.extend (SOME y. True) p1)) ##  (sta.tres (foo.extend (SOME y. True) p2))) \<and> 
   ((sta.more (foo.extend (SOME y. True) p1)) ## (sta.more (foo.extend (SOME y. True) p2))))"

instance
  apply default        
          apply (simp add: sep_disj_sta_ext_def zero_sta_ext_def foo.extend_def)
        apply (simp add: sep_disj_sta_ext_def zero_sta_ext_def sep_disj_commute)
       apply (simp add: plus_sta_ext_def zero_sta_ext_def foo.extend_def ) 
       apply (metis  sta.select_convs sta.ext_surjective)
      apply (simp add: zero_sta_ext_def  plus_sta_ext_def sep_disj_sta_ext_def sep_disj_commute sep_add_commute)
     apply (simp add: plus_sta_ext_def sep_disj_sta_ext_def sep_disj_commute sep_add_commute foo.extend_def sep_add_assoc)     
    apply (simp add: plus_sta_ext_def sep_add_assoc sep_disj_sta_ext_def foo.extend_def) 
    apply (fastforce dest:sep_disj_addD)
   apply (simp add: sep_disj_sta_ext_def plus_sta_ext_def foo.extend_def prod_def sep_disj_addI1)      
  done  
end
thm plus_sta_ext_def


instantiation sta1_ext::(sep_algebra) sep_algebra
begin                             
definition zero_sta1_ext_def: "0 \<equiv> \<lparr>sta1.cuatro = 0, \<dots>  = 0 \<rparr>"
definition
 plus_sta1_ext_def  : "p1 + p2 \<equiv> 
       \<lparr>sta1.cuatro = ((sta1.cuatro (sta.extend (SOME y. True) p1)) +  
                      (sta1.cuatro (sta.extend (SOME y. True) p2))), 
       \<dots> = (sta1.more (sta.extend (SOME y. True) p1))+
            (sta1.more (sta.extend (SOME y. True) p2))\<rparr>"

definition sep_disj_sta1_ext_def: "p1 ##  p2 \<equiv> 
  (( (sta1.cuatro (sta.extend (SOME y. True) p1)) ##  
     (sta1.cuatro (sta.extend (SOME y. True) p2))) \<and> 
   ((sta1.more (sta.extend (SOME y. True) p1)) ## 
     (sta1.more (sta.extend (SOME y. True) p2))))"

instance
  apply default        
          apply (simp add: sep_disj_sta1_ext_def zero_sta1_ext_def sta.extend_def)
        apply (simp add: sep_disj_sta1_ext_def zero_sta1_ext_def sep_disj_commute)
       apply (simp add: plus_sta1_ext_def zero_sta1_ext_def sta.extend_def)
       apply (metis sta1.ext_surjective sta1.select_convs)               
      apply (simp add: zero_sta1_ext_def  plus_sta1_ext_def sep_disj_sta1_ext_def sep_disj_commute sep_add_commute)
     apply (simp add: plus_sta1_ext_def sep_disj_sta1_ext_def sep_disj_commute sep_add_commute sta.extend_def sep_add_assoc)     
    apply (simp add: plus_sta1_ext_def sep_add_assoc sep_disj_sta1_ext_def sta.extend_def) 
    apply (fastforce dest:sep_disj_addD)
   apply (simp add: sep_disj_sta1_ext_def plus_sta1_ext_def sta.extend_def prod_def sep_disj_addI1)      
  done  
end





thm Scratch.plus_foo_ext_inst.plus_foo_ext
thm sep_disj_fun_def foo.extend_def
thm foo.ext_inject sta.surjective 
thm    sta.surjective 
thm    foo.select_convs(3) 
thm    foo.select_convs(3) 
thm    sta.cases_scheme 
thm    sta.select_convs(1) 
thm    sta.select_convs(2)
thm sta1.ext_surjective sta1.surjective 
thm sta1.select_convs sta.select_convs foo.select_convs





record mm1 = uno::"(nat \<Rightarrow> nat option)"
             dos::"(nat option)"

instantiation mm1_ext::(sep_algebra) sep_algebra

begin                             
definition zero_mm1_ext :: "('a::sep_algebra) mm1_ext" 
where "zero_mm1_ext \<equiv> \<lparr>mm1.uno= 0, mm1.dos=0, \<dots>  = 0 \<rparr>"
definition "plus_mm1_ext p1 p2  \<equiv> \<lparr>mm1.uno= ((mm1.uno p1) + (mm1.uno p2)), mm1.dos = (mm1.dos p1)+(mm1.dos p2), \<dots> = (mm1.more p1)+(mm1.more p2)\<rparr>"
definition "sep_disj_mm1_ext p1 p2 \<equiv> (((mm1.uno p1) ## (mm1.uno p2)) \<and> ((mm1.dos p1) ## (mm1.dos p2)) \<and> ((mm1.more p1) ## (mm1.more p2)))"

instance
  apply default        
        apply (simp only: sep_disj_mm1_ext_def zero_mm1_ext_def) apply auto
       apply (simp add: sep_disj_commute sep_disj_mm1_ext_def)       
      apply (simp add: zero_mm1_ext_def  plus_mm1_ext_def)
     apply (simp add: plus_mm1_ext_def sep_disj_mm1_ext_def sep_disj_commute sep_add_commute )     
    apply (simp add: plus_mm1_ext_def sep_add_assoc sep_disj_mm1_ext_def)    
   apply (simp add: sep_disj_mm1_ext_def plus_mm1_ext_def)
   apply (fastforce intro:sep_disj_addD1)
  apply (simp add: sep_disj_mm1_ext_def prod_def plus_mm1_ext_def sep_disj_addI1)  
  done
end



thm Scratch.plus_mm1_ext_inst.plus_mm1_ext

definition a::"foo \<Rightarrow> foo \<Rightarrow> bool"
 where 
"a x y = x##y"



definition b::"foo \<Rightarrow> unit foo_ext"
 where 
"b x \<equiv> x"




schematic_lemma "P ?x \<Longrightarrow> P y"
by auto



lemma "P x \<Longrightarrow> P y"
by (auto simp add: t)

definition p::"'a set \<Rightarrow> 'a list"
where
"p s \<equiv> []
"

fun log :: "natural \<Rightarrow> natural \<Rightarrow> natural" where
  "log b i = (if b \<le> 1 \<or> i < b then 1 else 1 + log b (i div b))"

definition inc_shift :: "natural \<Rightarrow> natural \<Rightarrow> natural" where
  "inc_shift v k = (if v = k then 1 else k + 1)"

definition minus_shift :: "natural \<Rightarrow> natural \<Rightarrow> natural \<Rightarrow> natural" where
  "minus_shift r k l = (if k < l then r + k - l else k - l)"


subsection {* Random seeds *}

type_synonym seed = "natural \<times> natural"

primrec "next" :: "seed \<Rightarrow> natural \<times> seed" where
  "next (v, w) = (let
     k =  v div 53668;
     v' = minus_shift 2147483563 ((v mod 53668) * 40014) (k * 12211);
     l =  w div 52774;
     w' = minus_shift 2147483399 ((w mod 52774) * 40692) (l * 3791);
     z =  minus_shift 2147483562 v' (w' + 1) + 1
   in (z, (v', w')))"

definition split_seed :: "seed \<Rightarrow> seed \<times> seed" where
  "split_seed s = (let
     (v, w) = s;
     (v', w') = snd (next s);
     v'' = inc_shift 2147483562 v;
     w'' = inc_shift 2147483398 w
   in ((v'', w'), (v', w'')))"


subsection {* Base selectors *}

fun iterate :: "natural \<Rightarrow> ('b \<Rightarrow> 'a \<Rightarrow> 'b \<times> 'a) \<Rightarrow> 'b \<Rightarrow> 'a \<Rightarrow> 'b \<times> 'a" where
  "iterate k f x = (if k = 0 then Pair x else f x \<circ>\<rightarrow> iterate (k - 1) f)"

definition range :: "natural \<Rightarrow> seed \<Rightarrow> natural \<times> seed" where
  "range k = iterate (log 2147483561 k)
      (\<lambda>l. next \<circ>\<rightarrow> (\<lambda>v. Pair (v + l * 2147483561))) 1
    \<circ>\<rightarrow> (\<lambda>v. Pair (v mod k))"

lemma range:
  "k > 0 \<Longrightarrow> fst (range k s) < k"
  by (simp add: range_def split_def less_natural_def del: log.simps iterate.simps)

definition select :: "'a list \<Rightarrow> seed \<Rightarrow> 'a \<times> seed" where
  "select xs = range (natural_of_nat (length xs))
    \<circ>\<rightarrow> (\<lambda>k. Pair (nth xs (nat_of_natural k)))"
     
lemma select:
  assumes "xs \<noteq> []"
  shows "fst (select xs s) \<in> set xs"
proof -
  from assms have "natural_of_nat (length xs) > 0" by (simp add: less_natural_def)
  with range have
    "fst (range (natural_of_nat (length xs)) s) < natural_of_nat (length xs)" by best
  then have
    "nat_of_natural (fst (range (natural_of_nat (length xs)) s)) < length xs" by (simp add: less_natural_def)
  then show ?thesis
    by (simp add: split_beta select_def)
qed

primrec pick :: "(natural \<times> 'a) list \<Rightarrow> natural \<Rightarrow> 'a" where
  "pick (x # xs) i = (if i < fst x then snd x else pick xs (i - fst x))"

lemma pick_member:
  "i < listsum (map fst xs) \<Longrightarrow> pick xs i \<in> set (map snd xs)"
  by (induct xs arbitrary: i) (simp_all add: less_natural_def)

lemma pick_drop_zero:
  "pick (filter (\<lambda>(k, _). k > 0) xs) = pick xs"
  by (induct xs) (auto simp add: fun_eq_iff less_natural_def minus_natural_def)

lemma pick_same:
  "l < length xs \<Longrightarrow> Random.pick (map (Pair 1) xs) (natural_of_nat l) = nth xs l"
proof (induct xs arbitrary: l)
  case Nil then show ?case by simp
next
  case (Cons x xs) then show ?case by (cases l) (simp_all add: less_natural_def)
qed

definition select_weight :: "(natural \<times> 'a) list \<Rightarrow> seed \<Rightarrow> 'a \<times> seed" where
  "select_weight xs = range (listsum (map fst xs))
   \<circ>\<rightarrow> (\<lambda>k. Pair (pick xs k))"

lemma select_weight_member:
  assumes "0 < listsum (map fst xs)"
  shows "fst (select_weight xs s) \<in> set (map snd xs)"
proof -
  from range assms
    have "fst (range (listsum (map fst xs)) s) < listsum (map fst xs)" .
  with pick_member
    have "pick xs (fst (range (listsum (map fst xs)) s)) \<in> set (map snd xs)" .
  then show ?thesis by (simp add: select_weight_def scomp_def split_def) 
qed

lemma select_weight_cons_zero:
  "select_weight ((0, x) # xs) = select_weight xs"
  by (simp add: select_weight_def less_natural_def)

lemma select_weight_drop_zero:
  "select_weight (filter (\<lambda>(k, _). k > 0) xs) = select_weight xs"
proof -
  have "listsum (map fst [(k, _)\<leftarrow>xs . 0 < k]) = listsum (map fst xs)"
    by (induct xs) (auto simp add: less_natural_def, simp add: plus_natural_def)
  then show ?thesis by (simp only: select_weight_def pick_drop_zero)
qed

lemma select_weight_select:
  assumes "xs \<noteq> []"
  shows "select_weight (map (Pair 1) xs) = select xs"
proof -
  have less: "\<And>s. fst (range (natural_of_nat (length xs)) s) < natural_of_nat (length xs)"
    using assms by (intro range) (simp add: less_natural_def)
  moreover have "listsum (map fst (map (Pair 1) xs)) = natural_of_nat (length xs)"
    by (induct xs) simp_all
  ultimately show ?thesis
    by (auto simp add: select_weight_def select_def scomp_def split_def
      fun_eq_iff pick_same [symmetric] less_natural_def)
qed

definition k::"nat \<Rightarrow> nat"
where 
"k n \<equiv> n+1
"

ML {* val seed = Unsynchronized.ref 
   (nat_of_natural (Code_Numeral.natural_of_integer 0)); *}

ML \<open> @{code k} (@{code Code_Numeral.nat_of_integer} 6)\<close>


subsection {* @{text ML} interface *}

code_reflect Random_Engine1
  functions range select select_weight

ML {*
structure Random_Engine =
struct

open Random_Engine;

type seed = Code_Numeral.natural * Code_Numeral.natural;

local

val seed = Unsynchronized.ref 
  (let
    val now = Time.toMilliseconds (Time.now ());
    val (q, s1) = IntInf.divMod (now, 2147483562);
    val s2 = q mod 2147483398;
  in apply2 Code_Numeral.natural_of_integer (s1 + 1, s2 + 1) end);

in

fun next_seed () =
  let
    val (seed1, seed') = @{code split_seed} (! seed)
    val _ = seed := seed'
  in
    seed1
  end

fun run f =
  let
    val (x, seed') = f (! seed);
    val _ = seed := seed'
  in x end;

end;

end;
*}

hide_type (open) seed
hide_const (open) inc_shift minus_shift log "next" split_seed
  iterate range select pick select_weight
hide_fact (open) range_def

no_notation fcomp (infixl "\<circ>>" 60)
no_notation scomp (infixl "\<circ>\<rightarrow>" 60)

end