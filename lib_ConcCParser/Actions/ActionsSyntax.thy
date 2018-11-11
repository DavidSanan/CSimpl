theory ActionsSyntax
imports Main "../l4v_without_imports/lib/sep_algebra/Sep_Heap_Instance"
begin 
type_synonym 'a bexp = "'a \<Rightarrow> bool"

datatype 'a act =
    After  "'a bexp" "'a bexp"  ("_ \<propto> _"  [60,20] 89)
  | Satis "'a bexp"  ("\<lceil> _ \<rceil>"  [60] 89)
  | Star "'a act" "'a act"  ("_ *\<^sub>a _ "  [60,30] 89)
    (* *)
  | Imp "'a act" "'a act" ("_ \<longrightarrow>\<^sub>a _ "  [60,30] 89)
  | Or  "'a act" "'a act" ("_ \<or>\<^sub>a _ "  [60,30] 89)
  | And  "'a act" "'a act" ("_ \<and>\<^sub>a _ "  [60,30] 89)
  | Not "'a act" ("\<not>\<^sub>a _"  [180] 89)
end