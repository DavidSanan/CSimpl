(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory fncall
imports "../../CTranslation"
begin

declare sep_conj_ac [simp add]

primrec
  fac :: "Nat.nat \<Rightarrow> Nat.nat"
where
  "fac 0 = 1"
| "fac (Suc n) = (Suc n) * fac n"

install_C_file all_parsing parse_then_stop "../fncall.c"

end
