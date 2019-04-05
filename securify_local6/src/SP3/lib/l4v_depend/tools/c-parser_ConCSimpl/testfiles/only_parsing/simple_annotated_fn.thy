(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory simple_annotated_fn
imports "../../CTranslation"
begin

consts
  FACT :: "32 word \<Rightarrow> 32 word"

(* defining an appropriate FACT is left as an exercise for the reader
primrec
  "FACT 0 = 1"
  "FACT (Suc n) = Suc n * FACT n"
*)

install_C_file all_parsing parse_then_stop "../simple_annotated_fn.c"

end
