(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory many_local_vars
imports
  "../../CTranslation"
begin

(* Avoid memory explosion caused by the C parser generating a huge record
 * containing local variables. *)
declare [[record_codegen = false]]

install_C_file all_parsing parse_then_stop "../many_local_vars.c"

end
