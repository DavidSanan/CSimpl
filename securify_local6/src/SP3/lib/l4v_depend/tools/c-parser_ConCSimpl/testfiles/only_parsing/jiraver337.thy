(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory jiraver337
  imports "../../CTranslation"
begin

ML\<open>warning "problem of cpp being probably disabled due to the next line:"\<close>
(* declare [[cpp_path=""]] *)
  install_C_file all_parsing parse_then_stop "../jiraver337.c"

end
