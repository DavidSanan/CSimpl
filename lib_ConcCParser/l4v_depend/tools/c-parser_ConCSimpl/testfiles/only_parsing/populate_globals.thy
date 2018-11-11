(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory populate_globals
imports "../../CTranslation"
begin

declare [[globals_all_addressed=true,populate_globals=true]]
  install_C_file all_parsing parse_then_stop "../globsall_addressed.c"

end
