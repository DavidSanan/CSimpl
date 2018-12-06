(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory selection_sort
imports "../../CTranslation"
begin

install_C_file all_parsing parse_then_stop "../selection_sort.c"

end
