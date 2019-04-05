(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory analsignedoverflow
imports "../../CTranslation"
begin

declare [[anal_integer_conversion=true]]
install_C_file all_parsing parse_then_stop "../analsignedoverflow.c"

end
