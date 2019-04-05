(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory swap
imports "../../CTranslation"
begin

declare hrs_simps [simp add]
declare sep_conj_ac [simp add]

install_C_file all_parsing parse_then_stop memsafe "../swap.c"

end
