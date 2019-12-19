(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory spec_annotated_fn
imports "../../CTranslation"
begin

declare sep_conj_ac [simp add]

install_C_file all_parsing parse_then_stop "../spec_annotated_fn.c"

end
