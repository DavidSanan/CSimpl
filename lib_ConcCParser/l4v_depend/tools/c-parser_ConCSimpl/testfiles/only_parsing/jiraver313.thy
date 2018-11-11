(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory jiraver313
  imports "../../CTranslation"
begin

ML {* Feedback.verbosity_level := 6 *}

declare [[calculate_modifies_proofs = false ]]

install_C_file all_parsing parse_then_stop memsafe "../jiraver313.c"

end
