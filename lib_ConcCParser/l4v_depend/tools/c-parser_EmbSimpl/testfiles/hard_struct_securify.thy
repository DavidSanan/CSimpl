(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory hard_struct_securify
imports
  "../CTranslation"
begin


install_C_file "hard_struct_securify.c" 

context hard_struct_securify begin
definition h
where
"h \<equiv>global_'_update"
thm globals.equality 
thm mk_foo_body_def eek_C_update_def  global_'_update_def fld_C_update_def
find_theorems "zuzu_'"
(*thm globals.zuzu_'_def*)

find_theorems "zozo"

find_theorems "zyzy"
(*thm zyzy_def*)

end

end
