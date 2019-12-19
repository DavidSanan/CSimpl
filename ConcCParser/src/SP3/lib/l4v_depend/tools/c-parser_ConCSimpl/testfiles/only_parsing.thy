(******************************************************************************
 * Copyright (c) 2016-2017 Nanyang Technological University, Singapore
 * 
 * All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are
 * met:
 *
 *     * Redistributions of source code must retain the above copyright
 *       notice, this list of conditions and the following disclaimer.
 *
 *     * Redistributions in binary form must reproduce the above
 *       copyright notice, this list of conditions and the following
 *       disclaimer in the documentation and/or other materials provided
 *       with the distribution.
 *
 *     * Neither the name of the copyright holders nor the names of its
 *       contributors may be used to endorse or promote products derived
 *       from this software without specific prior written permission.
 *
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
 * "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
 * LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
 * A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
 * OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
 * SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
 * LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
 * DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
 * THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
 * (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
 * OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 ******************************************************************************)

theory only_parsing
imports
  "only_parsing/analsignedoverflow"
  "only_parsing/array_of_ptr"
  "only_parsing/arrays"
  "only_parsing/basic_char"
  "only_parsing/bigstruct"
  "only_parsing/breakcontinue"
  "only_parsing/bug20060707"
  "only_parsing/bug_mvt20110302"
  "only_parsing/bugzilla180"
  "only_parsing/bugzilla181"
  "only_parsing/bugzilla182"
  "only_parsing/builtins"
  "only_parsing/charlit"
  "only_parsing/dc_20081211"
  "only_parsing/dc_embbug"
  "only_parsing/decl_only"
  "only_parsing/dont_translate"
  "only_parsing/dupthms"
  "only_parsing/emptystmt"
  "only_parsing/extern_builtin"
  "only_parsing/extern_dups"
  "only_parsing/factorial"
  "only_parsing/fncall"
  "only_parsing/fnptr"
  "only_parsing/gcc_attribs"
  "only_parsing/ghoststate1"
  "only_parsing/ghoststate2"
  "only_parsing/globals_fn"
  "only_parsing/globals_in_record"
  "only_parsing/globinits"
  "only_parsing/guard_while"
  "only_parsing/hard_struct_securify"
  "only_parsing/hexliteral"
  "only_parsing/initialised_decls"
  "only_parsing/inner_fncalls"
  "only_parsing/int_promotion"
  "only_parsing/isa2014"
  "only_parsing/jiraver039"
  "only_parsing/jiraver092"
  "only_parsing/jiraver105"
  "only_parsing/jiraver110"
  "only_parsing/jiraver150"
  "only_parsing/jiraver224"
  "only_parsing/jiraver253"
  "only_parsing/jiraver254"
  "only_parsing/jiraver307"
  "only_parsing/jiraver310"
  "only_parsing/jiraver313"
  "only_parsing/jiraver315"
  "only_parsing/jiraver332"
  "only_parsing/jiraver336"
  "only_parsing/jiraver337"
  "only_parsing/jiraver344"
  "only_parsing/jiraver345"
  "only_parsing/jiraver384"
  "only_parsing/jiraver400"
  "only_parsing/jiraver422"
  "only_parsing/jiraver426"
  "only_parsing/jiraver429"
  "only_parsing/jiraver432"
  "only_parsing/jiraver434"
  "only_parsing/jiraver439"
  "only_parsing/jiraver440"
  "only_parsing/jiraver443a"
  "only_parsing/jiraver443"
  "only_parsing/jiraver456"
  "only_parsing/jiraver464"
  "only_parsing/jiraver473"
  "only_parsing/jiraver54"
  "only_parsing/jiraver550"
  "only_parsing/kmalloc"
  "only_parsing/list_reverse_norm"
  "only_parsing/list_reverse"
  "only_parsing/locvarfncall"
  "only_parsing/longlong"
  "only_parsing/many_local_vars"
  "only_parsing/modifies_assumptions"
  "only_parsing/modifies_speed"
  "only_parsing/multi_deref"
  "only_parsing/multidim_arrays"
  "only_parsing/mutrec_modifies"
  "only_parsing/parse_addr"
  "only_parsing/parse_c99block"
  "only_parsing/parse_complit"
  "only_parsing/parse_dowhile"
  "only_parsing/parse_enum"
  "only_parsing/parse_fncall"
  "only_parsing/parse_forloop"
  "only_parsing/parse_include"
  "only_parsing/parse_protos"
  "only_parsing/parse_retfncall"
  "only_parsing/parse_sizeof"
  "only_parsing/parse_someops"
  "only_parsing/parse_struct_array"
  "only_parsing/parse_struct"
  "only_parsing/parse_switch"
  "only_parsing/parse_typecast"
  "only_parsing/parse_voidfn"
  "only_parsing/phantom_mstate"
  "only_parsing/populate_globals"
  "only_parsing/postfixOps"
  "only_parsing/protoparamshadow"
  "only_parsing/ptr_auxupd"
  "only_parsing/ptr_diff"
  "only_parsing/ptr_modifies"
  "only_parsing/really_simple"
  "only_parsing/relspec"
  "only_parsing/retprefix"
  "only_parsing/selection_sort"
  "only_parsing/shortcircuit"
  "only_parsing/signed_div"
  "only_parsing/signedoverflow"
  "only_parsing/simple_annotated_fn"
  "only_parsing/simple_constexpr_sizeof"
  "only_parsing/simple_fn"
  "only_parsing/sizeof_typedef"
  "only_parsing/spec_annotated_fn"
  "only_parsing/spec_annotated_voidfn"
  "only_parsing/swap"
  "only_parsing/switch_unsigned_signed"
  "only_parsing/test_shifts"
  "only_parsing/ummbug20100217"
  "only_parsing/untouched_globals"
  "only_parsing/variable_munge"
  "only_parsing/varinit"
  "only_parsing/void_ptr_init"
  "only_parsing/volatile_asm"
  (* *)
  "only_parsing/kernel"
  "only_parsing/kernel_xm"
begin
end