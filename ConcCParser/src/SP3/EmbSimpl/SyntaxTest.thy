(*
    Author:      Norbert Schirmer
    Maintainer:  Norbert Schirmer, norbert.schirmer at web de
    License:     LGPL
*)

(*  Title:      SyntaxTest.thy
    Author:     Norbert Schirmer, TU Muenchen

Copyright (C) 2006-2008 Norbert Schirmer 
Some rights reserved, TU Muenchen

This library is free software; you can redistribute it and/or modify
it under the terms of the GNU Lesser General Public License as
published by the Free Software Foundation; either version 2.1 of the
License, or (at your option) any later version.

This library is distributed in the hope that it will be useful, but
WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU
Lesser General Public License for more details.

You should have received a copy of the GNU Lesser General Public
License along with this library; if not, write to the Free Software
Foundation, Inc., 59 Temple Place, Suite 330, Boston, MA 02111-1307
USA
*)
(*<*)
theory SyntaxTest imports HeapList VcgSeq begin

record "globals" =
 alloc_' :: "ref list"
 free_':: nat
 GA_' :: "ref list list"
 next_' :: "ref \<Rightarrow> ref"
 cont_' :: "ref \<Rightarrow> nat"

record 'g vars = "'g state" +
  A_' :: "nat list"
  AA_' :: "nat list list"
  I_' :: nat
  M_' :: nat
  N_' :: nat
  R_' :: int
  S_' :: int
  B_' :: bool
  Abr_':: string
  p_' :: ref
  q_' :: ref

procedures_s Foo (p,I|p) = "\<acute>p :==\<^sub>s \<acute>p"

term "\<acute>I :==\<^sub>s\<^sub>g 3 - 1"
term "\<acute>R :==\<^sub>s\<^sub>g 3 - 1"
term "\<acute>I :==\<^sub>s\<^sub>g \<acute>A!i"
term " \<acute>A!i :==\<^sub>s j"
term " \<acute>AA :==\<^sub>s \<acute>AA!![i,j]"
term " \<acute>AA!![i,j] :==\<^sub>s \<acute>AA"
term "\<acute>A!i :==\<^sub>s\<^sub>g j"
term "\<acute>p :==\<^sub>s\<^sub>g \<acute>GA!i!j"
term "\<acute>GA!i!j :==\<^sub>s\<^sub>g \<acute>p"
term "\<acute>p :==\<^sub>s\<^sub>g \<acute>p \<rightarrow> \<acute>next"
term "\<acute>p \<rightarrow> \<acute>next :==\<^sub>s\<^sub>g \<acute>p"
term "\<acute>p \<rightarrow> \<acute>next \<rightarrow> \<acute>next :==\<^sub>s\<^sub>g \<acute>p"
term "\<acute>p :==\<^sub>s NEW\<^sub>s sz [\<acute>next :== Null,\<acute>cont :== 0]"
term "\<acute>p\<rightarrow>\<acute>next :==\<^sub>s\<^sub>g NEW\<^sub>s sz [\<acute>next :== Null,\<acute>cont :== 0]"
term "\<acute>p :==\<^sub>s NNEW\<^sub>s sz [\<acute>next :== Null,\<acute>cont :== 0]"
term "\<acute>p\<rightarrow>\<acute>next :==\<^sub>s\<^sub>g NNEW\<^sub>s sz [\<acute>next :== Null,\<acute>cont :== 0]"
term "\<acute>B :==\<^sub>s\<^sub>g \<acute>N + 1 < 0 \<and> \<acute>M + \<acute>N < n"
term "\<acute>B :==\<^sub>s\<^sub>g \<acute>N + 1 < 0 \<or>  \<acute>M + \<acute>N < n"
term "\<acute>I :==\<^sub>s\<^sub>g \<acute>N mod n"
term "\<acute>I :==\<^sub>s\<^sub>g \<acute>N div n"
term "\<acute>R :==\<^sub>s\<^sub>g \<acute>R div n"
term "\<acute>R :==\<^sub>s\<^sub>g \<acute>R mod n"
term "\<acute>R :==\<^sub>s\<^sub>g \<acute>R * n"
term "\<acute>I :==\<^sub>s\<^sub>g \<acute>I - \<acute>N"
term "\<acute>R :==\<^sub>s\<^sub>g \<acute>R - \<acute>S"
term "\<acute>R :==\<^sub>s\<^sub>g int \<acute>I"
term "\<acute>I :==\<^sub>s\<^sub>g nat \<acute>R"
term "\<acute>R :==\<^sub>s\<^sub>g -\<acute>R"
term "IF\<^sub>s\<^sub>g \<acute>A!i < \<acute>N THEN c1 ELSE c2 FI"
term "WHILE\<^sub>s\<^sub>g \<acute>A!i < \<acute>N DO\<^sub>s c OD"
term "WHILE\<^sub>s\<^sub>g \<acute>A!i < \<acute>N INV \<lbrace>foo\<rbrace> DO\<^sub>s c OD"
term "WHILE\<^sub>s\<^sub>g \<acute>A!i < \<acute>N INV \<lbrace>foo\<rbrace> VAR bar x DO\<^sub>s c OD"
term "WHILE\<^sub>s\<^sub>g \<acute>A!i < \<acute>N INV \<lbrace>foo\<rbrace> VAR bar x DO\<^sub>s c OD;;\<^sub>sc"
term "c;;\<^sub>sWHILE\<^sub>s\<^sub>g \<acute>A!i < \<acute>N INV \<lbrace>foo\<rbrace> VAR MEASURE \<acute>N + \<acute>M DO\<^sub>s c;;\<^sub>sc OD;;\<^sub>sc"
context Foo_impl
begin
term "\<acute>q :==\<^sub>s CALL Foo(\<acute>p,\<acute>M)" 
term "\<acute>q :==\<^sub>s CALL\<^sub>g Foo(\<acute>p,\<acute>M + 1)" 
term "\<acute>q :==\<^sub>s CALL Foo(\<acute>p\<rightarrow>\<acute>next,\<acute>M)" 
term "\<acute>q \<rightarrow> \<acute>next :==\<^sub>s CALL Foo(\<acute>p,\<acute>M)" 
end

end

(*>*) 