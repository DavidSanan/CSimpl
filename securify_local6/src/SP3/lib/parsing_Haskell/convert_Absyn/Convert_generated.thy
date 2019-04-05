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

theory Convert_generated
imports C_ast_xtratum C_Absyn
begin

type_synonym 'a Maybe = "'a option"
type_synonym Bool = bool

datatype 'a Reversed = Reversed 'a
datatype 'a Located = L 'a Position
datatype CDeclrR = CDeclrR "Ident Maybe" "CDerivedDeclr list Reversed" "CStrLit Maybe" "CAttr list" NodeInfo
datatype CAlignSpec = CAlignSpec

(**************************************************************************************************)

(* consts volatile :: 'a *)
(* consts restrict :: 'a *)
(* consts const :: 'a *)

definition type_qualifier :: "CTypeQual \<Rightarrow> _" where
          "type_qualifier =
 (\<lambda> _ \<Rightarrow> ())"

(* consts ident :: 'a *)

definition unary_operator :: "CUnaryOp Located \<Rightarrow> _" where
          "unary_operator =
 (\<lambda> _ \<Rightarrow> ())"

(* consts typeof :: 'a *)
(* consts tyident :: 'a *)

function (sequential) cast_expression :: "_ \<Rightarrow> _ \<Rightarrow> CExpr \<Rightarrow> _" where
                     "cast_expression type_name unary_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) multiplicative_expression :: "CExpr \<Rightarrow> _" where
                     "multiplicative_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) additive_expression :: "CExpr \<Rightarrow> _" where
                     "additive_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) shift_expression :: "CExpr \<Rightarrow> _" where
                     "shift_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) relational_expression :: "CExpr \<Rightarrow> _" where
                     "relational_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) equality_expression :: "CExpr \<Rightarrow> _" where
                     "equality_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) and_expression :: "CExpr \<Rightarrow> _" where
                     "and_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) exclusive_or_expression :: "CExpr \<Rightarrow> _" where
                     "exclusive_or_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) inclusive_or_expression :: "CExpr \<Rightarrow> _" where
                     "inclusive_or_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) logical_and_expression :: "CExpr \<Rightarrow> _" where
                     "logical_and_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) logical_or_expression :: "CExpr \<Rightarrow> _" where
                     "logical_or_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) conditional_expression :: "_ \<Rightarrow> CExpr \<Rightarrow> _" where
                     "conditional_expression expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition assignment_operator :: "CAssignOp Located \<Rightarrow> _" where
          "assignment_operator =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) assignment_expression :: "_ \<Rightarrow> CExpr \<Rightarrow> _" where
                     "assignment_expression unary_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) comma_expression :: "(CExpr list) Reversed \<Rightarrow> _" where
                     "comma_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition expression :: "CExpr \<Rightarrow> _" where
          "expression =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) typedef_type_specifier :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> (CDeclSpec list) Reversed \<Rightarrow> _" where
                     "typedef_type_specifier attr attrs type_name type_qualifier_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

(* consts union :: 'a *)
(* consts struct :: 'a *)

definition struct_or_union :: "CStructTag Located \<Rightarrow> _" where
          "struct_or_union =
 (\<lambda> _ \<Rightarrow> ())"

definition clean_postfix_typedef_declarator :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> CDeclrR \<Rightarrow> _" where
          "clean_postfix_typedef_declarator = (\<lambda> attrs clean_typedef_declarator postfixing_abstract_declarator.
  \<lambda> _ \<Rightarrow> ())"

definition clean_typedef_declarator :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> CDeclrR \<Rightarrow> _" where
          "clean_typedef_declarator = (\<lambda> attrs parameter_typedef_declarator type_qualifier_list.
  \<lambda> _ \<Rightarrow> ())"

definition parameter_typedef_declarator :: "_ \<Rightarrow> CDeclrR \<Rightarrow> _" where
          "parameter_typedef_declarator = (\<lambda> postfixing_abstract_declarator.
  \<lambda> _ \<Rightarrow> ())"

(* consts typedef :: 'a *)
(* consts static :: 'a *)
(* consts register :: 'a *)
(* consts extern :: 'a *)
(* consts auto :: 'a *)

definition storage_class :: "CStorageSpec \<Rightarrow> _" where
          "storage_class =
 (\<lambda> _ \<Rightarrow> ())"

(* consts inline :: 'a *)

definition function_specifier :: "CFunSpec \<Rightarrow> _" where
          "function_specifier =
 (\<lambda> _ \<Rightarrow> ())"

definition constant_expression :: "CExpr \<Rightarrow> _" where
          "constant_expression =
 (\<lambda> _ \<Rightarrow> ())"

(* consts alignas :: 'a *)

definition alignment_specifier :: "_ \<Rightarrow> CAlignSpec \<Rightarrow> _" where
          "alignment_specifier = (\<lambda> type_name.
  \<lambda> _ \<Rightarrow> ())"

definition declaration_qualifier_without_types :: "CDeclSpec \<Rightarrow> _" where
          "declaration_qualifier_without_types =
 (\<lambda> _ \<Rightarrow> ())"

definition declaration_qualifier :: "CDeclSpec \<Rightarrow> _" where
          "declaration_qualifier =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) declaration_qualifier_list :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> (CDeclSpec list) Reversed \<Rightarrow> _" where
                     "declaration_qualifier_list attr attrs type_qualifier_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) typedef_declaration_specifier :: "_ \<Rightarrow> _ \<Rightarrow> (CDeclSpec list) Reversed \<Rightarrow> _" where
                     "typedef_declaration_specifier attr type_name x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) sue_declaration_specifier :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> (CDeclSpec list) Reversed \<Rightarrow> _" where
                     "sue_declaration_specifier attr elaborated_type_name sue_type_specifier x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

(* consts void :: 'a *)
(* consts unsigned :: 'a *)
(* consts signed :: 'a *)
(* consts short :: 'a *)
(* consts long :: 'a *)
(* consts int :: 'a *)
(* consts float :: 'a *)
(* consts double :: 'a *)
(* consts char :: 'a *)

definition basic_type_name :: "CTypeSpec \<Rightarrow> _" where
          "basic_type_name =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) basic_type_specifier :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> (CDeclSpec list) Reversed \<Rightarrow> _" where
                     "basic_type_specifier attr attrs type_qualifier_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) basic_declaration_specifier :: "_ \<Rightarrow> (CDeclSpec list) Reversed \<Rightarrow> _" where
                     "basic_declaration_specifier attr x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition declaration_specifier :: "CDeclSpec list \<Rightarrow> _" where
          "declaration_specifier =
 (\<lambda> _ \<Rightarrow> ())"

definition parameter_declaration :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> CDecl \<Rightarrow> _" where
          "parameter_declaration = (\<lambda> abstract_declarator attr attrs_opt identifier_declarator type_qualifier_list type_specifier.
  \<lambda> _ \<Rightarrow> ())"

function (sequential) parameter_list :: "(CDecl list) Reversed \<Rightarrow> _" where
                     "parameter_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition parameter_type_list :: "(CDecl list \<times> Bool) \<Rightarrow> _" where
          "parameter_type_list =
 (\<lambda> _ \<Rightarrow> ())"

definition assignment_expression_opt :: "CExpr Maybe \<Rightarrow> _" where
          "assignment_expression_opt =
 (\<lambda> _ \<Rightarrow> ())"

definition postfix_array_abstract_declarator :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> (CDeclrR \<Rightarrow> CDeclrR) \<Rightarrow> _" where
          "postfix_array_abstract_declarator = (\<lambda> attrs attrs_opt type_qualifier_list.
  \<lambda> _ \<Rightarrow> ())"

function (sequential) array_abstract_declarator :: "(CDeclrR \<Rightarrow> CDeclrR) \<Rightarrow> _" where
                     "array_abstract_declarator x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition postfixing_abstract_declarator :: "(CDeclrR \<Rightarrow> CDeclrR) \<Rightarrow> _" where
          "postfixing_abstract_declarator =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) paren_identifier_declarator :: "_ \<Rightarrow> CDeclrR \<Rightarrow> _" where
                     "paren_identifier_declarator attrs x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition postfix_identifier_declarator :: "_ \<Rightarrow> _ \<Rightarrow> CDeclrR \<Rightarrow> _" where
          "postfix_identifier_declarator = (\<lambda> attrs unary_identifier_declarator.
  \<lambda> _ \<Rightarrow> ())"

definition unary_identifier_declarator :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> CDeclrR \<Rightarrow> _" where
          "unary_identifier_declarator = (\<lambda> attrs identifier_declarator type_qualifier_list.
  \<lambda> _ \<Rightarrow> ())"

definition identifier_declarator :: "CDeclrR \<Rightarrow> _" where
          "identifier_declarator =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) struct_identifier_declarator :: "_ \<Rightarrow> (CDeclr Maybe \<times> CExpr Maybe) \<Rightarrow> _" where
                     "struct_identifier_declarator attr x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) struct_default_declaring_list :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> CDecl \<Rightarrow> _" where
                     "struct_default_declaring_list attrs attrs_opt type_qualifier_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) simple_paren_typedef_declarator :: "CDeclrR \<Rightarrow> _" where
                     "simple_paren_typedef_declarator x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition paren_postfix_typedef_declarator :: "_ \<Rightarrow> CDeclrR \<Rightarrow> _" where
          "paren_postfix_typedef_declarator = (\<lambda> paren_typedef_declarator.
  \<lambda> _ \<Rightarrow> ())"

function (sequential) paren_typedef_declarator :: "_ \<Rightarrow> _ \<Rightarrow> CDeclrR \<Rightarrow> _" where
                     "paren_typedef_declarator attrs type_qualifier_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition typedef_declarator :: "CDeclrR \<Rightarrow> _" where
          "typedef_declarator =
 (\<lambda> _ \<Rightarrow> ())"

definition declarator :: "CDeclrR \<Rightarrow> _" where
          "declarator =
 (\<lambda> _ \<Rightarrow> ())"

definition struct_declarator :: "(CDeclr Maybe \<times> CExpr Maybe) \<Rightarrow> _" where
          "struct_declarator =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) struct_declaring_list :: "_ \<Rightarrow> _ \<Rightarrow> CDecl \<Rightarrow> _" where
                     "struct_declaring_list attrs_opt type_specifier x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) struct_declaration :: "CDecl \<Rightarrow> _" where
                     "struct_declaration x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) struct_declaration_list :: "(CDecl list) Reversed \<Rightarrow> _" where
                     "struct_declaration_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition identifier :: "Ident \<Rightarrow> _" where
          "identifier =
 (\<lambda> _ \<Rightarrow> ())"

definition struct_or_union_specifier :: "_ \<Rightarrow> CStructUnion \<Rightarrow> _" where
          "struct_or_union_specifier = (\<lambda> attrs_opt.
  \<lambda> _ \<Rightarrow> ())"

definition enumerator :: "_ \<Rightarrow> (Ident \<times> CExpr Maybe) \<Rightarrow> _" where
          "enumerator = (\<lambda> attrs.
  \<lambda> _ \<Rightarrow> ())"

function (sequential) enumerator_list :: "(((Ident \<times> CExpr Maybe)) list) Reversed \<Rightarrow> _" where
                     "enumerator_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

(* consts enum :: 'a *)

definition enum_specifier :: "_ \<Rightarrow> CEnum \<Rightarrow> _" where
          "enum_specifier = (\<lambda> attrs_opt.
  \<lambda> _ \<Rightarrow> ())"

definition elaborated_type_name :: "CTypeSpec \<Rightarrow> _" where
          "elaborated_type_name =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) sue_type_specifier :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> (CDeclSpec list) Reversed \<Rightarrow> _" where
                     "sue_type_specifier attr attrs type_qualifier_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition type_specifier :: "CDeclSpec list \<Rightarrow> _" where
          "type_specifier =
 (\<lambda> _ \<Rightarrow> ())"

definition type_name :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> CDecl \<Rightarrow> _" where
          "type_name = (\<lambda> abstract_declarator attr type_qualifier_list.
  \<lambda> _ \<Rightarrow> ())"

(* consts sizeof :: 'a *)
(* consts cstr :: 'a *)

function (sequential) string_literal_list :: "(CString list) Reversed \<Rightarrow> _" where
                     "string_literal_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition string_literal :: "CStrLit \<Rightarrow> _" where
          "string_literal =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) offsetof_member_designator :: "(CDesignator list) Reversed \<Rightarrow> _" where
                     "offsetof_member_designator x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

(* consts default :: 'a *)

definition generic_assoc :: "(CDecl Maybe \<times> CExpr) \<Rightarrow> _" where
          "generic_assoc =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) generic_assoc_list :: "(((CDecl Maybe \<times> CExpr)) list) Reversed \<Rightarrow> _" where
                     "generic_assoc_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

(* consts cint :: 'a *)
(* consts cfloat :: 'a *)
(* consts cchar :: 'a *)

definition "constant" :: "CConst \<Rightarrow> _" where
           "constant =
 (\<lambda> _ \<Rightarrow> ())"

definition leave_scope :: "unit \<Rightarrow> _" where
          "leave_scope =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) identifier_list :: "(Ident list) Reversed \<Rightarrow> _" where
                     "identifier_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) label_declarations :: "(Ident list) Reversed \<Rightarrow> _" where
                     "label_declarations x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition enter_scope :: "unit \<Rightarrow> _" where
          "enter_scope =
 (\<lambda> _ \<Rightarrow> ())"

(* consts switch :: 'a *)
(* consts if :: 'a *)
(* consts else :: 'a *)

definition selection_statement :: "_ \<Rightarrow> CStat \<Rightarrow> _" where
          "selection_statement = (\<lambda> statement.
  \<lambda> _ \<Rightarrow> ())"

(* consts case :: 'a *)

definition labeled_statement :: "_ \<Rightarrow> _ \<Rightarrow> CStat \<Rightarrow> _" where
          "labeled_statement = (\<lambda> attrs_opt statement.
  \<lambda> _ \<Rightarrow> ())"

(* consts return :: 'a *)
(* consts goto :: 'a *)

definition expression_opt :: "CExpr Maybe \<Rightarrow> _" where
          "expression_opt =
 (\<lambda> _ \<Rightarrow> ())"

(* consts continue :: 'a *)
(* consts break :: 'a *)

definition jump_statement :: "CStat \<Rightarrow> _" where
          "jump_statement =
 (\<lambda> _ \<Rightarrow> ())"

(* consts while :: 'a *)
(* consts for :: 'a *)
(* consts do :: 'a *)

definition array_designator :: "CDesignator \<Rightarrow> _" where
          "array_designator =
 (\<lambda> _ \<Rightarrow> ())"

definition designator :: "CDesignator \<Rightarrow> _" where
          "designator =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) designator_list :: "(CDesignator list) Reversed \<Rightarrow> _" where
                     "designator_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition designation :: "CDesignator list \<Rightarrow> _" where
          "designation =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) initializer_list :: "_ \<Rightarrow> CInitList Reversed \<Rightarrow> _" where
                     "initializer_list initializer x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition initializer :: "CInit \<Rightarrow> _" where
          "initializer =
 (\<lambda> _ \<Rightarrow> ())"

definition initializer_opt :: "CInit Maybe \<Rightarrow> _" where
          "initializer_opt =
 (\<lambda> _ \<Rightarrow> ())"

(* consts asm :: 'a *)

definition asm_opt :: "CStrLit Maybe \<Rightarrow> _" where
          "asm_opt =
 (\<lambda> _ \<Rightarrow> ())"

definition asm_attrs_opt :: "_ \<Rightarrow> (CStrLit Maybe \<times> CAttr list) \<Rightarrow> _" where
          "asm_attrs_opt = (\<lambda> attrs_opt.
  \<lambda> _ \<Rightarrow> ())"

function (sequential) default_declaring_list :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> CDecl \<Rightarrow> _" where
                     "default_declaring_list attrs attrs_opt type_qualifier_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) declaring_list :: "_ \<Rightarrow> CDecl \<Rightarrow> _" where
                     "declaring_list attrs_opt x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition "declaration" :: "CDecl \<Rightarrow> _" where
           "declaration =
 (\<lambda> _ \<Rightarrow> ())"

definition iteration_statement :: "_ \<Rightarrow> CStat \<Rightarrow> _" where
          "iteration_statement = (\<lambda> statement.
  \<lambda> _ \<Rightarrow> ())"

definition expression_statement :: "CStat \<Rightarrow> _" where
          "expression_statement =
 (\<lambda> _ \<Rightarrow> ())"

definition maybe_type_qualifier :: "CTypeQual Maybe \<Rightarrow> _" where
          "maybe_type_qualifier =
 (\<lambda> _ \<Rightarrow> ())"

definition asm_operand :: "CAsmOperand \<Rightarrow> _" where
          "asm_operand =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) nonnull_asm_operands :: "(CAsmOperand list) Reversed \<Rightarrow> _" where
                     "nonnull_asm_operands x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition asm_operands :: "CAsmOperand list \<Rightarrow> _" where
          "asm_operands =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) asm_clobbers :: "(CStrLit list) Reversed \<Rightarrow> _" where
                     "asm_clobbers x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition asm_statement :: "CAsmStmt \<Rightarrow> _" where
          "asm_statement =
 (\<lambda> _ \<Rightarrow> ())"

definition statement :: "_ \<Rightarrow> CStat \<Rightarrow> _" where
          "statement = (\<lambda> compound_statement.
  \<lambda> _ \<Rightarrow> ())"

definition function_declarator :: "CDeclr \<Rightarrow> _" where
          "function_declarator =
 (\<lambda> _ \<Rightarrow> ())"

definition nested_function_definition :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> CFunDef \<Rightarrow> _" where
          "nested_function_definition = (\<lambda> attrs compound_statement type_qualifier_list.
  \<lambda> _ \<Rightarrow> ())"

function (sequential) nested_declaration :: "CBlockItem \<Rightarrow> _" where
                     "nested_declaration x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition block_item :: "CBlockItem \<Rightarrow> _" where
          "block_item =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) block_item_list :: "(CBlockItem list) Reversed \<Rightarrow> _" where
                     "block_item_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition compound_statement :: "CStat \<Rightarrow> _" where
          "compound_statement =
 (\<lambda> _ \<Rightarrow> ())"

definition primary_expression :: "CExpr \<Rightarrow> _" where
          "primary_expression =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) argument_expression_list :: "(CExpr list) Reversed \<Rightarrow> _" where
                     "argument_expression_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) postfix_expression :: "CExpr \<Rightarrow> _" where
                     "postfix_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

(* consts alignof :: 'a *)

function (sequential) unary_expression :: "CExpr \<Rightarrow> _" where
                     "unary_expression x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

(* consts clangcversion :: 'a *)

definition clang_version_literal :: "ClangCVersion \<Rightarrow> _" where
          "clang_version_literal =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) attribute_params :: "(CExpr list) Reversed \<Rightarrow> _" where
                     "attribute_params x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition attribute :: "CAttr Maybe \<Rightarrow> _" where
          "attribute =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) attribute_list :: "(CAttr list) Reversed \<Rightarrow> _" where
                     "attribute_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition attr :: "CAttr list \<Rightarrow> _" where
          "attr =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) attrs :: "CAttr list \<Rightarrow> _" where
                     "attrs x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition attrs_opt :: "CAttr list \<Rightarrow> _" where
          "attrs_opt =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) type_qualifier_list :: "(CTypeQual list) Reversed \<Rightarrow> _" where
                     "type_qualifier_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition unary_abstract_declarator :: "_ \<Rightarrow> CDeclrR \<Rightarrow> _" where
          "unary_abstract_declarator = (\<lambda> abstract_declarator.
  \<lambda> _ \<Rightarrow> ())"

function (sequential) postfix_abstract_declarator :: "CDeclrR \<Rightarrow> _" where
                     "postfix_abstract_declarator x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition abstract_declarator :: "CDeclrR \<Rightarrow> _" where
          "abstract_declarator =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) declaration_list :: "(CDecl list) Reversed \<Rightarrow> _" where
                     "declaration_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition postfix_old_function_declarator :: "_ \<Rightarrow> CDeclrR \<Rightarrow> _" where
          "postfix_old_function_declarator = (\<lambda> old_function_declarator.
  \<lambda> _ \<Rightarrow> ())"

function (sequential) old_function_declarator :: "CDeclrR \<Rightarrow> _" where
                     "old_function_declarator x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition function_declarator_old :: "CDeclr \<Rightarrow> _" where
          "function_declarator_old =
 (\<lambda> _ \<Rightarrow> ())"

definition function_definition :: "CFunDef \<Rightarrow> _" where
          "function_definition =
 (\<lambda> _ \<Rightarrow> ())"

function (sequential) external_declaration :: "CExtDecl \<Rightarrow> _" where
                     "external_declaration x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

function (sequential) ext_decl_list :: "(CExtDecl list) Reversed \<Rightarrow> _" where
                     "ext_decl_list x =
 (\<lambda> _ \<Rightarrow> ()) x"
(*by pat_completeness auto*) sorry
termination sorry

definition translation_unit :: "CTranslUnit \<Rightarrow> _" where
          "translation_unit =
 (\<lambda> _ \<Rightarrow> ())"

end
