(******************************************************************************
 * Copyright (c) 1999-2017 Manuel M T Chakravarty
 *                         Duncan Coutts
 *                         Benedikt Huber
 *               2016-2017 Nanyang Technological University, Singapore
 * Portions Copyright (c) 1989,1990  James A. Roskind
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

(* AUTHORS.c2hs:
    Manuel M T Chakravarty	<chak@cse.unsw.edu.au>
    Duncan Coutts		<duncan@haskell.org>
    
    with contributions from (alphabetical order)
    
    Bertram Felgenhauer	<int-e@gmx.de>
    Ian Lynagh		<igloo@earth.li>
    André Pang		<ozone@algorithm.com.au>
    Jens-Ulrik Petersen	<petersen@haskell.org>
    Armin Sander		<armin@mindwalker.org>
    Sean Seefried		<sseefried@cse.unsw.edu.au>
    Udo Stenzel		<u.stenzel@web.de>
    Axel Simon              <A.Simon@ukc.ac.uk>
    Michael Weber		<michaelw@debian.org>
    
    Thanks for comments and suggestions to 
    
    Roman Leshchinskiy	<rl@cs.tu-berlin.de>
    Jan Kort		<kort@science.uva.nl>
    Seth Kurtzberg		<seth@cql.com>
    Simon Marlow		<simonmar@microsoft.com>
    Matthias Neubauer	<neubauer@informatik.uni-freiburg.de>
    Sven Panne		<sven.panne@aedion.de>
    Simon L. Peyton Jones	<simonpj@microsoft.com>
    Volker Wysk		<post@volker-wysk.de>
*)

(* AUTHORS:
    Benedikt Huber          <benedikt.huber@gmail.com>
    Manuel M T Chakravarty  <chak@cse.unsw.edu.au>
    Duncan Coutts           <duncan@haskell.org>
    Bertram Felgenhauer     <int-e@gmx.de>
    
    with code contributions and patches from
    
    Iavor Diatchki          <iavor.diatchki@gmail.com>
    Kevin Charter           <kcharter@gmail.com>
    Aleksey Kliger
    
    This project originated from the C parser component of c2hs,
    for many additional contributors see AUTHORS.c2hs.
    
    Special thanks for their great support, comments and suggestions to:
    
    Duncan Coutts           <duncan@haskell.org>
    Iavor Diatchki          <iavor.diatchki@gmail.com>
    Don Steward             <dons@galois.com>
*)

theory C_ast
imports (*Prelude*) "~~/src/HOL/Library/Old_Datatype"
begin
 
old_datatype ('a, 'b) Either = Left 'a
                             | Right 'b
 
datatype Name = Name int
 
primrec nameId :: "Name \<Rightarrow> int"
where
  "nameId (Name x) = x"

 
primrec update_nameId :: "int \<Rightarrow> Name \<Rightarrow> Name"
where
  "update_nameId x (Name _) = (Name x)"

 
datatype Position = Position int string int int
                  | NoPosition
                  | BuiltinPosition
                  | InternalPosition
 
primrec posOffset :: "Position \<Rightarrow> int"
where
  "posOffset (Position x _ _ _) = x"

 
primrec posFile :: "Position \<Rightarrow> string"
where
  "posFile (Position _ x _ _) = x"

 
primrec posRow :: "Position \<Rightarrow> int"
where
  "posRow (Position _ _ x _) = x"

 
primrec posColumn :: "Position \<Rightarrow> int"
where
  "posColumn (Position _ _ _ x) = x"

 
primrec update_posOffset :: "int \<Rightarrow> Position \<Rightarrow> Position"
where
  "update_posOffset x (Position _ f2 f3 f4) = (Position x f2 f3 f4)"

 
primrec update_posFile :: "string \<Rightarrow> Position \<Rightarrow> Position"
where
  "update_posFile x (Position f1 _ f3 f4) = (Position f1 x f3 f4)"

 
primrec update_posRow :: "int \<Rightarrow> Position \<Rightarrow> Position"
where
  "update_posRow x (Position f1 f2 _ f4) = (Position f1 f2 x f4)"

 
primrec update_posColumn :: "int \<Rightarrow> Position \<Rightarrow> Position"
where
  "update_posColumn x (Position f1 f2 f3 _) = (Position f1 f2 f3 x)"

 
type_synonym PosLength = "Position * int"
 
datatype NodeInfo = OnlyPos Position PosLength
                  | NodeInfo Position PosLength Name
 
datatype Ident = Ident string int NodeInfo
 
datatype SUERef = AnonymousRef Name
                | NamedRef Ident
 
datatype CAssignOp = CAssignOp
                   | CMulAssOp
                   | CDivAssOp
                   | CRmdAssOp
                   | CAddAssOp
                   | CSubAssOp
                   | CShlAssOp
                   | CShrAssOp
                   | CAndAssOp
                   | CXorAssOp
                   | COrAssOp
 
datatype CBinaryOp = CMulOp
                   | CDivOp
                   | CRmdOp
                   | CAddOp
                   | CSubOp
                   | CShlOp
                   | CShrOp
                   | CLeOp
                   | CGrOp
                   | CLeqOp
                   | CGeqOp
                   | CEqOp
                   | CNeqOp
                   | CAndOp
                   | CXorOp
                   | COrOp
                   | CLndOp
                   | CLorOp
 
datatype CUnaryOp = CPreIncOp
                  | CPreDecOp
                  | CPostIncOp
                  | CPostDecOp
                  | CAdrOp
                  | CIndOp
                  | CPlusOp
                  | CMinOp
                  | CCompOp
                  | CNegOp
 
datatype CChar = CChar char bool
               | CChars "char list" bool
 
datatype CIntRepr = DecRepr
                  | HexRepr
                  | OctalRepr
 
datatype CIntFlag = FlagUnsigned
                  | FlagLong
                  | FlagLongLong
                  | FlagImag
 
datatype CFloat = CFloat string
 
datatype ClangCVersion = ClangCVersion string
 
datatype CString = CString string bool
 
datatype ('f) Flags = Flags int
 
datatype CInteger = CInteger int CIntRepr "CIntFlag Flags"
 
datatype ('a) CStorageSpecifier = CAuto 'a
                                | CRegister 'a
                                | CStatic 'a
                                | CExtern 'a
                                | CTypedef 'a
                                | CThread 'a
 
type_synonym CStorageSpec = "NodeInfo CStorageSpecifier"
 
datatype ('a) CFunctionSpecifier = CInlineQual 'a
                                 | CNoreturnQual 'a
 
type_synonym CFunSpec = "NodeInfo CFunctionSpecifier"
 
datatype CStructTag = CStructTag
                    | CUnionTag
 
datatype ('a) CConstant = CIntConst CInteger 'a
                        | CCharConst CChar 'a
                        | CFloatConst CFloat 'a
                        | CStrConst CString 'a
 
datatype ('a) CStringLiteral = CStrLit CString 'a
 
old_datatype
         ('a) CFunctionDef = CFunDef "('a CDeclarationSpecifier) list" "'a CDeclarator" "('a CDeclaration) list" "'a CStatement" 'a
and      ('a) CDeclaration = CDecl "('a CDeclarationSpecifier) list" "(((('a CDeclarator) option) * (('a CInitializer) option)) * (('a CExpression) option)) list" 'a
                           | CStaticAssert "'a CExpression" "'a CStringLiteral" 'a
and      ('a) CDeclarator = CDeclr "Ident option" "('a CDerivedDeclarator) list" "('a CStringLiteral) option" "('a CAttribute) list" 'a
and      ('a) CDerivedDeclarator = CPtrDeclr "('a CTypeQualifier) list" 'a
                                 | CArrDeclr "('a CTypeQualifier) list" "'a CArraySize" 'a
                                 | CFunDeclr "(Ident list, (('a CDeclaration) list) * bool) Either" "('a CAttribute) list" 'a
and      ('a) CArraySize = CNoArrSize bool
                         | CArrSize bool "'a CExpression"
and      ('a) CStatement = CLabel Ident "'a CStatement" "('a CAttribute) list" 'a
                         | CCase "'a CExpression" "'a CStatement" 'a
                         | CCases "'a CExpression" "'a CExpression" "'a CStatement" 'a
                         | CDefault "'a CStatement" 'a
                         | CExpr "('a CExpression) option" 'a
                         | CCompound "Ident list" "('a CCompoundBlockItem) list" 'a
                         | CIf "'a CExpression" "'a CStatement" "('a CStatement) option" 'a
                         | CSwitch "'a CExpression" "'a CStatement" 'a
                         | CWhile "'a CExpression" "'a CStatement" bool 'a
                         | CFor "(('a CExpression) option, 'a CDeclaration) Either" "('a CExpression) option" "('a CExpression) option" "'a CStatement" 'a
                         | CGoto Ident 'a
                         | CGotoPtr "'a CExpression" 'a
                         | CCont 'a
                         | CBreak 'a
                         | CReturn "('a CExpression) option" 'a
                         | CAsm "'a CAssemblyStatement" 'a
and      ('a) CAssemblyStatement = CAsmStmt "('a CTypeQualifier) option" "'a CStringLiteral" "('a CAssemblyOperand) list" "('a CAssemblyOperand) list" "('a CStringLiteral) list" 'a
and      ('a) CAssemblyOperand = CAsmOperand "Ident option" "'a CStringLiteral" "'a CExpression" 'a
and      ('a) CCompoundBlockItem = CBlockStmt "'a CStatement"
                                 | CBlockDecl "'a CDeclaration"
                                 | CNestedFunDef "'a CFunctionDef"
and      ('a) CDeclarationSpecifier = CStorageSpec "'a CStorageSpecifier"
                                    | CTypeSpec "'a CTypeSpecifier"
                                    | CTypeQual "'a CTypeQualifier"
                                    | CFunSpec "'a CFunctionSpecifier"
                                    | CAlignSpec "'a CAlignmentSpecifier"
and      ('a) CTypeSpecifier = CVoidType 'a
                             | CCharType 'a
                             | CShortType 'a
                             | CIntType 'a
                             | CLongType 'a
                             | CFloatType 'a
                             | CDoubleType 'a
                             | CSignedType 'a
                             | CUnsigType 'a
                             | CBoolType 'a
                             | CComplexType 'a
                             | CInt128Type 'a
                             | CSUType "'a CStructureUnion" 'a
                             | CEnumType "'a CEnumeration" 'a
                             | CTypeDef Ident 'a
                             | CTypeOfExpr "'a CExpression" 'a
                             | CTypeOfType "'a CDeclaration" 'a
                             | CAtomicType "'a CDeclaration" 'a
and      ('a) CTypeQualifier = CConstQual 'a
                             | CVolatQual 'a
                             | CRestrQual 'a
                             | CAtomicQual 'a
                             | CAttrQual "'a CAttribute"
                             | CNullableQual 'a
                             | CNonnullQual 'a
and      ('a) CAlignmentSpecifier = CAlignAsType "'a CDeclaration" 'a
                                  | CAlignAsExpr "'a CExpression" 'a
and      ('a) CStructureUnion = CStruct CStructTag "Ident option" "(('a CDeclaration) list) option" "('a CAttribute) list" 'a
and      ('a) CEnumeration = CEnum "Ident option" "((Ident * (('a CExpression) option)) list) option" "('a CAttribute) list" 'a
and      ('a) CInitializer = CInitExpr "'a CExpression" 'a
                           | CInitList "((('a CPartDesignator) list) * ('a CInitializer)) list" 'a
and      ('a) CPartDesignator = CArrDesig "'a CExpression" 'a
                              | CMemberDesig Ident 'a
                              | CRangeDesig "'a CExpression" "'a CExpression" 'a
and      ('a) CAttribute = CAttr Ident "('a CExpression) list" 'a
and      ('a) CExpression = CComma "('a CExpression) list" 'a
                          | CAssign CAssignOp "'a CExpression" "'a CExpression" 'a
                          | CCond "'a CExpression" "('a CExpression) option" "'a CExpression" 'a
                          | CBinary CBinaryOp "'a CExpression" "'a CExpression" 'a
                          | CCast "'a CDeclaration" "'a CExpression" 'a
                          | CUnary CUnaryOp "'a CExpression" 'a
                          | CSizeofExpr "'a CExpression" 'a
                          | CSizeofType "'a CDeclaration" 'a
                          | CAlignofExpr "'a CExpression" 'a
                          | CAlignofType "'a CDeclaration" 'a
                          | CComplexReal "'a CExpression" 'a
                          | CComplexImag "'a CExpression" 'a
                          | CIndex "'a CExpression" "'a CExpression" 'a
                          | CCall "'a CExpression" "('a CExpression) list" 'a
                          | CMember "'a CExpression" Ident bool 'a
                          | CVar Ident 'a
                          | CConst "'a CConstant"
                          | CCompoundLit "'a CDeclaration" "((('a CPartDesignator) list) * ('a CInitializer)) list" 'a
                          | CGenericSelection "'a CExpression" "((('a CDeclaration) option) * ('a CExpression)) list" 'a
                          | CStatExpr "'a CStatement" 'a
                          | CLabAddrExpr Ident 'a
                          | CBuiltinExpr "'a CBuiltinThing"
and      ('a) CBuiltinThing = CBuiltinVaArg "'a CExpression" "'a CDeclaration" 'a
                            | CBuiltinOffsetOf "'a CDeclaration" "('a CPartDesignator) list" 'a
                            | CBuiltinTypesCompatible "'a CDeclaration" "'a CDeclaration" 'a
 
datatype ('a) CExternalDeclaration = CDeclExt "'a CDeclaration"
                                   | CFDefExt "'a CFunctionDef"
                                   | CAsmExt "'a CStringLiteral" 'a
 
datatype ('a) CTranslationUnit = CTranslUnit "('a CExternalDeclaration) list" 'a
 
type_synonym CTranslUnit = "NodeInfo CTranslationUnit"
 
type_synonym CExtDecl = "NodeInfo CExternalDeclaration"
 
type_synonym CFunDef = "NodeInfo CFunctionDef"
 
type_synonym CDeclr = "NodeInfo CDeclarator"
 
type_synonym CDerivedDeclr = "NodeInfo CDerivedDeclarator"
 
type_synonym CStat = "NodeInfo CStatement"
 
type_synonym CTypeSpec = "NodeInfo CTypeSpecifier"
 
type_synonym ('a) CInitializerList = "((('a CPartDesignator) list) * ('a CInitializer)) list"
 
type_synonym CDecl = "NodeInfo CDeclaration"
 
type_synonym CArrSize = "NodeInfo CArraySize"
 
type_synonym CAsmStmt = "NodeInfo CAssemblyStatement"
 
type_synonym CAsmOperand = "NodeInfo CAssemblyOperand"
 
type_synonym CBlockItem = "NodeInfo CCompoundBlockItem"
 
type_synonym CDeclSpec = "NodeInfo CDeclarationSpecifier"
 
type_synonym CTypeQual = "NodeInfo CTypeQualifier"
 
type_synonym CAlignSpec = "NodeInfo CAlignmentSpecifier"
 
type_synonym CStructUnion = "NodeInfo CStructureUnion"
 
type_synonym CEnum = "NodeInfo CEnumeration"
 
type_synonym CInit = "NodeInfo CInitializer"
 
type_synonym CInitList = "NodeInfo CInitializerList"
 
type_synonym CDesignator = "NodeInfo CPartDesignator"
 
type_synonym CAttr = "NodeInfo CAttribute"
 
type_synonym CExpr = "NodeInfo CExpression"
 
type_synonym CBuiltin = "NodeInfo CBuiltinThing"
 
type_synonym CConst = "NodeInfo CConstant"
 
type_synonym CStrLit = "NodeInfo CStringLiteral"
 
datatype CommentFormat = SingleLine
                       | MultiLine
 
datatype Comment = Comment Position string CommentFormat
 
primrec commentPosition :: "Comment \<Rightarrow> Position"
where
  "commentPosition (Comment x _ _) = x"

 
primrec commentText :: "Comment \<Rightarrow> string"
where
  "commentText (Comment _ x _) = x"

 
primrec commentFormat :: "Comment \<Rightarrow> CommentFormat"
where
  "commentFormat (Comment _ _ x) = x"

 
primrec update_commentPosition :: "Position \<Rightarrow> Comment \<Rightarrow> Comment"
where
  "update_commentPosition x (Comment _ f2 f3) = (Comment x f2 f3)"

 
primrec update_commentText :: "string \<Rightarrow> Comment \<Rightarrow> Comment"
where
  "update_commentText x (Comment f1 _ f3) = (Comment f1 x f3)"

 
primrec update_commentFormat :: "CommentFormat \<Rightarrow> Comment \<Rightarrow> Comment"
where
  "update_commentFormat x (Comment f1 f2 _) = (Comment f1 f2 x)"


end
