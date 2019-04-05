(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

theory C_Absyn
imports "../../../../compiler_generic/meta_isabelle/Printer_init"
        "Containers.Collection_Order"
begin

type_synonym int = integer
type_synonym IntInf_int = int
datatype StringCvt_radix = BIN | OCT | DEC | HEX
datatype 'a Unsynchronized_ref = Unsynchronized_ref 'a

(**************************************************************************************************)

datatype SourcePos = T (column : int)
                       ("file" : string)
                       (line   : int)

(**************************************************************************************************)

datatype Region = Bogus
                | T (left  : SourcePos)
                    (right : SourcePos)

datatype 'a Region_Wrap = T (node   : 'a)
                            (region : Region)

(**************************************************************************************************)

datatype base_inttype = Char | Short | Int | Long | LongLong | Double | Float (* | ITY_Word of int *)

(**************************************************************************************************)

datatype 'c ctype = Signed base_inttype
                  | Unsigned base_inttype
                  | Bool
                  | PlainChar
                  | StructTy string
                  | UnionTy string
                  | EnumTy "string option"
                  | Ptr "'c ctype"
                  | Array "'c ctype" "'c option"
                  | Bitfield bool 'c (* true for signed field *)
                  | Ident string
                  | Function "'c ctype" "'c ctype list"
                  | Void

(**************************************************************************************************)

type_synonym MString = string

datatype more_info = MungedVar (munge    : MString)
                               (owned_by : "string option")
                   | EnumC
                   | FunctionName

(**************************************************************************************************)

type_synonym 'a wrap = "'a Region_Wrap"

datatype literalconstant_node = NUMCONST ("value" : IntInf_int)
                                         (suffix  : string)
                                         (base    : StringCvt_radix)
                                         (* use of IntInf makes no difference in Poly, but is useful in mlton *)
                              | STRING_LIT string

type_synonym literalconstant = "literalconstant_node wrap"

datatype binoptype = LogOr | LogAnd | Equals | NotEquals | BitwiseAnd | BitwiseOr
                   | BitwiseXOr
                   | Lt | Gt | Leq | Geq | Plus | Minus | Times | Divides | Modulus
                   | RShift | LShift

datatype unoptype = Negate | Not | Addr | BitNegate

type_synonym var_info = "(int ctype * more_info) option Unsynchronized_ref"

datatype expr_node = BinOp binoptype expr expr
                   | UnOp unoptype expr
                   | CondExp expr expr expr
                   | Constant literalconstant
                   | Var string var_info
                   | StructDot expr string
                   | ArrayDeref expr expr
                   | Deref expr
                   | TypeCast "expr ctype wrap" expr
                   | Sizeof expr
                   | SizeofTy "expr ctype wrap"
                   | EFnCall expr "expr list"
                   | CompLiteral "expr ctype" "(designator list * initializer) list"
                   | Arbitrary "expr ctype"
                   | MKBOOL expr
and expr = E "expr_node wrap"
and initializer = InitE expr
                | InitList "(designator list * initializer) list"
and designator = DesignE expr
               | DesignFld string

(**************************************************************************************************)

datatype gcc_attribute = GCC_AttribID string
                       | GCC_AttribFn string "expr list"
                       | OWNED_BY string

datatype fnspec = fnspec "string wrap"
                | relspec "string wrap"
                | fn_modifies "string list"
                | didnt_translate
                | gcc_attribs "gcc_attribute list"

datatype storage_class = SC_EXTERN | SC_STATIC | SC_AUTO | SC_REGISTER | SC_THRD_LOCAL

datatype "declaration" = VarDecl "(expr ctype *
                                     string wrap *
                                     storage_class list *
                                     initializer option *
                                     gcc_attribute list)"
                         (* VarDecl's bool is true if the declaration is not an extern;
                            if the declaration is "genuine".
                            The accompanying optional initialiser is only used to calculate the
                            size of an array when a declaration like
                              int a[] = {...}
                            is made.
                            Initialisers are translated into subsequent assignment statements
                            by the parser. *)
                       | StructDecl "string wrap" "(expr ctype * string wrap) list"
                       | TypeDecl "(expr ctype * string wrap) list"
                       | ExtFnDecl (rettype : "expr ctype") (name : "string wrap")
                                   (params : "(expr ctype * string option) list")
                                   (specs : "fnspec list")
                       | EnumDecl "string option wrap" "(string wrap * expr option) list"

type_synonym namedstringexp = "string option * string * expr"

datatype asmblock = Asmblock (head : string)
                             (mod1 : "namedstringexp list")
                             (mod2 : "namedstringexp list")
                             (mod3 : "string list")
(* if mod_i is empty, then so too are all mod_j for j > i *)

datatype trappable = BreakT | ContinueT

datatype statement_node = Assign expr expr
                        | AssignFnCall "expr option" expr "expr list" (* lval, fn, args *)
                        | Chaos expr
                        | EmbFnCall expr expr "expr list" (* lval, fn, args *)
                        | Block "block_item list"
                        | While expr "string wrap option" "statement"
                        | Trap trappable statement
                        | Return "expr option"
                        | ReturnFnCall expr "expr list"
                        | Break | Continue
                        | IfStmt expr statement statement
                        | Switch expr "(expr option list * block_item list) list"
                        | EmptyStmt
                        | Auxupd string
                        | Ghostupd string
                        | Spec "((string * string) * statement list * string)"
                        | AsmStmt (volatilep : bool) (asmblock : asmblock)
                        | LocalInit expr
and statement = Stmt "statement_node Region_Wrap"
and block_item = BI_Stmt statement
               | BI_Decl "declaration wrap"

type_synonym body = "block_item list wrap"

datatype ext_decl =
         FnDefn "expr ctype * string wrap" "(expr ctype * string wrap) list"  
                   "fnspec list (* fnspec *)" body
       | Decl "declaration wrap"

(**************************************************************************************************)

type_synonym c_ast = "ext_decl list"

section \<open>\<close>

derive linorder string\<^sub>b\<^sub>a\<^sub>s\<^sub>e
                abr_string
                StringCvt_radix
                Unsynchronized_ref
                SourcePos
                Region
                Region_Wrap
                base_inttype
                ctype more_info
                literalconstant_node
                binoptype
                unoptype
                expr_node
                expr
                initializer
                designator
                gcc_attribute
                fnspec
                storage_class
                "declaration"
                asmblock
                trappable
                statement_node
                statement
                block_item
                ext_decl

section \<open>Garbage Collection of Notations\<close>

hide_type (open) int
hide_type (open) string

end
