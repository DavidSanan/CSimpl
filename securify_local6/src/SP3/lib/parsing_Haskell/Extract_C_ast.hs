--------------------------------------------------------------------------------
-- Copyright (c) 2016-2017 Nanyang Technological University, Singapore
--
-- All rights reserved.
--
-- Redistribution and use in source and binary forms, with or without
-- modification, are permitted provided that the following conditions are
-- met:
--
--     * Redistributions of source code must retain the above copyright
--       notice, this list of conditions and the following disclaimer.
--
--     * Redistributions in binary form must reproduce the above
--       copyright notice, this list of conditions and the following
--       disclaimer in the documentation and/or other materials provided
--       with the distribution.
--
--     * Neither the name of the copyright holders nor the names of its
--       contributors may be used to endorse or promote products derived
--       from this software without specific prior written permission.
--
-- THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
-- "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
-- LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
-- A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
-- OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
-- SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
-- LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
-- DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
-- THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
-- (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
-- OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
--------------------------------------------------------------------------------

module Extract_C_ast where

import Language.Haskell.Exts

------------------------------

module_n = "C_ast"

either_n = "Either"
either_ty =
  let n = noSrcSpan
      a = Ident n "a"
      b = Ident n "b" in
  DataDecl n (DataType n) Nothing (DHApp n (DHApp n (DHead n (Ident n either_n)) (UnkindedVar n a)) (UnkindedVar n b)) [QualConDecl n Nothing Nothing (ConDecl n (Ident n "Left") [TyVar n a]),QualConDecl n Nothing Nothing (ConDecl n (Ident n "Right") [TyVar n b])] Nothing

------------------------------
_module (Module _ _ _ _ decl) = _decl decl
_decl l =
  concat $ _list (\x -> case x of TypeDecl _ h t -> [TypeDecl noSrcSpan h t]
                                  DataDecl _ dn c h q _ -> [DataDecl noSrcSpan dn c h (_list _qualConDecl q) Nothing]
                                  _ -> []) l
_qualConDecl (QualConDecl _ t co c) = QualConDecl noSrcSpan t co (_ConDecl c)
_ConDecl c = case c of ConDecl _ n l -> ConDecl noSrcSpan n (_list _Type l)
                       InfixConDecl _ t1 n t2 -> InfixConDecl noSrcSpan (_Type t1) n (_Type t2)
                       RecDecl _ n l -> RecDecl noSrcSpan n (_list _fieldDecl l)
_fieldDecl (FieldDecl _ n t) = FieldDecl noSrcSpan n (_Type t)
_Type t = case t of
  TyBang _ _ _ t -> _Type t
  TyCon _ (UnQual _ (Ident _ e)) | e == either_n -> TyCon noSrcSpan (Qual noSrcSpan (ModuleName noSrcSpan module_n) (Ident noSrcSpan either_n))
  ------------------------------
  TyForall loc tyv c t -> TyForall loc tyv c (_Type t)
  TyFun loc t1 t2 -> TyFun loc (_Type t1) (_Type t2)
  TyTuple loc b l -> TyTuple loc b (_list _Type l)
  TyList loc t -> TyList loc (_Type t)
  TyParArray loc t -> TyParArray loc (_Type t)
  TyApp loc t1 t2 -> TyApp loc (_Type t1) (_Type t2)
  TyParen loc t -> TyParen loc (_Type t)
  TyInfix loc t1 q t2 -> TyInfix loc (_Type t1) q (_Type t2)
  TyKind loc t k -> TyKind loc (_Type t) k
  TyEquals loc t1 t2 -> TyEquals loc (_Type t1) (_Type t2)
  t -> t
------------------------------
_list = map
------------------------------

main :: IO ()
main = do
  l <- mapM (\fic -> do
               ParseOk fic <- parseFile fic
               return $ _module fic)
            (   map dir1 [ "Data/Name.hs"
                         , "Data/Node.hs"
                         , "Data/Ident.hs"
                         , "Data/Position.hs"
                         , "Syntax/Ops.hs"
                         , "Syntax/Constants.hs"
                         , "Syntax/AST.hs" ]
             ++ map dir2 [ "Comments/Lexer0.hs"
                         , "Comments.hs" ])
  putStrLn
   $ prettyPrint
    $ Module noSrcSpan
             (Just $ ModuleHead noSrcSpan (ModuleName noSrcSpan module_n) Nothing Nothing)
             []
             []
             (either_ty : concat l)
 where
  dir1 f = "language-c/src/Language/C/" ++ f
  dir2 f = "language-c-comments/src/Language/C/" ++ f
