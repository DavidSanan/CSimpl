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

module GraphViz_C_ast_Depend where

import Control.Monad

import Language.Haskell.Exts

import qualified Data.Text.Lazy as L
import Data.GraphViz
import Data.GraphViz.Printing
import qualified Data.List.Unique as U

------------------------------
_module acc (Module _ _ _ _ decl) = _decl acc decl
_declHead h = case h of DHead _ (Ident _ n) -> n
                        DHInfix _ _ (Ident _ n) -> n
                        DHParen _ h -> _declHead h
                        DHApp _ h _ -> _declHead h                        
_decl acc l =
  foldl (\acc x -> case x of TypeDecl _ h t -> _Type (_declHead h) acc t
                             DataDecl _ _ _ h q _ -> _list (_qualConDecl (_declHead h)) acc q
                             _ -> acc) acc l
_qualConDecl name acc (QualConDecl _ _ _ c) = _ConDecl name acc c
_ConDecl name acc c = case c of ConDecl _ _ l -> _list (_Type name) acc l
                                InfixConDecl _ t1 _ t2 -> _list (_Type name) acc [t1, t2]
                                RecDecl _ _ l -> _list (_fieldDecl name) acc l
_fieldDecl name acc (FieldDecl _ _ t) = _Type name acc t
_Type name acc t = case t of
  TyBang _ _ _ t -> _Type name acc t
  TyCon _ (UnQual _ (Ident _ e)) ->
    if all (flip elem ["CFunctionDef", "CDeclaration", "CDeclarator", "CDerivedDeclarator", "CArraySize", "CStatement", "CAssemblyStatement", "CAssemblyOperand", "CCompoundBlockItem", "CDeclarationSpecifier", "CTypeSpecifier", "CTypeQualifier", "CAlignmentSpecifier", "CStructureUnion", "CEnumeration", "CInitializer", "CPartDesignator", "CAttribute", "CExpression", "CBuiltinThing"]) [name, e] then
      (name, e) : acc
    else
      acc
  ------------------------------
  TyForall _ _ _ t -> _Type name acc t
  TyFun loc t1 t2 -> _list (_Type name) acc [t1, t2]
  TyTuple loc b l -> _list (_Type name) acc l
  TyList loc t -> _Type name acc t
  TyParArray loc t -> _Type name acc t
  TyApp loc t1 t2 -> _list (_Type name) acc [t1, t2]
  TyParen loc t -> _Type name acc t
  TyInfix loc t1 q t2 -> _list (_Type name) acc [t1, t2]
  TyKind loc t k -> _Type name acc t
  TyEquals loc t1 t2 -> _list (_Type name) acc [t1, t2]
  t -> acc
------------------------------
_list = foldl
------------------------------

main :: IO ()
main = do
  l <- foldM (\acc fic -> do
               ParseOk fic <- parseFile (dir fic)
               return $ _module acc fic)
             []
             [ "Data/Name.hs"
             , "Data/Node.hs"
             , "Data/Ident.hs"
             , "Data/Position.hs"
             , "Syntax/Ops.hs"
             , "Syntax/Constants.hs"
             , "Syntax/AST.hs" ]
  putStrLn $ L.unpack $ renderDot $ toDot $ graphElemsToDot nonClusteredParams [] $ map (\(x,y)-> (x,y,"")) $ U.sortUniq l
 where
  dir f = "language-c/src/Language/C/" ++ f
