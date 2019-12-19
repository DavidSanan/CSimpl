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

module Extract_C_ast_code_printing where

import Control.Monad
import Language.Haskell.Exts
import Data.List

------------------------------
_module acc (Module _ _ _ _ decl) = _decl acc decl
_declHead n_arg h = case h of DHead _ (Ident _ n) -> (n, n_arg)
                              DHInfix _ _ (Ident _ n) -> (n, n_arg)
                              DHParen _ h -> _declHead n_arg h
                              DHApp _ h _ -> _declHead (n_arg + 1) h
_decl =
  foldl (\acc x -> case x of DataDecl _ _ _ h q _ -> (_declHead 0 h, map _qualConDecl q) : acc
                             _ -> acc)
_qualConDecl (QualConDecl _ _ _ c) = _ConDecl c
_ConDecl c = _name (case c of ConDecl _ n _ -> n
                              InfixConDecl _ _ n _ -> n
                              RecDecl _ n _ -> n)
_name (Ident _ n) = n
------------------------------
_list = map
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
  _ <- mapM (\((n, nb_arg), l) -> do
              putStrLn $ "code_printing type_constructor " ++ prefix1 n ++ " \\<rightharpoonup> (SML) \""
                         ++ (if nb_arg == 0 then ""
                             else let s = intercalate "," (replicate nb_arg "_") in
                                  (if nb_arg == 1 then s
                                   else "(" ++ s ++ ")")
                                  ++ " ")
                         ++ prefix2 (concatMap (\x -> case x of '_' -> "'_"; _ -> [x]) n) ++ "\""
              _ <- mapM (\s -> do
                         putStrLn $ "code_printing constant " ++ prefix1 s ++ " \\<rightharpoonup> (SML) \"" ++ prefix2 s ++ "\"")
                        l
              putStrLn "")
            (reverse l)
  return ()
 where
  dir = (++) "language-c/src/Language/C/"
  prefix1 = (++) "C_ast_xtratum."
  prefix2 = (++) "Type."
