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

module GraphViz_Parsing_Fun where

import Happy.Src.AbsSyn
import Happy.Src.Main
import Data.List

import qualified Language.Haskell.Exts.Parser as P
import qualified Language.Haskell.Exts.Syntax as S
import qualified Data.Text.Lazy as L
import Data.GraphViz
import Data.GraphViz.Printing
import qualified Data.List.Unique as U
import qualified Data.Graph as G
import qualified Data.Tree as T

--------------------------------------------------------------------------------

_Type t = case t of
  S.TyCon _ (S.UnQual _ (S.Ident _ e)) -> e
  S.TyCon _ (S.Special _ (S.UnitCon _)) -> "unit"
  S.TyFun loc t1 t2 -> "(" ++ _Type t1 ++ " \\<Rightarrow> " ++ _Type t2 ++ ")"
  S.TyTuple loc b l -> "(" ++ intercalate " \\<times> " (map _Type l) ++ ")"
  S.TyList loc t@(S.TyCon _ _) -> _Type t ++ " list"
  S.TyList loc t -> "(" ++ _Type t ++ ") list"
  S.TyApp loc t1@(S.TyCon _ _) t2@(S.TyCon _ _) -> _Type t2 ++ " " ++ _Type t1
  S.TyApp loc t1 t2 -> "(" ++ _Type t2 ++ ") " ++ _Type t1
  -- _ -> show t

to_isabelle s = case P.parseType s of P.ParseOk t -> _Type t

rule_to_string acc (s, (l, Just t)) =
  let (s'', esp) = let s' = ("\"" ++ s ++ "\"", " ") in
                   case s of "constant" -> s'
                             "declaration" -> s'
                             _ -> (s, "")
      l' = U.sortUniq $ filter (\s -> not (elem (head s) ['\'','"']) && not (elem s acc)) $ concat $ map (\(l,_,_,_) -> map (\(App s2 _) -> s2) l) l
      map_var = map (\s -> if elem s ["else", "if", "case"] then s ++ "_" else s) in
  (s, let mk_ty = \l'' n ->
                 " " ++ s''
                 ++ " :: \"" ++ (concatMap (\x -> x ++ " ") $ replicate (length l'') "_ \\<Rightarrow>") ++ to_isabelle t ++ " \\<Rightarrow> _"
                 ++ "\" where\n" ++ replicate n ' ' ++ esp
                 ++ "\"" ++ s in
      if elem s l' then
        let l'' = map_var $ filter ((/=) s) l'
            var_x = "x" in
        "function (sequential)" ++ mk_ty l'' 21
         ++ concatMap ((++) " ") l'' ++ " " ++ var_x ++ " =\n (\\<lambda> _ \\<Rightarrow> ()) " ++ var_x ++ "\"\n"
         ++ "(*by pat_completeness auto*) sorry\n"
         ++ "termination sorry"
      else
        let l'' = map_var l' in
        "definition" ++ mk_ty l'' 10
         ++ " =" ++ (if l'' == [] then "\n (" else " (\\<lambda>" ++ concatMap ((++) " ") l'' ++ ".\n  ") ++ "\\<lambda> _ \\<Rightarrow> ())\"")

map_forest = map . map_tree
map_tree f (T.Node a l) = T.Node (f a) $ map_forest f l

--------------------------------------------------------------------------------

main1 :: IO () -- print a GraphViz file representing the dependencies of the given grammar rules
main1 = do
  l_rule <- runParserGen "../language-c/src/Language/C/Parser/Parser.y"
  let l = filter (\(_, s) -> not $ elem (head s) ['\'','"'])
           $ concat $ concat $ map (\(s1,_,l,_) -> map (\(l,_,_,_) -> map (\(App s2 _) -> (s1, s2)) l) l) l_rule in do
  putStrLn $ L.unpack $ renderDot $ toDot $ graphElemsToDot nonClusteredParams [] $ map (\(x,y)-> (x,y,"")) $ U.sortUniq l

main2 :: IO () -- informally draw dependencies of grammar rules using the internal printing function 'drawForest'
main2 = do
  l_rule <- runParserGen "../language-c/src/Language/C/Parser/Parser.y"
  let l = U.sortUniq
           $ filter (\(_, s) -> not $ elem (head s) ['\'','"'])
            $ concat $ concat $ map (\(s1,_,l,_) -> map (\(l,_,_,_) -> map (\(App s2 _) -> (s1, s2)) l) l) l_rule
      node = U.sortUniq (let (l1, l2) = unzip l in l1 ++ l2)
      i_node = take (length node) [0..]
      lookup_int = \v -> case lookup v $ zip node i_node of Just i -> i
      lookup_val = \i -> case lookup i $ zip i_node node of Just v -> v
      graph_gen = G.buildG (0, length node - 1) $ map (\(v1,v2) -> (lookup_int v1, lookup_int v2)) l
      build_subgraph = \l_vert -> G.buildG (0, length node - 1) $ map (\(v1,v2) -> (lookup_int v1, lookup_int v2)) $ filter (\(v1,v2) -> all (flip elem (l_vert :: [String])) [v1, v2]) l
      graph_i = map (T.drawForest . map_forest lookup_val . G.dff . build_subgraph . map lookup_val . T.flatten) $ G.components $ graph_gen in do
  case graph_i of [g] -> putStrLn g
                  _ -> error "not yet done: the case where the strongly connected component of the graph is not a singleton"

main3 :: IO () -- print a piece of incomplete Isabelle code to be later manually filled
main3 = do
  l_rule <- runParserGen "../language-c/src/Language/C/Parser/Parser.y"
  let l = U.sortUniq
           $ filter (\(_, s) -> not $ elem (head s) ['\'','"'])
            $ concat $ concat $ map (\(s1,_,l,_) -> map (\(l,_,_,_) -> map (\(App s2 _) -> (s1, s2)) l) l) l_rule
      node = U.sortUniq (let (l1, l2) = unzip l in l1 ++ l2)
      i_node = take (length node) [0..]
      lookup_int = \v -> case lookup v $ zip node i_node of Just i -> i
      lookup_val = \i -> case lookup i $ zip i_node node of Just v -> v
      graph_gen = G.buildG (0, length node - 1) $ map (\(v1,v2) -> (lookup_int v1, lookup_int v2)) l
      graph_i = reverse $ map lookup_val $ G.topSort $ graph_gen
      l' = map (\(s,_,d,o) -> (s, (d, o))) l_rule 
      (_, l'') = foldl (\(acc_s, acc_r) s -> case lookup s l' of Just d_o -> let (s', res) = rule_to_string acc_s (s, d_o) in (s' : acc_s, Left res : acc_r)
                                                                 Nothing -> (acc_s, Right ("(* consts " ++ s ++ " :: 'a *)") : acc_r))
                  (foldl (\acc_s s -> case lookup s l' of {Nothing -> s : acc_s; _ -> acc_s}) [] graph_i, [])
                  graph_i in do
  _ <- mapM putStrLn
        $ intercalate [""]
         $ map (map (\x -> case x of Left x -> x
                                     Right x -> x)
                 . \l -> case l of Left _ : _ -> intersperse (Left "") l
                                   _ -> l)
          $ groupBy (\a b -> case (a,b) of (Left _, Left _) -> True
                                           (Right _, Right _) -> True
                                           _ -> False)
           $ reverse l''
  return ()
