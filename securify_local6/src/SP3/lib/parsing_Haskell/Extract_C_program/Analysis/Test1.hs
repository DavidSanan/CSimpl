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

module Extract_C_program.Analysis.Test1 where

import Control.Monad
import Extract_C_program
import qualified Extract_C_program.Haskell as Haskell

import qualified Data.Data as D
import qualified Data.Generics.Aliases as G
import qualified Data.List as List
import qualified Data.List.Unique as U
import qualified Language.C as C

--------------------------------------------------------------------------------

export_haskell_sel4 fic = do
  f <- parseCFile "kernel_all.c_pp"
  case f of
   (C.CTranslUnit l _, ([], _)) ->
    writeFile fic
     (List.intercalate "\n\n"
       $ List.reverse
        $ fst $ fst
         $ foldl (\((acc, n), n0) x ->
                   let s = print n ++ "     (* " ++ show n0 ++ " *)\n" ++ Haskell.gshows (Just "n", Nothing) x []
                       f_incr i msg = Just ((s ++ "\n" ++ "-- (" ++ msg ++ ") " ++ print (n + 1) ++ concatMap (\i -> " " ++ show i) [n + 2 .. n + i]) : acc, n + i + 1) in
                   ( case
                       case x of
                         C.CDeclExt (C.CDecl [C.CStorageSpec (C.CTypedef _), C.CTypeSpec (C.CSUType (C.CStruct _ _ (Just _) _ _) _)] _ _) -> f_incr 1 "StructDecl"
                         C.CDeclExt (C.CDecl [C.CStorageSpec (C.CTypedef _), C.CTypeSpec (C.CEnumType (C.CEnum _ (Just _) _ _) _)] _ _) -> f_incr 1 "TypeDecl EnumTy"
                         C.CDeclExt (C.CDecl [C.CTypeSpec (C.CSUType (C.CStruct _ _ (Just l) _ _) _)] _ _) ->
                           let n = foldl (\n x -> case x of C.CDecl [C.CTypeSpec (C.CSUType (C.CStruct _ _ (Just _) _ _) _)] _ _ -> n + 1; _ -> n) 0 l in
                           if n > 0 then f_incr n "StructDecl ISA_anon_struct"
                           else Nothing
                         C.CDeclExt (C.CDecl [C.CTypeSpec (C.CEnumType (C.CEnum _ (Just _) _ _) _)] (_:_) _) -> f_incr 1 "VarDecl EnumTy"
                         _ -> Nothing
                     of Nothing -> (s : acc, n + 1)
                        Just i -> i
                   , n0 + 1))
                 (([], 1), 1)
                 l)
 where
  print n = "-- " ++ show n

--------------------------------------------------------------------------------
-- template functions parsing C expressions from string

parseC s =
  either (error . show) id
   $ C.parseC (C.inputStreamFromString s) C.nopos

parseC' show_full s =
  putStrLn $ Haskell.gshows (case show_full of Opt_none -> (Nothing, Nothing) ; Opt_half -> (Just "n", Nothing) ; Opt_max -> (Just "n", Just "i"))
                            (parseC s)
                            []

--------------------------------------------------------------------------------

export_test0 f_init f_add f_all gshows f_sort f_string _ fic = do
  cts <- readFile fic
  l_fic <-
    foldM (\acc fic -> do
             putStrLn ("-- " ++ fic)
             f <- parseCFile fic
             case gshows f [] of [] -> return acc
                                 l -> f_add (fic, f_sort l) acc)
          f_init
          (lines cts)
  f_all l_fic

export_test' gshows show_full =
  let f_string = concatMap (\(f,s) -> "_ = " ++ Haskell.gshows (case show_full of Opt_none -> (Nothing, Nothing)
                                                                                  Opt_half -> (Just "n", Nothing)
                                                                                  Opt_max -> (Just "n", Just "i")) s [] ++ "\n") in
  export_test0 () (\x () -> putStrLn $ f_string [x]) return gshows id f_string show_full

export_test f = export_test' $ gshows_rec f

co2 f g a x = f a (g a x)

gshows_rec :: (D.Data a, D.Data b) => (b -> (l -> l)) -> a -> (l -> l)
gshows_rec f = render `G.extQ` (render `co2` f) where
  render x = foldr (.) id . D.gmapQ (gshows_rec f) $ x

gshows_rec2 :: (D.Data a, D.Data b, D.Data c) => (b -> (l -> l)) -> (c -> (l -> l)) -> a -> (l -> l)
gshows_rec2 f1 f2 = render `G.extQ` (render `co2` f1)
                           `G.extQ` (render `co2` f2) where
  render x = foldr (.) id . D.gmapQ (gshows_rec2 f1 f2) $ x

--------------------------------------------------------------------------------
--------------------------------------------------------------------------------
--------------------------------------------------------------------------------
-- print the list of all types inhabiting CTypeSpec (in CDeclSpec)

type SS1' = [String]
type SS1 = SS1' -> SS1'

gshows1 :: D.Data a => a -> SS1
gshows1 = gshows_rec2 (render_aux1 :: C.CDecl -> SS1)
                      (render_aux2 :: C.CFunDef -> SS1) where
  render0 a =
                             let l = map (\l -> case head l of Left l' -> Left (map (\x -> case x of Left a -> a) l)
                                                               Right _ -> Right (map (\x -> case x of Right a -> a) l))
                                         (List.groupBy (\a b -> case (a,b) of (Left _, Left _) -> True ; (Right _, Right _) -> True ; _ -> False)
                                                       (map (\x -> case x of C.CTypeSpec a -> Right a ; _ -> Left x) a))
                                 f l = let l' = map (\x -> case x of C.CSUType (C.CStruct t _ _ _ _) _ -> D.showConstr . D.toConstr $ t ; _ -> D.showConstr . D.toConstr $ x) l in
                                         (:) $ "[" ++ List.intercalate "; " (map show l') ++ "];" in
                             case l of [Right l'] -> f l'; [Right l', Left _] -> f l'; [Left _, Right l'] -> f l'; [Left _, Right l', Left _] -> f l'; _ -> error "ZZZ "

  render_aux1 x = case x of C.CDecl a _ _ -> render0 a
  render_aux2 x = case x of C.CFunDef a (C.CDeclr _ l _ _ _) _ _ _ -> render0 a

export_test1 :: Optimization -> String -> IO ()
export_test1 =
  let f_string = \l_fic -> concatMap (\s -> s ++ "\n") (U.sortUniq $ concatMap (\x -> case x of (_,l) -> l) l_fic) in
  export_test0 [] (\x acc -> return (x : acc)) (putStrLn . f_string) gshows1 U.sortUniq f_string
 

--------------------------------------------------------------------------------
-- determine the structure of CDeclr:
--   1st argument: show that Nothing can generally be encountered but
--                           not inside a CFunDef
--                           not inside a CDeclExt, moreover the 1st argument of CDeclr is also not Nothing in this case
--   2nd argument: show that CArrDeclr always appears only once (if it does) and as first element in this case
--   2nd argument: show that CFunDeclr always appears only once (if it does)

type SS2a' = [C.CDeclarator C.NodeInfo]
type SS2a = SS2a' -> SS2a'

gshows2a :: D.Data a => a -> SS2a
gshows2a = render `G.extQ` (render_aux :: C.CDeclr -> SS2a) where

  render_aux x = case x of C.CDeclr Nothing l _ _ _ -> (:) x
                           C.CDeclr (Just _) l _ _ _ -> id

  render = foldr (.) id . D.gmapQ gshows2a

--

type SS2b' = [C.CFunDef]
type SS2b = SS2b' -> SS2b'

gshows2b :: C.CFunDef -> SS2b
gshows2b x = case x of C.CFunDef _ (C.CDeclr Nothing l _ _ _) _ _ _ -> error "a"
                       C.CFunDef _ (C.CDeclr (Just _) l _ _ _) _ _ _ -> id

--

type SS2d' = [C.CExtDecl]
type SS2d = SS2d' -> SS2d'

gshows2d :: C.CExtDecl -> SS2d
gshows2d x = case x of C.CDeclExt (C.CDecl _ l _) -> if any (\x -> case x of (Nothing, _, _) -> True
                                                                             (Just (C.CDeclr Nothing _ _ _ _), _, _) -> True
                                                                             _ -> False) l then (:) x else id
                       _ -> id

--

type SS2c' = [[C.CDerivedDeclarator C.NodeInfo]]
type SS2c = SS2c' -> SS2c'

gshows2c :: C.CDeclr -> SS2c
gshows2c x = case x of C.CDeclr _ l _ _ _ | any (\x -> case x of C.CArrDeclr _ _ _ -> True ; _ -> False) l -> case l of C.CArrDeclr _ _ _ : _ -> id
                                                                                                                        _ -> (:) l
                       _ -> id

--

type SS2e' = [[C.CDerivedDeclarator C.NodeInfo]]
type SS2e = SS2e' -> SS2e'

gshows2e :: C.CDeclr -> SS2e
gshows2e x = let is_fn = \x -> case x of C.CFunDeclr _ _ _ -> True ; _ -> False in
             case x of C.CDeclr _ l _ _ _ | any is_fn l ->
                         if length (filter is_fn l) >= 2 then
                           (:) l
                         else
                           id
                       _ -> id

--

export_test2a :: Optimization -> String -> IO ()
export_test2a = export_test' gshows2a

export_test2b :: Optimization -> String -> IO ()
export_test2b = export_test gshows2b

export_test2c :: Optimization -> String -> IO ()
export_test2c = export_test gshows2c

export_test2d :: Optimization -> String -> IO ()
export_test2d = export_test gshows2d

export_test2e :: Optimization -> String -> IO ()
export_test2e = export_test gshows2e

--------------------------------------------------------------------------------
-- determine the structure of CDecl l _ _:
--   show that CStorageSpec does not appear more than one (if it does)
--   show that (4e), after having filtered all CTypeQual, all CTypeSpec always appear consecutively together and at the last position of the list (then CTypeSpec is present at least once)
--   show that CTypeQual does not appear more than one, except CTypeQual (CAttrQual _)
--   show that CFunSpec does not appear more than one (if it does)
--   show that CAlignSpec does not appear more than one (if it does)

type SS4_aux' = [[C.CDeclarationSpecifier C.NodeInfo]]
type SS4_aux = SS4_aux' -> SS4_aux'

gshows4_aux :: (C.CDeclarationSpecifier C.NodeInfo -> Bool) -> C.CDecl -> SS4_aux
gshows4_aux f x = case x of C.CDecl l _ _ -> let l' = filter f l in
                                             if length l' >= 2 then (:) l' else id

--

type SS4e' = [[C.CDeclarationSpecifier C.NodeInfo]]
type SS4e = SS4e' -> SS4e'

gshows4e :: C.CDecl -> SS4e
gshows4e x = case x of C.CDecl l _ _ -> let l' = filter (\x -> case x of C.CTypeQual _ -> False ; _ -> True) l in
                                        case List.groupBy (\a b -> case (a, b) of (C.CTypeSpec _, C.CTypeSpec _) -> True
                                                                                  _ -> False)
                                                          (reverse l')
                                        of (C.CTypeSpec _ : _) : l -> if all (\l -> case l of C.CTypeSpec _ : _ -> False ; _ -> True) l then id else (:) l'
                                           _ -> (:) l'

--

export_test4a :: Optimization -> String -> IO ()
export_test4a = export_test $ gshows4_aux (\x -> case x of C.CStorageSpec _ -> True ; _ -> False)

export_test4b :: Optimization -> String -> IO ()
export_test4b = export_test $ gshows4_aux (\x -> case x of C.CTypeQual (C.CAttrQual _) -> False
                                                           C.CTypeQual _ -> True
                                                           _ -> False)

export_test4c :: Optimization -> String -> IO ()
export_test4c = export_test $ gshows4_aux (\x -> case x of C.CFunSpec _ -> True ; _ -> False)

export_test4d :: Optimization -> String -> IO ()
export_test4d = export_test $ gshows4_aux (\x -> case x of C.CAlignSpec _ -> True ; _ -> False)

export_test4e :: Optimization -> String -> IO ()
export_test4e = export_test gshows4e

--------------------------------------------------------------------------------
-- determine the structure of CDecl _ l _:
--   show that: (in 3aa) - Nothing can not be encountered in a first position of any elements in l
--              (in 3aa) - the third position of any elements in l is always Nothing
--              (implicitly) - CStaticAssert is not encountered (this is shown by executing a non exhaustive pattern matching)
--   show that (in 3ab) each proposition of 3aa does not hold (even when taken separately) when patterns are deeply nested
--   show that l is never empty when CDecl is embedded in a CDeclExt, if we are not considering CSUType and CEnumType
--   show (only for seL4) that l only has at most one element (this does not apply for XtratuM)
--   show the particular structure of the first encountered CDecl occurring embedded in a CFunDeclr (Right _)

gshows3a_aux x = case x of C.CDecl _ l _ -> if any (\x -> case x of (Nothing, _, _) -> True
                                                                    (_, _, Just _) -> True
                                                                    _ -> False) l then (:) l else id

type SS3aa' = [[(Maybe (C.CDeclarator C.NodeInfo), Maybe (C.CInitializer C.NodeInfo), Maybe (C.CExpression C.NodeInfo))]]
type SS3aa = SS3aa' -> SS3aa'

gshows3aa :: D.Data a => a -> SS3aa
gshows3aa = render `G.extQ` (gshows3a_aux :: C.CDecl -> SS3aa) where
  render = foldr (.) id . D.gmapQ gshows3aa

--

type SS3ab = SS3aa' -> SS3aa'

gshows3ab :: C.CDecl -> SS3ab
gshows3ab = gshows3a_aux

--

type SS3b' = [[C.CDeclarationSpecifier C.NodeInfo]]
type SS3b = SS3b' -> SS3b'

gshows3b :: C.CExtDecl -> SS3b
gshows3b x = case x of C.CDeclExt (C.CDecl [C.CTypeSpec (C.CSUType _ _)] _ _) -> id
                       C.CDeclExt (C.CDecl [C.CTypeSpec (C.CEnumType _ _)] _ _) -> id
                       C.CDeclExt (C.CDecl t l _) -> if length l == 0 then (:) t else id
                       _ -> id

--

type SS3c' = [C.CExtDecl]
type SS3c = SS3c' -> SS3c'

gshows3c :: C.CExtDecl -> SS3c
gshows3c x = case x of C.CDeclExt (C.CDecl _ l _) | length l >= 2 -> (:) x
                       _ -> id

--

type SS3d' = [C.CExtDecl]
type SS3d = SS3d' -> SS3d'

gshows3d :: C.CExtDecl -> SS3d
gshows3d x0 = case x0 of
  C.CDeclExt (C.CDecl l1 [(Just (C.CDeclr _ l2 _ _ _), _, _)] _) ->
    \l ->
      foldr (\x -> case x of Nothing -> id ; Just f -> f) l
       $ map (if any (\x -> case x of C.CStorageSpec (C.CTypedef _) -> True ; _ -> False) l1 then
                \_ -> Nothing
              else
                \x -> case x of C.CFunDeclr (Right (l_attr, _)) _ _ ->
                                  Just (if all (\x -> case x of C.CDecl _ [(Just (C.CDeclr _ _ _ _ _), _, _)] _ -> True
                                                                C.CDecl _ [] _ -> True
                                                                _ -> False)
                                               l_attr then
                                          id
                                        else
                                          (:) x0)
                                _ -> Nothing)
             l2
  _ -> id

--

export_test3aa :: Optimization -> String -> IO ()
export_test3aa = export_test' gshows3aa

export_test3ab :: Optimization -> String -> IO ()
export_test3ab = export_test gshows3ab

export_test3b :: Optimization -> String -> IO ()
export_test3b = export_test gshows3b

export_test3c :: Optimization -> String -> IO ()
export_test3c = export_test gshows3c

export_test3d :: Optimization -> String -> IO ()
export_test3d = export_test gshows3d

--------------------------------------------------------------------------------
-- determine the position of CComma (only in CFor e1 e2 e3 _ _):
--   show that CComma is only used in CFor and it is only in e1, e2 or e3 as first encountered term (if any)

type SS5a' = [Either C.CStat C.CExpr]
type SS5a = SS5a' -> SS5a'

gshows5a :: D.Data a => a -> SS5a
gshows5a = render `G.extQ` (render_aux1 :: C.CStat -> SS5a)
                  `G.extQ` (render_aux3 :: C.CExpr -> SS5a) where  -- check where CComma is used

  render_aux1 x = case x of C.CFor (Left e1) e2 e3 _ _ -> render_aux2 [e1, e2, e3] x
                            C.CFor _ e2 e3 _ _ -> render_aux2 [e2, e3] x
                            _ -> id
  render_aux2 l x acc =
    foldl (\acc opt_e -> case opt_e of Just (C.CComma l _) -> gs l (Left x) acc
                                       Just e -> gs [e] (Left x) acc
                                       _ -> acc)
          acc
          l
  render_aux3 e = gs [e] (Right e)
  gs l x = case concatMap (\x -> gshows5b x []) l of [] -> id
                                                     _ -> (:) x

  render = foldr (.) id . D.gmapQ gshows5a

--

type SS5b' = [C.CExpr]
type SS5b = SS5b' -> SS5b'

gshows5b :: D.Data a => a -> SS5b
gshows5b = gshows_rec (render_aux :: C.CExpr -> SS5b) where  -- recursively check that CComma is not used in the given expression

  render_aux x = case x of C.CComma _ _ -> (:) x
                           _ -> id

--

export_test5a :: Optimization -> String -> IO ()
export_test5a = export_test' gshows5a

--------------------------------------------------------------------------------
-- determine the structure of constructors in CExpr:
--   show that e is never Nothing in CCond _ e _ _

type SS6a' = [C.CExpr]
type SS6a = SS6a' -> SS6a'

gshows6a :: C.CExpr -> SS6a
gshows6a x = case x of C.CCond _ Nothing _ _ -> (:) x
                       _ -> id

--

export_test6a :: Optimization -> String -> IO ()
export_test6a = export_test gshows6a

--------------------------------------------------------------------------------
-- determine the structure of constructors in CStat:
--   show that the 1st and 3rd argument of CFor is of a certain form
--   show that all cases in a CSwitch have at most one CDefault

type SS7a' = [C.CStat]
type SS7a = SS7a' -> SS7a'

gshows7a :: C.CStat -> SS7a
gshows7a x = -- return the list of all elements which are supposed to be not encountered
             case x of C.CCompound [] _ _ -> id
                       C.CCompound _ _ _ -> (:) x
                       C.CFor (Left e1) _ e3 _ _ -> check_for (\op -> case op of C.CAssignOp -> id ; _ -> (:) x) e1 x
                                                    . check_for' e3 x
                       C.CFor _ _ e3 _ _ -> check_for' e3 x
                       C.CExpr (Just (C.CAssign _ _ _ _)) _ -> id
                       C.CExpr (Just _) _ -> (:) x
                       C.CAsm (C.CAsmStmt (Just (C.CVolatQual _)) _ _ _ _ _) _ -> id
                       C.CAsm _ _ -> (:) x
                       _ -> id
 where
  check_for f e x = case e of
                           Just (C.CAssign ass_op _ _ _) -> f ass_op
                           Just (C.CComma l _) -> if all (\e -> case e of C.CAssign _ _ _ _ -> True
                                                                          C.CUnary _ _ _ -> True
                                                                          _ -> False) l then id else (:) x
                           Just (C.CUnary _ _ _) -> id
                           Nothing -> id
                           _ -> (:) x
  check_for' = check_for (\_ -> id)

--

type SS7b' = [C.CStat]
type SS7b = SS7b' -> SS7b'

gshows7b :: C.CStat -> SS7b
gshows7b x = -- determine the structure of CSwitch
             case x of C.CSwitch _ (C.CCompound [] l _) _ -> if all (\x -> case x of C.CBlockStmt _ -> True ; _ -> False) l
                                                                && length (filter (\x -> case x of C.CBlockStmt (C.CDefault _ _) -> True ; _ -> False) l) <= 1 then
                                                               id
                                                             else
                                                               (:) x

                       C.CSwitch _ _ _ -> (:) x
                       _ -> id

--

export_test7a :: Optimization -> String -> IO ()
export_test7a = export_test gshows7a

export_test7b :: Optimization -> String -> IO ()
export_test7b = export_test gshows7b

--------------------------------------------------------------------------------
-- determine the structure of CArrSize:
--   show that CNoArrSize True does not appear
--             CArrSize True does not appear

type SS8a' = [C.CArrSize]
type SS8a = SS8a' -> SS8a'

gshows8a :: C.CArrSize -> SS8a
gshows8a x = case x of C.CNoArrSize True -> (:) x
                       C.CArrSize True _ -> (:) x
                       _ -> id

--

export_test8a :: Optimization -> String -> IO ()
export_test8a = export_test gshows8a

--------------------------------------------------------------------------------
-- determine the structure of CDerivedDeclr:
--   show that the 1st argument of CArrDeclr is not empty

type SS9a' = [C.CDerivedDeclr]
type SS9a = SS9a' -> SS9a'

gshows9a :: C.CDerivedDeclr -> SS9a
gshows9a x = case x of C.CArrDeclr [] _ _ -> id
                       C.CArrDeclr _ _ _ -> (:) x
                       _ -> id

--

export_test9a :: Optimization -> String -> IO ()
export_test9a = export_test gshows9a

--------------------------------------------------------------------------------
-- determine the structure of CFunDef _ _ _ l _:
--   show that l always starts with CCompound
--   show the particular structure of the 2nd argument: all l_attr has either a CDeclr embedded inside or has an empty list instead

type SS10a' = [C.CFunDef]
type SS10a = SS10a' -> SS10a'

gshows10a :: C.CFunDef -> SS10a
gshows10a x = case x of C.CFunDef _ _ _ (C.CCompound _ _ _) _ -> id
                        C.CFunDef _ _ _ _ _ -> (:) x

--

type SS10b' = [C.CFunDef]
type SS10b = SS10b' -> SS10b'

gshows10b :: C.CFunDef -> SS10b
gshows10b x = case x of C.CFunDef _ (C.CDeclr _ (C.CFunDeclr (Right (l_attr, _)) _ _ : _) _ _ _) _ _ _ ->
                                       (if all (\x -> case x of C.CDecl _ [(Just (C.CDeclr _ _ _ _ _), _, _)] _ -> True
                                                                C.CDecl _ [] _ -> True
                                                                _ -> False)
                                               l_attr then
                                          id
                                        else
                                          (:) x)
                        C.CFunDef _ _ _ _ _ -> (:) x

--

export_test10a :: Optimization -> String -> IO ()
export_test10a = export_test gshows10a

export_test10b :: Optimization -> String -> IO ()
export_test10b = export_test gshows10b

--------------------------------------------------------------------------------
-- determine the structure of CAssemblyStatement:
--   show that all constraints are in ['r', 'i', '0']

type SS11a' = [String]
type SS11a = SS11a' -> SS11a'

gshows11a :: C.CAsmOperand -> SS11a
gshows11a x = case x of C.CAsmOperand _ (C.CStrLit (C.CString s _) _) _ _ -> if (case s of ['+', c] -> c ; ['=', c] -> c ; ['=', '&', c] -> c ; [c] -> c)
                                                                                `elem` [ 'r',
                                                                                         'i',
                                                                                         '0' {- user/libxm/sparcv8/hypercalls.SECURIFY_preprocessed -} ]
                                                                             then id
                                                                             else (:) s

--

export_test11a :: Optimization -> String -> IO ()
export_test11a = export_test gshows11a
