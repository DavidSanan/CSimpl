{-# LANGUAGE DeriveDataTypeable #-}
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

module Extract_C_program where

import Control.Monad
import Data.Function
import Text.Parsec.String (Parser)
import Text.Parsec

import qualified Data.Data as D
import qualified Data.List as List
import qualified Data.Map as Map
import qualified Language.C as C
import qualified Language.C.Comments as CC
import qualified Language.C.Data.Position as P
import qualified Language.C.System.GCC as GCC
import qualified System.Directory as Dir
import qualified System.FilePath.Posix as F

--------------------------------------------------------------------------------
-- utilitaries functions

parseComments fic = do
  f <- readFile fic
  lines f
    & foldl (\(buf_all, buf_local) line ->
               case parse directive "" line of Left _ -> (buf_all, line : buf_local)
                                               Right (l, s) -> (Left (s, read l :: Int) : flush_local buf_all buf_local, []))
            ([], [])
    & (\(buf_all, buf_local) -> reverse $ flush_local buf_all buf_local)
    & foldl (\((fic, row), l_comm) line -> 
               case line of
                 Left fic_row -> (fic_row, l_comm)
                 Right body ->
                   ((fic, row),
                    map (\x -> x { CC.commentPosition = let pos = CC.commentPosition x in
                                                        P.position (P.posOffset pos) fic (row + P.posRow pos - 1) (P.posColumn pos) })
                        (CC.commentsFromString $ unlines body) : l_comm))
            (("", 1), [])
    & (\ (_, l_comm) -> concat $ reverse l_comm)
    & return
 where
  flush_local buf_all [] = buf_all
  flush_local buf_all buf_local = Right (reverse buf_local) : buf_all

  directive = do
    char '#'
    whitespace
    i <- many1 digit
    whitespace
    char '"'
    s <- manyTill anyChar (try $ char '"')
    manyTill (digit <|> char ' ') eof
    return (i, s)

whitespace :: Parser ()
whitespace = void $ many $ oneOf " \t"

parseCFilePre fic_orig fic_pre =
  C.parseCFilePre fic_pre >>= either (error . show) (\x -> do cc <- parseComments (case fic_orig of {Nothing -> fic_pre; Just fic_orig -> fic_orig})
                                                              l <-
                                                                case fic_orig of Nothing -> return []
                                                                                 Just fic_orig -> do s <- readFile fic_orig
                                                                                                     return $ map length $ lines s
                                                              return (x, (map map_comment cc, l)))

parseCFile :: FilePath -> IO (C.CTranslUnit, ([Comment], [Int]))
parseCFile fic_orig = 
  C.parseCFile (GCC.newGCC "cpp") Nothing [] (default_dir fic_orig) >>= either (error . show) (\x -> return (x, ([], [])))

default_dir fic =
  "output/c_files/" -- path to the directory containing all preprocessed C files to be parsed
  ++ fic

theory_main = "C_ast_xtratum"

data Optimization = Opt_none
                  | Opt_half
                  | Opt_max

opt_of_string s = case s of "Opt_none" -> Opt_none
                            "Opt_half" -> Opt_half
                            "Opt_max" -> Opt_max

opt_dir_root show_full comp_name = "convert_Absyn/" ++ case show_full of Opt_none -> "output_" ++ comp_name ++ "_none/" ; Opt_half -> "output_" ++ comp_name ++ "_half/" ; Opt_max -> "output_" ++ comp_name ++ "_max/"

export comp_name char_ident add_head1 add_head2 body1 body2 show_full fic =
  let dir_root = opt_dir_root show_full comp_name
      ml_file fic = "\"" ++ fic ++ "\"\n"
      show_f (f, n) = f ++ show n
      val_C n = "C_" ++ show n_paral ++ "_" ++ show n in do
  cts <- readFile fic
  (l_fic, l_fic_ident) <- foldM (\(acc1, acc2) fic -> do
    putStrLn fic
    f <- parseCFile fic
    let dir = F.takeDirectory fic in do
    Dir.createDirectoryIfMissing True (dir_root ++ dir)
    let (fic_ident, n) =
          let f = map (\c -> if char_ident c then c else '_') (F.takeBaseName fic) in
          (f, case lookup f acc2 of Nothing -> 0; Just n -> n)
        fic'' = show_f (fic_ident, n)
        fic' = dir ++ "/" ++ fic'' in do
    writeFile (dir_root ++ fic' ++ ".thy")
              ("theory " ++ fic''
               ++ " imports " ++ concatMap (\s -> "\"" ++ s ++ "\" ") (add_head1 [concat (replicate (let l = length (F.splitPath dir) in if l == 1 then 1 else l + 1) "../") ++ theory_main])
               ++ "begin " ++ body1 fic'' show_full f
               ++ "\nend")
    return $ (fic' : acc1, (fic_ident, n + 1) : acc2)
    ) ([], []) (lines cts)
  writeFile
    (dir_root ++ "build.thy")
    ("theory build imports\n"
     ++ concatMap ((++) " " . ml_file) (add_head2 $ reverse l_fic)
     ++ "begin\n\n"
     ++ body2 "program" (map (\(f, n) -> show_f (f, n - 1)) $ reverse l_fic_ident)
     ++ "\n\nend")
  writeFile
    (dir_root ++ "ROOT_" ++ show n_paral ++ ".txt")
    (concatMap (\l ->
                let (l', _) = unzip l
                    n = snd (head l) `div` n_paral in
                "session " ++ val_C n ++ " = " ++ val_C (n - 1) ++ " +\n"
                ++ "  options [quick_and_dirty,document=pdf,document_output=document_generated]\n"
                ++ "  theories\n"
                ++ concatMap (\f -> "    " ++ ml_file (dir_root ++ f)) l' ++ "\n")
               (List.groupBy (\(_,n1) (_,n2) -> n1 `div` n_paral == n2 `div` n_paral)
                             (zip (reverse l_fic) [n_paral .. length l_fic - 1 + n_paral])))
 where
  n_paral = 18

monad_render_string f s (acc, (map1, i)) =
  case
    case Map.lookup s map1 of Nothing -> let var_s = "s" ++ show i in
                                         (var_s, Map.insert s (var_s, f s) map1, i + 1)
                              Just (var_s, _) -> (var_s, map1, i)
  of (var_s, map1, i) -> (showString var_s acc, (map1, i))


--------------------------------------------------------------------------------
-- Same types as language-c-comments with the addition of Data as derived entity

data CommentFormat = SingleLine | MultiLine deriving (Eq,Show,D.Data)

data Comment = Comment {
  -- | The position of the comment within the source file.
  commentPosition :: C.Position,
  -- | The text of a comment (including the comment marks).
  commentText :: String,
  -- | The format of a comment (single- or multi-line).
  commentFormat :: CommentFormat
} deriving (Eq,Show,D.Data)

map_commentFormat x = case x of
  CC.SingleLine -> SingleLine
  CC.MultiLine -> MultiLine

map_comment x =
  Comment { commentPosition = CC.commentPosition x
          , commentText = CC.commentText x
          , commentFormat = map_commentFormat $ CC.commentFormat x }
