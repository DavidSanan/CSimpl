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

module Extract_C_program.SML where

import Control.Monad
import Extract_C_program

import qualified Data.Char as Char
import qualified Data.Data as D
import qualified Data.Generics.Aliases as G
import qualified Data.List as List
import qualified Language.C as C
import qualified Language.C.Data.Ident as CI
import qualified Language.C.Data.Node as CN
import qualified System.Directory as Dir
import qualified System.Environment as Env
import qualified System.FilePath.Posix as F
import qualified Text.Printf as Printf

--------------------------------------------------------------------------------
-- export to SML files

char_escape c =    c >= '\b' && c <= '\n'
                || c == '\r'
                || c == '"'

char c =    char_escape c
         || c >= ' ' && c <= '~' && (c /= '\\' && c /= '<' {- the escaping of string comments for future ML parsing to succeed -})

char_ident c =    c >= '0' && c <= '9'
               || c >= 'a' && c <= 'z'
               || c >= 'A' && c <= 'Z'

type SS' = String
type SS = SS' -> SS'

monad_String = showString
monad_Char = showChar
monad_Drop = drop

empty_ident = CI.internalIdent ""

var_string = "sss"

gshows :: D.Data a => (Maybe String, Maybe String) -> a -> SS
gshows var_ni = render `G.extQ` (render_bool :: Bool -> SS)
                       `G.extQ` (render_string :: String -> SS)
                       `G.extQ` (render_char :: Char -> SS)
                       `G.extQ` (render_int :: Int -> SS)
                       `G.extQ` (render_integer :: Integer -> SS) where
  render_bool b = monad_String $ if b then "true" else "false"
  render_string0 s = if all char s then shows s
                     else monad_String $ "\"" ++ concatMap (\c -> if char c && not (char_escape c) then [c]
                                                                  else Printf.printf "\\%03d" (Char.ord c)) s ++ "\""
  render_string s = monad_String (var_string ++ " ") . render_string0 s
  render_char c = monad_Char '#' . render_string0 [c]
  render_int i = if i < 0 then monad_Char '~' . shows (-i) else shows i
  render_integer = render_int
  render t
    | isTuple = commaSlots' '(' "," ')'
    | isListEmpty = monad_String "[]"
    | isList = commaSlots '(' "::" ')'
    | isOption = case D.showConstr . D.toConstr $ t of
                   "Just" -> monad_String "Some" . commaSlots '(' "," ')'
                   "Nothing" -> monad_String "None"
    | isSingleConst = constructor
    | isNodeInfo && fst var_ni /= Nothing = monad_String (case fst var_ni of Just var_n -> var_n)
    | isIdent && snd var_ni /= Nothing = monad_String (case snd var_ni of Just var_i -> var_i)

    | otherwise = constructor
                . commaSlots '(' "," ')'

    where constructor = monad_String . D.showConstr . D.toConstr $ t

          build s = foldr (.) id . D.gmapQ ((monad_String s .) . gshows var_ni) $ t
          commaSlots c1 s c2 = monad_Char c1 . monad_Drop (length s) . build s . monad_Char c2
          commaSlots' c1 s c2 = -- this particular arrangement of tuples is following the ordering chosen in Haskabelle
            case D.gmapQ (gshows var_ni) t of x : xs -> foldl (\x1 x2 -> monad_Char c1 . x1 . monad_String s . x2 . monad_Char c2) x xs
          filt s = filter (not . flip elem s) (constructor "")

          isTuple = all (==',') (filt "()")
          isListEmpty = null (filt "[]")
          isList = constructor "" == "(:)"
          isOption = let c = constructor "" in c == "Just" || c == "Nothing"
          isSingleConst = null (D.gmapQ (\_ -> ()) t)
          isNodeInfo = D.typeOf t == D.typeOf CN.undefNode
          isIdent = D.typeOf t == D.typeOf empty_ident

def0 a b = monad_String ("val " ++ a ++ " = ") . b

gshow show_full f =
  case show_full of
    Opt_none ->
      gshows (Nothing, Nothing) f ""
    Opt_half ->
      let var_n = "n" in
      monad_String "let "
      . def0 var_n (gshows (Nothing, Nothing) CN.undefNode) . monad_String " in "
      . gshows (Just var_n, Nothing) f $ " end"
    Opt_max ->
      let var_n = "n"
          var_i = "i" in
      monad_String "let "
      . def0 var_n (gshows (Nothing, Nothing) CN.undefNode) . monad_String " "
      . def0 var_i (gshows (Just var_n, Nothing) empty_ident) . monad_String " in "
      . gshows (Just var_n, Just var_i) f $ " end"

export_file_sml show_full fic_out fic_orig fic_pre name_out s_end = do
  f <- parseCFilePre fic_orig fic_pre
  writeFile fic_out ("open C_ast_xtratum val " ++ var_string ++ " = SS_base o ST val " ++ name_out ++ " = " ++ gshow show_full f ++ " " ++ s_end)

export_file_sml_main :: IO ()
export_file_sml_main = do
  args <- Env.getArgs
  case args of
    show_full : fic_out : fic_orig : fic_pre : name_out : s_end : _ ->
      export_file_sml (opt_of_string show_full) fic_out (Just fic_orig) fic_pre name_out s_end
    _ -> error "not enough number of arguments"

export_dir_sml :: Optimization -> String -> IO ()
export_dir_sml show_full fic =
  let dir_root = opt_dir_root show_full comp_name
      ml_file fic = "ML_file \\<open>" ++ fic ++ "\\<close>\n"
      ml s = "ML \\<open>" ++ s ++ "\\<close>\n"
      show_f (f, n) = f ++ show n in do
  cts <- readFile fic
  (l_fic, l_fic_ident) <- foldM (\(acc1, acc2) fic -> do
    let (fic_ident, n) =
          let f = map (\c -> if char_ident c then c else '_') (F.takeBaseName fic) in
          (f, case lookup f acc2 of Nothing -> 0; Just n -> n) in do
    putStrLn fic
    let dir = F.takeDirectory fic in do
    Dir.createDirectoryIfMissing True (dir_root ++ dir)
    let fic' = dir ++ "/" ++ F.takeBaseName fic ++ ".ML" in do
    export_file_sml show_full (dir_root ++ fic') Nothing (default_dir fic) (show_f (fic_ident, n)) ""
    return (ml_file fic' : acc1, (fic_ident, n + 1) : acc2)
    ) ([], []) (lines cts)
  writeFile
    (dir_root ++ "build.thy")
    ("theory build imports Main begin\n\n"
     ++ ml_file type_c
     ++ "\n"
     ++ concat (reverse l_fic)
     ++ "\n"
     ++ ml ("val program = [" ++ List.intercalate ", " (map (\(f, n) -> show_f (f, n - 1)) $ reverse l_fic_ident) ++ "]")
     ++ "\nend")
 where
  type_c = "type_C.sml"
  comp_name = "sml"
