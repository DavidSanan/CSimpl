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

module Extract_C_program.OCaml where

import Extract_C_program

import qualified Data.Char as Char
import qualified Data.Data as D
import qualified Data.Generics.Aliases as G
import qualified Language.C as C
import qualified Language.C.Data.Ident as CI
import qualified Language.C.Data.Node as CN
import qualified System.Directory as Dir
import qualified System.FilePath.Posix as F
import qualified Text.Printf as Printf

--------------------------------------------------------------------------------
-- export to OCaml files

char_ocaml c =    c >= '\b' && c <= '\n'
               || c == '\r'
               || c >= ' ' && c <= '~'

type SS' = String
type SS = SS' -> SS'

monad_String = showString
monad_Char = showChar
monad_Drop = drop

empty_ident = CI.internalIdent ""
var_big_int = "b"

gshows :: D.Data a => (Maybe String, Maybe String) -> a -> SS
gshows var_ni = render `G.extQ` (render_bool :: Bool -> SS)
                       `G.extQ` (render_string :: String -> SS)
                       `G.extQ` (render_char :: Char -> SS)
                       `G.extQ` (render_integer :: Integer -> SS) where
  render_bool b = monad_String $ if b then "true" else "false"
  render_string s = if all char_ocaml s then shows s
                    else monad_String $ "\"" ++ concatMap (\c -> if char_ocaml c && c /= '"' then [c]
                                                                 else Printf.printf "\\%03d" (Char.ord c)) s ++ "\""
  render_char c = if char_ocaml c then shows c
                  else monad_String $ Printf.printf "'\\%03d'" (Char.ord c)
  render_integer i = monad_String $ var_big_int
                                    ++ "\""
                                    ++ show i -- (if let b = 62 in i < -2 ^ b || i >= 2 ^ b then "failwith \"Error: " ++ show i ++ " exceeds the range of representable integers of type int\"" else show i)
                                    ++ "\""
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

def0 a b = monad_String ("let " ++ a ++ " = ") . b . monad_String " in "

gshow show_full f =
  (monad_String ("let " ++ var_big_int ++ " = Big_int.big_int_of_string in ")
   . case show_full of
       Opt_none ->
         gshows (Nothing, Nothing) f
       Opt_half ->
         let var_n = "n" in
         def0 var_n (gshows (Nothing, Nothing) CN.undefNode)
         . gshows (Just var_n, Nothing) f
       Opt_max ->
         let var_n = "n"
             var_i = "i" in
         def0 var_n (gshows (Nothing, Nothing) CN.undefNode)
         . def0 var_i (gshows (Just var_n, Nothing) empty_ident)
         . gshows (Just var_n, Just var_i) f) ""

export_ocaml :: Optimization -> String -> IO ()
export_ocaml show_full fic =
  let dir_root = opt_dir_root show_full comp_name in do
  cts <- readFile fic
  _ <- mapM (\fic -> do
    putStrLn fic
    f <- parseCFilePre Nothing fic
    let dir = dir_root ++ F.takeDirectory fic in do
    Dir.createDirectoryIfMissing True dir
    writeFile (dir ++ "/" ++ F.takeBaseName fic ++ ".ml") ("open Type open C_ast_xtratum let _ = " ++ gshow show_full f)
    ) (lines cts)

  l_fic <- mapM (\fic -> do
    return (F.dropExtension fic ++ ".byte ")
    ) (lines cts)
  writeFile (dir_root ++ "build") ("ocamlbuild -lib nums " ++ concat l_fic)
 where
  comp_name = "ocaml"
