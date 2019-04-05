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

module Extract_C_program.Isar_HOL where

import Extract_C_program

import qualified Data.Char as Char
import qualified Data.Data as D
import qualified Data.Generics.Aliases as G
import qualified Data.List as List
import qualified Data.Map as Map
import qualified Language.C as C
import qualified Language.C.Data.Ident as CI
import qualified Language.C.Data.Node as CN
import qualified Text.Printf as Printf

--------------------------------------------------------------------------------
-- export to Isabelle files

char0 = ['\'', '\\']
char c =    c >= ' ' && c <= '~'
         && not (c `elem` ('"' : char0))
char1 c =    char c
          || c `elem` ['\9', '\n']

char_ident c =    c >= '0' && c <= '9'
               || c >= 'a' && c <= 'z'
               || c >= 'A' && c <= 'Z'

type SS' = ( String -- final result
           , ( Map.Map String (String, String) -- base string type -> (variable name, escaped HOL form)
             , Int) -- counter for creating a new fresh variable name
           )
type SS = SS' -> SS'

monad_String s (acc, map1) = (showString s acc, map1)
monad_Char c (acc, map1) = (showChar c acc, map1)
monad_Drop i (acc, map1) = (drop i acc, map1)

empty_ident = CI.internalIdent ""

gshows :: D.Data a => (Maybe String, Maybe String) -> a -> SS
gshows var_ni = render `G.extQ` (render_string :: String -> SS)
                       `G.extQ` (render_char :: Char -> SS)
                       `G.extQ` (render_int :: Int -> SS)
                       `G.extQ` (render_integer :: Integer -> SS) where
  render_string =
    monad_render_string
      (\s ->
        let f s = "''" ++ s ++ "''" in
        "(STR " ++ (if all char s then f s
                    else
                      -- term of the form "STR (''a''@''b'')" can not be "efficiently" code generated, in contrast to "STR (CHR ''a''#''b'')"
                      let (s2, s1) = List.span (\c -> char1 c && c `notElem` char0) (reverse s) in
                      (case s1 of [] -> id; _ -> \s -> "(" ++ s ++ ")")
                       $ concat
                        $ foldl (\s c -> render_char0 c : "#" : s)
                                [case s2 of [] -> "[]"
                                            _ -> f (concatMap (\c -> if char c then [c]
                                                                     else case c of '\n' -> "\\<newline>"
                                                                                    _ -> "\\" ++ -- here we are expecting a string of length 3
                                                                                                 render_char0' c)
                                                              (reverse s2))]
                                s1)
                ++ ")")
  render_char0' c = Printf.printf "%03d" (Char.ord c)
  render_char0 c = "CHR " ++ if char c then "''" ++ c : "''"
                             else if c == '\n' then "''\\<newline>''"
                             else render_char0' c -- at least 2 characters are required, the numbering starts as follows : 00, 01, 02, ..., 09, 10, 11, ..., 99, 100, 101, etc...
  render_char = monad_String . render_char0
  render_int i = monad_String $ if i < 0 then "(" ++ show i ++ ")" else show i
  render_integer = render_int
  render t
    | isTuple = commaSlots' '(' "," ')'
    | isListEmpty = monad_String "[]"
    | isList = commaSlots '(' "#" ')'
    | isSingleConst = constructor
    | isNodeInfo && fst var_ni /= Nothing = monad_String (case fst var_ni of Just var_n -> var_n)
    | isIdent && snd var_ni /= Nothing = monad_String (case snd var_ni of Just var_i -> var_i)

    | otherwise = monad_Char '('
                . constructor
                . build " "
                . monad_Char ')'

    where constructor0 = D.showConstr . D.toConstr $ t
          constructor = monad_String constructor0

          build s = foldr (.) id . D.gmapQ ((monad_String s .) . gshows var_ni) $ t
          commaSlots c1 s c2 = monad_Char c1 . monad_Drop (length s) . build s . monad_Char c2
          commaSlots' c1 s c2 = -- this particular arrangement of tuples is following the ordering chosen in Haskabelle
            case D.gmapQ (gshows var_ni) t of x : xs -> foldl (\x1 x2 -> monad_Char c1 . x1 . monad_String s . x2 . monad_Char c2) x xs
          filt s = filter (not . flip elem s) constructor0

          isTuple = all (==',') (filt "()")
          isListEmpty = null (filt "[]")
          isList = constructor0 == "(:)"
          isSingleConst = null (D.gmapQ (\_ -> ()) t)
          isNodeInfo = D.typeOf t == D.typeOf CN.undefNode
          isIdent = D.typeOf t == D.typeOf empty_ident

def0 a b = monad_String ("definition \"" ++ a ++ " = ") . b . monad_String "\""
def a b = "definition \"" ++ a ++ " = " ++ b ++ "\""

intercalate_map f l = "[" ++ List.intercalate ", " (map f l) ++ "]"

gshow val_p show_full prog =
  case
    (let (f_app, opt) = case show_full of
                          Opt_none -> (id, (Nothing, Nothing))
                          Opt_half ->
                            let var_n = "n" in
                            ( def0 var_n (gshows (Nothing, Nothing) CN.undefNode) . monad_String "\n"
                              . monad_String "\n"
                            , (Just var_n, Nothing))
                          Opt_max ->
                            let var_n = "n"
                                var_i = "i" in
                            ( def0 var_n (gshows (Nothing, Nothing) CN.undefNode) . monad_String "\n"
                              . def0 var_i (gshows (Just var_n, Nothing) empty_ident) . monad_String "\n"
                              . monad_String "\n"
                            , (Just var_n, Just var_i)) in
     f_app
     . if show_decl then
         let var_decl n = "decl" ++ show n in
         case prog of
           (C.CTranslUnit l pos, (comment, lines)) ->
             let length_l = length l - 1
                 show_pair f1 f2 = monad_String "(" . f1 . monad_String ", " . f2 . monad_String ")" in
             (\x -> fst $ foldr (\x (acc, n) -> ( def0 (var_decl n) (gshows opt x) . monad_String "\n\n" $ acc
                                                , n - 1))
                                (x, length_l)
                                l)
             . def0 val_p (show_pair (monad_String ((D.showConstr . D.toConstr $ C.CTranslUnit l pos)
                                                    ++ " " ++ intercalate_map var_decl [0 .. length_l] ++ " ")
                                      . gshows opt pos)
                                     (show_pair (gshows opt comment)
                                                (gshows opt lines)))
       else
         def0 val_p (gshows opt prog))
    $ ("", (Map.empty, 0))
  of (acc, (map1, _)) ->
      "\n"
      ++ concatMap (\(s1, s2) -> def s1 s2 ++ "\n") (Map.elems map1)
      ++ "\n"
      ++ acc
 where
  show_decl = True

export_hol :: Optimization -> String -> IO ()
export_hol =
  let val_p = "p" in
  export "isabelle"
         char_ident
         id
         id
         (\_ -> gshow val_p)
         (\val_prog l_fic_ident -> def val_prog (intercalate_map (\s -> "(STR ''" ++ s ++ "'', " ++ s ++ "." ++ val_p ++ ")") l_fic_ident))
