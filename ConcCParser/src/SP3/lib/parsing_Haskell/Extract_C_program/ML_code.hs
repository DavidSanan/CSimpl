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

module Extract_C_program.ML_code where

import Extract_C_program
import qualified Extract_C_program.SML as SML

import qualified Data.Char as Char
import qualified Data.Data as D
import qualified Data.Generics.Aliases as G
import qualified Data.List as List
import qualified Data.Map as Map
import qualified Language.C.Data.Node as CN
import qualified Text.Printf as Printf

--------------------------------------------------------------------------------
-- export to ML files using @{code}

char_ident c =    c >= '0' && c <= '9'
               || c >= 'a' && c <= 'z'
               || c >= 'A' && c <= 'Z'

type SS' = ( String -- final result
           , Map.Map String String -- variable name -> escaped ML form '@{code ...}'
           , ( Map.Map String (String, String) -- base string type -> (variable name, escaped ML form)
             , Int) -- counter for creating a new fresh variable name
           )
type SS = SS' -> SS'

monad_String s (acc, map1, map2) = (showString s acc, map1, map2)
monad_Char c (acc, map1, map2) = (showChar c acc, map1, map2)
monad_Drop i (acc, map1, map2) = (drop i acc, map1, map2)

gshows :: D.Data a => Maybe String -> a -> SS
gshows var_n = render `G.extQ` (render_bool :: Bool -> SS)
                      `G.extQ` (render_string :: String -> SS)
                      `G.extQ` (render_char :: Char -> SS)
                      `G.extQ` (render_int :: Int -> SS)
                      `G.extQ` (render_integer :: Integer -> SS) where
  render_bool i = monad_String $ if i then "true" else "false"
  render_string0 s = if all SML.char s then show s
                     else "\"" ++ concatMap (\c -> if SML.char c && c /= '"' then [c]
                                                   else Printf.printf "\\%03d" (Char.ord c)) s ++ "\""
  render_string s (acc, map1, (map2, i)) = case monad_render_string render_string0 s (acc, (map2, i)) of (acc, m2) -> (acc, map1, m2)
  render_char c = monad_Char '#' . monad_String (render_string0 [c])
  render_int i = if i < 0 then monad_String ("(~" ++ show (-i)) . monad_Char ')' else monad_String $ show i
  render_integer = render_int
  render t
    | isTuple = commaSlots' '(' "," ')'
    | isListEmpty = monad_String "[]"
    | isList = commaSlots '(' "::" ')'
    | isSingleConst = constructor
    | isNodeInfo && var_n /= Nothing = monad_String (case var_n of Just var_n -> var_n)

    | otherwise = constructor
                . commaSlots '(' "," ')'

    where f_code s = theory_main ++ "." ++ s
          constructor0 = D.showConstr . D.toConstr $ t
          constructor (acc, map1, map2) = (showString constructor0 acc, Map.insert constructor0 ("@{code " ++ f_code constructor0 ++ "}") map1, map2)

          build s = foldr (.) id . D.gmapQ ((monad_String s .) . gshows var_n) $ t
          commaSlots c1 s c2 = monad_Char c1 . monad_Drop (length s) . build s . monad_Char c2
          commaSlots' c1 s c2 = -- this particular arrangement of tuples is following the ordering chosen in Haskabelle
            case D.gmapQ (gshows var_n) t of x : xs -> foldl (\x1 x2 -> monad_Char c1 . x1 . monad_String s . x2 . monad_Char c2) x xs
          filt s = filter (not . flip elem s) constructor0
          filt_par = filt "()"

          isTuple = all (==',') (filt "()")
          isListEmpty = null (filt "[]")
          isList = constructor0 == "(:)"
          isSingleConst = null (D.gmapQ (\_ -> ()) t)
          isNodeInfo = D.typeOf t == D.typeOf CN.undefNode

gshow show_full f fic'' =
  case
    let empty s = (s, Map.empty, (Map.empty, 0)) in
    case show_full of
      Opt_none ->
        gshows Nothing f (empty "")
      Opt_max ->
        let var_n = "n" in
        monad_String ("let val " ++ var_n ++ " = ")
        . gshows Nothing CN.undefNode
        . monad_String " in "
        . gshows (Just var_n) f
        $ empty " end"
  of (acc, map1, (map2, _)) ->
      let val = concatMap (\(s1, s2) -> " val " ++ s1 ++ " = " ++ s2 ++ "\n") in
      "local\n"
      ++ val (Map.assocs map1)
      ++ val (Map.elems map2)
      ++ "in\n"
      ++ val [(fic'', acc)]
      ++ "end"

export_MLcode :: Optimization -> String -> IO ()
export_MLcode =
  let ml s = "ML \\<open>" ++ s ++ "\\<close>" in
  export "MLcode"
         char_ident
         ((:) "~~/src/HOL/Library/Code_Char")
         id
         (\fic'' show_full f -> ml $ gshow show_full f fic'')
         (\val_prog l_fic_ident -> ml ("val " ++ val_prog ++ " = [] (*[" ++ List.intercalate ", " l_fic_ident ++ "]*)"))
