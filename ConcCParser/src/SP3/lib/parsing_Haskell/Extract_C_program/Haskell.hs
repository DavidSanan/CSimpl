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

module Extract_C_program.Haskell where

import qualified Data.Data as D
import qualified Data.Generics.Aliases as G
import qualified Language.C.Data.Ident as CI
import qualified Language.C.Data.Node as CN

--------------------------------------------------------------------------------
-- export to Haskell

empty_ident = CI.internalIdent ""

type SS' = String
type SS = SS' -> SS'

gshows :: D.Data a => (Maybe String, Maybe String) -> a -> SS
gshows var_ni = render `G.extQ` (shows :: String -> SS) where
  render t
    | isTuple = commaSlots' '(' "," ')'
    | isListEmpty = showString "[]"
    | isList = commaSlots '(' ":" ')'
    | isSingleConst = constructor
    | isNodeInfo && fst var_ni /= Nothing = showString (case fst var_ni of Just var_n -> var_n)
    | isIdent && snd var_ni /= Nothing = showString (case snd var_ni of Just var_i -> var_i)

    | otherwise = showChar '('
                . constructor
                . build " "
                . showChar ')'

    where constructor = showString . D.showConstr . D.toConstr $ t

          build s = foldr (.) id . D.gmapQ ((showString s .) . gshows var_ni) $ t
          commaSlots c1 s c2 = showChar c1 . drop (length s) . build s . showChar c2
          commaSlots' c1 s c2 = -- this particular arrangement of tuples is following the ordering chosen in Haskabelle
            case D.gmapQ (gshows var_ni) t of x : xs -> foldl (\x1 x2 -> showChar c1 . x1 . showString s . x2 . showChar c2) x xs
          filt s = filter (not . flip elem s) (constructor "")

          isTuple = all (==',') (filt "()")
          isListEmpty = null (filt "[]")
          isList = constructor "" == "(:)"
          isSingleConst = null (D.gmapQ (\_ -> ()) t)
          isNodeInfo = D.typeOf t == D.typeOf CN.undefNode
          isIdent = D.typeOf t == D.typeOf empty_ident
