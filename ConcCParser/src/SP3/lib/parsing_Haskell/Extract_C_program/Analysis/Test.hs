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

module Extract_C_program.Analysis.Test where

import Control.Monad
import Extract_C_program

import qualified Data.Data as D
import qualified Data.Generics.Aliases as G
import qualified Data.List.Unique as U

--------------------------------------------------------------------------------
-- display the unique list of all constructors used in the given set of C files

type SS' = [Either String String]
type SS = SS' -> SS'

gshows :: D.Data a => a -> SS
gshows = render `G.extQ` (render_bool :: Bool -> SS)
                `G.extQ` (render_string :: String -> SS)
                `G.extQ` (render_char :: Char -> SS)
                `G.extQ` (render_int :: Int -> SS)
                `G.extQ` (render_integer :: Integer -> SS) where
  render_bool _ = id
  render_string _ = id
  render_char _ = id
  render_int _ = id
  render_integer _ = id
  render t
    | isTuple = commaSlots '(' ')'
    | isListEmpty = sString "[]"
    | isList = commaSlots '[' ']'
    | isSingleConst = constructor

    | otherwise = sChar '('
                . constructor
                . build ' '
                . sChar ')'

    where constructor0 = D.showConstr . D.toConstr $ t
          constructor = (\s -> (:) (Right s)) $ constructor0

          sString s = (:) (Left s)
          sChar c = (:) (Left [c])
          build c = foldr (.) id . D.gmapQ ((sChar c .) . gshows) $ t
          commaSlots c1 c2 = sChar c1 . drop 1 . build ',' . sChar c2
          filt s = filter (not . flip elem s) constructor0

          isTuple = all (==',') (filt "()")
          isListEmpty = null (filt "[]")
          isList = constructor0 == "(:)"
          isSingleConst = null (D.gmapQ (\_ -> ()) t)

export_test :: Optimization -> String -> IO ()
export_test _ fic = do
  cts <- readFile fic
  l_fic <-
    foldM (\acc fic -> do
             putStrLn fic
             f <- parseCFilePre Nothing fic
             return $ (U.sortUniq $ concatMap (\x -> case x of Left _ -> []; Right x -> [x]) (gshows f []))
                      : acc)
          []
          (lines cts)
  putStrLn $ show (U.sortUniq $ concat l_fic)
