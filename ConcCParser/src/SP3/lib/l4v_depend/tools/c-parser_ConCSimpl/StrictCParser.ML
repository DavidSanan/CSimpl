(*
 * Copyright 2014, NICTA
 *
 * This software may be distributed and modified according to the terms of
 * the BSD 2-Clause license. Note that NO WARRANTY is provided.
 * See "LICENSE_BSD2.txt" for details.
 *
 * @TAG(NICTA_BSD)
 *)

structure StrictCParser =
struct

structure StrictCLrVals = StrictCLrValsFun(structure Token = LrParser.Token)

structure StrictCLex = StrictCLexFun(structure Tokens = StrictCLrVals.Tokens);

structure StrictCParser =
  JoinWithArg(structure LrParser = LrParser
              structure ParserData = StrictCLrVals.ParserData
              structure Lex = StrictCLex)

fun invoke lookahead pi lexstream = let
  fun print_error (s,lpos,rpos) = Feedback.errorStr'(lpos,rpos,s)
in
  (#1 (StrictCParser.parse(lookahead,lexstream,print_error,pi)), !Feedback.numErrors)
end

val last_parsed = Synchronized.var "last parsed" ("", [])

fun parse maybe_c11 docpp0 error_lookahead (includes : string list) fname thy =
  let
    fun docpp enable_c11 files f =
      let val cpped_fname = docpp0 enable_c11 files
          val res = f cpped_fname
          val _ = if cpped_fname <> fname then
                    OS.FileSys.remove cpped_fname
                  else ()
      in res end
  
    fun open_close f fic =
      let val istream = TextIO.openIn fic
          val res = f istream
          val _ = TextIO.closeIn istream
      in res end
  
    fun parse_without_c11 () = 
      docpp false {includes=includes,filename=fname}
        (open_close (fn istream =>
          let
            val _ = Feedback.numErrors := 0 (* FIXME - global reference *)
            val lexarg = StrictCLex.UserDeclarations.new_state fname
            val lexer = StrictCParser.makeLexer (fn _ => inputLine istream) lexarg
            val pos = #source lexarg
          in invoke error_lookahead pos lexer end))
      |>> (fn v => Synchronized.change_result last_parsed (K (v, (fname, v))))
  
    fun parse_with_c11 () =
      docpp true {includes=includes,filename=fname}
        (fn cpped_fname => thy
          |> C11.parse (Path.explode fname) (Path.explode cpped_fname))
      |> IsarPreInstall.of_c_ast
      |> curry swap 0
  in
    case maybe_c11 of
      SOME true => 
        let val (res1, err1) = parse_without_c11 ()
            val (res2, err2) = parse_with_c11 ()
            val rm = StmtDecl.rm_region_ext_decl_list
            val r1 = rm res1
            val r2 = rm res2
            fun upper s = map Char.toUpper (String.explode s)
        in if #2 (fold2 (fn r1 => fn r2 => fn (n, b) => 
                          (n + 1,
                           if ((upper o @{make_string}) r1) = ((upper o @{make_string}) r2) then b
                           else let val _ = Output.information ("Differing at " ^ Int.toString n)
                                in false end))
                        r1 r2 (0, true))
           then (res1, err1 + err2)
           else error "Parsed values are not similar." end
    | SOME false => parse_without_c11 ()
    | _ => parse_with_c11 ()
  end


end;
