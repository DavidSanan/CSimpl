theory Auto_sep_record
imports Main Nat_Transfer Lifting "sep_algebra/Separation_Algebra_Base"
"../../l4v_without_imports/lib/sep_algebra/Sep_Heap_Instance" "../../l4v_without_imports/lib/Lib"
"../tools/c-parser_EmbSimpl/CProof"

keywords "sep_record" :: thy_decl

begin
ML_file "../../l4v_without_imports/tools/autocorres/mkterm_antiquote.ML"
ML_file "../../l4v_without_imports/tools/autocorres/utils.ML"
ML_file "auto_sep_record.ML"


ML{*
*}
record h =
  a::"nat option"
  b::"nat option"

sep_record "h"

record ('a::sep_algebra) d = uno :: "'a"
record ('a::sep_algebra,'c::sep_algebra) d1 = "'a d" + 
                              tres::"(nat \<Rightarrow> ('c option))"
                              tres'::"(nat \<Rightarrow> ('c option))"



sep_record "d1"  "nat option" "nat option" end
thm sep_disj_d1_ext_def   
            
end