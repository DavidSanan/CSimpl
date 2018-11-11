theory Auto_sep_record
imports Main Nat_Transfer Lifting "sep_algebra/Separation_Algebra_Base"
"../../l4v_without_imports/lib/sep_algebra/Sep_Heap_Instance" "../../l4v_without_imports/lib/Lib"
"../tools/c-parser_EmbSimpl/CProof"

keywords "sep_record" :: thy_decl

begin
ML_file "../../l4v_without_imports/tools/autocorres/mkterm_antiquote.ML"
ML_file "../../l4v_without_imports/tools/autocorres/utils.ML"
ML_file "auto_sep_record.ML"
            
end