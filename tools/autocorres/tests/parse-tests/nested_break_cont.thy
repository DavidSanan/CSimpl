theory nested_break_cont
imports "AutoCorres.AutoCorres"
begin

external_file "nested_break_cont.c"

install_C_file "nested_break_cont.c"

autocorres "nested_break_cont.c"

end
