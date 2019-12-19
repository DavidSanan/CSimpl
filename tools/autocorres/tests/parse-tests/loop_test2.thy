theory loop_test2
imports "AutoCorres.AutoCorres"
begin

external_file "loop_test2.c"

install_C_file "loop_test2.c"

autocorres "loop_test2.c"

end
