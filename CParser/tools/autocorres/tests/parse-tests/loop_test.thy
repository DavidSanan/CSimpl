theory loop_test
imports "AutoCorres.AutoCorres"
begin

external_file "loop_test.c"

install_C_file "loop_test.c"

autocorres "loop_test.c"

end
