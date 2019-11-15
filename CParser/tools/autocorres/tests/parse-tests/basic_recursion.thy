theory basic_recursion
imports "AutoCorres.AutoCorres"
begin

external_file "basic_recursion.c"

install_C_file "basic_recursion.c"

autocorres "basic_recursion.c"

end
