theory bodyless_function
imports "AutoCorres.AutoCorres"
begin

external_file "bodyless_function.c"

install_C_file "bodyless_function.c"

autocorres "bodyless_function.c"

end
