theory simple
imports "AutoCorres.AutoCorres"
begin

external_file "simple.c"

install_C_file "simple.c"

autocorres "simple.c"

end
