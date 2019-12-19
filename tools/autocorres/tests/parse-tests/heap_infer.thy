theory heap_infer
imports "AutoCorres.AutoCorres"
begin

external_file "heap_infer.c"

install_C_file "heap_infer.c"

autocorres "heap_infer.c"

end
