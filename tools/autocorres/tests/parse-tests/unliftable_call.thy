theory unliftable_call
imports "AutoCorres.AutoCorres"
begin

external_file "unliftable_call.c"

install_C_file "unliftable_call.c"

autocorres "unliftable_call.c"

end
