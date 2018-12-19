theory struct_init
imports "AutoCorres.AutoCorres"
begin

external_file "struct_init.c"

install_C_file "struct_init.c"

autocorres "struct_init.c"

end
