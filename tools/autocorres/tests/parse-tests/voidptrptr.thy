theory voidptrptr
imports "AutoCorres.AutoCorres"
begin

external_file "voidptrptr.c"

install_C_file "voidptrptr.c"

autocorres "voidptrptr.c"

end
