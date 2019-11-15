theory signed_ptr_ptr
imports "AutoCorres.AutoCorres"
begin

external_file "signed_ptr_ptr.c"

install_C_file "signed_ptr_ptr.c"

autocorres "signed_ptr_ptr.c"

end
