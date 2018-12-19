theory read_global_array
imports "AutoCorres.AutoCorres"
begin

external_file "read_global_array.c"

install_C_file "read_global_array.c"

autocorres "read_global_array.c"

end
