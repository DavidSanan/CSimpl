theory write_to_global_array
imports "AutoCorres.AutoCorres"
begin

external_file "write_to_global_array.c"

install_C_file "write_to_global_array.c"

autocorres "write_to_global_array.c"

end
