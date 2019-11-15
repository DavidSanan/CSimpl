theory heap_lift_array
imports "AutoCorres.AutoCorres"
begin

external_file "heap_lift_array.c"

install_C_file "heap_lift_array.c"

autocorres "heap_lift_array.c"

end
