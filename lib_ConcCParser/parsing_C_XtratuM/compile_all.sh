#!/bin/bash

 ###############################################################################
 # Copyright (c) 2016-2017 Nanyang Technological University, Singapore
 #
 # All rights reserved.
 #
 # Redistribution and use in source and binary forms, with or without
 # modification, are permitted provided that the following conditions are
 # met:
 #
 #     * Redistributions of source code must retain the above copyright
 #       notice, this list of conditions and the following disclaimer.
 #
 #     * Redistributions in binary form must reproduce the above
 #       copyright notice, this list of conditions and the following
 #       disclaimer in the documentation and/or other materials provided
 #       with the distribution.
 #
 #     * Neither the name of the copyright holders nor the names of its
 #       contributors may be used to endorse or promote products derived
 #       from this software without specific prior written permission.
 #
 # THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
 # "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
 # LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
 # A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
 # OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
 # SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
 # LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
 # DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
 # THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
 # (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
 # OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 ###############################################################################

set -e

dir=xm-src_v3.7.3
dir_out=xm-src_v3.7.3_all

### creation of $dir

cp -a "../../../../related_work/XtratuM Leon3/$dir" .
patch -p0 < $dir.patch
cd $dir

### generation of xm.thy from $dir

make menuconfig SHELL="/bin/bash -x" 2> ../log_menuconfig # fixme: after launching this command, find a way to send the following sequence of commands: "ENTER, RIGHT_ARROW, ENTER, ENTER" (sequence to be consecutively done 3 times)
find . -name '*.o' | sort > ../log_menuconfig_list_obj
make SHELL="/bin/bash -x" 2>../log_default
find . -name '*.o' | sort > ../log_default_list_obj
mkdir -p ../$dir_out
cp --parents $(find . -name '*SECURIFY*') ../$dir_out
cd ..
./filter.sh
cd -
cat ../log_default_simp_SECURIFY | sed 's/-o/\n/' | grep -v '^+' | cut -d ' ' -f 2 | while read i ; do readlink -f "$i" ; done | cut -d '/' -f 7- | awk ' !x[$0]++' > ../log_default_simp_result
mv log ../log_default_simp_result_script
cd ..
echo -e '#!/bin/bash\nset -x\nset -e\n\n' > log_default_simp_result_script_simp
cat log_default_simp_result_script | ./process_compile.sh >> log_default_simp_result_script_simp
cd -
../make_thy.sh
