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

# home=$(pwd)/xm-src_v3.7.3
home=/home/david/Desktop/_/xm-src_v3.7.3

cat /dev/stdin \
    | sed -e 's|-D__XM_INCFLD(_fld)=<xm_inc/_fld> ||' \
          -e 's|-D__XM_INCFLD(_fld)=<_fld> ||' \
          -e 's|-DCURSES_LOC=<ncurses.h> ||' \
          -e 's|-I'$home'/user/libxm/include ||' \
          -e 's|-I'$home'/core/include ||' \
          -e 's|-I'$home'/user/xal/include ||' \
          -e 's|-I'$home'/user/xal/sparcv8 ||' \
          -e 's|-I'$home'/user/bootloaders/rsw/include ||' \
          -e 's|-I../../user/libxm/include ||' \
          -e 's|-I/usr/include/libxml2 ||' \
          -e 's|-I./ ||' \
          -e 's|-I. ||' \
          -e 's|--include xm_inc/config.h ||' \
          -e 's|--include xm_inc/arch/arch_types.h ||' \
          -e 's|--include config.h ||' \
          -e 's|--include sparcv8/arch_types.h ||' \
    | cat
