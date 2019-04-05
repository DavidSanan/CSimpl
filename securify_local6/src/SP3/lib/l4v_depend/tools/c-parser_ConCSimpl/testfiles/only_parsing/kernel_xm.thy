(******************************************************************************
 * Copyright (c) 2016-2017 Nanyang Technological University, Singapore
 * 
 * All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are
 * met:
 *
 *     * Redistributions of source code must retain the above copyright
 *       notice, this list of conditions and the following disclaimer.
 *
 *     * Redistributions in binary form must reproduce the above
 *       copyright notice, this list of conditions and the following
 *       disclaimer in the documentation and/or other materials provided
 *       with the distribution.
 *
 *     * Neither the name of the copyright holders nor the names of its
 *       contributors may be used to endorse or promote products derived
 *       from this software without specific prior written permission.
 *
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
 * "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
 * LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
 * A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
 * OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
 * SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
 * LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
 * DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
 * THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
 * (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
 * OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 ******************************************************************************)

theory kernel_xm
imports "../../CTranslation"
begin

(*declare [[ML_print_depth = 200]]*)

install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/comm.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/hypercalls.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/init.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/objdesc.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/trace.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/hm.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/hypervisor.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/lazy.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/status.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/sparcv8/hypercalls.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/sparcv8/init.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/xef.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/lzss.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/md5.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/container.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/md5.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/lzss.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/libxm/common/xef.host.SECURIFY_preprocessed"
(*install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/ldr/boot.SECURIFY_preprocessed_asm"*)
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/ldr/ldr.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/ldr/stdc.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xef/xmeformat.host.SECURIFY_preprocessed"
(*install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/entry.SECURIFY_preprocessed_asm"*)
(*install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/head.SECURIFY_preprocessed_asm"*)
(*install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/start.SECURIFY_preprocessed_asm"*)
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/hypercalls.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/irqs.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/kthread.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/leon_pic.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/leon_timers.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/panic.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/processor.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/setup.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/physmm.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sparcv8/vmmap.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/mmu/setup.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/mmu/kthread.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/mmu/physmm.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/mmu/virtmm.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/mmu/hypercalls.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/mmu/vmmap.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/irqs.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/ktimer.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/objdir.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/rsvmem.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/setup.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/hypercalls.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/kthread.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/panic.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/kernel/sched.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/klibc/stdio.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/klibc/stdlib.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/klibc/string.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/klibc/sparcv8/string.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/objects/console.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/objects/hm.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/objects/trace.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/objects/commports.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/objects/mem.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/objects/status.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/drivers/kdevice.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/drivers/leon_uart.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/drivers/memblock.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/build_info.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/core/ldr.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmpack/xmpack.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmpack/xmlcheck.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/main.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/process_xml.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/xmc.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/cgen.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/hm.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/conv.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/checks.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/xmcbuild.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/sparcv8.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/rsvmem.host.SECURIFY_preprocessed"
(*install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/sxsd.host.SECURIFY_preprocessed_asm"*)
(*install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/exsd.host.SECURIFY_preprocessed_asm"*)
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/tools/xmcparser/tmp.host.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/xal/common/irqs.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/xal/common/hdr.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/xal/common/smp.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/xal/common/std_c.SECURIFY_preprocessed"
(*install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/xal/sparcv8/boot.SECURIFY_preprocessed_asm"*)
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/bootloaders/rsw/common/rsw.SECURIFY_preprocessed"
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/bootloaders/rsw/common/stdc.SECURIFY_preprocessed"
(*install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/bootloaders/rsw/sparcv8/boot.SECURIFY_preprocessed_asm"*)
install_C_file' parse_then_stop "../../../../../parsing_Haskell/output/c_files/user/bootloaders/rsw/sparcv8/serial.SECURIFY_preprocessed"

end
