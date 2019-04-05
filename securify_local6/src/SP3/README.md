# README #


### What is this repository for? ###

* Quick summary
Models, tools, and proofs for the formal verification of: a partitioning/separation hypervisor abstract specification, XtratuM hypervisor for LEON3, SPARC V8 ISA semantic models.


### How do I get set up? ###

* Summary of set up
ROOTS file in the main contains the target session to be built in Isabelle/HOL.
To build a target from the root directory, call:

isabelle build -d. -b TARGET

For example:
isabelle build -j 36 -v -d . -b -c ArincMultiCoreServices-dirty ConCSimpl-all-dirty Simpl-all Actions-dirty Hoare_Parallel1 Hoare_Parallel2 parallel Auto_sep_record ConCSimpl_CTranslationNICTA EmbSimpl_CTranslationNICTA sep_algebra ConCSimpl_CParser EmbSimpl_CParser Convert-dirty ParES-dirty pi-Core README Separata SPARCv8 TSO Toplevel_Noninterference XK30-dirty XK32 XK40 XK45 XK67 XK68-dirty XK70 XK80 XK90-dirty

* Configuration
* Dependencies
