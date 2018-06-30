# README #


### What is this repository for? ###

* Quick summary
Models, tools, and proofs for the formal verification of: a partitioning/separation hypervisor abstract specification, XtratuM hypervisor for LEON3, SPARC V8 ISA semantic models.


### How do I get set up? ###

* Summary of set up
ROOTS file in the main contains the target session to be built in Isabelle/HOL:

Possible targets up to now:
MultiCoreModel
SparcModel

To build a target, from the root directory call:

isabelle build -d. -b TARGET 

* Configuration
* Dependencies
