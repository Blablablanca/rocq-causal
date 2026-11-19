(* Extraction driver.  Deliberately NOT in _CoqProject: it writes files as a
   side effect, so it is run on demand by demo/build.sh, not by `make`. *)
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt.
From Experiment Require Import Demo.

Extraction "demo_core.ml"
  run_demo
  demo_wf
  demo_acyclic
  demo_parents
  demo_topo
  demo_op_runnable
  demo_backdoor
  demo_backdoor_each
  demo_backdoor_set
  demo_backdoor_gen.
