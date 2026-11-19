# Protocol runner

An interface for watching a protocol run, so the development can be inspected
without reading Rocq.

Open `index.html` in a browser. Draw a graph, give each node a mechanism,
build a protocol, step through it.

## Why it can be trusted

The page does not implement the semantics. `build.sh` extracts the real
runner out of the development and compiles it to JavaScript:

    Experiment/Demo.v  --rocq extraction-->  demo_core.ml
                       --ocaml + js_of_ocaml-->  demo.js

Every value shown comes from `eval`, every log and every cut edge from
`apply_op_total`, every `wf`/`acyclic`/topological-order flag from
`G_well_formed`, `contains_cycle` and `topological_sort`. The parent order in
a mechanism table is read back from `find_parents` rather than assumed by the
page.

A surgery rewrites the graph and the mechanism family together: `unit_state`
carries `cur_graph`, and `Intervene`/`Randomize` apply `cut_aug` alongside the
mechanism rewrite. The page draws an edge the state has dropped as dashed, so
stepping a protocol shows **G and F changing at once**. `Measure` changes
neither, and is the only operation whose result depends on when it runs.

The page's only original logic is (1) marshalling JS values to and from the
extracted types, in `wrapper.ml`, and (2) *enumerating* mechanism table rows
from a preset such as "(u + sum of parents) mod d". The rows are data; what a
row means is decided by `lookup_frow` in `Experiment/Demo.v`.

If you distrust a number, the **Check it yourself** panel prints the exact
`Compute` call that produced it. Paste it into a file and run it.

## Rebuilding

Run `./build.sh` after editing `Experiment/Demo.v` or anything under it.
Nothing regenerates automatically, so a stale `demo.js` is the one way the
page can lie to you.

Needs `js_of_ocaml` in the active opam switch.

## What it does not do

Only the per-unit runner is extractable. `Prob.v` and `TypedExp.v` work over
an abstract real closed field with classical axioms and do not compute, so
this shows **single runs on one exogenous draw**, never a distribution. To
see a law you still need the theorems.
