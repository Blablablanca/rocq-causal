#!/bin/sh
# Regenerate demo.js from the Rocq development.  Run this after changing
# Experiment/Demo.v or anything it depends on, so the page cannot drift from
# the code it is supposed to be showing.
set -e
cd "$(dirname "$0")"
ROOT=$(cd .. && pwd)
eval "$(opam env)"

echo "1/3 extracting from Rocq"
rocq c \
  -R "$ROOT/dsep-core/DAGs" DAGs \
  -R "$ROOT/dsep-core/CausalDiagrams" CausalDiagrams \
  -R "$ROOT/dsep-core/Semantics" Semantics \
  -R "$ROOT/dsep-core/Utils" Utils \
  -R "$ROOT/Experiment" Experiment \
  extract.v

echo "2/3 compiling OCaml"
ocamlfind ocamlc -package js_of_ocaml -linkpkg -w -a \
  demo_core.mli demo_core.ml wrapper.ml -o demo.byte

echo "3/3 compiling to JavaScript"
js_of_ocaml demo.byte -o demo.js

echo "done: $(wc -c < demo.js) bytes in demo.js"
