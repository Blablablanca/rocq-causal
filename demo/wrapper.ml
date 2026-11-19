(* Thin marshalling layer: JS values in, JS values out, with the extracted
   Rocq functions in between.  No semantics lives here -- if you find
   yourself about to write a rule about how an operation behaves, it belongs
   in Experiment/Demo.v instead. *)
open Js_of_ocaml

type any = Js.Unsafe.any

let get (o : any) (k : string) : any = Js.Unsafe.get o (Js.string k)
let arr (x : any) : any array = Js.to_array (Js.Unsafe.coerce x)
let num (x : any) : int = int_of_float (Js.float_of_number (Js.Unsafe.coerce x))
let str (x : any) : string = Js.to_string (Js.Unsafe.coerce x)
let ints (x : any) : int list = Array.to_list (Array.map num (arr x))
let pair (x : any) : int * int = let a = arr x in (num a.(0), num a.(1))

(* ---- JS -> Rocq ---- *)

let to_edges (x : any) : Demo_core.edges =
  Array.to_list (Array.map pair (arr x))

let to_assign (x : any) : int Demo_core.assignments =
  Array.to_list (Array.map pair (arr x))

let to_frow (x : any) : Demo_core.frow =
  ((num (get x "u"), ints (get x "parents")), num (get x "out"))

let to_ftable (x : any) : Demo_core.ftable =
  { Demo_core.ft_rows = Array.to_list (Array.map to_frow (arr (get x "rows")));
    Demo_core.ft_dflt = num (get x "dflt") }

let to_tables (x : any) : Demo_core.ftable Demo_core.assignments =
  Array.to_list
    (Array.map (fun e -> (num (get e "node"), to_ftable e)) (arr x))

let to_op (x : any) : Demo_core.operation =
  let n = num (get x "node") in
  match str (get x "kind") with
  | "intervene" -> Demo_core.Intervene (n, num (get x "value"))
  | "randomize" -> Demo_core.Randomize n
  | "measure"   -> Demo_core.Measure n
  | k           -> failwith ("unknown operation kind: " ^ k)

(* ---- Rocq -> JS ---- *)

let jnull : any = Js.Unsafe.inject Js.null
let jarr (l : any list) : any = Js.Unsafe.inject (Js.array (Array.of_list l))
let jint (n : int) : any = Js.Unsafe.inject n
let jbool (b : bool) : any = Js.Unsafe.inject (Js.bool b)

let of_pair ((n, v) : int * int) : any = jarr [ jint n; jint v ]
let of_assign (a : int Demo_core.assignments) : any =
  jarr (List.map of_pair a)

let of_op (op : Demo_core.operation) : any =
  let o k n v =
    Js.Unsafe.obj
      [| ("kind", Js.Unsafe.inject (Js.string k)); ("node", jint n);
         ("value", v) |]
  in
  match op with
  | Demo_core.Intervene (n, v) -> o "intervene" n (jint v)
  | Demo_core.Randomize n      -> o "randomize" n jnull
  | Demo_core.Measure n        -> o "measure" n jnull

let of_step (v : Demo_core.nodes) (e : Demo_core.edges)
    (unmeas : Demo_core.nodes) (s : Demo_core.step) : any =
  let op, runnable =
    match s.Demo_core.sp_op with
    | None    -> (jnull, true)
    | Some op -> (of_op op, Demo_core.demo_op_runnable v e unmeas op)
  in
  let (dv, de) = s.Demo_core.sp_dag in
  let dag =
    Js.Unsafe.obj
      [| ("V", jarr (List.map jint dv));
         ("E", jarr (List.map (fun (a, b) -> jarr [ jint a; jint b ]) de)) |]
  in
  Js.Unsafe.obj
    [| ("op", op); ("dag", dag); ("log", of_assign s.Demo_core.sp_log);
       ("values", of_assign s.Demo_core.sp_values);
       ("runnable", jbool runnable) |]

(* ---- entry point ---- *)

let run (input : any) : any =
  let v      = ints (get input "V") in
  let e      = to_edges (get input "E") in
  let tables = to_tables (get input "tables") in
  let dflt   = to_ftable (get input "dflt") in
  let u      = to_assign (get input "U") in
  let ops    = Array.to_list (Array.map to_op (arr (get input "ops"))) in
  let unmeas = ints (get input "unmeasurable") in
  let steps  = Demo_core.run_demo v e tables dflt u unmeas ops in
  let topo =
    match Demo_core.demo_topo v e with
    | None    -> jnull
    | Some ts -> jarr (List.map jint ts)
  in
  Js.Unsafe.obj
    [| ("wf", jbool (Demo_core.demo_wf v e));
       ("acyclic", jbool (Demo_core.demo_acyclic v e));
       ("topo", topo);
       ("steps", jarr (List.map (of_step v e unmeas) steps)) |]

let parents (input : any) : any =
  let v = ints (get input "V") in
  let e = to_edges (get input "E") in
  jarr
    (List.map
       (fun n -> jarr [ jint n; jarr (List.map jint (Demo_core.demo_parents v e n)) ])
       v)

(* back-door check against an arbitrary graph, so the page can ask it of the
   graph the protocol has reached rather than only the one that was drawn *)
let backdoor (input : any) : any =
  let v  = ints (get input "V") in
  let e  = to_edges (get input "E") in
  let xs = ints (get input "X") in
  let r  = num (get input "R") in
  let z  = ints (get input "Z") in
  jarr
    (List.map
       (fun t -> jarr [ jint t; jbool (Demo_core.demo_backdoor v e t r z) ])
       xs)

let backdoor_each (input : any) : any =
  let v  = ints (get input "V") in
  let e  = to_edges (get input "E") in
  let xs = ints (get input "X") in
  let r  = num (get input "R") in
  let z  = ints (get input "Z") in
  jbool (Demo_core.demo_backdoor_each v e xs r z)

let backdoor_set (input : any) : any =
  let v  = ints (get input "V") in
  let e  = to_edges (get input "E") in
  let xs = ints (get input "X") in
  let r  = num (get input "R") in
  let z  = ints (get input "Z") in
  jbool (Demo_core.demo_backdoor_set v e xs r z)

let backdoor_gen (input : any) : any =
  let v  = ints (get input "V") in
  let e  = to_edges (get input "E") in
  let xs = ints (get input "X") in
  let r  = num (get input "R") in
  let z  = ints (get input "Z") in
  jbool (Demo_core.demo_backdoor_gen v e xs r z)

let () =
  Js.Unsafe.set Js.Unsafe.global (Js.string "RocqDemo")
    (Js.Unsafe.obj
       [| ("run", Js.Unsafe.inject (Js.wrap_callback run));
          ("parents", Js.Unsafe.inject (Js.wrap_callback parents));
          ("backdoor", Js.Unsafe.inject (Js.wrap_callback backdoor));
          ("backdoorEach", Js.Unsafe.inject (Js.wrap_callback backdoor_each));
          ("backdoorSet", Js.Unsafe.inject (Js.wrap_callback backdoor_set));
          ("backdoorGen", Js.Unsafe.inject (Js.wrap_callback backdoor_gen)) |])
