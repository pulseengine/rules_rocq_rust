(* The audit must load a module that needs an OCaml plugin (here Hammer's
   tactics; the same holds for anything that imports RocqOfRust). *)

From Hammer Require Import Tactics.

Theorem and_swap : forall P Q : Prop, P /\ Q -> Q /\ P.
Proof. sfirstorder. Qed.
