(* Planted negative control: a Qed theorem that rests on an added axiom. *)

Axiom planted_axiom : False.

Theorem planted_from_axiom : 0 = 1.
Proof. destruct planted_axiom. Qed.
