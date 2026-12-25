From Stdlib Require Import Hurkens.
Require Import examples.assumptions_check.planted.signature.
Universes mid big top.
Constraint hi < mid, mid < big, big < top.
Module N0. Inductive box : Type@{top} := Box : Type@{big} -> box. End N0.
Unset Universe Checking.
Module A. Include G N0. End A.
Set Universe Checking.
Definition down (T : Type@{big}) : Type@{lo} := match (N0.Box T : A.In.box) with A.In.Box t => t end.
Theorem planted_false : False.
Proof. exact (TypeNeqSmallType.paradox (down Type@{mid}) (eq_refl : Type@{mid} = down Type@{mid})). Qed.
