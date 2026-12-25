From Renamed Require Import renamed.
From Nested Require Import nested_base.

Theorem five : 1 = 1 /\ 1 = 1. Proof. exact (conj one four). Qed.
