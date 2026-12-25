Universes lo hi.
Constraint lo < hi.
Module Type S. Inductive box : Type@{hi} := Box : Type@{lo} -> box. End S.
Module G (X : S). Module In := X. End G.
