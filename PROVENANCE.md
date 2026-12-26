# Provenance

This repository is a from-scratch Lean 4 development of Scott's graph
model \(P\omega\) in the Calculus of Inductive Constructions. It is the
\(P\omega\) counterpart of
[`catskillsresearch/lrsodincic`](https://github.com/catskillsresearch/lrsodincic)
(and of the Agda sibling recorded at
[HAL hal-05776306](https://hal.science/hal-05776306)): same author, same
license, same deep-embedding style, with Layer D replaced by a Layer P
that axiomatizes \(P\omega\).

The mathematical source is Dana Scott, *Data Types as Lattices* (1976),
as transcribed in
[`scott1976/sources/Data_Types_as_Lattices_vision.md`](https://github.com/catskillsresearch/scott1976/blob/main/sources/Data_Types_as_Lattices_vision.md).
The Mathlib-backed Lean translation in `scott1976` is a companion
formalization of the same paper; this package does not import it. The
point of the exercise is the bare-bones axiomatic transcription, not a
second copy of that library.

L, R, S and O are the layers of `lrsodincic`. S already stops at a
single power-set application \(\mathcal{P}(\omega)\), which is exactly
the set-theoretic budget \(P\omega\) needs.

Unlike `lrsodincic`, this package declares no user `axiom`. L3 is
proved from `open Classical` / `Classical.em`, with that `open`
scoped to the L3 section. The \(P\omega\) witness still reports only
`[propext, Quot.sound]`.
