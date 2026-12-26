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

L, R, S and O follow the layers of `lrsodincic`, with L3 omitted
because this \(P\omega\) development does not need classical
contraposition. S already stops at a single power-set application
\(\mathcal{P}(\omega)\), which is exactly the set-theoretic budget
\(P\omega\) needs.

Unlike `lrsodincic`, this package does not need classical
contraposition (L3), so L3 is omitted from the axiom presentation.
The development declares no user `axiom`, never opens `Classical`,
and never uses `Classical.em`. The entire formalization is therefore
free of `Classical.choice`. The \(P\omega\) witness reports only
`[propext, Quot.sound]`; L1 and L2 depend on no axioms.

Inside `POmegaInCIC.lean`, identifiers use Unicode `ω` (`Pω`, `pωTop`,
`pωFoundations`, …). Continuous maps are written `[A → B]`, and the
graph theorem is recorded as the continuous retraction
`theorem pω_retract : [Pω → Pω] ◃ Pω`. The Lake library and file
names stay ASCII (`POmegaInCIC`) so the package builds on every
platform.
