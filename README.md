[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/pomegaincic/build.yml?label=Lean%204)](https://github.com/catskillsresearch/pomegaincic/actions/workflows/build.yml)

# Pω in the Calculus of Inductive Constructions

L/R/S/O/P axiom layers embedded in Lean 4's CIC — no Mathlib.

Scott's graph model \(P\omega\) (the powerset of \(\omega\), with continuous
functions coded by `graph` and `fun`) can be axiomatized in five layers:
**L** (logic), **R** (inference), **S** (capped set theory), **O** (point-set
topology), and **P** (\(P\omega\)-specific residue). This repository states those
axioms and 2 rules, states Lean 4's kernel calculus, and gives a deep
embedding of the layers in CIC without Mathlib. This \(P\omega\)
development does not need classical contraposition (L3), so L3 is
omitted from the axiom presentation; `lrsodincic` keeps L3 for the
D∞ sobriety argument. The entire formalization is free of
`Classical.choice`. The specialization order \(\sqsubseteq\) is
recovered from open sets and coincides with inclusion on the witness
`Nat → Prop`. That witness is \(P\omega\) itself: it discharges Layer P
and verifies the graph theorem, \(\beta\)-conversion, the
least-fixed-point theorem, and the continuous retraction
`[Pω → Pω] ◃ Pω`.

This repository is the \(P\omega\) counterpart of
[`lrsodincic`](https://github.com/catskillsresearch/lrsodincic)
(\(D_\infty\) in CIC) and of the Agda note
[HAL hal-05776306](https://hal.science/hal-05776306). The mathematical
source is Scott 1976, as transcribed in
[`scott1976`](https://github.com/catskillsresearch/scott1976). See
`PROVENANCE.md`.

## Files

| File | Role |
|---|---|
| `POmegaInCIC.md` | Paper (axioms, CIC, translation) — the source of truth |
| `POmegaInCIC.lean` | Deep embedding, plus the `Nat → Prop` witness for Layer P |
| `PROVENANCE.md` | Relation to `lrsodincic`, HAL 05776306, and `scott1976` |
| `POmegaInCIC.pdf` | Paper PDF (committed deliverable) |
| `build_pdf.py` | `POmegaInCIC.md` → `POmegaInCIC.tex` → `POmegaInCIC.pdf`, Lean source inlined as an appendix |
| `scripts/package_arxiv_submit.sh` | `dist/arxiv_submit.zip` for arXiv (pdfLaTeX + Lean listing) |
| `scripts/tex_preamble_arxiv.tex` | Listings / unicode preamble used by the PDF build |
| `LICENSE` | Apache License 2.0 |
| `NOTICE` | Copyright and third-party attribution |

`POmegaInCIC.tex` is generated and git-ignored. The title page lists the author,
ORCID, Catskills Research Company, and the GitHub URL.

## Build the Lean

Requires [elan](https://github.com/leanprover/elan) (or an equivalent Lean 4
install). The pin is `leanprover/lean4:v4.36.0-rc2`. There is no Mathlib
dependency.

```bash
lake build
```

Open `POmegaInCIC.lean` in this repository so the Lean server uses this
package's `lakefile.toml`.

The file writes Scott's carrier as `Pω`. Continuous maps use the
notation `[A → B]`, and a continuous retraction is the infix `◃`:

```lean
theorem pω_retract : [Pω → Pω] ◃ Pω :=
  ⟨graphOf, contFunOf, graphOf_continuous, contFunOf_continuous, contFunOf_graphOf⟩
```

## Build the paper

Needs `pandoc` and `latexmk`.

```bash
python3 build_pdf.py
bash scripts/package_arxiv_submit.sh   # dist/arxiv_submit.zip (rebuilds the PDF first)
```

## License

Copyright 2026 Lars Warren Ericson. Licensed under the Apache License,
Version 2.0. See `LICENSE` and `NOTICE`.
