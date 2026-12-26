# $P\omega$ in the Calculus of Inductive Constructions

**Abstract.** Scott's graph model $P\omega$ (the complete lattice of subsets of $\omega$, with continuous functions coded by `graph` and `fun`) can be axiomatized in five layers: **L** (logic), **R** (inference), **S** (capped set theory), **O** (general point-set topology), **P** ($P\omega$-specific residue). This note states those axioms and 2 rules; then states Lean 4's kernel calculus (CIC); then gives a faithful deep embedding of L/R/S/O/P in CIC without Mathlib, without L3, without `Classical.choice`, and with the specialization order `⊑` recovered as a definition from open sets. The witness is $P\omega$ itself, realized as `Nat → Prop`. Continuous endomaps are written `[Pω → Pω]`, and the graph theorem is the retraction `theorem pω_retract : [Pω → Pω] ◃ Pω`. Companion artifact: `POmegaInCIC.lean` (standalone Lake package in this directory).

**Scope.** This is a tutorial exercise in foundational bookkeeping — how few principles suffice, and what each one costs when transcribed into a proof assistant. It is deliberately self-contained: no Mathlib dependency, no library to integrate with, and nothing here is intended as production formalization infrastructure. The note is the $P\omega$ counterpart of *D∞ in the Calculus of Inductive Constructions* (`lrsodincic`) and of the Agda note [HAL hal-05776306](https://hal.science/hal-05776306). Layers L, R, S and O follow the D∞ development, with L3 omitted because this $P\omega$ note does not need it. Layer D is replaced by Layer P.

---

## Part I — L, R, S, O, P

Five layers, each built on the previous. **L** and **R** together are logic. **S** is set theory. **O** is *all* of point-set topology — three axioms, no more. **P** is what $P\omega$ needs beyond O, stated in O's vocabulary together with a countable enumeration of finite elements, Scott's pairing, and the combinators `graph` and `fun`. The order `⊑` is a *definition*, not a primitive.

### L — Logical axioms

Primitive symbols: variables, `¬`, `→`, `∀`, `=`, parentheses. Defined: `∧,∨,↔,∃` as usual abbreviations.

| # | Name | Schema |
|---|------|--------|
| **L1** | Propositional 1 | `φ → (ψ → φ)` |
| **L2** | Propositional 2 | `(φ→(ψ→χ)) → ((φ→ψ)→(φ→χ))` |
| **L4** | Instantiation | `∀x φ(x) → φ(t)`, `t` free for `x` |
| **L5** | Quantifier distribution | `∀x(φ→ψ) → (φ→∀xψ)`, `x` not free in `φ` |
| **L6** | Equality reflexivity | `x = x` |
| **L7** | Equality substitution | `x=y → (φ(x)→φ(y))`, `φ` atomic |

**L = 6 axiom schemas.** The classical schema L3, `(¬ψ→¬φ) → (φ→ψ)`, is omitted: this $P\omega$ development does not need contraposition. The labels L4–L7 are kept so they still match the D∞ note `lrsodincic`, which does include L3.

### R — Inference rules

| # | Name | Rule |
|---|------|------|
| **R1** | Modus Ponens | from `φ` and `φ→ψ`, infer `ψ` |
| **R2** | Generalization | from `φ`, infer `∀xφ` |

**R = 2 rules.**

### S — Set theory (Z minus Choice minus Replacement, capped at $V_{ω+2}$)

Added vocabulary: primitive `∈`. Defined: `⊆`, `{x,y}`, `⋃x`, successor, `∅`, `ω` — in the usual way, licensed by S2–S5.

| # | Name | Statement |
|---|------|-----------|
| **S1** | Extensionality | `∀x∀y(∀z(z∈x↔z∈y) → x=y)` |
| **S2** | Pairing | `∀x∀y ∃p ∀z(z∈p ↔ (z=x∨z=y))` |
| **S3** | Union | `∀x ∃u ∀z(z∈u ↔ ∃y(y∈x∧z∈y))` |
| **S4** | Infinity | `∃w(∅∈w ∧ ∀y(y∈w→Sy∈w))` |
| **S5** | Separation (Δ₀ schema) | `∀x ∃s ∀z(z∈s ↔ (z∈x∧φ(z)))`, `φ` bounded |
| **S6** | Power Set — single instance, of `ω` only | `∃P ∀y(y∈P ↔ y⊆ω)` |

No Choice. No Replacement beyond S5. No Foundation. No further Power Set.

S6 is exactly the set-theoretic budget $P\omega$ needs: one application of Power Set, to $\omega$. The D∞ development used the same cap for a different reason (the inverse-limit construction lives in $V_{\omega+2}$). Here the cap is the carrier.

**S = 6 axioms/schemas.**

### O — Point-set topology (general)

Added vocabulary: unary predicate `τ` on subsets of a set `D` ("is open"). `D` is any set given by S.

| # | Name | Statement |
|---|------|-----------|
| **O1** | Trivial opens | `τ(∅) ∧ τ(D)` |
| **O2** | Arbitrary unions | `∀𝒰⊆P(D) [(∀U∈𝒰, τ(U)) → τ(⋃𝒰)]` |
| **O3** | Finite intersections | `∀U∀V[τ(U)∧τ(V) → τ(U∩V)]` |

Every standard topological notion is a *definition* on top of O1–O3:

```
closed(C)   := τ(D∖C)
compact(K)  := every open cover of K has a finite subcover
continuous(f: D→D) := ∀U(τ(U) → τ(f⁻¹(U)))
x ⊑ y       := ∀U(τ(U) ∧ x∈U → y∈U)
```

**O = 3 axioms.**

### P — $P\omega$-specific axioms

O alone cannot supply finite elements, a Scott basis, or a coding of continuous maps back into the space. The following are *asserted* in O's vocabulary, together with the arithmetic of $\omega$ already available from S.

Scott 1976 enumerates the finite subsets of $\omega$ by binary expansion: $k \in e_n$ if and only if bit $k$ of $n$ is set. Basic neighbourhoods are the sets $\{x \mid e_n \subseteq x\}$. Pairing is the diagonal enumeration

```
(n, m)  :=  ½(n+m)(n+m+1) + m
```

| # | Name | Statement | Role |
|---|------|-----------|------|
| **P1** | T0 (Kolmogorov) | `∀x∀y[(∀U(τ(U)→(x∈U↔y∈U))) → x=y]` | `⊑` antisymmetric |
| **P2** | Scott basis of finite elements | countable family `e : ω → D`; each `↑e_n` is compact open; every open neighbourhood of `x` contains some `↑e_n ∋ x`; the family is closed under finite intersection | algebraicity of `⊑` |
| **P3** | Diagonal pairing | `pair : ω → ω → ω` injective and surjective | elements of $P\omega$ may be read as graphs |
| **P4** | Graph theorem | operations `graph` and `fun`; `fun(graph(f)) = f` for continuous `f`; `u ⊑ graph(fun(u))` | `[Pω → Pω] ◃ Pω` |
| **P5** | Generic bottom point | `∃⊥∈D ∀U(τ(U)∧⊥∈U → U=D)` | `⊑` pointed; `⊥ = ∅` |

P1–P5 are independent of O. Given P2, Scott continuity of `f : D → D` is equivalent to topological continuity, and the characterization theorem (Scott 1976, Theorem 1.1) is a derived statement: `e_m ⊆ f(x)` if and only if some finite `e_n ⊆ x` already satisfies `e_m ⊆ f(e_n)`. The least-fixed-point theorem (Theorem 1.4) is likewise derived, from continuity and the chain `∅ ⊆ f(∅) ⊆ f²(∅) ⊆ ⋯`.

Layer D of the D∞ note stopped at the residue (T0, sobriety, compact-open basis, bottom) and treated the tower and the inverse limit as constructions on top. Layer P is the corresponding residue for the graph model: the same topology-first order, but the basis is the Scott basis of $P\omega$, and reflexivity is the retraction `graph`/`fun` rather than an inverse limit.

**P = 5 axioms.**

### Count

| Layer | Axioms/schemas | Rules |
|---|---|---|
| L — Logic | 6 | — |
| R — Inference | — | 2 |
| S — Set theory | 6 | — |
| O — Point-set topology | 3 | — |
| P — $P\omega$-specific | 5 | — |
| **Total** | **20** | **2** |

---

## Part II — CIC (Lean 4's kernel)

Lean 4 implements a dependent type theory — a variant of the **Calculus of Inductive Constructions** with universes, inductive types, and quotient types. There is no separate stratification "logic, then set theory"; typing, term formation, and proof are one mechanism (Curry–Howard). A proposition `P : Prop` is proved exactly when some term `e` is exhibited with `Γ ⊢ e : P`.

### 0. Universes

```
u, v, w  ::=  0 | u+1 | max u v | imax u v | uparam
```

`Sort 0 = Prop` (impredicative). `Sort (u+1) = Type u`. `imax u v` is `0` if `v=0`, else `max u v` — this makes `Prop` impredicative while other universes are predicative.

### 1. Terms

```
e, A, B  ::=  Sort u | x | c.{u₁,…,uₙ} | e₁ e₂
           |  fun x : A => e | (x : A) → B | let x : A := v; e
           |  C.rec | lit
```

Non-dependent `A → B` is `(x:A) → B` with `x` not free in `B`. Connectives `∀`, `∃`, `∧`, `∨`, `¬`, `↔` are library inductives or Pi types, not L-primitives.

### 2. Judgments

| Judgment | Meaning |
|---|---|
| `Γ ctx` | well-formed context |
| `Γ ⊢ e : T` | `e` has type `T` |
| `Γ ⊢ A ≡ B` | definitional equality |

### 3. Typing rules

| # | Name | Rule |
|---|------|------|
| **K1** | Sort | `Γ ⊢ Sort u : Sort (u+1)` |
| **K2** | Variable | `x:A ∈ Γ` ⟹ `Γ ⊢ x : A` |
| **K3** | Pi-formation | `Γ⊢A:Sort u`, `Γ,x:A⊢B:Sort v` ⟹ `Γ⊢(x:A)→B : Sort (imax u v)` |
| **K4** | Lambda | `Γ,x:A⊢b:B` ⟹ `Γ⊢(fun x:A=>b) : (x:A)→B` |
| **K5** | Application | `Γ⊢f:(x:A)→B`, `Γ⊢a:A` ⟹ `Γ⊢f a : B[a/x]` |
| **K6** | Let | `Γ⊢v:A`, `Γ,x:A:=v⊢b:B` ⟹ `Γ⊢(let x:A:=v;b) : B[v/x]` |
| **K7** | Conversion | `Γ⊢e:A`, `Γ⊢A≡B`, `Γ⊢B:Sort u` ⟹ `Γ⊢e:B` |

K3's `imax` subsumes L4/L5: a proposition may quantify over an arbitrarily large type and remain in `Prop`.

### 4. Definitional equality

| # | Name | Rule |
|---|------|------|
| **E1–E3** | Equivalence | reflexivity, symmetry, transitivity |
| **E4** | Congruence | for application, lambda, Pi |
| **E5** | β | `(fun x:A=>b) a ≡ b[a/x]` |
| **E6** | η | `(fun x:A => f x) ≡ f` |
| **E7** | δ | constant unfolds to definition |
| **E8** | ζ | let-reduction |
| **E9** | ι | recursor-on-constructor |
| **E10** | Proof irrelevance | `p,q : P : Prop` ⟹ `p ≡ q` |

E10 has no counterpart in L; it is specific to `Prop`.

### 5. Inductive types (generic schema)

| # | Component | Description |
|---|---|---|
| **I1** | Formation | strict-positive type former `C` |
| **I2** | Introduction | constructors `ctor_i` |
| **I3** | Elimination | recursor `C.rec` |
| **I4** | Computation | ι-rule per constructor |

**Eq** (L6–L7):

```lean
inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a
```

**Connectives** — ordinary inductives:

```lean
inductive And (a b : Prop) : Prop where | intro : a → b → And a b
inductive Or  (a b : Prop) : Prop where | inl : a → Or a b | inr : b → Or a b
inductive False : Prop where
def Not (a : Prop) : Prop := a → False
```

### 6. Quotient types

| # | Name | Rule |
|---|------|------|
| **Q1** | Formation | `α:Sort u`, `r:α→α→Prop` ⟹ `Quot r : Sort u` |
| **Q2** | Constructor | `Quot.mk r : α → Quot r` |
| **Q3** | Lift | `Quot.lift f h : Quot r → β` |
| **Q4** | Computation | `Quot.lift f h (Quot.mk r a) ≡ f a` |
| **Q5** | Soundness | `r a b → Quot.mk r a = Quot.mk r b` |

### 7. Kernel postulates

| # | Name | Statement |
|---|------|-----------|
| **AX1** | Propositional extensionality | `propext : (a ↔ b) → a = b` |
| **AX2** | Choice | `Classical.choice : Nonempty α → α` |
| **AX3** | Quotient soundness | `Quot.sound` |

Excluded middle is *not* primitive; `Classical.em` is derived from AX1 + AX2. Function extensionality is a *theorem* from quotients, not a fourth axiom.

### Count

| Section | Items |
|---|---|
| Typing (K1–K7) | 7 |
| Definitional equality (E1–E10) | 10 |
| Inductive schema (I1–I4) | 4 |
| Quotients (Q1–Q5) | 5 |
| Postulates (AX1–AX3) | 3 |
| **Total** | **29** |

Only **3** of these are postulates in the LRSOP sense. The other 26 are kernel rules checked mechanically — closer to **R** than to L, S, O, or P.

### Relation to LRSOP (interpretability, not containment)

CIC can *host a model* of L+R+S+O+P by constructing suitable types and structures inside it. That is interpretability, not literal sub-theory inclusion. Lean's ambient foundation is **stronger** than S: unrestricted universes iterate power types without bound; `Classical.choice` exceeds S's choice-free regime. A faithful transcription therefore uses a **deep embedding** over an abstract carrier rather than Mathlib's `Set`/`TopologicalSpace` used naïvely with `Classical` open. P1–P5 remain explicit hypotheses in any $P\omega$ formalization — CIC's expressiveness does not collapse P into definitions. The concrete witness `Nat → Prop` is a *model* of those hypotheses, not a replacement for them.

---

## Part III — LRSOP in CIC

### Vocabulary: `structure`, `class`, field, parameter

Four words are used throughout this part, and the `structure`-versus-`class` discussion below turns on the last two. In Lean:

A **`structure`** is a record type — a labelled bundle of things that must be supplied together.

A **`class`** is the same kind of record type, declared with the keyword `class` instead, plus one added permission: Lean may supply the bundle **automatically**. A value is registered with `instance`, and requested by writing the type in square brackets, `[TopologicalSpace D]`, rather than by name.

A **field** is one labelled slot *inside* the bundle, written after `where`.

A **parameter** is an input written in the declaration *header*, before `where`, that must be fixed before the type can even be named.

Side by side, from this document's own code:

```lean
-- `D` is a PARAMETER: it sits in the header, outside the bundle.
-- `isOpen`, `openEmpty`, … are FIELDS: slots inside the bundle.
structure TopologicalSpace (D : Type) where
  isOpen    : (D → Prop) → Prop
  openEmpty : isOpen (fun _ => False)
  ⋯

-- No parameters at all. Here the carrier `V` is itself a FIELD.
structure SetTheory where
  V   : Type
  mem : V → V → Prop
  ⋯
```

The practical difference is *when* the carrier gets chosen. `TopologicalSpace` is not a type on its own; you must say `TopologicalSpace Pω`. `SetTheory` *is* a complete type on its own. The same distinction appears in the Agda sibling note: a record with the carrier as a parameter, versus a record with the carrier as a field. Classical reasoning, in that Agda development, is a hypothesis rather than a postulate. The Lean development omits L3, so it never opens `Classical`, and then reports by `#print axioms` whether a given theorem used `propext` or `Quot.sound`.

**Strategy.** Each layer becomes a `structure` whose fields are exactly that layer's axioms, over abstract carriers. No `import Mathlib`. No `Classical.choice`. Existential set-theoretic axioms (S2, S3, S6) become **operations with characterizing laws**, so downstream proofs never need `Exists.choose`. Separation's schema becomes `sep : (V → Prop) → V → V`. The order `leq` is defined from `isOpen`, never re-declared as a primitive. On the witness, `leq` coincides with inclusion.

**Artifact.** `POmegaInCIC.lean` in this directory (standalone Lake package; `lake build`).

### Layer L, R — logic and rules

Bare CIC is intuitionistic. L1 and L2 are the usual Pi combinators, and they are theorems of the embedding:

```lean
theorem L1 (p q : Prop) : p → (q → p) :=
  fun hp _ => hp

theorem L2 (p q r : Prop) : (p → (q → r)) → ((p → q) → (p → r)) :=
  fun hpqr hpq hp => hpqr hp (hpq hp)
```

| LRSOP | CIC |
|---|---|
| L1, L2, L4, L5 | K3–K5, I1–I4 (`And`, `Or`, Pi = `∀`) |
| L6, L7 | `Eq`, `Eq.refl`, `Eq.subst` / `Eq.rec` |
| R1 | function application (K5) |
| R2 | lambda abstraction (K4) |

L3 is not among the axioms this note needs. Unlike `lrsodincic`, which recovers classical contraposition from excluded middle, this $P\omega$ embedding never uses `Classical.em` or `Classical.choice`. The Agda note treats excluded middle as an argument of the theorems that need it; here the $P\omega$ development simply does not need it.

### Layer S — `SetTheory`

Subsets of `V` are predicates `V → Prop`. Membership is `mem : V → V → Prop`.

| LRSOP | CIC field |
|---|---|
| S1 Extensionality | `ext` |
| S2 Pairing | `pair`, `pairAx` |
| S3 Union | `union`, `unionAx` |
| S4 Infinity | `ω0`, `infω` |
| S5 Separation | `sep`, `sepAx` |
| S6 Power(ω) | `powω`, `powωAx` |

Derived (no new axioms): `sub`, `isInductive`, and **ω** via the Zermelo intersection trick on `ω0`:

```lean
def ω : T.V :=
  T.sep (fun z => ∀ I, T.sub I T.ω0 → T.isInductive I → T.mem z I) T.ω0
```

S6 is the single power-set application that produces the carrier of Layer P.

### Layer O — `TopologicalSpace D`

Open sets are predicates `D → Prop`; `isOpen` is the sole primitive.

| LRSOP | CIC field |
|---|---|
| O1 | `openEmpty`, `openFull` |
| O2 | `openUnion` (indexed by any `ι : Type`) |
| O3 | `openInter` |

Derived definitions (no new axioms):

| Notion | CIC |
|---|---|
| `x ⊑ y` | `leq x y := ∀ U, isOpen U → U x → U y` |
| closed | `isClosed C := isOpen (fun x => ¬ C x)` |
| compact | finite subcover via `Fin n` (no Mathlib `Finset`) |
| continuous | `continuous f := ∀ U, isOpen U → isOpen (fun x => U (f x))` |

### Layer P — `PωFoundations D`

Extends `TopologicalSpace D`.

| LRSOP | CIC field |
|---|---|
| P1 T0 | `t0` |
| P2 Scott basis | `elem`, `elemOpen`, `elemCpt`, `elemGen`, `elemCap` |
| P3 Pairing | `pairCode`, `pairInj`, `pairSurj` |
| P4 Graph theorem | `graph`, `apply`, `graphFun`, `funGraph` |
| P5 Bottom | `bot`, `botAx` |

Countability of the basis is built into indexing by `Nat`. Pairing is data, not an existential recovered by choice.

### A worked witness: `Nat → Prop` as $P\omega$

Axioms that nothing satisfies are cheap, so Layer P deserves a witness. Unlike D∞, $P\omega$ can be written down directly: the carrier is `Nat → Prop`, inclusion is pointwise implication, and Scott's finite elements are the binary codes

```lean
def e (n : Nat) : Nat → Prop := fun k => n.testBit k = true
```

Open sets are those of finite character: `x ∈ U` if and only if some `e n ⊆ x` already lies in `U`. That is Scott's definition of the positive information topology, transcribed without a generated topology and without Mathlib.

```lean
def IsScottOpen (U : Pω → Prop) : Prop :=
  ∀ x, U x → ∃ n, Subset (e n) x ∧ ∀ y, Subset (e n) y → U y

def pωTop : TopologicalSpace Pω where
  isOpen := IsScottOpen
  ⋯
```

How each axiom is discharged:

| Axiom | In this space |
|---|---|
| O1–O3 | finite-character sets are closed under the three operations; intersection uses bitwise OR of codes |
| `⊑` | `leq x y` if and only if `x ⊆ y` |
| P1 T₀ | the opens `{z \| k ∈ z}` separate points, so `leq` is antisymmetric |
| P2 Basis | `elem n = e n`; each `↑e_n` is compact because `e n` itself belongs to it, and any open cover of `↑e_n` has a one-element subcover |
| P3 Pairing | Scott's diagonal formula, with injectivity and surjectivity proved from triangle numbers |
| P4 Graph | `graph f p` holds when `p = (n,m)` and `m ∈ f(e n)`; `fun u x m` holds when some `e n ⊆ x` has `(n,m) ∈ u` |
| P5 Bottom | `bot := ∅`; every open containing `∅` is the whole space, since opens are upper sets of finite character |

Compactness has the same one-line shape as in the Sierpiński witness for D1–D4: the finite element `e n` is a point of its own basic neighbourhood, so a single member of any cover of `↑e_n` already covers the neighbourhood.

The graph theorem is proved on the witness, not assumed:

```lean
theorem theorem_1_2_i {f : Pω → Pω} (hf : IsScottContinuous f) :
    ∀ x, funOf (graph f) x = f x := ⋯

theorem beta {τ : Pω → Pω} (hτ : IsScottContinuous τ) (y : Pω) :
    funOf (lam τ) y = τ y :=
  theorem_1_2_i hτ y
```

The same data give an explicit continuous retraction. A type equipped with a topology is a `Space`. Continuous maps are the structure `ContFun`, written `[A → B]`. The production `[ _ → _ ]` is separate from Lean's list brackets and instance binders. The predicate `A ◃ B` says that `A` is a continuous retract of `B`: there are continuous maps `s : A → B` and `r : B → A` with `r ∘ s = id`. On the witness, `[Pω → Pω]` carries the Scott topology of graphs, `graphOf` and `contFunOf` are continuous, and Theorem 1.2 (i) supplies the section-retraction equation:

```lean
/-- Continuous maps from `A` to `B`. -/
structure ContFun (A B : Type) [Space A] [Space B] where
  toFun : A → B
  isContinuous :
    (Space.topology (D := A)).continuousTo (Space.topology (D := B)) toFun

infix:50 " ◃ " => IsContinuousRetract

/-- Scott 1976, Theorem 1.2. Continuous endomaps of `Pω` retract onto `Pω`. -/
theorem pω_retract : [Pω → Pω] ◃ Pω :=
  ⟨graphOf, contFunOf, graphOf_continuous, contFunOf_continuous, contFunOf_graphOf⟩
```

Scott continuity (`f(x) = ⋃ {f(e n) | e n ⊆ x}`) is equivalent to topological continuity. The hard direction of that equivalence, and the characterization theorem, need a finite covering lemma: if every bit of `e m` is realized at some finite approximation of `x`, the bits are realized together at one approximation. The lemma is proved by induction on a bound, combining existential witnesses into a `Prop`-valued goal. No Choice is used: `Exists` is eliminated into `Prop`, never into `Nat`.

The least-fixed-point theorem is likewise a theorem of the witness:

```lean
def fix (f : Pω → Pω) : Pω :=
  fun m => ∃ n, iter f n m

theorem theorem_1_4 {f : Pω → Pω} (hf : IsScottContinuous f) :
    (∀ m, f (fix f) m ↔ fix f m) ∧
      ∀ x, (∀ m, f x m ↔ x m) → Subset (fix f) x := ⋯
```

Two things this witness settles.

**Layer P pins down the graph model more tightly than D1–D4 pin down D∞.** A two-point space satisfies D1–D4. Layer P asks for a pairing of $\omega$ and a graph/fun retraction, so the Sierpiński space is no longer a model. The witness is $P\omega$ itself.

**The classical frontier is empty on this witness.** T0 is proved from the membership opens `{z | k ∈ z}`, with no case split on an arbitrary predicate. Sobriety, which forced excluded middle in the D∞ note, is not a field of Layer P. The claim is machine-checked:

```lean
#print axioms L1                  -- does not depend on any axioms
#print axioms L2                  -- does not depend on any axioms
#print axioms pωTop           -- [propext, Quot.sound]
#print axioms theorem_1_2_i       -- [propext, Quot.sound]
#print axioms beta                -- [propext, Quot.sound]
#print axioms theorem_1_4         -- [propext, Quot.sound]
#print axioms pωFoundations   -- [propext, Quot.sound]
#print axioms pω_retract          -- [propext, Quot.sound]
```

`propext` and `Quot.sound` enter when two elements of $P\omega$ are identified as functions `Nat → Prop` (`funext`/`propext`). `Classical.choice` does not appear.

### Comparison with $D_∞$

| | $D_∞$ (`lrsodincic`) | $P\omega$ (this note) |
|---|---|---|
| Carrier in S | lives in $V_{\omega+2}$ after the tower | S6 itself: $\mathcal{P}(\omega)$ |
| Residue beyond O | D1–D4: T0, sobriety, compact-open basis, bottom | P1–P5: T0, Scott basis, pairing, graph/fun, bottom |
| Reflexivity | inverse limit of the tower $D_{n+1} = [D_n → D_n]$ | `[Pω → Pω] ◃ Pω` via `graph`/`fun` |
| Witness in the note | Sierpiński space, a model of the residue | `Nat → Prop`, the model itself |
| Classical cost of the witness | sobriety uses excluded middle | none; L3 is omitted, and the file never uses `Classical.choice` |

Scott 1976 presents $P\omega$ as a complete lattice first, then equips it with the positive topology. The present note keeps the topology-first order of the D∞ development: `⊑` is specialization, and inclusion is recovered on the witness. That is a change of presentation, not of mathematics. Completeness of the lattice is not an extra axiom: arbitrary unions of predicates `Nat → Prop` are available in CIC, and directed unions of finite approximations are the content of P2.

Two further refinements, stated constructively. First, Scott's published proofs of Theorems 1.1 and 1.4 freely collect finite families of witnessing codes; the Lean transcription does the same collection by induction, with the existential remaining in `Prop`. Second, the Mathlib-backed development in `scott1976` imports `Classical` topology and finite-set libraries; this note rebuilds only the fragment Layer P needs, from CIC, with no appeal to L3.

### Master correspondence

| Layer | LRSOP count | CIC realization |
|---|---|---|
| L | 6 schemas | kernel (L3 omitted) |
| R | 2 rules | K4, K5 |
| S | 6 | `SetTheory` (10 fields + derived `ω`) |
| O | 3 | `TopologicalSpace` (4 fields + derived topology) |
| P | 5 | `PωFoundations` (basis, pairing, graph/fun, bottom) |

### Mathlib idiom vs deep embedding: `structure` or `class`?

Every layer above is a `structure`. The deciding question is the same as in the D∞ note: **is the carrier a parameter or a field?**

- Carrier as a **parameter**, at most one canonical instance per type → `class`.
- Carrier as a **field**, many instances coexisting → `structure`.

| Layer | Carrier | Mathlib form |
|---|---|---|
| S — `SetTheory` | field `V` | `structure` |
| O — `TopologicalSpace D` | parameter `D` | `class` |
| P — `PωFoundations D` | parameter `D` | would be a mix of topology mixins plus data for the basis, pairing, and graph/fun |

This document keeps `structure` for three reasons, parallel to the D∞ note and to the Agda sibling.

**1. Nothing here should be inferred.** The topology is passed by hand, which is what a deep embedding wants.

**2. P2–P4 carry data.** A countable Scott basis, a pairing, and the operations `graph`/`fun` are not uniquely determined propositions. Recovering them from existentials would use Choice, which S excludes.

**3. Orientation.** `x ⊑ y := ∀U(τ(U) ∧ x∈U → y∈U)` is specialization. On the witness it coincides with inclusion, which is the order Scott writes as `⊆`. Defining `leq` from opens keeps the D∞ and $P\omega$ notes in the same vocabulary.

### Constructivity note (Lean practice vs LRSOP)

| Principle | LRSOP S | This embedding | Mathlib route |
|---|---|---|---|
| Choice | excluded | excluded (`Classical.choice` unused) | `Classical.choice` available |
| Power set | only 𝒫(ω) | only `powω` | unrestricted `Set` |
| Separation | Δ₀ schema | `V → Prop` on fixed `V` | `Set` comprehension |
| P axioms | explicit | explicit structure fields (data) | `Prop` mixin classes + `.choose` |

The $P\omega$ witness measures where the line actually falls: the completed witness reports `[propext, Quot.sound]` — no `Classical.choice`. L1 and L2 depend on no axioms.

### Artifact availability

The development is at
[`github.com/catskillsresearch/pomegaincic`](https://github.com/catskillsresearch/pomegaincic).
It is the $P\omega$ counterpart of
[`lrsodincic`](https://github.com/catskillsresearch/lrsodincic)
and of the Agda note
[HAL hal-05776306](https://hal.science/hal-05776306).
The mathematical source is Scott 1976, as transcribed in
[`scott1976`](https://github.com/catskillsresearch/scott1976).
`PROVENANCE.md` records that relationship.
Run `lake build` for the Lean embedding (no Mathlib).
Run `python3 build_pdf.py` to regenerate `POmegaInCIC.tex` and `POmegaInCIC.pdf` (title page, author, affiliation, and this GitHub path).

---

## References

[Scott 1972] D. S. Scott, *Continuous lattices*, LNM 274 (1972), 97–136. Tower construction and D∞ ≅ [D∞ → D∞].

[Scott 1976] D. S. Scott, Data types as lattices, *SIAM J. Computing* 5 (1976). Graph model Pω, Theorems 1.1–1.4, and the language LAMBDA.

[Scott 1980] D. S. Scott, *Relating theories of the λ-calculus*, in *To H. B. Curry: Essays on Combinatory Logic, Lambda Calculus and Formalism*, Academic Press, 1980.

[Scott 1982] D. S. Scott, Domains for denotational semantics, *ICALP 1982*, LNCS 140.

[Munkres 2000] J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000. Standard O1–O3 presentation.

[Coquand–Huet 1988] T. Coquand, G. Huet, The calculus of constructions, *Inf. Comput.* 76 (1988), 95–120. CIC foundation.

[de Bruijn 1980] N. G. de Bruijn, A survey of the project AUTOMATH, in *To H. B. Curry*, 1980. Deep embedding methodology.

[lrsodincic] L. W. Ericson, D∞ in the Calculus of Inductive Constructions, [`github.com/catskillsresearch/lrsodincic`](https://github.com/catskillsresearch/lrsodincic). Lean 4 sibling; Layers L, R, S, O.

[hal-05776306] L. W. Ericson, D∞ in Spartan Martin-Löf Type Theory, [HAL hal-05776306](https://hal.science/hal-05776306). Agda sibling; classical reasoning as a hypothesis.

[scott1976] L. W. Ericson, Lean translation of Scott 1976, [`github.com/catskillsresearch/scott1976`](https://github.com/catskillsresearch/scott1976). Mathlib-backed companion formalization of the same paper.
