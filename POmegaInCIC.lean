/-
Copyright (c) 2026  Lars Warren Ericson.  All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson.
Github:  https://github.com/catskillsresearch/pomegaincic/blob/main/POmegaInCIC.lean
-/

/- ================================================================
   L, R, S, O, P expressed in Lean 4's Calculus of Inductive
   Constructions.

   Standalone package (no Mathlib, no scott1976 as a dependency).

   Strategy: a DEEP EMBEDDING. Each layer is a `structure` whose
   fields are exactly the axioms of that layer, over an abstract
   carrier. Lean's ambient `Set`, `Classical.choice`, and unbounded
   `Type u` hierarchy are STRONGER than S was built to be (S has no
   Choice, no Replacement beyond ω, and exactly one Power Set
   application — which is precisely 𝒫(ω) = Pω). Using them directly
   would silently smuggle in content S forbids. So: no `import Mathlib`.
   `Classical.choice` is used only to recover L3 via `Classical.em`;
   the remaining development, including the Pω witness, never invokes it.
   ================================================================ -/

/- ----------------------------------------------------------------
   L, R — Logic and inference rules

   Inherent in CIC's kernel (typing rules K1–K7, definitional
   equality E1–E10) — EXCEPT L3 (classical contraposition), since bare
   CIC is intuitionistic. L3 is recovered from Lean's excluded middle.
   `open Classical` is scoped to this section so the rest of the file
   does not pick up classical lemmas.
   ---------------------------------------------------------------- -/

section L3Proof
open Classical

theorem L3 (p q : Prop) : (¬q → ¬p) → (p → q) := by
  intro h hp
  cases Classical.em q with
  | inl hq  => exact hq
  | inr hnq => exact absurd hp (h hnq)

end L3Proof

-- R1 (modus ponens) = function application; R2 (generalization) = λ-abstraction.


/- ----------------------------------------------------------------
   S — Set theory (Z minus Choice minus Replacement, V_{ω+2})
   ---------------------------------------------------------------- -/

structure SetTheory where
  V   : Type
  mem : V → V → Prop

  -- S1 Extensionality
  ext : ∀ x y : V, (∀ z, mem z x ↔ mem z y) → x = y

  -- S2 Pairing
  pair   : V → V → V
  pairAx : ∀ x y z : V, mem z (pair x y) ↔ (z = x ∨ z = y)

  -- S3 Union
  union   : V → V
  unionAx : ∀ x z : V, mem z (union x) ↔ ∃ y, mem y x ∧ mem z y

  -- S5 Separation (Δ₀-in-∈ schema, rendered as `V → Prop` on fixed V)
  sep   : (V → Prop) → V → V
  sepAx : ∀ (φ : V → Prop) (x z : V), mem z (sep φ x) ↔ (mem z x ∧ φ z)

  succ    : V → V
  succAx  : ∀ x z : V, mem z (succ x) ↔ (mem z x ∨ z = x)
  empty   : V
  emptyAx : ∀ z : V, ¬ mem z empty

  -- S4 Infinity
  omega0   : V
  infOmega : mem empty omega0 ∧ ∀ y, mem y omega0 → mem (succ y) omega0

  -- S6 Power Set — only 𝒫(ω₀)
  powOmega   : V
  powOmegaAx : ∀ y : V, mem y powOmega ↔ (∀ z, mem z y → mem z omega0)

namespace SetTheory
variable (T : SetTheory)

def sub (x y : T.V) : Prop := ∀ z, T.mem z x → T.mem z y

def isInductive (I : T.V) : Prop :=
  T.mem T.empty I ∧ ∀ y, T.mem y I → T.mem (T.succ y) I

def omega : T.V :=
  T.sep (fun z => ∀ I, T.sub I T.omega0 → T.isInductive I → T.mem z I) T.omega0

end SetTheory


/- ----------------------------------------------------------------
   O — Point-set topology, general, 3 axioms
   ---------------------------------------------------------------- -/

structure TopologicalSpace (D : Type) where
  isOpen : (D → Prop) → Prop

  openEmpty : isOpen (fun _ => False)
  openFull  : isOpen (fun _ => True)

  openUnion : ∀ {ι : Type} (U : ι → D → Prop),
                (∀ i, isOpen (U i)) → isOpen (fun x => ∃ i, U i x)

  openInter : ∀ (U W : D → Prop), isOpen U → isOpen W →
                isOpen (fun x => U x ∧ W x)


/- ----------------------------------------------------------------
   Derived topology, shared with the D∞ development
   ---------------------------------------------------------------- -/

namespace TopologicalSpace
variable {D : Type} (T : TopologicalSpace D)

def leq (x y : D) : Prop := ∀ U, T.isOpen U → U x → U y

def isClosed (C : D → Prop) : Prop := T.isOpen (fun x => ¬ C x)

def compact (K : D → Prop) : Prop :=
  ∀ {ι : Type} (U : ι → D → Prop),
    (∀ i, T.isOpen (U i)) →
    (∀ x, K x → ∃ i, U i x) →
    ∃ (n : Nat) (f : Fin n → ι), ∀ x, K x → ∃ j, U (f j) x

/-- Topological continuity: inverse images of opens are open. -/
def continuous (f : D → D) : Prop :=
  ∀ U, T.isOpen U → T.isOpen (fun x => U (f x))

end TopologicalSpace


/- ----------------------------------------------------------------
   P — Pω-specific axioms

   Layer D of LRSODInCIC is the residue D∞ needs beyond O. Layer P
   is the residue Pω needs beyond O: a T0 space whose compact-open
   basis is the Scott basis of finite elements `e n`, together with
   Scott's pairing and the graph/fun combinators of Theorem 1.2.
   ---------------------------------------------------------------- -/

structure POmegaFoundations (D : Type) extends TopologicalSpace D where
  t0 : ∀ x y : D, (∀ U, isOpen U → (U x ↔ U y)) → x = y

  /-- Scott 1976, §1: the finite elements `e n`. -/
  elem     : Nat → D
  elemOpen : ∀ n, isOpen (fun x => toTopologicalSpace.leq (elem n) x)
  elemCpt  : ∀ n, toTopologicalSpace.compact (fun x => toTopologicalSpace.leq (elem n) x)
  elemGen  : ∀ U, isOpen U → ∀ x, U x →
               ∃ n, toTopologicalSpace.leq (elem n) x ∧
                 ∀ y, toTopologicalSpace.leq (elem n) y → U y
  elemCap  : ∀ m n, ∃ k, ∀ x,
               (toTopologicalSpace.leq (elem m) x ∧ toTopologicalSpace.leq (elem n) x) ↔
               toTopologicalSpace.leq (elem k) x

  /-- Scott 1976, §1: diagonal pairing `(n, m)`. -/
  pairCode : Nat → Nat → Nat
  pairInj  : ∀ n m n' m', pairCode n m = pairCode n' m' → n = n' ∧ m = m'
  pairSurj : ∀ k, ∃ n m, pairCode n m = k

  /-- Scott 1976, §1: `graph` and `fun`. -/
  graph : (D → D) → D
  apply : D → D → D

  /-- Theorem 1.2 (i): `fun(graph(f)) = f` for continuous `f`. -/
  graphFun : ∀ f, toTopologicalSpace.continuous f → ∀ x, apply (graph f) x = f x

  /-- Theorem 1.2 (ii): `u ⊑ graph(fun(u))`. -/
  funGraph : ∀ u, toTopologicalSpace.leq u (graph (apply u))

  bot   : D
  botAx : ∀ U, isOpen U → U bot → ∀ x, U x


/- ----------------------------------------------------------------
   Arithmetic for the concrete model.

   Finite sets are coded by binary expansion (`e n`), as in Scott 1976.
   Pairs are coded by the diagonal enumeration
   `(n, m) = ½(n+m)(n+m+1) + m`.
   ---------------------------------------------------------------- -/

/-- `k ∈ e n` iff bit `k` of `n` is set. -/
def e (n : Nat) : Nat → Prop := fun k => n.testBit k = true

instance (n k : Nat) : Decidable (e n k) :=
  inferInstanceAs (Decidable (n.testBit k = true))

theorem e_zero (k : Nat) : ¬ e 0 k := by
  simp [e, Nat.zero_testBit]

theorem e_or (n m k : Nat) : e (n ||| m) k ↔ e n k ∨ e m k := by
  simp [e, Nat.testBit_or, Bool.or_eq_true]

theorem e_pow2 (k i : Nat) : e (2 ^ k) i ↔ i = k := by
  constructor
  · intro h
    have : decide (k = i) = true := by
      simpa [e, Nat.testBit_two_pow] using h
    exact (of_decide_eq_true this).symm
  · intro h
    subst h
    simp [e]

theorem two_pow_le_of_testBit {n k : Nat} (h : n.testBit k = true) : 2 ^ k ≤ n :=
  Nat.ge_two_pow_of_testBit h

theorem le_two_pow (k : Nat) : k ≤ 2 ^ k :=
  Nat.le_of_lt Nat.lt_two_pow_self

theorem mem_e_le {n k : Nat} (h : e n k) : k ≤ n :=
  Nat.le_trans (le_two_pow k) (two_pow_le_of_testBit h)

/-- **Scott 1976, §1.** `k ∈ e n` implies `k < n`. -/
theorem mem_e_lt {n k : Nat} (h : e n k) : k < n :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (two_pow_le_of_testBit h)

/-- Triangle numbers, used by Scott's pairing. -/
def triangle (w : Nat) : Nat := w * (w + 1) / 2

theorem two_dvd_mul_succ (w : Nat) : 2 ∣ w * (w + 1) := by
  induction w with
  | zero => exact ⟨0, rfl⟩
  | succ w ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + (w + 1), ?_⟩
    have hmul : (w + 1) * (w + 2) = w * (w + 1) + 2 * (w + 1) := by
      calc
        (w + 1) * (w + 2)
            = (w + 1) * (w + 1) + (w + 1) := Nat.mul_succ (w + 1) (w + 1)
        _   = ((w + 1) * w + (w + 1)) + (w + 1) := by rw [Nat.mul_succ]
        _   = (w * (w + 1) + (w + 1)) + (w + 1) := by rw [Nat.mul_comm (w + 1) w]
        _   = w * (w + 1) + ((w + 1) + (w + 1)) := by rw [Nat.add_assoc]
        _   = w * (w + 1) + 2 * (w + 1) := by rw [Nat.two_mul]
    rw [hmul, hk, ← Nat.mul_add]

theorem two_mul_triangle (w : Nat) : 2 * triangle w = w * (w + 1) :=
  Nat.mul_div_cancel' (two_dvd_mul_succ w)

theorem triangle_succ (w : Nat) : triangle (w + 1) = triangle w + (w + 1) := by
  apply Nat.eq_of_mul_eq_mul_left (n := 2) (by decide)
  calc
    2 * triangle (w + 1)
        = (w + 1) * (w + 2) := two_mul_triangle (w + 1)
    _   = (w + 1) * (w + 1) + (w + 1) := Nat.mul_succ (w + 1) (w + 1)
    _   = ((w + 1) * w + (w + 1)) + (w + 1) := by rw [Nat.mul_succ]
    _   = (w * (w + 1) + (w + 1)) + (w + 1) := by rw [Nat.mul_comm (w + 1) w]
    _   = w * (w + 1) + 2 * (w + 1) := by
          rw [Nat.add_assoc, Nat.two_mul]
    _   = 2 * triangle w + 2 * (w + 1) := by rw [← two_mul_triangle]
    _   = 2 * triangle w + (2 * w + 2) := by rw [Nat.mul_succ]
    _   = 2 * (triangle w + (w + 1)) := by
          rw [Nat.mul_add, Nat.mul_succ]

theorem triangle_le_of_le {a b : Nat} (h : a ≤ b) : triangle a ≤ triangle b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [triangle_succ]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem triangle_lt_succ (w : Nat) : triangle w < triangle (w + 1) := by
  rw [triangle_succ]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem triangle_lt_of_lt {a b : Nat} (h : a < b) : triangle a < triangle b :=
  Nat.lt_of_lt_of_le (triangle_lt_succ a) (triangle_le_of_le (Nat.succ_le_of_lt h))

/-- **Scott 1976, §1.** `(n, m) = ½(n+m)(n+m+1) + m`. -/
def pairCode (n m : Nat) : Nat := triangle (n + m) + m

theorem triangle_le_pair (n m : Nat) :
    triangle (n + m) ≤ pairCode n m ∧ pairCode n m < triangle (n + m + 1) := by
  constructor
  · exact Nat.le_add_right _ _
  · rw [triangle_succ]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_add_left m n)) _

theorem pairCode_inj {n₁ m₁ n₂ m₂ : Nat} (h : pairCode n₁ m₁ = pairCode n₂ m₂) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  have h1 := triangle_le_pair n₁ m₁
  have h2 := triangle_le_pair n₂ m₂
  have hw : n₁ + m₁ = n₂ + m₂ := by
    rcases Nat.lt_trichotomy (n₁ + m₁) (n₂ + m₂) with hlt | heq | hgt
    · have hle : triangle (n₁ + m₁ + 1) ≤ triangle (n₂ + m₂) :=
        triangle_le_of_le (Nat.succ_le_of_lt hlt)
      have : pairCode n₁ m₁ < pairCode n₁ m₁ :=
        calc
          pairCode n₁ m₁ < triangle (n₁ + m₁ + 1) := h1.2
          _ ≤ triangle (n₂ + m₂) := hle
          _ ≤ pairCode n₂ m₂ := h2.1
          _ = pairCode n₁ m₁ := h.symm
      exact (Nat.lt_irrefl _ this).elim
    · exact heq
    · have hle : triangle (n₂ + m₂ + 1) ≤ triangle (n₁ + m₁) :=
        triangle_le_of_le (Nat.succ_le_of_lt hgt)
      have : pairCode n₂ m₂ < pairCode n₂ m₂ :=
        calc
          pairCode n₂ m₂ < triangle (n₂ + m₂ + 1) := h2.2
          _ ≤ triangle (n₁ + m₁) := hle
          _ ≤ pairCode n₁ m₁ := h1.1
          _ = pairCode n₂ m₂ := h
      exact (Nat.lt_irrefl _ this).elim
  have hm : m₁ = m₂ := by
    have : triangle (n₁ + m₁) + m₁ = triangle (n₂ + m₂) + m₂ := h
    rw [hw] at this
    exact Nat.add_left_cancel this
  have hn : n₁ = n₂ := by
    have : n₁ + m₂ = n₂ + m₂ := by rw [hm] at hw; exact hw
    exact Nat.add_right_cancel this
  exact ⟨hn, hm⟩

/-- Search for the diagonal bucket of `k`, with fuel. -/
def bucketAux (k : Nat) : Nat → Nat → Nat
  | 0, w => w
  | fuel + 1, w =>
    if triangle (w + 1) ≤ k then bucketAux k fuel (w + 1) else w

def bucket (k : Nat) : Nat := bucketAux k (k + 1) 0

theorem triangle_gt_self (k : Nat) : k < triangle (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [triangle_succ]
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ih)
      (Nat.lt_add_of_pos_right (Nat.succ_pos (k + 1)))

theorem bucketAux_succ_le (k fuel w : Nat)
    (h : triangle (w + 1) ≤ k) :
    bucketAux k (fuel + 1) w = bucketAux k fuel (w + 1) := by
  simp [bucketAux, h]

theorem bucketAux_succ_stop (k fuel w : Nat)
    (h : ¬ triangle (w + 1) ≤ k) :
    bucketAux k (fuel + 1) w = w := by
  simp [bucketAux, h]

theorem bucketAux_spec (k fuel w : Nat)
    (hlo : triangle w ≤ k)
    (hhi : k < triangle (w + fuel + 1)) :
    triangle (bucketAux k fuel w) ≤ k ∧
      k < triangle (bucketAux k fuel w + 1) := by
  induction fuel generalizing w with
  | zero =>
    simp [bucketAux]
    exact ⟨hlo, by simpa using hhi⟩
  | succ fuel ih =>
    by_cases hstep : triangle (w + 1) ≤ k
    · rw [bucketAux_succ_le k fuel w hstep]
      apply ih
      · exact hstep
      · have : w + (fuel + 1) + 1 = (w + 1) + fuel + 1 := by
          rw [Nat.add_assoc, Nat.add_comm fuel 1, ← Nat.add_assoc,
              Nat.add_assoc w 1 fuel, Nat.add_comm 1 fuel, ← Nat.add_assoc]
        rwa [this] at hhi
    · rw [bucketAux_succ_stop k fuel w hstep]
      exact ⟨hlo, Nat.lt_of_not_ge hstep⟩

theorem bucket_spec (k : Nat) :
    triangle (bucket k) ≤ k ∧ k < triangle (bucket k + 1) := by
  apply bucketAux_spec
  · simp [triangle]
  · have h1 : k < triangle (k + 1) := triangle_gt_self k
    have h2 : triangle (k + 1) ≤ triangle (k + 1 + 1) :=
      triangle_le_of_le (Nat.le_succ _)
    have h3 : k < triangle (k + 2) := Nat.lt_of_lt_of_le h1 h2
    have : 0 + (k + 1) + 1 = k + 2 := by
      rw [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 1]
    rwa [this]

theorem pair_le_left (n m : Nat) : n ≤ pairCode n m := by
  have htri : n ≤ triangle (n + m) := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have h2 : 2 ≤ n + 1 + m + 1 := by
        have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
        have h1' : 1 ≤ n + 1 + m := Nat.le_trans h1 (Nat.le_add_right _ _)
        exact Nat.succ_le_succ h1'
      -- n+1 ≤ triangle (n+1+m)  iff  (n+1)*2 ≤ (n+1+m)*(n+1+m+1)
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      have hleft : (n + 1) * 2 ≤ (n + 1 + m) * 2 :=
        Nat.mul_le_mul_right 2 (Nat.le_add_right (n + 1) m)
      have hright : (n + 1 + m) * 2 ≤ (n + 1 + m) * (n + 1 + m + 1) :=
        Nat.mul_le_mul_left (n + 1 + m) h2
      exact Nat.le_trans hleft hright
  exact Nat.le_trans htri (Nat.le_add_right _ _)

theorem exists_pairCode (k : Nat) : ∃ n m, pairCode n m = k := by
  let w := bucket k
  have hle := (bucket_spec k).1
  have hlt := (bucket_spec k).2
  refine ⟨w - (k - triangle w), k - triangle w, ?_⟩
  have hlt' : k < triangle w + w + 1 := by
    have : k < triangle w + (w + 1) := by
      rw [← triangle_succ]; exact hlt
    rwa [← Nat.add_assoc] at this
  have hk : k ≤ triangle w + w := Nat.lt_succ_iff.mp hlt'
  have hm : k - triangle w ≤ w :=
    Nat.le_of_add_le_add_left (by
      rw [Nat.add_sub_of_le hle]
      exact hk)
  have hw : w - (k - triangle w) + (k - triangle w) = w := Nat.sub_add_cancel hm
  change triangle (w - (k - triangle w) + (k - triangle w)) + (k - triangle w) = k
  rw [hw, Nat.add_sub_of_le hle]


/- ----------------------------------------------------------------
   The concrete carrier: `Pω = Nat → Prop`.
   ---------------------------------------------------------------- -/

/-- **Scott 1976, §1.** `Pω = {x | x ⊆ ω}`, as predicates on `Nat`. -/
abbrev Pomega := Nat → Prop

def Subset (x y : Pomega) : Prop := ∀ k, x k → y k

theorem pomega_ext {x y : Pomega} (h : ∀ k, x k ↔ y k) : x = y :=
  funext fun k => propext (h k)

theorem subset_e_self (n : Nat) : Subset (e n) (e n) := fun _ h => h

theorem subset_e_or_left (n m : Nat) : Subset (e n) (e (n ||| m)) := by
  intro k hk
  exact (e_or n m k).mpr (Or.inl hk)

theorem subset_e_or_right (n m : Nat) : Subset (e m) (e (n ||| m)) := by
  intro k hk
  exact (e_or n m k).mpr (Or.inr hk)

theorem e_or_of_subset {n m : Nat} {x : Pomega}
    (hn : Subset (e n) x) (hm : Subset (e m) x) : Subset (e (n ||| m)) x := by
  intro k hk
  cases (e_or n m k).mp hk with
  | inl h => exact hn k h
  | inr h => exact hm k h

theorem exists_e_mem {x : Pomega} {k : Nat} (hk : x k) :
    ∃ n, Subset (e n) x ∧ e n k :=
  ⟨2 ^ k,
    fun i hi => by
      have : i = k := (e_pow2 k i).mp hi
      exact this ▸ hk,
    (e_pow2 k k).mpr rfl⟩

/-- **Scott 1976, §1.** A basic neighbourhood is `{x | e n ⊆ x}`. -/
def basicNhhd (n : Nat) : Pomega → Prop := fun x => Subset (e n) x

/-- Open = finite character: `x ∈ U` iff some finite `e n ⊆ x` is already in `U`. -/
def IsScottOpen (U : Pomega → Prop) : Prop :=
  ∀ x, U x → ∃ n, Subset (e n) x ∧ ∀ y, Subset (e n) y → U y

theorem isScottOpen_basic (n : Nat) : IsScottOpen (basicNhhd n) := by
  intro x hx
  exact ⟨n, hx, fun _ hy => hy⟩

theorem isScottOpen_isUpper {U : Pomega → Prop} (hU : IsScottOpen U)
    {x y : Pomega} (hx : U x) (hxy : Subset x y) : U y := by
  obtain ⟨n, hn, hsub⟩ := hU x hx
  exact hsub y (fun k hk => hxy k (hn k hk))

theorem memOpen_isScottOpen (k : Nat) : IsScottOpen (fun z => z k) := by
  intro z hz
  refine ⟨2 ^ k, ?_, ?_⟩
  · intro i hi
    have : i = k := (e_pow2 k i).mp hi
    exact this ▸ hz
  · intro w hw
    exact hw k ((e_pow2 k k).mpr rfl)

def pomegaTop : TopologicalSpace Pomega where
  isOpen := IsScottOpen
  openEmpty := by
    intro x hx
    exact False.elim hx
  openFull := by
    intro _ _
    exact ⟨0, fun k hk => (e_zero k hk).elim, fun _ _ => trivial⟩
  openUnion := by
    intro _ U hU x hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨n, hn, hsub⟩ := hU i x hi
    exact ⟨n, hn, fun y hy => ⟨i, hsub y hy⟩⟩
  openInter := by
    intro U W hU hW x hx
    obtain ⟨n, hn, hnU⟩ := hU x hx.1
    obtain ⟨m, hm, hmW⟩ := hW x hx.2
    refine ⟨n ||| m, e_or_of_subset hn hm, ?_⟩
    intro y hy
    exact ⟨hnU y (fun k hk => hy k (subset_e_or_left n m k hk)),
           hmW y (fun k hk => hy k (subset_e_or_right n m k hk))⟩

/-- On `Pω` the specialization order is inclusion. -/
theorem pomega_leq_iff_subset (x y : Pomega) : pomegaTop.leq x y ↔ Subset x y := by
  constructor
  · intro h k hk
    exact h (fun z => z k) (memOpen_isScottOpen k) hk
  · intro h U hU hx
    exact isScottOpen_isUpper hU hx h

theorem continuous_monotone {f : Pomega → Pomega}
    (hf : pomegaTop.continuous f) {x y : Pomega} (hxy : Subset x y) :
    Subset (f x) (f y) := by
  intro k hk
  have hpre : IsScottOpen (fun z => f z k) := hf (fun z => z k) (memOpen_isScottOpen k)
  exact isScottOpen_isUpper hpre hk hxy

/-- **Scott 1976, §1.** `f` is continuous iff `f(x) = ⋃ {f(e n) | e n ⊆ x}`. -/
def IsScottContinuous (f : Pomega → Pomega) : Prop :=
  ∀ x m, f x m ↔ ∃ n, Subset (e n) x ∧ f (e n) m

theorem scottContinuous_monotone {f : Pomega → Pomega}
    (hf : IsScottContinuous f) {x y : Pomega} (h : Subset x y) :
    Subset (f x) (f y) := by
  intro m hm
  obtain ⟨n, hn, hmn⟩ := (hf x m).mp hm
  exact (hf y m).mpr ⟨n, fun k hk => h k (hn k hk), hmn⟩

theorem isScottContinuous_of_continuous {f : Pomega → Pomega}
    (hf : pomegaTop.continuous f) : IsScottContinuous f := by
  intro x m
  constructor
  · intro hm
    have hpre : IsScottOpen (fun z => f z m) := hf (fun z => z m) (memOpen_isScottOpen m)
    obtain ⟨n, hn, hsub⟩ := hpre x hm
    exact ⟨n, hn, hsub (e n) (subset_e_self n)⟩
  · intro ⟨n, hn, hmn⟩
    exact continuous_monotone hf hn m hmn

/-- Finite covering: bits of `e m` below `B` that land in `f x` are realized
    together at a single finite approximation of `x`. The goal is a `Prop`,
    so existential witnesses may be combined without Choice. -/
theorem exists_e_cover_below {f : Pomega → Pomega} (hf : IsScottContinuous f)
    {x : Pomega} (m B : Nat)
    (h : ∀ k, k < B → e m k → f x k) :
    ∃ n, Subset (e n) x ∧ ∀ k, k < B → e m k → f (e n) k := by
  induction B with
  | zero =>
    exact ⟨0, fun k hk => (e_zero k hk).elim, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ B ih =>
    obtain ⟨n, hn, hcov⟩ := ih (fun k hk hbit => h k (Nat.lt_succ_of_lt hk) hbit)
    by_cases hbit : e m B
    · obtain ⟨nB, hnB, hmB⟩ := (hf x B).mp (h B (Nat.lt_succ_self B) hbit)
      refine ⟨n ||| nB, e_or_of_subset hn hnB, ?_⟩
      intro k hk hkm
      have hmonoN : Subset (f (e n)) (f (e (n ||| nB))) :=
        scottContinuous_monotone hf (subset_e_or_left n nB)
      have hmonoB : Subset (f (e nB)) (f (e (n ||| nB))) :=
        scottContinuous_monotone hf (subset_e_or_right n nB)
      cases (Nat.lt_succ_iff_lt_or_eq.mp hk) with
      | inl hlt => exact hmonoN k (hcov k hlt hkm)
      | inr heq =>
        subst heq
        exact hmonoB k hmB
    · refine ⟨n, hn, ?_⟩
      intro k hk hkm
      cases (Nat.lt_succ_iff_lt_or_eq.mp hk) with
      | inl hlt => exact hcov k hlt hkm
      | inr heq =>
        subst heq
        exact (hbit hkm).elim

theorem exists_e_cover_finite {f : Pomega → Pomega} (hf : IsScottContinuous f)
    {x : Pomega} {m : Nat} (hm : Subset (e m) (f x)) :
    ∃ n, Subset (e n) x ∧ Subset (e m) (f (e n)) := by
  obtain ⟨n, hn, hcov⟩ := exists_e_cover_below hf m m
    (fun k hk hbit => hm k hbit)
  refine ⟨n, hn, ?_⟩
  intro k hbit
  exact hcov k (mem_e_lt hbit) hbit

theorem continuous_of_isScottContinuous {f : Pomega → Pomega}
    (hf : IsScottContinuous f) : pomegaTop.continuous f := by
  intro U hU x hx
  obtain ⟨m, hm, hUsub⟩ := hU (f x) hx
  obtain ⟨n, hn, hmn⟩ := exists_e_cover_finite hf hm
  refine ⟨n, hn, ?_⟩
  intro y hy
  have : Subset (f (e n)) (f y) := scottContinuous_monotone hf hy
  exact hUsub (f y) (fun k hk => this k (hmn k hk))

/-- **Scott 1976, Theorem 1.1 (characterization), membership form.** -/
theorem theorem_1_1 (f : Pomega → Pomega) :
    IsScottContinuous f ↔
      ∀ x m, Subset (e m) (f x) ↔ ∃ n, Subset (e n) x ∧ Subset (e m) (f (e n)) := by
  constructor
  · intro hf x m
    constructor
    · exact exists_e_cover_finite hf
    · intro ⟨n, hn, hmn⟩ k hk
      exact scottContinuous_monotone hf hn k (hmn k hk)
  · intro h x m
    constructor
    · intro hm
      have : Subset (e (2 ^ m)) (f x) := by
        intro i hi
        have : i = m := (e_pow2 m i).mp hi
        exact this ▸ hm
      obtain ⟨n, hn, hsub⟩ := (h x (2 ^ m)).mp this
      exact ⟨n, hn, hsub m ((e_pow2 m m).mpr rfl)⟩
    · intro ⟨n, hn, hmn⟩
      have : Subset (e (2 ^ m)) (f (e n)) := by
        intro i hi
        have : i = m := (e_pow2 m i).mp hi
        exact this ▸ hmn
      have : Subset (e (2 ^ m)) (f x) := (h x (2 ^ m)).mpr ⟨n, hn, this⟩
      exact this m ((e_pow2 m m).mpr rfl)

theorem scottContinuous_iff_continuous (f : Pomega → Pomega) :
    IsScottContinuous f ↔ pomegaTop.continuous f :=
  ⟨continuous_of_isScottContinuous, isScottContinuous_of_continuous⟩


/- ----------------------------------------------------------------
   Graph and fun — Scott 1976, Theorem 1.2
   ---------------------------------------------------------------- -/

/-- **Scott 1976, §1.** `graph(f) = {(n, m) | m ∈ f(e n)}`. -/
def graph (f : Pomega → Pomega) : Pomega :=
  fun p => ∃ n m, p = pairCode n m ∧ f (e n) m

/-- **Scott 1976, §1 / Table 2.** `fun(u)(x) = {m | ∃ e n ⊆ x. (n, m) ∈ u}`. -/
def funOf (u : Pomega) (x : Pomega) : Pomega :=
  fun m => ∃ n, Subset (e n) x ∧ u (pairCode n m)

theorem mem_graph {f : Pomega → Pomega} {p : Nat} :
    graph f p ↔ ∃ n m, p = pairCode n m ∧ f (e n) m := Iff.rfl

theorem mem_funOf {u x : Pomega} {m : Nat} :
    funOf u x m ↔ ∃ n, Subset (e n) x ∧ u (pairCode n m) := Iff.rfl

theorem funOf_isScottContinuous (u : Pomega) : IsScottContinuous (funOf u) := by
  intro x m
  constructor
  · intro ⟨n, hn, hp⟩
    exact ⟨n, hn, ⟨n, subset_e_self n, hp⟩⟩
  · intro ⟨n, hn, ⟨k, hk, hp⟩⟩
    exact ⟨k, fun i hi => hn i (hk i hi), hp⟩

/-- **Scott 1976, Theorem 1.2 (i).** `fun(graph(f)) = f` when `f` is continuous. -/
theorem theorem_1_2_i {f : Pomega → Pomega} (hf : IsScottContinuous f) :
    ∀ x, funOf (graph f) x = f x := by
  intro x
  apply pomega_ext
  intro m
  constructor
  · intro ⟨n, hn, hp⟩
    obtain ⟨n', m', heq, hm'⟩ := hp
    obtain ⟨rfl, rfl⟩ := pairCode_inj heq
    exact scottContinuous_monotone hf hn m hm'
  · intro hm
    obtain ⟨n, hn, hmn⟩ := (hf x m).mp hm
    exact ⟨n, hn, ⟨n, m, rfl, hmn⟩⟩

/-- **Scott 1976, Theorem 1.2 (ii).** `u ⊆ graph(fun(u))`. -/
theorem theorem_1_2_ii (u : Pomega) : Subset u (graph (funOf u)) := by
  intro p hp
  obtain ⟨n, m, rfl⟩ := exists_pairCode p
  exact ⟨n, m, rfl, ⟨n, subset_e_self n, hp⟩⟩

/-- Downward closure in the finite-set argument: the graphs. -/
def IsGraph (u : Pomega) : Prop :=
  ∀ ⦃k m n⦄, u (pairCode k m) → Subset (e k) (e n) → u (pairCode n m)

/-- **Scott 1976, Theorem 1.2 (iii).** -/
theorem theorem_1_2_iii (u : Pomega) :
    (∀ p, graph (funOf u) p ↔ u p) ↔ IsGraph u := by
  constructor
  · intro heq k m n hkm hkn
    have hmem : graph (funOf u) (pairCode k m) := (heq _).mpr hkm
    obtain ⟨k', m', hp, hmfun⟩ := hmem
    obtain ⟨hk, hm⟩ := pairCode_inj hp
    subst hk; subst hm
    obtain ⟨j, hj, hpj⟩ := hmfun
    have : graph (funOf u) (pairCode n m) :=
      ⟨n, m, rfl, ⟨j, fun i hi => hkn i (hj i hi), hpj⟩⟩
    exact (heq _).mp this
  · intro hu p
    constructor
    · intro hp
      obtain ⟨n, m, rfl, ⟨k, hk, hkm⟩⟩ := hp
      exact hu hkm hk
    · intro hp
      exact theorem_1_2_ii u p hp

/-- Abstraction: `λ x. τ` as a graph (Table 2). -/
def lam (τ : Pomega → Pomega) : Pomega := graph τ

/-- **Scott 1976, (β) for continuous `τ`.** `(λ x. τ)(y) = τ[y/x]`. -/
theorem beta {τ : Pomega → Pomega} (hτ : IsScottContinuous τ) (y : Pomega) :
    funOf (lam τ) y = τ y :=
  theorem_1_2_i hτ y

/-- The graph retraction `u ↦ graph(fun(u))`. -/
def retractFun (u : Pomega) : Pomega := graph (funOf u)

theorem retractFun_idem (u : Pomega) : retractFun (retractFun u) = retractFun u := by
  apply pomega_ext
  intro p
  constructor
  · intro hp
    -- graph(fun(graph(fun u))) ⊆ graph(fun u), using 1.2(i) on the continuous map fun u
    have hf : IsScottContinuous (funOf u) := funOf_isScottContinuous u
    have hfun := theorem_1_2_i hf
    obtain ⟨n, m, rfl, hm⟩ := hp
    have : funOf u (e n) m := by
      rw [← hfun (e n)]
      exact hm
    exact ⟨n, m, rfl, this⟩
  · intro hp
    exact theorem_1_2_ii (retractFun u) p hp


/- ----------------------------------------------------------------
   Least fixed points — Scott 1976, Theorem 1.4
   ---------------------------------------------------------------- -/

def botElem : Pomega := fun _ => False

def iter (f : Pomega → Pomega) : Nat → Pomega
  | 0     => botElem
  | n + 1 => f (iter f n)

/-- **Scott 1976, Theorem 1.4.** `fix(f) = ⋃ { f^n(∅) | n ∈ ω }`. -/
def fix (f : Pomega → Pomega) : Pomega :=
  fun m => ∃ n, iter f n m

theorem iter_subset_succ {f : Pomega → Pomega} (hf : IsScottContinuous f) :
    ∀ n, Subset (iter f n) (iter f (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    exact (hm : False).elim
  | succ n ih =>
    exact scottContinuous_monotone hf ih

theorem iter_subset_of_le {f : Pomega → Pomega} (hf : IsScottContinuous f)
    {i j : Nat} (h : i ≤ j) : Subset (iter f i) (iter f j) := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun m hm => iter_subset_succ hf _ m (ih m hm)

theorem exists_iter_cover {f : Pomega → Pomega} (hf : IsScottContinuous f)
    {n : Nat} (h : Subset (e n) (fix f)) :
    ∃ k, Subset (e n) (iter f k) := by
  have cover : ∀ B, (∀ i, i < B → e n i → ∃ k, iter f k i) →
      ∃ k, ∀ i, i < B → e n i → iter f k i := by
    intro B
    induction B with
    | zero =>
      intro _
      exact ⟨0, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ B ihB =>
      intro hB
      obtain ⟨k, hk⟩ := ihB (fun i hi hbit => hB i (Nat.lt_succ_of_lt hi) hbit)
      by_cases hbit : e n B
      · obtain ⟨kB, hkB⟩ := hB B (Nat.lt_succ_self B) hbit
        refine ⟨k + kB, ?_⟩
        intro i hi hbi
        cases (Nat.lt_succ_iff_lt_or_eq.mp hi) with
        | inl hlt =>
          exact iter_subset_of_le hf (Nat.le_add_right k kB) i (hk i hlt hbi)
        | inr heq =>
          subst heq
          exact iter_subset_of_le hf (Nat.le_add_left kB k) i hkB
      · refine ⟨k, ?_⟩
        intro i hi hbi
        cases (Nat.lt_succ_iff_lt_or_eq.mp hi) with
        | inl hlt => exact hk i hlt hbi
        | inr heq => subst heq; exact (hbit hbi).elim
  obtain ⟨k, hk⟩ := cover n (fun i _ hbit => h i hbit)
  exact ⟨k, fun i hi => hk i (mem_e_lt hi) hi⟩

theorem fix_is_fixed {f : Pomega → Pomega} (hf : IsScottContinuous f) :
    ∀ m, f (fix f) m ↔ fix f m := by
  intro m
  constructor
  · intro hm
    obtain ⟨n, hn, hmn⟩ := (hf (fix f) m).mp hm
    obtain ⟨k, hk⟩ := exists_iter_cover hf hn
    have : iter f (k + 1) m := scottContinuous_monotone hf hk m hmn
    exact ⟨k + 1, this⟩
  · intro ⟨n, hn⟩
    -- iter n ⊆ fix, so f(iter n) ⊆ f(fix); but f(iter n) = iter (n+1) for n, 
    -- except iter 0 = bot, f bot = iter 1.
    cases n with
    | zero => exact (hn : False).elim
    | succ n =>
      have hsub : Subset (iter f n) (fix f) := fun i hi => ⟨n, hi⟩
      exact scottContinuous_monotone hf hsub m hn

theorem fix_least {f : Pomega → Pomega} (hf : IsScottContinuous f)
    {x : Pomega} (hx : ∀ m, f x m ↔ x m) : Subset (fix f) x := by
  intro m hm
  obtain ⟨n, hn⟩ := hm
  have iter_sub : ∀ n, Subset (iter f n) x := by
    intro n
    induction n with
    | zero => intro i hi; exact (hi : False).elim
    | succ n ih =>
      intro i hi
      exact (hx i).mp (scottContinuous_monotone hf ih i hi)
  exact iter_sub n m hn

/-- **Scott 1976, Theorem 1.4.** Every continuous `f` has a least fixed point. -/
theorem theorem_1_4 {f : Pomega → Pomega} (hf : IsScottContinuous f) :
    (∀ m, f (fix f) m ↔ fix f m) ∧
      ∀ x, (∀ m, f x m ↔ x m) → Subset (fix f) x :=
  ⟨fix_is_fixed hf, fun _ hx => fix_least hf hx⟩


/- ----------------------------------------------------------------
   A worked witness: `Nat → Prop` as Pω itself
   ---------------------------------------------------------------- -/

theorem pomega_t0 (x y : Pomega)
    (h : ∀ U, pomegaTop.isOpen U → (U x ↔ U y)) : x = y := by
  apply pomega_ext
  intro k
  exact h (fun z => z k) (memOpen_isScottOpen k)

theorem pomega_elemCpt (n : Nat) :
    pomegaTop.compact (fun x => pomegaTop.leq (e n) x) := by
  intro ι U hU hcov
  have hen : pomegaTop.leq (e n) (e n) :=
    (pomega_leq_iff_subset (e n) (e n)).mpr (subset_e_self n)
  obtain ⟨i, hi⟩ := hcov (e n) hen
  refine ⟨1, fun _ => i, ?_⟩
  intro x hx
  have hsub : Subset (e n) x := (pomega_leq_iff_subset (e n) x).mp hx
  have hopen : IsScottOpen (U i) := hU i
  exact ⟨0, isScottOpen_isUpper hopen hi hsub⟩

def pomegaFoundations : POmegaFoundations Pomega where
  toTopologicalSpace := pomegaTop
  t0 := pomega_t0
  elem := e
  elemOpen := by
    intro n x hx
    have : Subset (e n) x := (pomega_leq_iff_subset (e n) x).mp hx
    refine ⟨n, this, ?_⟩
    intro y hy
    exact (pomega_leq_iff_subset (e n) y).mpr hy
  elemCpt := pomega_elemCpt
  elemGen := by
    intro U hU x hx
    obtain ⟨n, hn, hsub⟩ := hU x hx
    refine ⟨n, (pomega_leq_iff_subset (e n) x).mpr hn, ?_⟩
    intro y hy
    exact hsub y ((pomega_leq_iff_subset (e n) y).mp hy)
  elemCap := by
    intro m n
    refine ⟨m ||| n, ?_⟩
    intro x
    constructor
    · intro ⟨hm, hn⟩
      have hm' : Subset (e m) x := (pomega_leq_iff_subset (e m) x).mp hm
      have hn' : Subset (e n) x := (pomega_leq_iff_subset (e n) x).mp hn
      exact (pomega_leq_iff_subset (e (m ||| n)) x).mpr (e_or_of_subset hm' hn')
    · intro h
      have h' : Subset (e (m ||| n)) x := (pomega_leq_iff_subset (e (m ||| n)) x).mp h
      exact ⟨(pomega_leq_iff_subset (e m) x).mpr
               (fun k hk => h' k (subset_e_or_left m n k hk)),
             (pomega_leq_iff_subset (e n) x).mpr
               (fun k hk => h' k (subset_e_or_right m n k hk))⟩
  pairCode := pairCode
  pairInj := fun _ _ _ _ h => pairCode_inj h
  pairSurj := exists_pairCode
  graph := graph
  apply := funOf
  graphFun := by
    intro f hf x
    exact theorem_1_2_i (isScottContinuous_of_continuous hf) x
  funGraph := by
    intro u
    exact (pomega_leq_iff_subset u (graph (funOf u))).mpr (theorem_1_2_ii u)
  bot := botElem
  botAx := by
    intro U hU hbot x
    exact isScottOpen_isUpper hU hbot (fun k hk => (hk : False).elim)

/-- Inclusion is a genuine order: `{0} ⊈ ∅`. -/
example : Subset botElem (e (2 ^ 0)) ∧ ¬ Subset (e (2 ^ 0)) botElem :=
  ⟨fun _ h => h.elim, fun h => h 0 ((e_pow2 0 0).mpr rfl)⟩

/-- β-conversion on the identity graph. -/
example (y : Pomega) : funOf (lam (fun z => z)) y = y :=
  beta (fun _ m =>
    ⟨fun hm => ⟨2 ^ m, fun i hi => ((e_pow2 m i).mp hi) ▸ hm,
                  (e_pow2 m m).mpr rfl⟩,
     fun ⟨_, hn, hmn⟩ => hn m hmn⟩) y

-- Axiom audit. The concrete topology, continuity, graph/fun, β and the
-- least-fixed-point theorem are free of `Classical.choice`.
-- `propext` and `Quot.sound` enter through `funext`/`propext` when a
-- theorem identifies two elements of `Pω` as functions `Nat → Prop`.
-- L3 uses `Classical.em`, hence `[propext, Classical.choice, Quot.sound]`.
#print axioms pomegaTop
#print axioms theorem_1_2_i
#print axioms beta
#print axioms theorem_1_4
#print axioms pomegaFoundations
#print axioms L3
