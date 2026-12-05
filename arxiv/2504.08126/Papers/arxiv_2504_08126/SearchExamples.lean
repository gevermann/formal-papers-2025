module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Meyer, "The nature of loops in
   programming", arXiv:2504.08126, https://arxiv.org/abs/2504.08126. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Union
public import Papers.arxiv_2504_08126.Catalog
public import Papers.arxiv_2504_08126.Defs
public import Papers.arxiv_2504_08126.Theory

import Mathlib.Data.Nat.GCD.Basic

/-!
# Loop Examples: Euclid's GCD, Sequential Search, General Search, and Binary Search (§5.1–§5.3)

This module formalizes Sections 5.1, 5.2, and 5.3 (plus the concrete binary search algorithm
previewed in §1 / Figure 1) of Bertrand Meyer, *"The nature of loops in programming"*
(`arXiv:2504.08126`) as `NoetherianLoop` instances verified via `NoetherianLoop.termination` and
`NoetherianLoop.correctness`:

- §5.1: Euclid's subtraction gcd algorithm under both `[MAXINT]` and `[INTSUM]`.
- §5.2: Sequential search on `t[1..n]` under `[SUBINTERVAL]`.
- §5.3 (Model 1): General decreasing-interval search under `[SUPINTERVAL]`, including a
  counterexample clarifying the literal exit condition `I = ∅ ∨ x ∈ t[I]` and a concrete
  deterministic binary search seed for monotone arrays.
- §5.3 (Model 2): General increasing-set-of-intervals search under `[INTERVALSUBSET]`.
-/

public section

namespace Papers.arxiv_2504_08126

universe u

/-! ### Shared 1-indexed array slice helpers (§5) -/

/-- The full 1-indexed interval `1..n` for an array of length `n`. -/
def fullInterval (n : ℕ) : IntInterval :=
  ⟨1, n, by omega⟩

/-- Length of `fullInterval n` is `n`. -/
theorem fullInterval_length (n : ℕ) : (fullInterval n).length = n := by
  have h := (fullInterval n).length_coe
  change ((fullInterval n).length : ℤ) = (n : ℤ) + 1 - 1 at h
  omega

/-- `fullInterval n` belongs to `SubintervalsOf 1 n`. -/
theorem fullInterval_mem_subintervalsOf (n : ℕ) :
    fullInterval n ∈ IntInterval.SubintervalsOf 1 n :=
  IntInterval.mem_subintervalsOf_iff.mpr ⟨le_rfl, le_rfl⟩

/-- Membership in `(fullInterval n).toFinset`. -/
theorem mem_fullInterval_toFinset_iff {n : ℕ} {z : ℤ} :
    z ∈ (fullInterval n).toFinset ↔ 1 ≤ z ∧ z ≤ (n : ℤ) :=
  IntInterval.mem_toFinset_iff (fullInterval n)

/-- Membership of `x` in the 1-indexed slice `t[I]` of an array `t : Fin n → α`. -/
def memSlice {α : Type u} {n : ℕ} (t : Fin n → α) (I : IntInterval) (x : α) : Prop :=
  ∃ i : Fin n, (i.val : ℤ) + 1 ∈ I.toFinset ∧ t i = x

/-- Characterization of `memSlice`. -/
theorem memSlice_iff {α : Type u} {n : ℕ} {t : Fin n → α} {I : IntInterval} {x : α} :
    memSlice t I x ↔ ∃ i : Fin n, I.lo ≤ (i.val : ℤ) + 1 ∧ (i.val : ℤ) + 1 ≤ I.hi ∧ t i = x := by
  simp only [memSlice, IntInterval.mem_toFinset_iff, and_assoc]

/-- An empty interval contains no array elements. -/
theorem not_memSlice_of_length_eq_zero {α : Type u} {n : ℕ} {t : Fin n → α} {I : IntInterval}
    (hI : I.length = 0) (x : α) : ¬ memSlice t I x := by
  rw [memSlice_iff]
  have hlo := (I.length_eq_zero_iff).mp hI
  rintro ⟨_, h1, h2, _⟩
  omega

/-- Membership in `t[1..n]` coincides with appearing anywhere in `t`. -/
theorem memSlice_fullInterval_iff {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) :
    memSlice t (fullInterval n) x ↔ ∃ i : Fin n, t i = x := by
  rw [memSlice_iff]
  constructor
  · rintro ⟨i, _, _, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, ?_, hi⟩
    · dsimp only [fullInterval]; omega
    · dsimp only [fullInterval]; omega

/-! ### Section 5.1: Euclid's gcd algorithm -/

/-- State domain `X` for Euclid's gcd algorithm: pairs `(m, n)` of positive integers with
`gcd m n = gcd a b` (§5.1). -/
def euclidDomain (a b : ℕ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ Nat.gcd p.1 p.2 = Nat.gcd a b}

/-- Body relation `b` for Euclid's subtraction gcd algorithm (§5.1). -/
def euclidBody (a b : ℕ) (p q : ℕ × ℕ) : Prop :=
  p ∈ euclidDomain a b ∧ p.1 ≠ p.2 ∧
    q = if p.1 > p.2 then (p.1 - p.2, p.2) else (p.1, p.2 - p.1)

/-- Restricted `[MAXINT]` order on `euclidDomain a b` (§5.1). -/
def euclidOrderMax (a b : ℕ) (p q : ℕ × ℕ) : Prop :=
  p ∈ euclidDomain a b ∧ q ∈ euclidDomain a b ∧ max p.1 p.2 > max q.1 q.2

/-- Restricted `[INTSUM]` order on `euclidDomain a b` (§5.1). -/
def euclidOrderSum (a b : ℕ) (p q : ℕ × ℕ) : Prop :=
  p ∈ euclidDomain a b ∧ q ∈ euclidDomain a b ∧ p.1 + p.2 > q.1 + q.2

private lemma euclid_gcd_le_left {a b : ℕ} {p : ℕ × ℕ} (hp : p ∈ euclidDomain a b) :
    Nat.gcd a b ≤ p.1 := by
  rw [← hp.2.2]
  exact Nat.le_of_dvd hp.1 (Nat.gcd_dvd_left p.1 p.2)

private lemma euclid_gcd_le_right {a b : ℕ} {p : ℕ × ℕ} (hp : p ∈ euclidDomain a b) :
    Nat.gcd a b ≤ p.2 := by
  rw [← hp.2.2]
  exact Nat.le_of_dvd hp.2.1 (Nat.gcd_dvd_right p.1 p.2)

private lemma euclidBody_step_mem {a b : ℕ} {p q : ℕ × ℕ} (h : euclidBody a b p q) :
    q ∈ euclidDomain a b := by
  rcases h with ⟨⟨hm, hn, hgcd⟩, hne, rfl⟩
  by_cases hgt : p.1 > p.2
  · simp only [hgt, ↓reduceIte]
    refine ⟨by omega, hn, ?_⟩
    rw [Nat.gcd_sub_self_left (Nat.le_of_lt hgt), hgcd]
  · simp only [hgt, ↓reduceIte]
    refine ⟨hm, by omega, ?_⟩
    rw [Nat.gcd_sub_self_right (by omega), hgcd]

private lemma euclidBody_seed_max (a b : ℕ) : IsSeed (euclidBody a b) (euclidOrderMax a b) := by
  rw [isSeed_iff]
  refine ⟨?_, ?_⟩
  · intro p q h
    have hq := euclidBody_step_mem h
    rcases h with ⟨hp, hne, rfl⟩
    refine ⟨hp, hq, ?_⟩
    by_cases hgt : p.1 > p.2
    · simp only [hgt, ↓reduceIte]
      have hm := hp.1
      have hn := hp.2.1
      omega
    · simp only [hgt, ↓reduceIte]
      have hm := hp.1
      have hn := hp.2.1
      omega
  · ext p
    constructor
    · rintro ⟨q, h⟩
      have hq := euclidBody_step_mem h
      rcases h with ⟨hp, hne, rfl⟩
      refine ⟨_, hp, hq, ?_⟩
      by_cases hgt : p.1 > p.2
      · simp only [hgt, ↓reduceIte]
        have hm := hp.1
        have hn := hp.2.1
        omega
      · simp only [hgt, ↓reduceIte]
        have hm := hp.1
        have hn := hp.2.1
        omega
    · rintro ⟨q, hp, hq, hmax⟩
      have hne : p.1 ≠ p.2 := by
        intro heq
        have h1 : p.1 = Nat.gcd a b := by
          have := hp.2.2
          rw [heq, Nat.gcd_self] at this
          omega
        have hql := euclid_gcd_le_left hq
        have hqr := euclid_gcd_le_right hq
        omega
      exact ⟨_, hp, hne, rfl⟩

private lemma euclidBody_seed_sum (a b : ℕ) : IsSeed (euclidBody a b) (euclidOrderSum a b) := by
  rw [isSeed_iff]
  refine ⟨?_, ?_⟩
  · intro p q h
    have hq := euclidBody_step_mem h
    rcases h with ⟨hp, hne, rfl⟩
    refine ⟨hp, hq, ?_⟩
    by_cases hgt : p.1 > p.2
    · simp only [hgt, ↓reduceIte]
      have hn := hp.2.1
      omega
    · simp only [hgt, ↓reduceIte]
      have hm := hp.1
      omega
  · ext p
    constructor
    · rintro ⟨q, h⟩
      have hq := euclidBody_step_mem h
      rcases h with ⟨hp, hne, rfl⟩
      refine ⟨_, hp, hq, ?_⟩
      by_cases hgt : p.1 > p.2
      · simp only [hgt, ↓reduceIte]
        have hn := hp.2.1
        omega
      · simp only [hgt, ↓reduceIte]
        have hm := hp.1
        omega
    · rintro ⟨q, hp, hq, hsum⟩
      have hne : p.1 ≠ p.2 := by
        intro heq
        have h1 : p.1 = Nat.gcd a b := by
          have := hp.2.2
          rw [heq, Nat.gcd_self] at this
          omega
        have hql := euclid_gcd_le_left hq
        have hqr := euclid_gcd_le_right hq
        omega
      exact ⟨_, hp, hne, rfl⟩

/-- Euclid's subtraction gcd algorithm as a `NoetherianLoop` using `[MAXINT]` (§5.1). -/
def euclidLoopMax (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : NoetherianLoop (ℕ × ℕ) where
  domain := euclidDomain a b
  domain_nonempty := ⟨(a, b), ha, hb, rfl⟩
  order := {p | euclidOrderMax a b p.1 p.2}
  order_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  order_strict :=
    { irrefl := fun _ h ↦ lt_irrefl _ h.2.2
      trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2.1, lt_trans h₂.2.2 h₁.2.2⟩ }
  order_noetherian :=
    isNoetherian_subrel isNoetherianOrder_maxInt.noetherian fun _ _ h ↦ h.2.2
  init := {p | p.2 = (a, b)}
  init_cod := by rintro p ⟨_, rfl⟩; exact ⟨ha, hb, rfl⟩
  body := {p | euclidBody a b p.1 p.2}
  body_seed := euclidBody_seed_max a b

/-- Euclid's subtraction gcd algorithm as a `NoetherianLoop` using `[INTSUM]` (§5.1). -/
def euclidLoopSum (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : NoetherianLoop (ℕ × ℕ) where
  domain := euclidDomain a b
  domain_nonempty := ⟨(a, b), ha, hb, rfl⟩
  order := {p | euclidOrderSum a b p.1 p.2}
  order_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  order_strict :=
    { irrefl := fun _ h ↦ lt_irrefl _ h.2.2
      trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2.1, lt_trans h₂.2.2 h₁.2.2⟩ }
  order_noetherian :=
    isNoetherian_subrel isNoetherianOrder_intSum.noetherian fun _ _ h ↦ h.2.2
  init := {p | p.2 = (a, b)}
  init_cod := by rintro p ⟨_, rfl⟩; exact ⟨ha, hb, rfl⟩
  body := {p | euclidBody a b p.1 p.2}
  body_seed := euclidBody_seed_sum a b

/-- Exit condition of Euclid's gcd loop is `m = n` (§5.1). -/
theorem euclidLoopMax_exitCond_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {p : ℕ × ℕ} :
    p ∈ (euclidLoopMax a b ha hb).exitCond ↔ p ∈ euclidDomain a b ∧ p.1 = p.2 := by
  rw [(euclidLoopMax a b ha hb).mem_exitCond_iff]
  change (p ∈ euclidDomain a b ∧ ¬ ∃ q, euclidBody a b p q) ↔ p ∈ euclidDomain a b ∧ p.1 = p.2
  constructor
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, ?_⟩
    by_contra hne
    exact hnot ⟨_, hp, hne, rfl⟩
  · rintro ⟨hp, heq⟩
    refine ⟨hp, ?_⟩
    rintro ⟨_, _, hne, _⟩
    exact hne heq

/-- Total correctness and uniqueness of Euclid's gcd loop (§5.1): from any starting state, it
terminates at the unique state `(gcd a b, gcd a b)` satisfying `m = n = gcd a b`. -/
theorem euclidLoopMax_total_correct {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s₀ : ℕ × ℕ) :
    (∃! p, (euclidLoopMax a b ha hb).rel s₀ p) ∧
    ∀ p, (euclidLoopMax a b ha hb).rel s₀ p → p.1 = p.2 ∧ p.1 = Nat.gcd a b := by
  have hpost : ∀ p, (euclidLoopMax a b ha hb).rel s₀ p → p.1 = p.2 ∧ p.1 = Nat.gcd a b := by
    intro p hp
    obtain ⟨_, _, _, _, _, _, hexit⟩ := (euclidLoopMax a b ha hb).correctness hp
    obtain ⟨hdom, heq⟩ := (euclidLoopMax_exitCond_iff ha hb).mp hexit
    have hgcd := hdom.2.2
    rw [heq, Nat.gcd_self] at hgcd
    exact ⟨heq, by omega⟩
  have hterm : ∃ p, (euclidLoopMax a b ha hb).rel s₀ p :=
    (euclidLoopMax a b ha hb).termination ⟨(a, b), rfl⟩
  have hdet : IsDeterministic (euclidLoopMax a b ha hb).rel := by
    apply (euclidLoopMax a b ha hb).rel_isDeterministic
    · rw [isDeterministic_iff]; intro _ _ _ h₁ h₂; exact h₁.trans h₂.symm
    · rw [isDeterministic_iff]; intro _ _ _ h₁ h₂; exact h₁.2.2.trans h₂.2.2.symm
  obtain ⟨p, hp⟩ := hterm
  exact ⟨⟨p, hp, fun q hq ↦ isDeterministic_iff.mp hdet s₀ q p hq hp⟩, hpost⟩

/-- Total correctness of Euclid's gcd loop under `[INTSUM]` (§5.1): identical output
`m = n = gcd a b`. -/
theorem euclidLoopSum_total_correct {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s₀ : ℕ × ℕ) :
    (∃ p, (euclidLoopSum a b ha hb).rel s₀ p) ∧
    ∀ p, (euclidLoopSum a b ha hb).rel s₀ p → p.1 = p.2 ∧ p.1 = Nat.gcd a b := by
  refine ⟨(euclidLoopSum a b ha hb).termination ⟨(a, b), rfl⟩, fun p hp ↦ ?_⟩
  obtain ⟨_, _, _, _, hm_dom, _, hexit⟩ := (euclidLoopSum a b ha hb).correctness hp
  have hnot : ¬ ∃ q, euclidBody a b p q := ((euclidLoopSum a b ha hb).mem_exitCond_iff.mp hexit).2
  have heq : p.1 = p.2 := by
    by_contra hne
    exact hnot ⟨_, hm_dom, hne, rfl⟩
  have hgcd := hm_dom.2.2
  rw [heq, Nat.gcd_self] at hgcd
  exact ⟨heq, by omega⟩

/-- Concrete non-vacuity witness for §5.1: Euclid's loop on `(12, 8)` yields `(4, 4)`. -/
theorem euclidLoop_witness_12_8 :
    (euclidLoopMax 12 8 (by decide) (by decide)).rel (0, 0) (4, 4) := by
  obtain ⟨⟨p, hp, _⟩, hpost⟩ := euclidLoopMax_total_correct (by decide : 0 < 12) (by decide : 0 < 8)
    (0, 0)
  have ⟨h1, h2⟩ := hpost p hp
  have hgcd : Nat.gcd 12 8 = 4 := by decide
  have hp4 : p = (4, 4) := Prod.ext (by omega) (by omega)
  rwa [hp4] at hp

/-! ### Section 5.2: Sequential search in an array -/

/-- State domain `X` for sequential search (§5.2): prefix intervals `1..i` (`0 ≤ i ≤ n`) such that
`x` does not appear in `t[1..i]`. -/
def seqSearchDomain {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) : Set IntInterval :=
  {I | ∃ i : ℕ, i ≤ n ∧ I = ⟨1, i, by omega⟩ ∧ ¬ memSlice t I x}

/-- Body of sequential search (§5.2): increments `1..i` to `1..(i+1)` while staying in `X`. -/
def seqSearchBody {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) (I J : IntInterval) : Prop :=
  I ∈ seqSearchDomain t x ∧ J ∈ seqSearchDomain t x ∧ J.hi = I.hi + 1

/-- Order for sequential search (§5.2): `[SUBINTERVAL]` restricted to `seqSearchDomain t x`. -/
def seqSearchOrder {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) (I J : IntInterval) : Prop :=
  I ∈ seqSearchDomain t x ∧ J ∈ seqSearchDomain t x ∧ subIntervalRel 1 n I J

private lemma seqSearchDomain_subinterval {α : Type u} {n : ℕ} {t : Fin n → α} {x : α}
    {I : IntInterval} (hI : I ∈ seqSearchDomain t x) : I ∈ IntInterval.SubintervalsOf 1 n := by
  obtain ⟨i, hi, rfl, _⟩ := hI
  rw [IntInterval.mem_subintervalsOf_iff]
  dsimp only
  exact ⟨le_rfl, by omega⟩

private lemma seqSearchBody_seed {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) :
    IsSeed (seqSearchBody t x) (seqSearchOrder t x) := by
  rw [isSeed_iff]
  refine ⟨?_, ?_⟩
  · rintro I J ⟨hI, hJ, hhi⟩
    refine ⟨hI, hJ, subIntervalRel_iff.mpr ⟨seqSearchDomain_subinterval hI,
      seqSearchDomain_subinterval hJ, supIntervalRel_iff.mpr ?_⟩⟩
    obtain ⟨_, _, rfl, _⟩ := hI
    obtain ⟨_, _, rfl, _⟩ := hJ
    dsimp only at hhi ⊢
    exact ⟨le_rfl, by omega, Or.inr (by omega)⟩
  · ext I
    constructor
    · rintro ⟨J, hI, hJ, hhi⟩
      refine ⟨J, hI, hJ, subIntervalRel_iff.mpr ⟨seqSearchDomain_subinterval hI,
        seqSearchDomain_subinterval hJ, supIntervalRel_iff.mpr ?_⟩⟩
      obtain ⟨_, _, rfl, _⟩ := hI
      obtain ⟨_, _, rfl, _⟩ := hJ
      dsimp only at hhi ⊢
      exact ⟨le_rfl, by omega, Or.inr (by omega)⟩
    · rintro ⟨J, hI, hJ, hsub⟩
      obtain ⟨i, hi, rfl, hnotI⟩ := hI
      obtain ⟨j, hj, rfl, hnotJ⟩ := hJ
      rcases supIntervalRel_iff.mp (subIntervalRel_iff.mp hsub).2.2 with ⟨_, _, h1 | h2⟩
      · dsimp only at h1; omega
      · dsimp only at h2
        let K : IntInterval := ⟨1, (i + 1 : ℕ), by omega⟩
        have hnotK : ¬ memSlice t K x := by
          intro hmem
          apply hnotJ
          rw [memSlice_iff] at hmem ⊢
          obtain ⟨k, hk1, hk2, htk⟩ := hmem
          dsimp only [K] at hk1 hk2
          exact ⟨k, hk1, by dsimp only; omega, htk⟩
        have hK : K ∈ seqSearchDomain t x := ⟨i + 1, by omega, rfl, hnotK⟩
        exact ⟨K, ⟨i, hi, rfl, hnotI⟩, hK, by dsimp only [K]; omega⟩

/-- Sequential search as a `NoetherianLoop` using `[SUBINTERVAL]` (§5.2). -/
def seqSearchLoop {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) : NoetherianLoop IntInterval where
  domain := seqSearchDomain t x
  domain_nonempty := ⟨⟨1, 0, by omega⟩, 0, Nat.zero_le n, rfl,
    not_memSlice_of_length_eq_zero ((IntInterval.length_eq_zero_iff _).mpr rfl) x⟩
  order := {p | seqSearchOrder t x p.1 p.2}
  order_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  order_strict :=
    { irrefl := fun I h ↦ (isNoetherianOrder_subInterval 1 n).strict.irrefl I h.2.2
      trans := fun I J K h₁ h₂ ↦
        ⟨h₁.1, h₂.2.1, (isNoetherianOrder_subInterval 1 n).strict.trans I J K h₁.2.2 h₂.2.2⟩ }
  order_noetherian :=
    isNoetherian_subrel (isNoetherianOrder_subInterval 1 n).noetherian fun _ _ h ↦ h.2.2
  init := {p | p.2 = ⟨1, 0, by omega⟩}
  init_cod := by
    rintro I ⟨_, rfl⟩
    exact ⟨0, Nat.zero_le n, rfl,
      not_memSlice_of_length_eq_zero ((IntInterval.length_eq_zero_iff _).mpr rfl) x⟩
  body := {p | seqSearchBody t x p.1 p.2}
  body_seed := seqSearchBody_seed t x

/-- Exit condition of sequential search (§5.2): `i = n ∨ t[i + 1] = x`. -/
theorem seqSearchLoop_exitCond_iff {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) {i : ℕ}
    (hi : i ≤ n) (hmem : (⟨1, i, by omega⟩ : IntInterval) ∈ seqSearchDomain t x) :
    (⟨1, i, by omega⟩ : IntInterval) ∈ (seqSearchLoop t x).exitCond ↔
      i = n ∨ ∃ h : i < n, t ⟨i, h⟩ = x := by
  rw [(seqSearchLoop t x).mem_exitCond_iff]
  change ((⟨1, i, by omega⟩ : IntInterval) ∈ seqSearchDomain t x ∧
      ¬ ∃ J, seqSearchBody t x ⟨1, i, by omega⟩ J) ↔ i = n ∨ ∃ h : i < n, t ⟨i, h⟩ = x
  constructor
  · rintro ⟨_, hnot⟩
    by_cases hin : i = n
    · exact Or.inl hin
    · refine Or.inr ⟨by omega, ?_⟩
      by_contra hne
      let K : IntInterval := ⟨1, (i + 1 : ℕ), by omega⟩
      have hnotI : ¬ memSlice t ⟨1, i, by omega⟩ x := by
        obtain ⟨j, _, heq, hj⟩ := hmem
        have : j = i := by
          have := congrArg IntInterval.hi heq
          dsimp only at this
          omega
        subst this
        exact hj
      have hnotK : ¬ memSlice t K x := by
        intro hK
        rw [memSlice_iff] at hK
        obtain ⟨k, hk1, hk2, htk⟩ := hK
        dsimp only [K] at hk1 hk2
        by_cases hki : k.val = i
        · exact hne (by convert htk using 2; exact Fin.ext hki.symm)
        · apply hnotI
          rw [memSlice_iff]
          exact ⟨k, hk1, by dsimp only; omega, htk⟩
      exact hnot ⟨K, hmem, ⟨i + 1, by omega, rfl, hnotK⟩, by dsimp only [K]; omega⟩
  · rintro (rfl | ⟨hlt, htx⟩)
    · refine ⟨hmem, ?_⟩
      rintro ⟨J, _, ⟨j, hj, rfl, _⟩, hhi⟩
      dsimp only at hhi
      omega
    · refine ⟨hmem, ?_⟩
      rintro ⟨J, _, ⟨j, hj, rfl, hnotJ⟩, hhi⟩
      dsimp only at hhi
      apply hnotJ
      rw [memSlice_iff]
      exact ⟨⟨i, hlt⟩, by dsimp only; omega, by dsimp only; omega, htx⟩

/-- Total correctness and uniqueness of sequential search (§5.2): terminates at a unique prefix
`1..i` satisfying `(x ∈ t) ↔ (i ≠ n)`. -/
theorem seqSearchLoop_total_correct {α : Type u} {n : ℕ} (t : Fin n → α) (x : α)
    (I₀ : IntInterval) :
    (∃! I, (seqSearchLoop t x).rel I₀ I) ∧
    ∀ I, (seqSearchLoop t x).rel I₀ I → ((∃ k : Fin n, t k = x) ↔ I.hi ≠ (n : ℤ)) := by
  have hpost : ∀ I, (seqSearchLoop t x).rel I₀ I → ((∃ k : Fin n, t k = x) ↔ I.hi ≠ (n : ℤ)) := by
    intro I hI
    obtain ⟨_, _, _, _, hm_dom, _, hexit⟩ := (seqSearchLoop t x).correctness hI
    obtain ⟨i, hi, rfl, hnotI⟩ := hm_dom
    have hcond := (seqSearchLoop_exitCond_iff t x hi ⟨i, hi, rfl, hnotI⟩).mp hexit
    dsimp only
    constructor
    · rintro ⟨k, htk⟩ heq
      have hin : i = n := by omega
      subst hin
      apply hnotI
      rw [memSlice_iff]
      exact ⟨k, by dsimp only; omega, by dsimp only; omega, htk⟩
    · intro hne
      rcases hcond with rfl | ⟨hlt, htx⟩
      · exact absurd rfl hne
      · exact ⟨⟨i, hlt⟩, htx⟩
  have hdet : IsDeterministic (seqSearchLoop t x).rel := by
    apply (seqSearchLoop t x).rel_isDeterministic
    · rw [isDeterministic_iff]; intro _ _ _ h₁ h₂; exact h₁.trans h₂.symm
    · rw [isDeterministic_iff]
      rintro _ J₁ J₂ ⟨_, ⟨j₁, _, rfl, _⟩, h1⟩ ⟨_, ⟨j₂, _, rfl, _⟩, h2⟩
      exact IntInterval.ext rfl (by dsimp only at h1 h2 ⊢; omega)
  obtain ⟨I, hI⟩ := (seqSearchLoop t x).termination ⟨⟨1, 0, by omega⟩, rfl⟩
  exact ⟨⟨I, hI, fun J hJ ↦ isDeterministic_iff.mp hdet I₀ J I hJ hI⟩, hpost⟩

/-! ### Section 5.3 (Model 1): General decreasing-interval search and binary search -/

/-- State domain `X` for general decreasing-interval search (§5.3, Model 1): subintervals `I` of
`1..n` preserving `(x ∈ t) ↔ (x ∈ t[I])`. -/
def genSearchDomain {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) : Set IntInterval :=
  {I | I ∈ IntInterval.SubintervalsOf 1 n ∧ ((∃ k : Fin n, t k = x) ↔ memSlice t I x)}

/-- Order for general decreasing-interval search (§5.3, Model 1): `[SUPINTERVAL]` restricted to
`genSearchDomain t x`. -/
def genSearchOrder {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) (I J : IntInterval) : Prop :=
  I ∈ genSearchDomain t x ∧ J ∈ genSearchDomain t x ∧ supIntervalRel I J

/-- General decreasing-interval search as a `NoetherianLoop` using `[SUPINTERVAL]` (§5.3, Model 1).
-/
def genSearchLoop {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) : NoetherianLoop IntInterval where
  domain := genSearchDomain t x
  domain_nonempty :=
    ⟨fullInterval n, fullInterval_mem_subintervalsOf n, (memSlice_fullInterval_iff t x).symm⟩
  order := {p | genSearchOrder t x p.1 p.2}
  order_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  order_strict :=
    { irrefl := fun I h ↦ isNoetherianOrder_supInterval.strict.irrefl I h.2.2
      trans := fun I J K h₁ h₂ ↦
        ⟨h₁.1, h₂.2.1, isNoetherianOrder_supInterval.strict.trans I J K h₁.2.2 h₂.2.2⟩ }
  order_noetherian :=
    isNoetherian_subrel isNoetherianOrder_supInterval.noetherian fun _ _ h ↦ h.2.2
  init := {p | p.2 = fullInterval n}
  init_cod := by
    rintro I ⟨_, rfl⟩
    exact ⟨fullInterval_mem_subintervalsOf n, (memSlice_fullInterval_iff t x).symm⟩
  body := {p | genSearchOrder t x p.1 p.2}
  body_seed := isSeed_refl _

/-- Exact characterization of minima / exit condition for §5.3 Model 1: an interval `I ∈ X` is a
minimum of `[SUPINTERVAL]` on `X` iff `I` is empty or `I` is a singleton containing `x`. -/
theorem genSearchLoop_exitCond_iff {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) {I : IntInterval}
    (hI : I ∈ genSearchDomain t x) :
    I ∈ (genSearchLoop t x).exitCond ↔ I.length = 0 ∨ (I.length = 1 ∧ memSlice t I x) := by
  rw [(genSearchLoop t x).mem_exitCond_iff]
  change (I ∈ genSearchDomain t x ∧ ¬ ∃ J, genSearchOrder t x I J) ↔
    I.length = 0 ∨ (I.length = 1 ∧ memSlice t I x)
  constructor
  · rintro ⟨⟨hsub, hiff⟩, hnot⟩
    have hlen := I.length_coe
    by_cases h0 : I.length = 0
    · exact Or.inl h0
    · by_cases hx : ∃ k : Fin n, t k = x
      · have hmem : memSlice t I x := hiff.mp hx
        refine Or.inr ⟨?_, hmem⟩
        by_contra hne1
        obtain ⟨k, hklo, hkhi, htk⟩ := memSlice_iff.mp hmem
        let J : IntInterval := ⟨(k.val : ℤ) + 1, (k.val : ℤ) + 1, by omega⟩
        have hJsub : J ∈ IntInterval.SubintervalsOf 1 n := by
          rw [IntInterval.mem_subintervalsOf_iff]
          dsimp only [J]
          omega
        have hJmem : memSlice t J x := by
          rw [memSlice_iff]
          exact ⟨k, le_rfl, le_rfl, htk⟩
        have hJdom : J ∈ genSearchDomain t x := ⟨hJsub, ⟨fun _ ↦ hJmem, fun _ ↦ hx⟩⟩
        have hsup : supIntervalRel I J := by
          rw [supIntervalRel_iff]
          dsimp only [J]
          exact ⟨hklo, hkhi, by omega⟩
        exact hnot ⟨J, hI, hJdom, hsup⟩
      · have hhi_ge : I.lo ≤ I.hi := by omega
        let J : IntInterval := ⟨I.hi + 1, I.hi, by omega⟩
        have hJsub : J ∈ IntInterval.SubintervalsOf 1 n := by
          rw [IntInterval.mem_subintervalsOf_iff]
          rcases IntInterval.mem_subintervalsOf_iff.mp hsub with ⟨h1, h2⟩
          dsimp only [J]
          omega
        have hJlen : J.length = 0 := (J.length_eq_zero_iff).mpr rfl
        have hJdom : J ∈ genSearchDomain t x :=
          ⟨hJsub, ⟨fun h ↦ (hx h).elim, fun h ↦ (not_memSlice_of_length_eq_zero hJlen x h).elim⟩⟩
        have hsup : supIntervalRel I J := by
          rw [supIntervalRel_iff]
          dsimp only [J]
          exact ⟨by omega, le_rfl, Or.inl (by omega)⟩
        exact (hnot ⟨J, hI, hJdom, hsup⟩).elim
  · rintro (h0 | ⟨h1, _⟩)
    · refine ⟨hI, ?_⟩
      rintro ⟨J, _, _, hsup⟩
      have := supIntervalRel_length_lt hsup
      omega
    · refine ⟨hI, ?_⟩
      rintro ⟨J, _, hJdom, hsup⟩
      have hJlen : J.length = 0 := by
        have := supIntervalRel_length_lt hsup
        omega
      have hJmem : memSlice t J x := hJdom.2.mp (hI.2.mpr ‹memSlice t I x›)
      exact not_memSlice_of_length_eq_zero hJlen x hJmem

/-- Counterexample clarifying the literal §5.3 exit condition `I = ∅ ∨ x ∈ t[I]`: for the array
`[10, 20]` and `x = 10`, the full interval `1..2` satisfies `x ∈ t[1..2]` yet is not a minimum of
`[SUPINTERVAL]` on `X` (it strictly contains `1..1 ∈ X`). -/
theorem genSearchLoop_literal_exitCond_counterexample :
    let t : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 10 else 20
    memSlice t (fullInterval 2) 10 ∧ fullInterval 2 ∉ (genSearchLoop t 10).exitCond := by
  let t : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 10 else 20
  have hmem : memSlice t (fullInterval 2) 10 := by
    rw [memSlice_fullInterval_iff]
    exact ⟨0, rfl⟩
  refine ⟨hmem, ?_⟩
  have hdom : fullInterval 2 ∈ genSearchDomain t 10 :=
    ⟨fullInterval_mem_subintervalsOf 2, (memSlice_fullInterval_iff t 10).symm⟩
  rw [genSearchLoop_exitCond_iff t 10 hdom, fullInterval_length]
  omega

/-- Total correctness of general decreasing-interval search (§5.3, Model 1): terminates and
satisfies `(x ∈ t) ↔ (I ≠ ∅)`. -/
theorem genSearchLoop_total_correct {α : Type u} {n : ℕ} (t : Fin n → α) (x : α)
    (I₀ : IntInterval) :
    (∃ I, (genSearchLoop t x).rel I₀ I) ∧
    ∀ I, (genSearchLoop t x).rel I₀ I → ((∃ k : Fin n, t k = x) ↔ I.length ≠ 0) := by
  refine ⟨(genSearchLoop t x).termination ⟨fullInterval n, rfl⟩, fun I hI ↦ ?_⟩
  obtain ⟨_, _, _, _, hm_dom, _, hexit⟩ := (genSearchLoop t x).correctness hI
  have hcond := (genSearchLoop_exitCond_iff t x hm_dom).mp hexit
  constructor
  · intro hx hlen
    exact not_memSlice_of_length_eq_zero hlen x (hm_dom.2.mp hx)
  · intro hne
    rcases hcond with h0 | ⟨_, hmem⟩
    · exact absurd h0 hne
    · exact hm_dom.2.mpr hmem

/-! #### Concrete Binary Search (§1, Figure 1 & §5.3) -/

/-- Deterministic binary search body on a sorted (monotone) array `t : Fin n → α` (§1, §5.3):
- when `I` has length `1` and `x ∉ t[I]`, shrinks `I` to the empty subinterval `(I.lo + 1)..I.hi`;
- when `I` has length `≥ 2`, compares `x` against `t[mid]` (`mid = (I.lo + I.hi) / 2`) and shrinks
  to `mid..mid` (hit), `I.lo..(mid - 1)` (`x < t[mid]`), or `(mid + 1)..I.hi` (`t[mid] < x`). -/
def binarySearchBody {α : Type u} [LinearOrder α] {n : ℕ} (t : Fin n → α) (x : α)
    (I J : IntInterval) : Prop :=
  I ∈ genSearchDomain t x ∧
    ((I.length = 1 ∧ ¬ memSlice t I x ∧ J.lo = I.lo + 1 ∧ J.hi = I.hi) ∨
      (2 ≤ I.length ∧
        ∃ k : Fin n, (k.val : ℤ) + 1 = (I.lo + I.hi) / 2 ∧
          ((t k = x ∧ J.lo = (k.val : ℤ) + 1 ∧ J.hi = (k.val : ℤ) + 1) ∨
           (x < t k ∧ J.lo = I.lo ∧ J.hi = (k.val : ℤ)) ∨
           (t k < x ∧ J.lo = (k.val : ℤ) + 2 ∧ J.hi = I.hi))))

private lemma binarySearchBody_isDeterministic {α : Type u} [LinearOrder α] {n : ℕ}
    (t : Fin n → α) (x : α) : IsDeterministic (binarySearchBody t x) := by
  rw [isDeterministic_iff]
  rintro I J₁ J₂ ⟨_, h₁⟩ ⟨_, h₂⟩
  rcases h₁ with ⟨hl1, _, hlo1, hhi1⟩ | ⟨hl2, k₁, hk₁, hb₁⟩
  · rcases h₂ with ⟨_, _, hlo2, hhi2⟩ | ⟨hl2', _⟩
    · exact IntInterval.ext (hlo1.trans hlo2.symm) (hhi1.trans hhi2.symm)
    · omega
  · rcases h₂ with ⟨hl1', _⟩ | ⟨_, k₂, hk₂, hb₂⟩
    · omega
    · have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk
      rcases hb₁ with ⟨heq1, hlo1, hhi1⟩ | ⟨hlt1, hlo1, hhi1⟩ | ⟨hgt1, hlo1, hhi1⟩ <;>
      rcases hb₂ with ⟨heq2, hlo2, hhi2⟩ | ⟨hlt2, hlo2, hhi2⟩ | ⟨hgt2, hlo2, hhi2⟩
      · exact IntInterval.ext (hlo1.trans hlo2.symm) (hhi1.trans hhi2.symm)
      · exact absurd (heq1 ▸ hlt2) (lt_irrefl _)
      · exact absurd (heq1 ▸ hgt2) (lt_irrefl _)
      · exact absurd (heq2 ▸ hlt1) (lt_irrefl _)
      · exact IntInterval.ext (hlo1.trans hlo2.symm) (hhi1.trans hhi2.symm)
      · exact absurd (lt_trans hlt1 hgt2) (lt_irrefl _)
      · exact absurd (heq2 ▸ hgt1) (lt_irrefl _)
      · exact absurd (lt_trans hlt2 hgt1) (lt_irrefl _)
      · exact IntInterval.ext (hlo1.trans hlo2.symm) (hhi1.trans hhi2.symm)

private lemma binarySearchBody_le_order {α : Type u} [LinearOrder α] {n : ℕ}
    {t : Fin n → α} (hmono : Monotone t) (x : α) :
    binarySearchBody t x ≤ genSearchOrder t x := by
  rintro I J ⟨hI, hstep⟩
  rcases hI with ⟨hIsub, hIiff⟩
  rcases IntInterval.mem_subintervalsOf_iff.mp hIsub with ⟨hIlo, hIhi⟩
  have hIlen := I.length_coe
  rcases hstep with ⟨hl1, hnotI, hlo, hhi⟩ | ⟨hl2, k, hk, hb⟩
  · have hJsub : J ∈ IntInterval.SubintervalsOf 1 n := by
      rw [IntInterval.mem_subintervalsOf_iff]; omega
    have hJlen : J.length = 0 := (J.length_eq_zero_iff).mpr (by omega)
    have hJdom : J ∈ genSearchDomain t x :=
      ⟨hJsub, ⟨fun hx ↦ (hnotI (hIiff.mp hx)).elim,
        fun h ↦ (not_memSlice_of_length_eq_zero hJlen x h).elim⟩⟩
    exact ⟨⟨hIsub, hIiff⟩, hJdom, supIntervalRel_iff.mpr ⟨by omega, by omega, Or.inl (by omega)⟩⟩
  · have hmid_lo : I.lo ≤ (k.val : ℤ) + 1 := by omega
    have hmid_lt_hi : (k.val : ℤ) + 1 < I.hi := by omega
    rcases hb with ⟨htk, hlo, hhi⟩ | ⟨hlt, hlo, hhi⟩ | ⟨hgt, hlo, hhi⟩
    · have hJsub : J ∈ IntInterval.SubintervalsOf 1 n := by
        rw [IntInterval.mem_subintervalsOf_iff]; omega
      have hJmem : memSlice t J x := by
        rw [memSlice_iff]; exact ⟨k, by omega, by omega, htk⟩
      have hJdom : J ∈ genSearchDomain t x :=
        ⟨hJsub, ⟨fun _ ↦ hJmem, fun _ ↦ ⟨k, htk⟩⟩⟩
      exact ⟨⟨hIsub, hIiff⟩, hJdom, supIntervalRel_iff.mpr ⟨by omega, by omega, Or.inr (by omega)⟩⟩
    · have hJsub : J ∈ IntInterval.SubintervalsOf 1 n := by
        rw [IntInterval.mem_subintervalsOf_iff]; omega
      have hJiff : (∃ j : Fin n, t j = x) ↔ memSlice t J x := by
        rw [hIiff]
        constructor
        · intro hmem
          obtain ⟨j, hjlo, hjhi, htj⟩ := memSlice_iff.mp hmem
          rw [memSlice_iff]
          refine ⟨j, by omega, ?_, htj⟩
          by_contra hnot
          have hkj : k ≤ j := Fin.mk_le_mk.mpr (by omega)
          have := hmono hkj
          rw [htj] at this
          exact not_le_of_gt hlt this
        · intro hmem
          obtain ⟨j, hjlo, hjhi, htj⟩ := memSlice_iff.mp hmem
          rw [memSlice_iff]
          exact ⟨j, by omega, by omega, htj⟩
      exact ⟨⟨hIsub, hIiff⟩, ⟨hJsub, hJiff⟩,
        supIntervalRel_iff.mpr ⟨by omega, by omega, Or.inr (by omega)⟩⟩
    · have hJsub : J ∈ IntInterval.SubintervalsOf 1 n := by
        rw [IntInterval.mem_subintervalsOf_iff]; omega
      have hJiff : (∃ j : Fin n, t j = x) ↔ memSlice t J x := by
        rw [hIiff]
        constructor
        · intro hmem
          obtain ⟨j, hjlo, hjhi, htj⟩ := memSlice_iff.mp hmem
          rw [memSlice_iff]
          refine ⟨j, ?_, by omega, htj⟩
          by_contra hnot
          have hjk : j ≤ k := Fin.mk_le_mk.mpr (by omega)
          have := hmono hjk
          rw [htj] at this
          exact not_le_of_gt hgt this
        · intro hmem
          obtain ⟨j, hjlo, hjhi, htj⟩ := memSlice_iff.mp hmem
          rw [memSlice_iff]
          exact ⟨j, by omega, by omega, htj⟩
      exact ⟨⟨hIsub, hIiff⟩, ⟨hJsub, hJiff⟩,
        supIntervalRel_iff.mpr ⟨by omega, by omega, Or.inl (by omega)⟩⟩

private lemma binarySearchBody_seed {α : Type u} [LinearOrder α] {n : ℕ}
    {t : Fin n → α} (hmono : Monotone t) (x : α) :
    IsSeed (binarySearchBody t x) (genSearchOrder t x) := by
  rw [isSeed_iff]
  refine ⟨binarySearchBody_le_order hmono x, ?_⟩
  ext I
  constructor
  · rintro ⟨J, h⟩
    exact ⟨J, binarySearchBody_le_order hmono x I J h⟩
  · rintro ⟨J, hI, hJ, hsup⟩
    have hnotexit : I ∉ (genSearchLoop t x).exitCond := by
      rw [(genSearchLoop t x).mem_exitCond_iff]
      rintro ⟨_, hnot⟩
      exact hnot ⟨J, hI, hJ, hsup⟩
    have hcond := mt (genSearchLoop_exitCond_iff t x hI).mpr hnotexit
    push Not at hcond
    rcases hcond with ⟨hne0, h1⟩
    have hIlen := I.length_coe
    rcases IntInterval.mem_subintervalsOf_iff.mp hI.1 with ⟨hIlo, hIhi⟩
    by_cases hl1 : I.length = 1
    · have hnotmem : ¬ memSlice t I x := h1 hl1
      exact ⟨⟨I.lo + 1, I.hi, by omega⟩, hI, Or.inl ⟨hl1, hnotmem, rfl, rfl⟩⟩
    · have hl2 : 2 ≤ I.length := by omega
      let mid : ℤ := (I.lo + I.hi) / 2
      have hmid_lo : I.lo ≤ mid := by omega
      have hmid_lt_hi : mid < I.hi := by omega
      let k : Fin n := ⟨(mid - 1).toNat, by omega⟩
      have hk : (k.val : ℤ) + 1 = mid := by dsimp only [k]; omega
      rcases lt_trichotomy (t k) x with hgt | heq | hlt
      · refine ⟨⟨(k.val : ℤ) + 2, I.hi, by omega⟩, hI, Or.inr ⟨hl2, k, hk, ?_⟩⟩
        exact Or.inr (Or.inr ⟨hgt, rfl, rfl⟩)
      · refine ⟨⟨(k.val : ℤ) + 1, (k.val : ℤ) + 1, by omega⟩, hI, Or.inr ⟨hl2, k, hk, ?_⟩⟩
        exact Or.inl ⟨heq, rfl, rfl⟩
      · refine ⟨⟨I.lo, (k.val : ℤ), by omega⟩, hI, Or.inr ⟨hl2, k, hk, ?_⟩⟩
        exact Or.inr (Or.inl ⟨hlt, rfl, rfl⟩)

/-- Concrete deterministic binary search as a `NoetherianLoop` using `[SUPINTERVAL]` (§1, §5.3). -/
def binarySearchLoop {α : Type u} [LinearOrder α] {n : ℕ} (t : Fin n → α) (hmono : Monotone t)
    (x : α) : NoetherianLoop IntInterval where
  domain := genSearchDomain t x
  domain_nonempty :=
    ⟨fullInterval n, fullInterval_mem_subintervalsOf n, (memSlice_fullInterval_iff t x).symm⟩
  order := {p | genSearchOrder t x p.1 p.2}
  order_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  order_strict :=
    { irrefl := fun I h ↦ isNoetherianOrder_supInterval.strict.irrefl I h.2.2
      trans := fun I J K h₁ h₂ ↦
        ⟨h₁.1, h₂.2.1, isNoetherianOrder_supInterval.strict.trans I J K h₁.2.2 h₂.2.2⟩ }
  order_noetherian :=
    isNoetherian_subrel isNoetherianOrder_supInterval.noetherian fun _ _ h ↦ h.2.2
  init := {p | p.2 = fullInterval n}
  init_cod := by
    rintro I ⟨_, rfl⟩
    exact ⟨fullInterval_mem_subintervalsOf n, (memSlice_fullInterval_iff t x).symm⟩
  body := {p | binarySearchBody t x p.1 p.2}
  body_seed := binarySearchBody_seed hmono x

/-- Total correctness and uniqueness of concrete binary search (§1, §5.3): terminates at a unique
interval `I` satisfying `(x ∈ t) ↔ (I ≠ ∅)`. -/
theorem binarySearchLoop_total_correct {α : Type u} [LinearOrder α] {n : ℕ}
    (t : Fin n → α) (hmono : Monotone t) (x : α) (I₀ : IntInterval) :
    (∃! I, (binarySearchLoop t hmono x).rel I₀ I) ∧
    ∀ I, (binarySearchLoop t hmono x).rel I₀ I → ((∃ k : Fin n, t k = x) ↔ I.length ≠ 0) := by
  have hdet : IsDeterministic (binarySearchLoop t hmono x).rel := by
    apply (binarySearchLoop t hmono x).rel_isDeterministic
    · rw [isDeterministic_iff]; intro _ _ _ h₁ h₂; exact h₁.trans h₂.symm
    · exact binarySearchBody_isDeterministic t x
  have hpost : ∀ I, (binarySearchLoop t hmono x).rel I₀ I →
      ((∃ k : Fin n, t k = x) ↔ I.length ≠ 0) := by
    intro I hI
    obtain ⟨_, _, _, _, hm_dom, hmin, _⟩ := (binarySearchLoop t hmono x).correctness hI
    have hexit : I ∈ (genSearchLoop t x).exitCond :=
      (genSearchLoop t x).mem_exitCond_iff.mpr ⟨hm_dom, hmin⟩
    have hcond := (genSearchLoop_exitCond_iff t x hm_dom).mp hexit
    constructor
    · intro hx hlen
      exact not_memSlice_of_length_eq_zero hlen x (hm_dom.2.mp hx)
    · intro hne
      rcases hcond with h0 | ⟨_, hmem⟩
      · exact absurd h0 hne
      · exact hm_dom.2.mpr hmem
  obtain ⟨I, hI⟩ := (binarySearchLoop t hmono x).termination ⟨fullInterval n, rfl⟩
  exact ⟨⟨I, hI, fun J hJ ↦ isDeterministic_iff.mp hdet I₀ J I hJ hI⟩, hpost⟩

/-- Concrete sorted 5-element array matching the Figure 1 binary search example (§1). -/
def fig1Array (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 10
  | 1 => 25
  | 2 => 42
  | 3 => 61
  | _ => 80

/-- `fig1Array` is sorted (monotone). -/
theorem fig1Array_monotone : Monotone fig1Array := by
  intro i j hij
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hle : i ≤ j := hij
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl | rfl <;> simp_all [fig1Array]

/-- Concrete non-vacuity witness matching Figure 1 (§1): searching a sorted array containing `61`
and not `62` succeeds on `61` (`length ≠ 0`) and fails on `62` (`length = 0`). -/
theorem binarySearch_figure1_witness :
    (∃ I, (binarySearchLoop fig1Array fig1Array_monotone 61).rel (fullInterval 5) I ∧
      I.length ≠ 0) ∧
    (∃ I, (binarySearchLoop fig1Array fig1Array_monotone 62).rel (fullInterval 5) I ∧
      I.length = 0) := by
  obtain ⟨⟨I₁, hI₁, _⟩, hpost₁⟩ :=
    binarySearchLoop_total_correct fig1Array fig1Array_monotone 61 (fullInterval 5)
  obtain ⟨⟨I₂, hI₂, _⟩, hpost₂⟩ :=
    binarySearchLoop_total_correct fig1Array fig1Array_monotone 62 (fullInterval 5)
  refine ⟨⟨I₁, hI₁, (hpost₁ I₁ hI₁).mp ⟨3, rfl⟩⟩, ⟨I₂, hI₂, ?_⟩⟩
  by_contra hne
  obtain ⟨⟨k, hklt⟩, hk⟩ := (hpost₂ I₂ hI₂).mpr hne
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [fig1Array] at hk

/-! ### Section 5.3 (Model 2): General search via increasing sets of intervals -/

/-- State domain `X` for §5.3 Model 2: finite sets `IS` of subintervals of `1..n` such that `x`
does not occur in `t[I]` for any `I ∈ IS`. -/
def genSearchSetDomain {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) : Set (Finset IntInterval) :=
  {IS | ∀ I ∈ IS, I ∈ IntInterval.SubintervalsOf 1 n ∧ ¬ memSlice t I x}

/-- Order for §5.3 Model 2: `[INTERVALSUBSET]` restricted to `genSearchSetDomain t x`. -/
def genSearchSetOrder {α : Type u} {n : ℕ} (t : Fin n → α) (x : α)
    (IS₁ IS₂ : Finset IntInterval) : Prop :=
  IS₁ ∈ genSearchSetDomain t x ∧ IS₂ ∈ genSearchSetDomain t x ∧ IS₁ ⊂ IS₂

/-- Body for §5.3 Model 2: adds one subinterval `J ∉ IS` avoiding `x` to `IS`. -/
def genSearchSetBody {α : Type u} {n : ℕ} (t : Fin n → α) (x : α)
    (IS₁ IS₂ : Finset IntInterval) : Prop :=
  IS₁ ∈ genSearchSetDomain t x ∧
    ∃ J ∈ IntInterval.SubintervalsOf 1 n, J ∉ IS₁ ∧ ¬ memSlice t J x ∧ IS₂ = insert J IS₁

private lemma genSearchSetBody_seed {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) :
    IsSeed (genSearchSetBody t x) (genSearchSetOrder t x) := by
  classical
  rw [isSeed_iff]
  refine ⟨?_, ?_⟩
  · rintro IS₁ IS₂ ⟨h₁, J, hJsub, hJnot, hJavoid, rfl⟩
    refine ⟨h₁, ?_, Finset.ssubset_insert hJnot⟩
    intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK1
    · exact ⟨hJsub, hJavoid⟩
    · exact h₁ K hK1
  · ext IS₁
    constructor
    · rintro ⟨IS₂, h⟩
      rcases h with ⟨h₁, J, hJsub, hJnot, hJavoid, rfl⟩
      refine ⟨insert J IS₁, h₁, ?_, Finset.ssubset_insert hJnot⟩
      intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hK1
      · exact ⟨hJsub, hJavoid⟩
      · exact h₁ K hK1
    · rintro ⟨IS₂, h₁, h₂, hss⟩
      obtain ⟨J, hJ2, hJnot1⟩ := Finset.exists_of_ssubset hss
      obtain ⟨hJsub, hJavoid⟩ := h₂ J hJ2
      exact ⟨insert J IS₁, h₁, J, hJsub, hJnot1, hJavoid, rfl⟩

/-- General search (Model 2) as a `NoetherianLoop` using `[INTERVALSUBSET]` (§5.3). -/
def genSearchSetLoop {α : Type u} {n : ℕ} (t : Fin n → α) (x : α) :
    NoetherianLoop (Finset IntInterval) where
  domain := genSearchSetDomain t x
  domain_nonempty := ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  order := {p | genSearchSetOrder t x p.1 p.2}
  order_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  order_strict :=
    { irrefl := fun _ h ↦ ssubset_irrefl _ h.2.2
      trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2.1, ssubset_trans h₁.2.2 h₂.2.2⟩ }
  order_noetherian :=
    isNoetherian_subrel (isNoetherianOrder_intervalSubset 1 n).noetherian
      fun _ _ ⟨h₁, h₂, hss⟩ ↦ ⟨fun I hI ↦ (h₁ I hI).1, fun I hI ↦ (h₂ I hI).1, hss⟩
  init := {p | p.2 = ∅}
  init_cod := by rintro IS ⟨_, rfl⟩ I hI; exact (Finset.notMem_empty _ hI).elim
  body := {p | genSearchSetBody t x p.1 p.2}
  body_seed := genSearchSetBody_seed t x

/-- Total correctness of general search Model 2 (§5.3): terminates and satisfies
`(x ∈ t) ↔ (⋃ IS ≠ 1..n)`. -/
theorem genSearchSetLoop_total_correct {α : Type u} {n : ℕ} (t : Fin n → α) (x : α)
    (IS₀ : Finset IntInterval) :
    (∃ IS, (genSearchSetLoop t x).rel IS₀ IS) ∧
    ∀ IS, (genSearchSetLoop t x).rel IS₀ IS →
      ((∃ k : Fin n, t k = x) ↔ IS.biUnion IntInterval.toFinset ≠ (fullInterval n).toFinset) := by
  classical
  refine ⟨(genSearchSetLoop t x).termination ⟨∅, rfl⟩, fun IS hIS ↦ ?_⟩
  obtain ⟨_, _, _, _, hm_dom, _, hexit⟩ := (genSearchSetLoop t x).correctness hIS
  have hnot : ¬ ∃ IS', genSearchSetBody t x IS IS' :=
    ((genSearchSetLoop t x).mem_exitCond_iff.mp hexit).2
  constructor
  · rintro ⟨k, htk⟩ hunion
    have hkmem : (k.val : ℤ) + 1 ∈ (fullInterval n).toFinset := by
      rw [IntInterval.mem_toFinset_iff]
      dsimp only [fullInterval]
      omega
    rw [← hunion, Finset.mem_biUnion] at hkmem
    obtain ⟨I, hIin, hkI⟩ := hkmem
    exact (hm_dom I hIin).2 ⟨k, hkI, htk⟩
  · intro hne
    by_contra hno
    have heq : IS.biUnion IntInterval.toFinset = (fullInterval n).toFinset := by
      ext z
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨I, hIin, hzI⟩
        have hsub := (hm_dom I hIin).1
        rw [IntInterval.mem_toFinset_iff] at hzI ⊢
        rcases IntInterval.mem_subintervalsOf_iff.mp hsub with ⟨hlo, hhi⟩
        dsimp only [fullInterval]
        omega
      · intro hz
        rw [IntInterval.mem_toFinset_iff] at hz
        dsimp only [fullInterval] at hz
        let J : IntInterval := ⟨z, z, by omega⟩
        have hJsub : J ∈ IntInterval.SubintervalsOf 1 n := by
          rw [IntInterval.mem_subintervalsOf_iff]; dsimp only [J]; omega
        have hJavoid : ¬ memSlice t J x := fun ⟨k, _, htk⟩ ↦ hno ⟨k, htk⟩
        have hJin : J ∈ IS := by
          by_contra hJnot
          exact hnot ⟨insert J IS, hm_dom, J, hJsub, hJnot, hJavoid, rfl⟩
        exact ⟨J, hJin, IntInterval.mem_toFinset_iff J |>.mpr ⟨le_rfl, le_rfl⟩⟩
    exact hne heq

end Papers.arxiv_2504_08126

