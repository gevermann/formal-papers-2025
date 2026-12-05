module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Xiaodong Jia, Qingguo Li, Wei Luan, "Separating domains from
algebraic domains", arXiv:2504.04189 (submitted 2025-04-08, updated 2025-04-09),
https://arxiv.org/abs/2504.04189.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Data.Rat.DyadicUnit
public import PaperLib.Order.Domain.Algebraic

/-!
# Non-Algebraic Gap Extraction and Coherent Dyadic Interpolation Chains

This module formalizes the preliminary non-algebraic gap extraction and coherent dyadic
interpolation chain construction from Jia--Li--Luan's proof that every non-algebraic domain
admits the unit interval $[0, 1]$ as a Scott-continuous retract.

Specifically, in any continuous preorder `P` that is not algebraic, there exists a way-below pair
`WayBelow p q` with no compact element lying between `p` and `q`. Using `Order.WayBelow`
interpolation via `Nat.rec`, we construct a coherent dyadic tower
`Papers.arxiv_2504_04189.dyadicGrid` on `Fin (2 ^ n + 1) → P` (maintaining endpoints `p` and
`q`, adjacent `WayBelow` steps, and level-to-level doubling coherence) and assemble it into a
well-defined family `Papers.arxiv_2504_04189.dyadicFamily : Rat.dyadicUnitOpen → P` whose
elements are pairwise distinct, strictly monotone, non-compact, and satisfy
`WayBelow (dyadicFamily hpq d₁) (dyadicFamily hpq d₂) ↔ d₁ < d₂`.

## Main declarations

- `Papers.arxiv_2504_04189.exists_wayBelow_no_compact_between`: extracts `p, q : P` with
  `WayBelow p q` and no compact element `k` satisfying `p ≤ k ≤ q` in any non-algebraic
  continuous preorder.
- `Papers.arxiv_2504_04189.not_isCompactElement_of_between`: shows no element in `[p, q]` is
  compact when `[p, q]` contains no compact element.
- `Papers.arxiv_2504_04189.dyadicGrid`: coherent `Nat.rec`-constructed dyadic grid
  `Fin (2 ^ n + 1) → P` between `p` and `q` given `hpq : WayBelow p q`, with
  `Papers.arxiv_2504_04189.dyadicGrid_zero`, `Papers.arxiv_2504_04189.dyadicGrid_last`,
  `Papers.arxiv_2504_04189.dyadicGrid_step_wayBelow`,
  `Papers.arxiv_2504_04189.dyadicGrid_wayBelow_of_lt`,
  `Papers.arxiv_2504_04189.dyadicGrid_double`,
  `Papers.arxiv_2504_04189.dyadicGrid_mul_two_pow`, and
  `Papers.arxiv_2504_04189.dyadicGrid_eq_of_cross_mul`.
- `Papers.arxiv_2504_04189.dyadicFamily`: well-defined interpolation family
  `Rat.dyadicUnitOpen → P` extracted from `Papers.arxiv_2504_04189.dyadicGrid`, with
  `Papers.arxiv_2504_04189.dyadicFamily_eq_dyadicGrid`,
  `Papers.arxiv_2504_04189.wayBelow_dyadicFamily_left`,
  `Papers.arxiv_2504_04189.wayBelow_dyadicFamily_right`,
  `Papers.arxiv_2504_04189.le_dyadicFamily_left`,
  `Papers.arxiv_2504_04189.dyadicFamily_le_right`,
  `Papers.arxiv_2504_04189.dyadicFamily_wayBelow_of_lt`,
  `Papers.arxiv_2504_04189.dyadicFamily_mono`,
  `Papers.arxiv_2504_04189.not_isCompactElement_dyadicFamily`,
  `Papers.arxiv_2504_04189.dyadicFamily_wayBelow_iff`,
  `Papers.arxiv_2504_04189.dyadicFamily_strictMono`, and
  `Papers.arxiv_2504_04189.dyadicFamily_injective`.

## Source correspondence

All references are to `main.tex` (proof of the unnumbered Main Theorem):
- Non-algebraic gap extraction (lines 74–75):
  `Papers.arxiv_2504_04189.exists_wayBelow_no_compact_between`,
  `Papers.arxiv_2504_04189.not_isCompactElement_of_between`.
- Coherent dyadic interpolation chain (lines 76–77): `Papers.arxiv_2504_04189.dyadicGrid`,
  `Papers.arxiv_2504_04189.dyadicGrid_zero`, `Papers.arxiv_2504_04189.dyadicGrid_last`,
  `Papers.arxiv_2504_04189.dyadicGrid_step_wayBelow`,
  `Papers.arxiv_2504_04189.dyadicGrid_wayBelow_of_lt`,
  `Papers.arxiv_2504_04189.dyadicGrid_double`,
  `Papers.arxiv_2504_04189.dyadicGrid_mul_two_pow`,
  `Papers.arxiv_2504_04189.dyadicGrid_eq_of_cross_mul`, `Papers.arxiv_2504_04189.dyadicFamily`,
  `Papers.arxiv_2504_04189.dyadicFamily_eq_dyadicGrid`,
  `Papers.arxiv_2504_04189.wayBelow_dyadicFamily_left`,
  `Papers.arxiv_2504_04189.wayBelow_dyadicFamily_right`,
  `Papers.arxiv_2504_04189.le_dyadicFamily_left`,
  `Papers.arxiv_2504_04189.dyadicFamily_le_right`,
  `Papers.arxiv_2504_04189.dyadicFamily_wayBelow_of_lt`,
  `Papers.arxiv_2504_04189.dyadicFamily_mono`,
  `Papers.arxiv_2504_04189.not_isCompactElement_dyadicFamily`,
  `Papers.arxiv_2504_04189.dyadicFamily_wayBelow_iff`,
  `Papers.arxiv_2504_04189.dyadicFamily_strictMono`,
  `Papers.arxiv_2504_04189.dyadicFamily_injective`.
-/

@[expose] public section

namespace Papers.arxiv_2504_04189

open Order

section NonAlgebraicGap

/-- In any continuous preorder `P` that is not algebraic, there exist `p, q : P` such that
`WayBelow p q` and no compact element `k` satisfies `p ≤ k` and `k ≤ q`. -/
theorem exists_wayBelow_no_compact_between {P : Type*} [Preorder P] [IsContinuousPreorder P]
    (hnot : ¬ IsAlgebraicPreorder P) :
    ∃ p q : P, WayBelow p q ∧ ¬ ∃ k : P, IsCompactElement k ∧ p ≤ k ∧ k ≤ q := by
  by_contra! h
  exact hnot <| isAlgebraicPreorder_iff_exists_isCompactElement_between.mpr fun _ _ hxy ↦ h _ _ hxy

/-- If no compact element lies in the interval `[p, q]`, then no element `x` with `p ≤ x ≤ q` is
compact. -/
theorem not_isCompactElement_of_between {P : Type*} [Preorder P] {p q x : P}
    (hno : ¬ ∃ k : P, IsCompactElement k ∧ p ≤ k ∧ k ≤ q) (hpx : p ≤ x) (hxq : x ≤ q) :
    ¬ IsCompactElement x :=
  fun hx ↦ hno ⟨x, hx, hpx, hxq⟩

end NonAlgebraicGap

end Papers.arxiv_2504_04189

end

public section

namespace Papers.arxiv_2504_04189

open Order

section DyadicTower

private noncomputable def dyadicMid {P : Type*} [Preorder P] [IsContinuousPreorder P]
    {a b : P} (hab : WayBelow a b) : P :=
  hab.exists_between.choose

private lemma wayBelow_dyadicMid {P : Type*} [Preorder P] [IsContinuousPreorder P]
    {a b : P} (hab : WayBelow a b) : WayBelow a (dyadicMid hab) :=
  hab.exists_between.choose_spec.1

private lemma dyadicMid_wayBelow {P : Type*} [Preorder P] [IsContinuousPreorder P]
    {a b : P} (hab : WayBelow a b) : WayBelow (dyadicMid hab) b :=
  hab.exists_between.choose_spec.2

private lemma dyadicMid_congr {P : Type*} [Preorder P] [IsContinuousPreorder P]
    {a₁ b₁ a₂ b₂ : P} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : WayBelow a₁ b₁) (h₂ : WayBelow a₂ b₂) :
    dyadicMid h₁ = dyadicMid h₂ := by
  subst ha hb; rfl

private lemma mul_two_pow_lt {i n m : ℕ} (hi : i < 2 ^ n + 1) : i * 2 ^ m < 2 ^ (n + m) + 1 := by
  have hle : i ≤ 2 ^ n := Nat.lt_succ_iff.mp hi
  have hmul : i * 2 ^ m ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hle
  rw [← pow_add] at hmul
  exact Nat.lt_succ_of_le hmul

private lemma div_two_lt_of_lt_succ {n j : ℕ} (hj : j < 2 ^ (n + 1) + 1) : j / 2 < 2 ^ n + 1 := by
  have : j < 2 * 2 ^ n + 1 := by simpa [pow_succ'] using hj
  omega

private lemma div_two_lt_of_odd {n j : ℕ} (hj : j < 2 ^ (n + 1) + 1) (hmod : j % 2 ≠ 0) :
    j / 2 < 2 ^ n := by
  have : j < 2 * 2 ^ n + 1 := by simpa [pow_succ'] using hj
  omega

private def IsDyadicLevel {P : Type*} [Preorder P] (p q : P) (n : ℕ)
    (f : Fin (2 ^ n + 1) → P) : Prop :=
  f 0 = p ∧ f (Fin.last (2 ^ n)) = q ∧
    ∀ (i : ℕ) (hi : i < 2 ^ n),
      WayBelow (f ⟨i, Nat.lt_succ_of_lt hi⟩) (f ⟨i + 1, Nat.succ_lt_succ hi⟩)

private noncomputable def dyadicStepFun {P : Type*} [Preorder P] [IsContinuousPreorder P]
    {p q : P} {n : ℕ} (prev : { f : Fin (2 ^ n + 1) → P // IsDyadicLevel p q n f })
    (j : Fin (2 ^ (n + 1) + 1)) : P :=
  if h : j.1 % 2 = 0 then prev.1 ⟨j.1 / 2, div_two_lt_of_lt_succ j.isLt⟩
  else dyadicMid (prev.2.2.2 (j.1 / 2) (div_two_lt_of_odd j.isLt h))

private lemma dyadicStepFun_even {P : Type*} [Preorder P] [IsContinuousPreorder P]
    {p q : P} {n : ℕ} (prev : { f : Fin (2 ^ n + 1) → P // IsDyadicLevel p q n f })
    {i : ℕ} (hi : i < 2 ^ n + 1) (h2i : 2 * i < 2 ^ (n + 1) + 1 := by rw [pow_succ']; omega) :
    dyadicStepFun prev ⟨2 * i, h2i⟩ = prev.1 ⟨i, hi⟩ := by
  simp [dyadicStepFun]

private lemma dyadicStepFun_odd {P : Type*} [Preorder P] [IsContinuousPreorder P]
    {p q : P} {n : ℕ} (prev : { f : Fin (2 ^ n + 1) → P // IsDyadicLevel p q n f })
    {i : ℕ} (hi : i < 2 ^ n) (h2i1 : 2 * i + 1 < 2 ^ (n + 1) + 1 := by rw [pow_succ']; omega) :
    dyadicStepFun prev ⟨2 * i + 1, h2i1⟩ = dyadicMid (prev.2.2.2 i hi) := by
  have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp only [dyadicStepFun, hmod, ↓reduceDIte]
  exact dyadicMid_congr (congrArg prev.1 (Fin.ext hdiv))
    (congrArg prev.1 (Fin.ext (by dsimp; omega))) _ _

private lemma isDyadicLevel_step {P : Type*} [Preorder P] [IsContinuousPreorder P]
    {p q : P} {n : ℕ} (prev : { f : Fin (2 ^ n + 1) → P // IsDyadicLevel p q n f }) :
    IsDyadicLevel p q (n + 1) (dyadicStepFun prev) := by
  refine ⟨?_, ?_, fun j hj ↦ ?_⟩
  · have h0 : (0 : Fin (2 ^ (n + 1) + 1)) = ⟨2 * 0, by rw [pow_succ']; omega⟩ := Fin.ext (by simp)
    rw [h0, dyadicStepFun_even prev (Nat.zero_lt_succ (2 ^ n))]
    exact prev.2.1
  · have hlast : Fin.last (2 ^ (n + 1)) = ⟨2 * 2 ^ n, by rw [pow_succ']; omega⟩ :=
      Fin.ext (by simp [pow_succ'])
    rw [hlast, dyadicStepFun_even prev (Nat.lt_succ_self (2 ^ n))]
    exact prev.2.2.1
  · have hj' : j < 2 * 2 ^ n := by simpa [pow_succ'] using hj
    have hk : j / 2 < 2 ^ n := by omega
    by_cases hmod : j % 2 = 0
    · rw [show (⟨j, Nat.lt_succ_of_lt hj⟩ : Fin _) = ⟨2 * (j / 2), by rw [pow_succ']; omega⟩
        from Fin.ext (by dsimp; omega),
        show (⟨j + 1, Nat.succ_lt_succ hj⟩ : Fin _) = ⟨2 * (j / 2) + 1, by rw [pow_succ']; omega⟩
        from Fin.ext (by dsimp; omega),
        dyadicStepFun_even prev (Nat.lt_succ_of_lt hk), dyadicStepFun_odd prev hk]
      exact wayBelow_dyadicMid _
    · rw [show (⟨j, Nat.lt_succ_of_lt hj⟩ : Fin _) = ⟨2 * (j / 2) + 1, by rw [pow_succ']; omega⟩
        from Fin.ext (by dsimp; omega),
        show (⟨j + 1, Nat.succ_lt_succ hj⟩ : Fin _) = ⟨2 * (j / 2 + 1), by rw [pow_succ']; omega⟩
        from Fin.ext (by dsimp; omega),
        dyadicStepFun_odd prev hk, dyadicStepFun_even prev (Nat.succ_lt_succ hk)]
      exact dyadicMid_wayBelow _

private noncomputable def dyadicTower {P : Type*} [Preorder P] [IsContinuousPreorder P]
    {p q : P} (hpq : WayBelow p q) (n : ℕ) :
    { f : Fin (2 ^ n + 1) → P // IsDyadicLevel p q n f } :=
  Nat.rec
    ⟨fun i ↦ if i.1 = 0 then p else q,
      ⟨by simp, by simp [Fin.last], fun i hi ↦ by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using hpq⟩⟩
    (fun _ prev ↦ ⟨dyadicStepFun prev, isDyadicLevel_step prev⟩)
    n

/-- Coherent dyadic interpolation grid `Fin (2 ^ n + 1) → P` at level `n` between `p` and `q`
constructed inductively via `Nat.rec` from `hpq : WayBelow p q`. -/
noncomputable def dyadicGrid {P : Type*} [Preorder P] [IsContinuousPreorder P] {p q : P}
    (hpq : WayBelow p q) (n : ℕ) : Fin (2 ^ n + 1) → P :=
  (dyadicTower hpq n).1

variable {P : Type*} [Preorder P] [IsContinuousPreorder P] {p q : P}

/-- At index `0`, `dyadicGrid hpq n` evaluates to the left endpoint `p`. -/
@[simp]
theorem dyadicGrid_zero (hpq : WayBelow p q) (n : ℕ) :
    dyadicGrid hpq n 0 = p :=
  (dyadicTower hpq n).2.1

/-- At the last index `Fin.last (2 ^ n)`, `dyadicGrid hpq n` evaluates to the right endpoint `q`. -/
@[simp]
theorem dyadicGrid_last (hpq : WayBelow p q) (n : ℕ) :
    dyadicGrid hpq n (Fin.last (2 ^ n)) = q :=
  (dyadicTower hpq n).2.2.1

/-- Adjacent points in `dyadicGrid hpq n` are related by `WayBelow`. -/
theorem dyadicGrid_step_wayBelow (hpq : WayBelow p q) {n i : ℕ} (hi : i < 2 ^ n) :
    WayBelow (dyadicGrid hpq n ⟨i, Nat.lt_succ_of_lt hi⟩)
      (dyadicGrid hpq n ⟨i + 1, Nat.succ_lt_succ hi⟩) :=
  (dyadicTower hpq n).2.2.2 i hi

private lemma dyadicGrid_wayBelow_add (hpq : WayBelow p q) (n : ℕ) :
    ∀ (k i : ℕ) (hik : i + 1 + k < 2 ^ n + 1),
      WayBelow (dyadicGrid hpq n ⟨i, by omega⟩) (dyadicGrid hpq n ⟨i + 1 + k, hik⟩)
  | 0, i, hik => dyadicGrid_step_wayBelow hpq (by omega)
  | k + 1, i, hik =>
    (dyadicGrid_wayBelow_add hpq n k i (by omega)).mono le_rfl
      (dyadicGrid_step_wayBelow hpq (n := n) (i := i + 1 + k) (by omega)).le_of_preorder

/-- Strictly increasing indices in `dyadicGrid hpq n` yield `WayBelow`-related elements. -/
theorem dyadicGrid_wayBelow_of_lt (hpq : WayBelow p q) {n : ℕ} {i j : Fin (2 ^ n + 1)}
    (hij : i < j) : WayBelow (dyadicGrid hpq n i) (dyadicGrid hpq n j) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (hij : i.1 < j.1)
  have hik : i.1 + 1 + k < 2 ^ n + 1 := by have := j.isLt; omega
  have h := dyadicGrid_wayBelow_add hpq n k i.1 hik
  have hi_eq : (⟨i.1, by omega⟩ : Fin (2 ^ n + 1)) = i := Fin.ext rfl
  have hj_eq : (⟨i.1 + 1 + k, hik⟩ : Fin (2 ^ n + 1)) = j := Fin.ext (by dsimp; omega)
  rwa [hi_eq, hj_eq] at h

/-- Level-to-level coherence: doubling index `i` at level `n + 1` gives the same element as index
`i` at level `n`. -/
theorem dyadicGrid_double (hpq : WayBelow p q) {n i : ℕ} (hi : i < 2 ^ n + 1) :
    dyadicGrid hpq (n + 1) ⟨2 * i, by rw [pow_succ']; omega⟩ = dyadicGrid hpq n ⟨i, hi⟩ :=
  dyadicStepFun_even (dyadicTower hpq n) hi

private lemma dyadicGrid_congr (hpq : WayBelow p q) {n m : ℕ} (hnm : n = m)
    {i : Fin (2 ^ n + 1)} {j : Fin (2 ^ m + 1)} (hij : i.1 = j.1) :
    dyadicGrid hpq n i = dyadicGrid hpq m j := by
  subst hnm; exact congrArg (dyadicGrid hpq n) (Fin.ext hij)

/-- Scaling index `i` by `2 ^ m` at level `n + m` preserves the value of `dyadicGrid`. -/
theorem dyadicGrid_mul_two_pow (hpq : WayBelow p q) {n i : ℕ} (hi : i < 2 ^ n + 1) (m : ℕ) :
    dyadicGrid hpq (n + m) ⟨i * 2 ^ m, Nat.lt_succ_of_le
      ((Nat.mul_le_mul_right (2 ^ m) (Nat.lt_succ_iff.mp hi)).trans_eq
        (pow_add 2 n m).symm)⟩ = dyadicGrid hpq n ⟨i, hi⟩ := by
  induction m with
  | zero => exact dyadicGrid_congr hpq rfl (by simp)
  | succ m ih =>
    have him' : i * 2 ^ m < 2 ^ (n + m) + 1 := mul_two_pow_lt hi
    have hstep : dyadicGrid hpq (n + (m + 1)) ⟨i * 2 ^ (m + 1), mul_two_pow_lt hi⟩ =
        dyadicGrid hpq (n + m + 1) ⟨2 * (i * 2 ^ m), by rw [pow_succ']; omega⟩ :=
      dyadicGrid_congr hpq (Nat.add_assoc n m 1).symm (by ring)
    exact hstep.trans ((dyadicGrid_double hpq him').trans ih)

/-- Well-definedness across representations: if `k₁ * 2 ^ n₂ = k₂ * 2 ^ n₁`, then `dyadicGrid`
takes the same value at `(n₁, k₁)` and `(n₂, k₂)`. -/
theorem dyadicGrid_eq_of_cross_mul (hpq : WayBelow p q) {k₁ n₁ k₂ n₂ : ℕ}
    (hk₁ : k₁ < 2 ^ n₁ + 1) (hk₂ : k₂ < 2 ^ n₂ + 1) (hcross : k₁ * 2 ^ n₂ = k₂ * 2 ^ n₁) :
    dyadicGrid hpq n₁ ⟨k₁, hk₁⟩ = dyadicGrid hpq n₂ ⟨k₂, hk₂⟩ :=
  (dyadicGrid_mul_two_pow hpq hk₁ n₂).symm.trans
    ((dyadicGrid_congr hpq (Nat.add_comm n₁ n₂) hcross).trans
      (dyadicGrid_mul_two_pow hpq hk₂ n₁))

end DyadicTower

section DyadicFamily

variable {P : Type*} [Preorder P] [IsContinuousPreorder P] {p q : P}

/-- Dyadic interpolation family `Rat.dyadicUnitOpen → P` constructed from `hpq : WayBelow p q`
by evaluating `dyadicGrid` on any representation `k / 2 ^ n`. -/
noncomputable def dyadicFamily (hpq : WayBelow p q) (d : Rat.dyadicUnitOpen) : P :=
  dyadicGrid hpq
    (Rat.mem_dyadicUnitOpen.mp d.2).choose_spec.choose
    ⟨(Rat.mem_dyadicUnitOpen.mp d.2).choose,
      Nat.lt_succ_of_lt (Rat.mem_dyadicUnitOpen.mp d.2).choose_spec.choose_spec.2.1⟩

/-- Evaluation equation for `dyadicFamily`: for any representation `d.1 = k / 2 ^ n` with
`k < 2 ^ n`, `dyadicFamily hpq d` equals `dyadicGrid hpq n ⟨k, Nat.lt_succ_of_lt hkn⟩`
(note `0 < k` holds automatically from `0 < d.1`). -/
theorem dyadicFamily_eq_dyadicGrid (hpq : WayBelow p q) {d : Rat.dyadicUnitOpen}
    {k n : ℕ} (hkn : k < 2 ^ n) (hd : (d : ℚ) = (k : ℚ) / (2 : ℚ) ^ n) :
    dyadicFamily hpq d = dyadicGrid hpq n ⟨k, Nat.lt_succ_of_lt hkn⟩ := by
  let k₀ := (Rat.mem_dyadicUnitOpen.mp d.2).choose
  let n₀ := (Rat.mem_dyadicUnitOpen.mp d.2).choose_spec.choose
  have hspec := (Rat.mem_dyadicUnitOpen.mp d.2).choose_spec.choose_spec
  have heq_q : (k₀ : ℚ) / (2 : ℚ) ^ n₀ = (k : ℚ) / (2 : ℚ) ^ n := hspec.2.2.symm.trans hd
  have hcross_q : (k₀ : ℚ) * (2 : ℚ) ^ n = (k : ℚ) * (2 : ℚ) ^ n₀ :=
    (div_eq_div_iff (by positivity) (by positivity)).mp heq_q
  have hcross : k₀ * 2 ^ n = k * 2 ^ n₀ := by exact_mod_cast hcross_q
  exact dyadicGrid_eq_of_cross_mul hpq (Nat.lt_succ_of_lt hspec.2.1) (Nat.lt_succ_of_lt hkn)
    hcross

/-- Every element of `dyadicFamily hpq` lies way above `p`. -/
theorem wayBelow_dyadicFamily_left (hpq : WayBelow p q) (d : Rat.dyadicUnitOpen) :
    WayBelow p (dyadicFamily hpq d) := by
  obtain ⟨k, n, hk, hkn, hd⟩ := Rat.mem_dyadicUnitOpen.mp d.2
  rw [dyadicFamily_eq_dyadicGrid hpq hkn hd]
  have hwb := dyadicGrid_wayBelow_of_lt hpq
    (by simpa [Fin.lt_def] using hk : (0 : Fin (2 ^ n + 1)) < ⟨k, Nat.lt_succ_of_lt hkn⟩)
  rwa [dyadicGrid_zero hpq n] at hwb

/-- Every element of `dyadicFamily hpq` lies way below `q`. -/
theorem wayBelow_dyadicFamily_right (hpq : WayBelow p q) (d : Rat.dyadicUnitOpen) :
    WayBelow (dyadicFamily hpq d) q := by
  obtain ⟨k, n, _, hkn, hd⟩ := Rat.mem_dyadicUnitOpen.mp d.2
  rw [dyadicFamily_eq_dyadicGrid hpq hkn hd]
  have hwb := dyadicGrid_wayBelow_of_lt hpq
    (by simpa [Fin.lt_def] using hkn : ⟨k, Nat.lt_succ_of_lt hkn⟩ < Fin.last (2 ^ n))
  rwa [dyadicGrid_last hpq n] at hwb

/-- Every element of `dyadicFamily hpq` satisfies `p ≤ dyadicFamily hpq d`. -/
theorem le_dyadicFamily_left (hpq : WayBelow p q) (d : Rat.dyadicUnitOpen) :
    p ≤ dyadicFamily hpq d :=
  (wayBelow_dyadicFamily_left hpq d).le_of_preorder

/-- Every element of `dyadicFamily hpq` satisfies `dyadicFamily hpq d ≤ q`. -/
theorem dyadicFamily_le_right (hpq : WayBelow p q) (d : Rat.dyadicUnitOpen) :
    dyadicFamily hpq d ≤ q :=
  (wayBelow_dyadicFamily_right hpq d).le_of_preorder

/-- Strictly smaller dyadic rationals in `Rat.dyadicUnitOpen` map to `WayBelow`-related elements
under `dyadicFamily hpq`. -/
theorem dyadicFamily_wayBelow_of_lt (hpq : WayBelow p q) {d₁ d₂ : Rat.dyadicUnitOpen}
    (hd : d₁ < d₂) : WayBelow (dyadicFamily hpq d₁) (dyadicFamily hpq d₂) := by
  obtain ⟨k₁, n₁, _, hkn₁, hd₁⟩ := Rat.mem_dyadicUnitOpen.mp d₁.2
  obtain ⟨k₂, n₂, _, hkn₂, hd₂⟩ := Rat.mem_dyadicUnitOpen.mp d₂.2
  have h1 : k₁ * 2 ^ n₂ < 2 ^ (n₁ + n₂) :=
    pow_add 2 n₁ n₂ ▸ Nat.mul_lt_mul_of_pos_right hkn₁ (by positivity)
  have h2 : k₂ * 2 ^ n₁ < 2 ^ (n₁ + n₂) :=
    add_comm n₁ n₂ ▸ pow_add 2 n₂ n₁ ▸ Nat.mul_lt_mul_of_pos_right hkn₂ (by positivity)
  have hd₁' : (d₁ : ℚ) = ((k₁ * 2 ^ n₂ : ℕ) : ℚ) / (2 : ℚ) ^ (n₁ + n₂) := by
    rw [hd₁]; push_cast; rw [pow_add]; field_simp
  have hd₂' : (d₂ : ℚ) = ((k₂ * 2 ^ n₁ : ℕ) : ℚ) / (2 : ℚ) ^ (n₁ + n₂) := by
    rw [hd₂]; push_cast; rw [pow_add]; field_simp
  have hlt_q : ((k₁ * 2 ^ n₂ : ℕ) : ℚ) / (2 : ℚ) ^ (n₁ + n₂) <
      ((k₂ * 2 ^ n₁ : ℕ) : ℚ) / (2 : ℚ) ^ (n₁ + n₂) :=
    hd₁' ▸ hd₂' ▸ Subtype.coe_lt_coe.mpr hd
  have hlt : k₁ * 2 ^ n₂ < k₂ * 2 ^ n₁ := by
    exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0 : ℚ) < (2 : ℚ) ^ (n₁ + n₂))).mp
      hlt_q
  rw [dyadicFamily_eq_dyadicGrid hpq h1 hd₁', dyadicFamily_eq_dyadicGrid hpq h2 hd₂']
  exact dyadicGrid_wayBelow_of_lt hpq (Fin.mk_lt_mk.mpr hlt)

/-- The dyadic interpolation family `dyadicFamily hpq` is monotone. -/
theorem dyadicFamily_mono (hpq : WayBelow p q) : Monotone (dyadicFamily hpq) := by
  intro d₁ d₂ hd
  rcases lt_or_eq_of_le hd with hlt | rfl
  · exact (dyadicFamily_wayBelow_of_lt hpq hlt).le_of_preorder
  · exact le_rfl

/-- When no compact element lies in `[p, q]`, no element of `dyadicFamily hpq` is compact. -/
theorem not_isCompactElement_dyadicFamily (hpq : WayBelow p q)
    (hno : ¬ ∃ k : P, IsCompactElement k ∧ p ≤ k ∧ k ≤ q) (d : Rat.dyadicUnitOpen) :
    ¬ IsCompactElement (dyadicFamily hpq d) :=
  not_isCompactElement_of_between hno (le_dyadicFamily_left hpq d) (dyadicFamily_le_right hpq d)

/-- When no compact element lies in `[p, q]`, `WayBelow` along `dyadicFamily hpq` characterizes
strict order on `Rat.dyadicUnitOpen`. -/
@[simp]
theorem dyadicFamily_wayBelow_iff (hpq : WayBelow p q)
    (hno : ¬ ∃ k : P, IsCompactElement k ∧ p ≤ k ∧ k ≤ q) {d₁ d₂ : Rat.dyadicUnitOpen} :
    WayBelow (dyadicFamily hpq d₁) (dyadicFamily hpq d₂) ↔ d₁ < d₂ := by
  refine ⟨fun hwb ↦ ?_, dyadicFamily_wayBelow_of_lt hpq⟩
  by_contra hnot
  have hself : WayBelow (dyadicFamily hpq d₁) (dyadicFamily hpq d₁) :=
    hwb.mono le_rfl (dyadicFamily_mono hpq (not_lt.mp hnot))
  exact not_isCompactElement_dyadicFamily hpq hno d₁ (wayBelow_self_iff_isCompactElement.mp hself)

/-- When no compact element lies in `[p, q]`, `dyadicFamily hpq` is strictly monotone. -/
theorem dyadicFamily_strictMono (hpq : WayBelow p q)
    (hno : ¬ ∃ k : P, IsCompactElement k ∧ p ≤ k ∧ k ≤ q) :
    StrictMono (dyadicFamily hpq) := fun d₁ _ hd ↦
  lt_iff_le_not_ge.mpr ⟨(dyadicFamily_wayBelow_of_lt hpq hd).le_of_preorder, fun hle ↦
    not_isCompactElement_dyadicFamily hpq hno d₁
      (wayBelow_self_iff_isCompactElement.mp
        ((dyadicFamily_wayBelow_of_lt hpq hd).mono le_rfl hle))⟩

/-- When no compact element lies in `[p, q]`, `dyadicFamily hpq` is injective. -/
theorem dyadicFamily_injective (hpq : WayBelow p q)
    (hno : ¬ ∃ k : P, IsCompactElement k ∧ p ≤ k ∧ k ≤ q) :
    Function.Injective (dyadicFamily hpq) :=
  (dyadicFamily_strictMono hpq hno).injective

end DyadicFamily

end Papers.arxiv_2504_04189
