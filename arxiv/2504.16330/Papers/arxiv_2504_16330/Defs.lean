module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Soobin Choi, Valentina Cepeda, Andres Gomez, and Shaoning Han, "Rank-one convexification for
quadratic optimization problems with step function penalties", arXiv:2504.16330 (v1),
https://arxiv.org/abs/2504.16330. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_16330/README.md. -/

public import PaperLib.Optimization.Conic.CopositiveSchur
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.ENNReal.Inv

/-!
# Core Definitions for Rank-One Convexification of Step-Penalized Quadratics

This module defines the algebraic helpers, mixed-integer sets, convex hull candidate sets,
and extended lifted sets used throughout the formalization of rank-one convexification for
quadratic optimization problems with step function penalties (`arXiv:2504.16330v1`).

## Main declarations

### Scalar and support helpers
* `Papers.arxiv_2504_16330.posPart`, `Papers.arxiv_2504_16330.negPart`:
  positive and negative parts `(c)_+ = max c 0` and `(c)_- = min c 0`.
* `Papers.arxiv_2504_16330.quadDiv`: extended-valued perspective `u^2 / r` in `ENNReal`
  encoding `0 / 0 = 0` and `a / 0 = ⊤` for `a > 0`.
* `Papers.arxiv_2504_16330.suppFinset`, `Papers.arxiv_2504_16330.posSupp`,
  `Papers.arxiv_2504_16330.negSupp`: support, positive-support, and negative-support finsets.

### Sign-indicator predicates, big-M and step-penalty equivalences, and mixed-integer sets
* `Papers.arxiv_2504_16330.IsBinary`, `Papers.arxiv_2504_16330.InUnitBox`:
  binary `{0, 1}^n` and unit-box `[0, 1]^n` predicates.
* `Papers.arxiv_2504_16330.SignIndicator`,
  `Papers.arxiv_2504_16330.OneSidedSignIndicator`,
  `Papers.arxiv_2504_16330.ZeroIndicator`: two-sided sign-indicator, one-sided
  sign-indicator, and zero-indicator constraints.
* `Papers.arxiv_2504_16330.signIndicator_iff_bigM`,
  `Papers.arxiv_2504_16330.isLeast_twoSidedObj_stepPenalty`,
  `Papers.arxiv_2504_16330.mem_epigraphSet_iff_extendedReformulation`,
  `Papers.arxiv_2504_16330.mem_rankOneSet_iff_extendedReformulation`:
  big-M linearization, step-function penalty equivalence, and nonnegative split indicator
  reformulations.
* `Papers.arxiv_2504_16330.epigraphSet`,
  `Papers.arxiv_2504_16330.oneSidedEpigraphSet`,
  `Papers.arxiv_2504_16330.indicatorEpigraphSet`,
  `Papers.arxiv_2504_16330.indicatorOneSet`,
  `Papers.arxiv_2504_16330.indicatorRankOneSet`,
  `Papers.arxiv_2504_16330.signIndicatorSet`:
  mixed-integer epigraph and indicator sets.
* `Papers.arxiv_2504_16330.rankOneSet`, `Papers.arxiv_2504_16330.rankOneRelaxPos`,
  `Papers.arxiv_2504_16330.rankOneHullSet`,
  `Papers.arxiv_2504_16330.oneSidedRankOneSet`,
  `Papers.arxiv_2504_16330.oneSidedRankOneHullSet`,
  `Papers.arxiv_2504_16330.oneSidedRankOneTrivialHullSet`:
  rank-one mixed-integer sets and their closed convex hull descriptions.
* `Papers.arxiv_2504_16330.extendedSet`,
  `Papers.arxiv_2504_16330.oneSidedExtendedSet`,
  `Papers.arxiv_2504_16330.indicatorExtendedSet`:
  extended lifted sets in `(x, X, z)`. Bordered block matrices, copositive Schur complements, and
  Frobenius inner products (`⟪A, B⟫_ℝ`, `Matrix.borderBlock`, `Matrix.IsCopositive`,
  `Matrix.IsSymmCopositive`) are imported from `PaperLib.Optimization.Conic.CopositiveSchur`.

## Source correspondence

Corresponds to the notation, formulations, and mixed-integer sets in Sections 1, 3, 4, 5, and 6 of
`arXiv:2504.16330v1`.
-/

@[expose] public section

open Matrix
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_16330

/-! ### Positive and negative parts -/

/-- Positive part `(c)_+ = max c 0` of a real number. -/
def posPart (c : ℝ) : ℝ := max c 0

/-- Negative part `(c)_- = min c 0` of a real number. -/
def negPart (c : ℝ) : ℝ := min c 0

/-- Definitional formula for `posPart`. -/
lemma posPart_def (c : ℝ) : posPart c = max c 0 := rfl

/-- Definitional formula for `negPart`. -/
lemma negPart_def (c : ℝ) : negPart c = min c 0 := rfl

lemma posPart_nonneg (c : ℝ) : 0 ≤ posPart c := le_max_right c 0

lemma negPart_nonpos (c : ℝ) : negPart c ≤ 0 := min_le_right c 0

lemma posPart_add_negPart (c : ℝ) : posPart c + negPart c = c := by
  simp [posPart_def, negPart_def]

lemma posPart_mul_negPart (c : ℝ) : posPart c * negPart c = 0 := by
  rw [posPart_def, negPart_def]
  rcases le_total c 0 with hc | hc
  · simp [max_eq_right hc]
  · simp [min_eq_right hc]

lemma posPart_sq_add_negPart_sq (c : ℝ) : posPart c ^ 2 + negPart c ^ 2 = c ^ 2 := by
  calc
    posPart c ^ 2 + negPart c ^ 2
        = (posPart c + negPart c) ^ 2 - 2 * (posPart c * negPart c) := by ring
    _ = c ^ 2 := by rw [posPart_add_negPart, posPart_mul_negPart]; ring

lemma posPart_neg (c : ℝ) : posPart (-c) = -negPart c := by
  rw [posPart_def, negPart_def]
  rcases le_total c 0 with hc | hc
  · rw [max_eq_left (by linarith), min_eq_left hc]
  · rw [max_eq_right (by linarith), min_eq_right hc, neg_zero]

lemma negPart_neg (c : ℝ) : negPart (-c) = -posPart c := by
  rw [posPart_def, negPart_def]
  rcases le_total c 0 with hc | hc
  · rw [min_eq_right (by linarith), max_eq_right hc, neg_zero]
  · rw [min_eq_left (by linarith), max_eq_left hc]

@[simp]
lemma posPart_zero : posPart 0 = 0 := max_self 0

@[simp]
lemma negPart_zero : negPart 0 = 0 := min_self 0

lemma posPart_eq_zero_iff (c : ℝ) : posPart c = 0 ↔ c ≤ 0 := by
  rw [posPart_def, max_eq_right_iff]

lemma negPart_eq_zero_iff (c : ℝ) : negPart c = 0 ↔ 0 ≤ c := by
  rw [negPart_def, min_eq_right_iff]

lemma posPart_of_nonneg {c : ℝ} (hc : 0 ≤ c) : posPart c = c := max_eq_left hc

lemma negPart_of_nonpos {c : ℝ} (hc : c ≤ 0) : negPart c = c := min_eq_left hc

lemma posPart_of_nonpos {c : ℝ} (hc : c ≤ 0) : posPart c = 0 := max_eq_right hc

lemma negPart_of_nonneg {c : ℝ} (hc : 0 ≤ c) : negPart c = 0 := min_eq_right hc

/-! ### Extended quadratic perspective -/

/-- Extended-valued quadratic perspective `u^2 / r` in `ℝ≥0∞`, obeying the convention
`0 / 0 = 0` and `a / 0 = ⊤` for `a > 0`. -/
noncomputable def quadDiv (u r : ℝ) : ℝ≥0∞ :=
  if u = 0 then 0 else ENNReal.ofReal (u ^ 2) / ENNReal.ofReal r

/-- Definitional formula for `quadDiv`. -/
lemma quadDiv_def (u r : ℝ) :
    quadDiv u r = if u = 0 then 0 else ENNReal.ofReal (u ^ 2) / ENNReal.ofReal r := rfl

@[simp]
lemma quadDiv_zero_left (r : ℝ) : quadDiv 0 r = 0 := by
  simp [quadDiv_def]

lemma quadDiv_of_pos (u : ℝ) {r : ℝ} (hr : 0 < r) :
    quadDiv u r = ENNReal.ofReal (u ^ 2 / r) := by
  rw [quadDiv_def]
  split_ifs with hu
  · simp [hu]
  · rw [ENNReal.ofReal_div_of_pos hr]

lemma quadDiv_eq_top_iff (u r : ℝ) : quadDiv u r = ⊤ ↔ u ≠ 0 ∧ r ≤ 0 := by
  rw [quadDiv_def]
  split_ifs with hu
  · simp [hu]
  · constructor
    · intro htop
      refine ⟨hu, ?_⟩
      by_contra hr
      push Not at hr
      have hdiv : ENNReal.ofReal (u ^ 2) / ENNReal.ofReal r = ENNReal.ofReal (u ^ 2 / r) :=
        (ENNReal.ofReal_div_of_pos hr).symm
      rw [hdiv] at htop
      exact ENNReal.ofReal_ne_top htop
    · rintro ⟨-, hr⟩
      have hden : ENNReal.ofReal r = 0 := ENNReal.ofReal_eq_zero.mpr hr
      have hnum : ENNReal.ofReal (u ^ 2) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact sq_pos_of_ne_zero hu
      rw [hden, ENNReal.div_zero hnum]

lemma quadDiv_le_ofReal_iff (u : ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    quadDiv u r ≤ ENNReal.ofReal t ↔ u ^ 2 ≤ t * r := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [mul_nonneg ht hr]
  · rcases hr.eq_or_lt with rfl | hrpos
    · have htop : quadDiv u 0 = ⊤ := (quadDiv_eq_top_iff u 0).mpr ⟨hu, le_rfl⟩
      rw [htop, top_le_iff]
      constructor
      · intro h; exact absurd h ENNReal.ofReal_ne_top
      · intro h; exfalso; linarith [sq_pos_of_ne_zero hu]
    · rw [quadDiv_of_pos u hrpos, ENNReal.ofReal_le_ofReal_iff ht, div_le_iff₀ hrpos]

lemma quadDiv_coe_le_coe_iff (u : ℝ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ((quadDiv u r : ℝ≥0∞) : EReal) ≤ (t : EReal) ↔ 0 ≤ t ∧ u ^ 2 ≤ t * r := by
  constructor
  · intro h
    have h0 : (0 : EReal) ≤ ((quadDiv u r : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_nonneg (quadDiv u r)
    have ht0 : (0 : EReal) ≤ (t : EReal) := le_trans h0 h
    have ht : 0 ≤ t := EReal.coe_le_coe_iff.mp ht0
    refine ⟨ht, ?_⟩
    rw [← quadDiv_le_ofReal_iff u hr ht]
    have hcoe : (t : EReal) = ((ENNReal.ofReal t : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left ht]
    rw [hcoe] at h
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp h
  · rintro ⟨ht, hle⟩
    have hcoe : (t : EReal) = ((ENNReal.ofReal t : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left ht]
    rw [hcoe, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact (quadDiv_le_ofReal_iff u hr ht).mpr hle

lemma quadDiv_posPart_add_negPart_le_coe_iff (s : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (t : ℝ) :
    (((quadDiv (posPart s) r₁ + quadDiv (negPart s) r₂ : ℝ≥0∞) : EReal) ≤ (t : EReal)) ↔
      0 ≤ t ∧ posPart s ^ 2 ≤ t * r₁ ∧ negPart s ^ 2 ≤ t * r₂ := by
  rcases le_total s 0 with hs | hs
  · have hpos : posPart s = 0 := posPart_of_nonpos hs
    rw [hpos, quadDiv_zero_left, zero_add, quadDiv_coe_le_coe_iff _ hr₂ t]
    constructor
    · rintro ⟨ht, hneg⟩
      exact ⟨ht, by simpa using mul_nonneg ht hr₁, hneg⟩
    · rintro ⟨ht, -, hneg⟩
      exact ⟨ht, hneg⟩
  · have hneg : negPart s = 0 := negPart_of_nonneg hs
    rw [hneg, quadDiv_zero_left, add_zero, quadDiv_coe_le_coe_iff _ hr₁ t]
    constructor
    · rintro ⟨ht, hpos⟩
      exact ⟨ht, hpos, by simpa using mul_nonneg ht hr₂⟩
    · rintro ⟨ht, hpos, -⟩
      exact ⟨ht, hpos⟩

lemma quadDiv_posPart_add_negPart_sq_le_coe_iff (s : ℝ) {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (t : ℝ) :
    (((quadDiv (posPart s) r₁ + ENNReal.ofReal (negPart s ^ 2) : ℝ≥0∞) : EReal) ≤ (t : EReal)) ↔
      0 ≤ t ∧ posPart s ^ 2 ≤ t * r₁ ∧ negPart s ^ 2 ≤ t := by
  have hneg : ENNReal.ofReal (negPart s ^ 2) = quadDiv (negPart s) 1 := by
    rw [quadDiv_of_pos (negPart s) zero_lt_one, div_one]
  rw [hneg, quadDiv_posPart_add_negPart_le_coe_iff s hr₁ zero_le_one t, mul_one]

lemma quadDiv_antitone_right (u : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    quadDiv u r₂ ≤ quadDiv u r₁ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rcases hr₁.eq_or_lt with rfl | hr₁pos
    · rw [(quadDiv_eq_top_iff u 0).mpr ⟨hu, le_rfl⟩]
      exact le_top
    · have hr₂pos : 0 < r₂ := lt_of_lt_of_le hr₁pos h
      rw [quadDiv_of_pos u hr₁pos, quadDiv_of_pos u hr₂pos]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg u) hr₁pos h)

/-! ### Support finsets -/

/-- Support finset `{i | d i ≠ 0}` of a vector `d : n → ℝ`. -/
noncomputable def suppFinset {n : Type*} [Fintype n] (d : n → ℝ) : Finset n := by
  classical exact Finset.univ.filter (fun i ↦ d i ≠ 0)

/-- Positive support finset `{i | 0 < d i}` of a vector `d : n → ℝ`. -/
noncomputable def posSupp {n : Type*} [Fintype n] (d : n → ℝ) : Finset n := by
  classical exact Finset.univ.filter (fun i ↦ 0 < d i)

/-- Negative support finset `{i | d i < 0}` of a vector `d : n → ℝ`. -/
noncomputable def negSupp {n : Type*} [Fintype n] (d : n → ℝ) : Finset n := by
  classical exact Finset.univ.filter (fun i ↦ d i < 0)

@[simp]
lemma mem_suppFinset {n : Type*} [Fintype n] {d : n → ℝ} {i : n} :
    i ∈ suppFinset d ↔ d i ≠ 0 := by
  classical simp [suppFinset]

@[simp]
lemma mem_posSupp {n : Type*} [Fintype n] {d : n → ℝ} {i : n} :
    i ∈ posSupp d ↔ 0 < d i := by
  classical simp [posSupp]

@[simp]
lemma mem_negSupp {n : Type*} [Fintype n] {d : n → ℝ} {i : n} :
    i ∈ negSupp d ↔ d i < 0 := by
  classical simp [negSupp]

lemma disjoint_posSupp_negSupp {n : Type*} [Fintype n] (d : n → ℝ) :
    Disjoint (posSupp d) (negSupp d) := by
  rw [Finset.disjoint_left]
  intro i hpos hneg
  rw [mem_posSupp] at hpos
  rw [mem_negSupp] at hneg
  linarith

lemma posSupp_union_negSupp {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    posSupp d ∪ negSupp d = suppFinset d := by
  ext i
  simp only [Finset.mem_union, mem_posSupp, mem_negSupp, mem_suppFinset]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt

lemma posSupp_eq_univ_of_pos {n : Type*} [Fintype n] {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    posSupp d = Finset.univ := by
  ext i
  simp [hd i]

lemma negSupp_eq_empty_of_nonneg {n : Type*} [Fintype n] {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    negSupp d = ∅ := by
  ext i
  simp only [mem_negSupp, Finset.notMem_empty, iff_false, not_lt]
  exact hd i

/-! ### Canonical Frobenius inner product helpers -/

lemma frobenius_inner_vecMulVec_self {n : Type*} [Fintype n] (d : n → ℝ) (X : Matrix n n ℝ) :
    ⟪Matrix.vecMulVec d d, X⟫_ℝ = dotProduct d (X *ᵥ d) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Frobenius inner product of two positive semidefinite real matrices is nonnegative. -/
theorem frobenius_inner_nonneg_of_posSemidef {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hA.isHermitian.eq]
  exact hA.trace_mul_nonneg hB

/-! ### Sign-indicator predicates -/

/-- Binary constraint `z ∈ {0, 1}^n`. -/
def IsBinary {n : Type*} (z : n → ℝ) : Prop :=
  ∀ i, z i = 0 ∨ z i = 1

/-- Unit-box constraint `z ∈ [0, 1]^n`. -/
def InUnitBox {n : Type*} (z : n → ℝ) : Prop :=
  ∀ i, 0 ≤ z i ∧ z i ≤ 1

/-- Two-sided sign-indicator constraint `x_i z_i ≥ 0` and `x_i (1 - z_i) ≤ 0` for all `i`. -/
def SignIndicator {n : Type*} (x z : n → ℝ) : Prop :=
  ∀ i, 0 ≤ x i * z i ∧ x i * (1 - z i) ≤ 0

/-- One-sided sign-indicator constraint `x_i (1 - z_i) ≤ 0` for all `i`. -/
def OneSidedSignIndicator {n : Type*} (x z : n → ℝ) : Prop :=
  ∀ i, x i * (1 - z i) ≤ 0

/-- Zero-indicator constraint `x_i (1 - z_i) = 0` for all `i`. -/
def ZeroIndicator {n : Type*} (x z : n → ℝ) : Prop :=
  ∀ i, x i * (1 - z i) = 0

/-- Definitional unfolding of `IsBinary`. -/
lemma isBinary_def {n : Type*} (z : n → ℝ) :
    IsBinary z ↔ ∀ i, z i = 0 ∨ z i = 1 := Iff.rfl

/-- Definitional unfolding of `InUnitBox`. -/
lemma inUnitBox_def {n : Type*} (z : n → ℝ) :
    InUnitBox z ↔ ∀ i, 0 ≤ z i ∧ z i ≤ 1 := Iff.rfl

/-- Definitional unfolding of `SignIndicator`. -/
lemma signIndicator_def {n : Type*} (x z : n → ℝ) :
    SignIndicator x z ↔ ∀ i, 0 ≤ x i * z i ∧ x i * (1 - z i) ≤ 0 := Iff.rfl

/-- Definitional unfolding of `OneSidedSignIndicator`. -/
lemma oneSidedSignIndicator_def {n : Type*} (x z : n → ℝ) :
    OneSidedSignIndicator x z ↔ ∀ i, x i * (1 - z i) ≤ 0 := Iff.rfl

/-- Definitional unfolding of `ZeroIndicator`. -/
lemma zeroIndicator_def {n : Type*} (x z : n → ℝ) :
    ZeroIndicator x z ↔ ∀ i, x i * (1 - z i) = 0 := Iff.rfl

lemma IsBinary.inUnitBox {n : Type*} {z : n → ℝ} (hz : IsBinary z) : InUnitBox z := by
  intro i
  rcases hz i with h | h <;> simp [h]

lemma signIndicator_iff_of_isBinary {n : Type*} {x z : n → ℝ} (hz : IsBinary z) :
    SignIndicator x z ↔ ∀ i, (z i = 1 → 0 ≤ x i) ∧ (z i = 0 → x i ≤ 0) := by
  constructor
  · intro h i
    rcases h i with ⟨h1, h2⟩
    refine ⟨fun hz1 ↦ ?_, fun hz0 ↦ ?_⟩
    · simpa [hz1] using h1
    · simpa [hz0] using h2
  · intro h i
    rcases hz i with hz0 | hz1
    · refine ⟨by simp [hz0], ?_⟩
      simpa [hz0] using (h i).2 hz0
    · refine ⟨?_, by simp [hz1]⟩
      simpa [hz1] using (h i).1 hz1

lemma oneSidedSignIndicator_iff_of_isBinary {n : Type*} {x z : n → ℝ} (hz : IsBinary z) :
    OneSidedSignIndicator x z ↔ ∀ i, z i = 0 → x i ≤ 0 := by
  constructor
  · intro h i hz0
    simpa [hz0] using h i
  · intro h i
    rcases hz i with hz0 | hz1
    · simpa [hz0] using h i hz0
    · simp [hz1]

lemma zeroIndicator_iff_of_isBinary {n : Type*} {x z : n → ℝ} (hz : IsBinary z) :
    ZeroIndicator x z ↔ ∀ i, z i = 0 → x i = 0 := by
  constructor
  · intro h i hz0
    simpa [hz0] using h i
  · intro h i
    rcases hz i with hz0 | hz1
    · simpa [hz0] using h i hz0
    · simp [hz1]

lemma SignIndicator.oneSidedSignIndicator {n : Type*} {x z : n → ℝ} (h : SignIndicator x z) :
    OneSidedSignIndicator x z :=
  fun i ↦ (h i).2

lemma ZeroIndicator.oneSidedSignIndicator {n : Type*} {x z : n → ℝ} (h : ZeroIndicator x z) :
    OneSidedSignIndicator x z :=
  fun i ↦ (h i).le

/-! ### Mixed-integer sets and convex hull descriptions -/

/-- Mixed-integer quadratic epigraph set `𝒳_Q` with two-sided sign-indicator constraints. -/
def epigraphSet {n : Type*} [Fintype n] (Q : Matrix n n ℝ) : Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | IsBinary p.2.1 ∧ dotProduct p.1 (Q *ᵥ p.1) ≤ p.2.2 ∧ SignIndicator p.1 p.2.1}

/-- One-sided relaxation `𝒳_Q^-` of the mixed-integer quadratic epigraph set. -/
def oneSidedEpigraphSet {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | IsBinary p.2.1 ∧ dotProduct p.1 (Q *ᵥ p.1) ≤ p.2.2 ∧ OneSidedSignIndicator p.1 p.2.1}

/-- Mixed-integer quadratic epigraph set `𝒴_Q` with zero-indicator constraints. -/
def indicatorEpigraphSet {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | IsBinary p.2.1 ∧ dotProduct p.1 (Q *ᵥ p.1) ≤ p.2.2 ∧ ZeroIndicator p.1 p.2.1}

/-- One-dimensional quadratic epigraph set `𝒴_1` with zero-indicator constraint. -/
def indicatorOneSet : Set (ℝ × ℝ × ℝ) :=
  {p | (p.2.1 = 0 ∨ p.2.1 = 1) ∧ p.1 ^ 2 ≤ p.2.2 ∧ p.1 * (1 - p.2.1) = 0}

/-- Rank-one quadratic epigraph set `𝒴_{R1}` with zero-indicator constraints. -/
def indicatorRankOneSet {n : Type*} [Fintype n] (d : n → ℝ) : Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | IsBinary p.2.1 ∧ (dotProduct d p.1) ^ 2 ≤ p.2.2 ∧ ZeroIndicator p.1 p.2.1}

/-- Sign-indicator feasible set `𝒳_∅` without nonlinear epigraph constraints. -/
def signIndicatorSet (n : Type*) : Set ((n → ℝ) × (n → ℝ)) :=
  {p | IsBinary p.2 ∧ SignIndicator p.1 p.2}

/-- Rank-one mixed-integer epigraph set `𝒳_d` with two-sided sign-indicator constraints. -/
def rankOneSet {n : Type*} [Fintype n] (d : n → ℝ) : Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | IsBinary p.2.1 ∧ (dotProduct d p.1) ^ 2 ≤ p.2.2 ∧ SignIndicator p.1 p.2.1}

/-- Continuous relaxation `𝒳̂_d` of `𝒳_d` over the unit box using sums over all coordinates. -/
def rankOneRelaxPos {n : Type*} [Fintype n] (d : n → ℝ) : Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | InUnitBox p.2.1 ∧
    ((quadDiv (posPart (dotProduct d p.1)) (min 1 (∑ i, p.2.1 i)) +
      quadDiv (negPart (dotProduct d p.1)) (min 1 (∑ i, (1 - p.2.1 i))) : ℝ≥0∞) : EReal) ≤
      (p.2.2 : EReal)}

/-- Closed convex hull description of `𝒳_d` for an arbitrary vector `d : n → ℝ`,
splitting coordinate sums over `posSupp d` and `negSupp d`. -/
def rankOneHullSet {n : Type*} [Fintype n] (d : n → ℝ) : Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | InUnitBox p.2.1 ∧
    ((quadDiv (posPart (dotProduct d p.1))
        (min 1 ((∑ i ∈ posSupp d, p.2.1 i) + (∑ i ∈ negSupp d, (1 - p.2.1 i)))) +
      quadDiv (negPart (dotProduct d p.1))
        (min 1 ((∑ i ∈ negSupp d, p.2.1 i) + (∑ i ∈ posSupp d, (1 - p.2.1 i)))) : ℝ≥0∞) : EReal) ≤
      (p.2.2 : EReal)}

/-- One-sided rank-one mixed-integer epigraph set `𝒳_d^-`. -/
def oneSidedRankOneSet {n : Type*} [Fintype n] (d : n → ℝ) : Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | IsBinary p.2.1 ∧ (dotProduct d p.1) ^ 2 ≤ p.2.2 ∧ OneSidedSignIndicator p.1 p.2.1}

/-- Closed convex hull description of `𝒳_d^-` in the nonnegative case `d ≥ 0`. -/
def oneSidedRankOneHullSet {n : Type*} [Fintype n] (d : n → ℝ) : Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | InUnitBox p.2.1 ∧
    ((quadDiv (posPart (dotProduct d p.1)) (min 1 (∑ i ∈ suppFinset d, p.2.1 i)) +
      ENNReal.ofReal (negPart (dotProduct d p.1) ^ 2) : ℝ≥0∞) : EReal) ≤
      (p.2.2 : EReal)}

/-- Closed convex hull description of `𝒳_d^-` in the mixed-sign case `∃ i j, d i * d j < 0`. -/
def oneSidedRankOneTrivialHullSet {n : Type*} [Fintype n] (d : n → ℝ) :
    Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | InUnitBox p.2.1 ∧ (dotProduct d p.1) ^ 2 ≤ p.2.2}

/-- Extended lifted set `𝒳̄` of triples `(x, X, z)` with `X ⪰ x xᵀ`, `z ∈ {0, 1}^n`, and
two-sided sign-indicator constraints. -/
def extendedSet (n : Type*) : Set ((n → ℝ) × Matrix n n ℝ × (n → ℝ)) :=
  {p | IsBinary p.2.2 ∧ (p.2.1 - Matrix.vecMulVec p.1 p.1).PosSemidef ∧ SignIndicator p.1 p.2.2}

/-- One-sided extended lifted set `𝒳̄^-` of triples `(x, X, z)` with `X ⪰ x xᵀ`, `z ∈ {0, 1}^n`,
and one-sided sign-indicator constraints. -/
def oneSidedExtendedSet (n : Type*) : Set ((n → ℝ) × Matrix n n ℝ × (n → ℝ)) :=
  {p | IsBinary p.2.2 ∧ (p.2.1 - Matrix.vecMulVec p.1 p.1).PosSemidef ∧
    OneSidedSignIndicator p.1 p.2.2}

/-- Zero-indicator extended lifted set `𝒴̄` of triples `(x, X, z)` with `X ⪰ x xᵀ`, `z ∈ {0, 1}^n`,
and zero-indicator constraints. -/
def indicatorExtendedSet (n : Type*) : Set ((n → ℝ) × Matrix n n ℝ × (n → ℝ)) :=
  {p | IsBinary p.2.2 ∧ (p.2.1 - Matrix.vecMulVec p.1 p.1).PosSemidef ∧ ZeroIndicator p.1 p.2.2}

@[simp]
lemma mem_epigraphSet {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    {x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ epigraphSet Q ↔
      IsBinary z ∧ dotProduct x (Q *ᵥ x) ≤ t ∧ SignIndicator x z := Iff.rfl

@[simp]
lemma mem_oneSidedEpigraphSet {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    {x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ oneSidedEpigraphSet Q ↔
      IsBinary z ∧ dotProduct x (Q *ᵥ x) ≤ t ∧ OneSidedSignIndicator x z := Iff.rfl

@[simp]
lemma mem_indicatorEpigraphSet {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    {x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ indicatorEpigraphSet Q ↔
      IsBinary z ∧ dotProduct x (Q *ᵥ x) ≤ t ∧ ZeroIndicator x z := Iff.rfl

@[simp]
lemma mem_indicatorOneSet {x z t : ℝ} :
    (x, z, t) ∈ indicatorOneSet ↔
      (z = 0 ∨ z = 1) ∧ x ^ 2 ≤ t ∧ x * (1 - z) = 0 := Iff.rfl

@[simp]
lemma mem_indicatorRankOneSet {n : Type*} [Fintype n] {d x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ indicatorRankOneSet d ↔
      IsBinary z ∧ (dotProduct d x) ^ 2 ≤ t ∧ ZeroIndicator x z := Iff.rfl

@[simp]
lemma mem_signIndicatorSet {n : Type*} {x z : n → ℝ} :
    (x, z) ∈ signIndicatorSet n ↔ IsBinary z ∧ SignIndicator x z := Iff.rfl

@[simp]
lemma mem_rankOneSet {n : Type*} [Fintype n] {d x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ rankOneSet d ↔
      IsBinary z ∧ (dotProduct d x) ^ 2 ≤ t ∧ SignIndicator x z := Iff.rfl

@[simp]
lemma mem_rankOneRelaxPos {n : Type*} [Fintype n] {d x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ rankOneRelaxPos d ↔
      InUnitBox z ∧
        ((quadDiv (posPart (dotProduct d x)) (min 1 (∑ i, z i)) +
          quadDiv (negPart (dotProduct d x)) (min 1 (∑ i, (1 - z i))) : ℝ≥0∞) : EReal) ≤
          (t : EReal) := Iff.rfl

@[simp]
lemma mem_rankOneHullSet {n : Type*} [Fintype n] {d x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ rankOneHullSet d ↔
      InUnitBox z ∧
        ((quadDiv (posPart (dotProduct d x))
            (min 1 ((∑ i ∈ posSupp d, z i) + (∑ i ∈ negSupp d, (1 - z i)))) +
          quadDiv (negPart (dotProduct d x))
            (min 1 ((∑ i ∈ negSupp d, z i) + (∑ i ∈ posSupp d, (1 - z i)))) : ℝ≥0∞) : EReal) ≤
          (t : EReal) := Iff.rfl

@[simp]
lemma mem_oneSidedRankOneSet {n : Type*} [Fintype n] {d x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ oneSidedRankOneSet d ↔
      IsBinary z ∧ (dotProduct d x) ^ 2 ≤ t ∧ OneSidedSignIndicator x z := Iff.rfl

@[simp]
lemma mem_oneSidedRankOneHullSet {n : Type*} [Fintype n] {d x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ oneSidedRankOneHullSet d ↔
      InUnitBox z ∧
        ((quadDiv (posPart (dotProduct d x)) (min 1 (∑ i ∈ suppFinset d, z i)) +
          ENNReal.ofReal (negPart (dotProduct d x) ^ 2) : ℝ≥0∞) : EReal) ≤
          (t : EReal) := Iff.rfl

@[simp]
lemma mem_oneSidedRankOneTrivialHullSet {n : Type*} [Fintype n] {d x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ oneSidedRankOneTrivialHullSet d ↔
      InUnitBox z ∧ (dotProduct d x) ^ 2 ≤ t := Iff.rfl

@[simp]
lemma mem_extendedSet {n : Type*} {x z : n → ℝ} {X : Matrix n n ℝ} :
    (x, X, z) ∈ extendedSet n ↔
      IsBinary z ∧ (X - Matrix.vecMulVec x x).PosSemidef ∧ SignIndicator x z := Iff.rfl

@[simp]
lemma mem_oneSidedExtendedSet {n : Type*} {x z : n → ℝ} {X : Matrix n n ℝ} :
    (x, X, z) ∈ oneSidedExtendedSet n ↔
      IsBinary z ∧ (X - Matrix.vecMulVec x x).PosSemidef ∧ OneSidedSignIndicator x z := Iff.rfl

@[simp]
lemma mem_indicatorExtendedSet {n : Type*} {x z : n → ℝ} {X : Matrix n n ℝ} :
    (x, X, z) ∈ indicatorExtendedSet n ↔
      IsBinary z ∧ (X - Matrix.vecMulVec x x).PosSemidef ∧ ZeroIndicator x z := Iff.rfl

private lemma dotProduct_vecMulVec_mulVec {n : Type*} [Fintype n] (d x : n → ℝ) :
    dotProduct x (Matrix.vecMulVec d d *ᵥ x) = (dotProduct d x) ^ 2 := by
  have h1 : Matrix.vecMulVec d d *ᵥ x = (dotProduct d x) • d := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, dotProduct_smul, smul_eq_mul, dotProduct_comm x d, sq]

/-- The rank-one epigraph set `𝒳_d` coincides with `𝒳_{d dᵀ}`. -/
theorem rankOneSet_eq_epigraphSet_vecMulVec {n : Type*} [Fintype n] (d : n → ℝ) :
    rankOneSet d = epigraphSet (Matrix.vecMulVec d d) := by
  ext ⟨x, z, t⟩
  simp [dotProduct_vecMulVec_mulVec]

/-- The one-sided rank-one epigraph set `𝒳_d^-` coincides with `𝒳_{d dᵀ}^-`. -/
theorem oneSidedRankOneSet_eq_oneSidedEpigraphSet_vecMulVec {n : Type*} [Fintype n] (d : n → ℝ) :
    oneSidedRankOneSet d = oneSidedEpigraphSet (Matrix.vecMulVec d d) := by
  ext ⟨x, z, t⟩
  simp [dotProduct_vecMulVec_mulVec]

/-- For a strictly positive vector `d`, the general hull set `rankOneHullSet d` coincides with
`rankOneRelaxPos d`. -/
theorem rankOneHullSet_eq_rankOneRelaxPos_of_pos {n : Type*} [Fintype n] {d : n → ℝ}
    (hd : ∀ i, 0 < d i) :
    rankOneHullSet d = rankOneRelaxPos d := by
  ext ⟨x, z, t⟩
  have hpos : posSupp d = Finset.univ := posSupp_eq_univ_of_pos hd
  have hneg : negSupp d = ∅ := negSupp_eq_empty_of_nonneg fun i ↦ (hd i).le
  simp [hpos, hneg]

/-- For binary `z` and bounded continuous variables `∀ i, |x i| ≤ M`, the two-sided sign-indicator
constraints are equivalent to the linear big-M inequalities `0 ≤ x i + M * (1 - z i)` and
`x i - M * z i ≤ 0` for all `i`. -/
theorem signIndicator_iff_bigM {n : Type*} {x z : n → ℝ} {M : ℝ} (hz : IsBinary z)
    (hxM : ∀ i, |x i| ≤ M) :
    SignIndicator x z ↔ ∀ i, 0 ≤ x i + M * (1 - z i) ∧ x i - M * z i ≤ 0 := by
  rw [signIndicator_iff_of_isBinary hz]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hxi := abs_le.mp (hxM i)
    rcases hz i with hz0 | hz1
    · have hle : x i ≤ 0 := (h i).2 hz0
      refine ⟨by rw [hz0]; linarith [hxi.1], by simp [hz0, hle]⟩
    · have hge : 0 ≤ x i := (h i).1 hz1
      refine ⟨by simp [hz1, hge], by rw [hz1]; linarith [hxi.2]⟩
  · refine ⟨fun hz1 ↦ ?_, fun hz0 ↦ ?_⟩
    · have h1 := (h i).1
      simpa [hz1] using h1
    · have h2 := (h i).2
      simpa [hz0] using h2

/-- When `0 ≤ c` entrywise and no side constraints beyond `z ∈ {0, 1}^n` and `SignIndicator x z`
are imposed, minimizing `xᵀ Q x + aᵀ x + cᵀ z` over `z` for fixed `x` attains its least value at
`z_i = 1` if `0 < x_i` and `0` otherwise, reducing to the discontinuous step-function penalty
`∑ i, if 0 < x i then c i else 0`. -/
theorem isLeast_twoSidedObj_stepPenalty {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (a c x : n → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    IsLeast
      ((fun z : n → ℝ ↦ dotProduct x (Q *ᵥ x) + dotProduct a x + dotProduct c z) ''
        {z : n → ℝ | IsBinary z ∧ SignIndicator x z})
      (dotProduct x (Q *ᵥ x) + dotProduct a x +
        ∑ i, if 0 < x i then c i else 0) := by
  classical
  let zStar : n → ℝ := fun i ↦ if 0 < x i then 1 else 0
  have hzBin : IsBinary zStar := fun i ↦ by
    by_cases h : 0 < x i <;> simp [zStar, h]
  have hzSign : SignIndicator x zStar := by
    rw [signIndicator_iff_of_isBinary hzBin]
    intro i
    refine ⟨fun hz1 ↦ ?_, fun hz0 ↦ ?_⟩
    · by_cases h : 0 < x i
      · exact h.le
      · simp [zStar, h] at hz1
    · by_cases h : 0 < x i
      · simp [zStar, h] at hz0
      · exact not_lt.mp h
  have hval : dotProduct c zStar = ∑ i, if 0 < x i then c i else 0 := by
    simp only [dotProduct, zStar]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : 0 < x i <;> simp [h]
  refine ⟨⟨zStar, ⟨hzBin, hzSign⟩, by dsimp; rw [hval]⟩, ?_⟩
  rintro _ ⟨z, ⟨hz, hsign⟩, rfl⟩
  have hle : (∑ i, if 0 < x i then c i else 0) ≤ dotProduct c z := by
    simp only [dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h : 0 < x i
    · have hzi1 : z i = 1 := by
        rcases hz i with hz0 | hz1
        · exfalso
          linarith [((signIndicator_iff_of_isBinary hz).mp hsign i).2 hz0]
        · exact hz1
      simp [h, hzi1]
    · simp only [h, ↓reduceIte]
      exact mul_nonneg (hc i) (hz.inUnitBox i).1
  linarith

/-- Extended zero-indicator splitting representation of `epigraphSet Q` via nonnegative parts
`x = x⁺ - x⁻` satisfying `x_i⁻ z_i = 0` and `x_i⁺ (1 - z_i) = 0`. -/
theorem mem_epigraphSet_iff_extendedReformulation {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    {x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ epigraphSet Q ↔
      IsBinary z ∧ ∃ xPos xNeg : n → ℝ,
        (∀ i, 0 ≤ xPos i) ∧ (∀ i, 0 ≤ xNeg i) ∧
        dotProduct x (Q *ᵥ x) ≤ t ∧ x = xPos - xNeg ∧
        (∀ i, xNeg i * z i = 0) ∧ (∀ i, xPos i * (1 - z i) = 0) := by
  rw [mem_epigraphSet]
  refine ⟨fun ⟨hz, ht, hsign⟩ ↦ ⟨hz, fun i ↦ posPart (x i), fun i ↦ -negPart (x i),
      fun i ↦ posPart_nonneg (x i), fun i ↦ neg_nonneg.mpr (negPart_nonpos (x i)), ht, ?_, ?_, ?_⟩,
    fun ⟨hz, xPos, xNeg, hxPos, hxNeg, ht, hx, hneg0, hpos0⟩ ↦ ⟨hz, ht, ?_⟩⟩
  · ext i
    simp only [Pi.sub_apply, sub_neg_eq_add, posPart_add_negPart]
  · intro i
    rcases hz i with hz0 | hz1
    · simp [hz0]
    · have hge : 0 ≤ x i := ((signIndicator_iff_of_isBinary hz).mp hsign i).1 hz1
      simp [negPart_of_nonneg hge]
  · intro i
    rcases hz i with hz0 | hz1
    · have hle : x i ≤ 0 := ((signIndicator_iff_of_isBinary hz).mp hsign i).2 hz0
      simp [posPart_of_nonpos hle]
    · simp [hz1]
  · rw [signIndicator_iff_of_isBinary hz]
    intro i
    have hxi : x i = xPos i - xNeg i := congrFun hx i
    refine ⟨fun hz1 ↦ ?_, fun hz0 ↦ ?_⟩
    · have hn0 : xNeg i = 0 := by simpa [hz1] using hneg0 i
      linarith [hxPos i]
    · have hp0 : xPos i = 0 := by simpa [hz0] using hpos0 i
      linarith [hxNeg i]

/-- Extended zero-indicator splitting representation of `rankOneSet d` via nonnegative vectors
`xPos, xNeg ≥ 0` with `x = xPos - xNeg`, `(dᵀ xPos - dᵀ xNeg)^2 ≤ t`, `xNeg_i z_i = 0`, and
`xPos_i (1 - z_i) = 0`. -/
theorem mem_rankOneSet_iff_extendedReformulation {n : Type*} [Fintype n] {d x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ rankOneSet d ↔
      IsBinary z ∧ ∃ xPos xNeg : n → ℝ,
        (∀ i, 0 ≤ xPos i) ∧ (∀ i, 0 ≤ xNeg i) ∧
        (dotProduct d xPos - dotProduct d xNeg) ^ 2 ≤ t ∧ x = xPos - xNeg ∧
        (∀ i, xNeg i * z i = 0) ∧ (∀ i, xPos i * (1 - z i) = 0) := by
  rw [rankOneSet_eq_epigraphSet_vecMulVec, mem_epigraphSet_iff_extendedReformulation,
    dotProduct_vecMulVec_mulVec]
  refine and_congr_right fun _ ↦ exists_congr fun xPos ↦ exists_congr fun xNeg ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨ht, rfl, h1, h2⟩
    exact ⟨by simpa [dotProduct_sub] using ht, rfl, h1, h2⟩
  · rintro ⟨ht, rfl, h1, h2⟩
    exact ⟨by simpa [dotProduct_sub] using ht, rfl, h1, h2⟩

end Papers.arxiv_2504_16330
