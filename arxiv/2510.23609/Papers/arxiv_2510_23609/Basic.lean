module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rami Luisto, "A short survey on almost orthogonal vectors in a few specific large dimensions",
arXiv:2510.23609 (v1), https://arxiv.org/abs/2510.23609v1. Original paper copyright (c) 2025 Rami
Luisto, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingGamma

/-!
# Cosine Similarity, Almost Orthogonality, and Special Functions

This module formalizes the foundational definitions and properties from Sections 1, 3.1, and 4.1
of Rami Luisto, *A short survey on almost orthogonal vectors in a few specific large dimensions*
(`arXiv:2510.23609v1`), proved under standard Lean axioms:

1. **Cosine similarity and `ε`-almost orthogonality**: `cosineSimilarity`, `IsAlmostOrthogonal`,
   and `PairwiseAlmostOrthogonal` on general real inner product spaces, together with symmetry,
   self-similarity, positive-scalar invariance, negative-scalar sign reversal (and counterexample
   to invariance under negative scalars), equality with `Real.cos (InnerProductGeometry.angle v w)`,
   spherical angle characterization `angle v w ∈ [arccos ε, π - arccos ε]`, orthogonal
   decompositions of unit vectors (both the unnormalized `0.1 / 0.9` decomposition with
   `‖u‖ = √99 / 9` and the normalized `√(1 - ⟪v, w⟫ ^ 2)` decomposition), and the dimension bound
   `card ≤ finrank` for pairwise `0`-almost orthogonal families.
2. **Special functions**: integral representation and identities `(Γ1)`–`(Γ4)` for `Real.Gamma`
   (including two-sided Stirling bounds), and the incomplete Beta function `incompleteBeta`
   connected to `ProbabilityTheory.beta` and `TauCeti.regularizedIncompleteBeta`.

## Main declarations

* `Papers.arxiv_2510_23609.cosineSimilarity`,
  `Papers.arxiv_2510_23609.cosineSimilarity_eq_cos_angle`,
  `Papers.arxiv_2510_23609.cosineSimilarity_smul_left_pos`,
  `Papers.arxiv_2510_23609.cosineSimilarity_smul_left_neg`,
  `Papers.arxiv_2510_23609.abs_cosineSimilarity_smul_left`,
  `Papers.arxiv_2510_23609.exists_counterexample_cosineSimilarity_smul_neg`
* `Papers.arxiv_2510_23609.exists_orthogonal_decomp_point_one_point_nine`,
  `Papers.arxiv_2510_23609.unit_decomp_orthogonal_of_inner`,
  `Papers.arxiv_2510_23609.not_exists_unit_orthogonal_decomp_point_one_point_nine`
* `Papers.arxiv_2510_23609.IsAlmostOrthogonal`,
  `Papers.arxiv_2510_23609.isAlmostOrthogonal_iff_angle_mem_Icc`,
  `Papers.arxiv_2510_23609.PairwiseAlmostOrthogonal`,
  `Papers.arxiv_2510_23609.card_le_finrank_of_pairwiseAlmostOrthogonal_zero`,
  `Papers.arxiv_2510_23609.card_le_dim_of_pairwiseAlmostOrthogonal_zero`,
  `Papers.arxiv_2510_23609.pairwiseAlmostOrthogonal_zero_standardBasis`
* `Papers.arxiv_2510_23609.Gamma_eq_integral_pos`,
  `Papers.arxiv_2510_23609.Gamma_nat_eq_sub_one_factorial`,
  `Papers.arxiv_2510_23609.Gamma_add_one_pos`,
  `Papers.arxiv_2510_23609.Gamma_one_half_eq_sqrt_pi`,
  `Papers.arxiv_2510_23609.stirling_Gamma_add_one_bounds`,
  `Papers.arxiv_2510_23609.incompleteBeta`,
  `Papers.arxiv_2510_23609.incompleteBeta_one`,
  `Papers.arxiv_2510_23609.incompleteBeta_div_beta_eq_regularizedIncompleteBeta`

## Source correspondence

* `main.tex` (`arXiv:2510.23609v1`):
  - Section 1 (`\label{sec:Intro}`, lines 120–135): `ε`-almost orthogonality, orthogonal dimension
    bound, and orthogonal decomposition of unit vectors with inner product `0.1`.
  - Section 3.1 (lines 378–450): Definition 3.1 (`cosineSimilarity` and scalar scaling),
    Definition 3.2 and properties `(Γ1)`–`(Γ4)` (`Real.Gamma` integral, factorial, recurrence,
    `Γ(1 / 2)`, Stirling bounds), Definition 3.3 (`incompleteBeta` and Beta function), and
    Definition 3.4 (`regularizedIncompleteBeta`).
  - Section 4.1 (`\label{sec:volume_based_limits}`, lines 607–615): spherical angle equivalence
    `isAlmostOrthogonal_iff_angle_mem_Icc`.

## Formalization notes

* Section 3.1 (line 386) remarks that scaling either vector by a nonzero scalar has no effect on
  cosine similarity; signed `cosineSimilarity` is invariant under positive scalars (`c > 0`) and
  negated under negative scalars (`c < 0`), while `|cosineSimilarity|` is invariant under all
  `c ≠ 0` (see `exists_counterexample_cosineSimilarity_smul_neg` and
  `Papers/arxiv_2510_23609/README.md`).
* Section 3.1 (Definition 3.2, line 408) writes `∫_0^∞ t^(x-1) e^(-x) dt`, a typographical slip
  for `∫_0^∞ t^(x-1) e^(-t) dt` (`Gamma_eq_integral_pos`).
-/

public section

namespace Papers.arxiv_2510_23609

open MeasureTheory Set Real InnerProductGeometry
open scoped RealInnerProductSpace

noncomputable section

section CosineSimilarity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The cosine similarity `⟪v, w⟫ / (‖v‖ * ‖w‖)` of two vectors in a real inner product space. -/
def cosineSimilarity (v w : V) : ℝ :=
  ⟪v, w⟫ / (‖v‖ * ‖w‖)

/-- Definitional unfolding of `cosineSimilarity`. -/
theorem cosineSimilarity_def (v w : V) :
    cosineSimilarity v w = ⟪v, w⟫ / (‖v‖ * ‖w‖) := by rfl

/-- Cosine similarity equals the cosine of the unoriented angle between two vectors. -/
theorem cosineSimilarity_eq_cos_angle (v w : V) :
    cosineSimilarity v w = Real.cos (angle v w) :=
  (cos_angle v w).symm

/-- Cosine similarity is symmetric. -/
theorem cosineSimilarity_comm (v w : V) :
    cosineSimilarity v w = cosineSimilarity w v := by
  rw [cosineSimilarity_def, cosineSimilarity_def, real_inner_comm, mul_comm]

/-- The cosine similarity of a nonzero vector with itself is `1`. -/
@[simp, grind =]
theorem cosineSimilarity_self {v : V} (hv : v ≠ 0) :
    cosineSimilarity v v = 1 := by
  rw [cosineSimilarity_def, real_inner_self_eq_norm_mul_norm,
    div_self (mul_ne_zero (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hv))]

/-- Orthogonal vectors have cosine similarity `0`. -/
@[simp, grind =]
theorem cosineSimilarity_eq_zero_of_inner_eq_zero {v w : V} (h : ⟪v, w⟫ = 0) :
    cosineSimilarity v w = 0 := by
  rw [cosineSimilarity_def, h, zero_div]

/-- For nonzero vectors, cosine similarity vanishes if and only if the inner product vanishes. -/
theorem cosineSimilarity_eq_zero_iff {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    cosineSimilarity v w = 0 ↔ ⟪v, w⟫ = 0 := by
  rw [cosineSimilarity_def, div_eq_zero_iff]
  have hden : ‖v‖ * ‖w‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hw)
  exact ⟨fun h ↦ h.resolve_right hden, Or.inl⟩

/-- For unit vectors, cosine similarity equals the inner product. -/
@[simp, grind =]
theorem cosineSimilarity_of_norm_eq_one {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    cosineSimilarity v w = ⟪v, w⟫ := by
  rw [cosineSimilarity_def, hv, hw, mul_one, div_one]

/-- Cosine similarity is bounded in absolute value by `1`. -/
theorem abs_cosineSimilarity_le_one (v w : V) :
    |cosineSimilarity v w| ≤ 1 := by
  rw [cosineSimilarity_def]
  exact abs_real_inner_div_norm_mul_norm_le_one v w

/-- Negating the left argument negates cosine similarity. -/
@[simp, grind =]
theorem cosineSimilarity_neg_left (v w : V) :
    cosineSimilarity (-v) w = -cosineSimilarity v w := by
  rw [cosineSimilarity_def, cosineSimilarity_def, inner_neg_left, norm_neg, neg_div]

/-- Negating the right argument negates cosine similarity. -/
@[simp, grind =]
theorem cosineSimilarity_neg_right (v w : V) :
    cosineSimilarity v (-w) = -cosineSimilarity v w := by
  rw [cosineSimilarity_comm, cosineSimilarity_neg_left, cosineSimilarity_comm]

/-- Scaling the left argument by a positive scalar preserves cosine similarity. -/
theorem cosineSimilarity_smul_left_pos {c : ℝ} (hc : 0 < c) (v w : V) :
    cosineSimilarity (c • v) w = cosineSimilarity v w := by
  rw [cosineSimilarity_def, cosineSimilarity_def, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg hc.le, mul_assoc, mul_div_mul_left _ _ hc.ne']

/-- Scaling the right argument by a positive scalar preserves cosine similarity. -/
theorem cosineSimilarity_smul_right_pos {c : ℝ} (hc : 0 < c) (v w : V) :
    cosineSimilarity v (c • w) = cosineSimilarity v w := by
  rw [cosineSimilarity_comm, cosineSimilarity_smul_left_pos hc, cosineSimilarity_comm]

/-- Scaling the left argument by any nonzero scalar preserves the absolute cosine similarity. -/
@[simp, grind =]
theorem abs_cosineSimilarity_smul_left {c : ℝ} (hc : c ≠ 0) (v w : V) :
    |cosineSimilarity (c • v) w| = |cosineSimilarity v w| := by
  rw [cosineSimilarity_def, cosineSimilarity_def, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_abs, mul_assoc,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), ← abs_mul, ← abs_div]

/-- Scaling the right argument by any nonzero scalar preserves the absolute cosine similarity. -/
@[simp, grind =]
theorem abs_cosineSimilarity_smul_right {c : ℝ} (hc : c ≠ 0) (v w : V) :
    |cosineSimilarity v (c • w)| = |cosineSimilarity v w| := by
  rw [cosineSimilarity_comm, abs_cosineSimilarity_smul_left hc, cosineSimilarity_comm]

/-- Scaling the left argument by a negative scalar negates cosine similarity. -/
theorem cosineSimilarity_smul_left_neg {c : ℝ} (hc : c < 0) (v w : V) :
    cosineSimilarity (c • v) w = -cosineSimilarity v w := by
  have h : c • v = (-c) • (-v) := by rw [smul_neg, neg_smul, neg_neg]
  rw [h, cosineSimilarity_smul_left_pos (neg_pos.mpr hc), cosineSimilarity_neg_left]

/-- Scaling the right argument by a negative scalar negates cosine similarity. -/
theorem cosineSimilarity_smul_right_neg {c : ℝ} (hc : c < 0) (v w : V) :
    cosineSimilarity v (c • w) = -cosineSimilarity v w := by
  rw [cosineSimilarity_comm, cosineSimilarity_smul_left_neg hc, cosineSimilarity_comm]

/-- In every positive-dimensional Euclidean space `ℝ^n` (`n ≥ 1`), scaling a nonzero vector by a
negative nonzero scalar (`c = -1`) changes its signed cosine similarity from `1` to `-1`. -/
theorem exists_counterexample_cosineSimilarity_smul_neg {n : ℕ} (hn : 1 ≤ n) :
    ∃ (c : ℝ) (v w : EuclideanSpace ℝ (Fin n)),
      c ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ cosineSimilarity (c • v) w ≠ cosineSimilarity v w := by
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, by omega⟩) h
    simp [e0] at h0
  refine ⟨-1, e0, e0, by norm_num, he0, he0, ?_⟩
  rw [neg_one_smul, cosineSimilarity_neg_left, cosineSimilarity_self he0]
  norm_num

/-- For any unit vectors `v, w` with `⟪v, w⟫ = 1 / 10`, there exists a unique vector `u`
orthogonal to `w` such that `v = (1 / 10) • w + (9 / 10) • u`, and its norm is `√99 / 9`. -/
theorem exists_orthogonal_decomp_point_one_point_nine {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v, w⟫ = 1 / 10) :
    ∃! u : V, ⟪u, w⟫ = 0 ∧ v = (1 / 10 : ℝ) • w + (9 / 10 : ℝ) • u ∧
      ‖u‖ = Real.sqrt 99 / 9 := by
  let u₀ : V := (10 / 9 : ℝ) • (v - (1 / 10 : ℝ) • w)
  have hu₀_orth : ⟪u₀, w⟫ = 0 := by
    simp only [u₀, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hw, hvw]
    norm_num
  have hu₀_eq : v = (1 / 10 : ℝ) • w + (9 / 10 : ℝ) • u₀ := by
    dsimp only [u₀]
    rw [smul_smul, show (9 / 10 : ℝ) * (10 / 9) = 1 by norm_num, one_smul, add_sub_cancel]
  have hu₀_norm : ‖u₀‖ = Real.sqrt 99 / 9 := by
    have hdiff_sq : ‖v - (1 / 10 : ℝ) • w‖ ^ 2 = 99 / 100 := by
      rw [norm_sub_sq_real, hv, real_inner_smul_right, hvw, norm_smul, hw, Real.norm_eq_abs]
      norm_num
    have hdiff_norm : ‖v - (1 / 10 : ℝ) • w‖ = Real.sqrt 99 / 10 := by
      have h1 : ‖v - (1 / 10 : ℝ) • w‖ = Real.sqrt (99 / 100) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hdiff_sq]
      rw [h1, Real.sqrt_div (by norm_num), show Real.sqrt 100 = 10 by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    dsimp only [u₀]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hdiff_norm]
    ring
  refine ⟨u₀, ⟨hu₀_orth, hu₀_eq, hu₀_norm⟩, fun u ⟨_, heq, _⟩ ↦ ?_⟩
  have hsub : (9 / 10 : ℝ) • u = v - (1 / 10 : ℝ) • w := eq_sub_of_add_eq' heq.symm
  calc u = (10 / 9 : ℝ) • ((9 / 10 : ℝ) • u) := by
        rw [smul_smul, show (10 / 9 : ℝ) * (9 / 10) = 1 by norm_num, one_smul]
    _ = u₀ := by rw [hsub]

/-- Exact normalized orthogonal decomposition of a unit vector `v` along a unit vector `w`:
there exists a vector `u` orthogonal to `w` (of unit norm whenever `|⟪v, w⟫| < 1`) such that
`v = ⟪v, w⟫ • w + √(1 - ⟪v, w⟫ ^ 2) • u`. -/
theorem unit_decomp_orthogonal_of_inner {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ u : V, ⟪u, w⟫ = 0 ∧ (|⟪v, w⟫| < 1 → ‖u‖ = 1) ∧
      v = ⟪v, w⟫ • w + Real.sqrt (1 - ⟪v, w⟫ ^ 2) • u := by
  set c : ℝ := ⟪v, w⟫
  set r : V := v - c • w
  have hrw : ⟪r, w⟫ = 0 := by
    simp only [r, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow,
      mul_one, c, sub_self]
  have hr_sq : ‖r‖ ^ 2 = 1 - c ^ 2 := by
    have h1 : ‖r‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, c • w⟫ + ‖c • w‖ ^ 2 := norm_sub_sq_real v (c • w)
    rw [hv, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs] at h1
    change ‖r‖ ^ 2 = 1 ^ 2 - 2 * (c * c) + c ^ 2 at h1
    linarith
  have hr_norm : ‖r‖ = Real.sqrt (1 - c ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg r), hr_sq]
  by_cases hzero : ‖r‖ = 0
  · refine ⟨0, inner_zero_left w, fun hlt ↦ ?_, ?_⟩
    · exfalso
      have hsq : c ^ 2 < 1 := by
        have hlt' : |c| < |(1 : ℝ)| := by simpa using hlt
        simpa using sq_lt_sq.mpr hlt'
      linarith [hr_sq, sq_eq_zero_iff.mpr hzero]
    · have hr0 : r = 0 := norm_eq_zero.mp hzero
      have hsqrt0 : Real.sqrt (1 - c ^ 2) = 0 := by rw [← hr_norm, hzero]
      rw [hsqrt0, zero_smul, add_zero]
      exact sub_eq_zero.mp hr0
  · refine ⟨‖r‖⁻¹ • r, ?_, fun _ ↦ ?_, ?_⟩
    · rw [real_inner_smul_left, hrw, mul_zero]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzero]
    · rw [← hr_norm, smul_smul, mul_inv_cancel₀ hzero, one_smul]
      simp [r]

/-- In every dimension `n ≥ 2`, there exist unit vectors `v, w ∈ EuclideanSpace ℝ (Fin n)` with
`⟪v, w⟫ = 1 / 10` for which no unit vector `u` orthogonal to `w` satisfies
`v = (1 / 10) • w + (9 / 10) • u`. -/
theorem not_exists_unit_orthogonal_decomp_point_one_point_nine {n : ℕ} (hn : 2 ≤ n) :
    ∃ v w : EuclideanSpace ℝ (Fin n),
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫ = 1 / 10 ∧
      ¬ ∃ u : EuclideanSpace ℝ (Fin n),
        ‖u‖ = 1 ∧ ⟪u, w⟫ = 0 ∧ v = (1 / 10 : ℝ) • w + (9 / 10 : ℝ) • u := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  let w : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  let e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i1 1
  have hw_norm : ‖w‖ = 1 := by simp [w]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hwe1 : ⟪w, e1⟫ = 0 := by simp [w, e1, EuclideanSpace.inner_single_left, hi01.symm]
  have he1w : ⟪e1, w⟫ = 0 := by rw [real_inner_comm, hwe1]
  let v : EuclideanSpace ℝ (Fin n) := (1 / 10 : ℝ) • w + (Real.sqrt 99 / 10) • e1
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    dsimp only [v]
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hwe1, mul_zero, mul_zero,
      mul_zero, add_zero, norm_smul, norm_smul, hw_norm, he1_norm, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, div_pow, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 99)]
    norm_num
  have hv_norm : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hvw : ⟪v, w⟫ = 1 / 10 := by
    dsimp only [v]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw_norm, he1w]
    norm_num
  refine ⟨v, w, hv_norm, hw_norm, hvw, ?_⟩
  rintro ⟨u, hu_norm, huw, hdecomp⟩
  have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
  have hsq : ‖(1 / 10 : ℝ) • w + (9 / 10 : ℝ) • u‖ ^ 2 = 1 := by
    rw [← hdecomp, hv_norm, one_pow]
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    hwu, mul_zero, mul_zero, mul_zero, add_zero,
    norm_smul, norm_smul, hw_norm, hu_norm, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
  norm_num at hsq

/-- Two nonzero vectors `v, w` are `ε`-almost orthogonal if their cosine similarity lies in
`[-ε, ε]`, i.e., `|cosineSimilarity v w| ≤ ε`. -/
def IsAlmostOrthogonal (ε : ℝ) (v w : V) : Prop :=
  v ≠ 0 ∧ w ≠ 0 ∧ |cosineSimilarity v w| ≤ ε

/-- Definitional unfolding of `IsAlmostOrthogonal`. -/
theorem isAlmostOrthogonal_def (ε : ℝ) (v w : V) :
    IsAlmostOrthogonal ε v w ↔ v ≠ 0 ∧ w ≠ 0 ∧ |cosineSimilarity v w| ≤ ε := by rfl

/-- Characterization of `IsAlmostOrthogonal` by two-sided cosine similarity inequalities. -/
@[simp, grind =]
theorem isAlmostOrthogonal_iff (ε : ℝ) (v w : V) :
    IsAlmostOrthogonal ε v w ↔
      v ≠ 0 ∧ w ≠ 0 ∧ -ε ≤ cosineSimilarity v w ∧ cosineSimilarity v w ≤ ε := by
  rw [isAlmostOrthogonal_def, abs_le]

/-- Symmetry of `ε`-almost orthogonality. -/
theorem IsAlmostOrthogonal.symm {ε : ℝ} {v w : V} (h : IsAlmostOrthogonal ε v w) :
    IsAlmostOrthogonal ε w v :=
  ⟨h.2.1, h.1, by rw [cosineSimilarity_comm]; exact h.2.2⟩

/-- Monotonicity of `ε`-almost orthogonality in the threshold `ε`. -/
theorem IsAlmostOrthogonal.mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {v w : V}
    (h : IsAlmostOrthogonal ε₁ v w) : IsAlmostOrthogonal ε₂ v w :=
  ⟨h.1, h.2.1, h.2.2.trans hε⟩

/-- Scaling the left vector by a nonzero scalar preserves `ε`-almost orthogonality. -/
theorem IsAlmostOrthogonal.smul_left {ε c : ℝ} (hc : c ≠ 0) {v w : V}
    (h : IsAlmostOrthogonal ε v w) : IsAlmostOrthogonal ε (c • v) w :=
  ⟨smul_ne_zero hc h.1, h.2.1, by rw [abs_cosineSimilarity_smul_left hc]; exact h.2.2⟩

/-- Scaling the right vector by a nonzero scalar preserves `ε`-almost orthogonality. -/
theorem IsAlmostOrthogonal.smul_right {ε c : ℝ} (hc : c ≠ 0) {v w : V}
    (h : IsAlmostOrthogonal ε v w) : IsAlmostOrthogonal ε v (c • w) :=
  (h.symm.smul_left hc).symm

/-- For unit vectors, `ε`-almost orthogonality is equivalent to `|⟪v, w⟫| ≤ ε`. -/
theorem isAlmostOrthogonal_iff_of_norm_eq_one {ε : ℝ} {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    IsAlmostOrthogonal ε v w ↔ |⟪v, w⟫| ≤ ε := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  rw [isAlmostOrthogonal_def, cosineSimilarity_of_norm_eq_one hv hw]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hv0, hw0, h⟩⟩

/-- For nonzero vectors `v, w` and `ε ∈ [0, 1]`, `ε`-almost orthogonality is equivalent to the
unoriented angle `angle v w` lying in `[arccos ε, π - arccos ε]`. -/
theorem isAlmostOrthogonal_iff_angle_mem_Icc {v w : V} (hv : v ≠ 0) (hw : w ≠ 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsAlmostOrthogonal ε v w ↔
      angle v w ∈ Icc (Real.arccos ε) (Real.pi - Real.arccos ε) := by
  have hθ_mem : angle v w ∈ Icc 0 Real.pi := ⟨angle_nonneg v w, angle_le_pi v w⟩
  have ha_mem : Real.arccos ε ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg ε, Real.arccos_le_pi ε⟩
  have hpa_mem : Real.pi - Real.arccos ε ∈ Icc 0 Real.pi :=
    ⟨sub_nonneg.mpr ha_mem.2, sub_le_self Real.pi ha_mem.1⟩
  have hcos_a : Real.cos (Real.arccos ε) = ε := Real.cos_arccos (by linarith) hε1
  have hcos_pa : Real.cos (Real.pi - Real.arccos ε) = -ε := by
    rw [Real.cos_pi_sub, hcos_a]
  rw [isAlmostOrthogonal_iff, cosineSimilarity_eq_cos_angle]
  refine ⟨fun ⟨_, _, hlo, hhi⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ⟨hv, hw, ?_, ?_⟩⟩
  · rw [← hcos_a] at hhi
    exact (Real.strictAntiOn_cos.le_iff_ge hθ_mem ha_mem).mp hhi
  · rw [← hcos_pa] at hlo
    exact (Real.strictAntiOn_cos.le_iff_ge hpa_mem hθ_mem).mp hlo
  · rw [← hcos_pa]
    exact Real.strictAntiOn_cos.antitoneOn hθ_mem hpa_mem hhi
  · rw [← hcos_a]
    exact Real.strictAntiOn_cos.antitoneOn ha_mem hθ_mem hlo

/-- An indexed family `v : ι → V` is pairwise `ε`-almost orthogonal if all vectors are nonzero
and every pair of distinct indices is `ε`-almost orthogonal. -/
def PairwiseAlmostOrthogonal {ι : Type*} (ε : ℝ) (v : ι → V) : Prop :=
  (∀ i, v i ≠ 0) ∧ Pairwise fun i j ↦ IsAlmostOrthogonal ε (v i) (v j)

/-- Definitional unfolding of `PairwiseAlmostOrthogonal`. -/
theorem pairwiseAlmostOrthogonal_def {ι : Type*} (ε : ℝ) (v : ι → V) :
    PairwiseAlmostOrthogonal ε v ↔
      (∀ i, v i ≠ 0) ∧ Pairwise fun i j ↦ IsAlmostOrthogonal ε (v i) (v j) := by rfl

/-- Monotonicity of `PairwiseAlmostOrthogonal` in the threshold `ε`. -/
theorem PairwiseAlmostOrthogonal.mono {ι : Type*} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {v : ι → V}
    (h : PairwiseAlmostOrthogonal ε₁ v) : PairwiseAlmostOrthogonal ε₂ v :=
  ⟨h.1, fun _ _ hij ↦ (h.2 hij).mono hε⟩

/-- In a finite-dimensional real inner product space, any pairwise `0`-almost orthogonal family
has cardinality at most `Module.finrank ℝ V`. -/
theorem card_le_finrank_of_pairwiseAlmostOrthogonal_zero [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] {v : ι → V} (hv : PairwiseAlmostOrthogonal 0 v) :
    Fintype.card ι ≤ Module.finrank ℝ V := by
  classical
  let u : ι → V := fun i ↦ ‖v i‖⁻¹ • v i
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      have hvi : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr (hv.1 i)
      simp only [↓reduceIte, u, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hvi, one_pow]
    · simp only [hij, ↓reduceIte, u, real_inner_smul_left, real_inner_smul_right]
      have hcs : cosineSimilarity (v i) (v j) = 0 :=
        abs_nonpos_iff.mp (hv.2 hij).2.2
      have hinner : ⟪v i, v j⟫ = 0 :=
        (cosineSimilarity_eq_zero_iff (hv.1 i) (hv.1 j)).mp hcs
      rw [hinner, mul_zero, mul_zero]
  exact hu.linearIndependent.fintype_card_le_finrank

/-- In `EuclideanSpace ℝ (Fin n)`, at most `n` vectors can be pairwise `0`-almost orthogonal. -/
theorem card_le_dim_of_pairwiseAlmostOrthogonal_zero {n : ℕ} {ι : Type*} [Fintype ι]
    {v : ι → EuclideanSpace ℝ (Fin n)} (hv : PairwiseAlmostOrthogonal 0 v) :
    Fintype.card ι ≤ n := by
  simpa [finrank_euclideanSpace_fin] using card_le_finrank_of_pairwiseAlmostOrthogonal_zero hv

/-- The standard basis of `EuclideanSpace ℝ (Fin n)` is pairwise `0`-almost orthogonal, showing
that `card_le_dim_of_pairwiseAlmostOrthogonal_zero` is sharp. -/
theorem pairwiseAlmostOrthogonal_zero_standardBasis (n : ℕ) :
    PairwiseAlmostOrthogonal 0 (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · intro h
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h
    simp at h1
  · dsimp only
    rw [isAlmostOrthogonal_iff_of_norm_eq_one (by simp) (by simp)]
    simp [EuclideanSpace.inner_single_right, hij]

end CosineSimilarity

section SpecialFunctions

/-- Integral representation of `Real.Gamma` for `x > 0`:
`Γ(x) = ∫ t in Ioi 0, t ^ (x - 1) * exp (-t)`. -/
theorem Gamma_eq_integral_pos {x : ℝ} (hx : 0 < x) :
    Real.Gamma x = ∫ t in Ioi (0 : ℝ), t ^ (x - 1) * Real.exp (-t) := by
  rw [Real.Gamma_eq_integral hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-- Factorial identity for `Real.Gamma`: for every `n ≥ 1`, `Γ(n) = (n - 1)!`. -/
theorem Gamma_nat_eq_sub_one_factorial {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [Real.Gamma_nat_eq_factorial]

/-- Functional recurrence for `Real.Gamma`: for every `x > 0`, `Γ(x + 1) = x * Γ(x)`. -/
theorem Gamma_add_one_pos {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1) = x * Real.Gamma x :=
  Real.Gamma_add_one hx.ne'

/-- Half-integer value of `Real.Gamma`: `Γ(1 / 2) = √π`. -/
theorem Gamma_one_half_eq_sqrt_pi :
    Real.Gamma (1 / 2) = Real.sqrt Real.pi :=
  Real.Gamma_one_half_eq

/-- Rigorous two-sided Stirling bounds for `Γ(x + 1)` when `x > 0`:
`√(2πx) * (x / e)^x < Γ(x + 1) < √(2πx) * (x / e)^x * exp(1 / (12 x))`. -/
theorem stirling_Gamma_add_one_bounds {x : ℝ} (hx : 0 < x) :
    Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x < Real.Gamma (x + 1) ∧
      Real.Gamma (x + 1) <
        Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x * Real.exp (1 / (12 * x)) := by
  have hmain : Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x =
      x * (Real.sqrt (2 * Real.pi) * x ^ (x - 1 / 2) * Real.exp (-x)) := by
    have hsqrt : Real.sqrt (2 * Real.pi * x) = Real.sqrt (2 * Real.pi) * Real.sqrt x :=
      Real.sqrt_mul (by positivity) x
    have hpow : (x / Real.exp 1) ^ x = x ^ x * Real.exp (-x) := by
      rw [Real.div_rpow hx.le (Real.exp_pos 1).le, div_eq_mul_inv,
        ← Real.exp_mul, one_mul, ← Real.exp_neg]
    have hxpow : Real.sqrt x * x ^ x = x * x ^ (x - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx,
        show (1 : ℝ) / 2 + x = 1 + (x - 1 / 2) by ring, Real.rpow_add hx, Real.rpow_one]
    rw [hsqrt, hpow]
    calc Real.sqrt (2 * Real.pi) * Real.sqrt x * (x ^ x * Real.exp (-x))
        = Real.sqrt (2 * Real.pi) * (Real.sqrt x * x ^ x) * Real.exp (-x) := by ring
      _ = Real.sqrt (2 * Real.pi) * (x * x ^ (x - 1 / 2)) * Real.exp (-x) := by rw [hxpow]
      _ = x * (Real.sqrt (2 * Real.pi) * x ^ (x - 1 / 2) * Real.exp (-x)) := by ring
  rw [hmain, Real.Gamma_add_one hx.ne']
  exact ⟨mul_lt_mul_of_pos_left (Real.sqrt_two_pi_mul_rpow_lt_Gamma hx) hx, by
    have hup := mul_lt_mul_of_pos_left (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hx) hx
    linarith⟩

/-- The incomplete Beta function `B(x; a, b) = ∫ t in 0..x, t ^ (a - 1) * (1 - t) ^ (b - 1)`. -/
def incompleteBeta (x a b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)

/-- Definitional unfolding of `incompleteBeta`. -/
theorem incompleteBeta_def (x a b : ℝ) :
    incompleteBeta x a b = ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) := by rfl

/-- At `x = 1`, the incomplete Beta function equals Euler's Beta function `ProbabilityTheory.beta`
for all `a, b > 0`. -/
@[simp, grind =]
theorem incompleteBeta_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    incompleteBeta 1 a b = ProbabilityTheory.beta a b :=
  TauCeti.integral_rpow_mul_one_sub_rpow ha hb

/-- At `x = 0`, the incomplete Beta function vanishes. -/
@[simp, grind =]
theorem incompleteBeta_zero (a b : ℝ) :
    incompleteBeta 0 a b = 0 := by
  rw [incompleteBeta_def, intervalIntegral.integral_same]

/-- On `x ∈ [0, 1]` and `a, b > 0`, the quotient `B(x; a, b) / B(a, b)` equals
`TauCeti.regularizedIncompleteBeta a b x`. -/
theorem incompleteBeta_div_beta_eq_regularizedIncompleteBeta {x a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc (0 : ℝ) 1) :
    incompleteBeta x a b / ProbabilityTheory.beta a b =
      TauCeti.regularizedIncompleteBeta a b x := by
  rw [incompleteBeta_def, TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb hx]

end SpecialFunctions

end

end Papers.arxiv_2510_23609
