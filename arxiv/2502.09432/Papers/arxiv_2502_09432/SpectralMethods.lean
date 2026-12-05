module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09432.Defs
import Papers.arxiv_2502_09432.GSTD
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Methods for Nonnegative Matrix Norm Maximization

This module formalizes Proposition `app:rs:projPignHole` (`main.tex:962–973`) and the zero-order
and first-order spectral bounds of Appendix G (`main.tex:1355–1458`) for the constrained
nonnegative `L₂` matrix norm problem `max_{‖x‖₂ ≤ 1, x ≥ 0} ‖A x‖₂`.

## Main definitions

* `posPart`, `negPart`, `projUnit`: nonnegative-orthant projection and unit normalization.
* `nonnegUnitBall`, `nonnegUnitSphere`, `nonnegMatrixNorm`, `nonnegMatrixNormSq`: domain and
  objective of the nonnegative `L₂` matrix norm problem.
* `OrientedSpectralDecomp`: orthonormal eigendecomposition `Aᵀ A = V diag(λ) Vᵀ` with
  non-increasing nonnegative eigenvalues `λ` and oriented columns `‖vᵢ⁺‖₂ ≥ ‖vᵢ⁻‖₂`.
* `firstOrderWeights`, `zeroOrderApprox`, `firstOrderApprox`: greedy fractional-knapsack weights
  and zero/first-order spectral approximations.

## Main results

* `proj_pigeonhole`: Proposition `app:rs:projPignHole` (`main.tex:962–973`).
* `exists_oriented_spectral_decomp`: every real matrix admits an oriented spectral decomposition.
* `nonnegMatrixNorm_le_sqrt_top_eig`, `zeroOrder_upper_literal_counterexample`,
  `nonnegMatrixNorm_le_firstOrderUpperBound`: zero-order and greedy first-order upper bounds
  (`main.tex:1379–1398`).
* `zeroOrder_approx_sq`, `zeroOrder_rankOne_exact`: Lemma Zero Order Approximation and rank-1
  exactness (`main.tex:1400–1419`).
* `firstOrder_bound`, `firstOrder_literal_score_counterexample`: repaired Proposition First Order
  (`main.tex:1421–1434`) and counterexample to the literal `λᵢ ⟨vᵢ, uᵢ⟩` score.
* `transpose_mulVec_apply`, `lpNorm_transpose_mulVec`: orthogonal column-projection helpers reused
  in `SpectralReformulation`.
-/

open scoped Matrix ENNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2502_09432

public section

/-! ### Nonnegative orthant projection and basic L2 identities -/

/-- Coordinatewise positive part `x⁺ = max(x, 0)`, i.e., Euclidean projection onto `ℝ^ι_+`. -/
def posPart {ι : Type*} (x : ι → ℝ) : ι → ℝ := fun i ↦ max (x i) 0

/-- Coordinatewise negative part `x⁻ = max(-x, 0) = -min(x, 0)`. -/
def negPart {ι : Type*} (x : ι → ℝ) : ι → ℝ := fun i ↦ max (-x i) 0

/-- Unit normalization of the positive part `v⁺ / ‖v⁺‖₂` (totalized to `0` if `v⁺ = 0`). -/
noncomputable def projUnit {ι : Type*} [Fintype ι] (v : ι → ℝ) : ι → ℝ :=
  (lpNorm 2 (posPart v))⁻¹ • posPart v

/-- Nonnegative unit `L₂` ball `{x | ‖x‖₂ ≤ 1 ∧ x ≥ 0}`. -/
def nonnegUnitBall (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  { x | lpNorm 2 x ≤ 1 ∧ ∀ i, 0 ≤ x i }

/-- Nonnegative unit `L₂` sphere `{x | ‖x‖₂ = 1 ∧ x ≥ 0}`. -/
def nonnegUnitSphere (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  { x | lpNorm 2 x = 1 ∧ ∀ i, 0 ≤ x i }

/-- Constrained nonnegative `L₂` matrix norm `max_{‖x‖₂ ≤ 1, x ≥ 0} ‖A x‖₂`. -/
noncomputable def nonnegMatrixNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  sSup ((fun x ↦ lpNorm 2 (A *ᵥ x)) '' nonnegUnitBall n)

/-- Squared constrained nonnegative `L₂` matrix norm `max_{‖x‖₂ ≤ 1, x ≥ 0} xᵀ Aᵀ A x`. -/
noncomputable def nonnegMatrixNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  sSup ((fun x ↦ x ⬝ᵥ ((Aᵀ * A) *ᵥ x)) '' nonnegUnitBall n)

/-- Evaluation lemma for `posPart`. -/
@[simp]
theorem posPart_apply {ι : Type*} (x : ι → ℝ) (i : ι) : posPart x i = max (x i) 0 := by
  rfl

/-- Evaluation lemma for `negPart`. -/
@[simp]
theorem negPart_apply {ι : Type*} (x : ι → ℝ) (i : ι) : negPart x i = max (-x i) 0 := by
  rfl

/-- Evaluation lemma for `projUnit`. -/
theorem projUnit_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    projUnit v i = (lpNorm 2 (posPart v))⁻¹ * posPart v i := by
  rfl

/-- Scalar-multiple characterization of `projUnit`. -/
theorem projUnit_eq_smul {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    projUnit v = (lpNorm 2 (posPart v))⁻¹ • posPart v := by
  rfl

/-- Characterization of `nonnegMatrixNormSq` as a supremum over `nonnegUnitBall`. -/
theorem nonnegMatrixNormSq_eq_sSup {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    nonnegMatrixNormSq A = sSup ((fun x ↦ x ⬝ᵥ ((Aᵀ * A) *ᵥ x)) '' nonnegUnitBall n) := by
  rfl

/-- Membership characterization for `nonnegUnitBall`. -/
theorem mem_nonnegUnitBall {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ nonnegUnitBall ι ↔ lpNorm 2 x ≤ 1 ∧ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- Membership characterization for `nonnegUnitSphere`. -/
theorem mem_nonnegUnitSphere {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ nonnegUnitSphere ι ↔ lpNorm 2 x = 1 ∧ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- Every coordinate of `posPart x` is nonnegative. -/
theorem posPart_nonneg {ι : Type*} (x : ι → ℝ) (i : ι) : 0 ≤ posPart x i := le_max_right _ _

/-- Every coordinate of `negPart x` is nonnegative. -/
theorem negPart_nonneg {ι : Type*} (x : ι → ℝ) (i : ι) : 0 ≤ negPart x i := le_max_right _ _

/-- Positive part of `-x` equals negative part of `x`. -/
theorem posPart_neg {ι : Type*} (x : ι → ℝ) : posPart (-x) = negPart x := by
  ext i; simp [posPart, negPart]

/-- Negative part of `-x` equals positive part of `x`. -/
theorem negPart_neg {ι : Type*} (x : ι → ℝ) : negPart (-x) = posPart x := by
  ext i; simp [negPart, posPart]

/-- Decomposition `x = x⁺ - x⁻`. -/
theorem posPart_sub_negPart {ι : Type*} (x : ι → ℝ) (i : ι) :
    posPart x i - negPart x i = x i := by
  simp only [posPart_apply, negPart_apply]
  rcases le_total (x i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

/-- `L₂` norm as square root of sum of squares. -/
theorem lpNorm_two_eq_sqrt {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    lpNorm 2 x = Real.sqrt (∑ i, x i ^ 2) := by
  rw [← lpNorm_two_sq, Real.sqrt_sq (lpNorm_nonneg 2 x)]

/-- Squared `L₂` norm equals the self dot product `x ⬝ᵥ x`. -/
theorem lpNorm_two_sq_eq_dot {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    lpNorm 2 x ^ 2 = x ⬝ᵥ x := by
  rw [lpNorm_two_sq]; simp only [dotProduct, sq]

/-- Squared `L₂` norm of `A *ᵥ x` equals `x ⬝ᵥ ((Aᵀ * A) *ᵥ x)`. -/
theorem lpNorm_two_mulVec_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    lpNorm 2 (A *ᵥ x) ^ 2 = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  rw [lpNorm_two_sq_eq_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm, Matrix.mulVec_mulVec]

/-- `posPart x` is the Euclidean projection of `x` onto the nonnegative orthant `{y | y ≥ 0}`. -/
theorem posPart_is_nonneg_proj {ι : Type*} [Fintype ι] (x y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
    lpNorm 2 (x - posPart x) ≤ lpNorm 2 (x - y) := by
  have h1 : 0 ≤ lpNorm 2 (x - posPart x) := lpNorm_nonneg 2 _
  have h2 : 0 ≤ lpNorm 2 (x - y) := lpNorm_nonneg 2 _
  nlinarith [sq_nonneg (lpNorm 2 (x - posPart x)), sq_nonneg (lpNorm 2 (x - y)),
    show lpNorm 2 (x - posPart x) ^ 2 ≤ lpNorm 2 (x - y) ^ 2 by
      rw [lpNorm_two_sq, lpNorm_two_sq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Pi.sub_apply, posPart_apply]
      have hyi := hy i
      rcases le_total (x i) 0 with hx | hx
      · rw [max_eq_right hx]; nlinarith
      · rw [max_eq_left hx]; nlinarith]

/-- Orthogonal decomposition `‖x⁺‖₂² + ‖x⁻‖₂² = ‖x‖₂²`. -/
theorem posPart_sq_add_negPart_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    lpNorm 2 (posPart x) ^ 2 + lpNorm 2 (negPart x) ^ 2 = lpNorm 2 x ^ 2 := by
  rw [lpNorm_two_sq, lpNorm_two_sq, lpNorm_two_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [posPart_apply, negPart_apply]
  rcases le_total (x i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

/-- **Proposition `app:rs:projPignHole`** (`main.tex:962–973`): For any unit vector `‖x‖₂ = 1`,
`max(‖x⁺‖₂, ‖x⁻‖₂) ≥ 1 / √2`. -/
theorem proj_pigeonhole {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : lpNorm 2 x = 1) :
    1 / Real.sqrt 2 ≤ max (lpNorm 2 (posPart x)) (lpNorm 2 (negPart x)) := by
  have hsum := posPart_sq_add_negPart_sq x
  rw [hx, one_pow] at hsum
  set m := max (lpNorm 2 (posPart x)) (lpNorm 2 (negPart x))
  have hm_nonneg : 0 ≤ m := le_trans (lpNorm_nonneg 2 _) (le_max_left _ _)
  have hsq : 1 / 2 ≤ m ^ 2 := by
    have h1 : lpNorm 2 (posPart x) ^ 2 ≤ m ^ 2 :=
      pow_le_pow_left₀ (lpNorm_nonneg 2 _) (le_max_left _ _) 2
    have h2 : lpNorm 2 (negPart x) ^ 2 ≤ m ^ 2 :=
      pow_le_pow_left₀ (lpNorm_nonneg 2 _) (le_max_right _ _) 2
    linarith
  have hsqrt : Real.sqrt (1 / 2) ≤ m := by
    calc Real.sqrt (1 / 2) ≤ Real.sqrt (m ^ 2) := Real.sqrt_le_sqrt hsq
    _ = m := Real.sqrt_sq hm_nonneg
  rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at hsqrt

/-- Dot product `v ⬝ᵥ v⁺ = ‖v⁺‖₂²`. -/
theorem dotProduct_posPart {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ posPart v = lpNorm 2 (posPart v) ^ 2 := by
  rw [lpNorm_two_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [posPart_apply]
  rcases le_total (v i) 0 with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

/-- Dot product `v ⬝ᵥ (v⁺ / ‖v⁺‖₂) = ‖v⁺‖₂`. -/
theorem dotProduct_projUnit {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ projUnit v = lpNorm 2 (posPart v) := by
  rw [projUnit, dotProduct_smul, smul_eq_mul, dotProduct_posPart]
  by_cases h : lpNorm 2 (posPart v) = 0
  · simp [h]
  · field_simp [h]

/-- `projUnit v` always lies in `nonnegUnitBall`. -/
theorem projUnit_mem_nonnegUnitBall {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    projUnit v ∈ nonnegUnitBall ι := by
  refine ⟨?_, fun i ↦ mul_nonneg (inv_nonneg.mpr (lpNorm_nonneg 2 _)) (posPart_nonneg v i)⟩
  rw [projUnit, lpNorm_smul, abs_of_nonneg (inv_nonneg.mpr (lpNorm_nonneg 2 _))]
  by_cases h : lpNorm 2 (posPart v) = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- If `v⁺ ≠ 0` (i.e. `0 < ‖v⁺‖₂`), then `‖projUnit v‖₂ = 1`. -/
theorem lpNorm_projUnit_eq_one {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : 0 < lpNorm 2 (posPart v)) :
    lpNorm 2 (projUnit v) = 1 := by
  rw [projUnit, lpNorm_smul, abs_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']

/-- Scaling by a positive scalar leaves `projUnit` invariant. -/
theorem projUnit_smul_pos {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) (v : ι → ℝ) :
    projUnit (c • v) = projUnit v := by
  have hpos : posPart (c • v) = c • posPart v := by
    ext i; simp only [posPart_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
  rw [projUnit, hpos, lpNorm_smul, abs_of_pos hc, mul_inv, smul_smul]
  have hcoeff : c⁻¹ * (lpNorm 2 (posPart v))⁻¹ * c = (lpNorm 2 (posPart v))⁻¹ := by
    rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  rw [hcoeff, projUnit]

/-- Compactness of `nonnegUnitBall`. -/
theorem isCompact_nonnegUnitBall (ι : Type*) [Fintype ι] : IsCompact (nonnegUnitBall ι) := by
  have hclosed_ball : IsClosed { x : ι → ℝ | lpNorm 2 x ≤ 1 } :=
    isClosed_le (continuous_lpNorm 2) continuous_const
  have hclosed_nonneg : IsClosed { x : ι → ℝ | ∀ i, 0 ≤ x i } := by
    rw [show { x : ι → ℝ | ∀ i, 0 ≤ x i } = ⋂ i, { x : ι → ℝ | 0 ≤ x i } by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have hbdd : Bornology.IsBounded (nonnegUnitBall ι) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    exact le_trans (abs_le_lpNorm (p := 2) x i) hx.1
  exact Metric.isCompact_of_isClosed_isBounded (hclosed_ball.inter hclosed_nonneg) hbdd

/-- `0 ∈ nonnegUnitBall`. -/
theorem zero_mem_nonnegUnitBall (ι : Type*) [Fintype ι] : (0 : ι → ℝ) ∈ nonnegUnitBall ι :=
  ⟨by rw [lpNorm_zero]; norm_num, fun _ ↦ le_rfl⟩

/-- `nonnegUnitBall` is nonempty. -/
theorem nonempty_nonnegUnitBall (ι : Type*) [Fintype ι] : (nonnegUnitBall ι).Nonempty :=
  ⟨0, zero_mem_nonnegUnitBall ι⟩

/-- Existence of a maximizer attaining `nonnegMatrixNorm A`. -/
theorem exists_maximizer_nonnegMatrixNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ∃ x ∈ nonnegUnitBall n, lpNorm 2 (A *ᵥ x) = nonnegMatrixNorm A := by
  have hcont : Continuous (fun x : n → ℝ ↦ lpNorm 2 (A *ᵥ x)) :=
    (continuous_lpNorm 2).comp (continuous_pi fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]; fun_prop)
  obtain ⟨x, hx, hmax⟩ :=
    (isCompact_nonnegUnitBall n).exists_isMaxOn (nonempty_nonnegUnitBall n) hcont.continuousOn
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · exact le_csSup ((isCompact_nonnegUnitBall n).image hcont).bddAbove ⟨x, hx, rfl⟩
  · refine csSup_le ((nonempty_nonnegUnitBall n).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy

/-- Every `x ∈ nonnegUnitBall` satisfies `‖A x‖₂ ≤ nonnegMatrixNorm A`. -/
theorem lpNorm_mulVec_le_nonnegMatrixNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {x : n → ℝ} (hx : x ∈ nonnegUnitBall n) :
    lpNorm 2 (A *ᵥ x) ≤ nonnegMatrixNorm A := by
  have hcont : Continuous (fun y : n → ℝ ↦ lpNorm 2 (A *ᵥ y)) :=
    (continuous_lpNorm 2).comp (continuous_pi fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]; fun_prop)
  exact le_csSup ((isCompact_nonnegUnitBall n).image hcont).bddAbove ⟨x, hx, rfl⟩

/-- `0 ≤ nonnegMatrixNorm A`. -/
theorem nonnegMatrixNorm_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : 0 ≤ nonnegMatrixNorm A := by
  obtain ⟨x, _, heq⟩ := exists_maximizer_nonnegMatrixNorm A
  rw [← heq]
  exact lpNorm_nonneg 2 _

/-- `nonnegMatrixNormSq A = (nonnegMatrixNorm A) ^ 2`. -/
theorem nonnegMatrixNormSq_eq_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    nonnegMatrixNormSq A = nonnegMatrixNorm A ^ 2 := by
  obtain ⟨x, hx, heq⟩ := exists_maximizer_nonnegMatrixNorm A
  have hcont : Continuous (fun y : n → ℝ ↦ y ⬝ᵥ ((Aᵀ * A) *ᵥ y)) := by
    simp_rw [← lpNorm_two_mulVec_sq]
    exact ((continuous_lpNorm 2).comp (continuous_pi fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]; fun_prop)).pow 2
  refine le_antisymm ?_ ?_
  · refine csSup_le ((nonempty_nonnegUnitBall n).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [← lpNorm_two_mulVec_sq]
    exact pow_le_pow_left₀ (lpNorm_nonneg 2 _) (lpNorm_mulVec_le_nonnegMatrixNorm A hy) 2
  · rw [← heq, lpNorm_two_mulVec_sq]
    exact le_csSup ((isCompact_nonnegUnitBall n).image hcont).bddAbove ⟨x, hx, rfl⟩

/-! ### Oriented spectral decomposition of `Aᵀ A` -/

/-- An oriented orthonormal eigendecomposition of `Aᵀ * A`: `V` is orthogonal (`Vᵀ V = I`,
`V Vᵀ = I`), `Aᵀ A = V diag(λ) Vᵀ`, `λ` is non-increasing and nonnegative, and every column
`vᵢ = Vᵀ i` is oriented so that `‖vᵢ⁺‖₂ ≥ ‖vᵢ⁻‖₂`. -/
@[ext]
structure OrientedSpectralDecomp {m : Type*} [Fintype m] {n : ℕ}
    (A : Matrix m (Fin n) ℝ) where
  /-- Orthogonal matrix whose `i`-th column `Vᵀ i` is the `i`-th eigenvector `vᵢ`. -/
  V : Matrix (Fin n) (Fin n) ℝ
  /-- Eigenvalues `λ₀ ≥ λ₁ ≥ … ≥ λ_{n-1} ≥ 0` of `Aᵀ A`. -/
  lam : Fin n → ℝ
  /-- Columns of `V` are orthonormal (`Vᵀ V = I`). -/
  orth_left : Vᵀ * V = 1
  /-- Rows of `V` are orthonormal (`V Vᵀ = I`). -/
  orth_right : V * Vᵀ = 1
  /-- Spectral factorization `Aᵀ A = V diag(λ) Vᵀ`. -/
  spectral : Aᵀ * A = V * Matrix.diagonal lam * Vᵀ
  /-- Eigenvalues are ordered non-increasingly. -/
  lam_antitone : Antitone lam
  /-- Eigenvalues of `Aᵀ A` are nonnegative. -/
  lam_nonneg : ∀ i, 0 ≤ lam i
  /-- Each eigenvector is oriented with `‖vᵢ⁺‖₂ ≥ ‖vᵢ⁻‖₂`. -/
  oriented : ∀ i, lpNorm 2 (negPart (Vᵀ i)) ≤ lpNorm 2 (posPart (Vᵀ i))

/-- Helper: `(Vᵀ *ᵥ x) i = Vᵀ i ⬝ᵥ x`. -/
theorem transpose_mulVec_apply {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (Vᵀ *ᵥ x) i = Vᵀ i ⬝ᵥ x := by
  rfl

/-- Every column `Vᵀ i` of an orthogonal matrix has `L₂` norm `1`. -/
theorem lpNorm_col_eq_one {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) (i : Fin n) : lpNorm 2 (Vᵀ i) = 1 := by
  have hsq : lpNorm 2 (Vᵀ i) ^ 2 = 1 := by
    rw [lpNorm_two_sq_eq_dot]
    have := congr_fun (congr_fun hV i) i
    simpa [Matrix.mul_apply, dotProduct] using this
  nlinarith [lpNorm_nonneg 2 (Vᵀ i)]

/-- Orthogonal invariance of `L₂` norm: `‖Vᵀ x‖₂ = ‖x‖₂`. -/
theorem lpNorm_transpose_mulVec {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V * Vᵀ = 1) (x : Fin n → ℝ) :
    lpNorm 2 (Vᵀ *ᵥ x) = lpNorm 2 x := by
  have hsq : lpNorm 2 (Vᵀ *ᵥ x) ^ 2 = lpNorm 2 x ^ 2 := by
    rw [lpNorm_two_mulVec_sq, Matrix.transpose_transpose, hV, Matrix.one_mulVec,
      lpNorm_two_sq_eq_dot]
  nlinarith [lpNorm_nonneg 2 (Vᵀ *ᵥ x), lpNorm_nonneg 2 x]

/-- Orthogonal invariance of `L₂` norm: `‖V x‖₂ = ‖x‖₂`. -/
theorem lpNorm_orth_mulVec {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) (x : Fin n → ℝ) :
    lpNorm 2 (V *ᵥ x) = lpNorm 2 x := by
  have hsq : lpNorm 2 (V *ᵥ x) ^ 2 = lpNorm 2 x ^ 2 := by
    rw [lpNorm_two_mulVec_sq, hV, Matrix.one_mulVec, lpNorm_two_sq_eq_dot]
  nlinarith [lpNorm_nonneg 2 (V *ᵥ x), lpNorm_nonneg 2 x]

/-- Quadratic form expansion `‖A x‖₂² = ∑ i, λᵢ ⟨vᵢ, x⟩²`. -/
theorem OrientedSpectralDecomp.mulVec_norm_sq {m : Type*} [Fintype m] {n : ℕ}
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A) (x : Fin n → ℝ) :
    lpNorm 2 (A *ᵥ x) ^ 2 = ∑ i, D.lam i * (D.Vᵀ i ⬝ᵥ x) ^ 2 := by
  rw [lpNorm_two_mulVec_sq, D.spectral, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, transpose_mulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For an oriented eigenvector `vᵢ`, `‖vᵢ⁺‖₂ ≥ 1 / √2` (hence `> 0`). -/
theorem OrientedSpectralDecomp.posPart_ge_inv_sqrt_two {m : Type*} [Fintype m] {n : ℕ}
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A) (i : Fin n) :
    1 / Real.sqrt 2 ≤ lpNorm 2 (posPart (D.Vᵀ i)) := by
  have h := proj_pigeonhole (lpNorm_col_eq_one D.orth_left i)
  rwa [max_eq_left (D.oriented i)] at h

private lemma holder_two_two : ENNReal.HolderConjugate 2 2 := by
  refine ⟨?_⟩
  rw [← two_mul, inv_one]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- For an oriented eigenvector `vᵢ`, `|⟨vᵢ, x⟩| ≤ ‖vᵢ⁺‖₂` for all `x ∈ nonnegUnitBall`. -/
theorem OrientedSpectralDecomp.abs_dot_le_posPart {m : Type*} [Fintype m] {n : ℕ}
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A) (i : Fin n)
    {x : Fin n → ℝ} (hx : x ∈ nonnegUnitBall (Fin n)) :
    |D.Vᵀ i ⬝ᵥ x| ≤ lpNorm 2 (posPart (D.Vᵀ i)) := by
  have hdecomp : D.Vᵀ i ⬝ᵥ x = posPart (D.Vᵀ i) ⬝ᵥ x - negPart (D.Vᵀ i) ⬝ᵥ x := by
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_mul, posPart_sub_negPart]
  have hpos_nonneg : 0 ≤ posPart (D.Vᵀ i) ⬝ᵥ x :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (posPart_nonneg _ j) (hx.2 j)
  have hneg_nonneg : 0 ≤ negPart (D.Vᵀ i) ⬝ᵥ x :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (negPart_nonneg _ j) (hx.2 j)
  have hpos_le : posPart (D.Vᵀ i) ⬝ᵥ x ≤ lpNorm 2 (posPart (D.Vᵀ i)) := by
    calc posPart (D.Vᵀ i) ⬝ᵥ x
        ≤ lpNorm 2 (posPart (D.Vᵀ i)) * lpNorm 2 x := dotProduct_le_lpNorm_mul holder_two_two _ _
      _ ≤ lpNorm 2 (posPart (D.Vᵀ i)) * 1 :=
          mul_le_mul_of_nonneg_left hx.1 (lpNorm_nonneg 2 _)
      _ = lpNorm 2 (posPart (D.Vᵀ i)) := mul_one _
  have hneg_le : negPart (D.Vᵀ i) ⬝ᵥ x ≤ lpNorm 2 (posPart (D.Vᵀ i)) := by
    calc negPart (D.Vᵀ i) ⬝ᵥ x
        ≤ lpNorm 2 (negPart (D.Vᵀ i)) * lpNorm 2 x := dotProduct_le_lpNorm_mul holder_two_two _ _
      _ ≤ lpNorm 2 (negPart (D.Vᵀ i)) * 1 :=
          mul_le_mul_of_nonneg_left hx.1 (lpNorm_nonneg 2 _)
      _ = lpNorm 2 (negPart (D.Vᵀ i)) := mul_one _
      _ ≤ lpNorm 2 (posPart (D.Vᵀ i)) := D.oriented i
  rw [hdecomp, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Every real matrix `A : Matrix m (Fin n) ℝ` admits an oriented spectral decomposition of
`Aᵀ A`. -/
theorem exists_oriented_spectral_decomp {m : Type*} [Fintype m] {n : ℕ}
    (A : Matrix m (Fin n) ℝ) :
    Nonempty (OrientedSpectralDecomp A) := by
  let B : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [B]
  have hT : (Matrix.toEuclideanLin B).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hn
  let lam : Fin n → ℝ := hT.eigenvalues hn
  let sgn : Fin n → ℝ := fun i ↦
    if lpNorm 2 (negPart (b i).ofLp) ≤ lpNorm 2 (posPart (b i).ofLp) then 1 else -1
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r i ↦ sgn i * (b i).ofLp r
  have hV_apply : ∀ r i, V r i = sgn i * (b i).ofLp r := fun _ _ ↦ rfl
  have hsgn_sq : ∀ i, sgn i * sgn i = 1 := fun i ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hV_orth_left : Vᵀ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply, hV_apply]
    have hinner : ∑ r : Fin n, (b i).ofLp r * (b j).ofLp r = if i = j then 1 else 0 := by
      have horth := b.orthonormal
      have h1 : inner ℝ (b i) (b j) = ∑ r : Fin n, (b j).ofLp r * (b i).ofLp r := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have h2 : inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp [horth.1 i]
        · simp [hij, horth.2 hij]
      rw [← h2, h1]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    have hmul : ∑ r : Fin n, sgn i * (b i).ofLp r * (sgn j * (b j).ofLp r) =
        sgn i * sgn j * ∑ r : Fin n, (b i).ofLp r * (b j).ofLp r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hmul, hinner]
    split_ifs with hij
    · subst hij; rw [mul_one, hsgn_sq]
    · simp
  have hV_orth_right : V * Vᵀ = 1 := mul_eq_one_comm.mp hV_orth_left
  have hBV : B * V = V * Matrix.diagonal lam := by
    ext r j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp_rw [hV_apply]
    have heig := hT.apply_eigenvectorBasis hn j
    have heig_r := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp r) heig
    have hlhs : (Matrix.toEuclideanLin B (b j)).ofLp r = ∑ k : Fin n, B r k * (b j).ofLp k := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hsum_eig : ∑ k : Fin n, B r k * (b j).ofLp k = lam j * (b j).ofLp r := by
      rw [← hlhs, heig_r]
      simp [lam, b]
    calc ∑ k : Fin n, B r k * (sgn j * (b j).ofLp k)
        = sgn j * ∑ k : Fin n, B r k * (b j).ofLp k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = sgn j * (lam j * (b j).ofLp r) := by rw [hsum_eig]
      _ = sgn j * (b j).ofLp r * lam j := by ring
  have hspectral : Aᵀ * A = V * Matrix.diagonal lam * Vᵀ := by
    calc Aᵀ * A = B * 1 := (Matrix.mul_one B).symm
      _ = B * (V * Vᵀ) := by rw [hV_orth_right]
      _ = (B * V) * Vᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = V * Matrix.diagonal lam * Vᵀ := by rw [hBV]
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i ↦ by
    have hv : Vᵀ *ᵥ (Vᵀ i) = Pi.single i 1 := by
      ext j
      have := congr_fun (congr_fun hV_orth_left j) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
        eq_comm] using this
    have hq : 0 ≤ (Vᵀ i) ⬝ᵥ ((Aᵀ * A) *ᵥ Vᵀ i) := by
      rw [← lpNorm_two_mulVec_sq]; exact sq_nonneg _
    rw [hspectral, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv] at hq
    simpa [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply] using hq
  have horiented : ∀ i, lpNorm 2 (negPart (Vᵀ i)) ≤ lpNorm 2 (posPart (Vᵀ i)) := fun i ↦ by
    have hcol : Vᵀ i = sgn i • (b i).ofLp := by
      ext r; exact hV_apply r i
    rw [hcol]
    dsimp only [sgn]
    split_ifs with h
    · simpa using h
    · simp only [neg_smul, one_smul, posPart_neg, negPart_neg]
      exact le_of_not_ge h
  exact ⟨⟨V, lam, hV_orth_left, hV_orth_right, hspectral,
    hT.eigenvalues_antitone hn, hlam_nonneg, horiented⟩⟩

/-! ### Zero-order and first-order upper bounds (`main.tex:1379–1398`) -/

/-- Zero-order upper bound for squared norm (`main.tex:1381` squared):
`max_{‖x‖₂ ≤ 1, x ≥ 0} ‖A x‖₂² ≤ λ₀`. -/
theorem nonnegMatrixNormSq_le_top_eig {m : Type*} [Fintype m] {n : ℕ} (hn : 0 < n)
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A) :
    nonnegMatrixNormSq A ≤ D.lam ⟨0, hn⟩ := by
  rw [nonnegMatrixNormSq_eq_sq]
  obtain ⟨x, hx, heq⟩ := exists_maximizer_nonnegMatrixNorm A
  rw [← heq, D.mulVec_norm_sq]
  calc ∑ i, D.lam i * (D.Vᵀ i ⬝ᵥ x) ^ 2
      ≤ ∑ i, D.lam ⟨0, hn⟩ * (D.Vᵀ i ⬝ᵥ x) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (D.lam_antitone (Nat.zero_le i.val)) (sq_nonneg _)
    _ = D.lam ⟨0, hn⟩ * lpNorm 2 (D.Vᵀ *ᵥ x) ^ 2 := by
        rw [← Finset.mul_sum, lpNorm_two_sq]
        simp_rw [transpose_mulVec_apply]
    _ = D.lam ⟨0, hn⟩ * lpNorm 2 x ^ 2 := by rw [lpNorm_transpose_mulVec D.orth_right]
    _ ≤ D.lam ⟨0, hn⟩ * 1 := by
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [hx.1, lpNorm_nonneg 2 x]) (D.lam_nonneg _)
    _ = D.lam ⟨0, hn⟩ := mul_one _

/-- Repaired zero-order upper bound (`main.tex:1381`):
`max_{‖x‖₂ ≤ 1, x ≥ 0} ‖A x‖₂ ≤ √λ₀`. -/
theorem nonnegMatrixNorm_le_sqrt_top_eig {m : Type*} [Fintype m] {n : ℕ} (hn : 0 < n)
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A) :
    nonnegMatrixNorm A ≤ Real.sqrt (D.lam ⟨0, hn⟩) := by
  have h := nonnegMatrixNormSq_le_top_eig hn D
  rw [nonnegMatrixNormSq_eq_sq] at h
  calc nonnegMatrixNorm A = Real.sqrt (nonnegMatrixNorm A ^ 2) :=
        (Real.sqrt_sq (nonnegMatrixNorm_nonneg A)).symm
    _ ≤ Real.sqrt (D.lam ⟨0, hn⟩) := Real.sqrt_le_sqrt h

/-- Counterexample showing the literal unsquared `λ₁` written at `main.tex:1381` is not a valid
upper bound on `max_{‖x‖₂ ≤ 1, x ≥ 0} ‖A x‖₂` when `0 < λ₁ < 1` (e.g., `A = (1/2) • I`). -/
theorem zeroOrder_upper_literal_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (D : OrientedSpectralDecomp A),
      D.lam 0 < nonnegMatrixNorm A := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let D : OrientedSpectralDecomp A := {
    V := 1
    lam := fun _ ↦ 1 / 4
    orth_left := by simp
    orth_right := by simp
    spectral := by
      ext i j; fin_cases i; fin_cases j
      simp [A, Matrix.mul_apply, Function.swap]; norm_num
    lam_antitone := fun _ _ _ ↦ le_rfl
    lam_nonneg := fun _ ↦ by norm_num
    oriented := fun i ↦ by
      fin_cases i
      have hpos : lpNorm 2 (posPart ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ 0)) = 1 := by
        rw [lpNorm_two_eq_sqrt]; simp
      have hneg : lpNorm 2 (negPart ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ 0)) = 0 := by
        rw [lpNorm_two_eq_sqrt]; simp
      change lpNorm 2 (negPart ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ 0)) ≤
        lpNorm 2 (posPart ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ 0))
      linarith
  }
  refine ⟨A, D, ?_⟩
  have he : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ nonnegUnitBall (Fin 1) := by
    refine ⟨?_, fun _ ↦ by norm_num⟩
    rw [lpNorm_two_eq_sqrt]; simp
  have hval : lpNorm 2 (A *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) = 1 / 2 := by
    rw [lpNorm_two_eq_sqrt]
    simp [A, Matrix.mulVec, dotProduct]
  have hle := lpNorm_mulVec_le_nonnegMatrixNorm A he
  rw [hval] at hle
  change (1 / 4 : ℝ) < nonnegMatrixNorm A
  linarith

/-- Greedy fractional-knapsack weights `cᵢ` from `main.tex:1388–1396`, expressed via the capacity
`cap i = ⟨vᵢ, uᵢ⟩² = ‖vᵢ⁺‖₂²`. -/
noncomputable def firstOrderWeights {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  let cap : Fin n → ℝ := fun j ↦ (Vᵀ j ⬝ᵥ projUnit (Vᵀ j)) ^ 2
  let pref : ℝ := ∑ j ∈ Finset.univ.filter (· < i), cap j
  if pref + cap i ≤ 1 then cap i
  else if pref ≤ 1 then 1 - pref
  else 0

/-- Elementary greedy fractional knapsack bound: if `lam` is antitone and nonnegative,
`0 ≤ y ≤ cap`, and `∑ y ≤ 1`, then `∑ lam i * y i ≤ ∑ lam i * c i` for the greedy allocation
`c`. -/
private theorem greedy_knapsack_le {n : ℕ} {lam cap y : Fin n → ℝ}
    (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i)
    (hcap_nn : ∀ i, 0 ≤ cap i) (hy_nn : ∀ i, 0 ≤ y i) (hy_le : ∀ i, y i ≤ cap i)
    (hy_sum : ∑ i, y i ≤ 1) :
    ∑ i, lam i * y i ≤
      ∑ i, lam i * (
        let pref := ∑ j ∈ Finset.univ.filter (· < i), cap j
        if pref + cap i ≤ 1 then cap i
        else if pref ≤ 1 then 1 - pref
        else 0) := by
  let pref : Fin n → ℝ := fun i ↦ ∑ j ∈ Finset.univ.filter (· < i), cap j
  let c : Fin n → ℝ := fun i ↦
    if pref i + cap i ≤ 1 then cap i
    else if pref i ≤ 1 then 1 - pref i
    else 0
  change ∑ i, lam i * y i ≤ ∑ i, lam i * c i
  have hpref_add_le : ∀ {a b : Fin n}, a < b → pref a + cap a ≤ pref b := fun {a b} hab ↦ by
    have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hj
      · exact hab
      · exact lt_trans hj hab
    have hnotmem : a ∉ Finset.univ.filter (· < a) := by simp
    calc pref a + cap a = ∑ j ∈ insert a (Finset.univ.filter (· < a)), cap j := by
          rw [Finset.sum_insert hnotmem, add_comm]
      _ ≤ pref b := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ hcap_nn j)
  by_cases htot : ∑ i : Fin n, cap i ≤ 1
  · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_nn i)
    have hle1 : pref i + cap i ≤ 1 := by
      have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
      calc pref i + cap i = ∑ j ∈ insert i (Finset.univ.filter (· < i)), cap j := by
            rw [Finset.sum_insert hnotmem, add_comm]
        _ ≤ ∑ j : Fin n, cap j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ hcap_nn j)
        _ ≤ 1 := htot
    simp only [c, hle1, ↓reduceIte]
    exact hy_le i
  · have htot_gt : 1 < ∑ i : Fin n, cap i := lt_of_not_ge htot
    have hex : ∃ i : Fin n, 1 < pref i + cap i := by
      rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with hempty | hne
      · rw [hempty, Finset.sum_empty] at htot_gt; linarith
      · let m := Finset.univ.max' hne
        refine ⟨m, ?_⟩
        have hpart : insert m (Finset.univ.filter (· < m)) = Finset.univ := by
          ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          rcases lt_or_eq_of_le (Finset.le_max' _ j (Finset.mem_univ j)) with h | h
          · exact Or.inr h
          · exact Or.inl h
        have hnotmem : m ∉ Finset.univ.filter (· < m) := by simp
        have hsum : pref m + cap m = ∑ i : Fin n, cap i := by
          rw [← hpart, Finset.sum_insert hnotmem, add_comm]
        linarith
    let S := Finset.univ.filter (fun i : Fin n ↦ 1 < pref i + cap i)
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let k := S.min' hSne
    have hk_gt : 1 < pref k + cap k := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hlt_k : ∀ i < k, pref i + cap i ≤ 1 := fun i hi ↦ by
      by_contra h
      have hgt : 1 < pref i + cap i := lt_of_not_ge h
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      exact not_le_of_gt hi (Finset.min'_le S i hmem)
    have hk_pref : pref k ≤ 1 := by
      by_cases hlt : (Finset.univ.filter (· < k)).Nonempty
      · let p := (Finset.univ.filter (· < k)).max' hlt
        have hp_lt : p < k := (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).2
        have hpart : insert p (Finset.univ.filter (· < p)) = Finset.univ.filter (· < k) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | hjp)
            · exact hp_lt
            · exact lt_trans hjp hp_lt
          · intro hjk
            have hjp := Finset.le_max' (Finset.univ.filter (· < k)) j
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
            rcases lt_or_eq_of_le hjp with h | h
            · exact Or.inr h
            · exact Or.inl h
        have hnotmem : p ∉ Finset.univ.filter (· < p) := by simp
        have hEq : pref k = pref p + cap p := by
          dsimp only [pref]
          rw [← hpart, Finset.sum_insert hnotmem, add_comm]
        rw [hEq]
        exact hlt_k p hp_lt
      · rw [Finset.not_nonempty_iff_eq_empty] at hlt
        simp [pref, hlt]
    have hc_lt : ∀ i < k, c i = cap i := fun i hi ↦ by
      simp only [c, hlt_k i hi, ↓reduceIte]
    have hc_eq : c k = 1 - pref k := by
      simp only [c, not_le_of_gt hk_gt, hk_pref, ↓reduceIte]
    have hc_gt : ∀ i, k < i → c i = 0 := fun i hi ↦ by
      have hpi : 1 < pref i := lt_of_lt_of_le hk_gt (hpref_add_le hi)
      have hpi2 : 1 < pref i + cap i := by linarith [hcap_nn i]
      simp only [c, not_le_of_gt hpi2, not_le_of_gt hpi, ↓reduceIte]
    have hc_sum : ∑ i : Fin n, c i = 1 := by
      have hsplit : ∑ i : Fin n, c i =
          (∑ i ∈ Finset.univ.filter (· < k), c i) + c k +
          (∑ i ∈ Finset.univ.filter (k < ·), c i) := by
        have h1 : ∑ i : Fin n, c i =
            (∑ i ∈ Finset.univ.filter (· ≤ k), c i) +
            (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ≤ k), c i) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k) c).symm
        have h2 : Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k) =
            Finset.univ.filter (k < ·) := by ext i; simp [not_le]
        have h3 : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact le_iff_eq_or_lt
        have hnotmem : k ∉ Finset.univ.filter (· < k) := by simp
        rw [h1, h2, h3, Finset.sum_insert hnotmem, add_comm (c k)]
      rw [hsplit]
      have hs1 : ∑ i ∈ Finset.univ.filter (· < k), c i = pref k :=
        Finset.sum_congr rfl fun i hi ↦ hc_lt i (Finset.mem_filter.mp hi).2
      have hs2 : ∑ i ∈ Finset.univ.filter (k < ·), c i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hc_gt i (Finset.mem_filter.mp hi).2
      rw [hs1, hc_eq, hs2]; ring
    have hdiff : 0 ≤ ∑ i : Fin n, (lam i - lam k) * (c i - y i) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rcases lt_trichotomy i k with hik | rfl | hki
      · rw [hc_lt i hik]
        exact mul_nonneg (sub_nonneg.mpr (hlam_anti hik.le)) (sub_nonneg.mpr (hy_le i))
      · simp
      · rw [hc_gt i hki]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hlam_anti hki.le))
          (by linarith [hy_nn i])
    have hexpand : ∑ i : Fin n, (lam i - lam k) * (c i - y i) =
        (∑ i, lam i * c i) - (∑ i, lam i * y i) - lam k * ((∑ i, c i) - (∑ i, y i)) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hexpand, hc_sum] at hdiff
    have htail : 0 ≤ lam k * (1 - ∑ i, y i) := mul_nonneg (hlam_nn k) (by linarith)
    linarith

/-- **First-order upper bound** (`main.tex:1382–1398`):
`max_{‖x‖₂ ≤ 1, x ≥ 0} ‖A x‖₂ ≤ √(∑ i, λᵢ cᵢ)`. -/
theorem nonnegMatrixNorm_le_firstOrderUpperBound {m : Type*} [Fintype m] {n : ℕ}
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A) :
    nonnegMatrixNorm A ≤ Real.sqrt (∑ i, D.lam i * firstOrderWeights D.V i) := by
  obtain ⟨x, hx, heq⟩ := exists_maximizer_nonnegMatrixNorm A
  have hsq : nonnegMatrixNorm A ^ 2 ≤ ∑ i, D.lam i * firstOrderWeights D.V i := by
    rw [← heq, D.mulVec_norm_sq]
    have hsum_y : ∑ i, (D.Vᵀ i ⬝ᵥ x) ^ 2 ≤ 1 := by
      have heq_sq : ∑ i, (D.Vᵀ i ⬝ᵥ x) ^ 2 = lpNorm 2 x ^ 2 := by
        rw [← lpNorm_transpose_mulVec D.orth_right x, lpNorm_two_sq]
        simp_rw [transpose_mulVec_apply]
      rw [heq_sq]
      nlinarith [hx.1, lpNorm_nonneg 2 x]
    have hle_cap : ∀ i, (D.Vᵀ i ⬝ᵥ x) ^ 2 ≤ (D.Vᵀ i ⬝ᵥ projUnit (D.Vᵀ i)) ^ 2 := fun i ↦ by
      rw [dotProduct_projUnit, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (D.abs_dot_le_posPart i hx) 2
    exact greedy_knapsack_le D.lam_antitone D.lam_nonneg
      (fun i ↦ sq_nonneg _) (fun i ↦ sq_nonneg _) hle_cap hsum_y
  calc nonnegMatrixNorm A = Real.sqrt (nonnegMatrixNorm A ^ 2) :=
        (Real.sqrt_sq (nonnegMatrixNorm_nonneg A)).symm
    _ ≤ Real.sqrt (∑ i, D.lam i * firstOrderWeights D.V i) := Real.sqrt_le_sqrt hsq

/-! ### Zero-order approximation and rank-one exactness (`main.tex:1400–1419`) -/

/-- Zero-order spectral approximation `f₀ = ‖A u₀‖₂` (`main.tex:1370`). -/
noncomputable def zeroOrderApprox {m : Type*} [Fintype m] {n : ℕ} (hn : 0 < n)
    (A : Matrix m (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  lpNorm 2 (A *ᵥ projUnit (Vᵀ ⟨0, hn⟩))

/-- **Lemma Zero Order Approximation** (`main.tex:1400–1419`):
`‖A u₀‖₂² ≥ (λ₀ + λ_{n-1}) / 2 ≥ λ₀ / 2 ≥ (1/2) max_{‖x‖₂ ≤ 1, x ≥ 0} ‖A x‖₂²`. -/
theorem zeroOrder_approx_sq {m : Type*} [Fintype m] {n : ℕ} (hn : 0 < n)
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A) :
    (D.lam ⟨0, hn⟩ + D.lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) / 2 ≤
        zeroOrderApprox hn A D.V ^ 2 ∧
      D.lam ⟨0, hn⟩ / 2 ≤ zeroOrderApprox hn A D.V ^ 2 ∧
      nonnegMatrixNormSq A / 2 ≤ zeroOrderApprox hn A D.V ^ 2 := by
  let u := projUnit (D.Vᵀ ⟨0, hn⟩)
  let σ : Fin n → ℝ := fun i ↦ D.Vᵀ i ⬝ᵥ u
  have hpos_gt : 0 < lpNorm 2 (posPart (D.Vᵀ ⟨0, hn⟩)) :=
    lt_of_lt_of_le (by positivity) (D.posPart_ge_inv_sqrt_two ⟨0, hn⟩)
  have hu_norm : lpNorm 2 u = 1 := lpNorm_projUnit_eq_one hpos_gt
  have hσ_sum : ∑ i, σ i ^ 2 = 1 := by
    have h := lpNorm_transpose_mulVec D.orth_right u
    rw [hu_norm] at h
    have hsq : lpNorm 2 (D.Vᵀ *ᵥ u) ^ 2 = 1 := by rw [h]; norm_num
    rw [lpNorm_two_sq] at hsq
    simp_rw [transpose_mulVec_apply] at hsq
    exact hsq
  have hσ0 : 1 / 2 ≤ σ ⟨0, hn⟩ ^ 2 := by
    have hge := D.posPart_ge_inv_sqrt_two ⟨0, hn⟩
    have heq : σ ⟨0, hn⟩ = lpNorm 2 (posPart (D.Vᵀ ⟨0, hn⟩)) := dotProduct_projUnit _
    rw [heq]
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) hge 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hle_last : ∀ i : Fin n, D.lam last ≤ D.lam i := fun i ↦
    D.lam_antitone (Nat.le_sub_one_of_lt i.isLt)
  have hmain : (D.lam ⟨0, hn⟩ + D.lam last) / 2 ≤ zeroOrderApprox hn A D.V ^ 2 := by
    rw [zeroOrderApprox, D.mulVec_norm_sq]
    have hsplit : ∑ i : Fin n, D.lam i * σ i ^ 2 =
        D.lam ⟨0, hn⟩ * σ ⟨0, hn⟩ ^ 2 +
        ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, D.lam i * σ i ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ D.lam i * σ i ^ 2)
        (Finset.mem_univ ⟨0, hn⟩)).symm
    have hsum_rest : ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, σ i ^ 2 = 1 - σ ⟨0, hn⟩ ^ 2 := by
      have := Finset.add_sum_erase Finset.univ (fun i ↦ σ i ^ 2) (Finset.mem_univ ⟨0, hn⟩)
      linarith
    have htail : D.lam last * (1 - σ ⟨0, hn⟩ ^ 2) ≤
        ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, D.lam i * σ i ^ 2 := by
      rw [← hsum_rest, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle_last i) (sq_nonneg _)
    have hdiff_nn : 0 ≤ D.lam ⟨0, hn⟩ - D.lam last :=
      sub_nonneg.mpr (hle_last ⟨0, hn⟩)
    change (D.lam ⟨0, hn⟩ + D.lam last) / 2 ≤ ∑ i : Fin n, D.lam i * σ i ^ 2
    rw [hsplit]
    nlinarith
  have hhalf : D.lam ⟨0, hn⟩ / 2 ≤ zeroOrderApprox hn A D.V ^ 2 := by
    linarith [D.lam_nonneg last]
  have hopt : nonnegMatrixNormSq A / 2 ≤ zeroOrderApprox hn A D.V ^ 2 := by
    linarith [nonnegMatrixNormSq_le_top_eig hn D]
  exact ⟨hmain, hhalf, hopt⟩

/-- **Rank-one exactness** (`main.tex:1402–1403`): if `Aᵀ A` has at most one nonzero eigenvalue
(`∀ i ≠ 0, λᵢ = 0`), then the zero-order approximation `‖A u₀‖₂` is exact. -/
theorem zeroOrder_rankOne_exact {m : Type*} [Fintype m] {n : ℕ} (hn : 0 < n)
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A)
    (hrank : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → D.lam i = 0) :
    zeroOrderApprox hn A D.V = nonnegMatrixNorm A := by
  refine le_antisymm
    (lpNorm_mulVec_le_nonnegMatrixNorm A (projUnit_mem_nonnegUnitBall _)) ?_
  obtain ⟨x, hx, heq⟩ := exists_maximizer_nonnegMatrixNorm A
  have hsq : nonnegMatrixNorm A ^ 2 ≤ zeroOrderApprox hn A D.V ^ 2 := by
    rw [← heq, zeroOrderApprox, D.mulVec_norm_sq, D.mulVec_norm_sq]
    rw [Finset.sum_eq_single ⟨0, hn⟩ (fun i _ hi ↦ by rw [hrank i hi, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single ⟨0, hn⟩ (fun i _ hi ↦ by rw [hrank i hi, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [dotProduct_projUnit]
    refine mul_le_mul_of_nonneg_left ?_ (D.lam_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (D.abs_dot_le_posPart ⟨0, hn⟩ hx) 2
  have hzo_nn : 0 ≤ zeroOrderApprox hn A D.V := lpNorm_nonneg 2 _
  nlinarith [nonnegMatrixNorm_nonneg A, hzo_nn]

/-- Any rank-one matrix `A = vecMulVec a b` satisfies `∀ i ≠ 0, λᵢ = 0`. -/
theorem OrientedSpectralDecomp.lam_eq_zero_of_rankOne {m : Type*} [Fintype m] {n : ℕ}
    (hn : 0 < n) {a : m → ℝ} {b : Fin n → ℝ}
    (D : OrientedSpectralDecomp (Matrix.vecMulVec a b)) :
    ∀ i : Fin n, i ≠ ⟨0, hn⟩ → D.lam i = 0 := by
  intro i hi
  by_contra hne
  have hlam_i_pos : 0 < D.lam i := lt_of_le_of_ne (D.lam_nonneg i) (Ne.symm hne)
  have hlam_0_pos : 0 < D.lam ⟨0, hn⟩ :=
    lt_of_lt_of_le hlam_i_pos (D.lam_antitone (Nat.zero_le i.val))
  have hvec : ∀ j : Fin n, (Matrix.vecMulVec a b) *ᵥ D.Vᵀ j = (b ⬝ᵥ D.Vᵀ j) • a := fun j ↦ by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm_j : ∀ j : Fin n,
      lpNorm 2 ((Matrix.vecMulVec a b) *ᵥ D.Vᵀ j) ^ 2 = D.lam j := fun j ↦ by
    rw [D.mulVec_norm_sq]
    have hdot : ∀ k : Fin n, D.Vᵀ k ⬝ᵥ D.Vᵀ j = if k = j then 1 else 0 := fun k ↦ by
      have := congr_fun (congr_fun D.orth_left k) j
      simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using this
    simp [hdot]
  have hbi_ne : b ⬝ᵥ D.Vᵀ i ≠ 0 := by
    intro h0
    have := hnorm_j i
    rw [hvec i, h0, zero_smul, lpNorm_zero, zero_pow (by norm_num)] at this
    linarith
  let c0 : ℝ := b ⬝ᵥ D.Vᵀ i
  let ci : ℝ := -(b ⬝ᵥ D.Vᵀ ⟨0, hn⟩)
  let x : Fin n → ℝ := c0 • D.Vᵀ ⟨0, hn⟩ + ci • D.Vᵀ i
  have hAx : (Matrix.vecMulVec a b) *ᵥ x = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hvec, hvec,
      smul_smul, smul_smul, ← add_smul]
    have : c0 * (b ⬝ᵥ D.Vᵀ ⟨0, hn⟩) + ci * (b ⬝ᵥ D.Vᵀ i) = 0 := by dsimp only [c0, ci]; ring
    rw [this, zero_smul]
  have hzero : lpNorm 2 ((Matrix.vecMulVec a b) *ᵥ x) ^ 2 = 0 := by
    rw [hAx, lpNorm_zero]; norm_num
  rw [D.mulVec_norm_sq] at hzero
  have hdot : ∀ k j : Fin n, D.Vᵀ k ⬝ᵥ D.Vᵀ j = if k = j then 1 else 0 := fun k j ↦ by
    have := congr_fun (congr_fun D.orth_left k) j
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using this
  have hx0 : D.Vᵀ ⟨0, hn⟩ ⬝ᵥ x = c0 := by
    simp [x, dotProduct_add, dotProduct_smul, hdot, hi.symm]
  have hge : D.lam ⟨0, hn⟩ * c0 ^ 2 ≤ ∑ k, D.lam k * (D.Vᵀ k ⬝ᵥ x) ^ 2 := by
    rw [← hx0]
    exact Finset.single_le_sum (f := fun k ↦ D.lam k * (D.Vᵀ k ⬝ᵥ x) ^ 2)
      (fun k _ ↦ mul_nonneg (D.lam_nonneg k) (sq_nonneg _))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have hpos : 0 < D.lam ⟨0, hn⟩ * c0 ^ 2 := mul_pos hlam_0_pos (sq_pos_of_ne_zero hbi_ne)
  linarith

/-! ### First-order spectral bound and literal-score counterexample (`main.tex:1421–1434`) -/

/-- First-order spectral approximation `f₁ = max_i ‖A uᵢ‖₂` (`main.tex:1372`). -/
noncomputable def firstOrderApprox {m : Type*} [Fintype m] {n : ℕ} (hn : 0 < n)
    (A : Matrix m (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ lpNorm 2 (A *ᵥ projUnit (Vᵀ i)))

/-- **Repaired Proposition First Order** (`main.tex:1421–1434`): if `j` maximizes the squared score
`λᵢ ⟨vᵢ, uᵢ⟩²` (matching the proof at `main.tex:1429`), then
`‖A u_j‖₂² ≥ max_i λᵢ σᵢ² ≥ λ₀ / 2`, and `f₁² ≥ max_i λᵢ σᵢ² ≥ λ₀ / 2`. -/
theorem firstOrder_bound {m : Type*} [Fintype m] {n : ℕ} (hn : 0 < n)
    {A : Matrix m (Fin n) ℝ} (D : OrientedSpectralDecomp A) {j : Fin n}
    (hj : ∀ i : Fin n,
      D.lam i * (D.Vᵀ i ⬝ᵥ projUnit (D.Vᵀ i)) ^ 2 ≤
        D.lam j * (D.Vᵀ j ⬝ᵥ projUnit (D.Vᵀ j)) ^ 2) :
    (∀ i : Fin n, D.lam i * (D.Vᵀ i ⬝ᵥ projUnit (D.Vᵀ i)) ^ 2 ≤
        lpNorm 2 (A *ᵥ projUnit (D.Vᵀ j)) ^ 2) ∧
      D.lam ⟨0, hn⟩ / 2 ≤ lpNorm 2 (A *ᵥ projUnit (D.Vᵀ j)) ^ 2 ∧
      lpNorm 2 (A *ᵥ projUnit (D.Vᵀ j)) ≤ firstOrderApprox hn A D.V := by
  have hterm : D.lam j * (D.Vᵀ j ⬝ᵥ projUnit (D.Vᵀ j)) ^ 2 ≤
      lpNorm 2 (A *ᵥ projUnit (D.Vᵀ j)) ^ 2 := by
    rw [D.mulVec_norm_sq]
    exact Finset.single_le_sum (f := fun i ↦ D.lam i * (D.Vᵀ i ⬝ᵥ projUnit (D.Vᵀ j)) ^ 2)
      (fun i _ ↦ mul_nonneg (D.lam_nonneg i) (sq_nonneg _)) (Finset.mem_univ j)
  have hall : ∀ i, D.lam i * (D.Vᵀ i ⬝ᵥ projUnit (D.Vᵀ i)) ^ 2 ≤
      lpNorm 2 (A *ᵥ projUnit (D.Vᵀ j)) ^ 2 := fun i ↦ le_trans (hj i) hterm
  have hhalf : D.lam ⟨0, hn⟩ / 2 ≤ lpNorm 2 (A *ᵥ projUnit (D.Vᵀ j)) ^ 2 := by
    have h0 := hall ⟨0, hn⟩
    rw [dotProduct_projUnit] at h0
    have hsq : 1 / 2 ≤ lpNorm 2 (posPart (D.Vᵀ ⟨0, hn⟩)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)
        (D.posPart_ge_inv_sqrt_two ⟨0, hn⟩) 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at this
    nlinarith [D.lam_nonneg ⟨0, hn⟩]
  have hle_f1 : lpNorm 2 (A *ᵥ projUnit (D.Vᵀ j)) ≤ firstOrderApprox hn A D.V :=
    Finset.le_sup' (fun i ↦ lpNorm 2 (A *ᵥ projUnit (D.Vᵀ i))) (Finset.mem_univ j)
  exact ⟨hall, hhalf, hle_f1⟩

/-- **Counterexample to the literal unsquared score** `j ∈ argmax_i λᵢ ⟨vᵢ, uᵢ⟩` (`main.tex:1423`,
Algorithm `app:alg:Ax:EH` line 2): for `v₀ = (1/√2, -1/√2, 0)`, `v₁ = (0, 0, 1)`,
`v₂ = (1/√2, 1/√2, 0)` and `λ = (10, 7, 0)`, `j = 0` uniquely maximizes `λᵢ ⟨vᵢ, uᵢ⟩`, yet
`‖A u₀‖₂² = 5 < 7 = λ₁ σ₁²`. -/
theorem firstOrder_literal_score_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (D : OrientedSpectralDecomp A) (j : Fin 3),
      (∀ i : Fin 3, i ≠ j →
        D.lam i * (D.Vᵀ i ⬝ᵥ projUnit (D.Vᵀ i)) <
          D.lam j * (D.Vᵀ j ⬝ᵥ projUnit (D.Vᵀ j))) ∧
      ∃ i : Fin 3,
        lpNorm 2 (A *ᵥ projUnit (D.Vᵀ j)) ^ 2 <
          D.lam i * (D.Vᵀ i ⬝ᵥ projUnit (D.Vᵀ i)) ^ 2 := by
  let s : ℝ := 1 / Real.sqrt 2
  have hs_pos : 0 < s := by positivity
  have hs_sq : s * s = 1 / 2 := by
    dsimp only [s]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    !![s, 0, s; -s, 0, s; 0, 1, 0]
  let lam : Fin 3 → ℝ := ![10, 7, 0]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![Real.sqrt 10, Real.sqrt 7, 0]
  let A : Matrix (Fin 3) (Fin 3) ℝ := M * Vᵀ
  have horth_l : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith [hs_sq]
  have horth_r : V * Vᵀ = 1 := mul_eq_one_comm.mp horth_l
  have hspec : Aᵀ * A = V * Matrix.diagonal lam * Vᵀ := by
    have hdiag : Mᵀ * M = Matrix.diagonal lam := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, lam, Matrix.mul_apply, Fin.sum_univ_three]
    calc Aᵀ * A = (V * Mᵀ) * (M * Vᵀ) := by
          simp [A, Matrix.transpose_mul]
      _ = V * (Mᵀ * M) * Vᵀ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ]
      _ = V * Matrix.diagonal lam * Vᵀ := by rw [hdiag]
  have hpos0 : lpNorm 2 (posPart (Vᵀ 0)) = s := by
    rw [lpNorm_two_eq_sqrt, Fin.sum_univ_three]
    have h1 : max s 0 = s := max_eq_left hs_pos.le
    have h2 : max (-s) 0 = 0 := max_eq_right (by linarith)
    simp [V, h1, h2, Real.sqrt_sq hs_pos.le]
  have hneg0 : lpNorm 2 (negPart (Vᵀ 0)) = s := by
    rw [lpNorm_two_eq_sqrt, Fin.sum_univ_three]
    have h1 : max (-s) 0 = 0 := max_eq_right (by linarith)
    have h2 : max s 0 = s := max_eq_left hs_pos.le
    simp [V, h1, h2, Real.sqrt_sq hs_pos.le]
  have hpos1 : lpNorm 2 (posPart (Vᵀ 1)) = 1 := by
    rw [lpNorm_two_eq_sqrt, Fin.sum_univ_three]; simp [V]
  have hneg1 : lpNorm 2 (negPart (Vᵀ 1)) = 0 := by
    rw [lpNorm_two_eq_sqrt, Fin.sum_univ_three]; simp [V]
  have hpos2 : lpNorm 2 (posPart (Vᵀ 2)) = 1 := by
    rw [lpNorm_two_eq_sqrt, Fin.sum_univ_three]
    have h1 : max s 0 = s := max_eq_left hs_pos.le
    simp [V, h1, show s ^ 2 + s ^ 2 = 1 by nlinarith [hs_sq]]
  have hneg2 : lpNorm 2 (negPart (Vᵀ 2)) = 0 := by
    rw [lpNorm_two_eq_sqrt, Fin.sum_univ_three]
    have h1 : max (-s) 0 = 0 := max_eq_right (by linarith)
    simp [V, h1]
  let D : OrientedSpectralDecomp A := {
    V := V
    lam := lam
    orth_left := horth_l
    orth_right := horth_r
    spectral := hspec
    lam_antitone := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢; norm_num
    lam_nonneg := fun i ↦ by fin_cases i <;> simp [lam]
    oriented := fun i ↦ by
      fin_cases i
      · change lpNorm 2 (negPart (Vᵀ 0)) ≤ lpNorm 2 (posPart (Vᵀ 0)); linarith
      · change lpNorm 2 (negPart (Vᵀ 1)) ≤ lpNorm 2 (posPart (Vᵀ 1)); linarith
      · change lpNorm 2 (negPart (Vᵀ 2)) ≤ lpNorm 2 (posPart (Vᵀ 2)); linarith
  }
  refine ⟨A, D, 0, ?_, 1, ?_⟩
  · intro i hi
    rw [dotProduct_projUnit, dotProduct_projUnit]
    fin_cases i
    · exact absurd rfl hi
    · change 7 * lpNorm 2 (posPart (Vᵀ 1)) < 10 * lpNorm 2 (posPart (Vᵀ 0))
      rw [hpos1, hpos0]
      nlinarith [hs_sq, hs_pos]
    · change 0 * lpNorm 2 (posPart (Vᵀ 2)) < 10 * lpNorm 2 (posPart (Vᵀ 0))
      rw [hpos0, zero_mul]
      exact mul_pos (by norm_num) hs_pos
  · rw [D.mulVec_norm_sq, dotProduct_projUnit]
    have hu0 : projUnit (Vᵀ 0) = ![1, 0, 0] := by
      ext r; rw [projUnit_apply, hpos0]
      fin_cases r
      · simp only [posPart_apply, Matrix.transpose_apply]
        have hv00 : V 0 0 = s := by simp [V]
        change s⁻¹ * max (V 0 0) 0 = 1
        rw [hv00, max_eq_left hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
      · simp only [posPart_apply, Matrix.transpose_apply]
        have hv10 : V 1 0 = -s := by simp [V]
        change s⁻¹ * max (V 1 0) 0 = 0
        rw [hv10, max_eq_right (by linarith), mul_zero]
      · simp only [posPart_apply, Matrix.transpose_apply]
        have hv20 : V 2 0 = 0 := by simp [V]
        change s⁻¹ * max (V 2 0) 0 = 0
        rw [hv20, max_self, mul_zero]
    have hval : ∑ k : Fin 3, D.lam k * (D.Vᵀ k ⬝ᵥ projUnit (D.Vᵀ 0)) ^ 2 = 5 := by
      rw [hu0, Fin.sum_univ_three]
      change 10 * (Vᵀ 0 ⬝ᵥ ![1, 0, 0]) ^ 2 + 7 * (Vᵀ 1 ⬝ᵥ ![1, 0, 0]) ^ 2 +
        0 * (Vᵀ 2 ⬝ᵥ ![1, 0, 0]) ^ 2 = 5
      simp [dotProduct, Fin.sum_univ_three, V]
      nlinarith [hs_sq]
    rw [hval]
    change 5 < 7 * lpNorm 2 (posPart (Vᵀ 1)) ^ 2
    rw [hpos1]; norm_num

end

end Papers.arxiv_2502_09432
