module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Pang, Jun Wang, "A new iterated
   Tikhonov regularization method for Fredholm integral equation of first kind",
   arXiv:2504.00209, https://arxiv.org/abs/2504.00209. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.LandweberRegularization
public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Systems and Filter-Based Regularization Methods

Singular systems $(\mu_j, x_j, y_j)$ for compact linear operators $K : X \to Y$ between real
Hilbert spaces and filter-based regularization families
$$R_\alpha y = \sum_{j=0}^{\infty} \frac{q(\alpha, \mu_j)}{\mu_j} \langle y_j, y \rangle x_j$$
satisfying the filter conditions (A1)–(A3) of Section 2.2 of Pang & Wang (`arXiv:2504.00209`).

## Main declarations

- Orthonormal synthesis & Bessel/Parseval API:
  `orthonormal_summable_inner_sq`, `orthonormal_tsum_inner_sq_le`,
  `orthonormal_hasSum_smul_of_summable_sq`, `orthonormal_norm_sq_tsum_smul`,
  `orthonormal_inner_tsum_smul`.
- Singular system structure & operator identities:
  `SingularSystem`, `SingularSystem.opNorm_eq_sv_zero`, `SingularSystem.opNorm_gramOp_eq`,
  `SingularSystem.hasSum_apply`, `SingularSystem.hasSum_adjoint_apply`,
  `SingularSystem.hasSum_gramOp_apply`, `SingularSystem.hasSum_proj_ker_orthogonal`,
  `SingularSystem.hasSum_proj_closure_range`, `SingularSystem.picard_solution_hasSum`.
- Filter functions & regularization operators:
  `IsFilterFunction`, `filterBound`, `filterOp`, `filterOp_apply`,
  `filterOp_apply_leftVec`, `inner_rightVec_filterOp`, `opNorm_filterOp_le`,
  `opNorm_filterOp_eq`, `sub_filterOp_noisy_eq`.
- Classical filter verifications & infinite-dimensional witness:
  `tikhonovFilter`, `isFilterFunction_tikhonovFilter`,
  `landweberFilter`, `isFilterFunction_landweberFilter`,
  `l2InvSuccOp`, `l2InvSuccSingularSystem`.

## Source correspondence

From `manuscript.tex` (`arXiv:2504.00209`, Section 2.2):
- `\label{eq:picard solution}`: `SingularSystem.picard_solution_hasSum`.
- `\label{eq:Tik filter}`: `tikhonovFilter`, `isFilterFunction_tikhonovFilter`.
- `\label{eq:Lan filter}`: `landweberFilter`, `isFilterFunction_landweberFilter`.
- `\label{eq:A1,eq:A2,eq:A3}`: `IsFilterFunction`, `filterOp`, `opNorm_filterOp_eq`.

## Formalization notes

- In `manuscript.tex` line 163, the singular system tuple is printed as $(\mu_j, x_i, y_j)$ (a
  typographical index slip for $(\mu_j, x_j, y_j)$), and the filter domain $q(\alpha, \mu)$ is
  parametrized by $\alpha > 0$ and $\mu \in (0, \mu_0]$.
-/

@[expose] public section

open Filter Topology
open scoped Interval InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2504_00209

/-! ### Orthonormal Bessel and Parseval Toolkit -/

section OrthonormalTools

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bessel's inequality on finite subsets for an orthonormal sequence `v : ℕ → H`. -/
theorem orthonormal_sum_inner_sq_le {v : ℕ → H} (hv : Orthonormal ℝ v) (x : H) (s : Finset ℕ) :
    ∑ j ∈ s, ⟪v j, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p : H := ∑ j ∈ s, ⟪v j, x⟫_ℝ • v j
  have horth : ⟪p, x - p⟫_ℝ = 0 := by
    simp only [p, sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hinner : ⟪v i, x - ∑ j ∈ s, ⟪v j, x⟫_ℝ • v j⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_sum]
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [inner_smul_right, hv.2 hji.symm, mul_zero])
        (fun hni ↦ absurd hi hni)]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hv.1 i, one_pow, mul_one, sub_self]
    rw [hinner, mul_zero]
  have hp_norm : ‖p‖ ^ 2 = ∑ j ∈ s, ⟪v j, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [p, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [hv.2 hji, mul_zero])
      (fun hni ↦ absurd hi hni)]
    rw [real_inner_self_eq_norm_sq, hv.1 i, one_pow]; ring
  have hpyth : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖x - p‖ ^ 2 := by
    have h1 := norm_add_sq_real p (x - p)
    have h2 : p + (x - p) = x := add_sub_cancel p x
    rw [h2, horth] at h1
    linarith
  linarith [sq_nonneg ‖x - p‖]

/-- Square-summability of Fourier coefficients `j ↦ ⟪v j, x⟫ ^ 2` for an orthonormal sequence. -/
theorem orthonormal_summable_inner_sq {v : ℕ → H} (hv : Orthonormal ℝ v) (x : H) :
    Summable fun j ↦ ⟪v j, x⟫_ℝ ^ 2 :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (orthonormal_sum_inner_sq_le hv x)

/-- Bessel's inequality `∑' j, ⟪v j, x⟫ ^ 2 ≤ ‖x‖ ^ 2` for an orthonormal sequence. -/
theorem orthonormal_tsum_inner_sq_le {v : ℕ → H} (hv : Orthonormal ℝ v) (x : H) :
    ∑' j, ⟪v j, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 :=
  (orthonormal_summable_inner_sq hv x).tsum_le_of_sum_le (orthonormal_sum_inner_sq_le hv x)

private noncomputable def orthonormalScalarIso {v : ℕ → H} (hv : Orthonormal ℝ v) (j : ℕ) :
    ℝ →ₗᵢ[ℝ] H where
  toFun c := c • v j
  map_add' a b := add_smul a b (v j)
  map_smul' a b := mul_smul a b (v j)
  norm_map' c := by simp [norm_smul, hv.1 j]

private theorem orthonormalScalarIso_orthogonal {v : ℕ → H} (hv : Orthonormal ℝ v) :
    OrthogonalFamily ℝ (fun _ : ℕ ↦ ℝ) (orthonormalScalarIso hv) := by
  intro i j hij a b
  change ⟪a • v i, b • v j⟫_ℝ = 0
  rw [inner_smul_left, inner_smul_right, hv.2 hij, mul_zero, mul_zero]

private noncomputable def lpOfSqSummable {c : ℕ → ℝ} (hc : Summable fun j ↦ c j ^ 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨c, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
    simpa [Real.rpow_two] using hc)⟩

/-- Unconditional convergence of `∑' j, c j • v j` when `v` is orthonormal in a complete Hilbert
space and `c` is square-summable. -/
theorem orthonormal_hasSum_smul_of_summable_sq [CompleteSpace H] {v : ℕ → H} (hv : Orthonormal ℝ v)
    {c : ℕ → ℝ} (hc : Summable fun j ↦ c j ^ 2) :
    HasSum (fun j ↦ c j • v j) (∑' j, c j • v j) :=
  ((orthonormalScalarIso_orthogonal hv).summable_of_lp (lpOfSqSummable hc)).hasSum

/-- Parseval's identity `‖∑' j, c j • v j‖ ^ 2 = ∑' j, c j ^ 2` for an orthonormal sequence. -/
theorem orthonormal_norm_sq_tsum_smul [CompleteSpace H] {v : ℕ → H} (hv : Orthonormal ℝ v)
    {c : ℕ → ℝ} (hc : Summable fun j ↦ c j ^ 2) :
    ‖∑' j, c j • v j‖ ^ 2 = ∑' j, c j ^ 2 := by
  let f : lp (fun _ : ℕ ↦ ℝ) 2 := lpOfSqSummable hc
  have hnorm : ‖(orthonormalScalarIso_orthogonal hv).linearIsometry f‖ = ‖f‖ :=
    LinearIsometry.norm_map _ f
  have h1 : ‖∑' j, c j • v j‖ ^ 2 = ‖f‖ ^ 2 := by
    change ‖(orthonormalScalarIso_orthogonal hv).linearIsometry f‖ ^ 2 = ‖f‖ ^ 2
    rw [hnorm]
  have h2 : ‖f‖ ^ 2 = ∑' j, c j ^ 2 := by
    have hp := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    have hp2 : HasSum (fun j ↦ c j ^ 2) (‖f‖ ^ 2) := by
      simpa [f, lpOfSqSummable, Real.rpow_two] using hp
    exact hp2.tsum_eq.symm
  exact h1.trans h2

/-- Orthonormal coordinate extraction `⟪v k, ∑' j, c j • v j⟫ = c k`. -/
theorem orthonormal_inner_tsum_smul [CompleteSpace H] {v : ℕ → H} (hv : Orthonormal ℝ v)
    {c : ℕ → ℝ} (hc : Summable fun j ↦ c j ^ 2) (k : ℕ) :
    ⟪v k, ∑' j, c j • v j⟫_ℝ = c k := by
  let φ : H →L[ℝ] ℝ := innerSL ℝ (v k)
  have hhas : HasSum (fun j ↦ φ (c j • v j)) (φ (∑' j, c j • v j)) :=
    (orthonormal_hasSum_smul_of_summable_sq hv hc).map φ φ.continuous
  have hsingle : HasSum (fun j ↦ φ (c j • v j)) (φ (c k • v k)) := by
    refine hasSum_single k fun j hjk ↦ ?_
    change ⟪v k, c j • v j⟫_ℝ = 0
    rw [inner_smul_right, hv.2 hjk.symm, mul_zero]
  have heq : ⟪v k, ∑' j, c j • v j⟫_ℝ = ⟪v k, c k • v k⟫_ℝ := hhas.unique hsingle
  rw [heq, inner_smul_right, real_inner_self_eq_norm_sq, hv.1 k, one_pow, mul_one]

end OrthonormalTools

/-! ### Singular System of a Compact Linear Operator -/

section SingularSystemSection

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- A singular system `(μ_j, x_j, y_j)_{j ∈ ℕ}` for a compact linear operator `K : X →L[ℝ] Y`
with infinite-dimensional range: strictly positive antitone singular values `sv j → 0`,
orthonormal right singular vectors `rightVec j : X` spanning `(ker K)ᗮ`, and orthonormal left
singular vectors `leftVec j : Y` spanning `(ker K*)ᗮ = closure (range K)`. -/
structure SingularSystem (K : X →L[ℝ] Y) where
  /-- Singular values `μ_j > 0`, indexed from `0` so `sv 0 = ‖K‖`. -/
  sv : ℕ → ℝ
  /-- Orthonormal right singular vectors `x_j ∈ X`. -/
  rightVec : ℕ → X
  /-- Orthonormal left singular vectors `y_j ∈ Y`. -/
  leftVec : ℕ → Y
  /-- Strict positivity of every singular value. -/
  sv_pos : ∀ j, 0 < sv j
  /-- Non-increasing ordering `sv 0 ≥ sv 1 ≥ ...`. -/
  sv_antitone : Antitone sv
  /-- Decay `sv j → 0` as `j → ∞`. -/
  sv_tendsto_zero : Tendsto sv atTop (𝓝 0)
  /-- Orthonormality of right singular vectors in `X`. -/
  orthonormal_right : Orthonormal ℝ rightVec
  /-- Orthonormality of left singular vectors in `Y`. -/
  orthonormal_left : Orthonormal ℝ leftVec
  /-- Forward singular value relation `K x_j = μ_j • y_j`. -/
  apply_right : ∀ j, K (rightVec j) = sv j • leftVec j
  /-- Adjoint singular value relation `K* y_j = μ_j • x_j`. -/
  adjoint_apply_left : ∀ j, K.adjoint (leftVec j) = sv j • rightVec j
  /-- Completeness of `{x_j}` in `(ker K)ᗮ`. -/
  ker_of_inner_right_eq_zero : ∀ x : X, (∀ j, ⟪rightVec j, x⟫_ℝ = 0) → K x = 0
  /-- Completeness of `{y_j}` in `(ker K*)ᗮ`. -/
  ker_adjoint_of_inner_left_eq_zero : ∀ y : Y, (∀ j, ⟪leftVec j, y⟫_ℝ = 0) → K.adjoint y = 0

namespace SingularSystem

variable {K : X →L[ℝ] Y} (S : SingularSystem K)

/-- Every singular value satisfies `sv j ≤ sv 0`. -/
theorem sv_le_zero (j : ℕ) : S.sv j ≤ S.sv 0 :=
  S.sv_antitone (Nat.zero_le j)

/-- Singular value expansion of `K x`: `K x = ∑' j, (μ_j * ⟪x_j, x⟫) • y_j`. -/
theorem hasSum_apply (x : X) :
    HasSum (fun j ↦ (S.sv j * ⟪S.rightVec j, x⟫_ℝ) • S.leftVec j) (K x) := by
  have hsq : Summable fun j ↦ (S.sv j * ⟪S.rightVec j, x⟫_ℝ) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      ((orthonormal_summable_inner_sq S.orthonormal_right x).mul_left (S.sv 0 ^ 2))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (S.sv_pos j).le (S.sv_le_zero j) 2) (sq_nonneg _)
  let w : Y := ∑' j, (S.sv j * ⟪S.rightVec j, x⟫_ℝ) • S.leftVec j
  have hw : HasSum (fun j ↦ (S.sv j * ⟪S.rightVec j, x⟫_ℝ) • S.leftVec j) w :=
    orthonormal_hasSum_smul_of_summable_sq S.orthonormal_left hsq
  have hadj : K.adjoint (K x - w) = 0 := by
    apply S.ker_adjoint_of_inner_left_eq_zero
    intro k
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, S.adjoint_apply_left,
      inner_smul_left, RCLike.conj_to_real,
      orthonormal_inner_tsum_smul S.orthonormal_left hsq k, sub_self]
  have hw_orth : ⟪w, K x - w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    let φ : Y →L[ℝ] ℝ := innerSL ℝ (K x - w)
    have h0 : HasSum (fun j ↦ φ ((S.sv j * ⟪S.rightVec j, x⟫_ℝ) • S.leftVec j)) (φ w) :=
      hw.map φ φ.continuous
    have hzero : ∀ j, φ ((S.sv j * ⟪S.rightVec j, x⟫_ℝ) • S.leftVec j) = 0 := by
      intro j
      change ⟪K x - w, (S.sv j * ⟪S.rightVec j, x⟫_ℝ) • S.leftVec j⟫_ℝ = 0
      rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
        ← ContinuousLinearMap.adjoint_inner_left, S.adjoint_apply_left, inner_smul_left,
        RCLike.conj_to_real, orthonormal_inner_tsum_smul S.orthonormal_left hsq j, sub_self,
        mul_zero]
    simp only [hzero] at h0
    exact h0.unique hasSum_zero
  have hKx_orth : ⟪K x, K x - w⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_zero_right]
  have hinner : ⟪K x - w, K x - w⟫_ℝ = 0 := by
    rw [inner_sub_left, hKx_orth, hw_orth, sub_zero]
  have hsub : K x - w = 0 := inner_self_eq_zero.mp hinner
  rwa [sub_eq_zero.mp hsub]

/-- Singular value expansion of `K.adjoint y`: `K* y = ∑' j, (μ_j * ⟪y_j, y⟫) • x_j`. -/
theorem hasSum_adjoint_apply (y : Y) :
    HasSum (fun j ↦ (S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j) (K.adjoint y) := by
  have hsq : Summable fun j ↦ (S.sv j * ⟪S.leftVec j, y⟫_ℝ) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      ((orthonormal_summable_inner_sq S.orthonormal_left y).mul_left (S.sv 0 ^ 2))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (S.sv_pos j).le (S.sv_le_zero j) 2) (sq_nonneg _)
  let w : X := ∑' j, (S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j
  have hw : HasSum (fun j ↦ (S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j) w :=
    orthonormal_hasSum_smul_of_summable_sq S.orthonormal_right hsq
  have hK : K (K.adjoint y - w) = 0 := by
    apply S.ker_of_inner_right_eq_zero
    intro k
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, S.apply_right,
      inner_smul_left, RCLike.conj_to_real,
      orthonormal_inner_tsum_smul S.orthonormal_right hsq k, sub_self]
  have hw_orth : ⟪w, K.adjoint y - w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    let φ : X →L[ℝ] ℝ := innerSL ℝ (K.adjoint y - w)
    have h0 : HasSum (fun j ↦ φ ((S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j)) (φ w) :=
      hw.map φ φ.continuous
    have hzero : ∀ j, φ ((S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j) = 0 := by
      intro j
      change ⟪K.adjoint y - w, (S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j⟫_ℝ = 0
      rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
        ContinuousLinearMap.adjoint_inner_right, S.apply_right, inner_smul_left,
        RCLike.conj_to_real, orthonormal_inner_tsum_smul S.orthonormal_right hsq j, sub_self,
        mul_zero]
    simp only [hzero] at h0
    exact h0.unique hasSum_zero
  have hadj_orth : ⟪K.adjoint y, K.adjoint y - w⟫_ℝ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hK, inner_zero_right]
  have hinner : ⟪K.adjoint y - w, K.adjoint y - w⟫_ℝ = 0 := by
    rw [inner_sub_left, hadj_orth, hw_orth, sub_zero]
  have hsub : K.adjoint y - w = 0 := inner_self_eq_zero.mp hinner
  rwa [sub_eq_zero.mp hsub]

/-- Relation between left and right singular coefficients: `⟪y_j, K x⟫ = μ_j * ⟪x_j, x⟫`. -/
@[simp]
theorem inner_leftVec_apply (j : ℕ) (x : X) :
    ⟪S.leftVec j, K x⟫_ℝ = S.sv j * ⟪S.rightVec j, x⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, S.adjoint_apply_left, inner_smul_left,
    RCLike.conj_to_real]

/-- Relation between right and left singular coefficients: `⟪x_j, K* y⟫ = μ_j * ⟪y_j, y⟫`. -/
@[simp]
theorem inner_rightVec_adjoint_apply (j : ℕ) (y : Y) :
    ⟪S.rightVec j, K.adjoint y⟫_ℝ = S.sv j * ⟪S.leftVec j, y⟫_ℝ := by
  rw [ContinuousLinearMap.adjoint_inner_right, S.apply_right, inner_smul_left,
    RCLike.conj_to_real]

/-- The operator norm `‖K‖` equals the leading singular value `S.sv 0`. -/
theorem opNorm_eq_sv_zero : ‖K‖ = S.sv 0 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (S.sv_pos 0).le fun x ↦ ?_
    have hsq : Summable fun j ↦ (S.sv j * ⟪S.rightVec j, x⟫_ℝ) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
        ((orthonormal_summable_inner_sq S.orthonormal_right x).mul_left (S.sv 0 ^ 2))
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (S.sv_pos j).le (S.sv_le_zero j) 2) (sq_nonneg _)
    have hnorm_sq : ‖K x‖ ^ 2 ≤ (S.sv 0 * ‖x‖) ^ 2 := by
      rw [← (S.hasSum_apply x).tsum_eq,
        orthonormal_norm_sq_tsum_smul S.orthonormal_left hsq, mul_pow]
      calc ∑' j, (S.sv j * ⟪S.rightVec j, x⟫_ℝ) ^ 2
          ≤ ∑' j, S.sv 0 ^ 2 * ⟪S.rightVec j, x⟫_ℝ ^ 2 := by
            refine hsq.tsum_le_tsum (fun j ↦ ?_)
              ((orthonormal_summable_inner_sq S.orthonormal_right x).mul_left _)
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (S.sv_pos j).le (S.sv_le_zero j) 2) (sq_nonneg _)
        _ = S.sv 0 ^ 2 * ∑' j, ⟪S.rightVec j, x⟫_ℝ ^ 2 := tsum_mul_left
        _ ≤ S.sv 0 ^ 2 * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (orthonormal_tsum_inner_sq_le S.orthonormal_right x)
              (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (S.sv_pos 0).le (norm_nonneg x))).mp hnorm_sq
  · have h0 := K.le_opNorm (S.rightVec 0)
    rw [S.apply_right, norm_smul, S.orthonormal_left.1 0, S.orthonormal_right.1 0,
      mul_one, mul_one, Real.norm_of_nonneg (S.sv_pos 0).le] at h0
    exact h0

/-- The Gram operator norm `‖K^* K‖` equals `(S.sv 0) ^ 2`. -/
theorem opNorm_gramOp_eq : ‖K.gramOp‖ = S.sv 0 ^ 2 := by
  rw [K.opNorm_gramOp, S.opNorm_eq_sv_zero]

/-- Spectral expansion of `K^* K`: `(K^* K) x = ∑' j, (μ_j ^ 2 * ⟪x_j, x⟫) • x_j`. -/
theorem hasSum_gramOp_apply (x : X) :
    HasSum (fun j ↦ (S.sv j ^ 2 * ⟪S.rightVec j, x⟫_ℝ) • S.rightVec j) (K.gramOp x) := by
  refine (S.hasSum_adjoint_apply (K x)).congr_fun fun j ↦ ?_
  rw [S.inner_leftVec_apply, ← mul_assoc, sq]

/-- Orthogonal projection onto `(ker K)ᗮ` expands along `{x_j}`. -/
theorem hasSum_proj_ker_orthogonal (x : X) :
    HasSum (fun j ↦ ⟪S.rightVec j, x⟫_ℝ • S.rightVec j)
      ((LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x) := by
  let U : Submodule ℝ X := (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ
  let p : X := ∑' j, ⟪S.rightVec j, x⟫_ℝ • S.rightVec j
  have hp_has : HasSum (fun j ↦ ⟪S.rightVec j, x⟫_ℝ • S.rightVec j) p :=
    orthonormal_hasSum_smul_of_summable_sq S.orthonormal_right
      (orthonormal_summable_inner_sq S.orthonormal_right x)
  have hp_mem : p ∈ U := by
    have hmem_cl : p ∈ (LinearMap.range (K.adjoint : Y →ₗ[ℝ] X)).topologicalClosure := by
      refine mem_closure_of_tendsto hp_has (Eventually.of_forall fun s ↦ ?_)
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hmem : S.rightVec j ∈ LinearMap.range (K.adjoint : Y →ₗ[ℝ] X) := by
        refine ⟨(S.sv j)⁻¹ • S.leftVec j, ?_⟩
        change K.adjoint ((S.sv j)⁻¹ • S.leftVec j) = S.rightVec j
        rw [map_smul, S.adjoint_apply_left, smul_smul, inv_mul_cancel₀ (S.sv_pos j).ne', one_smul]
      exact Submodule.smul_mem _ _ hmem
    have horth_eq : U = (LinearMap.range (K.adjoint : Y →ₗ[ℝ] X)).topologicalClosure :=
      K.orthogonal_ker
    rwa [horth_eq]
  have hsub_orth : x - p ∈ Uᗮ := by
    have hsub_ker : x - p ∈ LinearMap.ker (K : X →ₗ[ℝ] Y) := by
      rw [LinearMap.mem_ker]
      apply S.ker_of_inner_right_eq_zero
      intro k
      rw [inner_sub_right, orthonormal_inner_tsum_smul S.orthonormal_right
        (orthonormal_summable_inner_sq S.orthonormal_right x) k, sub_self]
    rw [Submodule.mem_orthogonal]
    intro u hu
    exact Submodule.inner_left_of_mem_orthogonal hsub_ker hu
  have hproj_eq : U.starProjection x = p := by
    have hdecomp : x = p + (x - p) := (add_sub_cancel p x).symm
    have h0 : U.starProjection (x - p) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact hsub_orth
    rw [hdecomp, map_add, Submodule.starProjection_eq_self_iff.mpr hp_mem, h0, add_zero]
  rwa [hproj_eq]

/-- Squared norm of the projection onto `(ker K)ᗮ`: `‖P_{(ker K)ᗮ} x‖ ^ 2 = ∑' j, ⟪x_j, x⟫ ^ 2`. -/
theorem norm_sq_proj_ker_orthogonal (x : X) :
    ‖(LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x‖ ^ 2 = ∑' j, ⟪S.rightVec j, x⟫_ℝ ^ 2 := by
  rw [← (S.hasSum_proj_ker_orthogonal x).tsum_eq]
  exact orthonormal_norm_sq_tsum_smul S.orthonormal_right
    (orthonormal_summable_inner_sq S.orthonormal_right x)

/-- Orthogonal projection onto `closure (range K)` expands along `{y_j}`. -/
theorem hasSum_proj_closure_range (y : Y) :
    HasSum (fun j ↦ ⟪S.leftVec j, y⟫_ℝ • S.leftVec j)
      ((LinearMap.range (K : X →ₗ[ℝ] Y)).topologicalClosure.starProjection y) := by
  let V : Submodule ℝ Y := (LinearMap.range (K : X →ₗ[ℝ] Y)).topologicalClosure
  let p : Y := ∑' j, ⟪S.leftVec j, y⟫_ℝ • S.leftVec j
  have hp_has : HasSum (fun j ↦ ⟪S.leftVec j, y⟫_ℝ • S.leftVec j) p :=
    orthonormal_hasSum_smul_of_summable_sq S.orthonormal_left
      (orthonormal_summable_inner_sq S.orthonormal_left y)
  have hp_mem : p ∈ V := by
    refine mem_closure_of_tendsto hp_has (Eventually.of_forall fun s ↦ ?_)
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hmem : S.leftVec j ∈ LinearMap.range (K : X →ₗ[ℝ] Y) := by
      refine ⟨(S.sv j)⁻¹ • S.rightVec j, ?_⟩
      change K ((S.sv j)⁻¹ • S.rightVec j) = S.leftVec j
      rw [map_smul, S.apply_right, smul_smul, inv_mul_cancel₀ (S.sv_pos j).ne', one_smul]
    exact Submodule.smul_mem _ _ hmem
  have hsub_orth : y - p ∈ Vᗮ := by
    have hker : y - p ∈ LinearMap.ker (K.adjoint : Y →ₗ[ℝ] X) := by
      rw [LinearMap.mem_ker]
      apply S.ker_adjoint_of_inner_left_eq_zero
      intro k
      rw [inner_sub_right, orthonormal_inner_tsum_smul S.orthonormal_left
        (orthonormal_summable_inner_sq S.orthonormal_left y) k, sub_self]
    have horth_eq : (LinearMap.ker (K.adjoint : Y →ₗ[ℝ] X))ᗮ =
        (LinearMap.range (K.adjoint.adjoint : X →ₗ[ℝ] Y)).topologicalClosure :=
      K.adjoint.orthogonal_ker
    have hadj_adj : (K.adjoint.adjoint : X →ₗ[ℝ] Y) = (K : X →ₗ[ℝ] Y) := by
      ext z; simp
    rw [hadj_adj] at horth_eq
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv' : v ∈ (LinearMap.ker (K.adjoint : Y →ₗ[ℝ] X))ᗮ := by
      change v ∈ V at hv; rwa [horth_eq]
    exact Submodule.inner_left_of_mem_orthogonal hker hv'
  have hproj_eq : V.starProjection y = p := by
    have hdecomp : y = p + (y - p) := (add_sub_cancel p y).symm
    have h0 : V.starProjection (y - p) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact hsub_orth
    rw [hdecomp, map_add, Submodule.starProjection_eq_self_iff.mpr hp_mem, h0, add_zero]
  rwa [hproj_eq]

/-- Picard series representation (`\label{eq:picard solution}`): if `x ∈ (ker K)ᗮ` and `K x = y`,
then `x = ∑' j, (1 / μ_j) * ⟪y_j, y⟫ • x_j`. -/
theorem picard_solution_hasSum {x : X} (hx : x ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ) :
    HasSum (fun j ↦ ((S.sv j)⁻¹ * ⟪S.leftVec j, K x⟫_ℝ) • S.rightVec j) x := by
  have hproj := S.hasSum_proj_ker_orthogonal x
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at hproj
  refine hproj.congr_fun fun j ↦ ?_
  rw [S.inner_leftVec_apply, inv_mul_cancel_left₀ (S.sv_pos j).ne']

end SingularSystem

end SingularSystemSection

/-! ### Regularizing Filter Functions and Filter-Based Regularization Operators -/

section FilterRegularization

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Filter function conditions (`\label{eq:A1,eq:A2,eq:A3}`) for `q : ℝ → ℝ → ℝ` along singular
values `μ : ℕ → ℝ`:
1. For every `α > 0`, `j ↦ |q α (μ j) / μ j|` is bounded above (`eq:A1`).
2. `|q α (μ j)| ≤ c` uniformly in `α > 0` and `j : ℕ` (`eq:A2`).
3. `q α (μ j) → 1` as `α → 0⁺` for every `j : ℕ` (`eq:A3`). -/
structure IsFilterFunction (q : ℝ → ℝ → ℝ) (μ : ℕ → ℝ) : Prop where
  /-- Condition (A1): `sup_j |q(α, μ_j) / μ_j| < ∞` for each `α > 0`. -/
  ratio_bddAbove : ∀ {α : ℝ}, 0 < α → BddAbove (Set.range fun j ↦ |q α (μ j) / μ j|)
  /-- Condition (A2): uniform boundedness `|q(α, μ_j)| ≤ c` independent of `α, j`. -/
  uniform_bdd : ∃ c : ℝ, 0 ≤ c ∧ ∀ {α : ℝ}, 0 < α → ∀ j, |q α (μ j)| ≤ c
  /-- Condition (A3): pointwise convergence `q(α, μ_j) → 1` as `α → 0⁺`. -/
  tendsto_one : ∀ j, Tendsto (fun α ↦ q α (μ j)) (𝓝[>] 0) (𝓝 1)

/-- The filter constant `c(α) = sup_j |q(α, μ_j) / μ_j|` from (`\label{eq:A1}`). -/
noncomputable def filterBound (q : ℝ → ℝ → ℝ) (μ : ℕ → ℝ) (α : ℝ) : ℝ :=
  ⨆ j, |q α (μ j) / μ j|

theorem filterBound_def (q : ℝ → ℝ → ℝ) (μ : ℕ → ℝ) (α : ℝ) :
    filterBound q μ α = ⨆ j, |q α (μ j) / μ j| := rfl

theorem abs_div_le_filterBound {q : ℝ → ℝ → ℝ} {μ : ℕ → ℝ} (hq : IsFilterFunction q μ)
    {α : ℝ} (hα : 0 < α) (j : ℕ) :
    |q α (μ j) / μ j| ≤ filterBound q μ α :=
  le_ciSup (hq.ratio_bddAbove hα) j

theorem filterBound_nonneg (q : ℝ → ℝ → ℝ) (μ : ℕ → ℝ) (α : ℝ) :
    0 ≤ filterBound q μ α :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

private lemma summable_filterOp_coeff_sq {K : X →L[ℝ] Y} (S : SingularSystem K)
    {q : ℝ → ℝ → ℝ} (hq : IsFilterFunction q S.sv) {α : ℝ} (hα : 0 < α) (y : Y) :
    Summable fun j ↦ (q α (S.sv j) / S.sv j * ⟪S.leftVec j, y⟫_ℝ) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    ((orthonormal_summable_inner_sq S.orthonormal_left y).mul_left (filterBound q S.sv α ^ 2))
  rw [mul_pow, ← sq_abs (q α (S.sv j) / S.sv j)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_div_le_filterBound hq hα j) 2) (sq_nonneg _)

/-- Bounded linear filter-based regularization operator
`R_α y = ∑' j, (q(α, μ_j) / μ_j * ⟪y_j, y⟫) • x_j` for `α > 0`. -/
noncomputable def filterOp {K : X →L[ℝ] Y} (S : SingularSystem K) (q : ℝ → ℝ → ℝ)
    (hq : IsFilterFunction q S.sv) {α : ℝ} (hα : 0 < α) : Y →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∑' j, (q α (S.sv j) / S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j
      map_add' := fun y₁ y₂ ↦ by
        have h1 := orthonormal_hasSum_smul_of_summable_sq S.orthonormal_right
          (summable_filterOp_coeff_sq S hq hα y₁)
        have h2 := orthonormal_hasSum_smul_of_summable_sq S.orthonormal_right
          (summable_filterOp_coeff_sq S hq hα y₂)
        rw [← (h1.add h2).tsum_eq]
        refine tsum_congr fun j ↦ ?_
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun r y ↦ by
        have h1 := orthonormal_hasSum_smul_of_summable_sq S.orthonormal_right
          (summable_filterOp_coeff_sq S hq hα y)
        rw [RingHom.id_apply, ← (h1.const_smul r).tsum_eq]
        refine tsum_congr fun j ↦ ?_
        rw [inner_smul_right, smul_smul]; ring_nf }
    (filterBound q S.sv α)
    (fun y ↦ by
      have hsq := summable_filterOp_coeff_sq S hq hα y
      have hnorm_sq : ‖∑' j, (q α (S.sv j) / S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j‖ ^ 2 ≤
          (filterBound q S.sv α * ‖y‖) ^ 2 := by
        rw [orthonormal_norm_sq_tsum_smul S.orthonormal_right hsq, mul_pow]
        calc ∑' j, (q α (S.sv j) / S.sv j * ⟪S.leftVec j, y⟫_ℝ) ^ 2
            ≤ ∑' j, filterBound q S.sv α ^ 2 * ⟪S.leftVec j, y⟫_ℝ ^ 2 := by
              refine hsq.tsum_le_tsum (fun j ↦ ?_)
                ((orthonormal_summable_inner_sq S.orthonormal_left y).mul_left _)
              rw [mul_pow, ← sq_abs (q α (S.sv j) / S.sv j)]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (abs_nonneg _) (abs_div_le_filterBound hq hα j) 2) (sq_nonneg _)
          _ = filterBound q S.sv α ^ 2 * ∑' j, ⟪S.leftVec j, y⟫_ℝ ^ 2 := tsum_mul_left
          _ ≤ filterBound q S.sv α ^ 2 * ‖y‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (orthonormal_tsum_inner_sq_le S.orthonormal_left y)
                (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (filterBound_nonneg q S.sv α) (norm_nonneg y))).mp hnorm_sq)

theorem filterOp_apply {K : X →L[ℝ] Y} (S : SingularSystem K) (q : ℝ → ℝ → ℝ)
    (hq : IsFilterFunction q S.sv) {α : ℝ} (hα : 0 < α) (y : Y) :
    filterOp S q hq hα y =
      ∑' j, (q α (S.sv j) / S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j := rfl

/-- Action of `R_α` on the `k`-th left singular vector: `R_α y_k = (q(α, μ_k) / μ_k) • x_k`. -/
@[simp]
theorem filterOp_apply_leftVec {K : X →L[ℝ] Y} (S : SingularSystem K) (q : ℝ → ℝ → ℝ)
    (hq : IsFilterFunction q S.sv) {α : ℝ} (hα : 0 < α) (k : ℕ) :
    filterOp S q hq hα (S.leftVec k) = (q α (S.sv k) / S.sv k) • S.rightVec k := by
  rw [filterOp_apply]
  have hsingle : HasSum (fun j ↦ (q α (S.sv j) / S.sv j * ⟪S.leftVec j, S.leftVec k⟫_ℝ) •
      S.rightVec j) ((q α (S.sv k) / S.sv k * ⟪S.leftVec k, S.leftVec k⟫_ℝ) • S.rightVec k) := by
    refine hasSum_single k fun j hjk ↦ ?_
    rw [S.orthonormal_left.2 hjk, mul_zero, zero_smul]
  rw [hsingle.tsum_eq, real_inner_self_eq_norm_sq, S.orthonormal_left.1 k, one_pow, mul_one]

/-- Right singular coordinate of `R_α y`: `⟪x_k, R_α y⟫ = (q(α, μ_k) / μ_k) * ⟪y_k, y⟫`. -/
@[simp]
theorem inner_rightVec_filterOp {K : X →L[ℝ] Y} (S : SingularSystem K) (q : ℝ → ℝ → ℝ)
    (hq : IsFilterFunction q S.sv) {α : ℝ} (hα : 0 < α) (y : Y) (k : ℕ) :
    ⟪S.rightVec k, filterOp S q hq hα y⟫_ℝ = q α (S.sv k) / S.sv k * ⟪S.leftVec k, y⟫_ℝ :=
  orthonormal_inner_tsum_smul S.orthonormal_right (summable_filterOp_coeff_sq S hq hα y) k

/-- Operator norm upper bound `‖R_α‖ ≤ c(α)`. -/
theorem opNorm_filterOp_le {K : X →L[ℝ] Y} (S : SingularSystem K) (q : ℝ → ℝ → ℝ)
    (hq : IsFilterFunction q S.sv) {α : ℝ} (hα : 0 < α) :
    ‖filterOp S q hq hα‖ ≤ filterBound q S.sv α :=
  LinearMap.mkContinuous_norm_le _ (filterBound_nonneg q S.sv α) _

/-- Exact operator norm identity `‖R_α‖ = c(α)` from (`\label{eq:A1,eq:A2,eq:A3}`). -/
theorem opNorm_filterOp_eq {K : X →L[ℝ] Y} (S : SingularSystem K) (q : ℝ → ℝ → ℝ)
    (hq : IsFilterFunction q S.sv) {α : ℝ} (hα : 0 < α) :
    ‖filterOp S q hq hα‖ = filterBound q S.sv α := by
  refine le_antisymm (opNorm_filterOp_le S q hq hα) ?_
  refine ciSup_le fun j ↦ ?_
  have h := (filterOp S q hq hα).le_opNorm (S.leftVec j)
  rw [filterOp_apply_leftVec, norm_smul, S.orthonormal_right.1 j, S.orthonormal_left.1 j,
    mul_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- Right singular coordinate of the noise-free bias `x - R_α (K x)` equals
`(1 - q(α, μ_k)) * ⟪x_k, x⟫`. -/
@[simp]
theorem inner_rightVec_sub_filterOp_apply {K : X →L[ℝ] Y} (S : SingularSystem K) (q : ℝ → ℝ → ℝ)
    (hq : IsFilterFunction q S.sv) {α : ℝ} (hα : 0 < α) (x : X) (k : ℕ) :
    ⟪S.rightVec k, x - filterOp S q hq hα (K x)⟫_ℝ =
      (1 - q α (S.sv k)) * ⟪S.rightVec k, x⟫_ℝ := by
  rw [inner_sub_right, inner_rightVec_filterOp, S.inner_leftVec_apply, ← mul_assoc,
    div_mul_cancel₀ (q α (S.sv k)) (S.sv_pos k).ne']
  ring

/-- Noise-free bias norm squared on `(ker K)ᗮ`:
`‖x - R_α (K x)‖ ^ 2 = ∑' j, ((1 - q(α, μ_j)) * ⟪x_j, x⟫) ^ 2`. -/
theorem norm_sq_sub_filterOp_apply {K : X →L[ℝ] Y} (S : SingularSystem K) (q : ℝ → ℝ → ℝ)
    (hq : IsFilterFunction q S.sv) {α : ℝ} (hα : 0 < α) {x : X}
    (hx : x ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ) :
    ‖x - filterOp S q hq hα (K x)‖ ^ 2 = ∑' j, ((1 - q α (S.sv j)) * ⟪S.rightVec j, x⟫_ℝ) ^ 2 := by
  have hproj := S.hasSum_proj_ker_orthogonal x
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at hproj
  have hR : HasSum (fun j ↦ (q α (S.sv j) * ⟪S.rightVec j, x⟫_ℝ) • S.rightVec j)
      (filterOp S q hq hα (K x)) := by
    rw [filterOp_apply]
    have hsq : Summable fun j ↦ (q α (S.sv j) * ⟪S.rightVec j, x⟫_ℝ) ^ 2 := by
      obtain ⟨c, _, hc⟩ := hq.uniform_bdd
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
        ((orthonormal_summable_inner_sq S.orthonormal_right x).mul_left (c ^ 2))
      rw [mul_pow, ← sq_abs (q α (S.sv j))]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hc hα j) 2) (sq_nonneg _)
    have htsum : (∑' j, (q α (S.sv j) * ⟪S.rightVec j, x⟫_ℝ) • S.rightVec j) =
        ∑' j, (q α (S.sv j) / S.sv j * ⟪S.leftVec j, K x⟫_ℝ) • S.rightVec j := by
      refine tsum_congr fun j ↦ ?_
      rw [S.inner_leftVec_apply, ← mul_assoc, div_mul_cancel₀ (q α (S.sv j)) (S.sv_pos j).ne']
    rw [← htsum]
    exact orthonormal_hasSum_smul_of_summable_sq S.orthonormal_right hsq
  have hdiff : HasSum (fun j ↦ ((1 - q α (S.sv j)) * ⟪S.rightVec j, x⟫_ℝ) • S.rightVec j)
      (x - filterOp S q hq hα (K x)) := by
    refine (hproj.sub hR).congr_fun fun j ↦ ?_
    rw [sub_mul, one_mul, sub_smul]
  have hsq_diff : Summable fun j ↦ ((1 - q α (S.sv j)) * ⟪S.rightVec j, x⟫_ℝ) ^ 2 := by
    obtain ⟨c, _, hc⟩ := hq.uniform_bdd
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      ((orthonormal_summable_inner_sq S.orthonormal_right x).mul_left ((1 + c) ^ 2))
    rw [mul_pow, ← sq_abs (1 - q α (S.sv j))]
    have habs : |1 - q α (S.sv j)| ≤ 1 + c := by
      calc |1 - q α (S.sv j)| ≤ |1| + |q α (S.sv j)| := abs_sub _ _
        _ ≤ 1 + c := by norm_num; exact hc hα j
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)
  rw [← hdiff.tsum_eq, orthonormal_norm_sq_tsum_smul S.orthonormal_right hsq_diff]

/-- Standard bias-plus-noise error decomposition `x - R_α y^δ = (x - R_α y) + R_α (y - y^δ)`. -/
theorem sub_filterOp_noisy_eq {K : X →L[ℝ] Y} (S : SingularSystem K) (q : ℝ → ℝ → ℝ)
    (hq : IsFilterFunction q S.sv) {α : ℝ} (hα : 0 < α) (x : X) (y yδ : Y) :
    x - filterOp S q hq hα yδ = (x - filterOp S q hq hα y) + filterOp S q hq hα (y - yδ) := by
  rw [map_sub]
  abel

end FilterRegularization

/-! ### Classical Tikhonov and Landweber Filter Verification -/

section ClassicalFilters

/-- Classical Tikhonov filter function `q(α, μ) = μ ^ 2 / (α + μ ^ 2)` (`\label{eq:Tik filter}`). -/
noncomputable def tikhonovFilter (α μ : ℝ) : ℝ :=
  μ ^ 2 / (α + μ ^ 2)

theorem tikhonovFilter_def (α μ : ℝ) : tikhonovFilter α μ = μ ^ 2 / (α + μ ^ 2) := rfl

/-- Classical Tikhonov filter satisfies `(A1)`–`(A3)` for any positive sequence `μ : ℕ → ℝ`. -/
theorem isFilterFunction_tikhonovFilter {μ : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) :
    IsFilterFunction tikhonovFilter μ where
  ratio_bddAbove {α} hα := by
    refine ⟨(2 * Real.sqrt α)⁻¹, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hj := hμ j
    have hden : 0 < α + μ j ^ 2 := by positivity
    rw [tikhonovFilter_def, abs_of_pos (div_pos (div_pos (sq_pos_of_pos hj) hden) hj),
      sq, mul_div_assoc, mul_div_cancel_left₀ _ hj.ne']
    have hamgm : 2 * Real.sqrt α * μ j ≤ α + μ j * μ j := by
      have hsq : 0 ≤ (Real.sqrt α - μ j) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      nlinarith
    have hden' : 0 < α + μ j * μ j := by positivity
    have h2rt : 0 < 2 * Real.sqrt α := by positivity
    rw [div_le_iff₀ hden', inv_mul_eq_div, le_div_iff₀ h2rt]
    linarith
  uniform_bdd := ⟨1, zero_le_one, fun {α} hα j ↦ by
    have hj := hμ j
    have hden : 0 < α + μ j ^ 2 := by positivity
    rw [tikhonovFilter_def, abs_of_pos (div_pos (sq_pos_of_pos hj) hden), div_le_one hden]
    linarith⟩
  tendsto_one j := by
    have hj := hμ j
    have hne : (0 : ℝ) + μ j ^ 2 ≠ 0 := by positivity
    have hlim : Tendsto (fun α : ℝ ↦ μ j ^ 2 / (α + μ j ^ 2)) (𝓝[>] 0)
        (𝓝 (μ j ^ 2 / ((0 : ℝ) + μ j ^ 2))) :=
      tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.add continuous_const).continuousAt) hne
    rw [zero_add, div_self (sq_pos_of_pos hj).ne'] at hlim
    simpa [tikhonovFilter_def] using hlim

/-- Landweber filter `q(α, μ) = 1 - (1 - a * μ ^ 2) ^ (1 / α)` (`\label{eq:Lan filter}`). -/
noncomputable def landweberFilter (a α μ : ℝ) : ℝ :=
  1 - (1 - a * μ ^ 2) ^ (1 / α)

theorem landweberFilter_def (a α μ : ℝ) :
    landweberFilter a α μ = 1 - (1 - a * μ ^ 2) ^ (1 / α) := rfl

private lemma one_sub_rpow_le_mul_of_one_le {u p : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hp : 1 ≤ p) :
    1 - (1 - u) ^ p ≤ p * u := by
  rcases eq_or_lt_of_le hu0 with rfl | _
  · simp
  have hp0 : 0 < p := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ p * t ^ (p - 1)) (Set.uIcc (1 - u) 1) :=
    continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr hp))
  have hftc : (1 : ℝ) ^ p - (1 - u) ^ p = (∫ s in (1 - u)..1, p * s ^ (p - 1)) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ p)
      (fun s _ ↦ Real.hasDerivAt_rpow_const (Or.inr hp)) hcont.intervalIntegrable).symm
  have hint_le : (∫ s in (1 - u)..1, p * s ^ (p - 1)) ≤ (∫ _s in (1 - u)..1, p) := by
    refine intervalIntegral.integral_mono_on (by linarith : 1 - u ≤ 1)
      hcont.intervalIntegrable intervalIntegrable_const fun s hs ↦ ?_
    have hs_le : s ^ (p - 1) ≤ 1 :=
      Real.rpow_le_one (by linarith [hs.1] : 0 ≤ s) hs.2 (sub_nonneg.mpr hp)
    calc p * s ^ (p - 1) ≤ p * 1 := mul_le_mul_of_nonneg_left hs_le hp0.le
      _ = p := mul_one p
  rw [Real.one_rpow] at hftc
  rw [← hftc, intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hint_le
  linarith

/-- Landweber filter satisfies `(A1)`–`(A3)` when `0 < a`, `a * μ_j ^ 2 < 1`, and `μ_j ≤ M`. -/
theorem isFilterFunction_landweberFilter {a M : ℝ} (ha : 0 < a) {μ : ℕ → ℝ}
    (hμ_pos : ∀ j, 0 < μ j) (hμ_le : ∀ j, μ j ≤ M) (hμ_lt : ∀ j, a * μ j ^ 2 < 1) :
    IsFilterFunction (landweberFilter a) μ where
  ratio_bddAbove {α} hα := by
    let p : ℝ := 1 / α
    have hp_pos : 0 < p := one_div_pos.mpr hα
    refine ⟨max 1 p * a * M, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hj := hμ_pos j
    have hlt := hμ_lt j
    have hbase0 : 0 < 1 - a * μ j ^ 2 := sub_pos.mpr hlt
    have hbase1 : 1 - a * μ j ^ 2 ≤ 1 := by linarith [mul_pos ha (sq_pos_of_pos hj)]
    have hpow1 : (1 - a * μ j ^ 2) ^ p ≤ 1 := Real.rpow_le_one hbase0.le hbase1 hp_pos.le
    rw [landweberFilter_def, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hpow1) hj.le)]
    have hbern : 1 - (1 - a * μ j ^ 2) ^ p ≤ max 1 p * (a * μ j ^ 2) := by
      by_cases hp1 : 1 ≤ p
      · rw [max_eq_right hp1]
        exact one_sub_rpow_le_mul_of_one_le (mul_nonneg ha.le (sq_nonneg _)) hlt hp1
      · push Not at hp1
        have h1 : (1 - a * μ j ^ 2) ^ (1 : ℝ) ≤ (1 - a * μ j ^ 2) ^ p :=
          Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 hp1.le
        rw [Real.rpow_one] at h1
        rw [max_eq_left hp1.le, one_mul]
        linarith
    rw [div_le_iff₀ hj]
    calc 1 - (1 - a * μ j ^ 2) ^ p ≤ max 1 p * (a * μ j ^ 2) := hbern
      _ = (max 1 p * a * μ j) * μ j := by ring
      _ ≤ (max 1 p * a * M) * μ j := by gcongr; exact hμ_le j
  uniform_bdd := ⟨1, zero_le_one, fun {α} hα j ↦ by
    have hj := hμ_pos j
    have hlt := hμ_lt j
    have hbase0 : 0 < 1 - a * μ j ^ 2 := sub_pos.mpr hlt
    have hbase1 : 1 - a * μ j ^ 2 ≤ 1 := by linarith [mul_pos ha (sq_pos_of_pos hj)]
    have hp_pos : 0 < 1 / α := one_div_pos.mpr hα
    have hpow0 : 0 ≤ (1 - a * μ j ^ 2) ^ (1 / α) := Real.rpow_nonneg hbase0.le _
    have hpow1 : (1 - a * μ j ^ 2) ^ (1 / α) ≤ 1 := Real.rpow_le_one hbase0.le hbase1 hp_pos.le
    rw [landweberFilter_def, abs_of_nonneg (sub_nonneg.mpr hpow1)]
    linarith⟩
  tendsto_one j := by
    have hj := hμ_pos j
    have hlt := hμ_lt j
    have hbase0 : 0 < 1 - a * μ j ^ 2 := sub_pos.mpr hlt
    have hbase_lt1 : 1 - a * μ j ^ 2 < 1 := by linarith [mul_pos ha (sq_pos_of_pos hj)]
    have hinv : Tendsto (fun α : ℝ ↦ 1 / α) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hpow : Tendsto (fun α : ℝ ↦ (1 - a * μ j ^ 2) ^ (1 / α)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one (1 - a * μ j ^ 2)
        (by linarith : -1 < 1 - a * μ j ^ 2) hbase_lt1).comp hinv
    simpa [landweberFilter_def] using tendsto_const_nhds.sub hpow

end ClassicalFilters

/-! ### Concrete Infinite-Dimensional Witness on `ℓ²(ℕ, ℝ)` -/

section Witness

/-- Standard basis sequence `e_j = lp.single 2 j 1` in `ℓ²(ℕ, ℝ)`. -/
noncomputable def l2BasisVec (j : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 j (1 : ℝ)

theorem orthonormal_l2BasisVec : Orthonormal ℝ l2BasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [l2BasisVec, l2BasisVec, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs with h <;> simp

/-- Diagonal compact operator on `ℓ²(ℕ, ℝ)` with singular values `μ_j = 1 / (j + 1)`. -/
noncomputable def l2InvSuccOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (𝕜 := ℝ) (ι := ℕ) (p := 2) ⟨fun j : ℕ ↦ 1 / ((j : ℝ) + 1),
    memℓp_infty ⟨1, by
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩⟩

theorem l2InvSuccOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (j : ℕ) :
    l2InvSuccOp x j = (1 / ((j : ℝ) + 1)) * x j :=
  lp.diagonalCLM_apply _ x j

theorem adjoint_l2InvSuccOp : l2InvSuccOp.adjoint = l2InvSuccOp := by
  refine ((ContinuousLinearMap.eq_adjoint_iff l2InvSuccOp l2InvSuccOp).mpr fun x y ↦ ?_).symm
  simp only [lp.inner_eq_tsum, l2InvSuccOp_apply, RCLike.inner_apply, conj_trivial]
  exact tsum_congr fun j ↦ by ring

/-- Concrete singular system for `l2InvSuccOp` on `ℓ²(ℕ, ℝ)` with `sv j = 1 / (j + 1)`. -/
noncomputable def l2InvSuccSingularSystem : SingularSystem l2InvSuccOp where
  sv j := 1 / ((j : ℝ) + 1)
  rightVec := l2BasisVec
  leftVec := l2BasisVec
  sv_pos j := by positivity
  sv_antitone i j hij := by
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    exact one_div_le_one_div_of_le hi (by exact_mod_cast Nat.add_le_add_right hij 1)
  sv_tendsto_zero :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  orthonormal_right := orthonormal_l2BasisVec
  orthonormal_left := orthonormal_l2BasisVec
  apply_right j := by
    ext k
    simp only [l2InvSuccOp_apply, l2BasisVec, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
      Pi.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · ring
  adjoint_apply_left j := by
    rw [adjoint_l2InvSuccOp]
    ext k
    simp only [l2InvSuccOp_apply, l2BasisVec, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
      Pi.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · ring
  ker_of_inner_right_eq_zero x hx := by
    ext j
    have hj := hx j
    rw [l2BasisVec, lp.inner_single_left] at hj
    simp only [l2InvSuccOp_apply, lp.coeFn_zero, Pi.zero_apply, mul_eq_zero]
    right
    simpa using hj
  ker_adjoint_of_inner_left_eq_zero y hy := by
    rw [adjoint_l2InvSuccOp]
    ext j
    have hj := hy j
    rw [l2BasisVec, lp.inner_single_left] at hj
    simp only [l2InvSuccOp_apply, lp.coeFn_zero, Pi.zero_apply, mul_eq_zero]
    right
    simpa using hj

@[simp]
theorem l2InvSuccSingularSystem_sv (j : ℕ) :
    l2InvSuccSingularSystem.sv j = 1 / ((j : ℝ) + 1) := rfl

@[simp]
theorem l2InvSuccSingularSystem_rightVec (j : ℕ) :
    l2InvSuccSingularSystem.rightVec j = l2BasisVec j := rfl

@[simp]
theorem l2InvSuccSingularSystem_leftVec (j : ℕ) :
    l2InvSuccSingularSystem.leftVec j = l2BasisVec j := rfl

end Witness

end Papers.arxiv_2504_00209
