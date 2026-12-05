module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.WhiteningLinearization

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Third-Moment Slice Linearization and Rank-One Sylvester Identities

This module provides shared algebraic and asymptotic infrastructure for the whitened sample
third-order moment slices $\hat{\mathbf{T}}_k(\hat{\mathbf{C}}_2^{-1/2}(\mathbf{z}_i -
\bar{\mathbf{z}}))$ under the standardized two-component Gaussian location mixture
$\mathbf{z}_i \sim \alpha_1 \mathcal{N}_p(-\alpha_2 \mathbf{m}, \mathbf{I}_p) +
\alpha_2 \mathcal{N}_p(\alpha_1 \mathbf{m}, \mathbf{I}_p)$:

1. **Rank-one Sylvester projection identities**: orthogonal-complement and line-projection actions
   of $\mathbf{A}_0 = (\mathbf{I}_p + \beta \mathbf{m}\mathbf{m}^\top)^{-1/2}$ and of the
   Sylvester derivative `sylvesterLinA A₀ Δ` (`(eq:unvecA_final)` and TOBI's combined
   $(\mathbf{I}_p + \Delta^{-1} \mathbf{Q}_{\mathbf{m}}) T_A(\Delta\mathbf{C}) \mathbf{m}$).
2. **Third-order slice convergence rates and weighted orthogonal linearization**: `O_P(n^{-1/2})`
   and `o_P(1)` bounds for $\hat{\mathbf{T}}_k - \mathbf{T}_k$ and the exact expansion of
   $\sum_{k=1}^p m_k \mathbf{Q}_{\mathbf{m}} \sqrt{n}(\hat{\mathbf{T}}_k - \mathbf{T}_k)
   \mathbf{m}$ shared by both TOBI and 3-JADE.

## Source correspondence

Supports Sections 4, 5, and 6 and Appendix A (`lines 1435–1640`, `1912–1925`) of
`main.tex` (`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Kronecker Matrix.Norms.Frobenius MatrixOrder NNReal
  RealInnerProductSpace

/-! ### 1. Rank-One Sylvester Projection Identities -/

section SylvesterProjections

private lemma toEuclideanLin_ofLp_local {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma inner_eq_dotProduct_local {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_ofLp_self_local {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← inner_eq_dotProduct_local, real_inner_self_eq_norm_sq]

/-- Left projection absorption `Q_m * A₀ = Q_m` for
`A₀ = posDefInvSqrt (1 + β • m mᵀ)`. -/
lemma orthComplProjMatrix_mul_posDefInvSqrt_eq {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    {β : ℝ} (hβ : 0 ≤ β) :
    orthComplProjMatrix m *
        posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) =
      orthComplProjMatrix m := by
  rw [posDefInvSqrt_one_add_smul_vecMulVec m hβ, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    orthComplProjMatrix_mul_lineProjMatrix, smul_zero, add_zero]

/-- Right projection absorption `A₀ * Q_m = Q_m` for
`A₀ = posDefInvSqrt (1 + β • m mᵀ)`. -/
lemma posDefInvSqrt_mul_orthComplProjMatrix_eq {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    {β : ℝ} (hβ : 0 ≤ β) :
    posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) *
        orthComplProjMatrix m =
      orthComplProjMatrix m := by
  rw [posDefInvSqrt_one_add_smul_vecMulVec m hβ, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    lineProjMatrix_mul_orthComplProjMatrix, smul_zero, add_zero]

/-- Left projection absorption for `A₀ ^ 2`: `Q_m * A₀ ^ 2 = Q_m`. -/
lemma orthComplProjMatrix_mul_posDefInvSqrt_sq_eq {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    {β : ℝ} (hβ : 0 ≤ β) :
    orthComplProjMatrix m *
        posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) ^ 2 =
      orthComplProjMatrix m := by
  rw [sq, ← Matrix.mul_assoc, orthComplProjMatrix_mul_posDefInvSqrt_eq m hβ,
    orthComplProjMatrix_mul_posDefInvSqrt_eq m hβ]

/-- Left line-projection identity `P_m * A₀ = Δ • P_m`. -/
lemma lineProjMatrix_mul_posDefInvSqrt_eq {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    {β : ℝ} (hβ : 0 ≤ β) :
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    lineProjMatrix m *
        posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) =
      Δ • lineProjMatrix m := by
  dsimp only
  rw [posDefInvSqrt_one_add_smul_vecMulVec m hβ, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    lineProjMatrix_mul_self]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Helper computing `A₀ *ᵥ (A₀ *ᵥ v)` cleanly via `posDefInvSqrt`. -/
private lemma posDefInvSqrt_mulVec_self_sq {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    {β : ℝ} (hβ : 0 ≤ β) :
    let A₀ := posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp)
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    A₀ *ᵥ m.ofLp = Δ • m.ofLp ∧ A₀ *ᵥ (A₀ *ᵥ m.ofLp) = Δ ^ 2 • m.ofLp := by
  dsimp only
  have h1 : posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) *ᵥ
      m.ofLp = (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹ • m.ofLp :=
    posDefInvSqrt_mulVec_self m hβ
  refine ⟨h1, ?_⟩
  rw [h1, Matrix.mulVec_smul, h1, smul_smul, ← sq]

/-- Orthogonal projection of the Sylvester derivative acting on `m` (`\eqref{eq:unvecA_final}`):
`Q_m *ᵥ (sylvesterLinA A₀ Δ Y *ᵥ m) = (-Δ ^ 2 / (Δ + 1)) • (Q_m *ᵥ (Y *ᵥ m))`. -/
lemma orthComplProj_sylvesterLinA_mulVec_self {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    {β : ℝ} (hβ : 0 ≤ β) (Y : Matrix (Fin p) (Fin p) ℝ) :
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    let A₀ := posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp)
    orthComplProjMatrix m *ᵥ (sylvesterLinA A₀ Δ Y *ᵥ m.ofLp) =
      (-Δ ^ 2 / (Δ + 1)) • (orthComplProjMatrix m *ᵥ (Y *ᵥ m.ofLp)) := by
  dsimp only
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  set A₀ := posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp)
  have h1βτ : 0 < 1 + β * ‖m‖ ^ 2 := by positivity
  have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr h1βτ)
  obtain ⟨hA₀m, hA₀2m⟩ := posDefInvSqrt_mulVec_self_sq m hβ
  have hQA₀ : orthComplProjMatrix m * A₀ = orthComplProjMatrix m :=
    orthComplProjMatrix_mul_posDefInvSqrt_eq m hβ
  have hQA₀2 : orthComplProjMatrix m * (A₀ * A₀) = orthComplProjMatrix m := by
    rw [← Matrix.mul_assoc, hQA₀, hQA₀]
  rw [sylvesterLinA_apply, sylvesterInvRankOne_apply, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  have ht1 : orthComplProjMatrix m *ᵥ ((A₀ * Y * A₀) *ᵥ m.ofLp) =
      Δ • (orthComplProjMatrix m *ᵥ (Y *ᵥ m.ofLp)) := by
    calc orthComplProjMatrix m *ᵥ ((A₀ * Y * A₀) *ᵥ m.ofLp)
        = (orthComplProjMatrix m * A₀) *ᵥ (Y *ᵥ (A₀ *ᵥ m.ofLp)) := by
          simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = orthComplProjMatrix m *ᵥ (Y *ᵥ (Δ • m.ofLp)) := by rw [hQA₀, hA₀m]
      _ = Δ • (orthComplProjMatrix m *ᵥ (Y *ᵥ m.ofLp)) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  have ht2 : orthComplProjMatrix m *ᵥ ((A₀ * (A₀ * Y * A₀) * A₀) *ᵥ m.ofLp) =
      Δ ^ 2 • (orthComplProjMatrix m *ᵥ (Y *ᵥ m.ofLp)) := by
    calc orthComplProjMatrix m *ᵥ ((A₀ * (A₀ * Y * A₀) * A₀) *ᵥ m.ofLp)
        = (orthComplProjMatrix m * (A₀ * A₀)) *ᵥ (Y *ᵥ (A₀ *ᵥ (A₀ *ᵥ m.ofLp))) := by
          simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = orthComplProjMatrix m *ᵥ (Y *ᵥ (Δ ^ 2 • m.ofLp)) := by rw [hQA₀2, hA₀2m]
      _ = Δ ^ 2 • (orthComplProjMatrix m *ᵥ (Y *ᵥ m.ofLp)) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [ht1, ht2, smul_smul, ← add_smul, smul_smul, ← neg_smul]
  congr 1
  field_simp [hΔ.ne']
  ring

/-- Line projection of the Sylvester derivative acting on `m`:
`P_m *ᵥ (sylvesterLinA A₀ Δ Y *ᵥ m) = (-(1 / 2) * Δ ^ 3) • (P_m *ᵥ (Y *ᵥ m))`. -/
lemma lineProj_sylvesterLinA_mulVec_self {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    {β : ℝ} (hβ : 0 ≤ β) (Y : Matrix (Fin p) (Fin p) ℝ) :
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    let A₀ := posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp)
    lineProjMatrix m *ᵥ (sylvesterLinA A₀ Δ Y *ᵥ m.ofLp) =
      (-(1 / 2 : ℝ) * Δ ^ 3) • (lineProjMatrix m *ᵥ (Y *ᵥ m.ofLp)) := by
  dsimp only
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  set A₀ := posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp)
  have h1βτ : 0 < 1 + β * ‖m‖ ^ 2 := by positivity
  have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr h1βτ)
  obtain ⟨hA₀m, hA₀2m⟩ := posDefInvSqrt_mulVec_self_sq m hβ
  have hPA₀ : lineProjMatrix m * A₀ = Δ • lineProjMatrix m :=
    lineProjMatrix_mul_posDefInvSqrt_eq m hβ
  have hPA₀2 : lineProjMatrix m * (A₀ * A₀) = Δ ^ 2 • lineProjMatrix m := by
    rw [← Matrix.mul_assoc, hPA₀, Matrix.smul_mul, hPA₀, smul_smul, ← sq]
  rw [sylvesterLinA_apply, sylvesterInvRankOne_apply, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  have ht1 : lineProjMatrix m *ᵥ ((A₀ * Y * A₀) *ᵥ m.ofLp) =
      Δ ^ 2 • (lineProjMatrix m *ᵥ (Y *ᵥ m.ofLp)) := by
    calc lineProjMatrix m *ᵥ ((A₀ * Y * A₀) *ᵥ m.ofLp)
        = (lineProjMatrix m * A₀) *ᵥ (Y *ᵥ (A₀ *ᵥ m.ofLp)) := by
          simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Δ • lineProjMatrix m) *ᵥ (Y *ᵥ (Δ • m.ofLp)) := by rw [hPA₀, hA₀m]
      _ = Δ ^ 2 • (lineProjMatrix m *ᵥ (Y *ᵥ m.ofLp)) := by
          rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, ← sq]
  have ht2 : lineProjMatrix m *ᵥ ((A₀ * (A₀ * Y * A₀) * A₀) *ᵥ m.ofLp) =
      Δ ^ 4 • (lineProjMatrix m *ᵥ (Y *ᵥ m.ofLp)) := by
    calc lineProjMatrix m *ᵥ ((A₀ * (A₀ * Y * A₀) * A₀) *ᵥ m.ofLp)
        = (lineProjMatrix m * (A₀ * A₀)) *ᵥ (Y *ᵥ (A₀ *ᵥ (A₀ *ᵥ m.ofLp))) := by
          simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Δ ^ 2 • lineProjMatrix m) *ᵥ (Y *ᵥ (Δ ^ 2 • m.ofLp)) := by rw [hPA₀2, hA₀2m]
      _ = Δ ^ 4 • (lineProjMatrix m *ᵥ (Y *ᵥ m.ofLp)) := by
          rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
          congr 1; ring
  rw [ht1, ht2, smul_smul, ← add_smul, smul_smul, ← neg_smul]
  congr 1
  field_simp [hΔ.ne']

/-- Combined TOBI Sylvester action (`main.tex` line 1636):
`(1 + Δ⁻¹ • Q_m) *ᵥ (sylvesterLinA A₀ Δ Y *ᵥ m) =
  (-Δ) • ((Q_m + (1 / 2 * Δ ^ 2) • P_m) *ᵥ (Y *ᵥ m))`. -/
lemma sylvesterLinA_tobi_combo_eq {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    {β : ℝ} (hβ : 0 ≤ β) (Y : Matrix (Fin p) (Fin p) ℝ) :
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    let A₀ := posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp)
    ((1 : Matrix (Fin p) (Fin p) ℝ) + Δ⁻¹ • orthComplProjMatrix m) *ᵥ
        (sylvesterLinA A₀ Δ Y *ᵥ m.ofLp) =
      (-Δ) • ((orthComplProjMatrix m + (1 / 2 * Δ ^ 2) • lineProjMatrix m) *ᵥ (Y *ᵥ m.ofLp)) := by
  dsimp only
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  have h1βτ : 0 < 1 + β * ‖m‖ ^ 2 := by positivity
  have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr h1βτ)
  have h1_split : (1 : Matrix (Fin p) (Fin p) ℝ) + Δ⁻¹ • orthComplProjMatrix m =
      lineProjMatrix m + (1 + Δ⁻¹) • orthComplProjMatrix m := by
    rw [← lineProjMatrix_add_orthComplProjMatrix m, add_assoc]
    congr 1; ext i j; simp [smul_eq_mul]; ring
  rw [h1_split, Matrix.add_mulVec, Matrix.smul_mulVec,
    lineProj_sylvesterLinA_mulVec_self m hβ Y,
    orthComplProj_sylvesterLinA_mulVec_self m hβ Y,
    Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul, smul_smul]
  dsimp only [Δ]
  have hcQ : (1 + (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹⁻¹) *
      (-(Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹ ^ 2 / ((Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹ + 1)) =
      -(Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹ := by
    change (1 + Δ⁻¹) * (-Δ ^ 2 / (Δ + 1)) = -Δ
    field_simp [hΔ.ne']
  have hcP : -(1 / 2 : ℝ) * (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹ ^ 3 =
      -(Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹ * (1 / 2 * (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹ ^ 2) := by ring
  rw [hcQ, hcP, add_comm]

end SylvesterProjections

/-! ### 2. Standardized Third-Moment Slices: Rates and Weighted Linearization -/

section ThirdMomentSliceOrders

lemma sampleThirdMomentSliceMatrix_linear {p n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) :
    sampleThirdMomentSliceMatrix (fun i ↦ M.toEuclideanLin (z i)) k =
      M * (∑ a : Fin p, M k a • sampleThirdMomentSliceMatrix z a) * Mᵀ := by
  ext r s
  simp only [sampleThirdMomentSliceMatrix_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.transpose_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma thirdMomentSliceMatrix_std_eq {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p)) (a : Fin p) :
    thirdMomentSliceMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1) a =
      (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * m.ofLp a) • Matrix.vecMulVec m.ofLp m.ofLp := by
  let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  have hint (r s t : Fin p) : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
      y.ofLp r * y.ofLp s * y.ofLp t) μ_z := by
    refine integrable_gaussianLocationMixture α₁ α₂ ?_ ?_ <;>
      exact integrable_of_eval_mvPolynomial_eq _ 1
        (MvPolynomial.X r * MvPolynomial.X s * MvPolynomial.X t) fun y ↦ by simp
  have hint_k : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
      Matrix.vecMulVec y.ofLp (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2)) μ_z :=
    integrable_matrix_iff.mpr fun r kl ↦ by
      simpa only [Matrix.vecMulVec_apply, mul_assoc] using hint r kl.1 kl.2
  ext r s; rw [thirdMomentSliceMatrix_apply hint a r s]
  have hev := congrFun (congrFun (cov_x_kronecker hα₁ hα₂ hsum m Matrix.PosSemidef.one) r) (a, s)
  rw [integral_matrix_apply hint_k r (a, s)] at hev
  rw [show ∫ x : EuclideanSpace ℝ (Fin p), x.ofLp r * x.ofLp a * x.ofLp s ∂μ_z =
      ∫ x : EuclideanSpace ℝ (Fin p),
        Matrix.vecMulVec x.ofLp (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) r (a, s) ∂μ_z from
      integral_congr_ae (.of_forall fun x ↦ by simp [Matrix.vecMulVec_apply, mul_assoc]), hev]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]; ring

lemma thirdMomentSliceMatrix_whitenMeasure_std_eq {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    (k : Fin p) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let A := posDefInvSqrt (popCovMatrix μ_z)
    thirdMomentSliceMatrix (whitenMeasure μ_z) k =
      A * (∑ a : Fin p, A k a • thirdMomentSliceMatrix μ_z a) * Aᵀ := by
  intro μ_z A
  have hβ : 0 ≤ mixtureBeta α₁ α₂ := mul_nonneg hα₁ hα₂
  let Δ := (1 + mixtureBeta α₁ α₂ * ‖m‖ ^ 2) ^ (-(1 : ℝ) / 2)
  have hΔ : (Real.sqrt (1 + mixtureBeta α₁ α₂ * ‖m‖ ^ 2))⁻¹ = Δ := by
    dsimp only [Δ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; congr 1; ring
  have hAm : A *ᵥ m.ofLp = Δ • m.ofLp := by
    dsimp only [A, μ_z]
    rw [cov_x hα₁ hα₂ hsum m Matrix.PosSemidef.one, posDefInvSqrt_mulVec_self m hβ, hΔ]
  have hA_symm : Aᵀ = A := ((cov_x hα₁ hα₂ hsum m Matrix.PosSemidef.one ▸
    posDef_one_add_smul_vecMulVec m hβ).isSymm_posDefInvSqrt).eq
  rw [thirdMomentSliceMatrix_whitened_eq hα₁ hα₂ hsum m k]
  have hsl : ∀ a : Fin p, thirdMomentSliceMatrix μ_z a =
      (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * m.ofLp a) •
        Matrix.vecMulVec m.ofLp m.ofLp := fun a ↦
    thirdMomentSliceMatrix_std_eq hα₁ hα₂ hsum m a
  simp_rw [hsl]
  ext r s
  have hrow (q : Fin p) : ∑ a : Fin p, A q a * m.ofLp a = Δ * m.ofLp q := congrFun hAm q
  have hcol (q : Fin p) : ∑ a : Fin p, m.ofLp a * Aᵀ a q = Δ * m.ofLp q := by
    rw [hA_symm]
    calc ∑ a : Fin p, m.ofLp a * A a q
        = ∑ a : Fin p, A q a * m.ofLp a :=
          Finset.sum_congr rfl fun a _ ↦ by
            have heq := congrFun (congrFun hA_symm a) q
            simp only [Matrix.transpose_apply] at heq
            rw [heq, mul_comm]
      _ = Δ * m.ofLp q := hrow q
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  have hinner (b c : Fin p) :
      ∑ a : Fin p, A k a * (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * m.ofLp a *
        (m.ofLp b * m.ofLp c)) =
      mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ * m.ofLp k * (m.ofLp b * m.ofLp c) := by
    calc ∑ a : Fin p, A k a * (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * m.ofLp a *
            (m.ofLp b * m.ofLp c))
        = mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * (∑ a : Fin p, A k a * m.ofLp a) *
            (m.ofLp b * m.ofLp c) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [hrow k]; ring
  simp_rw [hinner]
  have hmid (c : Fin p) :
      ∑ b : Fin p, A r b * (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ * m.ofLp k *
        (m.ofLp b * m.ofLp c)) =
      mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ ^ 2 * m.ofLp k * m.ofLp r * m.ofLp c := by
    calc ∑ b : Fin p, A r b * (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ * m.ofLp k *
            (m.ofLp b * m.ofLp c))
        = mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ * m.ofLp k *
            (∑ b : Fin p, A r b * m.ofLp b) * m.ofLp c := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [hrow r]; ring
  simp_rw [hmid]
  calc mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ ^ 3 * m.ofLp k * (m.ofLp r * m.ofLp s)
      = mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ ^ 2 * m.ofLp k * m.ofLp r *
          (∑ c : Fin p, m.ofLp c * Aᵀ c s) := by rw [hcol s]; ring
    _ = ∑ c : Fin p, mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ ^ 2 * m.ofLp k * m.ofLp r *
          m.ofLp c * Aᵀ c s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

lemma sampleThirdMomentSliceMatrix_cent_sub_raw_apply {p n : ℕ} (hn : 0 < n)
    (z : Fin n → EuclideanSpace ℝ (Fin p)) (a r s : Fin p) :
    let rawC2 := rawSecondMomentMatrix z
    let zb := sampleMeanVec z
    sampleThirdMomentSliceMatrix (fun i ↦ z i - zb) a r s -
        sampleThirdMomentSliceMatrix z a r s =
      -(rawC2 r a * zb.ofLp s + rawC2 r s * zb.ofLp a + zb.ofLp r * rawC2 a s) +
        2 * (zb.ofLp r * zb.ofLp a * zb.ofLp s) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  set zb := sampleMeanVec z
  have hsum_q (q : Fin p) : ∑ i : Fin n, (z i).ofLp q = (n : ℝ) * zb.ofLp q := by
    rw [sampleMeanVec_apply, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  simp only [sampleThirdMomentSliceMatrix_apply, rawSecondMomentMatrix_apply, PiLp.sub_apply]
  have h1 : ∑ i : Fin n, ((z i).ofLp r - zb.ofLp r) * ((z i).ofLp a - zb.ofLp a) *
        ((z i).ofLp s - zb.ofLp s) =
      ∑ i : Fin n, ((z i).ofLp r * (z i).ofLp a * (z i).ofLp s -
        (z i).ofLp r * (z i).ofLp a * zb.ofLp s - (z i).ofLp r * (z i).ofLp s * zb.ofLp a -
        zb.ofLp r * ((z i).ofLp a * (z i).ofLp s) +
        ((z i).ofLp r * zb.ofLp a * zb.ofLp s + (z i).ofLp a * zb.ofLp r * zb.ofLp s +
          (z i).ofLp s * zb.ofLp r * zb.ofLp a) -
        zb.ofLp r * zb.ofLp a * zb.ofLp s) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hsum_q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]; ring

/-- Expectation $\mathrm{E}[(\mathbf{m}^\top \mathbf{z})^2 \mathbf{z}] =
\beta \gamma \tau^2 \mathbf{m}$ under the standardized mixture $\mu_z$. -/
lemma integral_dotProduct_sq_smul_std {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p)) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    ∫ z : EuclideanSpace ℝ (Fin p), (m.ofLp ⬝ᵥ z.ofLp) ^ 2 • z ∂μ_z =
      (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * (‖m‖ ^ 2) ^ 2) • m := by
  dsimp only
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m) (α₁ • m) 1
  have hint_vec :
      Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ (m.ofLp ⬝ᵥ z.ofLp) ^ 2 • z) μ_z := by
    refine memLp_one_iff_integrable.mp (memLp_of_norm_le_pow_gaussianLocationMixture α₁ α₂
      (-α₂ • m) (α₁ • m) 1 1 (by fun_prop) (C := ‖m‖ ^ 2 + 1) (d := 3) fun z ↦ ?_)
    have hcs : |m.ofLp ⬝ᵥ z.ofLp| ≤ ‖m‖ * ‖z‖ := by
      rw [dotProduct_comm, ← inner_eq_dotProduct_local]
      simpa only [real_inner_comm] using abs_real_inner_le_norm m z
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have hsq : |m.ofLp ⬝ᵥ z.ofLp| ^ 2 ≤ (‖m‖ * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hzn := norm_nonneg z; have hmn := norm_nonneg m
    nlinarith [sq_nonneg ‖z‖]
  have hint_kron : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      Matrix.vecMulVec z.ofLp (fun kl : Fin p × Fin p ↦ z kl.1 * z kl.2)) μ_z := by
    rw [integrable_matrix_iff]; intro i kl
    refine integrable_gaussianLocationMixture α₁ α₂ ?_ ?_ <;>
      exact integrable_of_eval_mvPolynomial_eq _ 1
        (MvPolynomial.X i * (MvPolynomial.X kl.1 * MvPolynomial.X kl.2))
        fun z ↦ by simp [Matrix.vecMulVec_apply]
  have hcov_r (a b r : Fin p) :
      ∫ z : EuclideanSpace ℝ (Fin p), z.ofLp r * (z.ofLp a * z.ofLp b) ∂μ_z =
        mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * (m.ofLp r * (m.ofLp a * m.ofLp b)) := by
    have h0 := integral_matrix_apply hint_kron r (a, b)
    rw [cov_x_kronecker hα₁ hα₂ hsum m Matrix.PosSemidef.one] at h0
    simpa only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] using h0.symm
  have hm_sq : ∑ a : Fin p, m.ofLp a * m.ofLp a = ‖m‖ ^ 2 := by
    change m.ofLp ⬝ᵥ m.ofLp = ‖m‖ ^ 2
    exact dotProduct_ofLp_self_local m
  ext r
  have hproj : (∫ z : EuclideanSpace ℝ (Fin p), (m.ofLp ⬝ᵥ z.ofLp) ^ 2 • z ∂μ_z).ofLp r =
      ∫ z : EuclideanSpace ℝ (Fin p), (m.ofLp ⬝ᵥ z.ofLp) ^ 2 * z.ofLp r ∂μ_z := by
    simpa [PiLp.smul_apply, smul_eq_mul] using
      ((EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm hint_vec).symm
  have hcoord (z : EuclideanSpace ℝ (Fin p)) :
      (m.ofLp ⬝ᵥ z.ofLp) ^ 2 * z.ofLp r =
        ∑ ab : Fin p × Fin p, (m.ofLp ab.1 * m.ofLp ab.2) *
          (z.ofLp r * (z.ofLp ab.1 * z.ofLp ab.2)) := by
    simp only [sq, dotProduct, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hproj, show (fun z : EuclideanSpace ℝ (Fin p) ↦ (m.ofLp ⬝ᵥ z.ofLp) ^ 2 * z.ofLp r) =
      fun z ↦ ∑ ab : Fin p × Fin p, (m.ofLp ab.1 * m.ofLp ab.2) *
        (z.ofLp r * (z.ofLp ab.1 * z.ofLp ab.2)) from funext hcoord,
    integral_finsetSum _ fun ab _ ↦ ((((integrable_matrix_iff.mp hint_kron) r ab).congr
      (.of_forall fun z ↦ by simp [Matrix.vecMulVec_apply])).const_mul _)]
  simp_rw [integral_const_mul, hcov_r, Fintype.sum_prod_type]
  calc ∑ a : Fin p, ∑ b : Fin p, (m.ofLp a * m.ofLp b) *
        (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * (m.ofLp r * (m.ofLp a * m.ofLp b)))
      = mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ *
          (∑ a : Fin p, m.ofLp a * m.ofLp a) * (∑ b : Fin p, m.ofLp b * m.ofLp b) *
          m.ofLp r := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = _ := by rw [hm_sq, PiLp.smul_apply, smul_eq_mul]; ring

/-- Helper bundling the standardized raw-slice and centered-slice `O_P(n^{-1/2})` decompositions
used in both `std_sampleThirdMomentSlice_isBigOInProb` and
`std_sampleThirdMomentSlice_weighted_orth_linearization`. -/
private lemma std_centered_slices_orders {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let Ttilde₀ := thirdMomentSliceMatrix μ_z
    let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
    let rawT : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω a ↦ sampleThirdMomentSliceMatrix (zFin n ω) a
    let centT : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω a ↦ sampleThirdMomentSliceMatrix
        (fun i : Fin n ↦ zFin n ω i - sampleMeanVec (zFin n ω)) a
    (∀ a, IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (rawT n ω a - Ttilde₀ a))) ∧
      (∀ a, IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (centT n ω a - rawT n ω a))) ∧
      (∀ a, IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (centT n ω a - Ttilde₀ a))) ∧
      (∀ a, IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ centT n ω a - Ttilde₀ a)) := by
  dsimp only
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set Ttilde₀ := thirdMomentSliceMatrix μ_z
  set zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  set rawT : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω a ↦ sampleThirdMomentSliceMatrix (zFin n ω) a
  set centT : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω a ↦ sampleThirdMomentSliceMatrix
      (fun i : Fin n ↦ zFin n ω i - sampleMeanVec (zFin n ω)) a
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m) (α₁ • m) 1
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ⟨hzbar_O, hzbar_o, _⟩ := std_sampleMeanVec_orders hα₁ hα₂ hsum m hz
  have hrawC2_bigO := (std_rawSecondMomentMatrix_orders hα₁ hα₂ hsum m hz).2.2
  let f₃ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p × Fin p × Fin p) :=
    fun x ↦ WithLp.toLp 2 fun b ↦ x.ofLp b.2.1 * x.ofLp b.1 * x.ofLp b.2.2
  have hf₃_meas : Measurable f₃ := (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun b ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) b.2.1).measurable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) b.1).measurable).mul
      (EuclideanSpace.proj (𝕜 := ℝ) b.2.2).measurable)
  have hf₃_bd : ∀ x, ‖f₃ x‖ ≤ (Fintype.card (Fin p × Fin p × Fin p) : ℝ) * (1 + ‖x‖) ^ 3 := by
    intro x
    have hcoord (b : Fin p × Fin p × Fin p) : ‖f₃ x b‖ ≤ (1 + ‖x‖) ^ 3 := by
      have hle : |x b.2.1| * |x b.1| * |x b.2.2| ≤ ‖x‖ * ‖x‖ * ‖x‖ :=
        mul_le_mul (mul_le_mul (PiLp.norm_apply_le x b.2.1) (PiLp.norm_apply_le x b.1)
          (abs_nonneg _) (norm_nonneg x)) (PiLp.norm_apply_le x b.2.2) (abs_nonneg _)
          (by positivity)
      simp only [f₃, Real.norm_eq_abs, abs_mul]; nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
    have hsq : ‖f₃ x‖ ^ 2 ≤ ((Fintype.card (Fin p × Fin p × Fin p) : ℝ) * (1 + ‖x‖) ^ 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcard : (Fintype.card (Fin p × Fin p × Fin p) : ℝ) ≤
          (Fintype.card (Fin p × Fin p × Fin p) : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by norm_num) (Fintype.card (Fin p × Fin p × Fin p))
      calc ∑ b : Fin p × Fin p × Fin p, ‖f₃ x b‖ ^ 2
          ≤ ∑ _b : Fin p × Fin p × Fin p, ((1 + ‖x‖) ^ 3) ^ 2 :=
            Finset.sum_le_sum fun b _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord b) 2
        _ = (Fintype.card (Fin p × Fin p × Fin p) : ℝ) * ((1 + ‖x‖) ^ 3) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _) |>.trans_eq (by ring)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hf₃_O := iid_mixture_sample_avg_isBigOInProb hα₁ hα₂ hsum m hz f₃ hf₃_meas hf₃_bd
  have hf₃_int (a r s : Fin p) : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      x.ofLp r * x.ofLp a * x.ofLp s) μ_z := by
    refine integrable_gaussianLocationMixture α₁ α₂ ?_ ?_ <;>
      exact integrable_of_eval_mvPolynomial_eq _ 1
        (MvPolynomial.X r * MvPolynomial.X a * MvPolynomial.X s) fun x ↦ by simp
  have hf₃_mean (a r s : Fin p) : (∫ y, f₃ y ∂μ_z) (a, r, s) = Ttilde₀ a r s := by
    have hmem := memLp_of_norm_le_pow_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1 2
      hf₃_meas hf₃_bd
    have hev := ((EuclideanSpace.proj (𝕜 := ℝ) (a, r, s)).integral_comp_comm
      (hmem.integrable one_le_two)).symm
    change (∫ y, f₃ y ∂μ_z).ofLp (a, r, s) = _ at hev
    rw [hev]; exact (thirdMomentSliceMatrix_apply (fun i j l ↦ hf₃_int j i l) a r s).symm
  have hrawT_O (a : Fin p) :
      IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (rawT n ω a - Ttilde₀ a)) := by
    let E (r s : Fin p) : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.of fun i j ↦ if i = r ∧ j = s then 1 else 0
    have hsum_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ ∑ rs : Fin p × Fin p,
        (Real.sqrt n * (rawT n ω a rs.1 rs.2 - Ttilde₀ a rs.1 rs.2)) • E rs.1 rs.2) := by
      refine isBigOInProb_sum fun rs ↦ ?_
      have hent : IsBigOInProb (fun _ : ℕ ↦ P)
          (fun n ω ↦ Real.sqrt n * (rawT n ω a rs.1 rs.2 - Ttilde₀ a rs.1 rs.2)) :=
        (hf₃_O.continuousLinearMap_comp
          (EuclideanSpace.proj (𝕜 := ℝ) (a, rs.1, rs.2))).congr_ae_eventually
          (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ by
            simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum,
              Finset.sum_apply, smul_eq_mul, rawT, zFin, sampleThirdMomentSliceMatrix_apply]
            dsimp only [f₃]; rw [hf₃_mean a rs.1 rs.2])
      exact hent.smul (IsBigOInProb.const (E rs.1 rs.2))
    refine hsum_O.congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_)
    ext i j
    simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_and]
    simp [Matrix.sub_apply]
  have hcentT_diff_O (a : Fin p) :
      IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (centT n ω a - rawT n ω a)) := by
    have h1 := (isBigOInProb_norm_iff.mpr hrawC2_bigO).mul (isBigOInProb_norm_iff.mpr hzbar_O)
    have hn := isBigOInProb_norm_iff.mpr (IsBigOInProb.of_isLittleOInProb hzbar_o)
    have h2 := ((hn.mul hn).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ (sq _).symm)).mul
      (isBigOInProb_norm_iff.mpr hzbar_O)
    refine (h1.add h2).of_norm_le (C := (3 * Fintype.card (Fin p) : ℝ) + 2) (by positivity)
      ((eventually_ge_atTop 1).mono fun n hn_ge ω ↦ ?_)
    set zb := sampleMeanVec (zFin n ω)
    set rawC2 := rawSecondMomentMatrix (zFin n ω)
    have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hsc_bd (q : Fin p) : Real.sqrt n * |zb.ofLp q| ≤ ‖Real.sqrt n • zb‖ := by
      calc Real.sqrt n * |zb.ofLp q| = |(Real.sqrt n • zb).ofLp q| := by
            rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hsqrt_nn]
        _ ≤ ‖Real.sqrt n • zb‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ q)
    have hterm_bd (r s q : Fin p) :
        |Real.sqrt n * (rawC2 r s * zb.ofLp q)| ≤ ‖rawC2‖ * ‖Real.sqrt n • zb‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hsqrt_nn,
        show Real.sqrt n * (|rawC2 r s| * |zb.ofLp q|) =
          |rawC2 r s| * (Real.sqrt n * |zb.ofLp q|) by ring]
      exact mul_le_mul (matrix_entry_abs_le_norm _ r s) (hsc_bd q) (by positivity) (norm_nonneg _)
    set B := 3 * (‖rawC2‖ * ‖Real.sqrt n • zb‖) + 2 * (‖zb‖ ^ 2 * ‖Real.sqrt n • zb‖)
    have hpt (r s : Fin p) : |Real.sqrt n * (centT n ω a r s - rawT n ω a r s)| ≤ B := by
      have hsub_eq := sampleThirdMomentSliceMatrix_cent_sub_raw_apply hn_ge (zFin n ω) a r s
      dsimp only at hsub_eq; change _ = _ at hsub_eq
      change |Real.sqrt n * (sampleThirdMomentSliceMatrix (fun i ↦ zFin n ω i - zb) a r s -
        sampleThirdMomentSliceMatrix (zFin n ω) a r s)| ≤ B
      rw [hsub_eq, mul_add, mul_neg]
      have hb4 : |Real.sqrt n * (2 * (zb.ofLp r * zb.ofLp a * zb.ofLp s))| ≤
          2 * (‖zb‖ ^ 2 * ‖Real.sqrt n • zb‖) := by
        rw [abs_mul, abs_of_nonneg hsqrt_nn, abs_mul, abs_of_nonneg two_pos.le, abs_mul, abs_mul]
        have hsq_z : |zb.ofLp r| * |zb.ofLp a| ≤ ‖zb‖ ^ 2 := by
          rw [sq]; exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le zb r))
            ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le zb a))
            (abs_nonneg _) (norm_nonneg _)
        calc Real.sqrt n * (2 * (|zb.ofLp r| * |zb.ofLp a| * |zb.ofLp s|))
            = 2 * ((|zb.ofLp r| * |zb.ofLp a|) * (Real.sqrt n * |zb.ofLp s|)) := by ring
          _ ≤ 2 * (‖zb‖ ^ 2 * ‖Real.sqrt n • zb‖) := by gcongr; exact hsc_bd s
      have htri_first : |-(Real.sqrt n * (rawC2 r a * zb.ofLp s + rawC2 r s * zb.ofLp a +
          zb.ofLp r * rawC2 a s))| ≤ 3 * (‖rawC2‖ * ‖Real.sqrt n • zb‖) := by
        rw [abs_neg, show Real.sqrt n * (rawC2 r a * zb.ofLp s + rawC2 r s * zb.ofLp a +
            zb.ofLp r * rawC2 a s) =
          (Real.sqrt n * (rawC2 r a * zb.ofLp s) + Real.sqrt n * (rawC2 r s * zb.ofLp a)) +
            Real.sqrt n * (rawC2 a s * zb.ofLp r) by ring]
        have h1 : |(Real.sqrt n * (rawC2 r a * zb.ofLp s) +
              Real.sqrt n * (rawC2 r s * zb.ofLp a)) + Real.sqrt n * (rawC2 a s * zb.ofLp r)| ≤
            |Real.sqrt n * (rawC2 r a * zb.ofLp s)| + |Real.sqrt n * (rawC2 r s * zb.ofLp a)| +
              |Real.sqrt n * (rawC2 a s * zb.ofLp r)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith [hterm_bd r a s, hterm_bd r s a, hterm_bd a s r]
      refine (abs_add_le _ _).trans ?_
      dsimp only [B]; linarith [htri_first, hb4]
    have hmat_le := matrix_norm_le_card_mul_entry (Real.sqrt n • (centT n ω a - rawT n ω a))
      (by dsimp only [B]; positivity) (fun r s ↦ hpt r s)
    rw [Real.norm_of_nonneg (by positivity)]
    have hp_nn : 0 ≤ (Fintype.card (Fin p) : ℝ) := Nat.cast_nonneg _
    dsimp only [B] at hmat_le
    nlinarith [mul_nonneg (norm_nonneg rawC2) (norm_nonneg (Real.sqrt n • zb)),
      mul_nonneg (sq_nonneg ‖zb‖) (norm_nonneg (Real.sqrt n • zb))]
  have hcentT_O (a : Fin p) :
      IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (centT n ω a - Ttilde₀ a)) :=
    ((hcentT_diff_O a).add (hrawT_O a)).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
        dsimp only; rw [← smul_add]; congr 1; abel)
  have hcentT_o (a : Fin p) :
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ centT n ω a - Ttilde₀ a) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr (hcentT_O a)
  exact ⟨hrawT_O, hcentT_diff_O, hcentT_O, hcentT_o⟩

/-- Convergence rate `√n • (T̂_k - T₀_k) = O_P(1)` and `T̂_k - T₀_k = o_P(1)` for the whitened
sample third-order slices under the standardized mixture. -/
lemma std_sampleThirdMomentSlice_isBigOInProb {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) (k : Fin p) :
    let T₀ := thirdMomentSliceMatrix
      (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
    let T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (fun i : Fin n ↦ z i.1 ω))
    IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (T_hat n ω k - T₀ k)) ∧
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ T_hat n ω k - T₀ k) := by
  dsimp only
  let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  let T₀ := thirdMomentSliceMatrix (whitenMeasure μ_z)
  let A₀ := posDefInvSqrt (popCovMatrix μ_z)
  let Ttilde₀ := thirdMomentSliceMatrix μ_z
  let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hA := posDefInvSqrt_std_linearization hα₁ hα₂ hsum m hz
  have hA_o := posDefInvSqrt_std_sub_isLittleOInProb hα₁ hα₂ hsum m hz
  have ⟨_, _, hcentT_O, hcentT_o⟩ := std_centered_slices_orders hα₁ hα₂ hsum m hz
  let A_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ posDefInvSqrt (sampleCovMatrix (zFin n ω))
  have hA_bigO := isBigOInProb_const_add_of_isLittleOInProb hA_o
  let centT : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω a ↦ sampleThirdMomentSliceMatrix
      (fun i : Fin n ↦ zFin n ω i - sampleMeanVec (zFin n ω)) a
  let S_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ ∑ a : Fin p, A_hat n ω k a • centT n ω a
  let S₀ : Matrix (Fin p) (Fin p) ℝ := ∑ a : Fin p, A₀ k a • Ttilde₀ a
  have hS_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (S_hat n ω - S₀)) := by
    have hterm_O (a : Fin p) : IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ Real.sqrt n • (A_hat n ω k a • centT n ω a - A₀ k a • Ttilde₀ a)) := by
      have hentry_O := isBigOInProb_matrix_entry k a hA.2
      have hcentT_bigO := isBigOInProb_const_add_of_isLittleOInProb (hcentT_o a)
      refine ((hentry_O.smul hcentT_bigO).add
          ((hcentT_O a).const_smul (A₀ k a))).congr_ae_eventually
          (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_)
      simp only [smul_sub, smul_smul]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    refine (isBigOInProb_sum hterm_O).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_)
    ext i j
    simp only [S_hat, S₀, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hS_bigO := isBigOInProb_const_add_of_isLittleOInProb
    (IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hS_O)
  have hAS_O := isBigOInProb_sqrt_matrix_mul_sub hA.2 hS_bigO hS_O
  have hAt_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • ((A_hat n ω)ᵀ - A₀ᵀ)) :=
    (isBigOInProb_matrix_transpose hA.2).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by rfl)
  have hT_O : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦
        Real.sqrt n • (sampleThirdMomentSliceMatrix (whitenSample (zFin n ω)) k - T₀ k)) :=
    (isBigOInProb_sqrt_matrix_mul_sub hAS_O (isBigOInProb_matrix_transpose hA_bigO)
      hAt_O).congr_ae_eventually (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [A_hat, S_hat, A₀, S₀, centT, zFin, T₀, Ttilde₀, μ_z]
        rw [whitenSample_def,
          sampleThirdMomentSliceMatrix_linear
            (fun i ↦ z i.1 ω - sampleMeanVec (fun j : Fin n ↦ z j.1 ω))
            (posDefInvSqrt (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω))) k,
          thirdMomentSliceMatrix_whitenMeasure_std_eq hα₁ hα₂ hsum m k])
  exact ⟨hT_O, IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hT_O⟩

/-- **Weighted orthogonal slice linearization** (`main.tex` lines 1603–1615, 1915–1919):
$$\sum_{k=1}^p m_k \mathbf{Q}_{\mathbf{m}} \sqrt{n}(\hat{\mathbf{T}}_k - \mathbf{T}_k)\mathbf{m}
  = \beta\gamma\Delta^2\tau^2 \mathbf{Q}_{\mathbf{m}}
    \sqrt{n}(\hat{\mathbf{A}} - \mathbf{A})\mathbf{m}
  - \tau \mathbf{Q}_{\mathbf{m}}\sqrt{n}\bar{\mathbf{z}}
  + \Delta^2 \mathbf{Q}_{\mathbf{m}}\sqrt{n}\left(
    \frac{1}{n}\sum_{i=1}^n (\mathbf{m}^\top\mathbf{z}_i)^2 \mathbf{z}_i -
    \beta\gamma\tau^2\mathbf{m}\right) + o_P(1).$$ -/
theorem std_sampleThirdMomentSlice_weighted_orth_linearization {p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (Real.sqrt (1 + β * τ))⁻¹
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let A₀ := posDefInvSqrt (popCovMatrix μ_z)
    let T₀ := thirdMomentSliceMatrix (whitenMeasure μ_z)
    let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
    let T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (zFin n ω))
    IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (∑ k : Fin p, m.ofLp k •
        (orthComplProjMatrix m).toEuclideanLin
          ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m)) -
      ((β * γ * Δ ^ 2 * τ ^ 2) •
          (orthComplProjMatrix m).toEuclideanLin
            ((Real.sqrt n • (posDefInvSqrt (sampleCovMatrix (zFin n ω)) - A₀)).toEuclideanLin m) -
        τ • (orthComplProjMatrix m).toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) +
        Δ ^ 2 • (orthComplProjMatrix m).toEuclideanLin
          (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) ^ 2 • z i.1 ω -
            (β * γ * τ ^ 2) • m)))) := by
  dsimp only
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set C₂ := popCovMatrix μ_z
  set A₀ := posDefInvSqrt C₂
  set T₀ := thirdMomentSliceMatrix (whitenMeasure μ_z)
  set Ttilde₀ := thirdMomentSliceMatrix μ_z
  set zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  set T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (zFin n ω))
  set A_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ posDefInvSqrt (sampleCovMatrix (zFin n ω))
  set Qm := orthComplProjMatrix m
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂
  have h1βτ : 0 < 1 + β * τ := by positivity
  have hΔ_sq : Δ ^ 2 = (1 + β * τ)⁻¹ := by
    dsimp only [Δ]; rw [inv_pow, Real.sq_sqrt h1βτ.le]
  have hC₂_eq : C₂ = (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂ hsum m Matrix.PosSemidef.one
  have hA₀_eq : A₀ =
      posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) := by
    change posDefInvSqrt C₂ = _
    rw [hC₂_eq]
  have hA₀_symm : A₀.IsSymm := by
    rw [hA₀_eq]; exact (posDef_one_add_smul_vecMulVec m hβ).isSymm_posDefInvSqrt
  have hQA₀ : Qm * A₀ = Qm := by
    rw [hA₀_eq]; exact orthComplProjMatrix_mul_posDefInvSqrt_eq m hβ
  obtain ⟨hA₀m, _⟩ := posDefInvSqrt_mulVec_self_sq m hβ
  have hA₀_m_lin : A₀.toEuclideanLin m = Δ • m := by
    ext i; rw [toEuclideanLin_ofLp_local, hA₀_eq, hA₀m]; rfl
  have hm_sq : ∑ k : Fin p, m.ofLp k ^ 2 = τ := by
    dsimp only [τ]; rw [← dotProduct_ofLp_self_local, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ sq (m.ofLp k)
  have hC₂m : C₂ *ᵥ m.ofLp = (1 + β * τ) • m.ofLp := by
    rw [hC₂_eq, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, dotProduct_ofLp_self_local, op_smul_eq_smul, smul_smul]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hA₀_t_mul_m (a : Fin p) : ∑ k : Fin p, m.ofLp k * A₀ k a = Δ * m.ofLp a := by
    have h1 : (A₀ *ᵥ m.ofLp) a = Δ * m.ofLp a := congrFun (hA₀_eq ▸ hA₀m) a
    rw [Matrix.mulVec, dotProduct] at h1
    calc ∑ k : Fin p, m.ofLp k * A₀ k a = ∑ k : Fin p, A₀ a k * m.ofLp k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hA₀_symm.apply k a, mul_comm]
      _ = Δ * m.ofLp a := h1
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hA := posDefInvSqrt_std_linearization hα₁ hα₂ hsum m hz
  have hA_o := posDefInvSqrt_std_sub_isLittleOInProb hα₁ hα₂ hsum m hz
  have hA_bigO := isBigOInProb_const_add_of_isLittleOInProb hA_o
  have ⟨hzbar_O, _, _⟩ := std_sampleMeanVec_orders hα₁ hα₂ hsum m hz
  have ⟨_, hrawC2_o, _⟩ := std_rawSecondMomentMatrix_orders hα₁ hα₂ hsum m hz
  have ⟨_, _, hcentT_O, hcentT_o⟩ := std_centered_slices_orders hα₁ hα₂ hsum m hz
  let rawT : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω a ↦ sampleThirdMomentSliceMatrix (zFin n ω) a
  let centT : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω a ↦ sampleThirdMomentSliceMatrix
      (fun i : Fin n ↦ zFin n ω i - sampleMeanVec (zFin n ω)) a
  have hAt_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ (A_hat n ω)ᵀ - A₀ᵀ) :=
    hA_o.of_norm_le zero_le_one (Eventually.of_forall fun _ _ ↦ by
      rw [one_mul, ← Matrix.transpose_sub, Matrix.frobenius_norm_transpose])
  have hQT_m (a : Fin p) : Qm.toEuclideanLin ((Ttilde₀ a).toEuclideanLin m) = 0 := by
    have hTm : (Ttilde₀ a).toEuclideanLin m = (β * γ * m.ofLp a * τ) • m := by
      ext i
      rw [toEuclideanLin_ofLp_local]
      dsimp only [Ttilde₀]
      rw [thirdMomentSliceMatrix_std_eq hα₁ hα₂ hsum m a, Matrix.smul_mulVec,
        Matrix.vecMulVec_mulVec, dotProduct_ofLp_self_local, op_smul_eq_smul, smul_smul]
      change (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * m.ofLp a * ‖m‖ ^ 2) * m.ofLp i = _
      simp [β, γ, τ, mul_assoc]
    rw [hTm, map_smul, toEuclideanLin_orthComplProjMatrix_self, smul_zero]
  have hQm_mulVec : Qm *ᵥ m.ofLp = 0 := by
    have h1 := congrArg WithLp.ofLp (toEuclideanLin_orthComplProjMatrix_self m)
    simpa only [toEuclideanLin_ofLp_local, WithLp.ofLp_zero] using h1
  -- Step 1: Per-slice expansion of `Qm (√n (T_hat k - T₀ k) m)`
  have hslice (k : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Qm.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m) -
        ((β * γ * Δ ^ 2 * τ * m.ofLp k) •
          Qm.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m) +
          Δ • Qm.toEuclideanLin (∑ a : Fin p, A₀ k a •
            ((Real.sqrt n • (centT n ω a - Ttilde₀ a)).toEuclideanLin m)))) := by
    let Sk_hat (n : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
      ∑ a : Fin p, A_hat n ω k a • centT n ω a
    let Sk₀ : Matrix (Fin p) (Fin p) ℝ := ∑ a : Fin p, A₀ k a • Ttilde₀ a
    have hSk_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (Sk_hat n ω - Sk₀)) := by
      have hterm_O (a : Fin p) : IsBigOInProb (fun _ : ℕ ↦ P)
          (fun n ω ↦ Real.sqrt n • (A_hat n ω k a • centT n ω a - A₀ k a • Ttilde₀ a)) := by
        have hentry_O := isBigOInProb_matrix_entry k a hA.2
        have hcentT_bigO := isBigOInProb_const_add_of_isLittleOInProb (hcentT_o a)
        refine ((hentry_O.smul hcentT_bigO).add
          ((hcentT_O a).const_smul (A₀ k a))).congr_ae_eventually
            (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_)
        simp only [smul_sub, smul_smul]; ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      refine (isBigOInProb_sum hterm_O).congr_ae_eventually
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_)
      ext i j
      simp only [Sk_hat, Sk₀, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hSk_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Sk_hat n ω - Sk₀) :=
      IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hSk_O
    have hSk₀_eq : Sk₀ = (β * γ * Δ * m.ofLp k) • Matrix.vecMulVec m.ofLp m.ofLp := by
      change ∑ a : Fin p, A₀ k a •
        thirdMomentSliceMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1) a = _
      have hsl := fun a ↦ thirdMomentSliceMatrix_std_eq hα₁ hα₂ hsum m a
      simp_rw [hsl, smul_smul, ← Finset.sum_smul]
      congr 1
      calc ∑ a : Fin p, A₀ k a * (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * m.ofLp a)
          = β * γ * ∑ a : Fin p, A₀ k a * m.ofLp a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [β, γ]; ring
        _ = β * γ * Δ * m.ofLp k := by
            have hk : (A₀ *ᵥ m.ofLp) k = Δ * m.ofLp k := congrFun (hA₀_eq ▸ hA₀m) k
            rw [Matrix.mulVec, dotProduct] at hk; rw [hk]; ring
    have hSk₀_A₀m :
        Sk₀.toEuclideanLin (A₀.toEuclideanLin m) = (β * γ * Δ ^ 2 * τ * m.ofLp k) • m := by
      rw [hSk₀_eq, hA₀_m_lin]
      ext i
      simp only [toEuclideanLin_ofLp_local, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        WithLp.ofLp_smul, dotProduct_smul, dotProduct_ofLp_self_local, op_smul_eq_smul,
        Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [τ]; ring
    have hSkAt_o : IsLittleOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ Sk_hat n ω * (A_hat n ω)ᵀ - Sk₀ * A₀ᵀ) := by
      have h1 : IsLittleOInProb (fun _ : ℕ ↦ P)
          (fun n ω ↦ (Sk_hat n ω - Sk₀) * (A_hat n ω)ᵀ) :=
        ((isLittleOInProb_norm_iff.mpr hSk_o).mul_of_isBigOInProb
          (isBigOInProb_norm_iff.mpr (isBigOInProb_matrix_transpose hA_bigO))).of_norm_le
            zero_le_one (Eventually.of_forall fun n ω ↦ by
              rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact Matrix.frobenius_norm_mul _ _)
      have h2 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Sk₀ * ((A_hat n ω)ᵀ - A₀ᵀ)) :=
        ((IsBigOInProb.const ‖Sk₀‖).mul_isLittleOInProb
          (isLittleOInProb_norm_iff.mpr hAt_o)).of_norm_le zero_le_one
            (Eventually.of_forall fun n ω ↦ by
              rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact Matrix.frobenius_norm_mul _ _)
      refine (h1.add h2).congr_eventually (Eventually.of_forall fun _ _ ↦ ?_)
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    have hrem1_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Qm.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin
          ((Sk_hat n ω * (A_hat n ω)ᵀ - Sk₀ * A₀ᵀ).toEuclideanLin m))) := by
      have hv_o := isLittleOInProb_toEuclideanLin m hSkAt_o
      have hprod_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
          (Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin
            ((Sk_hat n ω * (A_hat n ω)ᵀ - Sk₀ * A₀ᵀ).toEuclideanLin m)) :=
        ((isBigOInProb_norm_iff.mpr hA.2).mul_isLittleOInProb
          (isLittleOInProb_norm_iff.mpr hv_o)).of_norm_le zero_le_one
            (Eventually.of_forall fun _ _ ↦ by
              rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact norm_toEuclideanLin_le _ _)
      exact hprod_o.of_norm_le (norm_nonneg Qm)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)
    have hrem2a_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Qm.toEuclideanLin ((Real.sqrt n •
          (A₀ * (Sk_hat n ω - Sk₀) * ((A_hat n ω)ᵀ - A₀ᵀ))).toEuclideanLin m)) := by
      have hm1 : IsBigOInProb (fun _ : ℕ ↦ P)
          (fun n ω ↦ A₀ * (Real.sqrt n • (Sk_hat n ω - Sk₀))) :=
        isBigOInProb_matrix_mul (IsBigOInProb.const A₀) hSk_O
      have hm2 : IsLittleOInProb (fun _ : ℕ ↦ P)
          (fun n ω ↦ (A₀ * (Real.sqrt n • (Sk_hat n ω - Sk₀))) * ((A_hat n ω)ᵀ - A₀ᵀ)) :=
        ((isBigOInProb_norm_iff.mpr hm1).mul_isLittleOInProb
          (isLittleOInProb_norm_iff.mpr hAt_o)).of_norm_le zero_le_one
            (Eventually.of_forall fun _ _ ↦ by
              rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact Matrix.frobenius_norm_mul _ _)
      refine (isLittleOInProb_toEuclideanLin m hm2).of_norm_le (norm_nonneg Qm)
        (Eventually.of_forall fun n ω ↦ ?_)
      have heq : Real.sqrt n • (A₀ * (Sk_hat n ω - Sk₀) * ((A_hat n ω)ᵀ - A₀ᵀ)) =
          A₀ * (Real.sqrt n • (Sk_hat n ω - Sk₀)) * ((A_hat n ω)ᵀ - A₀ᵀ) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      rw [heq]; exact norm_toEuclideanLin_le _ _
    have hrem2b_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        ∑ a : Fin p, (Real.sqrt n * (A_hat n ω k a - A₀ k a)) •
          Qm.toEuclideanLin ((centT n ω a).toEuclideanLin m)) := by
      refine isLittleOInProb_sum fun a ↦ ?_
      have h0 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
          (Real.sqrt n * (A_hat n ω k a - A₀ k a)) •
            Qm.toEuclideanLin ((centT n ω a - Ttilde₀ a).toEuclideanLin m)) := by
        have hv_o := (isLittleOInProb_toEuclideanLin m (hcentT_o a)).of_norm_le (norm_nonneg Qm)
          (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)
        exact (isBigOInProb_matrix_entry k a hA.2).smul_isLittleOInProb hv_o
      refine h0.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
      have hlin_eq : Qm.toEuclideanLin ((centT n ω a - Ttilde₀ a).toEuclideanLin m) =
          Qm.toEuclideanLin ((centT n ω a).toEuclideanLin m) := by
        have hsub_v : (centT n ω a - Ttilde₀ a).toEuclideanLin m =
            (centT n ω a).toEuclideanLin m - (Ttilde₀ a).toEuclideanLin m := by
          ext i; simp only [PiLp.sub_apply, toEuclideanLin_ofLp_local, Matrix.sub_mulVec,
            Pi.sub_apply]
        rw [hsub_v, map_sub, hQT_m a, sub_zero]
      rw [hlin_eq]
    have halg (n : ℕ) (ω : Ω) :
        Qm.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m) -
          ((β * γ * Δ ^ 2 * τ * m.ofLp k) •
            Qm.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m) +
            Δ • Qm.toEuclideanLin (∑ a : Fin p, A₀ k a •
              ((Real.sqrt n • (centT n ω a - Ttilde₀ a)).toEuclideanLin m))) =
          Qm.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin
            ((Sk_hat n ω * (A_hat n ω)ᵀ - Sk₀ * A₀ᵀ).toEuclideanLin m)) +
          Qm.toEuclideanLin ((Real.sqrt n •
            (A₀ * (Sk_hat n ω - Sk₀) * ((A_hat n ω)ᵀ - A₀ᵀ))).toEuclideanLin m) +
          Δ • ∑ a : Fin p, (Real.sqrt n * (A_hat n ω k a - A₀ k a)) •
            Qm.toEuclideanLin ((centT n ω a).toEuclideanLin m) := by
      have hT_split :
          T_hat n ω k - T₀ k =
            (A_hat n ω - A₀) * (Sk_hat n ω * (A_hat n ω)ᵀ) +
            A₀ * (Sk_hat n ω - Sk₀) * (A_hat n ω)ᵀ +
            A₀ * Sk₀ * ((A_hat n ω)ᵀ - A₀ᵀ) := by
        dsimp only [T_hat, centT, zFin, T₀, Ttilde₀, μ_z]
        rw [whitenSample_def,
          sampleThirdMomentSliceMatrix_linear
            (fun i ↦ z i.1 ω - sampleMeanVec (fun j : Fin n ↦ z j.1 ω)) (A_hat n ω) k,
          thirdMomentSliceMatrix_whitenMeasure_std_eq hα₁ hα₂ hsum m k]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      have ht3_zero : Qm.toEuclideanLin
          ((Real.sqrt n • (A₀ * Sk₀ * ((A_hat n ω)ᵀ - A₀ᵀ))).toEuclideanLin m) = 0 := by
        ext i; rw [toEuclideanLin_ofLp_local, toEuclideanLin_ofLp_local]
        change (Qm *ᵥ ((Real.sqrt n • (A₀ * Sk₀ * ((A_hat n ω)ᵀ - A₀ᵀ))) *ᵥ m.ofLp)) i = 0
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          ← Matrix.mul_assoc Qm A₀, hQA₀, hSk₀_eq, Matrix.smul_mul, Matrix.mul_smul,
          ← Matrix.mul_assoc Qm, Matrix.mul_vecMulVec, hQm_mulVec, zero_vecMulVec, Matrix.zero_mul,
          smul_zero, Matrix.zero_mulVec, smul_zero, Pi.zero_apply]
      have ht1_eq : Qm.toEuclideanLin
          ((Real.sqrt n • ((A_hat n ω - A₀) * (Sk_hat n ω * (A_hat n ω)ᵀ))).toEuclideanLin m) -
            (β * γ * Δ ^ 2 * τ * m.ofLp k) •
              Qm.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m) =
            Qm.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin
              ((Sk_hat n ω * (A_hat n ω)ᵀ - Sk₀ * A₀ᵀ).toEuclideanLin m)) := by
        have hv : (Sk_hat n ω * (A_hat n ω)ᵀ).toEuclideanLin m =
            (Sk_hat n ω * (A_hat n ω)ᵀ - Sk₀ * A₀ᵀ).toEuclideanLin m +
              (β * γ * Δ ^ 2 * τ * m.ofLp k) • m := by
          have hSk₀A₀t : (Sk₀ * A₀ᵀ).toEuclideanLin m = (β * γ * Δ ^ 2 * τ * m.ofLp k) • m := by
            rw [hA₀_symm.eq, toEuclideanLin_mul_apply, hSk₀_A₀m]
          rw [← hSk₀A₀t]; ext i
          simp only [PiLp.add_apply, toEuclideanLin_ofLp_local, Matrix.sub_mulVec, Pi.sub_apply]
          ring
        rw [← Matrix.smul_mul, toEuclideanLin_mul_apply, hv]
        simp only [map_add, map_smul]
        module
      have ht2_eq : Qm.toEuclideanLin
          ((Real.sqrt n • (A₀ * (Sk_hat n ω - Sk₀) * A₀ᵀ)).toEuclideanLin m) -
            Δ • Qm.toEuclideanLin (∑ a : Fin p, A₀ k a •
              ((Real.sqrt n • (centT n ω a - Ttilde₀ a)).toEuclideanLin m)) =
            Δ • ∑ a : Fin p, (Real.sqrt n * (A_hat n ω k a - A₀ k a)) •
              Qm.toEuclideanLin ((centT n ω a).toEuclideanLin m) := by
        have hQA_lin (v : EuclideanSpace ℝ (Fin p)) :
            Qm.toEuclideanLin (A₀.toEuclideanLin v) = Qm.toEuclideanLin v := by
          rw [← toEuclideanLin_mul_apply, hQA₀]
        have h1 : (A₀ᵀ).toEuclideanLin m = Δ • m := by rw [hA₀_symm.eq, hA₀_m_lin]
        rw [Matrix.mul_assoc, ← Matrix.mul_smul, toEuclideanLin_mul_apply, hQA_lin,
          ← Matrix.smul_mul, toEuclideanLin_mul_apply, h1, map_smul, map_smul]
        have hSk_split : Real.sqrt n • (Sk_hat n ω - Sk₀) =
            ∑ a : Fin p, A₀ k a • (Real.sqrt n • (centT n ω a - Ttilde₀ a)) +
              ∑ a : Fin p, (Real.sqrt n * (A_hat n ω k a - A₀ k a)) • centT n ω a := by
          ext i j
          simp only [Sk_hat, Sk₀, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
            Matrix.sum_apply, smul_eq_mul, ← Finset.sum_add_distrib]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
        have hlin1 : (∑ a : Fin p, A₀ k a •
              (Real.sqrt n • (centT n ω a - Ttilde₀ a))).toEuclideanLin m =
            ∑ a : Fin p, A₀ k a •
              ((Real.sqrt n • (centT n ω a - Ttilde₀ a)).toEuclideanLin m) := by
          ext i
          simp only [toEuclideanLin_ofLp_local, Matrix.sum_mulVec, Matrix.smul_mulVec,
            WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
        have hlin2 : (∑ a : Fin p, (Real.sqrt n * (A_hat n ω k a - A₀ k a)) •
            centT n ω a).toEuclideanLin m =
            ∑ a : Fin p, (Real.sqrt n * (A_hat n ω k a - A₀ k a)) •
              ((centT n ω a).toEuclideanLin m) := by
          ext i
          simp only [toEuclideanLin_ofLp_local, Matrix.sum_mulVec, Matrix.smul_mulVec,
            WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
        have hmap_sum :
            Qm.toEuclideanLin (∑ a : Fin p, (Real.sqrt n * (A_hat n ω k a - A₀ k a)) •
              ((centT n ω a).toEuclideanLin m)) =
            ∑ a : Fin p, (Real.sqrt n * (A_hat n ω k a - A₀ k a)) •
              Qm.toEuclideanLin ((centT n ω a).toEuclideanLin m) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
        have hlin_add :
            (∑ a : Fin p, A₀ k a • (Real.sqrt n • (centT n ω a - Ttilde₀ a)) +
              ∑ a : Fin p, (Real.sqrt n * (A_hat n ω k a - A₀ k a)) • centT n ω a).toEuclideanLin
                m =
            (∑ a : Fin p, A₀ k a • (Real.sqrt n • (centT n ω a - Ttilde₀ a))).toEuclideanLin m +
              (∑ a : Fin p, (Real.sqrt n * (A_hat n ω k a - A₀ k a)) •
                centT n ω a).toEuclideanLin m := by
          ext i; simp only [PiLp.add_apply, toEuclideanLin_ofLp_local, Matrix.add_mulVec,
            Pi.add_apply]
        rw [hSk_split, hlin_add, hlin1, hlin2, map_add, hmap_sum, smul_add, add_sub_cancel_left]
      have hdecomp : Real.sqrt n • (T_hat n ω k - T₀ k) =
          Real.sqrt n • ((A_hat n ω - A₀) * (Sk_hat n ω * (A_hat n ω)ᵀ)) +
          Real.sqrt n • (A₀ * (Sk_hat n ω - Sk₀) * A₀ᵀ) +
          Real.sqrt n • (A₀ * (Sk_hat n ω - Sk₀) * ((A_hat n ω)ᵀ - A₀ᵀ)) +
          Real.sqrt n • (A₀ * Sk₀ * ((A_hat n ω)ᵀ - A₀ᵀ)) := by
        rw [hT_split, show A₀ * (Sk_hat n ω - Sk₀) * (A_hat n ω)ᵀ =
          A₀ * (Sk_hat n ω - Sk₀) * A₀ᵀ + A₀ * (Sk_hat n ω - Sk₀) * ((A_hat n ω)ᵀ - A₀ᵀ) from by
            rw [← Matrix.mul_add, add_sub_cancel]]
        simp only [smul_add]; abel
      have hT_lin : Qm.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m) =
          Qm.toEuclideanLin ((Real.sqrt n • ((A_hat n ω - A₀) *
            (Sk_hat n ω * (A_hat n ω)ᵀ))).toEuclideanLin m) +
          Qm.toEuclideanLin ((Real.sqrt n • (A₀ * (Sk_hat n ω - Sk₀) * A₀ᵀ)).toEuclideanLin m) +
          Qm.toEuclideanLin ((Real.sqrt n • (A₀ * (Sk_hat n ω - Sk₀) *
            ((A_hat n ω)ᵀ - A₀ᵀ))).toEuclideanLin m) +
          Qm.toEuclideanLin
            ((Real.sqrt n • (A₀ * Sk₀ * ((A_hat n ω)ᵀ - A₀ᵀ))).toEuclideanLin m) := by
        have hlin_add (X Y : Matrix (Fin p) (Fin p) ℝ) :
            (X + Y).toEuclideanLin m = X.toEuclideanLin m + Y.toEuclideanLin m := by
          ext i; simp only [PiLp.add_apply, toEuclideanLin_ofLp_local, Matrix.add_mulVec,
            Pi.add_apply]
        rw [hdecomp, hlin_add, hlin_add, hlin_add, map_add, map_add, map_add]
      rw [hT_lin, ht3_zero, add_zero]
      calc _ = (Qm.toEuclideanLin ((Real.sqrt n • ((A_hat n ω - A₀) *
              (Sk_hat n ω * (A_hat n ω)ᵀ))).toEuclideanLin m) -
            (β * γ * Δ ^ 2 * τ * m.ofLp k) •
              Qm.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m)) +
            (Qm.toEuclideanLin
                ((Real.sqrt n • (A₀ * (Sk_hat n ω - Sk₀) * A₀ᵀ)).toEuclideanLin m) -
            Δ • Qm.toEuclideanLin (∑ a : Fin p, A₀ k a •
              ((Real.sqrt n • (centT n ω a - Ttilde₀ a)).toEuclideanLin m))) +
            Qm.toEuclideanLin ((Real.sqrt n • (A₀ * (Sk_hat n ω - Sk₀) *
              ((A_hat n ω)ᵀ - A₀ᵀ))).toEuclideanLin m) := by abel
        _ = _ := by rw [ht1_eq, ht2_eq]; abel
    exact ((hrem1_o.add hrem2a_o).add (hrem2b_o.const_smul Δ)).congr_eventually
      (Eventually.of_forall fun n ω ↦ (halg n ω).symm)
  -- Step 2: Weighted sum over `k` and cancellation of centering terms `centT - rawT`
  have hsum_slice : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (∑ k : Fin p, m.ofLp k •
        Qm.toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m)) -
      ((β * γ * Δ ^ 2 * τ ^ 2) •
          Qm.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m) +
        Δ ^ 2 • Qm.toEuclideanLin (∑ a : Fin p, m.ofLp a •
          ((Real.sqrt n • (centT n ω a - Ttilde₀ a)).toEuclideanLin m)))) := by
    refine (isLittleOInProb_sum fun k ↦ (hslice k).const_smul (m.ofLp k)).congr_eventually
      (Eventually.of_forall fun n ω ↦ ?_)
    have hcoeff1 : ∑ k : Fin p, m.ofLp k • ((β * γ * Δ ^ 2 * τ * m.ofLp k) •
        Qm.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m)) =
        (β * γ * Δ ^ 2 * τ ^ 2) •
          Qm.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m) := by
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      calc ∑ k : Fin p, m.ofLp k * (β * γ * Δ ^ 2 * τ * m.ofLp k)
          = (β * γ * Δ ^ 2 * τ) * ∑ k : Fin p, m.ofLp k ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = β * γ * Δ ^ 2 * τ ^ 2 := by rw [hm_sq]; ring
    have hcoeff2 : ∑ k : Fin p, m.ofLp k • (Δ • Qm.toEuclideanLin (∑ a : Fin p, A₀ k a •
          ((Real.sqrt n • (centT n ω a - Ttilde₀ a)).toEuclideanLin m))) =
        Δ ^ 2 • Qm.toEuclideanLin (∑ a : Fin p, m.ofLp a •
          ((Real.sqrt n • (centT n ω a - Ttilde₀ a)).toEuclideanLin m)) := by
      let w : Fin p → EuclideanSpace ℝ (Fin p) :=
        fun a ↦ (Real.sqrt n • (centT n ω a - Ttilde₀ a)).toEuclideanLin m
      change ∑ k : Fin p, m.ofLp k • (Δ • Qm.toEuclideanLin (∑ a : Fin p, A₀ k a • w a)) =
        Δ ^ 2 • Qm.toEuclideanLin (∑ a : Fin p, m.ofLp a • w a)
      have hcomm (k : Fin p) : m.ofLp k • (Δ • Qm.toEuclideanLin (∑ a : Fin p, A₀ k a • w a)) =
          Δ • Qm.toEuclideanLin (∑ a : Fin p, (m.ofLp k * A₀ k a) • w a) := by
        rw [smul_comm, ← map_smul, Finset.smul_sum]
        congr 2; exact Finset.sum_congr rfl fun a _ ↦ smul_smul _ _ _
      simp_rw [hcomm, ← Finset.smul_sum, ← map_sum]
      rw [Finset.sum_comm]
      have hinner (a : Fin p) : ∑ k : Fin p, (m.ofLp k * A₀ k a) • w a =
          Δ • (m.ofLp a • w a) := by
        rw [← Finset.sum_smul, hA₀_t_mul_m a, ← smul_smul]
      simp_rw [hinner, ← Finset.smul_sum, map_smul, smul_smul, ← sq]
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [smul_sub, smul_add],
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hcoeff1, hcoeff2]
  have hraw_id (n : ℕ) (ω : Ω) :
      ∑ a : Fin p, m.ofLp a • ((Real.sqrt n • (rawT n ω a - Ttilde₀ a)).toEuclideanLin m) =
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) ^ 2 • z i.1 ω -
          (β * γ * τ ^ 2) • m) := by
    ext r
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      toEuclideanLin_ofLp_local, Matrix.mulVec, dotProduct]
    have hentry (a s : Fin p) :
        (Real.sqrt n • (rawT n ω a - Ttilde₀ a)) r s =
          Real.sqrt n * (rawT n ω a r s - Ttilde₀ a r s) := rfl
    simp_rw [hentry]
    have hTtilde_r (a s : Fin p) :
        Ttilde₀ a r s = β * γ * m.ofLp a * (m.ofLp r * m.ofLp s) := by
      change thirdMomentSliceMatrix
        (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1) a r s = _
      rw [thirdMomentSliceMatrix_std_eq hα₁ hα₂ hsum m a]
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      dsimp only [β, γ]
    have h1 : ∑ a : Fin p, m.ofLp a * (Real.sqrt n * ∑ s : Fin p, rawT n ω a r s * m.ofLp s) =
        Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (∑ j : Fin p, m.ofLp j * (z i.1 ω).ofLp j) ^ 2 * (z i.1 ω).ofLp r) := by
      have h1a :
          ∑ a : Fin p, m.ofLp a * (Real.sqrt n * ∑ s : Fin p, rawT n ω a r s * m.ofLp s) =
            ∑ a : Fin p, ∑ s : Fin p, ∑ i : Fin n,
              Real.sqrt n * ((n : ℝ)⁻¹ * ((m.ofLp a * (z i.1 ω).ofLp a) *
                (m.ofLp s * (z i.1 ω).ofLp s) * (z i.1 ω).ofLp r)) := by
        simp only [rawT, sampleThirdMomentSliceMatrix_apply, zFin, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦
          Finset.sum_congr rfl fun i _ ↦ by ring
      have h1b :
          Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n,
              (∑ j : Fin p, m.ofLp j * (z i.1 ω).ofLp j) ^ 2 * (z i.1 ω).ofLp r) =
            ∑ i : Fin n, ∑ a : Fin p, ∑ s : Fin p,
              Real.sqrt n * ((n : ℝ)⁻¹ * ((m.ofLp a * (z i.1 ω).ofLp a) *
                (m.ofLp s * (z i.1 ω).ofLp s) * (z i.1 ω).ofLp r)) := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun s _ ↦ by ring
      calc ∑ a : Fin p, m.ofLp a * (Real.sqrt n * ∑ s : Fin p, rawT n ω a r s * m.ofLp s)
          = ∑ a : Fin p, ∑ s : Fin p, ∑ i : Fin n,
              Real.sqrt n * ((n : ℝ)⁻¹ * ((m.ofLp a * (z i.1 ω).ofLp a) *
                (m.ofLp s * (z i.1 ω).ofLp s) * (z i.1 ω).ofLp r)) := h1a
        _ = ∑ a : Fin p, ∑ i : Fin n, ∑ s : Fin p,
              Real.sqrt n * ((n : ℝ)⁻¹ * ((m.ofLp a * (z i.1 ω).ofLp a) *
                (m.ofLp s * (z i.1 ω).ofLp s) * (z i.1 ω).ofLp r)) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ i : Fin n, ∑ a : Fin p, ∑ s : Fin p,
              Real.sqrt n * ((n : ℝ)⁻¹ * ((m.ofLp a * (z i.1 ω).ofLp a) *
                (m.ofLp s * (z i.1 ω).ofLp s) * (z i.1 ω).ofLp r)) := Finset.sum_comm
        _ = Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n,
              (∑ j : Fin p, m.ofLp j * (z i.1 ω).ofLp j) ^ 2 * (z i.1 ω).ofLp r) := h1b.symm
    have h2 : ∑ a : Fin p, m.ofLp a * (Real.sqrt n * ∑ s : Fin p, Ttilde₀ a r s * m.ofLp s) =
        Real.sqrt n * (β * γ * τ ^ 2 * m.ofLp r) := by
      simp_rw [hTtilde_r]
      calc ∑ a : Fin p, m.ofLp a * (Real.sqrt n * ∑ s : Fin p,
            β * γ * m.ofLp a * (m.ofLp r * m.ofLp s) * m.ofLp s)
          = Real.sqrt n * (β * γ * (∑ a : Fin p, m.ofLp a ^ 2) *
              (∑ s : Fin p, m.ofLp s ^ 2) * m.ofLp r) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        _ = Real.sqrt n * (β * γ * τ ^ 2 * m.ofLp r) := by rw [hm_sq]; ring
    calc ∑ a : Fin p, m.ofLp a * ∑ s : Fin p, Real.sqrt n * (rawT n ω a r s - Ttilde₀ a r s) *
          m.ofLp s
        = (∑ a : Fin p, m.ofLp a * (Real.sqrt n * ∑ s : Fin p, rawT n ω a r s * m.ofLp s)) -
          (∑ a : Fin p, m.ofLp a * (Real.sqrt n * ∑ s : Fin p, Ttilde₀ a r s * m.ofLp s)) := by
          simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          refine congrArg₂ (· - ·) ?_ ?_ <;>
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = _ := by rw [h1, h2]; ring
  have hcent_id {n : ℕ} (hn : 0 < n) (ω : Ω) :
      ∑ a : Fin p, m.ofLp a • ((Real.sqrt n • (centT n ω a - rawT n ω a)).toEuclideanLin m) =
        (-2 * ⟪m, Real.sqrt n • sampleMeanVec (zFin n ω)⟫) •
          ((rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m) -
        (m.ofLp ⬝ᵥ (rawSecondMomentMatrix (zFin n ω) *ᵥ m.ofLp)) •
          (Real.sqrt n • sampleMeanVec (zFin n ω)) +
        (2 * ⟪m, sampleMeanVec (zFin n ω)⟫ * ⟪m, Real.sqrt n • sampleMeanVec (zFin n ω)⟫) •
          sampleMeanVec (zFin n ω) := by
    set rawC2 := rawSecondMomentMatrix (zFin n ω)
    set zb := sampleMeanVec (zFin n ω)
    ext r
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, toEuclideanLin_ofLp_local, Matrix.mulVec,
      dotProduct, inner_eq_dotProduct_local, WithLp.ofLp_smul]
    have hdiff (a s : Fin p) : (Real.sqrt n • (centT n ω a - rawT n ω a)) r s =
        Real.sqrt n * (-(rawC2 r a * zb.ofLp s + rawC2 r s * zb.ofLp a +
          zb.ofLp r * rawC2 a s) + 2 * (zb.ofLp r * zb.ofLp a * zb.ofLp s)) := by
      change Real.sqrt n * (centT n ω a r s - rawT n ω a r s) = _
      rw [sampleThirdMomentSliceMatrix_cent_sub_raw_apply hn (zFin n ω) a r s]
    set S1 := ∑ x : Fin p, rawC2 r x * m.ofLp x
    set S2 := ∑ x : Fin p, m.ofLp x * (Real.sqrt n * zb.ofLp x)
    set S3 := ∑ a : Fin p, m.ofLp a * ∑ s : Fin p, rawC2 a s * m.ofLp s
    set S4 := ∑ x : Fin p, m.ofLp x * zb.ofLp x
    have ht1 : ∑ a : Fin p, ∑ s : Fin p,
        -(m.ofLp a * Real.sqrt n * rawC2 r a * zb.ofLp s * m.ofLp s) = -(S1 * S2) := by
      simp_rw [Finset.sum_neg_distrib]
      congr 1; dsimp only [S1, S2]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    have ht2 : ∑ a : Fin p, ∑ s : Fin p,
        -(m.ofLp a * Real.sqrt n * rawC2 r s * zb.ofLp a * m.ofLp s) = -(S2 * S1) := by
      simp_rw [Finset.sum_neg_distrib]
      congr 1; dsimp only [S1, S2]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    have ht3 : ∑ a : Fin p, ∑ s : Fin p,
        -(m.ofLp a * Real.sqrt n * zb.ofLp r * rawC2 a s * m.ofLp s) =
        -(S3 * (Real.sqrt n * zb.ofLp r)) := by
      simp only [← Finset.sum_neg_distrib, S3, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have ht4 : ∑ a : Fin p, ∑ s : Fin p,
        2 * (m.ofLp a * Real.sqrt n * zb.ofLp r * zb.ofLp a * zb.ofLp s * m.ofLp s) =
        2 * S4 * S2 * zb.ofLp r := by
      simp only [S4, S2, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hL : ∑ a : Fin p, m.ofLp a * ∑ s : Fin p,
        (Real.sqrt n • (centT n ω a - rawT n ω a)) r s * m.ofLp s =
        -(S1 * S2) - (S2 * S1) - S3 * (Real.sqrt n * zb.ofLp r) +
          2 * S4 * S2 * zb.ofLp r := by
      calc ∑ a : Fin p, m.ofLp a * ∑ s : Fin p,
            (Real.sqrt n • (centT n ω a - rawT n ω a)) r s * m.ofLp s
          = ∑ a : Fin p, ∑ s : Fin p,
              (-(m.ofLp a * Real.sqrt n * rawC2 r a * zb.ofLp s * m.ofLp s) +
                -(m.ofLp a * Real.sqrt n * rawC2 r s * zb.ofLp a * m.ofLp s) +
                -(m.ofLp a * Real.sqrt n * zb.ofLp r * rawC2 a s * m.ofLp s) +
                2 * (m.ofLp a * Real.sqrt n * zb.ofLp r * zb.ofLp a * zb.ofLp s * m.ofLp s)) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            rw [hdiff a s]; ring
        _ = (∑ a : Fin p, ∑ s : Fin p,
              -(m.ofLp a * Real.sqrt n * rawC2 r a * zb.ofLp s * m.ofLp s)) +
            (∑ a : Fin p, ∑ s : Fin p,
              -(m.ofLp a * Real.sqrt n * rawC2 r s * zb.ofLp a * m.ofLp s)) +
            (∑ a : Fin p, ∑ s : Fin p,
              -(m.ofLp a * Real.sqrt n * zb.ofLp r * rawC2 a s * m.ofLp s)) +
            ∑ a : Fin p, ∑ s : Fin p,
              2 * (m.ofLp a * Real.sqrt n * zb.ofLp r * zb.ofLp a * zb.ofLp s * m.ofLp s) := by
            simp only [Finset.sum_add_distrib]
        _ = -(S1 * S2) - (S2 * S1) - S3 * (Real.sqrt n * zb.ofLp r) +
              2 * S4 * S2 * zb.ofLp r := by rw [ht1, ht2, ht3, ht4]; ring
    have h_mv :
        ∑ x : Fin p, m.ofLp x * (Real.sqrt n * ∑ s : Fin p, (centT n ω x - rawT n ω x) r s *
          m.ofLp s) =
          ∑ a : Fin p, m.ofLp a * ∑ s : Fin p,
            (Real.sqrt n • (centT n ω a - rawT n ω a)) r s * m.ofLp s := by
      refine Finset.sum_congr rfl fun a _ ↦ congrArg (m.ofLp a * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change Real.sqrt n * ((centT n ω a - rawT n ω a) r s * m.ofLp s) =
        (Real.sqrt n * (centT n ω a - rawT n ω a) r s) * m.ofLp s
      ring
    rw [h_mv, hL]
    change _ = -2 * S2 * S1 - S3 * (Real.sqrt n * zb.ofLp r) + 2 * S4 * S2 * zb.ofLp r
    ring
  have hcent_orth_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Δ ^ 2 • Qm.toEuclideanLin (∑ a : Fin p, m.ofLp a •
        ((Real.sqrt n • (centT n ω a - rawT n ω a)).toEuclideanLin m)) +
      τ • Qm.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω))) := by
    have hm_zb_O : IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ ⟪m, Real.sqrt n • sampleMeanVec (zFin n ω)⟫) :=
      hzbar_O.continuousLinearMap_comp (innerSL ℝ m)
    have h1_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (-2 * ⟪m, Real.sqrt n • sampleMeanVec (zFin n ω)⟫) •
          Qm.toEuclideanLin ((rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m)) := by
      have hv_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
          Qm.toEuclideanLin ((rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m)) := by
        have hv0 := (isLittleOInProb_toEuclideanLin m hrawC2_o).of_norm_le (norm_nonneg Qm)
          (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)
        refine hv0.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
        have hCm : C₂.toEuclideanLin m = (1 + β * τ) • m := by
          ext i; rw [toEuclideanLin_ofLp_local, hC₂m]; rfl
        have hsub : (rawSecondMomentMatrix (zFin n ω) - C₂).toEuclideanLin m =
            (rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m - C₂.toEuclideanLin m := by
          ext i; simp only [PiLp.sub_apply, toEuclideanLin_ofLp_local, Matrix.sub_mulVec,
            Pi.sub_apply]
        rw [hsub, map_sub, hCm, map_smul, toEuclideanLin_orthComplProjMatrix_self, smul_zero,
          sub_zero]
      exact (hm_zb_O.const_smul (-2)).smul_isLittleOInProb hv_o
    have hQm_zb_O : IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ Qm.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω))) :=
      hzbar_O.of_norm_le (norm_nonneg Qm)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)
    have h2_err_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (m.ofLp ⬝ᵥ ((rawSecondMomentMatrix (zFin n ω) - C₂) *ᵥ m.ofLp)) •
          Qm.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω))) :=
      (isLittleOInProb_dotProduct_mulVec m m hrawC2_o).smul_of_isBigOInProb hQm_zb_O
    have h3_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (2 * ⟪m, sampleMeanVec (zFin n ω)⟫ * ⟪m, Real.sqrt n • sampleMeanVec (zFin n ω)⟫) •
          Qm.toEuclideanLin (sampleMeanVec (zFin n ω))) := by
      have ⟨_, hzbar_o, _⟩ := std_sampleMeanVec_orders hα₁ hα₂ hsum m hz
      have hsc_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
          2 * ⟪m, sampleMeanVec (zFin n ω)⟫ * ⟪m, Real.sqrt n • sampleMeanVec (zFin n ω)⟫) :=
        ((hzbar_o.continuousLinearMap_comp (innerSL ℝ m)).const_smul 2).mul_of_isBigOInProb
          hm_zb_O
      have hQm_o : IsBigOInProb (fun _ : ℕ ↦ P)
          (fun n ω ↦ Qm.toEuclideanLin (sampleMeanVec (zFin n ω))) :=
        IsBigOInProb.of_isLittleOInProb
          (hzbar_o.of_norm_le (norm_nonneg Qm)
            (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _))
      exact hsc_o.smul_of_isBigOInProb hQm_o
    refine (((h1_o.sub h2_err_o).add h3_o).const_smul (Δ ^ 2)).congr_eventually
      ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_)
    have hm_C₂m : m.ofLp ⬝ᵥ (C₂ *ᵥ m.ofLp) = (1 + β * τ) * τ := by
      rw [hC₂m, dotProduct_smul, smul_eq_mul, dotProduct_ofLp_self_local]
    have hdot_split : m.ofLp ⬝ᵥ (rawSecondMomentMatrix (zFin n ω) *ᵥ m.ofLp) =
        m.ofLp ⬝ᵥ ((rawSecondMomentMatrix (zFin n ω) - C₂) *ᵥ m.ofLp) + (1 + β * τ) * τ := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hm_C₂m]; ring
    have hΔ2_tau : Δ ^ 2 * ((1 + β * τ) * τ) = τ := by
      rw [hΔ_sq]; field_simp [h1βτ.ne']
    have hcent_map :
        Qm.toEuclideanLin (∑ a : Fin p, m.ofLp a •
            ((Real.sqrt n • (centT n ω a - rawT n ω a)).toEuclideanLin m)) =
        (-2 * ⟪m, Real.sqrt n • sampleMeanVec (zFin n ω)⟫) •
            Qm.toEuclideanLin ((rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m) -
          (m.ofLp ⬝ᵥ ((rawSecondMomentMatrix (zFin n ω) - C₂) *ᵥ m.ofLp)) •
            Qm.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) -
          ((1 + β * τ) * τ) • Qm.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) +
          (2 * ⟪m, sampleMeanVec (zFin n ω)⟫ * ⟪m, Real.sqrt n • sampleMeanVec (zFin n ω)⟫) •
            Qm.toEuclideanLin (sampleMeanVec (zFin n ω)) := by
      rw [hcent_id hn ω, hdot_split, map_add, map_sub,
        map_smul Qm.toEuclideanLin (-2 * ⟪m, Real.sqrt n • sampleMeanVec (zFin n ω)⟫),
        map_smul Qm.toEuclideanLin (_ + (1 + β * τ) * τ),
        map_smul Qm.toEuclideanLin
          (2 * ⟪m, sampleMeanVec (zFin n ω)⟫ * ⟪m, Real.sqrt n • sampleMeanVec (zFin n ω)⟫),
        add_smul]
      abel
    rw [hcent_map]
    simp only [smul_add, smul_sub, smul_smul]
    rw [hΔ2_tau]
    abel
  refine (hsum_slice.add hcent_orth_o).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
  have hsplit_cent :
      ∑ a : Fin p, m.ofLp a • ((Real.sqrt n • (centT n ω a - Ttilde₀ a)).toEuclideanLin m) =
        ∑ a : Fin p, m.ofLp a • ((Real.sqrt n • (centT n ω a - rawT n ω a)).toEuclideanLin m) +
        ∑ a : Fin p, m.ofLp a • ((Real.sqrt n • (rawT n ω a - Ttilde₀ a)).toEuclideanLin m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← smul_add]; congr 1
    ext i; simp only [PiLp.add_apply, toEuclideanLin_ofLp_local, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsplit_cent, map_add, hraw_id n ω, smul_add]
  abel

end ThirdMomentSliceOrders

end Papers.arxiv_2508_02412
