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

public import Papers.arxiv_2508_02412.MethodOfMomentsLinearization
public import Papers.arxiv_2508_02412.AffineEquivariance

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Limiting Distribution of the Normalized Method-of-Moments Discriminant Estimator

This module formalizes Section 2 and Section 8.1 (`lines 1088–1100`)
of Una Radojičić, Klaus Nordhausen, and Joni Virta, *Unsupervised linear discrimination using
skewness*, `arXiv:2508.02412v1`:

* `momAsympOmega1`, `momAsympOmega2`, `momAsympCov`: scalar prefactors `ω₁, ω₂` and limiting
  covariance matrix `Υ_M` in Theorem `\label{theo:limiting_1}`.
* `momAsympCov_eq_quadForm`: algebraic sandwich collapse of the 9-block joint covariance
  `J_M Θ J_Mᵀ` projected by `‖θ‖⁻¹ Q_θ` onto `Υ_M`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2508.02412v1`), Section 2
(`lines 136–143`) and Section 8.1 (`lines 1088–1100`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Kronecker Matrix.Norms.Frobenius NNReal RealInnerProductSpace


/-! ### 4. Limiting Distribution of the Normalized Estimator -/

section LimitingDistribution

/-- Scalar prefactor
$\omega_1 := \frac{(1 + \beta\tau)^2}{\|\mathbf{h}\|^4 \beta^2 (1 - 4\beta)
  \|\boldsymbol{\theta}\|^2}$
in Theorem `\label{theo:limiting_1}` (`main.tex` line 141). -/
noncomputable def momAsympOmega1 {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  let β := mixtureBeta α₁ α₂
  let τ := mahalanobisTau h S
  let θ := discriminantDir h S
  (1 + β * τ) ^ 2 / (‖h‖ ^ 4 * β ^ 2 * (1 - 4 * β) * ‖θ‖ ^ 2)

theorem momAsympOmega1_def {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    momAsympOmega1 α₁ α₂ h S =
      (1 + mixtureBeta α₁ α₂ * mahalanobisTau h S) ^ 2 /
        (‖h‖ ^ 4 * mixtureBeta α₁ α₂ ^ 2 * (1 - 4 * mixtureBeta α₁ α₂) *
          ‖discriminantDir h S‖ ^ 2) := by
  unfold momAsympOmega1; rfl

/-- Scalar prefactor
$\omega_2 := 2\mathrm{tr}(\boldsymbol{\Sigma}^2) +
  4\beta\mathbf{h}^\top\boldsymbol{\Sigma}\mathbf{h} +
  \beta(1 - 4\beta)\|\mathbf{h}\|^4$
in Theorem `\label{theo:limiting_1}` (`main.tex` line 141). -/
noncomputable def momAsympOmega2 {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  let β := mixtureBeta α₁ α₂
  2 * (S ^ 2).trace + 4 * β * (h.ofLp ⬝ᵥ (S *ᵥ h.ofLp)) + β * (1 - 4 * β) * ‖h‖ ^ 4

theorem momAsympOmega2_def {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    momAsympOmega2 α₁ α₂ h S =
      2 * (S ^ 2).trace + 4 * mixtureBeta α₁ α₂ * (h.ofLp ⬝ᵥ (S *ᵥ h.ofLp)) +
        mixtureBeta α₁ α₂ * (1 - 4 * mixtureBeta α₁ α₂) * ‖h‖ ^ 4 := by
  unfold momAsympOmega2; rfl

/-- Limiting covariance matrix
$\boldsymbol{\Upsilon}_{\mathrm{M}} :=
  \left\{\omega_1\omega_2 - \frac{\tau(1 + \beta\tau)}{\|\boldsymbol{\theta}\|^2}\right\}
    \mathbf{Q}_{\boldsymbol{\theta}}\boldsymbol{\Sigma}^{-1}\mathbf{Q}_{\boldsymbol{\theta}} +
  4\omega_1\mathbf{Q}_{\boldsymbol{\theta}}(\boldsymbol{\Sigma} + \beta\mathbf{h}\mathbf{h}^\top)
    \mathbf{Q}_{\boldsymbol{\theta}}$
of $\sqrt{n}(\hat{\boldsymbol{\theta}}_{\mathrm{M}}/\|\hat{\boldsymbol{\theta}}_{\mathrm{M}}\| -
  \boldsymbol{\theta}/\|\boldsymbol{\theta}\|)$ in Theorem `\label{theo:limiting_1}`. -/
noncomputable def momAsympCov {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let β := mixtureBeta α₁ α₂
  let τ := mahalanobisTau h S
  let θ := discriminantDir h S
  let Qθ := orthComplProjMatrix θ
  let ω₁ := momAsympOmega1 α₁ α₂ h S
  let ω₂ := momAsympOmega2 α₁ α₂ h S
  (ω₁ * ω₂ - τ * (1 + β * τ) / ‖θ‖ ^ 2) • (Qθ * S⁻¹ * Qθ) +
    (4 * ω₁) • (Qθ * (S + β • Matrix.vecMulVec h.ofLp h.ofLp) * Qθ)

theorem momAsympCov_def {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    momAsympCov α₁ α₂ h S =
      (momAsympOmega1 α₁ α₂ h S * momAsympOmega2 α₁ α₂ h S -
        mahalanobisTau h S * (1 + mixtureBeta α₁ α₂ * mahalanobisTau h S) /
          ‖discriminantDir h S‖ ^ 2) •
        (orthComplProjMatrix (discriminantDir h S) * S⁻¹ *
          orthComplProjMatrix (discriminantDir h S)) +
      (4 * momAsympOmega1 α₁ α₂ h S) •
        (orthComplProjMatrix (discriminantDir h S) *
          (S + mixtureBeta α₁ α₂ • Matrix.vecMulVec h.ofLp h.ofLp) *
          orthComplProjMatrix (discriminantDir h S)) := by
  unfold momAsympCov; rfl

/-- Delta-method covariance collapse
$\mathbf{D}\boldsymbol{\Theta}\mathbf{D}^\top = \boldsymbol{\Upsilon}_{\mathrm{M}}$ where
$\mathbf{D} = \|\boldsymbol{\theta}\|^{-1}\mathbf{Q}_{\boldsymbol{\theta}}\mathbf{J}_{\mathrm{M}}$.
-/
theorem momAsympCov_eq_quadForm {p : ℕ} {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let θ := discriminantDir h S
    let D := (‖θ‖⁻¹ • orthComplProjMatrix θ) * momSampleLinearizationMatrix β γ h S
    D * momJointLimitingCov α₁ α₂ h S * Dᵀ = momAsympCov α₁ α₂ h S := by
  dsimp only
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set θ := discriminantDir h S
  set τ := mahalanobisTau h S
  set Qθ := orthComplProjMatrix θ
  set R := Qθ * S⁻¹
  set H := Matrix.vecMulVec h.ofLp h.ofLp
  set B := momCenteringMatrix α₁ α₂ h S
  set V := momMomentBlockMatrix α₁ α₂ h S
  set M := momJointInfluenceMatrix α₁ α₂ h S
  set J := momSampleLinearizationMatrix β γ h S
  set D := (‖θ‖⁻¹ • Qθ) * J
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  have hβ : 0 < β := mixtureBeta_pos hα₂ hα
  have hγ : 0 < γ := mixtureGamma_pos hα
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hS_symm : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian
  have hS_det_unit : IsUnit S.det := hS.det_pos.ne'.isUnit
  have hSinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hS_det_unit
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS_det_unit
  have hθ_vec : S⁻¹ *ᵥ h.ofLp = θ.ofLp := by
    ext i; simp [θ, discriminantDir_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hSθ : S *ᵥ θ.ofLp = h.ofLp := by
    rw [← hθ_vec, Matrix.mulVec_mulVec, hS_mul_inv, Matrix.one_mulVec]
  have hRh_vec : R *ᵥ h.ofLp = 0 := by
    dsimp only [R]; rw [← Matrix.mulVec_mulVec, hθ_vec]; exact orthComplProjMatrix_mulVec_self θ
  have hRH : R * H = 0 := by
    dsimp only [H]; rw [Matrix.mul_vecMulVec, hRh_vec, zero_vecMulVec]
  have hHRt : H * Rᵀ = 0 := by
    rw [← transpose_inj, transpose_zero, transpose_mul, transpose_transpose,
      transpose_vecMulVec]; exact hRH
  have hRS : R * S = Qθ := by rw [Matrix.mul_assoc, hSinv_mul, Matrix.mul_one]
  have hSRt : S * Rᵀ = Qθ := by
    rw [transpose_mul, hSinv_symm, transpose_orthComplProjMatrix, ← Matrix.mul_assoc,
      hS_mul_inv, Matrix.one_mul]
  have hQθRt : Qθ * Rᵀ = Qθ * S⁻¹ * Qθ := by
    rw [transpose_mul, hSinv_symm, transpose_orthComplProjMatrix, Matrix.mul_assoc]
  have hRSRt : R * S * Rᵀ = Qθ * S⁻¹ * Qθ := by rw [hRS, hQθRt]
  have hRS2Rt : R * (S * S) * Rᵀ = Qθ := by
    calc R * (S * S) * Rᵀ = (R * S) * (S * Rᵀ) := by simp only [Matrix.mul_assoc]
      _ = Qθ * Qθ := by rw [hRS, hSRt]
      _ = Qθ := orthComplProjMatrix_mul_self θ
  have hRS3Rt : R * (S * S * S) * Rᵀ = Qθ * S * Qθ := by
    calc R * (S * S * S) * Rᵀ = (R * S) * S * (S * Rᵀ) := by simp only [Matrix.mul_assoc]
      _ = Qθ * S * Qθ := by rw [hRS, hSRt]
  have hRSHSRt : R * (S * H * S) * Rᵀ = Qθ * H * Qθ := by
    calc R * (S * H * S) * Rᵀ = (R * S) * H * (S * Rᵀ) := by simp only [Matrix.mul_assoc]
      _ = Qθ * H * Qθ := by rw [hRS, hSRt]
  -- Simplify `D`:
  set c₃_scale : ℝ := (1 + β * τ) / (‖θ‖ * β * γ * ‖h‖ ^ 2)
  have hD_apply (i : Fin p) (a : (Fin p × Fin p) ⊕ Fin p) :
      D i a = match a with
        | Sum.inl kl => -(‖θ‖⁻¹ * R i kl.2 * θ.ofLp kl.1)
        | Sum.inr j => c₃_scale * R i j := by
    dsimp only [D]
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rcases a with kl | j
    · simp only [J, momSampleLinearizationMatrix_def, Matrix.mul_apply, Matrix.of_apply,
        mul_neg, Finset.sum_neg_distrib]
      rw [neg_inj]
      have hR_apply : R i kl.2 = ∑ x : Fin p, Qθ i x * S⁻¹ x kl.2 := by
        dsimp only [R]; rw [Matrix.mul_apply]
      rw [hR_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    · have hc3_scalar :
          β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) *
            ‖(β * γ * ‖h‖ ^ 2) • h‖ ^ (-(2 : ℝ) / 3) =
            (β * γ * ‖h‖ ^ 2)⁻¹ := by
        have hnc₃ : ‖(β * γ * ‖h‖ ^ 2) • h‖ = β * γ * ‖h‖ ^ 3 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
        rw [hnc₃, Real.mul_rpow (mul_nonneg hβ.le hγ.le) (pow_nonneg hh_pos.le 3),
          Real.mul_rpow hβ.le hγ.le, ← Real.rpow_natCast ‖h‖ 3, ← Real.rpow_mul hh_pos.le]
        have h1 : β ^ (-(1 : ℝ) / 3) * β ^ (-(2 : ℝ) / 3) = β⁻¹ := by
          rw [← Real.rpow_add hβ, ← Real.rpow_neg_one]; norm_num
        have h2 : γ ^ (-(1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) = γ⁻¹ := by
          rw [← Real.rpow_add hγ, ← Real.rpow_neg_one]; norm_num
        have h3 : ‖h‖ ^ ((3 : ℕ) * (-(2 : ℝ) / 3)) = (‖h‖ ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_neg hh_pos.le]; norm_num
        calc β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) *
              (β ^ (-(2 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖h‖ ^ ((3 : ℕ) * (-(2 : ℝ) / 3)))
            = (β ^ (-(1 : ℝ) / 3) * β ^ (-(2 : ℝ) / 3)) *
                (γ ^ (-(1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3)) *
                ‖h‖ ^ ((3 : ℕ) * (-(2 : ℝ) / 3)) := by ring
          _ = β⁻¹ * γ⁻¹ * (‖h‖ ^ 2)⁻¹ := by rw [h1, h2, h3]
          _ = (β * γ * ‖h‖ ^ 2)⁻¹ := by ring
      have hQθ_kill :
          Qθ * (((1 + β * τ) • S⁻¹ + β • Matrix.vecMulVec θ.ofLp θ.ofLp) *
            momThirdMomentJacobian β γ h ((β * γ * ‖h‖ ^ 2) • h)) =
            ((1 + β * τ) / (β * γ * ‖h‖ ^ 2)) • R := by
        rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
          orthComplProjMatrix_mul_vecMulVec_self_left, smul_zero, add_zero,
          momThirdMomentJacobian_def, hc3_scalar, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
          show Qθ * S⁻¹ * Matrix.vecMulVec h.ofLp h.ofLp = R * H from rfl,
          hRH, smul_zero, sub_zero, div_eq_mul_inv, mul_comm (β * γ * ‖h‖ ^ 2)⁻¹]
      have hentry := congrFun (congrFun hQθ_kill i) j
      simp only [J, momSampleLinearizationMatrix_def, Matrix.mul_apply, Matrix.of_apply]
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hentry
      dsimp only [θ, τ, c₃_scale] at hentry ⊢
      rw [hentry]
      ring
  -- Compute `K := D * M`:
  set c_B : ℝ := S.trace + β * ‖h‖ ^ 2
  have hRB : R * B = (2 : ℝ) • Qθ + c_B • R := by
    rw [show B = (2 : ℝ) • S + (2 * β) • H + c_B • 1 from momCenteringMatrix_def α₁ α₂ h S,
      Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      hRS, hRH, smul_zero, add_zero, Matrix.mul_one]
  set K : Matrix (Fin p) (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) ℝ := D * M
  have hK_apply (i : Fin p) (b : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :
      K i b = match b with
        | Sum.inl j => -(c₃_scale * ((2 : ℝ) • Qθ + c_B • R) i j)
        | Sum.inr (Sum.inl kl) => -(‖θ‖⁻¹ * R i kl.2 * θ.ofLp kl.1)
        | Sum.inr (Sum.inr j) => c₃_scale * R i j := by
    simp only [K, Matrix.mul_apply, Fintype.sum_sum_type, hD_apply]
    dsimp only [M]
    rw [momJointInfluenceMatrix_def]
    simp only [Matrix.of_apply]
    rcases b with j | (kl | j)
    · simp only [mul_zero, Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib]
      have hRB_ij := congrFun (congrFun hRB i) j
      simp only [Matrix.mul_apply, B] at hRB_ij
      rw [neg_inj, ← hRB_ij, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, add_zero]
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, zero_add]
  -- Evaluate `D * momJointLimitingCov * Dᵀ = K * V * Kᵀ` entrywise:
  have hgoal : D * momJointLimitingCov α₁ α₂ h S * Dᵀ = K * V * Kᵀ := by
    simp only [K, momJointLimitingCov_def, V, M, transpose_mul, Matrix.mul_assoc]
  rw [hgoal]
  ext i j
  -- Use `V` blocks from `MixtureMoments.lean` and reduce every block pairing to
  -- `{Qθ*S⁻¹*Qθ, Qθ, Qθ*S*Qθ, Qθ*H*Qθ}`:
  have hV11 : popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) = S + β • H :=
    cov_x hα₁ hα₂.le hsum h hS.posSemidef
  have hV12 := cov_x_kronecker hα₁ hα₂.le hsum h hS.posSemidef
  have hV13 := cov_x_normSq_smul hα₁ hα₂.le hsum h hS.posSemidef
  have hV22 := cov_kronecker_self hα₁ hα₂.le hsum h hS.posSemidef
  have hV23 := cov_kronecker_normSq_smul hα₁ hα₂.le hsum h hS.posSemidef
  have hV33 := cov_normSq_smul_self hα₁ hα₂.le hsum h hS.posSemidef
  -- Helper zero-vanishing sums from `R *ᵥ h = 0`:
  have hsum_Rh (r : Fin p) : ∑ s : Fin p, R r s * h.ofLp s = 0 := congrFun hRh_vec r
  have hsum_hR (r : Fin p) : ∑ s : Fin p, h.ofLp s * R r s = 0 := by
    simpa only [mul_comm] using hsum_Rh r
  have hsum_θh : ∑ k : Fin p, θ.ofLp k * h.ofLp k = τ := by
    have h1 : θ.ofLp ⬝ᵥ h.ofLp = τ := by
      rw [← hθ_vec, dotProduct_comm]; rfl
    exact h1
  have hsum_θSh (l : Fin p) : ∑ k : Fin p, θ.ofLp k * S k l = h.ofLp l := by
    have hl := congrFun hSθ l
    simp only [Matrix.mulVec, dotProduct] at hl
    rw [← hl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hSk : S l k = S k l := congrFun (congrFun hS_symm k) l
    rw [hSk, mul_comm]
  have hsum_θSθ : ∑ k : Fin p, ∑ l : Fin p, θ.ofLp k * S k l * θ.ofLp l = τ := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hsum_θSh]
    rw [← hsum_θh]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hRMRt (A : Matrix (Fin p) (Fin p) ℝ) :
      ∑ a : Fin p, ∑ b : Fin p, R i a * A a b * R j b = (R * A * Rᵀ) i j := by
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hRSRt_ij : ∑ a : Fin p, ∑ b : Fin p, R i a * S a b * R j b = (Qθ * S⁻¹ * Qθ) i j :=
    (hRMRt S).trans (congrFun (congrFun hRSRt i) j)
  have hQθ_ij : ∑ a : Fin p, ∑ b : Fin p, R i a * (S * S) a b * R j b = Qθ i j :=
    (hRMRt (S * S)).trans (congrFun (congrFun hRS2Rt i) j)
  have hQθSQθ_ij : ∑ a : Fin p, ∑ b : Fin p, R i a * (S * S * S) a b * R j b = (Qθ * S * Qθ) i j :=
    (hRMRt (S * S * S)).trans (congrFun (congrFun hRS3Rt i) j)
  have hQθHQθ_ij : ∑ a : Fin p, ∑ b : Fin p, R i a * (S * H * S) a b * R j b = (Qθ * H * Qθ) i j :=
    (hRMRt (S * H * S)).trans (congrFun (congrFun hRSHSRt i) j)
  have hγ_sq : γ ^ 2 = 1 - 4 * β := sq_mixtureGamma hsum
  have hω₁_eq : c₃_scale ^ 2 = momAsympOmega1 α₁ α₂ h S := by
    rw [momAsympOmega1_def]
    dsimp only [c₃_scale, β, γ, θ, τ]
    rw [div_pow, ← hγ_sq]; ring
  -- Evaluate the 9 block sums in `K * V * Kᵀ`:
  let K1 : Fin p → Fin p → ℝ := fun r s ↦ c₃_scale * ((2 : ℝ) • Qθ + c_B • R) r s
  let K2 : Fin p → Fin p × Fin p → ℝ := fun r kl ↦ ‖θ‖⁻¹ * R r kl.2 * θ.ofLp kl.1
  let K3 : Fin p → Fin p → ℝ := fun r s ↦ c₃_scale * R r s
  have hsum_split : (K * V * Kᵀ) i j =
      (∑ s : Fin p, ∑ t : Fin p, K1 i s * V (Sum.inl s) (Sum.inl t) * K1 j t) +
      (∑ kl : Fin p × Fin p, ∑ s : Fin p, K1 i s * V (Sum.inl s) (Sum.inr (Sum.inl kl)) * K2 j kl) -
      (∑ t : Fin p, ∑ s : Fin p, K1 i s * V (Sum.inl s) (Sum.inr (Sum.inr t)) * K3 j t) +
      (∑ t : Fin p, ∑ kl : Fin p × Fin p, K2 i kl * V (Sum.inr (Sum.inl kl)) (Sum.inl t) * K1 j t) +
      (∑ rs : Fin p × Fin p, ∑ kl : Fin p × Fin p,
        K2 i kl * V (Sum.inr (Sum.inl kl)) (Sum.inr (Sum.inl rs)) * K2 j rs) -
      (∑ t : Fin p, ∑ kl : Fin p × Fin p,
        K2 i kl * V (Sum.inr (Sum.inl kl)) (Sum.inr (Sum.inr t)) * K3 j t) -
      (∑ t : Fin p, ∑ s : Fin p, K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inl t) * K1 j t) -
      (∑ rs : Fin p × Fin p, ∑ s : Fin p,
        K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inr (Sum.inl rs)) * K2 j rs) +
      (∑ t : Fin p, ∑ s : Fin p,
        K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inr (Sum.inr t)) * K3 j t) := by
    have hK1 (r s : Fin p) : K r (Sum.inl s) = -K1 r s := by rw [hK_apply]
    have hK2 (r : Fin p) (kl : Fin p × Fin p) : K r (Sum.inr (Sum.inl kl)) = -K2 r kl := by
      rw [hK_apply]
    have hK3 (r s : Fin p) : K r (Sum.inr (Sum.inr s)) = K3 r s := by rw [hK_apply]
    have hsplit : (K * V * Kᵀ) i j =
        (∑ s : Fin p, ∑ t : Fin p, K1 i s * V (Sum.inl s) (Sum.inl t) * K1 j t) +
        (∑ kl : Fin p × Fin p, ∑ s : Fin p,
          K1 i s * V (Sum.inl s) (Sum.inr (Sum.inl kl)) * K2 j kl) -
        (∑ t : Fin p, ∑ s : Fin p, K1 i s * V (Sum.inl s) (Sum.inr (Sum.inr t)) * K3 j t) +
        (∑ t : Fin p, ∑ kl : Fin p × Fin p,
          K2 i kl * V (Sum.inr (Sum.inl kl)) (Sum.inl t) * K1 j t) +
        (∑ rs : Fin p × Fin p, ∑ kl : Fin p × Fin p,
          K2 i kl * V (Sum.inr (Sum.inl kl)) (Sum.inr (Sum.inl rs)) * K2 j rs) -
        (∑ t : Fin p, ∑ kl : Fin p × Fin p,
          K2 i kl * V (Sum.inr (Sum.inl kl)) (Sum.inr (Sum.inr t)) * K3 j t) -
        (∑ t : Fin p, ∑ s : Fin p, K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inl t) * K1 j t) -
        (∑ rs : Fin p × Fin p, ∑ s : Fin p,
          K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inr (Sum.inl rs)) * K2 j rs) +
        (∑ t : Fin p, ∑ s : Fin p,
          K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inr (Sum.inr t)) * K3 j t) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, hK1, hK2, hK3,
        neg_mul, mul_neg, Finset.sum_neg_distrib]
      simp only [sub_eq_add_neg, add_mul, Finset.sum_add_distrib]
      simp only [Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun x y ↦ K1 i y * V (Sum.inl y) (Sum.inl x) * K1 j x)]
      abel_nf
    exact hsplit
  rw [hsum_split]
  -- (1,2) and (2,1) vanish because `R *ᵥ h = 0`:
  have hT12 : (∑ kl : Fin p × Fin p, ∑ s : Fin p,
      K1 i s * V (Sum.inl s) (Sum.inr (Sum.inl kl)) * K2 j kl) = 0 := by
    dsimp only [V]
    rw [momMomentBlockMatrix_def]
    simp only [Matrix.of_apply, hV12, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      K2, Fintype.sum_prod_type]
    have hswap :
        (∑ kl₁ : Fin p, ∑ kl₂ : Fin p, ∑ s : Fin p,
          K1 i s * (β * γ * (h.ofLp s * (h.ofLp kl₁ * h.ofLp kl₂))) *
            (‖θ‖⁻¹ * R j kl₂ * θ.ofLp kl₁)) =
        ∑ s : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
          (K1 i s * β * γ * h.ofLp s * h.ofLp kl₁ * ‖θ‖⁻¹ * θ.ofLp kl₁) *
            (R j kl₂ * h.ofLp kl₂) := by
      calc (∑ kl₁ : Fin p, ∑ kl₂ : Fin p, ∑ s : Fin p,
              K1 i s * (β * γ * (h.ofLp s * (h.ofLp kl₁ * h.ofLp kl₂))) *
                (‖θ‖⁻¹ * R j kl₂ * θ.ofLp kl₁))
          = ∑ kl₁ : Fin p, ∑ s : Fin p, ∑ kl₂ : Fin p,
              K1 i s * (β * γ * (h.ofLp s * (h.ofLp kl₁ * h.ofLp kl₂))) *
                (‖θ‖⁻¹ * R j kl₂ * θ.ofLp kl₁) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ s : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
              (K1 i s * β * γ * h.ofLp s * h.ofLp kl₁ * ‖θ‖⁻¹ * θ.ofLp kl₁) *
                (R j kl₂ * h.ofLp kl₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun kl₁ _ ↦
              Finset.sum_congr rfl fun kl₂ _ ↦ by ring
    rw [hswap]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun kl₁ _ ↦ ?_
    rw [← Finset.mul_sum, hsum_Rh j, mul_zero]
  have hT21 : (∑ t : Fin p, ∑ kl : Fin p × Fin p,
      K2 i kl * V (Sum.inr (Sum.inl kl)) (Sum.inl t) * K1 j t) = 0 := by
    dsimp only [V]
    rw [momMomentBlockMatrix_def]
    simp only [Matrix.of_apply, hV12, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      K2, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun kl₁ _ ↦ ?_
    have hfac : ∀ kl₂ : Fin p,
        (‖θ‖⁻¹ * R i kl₂ * θ.ofLp kl₁) * (β * γ * (h.ofLp t * (h.ofLp kl₁ * h.ofLp kl₂))) *
          K1 j t =
        (‖θ‖⁻¹ * θ.ofLp kl₁ * β * γ * h.ofLp t * h.ofLp kl₁ * K1 j t) *
          (R i kl₂ * h.ofLp kl₂) :=
      fun kl₂ ↦ by ring
    calc (∑ kl₂ : Fin p, (‖θ‖⁻¹ * R i kl₂ * θ.ofLp kl₁) *
            (β * γ * (h.ofLp t * (h kl₁ * h kl₂))) * K1 j t)
        = (‖θ‖⁻¹ * θ.ofLp kl₁ * β * γ * h.ofLp t * h.ofLp kl₁ * K1 j t) *
            ∑ kl₂ : Fin p, R i kl₂ * h.ofLp kl₂ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun kl₂ _ ↦ hfac kl₂
      _ = 0 := by rw [hsum_Rh i, mul_zero]
  -- Helper reducing `(2,3)` sums in `i` and `j`:
  have hT23_pair (r₁ r₂ : Fin p) : (∑ t : Fin p, ∑ kl : Fin p × Fin p,
      (‖θ‖⁻¹ * R r₁ kl.2 * θ.ofLp kl.1) * V (Sum.inr (Sum.inl kl)) (Sum.inr (Sum.inr t)) *
        (c₃_scale * R r₂ t)) =
      (‖θ‖⁻¹ * τ * β * γ * ‖h‖ ^ 2 * c₃_scale) * (Qθ * S⁻¹ * Qθ) r₁ r₂ := by
    have hV23_entry (kl₁ kl₂ t : Fin p) :
        V (Sum.inr (Sum.inl (kl₁, kl₂))) (Sum.inr (Sum.inr t)) =
        (β * γ * (S.trace + (1 - 3 * β) * ‖h‖ ^ 2) * h.ofLp kl₁ * h.ofLp t) * h.ofLp kl₂ +
          (2 * β * γ * ((∑ b : Fin p, S kl₂ b * h.ofLp b) * h.ofLp kl₁ +
            (∑ a : Fin p, S kl₁ a * h.ofLp a) * h.ofLp kl₂)) * h.ofLp t +
          (2 * β * γ * h.ofLp kl₁ * (∑ a : Fin p, h.ofLp a * S a t)) * h.ofLp kl₂ +
          (β * γ * ‖h‖ ^ 2 * h.ofLp kl₁) * S kl₂ t +
          (β * γ * ‖h‖ ^ 2 * S kl₁ t) * h.ofLp kl₂ := by
      dsimp only [V, β, γ]
      rw [momMomentBlockMatrix_def]
      simp only [Matrix.of_apply, hV23, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.sum_prod_type]
      have hkd :
          (∑ a : Fin p, ∑ b : Fin p,
            ((if kl₁ = a then (1 : ℝ) else 0) * S kl₂ b +
              S kl₁ a * (if kl₂ = b then (1 : ℝ) else 0)) * (h.ofLp a * h.ofLp b * h.ofLp t)) =
          ((∑ b : Fin p, S kl₂ b * h.ofLp b) * h.ofLp kl₁ +
            (∑ a : Fin p, S kl₁ a * h.ofLp a) * h.ofLp kl₂) * h.ofLp t := by
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single kl₁]
          · simp only [↓reduceIte, one_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [ha.symm]
          · intro hk; exact absurd (Finset.mem_univ kl₁) hk
        · rw [Finset.sum_comm, Finset.sum_eq_single kl₂]
          · simp only [↓reduceIte, mul_one, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
          · intro b _ hb
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            simp [hb.symm]
          · intro hk; exact absurd (Finset.mem_univ kl₂) hk
      have h3 : (∑ a : Fin p, h.ofLp kl₁ * h.ofLp kl₂ * h.ofLp a * S a t) =
          h.ofLp kl₁ * (∑ a : Fin p, h.ofLp a * S a t) * h.ofLp kl₂ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hkd, h3]
      ring
    simp only [Fintype.sum_prod_type]
    have hterm (t kl₁ kl₂ : Fin p) :
        (‖θ‖⁻¹ * R r₁ kl₂ * θ.ofLp kl₁) *
            V (Sum.inr (Sum.inl (kl₁, kl₂))) (Sum.inr (Sum.inr t)) * (c₃_scale * R r₂ t) =
        (‖θ‖⁻¹ * θ.ofLp kl₁ * c₃_scale * R r₂ t *
            (β * γ * (S.trace + (1 - 3 * β) * ‖h‖ ^ 2) * h.ofLp kl₁ * h.ofLp t)) *
            (R r₁ kl₂ * h.ofLp kl₂) +
          (2 * β * γ * (‖θ‖⁻¹ * R r₁ kl₂ * θ.ofLp kl₁) * c₃_scale *
            ((∑ b : Fin p, S kl₂ b * h.ofLp b) * h.ofLp kl₁ +
              (∑ a : Fin p, S kl₁ a * h.ofLp a) * h.ofLp kl₂)) * (R r₂ t * h.ofLp t) +
          (‖θ‖⁻¹ * θ.ofLp kl₁ * c₃_scale * R r₂ t *
            (2 * β * γ * h.ofLp kl₁ * (∑ a : Fin p, h.ofLp a * S a t))) *
            (R r₁ kl₂ * h.ofLp kl₂) +
          (‖θ‖⁻¹ * β * γ * ‖h‖ ^ 2 * c₃_scale) * (θ.ofLp kl₁ * h.ofLp kl₁) *
            (R r₁ kl₂ * S kl₂ t * R r₂ t) +
          (‖θ‖⁻¹ * θ.ofLp kl₁ * c₃_scale * R r₂ t *
            (β * γ * ‖h‖ ^ 2 * S kl₁ t)) * (R r₁ kl₂ * h.ofLp kl₂) := by
      rw [hV23_entry kl₁ kl₂ t]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ t : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (‖θ‖⁻¹ * θ.ofLp kl₁ * c₃_scale * R r₂ t *
          (β * γ * (S.trace + (1 - 3 * β) * ‖h‖ ^ 2) * h.ofLp kl₁ * h.ofLp t)) *
          (R r₁ kl₂ * h.ofLp kl₂)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun kl₁ _ ↦ ?_
      rw [← Finset.mul_sum, hsum_Rh r₁, mul_zero]
    have hs2 : (∑ t : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (2 * β * γ * (‖θ‖⁻¹ * R r₁ kl₂ * θ.ofLp kl₁) * c₃_scale *
          ((∑ b : Fin p, S kl₂ b * h.ofLp b) * h.ofLp kl₁ +
            (∑ a : Fin p, S kl₁ a * h.ofLp a) * h.ofLp kl₂)) *
          (R r₂ t * h.ofLp t)) = 0 := by
      have hfac :
          (∑ t : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
            (2 * β * γ * (‖θ‖⁻¹ * R r₁ kl₂ * θ.ofLp kl₁) * c₃_scale *
              ((∑ b : Fin p, S kl₂ b * h.ofLp b) * h.ofLp kl₁ +
                (∑ a : Fin p, S kl₁ a * h.ofLp a) * h.ofLp kl₂)) *
              (R r₂ t * h.ofLp t)) =
          (∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
            (2 * β * γ * (‖θ‖⁻¹ * R r₁ kl₂ * θ.ofLp kl₁) * c₃_scale *
              ((∑ b : Fin p, S kl₂ b * h.ofLp b) * h.ofLp kl₁ +
                (∑ a : Fin p, S kl₁ a * h.ofLp a) * h.ofLp kl₂))) *
            (∑ t : Fin p, R r₂ t * h.ofLp t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun kl₁ _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hfac, hsum_Rh r₂, mul_zero]
    have hs3 : (∑ t : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (‖θ‖⁻¹ * θ.ofLp kl₁ * c₃_scale * R r₂ t *
          (2 * β * γ * h.ofLp kl₁ * (∑ a : Fin p, h.ofLp a * S a t))) *
          (R r₁ kl₂ * h.ofLp kl₂)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun kl₁ _ ↦ ?_
      rw [← Finset.mul_sum, hsum_Rh r₁, mul_zero]
    have hs5 : (∑ t : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (‖θ‖⁻¹ * θ.ofLp kl₁ * c₃_scale * R r₂ t *
          (β * γ * ‖h‖ ^ 2 * S kl₁ t)) * (R r₁ kl₂ * h.ofLp kl₂)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun kl₁ _ ↦ ?_
      rw [← Finset.mul_sum, hsum_Rh r₁, mul_zero]
    have hs4 : (∑ t : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (‖θ‖⁻¹ * β * γ * ‖h‖ ^ 2 * c₃_scale) * (θ.ofLp kl₁ * h.ofLp kl₁) *
          (R r₁ kl₂ * S kl₂ t * R r₂ t)) =
        (‖θ‖⁻¹ * τ * β * γ * ‖h‖ ^ 2 * c₃_scale) * (Qθ * S⁻¹ * Qθ) r₁ r₂ := by
      have hfactor : (∑ t : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
          (‖θ‖⁻¹ * β * γ * ‖h‖ ^ 2 * c₃_scale) * (θ.ofLp kl₁ * h.ofLp kl₁) *
            (R r₁ kl₂ * S kl₂ t * R r₂ t)) =
          (‖θ‖⁻¹ * β * γ * ‖h‖ ^ 2 * c₃_scale) *
            ((∑ kl₁ : Fin p, θ.ofLp kl₁ * h.ofLp kl₁) *
              (∑ kl₂ : Fin p, ∑ t : Fin p, R r₁ kl₂ * S kl₂ t * R r₂ t)) := by
        calc (∑ t : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
                (‖θ‖⁻¹ * β * γ * ‖h‖ ^ 2 * c₃_scale) * (θ.ofLp kl₁ * h.ofLp kl₁) *
                  (R r₁ kl₂ * S kl₂ t * R r₂ t))
            = (‖θ‖⁻¹ * β * γ * ‖h‖ ^ 2 * c₃_scale) *
                (∑ t : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
                  (θ.ofLp kl₁ * h.ofLp kl₁) * (R r₁ kl₂ * S kl₂ t * R r₂ t)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun kl₁ _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun kl₂ _ ↦ by ring
          _ = (‖θ‖⁻¹ * β * γ * ‖h‖ ^ 2 * c₃_scale) *
                ((∑ kl₁ : Fin p, θ.ofLp kl₁ * h.ofLp kl₁) *
                  (∑ kl₂ : Fin p, ∑ t : Fin p, R r₁ kl₂ * S kl₂ t * R r₂ t)) := by
              congr 1
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun kl₁ _ ↦ Finset.sum_comm).trans ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun kl₁ _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun kl₂ _ ↦ ?_
              rw [Finset.mul_sum]
      have hRS_r : ∑ kl₂ : Fin p, ∑ t : Fin p, R r₁ kl₂ * S kl₂ t * R r₂ t =
          (Qθ * S⁻¹ * Qθ) r₁ r₂ := by
        have h1 := congrFun (congrFun hRSRt r₁) r₂
        rw [← h1, Matrix.mul_apply, Finset.sum_comm]
        refine Finset.sum_congr rfl fun kl₂ _ ↦ ?_
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [hfactor, hsum_θh, hRS_r]
      ring
    rw [hs1, hs2, hs3, hs4, hs5]; ring
  have hT23 : (∑ t : Fin p, ∑ kl : Fin p × Fin p,
      K2 i kl * V (Sum.inr (Sum.inl kl)) (Sum.inr (Sum.inr t)) * K3 j t) =
      (‖θ‖⁻¹ * τ * β * γ * ‖h‖ ^ 2 * c₃_scale) * (Qθ * S⁻¹ * Qθ) i j := hT23_pair i j
  have hT32 : (∑ rs : Fin p × Fin p, ∑ s : Fin p,
      K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inr (Sum.inl rs)) * K2 j rs) =
      (‖θ‖⁻¹ * τ * β * γ * ‖h‖ ^ 2 * c₃_scale) * (Qθ * S⁻¹ * Qθ) i j := by
    have hsym : (∑ rs : Fin p × Fin p, ∑ s : Fin p,
        K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inr (Sum.inl rs)) * K2 j rs) =
        (∑ t : Fin p, ∑ kl : Fin p × Fin p,
          K2 j kl * V (Sum.inr (Sum.inl kl)) (Sum.inr (Sum.inr t)) * K3 i t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rs _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [V]
      rw [momMomentBlockMatrix_def]
      simp only [Matrix.of_apply]; ring
    have hQθSinv_symm : (Qθ * S⁻¹ * Qθ) j i = (Qθ * S⁻¹ * Qθ) i j := by
      have h1 : (Qθ * S⁻¹ * Qθ)ᵀ = Qθ * S⁻¹ * Qθ := by
        rw [transpose_mul, transpose_mul, transpose_orthComplProjMatrix, hSinv_symm,
          Matrix.mul_assoc]
      exact congrFun (congrFun h1 i) j
    rw [hsym, hT23_pair j i, hQθSinv_symm]
  -- (2,2) evaluates to `(‖θ‖⁻¹ * ‖θ‖⁻¹ * (τ + β * τ ^ 2)) * (Qθ * S⁻¹ * Qθ) i j`:
  have hT22 : (∑ rs : Fin p × Fin p, ∑ kl : Fin p × Fin p,
      K2 i kl * V (Sum.inr (Sum.inl kl)) (Sum.inr (Sum.inl rs)) * K2 j rs) =
      (‖θ‖⁻¹ * ‖θ‖⁻¹ * (τ + β * τ ^ 2)) * (Qθ * S⁻¹ * Qθ) i j := by
    have hV22_entry (rs₁ rs₂ kl₁ kl₂ : Fin p) :
        V (Sum.inr (Sum.inl (kl₁, kl₂))) (Sum.inr (Sum.inl (rs₁, rs₂))) =
          (S kl₁ rs₁ * S kl₂ rs₂ + β * (h.ofLp kl₁ * h.ofLp rs₁ * S kl₂ rs₂) +
              β * (S kl₁ rs₁ * (h.ofLp kl₂ * h.ofLp rs₂))) +
            (S kl₂ rs₁ * S kl₁ rs₂ + β * (h.ofLp kl₂ * h.ofLp rs₁ * S kl₁ rs₂) +
              β * (S kl₂ rs₁ * (h.ofLp kl₁ * h.ofLp rs₂))) +
            β * (1 - 4 * β) * (h.ofLp kl₁ * h.ofLp rs₁ * (h.ofLp kl₂ * h.ofLp rs₂)) := by
      dsimp only [V, β]
      rw [momMomentBlockMatrix_def]
      simp only [Matrix.of_apply, hV22, Matrix.add_mul, one_mul, Matrix.kroneckerComm_mul,
        Matrix.add_apply, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id_eq,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    simp only [Fintype.sum_prod_type]
    have hterm (rs₁ rs₂ kl₁ kl₂ : Fin p) :
        K2 i (kl₁, kl₂) * V (Sum.inr (Sum.inl (kl₁, kl₂))) (Sum.inr (Sum.inl (rs₁, rs₂))) *
            K2 j (rs₁, rs₂) =
        (‖θ‖⁻¹ * ‖θ‖⁻¹) *
            ((θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁) * (R i kl₂ * S kl₂ rs₂ * R j rs₂)) +
          (‖θ‖⁻¹ * ‖θ‖⁻¹ * β) *
            ((θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁) *
              (R i kl₂ * S kl₂ rs₂ * R j rs₂)) +
          (‖θ‖⁻¹ * ‖θ‖⁻¹ * β * θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁ * R i kl₂ * h.ofLp kl₂) *
            (R j rs₂ * h.ofLp rs₂) +
          (‖θ‖⁻¹ * ‖θ‖⁻¹) *
            ((θ.ofLp kl₁ * S kl₁ rs₂ * R j rs₂) * (R i kl₂ * S kl₂ rs₁ * θ.ofLp rs₁)) +
          (‖θ‖⁻¹ * ‖θ‖⁻¹ * β * θ.ofLp kl₁ * h.ofLp rs₁ * S kl₁ rs₂ * R j rs₂ * θ.ofLp rs₁) *
            (R i kl₂ * h.ofLp kl₂) +
          (‖θ‖⁻¹ * ‖θ‖⁻¹ * β * θ.ofLp kl₁ * h.ofLp kl₁ * S kl₂ rs₁ * R i kl₂ * θ.ofLp rs₁) *
            (R j rs₂ * h.ofLp rs₂) +
          (‖θ‖⁻¹ * ‖θ‖⁻¹ * β * (1 - 4 * β) * θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁ *
            R j rs₂ * h.ofLp rs₂) * (R i kl₂ * h.ofLp kl₂) := by
      rw [hV22_entry rs₁ rs₂ kl₁ kl₂]
      dsimp only [K2]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (‖θ‖⁻¹ * ‖θ‖⁻¹) *
          ((θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁) * (R i kl₂ * S kl₂ rs₂ * R j rs₂))) =
        (‖θ‖⁻¹ * ‖θ‖⁻¹ * τ) * (Qθ * S⁻¹ * Qθ) i j := by
      have hfac2 : (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
          (θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁) * (R i kl₂ * S kl₂ rs₂ * R j rs₂)) =
          (∑ kl₁ : Fin p, ∑ rs₁ : Fin p, θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁) *
            (∑ kl₂ : Fin p, ∑ rs₂ : Fin p, R i kl₂ * S kl₂ rs₂ * R j rs₂) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        calc (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
                (θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁) * (R i kl₂ * S kl₂ rs₂ * R j rs₂))
            = ∑ rs₁ : Fin p, ∑ kl₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₂ : Fin p,
                (θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁) * (R i kl₂ * S kl₂ rs₂ * R j rs₂) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ kl₁ : Fin p, ∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₂ : Fin p,
                (θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁) * (R i kl₂ * S kl₂ rs₂ * R j rs₂) :=
              Finset.sum_comm
          _ = ∑ kl₁ : Fin p, ∑ rs₁ : Fin p, ∑ kl₂ : Fin p, ∑ rs₂ : Fin p,
                (θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁) * (R i kl₂ * S kl₂ rs₂ * R j rs₂) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hpull : (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
          (‖θ‖⁻¹ * ‖θ‖⁻¹) *
            ((θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁) * (R i kl₂ * S kl₂ rs₂ * R j rs₂))) =
          (‖θ‖⁻¹ * ‖θ‖⁻¹) * (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
            (θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁) * (R i kl₂ * S kl₂ rs₂ * R j rs₂)) := by
        simp only [Finset.mul_sum]
      rw [hpull, hfac2, hsum_θSθ, hRSRt_ij]; ring
    have hs2 : (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (‖θ‖⁻¹ * ‖θ‖⁻¹ * β) *
          ((θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁) *
            (R i kl₂ * S kl₂ rs₂ * R j rs₂))) =
        (‖θ‖⁻¹ * ‖θ‖⁻¹ * β * τ ^ 2) * (Qθ * S⁻¹ * Qθ) i j := by
      have hfactor : (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
          (θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁) *
            (R i kl₂ * S kl₂ rs₂ * R j rs₂)) =
          ((∑ kl₁ : Fin p, θ.ofLp kl₁ * h.ofLp kl₁) * (∑ rs₁ : Fin p, θ.ofLp rs₁ * h.ofLp rs₁)) *
            (∑ kl₂ : Fin p, ∑ rs₂ : Fin p, R i kl₂ * S kl₂ rs₂ * R j rs₂) := by
        have h12 : (∑ kl₁ : Fin p, θ.ofLp kl₁ * h.ofLp kl₁) *
            (∑ rs₁ : Fin p, θ.ofLp rs₁ * h.ofLp rs₁) =
            ∑ kl₁ : Fin p, ∑ rs₁ : Fin p,
              θ.ofLp kl₁ * h.ofLp kl₁ * (θ.ofLp rs₁ * h.ofLp rs₁) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun kl₁ _ ↦ ?_
          rw [Finset.mul_sum]
        have hrhs :
            ((∑ kl₁ : Fin p, θ.ofLp kl₁ * h.ofLp kl₁) *
                (∑ rs₁ : Fin p, θ.ofLp rs₁ * h.ofLp rs₁)) *
                (∑ kl₂ : Fin p, ∑ rs₂ : Fin p, R i kl₂ * S kl₂ rs₂ * R j rs₂) =
              ∑ kl₁ : Fin p, ∑ rs₁ : Fin p, ∑ kl₂ : Fin p, ∑ rs₂ : Fin p,
                (θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁) *
                  (R i kl₂ * S kl₂ rs₂ * R j rs₂) := by
          rw [h12, Finset.sum_mul]
          refine Finset.sum_congr rfl fun kl₁ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun rs₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun kl₂ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun rs₂ _ ↦ by ring
        rw [hrhs]
        calc (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
                (θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁) *
                  (R i kl₂ * S kl₂ rs₂ * R j rs₂))
            = ∑ rs₁ : Fin p, ∑ kl₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₂ : Fin p,
                (θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁) *
                  (R i kl₂ * S kl₂ rs₂ * R j rs₂) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ kl₁ : Fin p, ∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₂ : Fin p,
                (θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁) *
                  (R i kl₂ * S kl₂ rs₂ * R j rs₂) :=
              Finset.sum_comm
          _ = ∑ kl₁ : Fin p, ∑ rs₁ : Fin p, ∑ kl₂ : Fin p, ∑ rs₂ : Fin p,
                (θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁) *
                  (R i kl₂ * S kl₂ rs₂ * R j rs₂) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hpull : (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
          (‖θ‖⁻¹ * ‖θ‖⁻¹ * β) *
            ((θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁) *
              (R i kl₂ * S kl₂ rs₂ * R j rs₂))) =
          (‖θ‖⁻¹ * ‖θ‖⁻¹ * β) *
            (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
              (θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁) *
                (R i kl₂ * S kl₂ rs₂ * R j rs₂)) := by
        simp only [Finset.mul_sum]
      rw [hpull, hfactor, hsum_θh, hRSRt_ij]; ring
    have hs3 : (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (‖θ‖⁻¹ * ‖θ‖⁻¹ * β * θ.ofLp kl₁ * S kl₁ rs₁ * θ.ofLp rs₁ * R i kl₂ * h.ofLp kl₂) *
          (R j rs₂ * h.ofLp rs₂)) = 0 := by
      refine Finset.sum_eq_zero fun rs₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun kl₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun kl₂ _ ↦ ?_
      rw [← Finset.mul_sum, hsum_Rh j, mul_zero]
    have hs4 : (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (‖θ‖⁻¹ * ‖θ‖⁻¹) *
          ((θ.ofLp kl₁ * S kl₁ rs₂ * R j rs₂) * (R i kl₂ * S kl₂ rs₁ * θ.ofLp rs₁))) = 0 := by
      have hswap : ∀ rs₁ : Fin p,
          (∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
            (‖θ‖⁻¹ * ‖θ‖⁻¹) *
              ((θ.ofLp kl₁ * S kl₁ rs₂ * R j rs₂) * (R i kl₂ * S kl₂ rs₁ * θ.ofLp rs₁))) =
          ∑ kl₂ : Fin p, (‖θ‖⁻¹ * ‖θ‖⁻¹) *
            ((∑ rs₂ : Fin p, R j rs₂ * ∑ kl₁ : Fin p, θ.ofLp kl₁ * S kl₁ rs₂) *
              (R i kl₂ * S kl₂ rs₁ * θ.ofLp rs₁)) := by
        intro rs₁
        calc (∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
                (‖θ‖⁻¹ * ‖θ‖⁻¹) *
                  ((θ.ofLp kl₁ * S kl₁ rs₂ * R j rs₂) * (R i kl₂ * S kl₂ rs₁ * θ.ofLp rs₁)))
            = ∑ rs₂ : Fin p, ∑ kl₂ : Fin p, ∑ kl₁ : Fin p,
                (‖θ‖⁻¹ * ‖θ‖⁻¹) *
                  ((θ.ofLp kl₁ * S kl₁ rs₂ * R j rs₂) * (R i kl₂ * S kl₂ rs₁ * θ.ofLp rs₁)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ kl₂ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p,
                (‖θ‖⁻¹ * ‖θ‖⁻¹) *
                  ((θ.ofLp kl₁ * S kl₁ rs₂ * R j rs₂) * (R i kl₂ * S kl₂ rs₁ * θ.ofLp rs₁)) :=
              Finset.sum_comm
          _ = ∑ kl₂ : Fin p, (‖θ‖⁻¹ * ‖θ‖⁻¹) *
                ((∑ rs₂ : Fin p, R j rs₂ * ∑ kl₁ : Fin p, θ.ofLp kl₁ * S kl₁ rs₂) *
                  (R i kl₂ * S kl₂ rs₁ * θ.ofLp rs₁)) := by
              refine Finset.sum_congr rfl fun kl₂ _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun rs₂ _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun kl₁ _ ↦ by ring
      refine Finset.sum_eq_zero fun rs₁ _ ↦ ?_
      rw [hswap rs₁]
      refine Finset.sum_eq_zero fun kl₂ _ ↦ ?_
      simp_rw [hsum_θSh]
      rw [hsum_Rh j, zero_mul, mul_zero]
    have hs5 : (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (‖θ‖⁻¹ * ‖θ‖⁻¹ * β * θ.ofLp kl₁ * h.ofLp rs₁ * S kl₁ rs₂ * R j rs₂ * θ.ofLp rs₁) *
          (R i kl₂ * h.ofLp kl₂)) = 0 := by
      refine Finset.sum_eq_zero fun rs₁ _ ↦ Finset.sum_eq_zero fun rs₂ _ ↦
        Finset.sum_eq_zero fun kl₁ _ ↦ ?_
      rw [← Finset.mul_sum, hsum_Rh i, mul_zero]
    have hs6 : (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (‖θ‖⁻¹ * ‖θ‖⁻¹ * β * θ.ofLp kl₁ * h.ofLp kl₁ * S kl₂ rs₁ * R i kl₂ * θ.ofLp rs₁) *
          (R j rs₂ * h.ofLp rs₂)) = 0 := by
      refine Finset.sum_eq_zero fun rs₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun kl₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun kl₂ _ ↦ ?_
      rw [← Finset.mul_sum, hsum_Rh j, mul_zero]
    have hs7 : (∑ rs₁ : Fin p, ∑ rs₂ : Fin p, ∑ kl₁ : Fin p, ∑ kl₂ : Fin p,
        (‖θ‖⁻¹ * ‖θ‖⁻¹ * β * (1 - 4 * β) * θ.ofLp kl₁ * h.ofLp kl₁ * θ.ofLp rs₁ * h.ofLp rs₁ *
          R j rs₂ * h.ofLp rs₂) * (R i kl₂ * h.ofLp kl₂)) = 0 := by
      refine Finset.sum_eq_zero fun rs₁ _ ↦ Finset.sum_eq_zero fun rs₂ _ ↦
        Finset.sum_eq_zero fun kl₁ _ ↦ ?_
      rw [← Finset.mul_sum, hsum_Rh i, mul_zero]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]; ring
  -- Evaluate `(1,1)`, `(1,3)`, `(3,1)`, `(3,3)` via matrix products:
  let W1 : Matrix (Fin p) (Fin p) ℝ := (2 : ℝ) • Qθ + c_B • R
  have hT11 : (∑ s : Fin p, ∑ t : Fin p, K1 i s * V (Sum.inl s) (Sum.inl t) * K1 j t) =
      c₃_scale ^ 2 * (4 * (Qθ * (S + β • H) * Qθ) i j + 4 * c_B * Qθ i j +
        c_B ^ 2 * (Qθ * S⁻¹ * Qθ) i j) := by
    have hmat : W1 * (S + β • H) * W1ᵀ =
        (4 : ℝ) • (Qθ * (S + β • H) * Qθ) + (4 * c_B) • Qθ + (c_B ^ 2) • (Qθ * S⁻¹ * Qθ) := by
      have hQθt : Qθᵀ = Qθ := transpose_orthComplProjMatrix θ
      have hRB_prod : R * (S + β • H) = Qθ := by
        rw [Matrix.mul_add, Matrix.mul_smul, hRS, hRH, smul_zero, add_zero]
      have hSB_Rt : (S + β • H) * Rᵀ = Qθ := by
        rw [Matrix.add_mul, Matrix.smul_mul, hSRt, hHRt, smul_zero, add_zero]
      dsimp only [W1]
      calc ((2 : ℝ) • Qθ + c_B • R) * (S + β • H) * ((2 : ℝ) • Qθ + c_B • R)ᵀ
          = ((2 : ℝ) • (Qθ * (S + β • H)) + c_B • Qθ) * ((2 : ℝ) • Qθ + c_B • Rᵀ) := by
            rw [transpose_add, transpose_smul, transpose_smul, hQθt,
              Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hRB_prod]
        _ = (4 : ℝ) • (Qθ * (S + β • H) * Qθ) + (2 * c_B) • (Qθ * (S + β • H) * Rᵀ) +
              (2 * c_B) • (Qθ * Qθ) + (c_B ^ 2) • (Qθ * Rᵀ) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
            module
        _ = (4 : ℝ) • (Qθ * (S + β • H) * Qθ) + (4 * c_B) • Qθ + (c_B ^ 2) • (Qθ * S⁻¹ * Qθ) := by
            rw [Matrix.mul_assoc Qθ (S + β • H) Rᵀ, hSB_Rt, orthComplProjMatrix_mul_self, hQθRt]
            module
    have hentry := congrFun (congrFun hmat i) j
    have hsum_eq : (∑ s : Fin p, ∑ t : Fin p, K1 i s * V (Sum.inl s) (Sum.inl t) * K1 j t) =
        c₃_scale ^ 2 * (W1 * (S + β • H) * W1ᵀ) i j := by
      dsimp only [V]
      rw [momMomentBlockMatrix_def]
      simp only [Matrix.of_apply, hV11, K1, W1,
        Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsum_eq, hentry]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  let V13M := Matrix.of (fun r s ↦ V (Sum.inl r) (Sum.inr (Sum.inr s)))
  have hV13_mul : W1 * V13M * Rᵀ =
      (4 * c_B) • Qθ + (4 : ℝ) • (Qθ * S * Qθ) + (4 * β) • (Qθ * H * Qθ) +
        (c_B ^ 2) • (Qθ * S⁻¹ * Qθ) := by
    have hV13_eq : V13M =
        c_B • S + (2 : ℝ) • (S * S) + (2 * β) • (H * S) + (2 * β) • (S * H) +
          (β * (S.trace + (1 - 3 * β) * ‖h‖ ^ 2)) • H := by
      ext r s
      dsimp only [V13M, V]
      rw [momMomentBlockMatrix_def]
      simp only [Matrix.of_apply, hV13, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, c_B, H]
      ring
    rw [hV13_eq]
    have hQθ_part : Qθ * (c_B • S + (2 : ℝ) • (S * S) + (2 * β) • (H * S) +
        (2 * β) • (S * H) + (β * (S.trace + (1 - 3 * β) * ‖h‖ ^ 2)) • H) * Rᵀ =
        c_B • Qθ + (2 : ℝ) • (Qθ * S * Qθ) + (2 * β) • (Qθ * H * Qθ) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, hSRt, hHRt, Matrix.mul_zero, smul_zero, add_zero]
      rw [orthComplProjMatrix_mul_self]
    have hR_part : R * (c_B • S + (2 : ℝ) • (S * S) + (2 * β) • (H * S) +
        (2 * β) • (S * H) + (β * (S.trace + (1 - 3 * β) * ‖h‖ ^ 2)) • H) * Rᵀ =
        c_B • (Qθ * S⁻¹ * Qθ) + (2 : ℝ) • Qθ := by
      have hRHRt : R * H * Rᵀ = 0 := by rw [hRH, Matrix.zero_mul]
      have hRHSRt : R * (H * S) * Rᵀ = 0 := by
        rw [← Matrix.mul_assoc, hRH, Matrix.zero_mul, Matrix.zero_mul]
      have hRSHRt : R * (S * H) * Rᵀ = 0 := by
        calc R * (S * H) * Rᵀ = R * S * (H * Rᵀ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hHRt, Matrix.mul_zero]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hRSRt, hRS2Rt, hRHSRt, hRSHRt, hRHRt, smul_zero, add_zero]
    dsimp only [W1]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, hQθ_part, hR_part]
    module
  have hT13 : (∑ t : Fin p, ∑ s : Fin p, K1 i s * V (Sum.inl s) (Sum.inr (Sum.inr t)) * K3 j t) =
      c₃_scale ^ 2 * (4 * c_B * Qθ i j + 4 * (Qθ * S * Qθ) i j + 4 * β * (Qθ * H * Qθ) i j +
        c_B ^ 2 * (Qθ * S⁻¹ * Qθ) i j) := by
    have hentry := congrFun (congrFun hV13_mul i) j
    have hsum_eq :
        (∑ t : Fin p, ∑ s : Fin p, K1 i s * V (Sum.inl s) (Sum.inr (Sum.inr t)) * K3 j t) =
        c₃_scale ^ 2 * (W1 * V13M * Rᵀ) i j := by
      simp only [V13M, K1, K3, W1, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsum_eq, hentry]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hT31 : (∑ t : Fin p, ∑ s : Fin p, K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inl t) * K1 j t) =
      c₃_scale ^ 2 * (4 * c_B * Qθ i j + 4 * (Qθ * S * Qθ) i j + 4 * β * (Qθ * H * Qθ) i j +
        c_B ^ 2 * (Qθ * S⁻¹ * Qθ) i j) := by
    have hentry := congrFun (congrFun hV13_mul j) i
    have hsum_eq :
        (∑ t : Fin p, ∑ s : Fin p, K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inl t) * K1 j t) =
        c₃_scale ^ 2 * (W1 * V13M * Rᵀ) j i := by
      have hV_block (s t : Fin p) :
          V (Sum.inr (Sum.inr s)) (Sum.inl t) = V13M t s := by
        dsimp only [V, V13M]; rw [momMomentBlockMatrix_def]
        simp only [Matrix.of_apply]
      simp_rw [hV_block]
      simp only [K1, K3, W1, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    have hQθ_symm : Qθ j i = Qθ i j := by
      have h1 := congrFun (congrFun (transpose_orthComplProjMatrix θ) i) j
      simpa only [Matrix.transpose_apply] using h1
    have hQθSinv_symm : (Qθ * S⁻¹ * Qθ) j i = (Qθ * S⁻¹ * Qθ) i j := by
      have h1 : (Qθ * S⁻¹ * Qθ)ᵀ = Qθ * S⁻¹ * Qθ := by
        rw [transpose_mul, transpose_mul, transpose_orthComplProjMatrix, hSinv_symm,
          Matrix.mul_assoc]
      exact congrFun (congrFun h1 i) j
    have hQθSQθ_symm : (Qθ * S * Qθ) j i = (Qθ * S * Qθ) i j := by
      have h1 : (Qθ * S * Qθ)ᵀ = Qθ * S * Qθ := by
        rw [transpose_mul, transpose_mul, transpose_orthComplProjMatrix, hS_symm,
          Matrix.mul_assoc]
      exact congrFun (congrFun h1 i) j
    have hQθHQθ_symm : (Qθ * H * Qθ) j i = (Qθ * H * Qθ) i j := by
      have h1 : (Qθ * H * Qθ)ᵀ = Qθ * H * Qθ := by
        rw [transpose_mul, transpose_mul, transpose_orthComplProjMatrix, transpose_vecMulVec,
          Matrix.mul_assoc]
      exact congrFun (congrFun h1 i) j
    rw [hsum_eq, hentry]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hQθ_symm, hQθSinv_symm,
      hQθSQθ_symm, hQθHQθ_symm]
  have hT33 :
      (∑ t : Fin p, ∑ s : Fin p, K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inr (Sum.inr t)) * K3 j t) =
      c₃_scale ^ 2 * (4 * c_B * Qθ i j + 8 * (Qθ * S * Qθ) i j + 8 * β * (Qθ * H * Qθ) i j +
        (c_B ^ 2 + momAsympOmega2 α₁ α₂ h S) * (Qθ * S⁻¹ * Qθ) i j) := by
    let V33M := Matrix.of (fun r s ↦ V (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inr s)))
    have hRV33Rt : R * V33M * Rᵀ =
        (4 * c_B) • Qθ + (8 : ℝ) • (Qθ * S * Qθ) + (8 * β) • (Qθ * H * Qθ) +
          (c_B ^ 2 + momAsympOmega2 α₁ α₂ h S) • (Qθ * S⁻¹ * Qθ) := by
      have hV33_eq : V33M =
          (4 * c_B) • (S * S) + (8 : ℝ) • (S * S * S) + (8 * β) • (S * H * S) +
            (c_B ^ 2 + momAsympOmega2 α₁ α₂ h S) • S +
            (8 * β) • (H * (S * S)) + (4 * (β * (S.trace + (1 - 3 * β) * ‖h‖ ^ 2))) • (H * S) +
            (8 * β) • (S * (S * H)) + (4 * (β * (S.trace + (1 - 3 * β) * ‖h‖ ^ 2))) • (S * H) +
            (β * (2 * (S ^ 2).trace + S.trace ^ 2 + 2 * S.trace * ‖h‖ ^ 2 +
              4 * (h.ofLp ⬝ᵥ (S *ᵥ h.ofLp)) + (1 - 3 * β) * ‖h‖ ^ 4) * (1 - 3 * β) +
              β * (2 * (S ^ 2).trace + S.trace ^ 2) * (3 * β)) • H := by
        have hM_def : V33M =
            (4 * β * S.trace) • (S * H) + (8 * β) • (S ^ 2 * H) +
              (4 * β * (1 - 3 * β) * ‖h‖ ^ 2) • (S * H) +
              (2 * (S ^ 2).trace + S.trace ^ 2) • (S + β • H) +
              (4 : ℝ) •
                ((S.trace • S + (2 : ℝ) • S ^ 2 + (2 * β) • (H * S) +
                    (β * S.trace) • H + (2 * β) • (S * H) +
                    (β * (1 - 3 * β) * ‖h‖ ^ 2) • H + (β * ‖h‖ ^ 2) • S) * S) +
              (β * (2 * S.trace * ‖h‖ ^ 2 + 4 * (h.ofLp ⬝ᵥ (S *ᵥ h.ofLp)))) •
                (S + (1 - 3 * β) • H) +
              (β * (1 - 3 * β) * ‖h‖ ^ 4) • (S + (1 - 3 * β) • H) := by
          ext r s
          dsimp only [V33M, V]
          rw [momMomentBlockMatrix_def]
          simp only [Matrix.of_apply, hV33, β, H]
        rw [hM_def, momAsympOmega2_def, sq S]
        simp only [c_B, β]
        have hHS_mul : (H * S) * S = H * (S * S) := Matrix.mul_assoc H S S
        have hS2H_mul : (S * S) * H = S * (S * H) := Matrix.mul_assoc S S H
        simp only [Matrix.add_mul, Matrix.smul_mul, hHS_mul, hS2H_mul]
        simp only [smul_add, smul_smul, add_smul]
        module
      rw [hV33_eq]
      have hRHS2 : R * (H * (S * S)) * Rᵀ = 0 := by
        rw [← Matrix.mul_assoc, hRH, Matrix.zero_mul, Matrix.zero_mul]
      have hRHS : R * (H * S) * Rᵀ = 0 := by
        rw [← Matrix.mul_assoc, hRH, Matrix.zero_mul, Matrix.zero_mul]
      have hLHS2 : R * (S * (S * H)) * Rᵀ = 0 := by
        calc R * (S * (S * H)) * Rᵀ
            = R * (S * (S * (H * Rᵀ))) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hHRt, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
      have hLHS : R * (S * H) * Rᵀ = 0 := by
        calc R * (S * H) * Rᵀ
            = R * (S * (H * Rᵀ)) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hHRt, Matrix.mul_zero, Matrix.mul_zero]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hRS2Rt, hRS3Rt, hRSHSRt, hRSRt, hRHS2, hRHS, hLHS2, hLHS, hRH,
        smul_zero, add_zero]
    have hentry := congrFun (congrFun hRV33Rt i) j
    have hsum_eq : (∑ t : Fin p, ∑ s : Fin p,
        K3 i s * V (Sum.inr (Sum.inr s)) (Sum.inr (Sum.inr t)) * K3 j t) =
        c₃_scale ^ 2 * (R * V33M * Rᵀ) i j := by
      simp only [V33M, K3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsum_eq, hentry]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hT11, hT12, hT13, hT21, hT22, hT23, hT31, hT32, hT33]
  -- Combine all 9 blocks and match `momAsympCov α₁ α₂ h S i j`:
  rw [momAsympCov_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hθ_ne : θ ≠ 0 := by
    intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ S *ᵥ v.ofLp) h0
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, hSθ] at this
    exact hh (WithLp.ofLp_injective _ this)
  have hθ_norm_ne : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ_ne
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hh_norm_ne : ‖h‖ ≠ 0 := hh_pos.ne'
  have hcross : ‖θ‖⁻¹ * τ * β * γ * ‖h‖ ^ 2 * c₃_scale =
      ‖θ‖⁻¹ * ‖θ‖⁻¹ * (τ * (1 + β * τ)) := by
    dsimp only [c₃_scale]; field_simp [hθ_norm_ne, hβ_ne, hγ_ne, hh_norm_ne]
  have hdiv_sq : τ * (1 + β * τ) / ‖θ‖ ^ 2 = ‖θ‖⁻¹ * ‖θ‖⁻¹ * (τ * (1 + β * τ)) := by
    rw [div_eq_mul_inv, sq ‖θ‖, mul_inv]; ring
  rw [hcross, hdiv_sq, ← hω₁_eq]
  dsimp only [β, τ, θ, Qθ, H]
  ring

private lemma posSemidef_mul_mul_transpose {m n : Type*} [Finite m] [Fintype n] (A : Matrix m n ℝ)
    {V : Matrix n n ℝ} (hV : Matrix.PosSemidef V) :
    Matrix.PosSemidef (A * V * Aᵀ) := by
  have h := hV.conjTranspose_mul_mul_same Aᵀ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_transpose] using h

/-- Positive semidefiniteness of the asymptotic covariance matrix
$\boldsymbol{\Upsilon}_{\mathrm{M}}$ in Theorem `\label{theo:limiting_1}`. -/
theorem posSemidef_momAsympCov {p : ℕ} {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    (momAsympCov α₁ α₂ h S).PosSemidef := by
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  rw [← momAsympCov_eq_quadForm hα₂ hα hsum hh hS]
  exact posSemidef_mul_mul_transpose _
    (posSemidef_momJointLimitingCov hα₁ hα₂.le hsum h hS.posSemidef)

/-- **Asymptotic normality of the centered method-of-moments direction estimator**: for i.i.d.
observations from the centered two-component
Gaussian location mixture $\alpha_1 \mathcal{N}_p(-\alpha_2 \mathbf{h}, \boldsymbol{\Sigma}) +
\alpha_2 \mathcal{N}_p(\alpha_1 \mathbf{h}, \boldsymbol{\Sigma})$ ($\mathbf{h} \ne \mathbf{0}$,
$\alpha_1 > \alpha_2 > 0$, $\boldsymbol{\Sigma} > \mathbf{0}$),
$$\sqrt{n}\left(
  \frac{\hat{\boldsymbol{\theta}}_{\mathrm{M}}}{\|\hat{\boldsymbol{\theta}}_{\mathrm{M}}\|}
  - \frac{\boldsymbol{\theta}}{\|\boldsymbol{\theta}\|}\right)
  \rightsquigarrow \mathcal{N}_p(\mathbf{0}, \boldsymbol{\Upsilon}_{\mathrm{M}}).$$ -/
theorem limiting_methodOfMoments_centered {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • h) (α₁ • h) S X) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let θ := discriminantDir h S
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n •
        (‖momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω)‖⁻¹ •
            momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω) -
          ‖θ‖⁻¹ • θ))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 (momAsympCov α₁ α₂ h S)) := by
  dsimp only
  let β := mixtureBeta α₁ α₂
  let γ := mixtureGamma α₁ α₂
  let θ := discriminantDir h S
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  let V := momJointLimitingCov α₁ α₂ h S
  let J := momSampleLinearizationMatrix β γ h S
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  have hθ : θ ≠ 0 := discriminantDir_ne_zero hh hS
  have hV_psd : V.PosSemidef := posSemidef_momJointLimitingCov hα₁ hα₂.le hsum h hS.posSemidef
  have hJVJ_psd : (J * V * Jᵀ).PosSemidef := posSemidef_mul_mul_transpose J hV_psd
  have hjoint := joint_limiting_moments hα₁ hα₂.le hsum h hS.posSemidef hX
    (HasLaw.id (μ := multivariateGaussian 0 V))
  have hmap_J : (multivariateGaussian (0 : EuclideanSpace ℝ ((Fin p × Fin p) ⊕ Fin p)) V).map
      (fun v ↦ J.toEuclideanLin v) = multivariateGaussian 0 (J * V * Jᵀ) := by
    have h0 := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ((Fin p × Fin p) ⊕ Fin p)) hV_psd J 0
    simpa only [add_zero, map_zero] using h0
  have hJ_gauss : TendstoInDistribution
      (fun (n : ℕ) ω ↦ J.toEuclideanLin (Real.sqrt n • packVecPair
        (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω) - popCovMatrix μ_mix)
        (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω) - popThirdMomentVec μ_mix)))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 (J * V * Jᵀ)) := by
    have hc := hjoint.continuous_comp J.toEuclideanLin.toContinuousLinearMap.continuous
    refine ⟨hc.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hpm : (⟨(multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) (J * V * Jᵀ)).map id,
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) =
        ⟨(multivariateGaussian 0 V).map (J.toEuclideanLin.toContinuousLinearMap ∘ id),
          inferInstance⟩ := by
      apply Subtype.ext; simp only [Measure.map_id, Function.comp_id]; exact hmap_J.symm
    rw [hpm]; exact hc.tendsto
  have hlin := methodOfMoments_sample_linearization hα₂ hα hsum hh hS hX
  obtain ⟨_, hX_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hX
  have hsample_aemeas (n : ℕ) : AEMeasurable (fun ω (i : Fin n) ↦ X i.1 ω) P :=
    AEMeasurable.of_eval fun i : Fin n ↦ (hX_law i.1).aemeasurable
  have hθ_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ Real.sqrt n • (momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω) - θ)) P := by
    intro n
    exact ((((measurable_momSampleEstimator β γ).sub measurable_const).const_smul
      (Real.sqrt n)).comp_aemeasurable (hsample_aemeas n))
  have hθ_gauss := TendstoInDistribution.of_isLittleOInProb_sub hJ_gauss hθ_meas hlin
  have hY_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω)) P :=
    fun n ↦ (measurable_momSampleEstimator β γ).comp_aemeasurable (hsample_aemeas n)
  have hnorm_gauss := norm_inv_smul_tendstoInDistribution_of_smul_sub
    hY_meas hθ zero_lt_one hJVJ_psd (by simpa only [one_smul] using hθ_gauss)
  dsimp only at hnorm_gauss
  have hcov_eq :
      ((1 * ‖θ‖)⁻¹ • orthComplProjMatrix θ) * (J * V * Jᵀ) *
        ((1 * ‖θ‖)⁻¹ • orthComplProjMatrix θ)ᵀ =
      momAsympCov α₁ α₂ h S := by
    have hq := momAsympCov_eq_quadForm hα₂ hα hsum hh hS
    dsimp only at hq
    simpa only [one_mul, Matrix.mul_assoc, transpose_mul, transpose_smul] using hq
  rwa [hcov_eq] at hnorm_gauss

/-- **Asymptotic normality of the method-of-moments direction estimator
(`\label{theo:limiting_1}`, `main.tex` lines 136–143)**: for i.i.d. observations from the general
(not necessarily centered) two-component Gaussian location mixture
$\alpha_1 \mathcal{N}_p(\boldsymbol{\mu}_1, \boldsymbol{\Sigma}) +
\alpha_2 \mathcal{N}_p(\boldsymbol{\mu}_2, \boldsymbol{\Sigma})$ with
$\mathbf{h} = \boldsymbol{\mu}_2 - \boldsymbol{\mu}_1 \ne \mathbf{0}$,
$\alpha_1 > \alpha_2 > 0$, and $\boldsymbol{\Sigma} > \mathbf{0}$,
$$\sqrt{n}\left(
  \frac{\hat{\boldsymbol{\theta}}_{\mathrm{M}}}{\|\hat{\boldsymbol{\theta}}_{\mathrm{M}}\|}
  - \frac{\boldsymbol{\theta}}{\|\boldsymbol{\theta}\|}\right)
  \rightsquigarrow \mathcal{N}_p\left(\mathbf{0},
    \left\{\omega_1\omega_2 - \frac{\tau(1 + \beta\tau)}{\|\boldsymbol{\theta}\|^2}\right\}
      \mathbf{Q}_{\boldsymbol{\theta}}\boldsymbol{\Sigma}^{-1}\mathbf{Q}_{\boldsymbol{\theta}} +
    4\omega_1 \mathbf{Q}_{\boldsymbol{\theta}}(\boldsymbol{\Sigma} + \beta\mathbf{h}\mathbf{h}^\top)
      \mathbf{Q}_{\boldsymbol{\theta}}\right).$$ -/
theorem limiting_methodOfMoments {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X) :
    let h := μ₂ - μ₁
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let θ := discriminantDir h S
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n •
        (‖momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω)‖⁻¹ •
            momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω) -
          ‖θ‖⁻¹ • θ))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 (momAsympCov α₁ α₂ h S)) := by
  dsimp only
  let h := μ₂ - μ₁
  let β := mixtureBeta α₁ α₂
  let γ := mixtureGamma α₁ α₂
  let θ := discriminantDir h S
  have hh : h ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hXc : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • h) (α₁ • h) S
      (fun k ω ↦ X k ω - (α₁ • μ₁ + α₂ • μ₂)) :=
    hX.sub_mean hsum hS.posSemidef
  have hcent := limiting_methodOfMoments_centered hα₂ hα hsum hh hS hXc
  dsimp only at hcent
  have heq :
      (fun (n : ℕ) ω ↦ Real.sqrt n •
        (‖momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω - (α₁ • μ₁ + α₂ • μ₂))‖⁻¹ •
            momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω - (α₁ • μ₁ + α₂ • μ₂)) -
          ‖θ‖⁻¹ • θ)) =
      (fun (n : ℕ) ω ↦ Real.sqrt n •
        (‖momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω)‖⁻¹ •
            momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω) -
          ‖θ‖⁻¹ • θ)) := by
    funext n ω
    have htrans : momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω - (α₁ • μ₁ + α₂ • μ₂)) =
        momSampleEstimator β γ (fun i : Fin n ↦ X i.1 ω) := by
      simp [sub_eq_add_neg]
    rw [htrans]
  rw [← heq]
  exact hcent

end LimitingDistribution

end Papers.arxiv_2508_02412
