module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.HolderAccelerationThm

import Papers.arxiv_2506_13033.HolderPerturbation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Acceleration of Adaptive NAG-Free under Hölder-Continuous Hessian

Formalization of the main local acceleration theorem (`\label{thm:la}`,
`sections/sec_convergence_guarantees.tex`, lines 121–136; `appendices/app_local_acceleration.tex`,
lines 2880–3001) of *Adaptive Acceleration Without Strong Convexity Priors Or Restarts*
(`arXiv:2506.13033v3`) under standard Lean axioms:

- `nagFreeAdaptive_local_acceleration`: local acceleration for the full backtracking algorithm
  (`\label{alg:nag-free}`, `nagFreeAdaptiveX`) with `γ > 1`, `γL > 1`, `4 ≤ L / m`, `L < L₀`,
  and `HasLocallyHolderHessianAt`.
-/

namespace Papers.arxiv_2506_13033

open Set

public section

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  rw [← Real.sqrt_sq hb]
  exact Real.le_sqrt_of_sq_le h

private lemma isSmoothStronglyConvex_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) : 0 < L ∧ 0 < m := by
  rw [isSmoothStronglyConvex_def] at hf
  exact ⟨hf.1, hf.2.1⟩

private lemma rpow_inv_rpow_eq {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    (x ^ p⁻¹) ^ p = x := by
  rw [← Real.rpow_mul hx, inv_mul_cancel₀ (ne_of_gt hp), Real.rpow_one]

private lemma nagFreeAdaptive_shift_step_zero {d : ℕ} [NeZero d] {L m L₀ γ γL ω L_H δ_H α_H : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hLL₀ : L < L₀) (hω : 0 < ω) (hLH : 0 < L_H) (hδH : 0 < δ_H) (hαH : 0 < α_H)
    (hhol : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z - minimizer f‖ ≤ δ_H →
        DifferentiableAt ℝ (gradient f) z ∧
          ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤
            L_H * ‖z - minimizer f‖ ^ α_H)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_ne : x₀ ≠ minimizer f)
    (hsep0 : hessianEigenvalues f (minimizer f) 0 = m)
    (hinit : HasInitialModeBound ω f (minimizer f) x₀)
    {ε₁ : ℝ} (hε₁_δ : ε₁ ≤ δ_H)
    (hε₁_rad : L_H / L₀ * ε₁ ^ α_H ≤ m / (2 * L₀))
    (hε₁_mode : L_H / L₀ * ε₁ ^ α_H ≤ (1 - m / L₀) / (2 * Real.sqrt ω))
    (hx₀_eps : ‖x₀ - minimizer f‖ ≤ ε₁) :
    let x := nagFreeAdaptiveX f γ γL x₀ L₀
    let xStar := minimizer f
    ‖x 1 - xStar‖ ≤ ‖x₀ - xStar‖ ∧
      HasInitialModeBound (4 * ω / (1 - m / L₀) ^ 2) f xStar (x 1) ∧
      x 1 ≠ xStar := by
  intro x xStar
  have hL_pos : 0 < L := (isSmoothStronglyConvex_pos hf).1
  have hm : 0 < m := (isSmoothStronglyConvex_pos hf).2
  have hmL : m ≤ L := holderAcc_isSmoothStronglyConvex_m_le_L hf
  have hL₀_pos : 0 < L₀ := lt_trans hL_pos hLL₀
  have hm_lt_L₀ : m < L₀ := lt_of_le_of_lt hmL hLL₀
  have h1_sub_pos : 0 < 1 - m / L₀ := by rw [sub_pos, div_lt_one hL₀_pos]; exact hm_lt_L₀
  have hSym : (hessianOp f xStar).toLinearMap.IsSymmetric :=
    isSymmetric_hessianOp hf.differentiable
      (hhol xStar (by dsimp only [xStar]; simpa using le_of_lt hδH)).1
  have heq := fun t ↦ hf.nagFreeAdaptive_eq_nagFreeGeom_of_le γ γL x₀ (le_of_lt hLL₀) t
  have hx1_eq : x 1 = x₀ - L₀⁻¹ • gradient f x₀ := by
    dsimp [x]
    rw [(heq 1).1, nagFreeGeomX_succ, nagFreeGeomY_succ, nagFreeGeomX_zero,
      nagFreeGeomY_zero, nagFreeGeomM_zero, nagFreeExtrapStep_def, nagFreeMomentum_self,
      zero_smul, add_zero, nagFreeDescentStep_def]
  have hpert_eq : x 1 - xStar =
      ((x₀ - xStar) - L₀⁻¹ • hessianOp f xStar (x₀ - xStar)) -
        L₀⁻¹ • gradPert f xStar x₀ := by
    rw [hx1_eq, gradPert_apply]
    simp only [smul_sub]
    abel
  have hlin_coord : ∀ i : Fin d,
      eigenCoord f xStar ((x₀ - xStar) - L₀⁻¹ • hessianOp f xStar (x₀ - xStar)) i =
        (1 - hessianEigenvalues f xStar i / L₀) * eigenCoord f xStar (x₀ - xStar) i := by
    intro i
    rw [eigenCoord_sub_eq, eigenCoord_smul_eq, eigenCoord_hessianOp hSym]
    ring
  have hlin_norm : ‖(x₀ - xStar) - L₀⁻¹ • hessianOp f xStar (x₀ - xStar)‖ ≤
      (1 - m / L₀) * ‖x₀ - xStar‖ := by
    have hsq : ‖(x₀ - xStar) - L₀⁻¹ • hessianOp f xStar (x₀ - xStar)‖ ^ 2 ≤
        ((1 - m / L₀) * ‖x₀ - xStar‖) ^ 2 := by
      rw [← sum_eigenCoord_sq_eq_norm_sq f xStar, mul_pow,
        ← sum_eigenCoord_sq_eq_norm_sq f xStar (x₀ - xStar),
        Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [hlin_coord i, mul_pow]
      have hlam := hf.hessianEigenvalues_mem_Icc
        (hhol xStar (by dsimp only [xStar]; simpa using le_of_lt hδH)).1 i
      have hlo : 0 ≤ 1 - hessianEigenvalues f xStar i / L₀ := by
        rw [sub_nonneg, div_le_one hL₀_pos]
        exact le_of_lt (lt_of_le_of_lt hlam.2 hLL₀)
      have hhi : 1 - hessianEigenvalues f xStar i / L₀ ≤ 1 - m / L₀ := by
        have : m / L₀ ≤ hessianEigenvalues f xStar i / L₀ :=
          div_le_div_of_nonneg_right hlam.1 (le_of_lt hL₀_pos)
        linarith
      have hsq_le : (1 - hessianEigenvalues f xStar i / L₀) ^ 2 ≤ (1 - m / L₀) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    apply le_of_sq_le_sq_nonneg (by positivity) hsq
  have hx₀_δH : ‖x₀ - xStar‖ ≤ δ_H := le_trans hx₀_eps hε₁_δ
  have hgp_le : ‖gradPert f xStar x₀‖ ≤ L_H * ‖x₀ - xStar‖ ^ α_H * ‖x₀ - xStar‖ := by
    rw [gradPert_apply]
    have h1 := norm_grad_sub_hessianOp_le_holder hf (le_of_lt hLH) (le_of_lt hδH) (le_of_lt hαH)
      hhol hx₀_δH
    have hnn : 0 ≤ ‖x₀ - xStar‖ := norm_nonneg _
    rw [Real.rpow_add' hnn (by linarith), Real.rpow_one] at h1
    calc ‖gradient f x₀ - (hessianOp f xStar) (x₀ - xStar)‖
        ≤ L_H * (‖x₀ - xStar‖ * ‖x₀ - xStar‖ ^ α_H) := h1
      _ = L_H * ‖x₀ - xStar‖ ^ α_H * ‖x₀ - xStar‖ := by ring
  have hpow_eps : ‖x₀ - xStar‖ ^ α_H ≤ ε₁ ^ α_H :=
    Real.rpow_le_rpow (norm_nonneg _) hx₀_eps (le_of_lt hαH)
  have hpert_norm : ‖L₀⁻¹ • gradPert f xStar x₀‖ ≤ L_H / L₀ * ε₁ ^ α_H * ‖x₀ - xStar‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hL₀_pos))]
    calc L₀⁻¹ * ‖gradPert f xStar x₀‖
        ≤ L₀⁻¹ * (L_H * ‖x₀ - xStar‖ ^ α_H * ‖x₀ - xStar‖) := by gcongr
      _ = (L_H / L₀ * ‖x₀ - xStar‖ ^ α_H) * ‖x₀ - xStar‖ := by ring
      _ ≤ (L_H / L₀ * ε₁ ^ α_H) * ‖x₀ - xStar‖ := by gcongr
  have hx1_le : ‖x 1 - xStar‖ ≤ ‖x₀ - xStar‖ := by
    rw [hpert_eq]
    calc ‖((x₀ - xStar) - L₀⁻¹ • hessianOp f xStar (x₀ - xStar)) - L₀⁻¹ • gradPert f xStar x₀‖
        ≤ ‖(x₀ - xStar) - L₀⁻¹ • hessianOp f xStar (x₀ - xStar)‖ + ‖L₀⁻¹ • gradPert f xStar x₀‖ :=
          norm_sub_le _ _
      _ ≤ (1 - m / L₀) * ‖x₀ - xStar‖ + (m / (2 * L₀)) * ‖x₀ - xStar‖ := by
          gcongr
          exact le_trans hpert_norm (mul_le_mul_of_nonneg_right hε₁_rad (norm_nonneg _))
      _ = (1 - m / (2 * L₀)) * ‖x₀ - xStar‖ := by ring
      _ ≤ 1 * ‖x₀ - xStar‖ := by
          have : 0 ≤ m / (2 * L₀) := by positivity
          gcongr; linarith
      _ = ‖x₀ - xStar‖ := one_mul _
  have hinit' := hinit
  rw [hasInitialModeBound_def] at hinit'
  have hc0_abs : ‖x₀ - xStar‖ ≤ Real.sqrt ω * |eigenCoord f xStar (x₀ - xStar) 0| := by
    apply le_of_sq_le_sq_nonneg (by positivity)
    rw [mul_pow, Real.sq_sqrt (le_of_lt hω), sq_abs]
    exact hinit'.2
  have hgp_coord : |eigenCoord f xStar (L₀⁻¹ • gradPert f xStar x₀) 0| ≤
      (1 - m / L₀) / 2 * |eigenCoord f xStar (x₀ - xStar) 0| := by
    have hcoord_le : |eigenCoord f xStar (L₀⁻¹ • gradPert f xStar x₀) 0| ≤
        ‖L₀⁻¹ • gradPert f xStar x₀‖ := by
      apply le_of_sq_le_sq_nonneg (norm_nonneg _)
      rw [sq_abs, ← sum_eigenCoord_sq_eq_norm_sq f xStar (L₀⁻¹ • gradPert f xStar x₀)]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    calc |eigenCoord f xStar (L₀⁻¹ • gradPert f xStar x₀) 0|
        ≤ ‖L₀⁻¹ • gradPert f xStar x₀‖ := hcoord_le
      _ ≤ (L_H / L₀ * ε₁ ^ α_H) * ‖x₀ - xStar‖ := hpert_norm
      _ ≤ ((1 - m / L₀) / (2 * Real.sqrt ω)) *
            (Real.sqrt ω * |eigenCoord f xStar (x₀ - xStar) 0|) := by
          gcongr
      _ = (1 - m / L₀) / 2 * |eigenCoord f xStar (x₀ - xStar) 0| := by
          field_simp [Real.sqrt_ne_zero'.mpr hω]
  have hx1_coord : (1 - m / L₀) / 2 * |eigenCoord f xStar (x₀ - xStar) 0| ≤
      |eigenCoord f xStar (x 1 - xStar) 0| := by
    conv_rhs => rw [hpert_eq, eigenCoord_sub_eq, hlin_coord 0, hsep0]
    have hrev := abs_sub_abs_le_abs_sub
      ((1 - m / L₀) * eigenCoord f xStar (x₀ - xStar) 0)
      (eigenCoord f xStar (L₀⁻¹ • gradPert f xStar x₀) 0)
    rw [abs_mul, abs_of_pos h1_sub_pos] at hrev
    linarith
  have hmode1 : HasInitialModeBound (4 * ω / (1 - m / L₀) ^ 2) f xStar (x 1) := by
    rw [hasInitialModeBound_def]
    refine ⟨by positivity, ?_⟩
    have hsq1 : ‖x 1 - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx1_le 2
    have hsq_coord : ((1 - m / L₀) / 2) ^ 2 * eigenCoord f xStar (x₀ - xStar) 0 ^ 2 ≤
        eigenCoord f xStar (x 1 - xStar) 0 ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hx1_coord 2
      simpa [mul_pow, sq_abs] using h1
    calc ‖x 1 - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := hsq1
      _ ≤ ω * eigenCoord f xStar (x₀ - xStar) 0 ^ 2 := hinit'.2
      _ = (4 * ω / (1 - m / L₀) ^ 2) *
            (((1 - m / L₀) / 2) ^ 2 * eigenCoord f xStar (x₀ - xStar) 0 ^ 2) := by
          field_simp [ne_of_gt h1_sub_pos]; ring
      _ ≤ (4 * ω / (1 - m / L₀) ^ 2) * eigenCoord f xStar (x 1 - xStar) 0 ^ 2 := by gcongr
  have hx1_ne : x 1 ≠ xStar := by
    intro heq1
    have hc0_ne : eigenCoord f xStar (x₀ - xStar) 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero] at hinit'
      exact hx₀_ne
        (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hinit'.2 (sq_nonneg _)))))
    have hc1_0 : eigenCoord f xStar (x 1 - xStar) 0 = 0 := by
      rw [heq1, sub_self, eigenCoord_eq_inner, inner_zero_right]
    rw [hc1_0, abs_zero] at hx1_coord
    have hpos : 0 < (1 - m / L₀) / 2 * |eigenCoord f xStar (x₀ - xStar) 0| :=
      mul_pos (by linarith) (abs_pos.mpr hc0_ne)
    linarith
  exact ⟨hx1_le, hmode1, hx1_ne⟩

private lemma nagFreeAdaptive_shift_isNagFree {d : ℕ} [NeZero d] {L m L₀ γ γL : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hLL₀ : L < L₀) (hγ : 1 < γ) (hγL : 1 < γL) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀_ne : x₀ ≠ minimizer f) :
    let x := nagFreeAdaptiveX f γ γL x₀ L₀
    let y := nagFreeAdaptiveY f γ γL x₀ L₀
    let mEst := nagFreeAdaptiveM f γ γL x₀ L₀
    IsNagFreeTrajectory L f L₀ (fun k ↦ x (k + 1)) (fun k ↦ y (k + 1)) (fun k ↦ mEst (k + 1)) ∧
      SatisfiesGeometricUpdateWeak m γ (fun k ↦ mEst (k + 1)) := by
  intro x y mEst
  have hL_pos : 0 < L := (isSmoothStronglyConvex_pos hf).1
  have hm : 0 < m := (isSmoothStronglyConvex_pos hf).2
  have hmL : m ≤ L := holderAcc_isSmoothStronglyConvex_m_le_L hf
  have hL₀_pos : 0 < L₀ := lt_trans hL_pos hLL₀
  have hprops := hf.nagFreeAdaptive_properties hγ hγL x₀ hL₀_pos
  obtain ⟨_, _, _, _, hy_tr, hx_tr, hm_anti_a, _, _⟩ :=
    (isNagFreeAdaptiveTrajectory_def _ _ _ _ _).mp hprops.1
  have hgeom_mEst : SatisfiesGeometricUpdateWeak m γ mEst :=
    hprops.2.2.2 (le_trans hmL (le_of_lt hLL₀))
  rw [satisfiesGeometricUpdateWeak_def] at hgeom_mEst
  have heq := fun t ↦ hf.nagFreeAdaptive_eq_nagFreeGeom_of_le γ γL x₀ (le_of_lt hLL₀) t
  have hy1_x1 : y 1 = x 1 := by
    dsimp [x, y]
    rw [(heq 1).1, (heq 1).2.1, nagFreeGeomX_succ, nagFreeGeomM_zero, nagFreeExtrapStep_def,
      nagFreeMomentum_self, zero_smul, add_zero]
  have hm1_le : mEst 1 ≤ L := hf.nagFreeAdaptiveM_succ_le_of_lt x₀ hLL₀ hx₀_ne
  refine ⟨?_, ?_⟩
  · rw [isNagFreeTrajectory_def]
    refine ⟨hy1_x1, fun k ↦ ?_, fun k ↦ ?_,
      fun a b hab ↦ hm_anti_a (Nat.add_le_add_right hab 1),
      hm1_le, fun k ↦ ?_, fun k hk ↦ ?_, fun k hne hcurv ↦ ?_⟩
    · dsimp [y, x]
      rw [hy_tr (k + 1), (heq (k + 1)).2.2.2.2]
    · dsimp [x, y, mEst]
      rw [hx_tr (k + 1), (heq (k + 1)).2.2.2.2]
    · exact lt_of_lt_of_le (div_pos hm (by linarith)) (hgeom_mEst.2.1 (k + 1))
    · have h1 := (heq (k + 2)).2.2.1
      have h2 := (heq (k + 1)).2.2.1
      have hgx2 : x (k + 2) = nagFreeGeomX f L₀ γ x₀ L₀ (k + 2) := (heq (k + 2)).1
      have hgx1 : x (k + 1) = nagFreeGeomX f L₀ γ x₀ L₀ (k + 1) := (heq (k + 1)).1
      have hgm_succ := nagFreeGeomM_succ f L₀ γ x₀ L₀ (k + 1)
      dsimp only [mEst] at hk ⊢
      rw [show k + 1 + 1 = k + 2 by ring] at hk hgm_succ ⊢
      rw [h1, h2, hgm_succ, ← hgx2, ← hgx1] at hk ⊢
      split_ifs at hk ⊢ with heqx hlt_c
      · exact absurd hk (lt_irrefl _)
      · exact ⟨heqx, hlt_c, min_le_left _ _⟩
      · exact absurd hk (lt_irrefl _)
    · have h1 := (heq (k + 2)).2.2.1
      have h2 := (heq (k + 1)).2.2.1
      have hgx2 : x (k + 2) = nagFreeGeomX f L₀ γ x₀ L₀ (k + 2) := (heq (k + 2)).1
      have hgx1 : x (k + 1) = nagFreeGeomX f L₀ γ x₀ L₀ (k + 1) := (heq (k + 1)).1
      have hgm_succ := nagFreeGeomM_succ f L₀ γ x₀ L₀ (k + 1)
      dsimp only [mEst] at hcurv ⊢
      rw [show k + 1 + 1 = k + 2 by ring] at hgm_succ ⊢
      rw [h1, hgm_succ, ← hgx2, ← hgx1, ← h2]
      simp only [hne, hcurv, ↓reduceIte]
      exact min_le_left _ _
  · rw [satisfiesGeometricUpdateWeak_def]
    exact ⟨hγ, fun k ↦ hgeom_mEst.2.1 (k + 1), fun k hk ↦ hgeom_mEst.2.2 (k + 1) hk⟩

/-- Local acceleration (`\label{thm:la}`, `sections/sec_convergence_guarantees.tex`, lines 121–136)
of the full adaptive NAG-free algorithm (`\label{alg:nag-free}`, `nagFreeAdaptiveX`) for
arbitrary `γ > 1`, `γL > 1`, `4 ≤ L / m`, `L < L₀`, and `HasLocallyHolderHessianAt`. -/
theorem nagFreeAdaptive_local_acceleration {d : ℕ} [NeZero d] {L m L₀ γ γL δLam ω : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hH : HasLocallyHolderHessianAt f (minimizer f))
    (hκ : 4 ≤ L / m) (hLL₀ : L < L₀) (hγ : 1 < γ) (hγL : 1 < γL)
    (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    ∃ C > 0, ∃ ε > 0,
      ∀ x₀ : EuclideanSpace ℝ (Fin d),
        HasEigenvalueSeparation δLam L m f (minimizer f) (nagFreeAdaptiveM f γ γL x₀ L₀) →
        HasInitialModeBound ω f (minimizer f) x₀ →
        ‖x₀ - minimizer f‖ ≤ ε →
        ∀ t : ℕ,
          ‖nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1) - minimizer f‖ ≤
            C * accRate (localAccSigmaV3 γ * (L₀ / m)) ^ t * ‖x₀ - minimizer f‖ := by
  have hL_pos : 0 < L := (isSmoothStronglyConvex_pos hf).1
  have hm : 0 < m := (isSmoothStronglyConvex_pos hf).2
  have hmL : m ≤ L := holderAcc_isSmoothStronglyConvex_m_le_L hf
  have hL₀_pos : 0 < L₀ := lt_trans hL_pos hLL₀
  have h1_sub_pos : 0 < 1 - m / L₀ := by
    rw [sub_pos, div_lt_one hL₀_pos]; exact lt_of_le_of_lt hmL hLL₀
  set ω' := 4 * ω / (1 - m / L₀) ^ 2
  have hω' : 0 < ω' := by positivity
  obtain ⟨C_loc, hC_loc, ε_loc, hε_loc, hloc⟩ :=
    local_acceleration_holder hf hH hκ hLL₀ hγ hδLam hω'
  obtain ⟨L_H, hLH_pos, δ_H, hδH_pos, α_H, hαH_pos, hhol⟩ := hasLocallyHolderHessianAt_iff.mp hH
  set bound_grad := min (m / (2 * L₀)) ((1 - m / L₀) / (2 * Real.sqrt ω))
  have hbound_grad_pos : 0 < bound_grad := lt_min (by positivity) (by positivity)
  set ε₁ := min δ_H ((bound_grad / (L_H / L₀)) ^ α_H⁻¹)
  have hε₁_pos : 0 < ε₁ :=
    lt_min hδH_pos (Real.rpow_pos_of_pos (div_pos hbound_grad_pos (div_pos hLH_pos hL₀_pos)) _)
  set δm := min (1 / 2 : ℝ) ((γ - 1) / 2)
  set δu := δm / 2
  have hδm_pos : 0 < δm := lt_min (by norm_num) (by linarith)
  set κBar := L₀ / m
  have hκBar_ge4 : 4 ≤ κBar :=
    le_trans hκ (div_le_div_of_nonneg_right (le_of_lt hLL₀) (le_of_lt hm))
  set σ := quadSigma γ δm δu κBar
  have hσ_ge_γ : γ ≤ σ := by dsimp [σ]; rw [quadSigma_def]; exact le_max_left _ _
  have hz_ge4 : 4 ≤ σ * κBar := by nlinarith
  obtain ⟨hr_quarter, hr_one, hδ0, hδ1, hstep_acc, hr2_ge, hr2_lt⟩ :=
    holderAcc_accRate_le_two_mul_step hz_ge4
  set r := accRate (σ * κBar)
  set r2 := accRate (2 * σ * κBar)
  have hr2_eq : r2 = accRate (2 * (σ * κBar)) := by dsimp [r2]; ring_nf
  rw [← hr2_eq] at hr2_ge hr2_lt hstep_acc
  set δ := 1 / (8 * Real.sqrt (σ * κBar))
  set M_lyap := 1312 / δ ^ 3
  have hM_lyap_pos : 0 < M_lyap := by positivity
  set pert_coeff := 4 * L_H / L₀ * Real.sqrt M_lyap
  have hpert_coeff_pos : 0 < pert_coeff := by positivity
  set B_seg := min δ_H ((δ / pert_coeff) ^ α_H⁻¹)
  have hB_pos : 0 < B_seg := lt_min hδH_pos (Real.rpow_pos_of_pos (div_pos hδ0 hpert_coeff_pos) _)
  have hB_le : B_seg ≤ δ_H := min_le_left _ _
  have hstep_rate_le : (1 + δ) * r + pert_coeff * B_seg ^ α_H ≤ r2 := by
    have hB_pow : B_seg ^ α_H ≤ ((δ / pert_coeff) ^ α_H⁻¹) ^ α_H :=
      Real.rpow_le_rpow (le_of_lt hB_pos) (min_le_right _ _) (le_of_lt hαH_pos)
    rw [rpow_inv_rpow_eq (div_nonneg (le_of_lt hδ0) (le_of_lt hpert_coeff_pos)) hαH_pos] at hB_pow
    have hpert_le : pert_coeff * B_seg ^ α_H ≤ δ := by
      calc pert_coeff * B_seg ^ α_H ≤ pert_coeff * (δ / pert_coeff) := by gcongr
        _ = δ := mul_div_cancel₀ δ (ne_of_gt hpert_coeff_pos)
    linarith
  have hstep_rate_le1 : (1 + δ) * r + pert_coeff * B_seg ^ α_H ≤ 1 :=
    le_trans hstep_rate_le (le_of_lt hr2_lt)
  set rV3 := accRate (localAccSigmaV3 γ * κBar)
  have hsig_le : 2 * σ ≤ localAccSigmaV3 γ := by
    apply two_mul_quadSigma_le_localAccSigmaV3 hγ
    linarith
  have hr2_le_rV3 : r2 ≤ rV3 := by
    rw [hr2_eq]
    apply accRate_mono_right
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsig_le (by positivity)
    · have : 2 * γ ≤ localAccSigmaV3 γ := by
        rw [localAccSigmaV3_def]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      nlinarith
  have hrV3_pos : 0 < rV3 := lt_of_lt_of_le (by linarith) hr2_le_rV3
  set ε := min ε₁ (min ε_loc (B_seg / (4 * Real.sqrt M_lyap)))
  have hε_pos : 0 < ε := by positivity
  set C := max 1 (max (C_loc / rV3) (4 * Real.sqrt M_lyap / rV3))
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C, hC_pos, ε, hε_pos, ?_⟩
  intro x₀ hsep hinit hx₀_eps t
  set x := nagFreeAdaptiveX f γ γL x₀ L₀
  set y := nagFreeAdaptiveY f γ γL x₀ L₀
  set mEst := nagFreeAdaptiveM f γ γL x₀ L₀
  by_cases hx₀_eq : x₀ = minimizer f
  · have heq := fun k ↦ hf.nagFreeAdaptive_eq_nagFreeGeom_of_le γ γL x₀ (le_of_lt hLL₀) k
    have hzero := holderAcc_nagFreeTrajectory_eq_minimizer_of_eq hf
      (by rw [nagFreeGeomY_zero, nagFreeGeomX_zero])
      (nagFreeGeomY_succ f L₀ γ x₀ L₀) (nagFreeGeomX_succ f L₀ γ x₀ L₀)
      (by rw [nagFreeGeomX_zero]; exact hx₀_eq) (t + 1)
    change ‖x (t + 1) - minimizer f‖ ≤ C * rV3 ^ t * ‖x₀ - minimizer f‖
    rw [show x (t + 1) = nagFreeGeomX f L₀ γ x₀ L₀ (t + 1) from (heq (t + 1)).1, hzero.1,
      sub_self, norm_zero]
    positivity
  · have hε₁_le_δ : ε₁ ≤ δ_H := min_le_left _ _
    have hε₁_pow : L_H / L₀ * ε₁ ^ α_H ≤ bound_grad := by
      have h1 : ε₁ ^ α_H ≤ ((bound_grad / (L_H / L₀)) ^ α_H⁻¹) ^ α_H :=
        Real.rpow_le_rpow (le_of_lt hε₁_pos) (min_le_right _ _) (le_of_lt hαH_pos)
      rw [rpow_inv_rpow_eq (div_nonneg (le_of_lt hbound_grad_pos)
        (div_nonneg (le_of_lt hLH_pos) (le_of_lt hL₀_pos))) hαH_pos] at h1
      calc L_H / L₀ * ε₁ ^ α_H ≤ L_H / L₀ * (bound_grad / (L_H / L₀)) := by gcongr
        _ = bound_grad := mul_div_cancel₀ _ (ne_of_gt (div_pos hLH_pos hL₀_pos))
    have hsep_ev := hsep
    rw [hasEigenvalueSeparation_def] at hsep_ev
    obtain ⟨hx1_le, hmode1, hx1_ne⟩ := nagFreeAdaptive_shift_step_zero hf hLL₀ hω hLH_pos hδH_pos
      hαH_pos hhol hx₀_eq hsep_ev.2.1 hinit hε₁_le_δ (le_trans hε₁_pow (min_le_left _ _))
      (le_trans hε₁_pow (min_le_right _ _)) (le_trans hx₀_eps (min_le_left _ _))
    by_cases hm1 : m ≤ mEst 1
    · obtain ⟨htrajS, hgeomS⟩ := nagFreeAdaptive_shift_isNagFree hf hLL₀ hγ hγL hx₀_eq
      have hsepS : HasEigenvalueSeparation δLam L m f (minimizer f) (fun k ↦ mEst (k + 1)) := by
        rw [hasEigenvalueSeparation_def]
        exact ⟨hsep_ev.1, hsep_ev.2.1, fun k i hi ↦ hsep_ev.2.2 (k + 1) i hi⟩
      rcases t with _ | t
      · simp only [zero_add, pow_zero, mul_one]
        calc ‖x 1 - minimizer f‖ ≤ ‖x₀ - minimizer f‖ := hx1_le
          _ ≤ C * ‖x₀ - minimizer f‖ := le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
      · have hx1_eps : ‖x 1 - minimizer f‖ ≤ ε_loc :=
          le_trans hx1_le (le_trans hx₀_eps (le_trans (min_le_right _ _) (min_le_left _ _)))
        have hloc_t := hloc htrajS hgeomS hsepS hmode1 hx1_eps t
        have hC_ge : C_loc / rV3 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
        have hC_mul : C_loc ≤ C * rV3 := (div_le_iff₀ hrV3_pos).mp hC_ge
        calc ‖x (t + 1 + 1) - minimizer f‖
            ≤ C_loc * rV3 ^ t * ‖x 1 - minimizer f‖ := hloc_t
          _ ≤ (C * rV3) * rV3 ^ t * ‖x₀ - minimizer f‖ := by gcongr
          _ = C * rV3 ^ (t + 1) * ‖x₀ - minimizer f‖ := by ring
    · push Not at hm1
      rcases t with _ | t
      · simp only [zero_add, pow_zero, mul_one]
        calc ‖x 1 - minimizer f‖ ≤ ‖x₀ - minimizer f‖ := hx1_le
          _ ≤ C * ‖x₀ - minimizer f‖ := le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
      · have heq := fun k ↦ hf.nagFreeAdaptive_eq_nagFreeGeom_of_le γ γL x₀ (le_of_lt hLL₀) k
        have hprops := hf.nagFreeAdaptive_properties hγ hγL x₀ hL₀_pos
        have hgeom_mEst := hprops.2.2.2 (le_trans hmL (le_of_lt hLL₀))
        rw [satisfiesGeometricUpdateWeak_def] at hgeom_mEst
        obtain ⟨_, _, _, _, hy_tr, hx_tr, hm_anti_a, _, _⟩ :=
          (isNagFreeAdaptiveTrajectory_def _ _ _ _ _).mp hprops.1
        have hmS_const : ∀ k : ℕ, mEst (k + 1) = mEst 1 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            by_contra hne
            have hlt : mEst (k + 2) < mEst (k + 1) :=
              lt_of_le_of_ne (hm_anti_a (Nat.le_succ (k + 1))) (by rw [ih]; exact hne)
            have h1 := (heq (k + 2)).2.2.1
            have h2 := (heq (k + 1)).2.2.1
            have hgx2 : x (k + 2) = nagFreeGeomX f L₀ γ x₀ L₀ (k + 2) := (heq (k + 2)).1
            have hgx1 : x (k + 1) = nagFreeGeomX f L₀ γ x₀ L₀ (k + 1) := (heq (k + 1)).1
            have hgm_succ := nagFreeGeomM_succ f L₀ γ x₀ L₀ (k + 1)
            change mEst (k + 1 + 1) < mEst (k + 1) at hlt
            dsimp only [mEst] at hlt
            rw [h1, h2, hgm_succ, ← hgx2, ← hgx1] at hlt
            split_ifs at hlt with heqx hlt_c
            · exact absurd hlt (lt_irrefl _)
            · have hcurv := (hf.effectiveCurvature_mem_Icc heqx).1
              linarith [ih]
            · exact absurd hlt (lt_irrefl _)
        have hy_stepS : ∀ k, y (k + 2) = nagFreeDescentStep f L₀ (x (k + 1)) := fun k ↦ by
          dsimp [y, x]
          rw [hy_tr (k + 1), (heq (k + 1)).2.2.2.2]
        have hx_stepS : ∀ k, x (k + 2) =
          nagFreeExtrapStep L₀ (mEst (k + 1)) (y (k + 2)) (y (k + 1)) :=
          fun k ↦ by
            dsimp [x, y, mEst]
            rw [hx_tr (k + 1), (heq (k + 1)).2.2.2.2]
        have hy1_x1 : y 1 = x 1 := by
          dsimp [x, y]
          rw [(heq 1).1, (heq 1).2.1, nagFreeGeomX_succ, nagFreeGeomM_zero, nagFreeExtrapStep_def,
            nagFreeMomentum_self, zero_smul, add_zero]
        have hm1_pos : 0 < mEst 1 := lt_of_lt_of_le (div_pos hm (by linarith)) (hgeom_mEst.2.1 1)
        have hm1_le_L₀ : mEst 1 ≤ L₀ := le_of_lt (lt_trans hm1 (lt_of_le_of_lt hmL hLL₀))
        have hx2_le : ‖x 2 - minimizer f‖ ≤ 3 * ‖x 1 - minimizer f‖ :=
          holderAcc_norm_nagFree_first_two_steps hf (le_of_lt hLL₀) hm1_pos hm1_le_L₀ (y 2) (x 2)
            (hy_stepS 0) (by rw [hx_stepS 0, hy1_x1])
        set R_S1 := Real.sqrt
          (∑ i : Fin d, modeNormSq (modeState f (minimizer f) (fun k ↦ x (k + 1)) i 1))
        have hR_S1_sq : R_S1 ^ 2 = ‖x 1 - minimizer f‖ ^ 2 + ‖x 2 - minimizer f‖ ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ modeNormSq_nonneg _))]
          exact sum_modeNormSq_modeState_succ f (minimizer f) (fun k ↦ x (k + 1)) 0
        have hR_S1_le : R_S1 ≤ 4 * ‖x₀ - minimizer f‖ := by
          apply le_of_sq_le_sq_nonneg (by positivity)
          rw [hR_S1_sq]
          have h1sq : ‖x 1 - minimizer f‖ ^ 2 ≤ ‖x₀ - minimizer f‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hx1_le 2
          have h2sq : ‖x 2 - minimizer f‖ ^ 2 ≤ (3 * ‖x₀ - minimizer f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
          linarith [show (4 * ‖x₀ - minimizer f‖) ^ 2 =
            ‖x₀ - minimizer f‖ ^ 2 + (3 * ‖x₀ - minimizer f‖) ^ 2 +
              6 * ‖x₀ - minimizer f‖ ^ 2 from by ring, sq_nonneg ‖x₀ - minimizer f‖]
        have hinit_B : Real.sqrt M_lyap * R_S1 ≤ B_seg := by
          have hε_le : ε ≤ B_seg / (4 * Real.sqrt M_lyap) :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          calc Real.sqrt M_lyap * R_S1 ≤ Real.sqrt M_lyap * (4 * ‖x₀ - minimizer f‖) := by gcongr
            _ ≤ Real.sqrt M_lyap * (4 * ε) := by gcongr
            _ ≤ Real.sqrt M_lyap * (4 * (B_seg / (4 * Real.sqrt M_lyap))) := by gcongr
            _ = B_seg := by field_simp [Real.sqrt_ne_zero'.mpr hM_lyap_pos]
        have hρ_seg : ∀ i : Fin d,
            nagSpectralRadius L₀ (mEst 1) (hessianEigenvalues f (minimizer f) i) ≤ r := by
          intro i
          exact nagSpectralRadius_le_quadSigma_rate_of_one_lt hm hmL hLL₀ hγ hδm_pos
            (hgeom_mEst.2.1 1) (by nlinarith) (le_trans (le_of_lt hm1) hmL)
            (hf.hessianEigenvalues_mem_Icc
              (hhol (minimizer f) (by simpa using le_of_lt hδH_pos)).1 i)
        have hseg := modeState_perturbed_lyap_const_seg_holder hf hL₀_pos (le_of_lt hLH_pos)
          hδH_pos hαH_pos hhol (x := fun k ↦ x (k + 1)) (y := fun k ↦ y (k + 1))
          (mEst := fun k ↦ mEst (k + 1)) hy_stepS hx_stepS hr_quarter hr_one hδ0 hδ1
          (le_rfl : 1 ≤ 1) (Nat.succ_pos t)
          (fun k _ ↦ by simp only [hmS_const])
          (fun _ ↦ by simp only [hmS_const]; exact hm1_pos)
          (fun _ ↦ by simp only [hmS_const]; exact hm1_le_L₀)
          (fun _ ↦ by simp only [hmS_const]; exact hρ_seg)
          hB_le hinit_B hstep_rate_le1
        have hxt_le_R : ‖x (t + 1 + 1) - minimizer f‖ ≤
            Real.sqrt (∑ i : Fin d,
              modeNormSq (modeState f (minimizer f) (fun k ↦ x (k + 1)) i (t + 1))) := by
          have hsum := sum_modeNormSq_modeState_succ f (minimizer f) (fun k ↦ x (k + 1)) t
          rw [← Real.sqrt_sq (norm_nonneg (x (t + 1 + 1) - minimizer f))]
          apply Real.sqrt_le_sqrt
          rw [hsum]
          linarith [sq_nonneg ‖x (t + 1) - minimizer f‖]
        have hpow_le : ((1 + δ) * r + pert_coeff * B_seg ^ α_H) ^ (t + 1 - 1) ≤ rV3 ^ t := by
          have h_nn : 0 ≤ (1 + δ) * r + pert_coeff * B_seg ^ α_H := by
            have : 0 ≤ B_seg ^ α_H := Real.rpow_nonneg (le_of_lt hB_pos) _
            dsimp [pert_coeff]; positivity
          simpa using pow_le_pow_left₀ h_nn (le_trans hstep_rate_le hr2_le_rV3) t
        have hC_ge : 4 * Real.sqrt M_lyap / rV3 ≤ C :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have hC_mul : 4 * Real.sqrt M_lyap ≤ C * rV3 := (div_le_iff₀ hrV3_pos).mp hC_ge
        calc ‖x (t + 1 + 1) - minimizer f‖
            ≤ Real.sqrt (∑ i : Fin d,
                modeNormSq (modeState f (minimizer f) (fun k ↦ x (k + 1)) i (t + 1))) :=
              hxt_le_R
          _ ≤ Real.sqrt M_lyap * ((1 + δ) * r + pert_coeff * B_seg ^ α_H) ^ (t + 1 - 1) * R_S1 :=
            hseg
          _ ≤ Real.sqrt M_lyap * rV3 ^ t * (4 * ‖x₀ - minimizer f‖) := by gcongr
          _ = 4 * Real.sqrt M_lyap * rV3 ^ t * ‖x₀ - minimizer f‖ := by ring
          _ ≤ (C * rV3) * rV3 ^ t * ‖x₀ - minimizer f‖ := by gcongr
          _ = C * rV3 ^ (t + 1) * ‖x₀ - minimizer f‖ := by ring

end

end Papers.arxiv_2506_13033
