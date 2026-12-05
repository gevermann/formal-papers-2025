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

public import Papers.arxiv_2506_13033.HolderPerturbedLyapunov

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Acceleration under Hölder-Continuous Hessian: Base Helpers (`m₀ < m`)

Shared helper bounds and the `m₀ < m` parametric regime for local acceleration under locally
Hölder-smooth Hessian (`arXiv:2506.13033v3`) under standard Lean axioms:

- `holderAcc_accRate_le_two_mul_step`: `accRate` doubling perturbation inequality.
- `holderAcc_nagFreeTrajectory_eq_minimizer_of_eq` and `holderAcc_norm_nagFree_first_two_steps`:
  fixed-point and first-step norm estimates.
- `holderAcc_local_acceleration_parametric_holder_lt`: parametric local acceleration for `m₀ < m`.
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

/-- Strong convexity parameter does not exceed smoothness parameter (`m ≤ L`). -/
theorem holderAcc_isSmoothStronglyConvex_m_le_L {d : ℕ} [NeZero d] {L m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f) : m ≤ L := by
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
  have hne : v ≠ 0 := by
    intro h
    have h0 : v 0 = (0 : ℝ) := by rw [h]; rfl
    have h1 : v 0 = (1 : ℝ) := by simp [v]
    linarith
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have h1 := hf.half_mul_norm_sub_minimizer_sq_le (minimizer f + v)
  have h2 := hf.sub_minimizer_le_half_mul_norm_sub_sq (minimizer f + v)
  rw [add_sub_cancel_left] at h1 h2
  nlinarith

/-- Spectral-rate doubling step inequality for `accRate` when `4 ≤ z`. -/
theorem holderAcc_accRate_le_two_mul_step {z : ℝ} (hz : 4 ≤ z) :
    1 / 4 ≤ accRate z ∧ accRate z ≤ 1 ∧
      0 < 1 / (8 * Real.sqrt z) ∧ 1 / (8 * Real.sqrt z) ≤ 1 ∧
      (1 + 1 / (8 * Real.sqrt z)) * accRate z + 1 / (8 * Real.sqrt z) ≤ accRate (2 * z) ∧
      1 / 2 ≤ accRate (2 * z) ∧ accRate (2 * z) < 1 := by
  have hz_pos : 0 < z := by linarith
  have hs_ge2 : 2 ≤ Real.sqrt z := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_pos : 0 < Real.sqrt z := by linarith
  have hinv_le : 1 / Real.sqrt z ≤ 1 / 2 := by
    rw [one_div_le_one_div hs_pos (by norm_num : (0 : ℝ) < 2)]
    exact hs_ge2
  have hacc_z : accRate z = 1 - 1 / Real.sqrt z := by
    rw [accRate_def]
    field_simp [ne_of_gt hs_pos]
  have h2z_pos : 0 < 2 * z := by linarith
  have hs2_eq : Real.sqrt (2 * z) = Real.sqrt 2 * Real.sqrt z :=
    Real.sqrt_mul (by norm_num) z
  have hs2_pos : 0 < Real.sqrt (2 * z) := Real.sqrt_pos.mpr h2z_pos
  have hacc_2z : accRate (2 * z) = 1 - 1 / (Real.sqrt 2 * Real.sqrt z) := by
    rw [accRate_def, hs2_eq]
    field_simp [ne_of_gt hs_pos, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  have hsqrt2_gt : 4 / 3 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hinv2_le : 1 / (Real.sqrt 2 * Real.sqrt z) ≤ 3 / (4 * Real.sqrt z) := by
    rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hs_pos) (by positivity)]
    nlinarith
  have hstep_le : (1 + 1 / (8 * Real.sqrt z)) * accRate z + 1 / (8 * Real.sqrt z) ≤
      accRate (2 * z) := by
    rw [hacc_z, hacc_2z]
    have hsq_nn : 0 ≤ 1 / (8 * Real.sqrt z ^ 2) := by positivity
    have hid : (1 + 1 / (8 * Real.sqrt z)) * (1 - 1 / Real.sqrt z) + 1 / (8 * Real.sqrt z) =
        1 - 3 / (4 * Real.sqrt z) - 1 / (8 * Real.sqrt z ^ 2) := by
      field_simp [ne_of_gt hs_pos]; ring
    rw [hid]
    linarith
  have hacc2z_ge : 1 / 2 ≤ accRate (2 * z) := by
    rw [hacc_2z]
    have h1 : 1 / (Real.sqrt 2 * Real.sqrt z) ≤ 1 / 2 := by
      have : 2 ≤ Real.sqrt 2 * Real.sqrt z := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hacc2z_lt : accRate (2 * z) < 1 := by
    rw [hacc_2z]
    have : 0 < 1 / (Real.sqrt 2 * Real.sqrt z) := by positivity
    linarith
  have hinv_nn : 0 ≤ 1 / Real.sqrt z := by positivity
  refine ⟨by rw [hacc_z]; linarith, by rw [hacc_z]; linarith, by positivity, ?_,
    hstep_le, hacc2z_ge, hacc2z_lt⟩
  have : 1 ≤ 8 * Real.sqrt z := by linarith
  exact div_le_one_of_le₀ this (by linarith)

/-- A NAG-free trajectory initialized at the minimizer remains at the minimizer. -/
theorem holderAcc_nagFreeTrajectory_eq_minimizer_of_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L m LBar : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x y : ℕ → E} {mEst : ℕ → ℝ}
    (hy0 : y 0 = x 0)
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (hx0 : x 0 = minimizer f) :
    ∀ t : ℕ, x t = minimizer f ∧ y t = minimizer f := by
  intro t
  induction t with
  | zero => exact ⟨hx0, hy0.trans hx0⟩
  | succ t ih =>
    have hy_next : y (t + 1) = minimizer f := by
      rw [hy_step t, ih.1, nagFreeDescentStep_def, hf.gradient_minimizer, smul_zero, sub_zero]
    have hx_next : x (t + 1) = minimizer f := by
      rw [hx_step t, hy_next, ih.2, nagFreeExtrapStep_def, sub_self, smul_zero, add_zero]
    exact ⟨hx_next, hy_next⟩

/-- Norm bound `‖x₁ - x*‖ ≤ 3 * ‖x₀ - x*‖` across the first NAG-free step. -/
theorem holderAcc_norm_nagFree_first_two_steps {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L m LBar s : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hLLBar : L ≤ LBar) (hs_pos : 0 < s) (hs_le : s ≤ LBar)
    {x₀ : E} (y₁ x₁ : E)
    (hy₁ : y₁ = nagFreeDescentStep f LBar x₀)
    (hx₁ : x₁ = nagFreeExtrapStep LBar s y₁ x₀) :
    ‖x₁ - minimizer f‖ ≤ 3 * ‖x₀ - minimizer f‖ := by
  have hL_pos : 0 < L := (isSmoothStronglyConvex_pos hf).1
  have hLBar_pos : 0 < LBar := lt_of_lt_of_le hL_pos hLLBar
  have hf_def := hf
  rw [isSmoothStronglyConvex_def] at hf_def
  have hsmooth := hf_def.2.2.2.2.1 x₀ y₁
  rw [hy₁, nagFreeDescentStep_def] at hsmooth
  have hdiff : (x₀ - LBar⁻¹ • gradient f x₀) - x₀ = -(LBar⁻¹ • gradient f x₀) := by abel
  rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hLBar_pos)), mul_pow] at hsmooth
  have hdesc : 1 / (2 * LBar) * ‖gradient f x₀‖ ^ 2 ≤ f x₀ - f y₁ := by
    have hcoeff : L / 2 * (LBar⁻¹) ^ 2 - LBar⁻¹ ≤ -(1 / (2 * LBar)) := by
      have h1 : (L / 2 * (LBar⁻¹) ^ 2 - LBar⁻¹) * (2 * LBar ^ 2) = L - 2 * LBar := by
        field_simp [ne_of_gt hLBar_pos]
      have h2 : (-(1 / (2 * LBar))) * (2 * LBar ^ 2) = -LBar := by
        field_simp [ne_of_gt hLBar_pos]
      have h3 : 0 < 2 * LBar ^ 2 := by positivity
      nlinarith
    have hsq_nn : 0 ≤ ‖gradient f x₀‖ ^ 2 := sq_nonneg _
    rw [hy₁, nagFreeDescentStep_def]
    linarith [mul_le_mul_of_nonneg_right hcoeff hsq_nn]
  have hf_le := hf.sub_minimizer_le_half_mul_norm_sub_sq x₀
  have hf_min := hf.minimizer_le y₁
  have hgrad_sq : ‖gradient f x₀‖ ^ 2 ≤ LBar ^ 2 * ‖x₀ - minimizer f‖ ^ 2 := by
    have h1 : 1 / (2 * LBar) * ‖gradient f x₀‖ ^ 2 ≤ L / 2 * ‖x₀ - minimizer f‖ ^ 2 := by
      linarith
    have h2 : ‖gradient f x₀‖ ^ 2 ≤ L * LBar * ‖x₀ - minimizer f‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * LBar)
      calc ‖gradient f x₀‖ ^ 2
          = 2 * LBar * (1 / (2 * LBar) * ‖gradient f x₀‖ ^ 2) := by
            field_simp [ne_of_gt hLBar_pos]
        _ ≤ 2 * LBar * (L / 2 * ‖x₀ - minimizer f‖ ^ 2) := this
        _ = L * LBar * ‖x₀ - minimizer f‖ ^ 2 := by ring
    have h3 : L * LBar ≤ LBar ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖x₀ - minimizer f‖]
  have hstep_norm : ‖y₁ - x₀‖ ≤ ‖x₀ - minimizer f‖ := by
    rw [hy₁, nagFreeDescentStep_def, show x₀ - LBar⁻¹ • gradient f x₀ - x₀ =
      -(LBar⁻¹ • gradient f x₀)
      from by abel, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hLBar_pos))]
    have hgrad_le : ‖gradient f x₀‖ ≤ LBar * ‖x₀ - minimizer f‖ := by
      apply le_of_sq_le_sq_nonneg (by positivity)
      simpa [mul_pow] using hgrad_sq
    calc LBar⁻¹ * ‖gradient f x₀‖ ≤ LBar⁻¹ * (LBar * ‖x₀ - minimizer f‖) := by gcongr
      _ = ‖x₀ - minimizer f‖ := by field_simp [ne_of_gt hLBar_pos]
  have hy₁_norm : ‖y₁ - minimizer f‖ ≤ 2 * ‖x₀ - minimizer f‖ := by
    calc ‖y₁ - minimizer f‖ = ‖(y₁ - x₀) + (x₀ - minimizer f)‖ := by congr 1; abel
      _ ≤ ‖y₁ - x₀‖ + ‖x₀ - minimizer f‖ := norm_add_le _ _
      _ ≤ 2 * ‖x₀ - minimizer f‖ := by linarith
  have hmom_nn : 0 ≤ nagFreeMomentum LBar s := nagFreeMomentum_nonneg hs_le
  have hmom_le : nagFreeMomentum LBar s ≤ 1 := le_of_lt (nagFreeMomentum_lt_one LBar hs_pos)
  rw [hx₁, nagFreeExtrapStep_def]
  calc ‖y₁ + nagFreeMomentum LBar s • (y₁ - x₀) - minimizer f‖
      = ‖(y₁ - minimizer f) + nagFreeMomentum LBar s • (y₁ - x₀)‖ := by congr 1; abel
    _ ≤ ‖y₁ - minimizer f‖ + ‖nagFreeMomentum LBar s • (y₁ - x₀)‖ := norm_add_le _ _
    _ = ‖y₁ - minimizer f‖ + |nagFreeMomentum LBar s| * ‖y₁ - x₀‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ = ‖y₁ - minimizer f‖ + nagFreeMomentum LBar s * ‖y₁ - x₀‖ := by rw [abs_of_nonneg hmom_nn]
    _ ≤ 2 * ‖x₀ - minimizer f‖ + 1 * ‖x₀ - minimizer f‖ := by gcongr
    _ = 3 * ‖x₀ - minimizer f‖ := by ring

/-- Parametric local acceleration under Hölder Hessian in the `m₀ < m` regime. -/
theorem holderAcc_local_acceleration_parametric_holder_lt {d : ℕ} [NeZero d]
    {L m LBar γ δm L_H δ_H α_H r r2 δ M_lyap pert_coeff B_seg K_gd C_raw ε : ℝ}
    {T_reach : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hLLBar : L < LBar)
    (hδm_pos : 0 < δm) (hLH_pos : 0 < L_H) (hδH_pos : 0 < δ_H) (hαH_pos : 0 < α_H)
    (hhol : ∀ z : EuclideanSpace ℝ (Fin d), ‖z - minimizer f‖ ≤ δ_H →
      DifferentiableAt ℝ (gradient f) z ∧
        ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤ L_H * ‖z - minimizer f‖ ^ α_H)
    (hr_quarter : 1 / 4 ≤ r) (hr_one : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hr2_pos : 0 < r2) (hr2_lt : r2 < 1) (hM_eq : M_lyap = 1312 / δ ^ 3)
    (hM_lyap_pos : 0 < M_lyap) (hp_eq : pert_coeff = 4 * L_H / LBar * Real.sqrt M_lyap)
    (hB_pos : 0 < B_seg) (hB_le : B_seg ≤ δ_H)
    (hstep_rate_le : (1 + δ) * r + pert_coeff * B_seg ^ α_H ≤ r2)
    (hstep_rate_le1 : (1 + δ) * r + pert_coeff * B_seg ^ α_H ≤ 1)
    (hK_ge3 : 3 ≤ K_gd) (hC_raw_pos : 0 < C_raw)
    (hC_gd_raw : K_gd / r2 ^ T_reach ≤ C_raw)
    (hC_lyap_raw : 4 * Real.sqrt M_lyap / r2 ≤ C_raw)
    (hε_B : ε ≤ B_seg / (M_lyap * max 4 (Real.sqrt 2 * K_gd)))
    (hρ_bound : ∀ s ∈ Icc (m / γ) ((1 + δm) * m), s ≤ L → ∀ ℓ ∈ Icc m L,
      nagSpectralRadius LBar s ℓ ≤ r)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (htraj : IsNagFreeTrajectory L f LBar x y mEst)
    (hgeom : SatisfiesGeometricUpdateWeak m γ mEst)
    (hx₀_eps : ‖x 0 - minimizer f‖ ≤ ε) (hm0_lt : mEst 0 < m) (t : ℕ) :
    ‖x (t + 1) - minimizer f‖ ≤ C_raw * r2 ^ t * ‖x 0 - minimizer f‖ := by
  have hm : 0 < m := (isSmoothStronglyConvex_pos hf).2
  have hmL : m ≤ L := holderAcc_isSmoothStronglyConvex_m_le_L hf
  have hLBar_pos : 0 < LBar := lt_trans (isSmoothStronglyConvex_pos hf).1 hLLBar
  have htraj' := htraj
  rw [isNagFreeTrajectory_def] at htraj'
  have hgeom' := hgeom
  rw [satisfiesGeometricUpdateWeak_def] at hgeom'
  have hconst_all : ∀ k : ℕ, mEst k = mEst 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      by_contra hne
      have hlt : mEst (k + 1) < mEst k :=
        lt_of_le_of_ne (htraj'.2.2.2.1 (Nat.le_succ k)) (by rw [ih]; exact hne)
      have hdrop := htraj'.2.2.2.2.2.2.1 k hlt
      have hcurv_ge := (hf.effectiveCurvature_mem_Icc hdrop.1).1
      linarith [ih]
  have hx1_le : ‖x 1 - minimizer f‖ ≤ 3 * ‖x 0 - minimizer f‖ :=
    holderAcc_norm_nagFree_first_two_steps hf (le_of_lt hLLBar) (htraj'.2.2.2.2.2.1 0)
      (le_trans htraj'.2.2.2.2.1 (le_of_lt hLLBar)) (y 1) (x 1)
      (by rw [htraj'.2.1 0]) (by rw [htraj'.2.2.1 0, htraj'.1])
  rcases eq_or_lt_of_le (Nat.zero_le t) with ht0 | _ht_pos
  · have ht0' : t = 0 := ht0.symm
    subst ht0'
    simp only [zero_add, pow_zero, mul_one]
    have hC_ge_3 : 3 ≤ C_raw := by
      have hr2_pow_le1 : r2 ^ T_reach ≤ 1 := pow_le_one₀ (le_of_lt hr2_pos) (le_of_lt hr2_lt)
      have h1 : 3 ≤ K_gd / r2 ^ T_reach :=
        calc (3 : ℝ) ≤ K_gd := hK_ge3
          _ = K_gd / 1 := (div_one _).symm
          _ ≤ K_gd / r2 ^ T_reach :=
            div_le_div_of_nonneg_left (by linarith) (pow_pos hr2_pos _) hr2_pow_le1
      exact le_trans h1 hC_gd_raw
    calc ‖x 1 - minimizer f‖ ≤ 3 * ‖x 0 - minimizer f‖ := hx1_le
      _ ≤ C_raw * ‖x 0 - minimizer f‖ := by gcongr
  · set R1 := Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i 1))
    have hR1_sq : R1 ^ 2 = ‖x 0 - minimizer f‖ ^ 2 + ‖x 1 - minimizer f‖ ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ modeNormSq_nonneg _))]
      exact sum_modeNormSq_modeState_succ f (minimizer f) x 0
    have hR1_le : R1 ≤ 4 * ‖x 0 - minimizer f‖ := by
      apply le_of_sq_le_sq_nonneg (by positivity)
      have h1sq : ‖x 1 - minimizer f‖ ^ 2 ≤ (3 * ‖x 0 - minimizer f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx1_le 2
      have h2 : (3 * ‖x 0 - minimizer f‖) ^ 2 = 9 * ‖x 0 - minimizer f‖ ^ 2 := by ring
      have h3 : (4 * ‖x 0 - minimizer f‖) ^ 2 = 16 * ‖x 0 - minimizer f‖ ^ 2 := by ring
      rw [hR1_sq]
      linarith [sq_nonneg ‖x 0 - minimizer f‖]
    have hM_ge1 : 1 ≤ M_lyap := by
      have h1 : 1 ≤ 1 / δ ^ 3 := one_le_one_div (pow_pos hδ0 3) (pow_le_one₀ (le_of_lt hδ0) hδ1)
      rw [hM_eq]
      calc (1 : ℝ) ≤ 1 / δ ^ 3 := h1
        _ ≤ 1312 / δ ^ 3 := by gcongr; norm_num
    have hsqrtM_le_M : Real.sqrt M_lyap ≤ M_lyap := by
      have hM_nn : 0 ≤ M_lyap := le_of_lt hM_lyap_pos
      have hM_sq : M_lyap ≤ M_lyap ^ 2 := by
        simpa [sq, one_mul] using mul_le_mul_of_nonneg_right hM_ge1 hM_nn
      calc Real.sqrt M_lyap ≤ Real.sqrt (M_lyap ^ 2) := Real.sqrt_le_sqrt hM_sq
        _ = M_lyap := Real.sqrt_sq hM_nn
    have hinit_B : Real.sqrt M_lyap * R1 ≤ B_seg := by
      have hε_nn : 0 ≤ ε := le_trans (norm_nonneg _) hx₀_eps
      have h4_le : 4 ≤ max 4 (Real.sqrt 2 * K_gd) := le_max_left _ _
      have h4_pos : 0 < max 4 (Real.sqrt 2 * K_gd) := lt_of_lt_of_le (by norm_num) h4_le
      calc Real.sqrt M_lyap * R1 ≤ M_lyap * (4 * ‖x 0 - minimizer f‖) := by gcongr
        _ ≤ M_lyap * (4 * ε) := by gcongr
        _ ≤ M_lyap * (max 4 (Real.sqrt 2 * K_gd) * ε) := by gcongr
        _ ≤ M_lyap * (max 4 (Real.sqrt 2 * K_gd) *
            (B_seg / (M_lyap * max 4 (Real.sqrt 2 * K_gd)))) := by gcongr
        _ = B_seg := by field_simp [ne_of_gt hM_lyap_pos, ne_of_gt h4_pos]
    have hm_lo : m / γ ≤ mEst 1 := hgeom'.2.1 1
    have hm_hi : mEst 1 ≤ (1 + δm) * m := by
      rw [hconst_all 1]
      nlinarith only [hm0_lt, hδm_pos, hm]
    have hm_L : mEst 1 ≤ L := by rw [hconst_all 1]; exact (le_of_lt hm0_lt).trans hmL
    have hρ_seg : ∀ i : Fin d,
        nagSpectralRadius LBar (mEst 1) (hessianEigenvalues f (minimizer f) i) ≤ r := fun i ↦
      hρ_bound (mEst 1) ⟨hm_lo, hm_hi⟩ hm_L (hessianEigenvalues f (minimizer f) i)
        (hf.hessianEigenvalues_mem_Icc (hhol (minimizer f) (by simpa using le_of_lt hδH_pos)).1 i)
    have hinit_raw : Real.sqrt (1312 / δ ^ 3) * R1 ≤ B_seg := by
      rw [← hM_eq]
      exact hinit_B
    have hstep_raw : (1 + δ) * r + 4 * L_H / LBar * Real.sqrt (1312 / δ ^ 3) * B_seg ^ α_H ≤ 1 := by
      rw [← hM_eq, ← hp_eq]
      exact hstep_rate_le1
    have hseg := modeState_perturbed_lyap_const_seg_holder hf hLBar_pos (le_of_lt hLH_pos)
      hδH_pos hαH_pos hhol htraj'.2.1 htraj'.2.2.1 hr_quarter hr_one hδ0 hδ1
      (le_rfl : 1 ≤ 1) (by omega : 1 ≤ t + 1)
      (fun k _ ↦ by rw [hconst_all k, hconst_all 1])
      (fun _ ↦ htraj'.2.2.2.2.2.1 1)
      (fun _ ↦ le_trans (htraj'.2.2.2.1 (Nat.zero_le 1))
        (le_trans htraj'.2.2.2.2.1 (le_of_lt hLLBar)))
      (fun _ ↦ hρ_seg) hB_le hinit_raw hstep_raw
    have hxt_le_R : ‖x (t + 1) - minimizer f‖ ≤
        Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i (t + 1))) := by
      have hsum := sum_modeNormSq_modeState_succ f (minimizer f) x t
      rw [← Real.sqrt_sq (norm_nonneg (x (t + 1) - minimizer f))]
      apply Real.sqrt_le_sqrt
      rw [hsum]
      linarith only [sq_nonneg ‖x t - minimizer f‖]
    have h_nn : 0 ≤ (1 + δ) * r + pert_coeff * B_seg ^ α_H :=
      add_nonneg (mul_nonneg (by linarith only [hδ0]) (by linarith only [hr_quarter]))
        (mul_nonneg (by rw [hp_eq]; positivity) (Real.rpow_nonneg (le_of_lt hB_pos) _))
    have hpow_le : ((1 + δ) * r + pert_coeff * B_seg ^ α_H) ^ (t + 1 - 1) ≤ r2 ^ t := by
      simpa using pow_le_pow_left₀ h_nn hstep_rate_le t
    have h1 : 4 * Real.sqrt M_lyap ≤ C_raw * r2 := (div_le_iff₀ hr2_pos).mp hC_lyap_raw
    have hstep1 : 4 * Real.sqrt M_lyap ≤ C_raw * 1 :=
      le_trans h1 (mul_le_mul_of_nonneg_left (le_of_lt hr2_lt) (le_of_lt hC_raw_pos))
    have hr2t_nn : 0 ≤ r2 ^ t := pow_nonneg (le_of_lt hr2_pos) t
    have hleft : Real.sqrt M_lyap * ((1 + δ) * r + pert_coeff * B_seg ^ α_H) ^ (t + 1 - 1) ≤
        Real.sqrt M_lyap * r2 ^ t :=
      mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)
    have hmid : Real.sqrt M_lyap * ((1 + δ) * r + pert_coeff * B_seg ^ α_H) ^ (t + 1 - 1) * R1 ≤
        Real.sqrt M_lyap * r2 ^ t * (4 * ‖x 0 - minimizer f‖) :=
      mul_le_mul hleft hR1_le (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hr2t_nn)
    have hfin : 4 * Real.sqrt M_lyap * r2 ^ t * ‖x 0 - minimizer f‖ ≤
        (C_raw * 1) * r2 ^ t * ‖x 0 - minimizer f‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep1 hr2t_nn) (norm_nonneg _)
    calc ‖x (t + 1) - minimizer f‖
        ≤ Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i (t + 1))) := hxt_le_R
      _ ≤ Real.sqrt M_lyap * ((1 + δ) * r + pert_coeff * B_seg ^ α_H) ^ (t + 1 - 1) * R1 := by
          rw [hp_eq, hM_eq]; exact hseg
      _ ≤ Real.sqrt M_lyap * r2 ^ t * (4 * ‖x 0 - minimizer f‖) := hmid
      _ = 4 * Real.sqrt M_lyap * r2 ^ t * ‖x 0 - minimizer f‖ := by ring
      _ ≤ (C_raw * 1) * r2 ^ t * ‖x 0 - minimizer f‖ := hfin
      _ = C_raw * r2 ^ t * ‖x 0 - minimizer f‖ := by ring

end

end Papers.arxiv_2506_13033
