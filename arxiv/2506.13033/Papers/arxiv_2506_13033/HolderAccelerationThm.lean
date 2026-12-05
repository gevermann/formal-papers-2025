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

public import Papers.arxiv_2506_13033.HolderAccelerationBase

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Acceleration under Hölder-Continuous Hessian (`γ > 1`)

Formalization of the constant-`\bar{L}` locally Hölder-smooth Hessian local acceleration theorems
(`arXiv:2506.13033v3`) under standard Lean axioms:

- `local_acceleration_parametric_holder`: parametric local acceleration under weak geometric decay.
- `local_acceleration_holder`: unified-rate local acceleration with `localAccSigmaV3 γ`.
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

private lemma local_acceleration_parametric_holder_ge {d : ℕ} [NeZero d]
    {L m LBar γ δm δu δLam ω L_H δ_H α_H M₁ αPhi ε_reach r r2 δ M_lyap pert_coeff B_seg
      K_gd C_raw ε ν : ℝ}
    {T_reach : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hLLBar : L < LBar) (hγ : 1 < γ)
    (hδu : 0 < δu) (hδm_le : δm ≤ γ - 1) (hδm_gt : δu < δm)
    (hLH_pos : 0 < L_H) (hδH_pos : 0 < δ_H) (hαH_pos : 0 < α_H)
    (hhol : ∀ z : EuclideanSpace ℝ (Fin d), ‖z - minimizer f‖ ≤ δ_H →
      DifferentiableAt ℝ (gradient f) z ∧
        ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤ L_H * ‖z - minimizer f‖ ^ α_H)
    (hαPhi_pos : 0 < αPhi) (hr_quarter : 1 / 4 ≤ r) (hr_one : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hr2_pos : 0 < r2) (hr2_lt : r2 < 1) (hM_eq : M_lyap = 1312 / δ ^ 3)
    (hM_lyap_pos : 0 < M_lyap) (hp_eq : pert_coeff = 4 * L_H / LBar * Real.sqrt M_lyap)
    (hB_pos : 0 < B_seg) (hB_le : B_seg ≤ δ_H)
    (hstep_rate_le : (1 + δ) * r + pert_coeff * B_seg ^ α_H ≤ r2)
    (hstep_rate_le1 : (1 + δ) * r + pert_coeff * B_seg ^ α_H ≤ 1)
    (hK_gd_ge1 : 1 ≤ K_gd) (hK_gd_eq : K_gd = 6 * Real.sqrt (γ * (LBar / m) ^ 3))
    (hC_raw_pos : 0 < C_raw) (hC_early : K_gd / r2 ^ T_reach ≤ C_raw)
    (hC_late : M_lyap * (Real.sqrt 2 * K_gd) / r2 ^ (T_reach - 1) ≤ C_raw)
    (hε_reach : ε ≤ ε_reach) (hε_B : ε ≤ B_seg / (M_lyap * max 4 (Real.sqrt 2 * K_gd)))
    (hν_eq : ν = quadNuV3 m γ αPhi) (hT_reach_pos : 1 ≤ T_reach)
    (hT_ge_prod : (-Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r) * ν ≤ (T_reach : ℝ))
    (hreached : ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
      IsNagFreeTrajectory L f LBar x y mEst →
      SatisfiesGeometricUpdateWeak m γ mEst →
      HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
      HasInitialModeBound ω f (minimizer f) (x 0) →
      x 0 ≠ minimizer f →
      ‖x 0 - minimizer f‖ ≤ ε_reach →
      ∀ t : ℕ,
        -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r *
          (∑ j ∈ Finset.range (⌊Real.logb γ (L / m / (1 + δm))⌋₊ + 1),
            1 / (1 + αPhi * m * (1 + ((1 + δm) / (1 + δu) - 1)) * (γ ^ j - 1))) ≤ t →
        mEst t ∈ Icc (m / γ) ((1 + δm) * m))
    (hρ_bound : ∀ s ∈ Icc (m / γ) ((1 + δm) * m), s ≤ L → ∀ ℓ ∈ Icc m L,
      nagSpectralRadius LBar s ℓ ≤ r)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (htraj : IsNagFreeTrajectory L f LBar x y mEst)
    (hgeom : SatisfiesGeometricUpdateWeak m γ mEst)
    (hsep : HasEigenvalueSeparation δLam L m f (minimizer f) mEst)
    (hinit : HasInitialModeBound ω f (minimizer f) (x 0))
    (hx₀_ne : x 0 ≠ minimizer f) (hx₀_eps : ‖x 0 - minimizer f‖ ≤ ε)
    (hm0_ge : m ≤ mEst 0) (t : ℕ) :
    ‖x (t + 1) - minimizer f‖ ≤ C_raw * r2 ^ t * ‖x 0 - minimizer f‖ := by
  have hm : 0 < m := (isSmoothStronglyConvex_pos hf).2
  have hmL : m ≤ L := holderAcc_isSmoothStronglyConvex_m_le_L hf
  have hLBar_pos : 0 < LBar := lt_trans (isSmoothStronglyConvex_pos hf).1 hLLBar
  have htraj' := htraj
  rw [isNagFreeTrajectory_def] at htraj'
  have hgeom' := hgeom
  rw [satisfiesGeometricUpdateWeak_def] at hgeom'
  have hx_gd := norm_x_sub_minimizer_le_geom hf (le_of_lt hLLBar) htraj hgeom hm0_ge
  have hγκ_pos : 0 < γ * (LBar / m) :=
    mul_pos (lt_trans zero_lt_one hγ) (div_pos hLBar_pos hm)
  have hgd_lt1 : Real.sqrt (gdRate (γ * (LBar / m))) ≤ 1 := by
    rw [gdRate_def]
    have h1 : (γ * (LBar / m) - 1) / (γ * (LBar / m)) ≤ 1 := by
      rw [div_le_one hγκ_pos]; linarith
    calc Real.sqrt ((γ * (LBar / m) - 1) / (γ * (LBar / m))) ≤ Real.sqrt 1 :=
      Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  have hgd_nn : 0 ≤ Real.sqrt (gdRate (γ * (LBar / m))) := Real.sqrt_nonneg _
  have hx_unif : ∀ k : ℕ, ‖x k - minimizer f‖ ≤ K_gd * ‖x 0 - minimizer f‖ := fun k ↦ by
    rcases k with _ | k
    · exact le_mul_of_one_le_left (norm_nonneg _) hK_gd_ge1
    · have hpow_le1 : Real.sqrt (gdRate (γ * (LBar / m))) ^ k ≤ 1 := pow_le_one₀ hgd_nn hgd_lt1
      have hk := hx_gd k
      rw [← hK_gd_eq] at hk
      calc ‖x (k + 1) - minimizer f‖
          ≤ K_gd * Real.sqrt (gdRate (γ * (LBar / m))) ^ k * ‖x 0 - minimizer f‖ := hk
        _ ≤ K_gd * 1 * ‖x 0 - minimizer f‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le1 (by linarith))
              (norm_nonneg _)
        _ = K_gd * ‖x 0 - minimizer f‖ := by ring
  by_cases ht_lt : t < T_reach
  · have hr2_pow : r2 ^ T_reach ≤ r2 ^ t :=
      pow_le_pow_of_le_one (le_of_lt hr2_pos) (le_of_lt hr2_lt) (le_of_lt ht_lt)
    have h1 : K_gd ≤ C_raw * r2 ^ T_reach := (div_le_iff₀ (pow_pos hr2_pos _)).mp hC_early
    have hstep : K_gd ≤ C_raw * r2 ^ t :=
      le_trans h1 (mul_le_mul_of_nonneg_left hr2_pow (le_of_lt hC_raw_pos))
    calc ‖x (t + 1) - minimizer f‖ ≤ K_gd * ‖x 0 - minimizer f‖ := hx_unif (t + 1)
      _ ≤ (C_raw * r2 ^ t) * ‖x 0 - minimizer f‖ :=
          mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
  · push Not at ht_lt
    have hsum_le_nu : ∑ j ∈ Finset.range (⌊Real.logb γ (L / m / (1 + δm))⌋₊ + 1),
        1 / (1 + αPhi * m * (1 + ((1 + δm) / (1 + δu) - 1)) * (γ ^ j - 1)) ≤ ν := by
      have h1_le : 1 ≤ 1 + ((1 + δm) / (1 + δu) - 1) := by
        rw [le_add_iff_nonneg_right, sub_nonneg, one_le_div (by linarith)]
        linarith
      have hα_le : αPhi * m ≤ αPhi * m * (1 + ((1 + δm) / (1 + δu) - 1)) :=
        le_mul_of_one_le_right (mul_pos hαPhi_pos hm).le h1_le
      have htau := quadratic_tau_bound_of_one_lt hγ (mul_pos hαPhi_pos hm) hα_le
        (⌊Real.logb γ (L / m / (1 + δm))⌋₊ + 1)
      rw [← quadNuV3_def, ← hν_eq] at htau
      exact htau
    have hreach_T : mEst T_reach ∈ Icc (m / γ) ((1 + δm) * m) := by
      have hx₀_reach : ‖x 0 - minimizer f‖ ≤ ε_reach := le_trans hx₀_eps hε_reach
      have hT_ge : -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r *
          ∑ j ∈ Finset.range (⌊Real.logb γ (L / m / (1 + δm))⌋₊ + 1),
            1 / (1 + αPhi * m * (1 + ((1 + δm) / (1 + δu) - 1)) * (γ ^ j - 1)) ≤
          (T_reach : ℝ) := by
        set A := -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r
        by_cases hA : A ≤ 0
        · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (⌊Real.logb γ (L / m / (1 + δm))⌋₊ + 1),
              1 / (1 + αPhi * m * (1 + ((1 + δm) / (1 + δu) - 1)) * (γ ^ j - 1)) := by
            apply Finset.sum_nonneg
            intro j _
            have hgj : 1 ≤ γ ^ j := one_le_pow₀ (le_of_lt hγ)
            have hdl : 0 ≤ (1 + δm) / (1 + δu) - 1 := by
              rw [sub_nonneg, one_le_div (by linarith)]; linarith
            have hpos_den : 0 ≤ 1 + αPhi * m * (1 + ((1 + δm) / (1 + δu) - 1)) * (γ ^ j - 1) :=
              add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_pos hαPhi_pos hm).le
                (by linarith)) (by linarith))
            exact div_nonneg zero_le_one hpos_den
          exact le_trans (mul_nonpos_of_nonpos_of_nonneg hA hsum_nn) (Nat.cast_nonneg _)
        · push Not at hA
          exact le_trans (mul_le_mul_of_nonneg_left hsum_le_nu (le_of_lt hA)) hT_ge_prod
      exact hreached htraj hgeom hsep hinit hx₀_ne hx₀_reach T_reach hT_ge
    set R_T := Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i T_reach))
    have hR_T_sq : R_T ^ 2 =
      ‖x (T_reach - 1) - minimizer f‖ ^ 2 + ‖x T_reach - minimizer f‖ ^ 2 := by
      obtain ⟨T', hT'⟩ : ∃ T', T_reach = T' + 1 := ⟨T_reach - 1, by omega⟩
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ modeNormSq_nonneg _)), hT', Nat.add_sub_cancel]
      exact sum_modeNormSq_modeState_succ f (minimizer f) x T'
    have hR_T_le : R_T ≤ Real.sqrt 2 * K_gd * ‖x 0 - minimizer f‖ := by
      apply le_of_sq_le_sq_nonneg (by positivity)
      have h1 := hx_unif (T_reach - 1)
      have h2 := hx_unif T_reach
      rw [hR_T_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith only [h1, h2, norm_nonneg (x (T_reach - 1) - minimizer f),
        norm_nonneg (x T_reach - minimizer f), norm_nonneg (x 0 - minimizer f)]
    have hinit_B : M_lyap * R_T ≤ B_seg := by
      have hε_nn : 0 ≤ ε := le_trans (norm_nonneg _) hx₀_eps
      have h_max : Real.sqrt 2 * K_gd ≤ max 4 (Real.sqrt 2 * K_gd) := le_max_right _ _
      have h_pos : 0 < max 4 (Real.sqrt 2 * K_gd) :=
        lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      calc M_lyap * R_T ≤ M_lyap * (Real.sqrt 2 * K_gd * ‖x 0 - minimizer f‖) := by gcongr
        _ ≤ M_lyap * (Real.sqrt 2 * K_gd * ε) := by gcongr
        _ ≤ M_lyap * (max 4 (Real.sqrt 2 * K_gd) * ε) := by gcongr
        _ ≤ M_lyap * (max 4 (Real.sqrt 2 * K_gd) *
            (B_seg / (M_lyap * max 4 (Real.sqrt 2 * K_gd)))) := by gcongr
        _ = B_seg := by field_simp [ne_of_gt hM_lyap_pos, ne_of_gt h_pos]
    have hm_pos_seg : ∀ k ∈ Finset.Ico T_reach (t + 1), 0 < mEst k :=
      fun k _ ↦ htraj'.2.2.2.2.2.1 k
    have hm_le_seg : ∀ k ∈ Finset.Ico T_reach (t + 1), mEst k ≤ LBar :=
      fun k _ ↦ le_trans (htraj'.2.2.2.1 (Nat.zero_le k))
        (le_trans htraj'.2.2.2.2.1 (le_of_lt hLLBar))
    have hρ_seg : ∀ k ∈ Finset.Ico T_reach (t + 1), ∀ i : Fin d,
        nagSpectralRadius LBar (mEst k) (hessianEigenvalues f (minimizer f) i) ≤ r :=
      fun k hk i ↦
        hρ_bound (mEst k) ⟨hgeom'.2.1 k, le_trans (htraj'.2.2.2.1 (Finset.mem_Ico.mp hk).1)
          hreach_T.2⟩ (le_trans (htraj'.2.2.2.1 (Nat.zero_le k)) htraj'.2.2.2.2.1)
          (hessianEigenvalues f (minimizer f) i)
          (hf.hessianEigenvalues_mem_Icc (hhol (minimizer f) (by simpa using le_of_lt hδH_pos)).1 i)
    have hone_sw : ∀ k₁ k₂ : ℕ, T_reach ≤ k₁ → k₁ < k₂ →
        mEst (k₁ + 1) < mEst k₁ → ¬ mEst (k₂ + 1) < mEst k₂ := by
      intro k₁ k₂ hk₁ hk₁₂ hdrop₁ hdrop₂
      have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
      have hdrop₁_le := (hgeom'.2.2 k₁ hdrop₁).2
      have hm_k₁_le : mEst k₁ ≤ (1 + δm) * m := le_trans (htraj'.2.2.2.1 hk₁) hreach_T.2
      have hm_succ_le : mEst (k₁ + 1) ≤ m := by
        have h1 : mEst k₁ / γ ≤ ((1 + δm) * m) / γ :=
          div_le_div_of_nonneg_right hm_k₁_le hγ_pos.le
        have h2 : ((1 + δm) * m) / γ ≤ m := by
          rw [div_le_iff₀ hγ_pos]
          have h1d : 1 + δm ≤ γ := by linarith only [hδm_le]
          calc (1 + δm) * m ≤ γ * m := mul_le_mul_of_nonneg_right h1d hm.le
            _ = m * γ := mul_comm γ m
        exact le_trans hdrop₁_le (le_trans h1 h2)
      have hm_k₂_le : mEst k₂ ≤ m := le_trans (htraj'.2.2.2.1 hk₁₂) hm_succ_le
      have hdrop₂' := htraj'.2.2.2.2.2.2.1 k₂ hdrop₂
      have hcurv := (hf.effectiveCurvature_mem_Icc hdrop₂'.1).1
      exact not_lt_of_ge (le_trans hm_k₂_le hcurv) hdrop₂'.2.1
    have hinit_raw : 1312 / δ ^ 3 * R_T ≤ B_seg := by
      rw [← hM_eq]
      exact hinit_B
    have hstep_raw : (1 + δ) * r + 4 * L_H / LBar * Real.sqrt (1312 / δ ^ 3) * B_seg ^ α_H ≤ 1 := by
      rw [← hM_eq, ← hp_eq]
      exact hstep_rate_le1
    have hsw := modeState_perturbed_lyap_at_most_one_switch_holder hf hLBar_pos
      (le_of_lt hLH_pos) hδH_pos hαH_pos hhol htraj'.2.2.2.1 htraj'.2.1 htraj'.2.2.1
      hr_quarter hr_one hδ0 hδ1 hT_reach_pos (by omega : T_reach ≤ t + 1)
      hm_pos_seg hm_le_seg hρ_seg hone_sw hB_le hinit_raw hstep_raw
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
    have hpow_le : ((1 + δ) * r + pert_coeff * B_seg ^ α_H) ^ (t + 1 - T_reach) ≤
        r2 ^ (t + 1 - T_reach) :=
      pow_le_pow_left₀ h_nn hstep_rate_le _
    have h1 : M_lyap * (Real.sqrt 2 * K_gd) ≤ C_raw * r2 ^ (T_reach - 1) :=
      (div_le_iff₀ (pow_pos hr2_pos _)).mp hC_late
    have hexp : (T_reach - 1) + (t + 1 - T_reach) = t := by omega
    have hpow_nn : 0 ≤ r2 ^ (t + 1 - T_reach) := pow_nonneg (le_of_lt hr2_pos) _
    have hmid1 : M_lyap * ((1 + δ) * r + pert_coeff * B_seg ^ α_H) ^ (t + 1 - T_reach) ≤
        M_lyap * r2 ^ (t + 1 - T_reach) :=
      mul_le_mul_of_nonneg_left hpow_le (le_of_lt hM_lyap_pos)
    have hmid : M_lyap * ((1 + δ) * r + pert_coeff * B_seg ^ α_H) ^ (t + 1 - T_reach) * R_T ≤
        M_lyap * r2 ^ (t + 1 - T_reach) * (Real.sqrt 2 * K_gd * ‖x 0 - minimizer f‖) :=
      mul_le_mul hmid1 hR_T_le (Real.sqrt_nonneg _) (mul_nonneg (le_of_lt hM_lyap_pos) hpow_nn)
    have hfin : (M_lyap * (Real.sqrt 2 * K_gd)) * r2 ^ (t + 1 - T_reach) * ‖x 0 - minimizer f‖ ≤
        (C_raw * r2 ^ (T_reach - 1)) * r2 ^ (t + 1 - T_reach) * ‖x 0 - minimizer f‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hpow_nn) (norm_nonneg _)
    calc ‖x (t + 1) - minimizer f‖
        ≤ Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i (t + 1))) := hxt_le_R
      _ ≤ M_lyap * ((1 + δ) * r + pert_coeff * B_seg ^ α_H) ^ (t + 1 - T_reach) * R_T := by
          rw [hp_eq, hM_eq]; exact hsw
      _ ≤ M_lyap * r2 ^ (t + 1 - T_reach) * (Real.sqrt 2 * K_gd * ‖x 0 - minimizer f‖) := hmid
      _ = (M_lyap * (Real.sqrt 2 * K_gd)) * r2 ^ (t + 1 - T_reach) * ‖x 0 - minimizer f‖ := by ring
      _ ≤ (C_raw * r2 ^ (T_reach - 1)) * r2 ^ (t + 1 - T_reach) * ‖x 0 - minimizer f‖ := hfin
      _ = C_raw * (r2 ^ (T_reach - 1) * r2 ^ (t + 1 - T_reach)) * ‖x 0 - minimizer f‖ := by ring
      _ = C_raw * r2 ^ t * ‖x 0 - minimizer f‖ := by rw [← pow_add, hexp]

/-- Parametric local acceleration under `1 < γ`, `4 ≤ L / m`, weak geometric updates, and locally
Hölder-continuous Hessian. -/
theorem local_acceleration_parametric_holder {d : ℕ} [NeZero d]
    {L m LBar γ δm δu δLam ω : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f)
    (hH : HasLocallyHolderHessianAt f (minimizer f))
    (hκ : 4 ≤ L / m) (hLLBar : L < LBar) (hγ : 1 < γ)
    (hδu : 0 < δu) (hδu_lt : δu < min δm (1 / 2)) (hδm_le : δm ≤ γ - 1)
    (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    ∃ C > (0 : ℝ), ∃ ν > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
        IsNagFreeTrajectory L f LBar x y mEst →
        SatisfiesGeometricUpdateWeak m γ mEst →
        HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
        HasInitialModeBound ω f (minimizer f) (x 0) →
        ‖x 0 - minimizer f‖ ≤ ε →
        ∀ t : ℕ,
          ‖x (t + 1) - minimizer f‖ ≤
            C * (LBar / m) ^ (7 / 2 + 2 * ν) *
              accRate (2 * quadSigma γ δm δu (LBar / m) * (LBar / m)) ^ t *
              ‖x 0 - minimizer f‖ := by
  have hL_pos : 0 < L := (isSmoothStronglyConvex_pos hf).1
  have hm : 0 < m := (isSmoothStronglyConvex_pos hf).2
  have hmL : m ≤ L := holderAcc_isSmoothStronglyConvex_m_le_L hf
  have hLBar_pos : 0 < LBar := lt_trans hL_pos hLLBar
  have hδm_pos : 0 < δm := lt_of_lt_of_le hδu (le_trans (le_of_lt hδu_lt) (min_le_left _ _))
  have hδm_gt : δu < δm := lt_of_lt_of_le hδu_lt (min_le_left _ _)
  obtain ⟨L_H, hLH_pos, δ_H, hδH_pos, α_H, hαH_pos, hhol⟩ := hasLocallyHolderHessianAt_iff.mp hH
  obtain ⟨M₁, hM₁_pos, αPhi, hαPhi_pos, ε_reach, hε_reach_pos, hreach⟩ :=
    perturbed_reach_neighborhood_holder hf hH hLLBar hδu hδm_gt hγ hδLam hω
  set κBar := LBar / m
  have hκBar_gt4 : 4 < κBar := lt_of_le_of_lt hκ (div_lt_div_of_pos_right hLLBar hm)
  set σ := quadSigma γ δm δu κBar
  have hσ_ge_γ : γ ≤ σ := by dsimp [σ]; rw [quadSigma_def]; exact le_max_left _ _
  have hσ_gt1 : 1 < σ := lt_of_lt_of_le hγ hσ_ge_γ
  have hz_ge4 : 4 ≤ σ * κBar := by nlinarith
  obtain ⟨hr_quarter, hr_one, hδ0, hδ1, hstep_acc, hr2_ge, hr2_lt⟩ :=
    holderAcc_accRate_le_two_mul_step hz_ge4
  set r := accRate (σ * κBar)
  set r2 := accRate (2 * (σ * κBar))
  set δ := 1 / (8 * Real.sqrt (σ * κBar))
  have hr2_pos : 0 < r2 := by dsimp [r2]; linarith
  have hσ_ge_phi : sigmaPhi δu ((1 + δm) / (1 + δu) - 1) κBar ≤ σ := by
    dsimp [σ]; rw [quadSigma_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hacc_phi_le : accRate (sigmaPhi δu ((1 + δm) / (1 + δu) - 1) κBar * κBar) ≤ r :=
    accRate_mono_right (mul_le_mul_of_nonneg_right hσ_ge_phi (by linarith)) (by linarith)
  have hr_lt1 : r < 1 := by
    have hs_pos : 0 < Real.sqrt (σ * κBar) := Real.sqrt_pos.mpr (by linarith)
    dsimp [r]; rw [accRate_def, div_lt_one hs_pos]; linarith
  set ν := quadNuV3 m γ αPhi
  have hν_ge1 : 1 ≤ ν := quadNuV3_ge_one hm hγ hαPhi_pos
  have hν_pos : 0 < ν := by linarith
  set T_reach := max 1 ⌈-Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r * ν⌉₊
  have hT_reach_pos : 1 ≤ T_reach := le_max_left _ _
  set M_lyap := 1312 / δ ^ 3
  have hM_lyap_pos : 0 < M_lyap := by positivity
  set pert_coeff := 4 * L_H / LBar * Real.sqrt M_lyap
  have hpert_coeff_pos : 0 < pert_coeff := by positivity
  set B_seg := min δ_H ((δ / pert_coeff) ^ α_H⁻¹)
  have hB_pos : 0 < B_seg := lt_min hδH_pos (Real.rpow_pos_of_pos (div_pos hδ0 hpert_coeff_pos) _)
  have hB_le : B_seg ≤ δ_H := min_le_left _ _
  have hstep_rate_le : (1 + δ) * r + pert_coeff * B_seg ^ α_H ≤ r2 := by
    have hB_pow : B_seg ^ α_H ≤ ((δ / pert_coeff) ^ α_H⁻¹) ^ α_H :=
      Real.rpow_le_rpow (le_of_lt hB_pos) (min_le_right _ _) (le_of_lt hαH_pos)
    rw [rpow_inv_rpow_eq (div_nonneg (le_of_lt hδ0) (le_of_lt hpert_coeff_pos)) hαH_pos] at hB_pow
    have hpert_le : pert_coeff * B_seg ^ α_H ≤ δ :=
      (mul_le_mul_of_nonneg_left hB_pow (le_of_lt hpert_coeff_pos)).trans_eq
        (mul_div_cancel₀ δ (ne_of_gt hpert_coeff_pos))
    dsimp [r2]; linarith
  have hstep_rate_le1 : (1 + δ) * r + pert_coeff * B_seg ^ α_H ≤ 1 :=
    le_trans hstep_rate_le (le_of_lt hr2_lt)
  set K_gd := 6 * Real.sqrt (γ * κBar ^ 3)
  have hsq_ge1 : 1 ≤ Real.sqrt (γ * κBar ^ 3) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt
      (one_le_mul_of_one_le_of_one_le (le_of_lt hγ) (one_le_pow₀ (by linarith)))
  have hK_ge3 : 3 ≤ K_gd := by dsimp [K_gd]; linarith
  have hK_gd_ge1 : 1 ≤ K_gd := by linarith
  set ε := min ε_reach (B_seg / (M_lyap * max 4 (Real.sqrt 2 * K_gd)))
  have hε_pos : 0 < ε := by positivity
  set C_raw := max (K_gd / r2 ^ T_reach)
    (max (4 * Real.sqrt M_lyap / r2) (M_lyap * (Real.sqrt 2 * K_gd) / r2 ^ (T_reach - 1)))
  have hC_raw_pos : 0 < C_raw := by positivity
  set κ_pow := κBar ^ (7 / 2 + 2 * ν)
  have hκ_pow_pos : 0 < κ_pow := Real.rpow_pos_of_pos (by linarith) _
  have hρ_bound : ∀ s ∈ Icc (m / γ) ((1 + δm) * m), s ≤ L → ∀ ℓ ∈ Icc m L,
      nagSpectralRadius LBar s ℓ ≤ r := fun s hs hsL ℓ hℓ ↦
    nagSpectralRadius_le_quadSigma_rate_of_one_lt hm hmL hLLBar hγ hδm_pos hs.1 hs.2 hsL hℓ
  refine ⟨C_raw / κ_pow, div_pos hC_raw_pos hκ_pow_pos, ν, hν_pos, ε, hε_pos, ?_⟩
  intro x y mEst htraj hgeom hsep hinit hx₀_eps t
  have hκ_cancel : (C_raw / κ_pow) * κ_pow = C_raw := div_mul_cancel₀ _ (ne_of_gt hκ_pow_pos)
  rw [hκ_cancel, show 2 * σ * κBar = 2 * (σ * κBar) from by ring]
  have htraj' := htraj
  rw [isNagFreeTrajectory_def] at htraj'
  by_cases hx₀_eq : x 0 = minimizer f
  · have hzero :=
      holderAcc_nagFreeTrajectory_eq_minimizer_of_eq hf htraj'.1 htraj'.2.1 htraj'.2.2.1 hx₀_eq
        (t + 1)
    rw [hzero.1, sub_self, norm_zero]
    positivity
  · by_cases hm0_lt : mEst 0 < m
    · exact holderAcc_local_acceleration_parametric_holder_lt hf hLLBar hδm_pos hLH_pos hδH_pos
        hαH_pos hhol hr_quarter hr_one hδ0 hδ1 hr2_pos hr2_lt rfl hM_lyap_pos rfl hB_pos hB_le
        hstep_rate_le hstep_rate_le1 hK_ge3 hC_raw_pos (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _)) (min_le_right _ _) hρ_bound
        htraj hgeom hx₀_eps hm0_lt t
    · push Not at hm0_lt
      exact local_acceleration_parametric_holder_ge hf hLLBar hγ hδu hδm_le hδm_gt
        hLH_pos hδH_pos hαH_pos hhol hαPhi_pos hr_quarter hr_one hδ0 hδ1 hr2_pos hr2_lt rfl
        hM_lyap_pos rfl hB_pos hB_le hstep_rate_le hstep_rate_le1 hK_gd_ge1 rfl hC_raw_pos
        (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        (min_le_left _ _) (min_le_right _ _) rfl hT_reach_pos
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
        (fun htr hgm hsp hin hne hle k htk ↦
          hreach hacc_phi_le hr_lt1 htr hgm hsp hin hne hle k htk)
        hρ_bound htraj hgeom hsep hinit hx₀_eq hx₀_eps hm0_lt t

/-- Local acceleration under `1 < γ`, `4 ≤ L / m`, weak geometric updates, and locally
Hölder-continuous Hessian, with unified acceleration rate
`accRate (localAccSigmaV3 γ * (LBar / m))`. -/
theorem local_acceleration_holder {d : ℕ} [NeZero d] {L m LBar γ δLam ω : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hH : HasLocallyHolderHessianAt f (minimizer f))
    (hκ : 4 ≤ L / m) (hLLBar : L < LBar) (hγ : 1 < γ)
    (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    ∃ C > 0, ∃ ε > 0,
      ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
        IsNagFreeTrajectory L f LBar x y mEst →
        SatisfiesGeometricUpdateWeak m γ mEst →
        HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
        HasInitialModeBound ω f (minimizer f) (x 0) →
        ‖x 0 - minimizer f‖ ≤ ε →
        ∀ t : ℕ,
          ‖x (t + 1) - minimizer f‖ ≤
            C * accRate (localAccSigmaV3 γ * (LBar / m)) ^ t * ‖x 0 - minimizer f‖ := by
  have hm : 0 < m := (isSmoothStronglyConvex_pos hf).2
  set δm := min (1 / 2 : ℝ) ((γ - 1) / 2)
  set δu := δm / 2
  have hδm_pos : 0 < δm := lt_min (by norm_num) (by linarith)
  have hδm_le_half : δm ≤ 1 / 2 := min_le_left _ _
  have hδm_le : δm ≤ γ - 1 := by
    have : δm ≤ (γ - 1) / 2 := min_le_right _ _
    linarith
  have hδu_pos : 0 < δu := by dsimp [δu]; linarith
  have hδu_lt : δu < min δm (1 / 2) := by
    rw [min_eq_left hδm_le_half]
    dsimp [δu]; linarith
  obtain ⟨C, hC_pos, ν, _, ε, hε_pos, hacc⟩ :=
    local_acceleration_parametric_holder hf hH hκ hLLBar hγ hδu_pos hδu_lt hδm_le hδLam hω
  have hκBar_ge : 3 / 2 ≤ LBar / m := by
    have : L / m < LBar / m := div_lt_div_of_pos_right hLLBar hm
    linarith
  have hsig_le : 2 * quadSigma γ δm δu (LBar / m) ≤ localAccSigmaV3 γ :=
    two_mul_quadSigma_le_localAccSigmaV3 hγ hκBar_ge
  have hrate_le : accRate (2 * quadSigma γ δm δu (LBar / m) * (LBar / m)) ≤
      accRate (localAccSigmaV3 γ * (LBar / m)) := by
    apply accRate_mono_right
    · exact mul_le_mul_of_nonneg_right hsig_le (by positivity)
    · have : 2 * γ ≤ localAccSigmaV3 γ := by
        rw [localAccSigmaV3_def]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      nlinarith
  have hrate_nn : 0 ≤ accRate (2 * quadSigma γ δm δu (LBar / m) * (LBar / m)) := by
    have hz1 : 1 ≤ 2 * quadSigma γ δm δu (LBar / m) * (LBar / m) := by
      have : γ ≤ quadSigma γ δm δu (LBar / m) := by rw [quadSigma_def]; exact le_max_left _ _
      nlinarith
    rw [accRate_def]
    have hsqrt1 : 1 ≤ Real.sqrt (2 * quadSigma γ δm δu (LBar / m) * (LBar / m)) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt hz1
    have hsqrt_pos : 0 < Real.sqrt (2 * quadSigma γ δm δu (LBar / m) * (LBar / m)) := by linarith
    exact div_nonneg (sub_nonneg.mpr hsqrt1) (le_of_lt hsqrt_pos)
  have hκ_pow_pos : 0 < (LBar / m) ^ (7 / 2 + 2 * ν) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C * (LBar / m) ^ (7 / 2 + 2 * ν), mul_pos hC_pos hκ_pow_pos, ε, hε_pos, ?_⟩
  intro x y mEst htraj hgeom hsep hinit hx₀_eps t
  have h1 := hacc htraj hgeom hsep hinit hx₀_eps t
  have hpow : accRate (2 * quadSigma γ δm δu (LBar / m) * (LBar / m)) ^ t ≤
      accRate (localAccSigmaV3 γ * (LBar / m)) ^ t :=
    pow_le_pow_left₀ hrate_nn hrate_le t
  calc ‖x (t + 1) - minimizer f‖
      ≤ C * (LBar / m) ^ (7 / 2 + 2 * ν) *
          accRate (2 * quadSigma γ δm δu (LBar / m) * (LBar / m)) ^ t * ‖x 0 - minimizer f‖ := h1
    _ ≤ C * (LBar / m) ^ (7 / 2 + 2 * ν) *
          accRate (localAccSigmaV3 γ * (LBar / m)) ^ t * ‖x 0 - minimizer f‖ := by gcongr

end

end Papers.arxiv_2506_13033
