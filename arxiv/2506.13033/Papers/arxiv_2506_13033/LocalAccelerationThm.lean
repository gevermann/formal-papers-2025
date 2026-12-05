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

public import Papers.arxiv_2506_13033.LocalAccelerationLyap

/-!
# Local Acceleration Theorems on General Objectives (`\label{thm:la}`, `\alpha_H = 1`)

Main local acceleration theorems for the locally Lipschitz Hessian (`\alpha_H = 1`) case of
`\label{thm:la}` (`sec_convergence_guarantees.tex`, lines 121–136; `app_local_acceleration.tex`,
lines 2880–3001) of *Adaptive Acceleration Without Strong Convexity Priors Or Restarts*
(`arXiv:2506.13033v3`) under standard Lean axioms:

- `local_acceleration_parametric`: perturbed Lyapunov contraction establishing `\label{thm:la}`
  (`\alpha_H = 1` case) with explicit neighborhood parameters `(\delta_m, \delta_u)` and
  polynomial factor `\bar{\kappa}^{2 (1 + \nu)}`.
- `local_acceleration` and `nagFreeGeom_local_acceleration`: `\label{thm:la}` (`\alpha_H = 1`
  case) with uniform `(C, \epsilon)` and rate `r_{\mathrm{acc}}(\sigma(\gamma) \bar{\kappa})`.
-/

namespace Papers.arxiv_2506_13033

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace Matrix BigOperators

public section

noncomputable section

/-! ### Local Acceleration on General Objectives -/

/-- Local acceleration (`\label{thm:la}`, `\alpha_H = 1` parametric form): for any locally
Hessian-Lipschitz objective `f ∈ \mathcal{S}(L, m)` (`\label{ass:locally-smooth-hessian}`,
`\alpha_H = 1` case) with `L / m ≥ 4`, `\bar{L} > L`, `\gamma ≥ 2`, and neighborhood parameters
`0 < \delta_u < \min\{\delta_m, 1 / 2\}`, `\delta_m ≤ \gamma - 1`, there exist
`C, \nu, \epsilon > 0` such that every NAG-free trajectory with `‖x_0 - x^\star‖ ≤ \epsilon`
satisfying geometric decay (`\label{alg:nag-free}`, `2 ≤ γ`), eigenvalue separation, and initial
mode lower bound converges at rate `r_{\mathrm{acc}}(2 \sigma \bar{\kappa})`. -/
theorem local_acceleration_parametric {d : ℕ} [NeZero d]
    {L m LBar γ δm δu δLam ω : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hH : HasLocallyLipschitzHessianAt f (minimizer f))
    (hκ : 4 ≤ L / m) (hLLBar : L < LBar) (hγ : 2 ≤ γ)
    (hδu : 0 < δu) (hδu_lt : δu < min δm (1 / 2)) (hδm_le : δm ≤ γ - 1)
    (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    ∃ C > (0 : ℝ), ∃ ν > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
        IsNagFreeTrajectory L f LBar x y mEst →
        SatisfiesGeometricUpdate m γ mEst →
        HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
        HasInitialModeBound ω f (minimizer f) (x 0) →
        ‖x 0 - minimizer f‖ ≤ ε →
        ∀ t : ℕ,
          ‖x (t + 1) - minimizer f‖ ≤
            C * (LBar / m) ^ (2 * (1 + ν)) *
              accRate (2 * quadSigma γ δm δu (LBar / m) * (LBar / m)) ^ t *
              ‖x 0 - minimizer f‖ := by
  classical
  have hm : 0 < m := hf.strong_pos; have hL : 0 < L := hf.smooth_pos
  have hmL : m ≤ L := hf.le_smooth; have hLBar : 0 < LBar := hL.trans hLLBar
  have hδm_gt : δu < δm := lt_of_lt_of_le hδu_lt (min_le_left _ _)
  have hδm_pos : 0 < δm := hδu.trans hδm_gt
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 1 < γ := by linarith
  set κBar := LBar / m
  have hκ_lt_κBar : L / m < κBar := div_lt_div_of_pos_right hLLBar hm
  have hκBar_gt4 : 4 < κBar := hκ.trans_lt hκ_lt_κBar
  have hκBar_pos : 0 < κBar := by linarith
  set δl := (1 + δm) / (1 + δu) - 1
  have hδl_pos : 0 < δl := by
    dsimp [δl]; rw [sub_pos, lt_div_iff₀ (by linarith)]; linarith
  set σ := quadSigma γ δm δu κBar
  have hσ_ge_γ : γ ≤ σ := by dsimp [σ]; rw [quadSigma_def]; exact le_max_left _ _
  have hσ_ge2 : 2 ≤ σ := hγ.trans hσ_ge_γ
  have hσκ_gt8 : 8 < σ * κBar := by
    calc (8 : ℝ) = 2 * 4 := by norm_num
      _ < σ * κBar := mul_lt_mul' hσ_ge2 hκBar_gt4 (by norm_num) (by linarith)
  set s_σκ := Real.sqrt (σ * κBar)
  have hs_gt2 : 2 < s_σκ := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs_pos : 0 < s_σκ := by linarith
  set r := accRate (σ * κBar)
  have hr_half : 1 / 2 ≤ r := by
    dsimp [r]; rw [accRate_apply, div_le_div_iff₀ zero_lt_two hs_pos]
    dsimp [s_σκ] at hs_gt2 ⊢; linarith
  have hr_lt1 : r < 1 := by
    dsimp [r]; rw [accRate_apply, div_lt_one hs_pos]; linarith
  set δσ := 1 / (4 * s_σκ)
  have hδσ_pos : 0 < δσ := div_pos zero_lt_one (by positivity)
  have hδσ_le1 : δσ ≤ 1 := by
    dsimp [δσ]; rw [div_le_one (by positivity)]; linarith
  set r₁ := (1 + δσ) * r
  have hr₁_ge_half : 1 / 2 ≤ r₁ := hr_half.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have hr₁_pos : 0 < r₁ := by linarith
  set r₂ := accRate (2 * σ * κBar)
  have hr₁_lt_r₂ : r₁ < r₂ := by
    dsimp [r₁, δσ, r, r₂]
    rw [accRate_apply, accRate_apply, show 2 * σ * κBar = 2 * (σ * κBar) by ring,
      Real.sqrt_mul zero_le_two]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have h3sq2 : 4 ≤ 3 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.sqrt_sq (show 0 ≤ 3 * Real.sqrt 2 by positivity)]
      exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
    have hprod_eq : (1 + 1 / (4 * s_σκ)) * ((s_σκ - 1) / s_σκ) =
        1 - 3 / (4 * s_σκ) - 1 / (4 * s_σκ ^ 2) := by
      field_simp [hs_pos.ne']; ring
    have hr₂_eq : (Real.sqrt 2 * s_σκ - 1) / (Real.sqrt 2 * s_σκ) =
        1 - 1 / (Real.sqrt 2 * s_σκ) := by
      field_simp [(mul_pos hsq2_pos hs_pos).ne']
    have hdiv_le : 1 / (Real.sqrt 2 * s_σκ) ≤ 3 / (4 * s_σκ) := by
      rw [div_le_div_iff₀ (mul_pos hsq2_pos hs_pos) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h3sq2 hs_pos.le]
    change (1 + 1 / (4 * s_σκ)) * ((s_σκ - 1) / s_σκ) <
      (Real.sqrt 2 * s_σκ - 1) / (Real.sqrt 2 * s_σκ)
    rw [hprod_eq, hr₂_eq]
    have hpos_term : 0 < 1 / (4 * s_σκ ^ 2) := by positivity
    linarith
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt_r₂
  have hr₂_lt1 : r₂ < 1 := by
    dsimp [r₂]; rw [accRate_apply]
    have hpos : 0 < Real.sqrt (2 * σ * κBar) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_one hpos]; linarith
  have hr₁_lt1 : r₁ < 1 := hr₁_lt_r₂.trans hr₂_lt1
  have hr₀_le_r₁ : accRate (sigmaPhi δu δl κBar * κBar) ≤ r₁ := by
    have hsig_le : sigmaPhi δu δl κBar ≤ σ := by
      dsimp [σ]; rw [quadSigma_def]; exact (le_max_right _ _).trans (le_max_right _ _)
    have h1 : accRate (sigmaPhi δu δl κBar * κBar) ≤ r :=
      accRate_mono_right (mul_le_mul_of_nonneg_right hsig_le hκBar_pos.le) (by linarith)
    exact h1.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  obtain ⟨L_H, hLH_pos, ε_H, hεH_pos, hlip⟩ := hasLocallyLipschitzHessianAt_iff.mp hH
  obtain ⟨M₁, hM₁_pos, αPhi, hαPhi_pos, ε₁, hε₁_pos, hreach⟩ :=
    perturbed_reach_neighborhood hf hH hLLBar hδu hδm_gt hγ hδLam hω
  set ν := 1 + γ / (αPhi * m * (γ - 1))
  have hν_pos : 0 < ν := by dsimp [ν]; positivity
  set B_arg := max 2 (8 * M₁ * ω / δu)
  have hB_ge2 : 2 ≤ B_arg := le_max_left _ _
  have hB_pos : 0 < B_arg := by linarith
  set A_arg := B_arg * κBar ^ 2
  have hA_gt2 : 2 < A_arg := by
    have hκ2_gt1 : 1 < κBar ^ 2 := one_lt_pow₀ (by linarith) two_ne_zero
    exact lt_of_le_of_lt hB_ge2 (lt_mul_of_one_lt_right hB_pos hκ2_gt1)
  have hlr₁_neg : Real.log r₁ < 0 := Real.log_neg hr₁_pos hr₁_lt1
  have hnlr₁ : 0 < -Real.log r₁ := neg_pos.mpr hlr₁_neg
  have hlogA_pos : 0 < Real.log A_arg := Real.log_pos (by linarith)
  set τ_up := (Real.log A_arg / (-Real.log r₁)) * ν
  have hτ_up_pos : 0 < τ_up := mul_pos (div_pos hlogA_pos hnlr₁) hν_pos
  set T₀ : ℕ := Nat.ceil τ_up
  have hT₀_le : (T₀ : ℝ) ≤ τ_up + 1 := (Nat.ceil_lt_add_one hτ_up_pos.le).le
  have hr₁_T₀_inv : (r₁ ^ T₀)⁻¹ ≤ 2 * B_arg ^ ν * κBar ^ (2 * ν) := by
    have hnlr₁_le : -Real.log r₁ ≤ Real.log 2 := by
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hr₁_ge_half
      rw [one_div, Real.log_inv] at hlog; linarith
    have hlog_inv : Real.log ((r₁ ^ T₀)⁻¹) ≤ Real.log (2 * A_arg ^ ν) := by
      rw [Real.log_inv, Real.log_pow,
        Real.log_mul two_ne_zero (Real.rpow_pos_of_pos (by linarith) ν).ne',
        Real.rpow_def_of_pos (by linarith : 0 < A_arg), Real.log_exp]
      calc
        -((T₀ : ℝ) * Real.log r₁) = (T₀ : ℝ) * (-Real.log r₁) := by ring
        _ ≤ (τ_up + 1) * (-Real.log r₁) := mul_le_mul_of_nonneg_right hT₀_le hnlr₁.le
        _ = Real.log A_arg * ν + (-Real.log r₁) := by
          dsimp [τ_up]; field_simp [hlr₁_neg.ne]; ring
        _ ≤ Real.log 2 + Real.log A_arg * ν := by linarith
    have hinv_le : (r₁ ^ T₀)⁻¹ ≤ 2 * A_arg ^ ν := by
      rw [← Real.exp_log (inv_pos.mpr (pow_pos hr₁_pos T₀)),
        ← Real.exp_log (mul_pos zero_lt_two (Real.rpow_pos_of_pos (by linarith) ν))]
      exact Real.exp_le_exp.mpr hlog_inv
    have hA_pow : A_arg ^ ν = B_arg ^ ν * κBar ^ (2 * ν) := by
      dsimp [A_arg]
      rw [Real.rpow_def_of_pos (mul_pos hB_pos (sq_pos_of_pos hκBar_pos)),
        Real.rpow_def_of_pos hB_pos, Real.rpow_def_of_pos hκBar_pos,
        Real.log_mul hB_pos.ne' (sq_pos_of_pos hκBar_pos).ne', Real.log_pow,
        add_mul, Real.exp_add]
      congr 2; push_cast; ring
    rw [hA_pow] at hinv_le; exact hinv_le.trans_eq (by ring)
  set cP := 416 / δσ ^ 3
  have hcP_pos : 0 < cP := by dsimp [cP]; positivity
  set B_seg := min ε_H ((r₂ - r₁) / (Real.sqrt cP * (2 * L_H / LBar)))
  have hB_seg_pos : 0 < B_seg := by
    have h1 : 0 < Real.sqrt cP := Real.sqrt_pos.mpr hcP_pos
    exact lt_min hεH_pos (div_pos (sub_pos.mpr hr₁_lt_r₂) (by positivity))
  set ε₂ := B_seg / (cP * (12 * Real.sqrt κBar))
  have hε₂_pos : 0 < ε₂ := by
    have : 0 < Real.sqrt κBar := Real.sqrt_pos.mpr hκBar_pos
    exact div_pos hB_seg_pos (by positivity)
  set ε := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  set C_lyap := (416 : ℝ) * 64 * Real.sqrt σ ^ 3
  have hC_lyap_pos : 0 < C_lyap := by dsimp [C_lyap]; positivity
  set C := 24 * C_lyap * B_arg ^ ν
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, ν, hν_pos, ε, hε_pos, ?_⟩
  intro x y mEst htraj hgeom hsep hinit hx0_le t
  set xStar := minimizer f
  by_cases hx0 : x 0 = xStar
  · have hzero_all : ∀ k : ℕ, x k = xStar ∧ y k = xStar := by
      obtain ⟨hy0, hy_step, hx_step, _, _, _, _, _⟩ :=
        (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
      intro k; induction k with
      | zero => exact ⟨hx0, hy0.trans hx0⟩
      | succ k ih =>
        have hyk1 : y (k + 1) = xStar := by
          rw [hy_step k, nagFreeDescentStep_apply, ih.1, hf.gradient_minimizer, smul_zero, sub_zero]
        have hxk1 : x (k + 1) = xStar := by
          rw [hx_step k, nagFreeExtrapStep_apply, hyk1, ih.2, sub_self, smul_zero, add_zero]
        exact ⟨hxk1, hyk1⟩
    rw [(hzero_all (t + 1)).1, hx0, sub_self, norm_zero, mul_zero]
  · obtain ⟨hy0, hy_step, hx_step, hant, hm0_le, hm_pos_all, hm_drop, _⟩ :=
      (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
    obtain ⟨_, hm_lb, hm_dec⟩ := satisfiesGeometricUpdate_iff.mp hgeom
    have hgrad_xStar : DifferentiableAt ℝ (∇ f) xStar := hH.differentiableAt_grad
    have hSym : (hessianOp f xStar).toLinearMap.IsSymmetric :=
      isSymmetric_hessianOp hf.differentiable hgrad_xStar
    have heig_mem : ∀ i : Fin d, hessianEigenvalues f xStar i ∈ Icc m L :=
      fun i ↦ hf.hessianEigenvalues_mem_Icc hgrad_xStar i
    have hm_le_LBar : ∀ k, mEst k ≤ LBar := fun k ↦
      (hant (Nat.zero_le k)).trans (hm0_le.trans hLLBar.le)
    have hone_sw_after : ∀ T_s : ℕ, mEst T_s ≤ (1 + δm) * m →
        ∀ k₁ k₂ : ℕ, T_s ≤ k₁ → k₁ < k₂ →
          mEst (k₁ + 1) < mEst k₁ → ¬ (mEst (k₂ + 1) < mEst k₂) := by
      intro T_s hTs k₁ k₂ hk₁ hk₁₂ hlt₁ hlt₂
      have hk₁_ub : mEst k₁ ≤ γ * m :=
        (hant hk₁).trans (hTs.trans (mul_le_mul_of_nonneg_right (by linarith) hm.le))
      have hk₁1_le_m : mEst (k₁ + 1) ≤ m := by
        calc mEst (k₁ + 1) ≤ mEst k₁ / γ := (hm_dec k₁ hlt₁).2
          _ ≤ (γ * m) / γ := div_le_div_of_nonneg_right hk₁_ub hγ0.le
          _ = m := mul_div_cancel_left₀ m hγ0.ne'
      have hk₂_le_m : mEst k₂ ≤ m := (hant (by omega : k₁ + 1 ≤ k₂)).trans hk₁1_le_m
      obtain ⟨hne₂, hclt₂, _⟩ := hm_drop k₂ hlt₂
      linarith [(hf.effectiveCurvature_mem_Icc hne₂).1]
    have hsmall_of_R : ∀ T_s : ℕ,
        Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i T_s)) ≤
          12 * Real.sqrt κBar * ‖x 0 - xStar‖ →
        cP * Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i T_s)) ≤ B_seg := by
      intro T_s hR
      have hx0_ε₂ : ‖x 0 - xStar‖ ≤ ε₂ := hx0_le.trans (min_le_right _ _)
      have h1 : cP * (12 * Real.sqrt κBar * ‖x 0 - xStar‖) ≤ B_seg := by
        have hden : 0 < cP * (12 * Real.sqrt κBar) :=
          mul_pos hcP_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hκBar_pos))
        have h2 := (le_div_iff₀' hden).mp hx0_ε₂
        linarith
      exact (mul_le_mul_of_nonneg_left hR hcP_pos.le).trans h1
    have hlyap_from : ∀ T_s : ℕ, 1 ≤ T_s → T_s ≤ t + 1 → mEst T_s ≤ (1 + δm) * m →
        Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i T_s)) ≤
          12 * Real.sqrt κBar * ‖x 0 - xStar‖ →
        ‖x (t + 1) - xStar‖ ≤
          cP * r₂ ^ (t + 1 - T_s) *
            Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i T_s)) := by
      intro T_s hTs1 hTs_le hTs_m hR_ub
      have hpert := modeState_perturbed_lyap_at_most_one_switch hf hSym hLBar hLH_pos hεH_pos hlip
        hy_step hx_step hant hm_pos_all hm_le_LBar hr_half hr_lt1.le hδσ_pos hδσ_le1 hr₁_lt_r₂
        hr₂_lt1.le hTs1 hTs_le
        (fun k hk i ↦ nagSpectralRadius_le_quadSigma_rate hm hmL hLLBar hγ hδm_pos (hm_lb k)
          ((hant (Finset.mem_Ico.mp hk).1).trans hTs_m) ((hant (Nat.zero_le k)).trans hm0_le)
          (heig_mem i))
        (hone_sw_after T_s hTs_m) (hsmall_of_R T_s hR_ub)
      have hnorm_le_R : ‖x (t + 1) - xStar‖ ≤
          Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i (t + 1))) := by
        rw [sum_modeNormSq_modeState_succ]
        exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x t - xStar‖]))
      exact hnorm_le_R.trans hpert
    have hM3_κ : cP * Real.sqrt κBar = C_lyap * κBar ^ 2 := by
      have h416 : cP = 416 * 64 * s_σκ ^ 3 := by
        dsimp [cP, δσ]; field_simp [hs_pos.ne']; ring
      have hs3 : s_σκ ^ 3 * Real.sqrt κBar = Real.sqrt σ ^ 3 * κBar ^ 2 := by
        dsimp [s_σκ]; rw [Real.sqrt_mul (show 0 ≤ σ by linarith), mul_pow]
        calc Real.sqrt σ ^ 3 * Real.sqrt κBar ^ 3 * Real.sqrt κBar =
            Real.sqrt σ ^ 3 * (Real.sqrt κBar ^ 2) ^ 2 := by ring
          _ = Real.sqrt σ ^ 3 * κBar ^ 2 := by rw [Real.sq_sqrt hκBar_pos.le]
      rw [h416]; dsimp [C_lyap]; linear_combination 416 * 64 * hs3
    have hκ_comb : κBar ^ 2 * κBar ^ (2 * ν) = κBar ^ (2 * (1 + ν)) := by
      rw [Real.rpow_def_of_pos hκBar_pos, Real.rpow_def_of_pos hκBar_pos,
        ← Real.exp_log (sq_pos_of_pos hκBar_pos), Real.log_pow, ← Real.exp_add]
      congr 1; push_cast; ring
    by_cases hm0_small : mEst 0 ≤ (1 + δm) * m
    · have hy1_bd : ‖y 1 - xStar‖ ≤ 2 * ‖x 0 - xStar‖ := by
        rw [hy_step 0, nagFreeDescentStep_apply,
          show x 0 - LBar⁻¹ • ∇ f (x 0) - xStar = (x 0 - xStar) - LBar⁻¹ • ∇ f (x 0) by abel]
        have hg := hf.norm_grad_sub_le (x 0) xStar
        rw [hf.gradient_minimizer, sub_zero] at hg
        have hsm : ‖LBar⁻¹ • ∇ f (x 0)‖ ≤ LBar⁻¹ * (L * ‖x 0 - xStar‖) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLBar.le)]
          exact mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hLBar.le)
        have h1 : ‖(x 0 - xStar) - LBar⁻¹ • ∇ f (x 0)‖ ≤
            ‖x 0 - xStar‖ + LBar⁻¹ * (L * ‖x 0 - xStar‖) :=
          (norm_sub_le _ _).trans (add_le_add_right hsm _)
        have hLdiv : LBar⁻¹ * L ≤ 1 := by
          rw [inv_mul_le_iff₀ hLBar]; linarith only [hLLBar]
        have hmul : LBar⁻¹ * (L * ‖x 0 - xStar‖) ≤ 1 * ‖x 0 - xStar‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hLdiv (norm_nonneg (x 0 - xStar))
        linarith only [h1, hmul]
      have hx1_bd : ‖x 1 - xStar‖ ≤ 5 * ‖x 0 - xStar‖ := by
        rw [hx_step 0, nagFreeExtrapStep_apply, hy0,
          show y 1 + nagFreeMomentum LBar (mEst 0) • (y 1 - x 0) - xStar =
            (1 + nagFreeMomentum LBar (mEst 0)) • (y 1 - xStar) -
              nagFreeMomentum LBar (mEst 0) • (x 0 - xStar) by module]
        have hβ0 := nagFreeMomentum_nonneg (hm0_le.trans hLLBar.le)
        have hβ1 := (nagFreeMomentum_lt_one LBar (hm_pos_all 0)).le
        have htri := (norm_sub_le _ _).trans (add_le_add
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith only [hβ0])]
              exact mul_le_mul_of_nonneg_right (by linarith only [hβ1])
                (norm_nonneg (y 1 - xStar)) :
            ‖(1 + nagFreeMomentum LBar (mEst 0)) • (y 1 - xStar)‖ ≤ 2 * ‖y 1 - xStar‖)
          (by rw [norm_smul, Real.norm_of_nonneg hβ0]
              exact mul_le_mul_of_nonneg_right hβ1 (norm_nonneg (x 0 - xStar)) :
            ‖nagFreeMomentum LBar (mEst 0) • (x 0 - xStar)‖ ≤ 1 * ‖x 0 - xStar‖))
        linarith only [htri, hy1_bd]
      have hX1_sqrt : Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i 1)) ≤
          12 * Real.sqrt κBar * ‖x 0 - xStar‖ := by
        rw [sum_modeNormSq_modeState_succ]
        have hsqκ : 4 ≤ κBar := hκBar_gt4.le
        have hsq : ‖x 0 - xStar‖ ^ 2 + ‖x 1 - xStar‖ ^ 2 ≤
            (12 * Real.sqrt κBar * ‖x 0 - xStar‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hκBar_pos.le]
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hx1_bd 2
          nlinarith only [h1, hsqκ, sq_nonneg ‖x 0 - xStar‖]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hl := hlyap_from 1 le_rfl (by omega) ((hant (Nat.zero_le 1)).trans hm0_small) hX1_sqrt
      rw [Nat.add_sub_cancel] at hl
      have hBν_ge1 : 1 ≤ B_arg ^ ν := by
        rw [Real.rpow_def_of_pos hB_pos]
        exact Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) hν_pos.le)
      have hκ_ν_ge1 : 1 ≤ κBar ^ (2 * ν) := by
        rw [Real.rpow_def_of_pos hκBar_pos]
        exact Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (by positivity))
      calc
        ‖x (t + 1) - xStar‖ ≤ cP * r₂ ^ t * (12 * Real.sqrt κBar * ‖x 0 - xStar‖) :=
          hl.trans (mul_le_mul_of_nonneg_left hX1_sqrt (by positivity))
        _ = 12 * (cP * Real.sqrt κBar) * r₂ ^ t * ‖x 0 - xStar‖ := by ring
        _ = 12 * C_lyap * κBar ^ 2 * r₂ ^ t * ‖x 0 - xStar‖ := by rw [hM3_κ]; ring
        _ ≤ C * κBar ^ (2 * (1 + ν)) * r₂ ^ t * ‖x 0 - xStar‖ := by
          rw [← hκ_comb]
          have hcoef_le : 12 * C_lyap * κBar ^ 2 ≤
              (24 * C_lyap * B_arg ^ ν) * (κBar ^ 2 * κBar ^ (2 * ν)) := by
            have h1 : 12 ≤ 24 * B_arg ^ ν * κBar ^ (2 * ν) := by
              calc (12 : ℝ) ≤ 24 * 1 * 1 := by norm_num
                _ ≤ 24 * B_arg ^ ν * κBar ^ (2 * ν) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hBν_ge1 (by norm_num))
                    hκ_ν_ge1 zero_le_one (by positivity)
            linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hC_lyap_pos.le (sq_nonneg κBar))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg hr₂_pos.le t)) (norm_nonneg _)
    · push Not at hm0_small
      have hmEst_T₀ : mEst T₀ ≤ (1 + δm) * m := by
        have harg_le : 8 * (L / m) ^ 2 * M₁ * ω / δu ≤ A_arg := by
          dsimp [A_arg]
          have h8_le_B : 8 * M₁ * ω / δu ≤ B_arg := le_max_right _ _
          have hκ_sq : (L / m) ^ 2 ≤ κBar ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hL.le hm.le) hκ_lt_κBar.le 2
          calc
            8 * (L / m) ^ 2 * M₁ * ω / δu = (8 * M₁ * ω / δu) * (L / m) ^ 2 := by ring
            _ ≤ B_arg * κBar ^ 2 := mul_le_mul h8_le_B hκ_sq (sq_nonneg _) hB_pos.le
        have hsum_le_ν : ∑ j ∈ Finset.range (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
            1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) ≤ ν :=
          quadratic_tau_bound hγ (mul_pos hαPhi_pos hm)
            (le_mul_of_one_le_right (mul_nonneg hαPhi_pos.le hm.le) (by linarith)) _
        have hτ_le_T₀ : (-Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r₁) *
            (∑ j ∈ Finset.range (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
              1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1))) ≤ (T₀ : ℝ) := by
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.range
              (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
              1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) :=
            Finset.sum_nonneg fun j _ ↦ div_nonneg zero_le_one
              (by have : 1 ≤ γ ^ j := one_le_pow₀ hγ1.le; positivity)
          by_cases harg1 : 8 * (L / m) ^ 2 * M₁ * ω / δu ≤ 1
          · have hlog_np : Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) ≤ 0 :=
              Real.log_nonpos (by positivity) harg1
            have h1_np : -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r₁ ≤ 0 := by
              rw [show -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r₁ =
                Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r₁) by ring]
              exact div_nonpos_of_nonpos_of_nonneg hlog_np hnlr₁.le
            exact (mul_nonpos_of_nonpos_of_nonneg h1_np hsum_nn).trans (Nat.cast_nonneg T₀)
          · push Not at harg1
            have hlog_le := Real.log_le_log (by linarith) harg_le
            have hc_le : -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r₁ ≤
                Real.log A_arg / (-Real.log r₁) := by
              rw [show -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r₁ =
                Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r₁) by ring]
              exact div_le_div_of_nonneg_right hlog_le hnlr₁.le
            exact (mul_le_mul hc_le hsum_le_ν hsum_nn (div_pos hlogA_pos hnlr₁).le).trans
              (Nat.le_ceil τ_up)
        exact (hreach hr₀_le_r₁ hr₁_lt1 htraj hgeom hsep hinit hx0
          (hx0_le.trans (min_le_left _ _)) T₀ hτ_le_T₀).2
      set HitSet := (Finset.range (T₀ + 1)).filter (fun k ↦ mEst k ≤ (1 + δm) * m)
      have hHit_ne : HitSet.Nonempty :=
        ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self T₀), hmEst_T₀⟩⟩
      set Th := HitSet.min' hHit_ne
      have hTh_mem : Th ∈ HitSet := Finset.min'_mem HitSet hHit_ne
      have hTh_le_T₀ : Th ≤ T₀ := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hTh_mem).1; omega
      have hTh_m : mEst Th ≤ (1 + δm) * m := (Finset.mem_filter.mp hTh_mem).2
      have hTh_ge1 : 1 ≤ Th := by
        by_contra h0; have hEq0 : Th = 0 := by omega
        rw [hEq0] at hTh_m; linarith
      have hbefore_Th : ∀ k < Th, m ≤ mEst k := fun k hk ↦ by
        have hk_not : k ∉ HitSet := fun hin ↦ by
          have := Finset.min'_le HitSet k hin; omega
        have hk_gt : (1 + δm) * m < mEst k := by
          by_contra hle; push Not at hle
          exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
        exact (by linarith [mul_pos hδm_pos hm] : m ≤ (1 + δm) * m).trans hk_gt.le
      have hxk_before : ∀ k ≤ Th, ‖x k - xStar‖ ≤ 6 * Real.sqrt κBar * ‖x 0 - xStar‖ := by
        intro k hk
        rcases k with _ | j
        · have h1le : 1 ≤ 6 * Real.sqrt κBar := by
            have : 1 ≤ Real.sqrt κBar := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
            linarith
          exact le_mul_of_one_le_left (norm_nonneg _) h1le
        · have hyj := norm_y_sub_minimizer_sq_le hf hLLBar.le htraj j
            (fun u hu ↦ hbefore_Th u (by omega))
          have hyj1 := norm_y_sub_minimizer_sq_le hf hLLBar.le htraj (j + 1)
            (fun u hu ↦ hbefore_Th u (by omega))
          have hgd_le1 : gdRate κBar ≤ 1 := by
            rw [gdRate_apply]; exact (div_le_one hκBar_pos).mpr (by linarith)
          have hgd_nn : 0 ≤ gdRate κBar := by
            rw [gdRate_apply]; exact div_nonneg (by linarith) hκBar_pos.le
          have hy_ub : ∀ n : ℕ, ‖y n - xStar‖ ^ 2 ≤
              4 * κBar * gdRate κBar ^ n * ‖x 0 - xStar‖ ^ 2 →
              ‖y n - xStar‖ ≤ 2 * Real.sqrt κBar * ‖x 0 - xStar‖ := fun n hn ↦ by
            have hp1 : gdRate κBar ^ n ≤ 1 := pow_le_one₀ hgd_nn hgd_le1
            have h1 : ‖y n - xStar‖ ^ 2 ≤ (2 * Real.sqrt κBar * ‖x 0 - xStar‖) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hκBar_pos.le]
              calc ‖y n - xStar‖ ^ 2 ≤ 4 * κBar * gdRate κBar ^ n * ‖x 0 - xStar‖ ^ 2 := hn
                _ ≤ 4 * κBar * 1 * ‖x 0 - xStar‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hp1 (by positivity)) (sq_nonneg _)
                _ = 2 ^ 2 * κBar * ‖x 0 - xStar‖ ^ 2 := by ring
            exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
              ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity)))
          have hyj_b := hy_ub j hyj
          have hyj1_b := hy_ub (j + 1) hyj1
          rw [hx_step j, nagFreeExtrapStep_apply,
            show y (j + 1) + nagFreeMomentum LBar (mEst j) • (y (j + 1) - y j) - xStar =
              (1 + nagFreeMomentum LBar (mEst j)) • (y (j + 1) - xStar) -
                nagFreeMomentum LBar (mEst j) • (y j - xStar) by module]
          have hβ0 := nagFreeMomentum_nonneg (hm_le_LBar j)
          have hβ1 := (nagFreeMomentum_lt_one LBar (hm_pos_all j)).le
          have htri := (norm_sub_le _ _).trans (add_le_add
            (by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
                exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (y (j + 1) - xStar)) :
              ‖(1 + nagFreeMomentum LBar (mEst j)) • (y (j + 1) - xStar)‖ ≤
                2 * ‖y (j + 1) - xStar‖)
            (by rw [norm_smul, Real.norm_of_nonneg hβ0]
                exact mul_le_mul_of_nonneg_right hβ1 (norm_nonneg (y j - xStar)) :
              ‖nagFreeMomentum LBar (mEst j) • (y j - xStar)‖ ≤ 1 * ‖y j - xStar‖))
          linarith
      by_cases ht_before : t + 1 ≤ Th
      · have hxt1 := hxk_before (t + 1) ht_before
        have hr_t_T₀ : (r₁ ^ t)⁻¹ ≤ (r₁ ^ T₀)⁻¹ :=
          inv_anti₀ (pow_pos hr₁_pos T₀)
            (pow_le_pow_of_le_one hr₁_pos.le hr₁_lt1.le (by omega : t ≤ T₀))
        have hr_cancel : 1 = (r₁ ^ t)⁻¹ * r₁ ^ t := (inv_mul_cancel₀ (pow_pos hr₁_pos t).ne').symm
        have hr_pow : r₁ ^ t ≤ r₂ ^ t := pow_le_pow_left₀ hr₁_pos.le hr₁_lt_r₂.le t
        have hsqrt_le : Real.sqrt κBar ≤ C_lyap * κBar ^ 2 := by
          have hsq1 : Real.sqrt κBar ≤ κBar ^ 2 := by
            have h1 : 1 ≤ Real.sqrt κBar := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
            have hsq_le_k : Real.sqrt κBar ≤ κBar := by
              calc Real.sqrt κBar = 1 * Real.sqrt κBar := (one_mul _).symm
                _ ≤ Real.sqrt κBar * Real.sqrt κBar :=
                  mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
                _ = κBar := Real.mul_self_sqrt hκBar_pos.le
            exact hsq_le_k.trans
              (by rw [sq]; exact le_mul_of_one_le_left hκBar_pos.le (by linarith))
          have hc1 : 1 ≤ C_lyap := by
            dsimp [C_lyap]
            have : 1 ≤ Real.sqrt σ ^ 3 := one_le_pow₀
              (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith))
            linarith
          exact hsq1.trans (le_mul_of_one_le_left (sq_nonneg _) hc1)
        calc
          ‖x (t + 1) - xStar‖ ≤ 6 * Real.sqrt κBar * 1 * ‖x 0 - xStar‖ := by linarith
          _ = 6 * Real.sqrt κBar * (r₁ ^ t)⁻¹ * r₁ ^ t * ‖x 0 - xStar‖ := by
            rw [hr_cancel]; ring
          _ ≤ 6 * (C_lyap * κBar ^ 2) * (2 * B_arg ^ ν * κBar ^ (2 * ν)) *
                r₂ ^ t * ‖x 0 - xStar‖ := by
            have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left (a := (6 : ℝ)) hsqrt_le (by norm_num))
              (hr_t_T₀.trans hr₁_T₀_inv) (inv_nonneg.mpr (pow_nonneg hr₁_pos.le t)) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hm1 hr_pow (pow_nonneg hr₁_pos.le t) (by positivity)) (norm_nonneg _)
          _ = 12 * C_lyap * B_arg ^ ν * (κBar ^ 2 * κBar ^ (2 * ν)) *
                r₂ ^ t * ‖x 0 - xStar‖ := by ring
          _ ≤ C * κBar ^ (2 * (1 + ν)) * r₂ ^ t * ‖x 0 - xStar‖ := by
            rw [hκ_comb]; dsimp [C]
            have hnn : 0 ≤ C_lyap * B_arg ^ ν * κBar ^ (2 * (1 + ν)) *
                r₂ ^ t * ‖x 0 - xStar‖ := by positivity
            linarith
      · push Not at ht_before
        have hXTh_sqrt : Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i Th)) ≤
            12 * Real.sqrt κBar * ‖x 0 - xStar‖ := by
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hTh_ge1
          rw [hj, sum_modeNormSq_modeState_succ]
          have h1 := hxk_before j (by omega)
          have h2 := hxk_before (j + 1) (by omega)
          have hsq : ‖x j - xStar‖ ^ 2 + ‖x (j + 1) - xStar‖ ^ 2 ≤
              (12 * Real.sqrt κBar * ‖x 0 - xStar‖) ^ 2 := by
            have hs1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
            linarith [sq_nonneg (6 * Real.sqrt κBar * ‖x 0 - xStar‖)]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        have hl := hlyap_from Th hTh_ge1 ht_before.le hTh_m hXTh_sqrt
        have hr_split : r₂ ^ (t + 1 - Th) ≤ (r₁ ^ T₀)⁻¹ * r₂ ^ t := by
          have h1 : r₂ ^ (t + 1 - Th) = (r₂ ^ Th)⁻¹ * r₂ ^ (t + 1) := by
            rw [show r₂ ^ (t + 1) = r₂ ^ Th * r₂ ^ (t + 1 - Th) by
              rw [← pow_add, Nat.add_sub_of_le ht_before.le],
              inv_mul_cancel_left₀ (pow_pos hr₂_pos Th).ne']
          have hinv_le : (r₂ ^ Th)⁻¹ ≤ (r₁ ^ T₀)⁻¹ := by
            have h12 : r₁ ^ Th ≤ r₂ ^ Th := pow_le_pow_left₀ hr₁_pos.le hr₁_lt_r₂.le Th
            have hT : r₁ ^ T₀ ≤ r₁ ^ Th := pow_le_pow_of_le_one hr₁_pos.le hr₁_lt1.le hTh_le_T₀
            exact inv_anti₀ (pow_pos hr₁_pos T₀) (hT.trans h12)
          have hp_le : r₂ ^ (t + 1) ≤ r₂ ^ t :=
            pow_le_pow_of_le_one hr₂_pos.le hr₂_lt1.le (Nat.le_succ t)
          rw [h1]
          exact mul_le_mul hinv_le hp_le (pow_nonneg hr₂_pos.le _)
            (inv_nonneg.mpr (pow_nonneg hr₁_pos.le T₀))
        calc
          ‖x (t + 1) - xStar‖ ≤
              cP * ((r₁ ^ T₀)⁻¹ * r₂ ^ t) * (12 * Real.sqrt κBar * ‖x 0 - xStar‖) :=
            hl.trans (mul_le_mul (mul_le_mul_of_nonneg_left hr_split hcP_pos.le)
              hXTh_sqrt (Real.sqrt_nonneg _) (by positivity))
          _ = 12 * (cP * Real.sqrt κBar) * (r₁ ^ T₀)⁻¹ * r₂ ^ t * ‖x 0 - xStar‖ := by ring
          _ ≤ 12 * (C_lyap * κBar ^ 2) * (2 * B_arg ^ ν * κBar ^ (2 * ν)) *
                r₂ ^ t * ‖x 0 - xStar‖ := by
            rw [hM3_κ]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hr₁_T₀_inv (by positivity))
                (pow_nonneg hr₂_pos.le t))
              (norm_nonneg _)
          _ = C * (κBar ^ 2 * κBar ^ (2 * ν)) * r₂ ^ t * ‖x 0 - xStar‖ := by dsimp [C]; ring
          _ = C * κBar ^ (2 * (1 + ν)) * r₂ ^ t * ‖x 0 - xStar‖ := by rw [hκ_comb]

/-- Local accelerated linear convergence (`\label{thm:la}`, `\alpha_H = 1` case) of NAG-free on
general smooth strongly convex objectives `f ∈ \mathcal{S}(L, m)` with locally Lipschitz
Hessian, uniform `(C, \epsilon)` independent of trajectories, and
condition-number multiplier `localAccSigma γ` depending solely on `\gamma ≥ 2`. -/
theorem local_acceleration {d : ℕ} [NeZero d]
    {L m LBar γ δLam ω : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hH : HasLocallyLipschitzHessianAt f (minimizer f))
    (hκ : 4 ≤ L / m) (hLLBar : L < LBar) (hγ : 2 ≤ γ)
    (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
        IsNagFreeTrajectory L f LBar x y mEst →
        SatisfiesGeometricUpdate m γ mEst →
        HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
        HasInitialModeBound ω f (minimizer f) (x 0) →
        ‖x 0 - minimizer f‖ ≤ ε →
        ∀ t : ℕ,
          ‖x (t + 1) - minimizer f‖ ≤
            C * accRate (localAccSigma γ * (LBar / m)) ^ t * ‖x 0 - minimizer f‖ := by
  have hm := hf.strong_pos
  have hκBar_gt4 : 4 < LBar / m := hκ.trans_lt (div_lt_div_of_pos_right hLLBar hm)
  obtain ⟨C₀, hC₀, ν, hν, ε, hε, hmain⟩ :=
    local_acceleration_parametric (δm := 1 / 2) (δu := 1 / 4)
      hf hH hκ hLLBar hγ (by norm_num) (by norm_num) (by linarith) hδLam hω
  have hκBar_pos : 0 < LBar / m := by linarith
  have hsig_le := two_mul_quadSigma_le_localAccSigma γ (by linarith : (6 / 5 : ℝ) ≤ LBar / m)
  have hq_ge : 2 ≤ quadSigma γ (1 / 2) (1 / 4) (LBar / m) := by
    rw [quadSigma_def]; exact hγ.trans (le_max_left _ _)
  have hsig_ge1 : 1 ≤ localAccSigma γ * (LBar / m) := by nlinarith
  have hrate_le : accRate (2 * quadSigma γ (1 / 2) (1 / 4) (LBar / m) * (LBar / m)) ≤
      accRate (localAccSigma γ * (LBar / m)) :=
    accRate_mono_right (mul_le_mul_of_nonneg_right hsig_le hκBar_pos.le) hsig_ge1
  have hrate_nn : 0 ≤ accRate (2 * quadSigma γ (1 / 2) (1 / 4) (LBar / m) * (LBar / m)) :=
    (accRate_mem_Ioo (by nlinarith)).1.le
  refine ⟨C₀ * (LBar / m) ^ (2 * (1 + ν)),
    mul_pos hC₀ (Real.rpow_pos_of_pos hκBar_pos _), ε, hε, ?_⟩
  intro x y mEst htraj hgeom hsep hinit hx0_le t
  calc
    ‖x (t + 1) - minimizer f‖ ≤
        C₀ * (LBar / m) ^ (2 * (1 + ν)) *
          accRate (2 * quadSigma γ (1 / 2) (1 / 4) (LBar / m) * (LBar / m)) ^ t *
          ‖x 0 - minimizer f‖ := hmain htraj hgeom hsep hinit hx0_le t
    _ ≤ C₀ * (LBar / m) ^ (2 * (1 + ν)) *
          accRate (localAccSigma γ * (LBar / m)) ^ t * ‖x 0 - minimizer f‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrate_nn hrate_le t) (by positivity))
        (norm_nonneg _)

/-- Local acceleration (`\label{thm:la}`, `\alpha_H = 1` case) specialized to the geometric-decay
variant `nagFreeGeomX` (`\label{alg:nag-free}`, `2 ≤ \gamma`). -/
theorem nagFreeGeom_local_acceleration {d : ℕ} [NeZero d]
    {L m LBar γ δLam ω : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hH : HasLocallyLipschitzHessianAt f (minimizer f))
    (hκ : 4 ≤ L / m) (hLLBar : L < LBar) (hγ : 2 ≤ γ)
    (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {m₀ : ℝ},
        m₀ ∈ Icc m L →
        HasEigenvalueSeparation δLam L m f (minimizer f) (nagFreeGeomM f LBar γ x₀ m₀) →
        HasInitialModeBound ω f (minimizer f) x₀ →
        ‖x₀ - minimizer f‖ ≤ ε →
        ∀ t : ℕ,
          ‖nagFreeGeomX f LBar γ x₀ m₀ (t + 1) - minimizer f‖ ≤
            C * accRate (localAccSigma γ * (LBar / m)) ^ t * ‖x₀ - minimizer f‖ := by
  obtain ⟨C, hC, ε, hε, hmain⟩ :=
    local_acceleration hf hH hκ hLLBar hγ hδLam hω
  refine ⟨C, hC, ε, hε, fun x₀ m₀ hm₀ hsep hinit hx0_le t ↦ ?_⟩
  have htraj := (hf.nagFreeGeom_trajectory_and_update LBar (by linarith : 1 < γ) x₀ hm₀).1
  have hgeom := hf.satisfiesGeometricUpdate_nagFreeGeom LBar hγ x₀ hm₀
  have hinit' : HasInitialModeBound ω f (minimizer f) (nagFreeGeomX f LBar γ x₀ m₀ 0) := by
    rwa [nagFreeGeomX_zero]
  have hx0_le' : ‖nagFreeGeomX f LBar γ x₀ m₀ 0 - minimizer f‖ ≤ ε := by
    rwa [nagFreeGeomX_zero]
  simpa only [nagFreeGeomX_zero] using hmain htraj hgeom hsep hinit' hx0_le' t

end

end

end Papers.arxiv_2506_13033
