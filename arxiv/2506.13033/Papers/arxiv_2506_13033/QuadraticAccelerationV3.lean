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

public import Papers.arxiv_2506_13033.AdaptiveDefs
public import Papers.arxiv_2506_13033.QuadraticAccelerationV3Base
public import Papers.arxiv_2506_13033.QuadraticSecantV3

/-!
# Local Acceleration of NAG-Free on Quadratics for `L / m ≥ 2` and `\gamma > 1` (v3)

Extension of `Papers.arxiv_2506_13033.QuadraticAcceleration` to the full `arXiv:2506.13033v3`
parameter regime `L / m ≥ 2`, `L_0 > L`, and `\gamma > 1` (`app_local_acceleration.tex`,
lines 1608–2144, `\label{la:lem:lyap-eps}` and `\label{la:prop:main-quad}`) under standard
Lean axioms (re-exporting `QuadraticLyapunovV3` and `QuadraticAccelerationV3Base`):

- `nagFreeAdaptive_quadratic_local_acceleration_uniform` and
  `nagFreeAdaptive_quadratic_local_acceleration`: quadratic local acceleration for
  `\label{alg:nag-free}` (`nagFreeAdaptiveX`) initialized at
  `m_0 = L_0 > L`.
-/

namespace Papers.arxiv_2506_13033

open scoped Gradient

public section

/-- Quadratic local acceleration (`\label{la:prop:main-quad}`, uniform form) for the full
`\label{alg:nag-free}` (`nagFreeAdaptiveX`) initialized at `m_0 = L_0 > L` with `L / m ≥ 2`,
`\gamma > 1`, and `\gamma_L > 1`. -/
theorem nagFreeAdaptive_quadratic_local_acceleration_uniform {d : ℕ} [NeZero d]
    {L m L₀ γ γL δm δu δLam ω : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hq : IsQuadraticObjective f)
    (hκ : 2 ≤ L / m) (hLL₀ : L < L₀) (hγ : 1 < γ) (hγL : 1 < γL)
    (hδu : 0 < δu) (hδu_lt : δu < min δm (1 / 2)) (hδm_le : δm ≤ γ - 1) :
    ∃ C > (0 : ℝ), ∃ ν > (0 : ℝ),
      ∀ x₀ : EuclideanSpace ℝ (Fin d),
        HasEigenvalueSeparation δLam L m f (minimizer f) (nagFreeAdaptiveM f γ γL x₀ L₀) →
        HasInitialModeBound ω f (minimizer f) x₀ →
        ∀ t : ℕ,
          ‖nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1) - minimizer f‖ ≤
            C * (L₀ / m) ^ (7 / 2 + 2 * ν) *
              accRate (2 * quadSigma γ δm δu (L₀ / m) * (L₀ / m)) ^ t *
              ‖x₀ - minimizer f‖ := by
  have hm := hf.strong_pos
  have hδm_gt : δu < δm := lt_of_lt_of_le hδu_lt (min_le_left _ _)
  have hδm_pos : 0 < δm := hδu.trans hδm_gt
  set κBar := L₀ / m
  have hκBar_gt2 : 2 < κBar := hκ.trans_lt (div_lt_div_of_pos_right hLL₀ hm)
  have hκBar_pos : 0 < κBar := by linarith
  set σ := quadSigma γ δm δu κBar
  have hγ_le_σ : γ ≤ σ := by dsimp [σ]; rw [quadSigma_def]; exact le_max_left _ _
  have hσ_gt1 : 1 < σ := hγ.trans_le hγ_le_σ
  have hσκ_gt2 : 2 < σ * κBar := by
    calc (2 : ℝ) = 1 * 2 := by norm_num
      _ < σ * κBar := mul_lt_mul' hσ_gt1.le hκBar_gt2 (by norm_num) (by linarith)
  set r₂ := accRate (2 * σ * κBar)
  have hr₂_ge_half : 1 / 2 ≤ r₂ := by
    have h4 : (4 : ℝ) ≤ 2 * σ * κBar := by
      linarith [show 2 * σ * κBar = 2 * (σ * κBar) by ring]
    have hacc4 : accRate 4 = 1 / 2 := by
      rw [accRate_apply, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      norm_num
    exact hacc4 ▸ accRate_monotoneOn (by norm_num) (Set.mem_Ici.mpr (by linarith [h4])) h4
  have hr₂_pos : 0 < r₂ := by linarith
  obtain ⟨C₀, hC₀_lb, ν, hν_ge1, hmain⟩ :=
    quadratic_local_acceleration_uniform_v3_aux (δLam := δLam) (ω := ω)
      hf hq hκ hLL₀ hγ hδu hδu_lt hδm_le
  have hC₀_ge1 : 1 ≤ C₀ := (le_max_left _ _).trans hC₀_lb
  have hC₀_lyap : 2 * (1312 * 64 * Real.sqrt σ ^ 3) ≤ C₀ := (le_max_right _ _).trans hC₀_lb
  have hν_pos : 0 < ν := zero_lt_one.trans_le hν_ge1
  refine ⟨2 * C₀, by linarith, ν, hν_pos, ?_⟩
  intro x₀ hsep hinit t
  set xStar := minimizer f
  set x := nagFreeAdaptiveX f γ γL x₀ L₀
  set y := nagFreeAdaptiveY f γ γL x₀ L₀
  set mEst := nagFreeAdaptiveM f γ γL x₀ L₀
  have hκ_ge1 : 1 ≤ κBar ^ (7 / 2 + 2 * ν) := by
    rw [Real.rpow_def_of_pos hκBar_pos]
    exact Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (by positivity))
  by_cases hx₀ : x₀ = xStar
  · have hzero : ∀ k : ℕ, x k = xStar ∧ y k = xStar := fun k ↦ by
      induction k with
      | zero => exact ⟨by simpa [x] using hx₀, by simpa [y] using hx₀⟩
      | succ k ih =>
        have hy1 : y (k + 1) = xStar := by
          dsimp only [y, x]
          rw [nagFreeAdaptiveY_succ, nagFreeDescentStep_apply]
          change x k - (nagFreeAdaptiveLCur f γ γL x₀ L₀ k)⁻¹ • ∇ f (x k) = xStar
          rw [ih.1, hf.gradient_minimizer, smul_zero, sub_zero]
        have hx1 : x (k + 1) = xStar := by
          dsimp only [x, y]
          rw [nagFreeAdaptiveX_succ, nagFreeExtrapStep_apply]
          change y (k + 1) + nagFreeMomentum (nagFreeAdaptiveLCur f γ γL x₀ L₀ k)
            (nagFreeAdaptiveM f γ γL x₀ L₀ k) • (y (k + 1) - y k) = xStar
          rw [hy1, ih.2, sub_self, smul_zero, add_zero]
        exact ⟨hx1, hy1⟩
    rw [(hzero (t + 1)).1, hx₀, sub_self, norm_zero, mul_zero]
  · have hsh := hf.nagFreeAdaptive_shift_properties (δLam := δLam) (ω := ω)
      hq hLL₀ hγ hγL x₀ hx₀
    have hLCur_eq := hsh.1
    have hx1_norm := hsh.2.2.1
    have hinit1 := hsh.2.2.2.2.2.2.1 hinit hsep
    rcases t with _ | s
    · simp only [zero_add, pow_zero, mul_one]
      have h1_le : 1 ≤ 2 * C₀ * κBar ^ (7 / 2 + 2 * ν) := by nlinarith
      exact hx1_norm.trans (le_mul_of_one_le_left (norm_nonneg _) h1_le)
    · by_cases hm1 : m ≤ mEst 1
      · have hsep_shift : HasEigenvalueSeparation δLam L m f xStar (fun k ↦ mEst (k + 1)) := by
          rw [hasEigenvalueSeparation_def] at hsep ⊢
          exact ⟨hsep.1, hsep.2.1, fun k i hi ↦ hsep.2.2 (k + 1) i hi⟩
        have hsub := hmain (hsh.2.2.2.2.2.2.2.1 hm1) hsh.2.2.2.2.2.1 hsep_shift hinit1 s
        have hr_shift : r₂ ^ s ≤ 2 * r₂ ^ (s + 1) := by
          rw [pow_succ']
          have h1 : (1 / 2 : ℝ) * r₂ ^ s ≤ r₂ * r₂ ^ s :=
            mul_le_mul_of_nonneg_right hr₂_ge_half (pow_nonneg hr₂_pos.le s)
          linarith
        calc
          ‖x (s + 1 + 1) - xStar‖ ≤
              C₀ * κBar ^ (7 / 2 + 2 * ν) * r₂ ^ s * ‖x 1 - xStar‖ := hsub
          _ ≤ C₀ * κBar ^ (7 / 2 + 2 * ν) * (2 * r₂ ^ (s + 1)) * ‖x₀ - xStar‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_shift (by positivity))
              hx1_norm (norm_nonneg _) (by positivity)
          _ = 2 * C₀ * κBar ^ (7 / 2 + 2 * ν) * r₂ ^ (s + 1) * ‖x₀ - xStar‖ := by ring
      · push Not at hm1
        have hfreeze := hsh.2.2.2.2.2.2.2.2 hm1
        have hy_step : ∀ k, y (k + 1) = nagFreeDescentStep f L₀ (x k) := fun k ↦ by
          dsimp only [x, y]; rw [nagFreeAdaptiveY_succ, hLCur_eq k]
        have hx_step : ∀ k, x (k + 1) = nagFreeExtrapStep L₀ (mEst k) (y (k + 1)) (y k) :=
          fun k ↦ by dsimp only [x, y, mEst]; rw [nagFreeAdaptiveX_succ, hLCur_eq k]
        have hconst : ∀ k ∈ Finset.Ico 1 (s + 2), mEst k = mEst 1 := fun k hk ↦ by
          obtain ⟨hk1, _⟩ := Finset.mem_Ico.mp hk
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
          exact hfreeze j
        have hm1_lo : m / γ ≤ mEst 1 :=
          (satisfiesGeometricUpdateWeak_iff.mp hsh.2.2.2.2.2.1).2.1 0
        have hm1_hi : mEst 1 ≤ (1 + δm) * m :=
          hm1.le.trans (by linarith [mul_pos hδm_pos hm])
        have hfin := quadratic_local_acceleration_final_regime (δu := δu)
          hf hq hκ hLL₀ hγ hδm_pos hy_step hx_step (T_s := 1) (t := s + 1) le_rfl
          (by omega) hconst hm1_lo hm1_hi (hm1.le.trans hf.le_smooth)
        rw [show s + 1 + 1 - 1 = s + 1 by omega] at hfin
        set δσ := 1 / (4 * Real.sqrt (σ * κBar))
        have hX1_sqrt : Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i 1)) ≤
            2 * ‖x₀ - xStar‖ := by
          have hsum_eq : ∑ i : Fin d, modeNormSq (modeState f xStar x i 1) =
              ‖x₀ - xStar‖ ^ 2 + ‖x 1 - xStar‖ ^ 2 := by
            simpa [x, nagFreeAdaptiveX_zero] using sum_modeNormSq_modeState_succ f xStar x 0
          have hsq : ‖x₀ - xStar‖ ^ 2 + ‖x 1 - xStar‖ ^ 2 ≤ (2 * ‖x₀ - xStar‖) ^ 2 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hx1_norm 2
            linarith [sq_nonneg ‖x₀ - xStar‖]
          exact (Real.sqrt_le_sqrt (hsum_eq ▸ hsq)).trans_eq (Real.sqrt_sq (by positivity))
        have h1312_eq : 1312 / δσ ^ 3 =
            (1312 * 64 * Real.sqrt σ ^ 3) * Real.sqrt κBar ^ 3 := by
          dsimp [δσ]
          rw [one_div, inv_pow, div_inv_eq_mul, mul_pow,
            Real.sqrt_mul (by linarith : 0 ≤ σ), mul_pow]
          ring
        have hκ_sq_le : Real.sqrt κBar ^ 3 ≤ κBar ^ (7 / 2 + 2 * ν) := by
          have hsq1 : 1 ≤ Real.sqrt κBar := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
          have h3_4 : Real.sqrt κBar ^ 3 ≤ κBar ^ 2 := by
            calc Real.sqrt κBar ^ 3 = Real.sqrt κBar ^ 3 * 1 := (mul_one _).symm
              _ ≤ Real.sqrt κBar ^ 3 * Real.sqrt κBar :=
                mul_le_mul_of_nonneg_left hsq1 (by positivity)
              _ = (Real.sqrt κBar ^ 2) ^ 2 := by ring
              _ = κBar ^ 2 := by rw [Real.sq_sqrt hκBar_pos.le]
          have h2_v3 : κBar ^ 2 ≤ κBar ^ (7 / 2 + 2 * ν) := by
            rw [← Real.rpow_two κBar]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          exact h3_4.trans h2_v3
        calc
          ‖x (s + 1 + 1) - xStar‖ ≤
              (1312 / δσ ^ 3) * r₂ ^ (s + 1) *
                Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i 1)) := hfin
          _ ≤ ((1312 * 64 * Real.sqrt σ ^ 3) * κBar ^ (7 / 2 + 2 * ν)) *
                r₂ ^ (s + 1) * (2 * ‖x₀ - xStar‖) := by
            rw [h1312_eq]
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hκ_sq_le (by positivity))
                (pow_nonneg hr₂_pos.le (s + 1)))
              hX1_sqrt (Real.sqrt_nonneg _) (by positivity)
          _ = (2 * (1312 * 64 * Real.sqrt σ ^ 3)) * κBar ^ (7 / 2 + 2 * ν) *
                r₂ ^ (s + 1) * ‖x₀ - xStar‖ := by ring
          _ ≤ 2 * C₀ * κBar ^ (7 / 2 + 2 * ν) * r₂ ^ (s + 1) * ‖x₀ - xStar‖ := by
            have h2C : 2 * (1312 * 64 * Real.sqrt σ ^ 3) ≤ 2 * C₀ := by linarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h2C (by positivity))
                (pow_nonneg hr₂_pos.le (s + 1)))
              (norm_nonneg _)

/-- Quadratic local acceleration for `\label{alg:nag-free}`
(`nagFreeAdaptiveX`) initialized at `m_0 = L_0 > L` with `L / m ≥ 2`, `\gamma > 1`, and
`\gamma_L > 1`. -/
theorem nagFreeAdaptive_quadratic_local_acceleration {d : ℕ} [NeZero d]
    {L m L₀ γ γL δm δu : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hq : IsQuadraticObjective f)
    (hκ : 2 ≤ L / m) (hLL₀ : L < L₀) (hγ : 1 < γ) (hγL : 1 < γL)
    (hδu : 0 < δu) (hδu_lt : δu < min δm (1 / 2)) (hδm_le : δm ≤ γ - 1)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hsep : SatisfiesEigenvalueSeparation L m f (minimizer f) (nagFreeAdaptiveM f γ γL x₀ L₀))
    (hinit : SatisfiesInitialModeBound f (minimizer f) x₀) :
    ∃ C > (0 : ℝ), ∃ ν > (0 : ℝ), ∀ t : ℕ,
      ‖nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1) - minimizer f‖ ≤
        C * (L₀ / m) ^ (7 / 2 + 2 * ν) *
          accRate (2 * quadSigma γ δm δu (L₀ / m) * (L₀ / m)) ^ t *
          ‖x₀ - minimizer f‖ := by
  obtain ⟨δLam, hδLam_sep⟩ :=
    (satisfiesEigenvalueSeparation_def L m f (minimizer f)
      (nagFreeAdaptiveM f γ γL x₀ L₀)).mp hsep
  obtain ⟨ω, hω_init⟩ := (satisfiesInitialModeBound_def f (minimizer f) x₀).mp hinit
  obtain ⟨C, hC, ν, hν, hmain⟩ :=
    nagFreeAdaptive_quadratic_local_acceleration_uniform (δLam := δLam) (ω := ω)
      hf hq hκ hLL₀ hγ hγL hδu hδu_lt hδm_le
  exact ⟨C, hC, ν, hν, hmain x₀ hδLam_sep hω_init⟩

end

end Papers.arxiv_2506_13033
