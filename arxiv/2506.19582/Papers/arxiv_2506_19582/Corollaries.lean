module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import Papers.arxiv_2506_19582.MainTheorem
public import Papers.arxiv_2506_19582.PolylogEstimates

/-!
# Corollaries of the 2D PKS Blow-up Criterion: Time Decay, Blow-up Creation, and Explicit Bounds

Formalization of Section 3 (`\label{lescoro}`) of Patrick Maheux and Vittoria Pierfelice,
*Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space* (`arXiv:2506.19582v1`), proved under
standard Lean axioms:

* Corollary 3.1 (`\label{timedecay}`) and the limiting `α = 0` scaling bounds on `T*_m` and `T*_v`;
* the scaling-invariant initial-data family `classE` (`\mathcal{E}_{v, b₀}`), its nonemptiness via
  ball indicators, positive total mass, Corollary 3.2 (`\label{blowcreation}`) with explicit rate
  constant `cAlphaConst` and zero-time limit `T*(λ m₀) → 0` as `λ → +∞`, and Remark 3.3;
* Corollary 3.4 (`\label{firstcoro}`): explicit logarithmic threshold `γ**(α, M)` and upper bounds
  `T**_c` and `L`;
* Corollary 3.5 (`\label{secondcoro}`): series representation, dilogarithmic decomposition with
  negative remainder `U < 0`, logarithmic bound `K`, first comparison via `Y₀`, exact equivalence
  `K ≤ L ↔ Y₁(M) ≤ √(2 α V₂(n₀))`, and post-corollary bounds `B₁(M) < Y₂(M) < B₂(M)`, strict
  monotonicity, and smoothness of `Y₂`;
* Corollary 3.6 (`\label{explicitbup}`): large-mass explicit threshold `Γ*_ε(α, M)` blow-up and
  time bounds.

## Main declarations

* `tStarM_smul_le`, `tStarV_smul_le`, `corollary_timedecay_alpha_zero`, `tStarAlpha_smul_le`,
  `corollary_timedecay`
* `classE`, `mem_classE_iff`, `indicator_ball_mem_classE`, `classE_nonempty`,
  `totalMass_pos_of_mem_classE`, `smul_mem_classE`, `lambdaAlpha`, `lambdaAlpha_def`,
  `lambdaAlpha_pos`, `cAlphaConst`, `cAlphaConst_def`, `cAlphaConst_pos`,
  `lambdaAlpha_lt_iff_variance2D_lt_gammaStar`, `corollary_blowcreation`,
  `remark_blowcreation_subcritical_mass_preserving`
* `corollary_firstcoro`, `corollary_secondcoro`, `remark_rootY2_bounds`, `corollary_explicitbup`

## Source correspondence

* `arXiv:2506.19582v1` (`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
  - Section 3.1 (`\label{deuxcoro}`): Corollary 3.1 (`\label{timedecay}`, `\eqref{Tlambda}`),
    `\mathcal{E}_{v, b₀}`, Corollary 3.2 (`\label{blowcreation}`, `\eqref{lambdao}`,
    `\eqref{czero}`), Remark 3.3.
  - Section 3.2 (`\label{lastcoro}`): Corollary 3.4 (`\label{firstcoro}`, `\eqref{eqgamma**}`,
    `\eqref{Tboundzero**}`, `\eqref{Lnzero}`), Corollary 3.5 (`\label{secondcoro}`,
    `\eqref{critic**}`, `\eqref{Tseries}`, `\eqref{upperlis}`, `\eqref{upperTstar}`,
    `\eqref{yzerocompar}`, `\eqref{compare lk}`), post-corollary bounds on `Y₂`, Corollary 3.6
    (`\label{explicitbup}`, `\eqref{eqgammastarstar}`, `\eqref{GAMMA}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### Private analytic helpers -/

private lemma denom_gProfile_pos {α M s : ℝ} (hα : 0 < α) (hM : 8 * π < M)
    (hs : s < gammaStar α M) :
    0 < M * gProfile 1 (√(2 * α * s)) - 8 * π := by
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have hρ : 8 * π / M ∈ Ioo 0 1 := ⟨div_pos (by positivity) hM0, (div_lt_one hM0).mpr hM⟩
  have hginv : 0 < gProfileInv 1 (8 * π / M) := gProfileInv_pos one_pos hρ
  have hmul : 2 * α * s < (gProfileInv 1 (8 * π / M)) ^ 2 := by
    rw [gammaStar_def] at hs
    have h := mul_lt_mul_of_pos_left hs (show (0 : ℝ) < 2 * α by positivity)
    field_simp [hα.ne'] at h
    linarith
  have hsqrt : √(2 * α * s) < gProfileInv 1 (8 * π / M) := (Real.sqrt_lt' hginv).mpr hmul
  have hg : 8 * π / M < gProfile 1 (√(2 * α * s)) := by
    have hanti := strictAntiOn_gProfile one_pos (sqrt_nonneg _) hginv.le hsqrt
    rwa [gProfile_gProfileInv one_pos ⟨hρ.1, hρ.2.le⟩] at hanti
  have := (div_lt_iff₀ hM0).mp hg
  linarith

private lemma continuousOn_inv_gProfile_sub {α M c V₀ : ℝ}
    (h_pos : ∀ s ∈ Icc (0 : ℝ) V₀, 0 < M * gProfile 1 (√(2 * α * s)) - c) :
    ContinuousOn (fun s : ℝ ↦ (M * gProfile 1 (√(2 * α * s)) - c)⁻¹) (Icc 0 V₀) := by
  refine ContinuousOn.inv₀ ?_ fun s hs ↦ (h_pos s hs).ne'
  exact ((continuous_const.mul ((continuous_gProfile zero_le_one).comp
    (continuous_sqrt.comp (continuous_const.mul continuous_id)))).sub
    continuous_const).continuousOn

private lemma sqrt_lt_log_of_lt_gammaDoubleStar {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * π < M)
    (hV : V₀ < gammaDoubleStar α M) :
    √(2 * α * V₀) < log (M / (8 * π)) := by
  have hlog : 0 < log (M / (8 * π)) := log_pos ((one_lt_div (by positivity)).mpr hM)
  rw [gammaDoubleStar_def] at hV
  have hmul : 2 * α * V₀ < (log (M / (8 * π))) ^ 2 := by
    have h := mul_lt_mul_of_pos_left hV (show (0 : ℝ) < 2 * α by positivity)
    field_simp [hα.ne'] at h
    linarith
  exact (Real.sqrt_lt' hlog).mpr hmul

private lemma variance2D_pos_of_mass_gt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x))
    (hM : 8 * π < totalMass n₀) : 0 < variance2D n₀ := by
  have hM0 : 0 < totalMass n₀ := lt_trans (by positivity) hM
  have hn₀_int : Integrable n₀ := by
    by_contra hnot
    have hz : totalMass n₀ = 0 := by rw [totalMass_def, integral_undef hnot]
    linarith [pi_pos]
  exact variance2D_pos hn₀_nn hn₀_int hn₀_mom hM0

/-! ### Scaling bounds for `α = 0` and time decay for `α > 0` -/

/-- Scaling formula and `1 / λ` decay bound for the `α = 0` second-moment blow-up time bound
`T*_m(λ M, λ I₀) = 2π I₀ / ((λ M - 8π) M) ≤ T*_m(M, I₀) / λ` for `λ ≥ 1`, `M > 8π`, and
`I₀ ≥ 0`. -/
theorem tStarM_smul_le {M I₀ lam : ℝ} (hM : 8 * π < M) (hlam : 1 ≤ lam) (hI₀ : 0 ≤ I₀) :
    tStarM (lam * M) (lam * I₀) = 2 * π * I₀ / ((lam * M - 8 * π) * M) ∧
      tStarM (lam * M) (lam * I₀) ≤ tStarM M I₀ / lam := by
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hsub : 0 < M - 8 * π := sub_pos.mpr hM
  have hsub_lam : 0 < lam * M - 8 * π := by nlinarith [pi_pos]
  have heq : tStarM (lam * M) (lam * I₀) = 2 * π * I₀ / ((lam * M - 8 * π) * M) := by
    rw [tStarM_def]
    field_simp [hlam0.ne', hM0.ne', hsub_lam.ne']
  refine ⟨heq, ?_⟩
  rw [heq, tStarM_def, div_div]
  have hden_le : M * (M - 8 * π) * lam ≤ (lam * M - 8 * π) * M := by
    have h8 : 8 * π ≤ lam * (8 * π) := le_mul_of_one_le_left (by positivity) hlam
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos hM0 hsub) hlam0) hden_le

/-- Decay bound for the `α = 0` variance blow-up time bound:
`T*_v(λ M, V₀) ≤ T*_v(M, V₀) / λ` for `λ ≥ 1`, `M > 8π`, and `V₀ ≥ 0`. -/
theorem tStarV_smul_le {M V₀ lam : ℝ} (hM : 8 * π < M) (hlam : 1 ≤ lam) (hV₀ : 0 ≤ V₀) :
    tStarV (lam * M) V₀ ≤ tStarV M V₀ / lam := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hsub : 0 < M - 8 * π := sub_pos.mpr hM
  rw [tStarV_def, tStarV_def, div_div]
  have hden_le : (M - 8 * π) * lam ≤ lam * M - 8 * π := by nlinarith [pi_pos]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hsub hlam0) hden_le

/-- Limiting `α = 0` finite-time blow-up and `1 / λ` decay bounds for scaled initial data `λ • n₀`
(`λ ≥ 1`) with supercritical mass `M > 8π`. -/
theorem corollary_timedecay_alpha_zero {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {lam : ℝ}
    {T : ENNReal} {V : ℝ → ℝ}
    (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_int : Integrable n₀)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) (hM : 8 * π < totalMass n₀)
    (hlam : 1 ≤ lam) (hV0 : V 0 = variance2D (lam • n₀))
    (hV_cont : ContinuousOn V {t | 0 ≤ t ∧ ENNReal.ofReal t < T})
    (hV_nn : ∀ t, 0 ≤ t → ENNReal.ofReal t < T → 0 ≤ V t)
    (hV_deriv : ∀ t, 0 < t → ENNReal.ofReal t < T →
      HasDerivAt V (4 * (1 - totalMass (lam • n₀) / (8 * π))) t) :
    T ≤ ENNReal.ofReal (tStarV (lam * totalMass n₀) (variance2D n₀)) ∧
      T ≤ ENNReal.ofReal (tStarV (totalMass n₀) (variance2D n₀) / lam) ∧
      T ≤ ENNReal.ofReal (tStarM (totalMass n₀) (secondMoment n₀) / lam) ∧
      T < ⊤ := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hMlam : 8 * π < totalMass (lam • n₀) := by
    rw [totalMass_smul]
    nlinarith [pi_pos]
  obtain ⟨hT_le, hT_top⟩ := alpha_zero_virial_blowup_bound hMlam hV_cont hV_nn hV_deriv
  rw [hV0, totalMass_smul, variance2D_smul hlam0.ne'] at hT_le
  have hT_Vlam : T ≤ ENNReal.ofReal (tStarV (lam * totalMass n₀) (variance2D n₀)) := by
    simpa only [tStarV_def] using hT_le
  have hV_le : tStarV (lam * totalMass n₀) (variance2D n₀) ≤
      tStarV (totalMass n₀) (variance2D n₀) / lam :=
    tStarV_smul_le hM hlam (variance2D_nonneg hn₀_nn)
  have hVM : tStarV (totalMass n₀) (variance2D n₀) / lam ≤
      tStarM (totalMass n₀) (secondMoment n₀) / lam :=
    div_le_div_of_nonneg_right (remark_tStarV_le_tStarM hn₀_nn hn₀_int hn₀_mom hM).1
      hlam0.le
  exact ⟨hT_Vlam, hT_Vlam.trans (ENNReal.ofReal_le_ofReal hV_le),
    hT_Vlam.trans (ENNReal.ofReal_le_ofReal (hV_le.trans hVM)), hT_top⟩

/-- Scaling monotonicity of the blow-up threshold and `1 / λ` decay bound for the exit-time
integral `T*_α(λ n₀) ≤ λ⁻¹ T*_α(n₀)` when `α > 0`, `n₀ ≥ 0` has finite second moment, `M > 8π`,
`V₂(n₀) < γ*(α, M)`, and `λ ≥ 1`. -/
theorem tStarAlpha_smul_le {α lam : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x))
    (hM : 8 * π < totalMass n₀)
    (hV : variance2D n₀ < gammaStar α (totalMass n₀)) (hlam : 1 ≤ lam) :
    8 * π < totalMass (lam • n₀) ∧
      variance2D (lam • n₀) < gammaStar α (totalMass (lam • n₀)) ∧
      tStarAlpha α (lam • n₀) ≤ lam⁻¹ * tStarAlpha α n₀ := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hM0 : 0 < totalMass n₀ := lt_trans (by positivity) hM
  have hV_nn : 0 ≤ variance2D n₀ := (variance2D_pos_of_mass_gt hn₀_nn hn₀_mom hM).le
  have hMlam : 8 * π < totalMass (lam • n₀) := by
    rw [totalMass_smul]
    nlinarith [pi_pos]
  have hMlam0 : 0 < totalMass (lam • n₀) := lt_trans (by positivity) hMlam
  have hV_eq : variance2D (lam • n₀) = variance2D n₀ := variance2D_smul hlam0.ne' n₀
  have hγ_le : gammaStar α (totalMass n₀) ≤ gammaStar α (totalMass (lam • n₀)) := by
    have hρ1 : 8 * π / totalMass (lam • n₀) ∈ Ioc 0 1 :=
      ⟨div_pos (by positivity) hMlam0, (div_le_one hMlam0).mpr hMlam.le⟩
    have hρ2 : 8 * π / totalMass n₀ ∈ Ioc 0 1 :=
      ⟨div_pos (by positivity) hM0, (div_le_one hM0).mpr hM.le⟩
    have hρ_le : 8 * π / totalMass (lam • n₀) ≤ 8 * π / totalMass n₀ := by
      rw [totalMass_smul]
      exact div_le_div_of_nonneg_left (by positivity) hM0 (le_mul_of_one_le_left hM0.le hlam)
    have hanti := (strictAntiOn_gProfileInv one_pos).antitoneOn hρ1 hρ2 hρ_le
    rw [gammaStar_def, gammaStar_def]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (gProfileInv_nonneg one_pos hρ2) hanti 2) (by positivity)
  have hV_lam : variance2D (lam • n₀) < gammaStar α (totalMass (lam • n₀)) := by
    rw [hV_eq]
    exact hV.trans_le hγ_le
  refine ⟨hMlam, hV_lam, ?_⟩
  rw [tStarAlpha_eq_integral, tStarAlpha_eq_integral, hV_eq, totalMass_smul]
  have hrhs_eq :
      lam⁻¹ * (2 * π * ∫ s in (0 : ℝ)..variance2D n₀,
        (totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹) =
      2 * π * ∫ s in (0 : ℝ)..variance2D n₀,
        lam⁻¹ * (totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹ := by
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hrhs_eq]
  have hpos_den : ∀ s ∈ Icc (0 : ℝ) (variance2D n₀),
      0 < totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π := fun s hs ↦
    denom_gProfile_pos hα hM (hs.2.trans_lt hV)
  have hpos_den_lam : ∀ s ∈ Icc (0 : ℝ) (variance2D n₀),
      0 < lam * totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π := fun s hs ↦ by
    have h1 := hpos_den s hs
    have hg_nn : 0 ≤ totalMass n₀ * gProfile 1 (√(2 * α * s)) :=
      mul_nonneg hM0.le (gProfile_pos zero_le_one _).le
    have hmul : totalMass n₀ * gProfile 1 (√(2 * α * s)) ≤
        lam * totalMass n₀ * gProfile 1 (√(2 * α * s)) := by
      calc totalMass n₀ * gProfile 1 (√(2 * α * s))
          ≤ lam * (totalMass n₀ * gProfile 1 (√(2 * α * s))) := le_mul_of_one_le_left hg_nn hlam
        _ = lam * totalMass n₀ * gProfile 1 (√(2 * α * s)) := by ring
    linarith
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ (lam * totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹)
      volume 0 (variance2D n₀) :=
    (continuousOn_inv_gProfile_sub hpos_den_lam).intervalIntegrable_of_Icc hV_nn
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ lam⁻¹ * (totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹)
      volume 0 (variance2D n₀) :=
    ((continuousOn_inv_gProfile_sub hpos_den).intervalIntegrable_of_Icc hV_nn).const_mul lam⁻¹
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hV_nn hint1 hint2 fun s hs ↦ ?_) (by positivity)
  have hden1 : 0 < totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π := hpos_den s hs
  have hden_prod :
      0 < lam * (totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π) :=
    mul_pos hlam0 hden1
  have hden_le :
      lam * (totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π) ≤
        lam * totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π := by
    have h8 : 8 * π ≤ lam * (8 * π) := le_mul_of_one_le_left (by positivity) hlam
    linarith
  rw [← mul_inv]
  exact inv_anti₀ hden_prod hden_le

/-- Time decay of the maximal existence time under scaling `n₀ ↦ λ • n₀` (`λ ≥ 1`) when
`α > 0`, `n₀ ≥ 0` has finite second moment, `M > 8π`, and `V₂(n₀) < γ*(α, M)`. -/
theorem corollary_timedecay {α lam : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x))
    (hM : 8 * π < totalMass n₀)
    (hV : variance2D n₀ < gammaStar α (totalMass n₀)) (hlam : 1 ≤ lam) :
    (pksMaximalTime α (lam • n₀) ≤ ENNReal.ofReal (lam⁻¹ * tStarAlpha α n₀) ∧
        pksMaximalTime α (lam • n₀) < ⊤) ∧
      ∀ T n, IsPKSSolution α (lam • n₀) T n →
        T < ⊤ ∧
          T ≤ ENNReal.ofReal (tStarAlpha α (lam • n₀)) ∧
          T ≤ ENNReal.ofReal (lam⁻¹ * tStarAlpha α n₀) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  obtain ⟨hMlam, hVlam, hT_le⟩ := tStarAlpha_smul_le hα hn₀_nn hn₀_mom hM hV hlam
  have hlam_nn : ∀ x, 0 ≤ (lam • n₀) x := fun x ↦ mul_nonneg hlam0.le (hn₀_nn x)
  have hlam_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * (lam • n₀) x) := by
    have heq : (fun x ↦ ‖x‖ ^ 2 * (lam • n₀) x) = fun x ↦ lam * (‖x‖ ^ 2 * n₀ x) := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact hn₀_mom.const_mul lam
  obtain ⟨hmax_le, hmax_top⟩ := pksMaximalTime_le_tStarAlpha hα hlam_nn hlam_mom hMlam hVlam
  refine ⟨⟨hmax_le.trans (ENNReal.ofReal_le_ofReal hT_le), hmax_top⟩, fun T n hn ↦ ?_⟩
  rcases eq_zero_or_pos T with rfl | hT
  · exact ⟨ENNReal.zero_lt_top, zero_le, zero_le⟩
  · have hth := (pks_blowup_theorem hα hn hT hlam_nn hlam_mom hMlam hVlam).1
    exact ⟨hth.1, hth.2, hth.2.trans (ENNReal.ofReal_le_ofReal hT_le)⟩

/-! ### Invariant family `classE` and blow-up creation -/

/-- Family `\mathcal{E}_{v, b₀}` of nonnegative `L¹(ℝ²)` densities with finite second moment,
fixed variance `v`, and fixed center of mass `b₀`. -/
def classE (v : ℝ) (b₀ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  {f | (∀ x, 0 ≤ f x) ∧ Integrable f ∧ Integrable (fun x ↦ ‖x‖ ^ 2 * f x) ∧
    variance2D f = v ∧ barycenter f = b₀}

/-- Membership characterization for `classE`. -/
@[simp]
theorem mem_classE_iff {v : ℝ} {b₀ : EuclideanSpace ℝ (Fin 2)}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} :
    f ∈ classE v b₀ ↔
      (∀ x, 0 ≤ f x) ∧ Integrable f ∧ Integrable (fun x ↦ ‖x‖ ^ 2 * f x) ∧
        variance2D f = v ∧ barycenter f = b₀ :=
  Iff.rfl

/-- For `v > 0` and `b₀ ∈ ℝ²`, the characteristic function of the Euclidean ball
`B(b₀, √(2v))` belongs to `classE v b₀`. -/
theorem indicator_ball_mem_classE {v : ℝ} (hv : 0 < v) (b₀ : EuclideanSpace ℝ (Fin 2)) :
    (Metric.ball b₀ (√(2 * v))).indicator (fun _ ↦ (1 : ℝ)) ∈ classE v b₀ := by
  set R : ℝ := √(2 * v)
  have hR : 0 < R := sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * v := sq_sqrt (by positivity)
  refine ⟨fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x,
    integrable_indicator_ball b₀ R, integrable_norm_sq_indicator_ball b₀ R, ?_, ?_⟩
  · rw [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) = 1 from rfl,
      variance2D_indicator_ball b₀ hR, hR_sq]
    ring
  · rw [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) = 1 from rfl]
    simpa only [one_smul] using barycenter_smul_indicator_ball b₀ hR one_ne_zero

/-- For every `v > 0` and `b₀ ∈ ℝ²`, the invariant family `classE v b₀` is nonempty. -/
theorem classE_nonempty {v : ℝ} (hv : 0 < v) (b₀ : EuclideanSpace ℝ (Fin 2)) :
    (classE v b₀).Nonempty :=
  ⟨_, indicator_ball_mem_classE hv b₀⟩

/-- Any density in `classE v b₀` with `v > 0` has strictly positive total mass. -/
theorem totalMass_pos_of_mem_classE {v : ℝ} {b₀ : EuclideanSpace ℝ (Fin 2)}
    {m₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : 0 < v) (hm : m₀ ∈ classE v b₀) :
    0 < totalMass m₀ := by
  rw [mem_classE_iff] at hm
  refine (totalMass_nonneg hm.1).lt_of_ne' fun hzero ↦ ?_
  have hv0 : variance2D m₀ = 0 := by simp [variance2D_def, hzero]
  linarith [hm.2.2.2.1]

/-- Positive scalar multiplication preserves `classE v b₀`. -/
theorem smul_mem_classE {v lam : ℝ} {b₀ : EuclideanSpace ℝ (Fin 2)}
    {m₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hlam : 0 < lam) (hm : m₀ ∈ classE v b₀) :
    (lam • m₀) ∈ classE v b₀ := by
  rw [mem_classE_iff] at hm ⊢
  refine ⟨fun x ↦ mul_nonneg hlam.le (hm.1 x), hm.2.1.smul lam, ?_,
    by rw [variance2D_smul hlam.ne', hm.2.2.2.1], by rw [barycenter_smul hlam.ne', hm.2.2.2.2]⟩
  have heq : (fun x ↦ ‖x‖ ^ 2 * (lam • m₀) x) = fun x ↦ lam * (‖x‖ ^ 2 * m₀ x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact hm.2.2.1.const_mul lam

/-- Critical blow-up scaling threshold `λ_α(v, m₀) = 8π / (M(m₀) g₁(√(2α v)))`. -/
def lambdaAlpha (α v : ℝ) (m₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  8 * π / (totalMass m₀ * gProfile 1 (√(2 * α * v)))

/-- Unfolds `lambdaAlpha` to `8π / (M(m₀) g₁(√(2α v)))`. -/
theorem lambdaAlpha_def (α v : ℝ) (m₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    lambdaAlpha α v m₀ = 8 * π / (totalMass m₀ * gProfile 1 (√(2 * α * v))) := by
  rfl

/-- Strict positivity of `lambdaAlpha α v m₀` for `v > 0` and `m₀ ∈ classE v b₀`. -/
theorem lambdaAlpha_pos {α v : ℝ} {b₀ : EuclideanSpace ℝ (Fin 2)}
    {m₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : 0 < v) (hm : m₀ ∈ classE v b₀) :
    0 < lambdaAlpha α v m₀ := by
  have hM : 0 < totalMass m₀ := totalMass_pos_of_mem_classE hv hm
  have hg : 0 < gProfile 1 (√(2 * α * v)) := gProfile_pos zero_le_one _
  rw [lambdaAlpha_def]
  positivity

/-- Uniform decay-rate constant
`C_α(ε, m₀) = 2π ∫_{0}^{V₂(m₀)} (M(m₀) g₁(√(2α s)) - 8π / (λ_α(V₂(m₀), m₀) + ε))⁻¹ ds`. -/
def cAlphaConst (α ε : ℝ) (m₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  2 * π * ∫ s in (0 : ℝ)..variance2D m₀,
    (totalMass m₀ * gProfile 1 (√(2 * α * s)) -
      8 * π / (lambdaAlpha α (variance2D m₀) m₀ + ε))⁻¹

/-- Unfolds `cAlphaConst` to its defining interval integral. -/
theorem cAlphaConst_def (α ε : ℝ) (m₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    cAlphaConst α ε m₀ =
      2 * π * ∫ s in (0 : ℝ)..variance2D m₀,
        (totalMass m₀ * gProfile 1 (√(2 * α * s)) -
          8 * π / (lambdaAlpha α (variance2D m₀) m₀ + ε))⁻¹ := by
  rfl

private lemma denom_cAlphaConst_pos {α v ε s : ℝ} {b₀ : EuclideanSpace ℝ (Fin 2)}
    {m₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hv : 0 < v) (hε : 0 < ε) (hm : m₀ ∈ classE v b₀) (hsv : s ≤ v) :
    0 < totalMass m₀ * gProfile 1 (√(2 * α * s)) -
      8 * π / (lambdaAlpha α (variance2D m₀) m₀ + ε) := by
  have hM0 : 0 < totalMass m₀ := totalMass_pos_of_mem_classE hv hm
  have hv_eq : variance2D m₀ = v := (mem_classE_iff.mp hm).2.2.2.1
  have hlam0 : 0 < lambdaAlpha α v m₀ := lambdaAlpha_pos hv hm
  have hlam_eq : 8 * π / lambdaAlpha α v m₀ = totalMass m₀ * gProfile 1 (√(2 * α * v)) := by
    rw [lambdaAlpha_def]
    have hg : 0 < gProfile 1 (√(2 * α * v)) := gProfile_pos zero_le_one _
    field_simp [hM0.ne', hg.ne']
  have hdiv_lt : 8 * π / (lambdaAlpha α v m₀ + ε) < 8 * π / lambdaAlpha α v m₀ :=
    div_lt_div_of_pos_left (by positivity) hlam0 (by linarith)
  have hg_le : gProfile 1 (√(2 * α * v)) ≤ gProfile 1 (√(2 * α * s)) := by
    have hsqrt : √(2 * α * s) ≤ √(2 * α * v) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsv (by positivity))
    exact (strictAntiOn_gProfile one_pos).antitoneOn (sqrt_nonneg _) (sqrt_nonneg _) hsqrt
  have hmul_le : totalMass m₀ * gProfile 1 (√(2 * α * v)) ≤
      totalMass m₀ * gProfile 1 (√(2 * α * s)) :=
    mul_le_mul_of_nonneg_left hg_le hM0.le
  rw [hv_eq]
  linarith

/-- Positivity of `cAlphaConst α ε m₀` for `α > 0`, `v > 0`, `ε > 0`, and `m₀ ∈ classE v b₀`. -/
theorem cAlphaConst_pos {α v ε : ℝ} {b₀ : EuclideanSpace ℝ (Fin 2)}
    {m₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hv : 0 < v) (hε : 0 < ε) (hm : m₀ ∈ classE v b₀) :
    0 < cAlphaConst α ε m₀ := by
  have hv_eq : variance2D m₀ = v := (mem_classE_iff.mp hm).2.2.2.1
  have hpos : ∀ s ∈ Icc (0 : ℝ) v,
      0 < totalMass m₀ * gProfile 1 (√(2 * α * s)) -
        8 * π / (lambdaAlpha α v m₀ + ε) := fun s hs ↦ by
    simpa only [hv_eq] using denom_cAlphaConst_pos hα hv hε hm hs.2
  have hcont : ContinuousOn
      (fun s : ℝ ↦ (totalMass m₀ * gProfile 1 (√(2 * α * s)) -
        8 * π / (lambdaAlpha α v m₀ + ε))⁻¹) (Icc 0 v) :=
    continuousOn_inv_gProfile_sub hpos
  have hint_pos : 0 < ∫ s in (0 : ℝ)..v,
      (totalMass m₀ * gProfile 1 (√(2 * α * s)) -
        8 * π / (lambdaAlpha α v m₀ + ε))⁻¹ :=
    intervalIntegral.integral_pos hv hcont (fun s hs ↦ inv_nonneg.mpr (hpos s ⟨hs.1.le, hs.2⟩).le)
      ⟨v, ⟨hv.le, le_rfl⟩, inv_pos.mpr (hpos v ⟨hv.le, le_rfl⟩)⟩
  rw [cAlphaConst_def, hv_eq]
  exact mul_pos (by positivity) hint_pos

/-- Equivalence between the scaling threshold `λ_α(v, m₀) < λ` and the combined blow-up
conditions `8π < M(λ m₀)` and `V₂(λ m₀) < γ*(α, M(λ m₀))`. -/
theorem lambdaAlpha_lt_iff_variance2D_lt_gammaStar {α v lam : ℝ}
    {b₀ : EuclideanSpace ℝ (Fin 2)} {m₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hv : 0 < v) (hm : m₀ ∈ classE v b₀) (hlam : 0 < lam) :
    lambdaAlpha α v m₀ < lam ↔
      (8 * π < totalMass (lam • m₀) ∧
        variance2D (lam • m₀) < gammaStar α (totalMass (lam • m₀))) := by
  have hM0 : 0 < totalMass m₀ := totalMass_pos_of_mem_classE hv hm
  have hv_eq : variance2D m₀ = v := (mem_classE_iff.mp hm).2.2.2.1
  have hVlam : variance2D (lam • m₀) = v := by rw [variance2D_smul hlam.ne', hv_eq]
  have hg_pos : 0 < gProfile 1 (√(2 * α * v)) := gProfile_pos zero_le_one _
  have hg_le : gProfile 1 (√(2 * α * v)) ≤ 1 := gProfile_le_one zero_le_one _
  have hMg_pos : 0 < totalMass m₀ * gProfile 1 (√(2 * α * v)) := mul_pos hM0 hg_pos
  constructor
  · intro hlt
    rw [lambdaAlpha_def] at hlt
    have h8_lt : 8 * π < lam * (totalMass m₀ * gProfile 1 (√(2 * α * v))) :=
      (div_lt_iff₀ hMg_pos).mp hlt
    have hMlam : 8 * π < totalMass (lam • m₀) := by
      rw [totalMass_smul]
      have h1 : lam * (totalMass m₀ * gProfile 1 (√(2 * α * v))) ≤ lam * totalMass m₀ := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg hlam.le hM0.le) hg_le
      linarith
    have hMlam0 : 0 < totalMass (lam • m₀) := lt_trans (by positivity) hMlam
    have hρ_lt : 8 * π / totalMass (lam • m₀) < gProfile 1 (√(2 * α * v)) := by
      rw [totalMass_smul, div_lt_iff₀ (mul_pos hlam hM0)]
      linarith
    have hρ_mem : 8 * π / totalMass (lam • m₀) ∈ Ioc 0 1 :=
      ⟨div_pos (by positivity) hMlam0, (div_le_one hMlam0).mpr hMlam.le⟩
    have hg_mem : gProfile 1 (√(2 * α * v)) ∈ Ioc 0 1 := ⟨hg_pos, hg_le⟩
    have hinv_lt : √(2 * α * v) < gProfileInv 1 (8 * π / totalMass (lam • m₀)) := by
      have h := strictAntiOn_gProfileInv one_pos hρ_mem hg_mem hρ_lt
      rwa [gProfileInv_gProfile one_pos (sqrt_nonneg _)] at h
    have hsq_lt : 2 * α * v < (gProfileInv 1 (8 * π / totalMass (lam • m₀))) ^ 2 := by
      have h := sq_lt_sq' (by linarith [sqrt_nonneg (2 * α * v)]) hinv_lt
      rwa [sq_sqrt (by positivity)] at h
    have hV_lt : variance2D (lam • m₀) < gammaStar α (totalMass (lam • m₀)) := by
      rw [hVlam, gammaStar_def]
      calc v = (1 / (2 * α)) * (2 * α * v) := by field_simp [hα.ne']
        _ < (1 / (2 * α)) * (gProfileInv 1 (8 * π / totalMass (lam • m₀))) ^ 2 :=
            mul_lt_mul_of_pos_left hsq_lt (by positivity)
    exact ⟨hMlam, hV_lt⟩
  · rintro ⟨hMlam, hVlam_lt⟩
    have hMlam0 : 0 < totalMass (lam • m₀) := lt_trans (by positivity) hMlam
    have hρ_mem : 8 * π / totalMass (lam • m₀) ∈ Ioc 0 1 :=
      ⟨div_pos (by positivity) hMlam0, (div_le_one hMlam0).mpr hMlam.le⟩
    have hginv_nn : 0 ≤ gProfileInv 1 (8 * π / totalMass (lam • m₀)) :=
      gProfileInv_nonneg one_pos hρ_mem
    rw [hVlam, gammaStar_def] at hVlam_lt
    have hsq_lt : 2 * α * v < (gProfileInv 1 (8 * π / totalMass (lam • m₀))) ^ 2 := by
      have h := mul_lt_mul_of_pos_left hVlam_lt (show (0 : ℝ) < 2 * α by positivity)
      field_simp [hα.ne'] at h
      linarith
    have hsqrt_lt : √(2 * α * v) < gProfileInv 1 (8 * π / totalMass (lam • m₀)) := by
      have hpos : 0 < gProfileInv 1 (8 * π / totalMass (lam • m₀)) :=
        lt_of_le_of_ne hginv_nn fun hz ↦ by
          rw [← hz] at hsq_lt
          linarith [show (0 : ℝ) ≤ 2 * α * v by positivity]
      exact (Real.sqrt_lt' hpos).mpr hsq_lt
    have hg_lt : 8 * π / totalMass (lam • m₀) < gProfile 1 (√(2 * α * v)) := by
      have h := strictAntiOn_gProfile one_pos (sqrt_nonneg _) hginv_nn hsqrt_lt
      rwa [gProfile_gProfileInv one_pos hρ_mem] at h
    rw [totalMass_smul, div_lt_iff₀ (mul_pos hlam hM0)] at hg_lt
    rw [lambdaAlpha_def, div_lt_iff₀ hMg_pos]
    linarith

/-- **Blow-up creation (`\label{blowcreation}`)**: for any `m₀ ∈ classE v b₀` (`v > 0`) and
`α > 0`: (1) every scaled datum `λ • m₀` with `λ > λ_α(v, m₀)` blows up in finite time with
`T*(λ m₀) ≤ T*_α(λ m₀) < ∞`; (2) for every `ε > 0`, `T*_α(λ m₀) ≤ C_α(ε, m₀) / λ` and
`T*(λ m₀) ≤ C_α(ε, m₀) / λ` for all `λ ≥ λ_α(v, m₀) + ε`; (3) `T*_α(λ m₀) → 0` and
`T*(λ m₀) → 0` as `λ → +∞`. -/
theorem corollary_blowcreation {α v : ℝ} {b₀ : EuclideanSpace ℝ (Fin 2)}
    {m₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hv : 0 < v) (hm : m₀ ∈ classE v b₀) :
    (∀ lam, lambdaAlpha α v m₀ < lam →
      (pksMaximalTime α (lam • m₀) ≤ ENNReal.ofReal (tStarAlpha α (lam • m₀)) ∧
        pksMaximalTime α (lam • m₀) < ⊤) ∧
      ∀ T n, IsPKSSolution α (lam • m₀) T n →
        T < ⊤ ∧ T ≤ ENNReal.ofReal (tStarAlpha α (lam • m₀))) ∧
    (∀ ε > 0, 0 < cAlphaConst α ε m₀ ∧
      ∀ lam, lambdaAlpha α v m₀ + ε ≤ lam →
        tStarAlpha α (lam • m₀) ≤ cAlphaConst α ε m₀ / lam ∧
        pksMaximalTime α (lam • m₀) ≤ ENNReal.ofReal (cAlphaConst α ε m₀ / lam) ∧
        ∀ T n, IsPKSSolution α (lam • m₀) T n →
          T ≤ ENNReal.ofReal (cAlphaConst α ε m₀ / lam)) ∧
    (Tendsto (fun lam : ℝ ↦ tStarAlpha α (lam • m₀)) atTop (𝓝 0) ∧
      Tendsto (fun lam : ℝ ↦ pksMaximalTime α (lam • m₀)) atTop (𝓝 0)) := by
  have hM0 : 0 < totalMass m₀ := totalMass_pos_of_mem_classE hv hm
  have hv_eq : variance2D m₀ = v := (mem_classE_iff.mp hm).2.2.2.1
  have hlam0_pos : 0 < lambdaAlpha α v m₀ := lambdaAlpha_pos hv hm
  have hpart1 : ∀ lam, lambdaAlpha α v m₀ < lam →
      (pksMaximalTime α (lam • m₀) ≤ ENNReal.ofReal (tStarAlpha α (lam • m₀)) ∧
        pksMaximalTime α (lam • m₀) < ⊤) ∧
      ∀ T n, IsPKSSolution α (lam • m₀) T n →
        T < ⊤ ∧ T ≤ ENNReal.ofReal (tStarAlpha α (lam • m₀)) := by
    intro lam hlam
    have hlam_pos : 0 < lam := hlam0_pos.trans hlam
    obtain ⟨hMlam, hVlam⟩ := (lambdaAlpha_lt_iff_variance2D_lt_gammaStar hα hv hm hlam_pos).mp hlam
    have hm_lam := mem_classE_iff.mp (smul_mem_classE hlam_pos hm)
    refine ⟨pksMaximalTime_le_tStarAlpha hα hm_lam.1 hm_lam.2.2.1 hMlam hVlam, fun T n hn ↦ ?_⟩
    rcases eq_zero_or_pos T with rfl | hT
    · exact ⟨ENNReal.zero_lt_top, zero_le⟩
    · exact (pks_blowup_theorem hα hn hT hm_lam.1 hm_lam.2.2.1 hMlam hVlam).1
  have hpart2 : ∀ ε > 0, 0 < cAlphaConst α ε m₀ ∧
      ∀ lam, lambdaAlpha α v m₀ + ε ≤ lam →
        tStarAlpha α (lam • m₀) ≤ cAlphaConst α ε m₀ / lam ∧
        pksMaximalTime α (lam • m₀) ≤ ENNReal.ofReal (cAlphaConst α ε m₀ / lam) ∧
        ∀ T n, IsPKSSolution α (lam • m₀) T n →
          T ≤ ENNReal.ofReal (cAlphaConst α ε m₀ / lam) := by
    intro ε hε
    refine ⟨cAlphaConst_pos hα hv hε hm, fun lam hlam ↦ ?_⟩
    have hlam_gt : lambdaAlpha α v m₀ < lam := by linarith
    have hlam_pos : 0 < lam := hlam0_pos.trans hlam_gt
    have hVlam_eq : variance2D (lam • m₀) = v := by rw [variance2D_smul hlam_pos.ne', hv_eq]
    have hpos_eps : ∀ s ∈ Icc (0 : ℝ) v,
        0 < totalMass m₀ * gProfile 1 (√(2 * α * s)) -
          8 * π / (lambdaAlpha α (variance2D m₀) m₀ + ε) := fun s hs ↦
      denom_cAlphaConst_pos hα hv hε hm hs.2
    have hdiv_le : 8 * π / lam ≤ 8 * π / (lambdaAlpha α (variance2D m₀) m₀ + ε) := by
      rw [hv_eq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlam
    have hpos_lam : ∀ s ∈ Icc (0 : ℝ) v,
        0 < totalMass m₀ * gProfile 1 (√(2 * α * s)) - 8 * π / lam := fun s hs ↦ by
      linarith [hpos_eps s hs]
    have hcont1 : ContinuousOn
        (fun s : ℝ ↦ (lam * totalMass m₀ * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹)
        (Icc 0 v) := by
      refine continuousOn_inv_gProfile_sub fun s hs ↦ ?_
      have hmul : lam * (totalMass m₀ * gProfile 1 (√(2 * α * s)) - 8 * π / lam) =
          lam * totalMass m₀ * gProfile 1 (√(2 * α * s)) - 8 * π := by
        field_simp [hlam_pos.ne']
      rw [← hmul]
      exact mul_pos hlam_pos (hpos_lam s hs)
    have hcont2 : ContinuousOn
        (fun s : ℝ ↦ lam⁻¹ * (totalMass m₀ * gProfile 1 (√(2 * α * s)) -
          8 * π / (lambdaAlpha α (variance2D m₀) m₀ + ε))⁻¹) (Icc 0 v) :=
      (continuousOn_inv_gProfile_sub hpos_eps).const_mul lam⁻¹
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ (lam * totalMass m₀ * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹) volume 0 v :=
      hcont1.intervalIntegrable_of_Icc hv.le
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ lam⁻¹ * (totalMass m₀ * gProfile 1 (√(2 * α * s)) -
          8 * π / (lambdaAlpha α (variance2D m₀) m₀ + ε))⁻¹) volume 0 v :=
      hcont2.intervalIntegrable_of_Icc hv.le
    have ht_le : tStarAlpha α (lam • m₀) ≤ cAlphaConst α ε m₀ / lam := by
      rw [tStarAlpha_eq_integral, totalMass_smul, hVlam_eq, cAlphaConst_def, hv_eq]
      have hdiv_eq :
          2 * π * (∫ s in (0 : ℝ)..v,
            (totalMass m₀ * gProfile 1 (√(2 * α * s)) -
              8 * π / (lambdaAlpha α v m₀ + ε))⁻¹) / lam =
          2 * π * ∫ s in (0 : ℝ)..v,
            lam⁻¹ * (totalMass m₀ * gProfile 1 (√(2 * α * s)) -
              8 * π / (lambdaAlpha α v m₀ + ε))⁻¹ := by
        rw [intervalIntegral.integral_const_mul]
        ring
      rw [hdiv_eq]
      refine mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on hv.le hint1 (by simpa only [hv_eq] using hint2)
          fun s hs ↦ ?_) (by positivity)
      have hpe : 0 < totalMass m₀ * gProfile 1 (√(2 * α * s)) -
          8 * π / (lambdaAlpha α v m₀ + ε) := by
        simpa only [hv_eq] using hpos_eps s hs
      have hprod_pos :
          0 < lam * (totalMass m₀ * gProfile 1 (√(2 * α * s)) -
            8 * π / (lambdaAlpha α v m₀ + ε)) :=
        mul_pos hlam_pos hpe
      have hden_le :
          lam * (totalMass m₀ * gProfile 1 (√(2 * α * s)) -
            8 * π / (lambdaAlpha α v m₀ + ε)) ≤
            lam * totalMass m₀ * gProfile 1 (√(2 * α * s)) - 8 * π := by
        have h1 : lam * (8 * π / lam) ≤
            lam * (8 * π / (lambdaAlpha α v m₀ + ε)) :=
          mul_le_mul_of_nonneg_left (by simpa only [hv_eq] using hdiv_le) hlam_pos.le
        have h2 : lam * (8 * π / lam) = 8 * π := by field_simp [hlam_pos.ne']
        linarith
      rw [← mul_inv]
      exact inv_anti₀ hprod_pos hden_le
    obtain ⟨⟨hmax, -⟩, hsol⟩ := hpart1 lam hlam_gt
    exact ⟨ht_le, hmax.trans (ENNReal.ofReal_le_ofReal ht_le), fun T n hn ↦
      (hsol T n hn).2.trans (ENNReal.ofReal_le_ofReal ht_le)⟩
  refine ⟨hpart1, hpart2, ?_, ?_⟩
  · obtain ⟨-, hbd⟩ := hpart2 1 zero_lt_one
    have hlim_rhs : Tendsto (fun lam : ℝ ↦ cAlphaConst α 1 m₀ / lam) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' ?_ ?_ hlim_rhs
    · filter_upwards [eventually_ge_atTop (lambdaAlpha α v m₀ + 1)] with lam hlam
      have hlam_gt : lambdaAlpha α v m₀ < lam := by linarith
      have hlam_pos : 0 < lam := hlam0_pos.trans hlam_gt
      obtain ⟨hMlam, hVlam⟩ := (lambdaAlpha_lt_iff_variance2D_lt_gammaStar hα hv hm hlam_pos).mp
        hlam_gt
      exact tStarAlpha_nonneg hα hMlam (by rw [variance2D_smul hlam_pos.ne', hv_eq]; exact hv.le)
        hVlam
    · filter_upwards [eventually_ge_atTop (lambdaAlpha α v m₀ + 1)] with lam hlam
      exact (hbd lam hlam).1
  · obtain ⟨-, hbd⟩ := hpart2 1 zero_lt_one
    have hlim_real : Tendsto (fun lam : ℝ ↦ cAlphaConst α 1 m₀ / lam) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim_enn : Tendsto (fun lam : ℝ ↦ ENNReal.ofReal (cAlphaConst α 1 m₀ / lam))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hlim_real
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop (lambdaAlpha α v m₀ + 1)] with lam hlam
    exact (hbd lam hlam).2.1

/-- Scaling preserves both center of mass and variance while scaling total mass linearly. -/
theorem remark_blowcreation_subcritical_mass_preserving {v lam : ℝ}
    {b₀ : EuclideanSpace ℝ (Fin 2)} {m₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hlam : 0 < lam) (hm : m₀ ∈ classE v b₀) :
    totalMass (lam • m₀) = lam * totalMass m₀ ∧
      barycenter (lam • m₀) = b₀ ∧
      variance2D (lam • m₀) = v := by
  rw [mem_classE_iff] at hm
  exact ⟨totalMass_smul lam m₀, by rw [barycenter_smul hlam.ne', hm.2.2.2.2],
    by rw [variance2D_smul hlam.ne', hm.2.2.2.1]⟩

/-! ### Explicit blow-up criteria and comparison bounds -/

/-- **Corollary (`\label{firstcoro}`)**: if `α > 0`, `n₀ ≥ 0` has finite second moment,
`M(n₀) > 8π`, and `V₂(n₀) < γ**(α, M(n₀))`, then `V₂(n₀) < γ*(α, M(n₀))`, `T*_α(n₀) ≤ T**_c ≤ L`,
every solution blows up in finite time `T ≤ T**_c ≤ L`, and `T*(n₀) ≤ T**_c ≤ L`. -/
theorem corollary_firstcoro {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) (hM : 8 * π < totalMass n₀)
    (hV : variance2D n₀ < gammaDoubleStar α (totalMass n₀)) :
    variance2D n₀ < gammaStar α (totalMass n₀) ∧
      tStarAlpha α n₀ ≤ tStarDoubleVal α (totalMass n₀) (variance2D n₀) ∧
      tStarDoubleVal α (totalMass n₀) (variance2D n₀) ≤
        lBoundVal α (totalMass n₀) (variance2D n₀) ∧
      pksMaximalTime α n₀ ≤ ENNReal.ofReal (tStarDoubleVal α (totalMass n₀) (variance2D n₀)) ∧
      pksMaximalTime α n₀ ≤ ENNReal.ofReal (lBoundVal α (totalMass n₀) (variance2D n₀)) ∧
      pksMaximalTime α n₀ < ⊤ ∧
      ∀ T n, IsPKSSolution α n₀ T n →
        T < ⊤ ∧
          T ≤ ENNReal.ofReal (tStarDoubleVal α (totalMass n₀) (variance2D n₀)) ∧
          T ≤ ENNReal.ofReal (lBoundVal α (totalMass n₀) (variance2D n₀)) := by
  have hM0 : 0 < totalMass n₀ := lt_trans (by positivity) hM
  have hV_nn : 0 ≤ variance2D n₀ := (variance2D_pos_of_mass_gt hn₀_nn hn₀_mom hM).le
  have hV_star : variance2D n₀ < gammaStar α (totalMass n₀) :=
    hV.trans_le (gammaDoubleStar_le_gammaStar hα hM)
  have hY : √(2 * α * variance2D n₀) < log (totalMass n₀ / (8 * π)) :=
    sqrt_lt_log_of_lt_gammaDoubleStar hα hM hV
  have hpos_g : ∀ s ∈ Icc (0 : ℝ) (variance2D n₀),
      0 < totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π := fun s hs ↦
    denom_gProfile_pos hα hM (hs.2.trans_lt hV_star)
  have hpos_exp : ∀ s ∈ Icc (0 : ℝ) (variance2D n₀),
      0 < totalMass n₀ * exp (-√(2 * α * s)) - 8 * π := fun s hs ↦ by
    have hs_lt : √(2 * α * s) < log (totalMass n₀ / (8 * π)) :=
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.2 (by positivity))).trans_lt hY
    have hexp_lt : exp (√(2 * α * s)) < totalMass n₀ / (8 * π) := by
      calc exp (√(2 * α * s)) < exp (log (totalMass n₀ / (8 * π))) := exp_lt_exp.mpr hs_lt
        _ = totalMass n₀ / (8 * π) := exp_log (div_pos hM0 (by positivity))
    have h8_lt : 8 * π * exp (√(2 * α * s)) < totalMass n₀ :=
      (lt_div_iff₀' (by positivity)).mp hexp_lt
    have heq : totalMass n₀ * exp (-√(2 * α * s)) - 8 * π =
        exp (-√(2 * α * s)) * (totalMass n₀ - 8 * π * exp (√(2 * α * s))) := by
      calc totalMass n₀ * exp (-√(2 * α * s)) - 8 * π
          = totalMass n₀ * exp (-√(2 * α * s)) -
              8 * π * (exp (-√(2 * α * s)) * exp (√(2 * α * s))) := by
            rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
        _ = exp (-√(2 * α * s)) * (totalMass n₀ - 8 * π * exp (√(2 * α * s))) := by ring
    rw [heq]
    exact mul_pos (exp_pos _) (sub_pos.mpr h8_lt)
  have hcont_g : ContinuousOn
      (fun s : ℝ ↦ (totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹)
      (Icc 0 (variance2D n₀)) :=
    continuousOn_inv_gProfile_sub hpos_g
  have hcont_exp : ContinuousOn
      (fun s : ℝ ↦ (totalMass n₀ * exp (-√(2 * α * s)) - 8 * π)⁻¹)
      (Icc 0 (variance2D n₀)) := by
    refine ContinuousOn.inv₀ ?_ fun s hs ↦ (hpos_exp s hs).ne'
    exact ((continuous_const.mul (continuous_exp.comp
      (continuous_sqrt.comp (continuous_const.mul continuous_id)).neg)).sub
      continuous_const).continuousOn
  have hT_le_T2 : tStarAlpha α n₀ ≤ tStarDoubleVal α (totalMass n₀) (variance2D n₀) := by
    rw [tStarAlpha_eq_integral, tStarDoubleVal_def]
    refine mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hV_nn (hcont_g.intervalIntegrable_of_Icc hV_nn)
        (hcont_exp.intervalIntegrable_of_Icc hV_nn) fun s hs ↦ ?_) (by positivity)
    have hexp_le : exp (-√(2 * α * s)) ≤ gProfile 1 (√(2 * α * s)) :=
      exp_neg_le_gProfile_one (sqrt_nonneg _)
    exact inv_anti₀ (hpos_exp s hs)
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hexp_le hM0.le) _)
  have hT2_le_L :
      tStarDoubleVal α (totalMass n₀) (variance2D n₀) ≤
        lBoundVal α (totalMass n₀) (variance2D n₀) :=
    tStarDoubleVal_le_lBoundVal hα hM hV_nn (by simpa only [gammaDoubleStar_def] using hV)
  obtain ⟨hmax_le, hmax_top⟩ := pksMaximalTime_le_tStarAlpha hα hn₀_nn hn₀_mom hM hV_star
  refine ⟨hV_star, hT_le_T2, hT2_le_L,
    hmax_le.trans (ENNReal.ofReal_le_ofReal hT_le_T2),
    hmax_le.trans (ENNReal.ofReal_le_ofReal (hT_le_T2.trans hT2_le_L)),
    hmax_top, fun T n hn ↦ ?_⟩
  rcases eq_zero_or_pos T with rfl | hT
  · exact ⟨ENNReal.zero_lt_top, zero_le, zero_le⟩
  · obtain ⟨hT_top, hT_le⟩ := (pks_blowup_theorem hα hn hT hn₀_nn hn₀_mom hM hV_star).1
    exact ⟨hT_top, hT_le.trans (ENNReal.ofReal_le_ofReal hT_le_T2),
      hT_le.trans (ENNReal.ofReal_le_ofReal (hT_le_T2.trans hT2_le_L))⟩

/-- **Corollary (`\label{secondcoro}`)**: series expansion, dilogarithm decomposition with negative
remainder `U < 0`, logarithmic bound `K`, and both comparisons between `K` and `L` (via `Y₀` and
the sharp root `Y₁(M)`) under the hypotheses of `corollary_firstcoro`. -/
theorem corollary_secondcoro {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) (hM : 8 * π < totalMass n₀)
    (hV : variance2D n₀ < gammaDoubleStar α (totalMass n₀)) :
    (pksMaximalTime α n₀ ≤ ENNReal.ofReal (tStarDoubleVal α (totalMass n₀) (variance2D n₀)) ∧
      pksMaximalTime α n₀ < ⊤) ∧
    (HasSum
      (fun n : ℕ ↦
        (2 * π / α) * ((1 / ((n : ℝ) + 1) ^ 2) * ((8 * π) ^ n / totalMass n₀ ^ (n + 1)) *
          (1 + (((n : ℝ) + 1) * √(2 * α * variance2D n₀) - 1) *
            exp (((n : ℝ) + 1) * √(2 * α * variance2D n₀)))))
      (tStarDoubleVal α (totalMass n₀) (variance2D n₀)) ∧
      tStarDoubleVal α (totalMass n₀) (variance2D n₀) =
        (2 * π / α) * ∑' n : ℕ,
          (1 / ((n : ℝ) + 1) ^ 2) * ((8 * π) ^ n / totalMass n₀ ^ (n + 1)) *
            (1 + (((n : ℝ) + 1) * √(2 * α * variance2D n₀) - 1) *
              exp (((n : ℝ) + 1) * √(2 * α * variance2D n₀)))) ∧
    (tStarDoubleVal α (totalMass n₀) (variance2D n₀) =
        ellConst α * √(variance2D n₀) *
            log (totalMass n₀ /
              (totalMass n₀ - 8 * π * exp (√(2 * α * variance2D n₀)))) +
          uRemainderVal α (totalMass n₀) (variance2D n₀) ∧
      uRemainderVal α (totalMass n₀) (variance2D n₀) < 0) ∧
    (tStarDoubleVal α (totalMass n₀) (variance2D n₀) ≤
        kBoundVal α (totalMass n₀) (variance2D n₀) ∧
      pksMaximalTime α n₀ ≤ ENNReal.ofReal (kBoundVal α (totalMass n₀) (variance2D n₀))) ∧
    (rootY0 < √(2 * α * variance2D n₀) →
      kBoundVal α (totalMass n₀) (variance2D n₀) <
        lBoundVal α (totalMass n₀) (variance2D n₀)) ∧
    ((kBoundVal α (totalMass n₀) (variance2D n₀) ≤
          lBoundVal α (totalMass n₀) (variance2D n₀) ↔
        rootY1 (totalMass n₀) ≤ √(2 * α * variance2D n₀)) ∧
      (kBoundVal α (totalMass n₀) (variance2D n₀) =
          lBoundVal α (totalMass n₀) (variance2D n₀) ↔
        rootY1 (totalMass n₀) = √(2 * α * variance2D n₀))) := by
  have hV_pos : 0 < variance2D n₀ := variance2D_pos_of_mass_gt hn₀_nn hn₀_mom hM
  have hV_nn : 0 ≤ variance2D n₀ := hV_pos.le
  have hV' : variance2D n₀ < (1 / (2 * α)) * (log (totalMass n₀ / (8 * π))) ^ 2 := by
    simpa only [gammaDoubleStar_def] using hV
  have hfirst := corollary_firstcoro hα hn₀_nn hn₀_mom hM hV
  have hmax_T2 : pksMaximalTime α n₀ ≤
      ENNReal.ofReal (tStarDoubleVal α (totalMass n₀) (variance2D n₀)) := hfirst.2.2.2.1
  have hmax_top : pksMaximalTime α n₀ < ⊤ := hfirst.2.2.2.2.2.1
  have hT2_le_K :
      tStarDoubleVal α (totalMass n₀) (variance2D n₀) ≤
        kBoundVal α (totalMass n₀) (variance2D n₀) :=
    tStarDoubleVal_le_kBoundVal hα hM hV_nn hV'
  have hY : √(2 * α * variance2D n₀) < log (totalMass n₀ / (8 * π)) :=
    sqrt_lt_log_of_lt_gammaDoubleStar hα hM hV
  refine ⟨⟨hmax_T2, hmax_top⟩,
    ⟨hasSum_tStarDoubleVal hα hM hV_nn hV', tStarDoubleVal_eq_tsum hα hM hV_nn hV'⟩,
    ⟨tStarDoubleVal_eq_log_add_uRemainderVal hα hM hV_nn hV',
      uRemainderVal_neg hα hM hV_pos hV'⟩,
    ⟨hT2_le_K, hmax_T2.trans (ENNReal.ofReal_le_ofReal hT2_le_K)⟩,
    fun hY0 ↦ kBoundVal_lt_lBoundVal_of_rootY0_lt hα hM hY0 hY,
    ⟨kBoundVal_le_lBoundVal_iff hα hM hV_pos hV',
      kBoundVal_eq_lBoundVal_iff hα hM hV_pos hV'⟩⟩

/-- Post-corollary explicit bounds `B₁(M) < Y₂(M) < B₂(M)`, strict monotonicity, and smoothness
(`ContDiffOn ℝ ⊤`) of `M ↦ Y₂(M)` on `(8π, ∞)`. -/
theorem remark_rootY2_bounds :
    (∀ {M : ℝ}, 8 * π < M → lowerB1 M < rootY2 M ∧ rootY2 M < upperB2 M) ∧
      StrictMonoOn rootY2 (Ioi (8 * π)) ∧
      ContDiffOn ℝ ⊤ rootY2 (Ioi (8 * π)) :=
  ⟨fun hM ↦ ⟨lowerB1_lt_rootY2 hM, rootY2_lt_upperB2 hM⟩, strictMonoOn_rootY2, contDiffOn_rootY2⟩

/-- **Corollary (`\label{explicitbup}`)**: for every `ε ∈ (0, 1)`, there exists `M_ε > 8π` such
that for all `α > 0` and all nonnegative `n₀` with finite second moment, `M(n₀) > M_ε`, and
`V₂(n₀) < Γ*_ε(α, M(n₀))`, one has `V₂(n₀) < γ*(α, M(n₀))` and finite-time blow-up with the
bounds `T* ≤ T*_α(n₀)` and `T* ≤ 2π V₂(n₀) / (M g₁(√(2α V₂(n₀))) - 8π)`. -/
theorem corollary_explicitbup {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Mε > 8 * π, ∀ {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ},
      0 < α → (∀ x, 0 ≤ n₀ x) → Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) →
      Mε < totalMass n₀ →
      variance2D n₀ < gammaExplicit ε α (totalMass n₀) →
        variance2D n₀ < gammaStar α (totalMass n₀) ∧
        pksMaximalTime α n₀ ≤ ENNReal.ofReal (tStarAlpha α n₀) ∧
        pksMaximalTime α n₀ ≤
          ENNReal.ofReal (2 * π * variance2D n₀ /
            (totalMass n₀ * gProfile 1 (√(2 * α * variance2D n₀)) - 8 * π)) ∧
        pksMaximalTime α n₀ < ⊤ ∧
        ∀ T n, IsPKSSolution α n₀ T n →
          T < ⊤ ∧
            T ≤ ENNReal.ofReal (tStarAlpha α n₀) ∧
            T ≤ ENNReal.ofReal (2 * π * variance2D n₀ /
              (totalMass n₀ * gProfile 1 (√(2 * α * variance2D n₀)) - 8 * π)) := by
  obtain ⟨Mε, hMε, hle⟩ := exists_gammaExplicit_le_gammaStar hε0 hε1
  refine ⟨Mε, hMε, fun {α n₀} hα hn₀_nn hn₀_mom hM hV ↦ ?_⟩
  have hM8 : 8 * π < totalMass n₀ := hMε.trans hM
  have hV_star : variance2D n₀ < gammaStar α (totalMass n₀) := hV.trans_le (hle hα hM)
  have hratio : tStarAlpha α n₀ ≤ 2 * π * variance2D n₀ /
      (totalMass n₀ * gProfile 1 (√(2 * α * variance2D n₀)) - 8 * π) :=
    tStarAlpha_le_ratio hα hn₀_nn hn₀_mom hM8 hV_star
  obtain ⟨hmax_le, hmax_top⟩ := pksMaximalTime_le_tStarAlpha hα hn₀_nn hn₀_mom hM8 hV_star
  refine ⟨hV_star, hmax_le, hmax_le.trans (ENNReal.ofReal_le_ofReal hratio), hmax_top,
    fun T n hn ↦ ?_⟩
  rcases eq_zero_or_pos T with rfl | hT
  · exact ⟨ENNReal.zero_lt_top, zero_le, zero_le⟩
  · obtain ⟨hT_top, hT_le⟩ := (pks_blowup_theorem hα hn hT hn₀_nn hn₀_mom hM8 hV_star).1
    exact ⟨hT_top, hT_le, hT_le.trans (ENNReal.ofReal_le_ofReal hratio)⟩

end Papers.arxiv_2506_19582

end
