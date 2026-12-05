module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14713.TailAndLognormalHazard

import PaperLib.Probability.GaussianTail.MillsRatio

/-!
# κ-Lognormal Hazard Rate Asymptotics and Failure of Simple Scaling Invariance

Formalization of Sections 3.6 and 3.7 of `arXiv:2505.14713v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): the closed-form κ-lognormal hazard rate, zero
right-hand limit at `x = 0` and `0⁺` limit, Mill's-ratio asymptotics, the `κ = 1/2` trichotomy,
classical lognormal scaling invariance (`κ = 0`), impossibility of simple scaling invariance for
`κ > 0`, and small- and large-argument approximate scaling error bounds.

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  Section 3.6 (L1140–1162) and Section 3.7 (L1165–1182).

## Formalization Notes

None for the results in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_14713

/-! ### 1. κ-lognormal hazard rate and `κ = 1 / 2` trichotomy (Section 3.6) -/

/-- Closed-form hazard rate of `kappaLogNormalMeasure` on `(0, ∞)`. -/
theorem hazardRate_kappaLogNormalMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) {x : ℝ}
    (hx : 0 < x) :
    ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) x =
      kappaLogNormalHazardFormula μ σ κ x := by
  rw [ProbabilityTheory.hazardRate_eq_div_of_hasDerivAt
      (hasDerivAt_cdf_kappaLogNormalMeasure μ hσ κ hx)
      (survivalFun_kappaLogNormalMeasure_pos μ hσ κ x),
    kappaLogNormalPDFReal_eq_gaussianPDFReal μ hσ κ hx,
    survivalFun_kappaLogNormalMeasure_eq μ hσ κ hx, kappaLogNormalHazardFormula_of_pos μ σ κ hx]
  field_simp [hσ.ne', one_sub_cdf_std_ne_zero ((Real.kappaLog κ x - μ) / σ)]

/-- At `κ = 0`, `kappaLogNormalHazardFormula` equals the lognormal hazard rate on `(0, ∞)`. -/
theorem kappaLogNormalHazardFormula_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    kappaLogNormalHazardFormula μ σ 0 x =
      ProbabilityTheory.hazardRate
        (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have h := hazardRate_kappaLogNormalMeasure μ hσ 0 hx
  change ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ v 0) x = _ at h
  rw [kappaLogNormalMeasure_zero] at h; exact h.symm

/-- Right-hand hazard rate of `kappaLogNormalMeasure` vanishes at `x = 0`. -/
theorem hazardRate_kappaLogNormalMeasure_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) 0 = 0 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; let νκ := kappaLogNormalMeasure μ v κ
  change ProbabilityTheory.hazardRate νκ 0 = 0
  have hcdf0 : cdf νκ 0 = 0 := by
    rw [cdf_kappaLogNormalMeasure_eq μ hσ κ 0, kappaLogNormalCDFReal_of_nonpos _ _ _ le_rfl]
  have hsinh_le : ∀ u ≤ (0 : ℝ), Real.sinh u ≤ u := fun u hu ↦ by
    have hd (t : ℝ) : HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    have hm := monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) fun t ↦ by
      rw [(hd t).deriv, sub_nonneg]; exact Real.one_le_cosh t
    have hle := hm hu; simp only [Real.sinh_zero, sub_zero] at hle; linarith
  have hklog_nn : ∀ k ≥ (0 : ℝ), ∀ t ∈ Set.Ioc (0 : ℝ) 1, Real.kappaLog k t ≤ Real.log t := by
    intro k hk t ⟨ht0, ht1⟩
    rcases hk.eq_or_lt with rfl | hkp
    · rw [Real.kappaLog_zero_left]
    · rw [Real.kappaLog_eq_sinh_log_div hkp.ne' ht0]
      have hle := hsinh_le _ (mul_nonpos_of_nonneg_of_nonpos hk (Real.log_nonpos ht0.le ht1))
      exact (div_le_iff₀ hkp).mpr (by linarith [mul_comm k (Real.log t)])
  have hklog_le : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Real.kappaLog κ t ≤ Real.log t := fun t ht ↦ by
    rcases le_or_gt 0 κ with hκ | hκ
    · exact hklog_nn κ hκ t ht
    · rw [← Real.kappaLog_neg_param]; exact hklog_nn (-κ) (neg_pos.mpr hκ).le t ht
  have htend : Tendsto (fun t : ℝ ↦ cdf νκ t / t) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_cdf_logNormalMeasure_div_nhdsGT_zero μ hσ)
      (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          exact div_nonneg (cdf_nonneg _ _) ht.le) ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    refine div_le_div_of_nonneg_right ?_ ht.1.le
    rw [cdf_kappaLogNormalMeasure_eq μ hσ κ t, kappaLogNormalCDFReal_eq_normal_cdf μ σ κ ht.1,
      cdf_logNormalMeasure_eq_gaussian_cdf μ hσ ht.1]
    exact monotone_cdf (gaussianReal 0 1)
      (div_le_div_of_nonneg_right (sub_le_sub_right (hklog_le t ht) μ) hσ.le)
  have hderiv : HasDerivWithinAt (cdf νκ) 0 (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope,
      show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext; simp [lt_iff_le_and_ne]]
    exact htend.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [slope_def_module, sub_zero, hcdf0, smul_eq_mul, div_eq_inv_mul])
  rw [ProbabilityTheory.hazardRate_eq_div_of_hasDerivWithinAt hderiv
      (survivalFun_kappaLogNormalMeasure_pos μ hσ κ 0), zero_div]

/-- Right-hand hazard rate of `TauCeti.Probability.logNormalMeasure` vanishes at `x = 0`. -/
theorem hazardRate_logNormalMeasure_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ProbabilityTheory.hazardRate
        (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) 0 = 0 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have h := hazardRate_kappaLogNormalMeasure_zero μ hσ 0
  change ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ v 0) 0 = 0 at h
  rwa [kappaLogNormalMeasure_zero] at h

private lemma kappaLog_mul_deriv_factor_eq (μ : ℝ) {σ κ x : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hx : 0 < x) :
    ((Real.kappaLog κ x - μ) / σ) * (x ^ (κ - 1) + x ^ (-κ - 1)) / (2 * σ) =
      (x ^ (2 * κ - 1) / (4 * κ * σ ^ 2)) *
        (1 - 2 * κ * μ * x ^ (-κ) - x ^ (-4 * κ) - 2 * κ * μ * x ^ (-3 * κ)) := by
  rw [Real.kappaLog_of_ne_zero hκ.ne']
  have hr (a b : ℝ) : x ^ a * x ^ b = x ^ (a + b) := (Real.rpow_add hx a b).symm
  have h1 : x ^ κ * x ^ (κ - 1) = x ^ (2 * κ - 1) := by rw [hr]; congr 1; ring
  have h2 : x ^ κ * x ^ (-κ - 1) = x ^ (-κ) * x ^ (κ - 1) := by rw [hr, hr]; congr 1; ring
  have h3 : x ^ (-κ) * x ^ (-κ - 1) = x ^ (2 * κ - 1) * x ^ (-4 * κ) := by
    rw [hr, hr]; congr 1; ring
  have h4 : x ^ (κ - 1) = x ^ (2 * κ - 1) * x ^ (-κ) := by rw [hr]; congr 1; ring
  have h5 : x ^ (-κ - 1) = x ^ (2 * κ - 1) * x ^ (-3 * κ) := by rw [hr]; congr 1; ring
  have hsub : (((x ^ κ - x ^ (-κ)) / (2 * κ) - μ) / σ) * (x ^ (κ - 1) + x ^ (-κ - 1)) /
      (2 * σ) =
      (x ^ κ * x ^ (κ - 1) + x ^ κ * x ^ (-κ - 1) - x ^ (-κ) * x ^ (κ - 1) -
        x ^ (-κ) * x ^ (-κ - 1) - 2 * κ * μ * (x ^ (κ - 1) + x ^ (-κ - 1))) /
        (4 * κ * σ ^ 2) := by field_simp [hκ.ne', hσ.ne']; ring
  rw [hsub, h1, h2, h3, h4, h5]; ring

/-- Leading-order hazard rate asymptotic for `0 < κ` and `0 < σ`:
`hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, _⟩ κ) x / (x ^ (2 * κ - 1) / (4 * κ * σ ^ 2)) → 1`.
-/
theorem tendsto_hazardRate_kappaLogNormalMeasure_div_rpow (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) :
    Tendsto (fun x : ℝ ↦
        ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) x /
          (x ^ (2 * κ - 1) / (4 * κ * σ ^ 2))) atTop (𝓝 1) := by
  let z : ℝ → ℝ := fun x ↦ (Real.kappaLog κ x - μ) / σ
  have hz : Tendsto z atTop atTop := by
    dsimp [z]; simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-μ) (Real.tendsto_kappaLog_atTop κ)).atTop_div_const hσ
  have hpoly : Tendsto (fun x : ℝ ↦
      1 - 2 * κ * μ * x ^ (-κ) - x ^ (-4 * κ) - 2 * κ * μ * x ^ (-3 * κ)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun x : ℝ ↦ x ^ (-4 * κ)) atTop (𝓝 0) := by
      simpa [neg_mul] using tendsto_rpow_neg_atTop (by positivity : 0 < 4 * κ)
    have h3 : Tendsto (fun x : ℝ ↦ x ^ (-3 * κ)) atTop (𝓝 0) := by
      simpa [neg_mul] using tendsto_rpow_neg_atTop (by positivity : 0 < 3 * κ)
    simpa using (((tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) atTop _).sub
      ((tendsto_rpow_neg_atTop hκ).const_mul (2 * κ * μ))).sub h4).sub (h3.const_mul (2 * κ * μ))
  have hmills : Tendsto (fun x : ℝ ↦ (z x * ProbabilityTheory.millsRatio (z x))⁻¹)
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using
      (ProbabilityTheory.tendsto_mul_millsRatio_atTop.comp hz).inv₀ one_ne_zero
  have hprod := hmills.mul hpoly; rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hz.eventually_gt_atTop 0] with x hx hzx
  rw [hazardRate_kappaLogNormalMeasure μ hσ κ hx, kappaLogNormalHazardFormula_of_pos μ σ κ hx,
    ← ProbabilityTheory.gaussianQ_eq_one_sub_cdf, ProbabilityTheory.millsRatio_def,
    show (Real.kappaLog κ x - μ) / σ = z x from rfl]
  have hq : ProbabilityTheory.gaussianQ (z x) ≠ 0 := ProbabilityTheory.gaussianQ_ne_zero (z x)
  have hg : gaussianPDFReal 0 1 (z x) ≠ 0 := (gaussianPDFReal_pos 0 1 (z x) one_ne_zero).ne'
  have hpow_ne : x ^ (2 * κ - 1) / (4 * κ * σ ^ 2) ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hx _).ne' (by positivity)
  have hfac : 1 - 2 * κ * μ * x ^ (-κ) - x ^ (-4 * κ) - 2 * κ * μ * x ^ (-3 * κ) =
      (z x * (x ^ (κ - 1) + x ^ (-κ - 1)) / (2 * σ)) / (x ^ (2 * κ - 1) / (4 * κ * σ ^ 2)) :=
    (eq_div_iff hpow_ne).mpr
      (by rw [mul_comm]; exact (kappaLog_mul_deriv_factor_eq μ hσ hκ hx).symm)
  rw [hfac]
  field_simp [hzx.ne', hσ.ne', hq, hg, hpow_ne]

/-- Two-term hazard rate asymptotic for `0 < κ` and `0 < σ`:
`hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, _⟩ κ) x /
((x ^ (2 * κ - 1) - 2 * κ * μ * x ^ (κ - 1)) / (4 * κ * σ ^ 2)) → 1`. -/
theorem tendsto_hazardRate_kappaLogNormalMeasure_div_asym (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) :
    Tendsto (fun x : ℝ ↦
        ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) x /
          ((x ^ (2 * κ - 1) - 2 * κ * μ * x ^ (κ - 1)) / (4 * κ * σ ^ 2))) atTop (𝓝 1) := by
  have hden : Tendsto (fun x : ℝ ↦ 1 - 2 * κ * μ * x ^ (-κ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) atTop _).sub
      ((tendsto_rpow_neg_atTop hκ).const_mul (2 * κ * μ))
  have hdiv := (tendsto_hazardRate_kappaLogNormalMeasure_div_rpow μ hσ hκ).div hden one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h4 : x ^ (κ - 1) = x ^ (2 * κ - 1) * x ^ (-κ) := by rw [← Real.rpow_add hx]; congr 1; ring
  dsimp only [Pi.div_apply]
  rw [show (x ^ (2 * κ - 1) - 2 * κ * μ * x ^ (κ - 1)) / (4 * κ * σ ^ 2) =
    (x ^ (2 * κ - 1) / (4 * κ * σ ^ 2)) * (1 - 2 * κ * μ * x ^ (-κ)) by rw [h4]; ring, div_div]

/-- At the critical parameter `κ = 1 / 2`, the hazard rate tends to `1 / (2 * σ ^ 2)` as `x → ∞`.
-/
theorem tendsto_hazardRate_kappaLogNormalMeasure_half (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : ℝ ↦
        ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ (1 / 2)) x)
      atTop (𝓝 (1 / (2 * σ ^ 2))) := by
  have hprod := (tendsto_hazardRate_kappaLogNormalMeasure_div_rpow μ hσ
    (by norm_num : (0 : ℝ) < 1 / 2)).mul_const (1 / (2 * σ ^ 2))
  rw [one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [show x ^ (2 * (1 / 2 : ℝ) - 1) / (4 * (1 / 2) * σ ^ 2) = 1 / (2 * σ ^ 2) by
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, Real.rpow_zero]; ring,
    div_mul_cancel₀ _ (by positivity)]

/-- For `0 < κ < 1 / 2`, the hazard rate decays to `0` as `x → ∞`. -/
theorem tendsto_hazardRate_kappaLogNormalMeasure_lt_half (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1 / 2) :
    Tendsto (fun x : ℝ ↦
        ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) x)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (2 * κ - 1) / (4 * κ * σ ^ 2)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (show 0 < 1 - 2 * κ by linarith)).div_const _
  have hprod := (tendsto_hazardRate_kappaLogNormalMeasure_div_rpow μ hσ hκ0).mul hpow
  rw [one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact div_mul_cancel₀ _ (div_ne_zero (Real.rpow_pos_of_pos hx _).ne' (by positivity))

/-- For `1 / 2 < κ`, the hazard rate diverges to `+∞` as `x → ∞`. -/
theorem tendsto_hazardRate_kappaLogNormalMeasure_gt_half (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 1 / 2 < κ) :
    Tendsto (fun x : ℝ ↦
        ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) x)
      atTop atTop := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (2 * κ - 1) / (4 * κ * σ ^ 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 2 * κ - 1)).atTop_div_const (by positivity)
  have hprod := Tendsto.pos_mul_atTop zero_lt_one
    (tendsto_hazardRate_kappaLogNormalMeasure_div_rpow μ hσ (by linarith)) hpow
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact div_mul_cancel₀ _ (div_ne_zero (Real.rpow_pos_of_pos hx _).ne' (by positivity))

/-- Near-zero limit `hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, _⟩ κ) x → 0` as `x → 0⁺`. -/
theorem tendsto_hazardRate_kappaLogNormalMeasure_nhdsGT_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (κ : ℝ) :
    Tendsto (fun x : ℝ ↦
        ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) x)
      (𝓝[>] 0) (𝓝 0) := by
  suffices hpos : ∀ κ' > (0 : ℝ),
      Tendsto (fun x : ℝ ↦
          ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ') x)
        (𝓝[>] 0) (𝓝 0) by
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    rcases lt_trichotomy κ 0 with hκ | rfl | hκ
    · have h := hpos (-κ) (neg_pos.mpr hκ)
      change Tendsto (fun x ↦ ProbabilityTheory.hazardRate (kappaLogNormalMeasure μ v (-κ)) x)
        (𝓝[>] 0) (𝓝 0) at h; rwa [kappaLogNormalMeasure_neg_param] at h
    · have h := tendsto_hazardRate_logNormalMeasure_nhdsGT_zero μ hσ
      change Tendsto (fun x ↦
          ProbabilityTheory.hazardRate (TauCeti.Probability.logNormalMeasure μ v) x)
        (𝓝[>] 0) (𝓝 0) at h; rwa [← kappaLogNormalMeasure_zero] at h
    · exact hpos κ hκ
  intro κ' hκ'
  have hden : Tendsto (fun x : ℝ ↦ 1 - cdf (gaussianReal 0 1) ((Real.kappaLog κ' x - μ) / σ))
      (𝓝[>] 0) (𝓝 1) :=
    tendsto_one_sub_cdf_gaussian_atBot (by
      simpa [sub_eq_add_neg] using (tendsto_atBot_add_const_right (𝓝[>] 0) (-μ)
        (Real.tendsto_kappaLog_nhdsGT_zero κ')).atBot_div_const hσ)
  have hnum : Tendsto (fun x : ℝ ↦ kappaLogNormalPDFReal μ σ κ' x) (𝓝[>] 0) (𝓝 0) := by
    let w : ℝ → ℝ := fun x ↦ x ^ (-2 * κ')
    have hw_top : Tendsto w (𝓝[>] 0) atTop := by
      have hev' : w =ᶠ[𝓝[>] 0] fun x ↦ Real.exp ((-2 * κ') * Real.log x) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        dsimp [w]; rw [Real.rpow_def_of_pos hx, mul_comm]
      exact Tendsto.congr' hev'.symm (Real.tendsto_exp_atTop.comp
        (Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (by linarith)))
    set c : ℝ := 1 / (32 * κ' ^ 2 * σ ^ 2)
    have hupper : Tendsto (fun x : ℝ ↦
        (1 / (√(2 * Real.pi) * σ)) * (w x ^ ((κ' + 1) / (2 * κ')) * Real.exp (-c * w x)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((κ' + 1) / (2 * κ')) c
        (by positivity)).comp hw_top).const_mul (1 / (√(2 * Real.pi) * σ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun x ↦ kappaLogNormalPDFReal_nonneg μ hσ.le κ' x) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      hw_top.eventually_ge_atTop ((2 * (1 + 2 * κ' * |μ|)) ^ 2)] with x ⟨hx0, hx1⟩ hw_ge
    rw [kappaLogNormalPDFReal_of_pos μ σ κ' hx0]
    have hsum : x ^ (κ' - 1) + x ^ (-κ' - 1) ≤ 2 * x ^ (-κ' - 1) := by
      linarith [Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by linarith : -κ' - 1 ≤ κ' - 1)]
    have hwx_eq : w x = (x ^ (-κ')) ^ 2 := by
      dsimp [w]; rw [show (-2 * κ' : ℝ) = (-κ') * (2 : ℕ) by push_cast; ring,
        Real.rpow_mul hx0.le, Real.rpow_natCast]
    rw [hwx_eq] at hw_ge
    have hu_ge : 2 * (1 + 2 * κ' * |μ|) ≤ x ^ (-κ') :=
      (sq_le_sq₀ (by positivity) (Real.rpow_pos_of_pos hx0 (-κ')).le).mp hw_ge
    have hpow_eq : x ^ (-κ' - 1) = w x ^ ((κ' + 1) / (2 * κ')) := by
      dsimp [w]; rw [← Real.rpow_mul hx0.le]; congr 1; field_simp [hκ'.ne']; ring
    have hk_le : Real.kappaLog κ' x - μ ≤ -(x ^ (-κ') / (4 * κ')) := by
      rw [Real.kappaLog_of_ne_zero hκ'.ne']
      have hxk : x ^ κ' ≤ 1 := Real.rpow_le_one hx0.le hx1.le hκ'.le
      have h1 : (x ^ κ' - x ^ (-κ')) / (2 * κ') - μ ≤
          (1 - x ^ (-κ') - 2 * κ' * μ) / (2 * κ') := by field_simp [hκ'.ne']; linarith
      have hmu : -(2 * κ' * μ) ≤ 2 * κ' * |μ| := by
        simpa [mul_neg] using mul_le_mul_of_nonneg_left (neg_le_abs μ) (by positivity : 0 ≤ 2 * κ')
      have h2 : (1 - x ^ (-κ') - 2 * κ' * μ) / (2 * κ') ≤ -(x ^ (-κ')) / 2 / (2 * κ') :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [show -(x ^ (-κ')) / 2 / (2 * κ') = -(x ^ (-κ') / (4 * κ')) by ring]
    have hexp_le : Real.exp (-((Real.kappaLog κ' x - μ) ^ 2) / (2 * σ ^ 2)) ≤
        Real.exp (-c * w x) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq_ge : (x ^ (-κ') / (4 * κ')) ^ 2 ≤ (Real.kappaLog κ' x - μ) ^ 2 := by
        have : x ^ (-κ') / (4 * κ') ≤ -(Real.kappaLog κ' x - μ) := by linarith
        nlinarith [div_nonneg (Real.rpow_pos_of_pos hx0 (-κ')).le (by positivity : 0 ≤ 4 * κ')]
      have hceq : c * w x = (x ^ (-κ') / (4 * κ')) ^ 2 / (2 * σ ^ 2) := by
        rw [hwx_eq]; dsimp [c]; ring
      rw [neg_mul, hceq, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hsq_ge (by positivity))
    rw [hpow_eq]
    calc (1 / (2 * √(2 * Real.pi) * σ)) *
          Real.exp (-((Real.kappaLog κ' x - μ) ^ 2) / (2 * σ ^ 2)) *
          (x ^ (κ' - 1) + w x ^ ((κ' + 1) / (2 * κ')))
        ≤ (1 / (2 * √(2 * Real.pi) * σ)) * Real.exp (-c * w x) *
            (2 * w x ^ ((κ' + 1) / (2 * κ'))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (hpow_eq ▸ hsum)
            (by positivity) (by positivity)
      _ = (1 / (√(2 * Real.pi) * σ)) * (w x ^ ((κ' + 1) / (2 * κ')) * Real.exp (-c * w x)) := by
          ring
  have hev_hr : (fun x : ℝ ↦ ProbabilityTheory.hazardRate
        (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ') x) =ᶠ[𝓝[>] 0]
      fun x ↦ kappaLogNormalPDFReal μ σ κ' x /
        (1 - cdf (gaussianReal 0 1) ((Real.kappaLog κ' x - μ) / σ)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [hazardRate_kappaLogNormalMeasure μ hσ κ' hx, kappaLogNormalHazardFormula_of_pos μ σ κ' hx,
      kappaLogNormalPDFReal_eq_gaussianPDFReal μ hσ κ' hx]
    field_simp [hσ.ne', one_sub_cdf_std_ne_zero ((Real.kappaLog κ' x - μ) / σ)]
  have hdiv := hnum.div hden one_ne_zero
  rw [zero_div] at hdiv; exact hdiv.congr' hev_hr.symm

/-! ### 2. Failure of simple scaling invariance (Section 3.7) -/

/-- Exact scaling invariance of the classical lognormal distribution (`κ = 0`, `λ > 0`). -/
theorem map_mul_logNormalMeasure (μ : ℝ) (v : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    (TauCeti.Probability.logNormalMeasure μ v).map (fun x ↦ lam * x) =
      TauCeti.Probability.logNormalMeasure (μ + Real.log lam) v := by
  rw [TauCeti.Probability.logNormalMeasure_map_exp, TauCeti.Probability.logNormalMeasure_map_exp,
    Measure.map_map (measurable_const_mul lam) Real.measurable_exp]
  have hcomp : (fun x : ℝ ↦ lam * x) ∘ Real.exp = Real.exp ∘ fun y : ℝ ↦ y + Real.log lam := by
    ext y; simp only [Function.comp_def, Real.exp_add, Real.exp_log hlam, mul_comm]
  rw [hcomp, ← Measure.map_map Real.measurable_exp (by fun_prop), gaussianReal_map_add_const]

private lemma eq_one_of_affine_kappaLog_mul {κ lam μ₀ σ₀ μ₁ σ₁ : ℝ} (hκ : 0 < κ)
    (hlam : 0 < lam) (hσ₀ : σ₀ ≠ 0)
    (haff : ∀ y : ℝ,
      (Real.kappaLog κ (lam * Real.kappaExp κ y) - μ₀) / σ₀ = (y - μ₁) / σ₁) :
    lam = 1 := by
  let f : ℝ → ℝ := fun y ↦ Real.kappaLog κ (lam * Real.kappaExp κ y)
  have hlin : f 1 + f (-1) = 2 * f 0 := by
    have heq : (f 1 - μ₀) / σ₀ + (f (-1) - μ₀) / σ₀ = 2 * ((f 0 - μ₀) / σ₀) := by
      rw [haff 1, haff (-1), haff 0]; ring
    field_simp [hσ₀] at heq; linarith
  have hf_eval (y : ℝ) : f y = Real.kappaLog κ lam * √(1 + κ ^ 2 * y ^ 2) +
      y * √(1 + κ ^ 2 * Real.kappaLog κ lam ^ 2) := by
    dsimp [f]; rw [Real.kappaLog_mul κ hlam (Real.kappaExp_pos κ y), Real.kappaLog_kappaExp]
  have h0_eq : f 0 = Real.kappaLog κ lam := by simp [hf_eval]
  have h1_eq : f 1 = Real.kappaLog κ lam * √(1 + κ ^ 2) +
      √(1 + κ ^ 2 * Real.kappaLog κ lam ^ 2) := by simp [hf_eval]
  have hm1_eq : f (-1) = Real.kappaLog κ lam * √(1 + κ ^ 2) -
      √(1 + κ ^ 2 * Real.kappaLog κ lam ^ 2) := by simp [hf_eval]; ring
  rw [h0_eq, h1_eq, hm1_eq] at hlin
  have hsqrt_ne : √(1 + κ ^ 2) - 1 ≠ 0 := by
    linarith [Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hκ] : 1 ^ 2 < 1 + κ ^ 2)]
  have hk0 : Real.kappaLog κ lam = 0 := by
    rcases mul_eq_zero.mp (by linarith : 2 * Real.kappaLog κ lam * (√(1 + κ ^ 2) - 1) = 0)
      with h2k | hsub
    · linarith
    · exact (hsqrt_ne hsub).elim
  simpa [Real.kappaExp_zero_right] using ((Real.kappaLog_eq_iff κ hlam 0).mp hk0).symm

/-- Impossibility of simple scaling invariance for `κ > 0`: scaling a nondegenerate `κ`-lognormal
distribution (`v ≠ 0`) by `λ > 0`, `λ ≠ 1` never yields a `κ`-lognormal distribution. -/
theorem map_mul_kappaLogNormalMeasure_ne (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {κ lam : ℝ} (hκ : 0 < κ)
    (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1) (μ' : ℝ) (v' : ℝ≥0) :
    (kappaLogNormalMeasure μ v κ).map (fun x ↦ lam * x) ≠ kappaLogNormalMeasure μ' v' κ := by
  intro heq
  have hmap := congrArg (fun ν : Measure ℝ ↦ ν.map (Real.kappaLog κ)) heq
  rw [map_kappaLog_kappaLogNormalMeasure, kappaLogNormalMeasure_def,
    Measure.map_map (measurable_const_mul lam) (Real.measurable_kappaExp κ),
    Measure.map_map (Real.measurable_kappaLog κ)
      ((measurable_const_mul lam).comp (Real.measurable_kappaExp κ))] at hmap
  let f : ℝ → ℝ := fun y ↦ Real.kappaLog κ (lam * Real.kappaExp κ y)
  change (gaussianReal μ v).map f = gaussianReal μ' v' at hmap
  have hf_mono : StrictMono f := fun y₁ y₂ hy ↦
    Real.strictMonoOn_kappaLog κ (mul_pos hlam_pos (Real.kappaExp_pos κ y₁))
      (mul_pos hlam_pos (Real.kappaExp_pos κ y₂))
      (mul_lt_mul_of_pos_left (Real.strictMono_kappaExp κ hy) hlam_pos)
  have hf_meas : Measurable f := (Real.measurable_kappaLog κ).comp
    ((measurable_const_mul lam).comp (Real.measurable_kappaExp κ))
  have hcdf (y : ℝ) : cdf (gaussianReal μ' v') (f y) = cdf (gaussianReal μ v) y := by
    have hpre : f ⁻¹' Set.Iic (f y) = Set.Iic y := by ext z; simp [hf_mono.le_iff_le]
    rw [← hmap, cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply hf_meas measurableSet_Iic, hpre]
  have hv' : v' ≠ 0 := by
    intro h0; have h12 := hcdf μ
    rw [h0, TauCeti.Probability.cdf_gaussianReal_zero,
      TauCeti.Probability.cdf_gaussianReal_self μ hv] at h12
    split_ifs at h12 <;> norm_num at h12
  have haff (y : ℝ) : (f y - μ') / √(2 * (v' : ℝ)) = (y - μ) / √(2 * (v : ℝ)) := by
    have h := hcdf y
    rw [TauCeti.Probability.cdf_gaussianReal_eq μ' hv',
      TauCeti.Probability.cdf_gaussianReal_eq μ hv] at h
    exact TauCeti.Real.strictMono_erf.injective (by linarith)
  exact hlam_ne (eq_one_of_affine_kappaLog_mul hκ hlam_pos (by positivity) haff)

/-- Non-existence of `x`-independent scaling parameters `(μ', σ')` satisfying the affine
standardized transform `(ln_κ(λ x) - μ) / σ = (ln_κ(x) - μ') / σ'` for `κ > 0`, `λ > 0`, `λ ≠ 1`.
-/
theorem not_exists_affine_kappaLog_mul {κ lam : ℝ} (hκ : 0 < κ) (hlam_pos : 0 < lam)
    (hlam_ne : lam ≠ 1) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ ∃ μ' σ' : ℝ, ∀ x : ℝ, 0 < x →
      (Real.kappaLog κ (lam * x) - μ) / σ = (Real.kappaLog κ x - μ') / σ' := by
  rintro ⟨μ', σ', haff⟩
  exact hlam_ne (eq_one_of_affine_kappaLog_mul hκ hlam_pos hσ fun y ↦ by
    simpa [Real.kappaLog_kappaExp] using haff (Real.kappaExp κ y) (Real.kappaExp_pos κ y))

/-- Equivalence for the small-argument scaling regime `κ * |ln_κ x| < 1`. -/
theorem mul_abs_kappaLog_lt_one_iff {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    κ * |Real.kappaLog κ x| < 1 ↔
      Real.kappaExp κ (-1 / κ) < x ∧ x < Real.kappaExp κ (1 / κ) := by
  have h1 : κ * |Real.kappaLog κ x| < 1 ↔
      -1 / κ < Real.kappaLog κ x ∧ Real.kappaLog κ x < 1 / κ := by
    rw [← lt_div_iff₀' hκ, abs_lt, neg_div]
  rw [h1, ← (Real.strictMono_kappaExp κ).lt_iff_lt (a := -1 / κ) (b := Real.kappaLog κ x),
    ← (Real.strictMono_kappaExp κ).lt_iff_lt (a := Real.kappaLog κ x) (b := 1 / κ),
    Real.kappaExp_kappaLog κ hx]

/-- Equivalence for the large-argument scaling regime `1 < κ * |ln_κ x|`. -/
theorem one_lt_mul_abs_kappaLog_iff {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    1 < κ * |Real.kappaLog κ x| ↔
      x < Real.kappaExp κ (-1 / κ) ∨ Real.kappaExp κ (1 / κ) < x := by
  have h1 : 1 < κ * |Real.kappaLog κ x| ↔
      Real.kappaLog κ x < -1 / κ ∨ 1 / κ < Real.kappaLog κ x := by
    rw [← div_lt_iff₀' hκ, lt_abs, or_comm, lt_neg, neg_div]
  rw [h1, ← (Real.strictMono_kappaExp κ).lt_iff_lt (a := Real.kappaLog κ x) (b := -1 / κ),
    ← (Real.strictMono_kappaExp κ).lt_iff_lt (a := 1 / κ) (b := Real.kappaLog κ x),
    Real.kappaExp_kappaLog κ hx]

/-- Small-argument asymptotic scaling error bound for `Real.kappaLog κ (λ * Real.kappaExp κ y)`.
-/
theorem abs_kappaLog_mul_kappaExp_sub_small (κ : ℝ) {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    |Real.kappaLog κ (lam * Real.kappaExp κ y) -
        (Real.kappaLog κ lam + √(1 + κ ^ 2 * Real.kappaLog κ lam ^ 2) * y)| ≤
      |Real.kappaLog κ lam| * (κ * y) ^ 2 / 2 := by
  rw [Real.kappaLog_mul κ hlam (Real.kappaExp_pos κ y), Real.kappaLog_kappaExp]
  set L := Real.kappaLog κ lam
  rw [show L * √(1 + κ ^ 2 * y ^ 2) + y * √(1 + κ ^ 2 * L ^ 2) -
      (L + √(1 + κ ^ 2 * L ^ 2) * y) = L * (√(1 + κ ^ 2 * y ^ 2) - 1) by ring, abs_mul]
  have hge1 : 1 ≤ √(1 + κ ^ 2 * y ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (κ * y)])
  have hid : √(1 + κ ^ 2 * y ^ 2) - 1 = (κ * y) ^ 2 / (√(1 + κ ^ 2 * y ^ 2) + 1) := by
    rw [eq_div_iff (by linarith)]
    have hsq : √(1 + κ ^ 2 * y ^ 2) ^ 2 = 1 + κ ^ 2 * y ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [show κ ^ 2 * y ^ 2 = (κ * y) ^ 2 by ring]
  have hbound : |√(1 + κ ^ 2 * y ^ 2) - 1| ≤ (κ * y) ^ 2 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hge1), hid]
    exact div_le_div_of_nonneg_left (sq_nonneg _) two_pos (by linarith)
  refine (mul_le_mul_of_nonneg_left hbound (abs_nonneg L)).trans_eq (by ring)

/-- Large-argument asymptotic scaling error bound for `Real.kappaLog κ (λ * Real.kappaExp κ y)`.
-/
theorem abs_kappaLog_mul_kappaExp_sub_large {κ : ℝ} (hκ : 0 < κ) {lam : ℝ} (hlam : 0 < lam)
    {y : ℝ} (hy : 0 < y) :
    |Real.kappaLog κ (lam * Real.kappaExp κ y) -
        (√(1 + κ ^ 2 * Real.kappaLog κ lam ^ 2) + κ * Real.kappaLog κ lam) * y| ≤
      |Real.kappaLog κ lam| / (2 * κ * y) := by
  rw [Real.kappaLog_mul κ hlam (Real.kappaExp_pos κ y), Real.kappaLog_kappaExp]
  set L := Real.kappaLog κ lam
  rw [show L * √(1 + κ ^ 2 * y ^ 2) + y * √(1 + κ ^ 2 * L ^ 2) -
      (√(1 + κ ^ 2 * L ^ 2) + κ * L) * y = L * (√(1 + κ ^ 2 * y ^ 2) - κ * y) by ring, abs_mul]
  have hge : κ * y ≤ √(1 + κ ^ 2 * y ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [show (κ * y) ^ 2 = κ ^ 2 * y ^ 2 by ring])
  have hpos : 0 < √(1 + κ ^ 2 * y ^ 2) + κ * y := by linarith [mul_pos hκ hy]
  have hid : √(1 + κ ^ 2 * y ^ 2) - κ * y = 1 / (√(1 + κ ^ 2 * y ^ 2) + κ * y) := by
    rw [eq_div_iff hpos.ne']
    have hsq : √(1 + κ ^ 2 * y ^ 2) ^ 2 = 1 + κ ^ 2 * y ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [show (κ * y) ^ 2 = κ ^ 2 * y ^ 2 by ring]
  have hbound : |√(1 + κ ^ 2 * y ^ 2) - κ * y| ≤ 1 / (2 * κ * y) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hge), hid]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  refine (mul_le_mul_of_nonneg_left hbound (abs_nonneg L)).trans_eq (by ring)

end Papers.arxiv_2505_14713
