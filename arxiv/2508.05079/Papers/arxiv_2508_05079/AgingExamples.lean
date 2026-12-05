module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabrina Mulinacci, Massimo Ricci, "Kaminsky
   Type Functional Equations and Bivariate Residual Lifetimes Distributions", arXiv:2508.05079,
   https://arxiv.org/abs/2508.05079. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_05079.AgingAndGenerators

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Parametric Survival Families and Time Distortions (Example 4.1)

This module formalizes Example 4.1 (`\label{Many_distortions}`, lines 409–421) of Mulinacci and
Ricci (2025), *Kaminsky Type Functional Equations and Bivariate Residual Lifetimes Distributions*
(`arXiv:2508.05079`), proved under standard Lean axioms:

* **Weibull family**: `weibullSurvival`, `isStrictPositiveSurvival_weibull`,
  `weibull_gen_and_distortion`, and `weibull_aging_cases` (`IFR` for `α > 1`, `DFR` for
  `0 < α < 1`).
* **Gompertz family**: `gompertzSurvival`, `isStrictPositiveSurvival_gompertz`, and
  `gompertz_gen_distortion_and_ifr` (`IFR` for `ξ, μ > 0`).
* **Pareto family**: `paretoSurvival`, `isStrictPositiveSurvival_pareto`, and
  `pareto_gen_distortion_and_dfr` (`DFR` for `a, μ > 0`).
* **Logistic-exponential family**: `logisticExpSurvival`,
  `isStrictPositiveSurvival_logisticExp`, `logisticExp_gen_and_distortion`, and
  `logisticExp_aging_cases` (`IFR` for `0 < θ < 1`, `DFR` for `θ > 1`).
* **Logarithmic family**: `logarithmicSurvival`, `isStrictPositiveSurvival_logarithmic`,
  `logarithmic_gen_and_distortion`, and `logarithmic_aging_cases` (`IFR` for `θ > 0`, `DFR` for
  `-1 < θ < 0`).
* **Arctan family**: `arctanSurvival`, `isStrictPositiveSurvival_arctan`, and
  `arctan_gen_distortion_and_ifr` (`IFR` for `a > 0`).
-/

public section

noncomputable section

open Filter Function Set Topology

namespace Papers.arxiv_2508_05079

private lemma quad_le_of_convexOn_Ici {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {x y c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hc : 0 ≤ c) :
    f y + f (x + c) ≤ f x + f (y + c) := by
  rcases hxy.eq_or_lt with rfl | hxy'
  · linarith
  rcases hc.eq_or_lt with rfl | hc'
  · simp [add_comm]
  have hden : 0 < y + c - x := by linarith
  let lam : ℝ := (y - x) / (y + c - x)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
  have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
  have hy_eq : (1 - lam) * x + lam * (y + c) = y := by dsimp [lam]; field_simp; ring
  have hxc_eq : (1 - lam) * (y + c) + lam * x = x + c := by dsimp [lam]; field_simp; ring
  have h1 := hf.2 (x := x) (y := y + c) (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by linarith))
    hlam1 hlam0 (by ring)
  have h2 := hf.2 (x := y + c) (y := x) (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr hx)
    hlam1 hlam0 (by ring)
  simp only [smul_eq_mul] at h1 h2; rw [hy_eq] at h1; rw [hxc_eq] at h2; linarith

private lemma strictMonoOn_div_of_ratio_deriv {f f' g g' : ℝ → ℝ} {R : ℝ}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfc : ContinuousOn f (Set.Icc 0 R)) (hff' : ∀ x ∈ Set.Ioo 0 R, HasDerivAt f (f' x) x)
    (hgc : ContinuousOn g (Set.Icc 0 R)) (hgg' : ∀ x ∈ Set.Ioo 0 R, HasDerivAt g (g' x) x)
    (hg_pos : ∀ x ∈ Set.Ioc 0 R, 0 < g x) (hg'_pos : ∀ x ∈ Set.Ioo 0 R, 0 < g' x)
    (hratio : StrictMonoOn (fun x ↦ f' x / g' x) (Set.Ioo 0 R)) :
    StrictMonoOn (fun x ↦ f x / g x) (Set.Ioc 0 R) := by
  intro r₁ hr₁ r₂ hr₂ hr
  obtain ⟨c₁, hc₁, h1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hr₁.1
    (hfc.mono (Set.Icc_subset_Icc_right hr₁.2))
    (fun x hx ↦ hff' x ⟨hx.1, hx.2.trans_le hr₁.2⟩) g g'
    (hgc.mono (Set.Icc_subset_Icc_right hr₁.2))
    (fun x hx ↦ hgg' x ⟨hx.1, hx.2.trans_le hr₁.2⟩)
  obtain ⟨c₂, hc₂, h2⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hr
    (hfc.mono (Set.Icc_subset_Icc hr₁.1.le hr₂.2))
    (fun x hx ↦ hff' x ⟨hr₁.1.trans hx.1, hx.2.trans_le hr₂.2⟩) g g'
    (hgc.mono (Set.Icc_subset_Icc hr₁.1.le hr₂.2))
    (fun x hx ↦ hgg' x ⟨hr₁.1.trans hx.1, hx.2.trans_le hr₂.2⟩)
  rw [hf0, hg0, sub_zero, sub_zero] at h1
  have hc₁R : c₁ ∈ Set.Ioo 0 R := ⟨hc₁.1, hc₁.2.trans_le hr₁.2⟩
  have hc₂R : c₂ ∈ Set.Ioo 0 R := ⟨hr₁.1.trans hc₂.1, hc₂.2.trans_le hr₂.2⟩
  obtain ⟨d, hd, hdg⟩ := exists_hasDerivAt_eq_slope g g' hr
    (hgc.mono (Set.Icc_subset_Icc hr₁.1.le hr₂.2))
    (fun x hx ↦ hgg' x ⟨hr₁.1.trans hx.1, hx.2.trans_le hr₂.2⟩)
  have hg12 : 0 < g r₂ - g r₁ := by
    have := (div_eq_iff (sub_ne_zero.mpr hr.ne')).mp hdg.symm
    exact this ▸ mul_pos (hg'_pos d ⟨hr₁.1.trans hd.1, hd.2.trans_le hr₂.2⟩) (sub_pos.mpr hr)
  have hq1 : f r₁ / g r₁ = f' c₁ / g' c₁ := by
    rw [div_eq_div_iff (hg_pos r₁ hr₁).ne' (hg'_pos c₁ hc₁R).ne']; linarith
  have hq2 : (f r₂ - f r₁) / (g r₂ - g r₁) = f' c₂ / g' c₂ := by
    rw [div_eq_div_iff hg12.ne' (hg'_pos c₂ hc₂R).ne']; linarith
  have hlt := hratio hc₁R hc₂R (hc₁.2.trans hc₂.1)
  dsimp only at hlt
  rw [← hq1, ← hq2, div_lt_div_iff₀ (hg_pos r₁ hr₁) hg12] at hlt
  rw [div_lt_div_iff₀ (hg_pos r₁ hr₁) (hg_pos r₂ hr₂)]
  nlinarith

/-- **Example 4.1 (1)**: Weibull survival function `\bar H(x) = exp(-(a x)^α)`. -/
def weibullSurvival (a α x : ℝ) : ℝ :=
  Real.exp (-((a * x) ^ α))

/-- `weibullSurvival a α` satisfies `IsStrictPositiveSurvival` for `a, α > 0`. -/
theorem isStrictPositiveSurvival_weibull {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    IsStrictPositiveSurvival (weibullSurvival a α) where
  continuousOn := Real.continuous_exp.comp_continuousOn
    ((continuous_const.mul continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr hα.le).neg
  zero_eq := by simp [weibullSurvival, Real.zero_rpow hα.ne']
  strictAntiOn := fun x hx y _ hxy ↦ by
    simp only [weibullSurvival, Real.exp_lt_exp, neg_lt_neg_iff]
    exact Real.rpow_lt_rpow (mul_nonneg ha.le hx) (mul_lt_mul_of_pos_left hxy ha) hα
  tendsto_atTop := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hα).comp (tendsto_id.const_mul_atTop ha)))

/-- **Example 4.1 (1)**: Closed-form generator `h(u) = exp(-(-a log u)^α)` and distortion
`d_t(u) = exp((a t)^α - ((-log u)^{1/α} + a t)^α)` for the Weibull distribution (`a, α > 0`). -/
theorem weibull_gen_and_distortion {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    let h := survivalOrderIso (weibullSurvival a α) (isStrictPositiveSurvival_weibull ha hα)
    (∀ {u : unitInterval}, 0 < u →
      (h u : ℝ) = Real.exp (-((-a * Real.log (u : ℝ)) ^ α))) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ {u : unitInterval}, 0 < u →
      (distortionOfGen h t u : ℝ) =
        Real.exp ((a * t) ^ α - ((-Real.log (u : ℝ)) ^ (1 / α) + a * t) ^ α)) := by
  intro h
  refine ⟨fun {u} hu ↦ ?_, fun {t} ht {u} hu ↦ ?_⟩
  · rw [coe_survivalOrderIso_of_pos _ _ hu]; simp only [weibullSurvival]; congr 3; ring
  · rw [coe_distortionOfGen_survivalOrderIso _ _ ht u, ite_eq_left hu]
    set x := survivalInv (weibullSurvival a α) (isStrictPositiveSurvival_weibull ha hα) u
    have hlog : -Real.log (u : ℝ) = (a * x) ^ α := by
      rw [← apply_survivalInv (weibullSurvival a α) _ hu, weibullSurvival, Real.log_exp, neg_neg]
    have hax : (-Real.log (u : ℝ)) ^ (1 / α) = a * x := by
      rw [hlog, ← Real.rpow_mul (mul_nonneg ha.le (survivalInv_nonneg _ _ u)),
        mul_one_div_cancel hα.ne', Real.rpow_one]
    rw [hax]
    simp only [weibullSurvival, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    rw [mul_add, add_comm (a * t) (a * x)]
    ring

/-- **Example 4.1 (1)**: Weibull is IFR (`d_t` decreasing in `t`) when `α > 1` and DFR
(`d_t` increasing in `t`) when `0 < α < 1`. -/
theorem weibull_aging_cases {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    (1 < α → SurvivalIFR (weibullSurvival a α)) ∧
    (α < 1 → SurvivalDFR (weibullSurvival a α)) := by
  let hS := isStrictPositiveSurvival_weibull ha hα
  refine ⟨fun hα1 ↦ (survivalIFR_iff_distortion_antitone hS).mpr fun {s t} hs hst u ↦ ?_,
    fun hα1 ↦ (survivalDFR_iff_distortion_monotone hS).mpr fun {s t} hs hst u ↦ ?_⟩
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rw [← Subtype.coe_le_coe, (weibull_gen_and_distortion ha hα).2 (hs.trans hst) hu,
        (weibull_gen_and_distortion ha hα).2 hs hu, Real.exp_le_exp]
      have hquad := quad_le_of_convexOn_Ici (convexOn_rpow hα1.le)
        (mul_nonneg ha.le hs) (mul_le_mul_of_nonneg_left hst ha.le)
        (Real.rpow_nonneg (Left.nonneg_neg_iff.mpr (Real.log_nonpos u.2.1 u.2.2)) (1 / α))
      simp only [add_comm (a * s), add_comm (a * t)] at hquad
      linarith
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rw [← Subtype.coe_le_coe, (weibull_gen_and_distortion ha hα).2 hs hu,
        (weibull_gen_and_distortion ha hα).2 (hs.trans hst) hu, Real.exp_le_exp]
      have hquad := quad_le_of_convexOn_Ici (Real.concaveOn_rpow hα.le hα1.le).neg
        (mul_nonneg ha.le hs) (mul_le_mul_of_nonneg_left hst ha.le)
        (Real.rpow_nonneg (Left.nonneg_neg_iff.mpr (Real.log_nonpos u.2.1 u.2.2)) (1 / α))
      simp only [Pi.neg_apply, add_comm (a * s), add_comm (a * t)] at hquad
      linarith

/-- **Example 4.1 (2)**: Gompertz survival function `\bar H(x) = exp(-ξ (e^{μ x} - 1))`. -/
def gompertzSurvival (ξ μ x : ℝ) : ℝ :=
  Real.exp (-ξ * (Real.exp (μ * x) - 1))

/-- `gompertzSurvival ξ μ` satisfies `IsStrictPositiveSurvival` for `ξ, μ > 0`. -/
theorem isStrictPositiveSurvival_gompertz {ξ μ : ℝ} (hξ : 0 < ξ) (hμ : 0 < μ) :
    IsStrictPositiveSurvival (gompertzSurvival ξ μ) where
  continuousOn := by unfold gompertzSurvival; fun_prop
  zero_eq := by simp [gompertzSurvival]
  strictAntiOn := fun x _ y _ hxy ↦ by
    simp only [gompertzSurvival, Real.exp_lt_exp]
    have h1 := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hμ)
    nlinarith
  tendsto_atTop := Real.tendsto_exp_atBot.comp <| by
    have h1 := tendsto_atTop_add_const_right atTop (-1)
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hμ))
    simpa [Function.comp_def, neg_mul, sub_eq_add_neg] using
      tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hξ)

/-- **Example 4.1 (2)**: Closed-form generator `h(u) = exp(-ξ (u^{-μ} - 1))`, distortion
`d_t(u) = u^{e^{μ t}}`, and IFR property for the Gompertz distribution (`ξ, μ > 0`). -/
theorem gompertz_gen_distortion_and_ifr {ξ μ : ℝ} (hξ : 0 < ξ) (hμ : 0 < μ) :
    let h := survivalOrderIso (gompertzSurvival ξ μ) (isStrictPositiveSurvival_gompertz hξ hμ)
    (∀ {u : unitInterval}, 0 < u →
      (h u : ℝ) = Real.exp (-ξ * ((u : ℝ) ^ (-μ) - 1))) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ u : unitInterval,
      (distortionOfGen h t u : ℝ) = (u : ℝ) ^ (Real.exp (μ * t))) ∧
    SurvivalIFR (gompertzSurvival ξ μ) := by
  let hS := isStrictPositiveSurvival_gompertz hξ hμ
  let h := survivalOrderIso (gompertzSurvival ξ μ) hS
  have hdt : ∀ {t : ℝ}, 0 ≤ t → ∀ u : unitInterval,
      (distortionOfGen h t u : ℝ) = (u : ℝ) ^ (Real.exp (μ * t)) := by
    intro t ht u
    rw [coe_distortionOfGen_survivalOrderIso _ _ ht u]
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp [Real.zero_rpow (Real.exp_pos _).ne']
    · rw [ite_eq_left hu]
      set x := survivalInv (gompertzSurvival ξ μ) hS u
      rw [← apply_survivalInv (gompertzSurvival ξ μ) hS hu]
      simp only [gompertzSurvival, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_mul]
      congr 1; rw [mul_add, Real.exp_add]; ring
  refine ⟨fun {u} hu ↦ ?_, hdt,
    (survivalIFR_iff_distortion_antitone hS).mpr fun {s t} hs hst u ↦ ?_⟩
  · rw [coe_survivalOrderIso_of_pos _ _ hu]; simp only [gompertzSurvival]
    rw [Real.rpow_def_of_pos (unitInterval.coe_pos.mpr hu)]; congr 4; ring
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rw [← Subtype.coe_le_coe, hdt (hs.trans hst) u, hdt hs u]
      exact Real.rpow_le_rpow_of_exponent_ge (unitInterval.coe_pos.mpr hu) u.2.2
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hμ.le))

/-- **Example 4.1 (3)**: Pareto survival function `\bar H(x) = (a x + 1)^{-1 / μ}`. -/
def paretoSurvival (a μ x : ℝ) : ℝ :=
  (a * x + 1) ^ (-(1 / μ))

/-- `paretoSurvival a μ` satisfies `IsStrictPositiveSurvival` for `a, μ > 0`. -/
theorem isStrictPositiveSurvival_pareto {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    IsStrictPositiveSurvival (paretoSurvival a μ) where
  continuousOn :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.rpow_const
      fun x hx ↦ Or.inl (by dsimp; linarith [mul_nonneg ha.le (Set.mem_Ici.mp hx)])
  zero_eq := by simp [paretoSurvival]
  strictAntiOn := fun x hx y _ hxy ↦ by
    have hx_pos : 0 < a * x + 1 := by linarith [mul_nonneg ha.le hx]
    have hlt : a * x + 1 < a * y + 1 := by linarith [mul_lt_mul_of_pos_left hxy ha]
    simp only [paretoSurvival, Real.rpow_neg hx_pos.le, Real.rpow_neg (hx_pos.trans hlt).le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx_pos _)
      (Real.rpow_lt_rpow hx_pos.le hlt (one_div_pos.mpr hμ))
  tendsto_atTop := (tendsto_rpow_neg_atTop (one_div_pos.mpr hμ)).comp
    (tendsto_atTop_add_const_right atTop 1 (tendsto_id.const_mul_atTop ha))

/-- **Example 4.1 (3)**: Closed-form generator `h(u) = (1 - a log u)^{-1/μ}`, distortion
`d_t(u) = ((a t + 1) / (u^{-μ} + a t))^{1/μ}`, and DFR property for Pareto (`a, μ > 0`). -/
theorem pareto_gen_distortion_and_dfr {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    let h := survivalOrderIso (paretoSurvival a μ) (isStrictPositiveSurvival_pareto ha hμ)
    (∀ {u : unitInterval}, 0 < u →
      (h u : ℝ) = (1 - a * Real.log (u : ℝ)) ^ (-(1 / μ))) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ {u : unitInterval}, 0 < u →
      (distortionOfGen h t u : ℝ) =
        ((a * t + 1) / ((u : ℝ) ^ (-μ) + a * t)) ^ (1 / μ)) ∧
    SurvivalDFR (paretoSurvival a μ) := by
  let hS := isStrictPositiveSurvival_pareto ha hμ
  let h := survivalOrderIso (paretoSurvival a μ) hS
  have hdt : ∀ {t : ℝ}, 0 ≤ t → ∀ {u : unitInterval}, 0 < u →
      (distortionOfGen h t u : ℝ) = ((a * t + 1) / ((u : ℝ) ^ (-μ) + a * t)) ^ (1 / μ) := by
    intro t ht u hu
    rw [coe_distortionOfGen_survivalOrderIso _ _ ht u, ite_eq_left hu]
    set x := survivalInv (paretoSurvival a μ) hS u
    have hx : 0 ≤ x := survivalInv_nonneg _ _ u
    have hax1 : 0 < a * x + 1 := by linarith [mul_nonneg ha.le hx]
    have humu : (u : ℝ) ^ (-μ) = a * x + 1 := by
      rw [← apply_survivalInv (paretoSurvival a μ) hS hu, paretoSurvival, ← Real.rpow_mul hax1.le]
      have : -(1 / μ) * (-μ) = 1 := by field_simp [hμ.ne']
      rw [this, Real.rpow_one]
    have hat1 : 0 < a * t + 1 := by linarith [mul_nonneg ha.le ht]
    have hatx1 : 0 < a * (t + x) + 1 := by linarith [mul_nonneg ha.le (add_nonneg ht hx)]
    simp only [paretoSurvival, Real.rpow_neg hatx1.le, Real.rpow_neg hat1.le]
    rw [inv_div_inv, ← Real.div_rpow hat1.le hatx1.le, humu]; congr 2; ring
  refine ⟨fun {u} hu ↦ ?_, hdt,
    (survivalDFR_iff_distortion_monotone hS).mpr fun {s t} hs hst u ↦ ?_⟩
  · rw [coe_survivalOrderIso_of_pos _ _ hu]; simp only [paretoSurvival]; congr 1; ring
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rw [← Subtype.coe_le_coe, hdt hs hu, hdt (hs.trans hst) hu]
      have hu_pos : 0 < (u : ℝ) := unitInterval.coe_pos.mpr hu
      have hu_ge : 1 ≤ (u : ℝ) ^ (-μ) := by
        rw [Real.rpow_neg hu_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hu_pos μ)]
        exact Real.rpow_le_one hu_pos.le u.2.2 hμ.le
      have has1 : 0 < a * s + 1 := by linarith [mul_nonneg ha.le hs]
      have hden_s : 0 < (u : ℝ) ^ (-μ) + a * s := by linarith [mul_nonneg ha.le hs]
      have hden_t : 0 < (u : ℝ) ^ (-μ) + a * t := by linarith [mul_nonneg ha.le (hs.trans hst)]
      refine Real.rpow_le_rpow (div_nonneg has1.le hden_s.le) ?_ (one_div_nonneg.mpr hμ.le)
      rw [div_le_div_iff₀ hden_s hden_t]; nlinarith [mul_le_mul_of_nonneg_left hst ha.le]

/-- **Remark 4.1 / Example 4.1 (3)**: Closed-form diagonal mean excess
`e(t) = (a * t + 1) / (a * (1 / μ - 1))` for the heavy-tailed Pareto family (`0 < μ < 1`,
`a > 0`, `t ≥ 0`). -/
theorem pareto_bivariateMeanExcess_eq {a μ t : ℝ} (ha : 0 < a) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (ht : 0 ≤ t) :
    bivariateMeanExcess (paretoSurvival a μ)
      (distortionOfGen (survivalOrderIso (paretoSurvival a μ)
        (isStrictPositiveSurvival_pareto ha hμ0))) t =
      (a * t + 1) / (a * (1 / μ - 1)) := by
  have hS := isStrictPositiveSurvival_pareto ha hμ0
  rw [bivariateMeanExcess_diag_eq_integral_residual hS ht]
  have h1μ : 1 < 1 / μ := (one_lt_div hμ0).mpr hμ1
  have hμ_sub : 0 < 1 / μ - 1 := sub_pos.mpr h1μ
  have hden_pos : 0 < a * (1 / μ - 1) := mul_pos ha hμ_sub
  have hat_pos : 0 < a * t + 1 := by nlinarith
  have hc_pos : 0 < (a * t + 1) ^ (-(1 / μ)) := Real.rpow_pos_of_pos hat_pos _
  let F : ℝ → ℝ := fun z ↦
    -((a * (z + t) + 1) ^ (1 - 1 / μ)) / (a * (1 / μ - 1) * (a * t + 1) ^ (-(1 / μ)))
  have hderiv : ∀ z ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (univariateResidualSurvival (paretoSurvival a μ) t z) z := by
    intro z hz
    have hz0 : 0 ≤ z := Set.mem_Ici.mp hz
    have haz_pos : 0 < a * (z + t) + 1 := by nlinarith
    have hinner : HasDerivAt (fun x ↦ a * (x + t) + 1) a z :=
      ((((hasDerivAt_id z).add_const t).const_mul a).add_const 1).congr_deriv (by ring)
    have hrpow := hinner.rpow_const (p := 1 - 1 / μ) (Or.inl haz_pos.ne')
    refine (hrpow.neg.div_const (a * (1 / μ - 1) * (a * t + 1) ^ (-(1 / μ)))).congr_deriv ?_
    rw [univariateResidualSurvival_def, paretoSurvival, paretoSurvival,
      show 1 - 1 / μ - 1 = -(1 / μ) by ring]
    have hne : a * (1 / μ - 1) ≠ 0 := hden_pos.ne'
    field_simp [hne, hc_pos.ne']
    ring
  have hnonneg : ∀ z ∈ Set.Ioi (0 : ℝ),
      0 ≤ univariateResidualSurvival (paretoSurvival a μ) t z := by
    intro z hz
    rw [univariateResidualSurvival_def, paretoSurvival, paretoSurvival]
    have haz_pos : 0 < a * (z + t) + 1 := by nlinarith [Set.mem_Ioi.mp hz]
    exact div_nonneg (Real.rpow_nonneg haz_pos.le _) hc_pos.le
  have htend : Tendsto F atTop (𝓝 0) := by
    have hinner : Tendsto (fun z ↦ a * (z + t) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1
        ((tendsto_atTop_add_const_right atTop t tendsto_id).const_mul_atTop ha)
    have hrpow : Tendsto (fun z ↦ (a * (z + t) + 1) ^ (1 - 1 / μ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, show -(1 / μ - 1) = 1 - 1 / μ by ring] using
        (tendsto_rpow_neg_atTop hμ_sub).comp hinner
    simpa [F] using hrpow.neg.div_const (a * (1 / μ - 1) * (a * t + 1) ^ (-(1 / μ)))
  have hint : MeasureTheory.IntegrableOn
      (univariateResidualSurvival (paretoSurvival a μ) t) (Set.Ioi (0 : ℝ)) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (hderiv 0 self_mem_Ici).continuousAt.continuousWithinAt
      (fun z hz ↦ hderiv z (le_of_lt hz)) hnonneg htend
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (hderiv 0 self_mem_Ici).continuousAt.continuousWithinAt
    (fun z hz ↦ hderiv z (le_of_lt hz)) hint htend]
  dsimp only [F]
  rw [zero_add, zero_sub, neg_div, neg_neg, show 1 - 1 / μ = 1 + -(1 / μ) by ring,
    Real.rpow_add hat_pos, Real.rpow_one]
  field_simp [hden_pos.ne', hc_pos.ne']

/-- **Remark 4.1 / Example 4.1 (3)**: Divergence of the diagonal mean excess
`bivariateMeanExcess (paretoSurvival a μ) d t → +∞` as `t → ∞` for the heavy-tailed Pareto
family (`0 < μ < 1`, `a > 0`). -/
theorem pareto_bivariateMeanExcess_tendsto_atTop {a μ : ℝ} (ha : 0 < a) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) :
    Tendsto (bivariateMeanExcess (paretoSurvival a μ)
      (distortionOfGen (survivalOrderIso (paretoSurvival a μ)
        (isStrictPositiveSurvival_pareto ha hμ0)))) atTop atTop := by
  have h1μ : 1 < 1 / μ := (one_lt_div hμ0).mpr hμ1
  have hden_pos : 0 < a * (1 / μ - 1) := mul_pos ha (sub_pos.mpr h1μ)
  have hlin : Tendsto (fun t : ℝ ↦ (a * t + 1) / (a * (1 / μ - 1))) atTop atTop := by
    have h1 := (tendsto_atTop_add_const_right atTop 1
      (tendsto_id.const_mul_atTop ha)).const_mul_atTop (inv_pos.mpr hden_pos)
    simpa [div_eq_inv_mul] using h1
  refine hlin.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  exact (pareto_bivariateMeanExcess_eq ha hμ0 hμ1 ht).symm

/-- **Example 4.1 (4)**: Logistic-exponential survival function
`\bar H(x) = (θ e^{a x} + 1 - θ)^{-1}`. -/
def logisticExpSurvival (a θ x : ℝ) : ℝ :=
  (θ * Real.exp (a * x) + 1 - θ)⁻¹

private lemma logisticExp_den_pos {a θ x : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hx : 0 ≤ x) :
    0 < θ * Real.exp (a * x) + 1 - θ := by
  have := Real.one_le_exp (mul_nonneg ha.le hx); nlinarith

/-- `logisticExpSurvival a θ` satisfies `IsStrictPositiveSurvival` for `a, θ > 0`. -/
theorem isStrictPositiveSurvival_logisticExp {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    IsStrictPositiveSurvival (logisticExpSurvival a θ) where
  continuousOn := ContinuousOn.inv₀ (by fun_prop) fun x hx ↦
    (logisticExp_den_pos ha hθ (Set.mem_Ici.mp hx)).ne'
  zero_eq := by simp [logisticExpSurvival]
  strictAntiOn := fun x hx _ _ hxy ↦ inv_strictAnti₀
    (logisticExp_den_pos ha hθ (Set.mem_Ici.mp hx))
    (by have := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy ha); nlinarith)
  tendsto_atTop := tendsto_inv_atTop_zero.comp <| by
    have h1 := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).const_mul_atTop hθ
    simpa [sub_eq_add_neg, add_assoc] using tendsto_atTop_add_const_right atTop (1 - θ) h1

/-- **Example 4.1 (4)**: Closed-form generator `h(u) = (θ u^{-a} + 1 - θ)^{-1}` and distortion
`d_t(u) = (θ e^{a t} + 1 - θ) / (e^{a t} (u^{-1} - 1 + θ) + 1 - θ)` (`a, θ > 0`). -/
theorem logisticExp_gen_and_distortion {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    let h := survivalOrderIso (logisticExpSurvival a θ)
      (isStrictPositiveSurvival_logisticExp ha hθ)
    (∀ {u : unitInterval}, 0 < u →
      (h u : ℝ) = (θ * (u : ℝ) ^ (-a) + 1 - θ)⁻¹) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ {u : unitInterval}, 0 < u →
      (distortionOfGen h t u : ℝ) =
        (θ * Real.exp (a * t) + 1 - θ) /
          (Real.exp (a * t) * ((u : ℝ)⁻¹ - 1 + θ) + 1 - θ)) := by
  let hS := isStrictPositiveSurvival_logisticExp ha hθ
  refine ⟨fun {u} hu ↦ ?_, fun {t} ht {u} hu ↦ ?_⟩
  · rw [coe_survivalOrderIso_of_pos _ _ hu]; simp only [logisticExpSurvival]
    rw [Real.rpow_def_of_pos (unitInterval.coe_pos.mpr hu)]; congr 5; ring
  · rw [coe_distortionOfGen_survivalOrderIso _ _ ht u, ite_eq_left hu]
    set x := survivalInv (logisticExpSurvival a θ) hS u
    have hex : θ * Real.exp (a * x) = (u : ℝ)⁻¹ - 1 + θ := by
      have hinv : (u : ℝ)⁻¹ = θ * Real.exp (a * x) + 1 - θ := by
        rw [← apply_survivalInv (logisticExpSurvival a θ) hS hu, logisticExpSurvival, inv_inv]
      linarith
    simp only [logisticExpSurvival]
    rw [inv_div_inv, show θ * Real.exp (a * (t + x)) + 1 - θ =
      Real.exp (a * t) * (θ * Real.exp (a * x)) + 1 - θ by rw [mul_add, Real.exp_add]; ring, hex]

/-- **Example 4.1 (4)**: Logistic-exponential is IFR when `0 < θ < 1` and DFR when `θ > 1`. -/
theorem logisticExp_aging_cases {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    (θ < 1 → SurvivalIFR (logisticExpSurvival a θ)) ∧
    (1 < θ → SurvivalDFR (logisticExpSurvival a θ)) := by
  let hS := isStrictPositiveSurvival_logisticExp ha hθ
  refine ⟨fun hθ1 ↦ (survivalIFR_iff_distortion_antitone hS).mpr fun {s t} hs hst u ↦ ?_,
    fun hθ1 ↦ (survivalDFR_iff_distortion_monotone hS).mpr fun {s t} hs hst u ↦ ?_⟩
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rw [← Subtype.coe_le_coe, (logisticExp_gen_and_distortion ha hθ).2 (hs.trans hst) hu,
        (logisticExp_gen_and_distortion ha hθ).2 hs hu]
      set Es := Real.exp (a * s); set Et := Real.exp (a * t); set w := (u : ℝ)⁻¹ - 1
      have hw : 0 ≤ w := sub_nonneg.mpr ((one_le_inv₀ (unitInterval.coe_pos.mpr hu)).mpr u.2.2)
      have hEs : 1 ≤ Es := Real.one_le_exp (mul_nonneg ha.le hs)
      have hEst : Es ≤ Et := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst ha.le)
      have hden_s : 0 < Es * (w + θ) + 1 - θ := by nlinarith
      have hden_t : 0 < Et * (w + θ) + 1 - θ := by nlinarith
      rw [div_le_div_iff₀ hden_t hden_s]
      have hid : (θ * Es + 1 - θ) * (Et * (w + θ) + 1 - θ) -
          (θ * Et + 1 - θ) * (Es * (w + θ) + 1 - θ) = (1 - θ) * w * (Et - Es) := by ring
      have hgap : 0 ≤ (1 - θ) * w * (Et - Es) :=
        mul_nonneg (mul_nonneg (by linarith) hw) (by linarith)
      linarith
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rw [← Subtype.coe_le_coe, (logisticExp_gen_and_distortion ha hθ).2 hs hu,
        (logisticExp_gen_and_distortion ha hθ).2 (hs.trans hst) hu]
      set Es := Real.exp (a * s); set Et := Real.exp (a * t); set w := (u : ℝ)⁻¹ - 1
      have hw : 0 ≤ w := sub_nonneg.mpr ((one_le_inv₀ (unitInterval.coe_pos.mpr hu)).mpr u.2.2)
      have hEs : 1 ≤ Es := Real.one_le_exp (mul_nonneg ha.le hs)
      have hEst : Es ≤ Et := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst ha.le)
      have hden_s : 0 < Es * (w + θ) + 1 - θ := by nlinarith
      have hden_t : 0 < Et * (w + θ) + 1 - θ := by nlinarith
      rw [div_le_div_iff₀ hden_s hden_t]
      have hid : (θ * Es + 1 - θ) * (Et * (w + θ) + 1 - θ) -
          (θ * Et + 1 - θ) * (Es * (w + θ) + 1 - θ) = (1 - θ) * w * (Et - Es) := by ring
      have hgap : (1 - θ) * w * (Et - Es) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw) (by linarith)
      linarith

/-- **Example 4.1 (5)**: Logarithmic survival function
`\bar H(x) = log(θ e^{-a x} + 1) / log(θ + 1)`. -/
def logarithmicSurvival (a θ x : ℝ) : ℝ :=
  Real.log (θ * Real.exp (-a * x) + 1) / Real.log (θ + 1)

private lemma logarithmic_arg_pos {a θ x : ℝ} (ha : 0 < a) (hθ : -1 < θ) (hx : 0 ≤ x) :
    0 < θ * Real.exp (-a * x) + 1 := by
  have he_pos : 0 < Real.exp (-a * x) := Real.exp_pos _
  have he_le : Real.exp (-a * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)
  rcases le_total 0 θ with hθ0 | hθ0 <;> nlinarith

/-- `logarithmicSurvival a θ` satisfies `IsStrictPositiveSurvival` for `a > 0`, `θ > -1`,
`θ ≠ 0`. -/
theorem isStrictPositiveSurvival_logarithmic {a θ : ℝ} (ha : 0 < a) (hθ : -1 < θ) (hθ0 : θ ≠ 0) :
    IsStrictPositiveSurvival (logarithmicSurvival a θ) where
  continuousOn := (ContinuousOn.log (by fun_prop) fun x hx ↦
    (logarithmic_arg_pos ha hθ (Set.mem_Ici.mp hx)).ne').div_const _
  zero_eq := by
    simp only [logarithmicSurvival, mul_zero, Real.exp_zero, mul_one]
    exact div_self (Real.log_ne_zero_of_pos_of_ne_one (by linarith) (fun h ↦ hθ0 (by linarith)))
  strictAntiOn := fun x hx y hy hxy ↦ by
    unfold logarithmicSurvival
    have he : Real.exp (-a * y) < Real.exp (-a * x) := Real.exp_lt_exp.mpr (by nlinarith)
    rcases lt_or_gt_of_ne hθ0 with hneg | hpos
    · rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right
        (Real.log_lt_log (logarithmic_arg_pos ha hθ (Set.mem_Ici.mp hx)) (by nlinarith))
        (inv_lt_zero.mpr (Real.log_neg (by linarith) (by linarith)))
    · exact div_lt_div_of_pos_right (Real.log_lt_log
        (logarithmic_arg_pos ha hθ (Set.mem_Ici.mp hy)) (by nlinarith))
        (Real.log_pos (by linarith))
  tendsto_atTop := by
    unfold logarithmicSurvival
    have h1 : Tendsto (fun x : ℝ ↦ θ * Real.exp (-a * x) + 1) atTop (𝓝 (θ * 0 + 1)) :=
      (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)))).add tendsto_const_nhds
    rw [mul_zero, zero_add] at h1
    simpa [Real.log_one, zero_div] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).div_const (Real.log (θ + 1))

/-- **Example 4.1 (5)**: Closed-form generator `h(u) = log(θ u^a + 1) / log(θ + 1)` and
distortion `d_t(u) = log(e^{-a t} ((θ + 1)^u - 1) + 1) / log(θ e^{-a t} + 1)`. -/
theorem logarithmic_gen_and_distortion {a θ : ℝ} (ha : 0 < a) (hθ : -1 < θ) (hθ0 : θ ≠ 0) :
    let h := survivalOrderIso (logarithmicSurvival a θ)
      (isStrictPositiveSurvival_logarithmic ha hθ hθ0)
    (∀ {u : unitInterval}, 0 < u →
      (h u : ℝ) = Real.log (θ * (u : ℝ) ^ a + 1) / Real.log (θ + 1)) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ {u : unitInterval}, 0 < u →
      (distortionOfGen h t u : ℝ) =
        Real.log (Real.exp (-a * t) * ((θ + 1) ^ (u : ℝ) - 1) + 1) /
          Real.log (θ * Real.exp (-a * t) + 1)) := by
  let hS := isStrictPositiveSurvival_logarithmic ha hθ hθ0
  refine ⟨fun {u} hu ↦ ?_, fun {t} ht {u} hu ↦ ?_⟩
  · rw [coe_survivalOrderIso_of_pos _ _ hu]; simp only [logarithmicSurvival]
    rw [Real.rpow_def_of_pos (unitInterval.coe_pos.mpr hu)]; congr 5; ring
  · rw [coe_distortionOfGen_survivalOrderIso _ _ ht u, ite_eq_left hu]
    set x := survivalInv (logarithmicSurvival a θ) hS u
    have hlogθ_ne : Real.log (θ + 1) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (fun h ↦ hθ0 (by linarith))
    have hlog_eq : Real.log (θ * Real.exp (-a * x) + 1) = (u : ℝ) * Real.log (θ + 1) :=
      (div_eq_iff hlogθ_ne).mp (apply_survivalInv (logarithmicSurvival a θ) hS hu)
    have hex : θ * Real.exp (-a * x) = (θ + 1) ^ (u : ℝ) - 1 := by
      have harg : θ * Real.exp (-a * x) + 1 = (θ + 1) ^ (u : ℝ) := by
        rw [← Real.exp_log (logarithmic_arg_pos ha hθ (survivalInv_nonneg _ _ u)),
          hlog_eq, mul_comm, Real.rpow_def_of_pos (by linarith)]
      linarith
    simp only [logarithmicSurvival]
    rw [div_div_div_cancel_right₀ hlogθ_ne]
    congr 2
    rw [show θ * Real.exp (-a * (t + x)) + 1 =
      Real.exp (-a * t) * (θ * Real.exp (-a * x)) + 1 by rw [mul_add, Real.exp_add]; ring, hex]

private lemma log_ratio_strictMonoOn {c θ : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hcθ : c < θ) :
    StrictMonoOn (fun r : ℝ ↦ Real.log (c * r + 1) / Real.log (θ * r + 1)) (Set.Ioc 0 1) := by
  have hcr_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < c * r + 1 := fun r hr ↦ by nlinarith [hr.1]
  have hθr_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < θ * r + 1 := fun r hr ↦ by nlinarith [hr.1]
  refine strictMonoOn_div_of_ratio_deriv (f' := fun r ↦ c / (c * r + 1))
    (g' := fun r ↦ θ / (θ * r + 1)) (by simp) (by simp)
    (ContinuousOn.log (by fun_prop) fun r hr ↦ (hcr_pos r hr).ne')
    (fun r hr ↦ by
      simpa [mul_comm] using (((hasDerivAt_id r).const_mul c).add_const 1).log
        (hcr_pos r (Set.Ioo_subset_Icc_self hr)).ne')
    (ContinuousOn.log (by fun_prop) fun r hr ↦ (hθr_pos r hr).ne')
    (fun r hr ↦ by
      simpa [mul_comm] using (((hasDerivAt_id r).const_mul θ).add_const 1).log
        (hθr_pos r (Set.Ioo_subset_Icc_self hr)).ne')
    (fun r hr ↦ Real.log_pos (by nlinarith [hr.1]))
    (fun r hr ↦ div_pos hθ (hθr_pos r (Set.Ioo_subset_Icc_self hr)))
    (fun r₁ hr₁ r₂ hr₂ hr ↦ ?_)
  dsimp only
  have hcr₁ := hcr_pos r₁ (Set.Ioo_subset_Icc_self hr₁)
  have hcr₂ := hcr_pos r₂ (Set.Ioo_subset_Icc_self hr₂)
  have hθr₁ := hθr_pos r₁ (Set.Ioo_subset_Icc_self hr₁)
  have hθr₂ := hθr_pos r₂ (Set.Ioo_subset_Icc_self hr₂)
  rw [div_div_div_eq, div_div_div_eq,
    div_lt_div_iff₀ (mul_pos hcr₁ (by linarith)) (mul_pos hcr₂ (by linarith))]
  have hid : c * (θ * r₂ + 1) * ((c * r₁ + 1) * θ) - c * (θ * r₁ + 1) * ((c * r₂ + 1) * θ) =
      c * θ * (θ - c) * (r₂ - r₁) := by ring
  have hpos : 0 < c * θ * (θ - c) * (r₂ - r₁) :=
    mul_pos (mul_pos (mul_pos hc hθ) (by linarith)) (by linarith)
  linarith

private lemma log_ratio_strictAntiOn {c θ : ℝ} (hθ : -1 < θ) (hθc : θ < c) (hc0 : c < 0) :
    StrictAntiOn (fun r : ℝ ↦ Real.log (c * r + 1) / Real.log (θ * r + 1)) (Set.Ioc 0 1) := by
  have hθ0 : θ < 0 := hθc.trans hc0
  have hcr_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < c * r + 1 := fun r hr ↦ by nlinarith [hr.1, hr.2]
  have hθr_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < θ * r + 1 := fun r hr ↦ by nlinarith [hr.1, hr.2]
  have hmono : StrictMonoOn (fun r : ℝ ↦ Real.log (c * r + 1) / (-Real.log (θ * r + 1)))
      (Set.Ioc 0 1) := by
    refine strictMonoOn_div_of_ratio_deriv (f' := fun r ↦ c / (c * r + 1))
      (g' := fun r ↦ -(θ / (θ * r + 1))) (by simp) (by simp)
      (ContinuousOn.log (by fun_prop) fun r hr ↦ (hcr_pos r hr).ne')
      (fun r hr ↦ by
        have hd : HasDerivAt (fun y : ℝ ↦ Real.log (c * y + 1)) (c / (c * r + 1)) r := by
          simpa only [mul_one] using (((hasDerivAt_id' r).const_mul c).add_const 1).log
            (hcr_pos r (Set.Ioo_subset_Icc_self hr)).ne'
        simpa [mul_comm] using hd)
      (ContinuousOn.log (by fun_prop) fun r hr ↦ (hθr_pos r hr).ne').neg
      (fun r hr ↦ by
        have hd : HasDerivAt (fun y : ℝ ↦ Real.log (θ * y + 1)) (θ / (θ * r + 1)) r := by
          simpa only [mul_one] using (((hasDerivAt_id' r).const_mul θ).add_const 1).log
            (hθr_pos r (Set.Ioo_subset_Icc_self hr)).ne'
        exact ((hasDerivAt_neg (Real.log (θ * r + 1))).comp r hd).congr_deriv (by ring))
      (fun r hr ↦ neg_pos.mpr (Real.log_neg (hθr_pos r (Set.Ioc_subset_Icc_self hr))
        (by nlinarith [hr.1])))
      (fun r hr ↦ by
        rw [← neg_div]; exact div_pos (neg_pos.mpr hθ0) (hθr_pos r (Set.Ioo_subset_Icc_self hr)))
      (fun r₁ hr₁ r₂ hr₂ hr ↦ ?_)
    dsimp only
    rw [div_neg, div_neg, neg_lt_neg_iff]
    have hcr₁ := hcr_pos r₁ (Set.Ioo_subset_Icc_self hr₁)
    have hcr₂ := hcr_pos r₂ (Set.Ioo_subset_Icc_self hr₂)
    have hθr₁ := hθr_pos r₁ (Set.Ioo_subset_Icc_self hr₁)
    have hθr₂ := hθr_pos r₂ (Set.Ioo_subset_Icc_self hr₂)
    rw [div_div_div_eq, div_div_div_eq, ← neg_div_neg_eq (c * (θ * r₂ + 1)),
      ← neg_div_neg_eq (c * (θ * r₁ + 1)),
      div_lt_div_iff₀ (neg_pos.mpr (mul_neg_of_pos_of_neg hcr₂ hθ0))
        (neg_pos.mpr (mul_neg_of_pos_of_neg hcr₁ hθ0))]
    have hid : c * (θ * r₁ + 1) * ((c * r₂ + 1) * θ) - c * (θ * r₂ + 1) * ((c * r₁ + 1) * θ) =
        c * θ * (c - θ) * (r₂ - r₁) := by ring
    have hpos : 0 < c * θ * (c - θ) * (r₂ - r₁) :=
      mul_pos (mul_pos (mul_pos_of_neg_of_neg hc0 hθ0) (by linarith)) (by linarith)
    linarith
  intro r₁ hr₁ r₂ hr₂ hr
  have h1 := hmono hr₁ hr₂ hr
  dsimp only at h1 ⊢
  rw [div_neg, div_neg, neg_lt_neg_iff] at h1
  exact h1

/-- **Example 4.1 (5)**: Logarithmic is IFR when `θ > 0` and DFR when `-1 < θ < 0`. -/
theorem logarithmic_aging_cases {a θ : ℝ} (ha : 0 < a) (hθ : -1 < θ) (hθ0 : θ ≠ 0) :
    (0 < θ → SurvivalIFR (logarithmicSurvival a θ)) ∧
    (θ < 0 → SurvivalDFR (logarithmicSurvival a θ)) := by
  let hS := isStrictPositiveSurvival_logarithmic ha hθ hθ0
  refine ⟨fun hθp ↦ (survivalIFR_iff_distortion_antitone hS).mpr fun {s t} hs hst u ↦ ?_,
    fun hθn ↦ (survivalDFR_iff_distortion_monotone hS).mpr fun {s t} hs hst u ↦ ?_⟩
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
      · rw [show u = 1 from Subtype.ext hu1]; simp
      · rw [← Subtype.coe_le_coe,
          (logarithmic_gen_and_distortion ha hθ hθ0).2 (hs.trans hst) hu,
          (logarithmic_gen_and_distortion ha hθ hθ0).2 hs hu]
        set c := (θ + 1) ^ (u : ℝ) - 1
        have hc_pos : 0 < c :=
          sub_pos.mpr (Real.one_lt_rpow (by linarith) (unitInterval.coe_pos.mpr hu))
        have hc_lt : c < θ := by
          have := Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < θ + 1)
            (unitInterval.coe_lt_one.mpr hu1)
          rw [Real.rpow_one] at this; dsimp [c]; linarith
        have hrs : Real.exp (-a * s) ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith)⟩
        have hrt : Real.exp (-a * t) ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith [hs.trans hst])⟩
        simpa [mul_comm c] using
          (log_ratio_strictMonoOn hθp hc_pos hc_lt).monotoneOn hrt hrs
            (Real.exp_le_exp.mpr (by nlinarith))
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
      · rw [show u = 1 from Subtype.ext hu1]; simp
      · rw [← Subtype.coe_le_coe,
          (logarithmic_gen_and_distortion ha hθ hθ0).2 hs hu,
          (logarithmic_gen_and_distortion ha hθ hθ0).2 (hs.trans hst) hu]
        set c := (θ + 1) ^ (u : ℝ) - 1
        have hc_neg : c < 0 := sub_neg.mpr
          (Real.rpow_lt_one (by linarith) (by linarith) (unitInterval.coe_pos.mpr hu))
        have hθ_lt : θ < c := by
          have := Real.rpow_lt_rpow_of_exponent_gt (by linarith : 0 < θ + 1)
            (by linarith : θ + 1 < 1) (unitInterval.coe_lt_one.mpr hu1)
          rw [Real.rpow_one] at this; dsimp [c]; linarith
        have hrs : Real.exp (-a * s) ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith)⟩
        have hrt : Real.exp (-a * t) ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith [hs.trans hst])⟩
        simpa [mul_comm c] using
          (log_ratio_strictAntiOn hθ hθ_lt hc_neg).antitoneOn hrt hrs
            (Real.exp_le_exp.mpr (by nlinarith))

/-- **Example 4.1 (6)**: Arctan survival function `\bar H(x) = (4 / π) arctan(e^{-a x})`. -/
def arctanSurvival (a x : ℝ) : ℝ :=
  4 / Real.pi * Real.arctan (Real.exp (-a * x))

/-- `arctanSurvival a` satisfies `IsStrictPositiveSurvival` for `a > 0`. -/
theorem isStrictPositiveSurvival_arctan {a : ℝ} (ha : 0 < a) :
    IsStrictPositiveSurvival (arctanSurvival a) where
  continuousOn := by unfold arctanSurvival; fun_prop
  zero_eq := by
    simp only [arctanSurvival, mul_zero, Real.exp_zero, Real.arctan_one]
    field_simp [Real.pi_ne_zero]
  strictAntiOn := fun x _ y _ hxy ↦
    mul_lt_mul_of_pos_left (Real.arctan_strictMono (Real.exp_lt_exp.mpr (by nlinarith)))
      (by positivity)
  tendsto_atTop := by
    unfold arctanSurvival
    have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-a * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    simpa [Real.arctan_zero] using
      (Real.continuous_arctan.tendsto 0 |>.comp h1).const_mul (4 / Real.pi)

/-- **Example 4.1 (6)**: Closed-form generator `h(u) = (4 / π) arctan(u^a)`, distortion
`d_t(u) = arctan(e^{-a t} tan(π u / 4)) / arctan(e^{-a t})`, and IFR property (`a > 0`). -/
theorem arctan_gen_distortion_and_ifr {a : ℝ} (ha : 0 < a) :
    let h := survivalOrderIso (arctanSurvival a) (isStrictPositiveSurvival_arctan ha)
    (∀ {u : unitInterval}, 0 < u →
      (h u : ℝ) = 4 / Real.pi * Real.arctan ((u : ℝ) ^ a)) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ {u : unitInterval}, 0 < u →
      (distortionOfGen h t u : ℝ) =
        Real.arctan (Real.exp (-a * t) * Real.tan (Real.pi / 4 * (u : ℝ))) /
          Real.arctan (Real.exp (-a * t))) ∧
    SurvivalIFR (arctanSurvival a) := by
  let hS := isStrictPositiveSurvival_arctan ha
  have hdt : ∀ {t : ℝ}, 0 ≤ t → ∀ {u : unitInterval}, 0 < u →
      (distortionOfGen (survivalOrderIso (arctanSurvival a) hS) t u : ℝ) =
        Real.arctan (Real.exp (-a * t) * Real.tan (Real.pi / 4 * (u : ℝ))) /
          Real.arctan (Real.exp (-a * t)) := by
    intro t ht u hu
    rw [coe_distortionOfGen_survivalOrderIso _ _ ht u, ite_eq_left hu]
    set x := survivalInv (arctanSurvival a) hS u
    have harctan : Real.arctan (Real.exp (-a * x)) = Real.pi / 4 * (u : ℝ) := by
      have : 4 / Real.pi * Real.arctan (Real.exp (-a * x)) = (u : ℝ) :=
        apply_survivalInv (arctanSurvival a) hS hu
      field_simp [Real.pi_ne_zero] at this ⊢; linarith
    have hex : Real.exp (-a * x) = Real.tan (Real.pi / 4 * (u : ℝ)) := by
      rw [← harctan, Real.tan_arctan]
    simp only [arctanSurvival]
    rw [mul_div_mul_left _ _ (by positivity : (4 / Real.pi) ≠ 0)]
    congr 2
    rw [show Real.exp (-a * (t + x)) = Real.exp (-a * t) * Real.exp (-a * x) by
      rw [mul_add, Real.exp_add], hex]
  refine ⟨fun {u} hu ↦ ?_, hdt,
    (survivalIFR_iff_distortion_antitone hS).mpr fun {s t} hs hst u ↦ ?_⟩
  · rw [coe_survivalOrderIso_of_pos _ _ hu]; simp only [arctanSurvival]
    rw [Real.rpow_def_of_pos (unitInterval.coe_pos.mpr hu)]; congr 3; ring
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
      · rw [show u = 1 from Subtype.ext hu1]; simp
      · rw [← Subtype.coe_le_coe, hdt (hs.trans hst) hu, hdt hs hu]
        let k := Real.tan (Real.pi / 4 * (u : ℝ))
        have hk_pos : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two
          (mul_pos (by positivity) (unitInterval.coe_pos.mpr hu))
          (by nlinarith [Real.pi_pos, unitInterval.coe_lt_one.mpr hu1])
        have hk_lt : k < 1 := by
          rw [← Real.tan_pi_div_four]
          exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two
            (mul_nonneg (by positivity) u.2.1) (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos, unitInterval.coe_lt_one.mpr hu1])
        have hg : StrictMonoOn (fun r : ℝ ↦ Real.arctan (k * r) / Real.arctan r)
            (Set.Ioc 0 1) := by
          refine strictMonoOn_div_of_ratio_deriv (f' := fun r ↦ k / (1 + (k * r) ^ 2))
            (g' := fun r ↦ 1 / (1 + r ^ 2)) (by simp) (by simp) (by fun_prop)
            (fun r _ ↦ ((Real.hasDerivAt_arctan (k * r)).comp r
              ((hasDerivAt_id r).const_mul k)).congr_deriv (by ring))
            (by fun_prop) (fun r _ ↦ Real.hasDerivAt_arctan r)
            (fun r hr ↦ Real.arctan_pos.mpr hr.1) (fun _ _ ↦ by positivity)
            (fun r₁ hr₁ r₂ hr₂ hr ↦ ?_)
          dsimp only
          rw [div_div_div_eq, div_div_div_eq,
            div_lt_div_iff₀ (by positivity) (by positivity)]
          have hid : k * (1 + r₂ ^ 2) * ((1 + (k * r₁) ^ 2) * 1) -
              k * (1 + r₁ ^ 2) * ((1 + (k * r₂) ^ 2) * 1) =
              k * (1 - k ^ 2) * (r₂ - r₁) * (r₂ + r₁) := by ring
          have hpos : 0 < k * (1 - k ^ 2) * (r₂ - r₁) * (r₂ + r₁) :=
            mul_pos (mul_pos (mul_pos hk_pos (by nlinarith)) (by linarith))
              (by linarith [hr₁.1, hr₂.1])
          linarith
        simpa [k, mul_comm k] using hg.monotoneOn
          ⟨Real.exp_pos (-a * t), Real.exp_le_one_iff.mpr (by nlinarith [hs.trans hst])⟩
          ⟨Real.exp_pos (-a * s), Real.exp_le_one_iff.mpr (by nlinarith)⟩
          (Real.exp_le_exp.mpr (by nlinarith [hs.trans hst]))

end Papers.arxiv_2508_05079
