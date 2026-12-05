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

public import «Papers».arxiv_2508_05079.DependenceAndKendall

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Examples 5.2–5.3: Bivariate Gompertz, Logarithmic Distortion, and Counterexamples

This module formalizes Examples 5.2 and 5.3 (`\label{MO15}`, `\label{Pippo}`, lines 554–685)
of Mulinacci and Ricci (2025), *Kaminsky Type Functional Equations and Bivariate Residual Lifetimes
Distributions* (`arXiv:2508.05079`), together with counterexample witnesses for the Section 5 and
Section 5.1 statement discrepancies:

* **Example 5.2 (`\label{MO15}`, lines 584–615)**: bivariate survival validity
  `isStrictBivariateSurvival_gompertzMulinacciSurvival`, Marshall–Olkin (2015) bivariate Gompertz
  survival `mo2015GompertzSurvival`, admissibility `mo2015_admissible_of_mulinacci`, residual
  survival `mo2015ResidualSurvival`, time-dependent Kendall function `mo2015KendallFun`, and the
  sharp negative-dependence characterization `K_t(x) ≥ x - x * Real.log x` on `(0, 1]` iff
  `λ₁ * ξ₁ + λ₂ * ξ₂ = λ * ξ`.
* **Example 5.3 (`\label{Pippo}`, lines 619–660)**: bivariate survival validity
  `isStrictBivariateSurvival_logMulinacciSurvival`, logarithmic distortion family
  `logMulinacciSurvival`, residual survival `logMulinacciResidualSurvival`, time-dependent
  Kendall function `logMulinacciKendallFun`, and continuous joint whole-life annuity
  `jointWholeLifeAnnuity` with integrability and monotonicity.
* **Counterexample witnesses**: `example6_gammaMix_paper_formula_counterexample`,
  `example6_logSeriesMix_paper_formula_counterexample`,
  `mo2015_printed_param_typo_counterexample`,
  `mo2015ResidualSurvival_x_lt_y_typo_counterexample`, `mo2015KendallFun_ge_indep_counterexample`,
  `logMulinacciSurvival_x_lt_y_typo_counterexample`, and
  `logMulinacciResidualSurvival_x_lt_y_typo_counterexample`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2508_05079

/-! ### 1. Example 5.2: Marshall–Olkin Bivariate Gompertz Distribution (`\label{MO15}`) -/

/-- Gompertz distortion generator `h(x) = \exp(-\xi (x^{-1} - 1))` (`\label{MO15}`, line 584). -/
def gompertzGen (ξ x : ℝ) : ℝ :=
  Real.exp (-ξ * (x⁻¹ - 1))

/-- Bivariate survival
`\bar F(x, y) = h(\bar G_{\alpha,\gamma_1,\gamma_2,\alpha_1,\alpha_2}(x, y))`
with Gompertz distortion `h` (`\label{F_gamma_1_gamma_2}`, lines 586–592). -/
def gompertzMulinacciSurvival (ξ α γ₁ γ₂ α₁ α₂ lam x y : ℝ) : ℝ :=
  gompertzGen ξ (mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y)

/-- Piecewise formula for `gompertzMulinacciSurvival`
(`\label{F_gamma_1_gamma_2}`, lines 588–589). -/
theorem gompertzMulinacciSurvival_eq_ite {ξ α γ₁ γ₂ α₁ α₂ lam x y : ℝ}
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) :
    gompertzMulinacciSurvival ξ α γ₁ γ₂ α₁ α₂ lam x y =
      if y ≤ x then
        Real.exp (-ξ * (Real.exp (lam * y) *
          ((1 - α₁) * Real.exp (γ₁ * (x - y)) + α₁) ^ (1 / α) - 1))
      else
        Real.exp (-ξ * (Real.exp (lam * x) *
          ((1 - α₂) * Real.exp (γ₂ * (y - x)) + α₂) ^ (1 / α) - 1)) := by
  rw [gompertzMulinacciSurvival, gompertzGen, mulinacciGenWeakLmp_def]
  split_ifs with hyx
  · have hb_pos : 0 < α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y)) := by
      have := mul_pos (by linarith : 0 < 1 - α₁) (Real.exp_pos (γ₁ * (x - y))); linarith
    rw [mul_inv, ← Real.exp_neg, show -(-lam * y) = lam * y by ring,
      ← Real.rpow_neg hb_pos.le, show -(-1 / α) = 1 / α by ring, add_comm α₁]
  · have hb_pos : 0 < α₂ + (1 - α₂) * Real.exp (γ₂ * (y - x)) := by
      have := mul_pos (by linarith : 0 < 1 - α₂) (Real.exp_pos (γ₂ * (y - x))); linarith
    rw [mul_inv, ← Real.exp_neg, show -(-lam * x) = lam * x by ring,
      ← Real.rpow_neg hb_pos.le, show -(-1 / α) = 1 / α by ring, add_comm α₂]

private def exRectVol (F : ℝ → ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  F x₂ y₂ - F x₂ y₁ - F x₁ y₂ + F x₁ y₁

private lemma exRectVol_split3 (F : ℝ → ℝ → ℝ) (x₁ x₂ y₁ y₂ a b : ℝ) :
    exRectVol F x₁ x₂ y₁ y₂ =
      exRectVol F x₁ a y₁ a + exRectVol F x₁ a a b +
      exRectVol F x₁ a b y₂ + exRectVol F a b y₁ a +
      exRectVol F a b a b + exRectVol F a b b y₂ +
      exRectVol F b x₂ y₁ a + exRectVol F b x₂ a b +
      exRectVol F b x₂ b y₂ := by
  simp only [exRectVol]; ring

private lemma exRectVol_nonneg_of_diag_split {F : ℝ → ℝ → ℝ}
    (hlower : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ x₁ →
      0 ≤ exRectVol F x₁ x₂ y₁ y₂)
    (hupper : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → x₂ ≤ y₁ →
      0 ≤ exRectVol F x₁ x₂ y₁ y₂)
    (hdiag : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → 0 ≤ exRectVol F a b a b)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    0 ≤ exRectVol F x₁ x₂ y₁ y₂ := by
  by_cases hx₂y₁ : x₂ ≤ y₁
  · exact hupper hx₁ hx hy₁ hy hx₂y₁
  · by_cases hy₂x₁ : y₂ ≤ x₁
    · exact hlower hx₁ hx hy₁ hy hy₂x₁
    · have hy₁x₂ : y₁ < x₂ := not_le.mp hx₂y₁
      have hx₁y₂ : x₁ < y₂ := not_le.mp hy₂x₁
      set a := max x₁ y₁
      set b := min x₂ y₂
      have ha_nn : 0 ≤ a := hx₁.trans (le_max_left x₁ y₁)
      have ha_x₁ : x₁ ≤ a := le_max_left x₁ y₁
      have ha_y₁ : y₁ ≤ a := le_max_right x₁ y₁
      have hb_x₂ : b ≤ x₂ := min_le_left x₂ y₂
      have hb_y₂ : b ≤ y₂ := min_le_right x₂ y₂
      have hab : a ≤ b := max_le (le_min hx hx₁y₂.le) (le_min hy₁x₂.le hy)
      have hb_nn : 0 ≤ b := ha_nn.trans hab
      rw [exRectVol_split3 F x₁ x₂ y₁ y₂ a b]
      have h00 : 0 ≤ exRectVol F x₁ a y₁ a := by
        rcases max_cases x₁ y₁ with ⟨ha, _⟩ | ⟨ha, _⟩
        · simp [exRectVol, show a = x₁ from ha]
        · simp [exRectVol, show a = y₁ from ha]
      have h01 := hupper hx₁ ha_x₁ ha_nn hab le_rfl
      have h02 := hupper hx₁ ha_x₁ hb_nn hb_y₂ hab
      have h10 := hlower ha_nn hab hy₁ ha_y₁ le_rfl
      have h11 := hdiag ha_nn hab
      have h12 := hupper ha_nn hab hb_nn hb_y₂ le_rfl
      have h20 := hlower hb_nn hb_x₂ hy₁ ha_y₁ hab
      have h21 := hlower hb_nn hb_x₂ ha_nn hab le_rfl
      have h22 : 0 ≤ exRectVol F b x₂ b y₂ := by
        rcases min_cases x₂ y₂ with ⟨hb, _⟩ | ⟨hb, _⟩
        · simp [exRectVol, show b = x₂ from hb]
        · simp [exRectVol, show b = y₂ from hb]
      linarith

private lemma mulinacciGenWeakLmp_swap' (α γ₁ γ₂ α₁ α₂ lam x y : ℝ) :
    mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y =
      mulinacciGenWeakLmp α γ₂ γ₁ α₂ α₁ lam y x := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · simp [mulinacciGenWeakLmp_def, hyx.le, not_le.mpr hyx]
  · simp [mulinacciGenWeakLmp_def]
  · simp [mulinacciGenWeakLmp_def, not_le.mpr hxy, hxy.le]

private lemma isStrictBivariateSurvival_comp_mono {G : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hG : IsStrictBivariateSurvival G) (hcont : ContinuousOn h (Set.Ioi 0))
    (h1 : h 1 = 1) (hpos : ∀ ⦃u⦄, 0 < u → 0 < h u) (hmono : StrictMonoOn h (Set.Ioi 0))
    (htend : Tendsto h (𝓝[>] 0) (𝓝 0))
    (hrect : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ →
      0 ≤ exRectVol (fun x y ↦ h (G x y)) x₁ x₂ y₁ y₂) :
    IsStrictBivariateSurvival (fun x y ↦ h (G x y)) where
  continuousOn := hcont.comp hG.continuousOn fun p hp ↦ hG.pos hp.1 hp.2
  zero_zero := by simp [hG.zero_zero, h1]
  pos _ _ hx hy := hpos (hG.pos hx hy)
  strictAnti_left _ hy _ hx₁ _ hx₂ hlt :=
    hmono (hG.pos hx₂ hy) (hG.pos hx₁ hy) (hG.strictAnti_left hy hx₁ hx₂ hlt)
  strictAnti_right _ hx _ hy₁ _ hy₂ hlt :=
    hmono (hG.pos hx hy₂) (hG.pos hx hy₁) (hG.strictAnti_right hx hy₁ hy₂ hlt)
  tendsto_left _ hy := htend.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hG.tendsto_left hy)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ hG.pos hx hy))
  tendsto_right _ hx := htend.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hG.tendsto_right hx)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hy ↦ hG.pos hx hy))
  rectVol_nonneg _ _ _ _ hx₁ hx hy₁ hy := hrect hx₁ hx hy₁ hy

private lemma mul_exp_neg_antitoneOn {ξ : ℝ} (hξ : 1 ≤ ξ) :
    AntitoneOn (fun t : ℝ ↦ t * Real.exp (-ξ * (t - 1))) (Set.Ici 1) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s * Real.exp (-ξ * (s - 1)))
      ((1 - ξ * t) * Real.exp (-ξ * (t - 1))) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ -ξ * (s - 1)) (-ξ) t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul (-ξ)
    exact ((hasDerivAt_id t).mul hlin.exp).congr_deriv (by simp [id]; ring)
  refine antitoneOn_of_deriv_nonpos (convex_Ici (1 : ℝ))
    (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  have ht1 : 1 ≤ t := interior_subset ht
  rw [(hd t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le

private lemma gompertzMulinacci_rectVol_lower {ξ α γ₁ γ₂ α₁ α₂ lam x₁ x₂ y₁ y₂ : ℝ}
    (hξ : 1 ≤ ξ) (hα : 0 < α) (hγ₁ : 0 < γ₁) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hlam₁ : γ₁ / α ≤ lam) (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂)
    (hyx : y₂ ≤ x₁) :
    0 ≤ exRectVol (gompertzMulinacciSurvival ξ α γ₁ γ₂ α₁ α₂ lam) x₁ x₂ y₁ y₂ := by
  let u : ℝ → ℝ → ℝ := fun x y ↦ α₁ * Real.exp (γ₁ * y) + (1 - α₁) * Real.exp (γ₁ * x)
  let v : ℝ → ℝ → ℝ := fun x y ↦ Real.exp ((lam - γ₁ / α) * y) * u x y ^ (1 / α)
  let F₁ : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-ξ * (v x y - 1))
  have hu_pos : ∀ x y, 0 < u x y := fun x y ↦
    add_pos (mul_pos hα₁0 (Real.exp_pos _)) (mul_pos (sub_pos.mpr hα₁1) (Real.exp_pos _))
  have heq : ∀ {x y : ℝ}, y ≤ x → gompertzMulinacciSurvival ξ α γ₁ γ₂ α₁ α₂ lam x y = F₁ x y := by
    intro x y hle
    rw [gompertzMulinacciSurvival, gompertzGen, mulinacciGenWeakLmp_def]
    simp only [hle, ↓reduceIte, F₁, v, u]
    have hb_pos : 0 < α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y)) :=
      add_pos hα₁0 (mul_pos (sub_pos.mpr hα₁1) (Real.exp_pos _))
    have hfac : α₁ * Real.exp (γ₁ * y) + (1 - α₁) * Real.exp (γ₁ * x) =
        Real.exp (γ₁ * y) * (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) := by
      have hex : Real.exp (γ₁ * x) = Real.exp (γ₁ * y) * Real.exp (γ₁ * (x - y)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hex]; ring
    congr 2
    rw [mul_inv, ← Real.exp_neg, show -(-lam * y) = lam * y by ring,
      ← Real.rpow_neg hb_pos.le, show -(-1 / α) = 1 / α by ring, hfac,
      Real.mul_rpow (Real.exp_pos _).le hb_pos.le, ← mul_assoc, ← Real.exp_mul, ← Real.exp_add]
    congr 2; congr 1; field_simp [hα.ne']; ring
  let g : ℝ → ℝ → ℝ := fun x y ↦
    -(ξ * ((1 - α₁) * γ₁ / α) * Real.exp (γ₁ * x)) *
      ((v x y * Real.exp (-ξ * (v x y - 1))) * (u x y)⁻¹)
  have hderiv : ∀ y x, HasDerivAt (fun w ↦ F₁ w y) (g x y) x := by
    intro y x
    have hu_d : HasDerivAt (fun w ↦ u w y) ((1 - α₁) * (Real.exp (γ₁ * x) * γ₁)) x := by
      have hl : HasDerivAt (fun w : ℝ ↦ γ₁ * w) γ₁ x := by
        simpa using (hasDerivAt_id x).const_mul γ₁
      exact (hl.exp.const_mul (1 - α₁)).const_add (α₁ * Real.exp (γ₁ * y))
    have hv_d := (hu_d.rpow_const (p := 1 / α) (Or.inl (hu_pos x y).ne')).const_mul
      (Real.exp ((lam - γ₁ / α) * y))
    have hF_d := ((hv_d.sub_const 1).const_mul (-ξ)).exp
    refine hF_d.congr_deriv ?_
    have hrpow : u x y ^ (1 / α - 1) = u x y ^ (1 / α) / u x y :=
      Real.rpow_sub_one (hu_pos x y).ne' (1 / α)
    dsimp only [g, v]
    rw [hrpow, div_eq_mul_inv]
    ring
  have hmono : MonotoneOn (fun x ↦ F₁ x y₂ - F₁ x y₁) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (continuous_iff_continuousAt.mpr fun x ↦
        ((hderiv y₂ x).sub (hderiv y₁ x)).continuousAt).continuousOn
      (fun x _ ↦ ((hderiv y₂ x).sub (hderiv y₁ x)).differentiableAt.differentiableWithinAt)
      fun x hx_int ↦ ?_
    have hx_nn : 0 ≤ x := interior_subset hx_int
    have hd_eq : deriv (fun w ↦ F₁ w y₂ - F₁ w y₁) x = g x y₂ - g x y₁ :=
      ((hderiv y₂ x).sub (hderiv y₁ x)).deriv
    rw [hd_eq]
    have hu1_ge : 1 ≤ u x y₁ := by
      have h1 : 1 ≤ Real.exp (γ₁ * y₁) := Real.one_le_exp (mul_nonneg hγ₁.le hy₁)
      have h2 : 1 ≤ Real.exp (γ₁ * x) := Real.one_le_exp (mul_nonneg hγ₁.le hx_nn)
      dsimp only [u]; nlinarith
    have hu_le : u x y₁ ≤ u x y₂ := by
      dsimp only [u]
      have := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hγ₁.le)) hα₁0.le
      linarith
    have hv1_ge : 1 ≤ v x y₁ := by
      have h1 : 1 ≤ Real.exp ((lam - γ₁ / α) * y₁) :=
        Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hlam₁) hy₁)
      have h2 : 1 ≤ u x y₁ ^ (1 / α) := Real.one_le_rpow hu1_ge (one_div_nonneg.mpr hα.le)
      dsimp only [v]; nlinarith
    have hv_le : v x y₁ ≤ v x y₂ := by
      have h1 : Real.exp ((lam - γ₁ / α) * y₁) ≤ Real.exp ((lam - γ₁ / α) * y₂) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hlam₁))
      have h2 : u x y₁ ^ (1 / α) ≤ u x y₂ ^ (1 / α) :=
        Real.rpow_le_rpow (hu_pos x y₁).le hu_le (one_div_nonneg.mpr hα.le)
      dsimp only [v]
      exact mul_le_mul h1 h2 (Real.rpow_pos_of_pos (hu_pos x y₁) _).le (Real.exp_pos _).le
    have hanti : v x y₂ * Real.exp (-ξ * (v x y₂ - 1)) ≤
        v x y₁ * Real.exp (-ξ * (v x y₁ - 1)) :=
      mul_exp_neg_antitoneOn hξ (Set.mem_Ici.mpr hv1_ge)
        (Set.mem_Ici.mpr (hv1_ge.trans hv_le)) hv_le
    have hinv_le : (u x y₂)⁻¹ ≤ (u x y₁)⁻¹ := (inv_le_inv₀ (hu_pos x y₂) (hu_pos x y₁)).mpr hu_le
    have hprod_le : (v x y₂ * Real.exp (-ξ * (v x y₂ - 1))) * (u x y₂)⁻¹ ≤
        (v x y₁ * Real.exp (-ξ * (v x y₁ - 1))) * (u x y₁)⁻¹ :=
      mul_le_mul hanti hinv_le (inv_nonneg.mpr (hu_pos x y₂).le)
        (mul_nonneg (zero_le_one.trans hv1_ge) (Real.exp_pos _).le)
    have hc_nn : 0 ≤ ξ * ((1 - α₁) * γ₁ / α) * Real.exp (γ₁ * x) :=
      mul_nonneg (mul_nonneg (by linarith)
        (div_nonneg (mul_nonneg (sub_pos.mpr hα₁1).le hγ₁.le) hα.le)) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hprod_le hc_nn
    dsimp only [g]; linarith
  have hm := hmono (Set.mem_Ici.mpr hx₁) (Set.mem_Ici.mpr (hx₁.trans hx)) hx
  simp only [exRectVol, heq (hyx.trans hx), heq ((hy.trans hyx).trans hx),
    heq hyx, heq (hy.trans hyx)]
  linarith

private lemma mulinacciGenWeakLmp_shift (α γ₁ γ₂ α₁ α₂ lam a x y : ℝ) :
    mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam (x + a) (y + a) =
      Real.exp (-lam * a) * mulinacciGenWeakLmp α γ₁ γ₂ α₁ α₂ lam x y := by
  by_cases hyx : y ≤ x
  · have hyxa : y + a ≤ x + a := add_le_add hyx le_rfl
    simp only [mulinacciGenWeakLmp_def, hyx, hyxa, ↓reduceIte, add_sub_add_right_eq_sub]
    rw [show Real.exp (-lam * (y + a)) = Real.exp (-lam * a) * Real.exp (-lam * y) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  · have hyxa : ¬(y + a ≤ x + a) := fun h ↦ hyx (le_of_add_le_add_right h)
    simp only [mulinacciGenWeakLmp_def, hyx, hyxa, ↓reduceIte, add_sub_add_right_eq_sub]
    rw [show Real.exp (-lam * (x + a)) = Real.exp (-lam * a) * Real.exp (-lam * x) by
      rw [← Real.exp_add]; congr 1; ring]
    ring

private lemma gompertz_diag_term_deriv_ge {ξ' α γ α_i lam : ℝ}
    (hξ' : 1 ≤ ξ') (hα : 0 < α) (hγ : 0 < γ) (h0 : 0 < α_i) (h1 : α_i < 1)
    (hlam : γ / α ≤ lam) (d : ℝ) :
    ∃ D : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.exp (-ξ' * ((α_i + (1 - α_i) * Real.exp (γ * s)) ^ (1 / α) - 1)))
        (-D) d ∧
      (0 ≤ d →
        ((1 - α_i) * γ / α) *
          (ξ' * Real.exp (lam * d) * Real.exp (-ξ' * (Real.exp (lam * d) - 1))) ≤ D) := by
  let b : ℝ → ℝ := fun s ↦ α_i + (1 - α_i) * Real.exp (γ * s)
  let w : ℝ → ℝ := fun s ↦ b s ^ (1 / α)
  have hb_pos : ∀ s, 0 < b s := fun s ↦ add_pos h0 (mul_pos (sub_pos.mpr h1) (Real.exp_pos _))
  let D : ℝ := ξ' * (((1 - α_i) * γ / α) * (Real.exp (γ * d) / b d)) *
    (w d * Real.exp (-ξ' * (w d - 1)))
  refine ⟨D, ?_, fun hd ↦ ?_⟩
  · have hb_d : HasDerivAt b ((1 - α_i) * (Real.exp (γ * d) * γ)) d := by
      have hl : HasDerivAt (fun s : ℝ ↦ γ * s) γ d := by
        simpa using (hasDerivAt_id d).const_mul γ
      exact (hl.exp.const_mul (1 - α_i)).const_add α_i
    have hw_d := hb_d.rpow_const (p := 1 / α) (Or.inl (hb_pos d).ne')
    refine (((hw_d.sub_const 1).const_mul (-ξ')).exp).congr_deriv ?_
    have hrpow : b d ^ (1 / α - 1) = w d / b d := Real.rpow_sub_one (hb_pos d).ne' (1 / α)
    dsimp only [D]; rw [hrpow]; ring
  · have hexp_ge : 1 ≤ Real.exp (γ * d) := Real.one_le_exp (mul_nonneg hγ.le hd)
    have hb_ge1 : 1 ≤ b d := by dsimp only [b]; nlinarith
    have hb_le_exp : b d ≤ Real.exp (γ * d) := by dsimp only [b]; nlinarith
    have hratio_ge : 1 ≤ Real.exp (γ * d) / b d := (one_le_div (hb_pos d)).mpr hb_le_exp
    have hw_ge1 : 1 ≤ w d := Real.one_le_rpow hb_ge1 (one_div_nonneg.mpr hα.le)
    have hw_le : w d ≤ Real.exp (lam * d) := by
      calc w d ≤ Real.exp (γ * d) ^ (1 / α) :=
            Real.rpow_le_rpow (hb_pos d).le hb_le_exp (one_div_nonneg.mpr hα.le)
        _ = Real.exp ((γ / α) * d) := by rw [← Real.exp_mul]; congr 1; ring
        _ ≤ Real.exp (lam * d) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam hd)
    have hanti : Real.exp (lam * d) * Real.exp (-ξ' * (Real.exp (lam * d) - 1)) ≤
        w d * Real.exp (-ξ' * (w d - 1)) :=
      mul_exp_neg_antitoneOn hξ' (Set.mem_Ici.mpr hw_ge1)
        (Set.mem_Ici.mpr (hw_ge1.trans hw_le)) hw_le
    have hc_nn : 0 ≤ (1 - α_i) * γ / α :=
      div_nonneg (mul_nonneg (sub_pos.mpr h1).le hγ.le) hα.le
    have hξ'_nn : 0 ≤ ξ' := by linarith
    dsimp only [D]
    calc ((1 - α_i) * γ / α) *
            (ξ' * Real.exp (lam * d) * Real.exp (-ξ' * (Real.exp (lam * d) - 1)))
        = ξ' * (((1 - α_i) * γ / α) * 1) *
            (Real.exp (lam * d) * Real.exp (-ξ' * (Real.exp (lam * d) - 1))) := by ring
      _ ≤ ξ' * (((1 - α_i) * γ / α) * (Real.exp (γ * d) / b d)) *
            (w d * Real.exp (-ξ' * (w d - 1))) := by gcongr

private lemma gompertzMulinacci_rectVol_diag {ξ α γ₁ γ₂ α₁ α₂ lam a b : ℝ}
    (hξ : 1 ≤ ξ) (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    (hlam₁ : γ₁ / α ≤ lam) (hlam₂ : γ₂ / α ≤ lam)
    (hlam_hi : lam ≤ (1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂))) (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ exRectVol (gompertzMulinacciSurvival ξ α γ₁ γ₂ α₁ α₂ lam) a b a b := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos hγ₁ hα) hlam₁
  let ξ' : ℝ := ξ * Real.exp (lam * a)
  have hξ'_ge : 1 ≤ ξ' := by
    have : 1 ≤ Real.exp (lam * a) := Real.one_le_exp (mul_nonneg hlam_pos.le ha)
    dsimp only [ξ']; nlinarith
  let φ : ℝ → ℝ := fun d ↦
    Real.exp (-ξ' * (Real.exp (lam * d) - 1)) + 1 -
      Real.exp (-ξ' * ((α₁ + (1 - α₁) * Real.exp (γ₁ * d)) ^ (1 / α) - 1)) -
      Real.exp (-ξ' * ((α₂ + (1 - α₂) * Real.exp (γ₂ * d)) ^ (1 / α) - 1))
  have hdiag_d : ∀ d : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-ξ' * (Real.exp (lam * s) - 1)))
      (-lam * (ξ' * Real.exp (lam * d) * Real.exp (-ξ' * (Real.exp (lam * d) - 1)))) d := by
    intro d
    have hl : HasDerivAt (fun s : ℝ ↦ lam * s) lam d := by
      simpa using (hasDerivAt_id d).const_mul lam
    refine (((hl.exp.sub_const 1).const_mul (-ξ')).exp).congr_deriv ?_; ring
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · refine (continuous_iff_continuousAt.mpr fun d ↦ ?_).continuousOn
      obtain ⟨_, hD₁, _⟩ := gompertz_diag_term_deriv_ge hξ'_ge hα hγ₁ hα₁0 hα₁1 hlam₁ d
      obtain ⟨_, hD₂, _⟩ := gompertz_diag_term_deriv_ge hξ'_ge hα hγ₂ hα₂0 hα₂1 hlam₂ d
      exact ((((hdiag_d d).add_const 1).sub hD₁).sub hD₂).continuousAt
    · intro d _
      obtain ⟨_, hD₁, _⟩ := gompertz_diag_term_deriv_ge hξ'_ge hα hγ₁ hα₁0 hα₁1 hlam₁ d
      obtain ⟨_, hD₂, _⟩ := gompertz_diag_term_deriv_ge hξ'_ge hα hγ₂ hα₂0 hα₂1 hlam₂ d
      exact ((((hdiag_d d).add_const 1).sub hD₁).sub hD₂).differentiableAt.differentiableWithinAt
    · intro d hd
      have hd_nn : 0 ≤ d := interior_subset hd
      obtain ⟨D₁, hD₁, hge₁⟩ := gompertz_diag_term_deriv_ge hξ'_ge hα hγ₁ hα₁0 hα₁1 hlam₁ d
      obtain ⟨D₂, hD₂, hge₂⟩ := gompertz_diag_term_deriv_ge hξ'_ge hα hγ₂ hα₂0 hα₂1 hlam₂ d
      have hd_eq : deriv φ d =
          -lam * (ξ' * Real.exp (lam * d) * Real.exp (-ξ' * (Real.exp (lam * d) - 1))) -
            (-D₁) - (-D₂) :=
        ((((hdiag_d d).add_const 1).sub hD₁).sub hD₂).deriv
      rw [hd_eq]
      have hfactor_nn :
          0 ≤ ξ' * Real.exp (lam * d) * Real.exp (-ξ' * (Real.exp (lam * d) - 1)) := by
        have : 0 ≤ ξ' := by linarith
        positivity
      have hupper : lam ≤ (1 - α₁) * γ₁ / α + (1 - α₂) * γ₂ / α := by
        linarith [show (1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂)) =
          (1 - α₁) * γ₁ / α + (1 - α₂) * γ₂ / α by ring]
      nlinarith [hge₁ hd_nn, hge₂ hd_nn]
  have hφ_nn : 0 ≤ φ (b - a) := by
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [← hφ0]
    exact hφ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (sub_nonneg.mpr hab))
      (sub_nonneg.mpr hab)
  have hshift : ∀ x y : ℝ,
      gompertzMulinacciSurvival ξ α γ₁ γ₂ α₁ α₂ lam (x + a) (y + a) =
        Real.exp (-ξ * (Real.exp (lam * a) - 1)) *
          gompertzMulinacciSurvival ξ' α γ₁ γ₂ α₁ α₂ lam x y := by
    intro x y
    rw [gompertzMulinacciSurvival, gompertzMulinacciSurvival, gompertzGen, gompertzGen,
      ← Real.exp_add, mulinacciGenWeakLmp_shift, mul_inv, ← Real.exp_neg,
      show -(-lam * a) = lam * a by ring]
    congr 1; dsimp only [ξ']; ring
  have hvol_eq : exRectVol (gompertzMulinacciSurvival ξ α γ₁ γ₂ α₁ α₂ lam) a b a b =
      Real.exp (-ξ * (Real.exp (lam * a) - 1)) * φ (b - a) := by
    have hbb := hshift (b - a) (b - a); have hba := hshift (b - a) 0
    have hab' := hshift 0 (b - a); have haa := hshift 0 0
    simp only [sub_add_cancel, zero_add] at hbb hba hab' haa
    have h1 : gompertzMulinacciSurvival ξ' α γ₁ γ₂ α₁ α₂ lam (b - a) (b - a) =
        Real.exp (-ξ' * (Real.exp (lam * (b - a)) - 1)) := by
      rw [gompertzMulinacciSurvival_eq_ite hα₁0 hα₁1 hα₂0 hα₂1]; simp
    have h2 : gompertzMulinacciSurvival ξ' α γ₁ γ₂ α₁ α₂ lam (b - a) 0 =
        Real.exp (-ξ' * ((α₁ + (1 - α₁) * Real.exp (γ₁ * (b - a))) ^ (1 / α) - 1)) := by
      rw [gompertzMulinacciSurvival_eq_ite hα₁0 hα₁1 hα₂0 hα₂1]
      simp only [sub_nonneg.mpr hab, ↓reduceIte, mul_zero, Real.exp_zero, one_mul, sub_zero]
      congr 4; ring
    have h3 : gompertzMulinacciSurvival ξ' α γ₁ γ₂ α₁ α₂ lam 0 (b - a) =
        Real.exp (-ξ' * ((α₂ + (1 - α₂) * Real.exp (γ₂ * (b - a))) ^ (1 / α) - 1)) := by
      rw [gompertzMulinacciSurvival_eq_ite hα₁0 hα₁1 hα₂0 hα₂1]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · simp only [not_le.mpr (sub_pos.mpr hlt), ↓reduceIte, mul_zero, Real.exp_zero, one_mul,
          sub_zero]
        congr 4; ring
    have h4 : gompertzMulinacciSurvival ξ' α γ₁ γ₂ α₁ α₂ lam 0 0 = 1 := by
      rw [gompertzMulinacciSurvival_eq_ite hα₁0 hα₁1 hα₂0 hα₂1]; simp
    simp only [exRectVol, hbb, hba, hab', haa, h1, h2, h3, h4, φ]; ring
  rw [hvol_eq]
  exact mul_nonneg (Real.exp_pos _).le hφ_nn

/-- **Example 5.2 bivariate survival validity** (`\label{MO15}`, line 593):
`gompertzMulinacciSurvival` is a strict bivariate survival function whenever `1 ≤ ξ` and
`(1 / α) * max γ₁ γ₂ ≤ lam ≤ (1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂))`. -/
theorem isStrictBivariateSurvival_gompertzMulinacciSurvival {ξ α γ₁ γ₂ α₁ α₂ lam : ℝ}
    (hξ : 1 ≤ ξ) (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    (hlam_lo : (1 / α) * max γ₁ γ₂ ≤ lam)
    (hlam_hi : lam ≤ (1 / α) * (γ₁ * (1 - α₁) + γ₂ * (1 - α₂))) :
    IsStrictBivariateSurvival (gompertzMulinacciSurvival ξ α γ₁ γ₂ α₁ α₂ lam) := by
  have hG := (isStrictBivariateSurvival_mulinacciGenWeakLmp_iff hα hγ₁ hγ₂ hα₁0 hα₁1 hα₂0 hα₂1
    ).mpr ⟨hlam_lo, hlam_hi⟩
  have hξ_pos : 0 < ξ := by linarith
  have hlam₁ : γ₁ / α ≤ lam := by
    have := mul_le_mul_of_nonneg_left (le_max_left γ₁ γ₂) (one_div_nonneg.mpr hα.le)
    linarith [show γ₁ / α = (1 / α) * γ₁ by ring]
  have hlam₂ : γ₂ / α ≤ lam := by
    have := mul_le_mul_of_nonneg_left (le_max_right γ₁ γ₂) (one_div_nonneg.mpr hα.le)
    linarith [show γ₂ / α = (1 / α) * γ₂ by ring]
  have hh_mono : StrictMonoOn (gompertzGen ξ) (Set.Ioi 0) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    rw [gompertzGen, gompertzGen, Real.exp_lt_exp]
    have hinv : u₂⁻¹ < u₁⁻¹ := (inv_lt_inv₀ hu₂ hu₁).mpr hlt
    nlinarith
  have hh_tend : Tendsto (gompertzGen ξ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u⁻¹ - 1) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun u : ℝ ↦ -ξ * (u⁻¹ - 1)) (𝓝[>] 0) atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hξ_pos) h1
    exact Real.tendsto_exp_atBot.comp h2
  refine isStrictBivariateSurvival_comp_mono hG
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((continuousOn_inv₀.mono fun u hu ↦ (Set.mem_Ioi.mp hu).ne').sub continuousOn_const)))
    (by simp [gompertzGen]) (fun _ _ ↦ Real.exp_pos _) hh_mono hh_tend
    fun x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy ↦ ?_
  refine exRectVol_nonneg_of_diag_split ?_ ?_ ?_ hx₁ hx hy₁ hy
  · exact fun _ _ _ _ ha hab hc hcd hda ↦
      gompertzMulinacci_rectVol_lower hξ hα hγ₁ hα₁0 hα₁1 hlam₁ ha hab hc hcd hda
  · intro a b c d ha hab hc hcd hbc
    have hlow := gompertzMulinacci_rectVol_lower (γ₂ := γ₁) (α₂ := α₁)
      hξ hα hγ₂ hα₂0 hα₂1 hlam₂ hc hcd ha hab hbc
    simp only [exRectVol, gompertzMulinacciSurvival] at hlow ⊢
    rw [mulinacciGenWeakLmp_swap' α γ₁ γ₂ α₁ α₂ lam b d,
      mulinacciGenWeakLmp_swap' α γ₁ γ₂ α₁ α₂ lam b c,
      mulinacciGenWeakLmp_swap' α γ₁ γ₂ α₁ α₂ lam a d,
      mulinacciGenWeakLmp_swap' α γ₁ γ₂ α₁ α₂ lam a c]
    linarith
  · exact fun _ _ ha hab ↦
      gompertzMulinacci_rectVol_diag hξ hα hγ₁ hγ₂ hα₁0 hα₁1 hα₂0 hα₂1 hlam₁ hlam₂ hlam_hi ha hab

/-- Marshall–Olkin (2015) bivariate Gompertz survival (`\label{MO2015}`, lines 102–108). -/
def mo2015GompertzSurvival (lam lam₁ lam₂ ξ ξ₁ ξ₂ x y : ℝ) : ℝ :=
  if y ≤ x then
    Real.exp (-ξ * (Real.exp (lam * y) - 1) -
      Real.exp (lam * y) * ξ₁ * (Real.exp (lam₁ * (x - y)) - 1))
  else
    Real.exp (-ξ * (Real.exp (lam * x) - 1) -
      Real.exp (lam * x) * ξ₂ * (Real.exp (lam₂ * (y - x)) - 1))

/-- Specialization `α = 1`, `γ_i = λ_i`, `ξ_i = ξ(1 - α_i)` to `mo2015GompertzSurvival`
(line 596). -/
theorem gompertzMulinacciSurvival_spec_mo2015 {lam lam₁ lam₂ ξ α₁ α₂ x y : ℝ}
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) :
    gompertzMulinacciSurvival ξ 1 lam₁ lam₂ α₁ α₂ lam x y =
      mo2015GompertzSurvival lam lam₁ lam₂ ξ (ξ * (1 - α₁)) (ξ * (1 - α₂)) x y := by
  rw [gompertzMulinacciSurvival_eq_ite hα₁0 hα₁1 hα₂0 hα₂1, mo2015GompertzSurvival]
  simp only [div_one, Real.rpow_one]; split_ifs <;> · congr 1; ring

/-- **Example 5.2 specialization admissibility** (line 596, with repaired `λ₂ (ξ₂ - 1)`):
under `α = 1`, `λ_i = γ_i`, `ξ_i = ξ(1 - α_i)` with `1 ≤ ξ` and
`max λ₁ λ₂ ≤ λ ≤ λ₁(1 - α₁) + λ₂(1 - α₂)`, the Marshall–Olkin (2015) admissibility inequalities
all hold. -/
theorem mo2015_admissible_of_mulinacci {lam lam₁ lam₂ ξ α₁ α₂ : ℝ}
    (hξ : 1 ≤ ξ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂)
    (hlam_lo : max lam₁ lam₂ ≤ lam)
    (hlam_hi : lam ≤ lam₁ * (1 - α₁) + lam₂ * (1 - α₂)) :
    let ξ₁ := ξ * (1 - α₁)
    let ξ₂ := ξ * (1 - α₂)
    max lam₁ lam₂ ≤ lam ∧
      max (lam₁ * (ξ₁ - 1)) (lam₂ * (ξ₂ - 1)) ≤ lam * (ξ - 1) ∧
      lam * ξ ≤ lam₁ * ξ₁ + lam₂ * ξ₂ := by
  have h1 : lam₁ ≤ lam := (le_max_left lam₁ lam₂).trans hlam_lo
  have h2 : lam₂ ≤ lam := (le_max_right lam₁ lam₂).trans hlam_lo
  refine ⟨hlam_lo, max_le ?_ ?_, by nlinarith⟩
  · have hle₁ : lam₁ * (ξ * (1 - α₁) - 1) ≤ lam₁ * (ξ - 1) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hlam₁.le
    have hle₂ : lam₁ * (ξ - 1) ≤ lam * (ξ - 1) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith
  · have hle₁ : lam₂ * (ξ * (1 - α₂) - 1) ≤ lam₂ * (ξ - 1) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hlam₂.le
    have hle₂ : lam₂ * (ξ - 1) ≤ lam * (ξ - 1) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    linarith

/-- **Example 5.2 Marshall–Olkin (2015) strict bivariate survival validity** (line 596):
`mo2015GompertzSurvival` is a strict bivariate survival function whenever `1 ≤ ξ`,
`0 < ξ_i < ξ`, `max λ₁ λ₂ ≤ λ`, and `λ ξ ≤ λ₁ ξ₁ + λ₂ ξ₂`. -/
theorem isStrictBivariateSurvival_mo2015GompertzSurvival {lam lam₁ lam₂ ξ ξ₁ ξ₂ : ℝ}
    (hξ : 1 ≤ ξ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hξ₁0 : 0 < ξ₁) (hξ₁_lt : ξ₁ < ξ) (hξ₂0 : 0 < ξ₂) (hξ₂_lt : ξ₂ < ξ)
    (hlam_lo : max lam₁ lam₂ ≤ lam) (hlam_hi : lam * ξ ≤ lam₁ * ξ₁ + lam₂ * ξ₂) :
    IsStrictBivariateSurvival (mo2015GompertzSurvival lam lam₁ lam₂ ξ ξ₁ ξ₂) := by
  have hξ_pos : 0 < ξ := by linarith
  have hα₁0 : 0 < 1 - ξ₁ / ξ := sub_pos.mpr ((div_lt_one hξ_pos).mpr hξ₁_lt)
  have hα₁1 : 1 - ξ₁ / ξ < 1 := sub_lt_self 1 (div_pos hξ₁0 hξ_pos)
  have hα₂0 : 0 < 1 - ξ₂ / ξ := sub_pos.mpr ((div_lt_one hξ_pos).mpr hξ₂_lt)
  have hα₂1 : 1 - ξ₂ / ξ < 1 := sub_lt_self 1 (div_pos hξ₂0 hξ_pos)
  have hhi : lam ≤ (1 / (1 : ℝ)) * (lam₁ * (1 - (1 - ξ₁ / ξ)) + lam₂ * (1 - (1 - ξ₂ / ξ))) := by
    rw [div_one, one_mul, sub_sub_cancel, sub_sub_cancel]
    have hmul : lam * ξ ≤ (lam₁ * (ξ₁ / ξ) + lam₂ * (ξ₂ / ξ)) * ξ := by
      have : (lam₁ * (ξ₁ / ξ) + lam₂ * (ξ₂ / ξ)) * ξ = lam₁ * ξ₁ + lam₂ * ξ₂ := by
        field_simp [hξ_pos.ne']
      linarith
    exact le_of_mul_le_mul_right hmul hξ_pos
  have hsurv := isStrictBivariateSurvival_gompertzMulinacciSurvival hξ one_pos hlam₁ hlam₂
    hα₁0 hα₁1 hα₂0 hα₂1 (by simpa using hlam_lo) hhi
  have heq : gompertzMulinacciSurvival ξ 1 lam₁ lam₂ (1 - ξ₁ / ξ) (1 - ξ₂ / ξ) lam =
      mo2015GompertzSurvival lam lam₁ lam₂ ξ ξ₁ ξ₂ := by
    funext x y
    rw [gompertzMulinacciSurvival_spec_mo2015 hα₁0 hα₁1 hα₂0 hα₂1,
      sub_sub_cancel, sub_sub_cancel, mul_div_cancel₀ _ hξ_pos.ne', mul_div_cancel₀ _ hξ_pos.ne']
  exact heq ▸ hsurv

/-- Residual survival `\bar F_t(x, y)` of `mo2015GompertzSurvival` (`\label{MO_app}`,
lines 598–603, with repaired `y - x` on `x < y`). -/
def mo2015ResidualSurvival (lam lam₁ lam₂ ξ ξ₁ ξ₂ t x y : ℝ) : ℝ :=
  if y ≤ x then
    Real.exp (-Real.exp (lam * t) *
      (ξ₁ * Real.exp (lam * y) * (Real.exp (lam₁ * (x - y)) - 1) + ξ * (Real.exp (lam * y) - 1)))
  else
    Real.exp (-Real.exp (lam * t) *
      (ξ₂ * Real.exp (lam * x) * (Real.exp (lam₂ * (y - x)) - 1) + ξ * (Real.exp (lam * x) - 1)))

/-- **Example 5.2 residual survival** (`\label{MO_app}`): `weakBivariateResidualSurvival` of
`mo2015GompertzSurvival` equals `mo2015ResidualSurvival`. -/
theorem weakBivariateResidualSurvival_mo2015 (lam lam₁ lam₂ ξ ξ₁ ξ₂ t x y : ℝ) :
    weakBivariateResidualSurvival (mo2015GompertzSurvival lam lam₁ lam₂ ξ ξ₁ ξ₂) t x y =
      mo2015ResidualSurvival lam lam₁ lam₂ ξ ξ₁ ξ₂ t x y := by
  rw [weakBivariateResidualSurvival_def, mo2015GompertzSurvival, mo2015GompertzSurvival,
    mo2015ResidualSurvival]
  simp only [le_refl, ↓reduceIte, sub_self, mul_zero, Real.exp_zero]
  simp only [add_le_add_iff_right, add_sub_add_right_eq_sub]
  split_ifs
  · rw [← Real.exp_sub]; congr 1
    rw [show Real.exp (lam * (y + t)) = Real.exp (lam * t) * Real.exp (lam * y) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  · rw [← Real.exp_sub]; congr 1
    rw [show Real.exp (lam * (x + t)) = Real.exp (lam * t) * Real.exp (lam * x) by
      rw [← Real.exp_add]; congr 1; ring]
    ring

/-- Time-dependent Kendall distribution function `K_t(x)` for `mo2015GompertzSurvival`
(`\label{K_MO_2015}`, lines 608–613). -/
def mo2015KendallFun (lam lam₁ lam₂ ξ ξ₁ ξ₂ t x : ℝ) : ℝ :=
  let vt := 1 - (1 / ξ) * Real.exp (-t * lam) * Real.log x
  x * (1 - ξ * Real.exp (t * lam) * vt *
    (((lam₂ + lam₁) / lam - 2) * Real.log vt +
      (1 / lam) * (1 / vt - 1) * (lam₁ * (1 - ξ₁ / ξ) + lam₂ * (1 - ξ₂ / ξ))))

/-- **Example 5.2 Kendall function** (`\label{K_MO_2015}`): evaluation of
`timeDependentKendallFun` at rescaled time `lam * t` yields `mo2015KendallFun`. -/
theorem timeDependentKendallFun_mo2015 {lam lam₁ lam₂ ξ ξ₁ ξ₂ t x : ℝ}
    (hξ : 0 < ξ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    let h := gompertzGen ξ
    let hInv : ℝ → ℝ := fun y ↦ (1 - (1 / ξ) * Real.log y)⁻¹
    let h' : ℝ → ℝ := fun w ↦ gompertzGen ξ w * (ξ * w⁻¹ ^ 2)
    timeDependentKendallFun h hInv h' lam
      (mulinacciFisherClosed 1 lam₁ (1 - ξ₁ / ξ))
      (mulinacciFisherClosed 1 lam₂ (1 - ξ₂ / ξ)) (lam * t) x =
      mo2015KendallFun lam lam₁ lam₂ ξ ξ₁ ξ₂ t x := by
  intro h hInv h'
  let vt : ℝ := 1 - (1 / ξ) * Real.exp (-t * lam) * Real.log x
  have hvt_ge : 1 ≤ vt := by
    dsimp only [vt]
    have hlog_np : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (one_div_nonneg.mpr hξ.le) (Real.exp_pos (-t * lam)).le) hlog_np]
  have hvt_pos : 0 < vt := by linarith
  have hht : h (Real.exp (-(lam * t))) = Real.exp (-ξ * (Real.exp (t * lam) - 1)) := by
    dsimp only [h, gompertzGen]; rw [← Real.exp_neg, neg_neg, mul_comm lam t]
  have hlog_prod : Real.log (x * h (Real.exp (-(lam * t)))) =
      Real.log x - ξ * (Real.exp (t * lam) - 1) := by
    rw [hht, Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hmul : Real.exp (t * lam) * Real.exp (-t * lam) = 1 := by rw [← Real.exp_add]; simp
  let w : ℝ := hInv (x * h (Real.exp (-(lam * t))))
  have hw : w = hInv (x * h (Real.exp (-(lam * t)))) := rfl
  have hw_inv : w⁻¹ = Real.exp (t * lam) * vt := by
    dsimp only [w, hInv, vt]; rw [inv_inv, hlog_prod]
    calc 1 - (1 / ξ) * (Real.log x - ξ * (Real.exp (t * lam) - 1))
        = Real.exp (t * lam) - (1 / ξ) * (Real.exp (t * lam) * Real.exp (-t * lam)) *
            Real.log x := by
          rw [hmul]; field_simp [hξ.ne']; ring
      _ = Real.exp (t * lam) * (1 - (1 / ξ) * Real.exp (-t * lam) * Real.log x) := by ring
  have hw_pos : 0 < w := inv_pos.mp (by rw [hw_inv]; positivity)
  have hhw_val : gompertzGen ξ w = x * h (Real.exp (-(lam * t))) := by
    rw [gompertzGen, hw_inv]
    have harg : -ξ * (Real.exp (t * lam) * vt - 1) =
        Real.log x + -ξ * (Real.exp (t * lam) - 1) := by
      dsimp only [vt]
      calc -ξ * (Real.exp (t * lam) * (1 - (1 / ξ) * Real.exp (-t * lam) * Real.log x) - 1)
          = -ξ * (Real.exp (t * lam) - 1) +
              (Real.exp (t * lam) * Real.exp (-t * lam)) * Real.log x := by
            field_simp [hξ.ne']; ring
        _ = Real.log x + -ξ * (Real.exp (t * lam) - 1) := by rw [hmul, one_mul]; ring
    rw [harg, Real.exp_add, Real.exp_log hx0, hht]
  rw [timeDependentKendallFun_eq_shifted h hInv h' lam _ _ (lam * t) x hw hw_pos]
  have hv_eq : w / Real.exp (-(lam * t)) = vt⁻¹ := by
    apply inv_injective
    rw [inv_div, inv_inv, div_eq_mul_inv, hw_inv, ← mul_assoc, ← Real.exp_add,
      show -(lam * t) + t * lam = 0 by ring, Real.exp_zero, one_mul]
  have hlog_inv : Real.log vt⁻¹ = -Real.log vt := Real.log_inv vt
  have hlog_v : lam * t + Real.log w = -Real.log vt := by
    have h1 : lam * t + Real.log w = Real.log (w / Real.exp (-(lam * t))) := by
      rw [Real.log_div hw_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    rw [h1, hv_eq, hlog_inv]
  have hbracket : 2 * (lam * t + Real.log w) + (1 / lam) *
      (mulinacciFisherClosed 1 lam₁ (1 - ξ₁ / ξ) (w / Real.exp (-(lam * t))) +
        mulinacciFisherClosed 1 lam₂ (1 - ξ₂ / ξ) (w / Real.exp (-(lam * t)))) =
      ((lam₂ + lam₁) / lam - 2) * Real.log vt +
        (1 / lam) * (1 / vt - 1) * (lam₁ * (1 - ξ₁ / ξ) + lam₂ * (1 - ξ₂ / ξ)) := by
    rw [hlog_v, hv_eq, mulinacciFisherClosed_def, mulinacciFisherClosed_def, hlog_inv]
    simp only [one_pow, Real.rpow_one, one_mul, one_div]; ring
  have hhhw : h' w * w / h (Real.exp (-(lam * t))) = x * ξ * Real.exp (t * lam) * vt := by
    dsimp only [h']; rw [hhw_val]
    have hht_ne : h (Real.exp (-(lam * t))) ≠ 0 := by rw [hht]; exact (Real.exp_pos _).ne'
    have hw_sq : w⁻¹ ^ 2 * w = w⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
    calc x * h (Real.exp (-(lam * t))) * (ξ * w⁻¹ ^ 2) * w / h (Real.exp (-(lam * t)))
        = (x * h (Real.exp (-(lam * t))) / h (Real.exp (-(lam * t)))) *
            (ξ * (w⁻¹ ^ 2 * w)) := by ring
      _ = x * ξ * Real.exp (t * lam) * vt := by
          rw [mul_div_cancel_right₀ _ hht_ne, hw_sq, hw_inv]; ring
  rw [hbracket, hhhw, mo2015KendallFun]; dsimp only [vt]; ring

/-- **Sharp characterization for Example 5.2** (line 615): under `max(λ₁, λ₂) ≤ λ` and
`λ₁ ξ₁ + λ₂ ξ₂ ≥ λ ξ`, `K_t(x) ≥ x - x log x` on `(0, 1]` iff `λ₁ ξ₁ + λ₂ ξ₂ = λ ξ`. -/
theorem mo2015KendallFun_ge_indep_iff {lam lam₁ lam₂ ξ ξ₁ ξ₂ t : ℝ}
    (hlam : 0 < lam) (hξ : 0 < ξ)
    (hlam_max : max lam₁ lam₂ ≤ lam) (hxi_sum : lam * ξ ≤ lam₁ * ξ₁ + lam₂ * ξ₂) :
    (∀ x ∈ Set.Ioc (0 : ℝ) 1,
      x - x * Real.log x ≤ mo2015KendallFun lam lam₁ lam₂ ξ ξ₁ ξ₂ t x) ↔
      lam₁ * ξ₁ + lam₂ * ξ₂ = lam * ξ := by
  let c : ℝ := (1 / ξ) * Real.exp (-t * lam)
  let A : ℝ := (lam₂ + lam₁) / lam - 2
  let D : ℝ := 1 - (lam₁ * ξ₁ + lam₂ * ξ₂) / (lam * ξ)
  have hc_pos : 0 < c := mul_pos (one_div_pos.mpr hξ) (Real.exp_pos _)
  have hA_np : A ≤ 0 := by
    dsimp only [A]
    have h12 : lam₂ + lam₁ ≤ 2 * lam := by
      linarith [le_max_left lam₁ lam₂, le_max_right lam₁ lam₂]
    rw [sub_nonpos, div_le_iff₀ hlam]; linarith
  have hD_np : D ≤ 0 := by
    dsimp only [D]; rw [sub_nonpos, one_le_div (mul_pos hlam hξ)]; exact hxi_sum
  have hdiff_id : ∀ {x : ℝ}, 0 < x → x ≤ 1 →
      mo2015KendallFun lam lam₁ lam₂ ξ ξ₁ ξ₂ t x - (x - x * Real.log x) =
        x * (A * (-Real.log x - ((1 + c * (-Real.log x)) / c) *
          Real.log (1 + c * (-Real.log x))) + D * (-Real.log x)) := by
    intro x hx0 hx1
    let u : ℝ := -Real.log x
    have hu_nn : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)
    have hcu_pos : 0 < 1 + c * u := by nlinarith
    have hvt : 1 - (1 / ξ) * Real.exp (-t * lam) * Real.log x = 1 + c * u := by
      dsimp only [c, u]; ring
    have hξe : ξ * Real.exp (t * lam) = c⁻¹ := by
      dsimp only [c]
      rw [one_div, mul_inv, inv_inv, ← Real.exp_neg, show -(-t * lam) = t * lam by ring, mul_comm]
    have hsum : lam₁ * (1 - ξ₁ / ξ) + lam₂ * (1 - ξ₂ / ξ) = lam * (A + 2 - (1 - D)) := by
      dsimp only [A, D]; field_simp [hlam.ne', hξ.ne']; ring
    have hlogx : Real.log x = -u := by dsimp only [u]; ring
    rw [mo2015KendallFun]
    rw [show 1 - 1 / ξ * Real.exp (-t * lam) * Real.log x = 1 + c * u from hvt,
      hξe, hsum]
    have hlhs : x * (1 - c⁻¹ * (1 + c * u) * (A * Real.log (1 + c * u) +
        1 / lam * (1 / (1 + c * u) - 1) * (lam * (A + 2 - (1 - D))))) - (x - x * Real.log x) =
        x * (1 - c⁻¹ * (1 + c * u) * (A * Real.log (1 + c * u) +
          1 / lam * (1 / (1 + c * u) - 1) * (lam * (A + 2 - (1 - D)))) - (1 - (-u))) := by
      rw [hlogx]; ring
    have hsimp : 1 - c⁻¹ * (1 + c * u) * (A * Real.log (1 + c * u) +
        1 / lam * (1 / (1 + c * u) - 1) * (lam * (A + 2 - (1 - D)))) - (1 - (-u)) =
        A * (u - (1 + c * u) / c * Real.log (1 + c * u)) + D * u := by
      field_simp [hc_pos.ne', hlam.ne', hcu_pos.ne']; ring
    rw [hlhs, hsimp]
  constructor
  · intro hge; by_contra hne_eq
    have hD_neg : D < 0 := lt_of_le_of_ne hD_np fun h0 ↦ hne_eq (by
      dsimp only [D] at h0
      exact (div_eq_one_iff_eq (mul_pos hlam hξ).ne').mp (by linarith))
    let u : ℝ := (-D) / (2 * ((-A) * c + 1))
    have hu_pos : 0 < u := div_pos (neg_pos.mpr hD_neg) (by nlinarith)
    let x : ℝ := Real.exp (-u)
    have hx_mem : x ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_pos.le)⟩
    have hlogx : -Real.log x = u := by dsimp only [x]; rw [Real.log_exp, neg_neg]
    have hcu_pos : 0 < 1 + c * u := by nlinarith
    have hφ_ge : -c * u ^ 2 ≤ u - ((1 + c * u) / c) * Real.log (1 + c * u) := by
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hcu_pos)
        (div_nonneg hcu_pos.le hc_pos.le)
      have h2 : ((1 + c * u) / c) * (1 + c * u - 1) = u + c * u ^ 2 := by
        field_simp [hc_pos.ne']; ring
      linarith
    have hterm_lt : A * (u - ((1 + c * u) / c) * Real.log (1 + c * u)) + D * u < 0 := by
      have h1 : A * (u - ((1 + c * u) / c) * Real.log (1 + c * u)) ≤ (-A) * c * u ^ 2 := by
        nlinarith
      have hAc : 0 ≤ (-A) * c := mul_nonneg (neg_nonneg.mpr hA_np) hc_pos.le
      have hden : 0 < 2 * ((-A) * c + 1) := by linarith
      have h2 : (-A) * c * u < -D := by
        dsimp only [u]
        rw [mul_div_assoc', div_lt_iff₀ hden]
        have hposD : 0 < -D := neg_pos.mpr hD_neg
        have hgap : 0 < (-A) * c + 2 := by linarith
        have hmul := mul_pos hposD hgap
        linarith
      have h3 : (-A) * c * u ^ 2 < (-D) * u := by
        have := mul_lt_mul_of_pos_right h2 hu_pos
        linarith
      linarith
    have hdiff := hdiff_id hx_mem.1 hx_mem.2; rw [hlogx] at hdiff
    linarith [hge x hx_mem, mul_neg_of_pos_of_neg hx_mem.1 hterm_lt]
  · intro heq x hx
    have hD0 : D = 0 := by dsimp only [D]; rw [heq, div_self (mul_pos hlam hξ).ne', sub_self]
    have hu_nn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
    have hcu_pos : 0 < 1 + c * (-Real.log x) := by nlinarith
    have hφ_np : -Real.log x - ((1 + c * (-Real.log x)) / c) *
        Real.log (1 + c * (-Real.log x)) ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hcu_pos)
        (div_nonneg hcu_pos.le hc_pos.le)
      have h2 : ((1 + c * (-Real.log x)) / c) * (1 - (1 + c * (-Real.log x))⁻¹) =
          -Real.log x := by
        rw [mul_sub, mul_one, div_mul_eq_mul_div, mul_inv_cancel₀ hcu_pos.ne']
        field_simp [hc_pos.ne']; ring
      linarith
    have hdiff := hdiff_id hx.1 hx.2; rw [hD0, zero_mul, add_zero] at hdiff
    linarith [mul_nonneg hx.1.le (mul_nonneg_of_nonpos_of_nonpos hA_np hφ_np)]

/-! ### 2. Example 5.3: Logarithmic Distortion and Joint Whole-Life Annuity (`\label{Pippo}`) -/

/-- Logarithmic distortion generator `h(x) = \log(\rho x + 1) / \log(\rho + 1)` (line 619). -/
def logGen (ρ x : ℝ) : ℝ :=
  Real.log (ρ * x + 1) / Real.log (ρ + 1)

/-- Bivariate survival `\bar F(x, y) = h(\bar G_{1,\gamma_1,\gamma_2,\alpha_1,\alpha_2}(x, y))`
(`\label{Pippo}`, lines 621–626). -/
def logMulinacciSurvival (ρ γ₁ γ₂ α₁ α₂ lam x y : ℝ) : ℝ :=
  logGen ρ (mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam x y)

/-- Piecewise formula for `logMulinacciSurvival` (`\label{Pippo}`, lines 623–624, with repaired
`y - x` on `x < y`). -/
theorem logMulinacciSurvival_eq_ite (ρ γ₁ γ₂ α₁ α₂ lam x y : ℝ) :
    logMulinacciSurvival ρ γ₁ γ₂ α₁ α₂ lam x y =
      if y ≤ x then
        Real.log (ρ * Real.exp (-lam * y) *
          ((1 - α₁) * Real.exp (γ₁ * (x - y)) + α₁) ^ (-1 : ℝ) + 1) / Real.log (ρ + 1)
      else
        Real.log (ρ * Real.exp (-lam * x) *
          ((1 - α₂) * Real.exp (γ₂ * (y - x)) + α₂) ^ (-1 : ℝ) + 1) / Real.log (ρ + 1) := by
  rw [logMulinacciSurvival, logGen, mulinacciGenWeakLmp_def]; simp only [div_one]
  split_ifs <;> · simp only [neg_mul, mul_assoc, add_comm]

private lemma logRatio_mono {ρ x y : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ρ * x / (ρ * x + 1) ≤ ρ * y / (ρ * y + 1) := by
  have hx1 : 0 < ρ * x + 1 := by nlinarith
  have hy1 : 0 < ρ * y + 1 := by nlinarith
  rw [show ρ * x / (ρ * x + 1) = 1 - (ρ * x + 1)⁻¹ by field_simp [hx1.ne']; ring,
    show ρ * y / (ρ * y + 1) = 1 - (ρ * y + 1)⁻¹ by field_simp [hy1.ne']; ring]
  linarith [(inv_le_inv₀ hy1 hx1).mpr (by nlinarith : ρ * x + 1 ≤ ρ * y + 1)]

private lemma logMulinacci_rectVol_lower {ρ γ₁ γ₂ α₁ α₂ lam x₁ x₂ y₁ y₂ : ℝ}
    (hρ : 0 < ρ) (hγ₁ : 0 < γ₁) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hlam₁ : γ₁ ≤ lam)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hyx : y₂ ≤ x₁) :
    0 ≤ exRectVol (fun x y ↦ Real.log (ρ * mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam x y + 1))
      x₁ x₂ y₁ y₂ := by
  let u : ℝ → ℝ → ℝ := fun x y ↦ α₁ * Real.exp (γ₁ * y) + (1 - α₁) * Real.exp (γ₁ * x)
  let G₁ : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-(lam - γ₁) * y) * (u x y)⁻¹
  let L₁ : ℝ → ℝ → ℝ := fun x y ↦ Real.log (ρ * G₁ x y + 1)
  have hu_pos : ∀ x y, 0 < u x y := fun x y ↦
    add_pos (mul_pos hα₁0 (Real.exp_pos _)) (mul_pos (sub_pos.mpr hα₁1) (Real.exp_pos _))
  have hG_pos : ∀ x y, 0 < G₁ x y := fun x y ↦ mul_pos (Real.exp_pos _) (inv_pos.mpr (hu_pos x y))
  have heq : ∀ {x y : ℝ}, y ≤ x →
      Real.log (ρ * mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam x y + 1) = L₁ x y := by
    intro x y hle
    simp only [mulinacciGenWeakLmp_def, hle, ↓reduceIte, L₁, G₁, u, div_one, Real.rpow_neg_one]
    have hfac : α₁ * Real.exp (γ₁ * y) + (1 - α₁) * Real.exp (γ₁ * x) =
        Real.exp (γ₁ * y) * (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y))) := by
      have hex : Real.exp (γ₁ * x) = Real.exp (γ₁ * y) * Real.exp (γ₁ * (x - y)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hex]; ring
    congr 2
    rw [hfac, mul_inv, ← Real.exp_neg]
    have hexp_eq : Real.exp (-(lam - γ₁) * y) * Real.exp (-(γ₁ * y)) = Real.exp (-lam * y) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ρ * (Real.exp (-lam * y) * (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y)))⁻¹)
        = ρ * (Real.exp (-(lam - γ₁) * y) * Real.exp (-(γ₁ * y))) *
            (α₁ + (1 - α₁) * Real.exp (γ₁ * (x - y)))⁻¹ := by rw [hexp_eq]; ring
      _ = _ := by ring
  let g : ℝ → ℝ → ℝ := fun x y ↦
    -((ρ * G₁ x y / (ρ * G₁ x y + 1)) * ((1 - α₁) * γ₁ * Real.exp (γ₁ * x) / u x y))
  have hderiv : ∀ y x, HasDerivAt (fun w ↦ L₁ w y) (g x y) x := by
    intro y x
    have hu_d : HasDerivAt (fun w ↦ u w y) ((1 - α₁) * (Real.exp (γ₁ * x) * γ₁)) x := by
      have hl : HasDerivAt (fun w : ℝ ↦ γ₁ * w) γ₁ x := by
        simpa using (hasDerivAt_id x).const_mul γ₁
      exact (hl.exp.const_mul (1 - α₁)).const_add (α₁ * Real.exp (γ₁ * y))
    have hG_d : HasDerivAt (fun w ↦ G₁ w y)
        (Real.exp (-(lam - γ₁) * y) *
          (-((1 - α₁) * (Real.exp (γ₁ * x) * γ₁)) / u x y ^ 2)) x :=
      (hu_d.inv (hu_pos x y).ne').const_mul _
    have hden_pos : 0 < ρ * G₁ x y + 1 := by have := hG_pos x y; nlinarith
    refine (((hG_d.const_mul ρ).add_const 1).log hden_pos.ne').congr_deriv ?_
    dsimp only [g, G₁]; field_simp [(hu_pos x y).ne', hden_pos.ne']
  have hmono : Monotone (fun x ↦ L₁ x y₂ - L₁ x y₁) := by
    refine monotone_of_deriv_nonneg
      (fun x ↦ ((hderiv y₂ x).sub (hderiv y₁ x)).differentiableAt) fun x ↦ ?_
    have hd_eq : deriv (fun w ↦ L₁ w y₂ - L₁ w y₁) x = g x y₂ - g x y₁ :=
      ((hderiv y₂ x).sub (hderiv y₁ x)).deriv
    rw [hd_eq]
    have hu_le : u x y₁ ≤ u x y₂ := by
      dsimp only [u]
      have := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hγ₁.le)) hα₁0.le
      linarith
    have hG_le : G₁ x y₂ ≤ G₁ x y₁ := by
      have h1 : Real.exp (-(lam - γ₁) * y₂) ≤ Real.exp (-(lam - γ₁) * y₁) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 : (u x y₂)⁻¹ ≤ (u x y₁)⁻¹ := (inv_le_inv₀ (hu_pos x y₂) (hu_pos x y₁)).mpr hu_le
      exact mul_le_mul h1 h2 (inv_nonneg.mpr (hu_pos x y₂).le) (Real.exp_pos _).le
    have hf1 : ρ * G₁ x y₂ / (ρ * G₁ x y₂ + 1) ≤ ρ * G₁ x y₁ / (ρ * G₁ x y₁ + 1) :=
      logRatio_mono hρ (hG_pos x y₂).le hG_le
    have hf2 : (1 - α₁) * γ₁ * Real.exp (γ₁ * x) / u x y₂ ≤
        (1 - α₁) * γ₁ * Real.exp (γ₁ * x) / u x y₁ :=
      div_le_div_of_nonneg_left (by have := sub_pos.mpr hα₁1; positivity) (hu_pos x y₁) hu_le
    have hprod := mul_le_mul hf1 hf2
      (div_nonneg (by have := sub_pos.mpr hα₁1; positivity) (hu_pos x y₂).le)
      (div_nonneg (mul_nonneg hρ.le (hG_pos x y₁).le) (by have := hG_pos x y₁; nlinarith))
    dsimp only [g]; linarith
  have hm := hmono hx
  simp only [exRectVol, heq (hyx.trans hx), heq ((hy.trans hyx).trans hx),
    heq hyx, heq (hy.trans hyx)]
  linarith

private lemma log_diag_term_deriv_ge {ρ' γ α_i lam : ℝ}
    (hρ' : 0 < ρ') (hγ : 0 < γ) (h0 : 0 < α_i) (h1 : α_i < 1) (hlam : γ ≤ lam) (d : ℝ) :
    ∃ D : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.log (ρ' * (α_i + (1 - α_i) * Real.exp (γ * s))⁻¹ + 1)) (-D) d ∧
      (0 ≤ d →
        ((1 - α_i) * γ) * (ρ' * Real.exp (-lam * d) / (ρ' * Real.exp (-lam * d) + 1)) ≤ D) := by
  let b : ℝ → ℝ := fun s ↦ α_i + (1 - α_i) * Real.exp (γ * s)
  have hb_pos : ∀ s, 0 < b s := fun s ↦ add_pos h0 (mul_pos (sub_pos.mpr h1) (Real.exp_pos _))
  have hden_pos : 0 < ρ' * (b d)⁻¹ + 1 := by have := inv_pos.mpr (hb_pos d); nlinarith
  let D : ℝ := ((1 - α_i) * γ * (Real.exp (γ * d) / b d)) *
    (ρ' * (b d)⁻¹ / (ρ' * (b d)⁻¹ + 1))
  refine ⟨D, ?_, fun hd ↦ ?_⟩
  · have hb_d : HasDerivAt b ((1 - α_i) * (Real.exp (γ * d) * γ)) d := by
      have hl : HasDerivAt (fun s : ℝ ↦ γ * s) γ d := by
        simpa using (hasDerivAt_id d).const_mul γ
      exact (hl.exp.const_mul (1 - α_i)).const_add α_i
    refine ((((hb_d.inv (hb_pos d).ne').const_mul ρ').add_const 1).log hden_pos.ne').congr_deriv ?_
    dsimp only [D, Pi.inv_apply]; field_simp [(hb_pos d).ne', hden_pos.ne']
  · have hexp_ge : 1 ≤ Real.exp (γ * d) := Real.one_le_exp (mul_nonneg hγ.le hd)
    have hb_le_exp : b d ≤ Real.exp (γ * d) := by dsimp only [b]; nlinarith
    have hratio_ge : 1 ≤ Real.exp (γ * d) / b d := (one_le_div (hb_pos d)).mpr hb_le_exp
    have hinv_ge : Real.exp (-lam * d) ≤ (b d)⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (hb_pos d)).mpr
        (hb_le_exp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam hd)))
    have hlr := logRatio_mono hρ' (Real.exp_pos _).le hinv_ge
    have hc_nn : 0 ≤ (1 - α_i) * γ := mul_nonneg (sub_pos.mpr h1).le hγ.le
    have hlr_nn : 0 ≤ ρ' * Real.exp (-lam * d) / (ρ' * Real.exp (-lam * d) + 1) := by positivity
    dsimp only [D]
    calc ((1 - α_i) * γ) * (ρ' * Real.exp (-lam * d) / (ρ' * Real.exp (-lam * d) + 1))
        = ((1 - α_i) * γ * 1) * (ρ' * Real.exp (-lam * d) / (ρ' * Real.exp (-lam * d) + 1)) := by
            ring
      _ ≤ ((1 - α_i) * γ * (Real.exp (γ * d) / b d)) *
            (ρ' * (b d)⁻¹ / (ρ' * (b d)⁻¹ + 1)) := by gcongr

private lemma logMulinacci_rectVol_diag {ρ γ₁ γ₂ α₁ α₂ lam a b : ℝ}
    (hρ : 0 < ρ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    (hlam₁ : γ₁ ≤ lam) (hlam₂ : γ₂ ≤ lam) (hlam_hi : lam ≤ γ₁ * (1 - α₁) + γ₂ * (1 - α₂))
    (hab : a ≤ b) :
    0 ≤ exRectVol (fun x y ↦ Real.log (ρ * mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam x y + 1))
      a b a b := by
  let ρ' : ℝ := ρ * Real.exp (-lam * a)
  have hρ' : 0 < ρ' := mul_pos hρ (Real.exp_pos _)
  let φ : ℝ → ℝ := fun d ↦
    Real.log (ρ' * Real.exp (-lam * d) + 1) + Real.log (ρ' + 1) -
      Real.log (ρ' * (α₁ + (1 - α₁) * Real.exp (γ₁ * d))⁻¹ + 1) -
      Real.log (ρ' * (α₂ + (1 - α₂) * Real.exp (γ₂ * d))⁻¹ + 1)
  have hdiag_d : ∀ d : ℝ, HasDerivAt (fun s : ℝ ↦ Real.log (ρ' * Real.exp (-lam * s) + 1))
      (-lam * (ρ' * Real.exp (-lam * d) / (ρ' * Real.exp (-lam * d) + 1))) d := by
    intro d
    have hl : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) d := by
      simpa using (hasDerivAt_id d).const_mul (-lam)
    have hden : 0 < ρ' * Real.exp (-lam * d) + 1 := by positivity
    refine (((hl.exp.const_mul ρ').add_const 1).log hden.ne').congr_deriv ?_
    field_simp [hden.ne']
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · refine (continuous_iff_continuousAt.mpr fun d ↦ ?_).continuousOn
      obtain ⟨_, hD₁, _⟩ := log_diag_term_deriv_ge hρ' hγ₁ hα₁0 hα₁1 hlam₁ d
      obtain ⟨_, hD₂, _⟩ := log_diag_term_deriv_ge hρ' hγ₂ hα₂0 hα₂1 hlam₂ d
      exact ((((hdiag_d d).add_const _).sub hD₁).sub hD₂).continuousAt
    · intro d _
      obtain ⟨_, hD₁, _⟩ := log_diag_term_deriv_ge hρ' hγ₁ hα₁0 hα₁1 hlam₁ d
      obtain ⟨_, hD₂, _⟩ := log_diag_term_deriv_ge hρ' hγ₂ hα₂0 hα₂1 hlam₂ d
      exact ((((hdiag_d d).add_const _).sub hD₁).sub hD₂).differentiableAt.differentiableWithinAt
    · intro d hd
      have hd_nn : 0 ≤ d := interior_subset hd
      obtain ⟨D₁, hD₁, hge₁⟩ := log_diag_term_deriv_ge hρ' hγ₁ hα₁0 hα₁1 hlam₁ d
      obtain ⟨D₂, hD₂, hge₂⟩ := log_diag_term_deriv_ge hρ' hγ₂ hα₂0 hα₂1 hlam₂ d
      have hd_eq : deriv φ d =
          -lam * (ρ' * Real.exp (-lam * d) / (ρ' * Real.exp (-lam * d) + 1)) - (-D₁) - (-D₂) :=
        ((((hdiag_d d).add_const (Real.log (ρ' + 1))).sub hD₁).sub hD₂).deriv
      rw [hd_eq]
      have hlr_nn : 0 ≤ ρ' * Real.exp (-lam * d) / (ρ' * Real.exp (-lam * d) + 1) := by positivity
      nlinarith [hge₁ hd_nn, hge₂ hd_nn]
  have hφ_nn : 0 ≤ φ (b - a) := by
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [← hφ0]
    exact hφ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (sub_nonneg.mpr hab))
      (sub_nonneg.mpr hab)
  have hshift : ∀ x y : ℝ,
      Real.log (ρ * mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam (x + a) (y + a) + 1) =
        Real.log (ρ' * mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam x y + 1) := by
    intro x y; rw [mulinacciGenWeakLmp_shift]; dsimp only [ρ']; ring_nf
  have hbb := hshift (b - a) (b - a); have hba := hshift (b - a) 0
  have hab' := hshift 0 (b - a); have haa := hshift 0 0
  simp only [sub_add_cancel, zero_add] at hbb hba hab' haa
  have h1 : mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam (b - a) (b - a) = Real.exp (-lam * (b - a)) := by
    simp [mulinacciGenWeakLmp_def]
  have h2 : mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam (b - a) 0 =
      (α₁ + (1 - α₁) * Real.exp (γ₁ * (b - a)))⁻¹ := by
    simp [mulinacciGenWeakLmp_def, sub_nonneg.mpr hab, Real.rpow_neg_one]
  have h3 : mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam 0 (b - a) =
      (α₂ + (1 - α₂) * Real.exp (γ₂ * (b - a)))⁻¹ := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [mulinacciGenWeakLmp_def]
    · simp [mulinacciGenWeakLmp_def, not_le.mpr (sub_pos.mpr hlt), Real.rpow_neg_one]
  have h4 : mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam 0 0 = 1 := mulinacciGenWeakLmp_zero_zero ..
  have hvol_eq : exRectVol
      (fun x y ↦ Real.log (ρ * mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam x y + 1)) a b a b =
      φ (b - a) := by
    simp only [exRectVol, hbb, hba, hab', haa, h1, h2, h3, h4, mul_one, φ]; ring
  rwa [hvol_eq]

/-- **Example 5.3 bivariate survival validity** (`\label{Pippo}`, line 627):
`logMulinacciSurvival` is a strict bivariate survival function whenever `-1 < ρ`, `ρ ≠ 0`, and
`max γ₁ γ₂ ≤ lam ≤ γ₁ * (1 - α₁) + γ₂ * (1 - α₂)`. -/
theorem isStrictBivariateSurvival_logMulinacciSurvival {ρ γ₁ γ₂ α₁ α₂ lam : ℝ}
    (hρ0 : -1 < ρ) (hρ_ne : ρ ≠ 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1)
    (hlam_lo : max γ₁ γ₂ ≤ lam) (hlam_hi : lam ≤ γ₁ * (1 - α₁) + γ₂ * (1 - α₂)) :
    IsStrictBivariateSurvival (logMulinacciSurvival ρ γ₁ γ₂ α₁ α₂ lam) := by
  have hG := (isStrictBivariateSurvival_mulinacciGenWeakLmp_iff one_pos hγ₁ hγ₂ hα₁0 hα₁1 hα₂0
    hα₂1).mpr ⟨by simpa using hlam_lo, by simpa using hlam_hi⟩
  rcases lt_or_gt_of_ne hρ_ne with hρ_neg | hρ_pos
  · have hlog_neg : Real.log (ρ + 1) < 0 := Real.log_neg (by linarith) (by linarith)
    have hpos_arg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < ρ * u + 1 := fun u hu ↦ by nlinarith [hu.1, hu.2]
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (logGen ρ) (ρ / ((ρ * u + 1) * Real.log (ρ + 1))) u := by
      intro u hu
      have hl : HasDerivAt (fun s : ℝ ↦ ρ * s + 1) ρ u := by
        simpa using ((hasDerivAt_id u).const_mul ρ).add_const 1
      refine ((hl.log (hpos_arg u hu).ne').div_const (Real.log (ρ + 1))).congr_deriv ?_
      rw [div_div]
    refine isStrictBivariateSurvival_comp_convex hG ?_ (by simp [logGen])
      (by simp [logGen, div_self hlog_neg.ne]) ?_ ?_
    · exact fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt
    · intro u₁ hu₁ u₂ hu₂ hlt
      rw [logGen, logGen, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right
        (Real.log_lt_log (hpos_arg u₂ hu₂) (by nlinarith)) (inv_lt_zero.mpr hlog_neg)
    · refine MonotoneOn.convexOn_of_deriv (convex_Icc (0 : ℝ) 1)
        (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
      intro u₁ hu₁ u₂ hu₂ hle
      have hm₁ : u₁ ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu₁
      have hm₂ : u₂ ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu₂
      rw [(hderiv u₁ hm₁).deriv, (hderiv u₂ hm₂).deriv,
        mul_comm (ρ * u₁ + 1), ← div_div, mul_comm (ρ * u₂ + 1), ← div_div]
      exact div_le_div_of_nonneg_left (div_pos_of_neg_of_neg hρ_neg hlog_neg).le
        (hpos_arg u₂ hm₂) (by nlinarith)
  · have hlog_pos : 0 < Real.log (ρ + 1) := Real.log_pos (by linarith)
    have hcont : ContinuousOn (logGen ρ) (Set.Ici 0) :=
      (ContinuousOn.log ((continuous_const.mul continuous_id).add continuous_const).continuousOn
        fun u hu ↦ by have : 0 ≤ u := hu; exact (by nlinarith : 0 < ρ * u + 1).ne').div_const _
    have hlam₁ : γ₁ ≤ lam := (le_max_left γ₁ γ₂).trans hlam_lo
    have hlam₂ : γ₂ ≤ lam := (le_max_right γ₁ γ₂).trans hlam_lo
    refine isStrictBivariateSurvival_comp_mono hG (hcont.mono Set.Ioi_subset_Ici_self)
      (by simp [logGen, div_self hlog_pos.ne'])
      (fun u hu ↦ div_pos (Real.log_pos (by nlinarith)) hlog_pos)
      (fun u₁ hu₁ u₂ hu₂ hlt ↦ div_lt_div_of_pos_right
        (Real.log_lt_log (by have : 0 < u₁ := hu₁; nlinarith) (by nlinarith)) hlog_pos)
      (by
        have h0 : logGen ρ 0 = 0 := by simp [logGen]
        simpa only [h0] using ((hcont 0 le_rfl).mono Set.Ioi_subset_Ici_self).tendsto)
      fun x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy ↦ ?_
    have hdiv :
        exRectVol (fun x y ↦ logGen ρ (mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam x y)) x₁ x₂ y₁ y₂ =
        exRectVol (fun x y ↦ Real.log (ρ * mulinacciGenWeakLmp 1 γ₁ γ₂ α₁ α₂ lam x y + 1))
          x₁ x₂ y₁ y₂ / Real.log (ρ + 1) := by
      simp only [logGen, exRectVol]; ring
    rw [hdiv]
    refine div_nonneg (exRectVol_nonneg_of_diag_split ?_ ?_ ?_ hx₁ hx hy₁ hy) hlog_pos.le
    · exact fun _ _ _ _ _ hab _ hcd hda ↦
        logMulinacci_rectVol_lower hρ_pos hγ₁ hα₁0 hα₁1 hlam₁ hab hcd hda
    · intro a b c d _ hab _ hcd hbc
      have hlow := logMulinacci_rectVol_lower (γ₂ := γ₁) (α₂ := α₁)
        hρ_pos hγ₂ hα₂0 hα₂1 hlam₂ hcd hab hbc
      simp only [exRectVol] at hlow ⊢
      rw [mulinacciGenWeakLmp_swap' 1 γ₁ γ₂ α₁ α₂ lam b d,
        mulinacciGenWeakLmp_swap' 1 γ₁ γ₂ α₁ α₂ lam b c,
        mulinacciGenWeakLmp_swap' 1 γ₁ γ₂ α₁ α₂ lam a d,
        mulinacciGenWeakLmp_swap' 1 γ₁ γ₂ α₁ α₂ lam a c]
      linarith
    · exact fun _ _ _ hab ↦
        logMulinacci_rectVol_diag hρ_pos hγ₁ hγ₂ hα₁0 hα₁1 hα₂0 hα₂1 hlam₁ hlam₂ hlam_hi hab

/-- Residual survival `\bar F_t(x, y)` of `logMulinacciSurvival` (lines 630–634, with repaired
`y - x` on `x < y`). -/
def logMulinacciResidualSurvival (ρ γ₁ γ₂ α₁ α₂ lam t x y : ℝ) : ℝ :=
  if y ≤ x then
    Real.log (ρ * Real.exp (-lam * t - lam * y) *
      ((1 - α₁) * Real.exp (γ₁ * (x - y)) + α₁) ^ (-1 : ℝ) + 1) /
      Real.log (ρ * Real.exp (-lam * t) + 1)
  else
    Real.log (ρ * Real.exp (-lam * t - lam * x) *
      ((1 - α₂) * Real.exp (γ₂ * (y - x)) + α₂) ^ (-1 : ℝ) + 1) /
      Real.log (ρ * Real.exp (-lam * t) + 1)

/-- **Example 5.3 residual survival** (lines 630–634): `weakBivariateResidualSurvival` of
`logMulinacciSurvival` equals `logMulinacciResidualSurvival`. -/
theorem weakBivariateResidualSurvival_logMulinacci {ρ γ₁ γ₂ α₁ α₂ lam t x y : ℝ}
    (hρ0 : -1 < ρ) (hρ_ne : ρ ≠ 0) :
    weakBivariateResidualSurvival (logMulinacciSurvival ρ γ₁ γ₂ α₁ α₂ lam) t x y =
      logMulinacciResidualSurvival ρ γ₁ γ₂ α₁ α₂ lam t x y := by
  have hlog_ρp1_ne : Real.log (ρ + 1) ≠ 0 := by
    rcases lt_or_gt_of_ne hρ_ne with hneg | hpos
    · exact (Real.log_neg (by linarith) (by linarith)).ne
    · exact (Real.log_pos (by linarith)).ne'
  rw [weakBivariateResidualSurvival_def, logMulinacciSurvival_eq_ite,
    logMulinacciSurvival_eq_ite, logMulinacciResidualSurvival]
  simp only [add_le_add_iff_right, neg_mul, add_sub_add_right_eq_sub, le_refl, ↓reduceIte,
    sub_self, mul_zero, Real.exp_zero, mul_one, sub_add_cancel, Real.one_rpow]
  split_ifs <;> · rw [div_div_div_cancel_right₀ hlog_ρp1_ne]; congr 6; ring

/-- Time-dependent Kendall distribution function `K_t(x)` for `logMulinacciSurvival`
(`\label{K82}`, lines 639–645). -/
def logMulinacciKendallFun (ρ γ₁ γ₂ α₁ α₂ lam t x : ℝ) : ℝ :=
  let vt := (Real.exp (-lam * t) * ρ + 1) ^ x
  x - ((vt - 1) / ((1 / x) * vt * Real.log vt)) *
    (((α₂ * γ₂ + α₁ * γ₁) * (Real.exp (lam * t) * (vt - 1) - ρ)) / (lam * ρ) +
      (2 - (γ₂ + γ₁) / lam) * (Real.log ((vt - 1) / ρ) + lam * t))

/-- **Example 5.3 Kendall function** (`\label{K82}`, lines 639–645): evaluation of
`timeDependentKendallFun` at rescaled time `lam * t` yields `logMulinacciKendallFun`. -/
theorem timeDependentKendallFun_logMulinacci {ρ γ₁ γ₂ α₁ α₂ lam t x : ℝ}
    (hρ0 : -1 < ρ) (hρ_ne : ρ ≠ 0) (hlam : 0 < lam) (ht : 0 ≤ t) (hx0 : 0 < x) :
    let h := logGen ρ
    let hInv : ℝ → ℝ := fun y ↦ ((ρ + 1) ^ y - 1) / ρ
    let h' : ℝ → ℝ := fun w ↦ ρ / ((ρ * w + 1) * Real.log (ρ + 1))
    timeDependentKendallFun h hInv h' lam
      (mulinacciFisherClosed 1 γ₁ α₁) (mulinacciFisherClosed 1 γ₂ α₂) (lam * t) x =
      logMulinacciKendallFun ρ γ₁ γ₂ α₁ α₂ lam t x := by
  intro h hInv h'
  have hρp1_pos : 0 < ρ + 1 := by linarith
  have hlog_ρp1_ne : Real.log (ρ + 1) ≠ 0 := by
    rcases lt_or_gt_of_ne hρ_ne with hneg | hpos
    · exact (Real.log_neg hρp1_pos (by linarith)).ne
    · exact (Real.log_pos (by linarith)).ne'
  have hexp_pos : 0 < Real.exp (-lam * t) := Real.exp_pos _
  have hexp_le : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  let b : ℝ := Real.exp (-lam * t) * ρ + 1
  have hb_pos : 0 < b := by dsimp only [b]; nlinarith
  have hb_ne_one : b ≠ 1 := by
    dsimp only [b]; intro h1
    rcases mul_eq_zero.mp (show Real.exp (-lam * t) * ρ = 0 by linarith) with he | hρ
    · exact hexp_pos.ne' he
    · exact hρ_ne hρ
  have hlog_b_ne : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb_pos hb_ne_one
  let vt : ℝ := b ^ x
  have hvt_pos : 0 < vt := Real.rpow_pos_of_pos hb_pos x
  have hht : h (Real.exp (-(lam * t))) = Real.log b / Real.log (ρ + 1) := by
    dsimp only [h, logGen, b]; rw [mul_comm, neg_mul]
  have hpow_prod : (ρ + 1) ^ (x * h (Real.exp (-(lam * t)))) = vt := by
    dsimp only [vt]
    rw [hht, Real.rpow_def_of_pos hρp1_pos, Real.rpow_def_of_pos hb_pos]
    congr 1; field_simp [hlog_ρp1_ne]
  let w : ℝ := hInv (x * h (Real.exp (-(lam * t))))
  have hw : w = hInv (x * h (Real.exp (-(lam * t)))) := rfl
  have hw_eq : w = (vt - 1) / ρ := by dsimp only [w, hInv]; rw [hpow_prod]
  have hw_pos : 0 < w := by
    rw [hw_eq]; rcases lt_or_gt_of_ne hρ_ne with hneg | hpos
    · have hb_lt : b < 1 := by dsimp only [b]; nlinarith
      exact div_pos_of_neg_of_neg (by linarith [Real.rpow_lt_one hb_pos.le hb_lt hx0]) hneg
    · exact div_pos
        (by linarith [Real.one_lt_rpow (show 1 < b by dsimp only [b]; nlinarith) hx0]) hpos
  have hρw1 : ρ * w + 1 = vt := by rw [hw_eq, mul_div_cancel₀ _ hρ_ne]; ring
  rw [timeDependentKendallFun_eq_shifted h hInv h' lam _ _ (lam * t) x hw hw_pos]
  have hv_eq : w / Real.exp (-(lam * t)) = Real.exp (lam * t) * (vt - 1) / ρ := by
    rw [hw_eq, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]; ring
  have hlog_v : lam * t + Real.log w = Real.log ((vt - 1) / ρ) + lam * t := by rw [hw_eq]; ring
  have hbracket : 2 * (lam * t + Real.log w) + (1 / lam) *
      (mulinacciFisherClosed 1 γ₁ α₁ (w / Real.exp (-(lam * t))) +
        mulinacciFisherClosed 1 γ₂ α₂ (w / Real.exp (-(lam * t)))) =
      ((α₂ * γ₂ + α₁ * γ₁) * (Real.exp (lam * t) * (vt - 1) - ρ)) / (lam * ρ) +
        (2 - (γ₂ + γ₁) / lam) * (Real.log ((vt - 1) / ρ) + lam * t) := by
    rw [hlog_v, hv_eq, mulinacciFisherClosed_def, mulinacciFisherClosed_def]
    simp only [one_pow, Real.rpow_one, one_mul, one_div]
    have hq_ne : (vt - 1) / ρ ≠ 0 := hw_eq ▸ hw_pos.ne'
    have hlog_prod : Real.log (Real.exp (lam * t) * (vt - 1) / ρ) =
        Real.log ((vt - 1) / ρ) + lam * t := by
      rw [mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' hq_ne, Real.log_exp]; ring
    rw [hlog_prod]; field_simp [hlam.ne', hρ_ne]; ring
  have hhhw : h' w * w / h (Real.exp (-(lam * t))) =
      (vt - 1) / ((1 / x) * vt * Real.log vt) := by
    dsimp only [h']; rw [hht, hρw1, hw_eq, Real.log_rpow hb_pos x]
    field_simp [hρ_ne, hlog_ρp1_ne, hvt_pos.ne', hx0.ne', hlog_b_ne]
  rw [hbracket, hhhw, logMulinacciKendallFun]

/-- Continuous joint whole-life annuity net single premium
`\bar a_{\overline{x+t:y+t}} = \int_0^{+\infty} \bar F_t(z, z)\, dz`
(`\label{Ann_Log}`, line 658). -/
def jointWholeLifeAnnuity (F : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), weakBivariateResidualSurvival F t z z

/-- Definitional unfolding of `jointWholeLifeAnnuity`. -/
theorem jointWholeLifeAnnuity_def (F : ℝ → ℝ → ℝ) (t : ℝ) :
    jointWholeLifeAnnuity F t =
      ∫ z in Set.Ioi (0 : ℝ), weakBivariateResidualSurvival F t z z := (rfl)

/-- Closed-form joint whole-life annuity integrand for `logMulinacciSurvival`
(`\label{Ann_Log}`, line 658). -/
theorem jointWholeLifeAnnuity_logMulinacciSurvival {ρ γ₁ γ₂ α₁ α₂ lam t : ℝ}
    (hρ0 : -1 < ρ) (hρ_ne : ρ ≠ 0) :
    jointWholeLifeAnnuity (logMulinacciSurvival ρ γ₁ γ₂ α₁ α₂ lam) t =
      ∫ z in Set.Ioi (0 : ℝ),
        Real.log (ρ * Real.exp (-lam * t - lam * z) + 1) /
          Real.log (ρ * Real.exp (-lam * t) + 1) := by
  rw [jointWholeLifeAnnuity_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [weakBivariateResidualSurvival_logMulinacci hρ0 hρ_ne, logMulinacciResidualSurvival]; simp

/-- Independent-lifetimes joint whole-life annuity benchmark (`\label{Ann_Log}`, line 658):
when `F(x, y) = F_1(x) F_2(y)`, `jointWholeLifeAnnuity F t` equals
`\int_0^{+\infty} \bar F_{1,t}(z) \bar F_{2,t}(z)\, dz`. -/
theorem jointWholeLifeAnnuity_indep_eq (F₁ F₂ : ℝ → ℝ) (t : ℝ) :
    jointWholeLifeAnnuity (fun x y ↦ F₁ x * F₂ y) t =
      ∫ z in Set.Ioi (0 : ℝ),
        univariateResidualSurvival F₁ t z * univariateResidualSurvival F₂ t z := by
  rw [jointWholeLifeAnnuity_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [weakBivariateResidualSurvival_def, univariateResidualSurvival_def,
    univariateResidualSurvival_def, div_mul_div_comm]

/-- **Example 5.3 annuity integrability** (`\label{Ann_Log}`, line 658): the diagonal residual
survival of `logMulinacciSurvival` is integrable on `(0, +∞)` for `-1 < ρ`, `ρ ≠ 0`, `λ > 0`, and
`t ≥ 0`. -/
theorem integrableOn_logMulinacciResidualSurvival_diag {ρ γ₁ γ₂ α₁ α₂ lam t : ℝ}
    (hρ0 : -1 < ρ) (hρ_ne : ρ ≠ 0) (hlam : 0 < lam) (ht : 0 ≤ t) :
    IntegrableOn (fun z ↦ weakBivariateResidualSurvival
      (logMulinacciSurvival ρ γ₁ γ₂ α₁ α₂ lam) t z z) (Set.Ioi (0 : ℝ)) := by
  have heq : (fun z ↦ weakBivariateResidualSurvival
      (logMulinacciSurvival ρ γ₁ γ₂ α₁ α₂ lam) t z z) =
      (fun z ↦ Real.log (ρ * Real.exp (-lam * t - lam * z) + 1) /
        Real.log (ρ * Real.exp (-lam * t) + 1)) := by
    ext z; rw [weakBivariateResidualSurvival_logMulinacci hρ0 hρ_ne, logMulinacciResidualSurvival]
    simp
  rw [heq]
  have hexp_le : ∀ z : ℝ, 0 < z → Real.exp (-lam * t - lam * z) ≤ 1 := fun z hz ↦
    Real.exp_le_one_iff.mpr (by nlinarith)
  have harg_pos : ∀ z ∈ Set.Ioi (0 : ℝ), 0 < ρ * Real.exp (-lam * t - lam * z) + 1 := by
    intro z hz
    have h1 := Real.exp_pos (-lam * t - lam * z)
    have h2 := hexp_le z hz
    rcases lt_or_gt_of_ne hρ_ne with hneg | hpos <;> nlinarith
  have hcont : ContinuousOn (fun z ↦ Real.log (ρ * Real.exp (-lam * t - lam * z) + 1) /
      Real.log (ρ * Real.exp (-lam * t) + 1)) (Set.Ioi 0) := by
    refine (ContinuousOn.log ?_ fun z hz ↦ (harg_pos z hz).ne').div_const _
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))).add
      continuous_const).continuousOn
  let c : ℝ := |Real.log (ρ * Real.exp (-lam * t) + 1)|⁻¹
  let C : ℝ := c * (|ρ| / min 1 (ρ + 1)) * Real.exp (-lam * t)
  have hdom : IntegrableOn (fun z : ℝ ↦ C * Real.exp (-lam * z)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul C
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv, mul_comm]
  have hsplit : Real.exp (-lam * t - lam * z) = Real.exp (-lam * t) * Real.exp (-lam * z) := by
    rw [← Real.exp_add]; congr 1; ring
  have hbound : |Real.log (ρ * Real.exp (-lam * t - lam * z) + 1)| ≤
      (|ρ| / min 1 (ρ + 1)) * Real.exp (-lam * t) * Real.exp (-lam * z) := by
    set u := ρ * Real.exp (-lam * t - lam * z)
    have hu_eq : u = ρ * Real.exp (-lam * t) * Real.exp (-lam * z) := by
      dsimp only [u]; rw [hsplit]; ring
    rcases lt_or_gt_of_ne hρ_ne with hneg | hpos
    · have hu_neg : u < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
      have hu1_pos : 0 < u + 1 := harg_pos z hz
      have hu1_ge : ρ + 1 ≤ u + 1 := by
        have := hexp_le z hz; dsimp only [u]; nlinarith
      have hlog_np : Real.log (u + 1) ≤ 0 := Real.log_nonpos hu1_pos.le (by linarith)
      rw [abs_of_nonpos hlog_np, ← Real.log_inv, abs_of_neg hneg, min_eq_right (by linarith)]
      have h1 : Real.log (u + 1)⁻¹ ≤ (u + 1)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hu1_pos)
      have h2 : (u + 1)⁻¹ - 1 = (-u) / (u + 1) := by field_simp [hu1_pos.ne']; ring
      have h3 : (-u) / (u + 1) ≤ (-u) / (ρ + 1) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hu1_ge
      rw [h2] at h1
      calc Real.log (u + 1)⁻¹ ≤ (-u) / (ρ + 1) := h1.trans h3
        _ = (-ρ / (ρ + 1)) * Real.exp (-lam * t) * Real.exp (-lam * z) := by rw [hu_eq]; ring
    · have hu_pos : 0 < u := mul_pos hpos (Real.exp_pos _)
      rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_pos hpos,
        min_eq_left (by linarith), div_one]
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < u + 1)
      linarith [hu_eq]
  calc c * |Real.log (ρ * Real.exp (-lam * t - lam * z) + 1)|
      ≤ c * ((|ρ| / min 1 (ρ + 1)) * Real.exp (-lam * t) * Real.exp (-lam * z)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (abs_nonneg _))
    _ = C * Real.exp (-lam * z) := by dsimp only [C]; ring

/-- **Joint whole-life annuity monotonicity** (`\label{Ann_Log}`, line 658): pointwise dominance
of diagonal residual survival functions implies ordering of the corresponding joint whole-life
annuity net single premiums. -/
theorem jointWholeLifeAnnuity_mono_of_le {F G : ℝ → ℝ → ℝ} {t : ℝ}
    (hle : ∀ z > 0, weakBivariateResidualSurvival F t z z ≤ weakBivariateResidualSurvival G t z z)
    (hF : IntegrableOn (fun z ↦ weakBivariateResidualSurvival F t z z) (Set.Ioi (0 : ℝ)))
    (hG : IntegrableOn (fun z ↦ weakBivariateResidualSurvival G t z z) (Set.Ioi (0 : ℝ))) :
    jointWholeLifeAnnuity F t ≤ jointWholeLifeAnnuity G t := by
  rw [jointWholeLifeAnnuity_def, jointWholeLifeAnnuity_def]
  exact setIntegral_mono_on hF hG measurableSet_Ioi fun z hz ↦ hle z hz

/-! ### 3. Counterexample Witnesses for Section 5 and Section 5.1 Discrepancies -/

private lemma example6_bracket_ne {h hInv h' : ℝ → ℝ} {w : ℝ} (hh1 : h 1 = 1)
    (hw_eq : hInv (1 / 2) = w) (hw_lt1 : w < 1) (hhw_ne : h' w * w ≠ 0) :
    timeDependentKendallFun h hInv h' (2 / 1)
      (mulinacciFisherClosed 1 2 (1 / 3)) (mulinacciFisherClosed 1 2 (1 / 3)) 0 (1 / 2) ≠
    timeDependentKendallFun h hInv h' 1
      (mulinacciFisherClosed 2 2 (1 / 3)) (mulinacciFisherClosed 2 2 (1 / 3)) 0 (1 / 2) := by
  rw [timeDependentKendallFun_zero hh1, timeDependentKendallFun_zero hh1,
    ricciKendallFun_def, ricciKendallFun_def, ricciHFun_def, ricciHFun_def, hw_eq]
  have hbr1 := mulinacci_ricciBracket_eq (α := 1) (γ := 2) (α₁ := 1 / 3) (α₂ := 1 / 3)
    (v := w) one_ne_zero two_ne_zero
  have hbr2 := mulinacci_ricciBracket_eq (α := 2) (γ := 2) (α₁ := 1 / 3) (α₂ := 1 / 3)
    (v := w) two_ne_zero two_ne_zero
  rw [div_self two_ne_zero] at hbr2
  rw [hbr1, hbr2]
  intro heq
  have hcancel := mul_left_cancel₀ hhw_ne (show h' w * w *
      ((1 / 3 + 1 / 3) / 1 * (w ^ (1 : ℝ) - 1)) =
      h' w * w * ((1 / 3 + 1 / 3) / 2 * (w ^ (2 : ℝ) - 1)) by linarith)
  rw [Real.rpow_one, Real.rpow_two] at hcancel
  have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw_lt1.ne
  have hlin := mul_right_cancel₀ hne
    (show (2 / 3 : ℝ) * (w - 1) = (1 / 3 : ℝ) * (w + 1) * (w - 1) by linarith)
  linarith

/-- Counterexample witness for Example 5.1 (`\label{Example6}`, line 532): at
`a = 1, α = 1, γ = 2, α₁ = 1/3, α₂ = 1/3, t = 0, s = 1/2`, the paper's `gammaMixKendallFun`
formula (which substitutes `λ = γ / α = 2` and `J_i` of `G_{α,γ}` rather than `λ = 1` and
`J_i` of `G_{γ,γ}`) differs from the true Kendall function. -/
theorem example6_gammaMix_paper_formula_counterexample :
    let h := gammaMixGen 1 1 2
    let hInv : ℝ → ℝ := fun y ↦ Real.exp ((1 / 2) * (1 - y ^ (-1 / (1 : ℝ))))
    let h' : ℝ → ℝ :=
      fun w ↦ (1 * 2 / (1 * w)) * (1 - (2 / 1) * Real.log w) ^ (-(1 : ℝ) - 1)
    gammaMixKendallFun 1 1 2 (1 / 3) (1 / 3) 0 (1 / 2) ≠
      timeDependentKendallFun h hInv h' 1
        (mulinacciFisherClosed 2 2 (1 / 3)) (mulinacciFisherClosed 2 2 (1 / 3)) 0 (1 / 2) := by
  intro h hInv h'
  have hh1 : h 1 = 1 := by
    have hG : mulinacciWeakLmp 2 2 (1 / 3) (1 / 3) 0 0 = 1 := mulinacciWeakLmp_zero_zero 2 2 _ _
    have hs := gammaMixSurvival_eq_closed (a := 1) one_pos two_pos
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) + 1 / 3 ≤ 1) (x := 0) (y := 0)
    have hs_eq := hs.1.symm.trans hs.2
    rw [hG] at hs_eq; exact hs_eq.trans (by norm_num)
  have hgm : timeDependentKendallFun h hInv h' (2 / 1)
      (mulinacciFisherClosed 1 2 (1 / 3)) (mulinacciFisherClosed 1 2 (1 / 3)) 0 (1 / 2) =
      gammaMixKendallFun 1 1 2 (1 / 3) (1 / 3) 0 (1 / 2) :=
    timeDependentKendallFun_gammaMix (a := 1) (α := 1) (γ := 2) (α₁ := 1 / 3) (α₂ := 1 / 3)
      (t := 0) (s := 1 / 2) one_pos one_pos two_pos le_rfl (by norm_num)
  rw [← hgm]
  refine example6_bracket_ne (w := Real.exp (-1 / 2)) hh1 ?_
    (Real.exp_lt_one_iff.mpr (by norm_num)) ?_
  · dsimp only [hInv]
    congr 1
    norm_num
  · dsimp only [h']; rw [Real.log_exp]
    norm_num

/-- Counterexample witness for Example 5.1, item 4 (`\label{Example6}`, line 549): at
`θ = -1/2, α = 1, γ = 2, α₁ = α₂ = 1/3, t = 0, s = 1/2`, the paper's `logSeriesMixKendallFun`
formula differs from the true Kendall function (with baseline `λ = 1` and `J_i` of `G_{γ,γ}`). -/
theorem example6_logSeriesMix_paper_formula_counterexample :
    let h := logSeriesMixGen (-1 / 2) 1 2
    let hInv : ℝ → ℝ := fun y ↦ ((((-1 / 2 : ℝ) + 1) ^ y - 1) / (-1 / 2)) ^ ((1 : ℝ) / 2)
    let h' : ℝ → ℝ := fun w ↦ ((-1 / 2 : ℝ) * (2 / 1) * w ^ ((2 : ℝ) / 1 - 1)) /
      ((1 + (-1 / 2) * w ^ ((2 : ℝ) / 1)) * Real.log ((-1 / 2) + 1))
    logSeriesMixKendallFun (-1 / 2) 1 2 (1 / 3) (1 / 3) 0 (1 / 2) ≠
      timeDependentKendallFun h hInv h' 1
        (mulinacciFisherClosed 2 2 (1 / 3)) (mulinacciFisherClosed 2 2 (1 / 3)) 0 (1 / 2) := by
  intro h hInv h'
  have hh1 : h 1 = 1 := by
    have hG : mulinacciWeakLmp 2 2 (1 / 3) (1 / 3) 0 0 = 1 := mulinacciWeakLmp_zero_zero 2 2 _ _
    have hs := logSeriesMixSurvival_eq_closed (θ := -1 / 2) (α := 1) two_ne_zero
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) + 1 / 3 ≤ 1) (x := 0) (y := 0)
    have hs_eq := hs.1.symm.trans hs.2
    rw [hG] at hs_eq
    have hlog_ne : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
    refine hs_eq.trans ?_; norm_num [div_self hlog_ne]
  have hls : timeDependentKendallFun h hInv h' (2 / 1)
      (mulinacciFisherClosed 1 2 (1 / 3)) (mulinacciFisherClosed 1 2 (1 / 3)) 0 (1 / 2) =
      logSeriesMixKendallFun (-1 / 2) 1 2 (1 / 3) (1 / 3) 0 (1 / 2) :=
    timeDependentKendallFun_logSeriesMix (θ := -1 / 2) (α := 1) (γ := 2) (α₁ := 1 / 3)
      (α₂ := 1 / 3) (t := 0) (s := 1 / 2) (by norm_num) (by norm_num) one_pos two_pos le_rfl
      (by norm_num)
  rw [← hls]
  set w : ℝ := hInv (1 / 2)
  have hr_pos : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hr_gt_half : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = 1 / 2 := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hle; push Not at hle
    have h1 := Real.rpow_le_rpow hr_pos.le hle (by norm_num : (0 : ℝ) ≤ 2)
    rw [hsq] at h1; norm_num at h1
  have hq_pos : 0 < (((-1 / 2 : ℝ) + 1) ^ (1 / 2 : ℝ) - 1) / (-1 / 2) := by
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    exact div_pos_of_neg_of_neg (by linarith) (by norm_num)
  have hq_lt1 : (((-1 / 2 : ℝ) + 1) ^ (1 / 2 : ℝ) - 1) / (-1 / 2) < 1 := by
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]; linarith
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hq_pos _
  have hw_lt1 : w < 1 := Real.rpow_lt_one hq_pos.le hq_lt1 (by norm_num)
  refine example6_bracket_ne hh1 rfl hw_lt1 ?_
  dsimp only [h']
  have hw2_lt1 : w ^ ((2 : ℝ) / 1) < 1 := by
    rw [div_one]; exact Real.rpow_lt_one hw_pos.le hw_lt1 two_pos
  have hden1 : 1 + (-1 / 2 : ℝ) * w ^ ((2 : ℝ) / 1) ≠ 0 := by linarith
  have hlog_ne : Real.log ((-1 / 2 : ℝ) + 1) ≠ 0 := by
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    exact (Real.log_neg (by norm_num) (by norm_num)).ne
  have hnum_ne : (-1 / 2 : ℝ) * (2 / 1) * w ^ ((2 : ℝ) / 1 - 1) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hw_pos _).ne'
  exact mul_ne_zero (div_ne_zero hnum_ne (mul_ne_zero hden1 hlog_ne)) hw_pos.ne'

/-- Counterexample witness for Example 5.2 (line 596): at `α = 1`, `λ = λ₁ = λ₂ = 1`, `ξ = 1`,
`α₁ = α₂ = 1 / 3` (`ξ₁ = ξ₂ = 2 / 3`), all true admissibility bounds hold while the printed
inequality `λ (ξ - 1) ≥ max (λ₁ (ξ₁ - 1), λ₂ (1 - ξ₂))` fails since `0 < 1 / 3`. -/
theorem mo2015_printed_param_typo_counterexample :
    let lam : ℝ := 1
    let lam₁ : ℝ := 1
    let lam₂ : ℝ := 1
    let ξ : ℝ := 1
    let α₁ : ℝ := 1 / 3
    let α₂ : ℝ := 1 / 3
    let ξ₁ : ℝ := ξ * (1 - α₁)
    let ξ₂ : ℝ := ξ * (1 - α₂)
    (1 ≤ ξ ∧ (1 / (1 : ℝ)) * max lam₁ lam₂ ≤ lam ∧
      lam ≤ (1 / (1 : ℝ)) * (lam₁ * (1 - α₁) + lam₂ * (1 - α₂)) ∧
      max (lam₁ * (ξ₁ - 1)) (lam₂ * (ξ₂ - 1)) ≤ lam * (ξ - 1) ∧
      lam * ξ ≤ lam₁ * ξ₁ + lam₂ * ξ₂) ∧
    ¬ (max (lam₁ * (ξ₁ - 1)) (lam₂ * (1 - ξ₂)) ≤ lam * (ξ - 1)) := by
  norm_num

/-- Counterexample witness for Example 5.2 (`\label{MO_app}`, line 602): at `λ = λ₁ = λ₂ = 1`,
`ξ = 3`, `ξ₁ = ξ₂ = 2`, `t = 0`, `x = 0`, `y = 1` (`x < y`), the printed `x < y` formula differs
from `weakBivariateResidualSurvival (mo2015GompertzSurvival 1 1 1 3 2 2) 0 0 1`. -/
theorem mo2015ResidualSurvival_x_lt_y_typo_counterexample :
    Real.exp (-Real.exp ((1 : ℝ) * 0) *
      ((2 : ℝ) * Real.exp ((1 : ℝ) * 1) * (Real.exp ((1 : ℝ) * (0 - 1)) - 1) +
        (3 : ℝ) * (Real.exp ((1 : ℝ) * 1) - 1))) ≠
      weakBivariateResidualSurvival (mo2015GompertzSurvival 1 1 1 3 2 2) 0 0 1 := by
  rw [weakBivariateResidualSurvival_mo2015, mo2015ResidualSurvival]
  norm_num
  intro h
  have hexp : Real.exp (1 : ℝ) * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hlt : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have h1 : -(3 * (Real.exp (1 : ℝ) - 1)) + -(2 * Real.exp 1 * (Real.exp (-1) - 1)) =
      1 - Real.exp 1 := by
    calc -(3 * (Real.exp (1 : ℝ) - 1)) + -(2 * Real.exp 1 * (Real.exp (-1) - 1))
        = -3 * Real.exp 1 + 3 - 2 * (Real.exp 1 * Real.exp (-1)) + 2 * Real.exp 1 := by ring
      _ = 1 - Real.exp 1 := by rw [hexp]; ring
  linarith

/-- Counterexample witness for Example 5.2 (line 615): for admissible parameters
`λ = λ₁ = λ₂ = 1`, `ξ = 2`, `ξ₁ = ξ₂ = 9 / 5` at `t = 0` and `x = exp (-1 / 4) ∈ (0, 1]`,
`K_t(x) < x - x log x`. -/
theorem mo2015KendallFun_ge_indep_counterexample :
    mo2015KendallFun 1 1 1 2 (9 / 5) (9 / 5) 0 (Real.exp (-1 / 4)) <
      Real.exp (-1 / 4) - Real.exp (-1 / 4) * Real.log (Real.exp (-1 / 4)) := by
  rw [mo2015KendallFun, Real.log_exp]
  simp only [Real.exp_zero, mul_one, one_div]
  have hlhs : Real.exp (-1 / 4 : ℝ) *
      (1 - 2 * (1 - 2⁻¹ * Real.exp (-0) * (-1 / 4)) * (((1 + 1) / 1 - 2) *
        Real.log (1 - 2⁻¹ * Real.exp (-0) * (-1 / 4)) +
        1⁻¹ * ((1 - 2⁻¹ * Real.exp (-0) * (-1 / 4))⁻¹ - 1) *
        (1 * (1 - 9 / 5 / 2) + 1 * (1 - 9 / 5 / 2)))) =
      (21 / 20 : ℝ) * Real.exp (-1 / 4) := by
    norm_num; ring
  have hrhs : Real.exp (-1 / 4 : ℝ) - Real.exp (-1 / 4) * (-1 / 4 : ℝ) =
      (25 / 20 : ℝ) * Real.exp (-1 / 4) := by ring
  rw [hlhs, hrhs]
  exact mul_lt_mul_of_pos_right (by norm_num) (Real.exp_pos _)

/-- Counterexample witness for Example 5.3 (`\label{Pippo}`, line 624): at `ρ = γ₁ = γ₂ = λ = 1`,
`α₁ = α₂ = 1 / 3`, `x = 0`, `y = 1` (`x < y`), the printed `x < y` formula with `γ₂ * (x - y)`
differs from `logMulinacciSurvival 1 1 1 (1 / 3) (1 / 3) 1 0 1`. -/
theorem logMulinacciSurvival_x_lt_y_typo_counterexample :
    Real.log ((1 : ℝ) * Real.exp (-(1 : ℝ) * 0) *
      ((1 - (1 / 3 : ℝ)) * Real.exp ((1 : ℝ) * (0 - 1)) + 1 / 3) ^ (-1 : ℝ) + 1) /
        Real.log ((1 : ℝ) + 1) ≠
      logMulinacciSurvival 1 1 1 (1 / 3) (1 / 3) 1 0 1 := by
  rw [logMulinacciSurvival_eq_ite]
  norm_num
  intro h
  have h1 : Real.log (((2 / 3 : ℝ) * Real.exp (-1) + 1 / 3)⁻¹ + 1) =
      Real.log (((2 / 3 : ℝ) * Real.exp 1 + 1 / 3)⁻¹ + 1) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one] at h
    exact h
  have hp1 : 0 < ((2 / 3 : ℝ) * Real.exp (-1) + 1 / 3)⁻¹ + 1 := by positivity
  have hp2 : 0 < ((2 / 3 : ℝ) * Real.exp 1 + 1 / 3)⁻¹ + 1 := by positivity
  have h2 := Real.log_injOn_pos hp1 hp2 h1
  have hlt : Real.exp (-1 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  have hb1 : 0 < (2 / 3 : ℝ) * Real.exp (-1) + 1 / 3 := by positivity
  have hb2 : 0 < (2 / 3 : ℝ) * Real.exp 1 + 1 / 3 := by positivity
  have hinv := (inv_lt_inv₀ hb2 hb1).mpr (by linarith)
  linarith

/-- Counterexample witness for Example 5.3 (line 633): at `ρ = γ₁ = γ₂ = λ = 1`,
`α₁ = α₂ = 1 / 3`, `t = 0`, `x = 0`, `y = 1` (`x < y`), the printed `x < y` residual-survival
formula with `γ₂ * (x - y)` differs from
`weakBivariateResidualSurvival (logMulinacciSurvival 1 1 1 (1 / 3) (1 / 3) 1) 0 0 1`. -/
theorem logMulinacciResidualSurvival_x_lt_y_typo_counterexample :
    Real.log ((1 : ℝ) * Real.exp (-(1 : ℝ) * 0 - (1 : ℝ) * 0) *
      ((1 - (1 / 3 : ℝ)) * Real.exp ((1 : ℝ) * (0 - 1)) + 1 / 3) ^ (-1 : ℝ) + 1) /
        Real.log ((1 : ℝ) * Real.exp (-(1 : ℝ) * 0) + 1) ≠
      weakBivariateResidualSurvival (logMulinacciSurvival 1 1 1 (1 / 3) (1 / 3) 1) 0 0 1 := by
  have hbase := logMulinacciSurvival_x_lt_y_typo_counterexample
  rw [weakBivariateResidualSurvival_logMulinacci (by norm_num) one_ne_zero,
    logMulinacciResidualSurvival]
  rw [logMulinacciSurvival_eq_ite] at hbase
  simpa only [mul_zero, sub_zero, zero_sub, Real.exp_zero, mul_one] using hbase

end Papers.arxiv_2508_05079
