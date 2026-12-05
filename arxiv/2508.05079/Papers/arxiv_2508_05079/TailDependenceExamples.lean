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

public import «Papers».arxiv_2508_05079.MixingFamilies
public import «Papers».arxiv_2508_05079.SingularityAndCopulas
public import «Papers».arxiv_2508_05079.TailDependence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Examples 5.4–5.5: Mulinacci Survival Copula and Tail Dependence Asymptotics

This module formalizes Examples 5.4 and 5.5 (`\label{C_alpha}`, lines 735–754 and 776–792) and the
Marshall–Olkin (2015) Gompertz exponential-tail annihilation remark (lines 697–702) of Mulinacci
and Ricci (2025), *Kaminsky Type Functional Equations and Bivariate Residual Lifetimes
Distributions* (`arXiv:2508.05079`):

* **Genuine survival copulas**: `mulinacciSurvivalCopula` (with `mulinacciSurvivalCopula_apply`
  matching `mulinacciSurvivalCopulaFun` on all of `unitInterval × unitInterval`),
  `isStrictBivariateSurvival_weakBivariateResidualSurvival`, and concrete mixing copulas
  `sibuyaMixCopula`, `sibuyaMixResidualCopula`, `logSeriesMixCopula`, and
  `logSeriesMixResidualCopula` with their exact `Copula.distortFun` identities.
* **Example 5.4 (`\label{C_alpha}`, lines 735–754)**: lower tail dependence coefficient
  `((1 - α₂) / (1 + α₁ - α₂))^{1 / α}`, exact invariance `λ_L(C_t) = λ_L(C)` for Sibuya and
  logarithmic series mixing (`Example 3.1`, items 3–4) unconditionally via
  `example5_4_sibuya_copula_lowerTailDep` and `example5_4_logSeries_copula_lowerTailDep`, and
  `example5_4_paper_exponent_counterexample`.
* **Example 5.5 (lines 776–792)**: upper tail dependence coefficient `(1 - (α₁ + α₂)) / (1 - α₂)`,
  the jump discontinuity at `t = 0` for Sibuya mixing when `a ≠ 1`, and continuity under
  logarithmic series mixing unconditionally via `example5_5_sibuya_copula_upperTailDep` and
  `example5_5_logSeries_copula_upperTailDep`.
* **Gompertz exponential lower-tail annihilation (lines 697–702)**: `gompertzOrderIso`,
  `tendsto_gompertzOrderIso_zero`, `gompertzMixCopula`, `gompertzMixResidualCopula`, and
  `example_gompertz_lowerTailDep_zero`.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace Papers.arxiv_2508_05079

private lemma durante_foschi_sarkoci_diag_upper_rpow (ψ : unitInterval ≃o unitInterval)
    {b α c : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hlim : Tendsto (fun x : ℝ ↦ (1 - (ψ (projUnit x) : ℝ)) / (b * (1 - x) ^ α))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 1))
    {C C' : Copula}
    (hdiag : ∀ u : unitInterval, C' u u = (Copula.distortFun ψ C u u : ℝ))
    (hC : C.HasUpperTailDep c) :
    C'.HasUpperTailDep (2 - (2 - c) ^ α) :=
  Copula.hasUpperTailDep_of_diag_distort_rpow ψ hb hα
    (by simpa only [projUnit_def] using hlim)
    (fun u ↦ by rw [hdiag u, Copula.coe_distortFun]) hC

/-! ### 1. Example 5.4 (`\label{C_alpha}`): Mulinacci Survival Copula and Lower Tail Dependence -/

/-- Explicit survival copula formula `C_{\bar G_{\alpha,\gamma,\alpha_1,\alpha_2}}(u, v)`
(`\label{C_alpha}`, line 741) for the 4-parameter Mulinacci weak-LMP family. -/
def mulinacciSurvivalCopulaFun (α α₁ α₂ u v : ℝ) : ℝ :=
  if u ≤ 0 ∨ v ≤ 0 then 0
  else
    (α₂ * ((u ^ (-α) - α₁) / (1 - α₁)) + α₁ * ((v ^ (-α) - α₂) / (1 - α₂)) +
      (1 - α₁ - α₂) * max ((u ^ (-α) - α₁) / (1 - α₁)) ((v ^ (-α) - α₂) / (1 - α₂))) ^
      (-1 / α)

/-- Definitional unfolding of `mulinacciSurvivalCopulaFun`. -/
theorem mulinacciSurvivalCopulaFun_def (α α₁ α₂ u v : ℝ) :
    mulinacciSurvivalCopulaFun α α₁ α₂ u v =
      if u ≤ 0 ∨ v ≤ 0 then 0
      else
        (α₂ * ((u ^ (-α) - α₁) / (1 - α₁)) + α₁ * ((v ^ (-α) - α₂) / (1 - α₂)) +
          (1 - α₁ - α₂) * max ((u ^ (-α) - α₁) / (1 - α₁)) ((v ^ (-α) - α₂) / (1 - α₂))) ^
          (-1 / α) := (rfl)

/-- Groundedness of `mulinacciSurvivalCopulaFun` along `u = 0`. -/
@[simp]
theorem mulinacciSurvivalCopulaFun_zero_left (α α₁ α₂ v : ℝ) :
    mulinacciSurvivalCopulaFun α α₁ α₂ 0 v = 0 := by
  simp [mulinacciSurvivalCopulaFun_def]

/-- Groundedness of `mulinacciSurvivalCopulaFun` along `v = 0`. -/
@[simp]
theorem mulinacciSurvivalCopulaFun_zero_right (α α₁ α₂ u : ℝ) :
    mulinacciSurvivalCopulaFun α α₁ α₂ u 0 = 0 := by
  simp [mulinacciSurvivalCopulaFun_def]

/-- Uniform first marginal of `mulinacciSurvivalCopulaFun` along `v = 1` for `u ∈ (0, 1]`. -/
theorem mulinacciSurvivalCopulaFun_one_right {α α₁ α₂ u : ℝ} (hα : 0 < α)
    (hα₁1 : α₁ < 1) (hα₂1 : α₂ < 1) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    mulinacciSurvivalCopulaFun α α₁ α₂ u 1 = u := by
  have hcond : ¬(u ≤ 0 ∨ (1 : ℝ) ≤ 0) := by push Not; exact ⟨hu0, zero_lt_one⟩
  rw [mulinacciSurvivalCopulaFun_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
  have h1m1 : 1 - α₁ ≠ 0 := by linarith
  have h1m2 : 1 - α₂ ≠ 0 := by linarith
  have hu_ge1 : 1 ≤ u ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by linarith)
  have hratio_ge1 : 1 ≤ (u ^ (-α) - α₁) / (1 - α₁) := by rw [one_le_div (by linarith)]; linarith
  have h2 : ((1 : ℝ) ^ (-α) - α₂) / (1 - α₂) = 1 := by rw [Real.one_rpow]; field_simp [h1m2]
  rw [h2, max_eq_left hratio_ge1]
  have hsum : α₂ * ((u ^ (-α) - α₁) / (1 - α₁)) + α₁ * 1 +
      (1 - α₁ - α₂) * ((u ^ (-α) - α₁) / (1 - α₁)) = u ^ (-α) := by
    field_simp [h1m1]; ring
  rw [hsum, ← Real.rpow_mul hu0.le, show (-α) * (-1 / α) = 1 by field_simp [hα.ne'],
    Real.rpow_one]

/-- Uniform second marginal of `mulinacciSurvivalCopulaFun` along `u = 1` for `v ∈ (0, 1]`. -/
theorem mulinacciSurvivalCopulaFun_one_left {α α₁ α₂ v : ℝ} (hα : 0 < α)
    (hα₁1 : α₁ < 1) (hα₂1 : α₂ < 1) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    mulinacciSurvivalCopulaFun α α₁ α₂ 1 v = v := by
  have hcond : ¬((1 : ℝ) ≤ 0 ∨ v ≤ 0) := by push Not; exact ⟨zero_lt_one, hv0⟩
  rw [mulinacciSurvivalCopulaFun_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
  have h1m1 : 1 - α₁ ≠ 0 := by linarith
  have h1m2 : 1 - α₂ ≠ 0 := by linarith
  have hv_ge1 : 1 ≤ v ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv0 hv1 (by linarith)
  have hratio_ge1 : 1 ≤ (v ^ (-α) - α₂) / (1 - α₂) := by rw [one_le_div (by linarith)]; linarith
  have h1 : ((1 : ℝ) ^ (-α) - α₁) / (1 - α₁) = 1 := by rw [Real.one_rpow]; field_simp [h1m1]
  rw [h1, max_eq_right hratio_ge1]
  have hsum : α₂ * 1 + α₁ * ((v ^ (-α) - α₂) / (1 - α₂)) +
      (1 - α₁ - α₂) * ((v ^ (-α) - α₂) / (1 - α₂)) = v ^ (-α) := by
    field_simp [h1m2]; ring
  rw [hsum, ← Real.rpow_mul hv0.le, show (-α) * (-1 / α) = 1 by field_simp [hα.ne'],
    Real.rpow_one]

/-- Survival-Sklar representation of `mulinacciWeakLmp` via `mulinacciSurvivalCopulaFun`
(`\label{copula_G}`, `\label{C_alpha}`, line 741). -/
theorem mulinacciWeakLmp_eq_survivalCopula {α γ α₁ α₂ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (x y : ℝ) :
    mulinacciWeakLmp α γ α₁ α₂ x y =
      mulinacciSurvivalCopulaFun α α₁ α₂
        (mulinacciMarginal α γ α₁ x) (mulinacciMarginal α γ α₂ y) := by
  have hu_pos : 0 < mulinacciMarginal α γ α₁ x := mulinacciMarginal_pos α γ hα₁0 hα₁1 x
  have hv_pos : 0 < mulinacciMarginal α γ α₂ y := mulinacciMarginal_pos α γ hα₂0 hα₂1 y
  have h1m1 : 1 - α₁ ≠ 0 := by linarith
  have h1m2 : 1 - α₂ ≠ 0 := by linarith
  have hcond : ¬(mulinacciMarginal α γ α₁ x ≤ 0 ∨ mulinacciMarginal α γ α₂ y ≤ 0) := by
    push Not; exact ⟨hu_pos, hv_pos⟩
  rw [mulinacciSurvivalCopulaFun_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
  have hb1 : 0 < α₁ + (1 - α₁) * Real.exp (γ * x) :=
    add_pos hα₁0 (mul_pos (by linarith) (Real.exp_pos _))
  have hb2 : 0 < α₂ + (1 - α₂) * Real.exp (γ * y) :=
    add_pos hα₂0 (mul_pos (by linarith) (Real.exp_pos _))
  have hinv1 : ((mulinacciMarginal α γ α₁ x) ^ (-α) - α₁) / (1 - α₁) = Real.exp (γ * x) := by
    rw [mulinacciMarginal_def, ← Real.rpow_mul hb1.le,
      show (-1 / α) * (-α) = 1 by field_simp [hα.ne'], Real.rpow_one]
    field_simp [h1m1]; ring
  have hinv2 : ((mulinacciMarginal α γ α₂ y) ^ (-α) - α₂) / (1 - α₂) = Real.exp (γ * y) := by
    rw [mulinacciMarginal_def, ← Real.rpow_mul hb2.le,
      show (-1 / α) * (-α) = 1 by field_simp [hα.ne'], Real.rpow_one]
    field_simp [h1m2]; ring
  have hmax : max (Real.exp (γ * x)) (Real.exp (γ * y)) = Real.exp (γ * max x y) := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy,
        max_eq_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hγ.le))]
    · rw [max_eq_left hyx,
        max_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyx hγ.le))]
  rw [hinv1, hinv2, hmax, mulinacciWeakLmp_def]

/-- Conditioning a strict bivariate survival function `F` on survival beyond `(t, t)` (`t ≥ 0`)
preserves `IsStrictBivariateSurvival`. -/
theorem isStrictBivariateSurvival_weakBivariateResidualSurvival {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {t : ℝ} (ht : 0 ≤ t) :
    IsStrictBivariateSurvival (weakBivariateResidualSurvival F t) :=
  hF.weakBivariateResidualSurvival ht

/-- Genuine `ProbabilityTheory.Copula` of `mulinacciWeakLmp α γ α₁ α₂`. -/
def mulinacciSurvivalCopula {α γ α₁ α₂ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) : Copula :=
  (isStrictBivariateSurvival_mulinacciWeakLmp hα hγ hα₁0 hα₂0 hα₁₂).survivalCopula

/-- Pointwise agreement of `mulinacciSurvivalCopula` with `mulinacciSurvivalCopulaFun` on
`unitInterval × unitInterval`. -/
@[simp]
theorem mulinacciSurvivalCopula_apply {α γ α₁ α₂ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (u v : unitInterval) :
    mulinacciSurvivalCopula hα hγ hα₁0 hα₂0 hα₁₂ u v =
      mulinacciSurvivalCopulaFun α α₁ α₂ u v := by
  let hF := isStrictBivariateSurvival_mulinacciWeakLmp hα hγ hα₁0 hα₂0 hα₁₂
  change hF.survivalCopula u v = mulinacciSurvivalCopulaFun α α₁ α₂ u v
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
  · rw [← hu0, Copula.zero_left, Set.Icc.coe_zero, mulinacciSurvivalCopulaFun_zero_left]
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := v)) with hv0 | hv
  · rw [← hv0, Copula.zero_right, Set.Icc.coe_zero, mulinacciSurvivalCopulaFun_zero_right]
  have hα₁1 : α₁ < 1 := by linarith
  have hα₂1 : α₂ < 1 := by linarith
  have hmx : mulinacciMarginal α γ α₁ (survivalInv _ hF.fst_survival u) = u := by
    rw [← mulinacciWeakLmp_zero_right hα₁0 hα₁1 (survivalInv_nonneg _ hF.fst_survival u)]
    exact apply_survivalInv _ hF.fst_survival hu
  have hmy : mulinacciMarginal α γ α₂ (survivalInv _ hF.snd_survival v) = v := by
    rw [← mulinacciWeakLmp_zero_left hα₂0 hα₂1 (survivalInv_nonneg _ hF.snd_survival v)]
    exact apply_survivalInv _ hF.snd_survival hv
  rw [hF.coe_survivalCopula_of_pos hu hv]
  change mulinacciWeakLmp α γ α₁ α₂ _ _ = mulinacciSurvivalCopulaFun α α₁ α₂ u v
  rw [mulinacciWeakLmp_eq_survivalCopula hα hγ hα₁0 hα₁1 hα₂0 hα₂1, hmx, hmy]

private lemma weakBivariateResidualSurvival_of_orderIso_mulinacci {α γ α₁ α₂ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (h : unitInterval ≃o unitInterval) {F : ℝ → ℝ → ℝ}
    (hF : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y →
      F x y = (h (projUnit (mulinacciWeakLmp α γ α₁ α₂ x y)) : ℝ))
    {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weakBivariateResidualSurvival F t x y =
      (tailTimeDistortion h ((γ / α) * t) (projUnit (F x y)) : ℝ) := by
  have hGxy_pos := mulinacciWeakLmp_pos α γ hα₁ hα₂ hα₁₂ x y
  have hGxy_le := mulinacciWeakLmp_le_one hα hγ.le hα₁ hα₂ hα₁₂ hx hy
  have hGtt : mulinacciWeakLmp α γ α₁ α₂ t t = Real.exp (-((γ / α) * t)) := by
    rw [mulinacciWeakLmp_diag]; congr 2; ring
  have hst : 0 ≤ (γ / α) * t := mul_nonneg (div_nonneg hγ.le hα.le) ht
  have hp_tt : projUnit (mulinacciWeakLmp α γ α₁ α₂ t t) = expNegUnit ((γ / α) * t) := by
    ext; rw [hGtt, coe_expNegUnit hst,
      coe_projUnit_of_mem (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))]
  have hp_add : projUnit (mulinacciWeakLmp α γ α₁ α₂ (x + t) (y + t)) =
      expNegUnit ((γ / α) * t) * projUnit (mulinacciWeakLmp α γ α₁ α₂ x y) := by
    ext; rw [coe_projUnit_of_mem (mulinacciWeakLmp_pos α γ hα₁ hα₂ hα₁₂ _ _).le
        (mulinacciWeakLmp_le_one hα hγ.le hα₁ hα₂ hα₁₂ (add_nonneg hx ht) (add_nonneg hy ht)),
      mulinacciWeakLmp_add_diag hα₁ hα₂ hα₁₂, hGtt, Set.Icc.coe_mul, coe_expNegUnit hst,
      coe_projUnit_of_mem hGxy_pos.le hGxy_le, mul_comm]
  have hp_F : projUnit (F x y) = h (projUnit (mulinacciWeakLmp α γ α₁ α₂ x y)) := by
    ext; rw [hF hx hy, coe_projUnit_of_mem (h _).2.1 (h _).2.2]
  rw [weakBivariateResidualSurvival_def, hF (add_nonneg hx ht) (add_nonneg hy ht), hF ht ht,
    hp_tt, hp_add, coe_tailTimeDistortion, hp_F, h.symm_apply_apply]

private lemma satisfiesGenWeakMO_of_orderIso_mulinacci {γ α₁ α₂ : ℝ} (hγ : 0 < γ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (h : unitInterval ≃o unitInterval) {F : ℝ → ℝ → ℝ}
    (hF : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y →
      F x y = (h (projUnit (mulinacciWeakLmp γ γ α₁ α₂ x y)) : ℝ)) :
    SatisfiesGenWeakMO F (tailTimeDistortion h) :=
  (satisfiesGenWeakMO_iff_def _ _).mpr ⟨tailTimeDistortion_zero h, fun {t x y} ht hx hy ↦ by
    simpa only [div_self hγ.ne', one_mul] using
      weakBivariateResidualSurvival_of_orderIso_mulinacci hγ hγ hα₁ hα₂ hα₁₂ h hF ht hx hy⟩

/-- Diagonal formula for `mulinacciSurvivalCopulaFun` when `α₁ ≥ α₂` and `u ∈ (0, 1)`
(line 746). -/
theorem mulinacciSurvivalCopulaFun_diag_of_ge {α α₁ α₂ u : ℝ} (hα : 0 < α)
    (hα₂₁ : α₂ ≤ α₁) (hα₁1 : α₁ < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    mulinacciSurvivalCopulaFun α α₁ α₂ u u =
      (u ^ (-α) * (1 + α₁ / (1 - α₂)) - α₁ / (1 - α₂)) ^ (-1 / α) := by
  have hcond : ¬(u ≤ 0 ∨ u ≤ 0) := by push Not; exact ⟨hu0, hu0⟩
  rw [mulinacciSurvivalCopulaFun_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
  have h1m1 : 0 < 1 - α₁ := by linarith
  have h1m2 : 0 < 1 - α₂ := by linarith
  have hu_gt1 : 1 < u ^ (-α) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hu0 hu1 (by linarith)
  have hle : (u ^ (-α) - α₂) / (1 - α₂) ≤ (u ^ (-α) - α₁) / (1 - α₁) := by
    rw [div_le_div_iff₀ h1m2 h1m1]; nlinarith
  rw [max_eq_left hle]
  congr 1; field_simp [h1m1.ne', h1m2.ne']; ring

private lemma tendsto_rpow_nhdsWithin_Ioo_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[Ioo 0 1] 0) (𝓝 0) := by
  have hlog : Tendsto Real.log (𝓝[Ioo 0 1] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ hx.1)
  refine (Real.tendsto_exp_atBot.comp (hlog.atBot_mul_const hp)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x ⟨hx0, _⟩
  exact (Real.rpow_def_of_pos hx0 p).symm

/-- Lower tail dependence limit `((1 - α₂) / (1 + α₁ - α₂))^{1 / α}` of
`mulinacciSurvivalCopulaFun` for `α₁ ≥ α₂` (line 747). -/
theorem tendsto_mulinacciSurvivalCopulaFun_lower_quotient {α α₁ α₂ : ℝ} (hα : 0 < α)
    (hα₁0 : 0 < α₁) (hα₂₁ : α₂ ≤ α₁) (hα₁1 : α₁ < 1) :
    Tendsto (fun u : ℝ ↦ mulinacciSurvivalCopulaFun α α₁ α₂ u u / u)
      (𝓝[Set.Ioo 0 1] 0) (𝓝 (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α))) := by
  have h1m2 : 0 < 1 - α₂ := by linarith
  let p : ℝ := 1 + α₁ / (1 - α₂)
  let q : ℝ := α₁ / (1 - α₂)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hbase : Tendsto (fun u : ℝ ↦ p - q * u ^ α) (𝓝[Ioo 0 1] 0) (𝓝 p) := by
    simpa using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_Ioo_zero hα))
  have hrpow : Tendsto (fun u : ℝ ↦ (p - q * u ^ α) ^ (-1 / α))
      (𝓝[Ioo 0 1] 0) (𝓝 (p ^ (-1 / α))) :=
    (Real.continuousAt_rpow_const p (-1 / α) (Or.inl hp_pos.ne')).tendsto.comp hbase
  have hp_nn : 0 ≤ (1 + α₁ - α₂) / (1 - α₂) := div_nonneg (by linarith) h1m2.le
  rw [show p ^ (-1 / α) = ((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α) by
    rw [show p = (1 + α₁ - α₂) / (1 - α₂) by dsimp only [p]; field_simp [h1m2.ne']; ring,
      show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg hp_nn,
      ← Real.inv_rpow hp_nn (1 / α), inv_div]] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u ⟨hu0, hu1⟩
  rw [mulinacciSurvivalCopulaFun_diag_of_ge hα hα₂₁ hα₁1 hu0 hu1]
  have hpos_term : 0 < u ^ (-α) * p - q := by
    have := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hu0 hu1 (by linarith : -α < 0)
    dsimp only [p, q]; nlinarith [div_pos hα₁0 h1m2]
  have hsub_pos : 0 < p - q * u ^ α := by
    have h1 : (u ^ (-α) * p - q) * u ^ α = p - q * u ^ α := by
      rw [sub_mul, mul_assoc, mul_comm p (u ^ α), ← mul_assoc, ← Real.rpow_add hu0,
        neg_add_cancel, Real.rpow_zero, one_mul]
    exact h1 ▸ mul_pos hpos_term (Real.rpow_pos_of_pos hu0 α)
  have hu_rpow : (u ^ α) ^ (-1 / α) = u⁻¹ := by
    rw [← Real.rpow_mul hu0.le, show α * (-1 / α) = -(1 : ℝ) by field_simp [hα.ne'],
      Real.rpow_neg hu0.le, Real.rpow_one]
  calc (p - q * u ^ α) ^ (-1 / α)
      = ((p - q * u ^ α) / u ^ α) ^ (-1 / α) / u := by
          rw [Real.div_rpow hsub_pos.le (Real.rpow_pos_of_pos hu0 α).le, hu_rpow,
            div_div, inv_mul_cancel₀ hu0.ne', div_one]
    _ = (u ^ (-α) * p - q) ^ (-1 / α) / u := by
          congr 2
          rw [sub_div, mul_div_assoc, div_self (Real.rpow_pos_of_pos hu0 α).ne', mul_one,
            div_eq_mul_inv, ← Real.rpow_neg hu0.le, mul_comm p]

/-- The lower tail dependence coefficient `((1 - α₂) / (1 + α₁ - α₂))^{1 / α}` lies in `(0, 1)`
(line 747). -/
theorem mulinacciLowerTailDep_mem_Ioo {α α₁ α₂ : ℝ} (hα : 0 < α)
    (hα₁0 : 0 < α₁) (hα₂1 : α₂ < 1) :
    ((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1m2 : 0 < 1 - α₂ := by linarith
  have hden : 0 < 1 + α₁ - α₂ := by linarith
  exact ⟨Real.rpow_pos_of_pos (div_pos h1m2 hden) _,
    Real.rpow_lt_one (div_nonneg h1m2.le hden.le) ((div_lt_one hden).mpr (by linarith))
      (one_div_pos.mpr hα)⟩

/-- Order automorphism `h(x) = 1 - (1 - x^{γ / α})^a` on `unitInterval` for Sibuya mixing
(`Example 3.1`, item 3, `a, α, γ > 0`). -/
def sibuyaMixOrderIso (a α γ : ℝ) (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ) :
    unitInterval ≃o unitInterval where
  toFun x :=
    have hxp := Real.rpow_le_one x.2.1 x.2.2 (div_pos hγ hα).le
    have h1 : (1 - (x : ℝ) ^ (γ / α)) ^ a ≤ 1 :=
      Real.rpow_le_one (by linarith) (by linarith [Real.rpow_nonneg x.2.1 (γ / α)]) ha.le
    ⟨1 - (1 - (x : ℝ) ^ (γ / α)) ^ a, by linarith,
      sub_le_self 1 (Real.rpow_nonneg (by linarith) a)⟩
  invFun y :=
    have hp := div_pos hγ hα
    have hy1 : (1 - (y : ℝ)) ^ (1 / a) ≤ 1 :=
      Real.rpow_le_one (by linarith [y.2.2]) (by linarith [y.2.1]) (one_div_pos.mpr ha).le
    have hy_nn : 0 ≤ (1 - (y : ℝ)) ^ (1 / a) :=
      Real.rpow_nonneg (by linarith [y.2.2]) (1 / a)
    ⟨(1 - (1 - (y : ℝ)) ^ (1 / a)) ^ (1 / (γ / α)), Real.rpow_nonneg (by linarith) _,
      Real.rpow_le_one (by linarith) (by linarith) (one_div_pos.mpr hp).le⟩
  left_inv x := by
    have hp := div_pos hγ hα
    have hxp := Real.rpow_le_one x.2.1 x.2.2 hp.le
    ext; dsimp only
    rw [sub_sub_cancel, ← Real.rpow_mul (by linarith), mul_one_div_cancel ha.ne', Real.rpow_one,
      sub_sub_cancel, ← Real.rpow_mul x.2.1, mul_one_div_cancel hp.ne', Real.rpow_one]
  right_inv y := by
    have hp := div_pos hγ hα
    have hy1 : (1 - (y : ℝ)) ^ (1 / a) ≤ 1 :=
      Real.rpow_le_one (by linarith [y.2.2]) (by linarith [y.2.1]) (one_div_pos.mpr ha).le
    ext; dsimp only
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hp.ne', Real.rpow_one,
      sub_sub_cancel, ← Real.rpow_mul (by linarith [y.2.2]), one_div_mul_cancel ha.ne',
      Real.rpow_one, sub_sub_cancel]
  map_rel_iff' {x₁ x₂} := by
    have hp := div_pos hγ hα
    change 1 - (1 - (x₁ : ℝ) ^ (γ / α)) ^ a ≤ 1 - (1 - (x₂ : ℝ) ^ (γ / α)) ^ a ↔
      (x₁ : ℝ) ≤ (x₂ : ℝ)
    rw [sub_le_sub_iff_left,
      Real.rpow_le_rpow_iff (by linarith [Real.rpow_le_one x₂.2.1 x₂.2.2 hp.le])
        (by linarith [Real.rpow_le_one x₁.2.1 x₁.2.2 hp.le]) ha,
      sub_le_sub_iff_left, Real.rpow_le_rpow_iff x₁.2.1 x₂.2.1 hp]

private lemma mulinacciWeakLmp_half_diag {γ z : ℝ} (hγ : γ ≠ 0) (hz : 0 < z) :
    mulinacciWeakLmp γ γ (1 / 2) (1 / 2) (-Real.log z) (-Real.log z) = z ∧
      (1 / 2 : ℝ) * Real.exp (γ * -Real.log z) + 1 / 2 * Real.exp (γ * -Real.log z) +
        (1 - 1 / 2 - 1 / 2) * Real.exp (γ * max (-Real.log z) (-Real.log z)) = z ^ (-γ) := by
  refine ⟨?_, ?_⟩
  · rw [mulinacciWeakLmp_diag, show -(γ * -Real.log z / γ) = Real.log z by field_simp [hγ]]
    exact Real.exp_log hz
  · rw [max_self, show (1 / 2 : ℝ) * Real.exp (γ * -Real.log z) +
        1 / 2 * Real.exp (γ * -Real.log z) +
        (1 - 1 / 2 - 1 / 2) * Real.exp (γ * -Real.log z) = Real.exp (γ * -Real.log z) by ring,
      Real.rpow_def_of_pos hz]; congr 1; ring

private lemma sibuyaMixGen_eq_of_pos {a α γ z : ℝ} (hγ : γ ≠ 0) (hz : 0 < z) :
    sibuyaMixGen a α γ z = 1 - (1 - z ^ (γ / α)) ^ a := by
  have h := sibuyaMixSurvival_eq_closed (a := a) (α := α) hγ (α₁ := 1 / 2) (α₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (x := -Real.log z) (y := -Real.log z)
  obtain ⟨hm, hb⟩ := mulinacciWeakLmp_half_diag hγ hz
  rw [hm] at h
  rw [← h.1, h.2, hb, ← Real.rpow_mul hz.le, show (-γ) * (-1 / α) = γ / α by ring]

private lemma logSeriesMixGen_eq_of_pos {θ α γ z : ℝ} (hγ : γ ≠ 0) (hz : 0 < z) :
    logSeriesMixGen θ α γ z = Real.log (1 + θ * z ^ (γ / α)) / Real.log (θ + 1) := by
  have h := logSeriesMixSurvival_eq_closed (θ := θ) (α := α) hγ (α₁ := 1 / 2) (α₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (x := -Real.log z) (y := -Real.log z)
  obtain ⟨hm, hb⟩ := mulinacciWeakLmp_half_diag hγ hz
  rw [hm] at h
  rw [← h.1, h.2, hb, ← Real.rpow_mul hz.le, show (-γ) * (-1 / α) = γ / α by ring]

/-- Coercion of `sibuyaMixOrderIso` on `unitInterval`. -/
@[simp]
theorem coe_sibuyaMixOrderIso (a α γ : ℝ) (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    (x : unitInterval) :
    (sibuyaMixOrderIso a α γ ha hα hγ x : ℝ) = 1 - (1 - (x : ℝ) ^ (γ / α)) ^ a := (rfl)

/-- Coercion of `sibuyaMixOrderIso` matches `sibuyaMixGen` on positive `x : unitInterval`. -/
theorem coe_sibuyaMixOrderIso_eq_gen {a α γ : ℝ} (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    {x : unitInterval} (hx : 0 < (x : ℝ)) :
    (sibuyaMixOrderIso a α γ ha hα hγ x : ℝ) = sibuyaMixGen a α γ x := by
  rw [coe_sibuyaMixOrderIso, sibuyaMixGen_eq_of_pos hγ.ne' hx]

/-- Order automorphism `h(x) = ln(1 + θ x^{γ / α}) / ln(θ + 1)` on `unitInterval` for
logarithmic series mixing (`Example 3.1`, item 4, `θ ∈ (-1, 0)`, `α, γ > 0`). -/
def logSeriesMixOrderIso (θ α γ : ℝ) (hθ0 : -1 < θ) (hθ1 : θ < 0) (hα : 0 < α) (hγ : 0 < γ) :
    unitInterval ≃o unitInterval where
  toFun x :=
    have hp := div_pos hγ hα
    have hlog := Real.log_neg (by linarith : 0 < θ + 1) (by linarith)
    have hxp := Real.rpow_le_one x.2.1 x.2.2 hp.le
    ⟨Real.log (1 + θ * (x : ℝ) ^ (γ / α)) / Real.log (θ + 1),
      div_nonneg_of_nonpos (Real.log_nonpos (by nlinarith)
        (by nlinarith [Real.rpow_nonneg x.2.1 (γ / α)])) hlog.le,
      (div_le_one_of_neg hlog).mpr (Real.log_le_log (by linarith) (by nlinarith))⟩
  invFun y :=
    have hp := div_pos hγ hα
    have hpow_le := Real.rpow_le_one (by linarith : 0 ≤ θ + 1) (by linarith) y.2.1
    have hpow_ge : θ + 1 ≤ (θ + 1) ^ (y : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) y.2.2
    have hbase_nn := div_nonneg_of_nonpos (by linarith : (θ + 1) ^ (y : ℝ) - 1 ≤ 0) hθ1.le
    ⟨(((θ + 1) ^ (y : ℝ) - 1) / θ) ^ (1 / (γ / α)), Real.rpow_nonneg hbase_nn _,
      Real.rpow_le_one hbase_nn ((div_le_one_of_neg hθ1).mpr (by linarith))
        (one_div_pos.mpr hp).le⟩
  left_inv x := by
    have hp := div_pos hγ hα
    have hθp1_pos : 0 < θ + 1 := by linarith
    have hlog_ne := (Real.log_neg hθp1_pos (by linarith)).ne
    have hxp := Real.rpow_le_one x.2.1 x.2.2 hp.le
    ext; dsimp only
    rw [Real.rpow_def_of_pos hθp1_pos, mul_div_cancel₀ _ hlog_ne,
      Real.exp_log (by nlinarith), add_sub_cancel_left, mul_div_cancel_left₀ _ hθ1.ne,
      ← Real.rpow_mul x.2.1, mul_one_div_cancel hp.ne', Real.rpow_one]
  right_inv y := by
    have hp := div_pos hγ hα
    have hlog_ne := (Real.log_neg (by linarith : 0 < θ + 1) (by linarith)).ne
    have hpow_le := Real.rpow_le_one (by linarith : 0 ≤ θ + 1) (by linarith) y.2.1
    ext; dsimp only
    rw [← Real.rpow_mul (div_nonneg_of_nonpos (by linarith) hθ1.le), one_div_mul_cancel hp.ne',
      Real.rpow_one, mul_div_cancel₀ _ hθ1.ne, add_sub_cancel, Real.log_rpow (by linarith),
      mul_div_cancel_right₀ _ hlog_ne]
  map_rel_iff' {x₁ x₂} := by
    have hp := div_pos hγ hα
    have hlog_neg := Real.log_neg (by linarith : 0 < θ + 1) (by linarith)
    have hx₁ := Real.rpow_le_one x₁.2.1 x₁.2.2 hp.le
    have hx₂ := Real.rpow_le_one x₂.2.1 x₂.2.2 hp.le
    change Real.log (1 + θ * (x₁ : ℝ) ^ (γ / α)) / Real.log (θ + 1) ≤
      Real.log (1 + θ * (x₂ : ℝ) ^ (γ / α)) / Real.log (θ + 1) ↔ (x₁ : ℝ) ≤ (x₂ : ℝ)
    have hdiv_neg : ∀ a b : ℝ, a / Real.log (θ + 1) ≤ b / Real.log (θ + 1) ↔ b ≤ a := fun a b ↦ by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm a, mul_comm b,
        mul_le_mul_left_of_neg (inv_lt_zero.mpr hlog_neg)]
    rw [hdiv_neg, Real.log_le_log_iff (by nlinarith) (by nlinarith), add_le_add_iff_left,
      mul_le_mul_left_of_neg hθ1, Real.rpow_le_rpow_iff x₁.2.1 x₂.2.1 hp]

/-- Coercion of `logSeriesMixOrderIso` on `unitInterval`. -/
@[simp]
theorem coe_logSeriesMixOrderIso (θ α γ : ℝ) (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) (x : unitInterval) :
    (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ x : ℝ) =
      Real.log (1 + θ * (x : ℝ) ^ (γ / α)) / Real.log (θ + 1) := (rfl)

/-- Coercion of `logSeriesMixOrderIso` matches `logSeriesMixGen` on positive `x : unitInterval`. -/
theorem coe_logSeriesMixOrderIso_eq_gen {θ α γ : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) {x : unitInterval} (hx : 0 < (x : ℝ)) :
    (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ x : ℝ) = logSeriesMixGen θ α γ x := by
  rw [coe_logSeriesMixOrderIso, logSeriesMixGen_eq_of_pos hγ.ne' hx]

/-- Power-law lower asymptotic `h(x) ~ a x^{γ / α}` (`x → 0⁺`) for Sibuya mixing (line 749). -/
theorem tendsto_sibuyaMixOrderIso_zero {a α γ : ℝ} (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun x : ℝ ↦ (sibuyaMixOrderIso a α γ ha hα hγ (projUnit x) : ℝ) / (a * x ^ (γ / α)))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - (1 - u) ^ a) a 0 := by
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ a) ((-1) * a * (1 - (0 : ℝ)) ^ (a - 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const (Or.inl (by norm_num))
    convert (hasDerivAt_const (0 : ℝ) 1).sub h2 using 1; simp
  have hslope : Tendsto (fun u : ℝ ↦ (1 - (1 - u) ^ a) / u) (𝓝[≠] 0) (𝓝 a) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _; simp [slope_def_field]
  have hxp_tend : Tendsto (fun x : ℝ ↦ x ^ (γ / α)) (𝓝[Ioo 0 1] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_nhdsWithin_Ioo_zero (div_pos hγ hα), by
      filter_upwards [self_mem_nhdsWithin] with x ⟨hx0, _⟩
      exact (Real.rpow_pos_of_pos hx0 _).ne'⟩
  have hcomp : Tendsto (fun x : ℝ ↦ ((1 - (1 - x ^ (γ / α)) ^ a) / x ^ (γ / α)) / a)
      (𝓝[Ioo 0 1] 0) (𝓝 (a / a)) := (hslope.comp hxp_tend).div_const a
  rw [div_self ha.ne'] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x ⟨hx0, hx1⟩
  rw [coe_sibuyaMixOrderIso, coe_projUnit_of_mem hx0.le hx1.le]; ring

/-- Power-law lower asymptotic `h(x) ~ (θ / ln(1 + θ)) x^{γ / α}` (`x → 0⁺`) for logarithmic
series mixing (line 751). -/
theorem tendsto_logSeriesMixOrderIso_zero {θ α γ : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun x : ℝ ↦
      (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ (projUnit x) : ℝ) /
        ((θ / Real.log (θ + 1)) * x ^ (γ / α)))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1) := by
  have hlog_ne : Real.log (θ + 1) ≠ 0 := (Real.log_neg (by linarith) (by linarith)).ne
  have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)).congr_deriv (by norm_num)
  have hslope : Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _; simp [slope_def_field]
  have hu_tend : Tendsto (fun x : ℝ ↦ θ * x ^ (γ / α)) (𝓝[Ioo 0 1] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_Ioo_zero (div_pos hγ hα)),
        by filter_upwards [self_mem_nhdsWithin] with x ⟨hx0, _⟩
           exact mul_ne_zero hθ1.ne (Real.rpow_pos_of_pos hx0 _).ne'⟩
  refine (hslope.comp hu_tend).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x ⟨hx0, hx1⟩
  rw [coe_logSeriesMixOrderIso, coe_projUnit_of_mem hx0.le hx1.le]
  dsimp only [Function.comp_apply]
  field_simp [hlog_ne, hθ1.ne, (Real.rpow_pos_of_pos hx0 _).ne']

private lemma hasLowerTailDep_of_mulinacciDiag {γ α₁ α₂ : ℝ} (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂₁ : α₂ ≤ α₁) (hα₁1 : α₁ < 1) {C_G : Copula}
    (hCG_diag : ∀ u : unitInterval, C_G u u = mulinacciSurvivalCopulaFun γ α₁ α₂ u u) :
    C_G.HasLowerTailDep (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / γ)) := by
  rw [Copula.hasLowerTailDep_iff]
  refine (tendsto_mulinacciSurvivalCopulaFun_lower_quotient hγ hα₁0 hα₂₁ hα₁1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [C_G.lowerTailQuotient_of_mem_Ioo hu, hCG_diag]

/-- Lower tail dependence coefficient `((1 - α₂) / (1 + α₁ - α₂))^{1 / α}` of
`mulinacciSurvivalCopula` for `α₂ ≤ α₁`. -/
theorem hasLowerTailDep_mulinacciSurvivalCopula {α γ α₁ α₂ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₂₁ : α₂ ≤ α₁) (hα₁₂ : α₁ + α₂ ≤ 1) :
    (mulinacciSurvivalCopula hα hγ hα₁0 hα₂0 hα₁₂).HasLowerTailDep
      (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α)) :=
  hasLowerTailDep_of_mulinacciDiag hα hα₁0 hα₂₁ (by linarith)
    (fun u ↦ mulinacciSurvivalCopula_apply hα hγ hα₁0 hα₂0 hα₁₂ u u)

/-- **Example 5.4, item 1 (Sibuya mixing, line 749)**: for all `t ≥ 0`,
`λ_L(C_t) = λ_L(C) = ((1 - α₂) / (1 + α₁ - α₂))^{1 / α}`. -/
theorem example5_4_sibuya_lowerTailDep {a α γ α₁ α₂ t : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂₁ : α₂ ≤ α₁) (hα₁1 : α₁ < 1) (ht : 0 ≤ t)
    {C_G C C_t : Copula}
    (hCG_diag : ∀ u : unitInterval, C_G u u = mulinacciSurvivalCopulaFun γ α₁ α₂ u u)
    (hdiag0 : ∀ u : unitInterval,
      C u u = (Copula.distortFun (sibuyaMixOrderIso a α γ ha hα hγ) C_G u u : ℝ))
    (hdiagt : ∀ u : unitInterval,
      C_t u u =
        (Copula.distortFun (tailTimeDistortion (sibuyaMixOrderIso a α γ ha hα hγ) t)
          C u u : ℝ)) :
    C.HasLowerTailDep (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α)) ∧
      C_t.HasLowerTailDep (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α)) := by
  have hres := lemma5_1_part1 (sibuyaMixOrderIso a α γ ha hα hγ) ha (div_pos hγ hα) ht
    (tendsto_sibuyaMixOrderIso_zero ha hα hγ) hdiag0 hdiagt
    (hasLowerTailDep_of_mulinacciDiag hγ hα₁0 hα₂₁ hα₁1 hCG_diag)
  have hexp : (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / γ)) ^ (γ / α) =
      ((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α) := by
    rw [← Real.rpow_mul (div_nonneg (by linarith) (by linarith)),
      show (1 / γ) * (γ / α) = 1 / α by field_simp [hγ.ne', hα.ne']]
  rwa [hexp] at hres

/-- **Example 5.4, item 2 (Logarithmic series mixing, line 752)**: for all `t ≥ 0`,
`λ_L(C_t) = λ_L(C) = ((1 - α₂) / (1 + α₁ - α₂))^{1 / α}`. -/
theorem example5_4_logSeries_lowerTailDep {θ α γ α₁ α₂ t : ℝ}
    (hθ0 : -1 < θ) (hθ1 : θ < 0) (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂₁ : α₂ ≤ α₁) (hα₁1 : α₁ < 1) (ht : 0 ≤ t)
    {C_G C C_t : Copula}
    (hCG_diag : ∀ u : unitInterval, C_G u u = mulinacciSurvivalCopulaFun γ α₁ α₂ u u)
    (hdiag0 : ∀ u : unitInterval,
      C u u =
        (Copula.distortFun (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ) C_G u u : ℝ))
    (hdiagt : ∀ u : unitInterval,
      C_t u u =
        (Copula.distortFun (tailTimeDistortion (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ) t)
          C u u : ℝ)) :
    C.HasLowerTailDep (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α)) ∧
      C_t.HasLowerTailDep (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α)) := by
  have hlog_neg : Real.log (θ + 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have hb_pos : 0 < θ / Real.log (θ + 1) := div_pos_of_neg_of_neg hθ1 hlog_neg
  have hres := lemma5_1_part1 (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ) hb_pos (div_pos hγ hα) ht
    (tendsto_logSeriesMixOrderIso_zero hθ0 hθ1 hα hγ) hdiag0 hdiagt
    (hasLowerTailDep_of_mulinacciDiag hγ hα₁0 hα₂₁ hα₁1 hCG_diag)
  have hexp : (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / γ)) ^ (γ / α) =
      ((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α) := by
    rw [← Real.rpow_mul (div_nonneg (by linarith) (by linarith)),
      show (1 / γ) * (γ / α) = 1 / α by field_simp [hγ.ne', hα.ne']]
  rwa [hexp] at hres

/-- Genuine survival `Copula` of the Sibuya-mixed Mulinacci survival distribution
`sibuyaMixSurvival a α γ α₁ α₂`. -/
def sibuyaMixCopula {a α γ α₁ α₂ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    Copula :=
  (isStrictBivariateSurvival_sibuyaMixSurvival ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂).survivalCopula

/-- Genuine residual survival `Copula` of `weakBivariateResidualSurvival (sibuyaMixSurvival ...) t`
for `t ≥ 0`. -/
def sibuyaMixResidualCopula {a α γ α₁ α₂ t : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (ht : 0 ≤ t) : Copula :=
  (isStrictBivariateSurvival_weakBivariateResidualSurvival
    (isStrictBivariateSurvival_sibuyaMixSurvival ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂) ht).survivalCopula

private lemma sibuyaMixSurvival_eq_orderIso_mulinacci {a α γ α₁ α₂ : ℝ} (ha0 : 0 < a)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sibuyaMixSurvival a α γ α₁ α₂ x y =
      (sibuyaMixOrderIso a α γ ha0 hα hγ (projUnit (mulinacciWeakLmp γ γ α₁ α₂ x y)) : ℝ) := by
  have hG_pos := mulinacciWeakLmp_pos γ γ hα₁0 hα₂0 hα₁₂ x y
  have hG_le := mulinacciWeakLmp_le_one hγ hγ.le hα₁0 hα₂0 hα₁₂ hx hy
  have hp_pos : 0 < (projUnit (mulinacciWeakLmp γ γ α₁ α₂ x y) : ℝ) :=
    (coe_projUnit_of_mem hG_pos.le hG_le).symm ▸ hG_pos
  rw [coe_sibuyaMixOrderIso_eq_gen ha0 hα hγ hp_pos, coe_projUnit_of_mem hG_pos.le hG_le,
    (sibuyaMixSurvival_eq_closed hγ.ne' hα₁0 hα₂0 hα₁₂).1]

/-- Exact `Copula.distortFun` identity for `sibuyaMixCopula` on `unitInterval × unitInterval`. -/
theorem sibuyaMixCopula_eq_distortFun {a α γ α₁ α₂ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (u v : unitInterval) :
    sibuyaMixCopula ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂ u v =
      (Copula.distortFun (sibuyaMixOrderIso a α γ ha0 hα hγ)
        (mulinacciSurvivalCopula hγ hγ hα₁0 hα₂0 hα₁₂) u v : ℝ) :=
  survivalCopula_eq_distortFun _ _ (sibuyaMixOrderIso a α γ ha0 hα hγ)
    (fun _ _ hx hy ↦ sibuyaMixSurvival_eq_orderIso_mulinacci ha0 hα hγ hα₁0 hα₂0 hα₁₂ hx hy)
    u v

/-- Exact time-dependent `Copula.distortFun` identity for `sibuyaMixResidualCopula` on
`unitInterval × unitInterval`. -/
theorem sibuyaMixResidualCopula_eq_distortFun {a α γ α₁ α₂ t : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (ht : 0 ≤ t) (u v : unitInterval) :
    sibuyaMixResidualCopula ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂ ht u v =
      (Copula.distortFun (tailTimeDistortion (sibuyaMixOrderIso a α γ ha0 hα hγ) t)
        (sibuyaMixCopula ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂) u v : ℝ) := by
  dsimp only [sibuyaMixResidualCopula, sibuyaMixCopula]
  exact (survivalCopula_weakBivariateResidualSurvival _ (satisfiesGenWeakMO_of_orderIso_mulinacci
    hγ hα₁0 hα₂0 hα₁₂ (sibuyaMixOrderIso a α γ ha0 hα hγ) fun _ _ hx hy ↦
      sibuyaMixSurvival_eq_orderIso_mulinacci ha0 hα hγ hα₁0 hα₂0 hα₁₂ hx hy) ht u v).trans
    (by rw [coe_timeDependentCopulaFun])

/-- **Example 5.4, item 1 (unconditional concrete `Copula` version, line 749)**: for all
`t ≥ 0`, `λ_L(C_t) = λ_L(C) = ((1 - α₂) / (1 + α₁ - α₂))^{1 / α}` for Sibuya mixing. -/
theorem example5_4_sibuya_copula_lowerTailDep {a α γ α₁ α₂ t : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₂₁ : α₂ ≤ α₁) (hα₁₂ : α₁ + α₂ ≤ 1) (ht : 0 ≤ t) :
    (sibuyaMixCopula ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂).HasLowerTailDep
      (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α)) ∧
    (sibuyaMixResidualCopula ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂ ht).HasLowerTailDep
      (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α)) :=
  example5_4_sibuya_lowerTailDep ha0 hα hγ hα₁0 hα₂₁ (by linarith) ht
    (fun u ↦ mulinacciSurvivalCopula_apply hγ hγ hα₁0 hα₂0 hα₁₂ u u)
    (fun u ↦ sibuyaMixCopula_eq_distortFun ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂ u u)
    (fun u ↦ sibuyaMixResidualCopula_eq_distortFun ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂ ht u u)

/-- Genuine survival `Copula` of `logSeriesMixSurvival θ α γ α₁ α₂`. -/
def logSeriesMixCopula {θ α γ α₁ α₂ : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    Copula :=
  (isStrictBivariateSurvival_logSeriesMixSurvival hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂).survivalCopula

/-- Genuine residual survival `Copula` of
`weakBivariateResidualSurvival (logSeriesMixSurvival ...) t` for `t ≥ 0`. -/
def logSeriesMixResidualCopula {θ α γ α₁ α₂ t : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (ht : 0 ≤ t) : Copula :=
  (isStrictBivariateSurvival_weakBivariateResidualSurvival
    (isStrictBivariateSurvival_logSeriesMixSurvival hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂)
    ht).survivalCopula

private lemma logSeriesMixSurvival_eq_orderIso_mulinacci {θ α γ α₁ α₂ : ℝ} (hθ0 : -1 < θ)
    (hθ1 : θ < 0) (hα : 0 < α) (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    logSeriesMixSurvival θ α γ α₁ α₂ x y =
      (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ
        (projUnit (mulinacciWeakLmp γ γ α₁ α₂ x y)) : ℝ) := by
  have hG_pos := mulinacciWeakLmp_pos γ γ hα₁0 hα₂0 hα₁₂ x y
  have hG_le := mulinacciWeakLmp_le_one hγ hγ.le hα₁0 hα₂0 hα₁₂ hx hy
  have hp_pos : 0 < (projUnit (mulinacciWeakLmp γ γ α₁ α₂ x y) : ℝ) :=
    (coe_projUnit_of_mem hG_pos.le hG_le).symm ▸ hG_pos
  rw [coe_logSeriesMixOrderIso_eq_gen hθ0 hθ1 hα hγ hp_pos, coe_projUnit_of_mem hG_pos.le hG_le,
    (logSeriesMixSurvival_eq_closed hγ.ne' hα₁0 hα₂0 hα₁₂).1]

/-- Exact `Copula.distortFun` identity for `logSeriesMixCopula` on `unitInterval²`. -/
theorem logSeriesMixCopula_eq_distortFun {θ α γ α₁ α₂ : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (u v : unitInterval) :
    logSeriesMixCopula hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂ u v =
      (Copula.distortFun (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ)
        (mulinacciSurvivalCopula hγ hγ hα₁0 hα₂0 hα₁₂) u v : ℝ) :=
  survivalCopula_eq_distortFun _ _ (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ)
    (fun _ _ hx hy ↦
      logSeriesMixSurvival_eq_orderIso_mulinacci hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂ hx hy) u v

/-- Exact time-dependent `Copula.distortFun` identity for `logSeriesMixResidualCopula` on
`unitInterval × unitInterval`. -/
theorem logSeriesMixResidualCopula_eq_distortFun {θ α γ α₁ α₂ t : ℝ} (hθ0 : -1 < θ)
    (hθ1 : θ < 0) (hα : 0 < α) (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) (ht : 0 ≤ t) (u v : unitInterval) :
    logSeriesMixResidualCopula hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂ ht u v =
      (Copula.distortFun (tailTimeDistortion (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ) t)
        (logSeriesMixCopula hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂) u v : ℝ) := by
  dsimp only [logSeriesMixResidualCopula, logSeriesMixCopula]
  exact (survivalCopula_weakBivariateResidualSurvival _ (satisfiesGenWeakMO_of_orderIso_mulinacci
    hγ hα₁0 hα₂0 hα₁₂ (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ) fun _ _ hx hy ↦
      logSeriesMixSurvival_eq_orderIso_mulinacci hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂ hx hy) ht u
      v).trans (by rw [coe_timeDependentCopulaFun])

/-- **Example 5.4, item 2 (unconditional concrete `Copula` version, line 752)**: for all
`t ≥ 0`, `λ_L(C_t) = λ_L(C) = ((1 - α₂) / (1 + α₁ - α₂))^{1 / α}` for logarithmic series mixing. -/
theorem example5_4_logSeries_copula_lowerTailDep {θ α γ α₁ α₂ t : ℝ}
    (hθ0 : -1 < θ) (hθ1 : θ < 0) (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₂₁ : α₂ ≤ α₁) (hα₁₂ : α₁ + α₂ ≤ 1) (ht : 0 ≤ t) :
    (logSeriesMixCopula hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂).HasLowerTailDep
      (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α)) ∧
    (logSeriesMixResidualCopula hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂ ht).HasLowerTailDep
      (((1 - α₂) / (1 + α₁ - α₂)) ^ (1 / α)) :=
  example5_4_logSeries_lowerTailDep hθ0 hθ1 hα hγ hα₁0 hα₂₁ (by linarith) ht
    (fun u ↦ mulinacciSurvivalCopula_apply hγ hγ hα₁0 hα₂0 hα₁₂ u u)
    (fun u ↦ logSeriesMixCopula_eq_distortFun hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂ u u)
    (fun u ↦ logSeriesMixResidualCopula_eq_distortFun hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂ ht u u)

/-- Counterexample witness showing that for `α = 1`, `γ = 2`, `α₁ = α₂ = 1/3`, the true lower
tail exponent `1 / α = 1` differs from the paper's misprinted `γ / α² = 2` (lines 749, 752),
directly refuting the printed lower-tail dependence value `(2 / 3)^(2 / 1^2)` on both concrete
`Copula` instances `sibuyaMixCopula` (`a = 1 / 2`) and `logSeriesMixCopula` (`θ = -1 / 2`). -/
theorem example5_4_paper_exponent_counterexample :
    ((1 - (1 / 3 : ℝ)) / (1 + (1 / 3 : ℝ) - (1 / 3 : ℝ))) ^ (1 / (1 : ℝ)) ≠
      ((1 - (1 / 3 : ℝ)) / (1 + (1 / 3 : ℝ) - (1 / 3 : ℝ))) ^ ((2 : ℝ) / (1 : ℝ) ^ 2) ∧
    ¬ (sibuyaMixCopula (a := 1 / 2) (α := 1) (γ := 2) (α₁ := 1 / 3) (α₂ := 1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).HasLowerTailDep ((2 / 3 : ℝ) ^ ((2 : ℝ) / (1 : ℝ) ^ 2)) ∧
    ¬ (logSeriesMixCopula (θ := -1 / 2) (α := 1) (γ := 2) (α₁ := 1 / 3) (α₂ := 1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).HasLowerTailDep ((2 / 3 : ℝ) ^ ((2 : ℝ) / (1 : ℝ) ^ 2)) := by
  have hne : ((1 - (1 / 3 : ℝ)) / (1 + (1 / 3 : ℝ) - (1 / 3 : ℝ))) ^ (1 / (1 : ℝ)) ≠
      (2 / 3 : ℝ) ^ ((2 : ℝ) / (1 : ℝ) ^ 2) := by norm_num
  have : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]; exact ⟨le_rfl, zero_le_one⟩)
  refine ⟨by norm_num, fun hbad ↦ hne ?_, fun hbad ↦ hne ?_⟩
  · have hgood := (example5_4_sibuya_copula_lowerTailDep (a := 1 / 2) (α := 1) (γ := 2)
      (α₁ := 1 / 3) (α₂ := 1 / 3) (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    exact tendsto_nhds_unique (Copula.hasLowerTailDep_iff.mp hgood)
      (Copula.hasLowerTailDep_iff.mp hbad)
  · have hgood := (example5_4_logSeries_copula_lowerTailDep (θ := -1 / 2) (α := 1) (γ := 2)
      (α₁ := 1 / 3) (α₂ := 1 / 3) (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    exact tendsto_nhds_unique (Copula.hasLowerTailDep_iff.mp hgood)
      (Copula.hasLowerTailDep_iff.mp hbad)

/-! ### 2. Example 5.5: Upper Tail Dependence for Sibuya and Logarithmic Series Mixing -/

/-- Upper tail dependence limit `(1 - (α₁ + α₂)) / (1 - α₂)` of `mulinacciSurvivalCopulaFun`
for `α₁ ≥ α₂` (line 783). -/
theorem tendsto_mulinacciSurvivalCopulaFun_upper_quotient {α α₁ α₂ : ℝ} (hα : 0 < α)
    (hα₂₁ : α₂ ≤ α₁) (hα₁1 : α₁ < 1) :
    Tendsto (fun u : ℝ ↦ (1 - 2 * u + mulinacciSurvivalCopulaFun α α₁ α₂ u u) / (1 - u))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 ((1 - (α₁ + α₂)) / (1 - α₂))) := by
  have h1m2 : 0 < 1 - α₂ := by linarith
  let p : ℝ := 1 + α₁ / (1 - α₂)
  let q : ℝ := α₁ / (1 - α₂)
  let g : ℝ → ℝ := fun u ↦ (u ^ (-α) * p - q) ^ (-1 / α)
  have hpq1 : (1 : ℝ) ^ (-α) * p - q = 1 := by rw [Real.one_rpow]; dsimp only [p, q]; ring
  have hg1 : g 1 = 1 := by dsimp only [g]; rw [hpq1, Real.one_rpow]
  have hd : HasDerivAt g p 1 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (-α)) (-α * (1 : ℝ) ^ (-α - 1)) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (-α) * p - q) ((-α) * p) 1 := by
      convert (h1.mul_const p).sub_const q using 1; simp
    have h3 : HasDerivAt g
        (((-α) * p) * (-1 / α) * ((1 : ℝ) ^ (-α) * p - q) ^ (-1 / α - 1)) 1 :=
      h2.rpow_const (Or.inl (by rw [hpq1]; exact one_ne_zero))
    convert h3 using 1; rw [hpq1, Real.one_rpow, mul_one]; field_simp [hα.ne']
  have hslope : Tendsto (fun u : ℝ ↦ 2 - (g u - g 1) / (u - 1))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 (2 - p)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 1 fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.2.ne)
    refine (tendsto_const_nhds.sub hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _; simp [slope_def_field]
  have hlim_eq : 2 - p = (1 - (α₁ + α₂)) / (1 - α₂) := by
    dsimp only [p]; field_simp [h1m2.ne']; ring
  rw [hlim_eq] at hslope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u ⟨hu0, hu1⟩
  rw [mulinacciSurvivalCopulaFun_diag_of_ge hα hα₂₁ hα₁1 hu0 hu1, hg1]
  have hne : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
  have hne' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1.ne
  dsimp only [g, p, q]; field_simp [hne, hne']; ring

/-- The upper tail dependence coefficient `(1 - (α₁ + α₂)) / (1 - α₂)` lies in `[0, 1)` when
`α₁ + α₂ ≤ 1` and `0 < α₁`, `α₂ < 1`. -/
theorem mulinacciUpperTailDep_mem_Ico {α₁ α₂ : ℝ} (hα₁0 : 0 < α₁) (hα₂1 : α₂ < 1)
    (hα₁₂ : α₁ + α₂ ≤ 1) :
    (1 - (α₁ + α₂)) / (1 - α₂) ∈ Set.Ico (0 : ℝ) 1 := by
  have h1m2 : 0 < 1 - α₂ := by linarith
  exact ⟨div_nonneg (by linarith) h1m2.le, (div_lt_one h1m2).mpr (by linarith)⟩

private def sibuyaMixDeriv (a α γ x : ℝ) : ℝ :=
  a * (γ / α) * x ^ (γ / α - 1) * (1 - x ^ (γ / α)) ^ (a - 1)

private lemma hasDerivAt_sibuyaMixOrderIso {a α γ : ℝ} (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ (sibuyaMixOrderIso a α γ ha hα hγ (projUnit y) : ℝ))
      (sibuyaMixDeriv a α γ x) x := by
  have hp : 0 < γ / α := div_pos hγ hα
  have hxp_lt1 : x ^ (γ / α) < 1 := Real.rpow_lt_one hx.1.le hx.2 hp
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - (1 - y ^ (γ / α)) ^ a) (sibuyaMixDeriv a α γ x) x := by
    have ha1 : HasDerivAt (fun y : ℝ ↦ y ^ (γ / α)) (1 * (γ / α) * x ^ (γ / α - 1)) x :=
      (hasDerivAt_id x).rpow_const (Or.inl hx.1.ne')
    have ha3 : HasDerivAt (fun y : ℝ ↦ (1 - y ^ (γ / α)) ^ a)
        ((-(1 * (γ / α) * x ^ (γ / α - 1))) * a * (1 - x ^ (γ / α)) ^ (a - 1)) x :=
      (ha1.const_sub 1).rpow_const (Or.inl (by linarith))
    convert (hasDerivAt_const x 1).sub ha3 using 1; dsimp only [sibuyaMixDeriv]; ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [coe_sibuyaMixOrderIso, coe_projUnit_of_mem hy.1.le hy.2.le]

private lemma continuousOn_sibuyaMixDeriv (a α γ : ℝ) (hγ : 0 < γ) (hα : 0 < α) :
    ContinuousOn (sibuyaMixDeriv a α γ) (Ioo 0 1) :=
  ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦
    Or.inl hx.1.ne')).mul ((continuousOn_const.sub (continuousOn_id.rpow_const
      fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hx.1.ne')).rpow_const
    fun x (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by
      have := Real.rpow_lt_one hx.1.le hx.2 (div_pos hγ hα); change 1 - x ^ (γ / α) ≠ 0; linarith)))

private lemma sibuyaMixDeriv_pos {a α γ : ℝ} (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < sibuyaMixDeriv a α γ x := by
  have hp := div_pos hγ hα
  have := Real.rpow_lt_one hx.1.le hx.2 hp
  exact mul_pos (mul_pos (mul_pos ha hp) (Real.rpow_pos_of_pos hx.1 _))
    (Real.rpow_pos_of_pos (by linarith) _)

/-- Upper tail asymptotic `1 - h(x) ~ (γ / α)^a (1 - x)^a` (`x → 1⁻`) for Sibuya mixing
(line 787). -/
theorem tendsto_sibuyaMixOrderIso_one {a α γ : ℝ} (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun x : ℝ ↦
      (1 - (sibuyaMixOrderIso a α γ ha hα hγ (projUnit x) : ℝ)) / ((γ / α) ^ a * (1 - x) ^ a))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 1) := by
  have hp := div_pos hγ hα
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ (γ / α)) (γ / α) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)
  have hslope : Tendsto (fun x : ℝ ↦ ((1 - x ^ (γ / α)) / (1 - x)) / (γ / α))
      (𝓝[Ioo 0 1] 1) (𝓝 1) := by
    have hdiv := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 1 fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ hx.2.ne)).div_const (γ / α)
    rw [div_self hp.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x ⟨_, hx1⟩
    simp only [slope_def_field, Real.one_rpow]
    congr 1; field_simp [sub_ne_zero.mpr hx1.ne', sub_ne_zero.mpr hx1.ne]; ring
  have hrpow : Tendsto (fun x : ℝ ↦ (((1 - x ^ (γ / α)) / (1 - x)) / (γ / α)) ^ a)
      (𝓝[Ioo 0 1] 1) (𝓝 1) := by
    simpa only [Real.one_rpow, Function.comp_def] using
      ((Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto.comp hslope)
  refine hrpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x ⟨hx0, hx1⟩
  rw [coe_sibuyaMixOrderIso, coe_projUnit_of_mem hx0.le hx1.le, sub_sub_cancel]
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have h1xp_pos : 0 < 1 - x ^ (γ / α) := sub_pos.mpr (Real.rpow_lt_one hx0.le hx1 hp)
  rw [Real.div_rpow (div_nonneg h1xp_pos.le h1x_pos.le) hp.le, Real.div_rpow h1xp_pos.le h1x_pos.le]
  field_simp [(Real.rpow_pos_of_pos hp a).ne', (Real.rpow_pos_of_pos h1x_pos a).ne']

private def logSeriesMixDeriv (θ α γ x : ℝ) : ℝ :=
  (θ * (γ / α) * x ^ (γ / α - 1)) / ((1 + θ * x ^ (γ / α)) * Real.log (θ + 1))

private lemma hasDerivAt_logSeriesMixOrderIso {θ α γ : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ (projUnit y) : ℝ))
      (logSeriesMixDeriv θ α γ x) x := by
  have hlog_ne := (Real.log_neg (by linarith : 0 < θ + 1) (by linarith)).ne
  have hxp := Real.rpow_le_one hx.1.le hx.2.le (div_pos hγ hα).le
  have harg_pos : 0 < 1 + θ * x ^ (γ / α) := by nlinarith
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + θ * y ^ (γ / α)) / Real.log (θ + 1))
      (logSeriesMixDeriv θ α γ x) x := by
    have ha1 : HasDerivAt (fun y : ℝ ↦ y ^ (γ / α)) (1 * (γ / α) * x ^ (γ / α - 1)) x :=
      (hasDerivAt_id x).rpow_const (Or.inl hx.1.ne')
    convert (((ha1.const_mul θ).const_add 1).log harg_pos.ne').div_const (Real.log (θ + 1)) using 1
    dsimp only [logSeriesMixDeriv]; field_simp [harg_pos.ne', hlog_ne]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [coe_logSeriesMixOrderIso, coe_projUnit_of_mem hy.1.le hy.2.le]

private lemma continuousOn_logSeriesMixDeriv {θ α γ : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) : ContinuousOn (logSeriesMixDeriv θ α γ) (Ioo 0 1) := by
  have hp := div_pos hγ hα
  have hlog_ne := (Real.log_neg (by linarith : 0 < θ + 1) (by linarith)).ne
  refine ContinuousOn.div (continuousOn_const.mul (continuousOn_id.rpow_const
    fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hx.1.ne'))
    (((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.rpow_const
      fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hx.1.ne'))).mul continuousOn_const))
    fun x hx ↦ ?_
  have := Real.rpow_le_one hx.1.le hx.2.le hp.le
  exact mul_ne_zero (by nlinarith : 0 < 1 + θ * x ^ (γ / α)).ne' hlog_ne

private lemma logSeriesMixDeriv_pos {θ α γ : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < logSeriesMixDeriv θ α γ x := by
  have hp := div_pos hγ hα
  have hlog_neg := Real.log_neg (by linarith : 0 < θ + 1) (by linarith)
  have := Real.rpow_le_one hx.1.le hx.2.le hp.le
  exact div_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hθ1 hp) (Real.rpow_pos_of_pos hx.1 _))
    (mul_neg_of_pos_of_neg (by nlinarith) hlog_neg)

/-- Upper tail asymptotic `1 - h(x) ~ (θ γ / (α (1 + θ) ln(1 + θ))) (1 - x)` (`x → 1⁻`) for
logarithmic series mixing (line 790). -/
theorem tendsto_logSeriesMixOrderIso_one {θ α γ : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun x : ℝ ↦
      (1 - (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ (projUnit x) : ℝ)) /
        ((θ * γ / (α * (1 + θ) * Real.log (θ + 1))) * (1 - x)))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 1) := by
  have hθp1_pos : 0 < θ + 1 := by linarith
  have hlog_neg := Real.log_neg hθp1_pos (by linarith)
  let c : ℝ := θ * γ / (α * (1 + θ) * Real.log (θ + 1))
  have hc_pos : 0 < c := div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hθ1 hγ)
    (mul_neg_of_pos_of_neg (mul_pos hα (by linarith)) hlog_neg)
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + θ * x ^ (γ / α)) / Real.log (θ + 1)) c 1 := by
    have ha1 : HasDerivAt (fun x : ℝ ↦ x ^ (γ / α)) (1 * (γ / α) * (1 : ℝ) ^ (γ / α - 1)) 1 :=
      (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)
    have hlog_arg : 1 + θ * (1 : ℝ) ^ (γ / α) ≠ 0 := by rw [Real.one_rpow, mul_one]; linarith
    convert (((ha1.const_mul θ).const_add 1).log hlog_arg).div_const (Real.log (θ + 1)) using 1
    simp only [Real.one_rpow, mul_one, one_mul]
    dsimp only [c]; field_simp [hα.ne', hθp1_pos.ne', hlog_neg.ne]
  have hslope : Tendsto (fun x : ℝ ↦
      ((1 - Real.log (1 + θ * x ^ (γ / α)) / Real.log (θ + 1)) / (1 - x)) / c)
      (𝓝[Ioo 0 1] 1) (𝓝 1) := by
    have hdiv := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 1 fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ hx.2.ne)).div_const c
    rw [div_self hc_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x ⟨_, hx1⟩
    simp only [slope_def_field, Real.one_rpow, mul_one, add_comm 1 θ, div_self hlog_neg.ne]
    congr 1; field_simp [sub_ne_zero.mpr hx1.ne', sub_ne_zero.mpr hx1.ne]; ring
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x ⟨hx0, hx1⟩
  rw [coe_logSeriesMixOrderIso, coe_projUnit_of_mem hx0.le hx1.le]
  dsimp only [c]; field_simp [sub_ne_zero.mpr hx1.ne', hθ1.ne, hγ.ne', hα.ne', hθp1_pos.ne',
    hlog_neg.ne]

private lemma hasUpperTailDep_of_mulinacciDiag {γ α₁ α₂ : ℝ} (hγ : 0 < γ)
    (hα₂₁ : α₂ ≤ α₁) (hα₁1 : α₁ < 1) {C_G : Copula}
    (hCG_diag : ∀ u : unitInterval, C_G u u = mulinacciSurvivalCopulaFun γ α₁ α₂ u u) :
    C_G.HasUpperTailDep ((1 - (α₁ + α₂)) / (1 - α₂)) := by
  rw [Copula.hasUpperTailDep_iff]
  refine (tendsto_mulinacciSurvivalCopulaFun_upper_quotient hγ hα₂₁ hα₁1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [C_G.upperTailQuotient_of_mem_Ioo hu, hCG_diag]

/-- Upper tail dependence coefficient `(1 - (α₁ + α₂)) / (1 - α₂)` of
`mulinacciSurvivalCopula` for `α₂ ≤ α₁`. -/
theorem hasUpperTailDep_mulinacciSurvivalCopula {α γ α₁ α₂ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₂₁ : α₂ ≤ α₁) (hα₁₂ : α₁ + α₂ ≤ 1) :
    (mulinacciSurvivalCopula hα hγ hα₁0 hα₂0 hα₁₂).HasUpperTailDep
      ((1 - (α₁ + α₂)) / (1 - α₂)) :=
  hasUpperTailDep_of_mulinacciDiag hα hα₂₁ (by linarith)
    (fun u ↦ mulinacciSurvivalCopula_apply hα hγ hα₁0 hα₂0 hα₁₂ u u)

/-- **Example 5.5, item 1 (Sibuya mixing, lines 787–788)**:
`λ_U(C) = 2 - ((1 + α₁ - α₂) / (1 - α₂))^a` at `t = 0`, whereas
`λ_U(C_t) = (1 - (α₁ + α₂)) / (1 - α₂)` for all `t > 0`. -/
theorem example5_5_sibuya_upperTailDep {a α γ α₁ α₂ t : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    (hα₂₁ : α₂ ≤ α₁) (hα₁1 : α₁ < 1) (ht : 0 < t)
    {C_G C C_t : Copula}
    (hCG_diag : ∀ u : unitInterval, C_G u u = mulinacciSurvivalCopulaFun γ α₁ α₂ u u)
    (hdiag0 : ∀ u : unitInterval,
      C u u = (Copula.distortFun (sibuyaMixOrderIso a α γ ha hα hγ) C_G u u : ℝ))
    (hdiagt : ∀ u : unitInterval,
      C_t u u =
        (Copula.distortFun (tailTimeDistortion (sibuyaMixOrderIso a α γ ha hα hγ) t)
          C u u : ℝ)) :
    C.HasUpperTailDep (2 - ((1 + α₁ - α₂) / (1 - α₂)) ^ a) ∧
      C_t.HasUpperTailDep ((1 - (α₁ + α₂)) / (1 - α₂)) := by
  have h1m2 : 0 < 1 - α₂ := by linarith
  have hres := lemma5_2 (sibuyaMixOrderIso a α γ ha hα hγ) (sibuyaMixDeriv a α γ)
    (Real.rpow_pos_of_pos (div_pos hγ hα) a) ha ht
    (fun x hx ↦ hasDerivAt_sibuyaMixOrderIso ha hα hγ hx)
    (fun x hx ↦ sibuyaMixDeriv_pos ha hα hγ hx)
    (tendsto_sibuyaMixOrderIso_one ha hα hγ) hdiag0 hdiagt
    (hasUpperTailDep_of_mulinacciDiag hγ hα₂₁ hα₁1 hCG_diag)
  rw [show 2 - (1 - (α₁ + α₂)) / (1 - α₂) = (1 + α₁ - α₂) / (1 - α₂) by
    field_simp [h1m2.ne']; ring] at hres
  exact ⟨hres.1, hres.2.2⟩

/-- Jump discontinuity of `λ_U(C_t)` at `t = 0` for Sibuya mixing when `a ≠ 1` and `α₁ > 0`
(line 788, Conclusions line 797). -/
theorem example5_5_sibuya_upperTailDep_jump {a α₁ α₂ : ℝ} (ha1 : a ≠ 1)
    (hα₁0 : 0 < α₁) (hα₂1 : α₂ < 1) :
    2 - ((1 + α₁ - α₂) / (1 - α₂)) ^ a ≠ (1 - (α₁ + α₂)) / (1 - α₂) := by
  have h1m2 : 0 < 1 - α₂ := by linarith
  let r : ℝ := (1 + α₁ - α₂) / (1 - α₂)
  have hr_gt1 : 1 < r := (one_lt_div h1m2).mpr (by linarith)
  rw [show (1 - (α₁ + α₂)) / (1 - α₂) = 2 - r by dsimp only [r]; field_simp [h1m2.ne']; ring]
  intro heq
  exact ha1 ((Real.rpow_right_inj (zero_lt_one.trans hr_gt1) hr_gt1.ne').mp
    (by rw [Real.rpow_one]; linarith : r ^ a = r ^ (1 : ℝ)))

/-- **Example 5.5, item 2 (Logarithmic series mixing, line 790)**:
`λ_U(C_t) = (1 - (α₁ + α₂)) / (1 - α₂)` for all `t ≥ 0`. -/
theorem example5_5_logSeries_upperTailDep {θ α γ α₁ α₂ t : ℝ}
    (hθ0 : -1 < θ) (hθ1 : θ < 0) (hα : 0 < α) (hγ : 0 < γ)
    (hα₂₁ : α₂ ≤ α₁) (hα₁1 : α₁ < 1) (ht : 0 ≤ t)
    {C_G C C_t : Copula}
    (hCG_diag : ∀ u : unitInterval, C_G u u = mulinacciSurvivalCopulaFun γ α₁ α₂ u u)
    (hdiag0 : ∀ u : unitInterval,
      C u u =
        (Copula.distortFun (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ) C_G u u : ℝ))
    (hdiagt : ∀ u : unitInterval,
      C_t u u =
        (Copula.distortFun (tailTimeDistortion (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ) t)
          C u u : ℝ)) :
    C_t.HasUpperTailDep ((1 - (α₁ + α₂)) / (1 - α₂)) := by
  let c : ℝ := θ * γ / (α * (1 + θ) * Real.log (θ + 1))
  have hc_pos : 0 < c := div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hθ1 hγ)
    (mul_neg_of_pos_of_neg (mul_pos hα (by linarith)) (Real.log_neg (by linarith) (by linarith)))
  have hCG := hasUpperTailDep_of_mulinacciDiag hγ hα₂₁ hα₁1 hCG_diag
  have hlim_one : Tendsto (fun x : ℝ ↦
      (1 - (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ (projUnit x) : ℝ)) /
        (c * (1 - x) ^ (1 : ℝ))) (𝓝[Ioo 0 1] 1) (𝓝 1) := by
    simpa only [c, Real.rpow_one] using tendsto_logSeriesMixOrderIso_one hθ0 hθ1 hα hγ
  have hC : C.HasUpperTailDep ((1 - (α₁ + α₂)) / (1 - α₂)) := by
    simpa only [Real.rpow_one, sub_sub_cancel] using durante_foschi_sarkoci_diag_upper_rpow
      (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ) hc_pos zero_lt_one hlim_one hdiag0 hCG
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Copula.hasUpperTailDep_iff] at hC ⊢
    refine hC.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    let u' : unitInterval := ⟨u, hu.1.le, hu.2.le⟩
    rw [C_t.upperTailQuotient_of_mem_Ioo hu, C.upperTailQuotient_of_mem_Ioo hu,
      hdiagt u', tailTimeDistortion_zero, Copula.coe_distortFun]
    have h1 : (⟨C ((OrderIso.refl unitInterval).symm u') ((OrderIso.refl unitInterval).symm u'),
        C.nonneg _ _, C.le_one _ _⟩ : unitInterval) =
        ⟨C u' u', C.nonneg u' u', C.le_one u' u'⟩ := by ext; rfl
    rw [h1]; rfl
  · exact (lemma5_2 (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ) (logSeriesMixDeriv θ α γ)
      hc_pos zero_lt_one ht_pos (fun x hx ↦ hasDerivAt_logSeriesMixOrderIso hθ0 hθ1 hα hγ hx)
      (fun x hx ↦ logSeriesMixDeriv_pos hθ0 hθ1 hα hγ hx) hlim_one hdiag0 hdiagt hCG).2.2

/-- **Example 5.5, item 1 (unconditional concrete `Copula` version, lines 787–788)**:
`λ_U(C) = 2 - ((1 + α₁ - α₂) / (1 - α₂))^a` and `λ_U(C_t) = (1 - (α₁ + α₂)) / (1 - α₂)` for
`t > 0` under Sibuya mixing. -/
theorem example5_5_sibuya_copula_upperTailDep {a α γ α₁ α₂ t : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₂₁ : α₂ ≤ α₁) (hα₁₂ : α₁ + α₂ ≤ 1) (ht : 0 < t) :
    (sibuyaMixCopula ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂).HasUpperTailDep
      (2 - ((1 + α₁ - α₂) / (1 - α₂)) ^ a) ∧
    (sibuyaMixResidualCopula ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂ ht.le).HasUpperTailDep
      ((1 - (α₁ + α₂)) / (1 - α₂)) :=
  example5_5_sibuya_upperTailDep ha0 hα hγ hα₂₁ (by linarith) ht
    (fun u ↦ mulinacciSurvivalCopula_apply hγ hγ hα₁0 hα₂0 hα₁₂ u u)
    (fun u ↦ sibuyaMixCopula_eq_distortFun ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂ u u)
    (fun u ↦ sibuyaMixResidualCopula_eq_distortFun ha0 ha1 hα hγ hα₁0 hα₂0 hα₁₂ ht.le u u)

/-- **Example 5.5, item 2 (unconditional concrete `Copula` version, line 790)**:
`λ_U(C) = λ_U(C_t) = (1 - (α₁ + α₂)) / (1 - α₂)` for all `t ≥ 0` under logarithmic series mixing. -/
theorem example5_5_logSeries_copula_upperTailDep {θ α γ α₁ α₂ t : ℝ}
    (hθ0 : -1 < θ) (hθ1 : θ < 0) (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₂₁ : α₂ ≤ α₁) (hα₁₂ : α₁ + α₂ ≤ 1) (ht : 0 ≤ t) :
    (logSeriesMixCopula hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂).HasUpperTailDep
      ((1 - (α₁ + α₂)) / (1 - α₂)) ∧
    (logSeriesMixResidualCopula hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂ ht).HasUpperTailDep
      ((1 - (α₁ + α₂)) / (1 - α₂)) := by
  refine ⟨?_, example5_5_logSeries_upperTailDep hθ0 hθ1 hα hγ hα₂₁ (by linarith) ht
    (fun u ↦ mulinacciSurvivalCopula_apply hγ hγ hα₁0 hα₂0 hα₁₂ u u)
    (fun u ↦ logSeriesMixCopula_eq_distortFun hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂ u u)
    (fun u ↦ logSeriesMixResidualCopula_eq_distortFun hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂ ht u u)⟩
  have hlog_neg : Real.log (θ + 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have hc_pos : 0 < θ * γ / (α * (1 + θ) * Real.log (θ + 1)) :=
    div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hθ1 hγ)
      (mul_neg_of_pos_of_neg (mul_pos hα (by linarith)) hlog_neg)
  simpa only [Real.rpow_one, sub_sub_cancel] using durante_foschi_sarkoci_diag_upper_rpow
    (logSeriesMixOrderIso θ α γ hθ0 hθ1 hα hγ) hc_pos zero_lt_one
    (by simpa only [Real.rpow_one] using tendsto_logSeriesMixOrderIso_one hθ0 hθ1 hα hγ)
    (fun u ↦ logSeriesMixCopula_eq_distortFun hθ0 hθ1 hα hγ hα₁0 hα₂0 hα₁₂ u u)
    (hasUpperTailDep_mulinacciSurvivalCopula hγ hγ hα₁0 hα₂0 hα₂₁ hα₁₂)

/-! ### 3. Marshall–Olkin (2015) Gompertz Generator and Exponential Lower-Tail Annihilation -/

private lemma gompertz_mem_unit {ξ : ℝ} (hξ : 0 < ξ) {x : unitInterval} (hx : 0 < x) :
    Real.exp (-ξ * ((x : ℝ)⁻¹ - 1)) ∈ unitInterval :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
    have := (one_le_inv₀ (unitInterval.coe_pos.mpr hx)).mpr x.2.2; nlinarith)⟩

private lemma gompertz_inv_mem_unit {ξ : ℝ} (hξ : 0 < ξ) {y : unitInterval} (hy : 0 < y) :
    (1 - Real.log (y : ℝ) / ξ)⁻¹ ∈ unitInterval := by
  have := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (unitInterval.coe_pos.mpr hy).le y.2.2)
    hξ.le
  exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

/-- Order automorphism `h(x) = exp(-ξ (x⁻¹ - 1))` on `unitInterval` (`h(0) = 0`) for the
Marshall–Olkin (2015) bivariate Gompertz generator (`main.tex`, lines 584, 697–702). -/
def gompertzOrderIso (ξ : ℝ) (hξ : 0 < ξ) : unitInterval ≃o unitInterval where
  toFun x :=
    if hx : 0 < x then ⟨Real.exp (-ξ * ((x : ℝ)⁻¹ - 1)), gompertz_mem_unit hξ hx⟩ else 0
  invFun y :=
    if hy : 0 < y then ⟨(1 - Real.log (y : ℝ) / ξ)⁻¹, gompertz_inv_mem_unit hξ hy⟩ else 0
  left_inv x := by
    by_cases hx : 0 < x
    · have hpos : 0 < (⟨Real.exp (-ξ * ((x : ℝ)⁻¹ - 1)),
          gompertz_mem_unit hξ hx⟩ : unitInterval) := unitInterval.coe_pos.mp (Real.exp_pos _)
      ext; simp only [hx, hpos, ↓reduceDIte, Real.log_exp]
      rw [show 1 - (-ξ * ((x : ℝ)⁻¹ - 1)) / ξ = (x : ℝ)⁻¹ by field_simp [hξ.ne']; ring, inv_inv]
    · obtain rfl : x = 0 := le_antisymm (not_lt.mp hx) unitInterval.nonneg'; simp
  right_inv y := by
    by_cases hy : 0 < y
    · have hy_pos : 0 < (y : ℝ) := unitInterval.coe_pos.mpr hy
      have : 0 < 1 - Real.log (y : ℝ) / ξ := by
        have := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hy_pos.le y.2.2) hξ.le; linarith
      have hpos : 0 < (⟨(1 - Real.log (y : ℝ) / ξ)⁻¹,
          gompertz_inv_mem_unit hξ hy⟩ : unitInterval) := unitInterval.coe_pos.mp (inv_pos.mpr this)
      ext; simp only [hy, hpos, ↓reduceDIte, inv_inv]
      rw [show -ξ * (1 - Real.log (y : ℝ) / ξ - 1) = Real.log (y : ℝ) by
        field_simp [hξ.ne']; ring, Real.exp_log hy_pos]
    · obtain rfl : y = 0 := le_antisymm (not_lt.mp hy) unitInterval.nonneg'; simp
  map_rel_iff' {x₁ x₂} := by
    by_cases hx₁ : 0 < x₁ <;> by_cases hx₂ : 0 < x₂
    · simp only [← Subtype.coe_le_coe, Equiv.coe_fn_mk, hx₁, hx₂, ↓reduceDIte]
      rw [Real.exp_le_exp, mul_le_mul_left_of_neg (neg_lt_zero.mpr hξ), sub_le_sub_iff_right,
        inv_le_inv₀ (unitInterval.coe_pos.mpr hx₂) (unitInterval.coe_pos.mpr hx₁)]
    · obtain rfl : x₂ = 0 := le_antisymm (not_lt.mp hx₂) unitInterval.nonneg'
      simp only [← Subtype.coe_le_coe, Equiv.coe_fn_mk, hx₁, lt_irrefl, ↓reduceDIte,
        Set.Icc.coe_zero]
      exact ⟨fun h ↦ absurd h (Real.exp_pos _).not_ge,
        fun h ↦ absurd h (unitInterval.coe_pos.mpr hx₁).not_ge⟩
    · obtain rfl : x₁ = 0 := le_antisymm (not_lt.mp hx₁) unitInterval.nonneg'
      simp only [← Subtype.coe_le_coe, Equiv.coe_fn_mk, lt_irrefl, hx₂, ↓reduceDIte,
        Set.Icc.coe_zero]
      exact ⟨fun _ ↦ x₂.2.1, fun _ ↦ (Real.exp_pos _).le⟩
    · obtain rfl : x₁ = 0 := le_antisymm (not_lt.mp hx₁) unitInterval.nonneg'
      obtain rfl : x₂ = 0 := le_antisymm (not_lt.mp hx₂) unitInterval.nonneg'; simp

/-- Pointwise coercion of `gompertzOrderIso` on `(0, 1]`. -/
@[simp]
theorem coe_gompertzOrderIso_of_pos {ξ : ℝ} (hξ : 0 < ξ) {x : unitInterval} (hx : 0 < x) :
    (gompertzOrderIso ξ hξ x : ℝ) = Real.exp (-ξ * ((x : ℝ)⁻¹ - 1)) :=
  congrArg Subtype.val (dite_eq_left hx)

/-- Exponential lower asymptotic `h(x) ~ e^ξ exp(-ξ x⁻¹)` (`x → 0⁺`) for `gompertzOrderIso`
(`main.tex`, lines 697–702). -/
theorem tendsto_gompertzOrderIso_zero {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun x : ℝ ↦ (gompertzOrderIso ξ hξ (projUnit x) : ℝ) /
      (Real.exp ξ * Real.exp (-ξ * x ^ (-(1 : ℝ))))) (𝓝[Ioo 0 1] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x ⟨hx0, hx1⟩
  have hp : 0 < projUnit x :=
    unitInterval.coe_pos.mp ((coe_projUnit_of_mem hx0.le hx1.le).symm ▸ hx0)
  rw [coe_gompertzOrderIso_of_pos hξ hp, coe_projUnit_of_mem hx0.le hx1.le, Real.rpow_neg_one,
    show -ξ * (x⁻¹ - 1) = ξ + -ξ * x⁻¹ by ring, Real.exp_add,
    div_self (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne']

/-- Gompertz-distorted Mulinacci survival function
`exp(-ξ (G_{α,γ,α₁,α₂}(x, y)⁻¹ - 1))` (`main.tex`, Example `\ref{MO15}`, lines 585–593). -/
def gompertzMixSurvival (ξ α γ α₁ α₂ x y : ℝ) : ℝ :=
  Real.exp (-ξ * ((mulinacciWeakLmp α γ α₁ α₂ x y)⁻¹ - 1))

/-- Definitional unfolding of `gompertzMixSurvival`. -/
theorem gompertzMixSurvival_def (ξ α γ α₁ α₂ x y : ℝ) :
    gompertzMixSurvival ξ α γ α₁ α₂ x y =
      Real.exp (-ξ * ((mulinacciWeakLmp α γ α₁ α₂ x y)⁻¹ - 1)) := (rfl)

private lemma convexOn_Ici_one_of_deriv_mono {φ dφ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Ici 1)) (hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivAt φ (dφ u) u)
    (hmono : MonotoneOn dφ (Ioi 1)) : ConvexOn ℝ (Ici 1) φ := by
  refine ⟨convex_Ici 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y a b
  · simpa only [add_comm (a • x), add_comm (a • φ x)] using
      this y hy x hx b a hb ha (add_comm b a ▸ hab) (le_of_not_ge hxy)
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp only [← add_mul, hab, one_mul, le_refl]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [show a = 1 by linarith]; simp
  let w : ℝ := a * x + b * y
  have hwx : w - x = b * (y - x) := by
    rw [show w - x = (a + b - 1) * x + b * (y - x) by dsimp only [w]; ring, hab, sub_self,
      zero_mul, zero_add]
  have hyw : y - w = a * (y - x) := by
    rw [show y - w = (a + b - 1) * (-y) + a * (y - x) by dsimp only [w]; ring, hab, sub_self,
      zero_mul, zero_add]
  have hw_x : x < w := by linarith [mul_pos hb_pos (sub_pos.mpr hlt)]
  have hw_y : w < y := by linarith [mul_pos ha_pos (sub_pos.mpr hlt)]
  obtain ⟨c₁, hc₁, h1⟩ := exists_hasDerivAt_eq_slope φ dφ hw_x
    (hcont.mono fun _ hz ↦ (mem_Ici.mp hx).trans hz.1)
    fun z hz ↦ hderiv z (mem_Ioi.mpr ((mem_Ici.mp hx).trans_lt hz.1))
  obtain ⟨c₂, hc₂, h2⟩ := exists_hasDerivAt_eq_slope φ dφ hw_y
    (hcont.mono fun _ hz ↦ (mem_Ici.mp hx).trans (hw_x.le.trans hz.1))
    fun z hz ↦ hderiv z (mem_Ioi.mpr ((mem_Ici.mp hx).trans_lt (hw_x.trans hz.1)))
  have hmc := hmono ((mem_Ici.mp hx).trans_lt hc₁.1)
    ((mem_Ici.mp hx).trans_lt (hw_x.trans hc₂.1)) (hc₁.2.trans hc₂.1).le
  have hineq : a * (φ w - φ x) ≤ b * (φ y - φ w) := by
    rw [show φ w - φ x = dφ c₁ * (b * (y - x)) by
        rw [← hwx, h1, div_mul_cancel₀ _ (sub_ne_zero.mpr hw_x.ne')],
      show φ y - φ w = dφ c₂ * (a * (y - x)) by
        rw [← hyw, h2, div_mul_cancel₀ _ (sub_ne_zero.mpr hw_y.ne')]]
    have := mul_le_mul_of_nonneg_left hmc (mul_nonneg (mul_nonneg ha hb) (sub_pos.mpr hlt).le)
    linarith
  have hsum : φ w = a * φ w + b * φ w := by rw [← add_mul, hab, one_mul]
  dsimp only [w] at *; linarith

/-- `gompertzMixSurvival ξ α γ α₁ α₂` is a strict bivariate survival function for `ξ ≥ 1`,
`α, γ > 0`, and `α₁, α₂ > 0` with `α₁ + α₂ ≤ 1` (`main.tex`, line 593). -/
theorem isStrictBivariateSurvival_gompertzMixSurvival {ξ α γ α₁ α₂ : ℝ} (hξ : 1 ≤ ξ)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    IsStrictBivariateSurvival (gompertzMixSurvival ξ α γ α₁ α₂) := by
  let p : ℝ := 1 / α
  have hp : 0 < p := one_div_pos.mpr hα
  have hξ_pos : 0 < ξ := by linarith
  rw [show gompertzMixSurvival ξ α γ α₁ α₂ =
      fun x y ↦ Real.exp (-ξ * (mulinacciBase γ α₁ α₂ x y ^ p - 1)) by
    ext x y; rw [gompertzMixSurvival_def, mulinacciWeakLmp_def, ← mulinacciBase_def,
      ← Real.rpow_neg (mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y).le]; congr 3; simp only [p]; ring]
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-ξ * (u ^ p - 1))
  have hcont : ContinuousOn φ (Ici 1) := Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul ((continuousOn_id.rpow_const fun u hu ↦
      Or.inl (by change u ≠ 0; linarith [mem_Ici.mp hu])).sub continuousOn_const))
  have hanti : StrictAntiOn φ (Ici 1) := fun u₁ hu₁ _ _ hlt ↦
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left (sub_lt_sub_right
      (Real.rpow_lt_rpow (by linarith [mem_Ici.mp hu₁]) hlt hp) 1) (neg_lt_zero.mpr hξ_pos))
  have hlim : Tendsto φ atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
    ((tendsto_atTop_add_const_right atTop (-1) (tendsto_rpow_atTop hp)).const_mul_atTop_of_neg
      (neg_lt_zero.mpr hξ_pos))
  have hderiv_φ : ∀ u ∈ Ioi (1 : ℝ), HasDerivAt φ (-((ξ * p) * (u ^ (p - 1) * φ u))) u :=
    fun u hu ↦
      ((((hasDerivAt_id' u).rpow_const (Or.inl (by linarith [mem_Ioi.mp hu] : u ≠ 0))).sub_const
        1).const_mul (-ξ)).exp.congr_deriv (by dsimp only [φ]; ring)
  have hanti_g : AntitoneOn (fun u : ℝ ↦ u ^ (p - 1) * φ u) (Ioi 1) := by
    let g : ℝ → ℝ := fun u ↦ u ^ (p - 1) * φ u
    have hdg : ∀ u ∈ Ioi (1 : ℝ), HasDerivAt g
        (u ^ (p - 2) * φ u * ((p - 1) - ξ * p * u ^ p)) u := fun u hu ↦ by
      have hu0 : 0 < u := by linarith [mem_Ioi.mp hu]
      have hda := ((hasDerivAt_id' u).rpow_const (Or.inl hu0.ne')).congr_deriv
        (by ring_nf : 1 * (p - 1) * u ^ (p - 1 - 1) = (p - 1) * u ^ (p - 2))
      have hpow : u ^ (p - 1) * u ^ (p - 1) = u ^ (p - 2) * u ^ p := by
        rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 1; ring
      refine (hda.mul (hderiv_φ u hu)).congr_deriv ?_
      rw [show ((p - 1) * u ^ (p - 2)) * φ u + u ^ (p - 1) * -((ξ * p) * (u ^ (p - 1) * φ u)) =
        (p - 1) * (u ^ (p - 2) * φ u) - ξ * p * (u ^ (p - 1) * u ^ (p - 1)) * φ u by ring, hpow]
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 1)
      (fun u hu ↦ (hdg u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hdg u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    have hu1 : 1 < u := mem_Ioi.mp (interior_subset hu)
    rw [(hdg u hu1).deriv]
    have : p ≤ ξ * p * u ^ p := by
      nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_rpow hu1.le hp.le) hξ_pos.le]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le) (by linarith)
  exact isStrictBivariateSurvival_comp_mulinacciBase hγ hα₁ hα₂ hα₁₂ hcont (by simp [φ])
    (fun _ _ ↦ Real.exp_pos _) hanti hlim (convexOn_Ici_one_of_deriv_mono hcont hderiv_φ
      fun u₁ hu₁ u₂ hu₂ hle ↦
        by linarith [mul_le_mul_of_nonneg_left (hanti_g hu₁ hu₂ hle) (mul_pos hξ_pos hp).le])

/-- Genuine survival `Copula` of `gompertzMixSurvival ξ α γ α₁ α₂` for `ξ ≥ 1`. -/
def gompertzMixCopula {ξ α γ α₁ α₂ : ℝ} (hξ : 1 ≤ ξ) (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) : Copula :=
  (isStrictBivariateSurvival_gompertzMixSurvival hξ hα hγ hα₁0 hα₂0 hα₁₂).survivalCopula

/-- Genuine residual survival `Copula` of `weakBivariateResidualSurvival (gompertzMixSurvival ...)`
for `ξ ≥ 1` and `t ≥ 0`. -/
def gompertzMixResidualCopula {ξ α γ α₁ α₂ t : ℝ} (hξ : 1 ≤ ξ) (hα : 0 < α) (hγ : 0 < γ)
    (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (ht : 0 ≤ t) : Copula :=
  (isStrictBivariateSurvival_weakBivariateResidualSurvival
    (isStrictBivariateSurvival_gompertzMixSurvival hξ hα hγ hα₁0 hα₂0 hα₁₂) ht).survivalCopula

private lemma gompertzMixSurvival_eq_orderIso_mulinacci {ξ α γ α₁ α₂ : ℝ} (hξ : 0 < ξ)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gompertzMixSurvival ξ α γ α₁ α₂ x y =
      (gompertzOrderIso ξ hξ (projUnit (mulinacciWeakLmp α γ α₁ α₂ x y)) : ℝ) := by
  have hG_pos := mulinacciWeakLmp_pos α γ hα₁0 hα₂0 hα₁₂ x y
  have hG_le := mulinacciWeakLmp_le_one hα hγ.le hα₁0 hα₂0 hα₁₂ hx hy
  have hp_pos : 0 < projUnit (mulinacciWeakLmp α γ α₁ α₂ x y) :=
    unitInterval.coe_pos.mp ((coe_projUnit_of_mem hG_pos.le hG_le).symm ▸ hG_pos)
  rw [coe_gompertzOrderIso_of_pos hξ hp_pos, coe_projUnit_of_mem hG_pos.le hG_le,
    gompertzMixSurvival_def]

/-- Exact `Copula.distortFun` identity for `gompertzMixCopula` on `unitInterval²`. -/
theorem gompertzMixCopula_eq_distortFun {ξ α γ α₁ α₂ : ℝ} (hξ : 1 ≤ ξ) (hα : 0 < α)
    (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (u v : unitInterval) :
    gompertzMixCopula hξ hα hγ hα₁0 hα₂0 hα₁₂ u v =
      (Copula.distortFun (gompertzOrderIso ξ (by linarith))
        (mulinacciSurvivalCopula hα hγ hα₁0 hα₂0 hα₁₂) u v : ℝ) :=
  survivalCopula_eq_distortFun _ _ (gompertzOrderIso ξ (by linarith)) (fun _ _ hx hy ↦
    gompertzMixSurvival_eq_orderIso_mulinacci (by linarith) hα hγ hα₁0 hα₂0 hα₁₂ hx hy) u v

/-- Exact time-dependent `Copula.distortFun` identity for `gompertzMixResidualCopula` on
`unitInterval × unitInterval`. -/
theorem gompertzMixResidualCopula_eq_distortFun {ξ α γ α₁ α₂ t : ℝ} (hξ : 1 ≤ ξ) (hα : 0 < α)
    (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (ht : 0 ≤ t)
    (u v : unitInterval) :
    gompertzMixResidualCopula hξ hα hγ hα₁0 hα₂0 hα₁₂ ht u v =
      (Copula.distortFun (tailTimeDistortion (gompertzOrderIso ξ (by linarith)) ((γ / α) * t))
        (gompertzMixCopula hξ hα hγ hα₁0 hα₂0 hα₁₂) u v : ℝ) :=
  survivalCopula_eq_distortFun _ _
    (tailTimeDistortion (gompertzOrderIso ξ (by linarith)) ((γ / α) * t))
    (fun _ _ hx hy ↦ weakBivariateResidualSurvival_of_orderIso_mulinacci hα hγ hα₁0 hα₂0 hα₁₂
      (gompertzOrderIso ξ (by linarith)) (fun _ _ hx' hy' ↦
        gompertzMixSurvival_eq_orderIso_mulinacci (by linarith) hα hγ hα₁0 hα₂0 hα₁₂ hx' hy')
      ht hx hy) u v

/-- **Gompertz exponential lower-tail annihilation on genuine `Copula`s (`main.tex`, lines
697–702)**: `λ_L(C) = λ_L(C_t) = 0` for all `t ≥ 0`. -/
theorem example_gompertz_lowerTailDep_zero {ξ α γ α₁ α₂ t : ℝ} (hξ : 1 ≤ ξ) (hα : 0 < α)
    (hγ : 0 < γ) (hα₁0 : 0 < α₁) (hα₂0 : 0 < α₂) (hα₂₁ : α₂ ≤ α₁) (hα₁₂ : α₁ + α₂ ≤ 1)
    (ht : 0 ≤ t) :
    (gompertzMixCopula hξ hα hγ hα₁0 hα₂0 hα₁₂).HasLowerTailDep 0 ∧
    (gompertzMixResidualCopula hξ hα hγ hα₁0 hα₂0 hα₁₂ ht).HasLowerTailDep 0 :=
  lemma5_1_part2_of_lt_one (gompertzOrderIso ξ (by linarith)) (by linarith)
    (Real.exp_pos ξ) zero_lt_one (mul_nonneg (div_nonneg hγ.le hα.le) ht)
    (tendsto_gompertzOrderIso_zero (by linarith))
    (fun u ↦ gompertzMixCopula_eq_distortFun hξ hα hγ hα₁0 hα₂0 hα₁₂ u u)
    (fun u ↦ gompertzMixResidualCopula_eq_distortFun hξ hα hγ hα₁0 hα₂0 hα₁₂ ht u u)
    (hasLowerTailDep_mulinacciSurvivalCopula hα hγ hα₁0 hα₂0 hα₂₁ hα₁₂)
    (mulinacciLowerTailDep_mem_Ioo hα hα₁0 (by linarith)).2

end Papers.arxiv_2508_05079
