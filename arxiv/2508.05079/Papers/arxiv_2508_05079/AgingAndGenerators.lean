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

public import «Papers».arxiv_2508_05079.KaminskyEquations

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Midpoint

/-!
# Aging Properties and Sub- and Super-Multiplicative Generators

This module formalizes Section 4 (`\label{Aging and generators}`, lines 379–470, excluding Example
4.1 in `Papers.arxiv_2508_05079.AgingExamples`) of Mulinacci and Ricci (2025), *Kaminsky Type
Functional Equations and Bivariate Residual Lifetimes Distributions* (`arXiv:2508.05079`), proved
under standard Lean axioms:

* **Univariate and bivariate aging classes, log-concavity, and measure bridges**: `SurvivalIFR`,
  `SurvivalDFR`, `SurvivalNBU`, `SurvivalNWU`, `BivariateTwoIFR`, `BivariateTwoDFR`,
  `BivariateTwoNBU`, `BivariateTwoNWU`, hierarchy implications (`SurvivalIFR.toSurvivalNBU`,
  `SurvivalDFR.toSurvivalNWU`, `survivalIFR_of_forall_residual_nbu`,
  `survivalDFR_of_forall_residual_nwu`), log-concavity / log-convexity characterizations
  (`survivalIFR_iff_concaveOn_log`, `survivalDFR_iff_convexOn_log`), and bridges to
  `ProbabilityTheory.{IsIFR,IsDFR,IsNBU,IsNWU}`.
* **Distortion equivalences (`\label{sub_x}`) and bivariate inheritance**: `NBU`/`NWU` and
  `IFR`/`DFR` equivalences in terms of `distortionOfGen h t u = d_t(u)` and inheritance to
  bivariate `F` under `SatisfiesGenWeakMO`.
* **Remark 4.1**: conditional marginal excess representations
  `weakBivariateResidualSurvival_zero_right` and `weakBivariateResidualSurvival_zero_left`,
  bivariate mean-excess function `bivariateMeanExcess`, finite limit under NBU
  by dominated convergence, and monotone limit / `+∞` divergence criterion under DFR.
* **Sub- and super-multiplicativity (`\label{sub_mult}`), Propositions 4.1 & 4.2
  (`\label{sub_prop}`, `\label{super_prop}`), and Example 4.2**: equivalence of
  `d_t(u) ≤ (≥) u` with `h(x y) ≤ (≥) h(x) h(y)`, sharp third-derivative criteria on `[0, 1]`,
  and verification for `(3x - x^3)/2`, `sin(θ x)/sin(θ)` (`0 < θ < π/2`), and
  `(x^3 + 2x^2 + x)/4`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2508_05079

/-! ### 1. Univariate and Bivariate Aging Classes, Log-Concavity, and Measure Bridges -/

/-- Univariate Increasing Failure Rate (IFR) property (`\label{Aging and generators}`, line 386). -/
def SurvivalIFR (S : ℝ → ℝ) : Prop :=
  ∀ ⦃s t x : ℝ⦄, 0 ≤ s → s ≤ t → 0 ≤ x →
    univariateResidualSurvival S t x ≤ univariateResidualSurvival S s x

/-- Univariate Decreasing Failure Rate (DFR) property (line 386). -/
def SurvivalDFR (S : ℝ → ℝ) : Prop :=
  ∀ ⦃s t x : ℝ⦄, 0 ≤ s → s ≤ t → 0 ≤ x →
    univariateResidualSurvival S s x ≤ univariateResidualSurvival S t x

/-- Univariate New Better than Used (NBU) property (line 387). -/
def SurvivalNBU (S : ℝ → ℝ) : Prop :=
  ∀ ⦃t x : ℝ⦄, 0 ≤ t → 0 ≤ x → univariateResidualSurvival S t x ≤ S x

/-- Univariate New Worse than Used (NWU) property (line 387). -/
def SurvivalNWU (S : ℝ → ℝ) : Prop :=
  ∀ ⦃t x : ℝ⦄, 0 ≤ t → 0 ≤ x → S x ≤ univariateResidualSurvival S t x

/-- Bivariate 2-IFR property (line 404). -/
def BivariateTwoIFR (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃s t x y : ℝ⦄, 0 ≤ s → s ≤ t → 0 ≤ x → 0 ≤ y →
    weakBivariateResidualSurvival F t x y ≤ weakBivariateResidualSurvival F s x y

/-- Bivariate 2-DFR property (line 404). -/
def BivariateTwoDFR (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃s t x y : ℝ⦄, 0 ≤ s → s ≤ t → 0 ≤ x → 0 ≤ y →
    weakBivariateResidualSurvival F s x y ≤ weakBivariateResidualSurvival F t x y

/-- Bivariate 2-NBU property (line 405). -/
def BivariateTwoNBU (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃t x y : ℝ⦄, 0 ≤ t → 0 ≤ x → 0 ≤ y →
    weakBivariateResidualSurvival F t x y ≤ F x y

/-- Bivariate 2-NWU property (line 405). -/
def BivariateTwoNWU (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃t x y : ℝ⦄, 0 ≤ t → 0 ≤ x → 0 ≤ y →
    F x y ≤ weakBivariateResidualSurvival F t x y

/-- `SurvivalIFR` with `S 0 = 1` implies `SurvivalNBU` (line 391). -/
theorem SurvivalIFR.toSurvivalNBU {S : ℝ → ℝ} (h : SurvivalIFR S) (h0 : S 0 = 1) :
    SurvivalNBU S := fun t x ht hx ↦ by
  simpa [univariateResidualSurvival_def, h0] using h le_rfl ht hx

/-- `SurvivalDFR` with `S 0 = 1` implies `SurvivalNWU` (line 391). -/
theorem SurvivalDFR.toSurvivalNWU {S : ℝ → ℝ} (h : SurvivalDFR S) (h0 : S 0 = 1) :
    SurvivalNWU S := fun t x ht hx ↦ by
  simpa [univariateResidualSurvival_def, h0] using h le_rfl ht hx

private lemma residual_univariateResidualSurvival {S : ℝ → ℝ} {s t x : ℝ} (hs : S s ≠ 0) :
    univariateResidualSurvival (univariateResidualSurvival S s) (t - s) x =
      univariateResidualSurvival S t x := by
  simp only [univariateResidualSurvival_def]
  rw [show x + (t - s) + s = x + t by ring, sub_add_cancel, div_div_div_cancel_right₀ hs]

/-- If every residual survival function `\bar F_{X_s}` (`s ≥ 0`) is NBU, then `\bar F` is IFR
(line 391). -/
theorem survivalIFR_of_forall_residual_nbu {S : ℝ → ℝ}
    (hpos : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 < S s)
    (hnbu : ∀ ⦃s : ℝ⦄, 0 ≤ s → SurvivalNBU (univariateResidualSurvival S s)) :
    SurvivalIFR S := fun s t x hs hst hx ↦ by
  have h1 := hnbu hs (sub_nonneg.mpr hst) hx
  rwa [residual_univariateResidualSurvival (hpos hs).ne'] at h1

/-- If every residual survival function `\bar F_{X_s}` (`s ≥ 0`) is NWU, then `\bar F` is DFR
(line 391). -/
theorem survivalDFR_of_forall_residual_nwu {S : ℝ → ℝ}
    (hpos : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 < S s)
    (hnwu : ∀ ⦃s : ℝ⦄, 0 ≤ s → SurvivalNWU (univariateResidualSurvival S s)) :
    SurvivalDFR S := fun s t x hs hst hx ↦ by
  have h1 := hnwu hs (sub_nonneg.mpr hst) hx
  rwa [residual_univariateResidualSurvival (hpos hs).ne'] at h1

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

private lemma convexOn_Ici_of_sub_antitone {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Ici 0))
    (hsub : ∀ ⦃s t x : ℝ⦄, 0 ≤ s → s ≤ t → 0 ≤ x → f (t + x) - f t ≤ f (s + x) - f s) :
    ConvexOn ℝ (Set.Ici 0) (fun x ↦ -f x) := by
  refine TauCeti.convexOn_of_midpoint (convex_Ici 0) hcont.neg.upperSemicontinuousOn
    fun x hx y hy ↦ ?_
  have hord : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → (f u + f v) / 2 ≤ f ((u + v) / 2) := by
    intro u v hu huv
    have h1 := hsub hu (show u ≤ (u + v) / 2 by linarith) (show 0 ≤ (v - u) / 2 by linarith)
    rw [show (u + v) / 2 + (v - u) / 2 = v by ring,
      show u + (v - u) / 2 = (u + v) / 2 by ring] at h1
    linarith
  have hmid : midpoint ℝ x y = (x + y) / 2 := by
    rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; ring
  rw [hmid]
  rcases le_total x y with hxy | hyx
  · have := hord hx hxy; linarith
  · rw [add_comm x y]; have := hord hy hyx; linarith

/-- Log-concavity of `S` on `[0, ∞)` implies `SurvivalIFR S` (line 391). -/
theorem ConcaveOn.survivalIFR {S : ℝ → ℝ} (hpos : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 < S x)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (fun x ↦ Real.log (S x))) :
    SurvivalIFR S := fun s t x hs hst hx ↦ by
  have hquad := quad_le_of_convexOn_Ici hconc.neg hs hst hx
  simp only [Pi.neg_apply] at hquad
  have hlog : Real.log (S (x + t) / S t) ≤ Real.log (S (x + s) / S s) := by
    rw [Real.log_div (hpos (by linarith)).ne' (hpos (hs.trans hst)).ne',
      Real.log_div (hpos (by linarith)).ne' (hpos hs).ne', add_comm x t, add_comm x s]
    linarith
  rw [univariateResidualSurvival_def, univariateResidualSurvival_def]
  exact (Real.log_le_log_iff (div_pos (hpos (by linarith)) (hpos (hs.trans hst)))
    (div_pos (hpos (by linarith)) (hpos hs))).mp hlog

/-- Log-convexity of `S` on `[0, ∞)` implies `SurvivalDFR S` (line 391). -/
theorem ConvexOn.survivalDFR {S : ℝ → ℝ} (hpos : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 < S x)
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun x ↦ Real.log (S x))) :
    SurvivalDFR S := fun s t x hs hst hx ↦ by
  have hquad := quad_le_of_convexOn_Ici hconv hs hst hx
  have hlog : Real.log (S (x + s) / S s) ≤ Real.log (S (x + t) / S t) := by
    rw [Real.log_div (hpos (by linarith)).ne' (hpos hs).ne',
      Real.log_div (hpos (by linarith)).ne' (hpos (hs.trans hst)).ne', add_comm x s, add_comm x t]
    linarith
  rw [univariateResidualSurvival_def, univariateResidualSurvival_def]
  exact (Real.log_le_log_iff (div_pos (hpos (by linarith)) (hpos hs))
    (div_pos (hpos (by linarith)) (hpos (hs.trans hst)))).mp hlog

/-- Characterization (line 391): a continuous positive survival function `S` on `[0, ∞)` is IFR
if and only if `log ∘ S` is concave on `[0, ∞)`. -/
theorem survivalIFR_iff_concaveOn_log {S : ℝ → ℝ}
    (hpos : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 < S x) (hcont : ContinuousOn S (Set.Ici 0)) :
    SurvivalIFR S ↔ ConcaveOn ℝ (Set.Ici 0) (fun x ↦ Real.log (S x)) := by
  refine ⟨fun hifr ↦ ?_, ConcaveOn.survivalIFR hpos⟩
  have hconv := convexOn_Ici_of_sub_antitone
    (ContinuousOn.log hcont fun x hx ↦ (hpos hx).ne') fun s t x hs hst hx ↦ by
      have h1 := hifr hs hst hx
      rw [univariateResidualSurvival_def, univariateResidualSurvival_def, add_comm x t,
        add_comm x s] at h1
      have hlog := Real.log_le_log (div_pos (hpos (by linarith)) (hpos (hs.trans hst))) h1
      rwa [Real.log_div (hpos (by linarith)).ne' (hpos (hs.trans hst)).ne',
        Real.log_div (hpos (by linarith)).ne' (hpos hs).ne'] at hlog
  exact ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
    have := hconv.2 hx hy ha hb hab; simp only [smul_eq_mul] at this ⊢; linarith⟩

/-- Characterization (line 391): a continuous positive survival function `S` on `[0, ∞)` is DFR
if and only if `log ∘ S` is convex on `[0, ∞)`. -/
theorem survivalDFR_iff_convexOn_log {S : ℝ → ℝ}
    (hpos : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 < S x) (hcont : ContinuousOn S (Set.Ici 0)) :
    SurvivalDFR S ↔ ConvexOn ℝ (Set.Ici 0) (fun x ↦ Real.log (S x)) := by
  refine ⟨fun hdfr ↦ ?_, ConvexOn.survivalDFR hpos⟩
  have hconv := convexOn_Ici_of_sub_antitone
    (ContinuousOn.log hcont fun x hx ↦ (hpos hx).ne').neg fun s t x hs hst hx ↦ by
      have h1 := hdfr hs hst hx
      rw [univariateResidualSurvival_def, univariateResidualSurvival_def, add_comm x t,
        add_comm x s] at h1
      have hlog := Real.log_le_log (div_pos (hpos (by linarith)) (hpos hs)) h1
      rw [Real.log_div (hpos (by linarith)).ne' (hpos hs).ne',
        Real.log_div (hpos (by linarith)).ne' (hpos (hs.trans hst)).ne'] at hlog
      simp only [Pi.neg_apply]; linarith
  exact ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
    have := hconv.2 hx hy ha hb hab
    simp only [smul_eq_mul, Pi.neg_apply, neg_neg] at this ⊢
    exact this⟩

/-- For `hS : IsStrictPositiveSurvival S`, `SurvivalIFR S` is equivalent to log-concavity of `S`
on `[0, ∞)` (line 391). -/
theorem IsStrictPositiveSurvival.survivalIFR_iff_concaveOn_log {S : ℝ → ℝ}
    (hS : IsStrictPositiveSurvival S) :
    SurvivalIFR S ↔ ConcaveOn ℝ (Set.Ici 0) (fun x ↦ Real.log (S x)) :=
  Papers.arxiv_2508_05079.survivalIFR_iff_concaveOn_log (fun _ hx ↦ hS.pos_of_nonneg hx)
    hS.continuousOn

/-- For `hS : IsStrictPositiveSurvival S`, `SurvivalDFR S` is equivalent to log-convexity of `S`
on `[0, ∞)` (line 391). -/
theorem IsStrictPositiveSurvival.survivalDFR_iff_convexOn_log {S : ℝ → ℝ}
    (hS : IsStrictPositiveSurvival S) :
    SurvivalDFR S ↔ ConvexOn ℝ (Set.Ici 0) (fun x ↦ Real.log (S x)) :=
  Papers.arxiv_2508_05079.survivalDFR_iff_convexOn_log (fun _ hx ↦ hS.pos_of_nonneg hx)
    hS.continuousOn

/-- Bridge between `ProbabilityTheory.IsIFR μ` and `SurvivalIFR (survivalFun μ)`. -/
theorem isIFR_iff_survivalIFR {μ : Measure ℝ} (hS : IsStrictPositiveSurvival (survivalFun μ)) :
    IsIFR μ ↔ SurvivalIFR (survivalFun μ) := by
  rw [isIFR_iff]
  refine forall₄_congr fun s t x hs ↦ forall₂_congr fun hst hx ↦ ?_
  rw [univariateResidualSurvival_def, univariateResidualSurvival_def,
    div_le_div_iff₀ (hS.pos_of_nonneg (hs.trans hst)) (hS.pos_of_nonneg hs), add_comm x t,
    add_comm x s]

/-- Bridge between `ProbabilityTheory.IsDFR μ` and `SurvivalDFR (survivalFun μ)`. -/
theorem isDFR_iff_survivalDFR {μ : Measure ℝ} (hS : IsStrictPositiveSurvival (survivalFun μ)) :
    IsDFR μ ↔ SurvivalDFR (survivalFun μ) := by
  rw [isDFR_iff]
  refine forall₄_congr fun s t x hs ↦ forall₂_congr fun hst hx ↦ ?_
  rw [univariateResidualSurvival_def, univariateResidualSurvival_def,
    div_le_div_iff₀ (hS.pos_of_nonneg hs) (hS.pos_of_nonneg (hs.trans hst)), add_comm x s,
    add_comm x t]

/-- Bridge between `ProbabilityTheory.IsNBU μ` and `SurvivalNBU (survivalFun μ)`. -/
theorem isNBU_iff_survivalNBU {μ : Measure ℝ} (hS : IsStrictPositiveSurvival (survivalFun μ)) :
    IsNBU μ ↔ SurvivalNBU (survivalFun μ) := by
  rw [isNBU_iff]
  refine forall₄_congr fun t x ht hx ↦ ?_
  rw [univariateResidualSurvival_def, div_le_iff₀ (hS.pos_of_nonneg ht), add_comm x t,
    mul_comm (survivalFun μ x)]

/-- Bridge between `ProbabilityTheory.IsNWU μ` and `SurvivalNWU (survivalFun μ)`. -/
theorem isNWU_iff_survivalNWU {μ : Measure ℝ} (hS : IsStrictPositiveSurvival (survivalFun μ)) :
    IsNWU μ ↔ SurvivalNWU (survivalFun μ) := by
  rw [isNWU_iff]
  refine forall₄_congr fun t x ht hx ↦ ?_
  rw [univariateResidualSurvival_def, le_div_iff₀ (hS.pos_of_nonneg ht), add_comm x t,
    mul_comm (survivalFun μ x)]

/-! ### 2. Distortion Equivalences (`\label{sub_x}`) and Bivariate Inheritance -/

/-- The canonical time distortion `d_t(u) = h_t(h⁻¹(u)) = h(e^{-t} h⁻¹(u)) / h(e^{-t})`
associated to a generator order automorphism `h : unitInterval ≃o unitInterval`. -/
def distortionOfGen (h : unitInterval ≃o unitInterval) (t : ℝ) : unitInterval ≃o unitInterval :=
  h.symm.trans (timeDistortion h t)

/-- Real coercion of `distortionOfGen h t u`. -/
@[simp]
theorem coe_distortionOfGen (h : unitInterval ≃o unitInterval) (t : ℝ) (u : unitInterval) :
    (distortionOfGen h t u : ℝ) =
      (h (expNegUnit t * h.symm u) : ℝ) / (h (expNegUnit t) : ℝ) :=
  coe_timeDistortion h t (h.symm u)

/-- At `t = 0`, `distortionOfGen h 0 = OrderIso.refl unitInterval`. -/
@[simp]
theorem distortionOfGen_zero (h : unitInterval ≃o unitInterval) :
    distortionOfGen h 0 = OrderIso.refl unitInterval := by
  ext u; simp [distortionOfGen]

/-- For `h = survivalOrderIso H hH` and `0 ≤ t`, `(distortionOfGen h t u : ℝ)` equals
`H(t + H⁻¹(u)) / H(t)` for `0 < u` and `0` for `u = 0`. -/
theorem coe_distortionOfGen_survivalOrderIso (H : ℝ → ℝ) (hH : IsStrictPositiveSurvival H)
    {t : ℝ} (ht : 0 ≤ t) (u : unitInterval) :
    (distortionOfGen (survivalOrderIso H hH) t u : ℝ) =
      if 0 < u then H (t + survivalInv H hH u) / H t else 0 :=
  timeDistortion_survivalOrderIso_symm H hH ht u

private lemma coe_distortionOfGen_unitOf {H : ℝ → ℝ} (hH : IsStrictPositiveSurvival H)
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (distortionOfGen (survivalOrderIso H hH) t (IsStrictPositiveSurvival.unitOf hH x hx) : ℝ) =
      univariateResidualSurvival H t x := by
  rw [coe_distortionOfGen_survivalOrderIso H hH ht _,
    ite_eq_left (IsStrictPositiveSurvival.zero_lt_unitOf hH hx),
    survivalInv_unitOf H hH hx, univariateResidualSurvival_def, add_comm x t]

/-- Equivalence `\label{sub_x}` (NBU): `H` is NBU iff `d_t(u) ≤ u` (`t ≥ 0, u : unitInterval`). -/
theorem survivalNBU_iff_distortion_le {H : ℝ → ℝ} (hH : IsStrictPositiveSurvival H) :
    SurvivalNBU H ↔
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ u : unitInterval, distortionOfGen (survivalOrderIso H hH) t u ≤ u := by
  refine ⟨fun hnbu t ht u ↦ ?_, fun hd t x ht hx ↦ ?_⟩
  · rw [← Subtype.coe_le_coe, coe_distortionOfGen_survivalOrderIso H hH ht u]
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rw [ite_eq_left hu]
      simpa [univariateResidualSurvival_def, apply_survivalInv H hH hu, add_comm t] using
        hnbu ht (survivalInv_nonneg H hH u)
  · simpa only [coe_distortionOfGen_unitOf hH ht hx, IsStrictPositiveSurvival.coe_unitOf] using
      Subtype.coe_le_coe.mpr (hd ht (IsStrictPositiveSurvival.unitOf hH x hx))

/-- Equivalence `\label{sub_x}` (NWU): `H` is NWU iff `u ≤ d_t(u)` (`t ≥ 0, u : unitInterval`). -/
theorem survivalNWU_iff_distortion_ge {H : ℝ → ℝ} (hH : IsStrictPositiveSurvival H) :
    SurvivalNWU H ↔
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ u : unitInterval, u ≤ distortionOfGen (survivalOrderIso H hH) t u := by
  refine ⟨fun hnwu t ht u ↦ ?_, fun hd t x ht hx ↦ ?_⟩
  · rw [← Subtype.coe_le_coe, coe_distortionOfGen_survivalOrderIso H hH ht u]
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rw [ite_eq_left hu]
      simpa [univariateResidualSurvival_def, apply_survivalInv H hH hu, add_comm t] using
        hnwu ht (survivalInv_nonneg H hH u)
  · simpa only [coe_distortionOfGen_unitOf hH ht hx, IsStrictPositiveSurvival.coe_unitOf] using
      Subtype.coe_le_coe.mpr (hd ht (IsStrictPositiveSurvival.unitOf hH x hx))

/-- Equivalence (line 400, IFR): `H` is IFR iff `d_t(u) ≤ d_s(u)` (`0 ≤ s ≤ t`). -/
theorem survivalIFR_iff_distortion_antitone {H : ℝ → ℝ} (hH : IsStrictPositiveSurvival H) :
    SurvivalIFR H ↔
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ u : unitInterval,
        distortionOfGen (survivalOrderIso H hH) t u ≤
          distortionOfGen (survivalOrderIso H hH) s u := by
  refine ⟨fun hifr s t hs hst u ↦ ?_, fun hd s t x hs hst hx ↦ ?_⟩
  · rw [← Subtype.coe_le_coe, coe_distortionOfGen_survivalOrderIso H hH (hs.trans hst) u,
      coe_distortionOfGen_survivalOrderIso H hH hs u]
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rw [ite_eq_left hu, ite_eq_left hu]
      simpa [univariateResidualSurvival_def, add_comm t, add_comm s] using
        hifr hs hst (survivalInv_nonneg H hH u)
  · simpa only [coe_distortionOfGen_unitOf hH (hs.trans hst) hx,
      coe_distortionOfGen_unitOf hH hs hx] using
      Subtype.coe_le_coe.mpr (hd hs hst (IsStrictPositiveSurvival.unitOf hH x hx))

/-- Equivalence (line 400, DFR): `H` is DFR iff `d_s(u) ≤ d_t(u)` (`0 ≤ s ≤ t`). -/
theorem survivalDFR_iff_distortion_monotone {H : ℝ → ℝ} (hH : IsStrictPositiveSurvival H) :
    SurvivalDFR H ↔
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ u : unitInterval,
        distortionOfGen (survivalOrderIso H hH) s u ≤
          distortionOfGen (survivalOrderIso H hH) t u := by
  refine ⟨fun hdfr s t hs hst u ↦ ?_, fun hd s t x hs hst hx ↦ ?_⟩
  · rw [← Subtype.coe_le_coe, coe_distortionOfGen_survivalOrderIso H hH hs u,
      coe_distortionOfGen_survivalOrderIso H hH (hs.trans hst) u]
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
    · rw [← hu0]; simp
    · rw [ite_eq_left hu, ite_eq_left hu]
      simpa [univariateResidualSurvival_def, add_comm s, add_comm t] using
        hdfr hs hst (survivalInv_nonneg H hH u)
  · simpa only [coe_distortionOfGen_unitOf hH hs hx,
      coe_distortionOfGen_unitOf hH (hs.trans hst) hx] using
      Subtype.coe_le_coe.mpr (hd hs hst (IsStrictPositiveSurvival.unitOf hH x hx))

private lemma weakBivariateResidualSurvival_eq_distortionOfGen {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weakBivariateResidualSurvival F t x y =
      (distortionOfGen (survivalOrderIso (fun z ↦ F z z) hF.diag_survival) t
        (projUnit (F x y)) : ℝ) := by
  let h := survivalOrderIso (fun z ↦ F z z) hF.diag_survival
  have h1 := (weakResidualSurvival_eq_timeDistortion hF hd).2 ht hx hy
  have hproj : projUnit ((h.symm (projUnit (F x y)) : ℝ)) = h.symm (projUnit (F x y)) := by
    ext; exact coe_projUnit_of_mem (h.symm _).2.1 (h.symm _).2.2
  rw [h1, hproj]; rfl

/-- Inheritance of 2-IFR from diagonal `H(x) = F(x, x)` under `SatisfiesGenWeakMO` (line 404). -/
theorem BivariateTwoIFR.of_genWeakMO_survivalIFR {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) (hifr : SurvivalIFR (fun x ↦ F x x)) :
    BivariateTwoIFR F := fun s t x y hs hst hx hy ↦ by
  rw [weakBivariateResidualSurvival_eq_distortionOfGen hF hd (hs.trans hst) hx hy,
    weakBivariateResidualSurvival_eq_distortionOfGen hF hd hs hx hy]
  exact Subtype.coe_le_coe.mpr
    ((survivalIFR_iff_distortion_antitone hF.diag_survival).mp hifr hs hst _)

/-- Inheritance of 2-DFR from diagonal `H(x) = F(x, x)` under `SatisfiesGenWeakMO` (line 404). -/
theorem BivariateTwoDFR.of_genWeakMO_survivalDFR {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) (hdfr : SurvivalDFR (fun x ↦ F x x)) :
    BivariateTwoDFR F := fun s t x y hs hst hx hy ↦ by
  rw [weakBivariateResidualSurvival_eq_distortionOfGen hF hd hs hx hy,
    weakBivariateResidualSurvival_eq_distortionOfGen hF hd (hs.trans hst) hx hy]
  exact Subtype.coe_le_coe.mpr
    ((survivalDFR_iff_distortion_monotone hF.diag_survival).mp hdfr hs hst _)

/-- Inheritance of 2-NBU from diagonal `H(x) = F(x, x)` under `SatisfiesGenWeakMO` (line 405). -/
theorem BivariateTwoNBU.of_genWeakMO_survivalNBU {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) (hnbu : SurvivalNBU (fun x ↦ F x x)) :
    BivariateTwoNBU F := fun t x y ht hx hy ↦ by
  rw [weakBivariateResidualSurvival_eq_distortionOfGen hF hd ht hx hy]
  have h1 := Subtype.coe_le_coe.mpr
    ((survivalNBU_iff_distortion_le hF.diag_survival).mp hnbu ht (projUnit (F x y)))
  rwa [coe_projUnit_of_mem (hF.pos hx hy).le (hF.le_one_of_nonneg hx hy)] at h1

/-- Inheritance of 2-NWU from diagonal `H(x) = F(x, x)` under `SatisfiesGenWeakMO` (line 405). -/
theorem BivariateTwoNWU.of_genWeakMO_survivalNWU {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) (hnwu : SurvivalNWU (fun x ↦ F x x)) :
    BivariateTwoNWU F := fun t x y ht hx hy ↦ by
  rw [weakBivariateResidualSurvival_eq_distortionOfGen hF hd ht hx hy]
  have h1 := Subtype.coe_le_coe.mpr
    ((survivalNWU_iff_distortion_ge hF.diag_survival).mp hnwu ht (projUnit (F x y)))
  rwa [coe_projUnit_of_mem (hF.pos hx hy).le (hF.le_one_of_nonneg hx hy)] at h1

/-! ### 3. Remark 4.1: Bivariate Mean-Excess Function and Asymptotics -/

private lemma weakBivariateResidualSurvival_eq_distortion_of_nonneg {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weakBivariateResidualSurvival F t x y = (d t (projUnit (F x y)) : ℝ) := by
  have hu : 0 < projUnit (F x y) := by
    rw [← unitInterval.coe_pos,
      coe_projUnit_of_mem (hF.pos hx hy).le (hF.le_one_of_nonneg hx hy)]
    exact hF.pos hx hy
  rw [(weakResidualSurvival_eq_timeDistortion hF hd).2 ht hx hy,
    (genWeakMO_normalized_distortion hF hd ht hu).1]
  congr 2; ext
  exact coe_projUnit_of_mem
    ((survivalOrderIso (fun z ↦ F z z) hF.diag_survival).symm _).2.1
    ((survivalOrderIso (fun z ↦ F z z) hF.diag_survival).symm _).2.2

/-- Under `SatisfiesGenWeakMO F d`, the conditional excess survival function of `X₁ - t` given
`X₁ > t, X₂ > t` equals `d_t(\bar F_{X₁}(z))` (Remark 4.1, line 424). -/
theorem weakBivariateResidualSurvival_zero_right {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    weakBivariateResidualSurvival F t z 0 = (d t (projUnit (F z 0)) : ℝ) :=
  weakBivariateResidualSurvival_eq_distortion_of_nonneg hF hd ht hz le_rfl

/-- Under `SatisfiesGenWeakMO F d`, the conditional excess survival function of `X₂ - t` given
`X₁ > t, X₂ > t` equals `d_t(\bar F_{X₂}(z))` (Remark 4.1, line 424). -/
theorem weakBivariateResidualSurvival_zero_left {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hd : SatisfiesGenWeakMO F d) {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    weakBivariateResidualSurvival F t 0 z = (d t (projUnit (F 0 z)) : ℝ) :=
  weakBivariateResidualSurvival_eq_distortion_of_nonneg hF hd ht le_rfl hz

/-- Bivariate mean-excess function `e_{X_i}(t) = ∫_0^∞ d_t(\bar F_{X_i}(z)) dz`
(Remark 4.1, line 424). -/
def bivariateMeanExcess (S : ℝ → ℝ) (d : ℝ → unitInterval ≃o unitInterval) (t : ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), (d t (projUnit (S z)) : ℝ)

/-- **Remark 4.1 (NBU finite limit, line 428)**: when `d_t(u) ≤ u` for all `t ≥ 0` and
`S` is integrable on `(0, ∞)` with `0 ≤ S z ≤ 1`, `e_{X_i}(t)` converges to the finite limit
`∫_0^∞ g(z) dz` as `t → ∞`. -/
theorem tendsto_bivariateMeanExcess_of_nbu {S g : ℝ → ℝ}
    {d : ℝ → unitInterval ≃o unitInterval}
    (hnbu : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ u : unitInterval, d t u ≤ u)
    (hS_range : ∀ z ∈ Set.Ioi (0 : ℝ), 0 ≤ S z ∧ S z ≤ 1)
    (hS_int : IntegrableOn S (Set.Ioi (0 : ℝ)))
    (hmeas : ∀ t ≥ 0, AEStronglyMeasurable (fun z ↦ (d t (projUnit (S z)) : ℝ))
      (volume.restrict (Set.Ioi (0 : ℝ))))
    (hlim : ∀ z ∈ Set.Ioi (0 : ℝ), Tendsto (fun t ↦ (d t (projUnit (S z)) : ℝ)) atTop (𝓝 (g z))) :
    IntegrableOn g (Set.Ioi (0 : ℝ)) ∧
      Tendsto (bivariateMeanExcess S d) atTop (𝓝 (∫ z in Set.Ioi (0 : ℝ), g z)) := by
  have hmeas_ev : ∀ᶠ t in atTop,
      AEStronglyMeasurable (fun z ↦ (d t (projUnit (S z)) : ℝ))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hmeas t ht
  have hpt : ∀ z ∈ Set.Ioi (0 : ℝ), ∀ t ≥ 0, ‖(d t (projUnit (S z)) : ℝ)‖ ≤ S z := by
    intro z hz t ht
    rw [Real.norm_of_nonneg (d t _).2.1]
    have hle := Subtype.coe_le_coe.mpr (hnbu ht (projUnit (S z)))
    rwa [coe_projUnit_of_mem (hS_range z hz).1 (hS_range z hz).2] at hle
  have hbound : ∀ᶠ t in atTop, ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖(d t (projUnit (S z)) : ℝ)‖ ≤ S z :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ hpt z hz t ht
  have hae_lim : ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun t ↦ (d t (projUnit (S z)) : ℝ)) atTop (𝓝 (g z)) :=
    (ae_restrict_mem measurableSet_Ioi).mono hlim
  have hg_bound : ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖g z‖ ≤ S z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦
      le_of_tendsto (hlim z hz).norm ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hpt z hz t ht)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ ↦ hmeas n (Nat.cast_nonneg n))
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦
        (hlim z hz).comp tendsto_natCast_atTop_atTop)
  exact ⟨hS_int.mono' hg_meas hg_bound,
    tendsto_integral_filter_of_dominated_convergence S hmeas_ev hbound hS_int hae_lim⟩

/-- **Remark 4.1 (DFR monotonicity, line 429)**: when `d_s(u) ≤ d_t(u)` for `0 ≤ s ≤ t`,
`e_{X_i}(t)` is monotone on `[0, ∞)`. -/
theorem monotoneOn_bivariateMeanExcess_of_dfr {S : ℝ → ℝ}
    {d : ℝ → unitInterval ≃o unitInterval}
    (hdfr : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ u : unitInterval, d s u ≤ d t u)
    (hint : ∀ t ≥ 0, IntegrableOn (fun z ↦ (d t (projUnit (S z)) : ℝ)) (Set.Ioi (0 : ℝ))) :
    MonotoneOn (bivariateMeanExcess S d) (Set.Ici 0) := fun s hs t ht hst ↦
  setIntegral_mono_on (hint s hs) (hint t ht) measurableSet_Ioi fun z _ ↦
    Subtype.coe_le_coe.mpr (hdfr hs hst (projUnit (S z)))

/-- **Remark 4.1 (`+∞` divergence under DFR, lines 430–431)**: if `d_t` is increasing in `t ≥ 0`
and its pointwise limit `g` has infinite `ℝ≥0∞`-integral on `(0, ∞)`, then
`bivariateMeanExcess S d t → +∞` as `t → ∞`. -/
theorem tendsto_bivariateMeanExcess_atTop_of_dfr {S g : ℝ → ℝ}
    {d : ℝ → unitInterval ≃o unitInterval}
    (hdfr : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ u : unitInterval, d s u ≤ d t u)
    (hmeas : ∀ n : ℕ, AEMeasurable (fun z ↦ ENNReal.ofReal (d (n : ℝ) (projUnit (S z)) : ℝ))
      (volume.restrict (Set.Ioi (0 : ℝ))))
    (hint : ∀ t ≥ 0, IntegrableOn (fun z ↦ (d t (projUnit (S z)) : ℝ)) (Set.Ioi (0 : ℝ)))
    (hlim : ∀ z ∈ Set.Ioi (0 : ℝ), Tendsto (fun t ↦ (d t (projUnit (S z)) : ℝ)) atTop (𝓝 (g z)))
    (hinf : ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (g z) = ⊤) :
    Tendsto (bivariateMeanExcess S d) atTop atTop := by
  have hmct : Tendsto (fun n : ℕ ↦
      ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (d (n : ℝ) (projUnit (S z)) : ℝ)) atTop (𝓝 ⊤) := by
    rw [← hinf]
    refine lintegral_tendsto_of_tendsto_of_monotone hmeas
      (.of_forall fun _ n m hnm ↦ ENNReal.ofReal_le_ofReal (Subtype.coe_le_coe.mpr
        (hdfr (Nat.cast_nonneg n) (Nat.cast_le.mpr hnm) _)))
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦
        ENNReal.tendsto_ofReal ((hlim z hz).comp tendsto_natCast_atTop_atTop))
  rw [tendsto_atTop]
  intro M
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmct.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top))
  refine (eventually_ge_atTop (N : ℝ)).mono fun t ht ↦ ?_
  have hlint_eq : ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (d (N : ℝ) (projUnit (S z)) : ℝ) =
      ENNReal.ofReal (bivariateMeanExcess S d (N : ℝ)) :=
    (ofReal_integral_eq_lintegral_ofReal (hint (N : ℝ) (Nat.cast_nonneg N))
      (.of_forall fun _ ↦ (d _ _).2.1)).symm
  have hlt_N : max M 0 < bivariateMeanExcess S d (N : ℝ) := by
    have h1 := hN N le_rfl; rw [hlint_eq] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right M 0)).mp h1
  exact (le_max_left M 0).trans (hlt_N.le.trans
    (monotoneOn_bivariateMeanExcess_of_dfr hdfr hint (Nat.cast_nonneg N)
      ((Nat.cast_nonneg N).trans ht) ht))

private lemma projUnit_mono : Monotone projUnit := fun a b hab ↦ by
  rw [projUnit_def, projUnit_def, ← Subtype.coe_le_coe]
  simp only [Set.coe_projIcc]
  exact max_le_max_left 0 (min_le_min_left 1 hab)

/-- **Remark 4.1 (comparison with `min(X₁, X₂)`, line 431)**: since `S_min(z) ≤ S_i(z)`,
divergence of the mean excess of `min(X₁, X₂)` implies divergence of `e_{X_i}(t)` as `t → ∞`. -/
theorem tendsto_bivariateMeanExcess_atTop_of_le {S_min S_i : ℝ → ℝ}
    {d : ℝ → unitInterval ≃o unitInterval}
    (hle : ∀ z ∈ Set.Ioi (0 : ℝ), S_min z ≤ S_i z)
    (hint_min : ∀ t ≥ 0, IntegrableOn (fun z ↦ (d t (projUnit (S_min z)) : ℝ)) (Set.Ioi (0 : ℝ)))
    (hint_i : ∀ t ≥ 0, IntegrableOn (fun z ↦ (d t (projUnit (S_i z)) : ℝ)) (Set.Ioi (0 : ℝ)))
    (hdiv : Tendsto (bivariateMeanExcess S_min d) atTop atTop) :
    Tendsto (bivariateMeanExcess S_i d) atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
    setIntegral_mono_on (hint_min t ht) (hint_i t ht) measurableSet_Ioi fun z hz ↦
      Subtype.coe_le_coe.mpr ((d t).monotone (projUnit_mono (hle z hz)))) hdiv

/-- **Remark 4.1 (diagonal mean excess, line 431)**: for a strictly decreasing positive survival
function `H` with generator `h = survivalOrderIso H hH` and distortion `d = distortionOfGen h`,
`bivariateMeanExcess H d t` equals `∫ z in Set.Ioi (0 : ℝ), univariateResidualSurvival H t z`
for all `t ≥ 0`. -/
theorem bivariateMeanExcess_diag_eq_integral_residual {H : ℝ → ℝ}
    (hH : IsStrictPositiveSurvival H) {t : ℝ} (ht : 0 ≤ t) :
    bivariateMeanExcess H (distortionOfGen (survivalOrderIso H hH)) t =
      ∫ z in Set.Ioi (0 : ℝ), univariateResidualSurvival H t z := by
  rw [bivariateMeanExcess]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  rw [IsStrictPositiveSurvival.projUnit_eq_unitOf hH (le_of_lt hz),
    coe_distortionOfGen_unitOf hH ht (le_of_lt hz)]

/-- **Remark 4.1 (heavy-tailed diagonal implies marginal divergence, line 431)**: if the diagonal
mean excess `e_{\min(X_1, X_2)}(t) → +∞` as `t → ∞`, then both marginal mean-excess functions
`e_{X_1}(t)` and `e_{X_2}(t)` diverge to `+∞` as `t → ∞`. -/
theorem tendsto_bivariateMeanExcess_marginals_atTop_of_diag {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {d : ℝ → unitInterval ≃o unitInterval}
    (hint_diag : ∀ t ≥ 0,
      IntegrableOn (fun z ↦ (d t (projUnit (F z z)) : ℝ)) (Set.Ioi (0 : ℝ)))
    (hint_fst : ∀ t ≥ 0,
      IntegrableOn (fun z ↦ (d t (projUnit (F z 0)) : ℝ)) (Set.Ioi (0 : ℝ)))
    (hint_snd : ∀ t ≥ 0,
      IntegrableOn (fun z ↦ (d t (projUnit (F 0 z)) : ℝ)) (Set.Ioi (0 : ℝ)))
    (hdiv : Tendsto (bivariateMeanExcess (fun z ↦ F z z) d) atTop atTop) :
    Tendsto (bivariateMeanExcess (fun z ↦ F z 0) d) atTop atTop ∧
      Tendsto (bivariateMeanExcess (fun z ↦ F 0 z) d) atTop atTop := by
  refine ⟨tendsto_bivariateMeanExcess_atTop_of_le (fun z hz ↦ ?_) hint_diag hint_fst hdiv,
    tendsto_bivariateMeanExcess_atTop_of_le (fun z hz ↦ ?_) hint_diag hint_snd hdiv⟩
  · have hz0 : 0 ≤ z := le_of_lt hz
    exact (hF.strictAnti_right hz0).antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz0) hz0
  · have hz0 : 0 ≤ z := le_of_lt hz
    exact (hF.strictAnti_left hz0).antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz0) hz0

/-! ### 4. Sub- and Super-Multiplicativity (`\label{sub_mult}`), Propositions 4.1 & 4.2,
and Example 4.2 -/

/-- A generator order automorphism `h : unitInterval ≃o unitInterval` is **sub-multiplicative**
if `h(x y) ≤ h(x) h(y)` for all `x, y ∈ [0, 1]` (`\label{sub_mult}`, line 436). -/
def IsSubMultiplicativeGen (h : unitInterval ≃o unitInterval) : Prop :=
  ∀ x y : unitInterval, (h (x * y) : ℝ) ≤ (h x : ℝ) * (h y : ℝ)

/-- A generator order automorphism `h : unitInterval ≃o unitInterval` is **super-multiplicative**
if `h(x) h(y) ≤ h(x y)` for all `x, y ∈ [0, 1]` (`\label{sub_mult}`, line 436). -/
def IsSuperMultiplicativeGen (h : unitInterval ≃o unitInterval) : Prop :=
  ∀ x y : unitInterval, (h x : ℝ) * (h y : ℝ) ≤ (h (x * y) : ℝ)

private lemma expNegUnit_neg_log_of_pos {x : unitInterval} (hx : 0 < x) :
    expNegUnit (-Real.log (x : ℝ)) = x := by
  ext
  rw [coe_expNegUnit (Left.nonneg_neg_iff.mpr (Real.log_nonpos x.2.1 x.2.2)),
    neg_neg, Real.exp_log (unitInterval.coe_pos.mpr hx)]

/-- Equivalence (`\label{sub_mult}`, line 436): `d_t(u) ≤ u` for all `t ≥ 0, u : unitInterval`
if and only if `h` is sub-multiplicative. -/
theorem distortion_le_iff_isSubMultiplicativeGen (h : unitInterval ≃o unitInterval) :
    (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ u : unitInterval, distortionOfGen h t u ≤ u) ↔
      IsSubMultiplicativeGen h := by
  refine ⟨fun hd x y ↦ ?_, fun hsub t ht u ↦ ?_⟩
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := x)) with hx0 | hx
    · rw [← hx0]; simp
    · have h1 := Subtype.coe_le_coe.mpr
        (hd (Left.nonneg_neg_iff.mpr (Real.log_nonpos x.2.1 x.2.2)) (h y))
      rw [coe_distortionOfGen, expNegUnit_neg_log_of_pos hx, h.symm_apply_apply] at h1
      have h2 :=
        (div_le_iff₀ (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h).mpr hx))).mp h1
      simpa only [mul_comm] using h2
  · rw [← Subtype.coe_le_coe, coe_distortionOfGen, div_le_iff₀
      (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h).mpr (expNegUnit_pos t)))]
    simpa only [h.apply_symm_apply, mul_comm (u : ℝ)] using hsub (expNegUnit t) (h.symm u)

/-- Equivalence (`\label{sub_mult}`, line 436): `u ≤ d_t(u)` for all `t ≥ 0, u : unitInterval`
if and only if `h` is super-multiplicative. -/
theorem distortion_ge_iff_isSuperMultiplicativeGen (h : unitInterval ≃o unitInterval) :
    (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ u : unitInterval, u ≤ distortionOfGen h t u) ↔
      IsSuperMultiplicativeGen h := by
  refine ⟨fun hd x y ↦ ?_, fun hsup t ht u ↦ ?_⟩
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := x)) with hx0 | hx
    · rw [← hx0]; simp
    · have h1 := Subtype.coe_le_coe.mpr
        (hd (Left.nonneg_neg_iff.mpr (Real.log_nonpos x.2.1 x.2.2)) (h y))
      rw [coe_distortionOfGen, expNegUnit_neg_log_of_pos hx, h.symm_apply_apply] at h1
      have h2 :=
        (le_div_iff₀ (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h).mpr hx))).mp h1
      rwa [mul_comm] at h2
  · rw [← Subtype.coe_le_coe, coe_distortionOfGen, le_div_iff₀
      (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h).mpr (expNegUnit_pos t))),
        mul_comm]
    simpa [h.apply_symm_apply] using hsup (expNegUnit t) (h.symm u)

/-- `H` is NBU if and only if its generator `survivalOrderIso H hH` is sub-multiplicative. -/
theorem survivalNBU_iff_isSubMultiplicativeGen {H : ℝ → ℝ} (hH : IsStrictPositiveSurvival H) :
    SurvivalNBU H ↔ IsSubMultiplicativeGen (survivalOrderIso H hH) :=
  (survivalNBU_iff_distortion_le hH).trans
    (distortion_le_iff_isSubMultiplicativeGen (survivalOrderIso H hH))

/-- `H` is NWU if and only if its generator `survivalOrderIso H hH` is super-multiplicative. -/
theorem survivalNWU_iff_isSuperMultiplicativeGen {H : ℝ → ℝ} (hH : IsStrictPositiveSurvival H) :
    SurvivalNWU H ↔ IsSuperMultiplicativeGen (survivalOrderIso H hH) :=
  (survivalNWU_iff_distortion_ge hH).trans
    (distortion_ge_iff_isSuperMultiplicativeGen (survivalOrderIso H hH))

private lemma nonpos_on_Icc_of_hasDerivAt2_nonneg {g g' g'' : ℝ → ℝ}
    (hd1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hd2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g'' x)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    g u ≤ 0 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp [hg0]
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simp [hg1]
  have hmono : MonotoneOn g' (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx ↦ (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro x hx; rw [(hd2 x (Set.Ioo_subset_Icc_self hx)).deriv]; exact hg'' x hx
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g' hu0
    (hcont.mono (Set.Icc_subset_Icc_right hu.2))
    fun x hx ↦ hd1 x ⟨hx.1.le, hx.2.le.trans hu.2⟩
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g g' hu1
    (hcont.mono (Set.Icc_subset_Icc_left hu.1))
    fun x hx ↦ hd1 x ⟨hu.1.trans hx.1.le, hx.2.le⟩
  have hle := hmono ⟨hc₁.1.le, hc₁.2.le.trans hu.2⟩ ⟨hu.1.trans hc₂.1.le, hc₂.2.le⟩
    (hc₁.2.trans hc₂.1).le
  rw [hslope₁, hslope₂, hg0, hg1, sub_zero, sub_zero, zero_sub] at hle
  have hcross := (div_le_div_iff₀ hu0 (sub_pos.mpr hu1)).mp hle
  nlinarith

private lemma hasDerivAt_comp_mul_right {φ φ' : ℝ → ℝ} {x c : ℝ}
    (hd : HasDerivAt φ (φ' (x * c)) (x * c)) :
    HasDerivAt (fun w : ℝ ↦ φ (w * c)) (c * φ' (x * c)) x :=
  (hd.comp x ((hasDerivAt_id x).mul_const c)).congr_deriv (by ring)

private lemma repr_map_zero_one (h : unitInterval ≃o unitInterval) {φ : ℝ → ℝ}
    (hφ : ∀ x : unitInterval, (h x : ℝ) = φ x) : φ 0 = 0 ∧ φ 1 = 1 :=
  ⟨by have hz := congrArg Subtype.val (unitInterval.orderIso_map_zero h); rwa [hφ 0] at hz,
   by have ho := congrArg Subtype.val (unitInterval.orderIso_map_one h); rwa [hφ 1] at ho⟩

private lemma mul_unit_mem_Icc (v : unitInterval) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * (v : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hx.1 v.2.1, (mul_le_of_le_one_right hx.1 v.2.2).trans hx.2⟩

/-- **Proposition 4.1 (`\label{sub_prop}`, line 441)**: if a generator order automorphism
`h : unitInterval ≃o unitInterval` is represented on `[0, 1]` by a concave function `φ` whose
second derivative `φ''` is antitone on `[0, 1]` (`φ''' ≤ 0`), then `h` is sub-multiplicative. -/
theorem isSubMultiplicativeGen_of_concave_third_deriv_nonpos
    (h : unitInterval ≃o unitInterval) {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x : unitInterval, (h x : ℝ) = φ x)
    (hconc : ConcaveOn ℝ (Set.Icc 0 1) φ)
    (hd1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hd2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' x) x)
    (hφ''_anti : AntitoneOn φ'' (Set.Icc 0 1)) :
    IsSubMultiplicativeGen h := by
  have hφ'_anti : AntitoneOn φ' (Set.Icc 0 1) := by
    have hderiv_anti := ConcaveOn.antitoneOn_deriv hconc fun x hx ↦ (hd1 x hx).differentiableAt
    intro a ha b hb hab
    rw [← (hd1 a ha).deriv, ← (hd1 b hb).deriv]
    exact hderiv_anti ha hb hab
  have hφ''_nonpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, φ'' x ≤ 0 := by
    intro x hx
    have htend := hasDerivAt_iff_tendsto_slope.mp (hd2 x (Set.Ioo_subset_Icc_self hx))
    have hev : ∀ᶠ y in 𝓝[≠] x, slope φ' x y ≤ 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2),
        self_mem_nhdsWithin] with y hy hyx
      rw [slope_def_field]
      rcases lt_or_gt_of_ne hyx with hy_lt | hx_lt
      · exact div_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hφ'_anti (Set.Ioo_subset_Icc_self hy)
            (Set.Ioo_subset_Icc_self hx) hy_lt.le)) (sub_nonpos.mpr hy_lt.le)
      · exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hφ'_anti (Set.Ioo_subset_Icc_self hx)
            (Set.Ioo_subset_Icc_self hy) hx_lt.le)) (sub_nonneg.mpr hx_lt.le)
    exact le_of_tendsto htend hev
  obtain ⟨h0, h1⟩ := repr_map_zero_one h hφ
  intro u v
  rw [hφ (u * v), hφ u, hφ v]
  have hsq_le : (v : ℝ) ^ 2 ≤ φ v := by
    have hc := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr v.2.2) v.2.1 (by ring)
    simp only [smul_eq_mul, h0, h1, mul_zero, zero_add, mul_one] at hc
    nlinarith [v.2.1, v.2.2]
  refine sub_nonpos.mp (nonpos_on_Icc_of_hasDerivAt2_nonneg
    (g := fun x ↦ φ (x * (v : ℝ)) - φ x * φ (v : ℝ))
    (g' := fun x ↦ (v : ℝ) * φ' (x * (v : ℝ)) - φ' x * φ (v : ℝ))
    (g'' := fun x ↦ (v : ℝ) ^ 2 * φ'' (x * (v : ℝ)) - φ (v : ℝ) * φ'' x)
    (fun x hx ↦ (hasDerivAt_comp_mul_right (hd1 _ (mul_unit_mem_Icc v hx))).sub
      ((hd1 x hx).mul_const (φ (v : ℝ))))
    (fun x hx ↦ (((hasDerivAt_comp_mul_right (hd2 _ (mul_unit_mem_Icc v hx))).const_mul
      (v : ℝ)).congr_deriv (by ring)).sub (((hd2 x hx).mul_const (φ (v : ℝ))).congr_deriv
        (by ring)))
    (fun x hx ↦ ?_) (by simp [h0]) (by simp [h1]) u.2)
  have hx_icc := Set.Ioo_subset_Icc_self hx
  have h1' := hφ''_anti (mul_unit_mem_Icc v hx_icc) hx_icc (mul_le_of_le_one_right hx_icc.1 v.2.2)
  have h2' := hφ''_nonpos x hx
  nlinarith [sq_nonneg (v : ℝ)]

/-- **Proposition 4.2 (`\label{super_prop}`, line 460)**: if a generator order automorphism
`h : unitInterval ≃o unitInterval` is represented on `[0, 1]` by a function `φ` satisfying
`x^2 ≤ φ(x)` whose second derivative `φ''` is nonnegative and monotone on `[0, 1]`
(`φ''' ≥ 0`), then `h` is super-multiplicative. -/
theorem isSuperMultiplicativeGen_of_convex_third_deriv_nonneg
    (h : unitInterval ≃o unitInterval) {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x : unitInterval, (h x : ℝ) = φ x)
    (hsq : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 ≤ φ x)
    (hd1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hd2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' x) x)
    (hφ''_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ'' x)
    (hφ''_mono : MonotoneOn φ'' (Set.Icc 0 1)) :
    IsSuperMultiplicativeGen h := by
  obtain ⟨h0, h1⟩ := repr_map_zero_one h hφ
  intro u v
  rw [hφ (u * v), hφ u, hφ v]
  have hsq_le : (v : ℝ) ^ 2 ≤ φ v := hsq v v.2
  refine sub_nonpos.mp (nonpos_on_Icc_of_hasDerivAt2_nonneg
    (g := fun x ↦ φ x * φ (v : ℝ) - φ (x * (v : ℝ)))
    (g' := fun x ↦ φ' x * φ (v : ℝ) - (v : ℝ) * φ' (x * (v : ℝ)))
    (g'' := fun x ↦ φ (v : ℝ) * φ'' x - (v : ℝ) ^ 2 * φ'' (x * (v : ℝ)))
    (fun x hx ↦ ((hd1 x hx).mul_const (φ (v : ℝ))).sub
      (hasDerivAt_comp_mul_right (hd1 _ (mul_unit_mem_Icc v hx))))
    (fun x hx ↦ (((hd2 x hx).mul_const (φ (v : ℝ))).congr_deriv (by ring)).sub
      (((hasDerivAt_comp_mul_right (hd2 _ (mul_unit_mem_Icc v hx))).const_mul (v : ℝ)).congr_deriv
        (by ring)))
    (fun x hx ↦ ?_) (by simp [h0]) (by simp [h1]) u.2)
  have hx_icc := Set.Ioo_subset_Icc_self hx
  have h1' := hφ''_mono (mul_unit_mem_Icc v hx_icc) hx_icc (mul_le_of_le_one_right hx_icc.1 v.2.2)
  have h2' := hφ''_nonneg x hx_icc
  nlinarith [sq_nonneg (v : ℝ)]

private def orderIsoOfStrictMonoOnIcc (φ : ℝ → ℝ)
    (hcont : ContinuousOn φ (Set.Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hmono : StrictMonoOn φ (Set.Icc 0 1)) : unitInterval ≃o unitInterval :=
  (StrictMonoOn.orderIso φ (Set.Icc 0 1) hmono).trans
    (Set.orderIsoOfEq _ _ (by
      have h1' := intermediate_value_Icc zero_le_one hcont
      rw [h0, h1] at h1'
      refine Set.Subset.antisymm ?_ h1'
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨h0 ▸ hmono.monotoneOn (Set.left_mem_Icc.mpr zero_le_one) hx hx.1,
        h1 ▸ hmono.monotoneOn hx (Set.right_mem_Icc.mpr zero_le_one) hx.2⟩))

private lemma concaveOn_Icc_of_hasDerivAt2_nonpos {φ φ' φ'' : ℝ → ℝ}
    (hd1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hd2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' x) x)
    (hφ'' : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ'' x ≤ 0) : ConcaveOn ℝ (Set.Icc 0 1) φ := by
  have hanti : AntitoneOn φ' (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun z hz ↦ (hd2 z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hd2 z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro z hz
    rw [(hd2 z (Set.Ioo_subset_Icc_self hz)).deriv]
    exact hφ'' z (Set.Ioo_subset_Icc_self hz)
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
    (fun z hz ↦ (hd1 z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd1 z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    fun x hx y hy hxy ↦ ?_
  rw [(hd1 x (interior_subset hx)).deriv, (hd1 y (interior_subset hy)).deriv]
  exact hanti (interior_subset hx) (interior_subset hy) hxy

private lemma hasDerivAt_ex42Gen1_1 (x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (3 * w - w ^ 3) / 2) ((3 - 3 * x ^ 2) / 2) x :=
  ((((hasDerivAt_id x).const_mul 3).sub (hasDerivAt_pow 3 x)).div_const 2).congr_deriv (by ring)

private lemma hasDerivAt_ex42Gen1_2 (x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (3 - 3 * w ^ 2) / 2) (-3 * x) x :=
  ((((hasDerivAt_pow 2 x).const_mul 3).const_sub 3).div_const 2).congr_deriv (by ring)

/-- **Example 4.2 (1)**: `h(x) = (3 x - x^3) / 2` is a sub-multiplicative generator. -/
def ex42Gen1 : unitInterval ≃o unitInterval :=
  orderIsoOfStrictMonoOnIcc (fun w ↦ (3 * w -
    w ^ 3) / 2) (by fun_prop) (by norm_num) (by norm_num) <| by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hasDerivAt_ex42Gen1_1 x).deriv]; nlinarith [hx.1, hx.2]

/-- **Example 4.2 (1)**: `ex42Gen1` is sub-multiplicative by Proposition 4.1. -/
theorem isSubMultiplicativeGen_ex42Gen1 : IsSubMultiplicativeGen ex42Gen1 :=
  isSubMultiplicativeGen_of_concave_third_deriv_nonpos ex42Gen1
    (fun _ ↦ by dsimp [ex42Gen1, orderIsoOfStrictMonoOnIcc]; rfl)
    (concaveOn_Icc_of_hasDerivAt2_nonpos (fun x _ ↦ hasDerivAt_ex42Gen1_1 x)
      (fun x _ ↦ hasDerivAt_ex42Gen1_2 x) fun x hx ↦ by linarith [hx.1])
    (fun x _ ↦ hasDerivAt_ex42Gen1_1 x) (fun x _ ↦ hasDerivAt_ex42Gen1_2 x)
    (fun _ _ _ _ hxy ↦ by linarith)

private lemma hasDerivAt_ex42Gen2_1 (θ x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Real.sin (θ * w) / Real.sin θ) (θ * Real.cos (θ * x) / Real.sin θ) x :=
  (((Real.hasDerivAt_sin (θ * x)).comp x ((hasDerivAt_id x).const_mul θ)).div_const
    (Real.sin θ)).congr_deriv (by ring)

private lemma hasDerivAt_ex42Gen2_2 (θ x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ θ * Real.cos (θ * w) / Real.sin θ)
      (-(θ ^ 2 * Real.sin (θ * x) / Real.sin θ)) x :=
  ((((Real.hasDerivAt_cos (θ * x)).comp x ((hasDerivAt_id x).const_mul θ)).const_mul
    θ).div_const (Real.sin θ)).congr_deriv (by ring)

/-- **Example 4.2 (2)**: `h(x) = sin(θ x) / sin(θ)` (`0 < θ < π / 2`) is a generator. -/
def ex42Gen2 (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) : unitInterval ≃o unitInterval :=
  orderIsoOfStrictMonoOnIcc (fun w ↦ Real.sin (θ * w) / Real.sin θ) (by fun_prop) (by simp)
    (by simp [div_self (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])).ne']) <| by
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hasDerivAt_ex42Gen2_1 θ x).deriv]
    have hcos : 0 < Real.cos (θ * x) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, mul_pos hθ0 hx.1], (mul_lt_of_lt_one_right hθ0 hx.2).trans hθ1⟩
    positivity

/-- **Example 4.2 (2)**: `ex42Gen2 θ hθ0 hθ1` is sub-multiplicative by Proposition 4.1. -/
theorem isSubMultiplicativeGen_ex42Gen2 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    IsSubMultiplicativeGen (ex42Gen2 θ hθ0 hθ1) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(θ ^ 2 * Real.sin (θ * x) / Real.sin θ) ≤ 0 :=
    fun x hx ↦ by
      have hle_θ : θ * x ≤ θ := mul_le_of_le_one_right hθ0.le hx.2
      have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hθ0.le hx.1)
        (by linarith [Real.pi_pos])
      exact neg_nonpos.mpr (by positivity)
  refine isSubMultiplicativeGen_of_concave_third_deriv_nonpos (ex42Gen2 θ hθ0 hθ1)
    (fun _ ↦ by dsimp [ex42Gen2, orderIsoOfStrictMonoOnIcc]; rfl)
    (concaveOn_Icc_of_hasDerivAt2_nonpos (fun x _ ↦ hasDerivAt_ex42Gen2_1 θ x)
      (fun x _ ↦ hasDerivAt_ex42Gen2_2 θ x) hnonpos)
    (fun x _ ↦ hasDerivAt_ex42Gen2_1 θ x) (fun x _ ↦ hasDerivAt_ex42Gen2_2 θ x)
    fun x hx y hy hxy ↦ ?_
  simp only [neg_le_neg_iff]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg θ)) hsin_pos.le
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hx.1, Real.pi_pos])
    (by nlinarith [hy.2]) (mul_le_mul_of_nonneg_left hxy hθ0.le)

private lemma hasDerivAt_ex42Gen3_1 (x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (w ^ 3 + 2 * w ^ 2 + w) / 4) ((3 * x ^ 2 + 4 * x + 1) / 4) x :=
  ((((hasDerivAt_pow 3 x).add ((hasDerivAt_pow 2 x).const_mul 2)).add (hasDerivAt_id x)).div_const
    4).congr_deriv (by ring)

private lemma hasDerivAt_ex42Gen3_2 (x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (3 * w ^ 2 + 4 * w + 1) / 4) ((3 * x + 2) / 2) x :=
  (((((hasDerivAt_pow 2 x).const_mul 3).add ((hasDerivAt_id x).const_mul 4)).add_const
    1).div_const 4).congr_deriv (by ring)

/-- **Example 4.2 (3)**: `h(x) = (x^3 + 2 x^2 + x) / 4` is a super-multiplicative generator. -/
def ex42Gen3 : unitInterval ≃o unitInterval :=
  orderIsoOfStrictMonoOnIcc (fun w ↦ (w ^ 3 + 2 * w ^ 2 +
    w) / 4) (by fun_prop) (by norm_num) (by norm_num) <| by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hasDerivAt_ex42Gen3_1 x).deriv]; nlinarith [hx.1]

/-- **Example 4.2 (3)**: `ex42Gen3` is super-multiplicative by Proposition 4.2. -/
theorem isSuperMultiplicativeGen_ex42Gen3 : IsSuperMultiplicativeGen ex42Gen3 :=
  isSuperMultiplicativeGen_of_convex_third_deriv_nonneg ex42Gen3
    (fun _ ↦ by dsimp [ex42Gen3, orderIsoOfStrictMonoOnIcc]; rfl)
    (fun x hx ↦ by
      have : (x ^ 3 + 2 * x ^ 2 + x) / 4 - x ^ 2 = x * (1 - x) ^ 2 / 4 := by ring
      nlinarith [hx.1, sq_nonneg (1 - x)])
    (fun x _ ↦ hasDerivAt_ex42Gen3_1 x) (fun x _ ↦ hasDerivAt_ex42Gen3_2 x)
    (fun x hx ↦ by linarith [hx.1]) (fun _ _ _ _ hxy ↦ by linarith)

end Papers.arxiv_2508_05079
