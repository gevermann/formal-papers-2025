module

/-
Source paper attribution (adapted work):
  Title: Neural Operators for Adaptive Control of Traffic Flow Models
  Authors: Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Copyright (c) 2025 Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Source: https://arxiv.org/abs/2505.07353 (arXiv:2505.07353v1; DOI: 10.1016/j.ifacol.2025.08.059)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties.
  Changes: Formalized in Lean 4 as an AI-authored adapted work; no author endorsement implied.
-/

public import Papers.arxiv_2505_07353.Defs
public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import PaperLib.Analysis.IntegralEquation.Volterra.Bounds
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Backstepping Kernel PDE Reduction, Regularity, Inverse Kernel, and Time-Derivative Bounds

Implements the explicit 1D Volterra reduction of `\eqref{eq:kernel_1}`–`\eqref{eq:kernel_4}`,
existence and uniqueness in `C¹(𝒯)²`, uniform bound `K̄`, Lipschitz dependence on `c`,
inverse backstepping `T⁻¹` with bound `L̄`, and Lemma 1.
-/

namespace Papers.arxiv_2505_07353

public section

noncomputable section

open Set MeasureTheory Filter Topology intervalIntegral

/-! ### 0. Private Helpers -/

section PrivateHelpers

/-- Clamps a real number `x` to the closed interval `[a, b]`. -/
def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) := by
  unfold clampIcc; fun_prop

lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma clampIcc_of_mem {a b x : ℝ} (hx : x ∈ Icc a b) : clampIcc a b x = x := by
  simp only [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

/-- Clamps a real number `x` to the unit interval `[0, 1]`. -/
abbrev clampUnit (x : ℝ) : ℝ := clampIcc 0 1 x

lemma continuous_clampUnit : Continuous clampUnit := continuous_clampIcc 0 1

lemma clampUnit_mem (x : ℝ) : clampUnit x ∈ Icc (0 : ℝ) 1 := clampIcc_mem zero_le_one x

lemma clampUnit_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clampUnit x = x :=
  clampIcc_of_mem hx

private def clampTri (p : ℝ × ℝ) : ℝ × ℝ := (clampUnit p.1, max 0 (min (clampUnit p.1) p.2))

private lemma continuous_clampTri : Continuous clampTri := by
  unfold clampTri
  exact (continuous_clampUnit.comp continuous_fst).prodMk
    (continuous_const.max ((continuous_clampUnit.comp continuous_fst).min continuous_snd))

private lemma clampTri_mem (p : ℝ × ℝ) : clampTri p ∈ kernelTriangle := by
  simp only [clampTri, BacksteppingKernel.mem_backsteppingTriangle]
  have hx := clampUnit_mem p.1
  exact ⟨le_max_left _ _, max_le hx.1 (min_le_left _ _), hx.2⟩

private lemma clampTri_of_mem {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) : clampTri p = p := by
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  simp only [clampTri, clampUnit_of_mem ⟨hp.1.trans hp.2.1, hp.2.2⟩,
    min_eq_right hp.2.1, max_eq_right hp.1]

private lemma intervalIntegral_triangular_swap {s t : ℝ} (hst : s ≤ t) (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn g.uncurry (Icc s t ×ˢ Icc s t)) :
    ∫ τ in s..t, ∫ σ in τ..t, g σ τ = ∫ σ in s..t, ∫ τ in s..σ, g σ τ := by
  classical
  let H : ℝ → ℝ → ℝ := fun τ σ ↦ if τ ≤ σ then g σ τ else 0
  have hint := ((hg.comp (continuous_snd.prodMk continuous_fst).continuousOn
    fun p (hp : p ∈ Icc s t ×ˢ Icc s t) ↦ ⟨hp.2, hp.1⟩).integrableOn_compact
    (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono
    (uIoc_of_le hst ▸ Ioc_subset_Icc_self) (uIoc_of_le hst ▸ Ioc_subset_Icc_self))
  have hH_meas : AEStronglyMeasurable H.uncurry (volume.restrict (uIoc s t ×ˢ uIoc s t)) := by
    have heq : H.uncurry = Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p ↦ g p.2 p.1) := by
      ext ⟨τ, σ⟩; simp [H, Set.indicator_apply]
    exact heq ▸ hint.aestronglyMeasurable.indicator
      (isClosed_le continuous_fst continuous_snd).measurableSet
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hfin : volume (uIoc s t ×ˢ uIoc s t) < ⊤ := lt_of_le_of_lt
    (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
    (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
  have hH_int : IntegrableOn H.uncurry (uIoc s t ×ˢ uIoc s t) volume := by
    refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := max B 0)) hH_meas
      (ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc) fun ⟨τ, σ⟩ hm ↦ ?_)
    rw [uIoc_of_le hst] at hm; dsimp [H, Function.uncurry]; split_ifs
    · exact (hB (σ, τ) ⟨Ioc_subset_Icc_self hm.2, Ioc_subset_Icc_self hm.1⟩).trans (le_max_left _ _)
    · simp
  have hL : (∫ τ in s..t, ∫ σ in s..t, H τ σ) = ∫ τ in s..t, ∫ σ in τ..t, g σ τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
    rw [uIoc_of_le hst] at hτ
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hτ.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hτ.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {σ : ℝ | ¬ σ ≠ τ} = 0 by simp)] with σ hne hσ
    simp only [H, Set.indicator_apply, mem_Ioc]; by_cases hle : τ ≤ σ
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hne), hσ.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  have hR : (∫ σ in s..t, ∫ τ in s..t, H τ σ) = ∫ σ in s..t, ∫ τ in s..σ, g σ τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun σ hσ ↦ ?_)
    rw [uIoc_of_le hst] at hσ
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hσ.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hσ.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    simp only [H, Set.indicator_apply, mem_Ioc]; by_cases hle : τ ≤ σ <;> simp [hle, hτ.1]
  rw [← hL, ← hR, intervalIntegral_intervalIntegral_swap hH_int]

private lemma hasFDerivAt_of_hasDerivAt_prod {F Fx Fy : ℝ × ℝ → ℝ} (hFx_c : Continuous Fx)
    (hFx : ∀ p : ℝ × ℝ, HasDerivAt (fun x ↦ F (x, p.2)) (Fx p) p.1)
    (hFy : ∀ p : ℝ × ℝ, HasDerivAt (fun y ↦ F (p.1, y)) (Fy p) p.2) (p₀ : ℝ × ℝ) :
    HasFDerivAt F (Fx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Fy p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  rcases Metric.continuousAt_iff.mp hFx_c.continuousAt (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hFxc⟩
  have hFyo : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀,
      |F (p₀.1, p.2) - F p₀ - (p.2 - p₀.2) * Fy p₀| ≤ (ε / 2) * |p.2 - p₀.2| :=
    (continuous_snd.continuousAt.tendsto.eventually (Asymptotics.isLittleO_iff.mp
      (hasDerivAt_iff_isLittleO.mp (hFy p₀)) (half_pos hε))).mono fun p hp ↦ by
      simpa [Real.norm_eq_abs, smul_eq_mul] using hp
  filter_upwards [Metric.ball_mem_nhds p₀ hδ₁, hFyo] with p hpδ₁ hpFy
  have hMVT : |F p - F (p₀.1, p.2) - (p.1 - p₀.1) * Fx p₀| ≤ (ε / 2) * |p.1 - p₀.1| := by
    let g : ℝ → ℝ := fun x ↦ F (x, p.2) - x * Fx p₀
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (f' := fun x ↦ Fx (x, p.2) - Fx p₀)
      (fun x _ ↦ ((hFx (x, p.2)).sub ((hasDerivAt_id x).mul_const _)).hasDerivWithinAt.congr_deriv
        (by ring))
      (fun x hx ↦ by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        have hd : dist p p₀ < δ₁ := by simpa [Metric.mem_ball] using hpδ₁
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
        refine (hFxc (show dist (x, p.2) p₀ < δ₁ by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          exact ⟨(abs_sub_left_of_mem_uIcc hx).trans_lt hd.1, hd.2⟩)).le)
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    rwa [show g p.1 - g p₀.1 = F p - F (p₀.1, p.2) - (p.1 - p₀.1) * Fx p₀ by simp [g]; ring] at hm
  rw [Real.norm_eq_abs, show F p - F p₀ - (Fx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Fy p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (p - p₀) =
      (F p - F (p₀.1, p.2) - (p.1 - p₀.1) * Fx p₀) +
      (F (p₀.1, p.2) - F p₀ - (p.2 - p₀.2) * Fy p₀) by simp; ring]
  have hn1 : |p.1 - p₀.1| ≤ ‖p - p₀‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (p - p₀)
  have hn2 : |p.2 - p₀.2| ≤ ‖p - p₀‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (p - p₀)
  calc |(_ + _)| ≤ _ + _ := abs_add_le _ _
    _ ≤ (ε / 2) * |p.1 - p₀.1| + (ε / 2) * |p.2 - p₀.2| := add_le_add hMVT hpFy
    _ ≤ (ε / 2) * ‖p - p₀‖ + (ε / 2) * ‖p - p₀‖ := by gcongr
    _ = ε * ‖p - p₀‖ := by ring

lemma char_arg_mem_unit {lam mu x xi : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hp : (x, xi) ∈ kernelTriangle) : (lam * x + mu * xi) / (lam + mu) ∈ Icc (0 : ℝ) 1 := by
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  exact ⟨div_nonneg (by nlinarith [hp.1, hp.2.1]) (add_pos hlam hmu).le,
    (div_le_one (add_pos hlam hmu)).mpr (by nlinarith [hp.2.1, hp.2.2])⟩

lemma char_slice_mem_unit {lam mu x xi sigma : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hp : (x, xi) ∈ kernelTriangle) (hσ : sigma ∈ Icc (0 : ℝ) (x - xi)) :
    (lam * x + mu * xi - lam * sigma) / (lam + mu) ∈ Icc (0 : ℝ) 1 := by
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  exact ⟨div_nonneg (by nlinarith [hp.1, hσ.1, hσ.2]) (add_pos hlam hmu).le,
    (div_le_one (add_pos hlam hmu)).mpr (by nlinarith [hp.2.1, hp.2.2, hσ.1, hσ.2])⟩

lemma volterra_arg_mem_unit {lam mu x sigma : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hx : x ∈ Icc (0 : ℝ) 1) (hσ : sigma ∈ Icc (0 : ℝ) x) :
    lam * (x - sigma) / (lam + mu) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr hσ.2)) (add_pos hlam hmu).le,
    (div_le_one (add_pos hlam hmu)).mpr (by nlinarith [hx.2, hσ.1, hσ.2])⟩

lemma volterra_param_diff_bound {K₁ K₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ} {f₁ f₂ u₁ u₂ : ℝ → ℝ}
    {M δK δf U₂ : ℝ} (hδK : 0 ≤ δK) (hδf : 0 ≤ δf) (hU₂ : 0 ≤ U₂)
    (hK₁ : ContinuousOn K₁.uncurry (Icc 0 1 ×ˢ Icc 0 1))
    (hK₂ : ContinuousOn K₂.uncurry (Icc 0 1 ×ˢ Icc 0 1))
    (hKM : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖K₁ t s‖ ≤ M)
    (hKd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖K₁ t s - K₂ t s‖ ≤ δK)
    (hf₁ : ContinuousOn f₁ (Icc 0 1)) (hf₂ : ContinuousOn f₂ (Icc 0 1))
    (hfd : ∀ s ∈ Icc (0 : ℝ) 1, |f₁ s - f₂ s| ≤ δf)
    (hu₁ : IsVolterraSecondKindSolutionOn K₁ 0 1 f₁ u₁)
    (hu₂ : IsVolterraSecondKindSolutionOn K₂ 0 1 f₂ u₂)
    (hu₂_bd : ∀ s ∈ Icc (0 : ℝ) 1, |u₂ s| ≤ U₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |u₁ x - u₂ x| ≤ (δf + δK * U₂) * Real.exp M := by
  let rhs : ℝ → ℝ := fun t ↦ (f₁ t - f₂ t) + volterraOp (K₁ - K₂) 0 u₂ t
  have hrhs_c : ContinuousOn rhs (Icc 0 1) :=
    (hf₁.sub hf₂).add (continuousOn_volterraOp zero_le_one (hK₁.sub hK₂) hu₂.1)
  have hsol : IsVolterraSecondKindSolutionOn K₁ 0 1 rhs (u₁ - u₂) := by
    refine ⟨hu₁.1.sub hu₂.1, fun t ht ↦ ?_⟩
    have hi : ∀ K : ℝ → ℝ → ℝ →L[ℝ] ℝ, ContinuousOn K.uncurry (Icc 0 1 ×ˢ Icc 0 1) →
        IntervalIntegrable (fun s ↦ K t s (u₂ s)) volume 0 t := fun K hKc ↦
      ((hKc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨ht, hs⟩).clm_apply
        hu₂.1).mono ((uIcc_of_le ht.1).subset.trans (Icc_subset_Icc_right ht.2))
        |>.intervalIntegrable
    have hsub : volterraOp (K₁ - K₂) 0 u₂ t = volterraOp K₁ 0 u₂ t - volterraOp K₂ 0 u₂ t := by
      simpa [volterraOp_apply, Pi.sub_apply, sub_apply] using
        intervalIntegral.integral_sub (hi K₁ hK₁) (hi K₂ hK₂)
    have hv_sub := volterraOp_sub zero_le_one hK₁ hu₁.1 hu₂.1 ht
    simp only [Pi.sub_apply, rhs] at hv_sub ⊢; rw [hv_sub, hsub]; linarith [hu₁.2 t ht, hu₂.2 t ht]
  have hrhs_bd : ∀ s ∈ Icc (0 : ℝ) x, ‖rhs s‖ ≤ δf + δK * U₂ := fun s hs ↦ by
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
    have hv : |volterraOp (K₁ - K₂) 0 u₂ s| ≤ δK * U₂ := by
      rw [volterraOp_apply, ← Real.norm_eq_abs]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun σ hσ ↦ by
        have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.trans hs1.2⟩
        exact ((K₁ s σ - K₂ s σ).le_opNorm (u₂ σ)).trans (mul_le_mul (hKd s hs1 σ hσ1)
          (by simpa [Real.norm_eq_abs] using hu₂_bd σ hσ1) (norm_nonneg _) hδK))
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ δK * U₂) volume 0 s)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnorm
      exact hnorm.trans (mul_le_of_le_one_left (mul_nonneg hδK hU₂) hs1.2)
    rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add (hfd s hs1) hv)
  have hbd := hsol.norm_le_exp hK₁ hKM hrhs_c hx hrhs_bd
  rw [Pi.sub_apply, Real.norm_eq_abs, sub_zero] at hbd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩)
  exact hbd.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hM0 hx.2)) (by positivity))

end PrivateHelpers

/-! ### 1. Explicit 1D Volterra Reduction, Bound `K̄`, Continuity, and Lipschitz Bound -/

section VolterraReduction

/-- Characteristic 1D Volterra operator kernel for `\eqref{eq:kernel_1}`–`\eqref{eq:kernel_4}`. -/
def kernelVolterraK (lam mu r : ℝ) (c : ℝ → ℝ) (x sigma : ℝ) : ℝ →L[ℝ] ℝ :=
  ((lam * r / (mu * (lam + mu))) * c (lam * (x - sigma) / (lam + mu))) •
    ContinuousLinearMap.id ℝ ℝ

theorem kernelVolterraK_def (lam mu r : ℝ) (c : ℝ → ℝ) : kernelVolterraK lam mu r c =
    fun x sigma ↦ ((lam * r / (mu * (lam + mu))) * c (lam * (x - sigma) / (lam + mu))) •
      ContinuousLinearMap.id ℝ ℝ := by rfl

@[simp]
theorem kernelVolterraK_apply (lam mu r : ℝ) (c : ℝ → ℝ) (x sigma y : ℝ) :
    kernelVolterraK lam mu r c x sigma y =
      ((lam * r / (mu * (lam + mu))) * c (lam * (x - sigma) / (lam + mu))) * y := by
  simp [kernelVolterraK]

/-- Forcing term of the 1D Volterra equation for the boundary trace `g(x) = K^u(x, 0)`. -/
def kernelVolterraF (lam mu : ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(c (lam * x / (lam + mu))) / (lam + mu)

theorem kernelVolterraF_def (lam mu : ℝ) (c : ℝ → ℝ) :
    kernelVolterraF lam mu c = fun x ↦ -(c (lam * x / (lam + mu))) / (lam + mu) := by rfl

@[simp]
theorem kernelVolterraF_apply (lam mu : ℝ) (c : ℝ → ℝ) (x : ℝ) :
    kernelVolterraF lam mu c x = -(c (lam * x / (lam + mu))) / (lam + mu) := by rfl

/-- Boundary trace `g(x) = K^u(x, 0)` defined via `MeasureTheory.volterraNeumannSolution`. -/
def kernelTrace (lam mu r : ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.volterraNeumannSolution (kernelVolterraK lam mu r c) 0
    (kernelVolterraF lam mu c) x

theorem kernelTrace_def (lam mu r : ℝ) (c : ℝ → ℝ) : kernelTrace lam mu r c =
    MeasureTheory.volterraNeumannSolution (kernelVolterraK lam mu r c) 0
      (kernelVolterraF lam mu c) := by rfl

/-- Explicit backstepping kernel `K^v(x, ξ)` on `kernelTriangle`. -/
def kernelKv (lam mu r : ℝ) (c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (lam * r / mu) * kernelTrace lam mu r c (p.1 - p.2)

theorem kernelKv_def (lam mu r : ℝ) (c : ℝ → ℝ) :
    kernelKv lam mu r c = fun p ↦ (lam * r / mu) * kernelTrace lam mu r c (p.1 - p.2) := by rfl

@[simp]
theorem kernelKv_apply (lam mu r : ℝ) (c : ℝ → ℝ) (p : ℝ × ℝ) :
    kernelKv lam mu r c p = (lam * r / mu) * kernelTrace lam mu r c (p.1 - p.2) := by rfl

/-- Explicit backstepping kernel `K^u(x, ξ)` on `kernelTriangle`. -/
def kernelKu (lam mu r : ℝ) (c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(c ((lam * p.1 + mu * p.2) / (lam + mu))) / (lam + mu) +
    (lam * r / (mu * (lam + mu))) * ∫ sigma in (0 : ℝ)..(p.1 - p.2),
      c ((lam * p.1 + mu * p.2 - lam * sigma) / (lam + mu)) * kernelTrace lam mu r c sigma

theorem kernelKu_def (lam mu r : ℝ) (c : ℝ → ℝ) : kernelKu lam mu r c = fun p ↦
    -(c ((lam * p.1 + mu * p.2) / (lam + mu))) / (lam + mu) + (lam * r / (mu * (lam + mu))) *
      ∫ sigma in (0 : ℝ)..(p.1 - p.2), c ((lam * p.1 + mu * p.2 - lam * sigma) / (lam + mu)) *
        kernelTrace lam mu r c sigma := by rfl

@[simp]
theorem kernelKu_apply (lam mu r : ℝ) (c : ℝ → ℝ) (p : ℝ × ℝ) : kernelKu lam mu r c p =
    -(c ((lam * p.1 + mu * p.2) / (lam + mu))) / (lam + mu) + (lam * r / (mu * (lam + mu))) *
      ∫ sigma in (0 : ℝ)..(p.1 - p.2), c ((lam * p.1 + mu * p.2 - lam * sigma) / (lam + mu)) *
        kernelTrace lam mu r c sigma := by rfl

/-- Explicit uniform upper bound `K̄ > 0` for `|K^u|`, `|K^v|` on `kernelTriangle` (`\label{lem1}`,
eq. `\eqref{equ-k-bouded}`). -/
def kernelBoundKBar (lam mu r cBar : ℝ) : ℝ :=
  let C := max cBar 1; let M := (lam * |r| / (mu * (lam + mu))) * C
  let Tb := (C / (lam + mu)) * Real.exp M
  1 + (lam * |r| / mu) * Tb + C / (lam + mu) + M * Tb

theorem kernelBoundKBar_def (lam mu r cBar : ℝ) : kernelBoundKBar lam mu r cBar =
    let C := max cBar 1; let M := (lam * |r| / (mu * (lam + mu))) * C
    let Tb := (C / (lam + mu)) * Real.exp M
    1 + (lam * |r| / mu) * Tb + C / (lam + mu) + M * Tb := by rfl

theorem kernelBoundKBar_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r cBar : ℝ) :
    0 < kernelBoundKBar lam mu r cBar := by
  dsimp only [kernelBoundKBar]
  have hC : (0 : ℝ) < max cBar 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlm : 0 < lam + mu := add_pos hlam hmu
  positivity

private lemma kernelTrace_congr {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c₁ c₂ : ℝ → ℝ} (hc : EqOn c₁ c₂ (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kernelTrace lam mu r c₁ x = kernelTrace lam mu r c₂ x := by
  have hlm := add_pos hlam hmu
  have hit : ∀ n x, x ∈ Icc (0 : ℝ) 1 →
      iteratedVolterraOp (kernelVolterraK lam mu r c₁) 0 n (kernelVolterraF lam mu c₁) x =
      iteratedVolterraOp (kernelVolterraK lam mu r c₂) 0 n (kernelVolterraF lam mu c₂) x := by
    intro n; induction n with
    | zero =>
      intro y hy; simp only [iteratedVolterraOp_zero, kernelVolterraF_apply]
      rw [hc ⟨div_nonneg (mul_nonneg hlam.le hy.1) hlm.le,
        (div_le_one hlm).mpr (by nlinarith [hy.2])⟩]
    | succ n ih =>
      intro y hy; simp only [iteratedVolterraOp_succ, volterraOp_apply]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le hy.1] at hσ; simp only [kernelVolterraK_apply]
      rw [hc (volterra_arg_mem_unit hlam hmu hy hσ), ih σ ⟨hσ.1, hσ.2.trans hy.2⟩]
  simp only [kernelTrace, volterraNeumannSolution_apply]; exact tsum_congr fun n ↦ hit n x hx

private lemma kernelKv_congr {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c₁ c₂ : ℝ → ℝ} (hc : EqOn c₁ c₂ (Icc 0 1)) {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    kernelKv lam mu r c₁ p = kernelKv lam mu r c₂ p := by
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  simp only [kernelKv_apply]
  rw [kernelTrace_congr hlam hmu hc ⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2]⟩]

lemma continuous_kernelVolterraK_clamp (lam mu r : ℝ) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 1)) :
    Continuous (kernelVolterraK lam mu r (c ∘ clampUnit)).uncurry :=
  (continuous_const.mul ((hc.comp_continuous continuous_clampUnit clampUnit_mem).comp
    (by fun_prop))).smul continuous_const

private lemma continuous_kernelVolterraF_clamp (lam mu : ℝ) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 1)) : Continuous (kernelVolterraF lam mu (c ∘ clampUnit)) :=
  ((hc.comp_continuous continuous_clampUnit clampUnit_mem).comp (by fun_prop)).neg.div_const _

lemma isVolterraSecondKindSolutionOn_kernelTrace {lam mu r : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) :
    IsVolterraSecondKindSolutionOn (kernelVolterraK lam mu r (c ∘ clampUnit)) 0 1
      (kernelVolterraF lam mu (c ∘ clampUnit)) (kernelTrace lam mu r c) := by
  have hsol := isVolterraSecondKindSolutionOn_volterraNeumannSolution (a := 0) (b := 1) zero_le_one
    (continuous_kernelVolterraK_clamp lam mu r hc).continuousOn
    (continuous_kernelVolterraF_clamp lam mu hc).continuousOn
  have heq : EqOn (kernelTrace lam mu r (c ∘ clampUnit)) (kernelTrace lam mu r c) (Icc 0 1) :=
    fun x hx ↦ kernelTrace_congr hlam hmu (fun y hy ↦ by simp [clampUnit_of_mem hy]) hx
  refine ⟨hsol.1.congr fun x hx ↦ (heq hx).symm, fun x hx ↦ ?_⟩
  rw [← heq hx, volterraOp_congr_Icc zero_le_one heq.symm hx]; exact hsol.2 x hx

theorem continuousOn_kernelTrace {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) : ContinuousOn (kernelTrace lam mu r c) (Icc 0 1) :=
  (isVolterraSecondKindSolutionOn_kernelTrace hlam hmu hc).1

theorem continuousOn_kernelKv {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) :
    ContinuousOn (kernelKv lam mu r c) kernelTriangle :=
  continuousOn_const.mul ((continuousOn_kernelTrace hlam hmu r hc).comp
    (continuous_fst.sub continuous_snd).continuousOn fun _ hp ↦ by
      simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
      exact ⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2]⟩)

theorem continuousOn_kernelKu {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) :
    ContinuousOn (kernelKu lam mu r c) kernelTriangle := by
  have hc_c : Continuous (c ∘ clampUnit) := hc.comp_continuous continuous_clampUnit clampUnit_mem
  have hg_c : Continuous (kernelTrace lam mu r c ∘ clampUnit) :=
    (continuousOn_kernelTrace hlam hmu r hc).comp_continuous continuous_clampUnit clampUnit_mem
  let Φ : (ℝ × ℝ) → ℝ → ℝ := fun p σ ↦
    (c ∘ clampUnit) ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) *
      (kernelTrace lam mu r c ∘ clampUnit) σ
  have hΦ : Continuous Φ.uncurry := (hc_c.comp (by fun_prop)).mul (hg_c.comp continuous_snd)
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := (0 : ℝ)) (μ := volume) hΦ (continuous_fst.sub continuous_snd)
  refine (((hc_c.comp (show Continuous fun p : ℝ × ℝ ↦ (lam * p.1 + mu * p.2) / (lam + mu) by
      fun_prop)).neg.div_const (lam + mu)).add
    ((continuous_const (y := lam * r / (mu * (lam + mu)))).mul hint)).continuousOn.congr
    fun p hp ↦ ?_
  have hy := char_arg_mem_unit hlam hmu hp; have hp_m := hp
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.div_apply, Pi.sub_apply,
    Function.comp_apply]
  rw [kernelKu_apply, clampUnit_of_mem hy]
  congr 2; refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [uIcc_of_le (sub_nonneg.mpr hp.2.1)] at hσ; dsimp only [Φ, Function.comp_apply]
  rw [clampUnit_of_mem (char_slice_mem_unit hlam hmu hp_m hσ),
    clampUnit_of_mem ⟨hσ.1, hσ.2.trans (by linarith [hp.1, hp.2.2])⟩]

lemma abs_kernelTrace_le_raw {lam mu r cBar : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) (hc_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c x| ≤ cBar)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |kernelTrace lam mu r c x| ≤ (max cBar 1 / (lam + mu)) *
      Real.exp ((lam * |r| / (mu * (lam + mu))) * max cBar 1) := by
  have hlm := add_pos hlam hmu
  have hbd := (isVolterraSecondKindSolutionOn_kernelTrace (r := r) hlam hmu hc).norm_le_exp
    (M := (lam * |r| / (mu * (lam + mu))) * max cBar 1)
    (continuous_kernelVolterraK_clamp lam mu r hc).continuousOn (fun t' _ s' _ ↦ by
      simp only [kernelVolterraK, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
        abs_mul, abs_div, abs_of_pos hlam, abs_of_pos hmu, abs_of_pos hlm, Function.comp_apply]
      exact mul_le_mul_of_nonneg_left ((hc_bd _ (clampUnit_mem _)).trans (le_max_left cBar 1))
        (by positivity))
    (continuous_kernelVolterraF_clamp lam mu hc).continuousOn hx (fun s _ ↦ by
      simp only [kernelVolterraF_apply, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hlm,
        Function.comp_apply]
      exact div_le_div_of_nonneg_right ((hc_bd _ (clampUnit_mem _)).trans (le_max_left cBar 1))
        hlm.le)
  rw [Real.norm_eq_abs, sub_zero] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (by positivity) hx.2)) (by positivity))

theorem abs_kernelKv_le {lam mu r cBar : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) (hc_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c x| ≤ cBar)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    |kernelKv lam mu r c p| ≤ kernelBoundKBar lam mu r cBar := by
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  have htr := abs_kernelTrace_le_raw (r := r) hlam hmu hc hc_bd
    ⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2]⟩
  simp only [kernelKv_apply, abs_mul, abs_div, abs_of_pos hlam, abs_of_pos hmu, kernelBoundKBar]
  have hlm := add_pos hlam hmu
  have h1 := mul_le_mul_of_nonneg_left htr (show 0 ≤ lam * |r| / mu by positivity)
  linarith [show 0 ≤ max cBar 1 / (lam + mu) by positivity,
    show 0 ≤ (lam * |r| / (mu * (lam + mu))) * max cBar 1 * ((max cBar 1 / (lam + mu)) *
      Real.exp ((lam * |r| / (mu * (lam + mu))) * max cBar 1)) by positivity]

theorem abs_kernelKu_le {lam mu r cBar : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) (hc_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c x| ≤ cBar)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    |kernelKu lam mu r c p| ≤ kernelBoundKBar lam mu r cBar := by
  have hlm := add_pos hlam hmu; have hp_m := hp
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  set C := max cBar 1; set M := (lam * |r| / (mu * (lam + mu))) * C
  set Tb := (C / (lam + mu)) * Real.exp M
  have ht1 : |-(c ((lam * p.1 + mu * p.2) / (lam + mu))) / (lam + mu)| ≤ C / (lam + mu) := by
    rw [abs_div, abs_neg, abs_of_pos hlm]
    exact div_le_div_of_nonneg_right ((hc_bd _ (char_arg_mem_unit hlam hmu hp_m)).trans
      (le_max_left _ _)) hlm.le
  have hint_bd : |∫ σ in (0 : ℝ)..(p.1 - p.2),
      c ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * kernelTrace lam mu r c σ| ≤ C * Tb := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (sub_nonneg.mpr hp.2.1)
      (ae_of_all _ fun σ hσ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hc_bd _ (char_slice_mem_unit hlam hmu hp_m ⟨hσ.1.le, hσ.2⟩)).trans
          (le_max_left _ _)) (abs_kernelTrace_le_raw hlam hmu hc hc_bd
          ⟨hσ.1.le, hσ.2.trans (by linarith [hp.1, hp.2.2])⟩) (abs_nonneg _) (by positivity))
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ C * Tb) volume 0 (p.1 - p.2))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.norm_eq_abs] at hnorm
    exact hnorm.trans (mul_le_of_le_one_left (by positivity) (by linarith [hp.1, hp.2.2]))
  have ht2 : |(lam * r / (mu * (lam + mu))) * ∫ σ in (0 : ℝ)..(p.1 - p.2),
      c ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * kernelTrace lam mu r c σ| ≤ M * Tb := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (mul_pos hmu hlm)]
    exact (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq (by ring)
  simp only [kernelKu_apply, kernelBoundKBar]
  have htri := (abs_add_le _ _).trans (add_le_add ht1 ht2)
  linarith [show 0 ≤ (lam * |r| / mu) * Tb by positivity]

/-- Explicit local Lipschitz constant in `c` (sup norm on `[0, 1]`) for `kernelKu`, `kernelKv`. -/
def kernelLipConst (lam mu r cBar : ℝ) : ℝ :=
  let C := max cBar 1; let M := (lam * |r| / (mu * (lam + mu))) * C
  let Tb := (C / (lam + mu)) * Real.exp M
  let Lg := (1 / (lam + mu) + (lam * |r| / (mu * (lam + mu))) * Tb) * Real.exp M
  1 + (lam * |r| / mu) * Lg + 1 / (lam + mu) + (lam * |r| / (mu * (lam + mu))) * (Tb + C * Lg)

theorem kernelLipConst_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r cBar : ℝ) :
    0 < kernelLipConst lam mu r cBar := by
  dsimp only [kernelLipConst]
  have hC : (0 : ℝ) < max cBar 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlm := add_pos hlam hmu
  positivity

private lemma abs_kernelTrace_sub_le {lam mu r cBar delta : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c₁ c₂ : ℝ → ℝ} (hc₁ : ContinuousOn c₁ (Icc 0 1)) (hc₂ : ContinuousOn c₂ (Icc 0 1))
    (hc₁_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c₁ x| ≤ cBar) (hc₂_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c₂ x| ≤ cBar)
    (hdiff : ∀ x ∈ Icc (0 : ℝ) 1, |c₁ x - c₂ x| ≤ delta) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |kernelTrace lam mu r c₁ x - kernelTrace lam mu r c₂ x| ≤
      ((1 / (lam + mu) + (lam * |r| / (mu * (lam + mu))) * ((max cBar 1 / (lam + mu)) *
        Real.exp ((lam * |r| / (mu * (lam + mu))) * max cBar 1))) *
        Real.exp ((lam * |r| / (mu * (lam + mu))) * max cBar 1)) * delta := by
  have hlm := add_pos hlam hmu; set C := max cBar 1; set M := (lam * |r| / (mu * (lam + mu))) * C
  have hdelta : 0 ≤ delta := (abs_nonneg _).trans (hdiff 0 ⟨le_rfl, zero_le_one⟩)
  exact (volterra_param_diff_bound (M := M) (δK := (lam * |r| / (mu * (lam + mu))) * delta)
    (δf := (1 / (lam + mu)) * delta) (U₂ := (C / (lam + mu)) * Real.exp M)
    (by positivity) (by positivity) (by positivity)
    (continuous_kernelVolterraK_clamp lam mu r hc₁).continuousOn
    (continuous_kernelVolterraK_clamp lam mu r hc₂).continuousOn
    (fun _ _ _ _ ↦ by
      simp only [kernelVolterraK, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
        abs_mul, abs_div, abs_of_pos hlam, abs_of_pos hmu, abs_of_pos hlm, Function.comp_apply]
      exact mul_le_mul_of_nonneg_left ((hc₁_bd _ (clampUnit_mem _)).trans (le_max_left cBar 1))
        (by positivity))
    (fun _ _ _ _ ↦ by
      simp only [kernelVolterraK, ← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_eq_abs, ← mul_sub, abs_mul, abs_div, abs_of_pos hlam,
        abs_of_pos (mul_pos hmu hlm), Function.comp_apply]
      exact mul_le_mul_of_nonneg_left (hdiff _ (clampUnit_mem _)) (by positivity))
    (continuous_kernelVolterraF_clamp lam mu hc₁).continuousOn
    (continuous_kernelVolterraF_clamp lam mu hc₂).continuousOn
    (fun _ _ ↦ by
      simp only [kernelVolterraF_apply, Function.comp_apply]
      rw [show -c₁ (clampUnit _) / (lam + mu) - -c₂ (clampUnit _) / (lam + mu) =
        -(c₁ (clampUnit _) - c₂ (clampUnit _)) / (lam + mu) by ring,
        abs_div, abs_neg, abs_of_pos hlm, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hdiff _ (clampUnit_mem _)) hlm.le)
    (isVolterraSecondKindSolutionOn_kernelTrace hlam hmu hc₁)
    (isVolterraSecondKindSolutionOn_kernelTrace hlam hmu hc₂)
    (fun s hs ↦ abs_kernelTrace_le_raw hlam hmu hc₂ hc₂_bd hs) hx).trans_eq (by ring)

theorem kernelKv_sub_le {lam mu r cBar delta : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c₁ c₂ : ℝ → ℝ} (hc₁ : ContinuousOn c₁ (Icc 0 1)) (hc₂ : ContinuousOn c₂ (Icc 0 1))
    (hc₁_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c₁ x| ≤ cBar) (hc₂_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c₂ x| ≤ cBar)
    (hdiff : ∀ x ∈ Icc (0 : ℝ) 1, |c₁ x - c₂ x| ≤ delta) {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    |kernelKv lam mu r c₁ p - kernelKv lam mu r c₂ p| ≤ kernelLipConst lam mu r cBar * delta := by
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  have hdelta : 0 ≤ delta := (abs_nonneg _).trans (hdiff 0 ⟨le_rfl, zero_le_one⟩)
  have htr := abs_kernelTrace_sub_le (r := r) hlam hmu hc₁ hc₂ hc₁_bd hc₂_bd hdiff
    ⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2]⟩
  have hlm := add_pos hlam hmu; set C := max cBar 1; set M := (lam * |r| / (mu * (lam + mu))) * C
  set Tb := (C / (lam + mu)) * Real.exp M
  set Lg := (1 / (lam + mu) + (lam * |r| / (mu * (lam + mu))) * Tb) * Real.exp M
  simp only [kernelKv_apply, ← mul_sub, abs_mul, abs_div, abs_of_pos hlam, abs_of_pos hmu,
    kernelLipConst]
  have hle : (lam * |r| / mu) * Lg ≤ 1 + (lam * |r| / mu) * Lg + 1 / (lam + mu) +
      (lam * |r| / (mu * (lam + mu))) * (Tb + C * Lg) := by
    have hTb : 0 ≤ Tb := by positivity
    have hLg : 0 ≤ Lg := by positivity
    linarith [show 0 ≤ 1 / (lam + mu) by positivity,
      show 0 ≤ (lam * |r| / (mu * (lam + mu))) * (Tb + C * Lg) by positivity]
  exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hle hdelta)

theorem kernelKu_sub_le {lam mu r cBar delta : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c₁ c₂ : ℝ → ℝ} (hc₁ : ContinuousOn c₁ (Icc 0 1)) (hc₂ : ContinuousOn c₂ (Icc 0 1))
    (hc₁_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c₁ x| ≤ cBar) (hc₂_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c₂ x| ≤ cBar)
    (hdiff : ∀ x ∈ Icc (0 : ℝ) 1, |c₁ x - c₂ x| ≤ delta) {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    |kernelKu lam mu r c₁ p - kernelKu lam mu r c₂ p| ≤ kernelLipConst lam mu r cBar * delta := by
  have hlm := add_pos hlam hmu; have hp_m := hp
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  have hdelta : 0 ≤ delta := (abs_nonneg _).trans (hdiff 0 ⟨le_rfl, zero_le_one⟩)
  set C := max cBar 1; set M := (lam * |r| / (mu * (lam + mu))) * C
  set Tb := (C / (lam + mu)) * Real.exp M
  set Lg := (1 / (lam + mu) + (lam * |r| / (mu * (lam + mu))) * Tb) * Real.exp M
  have h1 : |-c₁ ((lam * p.1 + mu * p.2) / (lam + mu)) / (lam + mu) -
      -c₂ ((lam * p.1 + mu * p.2) / (lam + mu)) / (lam + mu)| ≤ (1 / (lam + mu)) * delta := by
    rw [show -c₁ ((lam * p.1 + mu * p.2) / (lam + mu)) / (lam + mu) -
        -c₂ ((lam * p.1 + mu * p.2) / (lam + mu)) / (lam + mu) =
      -(c₁ ((lam * p.1 + mu * p.2) / (lam + mu)) - c₂ ((lam * p.1 + mu * p.2) / (lam + mu))) /
        (lam + mu) by ring, abs_div, abs_neg, abs_of_pos hlm, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hdiff _ (char_arg_mem_unit hlam hmu hp_m)) hlm.le
  have hint_fn : ∀ c g : ℝ → ℝ, ContinuousOn c (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      IntervalIntegrable (fun σ ↦ c ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * g σ)
        volume 0 (p.1 - p.2) := fun c g hc hg ↦ by
    have hlin : ContinuousOn (fun σ ↦ (lam * p.1 + mu * p.2 - lam * σ) / (lam + mu))
        (Icc 0 (p.1 - p.2)) := by fun_prop
    exact (((hc.comp hlin fun _ hσ ↦ char_slice_mem_unit hlam hmu hp_m hσ).fun_mul
      (hg.mono (Icc_subset_Icc_right (by linarith [hp.1, hp.2.2])))).mono
      (uIcc_of_le (sub_nonneg.mpr hp.2.1)).subset).intervalIntegrable
  have h2_int : |∫ σ in (0 : ℝ)..(p.1 - p.2),
      (c₁ ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * kernelTrace lam mu r c₁ σ -
       c₂ ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * kernelTrace lam mu r c₂ σ)| ≤
      (Tb + C * Lg) * delta := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (sub_nonneg.mpr hp.2.1)
      (f := fun σ ↦ c₁ ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * kernelTrace lam mu r c₁ σ -
        c₂ ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * kernelTrace lam mu r c₂ σ)
      (ae_of_all _ fun σ hσ ↦ by
        have harg := char_slice_mem_unit hlam hmu hp_m ⟨hσ.1.le, hσ.2⟩
        have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.trans (by linarith [hp.1, hp.2.2])⟩
        rw [Real.norm_eq_abs, show ∀ a₁ a₂ b₁ b₂ : ℝ, a₁ * b₁ - a₂ * b₂ =
          (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) from fun _ _ _ _ ↦ by ring]
        calc |_ * _ + _ * _| ≤ |_| * |_| + |_| * |_| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ delta * Tb + C * (Lg * delta) := add_le_add
              (mul_le_mul (hdiff _ harg) (abs_kernelTrace_le_raw hlam hmu hc₁ hc₁_bd hσ1)
                (abs_nonneg _) hdelta)
              (mul_le_mul ((hc₂_bd _ harg).trans (le_max_left _ _))
                (abs_kernelTrace_sub_le (r := r) hlam hmu hc₁ hc₂ hc₁_bd hc₂_bd hdiff hσ1)
                (abs_nonneg _) (by positivity))
          _ = (Tb + C * Lg) * delta := by ring)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (Tb + C * Lg) * delta)
        volume 0 (p.1 - p.2))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.norm_eq_abs] at hnorm
    have hTb0 : 0 ≤ Tb := by positivity
    have hLg0 : 0 ≤ Lg := by positivity
    exact hnorm.trans (mul_le_of_le_one_left (by positivity) (by linarith [hp.1, hp.2.2]))
  simp only [kernelKu_apply, kernelLipConst]
  rw [show ∀ a₁ a₂ b₁ b₂ k : ℝ, (a₁ + k * b₁) - (a₂ + k * b₂) = (a₁ - a₂) + k * (b₁ - b₂)
      from fun _ _ _ _ _ ↦ by ring,
    ← intervalIntegral.integral_sub
      (hint_fn c₁ (kernelTrace lam mu r c₁) hc₁ (continuousOn_kernelTrace hlam hmu r hc₁))
      (hint_fn c₂ (kernelTrace lam mu r c₂) hc₂ (continuousOn_kernelTrace hlam hmu r hc₂))]
  have h2 : |(lam * r / (mu * (lam + mu))) * ∫ σ in (0 : ℝ)..(p.1 - p.2),
      (c₁ ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * kernelTrace lam mu r c₁ σ -
       c₂ ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * kernelTrace lam mu r c₂ σ)| ≤
      (lam * |r| / (mu * (lam + mu))) * ((Tb + C * Lg) * delta) := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (mul_pos hmu hlm)]
    exact mul_le_mul_of_nonneg_left h2_int (by positivity)
  have htot := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hLg0 : 0 ≤ Lg := by positivity
  nlinarith [show 0 ≤ (lam * |r| / mu) * Lg * delta by positivity]

end VolterraReduction

/-! ### 2. `C¹(𝒯)` Existence and Uniqueness for the Backstepping Kernel PDE -/

section ExistenceAndUniqueness

theorem isKernelPDESol_kernelKu_kernelKv {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c c' : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) (hc' : ContinuousOn c' (Icc 0 1))
    (hc_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (c' x) (Icc 0 1) x) :
    IsKernelPDESol lam mu r c (kernelKu lam mu r c) (kernelKv lam mu r c) := by
  have hlm := add_pos hlam hmu
  let ce' : ℝ → ℝ := c' ∘ clampUnit
  let ce : ℝ → ℝ := fun x ↦ c 0 + ∫ t in (0 : ℝ)..x, ce' t
  have hce' : Continuous ce' := hc'.comp_continuous continuous_clampUnit clampUnit_mem
  have hce_d : ∀ y : ℝ, HasDerivAt ce (ce' y) y := fun y ↦
    ((intervalIntegral.integral_hasDerivAt_right (hce'.intervalIntegrable 0 y)
      (hce'.stronglyMeasurableAtFilter volume (𝓝 y)) hce'.continuousAt).const_add
      (c 0)).congr_deriv (by simp)
  have hce : Continuous ce := continuous_iff_continuousAt.mpr fun y ↦ (hce_d y).continuousAt
  have hce_mem : ∀ x ∈ Icc (0 : ℝ) 1, ce x = c x := fun x hx ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (uIcc_of_le hx.1 ▸ hc.mono (Icc_subset_Icc_right hx.2))
      (fun t ht ↦ by
        rw [min_eq_left hx.1, max_eq_right hx.1] at ht
        have hm : Ioi t ∩ Iio x ∈ 𝓝[Ioi t] t :=
          Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))
        exact (hc_deriv t ⟨ht.1.le, ht.2.le.trans hx.2⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset hm fun _ hy ↦ ⟨ht.1.le.trans hy.1.le, hy.2.le.trans hx.2⟩))
      (((hc'.mono (Icc_subset_Icc_right hx.2)).mono (uIcc_of_le hx.1).subset).intervalIntegrable)
    have hin : ∫ t in (0 : ℝ)..x, ce' t = ∫ t in (0 : ℝ)..x, c' t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      exact congrArg c' (clampUnit_of_mem ⟨ht.1, ht.2.trans hx.2⟩)
    dsimp only [ce]; rw [hin, hftc]; ring
  let g := kernelTrace lam mu r c; let ge := g ∘ clampUnit
  have hge_c : Continuous ge :=
    (continuousOn_kernelTrace hlam hmu r hc).comp_continuous continuous_clampUnit clampUnit_mem
  have hg_sol := isVolterraSecondKindSolutionOn_kernelTrace (r := r) hlam hmu hc
  let Fg : ℝ → ℝ → ℝ := fun σ x ↦ ce (lam * (x - σ) / (lam + mu)) * ge σ
  let Fgt : ℝ → ℝ → ℝ := fun σ x ↦ (lam / (lam + mu)) * ce' (lam * (x - σ) / (lam + mu)) * ge σ
  have hFg_c : ContinuousOn Fg.uncurry (Icc 0 1 ×ˢ Icc 0 1) :=
    ((hce.comp (by fun_prop)).mul (hge_c.comp continuous_fst)).continuousOn
  have hFgt_c : ContinuousOn Fgt.uncurry (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuous_const.mul (hce'.comp (by fun_prop))).mul (hge_c.comp continuous_fst)).continuousOn
  let g' : ℝ → ℝ := fun x ↦ -(lam / (lam + mu)) * ce' (lam * x / (lam + mu)) / (lam + mu) +
    (lam * r / (mu * (lam + mu))) * (Fg x x + ∫ σ in (0 : ℝ)..x, Fgt σ x)
  have hg'_c : ContinuousOn g' (Icc 0 1) :=
    ((continuous_const.mul (hce'.comp (by fun_prop))).div_const _).continuousOn.add
      (continuousOn_const.mul ((hFg_c.comp (continuousOn_id.prodMk continuousOn_id)
        fun x hx ↦ ⟨hx, hx⟩).add (intervalIntegral.continuousOn_integral_upper_of_continuousOn
        hFgt_c ⟨le_rfl, zero_le_one⟩ continuous_id.continuousOn fun _ hx ↦ hx)))
  have hg_eq_fn : ∀ τ ∈ Icc (0 : ℝ) 1, -(ce (lam * τ / (lam + mu))) / (lam + mu) +
      (lam * r / (mu * (lam + mu))) * ∫ σ in (0 : ℝ)..τ, Fg σ τ = g τ := fun τ hτ ↦ by
    have harg : lam * τ / (lam + mu) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hlam.le hτ.1) hlm.le, (div_le_one hlm).mpr (by nlinarith [hτ.2])⟩
    have hge_eq : g τ = kernelVolterraF lam mu (c ∘ clampUnit) τ +
        volterraOp (kernelVolterraK lam mu r (c ∘ clampUnit)) 0 g τ := by linarith [hg_sol.2 τ hτ]
    rw [hge_eq, kernelVolterraF_apply, Function.comp_apply, clampUnit_of_mem harg,
      hce_mem _ harg, volterraOp_apply, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le hτ.1] at hσ; have ha := volterra_arg_mem_unit hlam hmu hτ hσ
    simp only [kernelVolterraK_apply, Function.comp_apply, clampUnit_of_mem ha, Fg, ge,
      clampUnit_of_mem ⟨hσ.1, hσ.2.trans hτ.2⟩, hce_mem _ ha]; ring
  have hg_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' x) (Icc 0 1) x := fun x hx ↦ by
    have hd_f : HasDerivWithinAt (fun τ ↦ -(ce (lam * τ / (lam + mu))) / (lam + mu))
        (-(lam / (lam + mu)) * ce' (lam * x / (lam + mu)) / (lam + mu)) (Icc 0 1) x := by
      have ha : HasDerivAt (fun τ ↦ lam * τ / (lam + mu)) (lam / (lam + mu)) x := by
        simpa using ((hasDerivAt_id x).const_mul lam).div_const (lam + mu)
      exact ((((hce_d _).comp x ha).neg).div_const _).hasDerivWithinAt.congr_deriv (by ring)
    have hd_int := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn hFg_c hFgt_c
      (fun σ _ x _ ↦ by
        have ha : HasDerivAt (fun τ ↦ lam * (τ - σ) / (lam + mu)) (lam / (lam + mu)) x := by
          simpa using (((hasDerivAt_id x).sub_const σ).const_mul lam).div_const (lam + mu)
        exact (((hce_d _).comp x ha).mul_const (ge σ)).hasDerivWithinAt.congr_deriv
          (by dsimp [Fgt]; ring))
      ⟨le_rfl, zero_le_one⟩ hx eventually_mem_nhdsWithin (hasDerivWithinAt_id x (Icc 0 1))
    rw [mul_one] at hd_int
    exact (hd_f.add (hd_int.const_mul _)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hg_eq_fn τ hτ).symm) (hg_eq_fn x hx).symm
  let Φ : ℝ × ℝ → ℝ := fun q ↦ -(ce q.1) / (lam + mu) + (lam * r / (mu * (lam + mu))) *
    ∫ σ in (0 : ℝ)..q.2, ce (q.1 - (lam / (lam + mu)) * σ) * ge σ
  let Φy : ℝ × ℝ → ℝ := fun q ↦ -(ce' q.1) / (lam + mu) + (lam * r / (mu * (lam + mu))) *
    ∫ σ in (0 : ℝ)..q.2, ce' (q.1 - (lam / (lam + mu)) * σ) * ge σ
  let Φs : ℝ × ℝ → ℝ := fun q ↦
    (lam * r / (mu * (lam + mu))) * (ce (q.1 - (lam / (lam + mu)) * q.2) * ge q.2)
  let Ψ : ℝ × ℝ → ℝ → ℝ := fun q σ ↦ ce' (q.1 - (lam / (lam + mu)) * σ) * ge σ
  have hΨ : Continuous Ψ.uncurry := (hce'.comp (by fun_prop)).mul (hge_c.comp continuous_snd)
  have hΦy_c : Continuous Φy := ((hce'.comp continuous_fst).neg.div_const _).add
    (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ continuous_snd))
  have hΦy : ∀ q : ℝ × ℝ, HasDerivAt (fun y ↦ Φ (y, q.2)) (Φy q) q.1 := fun q ↦ by
    have hd2 := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
      (F := fun σ y ↦ ce (y - (lam / (lam + mu)) * σ) * ge σ)
      (Ft := fun σ y ↦ ce' (y - (lam / (lam + mu)) * σ) * ge σ) (s := fun _ ↦ q.2) one_pos
      ((hce.comp (by fun_prop)).mul (hge_c.comp continuous_fst)).continuousOn
      ((hce'.comp (by fun_prop)).mul (hge_c.comp continuous_fst)).continuousOn
      (fun σ _ y _ ↦ by
        simpa using ((hce_d _).comp y ((hasDerivAt_id y).sub_const _)).mul_const (ge σ))
      ⟨min_le_left 0 q.2, le_max_left 0 q.2⟩
      (Eventually.of_forall fun _ ↦ ⟨min_le_right 0 q.2, le_max_right 0 q.2⟩)
      (hasDerivAt_const q.1 q.2)
    simp only [mul_zero] at hd2
    exact ((((hce_d q.1).neg).div_const _).add (hd2.const_mul _)).congr_deriv (by dsimp [Φy]; ring)
  have hΦs : ∀ q : ℝ × ℝ, HasDerivAt (fun s ↦ Φ (q.1, s)) (Φs q) q.2 := fun q ↦ by
    let ψ : ℝ → ℝ := fun σ ↦ ce (q.1 - (lam / (lam + mu)) * σ) * ge σ
    have hψ : Continuous ψ := (hce.comp (by fun_prop)).mul hge_c
    exact ((hasDerivAt_const q.2 (-ce q.1 / (lam + mu))).add
      ((intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable 0 q.2)
        (hψ.stronglyMeasurableAtFilter volume (𝓝 q.2)) hψ.continuousAt).const_mul
        (lam * r / (mu * (lam + mu))))).congr_deriv (by dsimp only [Φs, ψ]; ring)
  let L : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((lam * p.1 + mu * p.2) / (lam + mu), p.1 - p.2)
  let L_clm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((lam / (lam + mu)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (mu / (lam + mu)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ p : ℝ × ℝ, HasFDerivAt L L_clm p := fun p ↦ by
    rw [show L = fun p ↦ L_clm p by
      ext ⟨x₁, x₂⟩
      · simp only [L, L_clm, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        field_simp [hlm.ne']
      · simp [L, L_clm]]
    exact L_clm.hasFDerivAt
  let Ku_x : ℝ × ℝ → ℝ := fun p ↦ (lam / (lam + mu)) * Φy (L p) + Φs (L p)
  let Ku_xi : ℝ × ℝ → ℝ := fun p ↦ (mu / (lam + mu)) * Φy (L p) - Φs (L p)
  let Kv_x : ℝ × ℝ → ℝ := fun p ↦ (lam * r / mu) * g' (p.1 - p.2)
  let Kv_xi : ℝ × ℝ → ℝ := fun p ↦ -(lam * r / mu) * g' (p.1 - p.2)
  have hΦs_c : Continuous Φs :=
    continuous_const.mul ((hce.comp (by fun_prop)).mul (hge_c.comp continuous_snd))
  have hmaps_tri : MapsTo (fun q : ℝ × ℝ ↦ q.1 - q.2) kernelTriangle (Icc 0 1) := fun q hq ↦ by
    simp only [BacksteppingKernel.mem_backsteppingTriangle] at hq
    exact ⟨sub_nonneg.mpr hq.2.1, by linarith [hq.1, hq.2.2]⟩
  rw [isKernelPDESol_iff]
  refine ⟨Ku_x, Ku_xi, Kv_x, Kv_xi, continuousOn_kernelKu hlam hmu r hc,
    continuousOn_kernelKv hlam hmu r hc,
    ((continuous_const.mul (hΦy_c.comp (by fun_prop : Continuous L))).add
      (hΦs_c.comp (by fun_prop : Continuous L))).continuousOn,
    ((continuous_const.mul (hΦy_c.comp (by fun_prop : Continuous L))).sub
      (hΦs_c.comp (by fun_prop : Continuous L))).continuousOn,
    continuousOn_const.mul (hg'_c.comp (continuous_fst.sub continuous_snd).continuousOn hmaps_tri),
    continuousOn_const.mul (hg'_c.comp (continuous_fst.sub continuous_snd).continuousOn hmaps_tri),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hΦ_fd := (hasFDerivAt_of_hasDerivAt_prod hΦy_c hΦy hΦs (L p)).comp p (hL p)
    have hKu_eq : ∀ q ∈ kernelTriangle, kernelKu lam mu r c q = Φ (L q) := fun q hq ↦ by
      have hy := char_arg_mem_unit hlam hmu hq; have hq_m := hq
      simp only [BacksteppingKernel.mem_backsteppingTriangle] at hq
      have hint_eq : (∫ σ in (0 : ℝ)..(q.1 - q.2),
          c ((lam * q.1 + mu * q.2 - lam * σ) / (lam + mu)) * kernelTrace lam mu r c σ) =
          ∫ σ in (0 : ℝ)..(q.1 - q.2),
            ce ((lam * q.1 + mu * q.2) / (lam + mu) - (lam / (lam + mu)) * σ) * ge σ := by
        refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
        rw [uIcc_of_le (sub_nonneg.mpr hq.2.1)] at hσ
        rw [show (lam * q.1 + mu * q.2) / (lam + mu) - (lam / (lam + mu)) * σ =
          (lam * q.1 + mu * q.2 - lam * σ) / (lam + mu) by ring,
          hce_mem _ (char_slice_mem_unit hlam hmu hq_m hσ)]
        dsimp only [ge, g]
        rw [Function.comp_apply, clampUnit_of_mem ⟨hσ.1, hσ.2.trans (by linarith [hq.1, hq.2.2])⟩]
      simp only [kernelKu_apply, Φ, L]; rw [hce_mem _ hy, hint_eq]
    refine (hΦ_fd.hasFDerivWithinAt.congr hKu_eq (hKu_eq p hp)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [L_clm, Ku_x, Ku_xi]; ring
  · intro p hp
    have hsub_fd : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ q.1 - q.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) kernelTriangle p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).hasFDerivWithinAt
    refine ((hg_deriv _ (hmaps_tri hp)).comp_hasFDerivWithinAt p hsub_fd hmaps_tri |>.const_mul
      (lam * r / mu)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [Kv_x, Kv_xi]; ring
  · intro p hp; have hdiff : p.1 - p.2 ∈ Icc 0 1 := hmaps_tri hp
    simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
    have harg : (lam * p.1 + mu * p.2) / (lam + mu) - (lam / (lam + mu)) * (p.1 - p.2) = p.2 := by
      field_simp [hlm.ne']; ring
    simp only [Ku_x, Ku_xi, Φs, L, harg, kernelKv_apply]; dsimp only [ge, g]
    rw [hce_mem _ ⟨hp.1, hp.2.1.trans hp.2.2⟩, Function.comp_apply, clampUnit_of_mem hdiff]
    field_simp [hlm.ne', hmu.ne']; ring
  · intro p _; simp only [Kv_x, Kv_xi]; ring
  · intro x _; simp only [kernelKu_apply, sub_self, integral_same, mul_zero, add_zero]
    rw [show (lam * x + mu * x) / (lam + mu) = x by field_simp [hlm.ne']]
  · intro x hx; simp only [kernelKv_apply, sub_zero, kernelKu_apply, mul_zero, add_zero]; congr 1
    have hx_arg : lam * x / (lam + mu) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hlam.le hx.1) hlm.le, (div_le_one hlm).mpr (by nlinarith [hx.2])⟩
    have hg_eq : g x = kernelVolterraF lam mu (c ∘ clampUnit) x +
        volterraOp (kernelVolterraK lam mu r (c ∘ clampUnit)) 0 g x := by linarith [hg_sol.2 x hx]
    have hint_eq : volterraOp (kernelVolterraK lam mu r (c ∘ clampUnit)) 0 g x =
        (lam * r / (mu * (lam + mu))) * ∫ σ in (0 : ℝ)..x,
          c ((lam * x - lam * σ) / (lam + mu)) * kernelTrace lam mu r c σ := by
      rw [volterraOp_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le hx.1] at hσ
      simp only [kernelVolterraK_apply, Function.comp_apply,
        clampUnit_of_mem (volterra_arg_mem_unit hlam hmu hx hσ), g]
      rw [show (lam * x - lam * σ) / (lam + mu) = lam * (x - σ) / (lam + mu) by ring]; ring
    rw [show kernelTrace lam mu r c x = g x from rfl, hg_eq, kernelVolterraF_apply,
      Function.comp_apply, clampUnit_of_mem hx_arg, hint_eq]

theorem IsKernelPDESol.eqOn {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) {Ku Kv : ℝ × ℝ → ℝ}
    (hsol : IsKernelPDESol lam mu r c Ku Kv) :
    EqOn Ku (kernelKu lam mu r c) kernelTriangle ∧
      EqOn Kv (kernelKv lam mu r c) kernelTriangle := by
  have hlm := add_pos hlam hmu
  rw [isKernelPDESol_iff] at hsol
  rcases hsol with ⟨Ku_x, Ku_xi, Kv_x, Kv_xi, hKu_c, hKv_c, _, _, _, _,
    hKu_fd, hKv_fd, hKu_pde, hKv_pde, hKu_diag, hKv_bc⟩
  have hKv_char : ∀ p ∈ kernelTriangle, Kv p = (lam * r / mu) * Ku (p.1 - p.2, 0) := by
    intro p hp; simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp; let s := p.1 - p.2
    let γv : ℝ → ℝ × ℝ := fun τ ↦ (s + τ, τ)
    have hpath : MapsTo γv (Icc 0 p.2) kernelTriangle := fun t ht ↦ by
      simp only [γv, BacksteppingKernel.mem_backsteppingTriangle]
      exact ⟨ht.1, by linarith [sub_nonneg.mpr hp.2.1], by dsimp [s]; linarith [ht.2, hp.2.2]⟩
    have hcst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Kv ∘ γv) (f' := fun _ ↦ (0 : ℝ)) (fun t ht ↦ by
        have hpath_d : HasDerivWithinAt γv (1, 1) (Icc 0 p.2) t :=
          HasDerivWithinAt.prodMk ((hasDerivWithinAt_id t (Icc 0 p.2)).const_add s)
            (hasDerivWithinAt_id t (Icc 0 p.2))
        refine ((hKv_fd (γv t) (hpath ht)).comp_hasDerivWithinAt t hpath_d hpath).congr_deriv ?_
        have hpde := hKv_pde (γv t) (hpath ht)
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]; nlinarith [hmu, hpde])
      (fun _ _ ↦ norm_zero.le) (convex_Icc 0 p.2) ⟨le_rfl, hp.1⟩ ⟨hp.1, le_rfl⟩
    simp only [Function.comp_apply, γv, add_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hcst
    simpa [s] using hcst.trans (hKv_bc s ⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2]⟩)
  have hKu_char : ∀ p ∈ kernelTriangle,
      Ku p = -(c ((lam * p.1 + mu * p.2) / (lam + mu))) / (lam + mu) +
        (lam * r / (mu * (lam + mu))) * ∫ σ in (0 : ℝ)..(p.1 - p.2),
          c ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * Ku (σ, 0) := by
    intro p hp; have hy := char_arg_mem_unit hlam hmu hp; have hp_m := hp
    simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
    let d := p.1 - p.2; have hd0 : 0 ≤ d := sub_nonneg.mpr hp.2.1
    let γ : ℝ → ℝ × ℝ := fun σ ↦ ((lam * p.1 + mu * p.2 + mu * σ) / (lam + mu),
      (lam * p.1 + mu * p.2 - lam * σ) / (lam + mu))
    have hγ_m : MapsTo γ (Icc 0 d) kernelTriangle := fun σ hσ ↦ by
      simp only [γ, BacksteppingKernel.mem_backsteppingTriangle]
      exact ⟨div_nonneg (by dsimp [d] at hσ; nlinarith [hp.1, hσ.1, hσ.2]) hlm.le,
        div_le_div_of_nonneg_right (by nlinarith [hσ.1]) hlm.le,
        (div_le_one hlm).mpr (by dsimp [d] at hσ; nlinarith [hp.2.1, hp.2.2, hσ.2])⟩
    let ψ' : ℝ → ℝ := fun σ ↦ (lam * r / (mu * (lam + mu))) *
      (c ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * Ku (σ, 0))
    have hKu0 : ContinuousOn (fun σ ↦ Ku (σ, 0)) (Icc 0 1) :=
      hKu_c.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨le_rfl, hs.1, hs.2⟩
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right (f' := ψ')
      (uIcc_of_le hd0 ▸ hKu_c.comp (by fun_prop) hγ_m)
      (fun σ hσ ↦ by
        rw [min_eq_left hd0, max_eq_right hd0] at hσ
        have hd₁ : HasDerivWithinAt (fun s ↦ (lam * p.1 + mu * p.2 + mu * s) / (lam + mu))
            (mu / (lam + mu)) (Icc 0 d) σ := by
          simpa using (((hasDerivWithinAt_id σ _).const_mul mu).const_add _).div_const _
        have hd₂ : HasDerivWithinAt (fun s ↦ (lam * p.1 + mu * p.2 - lam * s) / (lam + mu))
            (-(lam / (lam + mu))) (Icc 0 d) σ := by
          simpa [neg_div] using (((hasDerivWithinAt_id σ _).const_mul lam).const_sub _).div_const _
        have hd_c : HasDerivWithinAt (Ku ∘ γ) (ψ' σ) (Icc 0 d) σ :=
          ((hKu_fd _ (hγ_m (Ioo_subset_Icc_self hσ))).comp_hasDerivWithinAt σ
            (HasDerivWithinAt.prodMk hd₁ hd₂) hγ_m).congr_deriv (by
            have hpde := hKu_pde _ (hγ_m (Ioo_subset_Icc_self hσ))
            have hkv := hKv_char _ (hγ_m (Ioo_subset_Icc_self hσ))
            rw [show (γ σ).1 - (γ σ).2 = σ by simp only [γ]; field_simp [hlm.ne']; ring] at hkv
            have h1 : Ku_x (γ σ) * (mu / (lam + mu)) + Ku_xi (γ σ) * -(lam / (lam + mu)) =
                (mu * Ku_x (γ σ) - lam * Ku_xi (γ σ)) / (lam + mu) := by ring
            have h2 : mu * Ku_x (γ σ) - lam * Ku_xi (γ σ) = c (γ σ).2 * Kv (γ σ) := by linarith
            simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', smul_eq_mul]
            rw [h1, h2, hkv]; dsimp only [γ, ψ']; field_simp [hlm.ne', hmu.ne'])
        have hm : Ioi σ ∩ Iio d ∈ 𝓝[Ioi σ] σ :=
          Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hσ.2))
        exact hd_c.mono_of_mem_nhdsWithin (Filter.mem_of_superset hm
          fun _ hy ↦ ⟨hσ.1.le.trans hy.1.le, hy.2.le⟩))
      ((uIcc_of_le hd0 ▸ (continuousOn_const.mul ((hc.comp (by fun_prop) fun σ hσ ↦
        char_slice_mem_unit hlam hmu hp_m hσ).mul
        (hKu0.mono (Icc_subset_Icc_right (by linarith [hp.1, hp.2.2])))))).intervalIntegrable)
    have hγ0 : γ 0 = ((lam * p.1 + mu * p.2) / (lam + mu),
      (lam * p.1 + mu * p.2) / (lam + mu)) := by simp [γ]
    have hγd : γ d = p := by ext <;> simp [γ, d] <;> field_simp [hlm.ne'] <;> ring
    simp only [Function.comp_apply, hγ0, hγd, ψ', intervalIntegral.integral_const_mul] at hFTC
    rw [hKu_diag _ hy] at hFTC; linarith
  have hg_sol : IsVolterraSecondKindSolutionOn (kernelVolterraK lam mu r (c ∘ clampUnit)) 0 1
      (kernelVolterraF lam mu (c ∘ clampUnit)) (fun x ↦ Ku (x, 0)) := by
    refine ⟨hKu_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      show (x, (0 : ℝ)) ∈ kernelTriangle from ⟨le_rfl, hx.1, hx.2⟩, fun x hx ↦ ?_⟩
    have hch := hKu_char (x, 0) ⟨le_rfl, hx.1, hx.2⟩
    have hx_arg : lam * x / (lam + mu) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hlam.le hx.1) hlm.le, (div_le_one hlm).mpr (by nlinarith [hx.2])⟩
    have hint_eq : volterraOp (kernelVolterraK lam mu r (c ∘ clampUnit)) 0 (fun s ↦ Ku (s, 0)) x =
        (lam * r / (mu * (lam + mu))) * ∫ σ in (0 : ℝ)..x,
          c ((lam * x - lam * σ) / (lam + mu)) * Ku (σ, 0) := by
      rw [volterraOp_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le hx.1] at hσ
      simp only [kernelVolterraK_apply, Function.comp_apply,
        clampUnit_of_mem (volterra_arg_mem_unit hlam hmu hx hσ)]
      rw [show (lam * x - lam * σ) / (lam + mu) = lam * (x - σ) / (lam + mu) by ring]; ring
    rw [hint_eq, kernelVolterraF_apply, Function.comp_apply, clampUnit_of_mem hx_arg]
    simp only [mul_zero, add_zero, sub_zero] at hch; linarith
  have hg_eq := hg_sol.eqOn (continuous_kernelVolterraK_clamp lam mu r hc).continuousOn
    (isVolterraSecondKindSolutionOn_kernelTrace hlam hmu hc)
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hp_m := hp; simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
    rw [hKu_char p hp_m, kernelKu_apply]; congr 2
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le (sub_nonneg.mpr hp.2.1)] at hσ
    rw [show Ku (σ, 0) = (fun x ↦ Ku (x, 0)) σ from rfl,
      hg_eq ⟨hσ.1, hσ.2.trans (by linarith [hp.1, hp.2.2])⟩]
  · have hp_m := hp; simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
    rw [hKv_char p hp_m, kernelKv_apply,
      show Ku (p.1 - p.2, 0) = (fun x ↦ Ku (x, 0)) (p.1 - p.2) from rfl,
      hg_eq ⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2]⟩]

end ExistenceAndUniqueness

/-! ### 3. Inverse Backstepping Transformation `T⁻¹` and Uniform Bound `L̄` -/

section InverseTransformation

/-- Inverse backstepping kernel `L^v(x, ξ)` (`IFAC_TrafficFlow.tex`, eq. (20)). -/
def inverseKernelLv (lam mu r : ℝ) (c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  MeasureTheory.volterraResolventKernel
    (fun x xi ↦ kernelKv lam mu r c (x, xi) • ContinuousLinearMap.id ℝ ℝ) p.1 p.2 1

theorem inverseKernelLv_def (lam mu r : ℝ) (c : ℝ → ℝ) : inverseKernelLv lam mu r c = fun p ↦
    MeasureTheory.volterraResolventKernel
      (fun x xi ↦ kernelKv lam mu r c (x, xi) • ContinuousLinearMap.id ℝ ℝ) p.1 p.2 1 := by rfl

@[simp]
theorem inverseKernelLv_apply (lam mu r : ℝ) (c : ℝ → ℝ) (p : ℝ × ℝ) :
    inverseKernelLv lam mu r c p = MeasureTheory.volterraResolventKernel
      (fun x xi ↦ kernelKv lam mu r c (x, xi) • ContinuousLinearMap.id ℝ ℝ) p.1 p.2 1 := by rfl

/-- Inverse backstepping kernel `L^u(x, ξ)` (`IFAC_TrafficFlow.tex`, eq. (20)). -/
def inverseKernelLu (lam mu r : ℝ) (c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := kernelKu lam mu r c p +
  ∫ s in p.2..p.1, inverseKernelLv lam mu r c (p.1, s) * kernelKu lam mu r c (s, p.2)

theorem inverseKernelLu_def (lam mu r : ℝ) (c : ℝ → ℝ) : inverseKernelLu lam mu r c = fun p ↦
    kernelKu lam mu r c p + ∫ s in p.2..p.1, inverseKernelLv lam mu r c (p.1, s) *
      kernelKu lam mu r c (s, p.2) := by rfl

@[simp]
theorem inverseKernelLu_apply (lam mu r : ℝ) (c : ℝ → ℝ) (p : ℝ × ℝ) :
    inverseKernelLu lam mu r c p = kernelKu lam mu r c p +
      ∫ s in p.2..p.1, inverseKernelLv lam mu r c (p.1, s) * kernelKu lam mu r c (s, p.2) := by rfl

/-- Inverse backstepping operator `T⁻¹[w, z](x)` (`IFAC_TrafficFlow.tex`, eq. (20)). -/
def backsteppingTInv (Lu Lv : ℝ × ℝ → ℝ) (w z : ℝ → ℝ) (x : ℝ) : ℝ :=
  z x + (∫ xi in (0 : ℝ)..x, Lu (x, xi) * w xi) + ∫ xi in (0 : ℝ)..x, Lv (x, xi) * z xi

theorem backsteppingTInv_def (Lu Lv : ℝ × ℝ → ℝ) (w z : ℝ → ℝ) (x : ℝ) :
    backsteppingTInv Lu Lv w z x = z x + (∫ xi in (0 : ℝ)..x, Lu (x, xi) * w xi) +
      ∫ xi in (0 : ℝ)..x, Lv (x, xi) * z xi := by rfl

/-- Explicit uniform upper bound `L̄ > 0` for `|L^u|`, `|L^v|` on `kernelTriangle`. -/
def inverseBoundLBar (lam mu r cBar : ℝ) : ℝ :=
  let KBar := kernelBoundKBar lam mu r cBar
  1 + KBar * Real.exp KBar + KBar + KBar * Real.exp KBar * KBar

theorem inverseBoundLBar_def (lam mu r cBar : ℝ) : inverseBoundLBar lam mu r cBar =
    let KBar := kernelBoundKBar lam mu r cBar
    1 + KBar * Real.exp KBar + KBar + KBar * Real.exp KBar * KBar := by rfl

theorem inverseBoundLBar_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r cBar : ℝ) :
    0 < inverseBoundLBar lam mu r cBar := by
  have hK := kernelBoundKBar_pos hlam hmu r cBar; dsimp only [inverseBoundLBar]; positivity

private def invKernelOpExt (lam mu r : ℝ) (c : ℝ → ℝ) (x xi : ℝ) : ℝ →L[ℝ] ℝ :=
  kernelKv lam mu r (c ∘ clampUnit) (clampTri (max x xi, xi)) • ContinuousLinearMap.id ℝ ℝ

private lemma continuousOn_invKernelOpExt {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) :
    ContinuousOn (invKernelOpExt lam mu r c).uncurry (Icc 0 1 ×ˢ Icc 0 1) :=
  (((continuousOn_kernelKv hlam hmu r (hc.comp_continuous continuous_clampUnit
    clampUnit_mem).continuousOn).comp_continuous (continuous_clampTri.comp
    ((continuous_fst.max continuous_snd).prodMk continuous_snd)) (fun _ ↦ clampTri_mem _)).smul
    continuous_const).continuousOn

private lemma inverseKernelLv_eq_ext {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    inverseKernelLv lam mu r c p =
      volterraResolventKernel (invKernelOpExt lam mu r c) p.1 p.2 1 := by
  let K₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x xi ↦ kernelKv lam mu r c (x, xi) • ContinuousLinearMap.id ℝ ℝ
  have hit : ∀ n x xi, (x, xi) ∈ kernelTriangle →
      iteratedVolterraKernel K₁ n x xi =
        iteratedVolterraKernel (invKernelOpExt lam mu r c) n x xi := by
    intro n; induction n with
    | zero =>
      intro x xi hp; have hp_m := hp; simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
      simp only [iteratedVolterraKernel_zero, K₁, invKernelOpExt, max_eq_left hp.2.1,
        clampTri_of_mem hp_m]
      rw [kernelKv_congr (r := r) hlam hmu (c₁ := c) (c₂ := c ∘ clampUnit)
        (fun y hy ↦ by simp [clampUnit_of_mem hy]) hp_m]
    | succ n ih =>
      intro x xi hp; have hp_m := hp; simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
      simp only [iteratedVolterraKernel_succ]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hp.2.1] at hτ
      have hxτ : (x, τ) ∈ kernelTriangle := ⟨hp.1.trans hτ.1, hτ.2, hp.2.2⟩
      have h0 : K₁ x τ = invKernelOpExt lam mu r c x τ := by
        simp only [K₁, invKernelOpExt, max_eq_left hτ.2, clampTri_of_mem hxτ]
        rw [kernelKv_congr (r := r) hlam hmu (c₁ := c) (c₂ := c ∘ clampUnit)
          (fun y hy ↦ by simp [clampUnit_of_mem hy]) hxτ]
      rw [h0, ih τ xi ⟨hp.1, hτ.1, hτ.2.trans hp.2.2⟩]
  simp only [inverseKernelLv_apply, volterraResolventKernel_apply]
  congr 1; exact tsum_congr fun n ↦ hit n p.1 p.2 hp

theorem continuousOn_inverseKernelLv {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) :
    ContinuousOn (inverseKernelLv lam mu r c) kernelTriangle :=
  ((continuousOn_volterraResolventKernel (a := 0) (b := 1) zero_le_one
    (continuousOn_invKernelOpExt hlam hmu r hc)).clm_apply continuousOn_const |>.mono
    BacksteppingKernel.backsteppingTriangle_subset_unitSquare).congr
    fun _ hp ↦ inverseKernelLv_eq_ext hlam hmu hp

theorem continuousOn_inverseKernelLu {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (r : ℝ)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) :
    ContinuousOn (inverseKernelLu lam mu r c) kernelTriangle := by
  have hKu := continuousOn_kernelKu hlam hmu r hc
  have hLv := continuousOn_inverseKernelLv hlam hmu r hc
  let Φ : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦
    (inverseKernelLv lam mu r c ∘ clampTri) (p.1, s) * (kernelKu lam mu r c ∘ clampTri) (s, p.2)
  have hΦ : Continuous Φ.uncurry :=
    ((hLv.comp_continuous continuous_clampTri clampTri_mem).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
    ((hKu.comp_continuous continuous_clampTri clampTri_mem).comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have hint : Continuous fun p : ℝ × ℝ ↦ ∫ s in p.2..p.1, Φ p s := by
    rw [show (fun p : ℝ × ℝ ↦ ∫ s in p.2..p.1, Φ p s) =
        fun p ↦ (∫ s in (0 : ℝ)..p.1, Φ p s) - ∫ s in (0 : ℝ)..p.2, Φ p s by
      ext p
      have hΦp : Continuous fun s ↦ Φ p s := hΦ.comp (continuous_const.prodMk continuous_id)
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := p.2) (c := p.1)
        (hΦp.intervalIntegrable _ _) (hΦp.intervalIntegrable _ _), add_sub_cancel_left]]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΦ
      continuous_fst).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΦ continuous_snd)
  refine hKu.add (hint.continuousOn.congr fun p hp ↦ ?_)
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hp.2.1] at hs
  have h1 : (p.1, s) ∈ kernelTriangle := ⟨hp.1.trans hs.1, hs.2, hp.2.2⟩
  have h2 : (s, p.2) ∈ kernelTriangle := ⟨hp.1, hs.1, hs.2.trans hp.2.2⟩
  simp [Φ, clampTri_of_mem h1, clampTri_of_mem h2]

private lemma abs_inverseKernelLv_le_exp {lam mu r cBar : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) (hc_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c x| ≤ cBar)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    |inverseKernelLv lam mu r c p| ≤
      kernelBoundKBar lam mu r cBar * Real.exp (kernelBoundKBar lam mu r cBar) := by
  set KBar := kernelBoundKBar lam mu r cBar; have hKBar := kernelBoundKBar_pos hlam hmu r cBar
  have hsq := BacksteppingKernel.backsteppingTriangle_subset_unitSquare hp
  have hbd := norm_volterraResolventKernel_le (a := 0) (b := 1) zero_le_one
    (continuousOn_invKernelOpExt hlam hmu r hc) (fun _ _ _ _ ↦ by
      simp only [invKernelOpExt, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      exact abs_kernelKv_le hlam hmu (hc.comp_continuous continuous_clampUnit
        clampUnit_mem).continuousOn (fun y _ ↦ hc_bd _ (clampUnit_mem y)) (clampTri_mem _))
    hsq.1 hsq.2
  have heval : |inverseKernelLv lam mu r c p| ≤
      ‖volterraResolventKernel (invKernelOpExt lam mu r c) p.1 p.2‖ := by
    rw [inverseKernelLv_eq_ext hlam hmu hp, ← Real.norm_eq_abs]
    simpa using (volterraResolventKernel (invKernelOpExt lam mu r c) p.1 p.2).le_opNorm 1
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  have habs : |p.1 - p.2| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1)]; linarith [hp.1, hp.2.2]
  exact heval.trans (hbd.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hKBar.le habs)) hKBar.le))

theorem abs_inverseKernelLv_le {lam mu r cBar : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) (hc_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c x| ≤ cBar)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    |inverseKernelLv lam mu r c p| ≤ inverseBoundLBar lam mu r cBar := by
  set KBar := kernelBoundKBar lam mu r cBar; have hKBar := kernelBoundKBar_pos hlam hmu r cBar
  have h1 := abs_inverseKernelLv_le_exp (r := r) hlam hmu hc hc_bd hp
  simp only [inverseBoundLBar]; linarith [show 0 ≤ KBar * Real.exp KBar * KBar by positivity]

theorem abs_inverseKernelLu_le {lam mu r cBar : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) (hc_bd : ∀ x ∈ Icc (0 : ℝ) 1, |c x| ≤ cBar)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    |inverseKernelLu lam mu r c p| ≤ inverseBoundLBar lam mu r cBar := by
  set KBar := kernelBoundKBar lam mu r cBar; have hKBar := kernelBoundKBar_pos hlam hmu r cBar
  have hp_m := hp; simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  have hint : |∫ s in p.2..p.1,
      inverseKernelLv lam mu r c (p.1, s) * kernelKu lam mu r c (s, p.2)| ≤
      KBar * Real.exp KBar * KBar := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hp.2.1 (ae_of_all _ fun s hs ↦ by
      have h1 : (p.1, s) ∈ kernelTriangle := ⟨hp.1.trans hs.1.le, hs.2, hp.2.2⟩
      have h2 : (s, p.2) ∈ kernelTriangle := ⟨hp.1, hs.1.le, hs.2.trans hp.2.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_inverseKernelLv_le_exp hlam hmu hc hc_bd h1)
        (abs_kernelKu_le hlam hmu hc hc_bd h2) (abs_nonneg _) (by positivity))
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ KBar * Real.exp KBar * KBar)
        volume p.2 p.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at hnorm
    exact hnorm.trans (by
      have hK3 : 0 ≤ KBar * Real.exp KBar * KBar := by positivity
      nlinarith [hp.1, hp.2.2])
  simp only [inverseKernelLu_apply, inverseBoundLBar]
  have htri := (abs_add_le _ _).trans
    (add_le_add (abs_kernelKu_le (r := r) hlam hmu hc hc_bd hp_m) hint)
  linarith [show 0 ≤ KBar * Real.exp KBar by positivity]

private lemma continuousOn_tri_volterra {K : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hK : ContinuousOn K kernelTriangle) (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (fun t ↦ ∫ xi in (0 : ℝ)..t, K (t, xi) * f xi) (Icc 0 1) := by
  let Ψ : ℝ → ℝ → ℝ := fun t xi ↦ (K ∘ clampTri) (t, xi) * (f ∘ clampUnit) xi
  have hΨ : Continuous Ψ.uncurry :=
    ((hK.comp_continuous continuous_clampTri clampTri_mem).comp
      (continuous_fst.prodMk continuous_snd)).mul
      ((hf.comp_continuous continuous_clampUnit clampUnit_mem).comp continuous_snd)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ
    continuous_id).continuousOn.congr fun t ht ↦ intervalIntegral.integral_congr fun xi hξ ↦ ?_
  rw [uIcc_of_le ht.1] at hξ
  have htri : (t, xi) ∈ kernelTriangle := ⟨hξ.1, hξ.2, ht.2⟩
  have hxi1 : xi ∈ Icc (0 : ℝ) 1 := ⟨hξ.1, hξ.2.trans ht.2⟩
  simp [Ψ, clampTri_of_mem htri, clampUnit_of_mem hxi1]

theorem backsteppingTInv_backsteppingT {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c uHat vHat : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1))
    (hu : ContinuousOn uHat (Icc 0 1)) (hv : ContinuousOn vHat (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    backsteppingTInv (inverseKernelLu lam mu r c) (inverseKernelLv lam mu r c) uHat
      (backsteppingT (kernelKu lam mu r c) (kernelKv lam mu r c) uHat vHat) x = vHat x := by
  let Ku := kernelKu lam mu r c; let Kv := kernelKv lam mu r c
  let Lu := inverseKernelLu lam mu r c; let Lv := inverseKernelLv lam mu r c
  let z := backsteppingT Ku Kv uHat vHat
  have hKu_c := continuousOn_kernelKu hlam hmu r hc
  have hLv_c := continuousOn_inverseKernelLv hlam hmu r hc
  have hz_c : ContinuousOn z (Icc 0 1) := by
    have heq : EqOn z (fun t ↦ vHat t - (∫ xi in (0 : ℝ)..t, Ku (t, xi) * uHat xi) -
        ∫ xi in (0 : ℝ)..t, Kv (t, xi) * vHat xi) (Icc 0 1) := fun t _ ↦ by
      simp only [z, backsteppingT_def]
    exact ((hv.sub (continuousOn_tri_volterra hKu_c hu)).sub
      (continuousOn_tri_volterra (continuousOn_kernelKv hlam hmu r hc) hv)).congr heq
  let h : ℝ → ℝ := fun t ↦ z t + ∫ xi in (0 : ℝ)..t, Ku (t, xi) * uHat xi
  have hh_c : ContinuousOn h (Icc 0 1) := hz_c.add (continuousOn_tri_volterra hKu_c hu)
  have hsol : IsVolterraSecondKindSolutionOn (invKernelOpExt lam mu r c) 0 1 h vHat := by
    refine ⟨hv, fun t ht ↦ ?_⟩
    have hv_op : volterraOp (invKernelOpExt lam mu r c) 0 vHat t =
        ∫ xi in (0 : ℝ)..t, Kv (t, xi) * vHat xi := by
      rw [volterraOp_apply]; refine intervalIntegral.integral_congr fun xi hξ ↦ ?_
      rw [uIcc_of_le ht.1] at hξ; have htri : (t, xi) ∈ kernelTriangle := ⟨hξ.1, hξ.2, ht.2⟩
      simp only [invKernelOpExt, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        max_eq_left hξ.2, clampTri_of_mem htri]
      rw [kernelKv_congr (r := r) hlam hmu (c₁ := c ∘ clampUnit) (c₂ := c)
        (fun y hy ↦ by simp [clampUnit_of_mem hy]) htri]
    rw [hv_op]; simp only [h, z, backsteppingT_def]; ring
  have hrep_Lv : vHat x = h x + ∫ xi in (0 : ℝ)..x, Lv (x, xi) * h xi := by
    rw [hsol.eq_add_integral_volterraResolventKernel (continuousOn_invKernelOpExt hlam hmu r hc)
      hh_c hx]
    congr 1; refine intervalIntegral.integral_congr fun xi hξ ↦ ?_
    rw [uIcc_of_le hx.1] at hξ
    have hmap : volterraResolventKernel (invKernelOpExt lam mu r c) x xi (h xi) =
        h xi * volterraResolventKernel (invKernelOpExt lam mu r c) x xi 1 := by
      simpa [smul_eq_mul] using
        (volterraResolventKernel (invKernelOpExt lam mu r c) x xi).map_smul (h xi) (1 : ℝ)
    rw [hmap, ← inverseKernelLv_eq_ext (p := (x, xi)) hlam hmu ⟨hξ.1, hξ.2, hx.2⟩, mul_comm]
  have hint_split : (∫ xi in (0 : ℝ)..x, Lv (x, xi) * h xi) =
      (∫ xi in (0 : ℝ)..x, Lv (x, xi) * z xi) +
      ∫ xi in (0 : ℝ)..x, Lv (x, xi) * ∫ s in (0 : ℝ)..xi, Ku (xi, s) * uHat s := by
    have hLvx : ContinuousOn (fun xi ↦ Lv (x, xi)) (Icc 0 x) :=
      hLv_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ hξ ↦ ⟨hξ.1, hξ.2, hx.2⟩
    have hi1 : IntervalIntegrable (fun xi ↦ Lv (x, xi) * z xi) volume 0 x :=
      ((hLvx.mul (hz_c.mono (Icc_subset_Icc_right hx.2))).mono
        (uIcc_of_le hx.1).subset).intervalIntegrable
    have hi2 : IntervalIntegrable (fun xi ↦ Lv (x, xi) * ∫ s in (0 : ℝ)..xi, Ku (xi, s) * uHat s)
        volume 0 x :=
      ((hLvx.mul ((continuousOn_tri_volterra hKu_c hu).mono
        (Icc_subset_Icc_right hx.2))).mono (uIcc_of_le hx.1).subset).intervalIntegrable
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun xi _ ↦ by simp only [h, mul_add]
  let Ψ : ℝ → ℝ → ℝ := fun s xi ↦ (Lv ∘ clampTri) (x, xi) * (Ku ∘ clampTri) (xi, s)
  have hΨ : Continuous Ψ.uncurry :=
    ((hLv_c.comp_continuous continuous_clampTri clampTri_mem).comp
      (continuous_const.prodMk continuous_snd)).mul
    ((hKu_c.comp_continuous continuous_clampTri clampTri_mem).comp
      (continuous_snd.prodMk continuous_fst))
  have hint_double :
      (∫ xi in (0 : ℝ)..x, Lv (x, xi) * ∫ s in (0 : ℝ)..xi, Ku (xi, s) * uHat s) =
      ∫ s in (0 : ℝ)..x, (∫ xi in s..x, Lv (x, xi) * Ku (xi, s)) * uHat s := by
    let g_sw : ℝ → ℝ → ℝ := fun xi s ↦ Ψ s xi * uHat s
    have hswap := (intervalIntegral_triangular_swap hx.1 g_sw
      (((hΨ.comp continuous_swap).continuousOn.mono (Set.subset_univ _)).mul
        (hu.comp continuous_snd.continuousOn fun _ hp ↦ ⟨hp.2.1, hp.2.2.trans hx.2⟩))).symm
    have hL : (∫ xi in (0 : ℝ)..x, Lv (x, xi) * ∫ s in (0 : ℝ)..xi, Ku (xi, s) * uHat s) =
        ∫ xi in (0 : ℝ)..x, ∫ s in (0 : ℝ)..xi, g_sw xi s := by
      refine intervalIntegral.integral_congr fun xi hξ ↦ ?_
      rw [uIcc_of_le hx.1] at hξ; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hξ.1] at hs
      have h1 : (x, xi) ∈ kernelTriangle := ⟨hξ.1, hξ.2, hx.2⟩
      have h2 : (xi, s) ∈ kernelTriangle := ⟨hs.1, hs.2, hξ.2.trans hx.2⟩
      simp only [g_sw, Ψ, Function.comp_apply, clampTri_of_mem h1, clampTri_of_mem h2]; ring
    have hR : (∫ s in (0 : ℝ)..x, ∫ xi in s..x, g_sw xi s) =
        ∫ s in (0 : ℝ)..x, (∫ xi in s..x, Lv (x, xi) * Ku (xi, s)) * uHat s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx.1] at hs; rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun xi hξ ↦ ?_
      rw [uIcc_of_le hs.2] at hξ
      have h1 : (x, xi) ∈ kernelTriangle := ⟨hs.1.trans hξ.1, hξ.2, hx.2⟩
      have h2 : (xi, s) ∈ kernelTriangle := ⟨hs.1, hξ.1, hξ.2.trans hx.2⟩
      simp only [g_sw, Ψ, Function.comp_apply, clampTri_of_mem h1, clampTri_of_mem h2]
    rw [hL, hswap, hR]
  have hcombine : (∫ xi in (0 : ℝ)..x, Ku (x, xi) * uHat xi) +
      ∫ s in (0 : ℝ)..x, (∫ xi in s..x, Lv (x, xi) * Ku (xi, s)) * uHat s =
      ∫ s in (0 : ℝ)..x, Lu (x, s) * uHat s := by
    have hint_c : Continuous fun s ↦ ∫ xi in s..x, Ψ s xi := by
      rw [show (fun s ↦ ∫ xi in s..x, Ψ s xi) =
          fun s ↦ (∫ xi in (0 : ℝ)..x, Ψ s xi) - ∫ xi in (0 : ℝ)..s, Ψ s xi by
        ext s
        have hΨs : Continuous fun xi ↦ Ψ s xi := hΨ.comp (continuous_const.prodMk continuous_id)
        rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := s) (c := x)
          (hΨs.intervalIntegrable _ _) (hΨs.intervalIntegrable _ _), add_sub_cancel_left]]
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ
        continuous_const).sub
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ continuous_id)
    have hhi1 : IntervalIntegrable (fun s ↦ Ku (x, s) * uHat s) volume 0 x :=
      (((hKu_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 x) ↦ ⟨hs.1, hs.2, hx.2⟩).mul
        (hu.mono (Icc_subset_Icc_right hx.2))).mono (uIcc_of_le hx.1).subset).intervalIntegrable
    have hhi2 : IntervalIntegrable (fun s ↦ (∫ xi in s..x, Lv (x, xi) * Ku (xi, s)) * uHat s)
        volume 0 x :=
      (((hint_c.continuousOn.congr fun s hs ↦ intervalIntegral.integral_congr fun xi hξ ↦ by
        rw [uIcc_of_le hs.2] at hξ
        have h1 : (x, xi) ∈ kernelTriangle := ⟨hs.1.trans hξ.1, hξ.2, hx.2⟩
        have h2 : (xi, s) ∈ kernelTriangle := ⟨hs.1, hξ.1, hξ.2.trans hx.2⟩
        simp [Ψ, clampTri_of_mem h1, clampTri_of_mem h2]).mul
        (hu.mono (Icc_subset_Icc_right hx.2))).mono (uIcc_of_le hx.1).subset).intervalIntegrable
    rw [← intervalIntegral.integral_add hhi1 hhi2]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      simp only [Lu, Ku, Lv, inverseKernelLu_apply, add_mul]
  rw [backsteppingTInv_def]
  change z x + (∫ xi in (0 : ℝ)..x, Lu (x, xi) * uHat xi) +
    ∫ xi in (0 : ℝ)..x, Lv (x, xi) * z xi = vHat x
  rw [hrep_Lv, hint_split, hint_double]; dsimp only [h]; linarith [hcombine]

end InverseTransformation


end

end

end Papers.arxiv_2505_07353
