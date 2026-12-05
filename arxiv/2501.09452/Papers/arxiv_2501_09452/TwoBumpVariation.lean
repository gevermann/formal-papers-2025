/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. A. Otero, P. M. Suarez, C. Tasis, "Mid-term bio-economic optimization of
   multi-species fisheries", arXiv:2501.09452, https://arxiv.org/abs/2501.09452v1, DOI:
   https://doi.org/10.1016/j.apm.2018.09.032. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2501_09452.TwoBumpSensitivity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Two-Bump Carathéodory Variation and Terminal-State Shooting

Constructs the nonlinear two-parameter tent-control Carathéodory variation `X s₁ s₂`, proves
its first-order `o(|s₁| + |s₂|)` sensitivity expansion, uses the intermediate value theorem to
match fixed terminal state `x(T) = xT`, and derives the pointwise comparison
`coordinationFun t₁ ≤ coordinationFun t₂` for local maximizers on a uniform radius `r_loc > 0`.

## Main declarations

- `Papers.arxiv_2501_09452.exists_two_bump_caratheodory_expansion`: existence, Lipschitz
  stability, piecewise-`C¹` regularity, and `o(|s₁| + |s₂|)` expansion of the two-bump ODE family.
- `Papers.arxiv_2501_09452.two_bump_limit_ineq`: passage to the first-variation limit under
  dominated convergence.
- `Papers.arxiv_2501_09452.coord_le_of_two_bump`: pointwise coordination comparison
  `Φ t₁ ≤ Φ t₂` for `u_star t₁ < hMax` and `hMin < u_star t₂` under local optimality within
  radius `r_loc > 0`.

## Source correspondence

- `20180904-AMM-pesca.tex` (`arXiv:2501.09452`), Section 3.2:
  elementary nonlinear two-bump variational argument proving Theorem 1 (`\label{T1}`–`\label{T3}`).
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set Filter
open scoped Topology

section TwoBumpVariation

/-- Existence, Lipschitz stability, piecewise-`C¹` regularity, and `o(|s₁| + |s₂|)` first-order
sensitivity expansion of the two-bump Carathéodory ODE perturbation around `(x_star, u_star)`. -/
theorem exists_two_bump_caratheodory_expansion {T hMin hMax x₀ r_x L : ℝ} (hT : 0 < T)
    (hr_pos : 0 < r_x) (hL_nn : 0 ≤ L) {U_x : Set ℝ} {drift df_x_fun : ℝ → ℝ → ℝ}
    {x_star u_star : ℝ → ℝ} {F_u F_ode : Finset ℝ}
    (hTube_sub : ∀ t ∈ Icc 0 T, Icc (x_star t - r_x) (x_star t + r_x) ⊆ U_x)
    (hdrift_cont : ContinuousOn (fun q : ℝ × ℝ ↦ drift q.1 q.2) (Icc 0 T ×ˢ U_x))
    (hdrift_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, HasDerivAt (drift t) (df_x_fun t y) y)
    (hdf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ df_x_fun q.1 q.2) (Icc 0 T ×ˢ U_x))
    (hL_bnd : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (x_star t - r_x) (x_star t + r_x), |df_x_fun t y| ≤ L)
    (hx_pw : TauCeti.IsPiecewiseC1On x_star 0 T) (hx0 : x_star 0 = x₀)
    (hx_mem : ∀ t ∈ Icc 0 T, x_star t ∈ U_x)
    (hu_mem : ∀ t ∈ Icc 0 T, u_star t ∈ Icc hMin hMax)
    (hu_cont : ContinuousOn u_star (Icc 0 T \ (F_u : Set ℝ)))
    (hode_star : ∀ t ∈ Ioo 0 T \ (F_ode : Set ℝ),
      HasDerivAt x_star (drift t (x_star t) - u_star t) t)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁_cont : Continuous ψ₁) (hψ₂_cont : Continuous ψ₂)
    (hψ₁_bnd : ∀ t, 0 ≤ ψ₁ t ∧ ψ₁ t ≤ 1) (hψ₂_bnd : ∀ t, 0 ≤ ψ₂ t ∧ ψ₂ t ≤ 1) :
    let df_x : ℝ → ℝ := fun z ↦ df_x_fun z (x_star z)
    let μ : ℝ → ℝ := fun t ↦ Real.exp (∫ z in (0 : ℝ)..t, df_x z)
    let y₁ : ℝ → ℝ := fun t ↦ -μ t * ∫ s in (0 : ℝ)..t, (μ s)⁻¹ * ψ₁ s
    let y₂ : ℝ → ℝ := fun t ↦ μ t * ∫ s in (0 : ℝ)..t, (μ s)⁻¹ * ψ₂ s
    ∃ X : ℝ → ℝ → ℝ → ℝ,
      (∀ s₁ s₂, ContinuousOn (X s₁ s₂) (Icc 0 T)) ∧ (∀ s₁ s₂, X s₁ s₂ 0 = x₀) ∧
      (∀ s₁ s₂ s₁' s₂' : ℝ, ∀ t ∈ Icc 0 T,
        |X s₁ s₂ t - X s₁' s₂' t| ≤ (|s₁ - s₁'| + |s₂ - s₂'|) * T * Real.exp (L * T)) ∧
      (∀ s₁ s₂ : ℝ, ∀ t ∈ Icc 0 T,
        |X s₁ s₂ t - x_star t| ≤ (|s₁| + |s₂|) * T * Real.exp (L * T)) ∧
      (∀ s₁ s₂ : ℝ, (∀ t ∈ Icc 0 T, X s₁ s₂ t ∈ Icc (x_star t - r_x) (x_star t + r_x)) →
        TauCeti.IsPiecewiseC1On (X s₁ s₂) 0 T ∧
          ∀ t ∈ Ioo 0 T \ ((F_u ∪ F_ode : Finset ℝ) : Set ℝ),
            HasDerivAt (X s₁ s₂) (drift t (X s₁ s₂ t) -
              (u_star t + s₁ * ψ₁ t - s₂ * ψ₂ t)) t) ∧
      (∀ η > 0, ∃ σ > 0, ∀ s₁ s₂ : ℝ, |s₁| + |s₂| < σ → ∀ t ∈ Icc 0 T,
        |X s₁ s₂ t - x_star t - s₁ * y₁ t - s₂ * y₂ t| ≤ η * (|s₁| + |s₂|)) := by
  intro df_x μ y₁ y₂
  have hx_cont : ContinuousOn x_star (Icc 0 T) := uIcc_of_le hT.le ▸ hx_pw.continuousOn
  let Tube : Set (ℝ × ℝ) :=
    (fun q : ℝ × ℝ ↦ (q.1, x_star q.1 + q.2)) '' (Icc 0 T ×ˢ Icc (-r_x) r_x)
  have hTube_comp : IsCompact Tube := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (continuousOn_fst.prodMk ((hx_cont.comp continuousOn_fst
      fun (q : ℝ × ℝ) (hq : q ∈ Icc 0 T ×ˢ Icc (-r_x) r_x) ↦ hq.1).add continuousOn_snd))
  have hTube_mem : ∀ t ∈ Icc 0 T,
      ∀ y ∈ Icc (x_star t - r_x) (x_star t + r_x), (t, y) ∈ Tube :=
    fun t ht y hy ↦ ⟨(t, y - x_star t), ⟨ht, by linarith [hy.1], by linarith [hy.2]⟩, by simp⟩
  have hdf_uc := hTube_comp.uniformContinuousOn_of_continuous (hdf_cont.mono <| by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact ⟨ht, hTube_sub t ht ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩)
  have hdf_x_cont : ContinuousOn df_x (Icc 0 T) :=
    hdf_cont.comp (continuousOn_id.prodMk hx_cont) fun t ht ↦ ⟨ht, hx_mem t ht⟩
  let drift_ext : ℝ → ℝ → ℝ := fun t y ↦ drift t (clampTube x_star r_x t y)
  let u_fam : ℝ → ℝ → ℝ → ℝ := fun s₁ s₂ t ↦ u_star t + s₁ * ψ₁ t - s₂ * ψ₂ t
  let f_fam : ℝ → ℝ → ℝ → ℝ → ℝ := fun s₁ s₂ t y ↦ drift_ext t y - u_fam s₁ s₂ t
  have hdrift_ext_lip : ∀ t ∈ Icc 0 T, ∀ z₁ z₂ : ℝ,
      |drift_ext t z₁ - drift_ext t z₂| ≤ L * |z₁ - z₂| := fun t ht z₁ z₂ ↦ by
    have hlip :=
      (convex_Icc (x_star t - r_x)
        (x_star t + r_x)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (hdrift_deriv t ht y (hTube_sub t ht hy)).hasDerivWithinAt)
      (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hL_bnd t ht y hy)
      (clampTube_mem hr_pos.le t z₂) (clampTube_mem hr_pos.le t z₁)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (clampTube_lipschitz x_star r_x t z₁ z₂) hL_nn)
  have hdrift_ext_cont : ContinuousOn (fun q : ℝ × ℝ ↦ drift_ext q.1 q.2) (Icc 0 T ×ˢ univ) :=
    hdrift_cont.comp (continuousOn_fst.prodMk (clampTube_continuous x_star r_x T hx_cont))
      fun q hq ↦ ⟨hq.1, hTube_sub q.1 hq.1 (clampTube_mem hr_pos.le q.1 q.2)⟩
  have hdrift_y : ∀ y : ℝ, ContinuousOn (fun t ↦ drift_ext t y) (Icc 0 T) := fun y ↦
    hdrift_ext_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
  have hu_fam_cont : ∀ s₁ s₂ : ℝ, ContinuousOn (u_fam s₁ s₂) (Icc 0 T \ (F_u : Set ℝ)) :=
    fun s₁ s₂ ↦ (hu_cont.add (continuousOn_const.mul hψ₁_cont.continuousOn)).sub
      (continuousOn_const.mul hψ₂_cont.continuousOn)
  let B₀ := max |hMin| |hMax|
  have hB₀ : ∀ t ∈ Icc 0 T, |u_star t| ≤ B₀ := fun t ht ↦ abs_le.mpr
    ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans (hu_mem t ht).1,
      (hu_mem t ht).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hf_car : ∀ s₁ s₂ : ℝ,
      ODE.IsCaratheodoryLipschitzOn (f_fam s₁ s₂) 0 T (fun _ ↦ L) := by
    intro s₁ s₂; rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨hT.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hL_nn, fun y ↦ ((hdrift_y y).aestronglyMeasurable
        measurableSet_Icc).sub (aemeasurable_of_continuousOn_sdiff_finset
          ((hu_fam_cont s₁ s₂).mono
            (sdiff_subset_sdiff_left Ioo_subset_Icc_self))).aestronglyMeasurable,
      (hdrift_y 0).integrableOn_Icc.sub (integrableOn_of_continuousOn_sdiff_bounded
        ((hu_fam_cont s₁ s₂).mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self))
        (M := B₀ + |s₁| + |s₂|) fun t ht ↦ by
          have h1 := abs_mul_le_of_unit s₁ hψ₁_bnd t; have h2 := abs_mul_le_of_unit s₂ hψ₂_bnd t
          have hu_b := hB₀ t (Ioo_subset_Icc_self ht.1)
          exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))),
      (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht z₁ z₂ ↦ by
        dsimp only [f_fam]; rw [sub_sub_sub_cancel_right, Real.norm_eq_abs, Real.norm_eq_abs]
        exact hdrift_ext_lip t ht z₁ z₂)⟩
  have hx_star_int_eq : ∀ t ∈ Icc 0 T,
      x_star t = x₀ + ∫ s in (0 : ℝ)..t, f_fam 0 0 s (x_star s) := by
    obtain ⟨F₀, _⟩ := hx_pw.exists_finset_differentiableAt; intro t ht
    have hdrv : ∀ s ∈ Ioo (min 0 t) (max 0 t) \ ((F_ode ∪ F₀ : Finset ℝ) : Set ℝ),
        HasDerivAt x_star (f_fam 0 0 s (x_star s)) s := fun s hs ↦ by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      have hc := clampTube_eq_self (x_star := x_star) (r_x := r_x) (t := s)
        (y := x_star s) ⟨by linarith [hr_pos], by linarith [hr_pos]⟩
      simpa only [f_fam, drift_ext, u_fam, hc, zero_mul, add_zero, sub_zero] using hode_star s
        ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩,
          fun h ↦ hs.2 (Finset.mem_coe.mpr (Finset.mem_union_left F₀ h))⟩
    have hii : IntervalIntegrable (fun s ↦ f_fam 0 0 s (x_star s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((hf_car 0 0).integrableOn_comp hx_cont).mono_set (Icc_subset_Icc_right ht.2))
    linarith [hx0, intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
      (uIcc_of_le ht.1 ▸ hx_cont.mono (Icc_subset_Icc_right ht.2)) hdrv hii]
  let X : ℝ → ℝ → ℝ → ℝ := fun s₁ s₂ ↦ (hf_car s₁ s₂).forwardSol x₀
  have hX_cont : ∀ s₁ s₂, ContinuousOn (X s₁ s₂) (Icc 0 T) :=
    fun s₁ s₂ ↦ (hf_car s₁ s₂).continuousOn_forwardSol x₀
  have hX_init : ∀ s₁ s₂, X s₁ s₂ 0 = x₀ :=
    fun s₁ s₂ ↦ (hf_car s₁ s₂).forwardSol_initial x₀
  have hX_int : ∀ s₁ s₂, ∀ t ∈ Icc 0 T,
      X s₁ s₂ t = x₀ + ∫ s in (0 : ℝ)..t, f_fam s₁ s₂ s (X s₁ s₂ s) :=
    fun s₁ s₂ ↦ (hf_car s₁ s₂).forwardSol_eq_add_intervalIntegral x₀
  have hX_lip : ∀ s₁ s₂ s₁' s₂' : ℝ, ∀ t ∈ Icc 0 T,
      |X s₁ s₂ t - X s₁' s₂' t| ≤ (|s₁ - s₁'| + |s₂ - s₂'|) * T * Real.exp (L * T) := by
    intro s₁ s₂ s₁' s₂' t ht
    have hpert := ODE.norm_sub_le_of_eq_add_intervalIntegral (hf_car s₁ s₂)
      (hX_cont s₁ s₂) (hX_cont s₁' s₂') ((hf_car s₁' s₂').integrableOn_comp (hX_cont s₁' s₂'))
      (fun r hr ↦ by rw [hX_init]; exact hX_int s₁ s₂ r hr)
      (fun r hr ↦ by rw [hX_init]; exact hX_int s₁' s₂' r hr) t ht
    rw [hX_init, hX_init, sub_self, norm_zero, zero_add, Real.norm_eq_abs] at hpert
    have hf_ii : IntervalIntegrable
        (fun s ↦ ‖f_fam s₁ s₂ s (X s₁' s₂' s) - f_fam s₁' s₂' s (X s₁' s₂' s)‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((((hf_car s₁ s₂).integrableOn_comp (hX_cont s₁' s₂')).sub
          ((hf_car s₁' s₂').integrableOn_comp (hX_cont s₁' s₂'))).mono_set
            (Icc_subset_Icc_right ht.2)).norm)
    have hint_diff : (∫ s in (0 : ℝ)..t,
        ‖f_fam s₁ s₂ s (X s₁' s₂' s) - f_fam s₁' s₂' s (X s₁' s₂' s)‖) ≤
        (|s₁ - s₁'| + |s₂ - s₂'|) * T :=
      (intervalIntegral.integral_mono_on ht.1 hf_ii intervalIntegrable_const fun s _ ↦ by
        dsimp only [f_fam, u_fam]
        rw [show drift_ext s (X s₁' s₂' s) - (u_star s + s₁ * ψ₁ s - s₂ * ψ₂ s) -
            (drift_ext s (X s₁' s₂' s) - (u_star s + s₁' * ψ₁ s - s₂' * ψ₂ s)) =
            -(s₁ - s₁') * ψ₁ s + (s₂ - s₂') * ψ₂ s by ring, Real.norm_eq_abs]
        have h1 := abs_mul_le_of_unit (-(s₁ - s₁')) hψ₁_bnd s; rw [abs_neg] at h1
        exact (abs_add_le _ _).trans (add_le_add h1
          (abs_mul_le_of_unit (s₂ - s₂') hψ₂_bnd s))).trans
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            nlinarith [ht.2, abs_nonneg (s₁ - s₁'), abs_nonneg (s₂ - s₂')])
    have hexp_le : Real.exp (∫ _ in (0 : ℝ)..t, L) ≤ Real.exp (L * T) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Real.exp_le_exp]
      nlinarith [ht.2, hL_nn]
    exact hpert.trans ((mul_le_mul hint_diff hexp_le (Real.exp_pos _).le
      (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hT.le)).trans_eq (by ring))
  have hX00_eq : ∀ t ∈ Icc 0 T, X 0 0 t = x_star t := fun t ht ↦
    ((hf_car 0 0).eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont hx_star_int_eq ht).symm
  have hX_sub_star : ∀ s₁ s₂ : ℝ, ∀ t ∈ Icc 0 T,
      |X s₁ s₂ t - x_star t| ≤ (|s₁| + |s₂|) * T * Real.exp (L * T) :=
    fun s₁ s₂ t ht ↦ by rw [← hX00_eq t ht]; simpa only [sub_zero] using hX_lip s₁ s₂ 0 0 t ht
  have hX_reg : ∀ s₁ s₂ : ℝ,
      (∀ t ∈ Icc 0 T, X s₁ s₂ t ∈ Icc (x_star t - r_x) (x_star t + r_x)) →
      TauCeti.IsPiecewiseC1On (X s₁ s₂) 0 T ∧
        ∀ t ∈ Ioo 0 T \ ((F_u ∪ F_ode : Finset ℝ) : Set ℝ),
          HasDerivAt (X s₁ s₂) (drift t (X s₁ s₂ t) - u_fam s₁ s₂ t) t := fun s₁ s₂ hin ↦ by
    let h_diff : ℝ → ℝ :=
      fun s ↦ drift s (X s₁ s₂ s) - drift s (x_star s) - s₁ * ψ₁ s + s₂ * ψ₂ s
    have hh_cont : ContinuousOn h_diff (Icc 0 T) :=
      (((hdrift_cont.comp (continuousOn_id.prodMk (hX_cont s₁ s₂))
          fun s hs ↦ ⟨hs, hTube_sub s hs (hin s hs)⟩).sub
        (hdrift_cont.comp (continuousOn_id.prodMk hx_cont)
          fun s hs ↦ ⟨hs, hx_mem s hs⟩)).sub
        (continuousOn_const.mul hψ₁_cont.continuousOn)).add
        (continuousOn_const.mul hψ₂_cont.continuousOn)
    have hdiff_eq : ∀ t ∈ Icc 0 T, X s₁ s₂ t - x_star t = ∫ s in (0 : ℝ)..t, h_diff s := by
      intro t ht
      have h1_i : IntervalIntegrable (fun s ↦ f_fam s₁ s₂ s (X s₁ s₂ s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hf_car s₁ s₂).integrableOn_comp (hX_cont s₁ s₂)).mono_set (Icc_subset_Icc_right ht.2))
      have h2_i : IntervalIntegrable (fun s ↦ f_fam 0 0 s (x_star s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hf_car 0 0).integrableOn_comp hx_cont).mono_set (Icc_subset_Icc_right ht.2))
      rw [hX_int s₁ s₂ t ht, hx_star_int_eq t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub h1_i h2_i]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := (uIcc_of_le ht.1 ▸ hs) |> Icc_subset_Icc_right ht.2
      have hcX := clampTube_eq_self (hin s hsT)
      have hcS := clampTube_eq_self (x_star := x_star) (r_x := r_x) (t := s)
        (y := x_star s) ⟨by linarith [hr_pos], by linarith [hr_pos]⟩
      dsimp only [f_fam, drift_ext, u_fam, h_diff]; rw [hcX, hcS]; ring
    refine ⟨isPiecewiseC1On_of_diff_integral hT.le hx_pw hh_cont hdiff_eq, fun t ht ↦ ?_⟩
    have hd_H := hasDerivAt_integral_Ioo hT.le
      (uIcc_of_le hT.le ▸ hh_cont).intervalIntegrable (F := ∅)
      (hh_cont.mono (sdiff_subset.trans Ioo_subset_Icc_self)) ⟨ht.1, by simp⟩
    have hd_sum := (hode_star t ⟨ht.1,
      fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F_u h))⟩).fun_add hd_H
    have heq_ev : (fun u ↦ x_star u + ∫ s in (0 : ℝ)..u, h_diff s) =ᶠ[𝓝 t] X s₁ s₂ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht.1] with u hu
      linarith [hdiff_eq u (Ioo_subset_Icc_self hu)]
    refine (hd_sum.congr_of_eventuallyEq heq_ev.symm).congr_deriv ?_
    dsimp only [h_diff, u_fam]; ring
  obtain ⟨hy₁_cont, hy₁_int⟩ := linearSensitivity_integral_eq hT.le (c := -1) hdf_x_cont hψ₁_cont
  obtain ⟨hy₂_cont, hy₂_int⟩ := linearSensitivity_integral_eq hT.le (c := 1) hdf_x_cont hψ₂_cont
  rw [show (fun t ↦ -1 * μ t * ∫ s in (0 : ℝ)..t, (μ s)⁻¹ * ψ₁ s) = y₁ from by
    ext t; dsimp only [y₁]; ring] at hy₁_cont hy₁_int
  rw [show (fun t ↦ 1 * μ t * ∫ s in (0 : ℝ)..t, (μ s)⁻¹ * ψ₂ s) = y₂ from by
    ext t; dsimp only [y₂]; ring] at hy₂_cont hy₂_int
  let K_exp := T * Real.exp (L * T)
  have hK_exp : 0 < K_exp := mul_pos hT (Real.exp_pos _)
  refine ⟨X, hX_cont, hX_init, hX_lip, hX_sub_star, hX_reg, fun η hη ↦ ?_⟩
  let η' := η / (T * K_exp * Real.exp (L * T))
  have hη' : 0 < η' := div_pos hη (mul_pos (mul_pos hT hK_exp) (Real.exp_pos _))
  obtain ⟨ρ, hρ, hρ_uc⟩ := Metric.uniformContinuousOn_iff.mp hdf_uc η' hη'
  refine ⟨min r_x (ρ / 2) / K_exp, div_pos (lt_min hr_pos (half_pos hρ)) hK_exp,
    fun s₁ s₂ hs_lt t ht ↦ ?_⟩
  have hrad : (|s₁| + |s₂|) * T * Real.exp (L * T) ≤ min r_x (ρ / 2) := by
    simpa only [K_exp, mul_assoc] using ((lt_div_iff₀ hK_exp).mp hs_lt).le
  have hX_in_tube : ∀ s ∈ Icc 0 T,
      X s₁ s₂ s ∈ Icc (x_star s - r_x) (x_star s + r_x) := fun s hs ↦ by
    have hb := (hX_sub_star s₁ s₂ s hs).trans (hrad.trans (min_le_left _ _))
    exact ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp hb).2]⟩
  let rem : ℝ → ℝ := fun r ↦ X s₁ s₂ r - x_star r - s₁ * y₁ r - s₂ * y₂ r
  have hrem_cont : ContinuousOn (fun r ↦ |rem r|) (Icc 0 t) :=
    ((((hX_cont s₁ s₂).sub hx_cont).sub (continuousOn_const.mul hy₁_cont)).sub
      (continuousOn_const.mul hy₂_cont)).abs.mono (Icc_subset_Icc_right ht.2)
  have hrem_gron : ∀ r ∈ Icc 0 t,
      |rem r| ≤ η' * K_exp * (|s₁| + |s₂|) * T + ∫ s in (0 : ℝ)..r, L * |rem s| := by
    intro r hr; have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have h1_i : IntervalIntegrable (fun s ↦ f_fam s₁ s₂ s (X s₁ s₂ s)) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((hf_car s₁ s₂).integrableOn_comp (hX_cont s₁ s₂)).mono_set (Icc_subset_Icc_right hrT.2))
    have h2_i : IntervalIntegrable (fun s ↦ f_fam 0 0 s (x_star s)) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((hf_car 0 0).integrableOn_comp hx_cont).mono_set (Icc_subset_Icc_right hrT.2))
    have hy1_i : IntervalIntegrable (fun s ↦ s₁ * (df_x s * y₁ s + -1 * ψ₁ s)) volume 0 r :=
      (uIcc_of_le hr.1 ▸ (((hdf_x_cont.mul hy₁_cont).add
        (continuousOn_const.mul hψ₁_cont.continuousOn)).const_mul s₁).mono
          (Icc_subset_Icc_right hrT.2)).intervalIntegrable
    have hy2_i : IntervalIntegrable (fun s ↦ s₂ * (df_x s * y₂ s + 1 * ψ₂ s)) volume 0 r :=
      (uIcc_of_le hr.1 ▸ (((hdf_x_cont.mul hy₂_cont).add
        (continuousOn_const.mul hψ₂_cont.continuousOn)).const_mul s₂).mono
          (Icc_subset_Icc_right hrT.2)).intervalIntegrable
    have hrem_eq : rem r = ∫ s in (0 : ℝ)..r,
        (drift_ext s (X s₁ s₂ s) - drift_ext s (x_star s) -
          df_x s * (s₁ * y₁ s + s₂ * y₂ s)) := by
      have hy1_s : s₁ * y₁ r = ∫ s in (0 : ℝ)..r, s₁ * (df_x s * y₁ s + -1 * ψ₁ s) := by
        rw [hy₁_int r hrT, ← intervalIntegral.integral_const_mul]
      have hy2_s : s₂ * y₂ r = ∫ s in (0 : ℝ)..r, s₂ * (df_x s * y₂ s + 1 * ψ₂ s) := by
        rw [hy₂_int r hrT, ← intervalIntegral.integral_const_mul]
      dsimp only [rem]
      rw [hX_int s₁ s₂ r hrT, hx_star_int_eq r hrT, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub h1_i h2_i, hy1_s, hy2_s,
        ← intervalIntegral.integral_sub (h1_i.sub h2_i) hy1_i,
        ← intervalIntegral.integral_sub ((h1_i.sub h2_i).sub hy1_i) hy2_i]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; dsimp only [f_fam, u_fam]; ring
    have hpt : ∀ s ∈ Icc 0 r, |drift_ext s (X s₁ s₂ s) - drift_ext s (x_star s) -
        df_x s * (s₁ * y₁ s + s₂ * y₂ s)| ≤ η' * K_exp * (|s₁| + |s₂|) + L * |rem s| := by
      intro s hs; have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hrT.2⟩
      have hcX := clampTube_eq_self (hX_in_tube s hsT)
      have hcS := clampTube_eq_self (x_star := x_star) (r_x := r_x) (t := s)
        (y := x_star s) ⟨by linarith [hr_pos], by linarith [hr_pos]⟩
      dsimp only [drift_ext]; rw [hcX, hcS]
      rw [show drift s (X s₁ s₂ s) - drift s (x_star s) - df_x s * (s₁ * y₁ s + s₂ * y₂ s) =
        (drift s (X s₁ s₂ s) - drift s (x_star s) - (X s₁ s₂ s - x_star s) * df_x s) +
          df_x s * rem s by dsimp only [rem]; ring]
      have hseg_tube : uIcc (x_star s) (X s₁ s₂ s) ⊆ Icc (x_star s - r_x) (x_star s + r_x) :=
        uIcc_subset_Icc ⟨by linarith [hr_pos], by linarith [hr_pos]⟩ (hX_in_tube s hsT)
      have hdist_ρ : |X s₁ s₂ s - x_star s| < ρ :=
        (hX_sub_star s₁ s₂ s hsT).trans_lt ((hrad.trans (min_le_right _ _)).trans_lt (by linarith))
      have hmvt := (convex_uIcc (x_star s) (X s₁ s₂ s)).norm_image_sub_le_of_norm_hasDerivWithin_le'
        (f := drift s) (f' := df_x_fun s) (φ := df_x s) (C := η')
        (fun y hy ↦ (hdrift_deriv s hsT y (hTube_sub s hsT (hseg_tube hy))).hasDerivWithinAt)
        (fun y hy ↦ by
          have hy_dist : dist (s, y) (s, x_star s) < ρ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
            exact (abs_sub_le_of_mem_uIcc hy).trans_lt hdist_ρ
          have huc := hρ_uc (s, y) (hTube_mem s hsT y (hseg_tube hy)) (s, x_star s)
            (hTube_mem s hsT (x_star s) ⟨by linarith [hr_pos], by linarith [hr_pos]⟩) hy_dist
          rw [Real.dist_eq] at huc
          simpa only [Real.norm_eq_abs, df_x, abs_sub_comm] using huc.le)
        left_mem_uIcc right_mem_uIcc
      simp only [smul_eq_mul, Real.norm_eq_abs] at hmvt
      have h1 : |drift s (X s₁ s₂ s) - drift s (x_star s) -
          (X s₁ s₂ s - x_star s) * df_x s| ≤ η' * K_exp * (|s₁| + |s₂|) :=
        hmvt.trans ((mul_le_mul_of_nonneg_left (hX_sub_star s₁ s₂ s hsT) hη'.le).trans_eq
          (by dsimp only [K_exp]; ring))
      have h2 : |df_x s * rem s| ≤ L * |rem s| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right
          (hL_bnd s hsT (x_star s) ⟨by linarith [hr_pos], by linarith [hr_pos]⟩) (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hint_lhs : IntervalIntegrable (fun s ↦ |drift_ext s (X s₁ s₂ s) -
        drift_ext s (x_star s) - df_x s * (s₁ * y₁ s + s₂ * y₂ s)|) volume 0 r :=
      (uIcc_of_le hr.1 ▸ (((hdrift_ext_cont.comp (continuousOn_id.prodMk (hX_cont s₁ s₂))
          fun s hs ↦ ⟨hs, trivial⟩).sub (hdrift_ext_cont.comp (continuousOn_id.prodMk hx_cont)
            fun s hs ↦ ⟨hs, trivial⟩)).sub (hdf_x_cont.mul ((continuousOn_const.mul hy₁_cont).add
              (continuousOn_const.mul hy₂_cont)))).abs.mono
        (Icc_subset_Icc_right hrT.2)).intervalIntegrable
    have hint_rhs : IntervalIntegrable (fun s ↦ η' * K_exp * (|s₁| + |s₂|) + L * |rem s|)
        volume 0 r := intervalIntegrable_const.add ((uIcc_of_le hr.1 ▸ hrem_cont.mono
      (Icc_subset_Icc_right hr.2)).intervalIntegrable.const_mul L)
    calc |rem r|
      _ ≤ ∫ s in (0 : ℝ)..r, |drift_ext s (X s₁ s₂ s) - drift_ext s (x_star s) -
            df_x s * (s₁ * y₁ s + s₂ * y₂ s)| :=
          hrem_eq ▸ intervalIntegral.abs_integral_le_integral_abs hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, (η' * K_exp * (|s₁| + |s₂|) + L * |rem s|) :=
          intervalIntegral.integral_mono_on hr.1 hint_lhs hint_rhs hpt
      _ = (∫ _ in (0 : ℝ)..r, η' * K_exp * (|s₁| + |s₂|)) + ∫ s in (0 : ℝ)..r, L * |rem s| :=
          intervalIntegral.integral_add intervalIntegrable_const ((uIcc_of_le hr.1 ▸
            hrem_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable.const_mul L)
      _ ≤ η' * K_exp * (|s₁| + |s₂|) * T + ∫ s in (0 : ℝ)..r, L * |rem s| := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          linarith [mul_le_mul_of_nonneg_right hrT.2
            (by positivity : 0 ≤ η' * K_exp * (|s₁| + |s₂|))]
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hrem_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hL_nn)
    hrem_gron t ⟨ht.1, le_rfl⟩
  have hexp_le : Real.exp (∫ _ in (0 : ℝ)..t, L) ≤ Real.exp (L * T) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Real.exp_le_exp]
    nlinarith [ht.2, hL_nn]
  have hnn : 0 ≤ η' * K_exp * (|s₁| + |s₂|) * T :=
    mul_nonneg (mul_nonneg (mul_nonneg hη'.le hK_exp.le) (by positivity)) hT.le
  calc |rem t|
    _ ≤ η' * K_exp * (|s₁| + |s₂|) * T * Real.exp (L * T) :=
        hgron.trans (mul_le_mul_of_nonneg_left hexp_le hnn)
    _ = η * (|s₁| + |s₂|) := by dsimp only [η', K_exp]; field_simp [hT.ne', (Real.exp_pos _).ne']

/-- Passage to the first-variation integral inequality along the two-bump shooting sequence. -/
theorem two_bump_limit_ineq {T hMin hMax r_x M_F K_exp r M : ℝ} (hT : 0 < T) (hr_pos : 0 < r_x)
    (hM_F : 0 ≤ M_F) (hM : 0 ≤ M) (hK : 0 < K_exp) {U_x : Set ℝ}
    {F_i dF_x_fun dF_u_fun : ℝ → ℝ → ℝ → ℝ} {x_star u_star : ℝ → ℝ} {F_u : Finset ℝ}
    (hTube_sub : ∀ t ∈ Icc 0 T, Icc (x_star t - r_x) (x_star t + r_x) ⊆ U_x)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F_i p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hFx_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun z ↦ F_i t z v) (dF_x_fun t y v) y)
    (hFu_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun w ↦ F_i t y w) (dF_u_fun t y v) v)
    (hdFx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_x_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hdFu_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_u_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hM_Fx : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (x_star t - r_x) (x_star t + r_x), ∀ v ∈ Icc hMin hMax,
      |dF_x_fun t y v| ≤ M_F)
    (hM_Fu : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (x_star t - r_x) (x_star t + r_x), ∀ v ∈ Icc hMin hMax,
      |dF_u_fun t y v| ≤ M_F)
    (hx_pw : TauCeti.IsPiecewiseC1On x_star 0 T)
    (hx_mem : ∀ t ∈ Icc 0 T, x_star t ∈ U_x) (hu_mem : ∀ t ∈ Icc 0 T, u_star t ∈ Icc hMin hMax)
    (hu_cont : ContinuousOn u_star (Icc 0 T \ (F_u : Set ℝ)))
    {X : ℝ → ℝ → ℝ → ℝ} {ψ₁ ψ₂ y₁ y₂ : ℝ → ℝ} (hψ₁_cont : Continuous ψ₁)
    (hψ₂_cont : Continuous ψ₂) (hψ₁_bnd : ∀ t, 0 ≤ ψ₁ t ∧ ψ₁ t ≤ 1)
    (hψ₂_bnd : ∀ t, 0 ≤ ψ₂ t ∧ ψ₂ t ≤ 1) {ε_seq s₂_seq : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε_seq n)
    (hε_tend : Tendsto ε_seq atTop (𝓝 0)) (hs₂_mem : ∀ n, s₂_seq n ∈ Icc 0 (M * ε_seq n))
    (hratio : Tendsto (fun n ↦ s₂_seq n / ε_seq n) atTop (𝓝 r))
    (hX_cont : ∀ s₁ s₂, ContinuousOn (X s₁ s₂) (Icc 0 T))
    (hX_sub : ∀ s₁ s₂ : ℝ, ∀ t ∈ Icc 0 T, |X s₁ s₂ t - x_star t| ≤ (|s₁| + |s₂|) * K_exp)
    (hx_tube : ∀ n, ∀ t ∈ Icc 0 T,
      X (ε_seq n) (s₂_seq n) t ∈ Icc (x_star t - r_x) (x_star t + r_x))
    (hu_mem_seq : ∀ n, ∀ t ∈ Icc 0 T,
      u_star t + ε_seq n * ψ₁ t - s₂_seq n * ψ₂ t ∈ Icc hMin hMax)
    (hrem_o : ∀ η > 0, ∃ σ > 0, ∀ s₁ s₂ : ℝ, |s₁| + |s₂| < σ → ∀ t ∈ Icc 0 T,
      |X s₁ s₂ t - x_star t - s₁ * y₁ t - s₂ * y₂ t| ≤ η * (|s₁| + |s₂|))
    (hJ_le : ∀ n, (∫ t in (0 : ℝ)..T, F_i t (X (ε_seq n) (s₂_seq n) t)
      (u_star t + ε_seq n * ψ₁ t - s₂_seq n * ψ₂ t)) ≤
      ∫ t in (0 : ℝ)..T, F_i t (x_star t) (u_star t)) :
    (∫ t in (0 : ℝ)..T, dF_x_fun t (x_star t) (u_star t) * (y₁ t + r * y₂ t) +
      dF_u_fun t (x_star t) (u_star t) * (ψ₁ t - r * ψ₂ t)) ≤ 0 := by
  let x_seq : ℕ → ℝ → ℝ := fun n ↦ X (ε_seq n) (s₂_seq n)
  let u_seq : ℕ → ℝ → ℝ := fun n t ↦ u_star t + ε_seq n * ψ₁ t - s₂_seq n * ψ₂ t
  let dF_x : ℝ → ℝ := fun t ↦ dF_x_fun t (x_star t) (u_star t)
  let dF_u : ℝ → ℝ := fun t ↦ dF_u_fun t (x_star t) (u_star t)
  let q_seq : ℕ → ℝ → ℝ := fun n t ↦
    (F_i t (x_seq n t) (u_seq n t) - F_i t (x_star t) (u_star t)) / ε_seq n
  let q_lim : ℝ → ℝ := fun t ↦ dF_x t * (y₁ t + r * y₂ t) + dF_u t * (ψ₁ t - r * ψ₂ t)
  have hx_cont : ContinuousOn x_star (Icc 0 T) := uIcc_of_le hT.le ▸ hx_pw.continuousOn
  have hx_in_tube : ∀ t ∈ Icc 0 T, x_star t ∈ Icc (x_star t - r_x) (x_star t + r_x) :=
    fun _ _ ↦ ⟨by linarith [hr_pos], by linarith [hr_pos]⟩
  have hdx_bnd : ∀ n, ∀ t ∈ Icc 0 T, |x_seq n t - x_star t| ≤ (1 + M) * K_exp * ε_seq n :=
    fun n t ht ↦ (hX_sub (ε_seq n) (s₂_seq n) t ht).trans (by
      rw [abs_of_pos (hε_pos n), abs_of_nonneg (hs₂_mem n).1]; nlinarith [(hs₂_mem n).2, hK.le])
  have hdu_bnd : ∀ n t, |u_seq n t - u_star t| ≤ (1 + M) * ε_seq n := fun n t ↦ by
    have h1 := abs_mul_le_of_unit (ε_seq n) hψ₁_bnd t
    have h2 := abs_mul_le_of_unit (s₂_seq n) hψ₂_bnd t
    rw [abs_of_pos (hε_pos n)] at h1; rw [abs_of_nonneg (hs₂_mem n).1] at h2
    dsimp only [u_seq]; rw [add_sub_assoc, add_sub_cancel_left]
    exact (abs_sub _ _).trans (by linarith [(hs₂_mem n).2])
  have hu_seq_c : ∀ n, ContinuousOn (u_seq n) (Icc 0 T \ (F_u : Set ℝ)) := fun n ↦
    (hu_cont.add (continuousOn_const.mul hψ₁_cont.continuousOn)).sub
      (continuousOn_const.mul hψ₂_cont.continuousOn)
  have hF_star := intervalIntegrable_box_comp hT.le hTube_sub hF_cont hx_cont hx_cont
    hx_in_tube hu_cont hu_mem
  have hF_n : ∀ n, ContinuousOn (fun t ↦ F_i t (x_seq n t) (u_seq n t))
      (Ioo 0 T \ (F_u : Set ℝ)) ∧
      IntervalIntegrable (fun t ↦ F_i t (x_seq n t) (u_seq n t)) volume 0 T := fun n ↦
    intervalIntegrable_box_comp hT.le hTube_sub hF_cont hx_cont (hX_cont _ _)
      (hx_tube n) (hu_seq_c n) (hu_mem_seq n)
  have hq_le : ∀ n, (∫ t in (0 : ℝ)..T, q_seq n t) ≤ 0 := fun n ↦ by
    dsimp only [q_seq]; rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub (hF_n n).2 hF_star.2]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hJ_le n)) (hε_pos n).le
  let C_q : ℝ := M_F * ((1 + M) * K_exp + (1 + M))
  have hq_bnd : ∀ n, ∀ t ∈ Icc 0 T, |q_seq n t| ≤ C_q := fun n t ht ↦ by
    have hε := hε_pos n
    have h1 := (convex_Icc (x_star t - r_x)
        (x_star t + r_x)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y ↦ F_i t y (u_seq n t)) (f' := fun y ↦ dF_x_fun t y (u_seq n t)) (C := M_F)
      (fun y hy ↦ (hFx_deriv t ht y (hTube_sub t ht hy) _ (hu_mem_seq n t ht)).hasDerivWithinAt)
      (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hM_Fx t ht y hy _ (hu_mem_seq n t ht))
      (hx_in_tube t ht) (hx_tube n t ht)
    have h2 := (convex_Icc hMin hMax).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v ↦ F_i t (x_star t) v) (f' := fun v ↦ dF_u_fun t (x_star t) v) (C := M_F)
      (fun v hv ↦ (hFu_deriv t ht (x_star t) (hx_mem t ht) v hv).hasDerivWithinAt)
      (fun v hv ↦ by
        simpa only [Real.norm_eq_abs] using hM_Fu t ht (x_star t) (hx_in_tube t ht) v hv)
      (hu_mem t ht) (hu_mem_seq n t ht)
    simp only [Real.norm_eq_abs] at h1 h2; dsimp only [q_seq]
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε,
      show F_i t (x_seq n t) (u_seq n t) - F_i t (x_star t) (u_star t) =
        (F_i t (x_seq n t) (u_seq n t) - F_i t (x_star t) (u_seq n t)) +
          (F_i t (x_star t) (u_seq n t) - F_i t (x_star t) (u_star t)) by ring]
    exact ((abs_add_le _ _).trans (add_le_add
      (h1.trans (mul_le_mul_of_nonneg_left (hdx_bnd n t ht) hM_F))
      (h2.trans (mul_le_mul_of_nonneg_left (hdu_bnd n t) hM_F)))).trans_eq
      (by dsimp only [C_q]; ring)
  have hq_tend : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ q_seq n t) atTop (𝓝 (q_lim t)) := fun t ht ↦ by
    have hdx_tend : Tendsto (fun n ↦ (x_seq n t - x_star t) / ε_seq n) atTop
        (𝓝 (y₁ t + r * y₂ t)) := by
      rw [Metric.tendsto_atTop]; intro ξ hξ
      obtain ⟨σ₂, hσ₂, hrem₂⟩ := hrem_o (ξ / (2 * (1 + M))) (div_pos hξ (by positivity))
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hε_tend (σ₂ / (1 + M))
        (div_pos hσ₂ (by positivity))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hratio (ξ / (2 * (|y₂ t| + 1)))
        (div_pos hξ (by positivity))
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩; have hε := hε_pos n
      have h1 : ε_seq n * (1 + M) < σ₂ := (lt_div_iff₀ (by positivity)).mp
        (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hε] using hN₁ n (le_of_max_le_left hn))
      have hrem_t := hrem₂ (ε_seq n) (s₂_seq n)
        (by rw [abs_of_pos hε, abs_of_nonneg (hs₂_mem n).1]; linarith [(hs₂_mem n).2]) t ht
      have hdiv_rem : |(x_seq n t - x_star t) / ε_seq n -
          (y₁ t + (s₂_seq n / ε_seq n) * y₂ t)| ≤ ξ / 2 := by
        rw [show (x_seq n t - x_star t) / ε_seq n - (y₁ t + (s₂_seq n / ε_seq n) * y₂ t) =
            (x_seq n t - x_star t - ε_seq n * y₁ t - s₂_seq n * y₂ t) / ε_seq n by
              dsimp only [x_seq]; field_simp [hε.ne']; ring,
          abs_div, abs_of_pos hε, div_le_iff₀ hε]
        refine hrem_t.trans ?_; rw [abs_of_pos hε, abs_of_nonneg (hs₂_mem n).1]
        have hle : ε_seq n + s₂_seq n ≤ (1 + M) * ε_seq n := by linarith [(hs₂_mem n).2]
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
          (by field_simp [(by positivity : (0 : ℝ) < 1 + M).ne'])
      have hrat := Real.dist_eq (s₂_seq n / ε_seq n) r ▸ hN₂ n (le_of_max_le_right hn)
      have hterm2 : |(s₂_seq n / ε_seq n - r) * y₂ t| < ξ / 2 := by
        rw [abs_mul]; refine ((mul_le_mul_of_nonneg_left (by linarith : |y₂ t| ≤ |y₂ t| + 1)
          (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hrat (by positivity))).trans_eq
            (by field_simp [(by positivity : (0 : ℝ) < |y₂ t| + 1).ne'])
      rw [Real.dist_eq, show (x_seq n t - x_star t) / ε_seq n - (y₁ t + r * y₂ t) =
        ((x_seq n t - x_star t) / ε_seq n - (y₁ t + (s₂_seq n / ε_seq n) * y₂ t)) +
          (s₂_seq n / ε_seq n - r) * y₂ t by ring]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hdu_tend : Tendsto (fun n ↦ (u_seq n t - u_star t) / ε_seq n) atTop
        (𝓝 (ψ₁ t - r * ψ₂ t)) :=
      (tendsto_const_nhds.sub (hratio.mul tendsto_const_nhds)).congr fun n ↦ by
        dsimp only [u_seq]; field_simp [(hε_pos n).ne']; ring
    have hx_tend : Tendsto (fun n ↦ x_seq n t) atTop (𝓝 (x_star t)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa only [Real.norm_eq_abs] using hdx_bnd n t ht)
        (by simpa only [mul_zero] using hε_tend.const_mul ((1 + M) * K_exp)))
    have hu_tend : Tendsto (fun n ↦ u_seq n t) atTop (𝓝 (u_star t)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa only [Real.norm_eq_abs] using hdu_bnd n t)
        (by simpa only [mul_zero] using hε_tend.const_mul (1 + M)))
    have huc_x := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hdFx_cont.comp (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
        fun q (hq : q ∈ Icc (x_star t - r_x) (x_star t + r_x) ×ˢ Icc hMin hMax) ↦
          ⟨ht, hTube_sub t ht hq.1, hq.2⟩)
    have huc_u := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hdFu_cont.comp (continuousOn_const.prodMk (continuousOn_snd.prodMk continuousOn_fst))
        fun q (hq : q ∈ Icc hMin hMax ×ˢ Icc (x_star t - r_x) (x_star t + r_x)) ↦
          ⟨ht, hTube_sub t ht hq.2, hq.1⟩)
    have hrem1 := mvt_quot_tendsto_zero (a_star := x_star t) (b_star := u_star t)
      (a_seq := fun n ↦ x_seq n t) (b_seq := fun n ↦ u_seq n t) (ε_seq := ε_seq)
      (S := Icc (x_star t - r_x) (x_star t + r_x)) (g := F_i t) (dg := dF_x_fun t) (by positivity)
      hε_pos hx_tend hu_tend (fun n ↦ hdx_bnd n t ht) huc_x
      (fun n ↦ uIcc_subset_Icc (hx_in_tube t ht) (hx_tube n t ht))
      (fun n y hy ↦ hFx_deriv t ht y (hTube_sub t ht hy) (u_seq n t) (hu_mem_seq n t ht))
      ⟨hx_in_tube t ht, hu_mem t ht⟩
      (fun n y hy ↦ ⟨uIcc_subset_Icc (hx_in_tube t ht) (hx_tube n t ht) hy, hu_mem_seq n t ht⟩)
    have hrem2 := mvt_quot_tendsto_zero (a_star := u_star t) (b_star := x_star t)
      (a_seq := fun n ↦ u_seq n t) (b_seq := fun _ ↦ x_star t) (ε_seq := ε_seq)
      (S := Icc hMin hMax) (g := fun v y ↦ F_i t y v) (dg := fun v y ↦ dF_u_fun t y v)
      (by positivity) hε_pos hu_tend tendsto_const_nhds (fun n ↦ hdu_bnd n t) huc_u
      (fun n ↦ uIcc_subset_Icc (hu_mem t ht) (hu_mem_seq n t ht))
      (fun n v hv ↦ hFu_deriv t ht (x_star t) (hx_mem t ht) v hv) ⟨hu_mem t ht, hx_in_tube t ht⟩
      (fun n v hv ↦ ⟨uIcc_subset_Icc (hu_mem t ht) (hu_mem_seq n t ht) hv, hx_in_tube t ht⟩)
    have ht1 : Tendsto (fun n ↦
        (F_i t (x_seq n t) (u_seq n t) - F_i t (x_star t) (u_seq n t)) / ε_seq n)
        atTop (𝓝 (dF_x t * (y₁ t + r * y₂ t))) :=
      ((hrem1.add ((tendsto_const_nhds (x := dF_x t)).mul hdx_tend)).congr fun n ↦ by
        dsimp only [dF_x]; field_simp [(hε_pos n).ne']; ring).trans (by simp)
    have ht2 : Tendsto (fun n ↦
        (F_i t (x_star t) (u_seq n t) - F_i t (x_star t) (u_star t)) / ε_seq n)
        atTop (𝓝 (dF_u t * (ψ₁ t - r * ψ₂ t))) :=
      ((hrem2.add ((tendsto_const_nhds (x := dF_u t)).mul hdu_tend)).congr fun n ↦ by
        dsimp only [dF_u]; field_simp [(hε_pos n).ne']; ring).trans (by simp)
    exact (ht1.add ht2).congr fun n ↦ by
      dsimp only [q_seq]
      rw [show F_i t (x_seq n t) (u_seq n t) - F_i t (x_star t) (u_star t) =
        (F_i t (x_seq n t) (u_seq n t) - F_i t (x_star t) (u_seq n t)) +
          (F_i t (x_star t) (u_seq n t) - F_i t (x_star t) (u_star t)) by ring, add_div]
  have hfin : IsFiniteMeasure (volume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have htend_int := MeasureTheory.tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun n ↦ ((aemeasurable_of_continuousOn_sdiff_finset
      (((hF_n n).1.sub hF_star.1).div_const (ε_seq n))).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).aestronglyMeasurable)
    ⟨C_q, Eventually.of_forall fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hq_bnd n t (Ioc_subset_Icc_self ht))⟩
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun t ht ↦ hq_tend t (Ioc_subset_Icc_self ht)))
  simp_rw [← intervalIntegral.integral_of_le hT.le] at htend_int
  exact le_of_tendsto htend_int (Eventually.of_forall hq_le)

/-- Pointwise coordination comparison `Φ t₁ ≤ Φ t₂` whenever `u_star t₁ < hMax` and
`hMin < u_star t₂`, assuming local optimality within uniform radius `r_loc > 0` around `x_star`.
-/
theorem coord_le_of_two_bump {T hMin hMax x₀ xT r_x r_loc L M_F : ℝ} (hT : 0 < T) (hr_pos : 0 < r_x)
    (hr_loc : 0 < r_loc) (hL_nn : 0 ≤ L) (hM_F : 0 ≤ M_F) {U_x : Set ℝ}
    {drift df_x_fun : ℝ → ℝ → ℝ} {F_i dF_x_fun dF_u_fun : ℝ → ℝ → ℝ → ℝ}
    {x_star u_star : ℝ → ℝ} {F_u F_ode : Finset ℝ}
    (hTube_sub : ∀ t ∈ Icc 0 T, Icc (x_star t - r_x) (x_star t + r_x) ⊆ U_x)
    (hdrift_cont : ContinuousOn (fun q : ℝ × ℝ ↦ drift q.1 q.2) (Icc 0 T ×ˢ U_x))
    (hdrift_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, HasDerivAt (drift t) (df_x_fun t y) y)
    (hdf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ df_x_fun q.1 q.2) (Icc 0 T ×ˢ U_x))
    (hL_bnd : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (x_star t - r_x) (x_star t + r_x), |df_x_fun t y| ≤ L)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F_i p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hFx_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun z ↦ F_i t z v) (dF_x_fun t y v) y)
    (hFu_deriv : ∀ t ∈ Icc 0 T, ∀ y ∈ U_x, ∀ v ∈ Icc hMin hMax,
      HasDerivAt (fun w ↦ F_i t y w) (dF_u_fun t y v) v)
    (hdFx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_x_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hdFu_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dF_u_fun p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ U_x ×ˢ Icc hMin hMax))
    (hM_Fx : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (x_star t - r_x) (x_star t + r_x), ∀ v ∈ Icc hMin hMax,
      |dF_x_fun t y v| ≤ M_F)
    (hM_Fu : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (x_star t - r_x) (x_star t + r_x), ∀ v ∈ Icc hMin hMax,
      |dF_u_fun t y v| ≤ M_F)
    (hx_pw : TauCeti.IsPiecewiseC1On x_star 0 T) (hx0 : x_star 0 = x₀) (hxT : x_star T = xT)
    (hx_mem : ∀ t ∈ Icc 0 T, x_star t ∈ U_x) (hu_mem : ∀ t ∈ Icc 0 T, u_star t ∈ Icc hMin hMax)
    (hu_cont : ContinuousOn u_star (Icc 0 T \ (F_u : Set ℝ)))
    (hode_star : ∀ t ∈ Ioo 0 T \ (F_ode : Set ℝ),
      HasDerivAt x_star (drift t (x_star t) - u_star t) t)
    (hopt : ∀ x u : ℝ → ℝ, TauCeti.IsPiecewiseC1On x 0 T → x 0 = x₀ → x T = xT →
      (∀ t ∈ Icc 0 T, |x t - x_star t| ≤ r_loc) →
      (∀ t ∈ Icc 0 T, x t ∈ U_x) → (∀ t ∈ Icc 0 T, u t ∈ Icc hMin hMax) →
      (∃ F_u' : Finset ℝ, ContinuousOn u (Icc 0 T \ (F_u' : Set ℝ))) →
      (∃ F' : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F' : Set ℝ), HasDerivAt x (drift t (x t) - u t) t) →
      (∫ t in (0 : ℝ)..T, F_i t (x t) (u t)) ≤ ∫ t in (0 : ℝ)..T, F_i t (x_star t) (u_star t))
    (hμ_cont : ContinuousOn
      (fun t ↦ Real.exp (∫ z in (0 : ℝ)..t, df_x_fun z (x_star z))) (Icc 0 T))
    (hdF_x_cont : ContinuousOn (fun v ↦ dF_x_fun v (x_star v) (u_star v)) (Icc 0 T \ (F_u : Set ℝ)))
    (hdF_u_cont : ContinuousOn (fun τ ↦ dF_u_fun τ (x_star τ) (u_star τ)) (Icc 0 T \ (F_u : Set ℝ)))
    (hΦ_cont : ContinuousOn (coordinationFun (fun τ ↦ dF_u_fun τ (x_star τ) (u_star τ))
      (fun v ↦ dF_x_fun v (x_star v) (u_star v))
      (fun z ↦ df_x_fun z (x_star z))) (Icc 0 T \ (F_u : Set ℝ)))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo 0 T \ ((F_u ∪ F_ode : Finset ℝ) : Set ℝ))
    (ht₂ : t₂ ∈ Ioo 0 T \ ((F_u ∪ F_ode : Finset ℝ) : Set ℝ))
    (hu₁ : u_star t₁ < hMax) (hu₂ : hMin < u_star t₂) :
    coordinationFun (fun τ ↦ dF_u_fun τ (x_star τ) (u_star τ))
      (fun v ↦ dF_x_fun v (x_star v) (u_star v)) (fun z ↦ df_x_fun z (x_star z)) t₁ ≤
    coordinationFun (fun τ ↦ dF_u_fun τ (x_star τ) (u_star τ))
      (fun v ↦ dF_x_fun v (x_star v) (u_star v)) (fun z ↦ df_x_fun z (x_star z)) t₂ := by
  by_cases heq_t : t₁ = t₂
  · rw [heq_t]
  let dF_u : ℝ → ℝ := fun τ ↦ dF_u_fun τ (x_star τ) (u_star τ)
  let dF_x : ℝ → ℝ := fun v ↦ dF_x_fun v (x_star v) (u_star v)
  let df_x : ℝ → ℝ := fun z ↦ df_x_fun z (x_star z)
  let Φ : ℝ → ℝ := coordinationFun dF_u dF_x df_x
  let μ : ℝ → ℝ := fun t ↦ Real.exp (∫ z in (0 : ℝ)..t, df_x z)
  let μ_inv : ℝ → ℝ := fun t ↦ (μ t)⁻¹
  have hμ_inv_cont : ContinuousOn μ_inv (Icc 0 T) := hμ_cont.inv₀ fun _ _ ↦ (Real.exp_pos _).ne'
  suffices h_arbit : ∀ γ > 0, Φ t₁ - γ ≤ Φ t₂ + γ by
    by_contra! hlt; linarith [h_arbit ((Φ t₁ - Φ t₂) / 3) (by linarith)]
  intro γ hγ
  let S_good : Set ℝ := Ioo 0 T \ ((F_u ∪ F_ode : Finset ℝ) : Set ℝ)
  have hS_open : IsOpen S_good := isOpen_Ioo.sdiff (F_u ∪ F_ode).finite_toSet.isClosed
  have hS_sub : S_good ⊆ Icc 0 T \ (F_u : Set ℝ) := fun t ht ↦
    ⟨Ioo_subset_Icc_self ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ h))⟩
  let c₀ : ℝ := min ((hMax - u_star t₁) / 2) ((u_star t₂ - hMin) / 2)
  have hc₀_pos : 0 < c₀ := lt_min (by linarith) (by linarith)
  have hu₁_bd : u_star t₁ < hMax - c₀ :=
    by linarith [min_le_left ((hMax - u_star t₁) / 2) ((u_star t₂ - hMin) / 2)]
  have hu₂_bd : hMin + c₀ < u_star t₂ :=
    by linarith [min_le_right ((hMax - u_star t₁) / 2) ((u_star t₂ - hMin) / 2)]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hS_open.mem_nhds ht₁)
    (Filter.inter_mem (((hu_cont.mono hS_sub).continuousAt (hS_open.mem_nhds ht₁)).eventually
      (gt_mem_nhds hu₁_bd))
      (((hΦ_cont.mono hS_sub).continuousAt (hS_open.mem_nhds ht₁)).eventually
        (Metric.ball_mem_nhds (Φ t₁) hγ))))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hS_open.mem_nhds ht₂)
    (Filter.inter_mem (((hu_cont.mono hS_sub).continuousAt (hS_open.mem_nhds ht₂)).eventually
      (lt_mem_nhds hu₂_bd))
      (((hΦ_cont.mono hS_sub).continuousAt (hS_open.mem_nhds ht₂)).eventually
        (Metric.ball_mem_nhds (Φ t₂) hγ))))
  let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (|t₁ - t₂| / 3)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
    (div_pos (abs_pos.mpr (sub_ne_zero.mpr heq_t)) (by norm_num))
  have hI₁_ball : Icc (t₁ - δ) (t₁ + δ) ⊆ Metric.ball t₁ δ₁ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hs.1, hδ₁_pos], by linarith [hs.2, hδ₁_pos]⟩
  have hI₂_ball : Icc (t₂ - δ) (t₂ + δ) ⊆ Metric.ball t₂ δ₂ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hs.1, hδ₂_pos], by linarith [hs.2, hδ₂_pos]⟩
  have hI_disj : Disjoint (Icc (t₁ - δ) (t₁ + δ)) (Icc (t₂ - δ) (t₂ + δ)) :=
    Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
      have hle : δ ≤ |t₁ - t₂| / 3 := min_le_right _ _
      have htri : |t₁ - t₂| ≤ |t₁ - s| + |s - t₂| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (t₁ - s) (s - t₂)
      have h1 : |t₁ - s| ≤ δ := abs_le.mpr ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
      have h2 : |s - t₂| ≤ δ := abs_le.mpr ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
      linarith [abs_pos.mpr (sub_ne_zero.mpr heq_t)]
  let ψ₁ := tentBump t₁ δ; let ψ₂ := tentBump t₂ δ
  let A₁ := ∫ s in (0 : ℝ)..T, μ_inv s * ψ₁ s; let A₂ := ∫ s in (0 : ℝ)..T, μ_inv s * ψ₂ s
  have hμ_inv_pos : ∀ s, 0 < μ_inv s := fun s ↦ inv_pos.mpr (Real.exp_pos _)
  have hA₁_pos : 0 < A₁ := intervalIntegral_pos_of_tent hT.le hδ_pos hμ_inv_cont hμ_inv_pos
    fun s hs ↦ Ioo_subset_Icc_self (hδ₁ (hI₁_ball hs)).1.1
  have hA₂_pos : 0 < A₂ := intervalIntegral_pos_of_tent hT.le hδ_pos hμ_inv_cont hμ_inv_pos
    fun s hs ↦ Ioo_subset_Icc_self (hδ₂ (hI₂_ball hs)).1.1
  obtain ⟨X, hX_cont, hX_init, hX_lip, hX_sub_star, hX_reg, hrem_o⟩ :=
    exists_two_bump_caratheodory_expansion hT hr_pos hL_nn hTube_sub hdrift_cont hdrift_deriv
      hdf_cont hL_bnd hx_pw hx0 hx_mem hu_mem hu_cont hode_star (continuous_tentBump t₁ δ)
      (continuous_tentBump t₂ δ) (tentBump_bounds t₁ hδ_pos) (tentBump_bounds t₂ hδ_pos)
  let y₁ : ℝ → ℝ := fun t ↦ -μ t * ∫ s in (0 : ℝ)..t, μ_inv s * ψ₁ s
  let y₂ : ℝ → ℝ := fun t ↦ μ t * ∫ s in (0 : ℝ)..t, μ_inv s * ψ₂ s
  let r := A₁ / A₂; have hr_ratio_pos : 0 < r := div_pos hA₁_pos hA₂_pos
  let M := 2 * r; have hM_pos : 0 < M := mul_pos two_pos hr_ratio_pos
  have hμT_pos : 0 < μ T := Real.exp_pos _
  let K_exp := T * Real.exp (L * T)
  have hK_exp_pos : 0 < K_exp := mul_pos hT (Real.exp_pos _)
  let η₀ := μ T * A₁ / (2 * (1 + M))
  obtain ⟨σ₀, hσ₀_pos, hσ₀_rem⟩ := hrem_o η₀ (div_pos (mul_pos hμT_pos hA₁_pos) (by positivity))
  let ε_bar := min (min (c₀ / (1 + M)) (σ₀ / (1 + M))) (min r_x r_loc / (2 * (1 + M) * K_exp))
  have hε_bar_pos : 0 < ε_bar := lt_min
    (lt_min (div_pos hc₀_pos (by positivity)) (div_pos hσ₀_pos (by positivity)))
    (div_pos (lt_min hr_pos hr_loc) (by positivity))
  let ε_seq : ℕ → ℝ := fun n ↦ ε_bar / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε_seq n := fun n ↦ div_pos hε_bar_pos (by positivity)
  have hε_lt_bar : ∀ n, ε_seq n < ε_bar := fun n ↦
    div_lt_self hε_bar_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tend : Tendsto ε_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_remT : ∀ {η σ s₁ s₂ : ℝ}, 0 ≤ η →
      (∀ a b, |a| + |b| < σ → ∀ t ∈ Icc 0 T,
        |X a b t - x_star t - a * y₁ t - b * y₂ t| ≤ η * (|a| + |b|)) →
      0 < s₁ → 0 ≤ s₂ → s₂ ≤ M * s₁ → s₁ * (1 + M) < σ →
      |X s₁ s₂ T - xT - (-s₁ * (μ T * A₁) + s₂ * (μ T * A₂))| ≤ η * (1 + M) * s₁ := by
    intro η σ s₁ s₂ hη hr hs₁ hs₂ hs₂M hlt
    have ht := hr s₁ s₂ (by rw [abs_of_pos hs₁, abs_of_nonneg hs₂]; linarith)
      T (right_mem_Icc.mpr hT.le)
    rw [abs_of_pos hs₁, abs_of_nonneg hs₂] at ht
    rw [show X s₁ s₂ T - x_star T - s₁ * y₁ T - s₂ * y₂ T =
      X s₁ s₂ T - xT - (-s₁ * (μ T * A₁) + s₂ * (μ T * A₂)) by
        rw [hxT]; dsimp only [y₁, y₂, A₁, A₂]; ring] at ht
    have h1 : s₁ + s₂ ≤ (1 + M) * s₁ := by linarith
    exact ht.trans ((mul_le_mul_of_nonneg_left h1 hη).trans_eq (by ring))
  have hex_s₂ : ∀ n : ℕ, ∃ s₂ ∈ Icc 0 (M * ε_seq n), X (ε_seq n) s₂ T = xT := fun n ↦ by
    let ε := ε_seq n; have hε := hε_pos n
    have hσ : ε * (1 + M) < σ₀ := (lt_div_iff₀ (by positivity)).mp
      ((hε_lt_bar n).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hlo := (abs_le.mp (h_remT (by positivity) hσ₀_rem hε le_rfl (by positivity) hσ)).2
    have hhi := (abs_le.mp (h_remT (by positivity) hσ₀_rem hε (by positivity) le_rfl hσ)).1
    have hlin : -ε * (μ T * A₁) + M * ε * (μ T * A₂) = μ T * A₁ * ε := by
      dsimp only [M, r]; field_simp [hA₂_pos.ne']; ring
    have hη_eq : η₀ * (1 + M) * ε = μ T * A₁ * ε / 2 := by
      dsimp only [η₀]; field_simp [(by positivity : (0 : ℝ) < 1 + M).ne']
    have hcont : ContinuousOn (fun s₂ ↦ X ε s₂ T) (Icc 0 (M * ε)) :=
      Metric.continuousOn_iff.mpr fun s₂ _ ξ hξ ↦
        ⟨ξ / (K_exp + 1), div_pos hξ (by positivity), fun s₂' _ hd ↦ by
          rw [Real.dist_eq] at hd ⊢
          have hlip := hX_lip ε s₂' ε s₂ T (right_mem_Icc.mpr hT.le)
          rw [sub_self, abs_zero, zero_add, mul_assoc] at hlip
          refine hlip.trans_lt ((mul_lt_mul_of_pos_right hd hK_exp_pos).trans ?_)
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith [hξ]⟩
    exact intermediate_value_Icc (mul_nonneg hM_pos.le hε.le) hcont
      ⟨by linarith [mul_pos (mul_pos hμT_pos hA₁_pos) hε],
        by linarith [mul_pos (mul_pos hμT_pos hA₁_pos) hε]⟩
  choose s₂_seq hs₂_mem hs₂_term using hex_s₂
  have hratio_tend : Tendsto (fun n ↦ s₂_seq n / ε_seq n) atTop (𝓝 r) := by
    rw [Metric.tendsto_atTop]; intro ξ hξ
    let η₁ := ξ * (μ T * A₂) / (2 * (1 + M))
    obtain ⟨σ₁, hσ₁_pos, hσ₁_rem⟩ := hrem_o η₁
      (div_pos (mul_pos hξ (mul_pos hμT_pos hA₂_pos)) (by positivity))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_tend (σ₁ / (1 + M))
      (div_pos hσ₁_pos (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩; have hε := hε_pos n
    have hσ : ε_seq n * (1 + M) < σ₁ := (lt_div_iff₀ (by positivity)).mp
      (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hε] using hN n hn)
    have hr_T := h_remT (by positivity) hσ₁_rem hε (hs₂_mem n).1 (hs₂_mem n).2 hσ
    rw [hs₂_term n, sub_self, zero_sub, abs_neg] at hr_T
    have hη_eq : η₁ * (1 + M) * ε_seq n = ξ * (μ T * A₂) * ε_seq n / 2 := by
      dsimp only [η₁]; field_simp [(by positivity : (0 : ℝ) < 1 + M).ne']
    rw [Real.dist_eq, show s₂_seq n / ε_seq n - r =
        (-ε_seq n * (μ T * A₁) + s₂_seq n * (μ T * A₂)) / (ε_seq n * (μ T * A₂)) by
        dsimp only [r]; field_simp [hε.ne', hμT_pos.ne', hA₂_pos.ne']; ring,
      abs_div, abs_of_pos (mul_pos hε (mul_pos hμT_pos hA₂_pos)),
      div_lt_iff₀ (mul_pos hε (mul_pos hμT_pos hA₂_pos))]
    linarith [mul_pos hξ (mul_pos (mul_pos hμT_pos hA₂_pos) hε)]
  have hx_ball : ∀ n, ∀ t ∈ Icc 0 T, |X (ε_seq n) (s₂_seq n) t - x_star t| ≤ min r_x r_loc / 2 := by
    intro n t ht
    have hle : ε_seq n * (2 * (1 + M) * K_exp) < min r_x r_loc :=
      (lt_div_iff₀ (by positivity)).mp ((hε_lt_bar n).trans_le (min_le_right _ _))
    exact (hX_sub_star (ε_seq n) (s₂_seq n) t ht).trans (by
      rw [abs_of_pos (hε_pos n), abs_of_nonneg (hs₂_mem n).1]
      nlinarith [hε_pos n, hK_exp_pos, hM_pos, (hs₂_mem n).2])
  have hx_tube : ∀ n, ∀ t ∈ Icc 0 T,
      X (ε_seq n) (s₂_seq n) t ∈ Icc (x_star t - r_x) (x_star t + r_x) := fun n t ht ↦ by
    have hb2 : |X (ε_seq n) (s₂_seq n) t - x_star t| ≤ r_x := (hx_ball n t ht).trans
      ((div_le_self (lt_min hr_pos hr_loc).le one_le_two).trans (min_le_left _ _))
    exact ⟨by linarith [(abs_le.mp hb2).1], by linarith [(abs_le.mp hb2).2]⟩
  have hu_mem_seq : ∀ n, ∀ t ∈ Icc 0 T,
      u_star t + ε_seq n * ψ₁ t - s₂_seq n * ψ₂ t ∈ Icc hMin hMax := by
    intro n t ht
    have h1 : ε_seq n * (1 + M) < c₀ := (lt_div_iff₀ (by positivity)).mp
      ((hε_lt_bar n).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hε_c : ε_seq n ≤ c₀ := by nlinarith [hε_pos n, hM_pos]
    have hs₂_c : s₂_seq n ≤ c₀ := by nlinarith [hε_pos n, hM_pos, (hs₂_mem n).2]
    dsimp only [ψ₁, ψ₂]
    by_cases ht1 : t ∈ Icc (t₁ - δ) (t₁ + δ)
    · rw [tentBump_eq_zero_of_notMem t₂ hδ_pos (Set.disjoint_left.mp hI_disj ht1),
        mul_zero, sub_zero]
      have hu_lt : u_star t < hMax - c₀ := (hδ₁ (hI₁_ball ht1)).2.1
      have h1_nn : 0 ≤ ε_seq n * tentBump t₁ δ t :=
        mul_nonneg (hε_pos n).le (tentBump_bounds t₁ hδ_pos t).1
      have h1_le : ε_seq n * tentBump t₁ δ t ≤ c₀ :=
        (mul_le_of_le_one_right (hε_pos n).le (tentBump_bounds t₁ hδ_pos t).2).trans hε_c
      exact ⟨(hu_mem t ht).1.trans (le_add_of_nonneg_right h1_nn), by linarith⟩
    · by_cases ht2 : t ∈ Icc (t₂ - δ) (t₂ + δ)
      · rw [tentBump_eq_zero_of_notMem t₁ hδ_pos ht1, mul_zero, add_zero]
        have hu_gt : hMin + c₀ < u_star t := (hδ₂ (hI₂_ball ht2)).2.1
        have h2_nn : 0 ≤ s₂_seq n * tentBump t₂ δ t :=
          mul_nonneg (hs₂_mem n).1 (tentBump_bounds t₂ hδ_pos t).1
        have h2_le : s₂_seq n * tentBump t₂ δ t ≤ c₀ :=
          (mul_le_of_le_one_right (hs₂_mem n).1 (tentBump_bounds t₂ hδ_pos t).2).trans hs₂_c
        exact ⟨by linarith, (sub_le_self _ h2_nn).trans (hu_mem t ht).2⟩
      · rw [tentBump_eq_zero_of_notMem t₁ hδ_pos ht1, tentBump_eq_zero_of_notMem t₂ hδ_pos ht2]
        simpa using hu_mem t ht
  have hJ_le : ∀ n, (∫ t in (0 : ℝ)..T, F_i t (X (ε_seq n) (s₂_seq n) t)
      (u_star t + ε_seq n * ψ₁ t - s₂_seq n * ψ₂ t)) ≤
      ∫ t in (0 : ℝ)..T, F_i t (x_star t) (u_star t) := fun n ↦ by
    have hreg := hX_reg (ε_seq n) (s₂_seq n) (hx_tube n)
    exact hopt _ _ hreg.1 (hX_init _ _) (hs₂_term n)
      (fun t ht ↦ (hx_ball n t ht).trans
        ((div_le_self (lt_min hr_pos hr_loc).le one_le_two).trans (min_le_right _ _)))
      (fun t ht ↦ hTube_sub t ht (hx_tube n t ht)) (hu_mem_seq n)
      ⟨F_u, (hu_cont.add (continuousOn_const.mul (continuous_tentBump t₁ δ).continuousOn)).sub
        (continuousOn_const.mul (continuous_tentBump t₂ δ).continuousOn)⟩
      ⟨F_u ∪ F_ode, hreg.2⟩
  have hlim_ineq := two_bump_limit_ineq hT hr_pos hM_F hM_pos.le hK_exp_pos hTube_sub hF_cont
    hFx_deriv hFu_deriv hdFx_cont hdFu_cont hM_Fx hM_Fu hx_pw hx_mem hu_mem hu_cont
    (continuous_tentBump t₁ δ) (continuous_tentBump t₂ δ) (tentBump_bounds t₁ hδ_pos)
    (tentBump_bounds t₂ hδ_pos) hε_pos hε_tend hs₂_mem hratio_tend hX_cont
    (fun s₁ s₂ t ht ↦ by simpa only [mul_assoc] using hX_sub_star s₁ s₂ t ht)
    hx_tube hu_mem_seq hrem_o hJ_le
  exact two_bump_ibp_ineq hT hδ_pos hM_F hμ_cont hdF_x_cont hdF_u_cont
    (fun t ht ↦ hM_Fx t ht (x_star t) ⟨by linarith [hr_pos], by linarith [hr_pos]⟩
      (u_star t) (hu_mem t ht))
    (fun t ht ↦ hM_Fu t ht (x_star t) ⟨by linarith [hr_pos], by linarith [hr_pos]⟩
      (u_star t) (hu_mem t ht))
    (fun s hs ↦ Ioo_subset_Icc_self (hδ₁ (hI₁_ball hs)).1.1)
    (fun s hs ↦ Ioo_subset_Icc_self (hδ₂ (hI₂_ball hs)).1.1)
    (fun t ht ↦ (hδ₁ (hI₁_ball ht)).2.2) (fun t ht ↦ (hδ₂ (hI₂_ball ht)).2.2) hlim_ineq

end TwoBumpVariation

end Papers.arxiv_2501_09452
