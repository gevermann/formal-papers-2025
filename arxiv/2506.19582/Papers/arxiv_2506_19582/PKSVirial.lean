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

public import Papers.arxiv_2506_19582.PKSMoments

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Virial Identity, Jensen Inequality, and Variance Differential Inequality for 2D PKS

Formalization of Steps 1–3 of the proof of the main blow-up theorem for the two-dimensional
parabolic–elliptic Patlak–Keller–Segel (PKS) equation: the exact second-moment virial identity
`I'(t) = 4 M - (1 / (2π)) ∬ g_α(‖x - y‖) n_t(x) n_t(y) dx dy`, continuity of `I'(t)`, Jensen's
inequality on the concave profile `Ψ_α(ρ) = -g_α(√ρ)`, the resulting variance differential
inequality `V'(t) ≤ 4 - (M / (2π)) g₁(√(2 α V(t)))` and universal bound `V'(t) ≤ 4`, and the
limiting `α = 0` blow-up time bounds `T* ≤ T*_v ≤ T*_m`, using standard Lean axioms.

## Main declarations

* `IsPKSSolution.hasDerivAt_secondMoment`: exact virial identity for `I'(t)`.
* `IsPKSSolution.continuousOn_deriv_secondMoment`: continuity of `t ↦ I'(t)` on `(0, T)`.
* `IsPKSSolution.hasDerivAt_secondMoment_le`: Jensen inequality bound on `I'(t)` via `Ψ_α`.
* `IsPKSSolution.hasDerivAt_variance2D`: `V'(t) = M⁻¹ I'(t)` on `(0, T)`.
* `IsPKSSolution.deriv_variance2D_le_psi`, `IsPKSSolution.deriv_variance2D_le_gProfile`,
  `IsPKSSolution.deriv_variance2D_le`, `IsPKSSolution.deriv_variance2D_le_four`: variance
  differential inequalities in `Ψ_α`, `g_α`, `g₁`, and `V'(t) ≤ 4`.
* `alpha_zero_variance_eq`, `alpha_zero_virial_blowup_bound`,
  `alpha_zero_time_bound_variance_le_moment`: limiting `α = 0` virial formula and comparison
  `T*_v ≤ T*_m`.

## Source correspondence

* `arXiv:2506.19582v1` (`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
  - `\label{proofth}` Steps 1–3 (`\label{igalpha}`, `\label{diffit1}`, `\label{diffit2}`,
    `\label{vprime2}`): `IsPKSSolution.hasDerivAt_secondMoment`,
    `IsPKSSolution.hasDerivAt_secondMoment_le`, `IsPKSSolution.hasDerivAt_variance2D`,
    `IsPKSSolution.deriv_variance2D_le`.
  - Remark 2.2 (`V'(t) ≤ 4`): `IsPKSSolution.deriv_variance2D_le_four`.
  - Remark 2.4 (`\label{bupbdp}`, `\label{bupbdp2}`): `alpha_zero_variance_eq`,
    `alpha_zero_virial_blowup_bound`, `alpha_zero_time_bound_variance_le_moment`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter InnerProductSpace MeasureTheory Real Set
open scoped Topology

/-! ### Exact second-moment virial identity and variance differential inequality (Steps 1–3) -/

/-- **Step 1 (Virial identity)**: for `α > 0` and `0 < t < T`, the second moment of a classical
PKS solution satisfies
`I'(t) = 4 M - (1 / (2π)) ∬ g_α(‖x - y‖) n_t(x) n_t(y) dx dy`. -/
theorem IsPKSSolution.hasDerivAt_secondMoment {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    {t : ℝ} (ht0 : 0 < t) (htT : ENNReal.ofReal t < T) :
    HasDerivAt (fun s ↦ secondMoment (n s))
      (4 * totalMass n₀ -
        (1 / (2 * π)) * ∫ x, ∫ y, gProfile α ‖x - y‖ * (n t x * n t y)) t := by
  have hdef := isPKSSolution_def.mp h
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_norm_sq ℝ
  have hφ_grad : ∀ x, gradient φ x = (2 : ℝ) • x := fun x ↦ by
    have h1 := TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 2)) 2 0 x
    simpa only [φ, show (2 : ℝ) / 2 = 1 by norm_num, one_mul, add_zero] using h1
  have hφ_lap : ∀ x, Laplacian.laplacian φ x = 4 := fun x ↦ by
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]; norm_num
  have hφ_bd : ∀ x, |φ x| ≤ 4 * (1 + ‖x‖ ^ 2) ∧ ‖gradient φ x‖ ≤ 4 * (1 + ‖x‖) ∧
      |Laplacian.laplacian φ x| ≤ 4 := fun x ↦
    ⟨by dsimp [φ]; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg ‖x‖],
     by rw [hφ_grad x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)];
        nlinarith [norm_nonneg x],
     by rw [hφ_lap x]; norm_num⟩
  have hd := h.hasDerivAt_weighted_integral hα hφ_cd (by norm_num) hφ_bd ht0 htT
  have hlap_term : (∫ x, Laplacian.laplacian φ x * n t x) = 4 * totalMass n₀ := by
    simp_rw [hφ_lap, integral_const_mul, ← totalMass_def, h.totalMass_eq hα ht0.le htT]
  obtain ⟨-, C, hC⟩ := hdef.2.2.1 t ht0 htT
  have hC0 : 0 ≤ C := (norm_nonneg (n t 0)).trans (hC 0).1
  have hnt_nn : ∀ x, 0 ≤ n t x := hdef.2.1 t ht0.le htT
  have hnt_int := h.integrable ht0.le htT
  have hnt_mom := h.integrable_secondMoment ht0.le htT
  have hnt_first : Integrable (fun x ↦ ‖x‖ * n t x) :=
    (hnt_int.add hnt_mom).mono'
      (continuous_norm.aestronglyMeasurable.mul hnt_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hnt_nn x))]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖x‖ - 1), hnt_nn x])
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (n t p.1 * n t p.2) * inner ℝ p.1 (gradient (besselKernel2D α) (p.1 - p.2)))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (n t p.1 * n t p.2) * inner ℝ p.1 (gradient (besselKernel2D α) (p.1 - p.2)))
        (volume.prod volume) :=
      ((hnt_int.aestronglyMeasurable.comp_fst.mul hnt_int.aestronglyMeasurable.comp_snd).mul
        (continuous_fst.aestronglyMeasurable.inner
          (((TauCeti.measurable_gradient (besselKernel2D α)).comp
            (measurable_fst.sub measurable_snd)).aestronglyMeasurable)))
    have hpt : ∀ x y, ‖(n t x * n t y) * inner ℝ x (gradient (besselKernel2D α) (x - y))‖ ≤
        ‖x‖ * n t x * C * ‖gradient (besselKernel2D α) (x - y)‖ := fun x y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hnt_nn x), abs_of_nonneg (hnt_nn y)]
      have hny : n t y ≤ C := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hnt_nn y)] using (hC y).1
      have hcs := abs_real_inner_le_norm x (gradient (besselKernel2D α) (x - y))
      calc n t x * n t y * |inner ℝ x (gradient (besselKernel2D α) (x - y))|
          ≤ (n t x * C) * (‖x‖ * ‖gradient (besselKernel2D α) (x - y)‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hny (hnt_nn x)) hcs
              (abs_nonneg _) (mul_nonneg (hnt_nn x) hC0)
        _ = ‖x‖ * n t x * C * ‖gradient (besselKernel2D α) (x - y)‖ := by ring
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun x ↦ ?_,
      (hnt_first.const_mul (C * ∫ z, ‖gradient (besselKernel2D α) z‖)).mono'
        hmeas.norm.integral_prod_right' (Eventually.of_forall fun x ↦ ?_)⟩
    · have hmy : AEStronglyMeasurable
          (fun y ↦ (n t x * n t y) * inner ℝ x (gradient (besselKernel2D α) (x - y))) volume :=
        (hnt_int.aestronglyMeasurable.const_mul (n t x)).mul
          (continuous_const.aestronglyMeasurable.inner
            (((TauCeti.measurable_gradient (besselKernel2D α)).comp
              (measurable_const.sub measurable_id)).aestronglyMeasurable))
      exact (((integrable_gradient_besselKernel2D hα).comp_sub_left x).norm.const_mul
        (‖x‖ * n t x * C)).mono' hmy (Eventually.of_forall (hpt x))
    · rw [norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hle : (∫ y, ‖(n t x * n t y) * inner ℝ x (gradient (besselKernel2D α) (x - y))‖) ≤
          ∫ y, (‖x‖ * n t x * C) * ‖gradient (besselKernel2D α) (x - y)‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((integrable_gradient_besselKernel2D hα).comp_sub_left x).norm.const_mul
            (‖x‖ * n t x * C))
          (Eventually.of_forall fun y ↦ hpt x y)
      rw [integral_const_mul,
        integral_sub_left_eq_self (fun z ↦ ‖gradient (besselKernel2D α) z‖) volume x] at hle
      linarith
  set J : ℝ := ∫ x, ∫ y,
    (n t x * n t y) * inner ℝ x (gradient (besselKernel2D α) (x - y))
  have hnonlin : (∫ x, inner ℝ (gradient φ x) (n t x • besselGradConv α (n t) x)) = 2 * J := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hφ_grad x, real_inner_smul_left, real_inner_smul_right, besselGradConv_def]
    have hy_int : Integrable (fun y ↦ n t y • gradient (besselKernel2D α) (x - y)) :=
      (((integrable_gradient_besselKernel2D hα).comp_sub_left x).norm.const_mul C).mono'
        (hnt_int.aestronglyMeasurable.smul
          (((TauCeti.measurable_gradient (besselKernel2D α)).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable))
        (Eventually.of_forall fun y ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC y).1 (norm_nonneg _))
    rw [← integral_inner hy_int x]
    simp_rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [real_inner_smul_right]; ring)
  have hJ_swap : J = ∫ x, ∫ y,
      (n t x * n t y) * (-inner ℝ y (gradient (besselKernel2D α) (x - y))) := by
    dsimp only [J]
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume, y ≠ x := by
      rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton x
    refine integral_congr_ae (hae.mono fun y hyx ↦ ?_)
    dsimp only
    rw [show y - x = -(x - y) by abel, gradient_besselKernel2D_neg hα (sub_ne_zero.mpr hyx.symm),
      inner_neg_right]; ring
  have hprod_neg : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (n t p.1 * n t p.2) * (-inner ℝ p.2 (gradient (besselKernel2D α) (p.1 - p.2))))
      (volume.prod volume) := by
    have hsw : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (n t p.2 * n t p.1) * inner ℝ p.2 (gradient (besselKernel2D α) (p.2 - p.1)))
        (volume.prod volume) :=
      Integrable.swap hprod_int
    refine hsw.congr ?_
    have hae_prod : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
        ∂(volume.prod volume), p.2 ≠ p.1 := by
      rw [Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_snd continuous_fst).measurableSet]
      refine Eventually.of_forall fun x ↦ ?_
      rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton x
    exact hae_prod.mono fun p hp ↦ by
      dsimp only
      rw [show p.2 - p.1 = -(p.1 - p.2) by abel,
        gradient_besselKernel2D_neg hα (sub_ne_zero.mpr hp.symm), inner_neg_right]; ring
  have h2J : 2 * J = -(1 / (2 * π)) * ∫ x, ∫ y, gProfile α ‖x - y‖ * (n t x * n t y) := by
    calc 2 * J = J + J := by ring
      _ = (∫ x, ∫ y, (n t x * n t y) * inner ℝ x (gradient (besselKernel2D α) (x - y))) +
            (∫ x, ∫ y, (n t x * n t y) * (-inner ℝ y (gradient (besselKernel2D α) (x - y)))) := by
            conv_rhs => rw [← hJ_swap]
      _ = ∫ x, ((∫ y, (n t x * n t y) * inner ℝ x (gradient (besselKernel2D α) (x - y))) +
            (∫ y, (n t x * n t y) * (-inner ℝ y (gradient (besselKernel2D α) (x - y))))) :=
            (integral_add hprod_int.integral_prod_left hprod_neg.integral_prod_left).symm
      _ = ∫ x, ∫ y, (-(1 / (2 * π))) * (gProfile α ‖x - y‖ * (n t x * n t y)) := by
            refine integral_congr_ae
              ((hprod_int.prod_right_ae.and hprod_neg.prod_right_ae).mono fun x ⟨hx1, hx2⟩ ↦ ?_)
            dsimp only at hx1 hx2 ⊢
            rw [← integral_add hx1 hx2]
            have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume, y ≠ x := by
              rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton x
            refine integral_congr_ae (hae.mono fun y hyx ↦ ?_)
            dsimp only
            have hne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
            have hnorm_ne : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
            have hsub_inn : inner ℝ x (gradient (besselKernel2D α) (x - y)) +
                (-inner ℝ y (gradient (besselKernel2D α) (x - y))) =
                inner ℝ (x - y) (gradient (besselKernel2D α) (x - y)) := by
              rw [inner_sub_left]; ring
            calc (n t x * n t y) * inner ℝ x (gradient (besselKernel2D α) (x - y)) +
                  (n t x * n t y) * (-inner ℝ y (gradient (besselKernel2D α) (x - y)))
                = (n t x * n t y) * inner ℝ (x - y) (gradient (besselKernel2D α) (x - y)) := by
                    rw [← mul_add, hsub_inn]
              _ = (n t x * n t y) *
                    ((-(gProfile α ‖x - y‖) / (2 * π * ‖x - y‖ ^ 2)) * ‖x - y‖ ^ 2) := by
                    rw [gradient_besselKernel2D hα hne, real_inner_smul_right,
                      real_inner_self_eq_norm_sq]
              _ = -(1 / (2 * π)) * (gProfile α ‖x - y‖ * (n t x * n t y)) := by
                    field_simp [hnorm_ne, pi_pos.ne']
      _ = -(1 / (2 * π)) * ∫ x, ∫ y, gProfile α ‖x - y‖ * (n t x * n t y) := by
            simp_rw [integral_const_mul]
  rw [hlap_term, hnonlin, h2J, neg_mul, ← sub_eq_add_neg] at hd
  simpa only [φ, ← secondMoment_def] using hd

/-- Continuity of the second-moment time derivative `t ↦ I'(t)` on `(0, T)` for `α > 0`. -/
theorem IsPKSSolution.continuousOn_deriv_secondMoment {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n) :
    ContinuousOn (fun t ↦ deriv (fun s ↦ secondMoment (n s)) t)
      {t | 0 < t ∧ ENNReal.ofReal t < T} := by
  have hdef := isPKSSolution_def.mp h
  have hg_cont : ContinuousOn (fun t ↦ ∫ x, ∫ y, gProfile α ‖x - y‖ * (n t x * n t y))
      {t | 0 ≤ t ∧ ENNReal.ofReal t < T} := by
    intro t₀ ht₀
    obtain ⟨T₁, ht₀_lt, hT₁T⟩ := exists_gt_of_ofReal_lt ht₀.2
    have hT₁0 : 0 ≤ T₁ := ht₀.1.trans ht₀_lt.le
    obtain ⟨dom, hdom_int, hdom_le, -⟩ := hdef.2.2.2.2.2.1 T₁ hT₁0 hT₁T
    have hmem : Icc 0 T₁ ∈ 𝓝[{t | 0 ≤ t ∧ ENNReal.ofReal t < T}] t₀ :=
      mem_nhdsWithin.mpr ⟨Iio T₁, isOpen_Iio, ht₀_lt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
    have hdom_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        dom p.1 * dom p.2) (volume.prod volume) := hdom_int.mul_prod hdom_int
    have hprod_eq : ∀ t ∈ Icc 0 T₁,
        (∫ x, ∫ y, gProfile α ‖x - y‖ * (n t x * n t y)) =
          ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            gProfile α ‖p.1 - p.2‖ * (n t p.1 * n t p.2) ∂(volume.prod volume) := fun t ht ↦ by
      have htT : ENNReal.ofReal t < T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hT₁T
      have hnt_m := h.aestronglyMeasurable ht.1 htT
      have hp_int : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          gProfile α ‖p.1 - p.2‖ * (n t p.1 * n t p.2)) (volume.prod volume) :=
        hdom_prod.mono'
          ((((continuous_gProfile hα.le).comp (continuous_fst.sub continuous_snd).norm
            |>.aestronglyMeasurable).mul (hnt_m.comp_fst.mul hnt_m.comp_snd)))
          (Eventually.of_forall fun p ↦ by
            have h1 := hdef.2.1 t ht.1 htT p.1
            have h2 := hdef.2.1 t ht.1 htT p.2
            rw [Real.norm_eq_abs, abs_of_nonneg
              (mul_nonneg (gProfile_pos hα.le _).le (mul_nonneg h1 h2))]
            have hd1 : n t p.1 ≤ dom p.1 :=
              le_trans (by nlinarith [sq_nonneg ‖p.1‖]) (hdom_le t ht p.1)
            have hd2 : n t p.2 ≤ dom p.2 :=
              le_trans (by nlinarith [sq_nonneg ‖p.2‖]) (hdom_le t ht p.2)
            exact (mul_le_of_le_one_left (mul_nonneg h1 h2) (gProfile_le_one hα.le _)).trans
              (mul_le_mul hd1 hd2 h2 (h1.trans hd1)))
      exact (integral_prod _ hp_int).symm
    have hcont_prod : ContinuousWithinAt
        (fun t ↦ ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          gProfile α ‖p.1 - p.2‖ * (n t p.1 * n t p.2) ∂(volume.prod volume))
        {t | 0 ≤ t ∧ ENNReal.ofReal t < T} t₀ :=
      continuousWithinAt_of_dominated (bound := fun p ↦ dom p.1 * dom p.2)
        (Eventually.mono hmem fun t ht ↦ by
          have htT : ENNReal.ofReal t < T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hT₁T
          have hnt_m := h.aestronglyMeasurable ht.1 htT
          exact ((continuous_gProfile hα.le).comp (continuous_fst.sub continuous_snd).norm
            |>.aestronglyMeasurable).mul (hnt_m.comp_fst.mul hnt_m.comp_snd))
        (Eventually.mono hmem fun t ht ↦ Eventually.of_forall fun p ↦ by
          have htT : ENNReal.ofReal t < T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hT₁T
          have h1 := hdef.2.1 t ht.1 htT p.1
          have h2 := hdef.2.1 t ht.1 htT p.2
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (gProfile_pos hα.le _).le (mul_nonneg h1 h2))]
          have hd1 : n t p.1 ≤ dom p.1 :=
            le_trans (by nlinarith [sq_nonneg ‖p.1‖]) (hdom_le t ht p.1)
          have hd2 : n t p.2 ≤ dom p.2 :=
            le_trans (by nlinarith [sq_nonneg ‖p.2‖]) (hdom_le t ht p.2)
          exact (mul_le_of_le_one_left (mul_nonneg h1 h2) (gProfile_le_one hα.le _)).trans
            (mul_le_mul hd1 hd2 h2 (h1.trans hd1)))
        hdom_prod
        (Eventually.of_forall fun p ↦ continuousWithinAt_const.mul
          ((hdef.2.2.2.2.1 p.1 t₀ ht₀).mul (hdef.2.2.2.2.1 p.2 t₀ ht₀)))
    exact hcont_prod.congr_of_eventuallyEq (Eventually.mono hmem hprod_eq)
      (hprod_eq t₀ ⟨ht₀.1, ht₀_lt.le⟩)
  have hg_cont' : ContinuousOn (fun t ↦ ∫ x, ∫ y, gProfile α ‖x - y‖ * (n t x * n t y))
      {t | 0 < t ∧ ENNReal.ofReal t < T} :=
    hg_cont.mono fun _ ht ↦ ⟨ht.1.le, ht.2⟩
  refine ((continuousOn_const (c := 4 * totalMass n₀)).sub
      ((continuousOn_const (c := 1 / (2 * π))).mul hg_cont')).congr fun t ht ↦ ?_
  exact (h.hasDerivAt_secondMoment hα ht.1 ht.2).deriv

/-- **Step 2 (Jensen inequality on `Ψ_α`)**: for `α > 0`, `M > 0`, and `0 < t < T`,
`I'(t) ≤ 4 M + (M² / (2π)) Ψ_α((2 / M)(I(t) - M ‖B₀‖²))`. -/
theorem IsPKSSolution.hasDerivAt_secondMoment_le {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    (hM : 0 < totalMass n₀) {t : ℝ} (ht0 : 0 < t) (htT : ENNReal.ofReal t < T) :
    deriv (fun s ↦ secondMoment (n s)) t ≤
      4 * totalMass n₀ + (totalMass n₀ ^ 2 / (2 * π)) *
        psiProfile α ((2 / totalMass n₀) *
          (secondMoment (n t) - totalMass n₀ * ‖barycenter n₀‖ ^ 2)) := by
  have hdef := isPKSSolution_def.mp h
  set M : ℝ := totalMass n₀
  have hMt : totalMass (n t) = M := h.totalMass_eq hα ht0.le htT
  have hBt : barycenter (n t) = barycenter n₀ := h.barycenter_eq hα ht0.le htT
  have hnt_nn : ∀ x, 0 ≤ n t x := hdef.2.1 t ht0.le htT
  have hnt_int : Integrable (n t) := h.integrable ht0.le htT
  have hnt_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n t x) := h.integrable_secondMoment ht0.le htT
  let ρ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ (n t p.1 * n t p.2) / M ^ 2
  have hρ_nn : ∀ p, 0 ≤ ρ p := fun p ↦
    div_nonneg (mul_nonneg (hnt_nn p.1) (hnt_nn p.2)) (sq_nonneg M)
  have hρ_int : Integrable ρ (volume.prod volume) := (hnt_int.mul_prod hnt_int).div_const (M ^ 2)
  have hρ_meas : Measurable (fun p ↦ ENNReal.ofReal (ρ p)) := by
    have hcont : Continuous ρ :=
      (((hdef.2.2.1 t ht0 htT).1.continuous.comp continuous_fst).mul
        ((hdef.2.2.1 t ht0 htT).1.continuous.comp continuous_snd)).div_const (M ^ 2)
    exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
  let ν : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (ρ p))
  have hν_univ : ν univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn)]
    have hint_ρ : ∫ p, ρ p ∂(volume.prod volume) = 1 := by
      rw [integral_prod _ hρ_int]
      simp only [ρ, integral_div, integral_const_mul, integral_mul_const, ← totalMass_def, hMt]
      field_simp [hM.ne']
    rw [hint_ρ, ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hlt_top : ∀ᵐ p ∂(volume.prod volume), ENNReal.ofReal (ρ p) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hfi : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.1 - p.2‖ ^ 2) ν := by
    rw [integrable_withDensity_iff hρ_meas hlt_top]
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (2 / M ^ 2) * ((‖p.1‖ ^ 2 * n t p.1) * n t p.2 + n t p.1 * (‖p.2‖ ^ 2 * n t p.2)))
        (volume.prod volume) :=
      ((hnt_mom.mul_prod hnt_int).add (hnt_int.mul_prod hnt_mom)).const_mul (2 / M ^ 2)
    refine hdom.mono'
      ((((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable).mul
        (ENNReal.measurable_toReal.comp hρ_meas).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [ENNReal.toReal_ofReal (hρ_nn p), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (hρ_nn p))]
    have htri : ‖p.1 - p.2‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
      have h0 := norm_sub_le p.1 p.2
      nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖), norm_nonneg (p.1 - p.2)]
    have hmul := mul_le_mul_of_nonneg_right htri (hρ_nn p)
    exact hmul.trans_eq (by dsimp [ρ]; ring)
  have hgi : Integrable (psiProfile α ∘
      fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.1 - p.2‖ ^ 2) ν := by
    rw [integrable_withDensity_iff hρ_meas hlt_top]
    have hpsi_m : AEStronglyMeasurable
        (psiProfile α ∘ fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖p.1 - p.2‖ ^ 2) (volume.prod volume) :=
      (((continuous_gProfile hα.le).comp (continuous_fst.sub continuous_snd).norm).neg
        |>.aestronglyMeasurable).congr (Eventually.of_forall fun p ↦ by
          simp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply, psiProfile_def,
            sqrt_sq (norm_nonneg _)])
    refine hρ_int.mono'
      (hpsi_m.mul (ENNReal.measurable_toReal.comp hρ_meas).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Function.comp_apply, psiProfile_def, sqrt_sq (norm_nonneg _),
      ENNReal.toReal_ofReal (hρ_nn p), Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (gProfile_pos hα.le _).le, abs_of_nonneg (hρ_nn p)]
    exact mul_le_of_le_one_left (hρ_nn p) (gProfile_le_one hα.le _)
  have hjensen := (concaveOn_psiProfile hα.le).le_map_integral
    (continuousOn_psiProfile hα.le) isClosed_Ici
    (Eventually.of_forall fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      sq_nonneg ‖p.1 - p.2‖) hfi hgi
  have hlhs_eq : (∫ p, psiProfile α (‖p.1 - p.2‖ ^ 2) ∂ν) =
      -(1 / M ^ 2) * ∫ x, ∫ y, gProfile α ‖x - y‖ * (n t x * n t y) := by
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hlt_top]
    have hprod_g : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        gProfile α ‖p.1 - p.2‖ * (n t p.1 * n t p.2)) (volume.prod volume) :=
      (hnt_int.mul_prod hnt_int).mono'
        (((continuous_gProfile hα.le).comp (continuous_fst.sub continuous_snd).norm
          |>.aestronglyMeasurable).mul (hnt_int.aestronglyMeasurable.comp_fst.mul
            hnt_int.aestronglyMeasurable.comp_snd))
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (gProfile_pos hα.le _).le (mul_nonneg (hnt_nn p.1) (hnt_nn p.2)))]
          exact mul_le_of_le_one_left (mul_nonneg (hnt_nn p.1) (hnt_nn p.2))
            (gProfile_le_one hα.le _))
    calc (∫ p, (ENNReal.ofReal (ρ p)).toReal • psiProfile α (‖p.1 - p.2‖ ^ 2)
            ∂(volume.prod volume))
        = ∫ p, (-(1 / M ^ 2)) * (gProfile α ‖p.1 - p.2‖ * (n t p.1 * n t p.2))
            ∂(volume.prod volume) := by
            refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
            dsimp only
            rw [ENNReal.toReal_ofReal (hρ_nn p), smul_eq_mul, psiProfile_def,
              sqrt_sq (norm_nonneg _)]
            dsimp only [ρ]; ring
      _ = -(1 / M ^ 2) * ∫ x, ∫ y, gProfile α ‖x - y‖ * (n t x * n t y) := by
            rw [integral_const_mul, integral_prod _ hprod_g]
  have hrhs_eq : (∫ p, ‖p.1 - p.2‖ ^ 2 ∂ν) =
      (2 / M) * (secondMoment (n t) - M * ‖barycenter n₀‖ ^ 2) := by
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hlt_top]
    have hprod_d : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖p.1 - p.2‖ ^ 2 * (n t p.1 * n t p.2)) (volume.prod volume) :=
      (((hnt_mom.mul_prod hnt_int).add (hnt_int.mul_prod hnt_mom)).const_mul 2).mono'
        ((((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable).mul
          (hnt_int.aestronglyMeasurable.comp_fst.mul hnt_int.aestronglyMeasurable.comp_snd))
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (sq_nonneg _) (mul_nonneg (hnt_nn p.1) (hnt_nn p.2)))]
          have htri : ‖p.1 - p.2‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
            have h0 := norm_sub_le p.1 p.2
            nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖), norm_nonneg (p.1 - p.2)]
          have hnn := mul_nonneg (hnt_nn p.1) (hnt_nn p.2)
          dsimp only [Pi.add_apply]; nlinarith)
    calc (∫ p, (ENNReal.ofReal (ρ p)).toReal • ‖p.1 - p.2‖ ^ 2 ∂(volume.prod volume))
        = ∫ p, (1 / M ^ 2) * (‖p.1 - p.2‖ ^ 2 * (n t p.1 * n t p.2)) ∂(volume.prod volume) := by
            refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
            dsimp only
            rw [ENNReal.toReal_ofReal (hρ_nn p), smul_eq_mul]; dsimp only [ρ]; ring
      _ = (1 / M ^ 2) * ∫ x, ∫ y, ‖x - y‖ ^ 2 * (n t x * n t y) := by
            rw [integral_const_mul, integral_prod _ hprod_d]
      _ = (2 / M) * (secondMoment (n t) - M * ‖barycenter n₀‖ ^ 2) := by
            rw [double_integral_norm_sq_sub hnt_nn hnt_int hnt_mom (hMt.symm ▸ hM), hMt, hBt]
            field_simp [hM.ne']
  rw [hlhs_eq, hrhs_eq] at hjensen
  rw [(h.hasDerivAt_secondMoment hα ht0 htT).deriv]
  have hmul := mul_le_mul_of_nonneg_left hjensen (show 0 ≤ M ^ 2 / (2 * π) by positivity)
  have hsimp : M ^ 2 / (2 * π) * (-(1 / M ^ 2) * ∫ x, ∫ y, gProfile α ‖x - y‖ * (n t x * n t y)) =
      -(1 / (2 * π)) * ∫ x, ∫ y, gProfile α ‖x - y‖ * (n t x * n t y) := by
    field_simp [hM.ne', pi_pos.ne']
  linarith

/-- **Step 3 (Variance derivative)**: for `α > 0`, `M > 0`, and `0 < t < T`,
`V'(t) = M⁻¹ I'(t)`. -/
theorem IsPKSSolution.hasDerivAt_variance2D {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    (hM : 0 < totalMass n₀) {t : ℝ} (ht0 : 0 < t) (htT : ENNReal.ofReal t < T) :
    HasDerivAt (fun s ↦ variance2D (n s))
      ((totalMass n₀)⁻¹ * deriv (fun s ↦ secondMoment (n s)) t) t := by
  have hdef := isPKSSolution_def.mp h
  have hd_mom := h.hasDerivAt_secondMoment hα ht0 htT
  have hd_aff : HasDerivAt
      (fun s ↦ (totalMass n₀)⁻¹ * secondMoment (n s) - ‖barycenter n₀‖ ^ 2)
      ((totalMass n₀)⁻¹ * deriv (fun s ↦ secondMoment (n s)) t) t := by
    simpa only [hd_mom.deriv] using (hd_mom.const_mul (totalMass n₀)⁻¹).sub_const _
  obtain ⟨b, htb, hbT⟩ := exists_gt_of_ofReal_lt htT
  have hev : (fun s ↦ variance2D (n s)) =ᶠ[𝓝 t]
      fun s ↦ (totalMass n₀)⁻¹ * secondMoment (n s) - ‖barycenter n₀‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhds ht0 htb] with s hs
    have hsT : ENNReal.ofReal s < T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2.le) hbT
    rw [variance2D_eq_secondMoment_div_sub_norm_sq (hdef.2.1 s hs.1.le hsT)
      (h.integrable hs.1.le hsT) (h.integrable_secondMoment hs.1.le hsT)
      (by rw [h.totalMass_eq hα hs.1.le hsT]; exact hM.ne'),
      h.totalMass_eq hα hs.1.le hsT, h.barycenter_eq hα hs.1.le hsT, div_eq_inv_mul]
  exact hd_aff.congr_of_eventuallyEq hev

/-- **Step 3 (Variance differential inequality in `Ψ_α`)**: for `α > 0`, `M > 0`, and `0 < t < T`,
`V'(t) ≤ 4 + (M / (2π)) Ψ_α(2 V(t))`. -/
theorem IsPKSSolution.deriv_variance2D_le_psi {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    (hM : 0 < totalMass n₀) {t : ℝ} (ht0 : 0 < t) (htT : ENNReal.ofReal t < T) :
    deriv (fun s ↦ variance2D (n s)) t ≤
      4 + (totalMass n₀ / (2 * π)) * psiProfile α (2 * variance2D (n t)) := by
  have hdef := isPKSSolution_def.mp h
  rw [(h.hasDerivAt_variance2D hα hM ht0 htT).deriv]
  have hvar : (2 / totalMass n₀) * (secondMoment (n t) - totalMass n₀ * ‖barycenter n₀‖ ^ 2) =
      2 * variance2D (n t) := by
    rw [variance2D_eq_secondMoment_div_sub_norm_sq (hdef.2.1 t ht0.le htT)
      (h.integrable ht0.le htT) (h.integrable_secondMoment ht0.le htT)
      (by rw [h.totalMass_eq hα ht0.le htT]; exact hM.ne'),
      h.totalMass_eq hα ht0.le htT, h.barycenter_eq hα ht0.le htT]
    field_simp [hM.ne']
  have hle := mul_le_mul_of_nonneg_left (h.hasDerivAt_secondMoment_le hα hM ht0 htT)
    (inv_nonneg.mpr hM.le)
  rw [hvar] at hle
  refine hle.trans_eq ?_
  field_simp [hM.ne', pi_pos.ne']

/-- **Step 3 (Variance differential inequality in `g_α`)**: for `α > 0`, `M > 0`, and `0 < t < T`,
`V'(t) ≤ 4 - (M / (2π)) g_α(√(2 V(t)))`. -/
theorem IsPKSSolution.deriv_variance2D_le_gProfile {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    (hM : 0 < totalMass n₀) {t : ℝ} (ht0 : 0 < t) (htT : ENNReal.ofReal t < T) :
    deriv (fun s ↦ variance2D (n s)) t ≤
      4 - (totalMass n₀ / (2 * π)) * gProfile α (√(2 * variance2D (n t))) := by
  have hle := h.deriv_variance2D_le_psi hα hM ht0 htT
  rw [psiProfile_def] at hle
  linarith

/-- **Step 3 (Scaled variance differential inequality)**: for `α > 0`, `M > 0`, and `0 < t < T`,
`V'(t) ≤ 4 - (M / (2π)) g₁(√(2 α V(t)))`. -/
theorem IsPKSSolution.deriv_variance2D_le {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    (hM : 0 < totalMass n₀) {t : ℝ} (ht0 : 0 < t) (htT : ENNReal.ofReal t < T) :
    deriv (fun s ↦ variance2D (n s)) t ≤
      4 - (totalMass n₀ / (2 * π)) * gProfile 1 (√(2 * α * variance2D (n t))) := by
  have hdef := isPKSSolution_def.mp h
  have hle := h.deriv_variance2D_le_gProfile hα hM ht0 htT
  have hV_nn : 0 ≤ variance2D (n t) := variance2D_nonneg (hdef.2.1 t ht0.le htT)
  rw [gProfile_scaling hα.le, ← sqrt_mul hα.le,
    show α * (2 * variance2D (n t)) = 2 * α * variance2D (n t) by ring] at hle
  exact hle

/-- Universal upper bound on the variance growth rate: `V'(t) ≤ 4` for all `0 < t < T`. -/
theorem IsPKSSolution.deriv_variance2D_le_four {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    (hM : 0 < totalMass n₀) {t : ℝ} (ht0 : 0 < t) (htT : ENNReal.ofReal t < T) :
    deriv (fun s ↦ variance2D (n s)) t ≤ 4 := by
  have hle := h.deriv_variance2D_le hα hM ht0 htT
  have hpos : 0 < (totalMass n₀ / (2 * π)) * gProfile 1 (√(2 * α * variance2D (n t))) :=
    mul_pos (div_pos hM (by positivity)) (gProfile_pos zero_le_one _)
  linarith

/-! ### Limiting case `α = 0` virial blow-up bound -/

/-- Exact linear evolution of the variance in the limiting case `α = 0`: if `V` is continuous on
`[0, T)` and satisfies `V'(t) = 4 (1 - M / (8π))` on `(0, T)`, then
`V(t) = V(0) + 4 (1 - M / (8π)) t` for all `0 ≤ t < T`. -/
theorem alpha_zero_variance_eq {M : ℝ} {T : ENNReal} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V {t | 0 ≤ t ∧ ENNReal.ofReal t < T})
    (hV_deriv : ∀ t, 0 < t → ENNReal.ofReal t < T →
      HasDerivAt V (4 * (1 - M / (8 * π))) t)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < T) :
    V t = V 0 + 4 * (1 - M / (8 * π)) * t := by
  let W : ℝ → ℝ := fun s ↦ V s - (V 0 + 4 * (1 - M / (8 * π)) * s)
  have hW_cont : ContinuousOn W {s | 0 ≤ s ∧ ENNReal.ofReal s < T} :=
    hV_cont.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
  have hW_deriv : ∀ s, 0 < s → ENNReal.ofReal s < T → HasDerivAt W 0 s := fun s hs0 hsT ↦ by
    have hlin : HasDerivAt (fun r ↦ V 0 + 4 * (1 - M / (8 * π)) * r)
        (4 * (1 - M / (8 * π))) s := by
      simpa only [mul_one] using
        ((hasDerivAt_id' s).const_mul (4 * (1 - M / (8 * π)))).const_add (V 0)
    simpa only [sub_self] using (hV_deriv s hs0 hsT).fun_sub hlin
  have hW0 := eq_at_zero_of_hasDerivAt_zero hW_cont hW_deriv ht0 htT
  dsimp only [W] at hW0
  linarith

/-- Finite-time blow-up bound for the limiting `α = 0` virial equation: if `V` is continuous and
nonnegative on `[0, T)`, `V'(t) = 4 (1 - M / (8π))` on `(0, T)`, and `M > 8π`, then
`T ≤ ENNReal.ofReal (2π V(0) / (M - 8π)) < ⊤`. -/
theorem alpha_zero_virial_blowup_bound {M : ℝ} {T : ENNReal} {V : ℝ → ℝ}
    (hM : 8 * π < M)
    (hV_cont : ContinuousOn V {t | 0 ≤ t ∧ ENNReal.ofReal t < T})
    (hV_nn : ∀ t, 0 ≤ t → ENNReal.ofReal t < T → 0 ≤ V t)
    (hV_deriv : ∀ t, 0 < t → ENNReal.ofReal t < T →
      HasDerivAt V (4 * (1 - M / (8 * π))) t) :
    T ≤ ENNReal.ofReal (2 * π * V 0 / (M - 8 * π)) ∧ T < ⊤ := by
  have hT_le : T ≤ ENNReal.ofReal (2 * π * V 0 / (M - 8 * π)) := by
    by_contra hlt
    push Not at hlt
    have hTpos : 0 < T := lt_of_le_of_lt (bot_le : (0 : ENNReal) ≤ _) hlt
    have hV0_nn : 0 ≤ V 0 := hV_nn 0 le_rfl (by simpa using hTpos)
    set tstar : ℝ := 2 * π * V 0 / (M - 8 * π)
    have htstar_nn : 0 ≤ tstar := div_nonneg (by positivity) (by linarith)
    obtain ⟨t, htstar_lt, htT⟩ := exists_gt_of_ofReal_lt hlt
    have ht0 : 0 ≤ t := htstar_nn.trans htstar_lt.le
    have hVt_nn : 0 ≤ V t := hV_nn t ht0 htT
    rw [alpha_zero_variance_eq hV_cont hV_deriv ht0 htT] at hVt_nn
    have hneg : V 0 + 4 * (1 - M / (8 * π)) * t < 0 := by
      have hrate : 4 * (1 - M / (8 * π)) = -((M - 8 * π) / (2 * π)) := by
        field_simp [pi_pos.ne']; ring
      have hmul : (M - 8 * π) / (2 * π) * tstar < (M - 8 * π) / (2 * π) * t :=
        mul_lt_mul_of_pos_left htstar_lt (div_pos (by linarith) (by positivity))
      have hcancel : (M - 8 * π) / (2 * π) * tstar = V 0 := by
        dsimp only [tstar]; field_simp [pi_pos.ne', (sub_pos.mpr hM).ne']
      rw [hrate]; linarith
    linarith
  exact ⟨hT_le, lt_of_le_of_lt hT_le ENNReal.ofReal_lt_top⟩

/-- Comparison between the variance and second-moment `α = 0` blow-up time bounds:
`T*_v = 2π V₂(n₀) / (M - 8π) ≤ 2π I(0) / (M (M - 8π)) = T*_m`, with exact difference
`T*_v - T*_m = -2π ‖B₀‖² / (M - 8π)`. -/
theorem alpha_zero_time_bound_variance_le_moment {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_int : Integrable n₀)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) (hM : 8 * π < totalMass n₀) :
    2 * π * variance2D n₀ / (totalMass n₀ - 8 * π) ≤
      2 * π * secondMoment n₀ / (totalMass n₀ * (totalMass n₀ - 8 * π)) ∧
    2 * π * variance2D n₀ / (totalMass n₀ - 8 * π) -
      2 * π * secondMoment n₀ / (totalMass n₀ * (totalMass n₀ - 8 * π)) =
      -(2 * π * ‖barycenter n₀‖ ^ 2) / (totalMass n₀ - 8 * π) := by
  have hMpos : 0 < totalMass n₀ := lt_trans (by positivity) hM
  have hdiff : 2 * π * variance2D n₀ / (totalMass n₀ - 8 * π) -
      2 * π * secondMoment n₀ / (totalMass n₀ * (totalMass n₀ - 8 * π)) =
      -(2 * π * ‖barycenter n₀‖ ^ 2) / (totalMass n₀ - 8 * π) := by
    rw [variance2D_eq_secondMoment_div_sub_norm_sq hn₀_nn hn₀_int hn₀_mom hMpos.ne']
    field_simp [hMpos.ne', (sub_pos.mpr hM).ne']; ring
  refine ⟨?_, hdiff⟩
  have hnonpos : -(2 * π * ‖barycenter n₀‖ ^ 2) / (totalMass n₀ - 8 * π) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by linarith)
  linarith

end Papers.arxiv_2506_19582

end
