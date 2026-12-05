module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Marijan Marković, "A condition equivalent to the Hölder
   continuity of harmonic functions on unbounded Lipschitz domains",
   arXiv:2507.14511 (v1, 2025-07-19), https://arxiv.org/abs/2507.14511v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2507_14511/README.md. -/

public import PaperLib.Analysis.Holder.LipAlphaExtension.Criterion
public import Papers.arxiv_2507_14511.EpigraphDistance

import PaperLib.Analysis.Harmonic.GradientDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Strict Epigraphs as $\mathrm{Lip}_\alpha$-Extension Domains

This module establishes that the strict epigraph
$E_\Psi = \{x = (x', x_N) \in \mathbb{R}^N : x_N > \Psi(x')\}$ of any $L$-Lipschitz function
$\Psi : \mathbb{R}^n \to \mathbb{R}$ ($N = n + 1 \ge 1$) satisfies the Gehring--Martio curve
integral condition and is therefore a $\mathrm{Lip}_\alpha$-extension domain for every
$\alpha \in (0, 1)$, and specializes the gradient-to-global-Hölder proposition to such domains.

## Main declarations

* `Papers.arxiv_2507_14511.rectifiableDensityIntegral_verticalShift_le`: arclength
  curve-integral estimate along a vertical shift $t \mapsto x + (t \lambda)\mathbf{e}_N$ inside
  $E_\Psi$, bounded by $((\cos(\arctan L))^{\alpha - 1} / \alpha) \lambda^\alpha$.
* `Papers.arxiv_2507_14511.rectifiableDensityIntegral_horizontalSegment_le`: arclength
  curve-integral estimate along the height-equalized horizontal segment $[x_\lambda, y_{\lambda'}]$
  under the repaired threshold $(1 + 2L)\|x - y\| \le \min\{\lambda, \lambda'\}$, bounded by
  $\|x - y\|^\alpha$.
* `Papers.arxiv_2507_14511.hasGehringMartioCurveBound_strictEpigraph`: explicit Gehring--Martio
  curve bound on `strictEpigraph Ψ` with constant
  $C_D = ((\cos(\arctan L))^{\alpha - 1} / \alpha)(4L + 3) + 1$.
* `Papers.arxiv_2507_14511.isLipAlphaExtensionDomain_strictEpigraph`: every `strictEpigraph Ψ`
  of a Lipschitz function $\Psi$ is a `Metric.IsLipAlphaExtensionDomain` for every
  $\alpha \in (0, 1)$.
* `Papers.arxiv_2507_14511.abs_sub_le_of_hasGehringMartioCurveBound_of_norm_gradient_le`:
  gradient-to-global-Hölder bound under `Metric.HasGehringMartioCurveBound`, deriving $0 \le C_f$
  internally.
* `Papers.arxiv_2507_14511.epigraph_gradient_bound_to_global_holder`: gradient-to-global-Hölder
  proposition on any `Metric.IsLipAlphaExtensionDomain` without an external nonnegativity binder on
  $C_f$.
* `Papers.arxiv_2507_14511.strictEpigraph_gradient_bound_to_global_holder`: specialization of the
  gradient-to-global-Hölder bound to `strictEpigraph Ψ` with the explicit constant $C_D$.
* `Papers.arxiv_2507_14511.exists_strictEpigraph_lipAlphaExtensionDomain_gradient_witness`:
  concrete $2$-dimensional non-vacuity witness on $\Psi(t) = |t_0|/2$ and $f(x) = \sqrt{x_1}$ for
  $\alpha = 1/2$.

## Source correspondence

Corresponds to `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`):

* Section 2, proof of `\label{TH.MAIN}` (Part III, lines 462--497) and Section 2 remark
  (lines 512--542): `Papers.arxiv_2507_14511.rectifiableDensityIntegral_verticalShift_le`,
  `Papers.arxiv_2507_14511.rectifiableDensityIntegral_horizontalSegment_le`,
  `Papers.arxiv_2507_14511.hasGehringMartioCurveBound_strictEpigraph`,
  `Papers.arxiv_2507_14511.isLipAlphaExtensionDomain_strictEpigraph`.
* Section 2, Proposition (lines 543--554, referencing `\label{EQ.CD}`):
  `Papers.arxiv_2507_14511.abs_sub_le_of_hasGehringMartioCurveBound_of_norm_gradient_le`,
  `Papers.arxiv_2507_14511.epigraph_gradient_bound_to_global_holder`,
  `Papers.arxiv_2507_14511.strictEpigraph_gradient_bound_to_global_holder`.
* Concrete $2$-dimensional witness verifying joint consistency of the hypotheses:
  `Papers.arxiv_2507_14511.exists_strictEpigraph_lipAlphaExtensionDomain_gradient_witness`.

## Formalization Notes

In `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`, Section 2, lines 466--474), the un-repaired
vertical offset $\min\{\lambda, \lambda'\} = (1 + L)|x - y|$ does not guarantee
$d(z, \partial E_\Psi) \ge |x - y|$ along $[x_\lambda, y_{\lambda'}]$ in dimensions $N \ge 3$ for
large $L$ (as witnessed in `EpigraphDistance.lean`). Increasing the offset threshold to
$(1 + 2L)\|x - y\| \le \min\{\lambda, \lambda'\}$ restores the unit-scale boundary distance lower
bound on $[x_\lambda, y_{\lambda'}]$ and yields the explicit Gehring--Martio constant
$((\cos(\arctan L))^{\alpha - 1} / \alpha)(4L + 3) + 1$ in
`Papers.arxiv_2507_14511.hasGehringMartioCurveBound_strictEpigraph`.
-/

public section

namespace Papers.arxiv_2507_14511

open Filter MeasureTheory Metric PaperLib.Metric Real Set TauCeti InnerProductSpace
open scoped ENNReal Gradient NNReal

/-! ### 1. Vertical-Shift and Horizontal-Segment Curve Integrals -/

section CurveIntegrals

/-- **Vertical-shift curve integral bound**: for an $L$-Lipschitz function $\Psi$, a point
$x \in E_\Psi$, $\lambda \ge 0$, and $\alpha \in (0, 1)$, the vertical segment
$\gamma(t) = x + (t\lambda)\mathbf{e}_N$ joins $x$ to $x_\lambda$ inside $E_\Psi$ with bounded
variation on $[0, 1]$ and satisfies
$$\int_\gamma \mathrm{infDist}(z, \partial E_\Psi)^{\alpha - 1}\,ds \le
  \frac{(\cos(\arctan L))^{\alpha - 1}}{\alpha} \lambda^\alpha.$$ -/
theorem rectifiableDensityIntegral_verticalShift_le {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ)
    {lam : ℝ} (hlam : 0 ≤ lam) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsCurveJoining (fun t ↦ verticalShift n x (t * lam)) x (verticalShift n x lam) ∧
      BoundedVariationOn (fun t ↦ verticalShift n x (t * lam)) (Icc 0 1) ∧
      MapsTo (fun t ↦ verticalShift n x (t * lam)) (Icc 0 1) (strictEpigraph Ψ) ∧
      rectifiableDensityIntegral
          (fun z ↦ infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1))
          (fun t ↦ verticalShift n x (t * lam)) 0 1 ≤
        ((Real.cos (Real.arctan (L : ℝ))) ^ (α - 1) / α) * lam ^ α := by
  let y : EuclideanSpace ℝ (Fin (n + 1)) := verticalShift n x lam
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ verticalShift n x (t * lam)
  have hγ_eq : γ = AffineMap.lineMap (k := ℝ) x y := by
    ext t
    simp only [γ, y, verticalShift_def, AffineMap.lineMap_apply_module', add_sub_cancel_left,
      smul_smul]
    exact add_comm _ _
  have hseg := isGeodesicSegment_lineMap
    (V := EuclideanSpace ℝ (Fin (n + 1))) (P := EuclideanSpace ℝ (Fin (n + 1))) x y
  have hjoin : IsCurveJoining γ x y := hγ_eq ▸ hseg.isCurveJoining
  have hbv : BoundedVariationOn γ (Icc 0 1) := by
    rw [BoundedVariationOn, hγ_eq, hseg.eVariationOn_eq]
    exact edist_ne_top x y
  have hmaps : MapsTo γ (Icc 0 1) (strictEpigraph Ψ) := fun t ht ↦
    verticalShift_mem_strictEpigraph hx (mul_nonneg ht.1 hlam)
  refine ⟨hjoin, hbv, hmaps, ?_⟩
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hγ_const : γ = fun _ ↦ x := by
      ext t i
      simp [γ]
    have hvar0 : eVariationOn γ (Icc 0 1) = 0 := by
      rw [hγ_const]
      exact eVariationOn.constant_on fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ ↦ ha.symm.trans hb
    rw [rectifiableDensityIntegral_eq_integral _ zero_le_one hbv, hvar0, ENNReal.toReal_zero,
      intervalIntegral.integral_same, Real.zero_rpow hα₀.ne', mul_zero]
  · have hdist_xy : dist x y = lam := by
      dsimp only [y]
      rw [dist_comm, dist_verticalShift_self, abs_of_nonneg hlam]
    have hvar_eq : eVariationOn γ (Icc 0 1) = ENNReal.ofReal lam := by
      rw [hγ_eq, hseg.eVariationOn_eq, edist_dist, hdist_xy]
    have hL_eq : (eVariationOn γ (Icc 0 1)).toReal = lam := by
      rw [hvar_eq, ENNReal.toReal_ofReal hlam]
    have hnp : EqOn (fun s ↦ verticalShift n x s) (naturalParameterization γ (Icc 0 1) 0)
        (Icc 0 lam) := by
      rw [← hL_eq]
      refine hbv.eqOn_naturalParameterization hjoin.continuousOn zero_le_one fun t ht ↦ ?_
      have hsub : Icc (0 : ℝ) 1 ∩ Icc 0 t = Icc 0 t :=
        inter_eq_right.mpr (Icc_subset_Icc_right ht.2)
      have hvar_t : variationOnFromTo γ (Icc 0 1) 0 t = t * lam := by
        rw [variationOnFromTo.eq_of_le _ _ ht.1, hsub, hγ_eq,
          hseg.eVariationOn_eq_edist (left_mem_Icc.mpr zero_le_one) ht ht.1,
          hseg.source, edist_dist, hseg.dist_source_apply ht, hdist_xy,
          ENNReal.toReal_ofReal (mul_nonneg ht.1 hlam)]
      rw [Function.comp_apply, hvar_t]
    let d₀ : ℝ := infDist x (frontier (strictEpigraph Ψ))
    have hd₀_pos : 0 < d₀ := infDist_frontier_strictEpigraph_pos hΨ.continuous hx
    let c : ℝ := Real.cos (Real.arctan (L : ℝ))
    have hc_pos : 0 < c := Real.cos_arctan_pos _
    have hpt : ∀ s ∈ Icc 0 lam,
        infDist (naturalParameterization γ (Icc 0 1) 0 s) (frontier (strictEpigraph Ψ)) ^ (α - 1) ≤
          c ^ (α - 1) * (d₀ + s) ^ (α - 1) := by
      intro s hs
      rw [← hnp hs]
      have hdist_s := cos_arctan_mul_le_infDist_frontier_verticalShift hΨ hx hs.1
      have hpos_s : 0 < (d₀ + s) * c := mul_pos (add_pos_of_pos_of_nonneg hd₀_pos hs.1) hc_pos
      have hmul_s : (d₀ + s) * c ≤
          infDist (verticalShift n x s) (frontier (strictEpigraph Ψ)) := by
        simpa only [d₀, c, add_mul] using hdist_s
      have hrpow := Real.rpow_le_rpow_of_nonpos hpos_s hmul_s (sub_nonpos.mpr hα₁.le)
      rwa [Real.mul_rpow (add_pos_of_pos_of_nonneg hd₀_pos hs.1).le hc_pos.le, mul_comm] at hrpow
    have hint_lhs : IntervalIntegrable
        (fun s ↦ infDist (naturalParameterization γ (Icc 0 1) 0 s)
          (frontier (strictEpigraph Ψ)) ^ (α - 1))
        volume 0 lam := by
      rw [← hL_eq]
      exact intervalIntegrable_comp_naturalParameterization zero_le_one hjoin.continuousOn hbv
        ((continuousOn_infDist_frontier_rpow (isOpen_strictEpigraph hΨ.continuous)
          (frontier_strictEpigraph_nonempty hΨ.continuous) (α - 1)).mono hmaps.image_subset)
    have hint_rhs : IntervalIntegrable (fun s ↦ c ^ (α - 1) * (d₀ + s) ^ (α - 1))
        volume 0 lam := by
      have hcont : ContinuousOn (fun s ↦ c ^ (α - 1) * (d₀ + s) ^ (α - 1)) (uIcc 0 lam) := by
        rw [uIcc_of_le hlam]
        refine continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
          fun s hs ↦ Or.inl ?_)
        change d₀ + s ≠ 0
        linarith [hd₀_pos, hs.1]
      exact hcont.intervalIntegrable
    have hmono : ∫ s in (0 : ℝ)..lam,
          infDist (naturalParameterization γ (Icc 0 1) 0 s)
            (frontier (strictEpigraph Ψ)) ^ (α - 1) ≤
        c ^ (α - 1) * ∫ s in (0 : ℝ)..lam, (d₀ + s) ^ (α - 1) := by
      calc
        ∫ s in (0 : ℝ)..lam,
            infDist (naturalParameterization γ (Icc 0 1) 0 s)
              (frontier (strictEpigraph Ψ)) ^ (α - 1)
            ≤ ∫ s in (0 : ℝ)..lam, c ^ (α - 1) * (d₀ + s) ^ (α - 1) :=
          intervalIntegral.integral_mono_on hlam hint_lhs hint_rhs hpt
        _ = c ^ (α - 1) * ∫ s in (0 : ℝ)..lam, (d₀ + s) ^ (α - 1) :=
          intervalIntegral.integral_const_mul _ _
    have hderiv : ∀ s ∈ uIcc 0 lam,
        HasDerivAt (fun τ : ℝ ↦ (d₀ + τ) ^ α / α) ((d₀ + s) ^ (α - 1)) s := by
      intro s hs
      rw [uIcc_of_le hlam] at hs
      have hpos : 0 < d₀ + s := add_pos_of_pos_of_nonneg hd₀_pos hs.1
      have h1 := ((hasDerivAt_id s).const_add d₀).rpow_const (p := α) (Or.inl hpos.ne')
      have h2 := h1.div_const α
      simpa [mul_div_cancel_left₀ _ hα₀.ne'] using h2
    have hint_pow : IntervalIntegrable (fun s : ℝ ↦ (d₀ + s) ^ (α - 1)) volume 0 lam := by
      have hcont : ContinuousOn (fun s : ℝ ↦ (d₀ + s) ^ (α - 1)) (uIcc 0 lam) := by
        rw [uIcc_of_le hlam]
        exact (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
          Or.inl (by change d₀ + s ≠ 0; linarith [hd₀_pos, hs.1])
      exact hcont.intervalIntegrable
    have hftc : ∫ s in (0 : ℝ)..lam, (d₀ + s) ^ (α - 1) = ((d₀ + lam) ^ α - d₀ ^ α) / α := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_pow]
      simp [sub_div]
    have hrpow_sub : (d₀ + lam) ^ α - d₀ ^ α ≤ lam ^ α := by
      have h1 := Real.rpow_add_le_add_rpow hd₀_pos.le hlam hα₀.le hα₁.le
      linarith
    rw [rectifiableDensityIntegral_eq_integral _ zero_le_one hbv, hL_eq]
    calc
      ∫ s in (0 : ℝ)..lam,
          infDist (naturalParameterization γ (Icc 0 1) 0 s)
            (frontier (strictEpigraph Ψ)) ^ (α - 1)
          ≤ c ^ (α - 1) * ∫ s in (0 : ℝ)..lam, (d₀ + s) ^ (α - 1) := hmono
      _ = c ^ (α - 1) * (((d₀ + lam) ^ α - d₀ ^ α) / α) := by rw [hftc]
      _ ≤ c ^ (α - 1) * (lam ^ α / α) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow_sub hα₀.le)
            (Real.rpow_nonneg hc_pos.le _)
      _ = (c ^ (α - 1) / α) * lam ^ α := by ring

/-- **Horizontal-segment curve integral bound**: for an $L$-Lipschitz function $\Psi$, points
$x, y \in E_\Psi$, height-equalizing shifts $x_N + \lambda = y_N + \lambda'$ with
$(1 + 2L)\|x - y\| \le \min\{\lambda, \lambda'\}$, and $\alpha < 1$, the affine segment
$[x_\lambda, y_{\lambda'}]$ joins $x_\lambda$ to $y_{\lambda'}$ inside $E_\Psi$ with bounded
variation on $[0, 1]$ and satisfies
$$\int_{[x_\lambda, y_{\lambda'}]} \mathrm{infDist}(z, \partial E_\Psi)^{\alpha - 1}\,ds
  \le \|x - y\|^\alpha.$$ -/
theorem rectifiableDensityIntegral_horizontalSegment_le {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ)
    (hy : y ∈ strictEpigraph Ψ) {lam lam' : ℝ}
    (heq : epigraphLast n x + lam = epigraphLast n y + lam')
    (hoff : (1 + 2 * (L : ℝ)) * ‖x - y‖ ≤ min lam lam')
    {α : ℝ} (hα₁ : α < 1) :
    IsCurveJoining (AffineMap.lineMap (k := ℝ)
        (verticalShift n x lam) (verticalShift n y lam'))
        (verticalShift n x lam) (verticalShift n y lam') ∧
      BoundedVariationOn (AffineMap.lineMap (k := ℝ)
        (verticalShift n x lam) (verticalShift n y lam')) (Icc 0 1) ∧
      MapsTo (AffineMap.lineMap (k := ℝ)
        (verticalShift n x lam) (verticalShift n y lam')) (Icc 0 1) (strictEpigraph Ψ) ∧
      rectifiableDensityIntegral
          (fun z ↦ infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1))
          (AffineMap.lineMap (k := ℝ) (verticalShift n x lam) (verticalShift n y lam')) 0 1 ≤
        ‖x - y‖ ^ α := by
  let z₁ := verticalShift n x lam
  let z₂ := verticalShift n y lam'
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := AffineMap.lineMap (k := ℝ) z₁ z₂
  have hseg := isGeodesicSegment_lineMap
    (V := EuclideanSpace ℝ (Fin (n + 1))) (P := EuclideanSpace ℝ (Fin (n + 1))) z₁ z₂
  have hjoin : IsCurveJoining γ z₁ z₂ := hseg.isCurveJoining
  have hbv : BoundedVariationOn γ (Icc 0 1) := by
    rw [BoundedVariationOn, hseg.eVariationOn_eq]
    exact edist_ne_top z₁ z₂
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ z₁ z₂ := fun t ht ↦
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring,
      by dsimp only [γ]; rw [AffineMap.lineMap_apply_module']; module⟩
  have hmaps : MapsTo γ (Icc 0 1) (strictEpigraph Ψ) := fun t ht ↦
    (norm_sub_le_infDist_frontier_on_segment_of_two_mul hΨ hx hy heq hoff
      (hseg_mem t ht)).1
  refine ⟨hjoin, hbv, hmaps, ?_⟩
  have hdist_le : dist z₁ z₂ ≤ ‖x - y‖ := by
    rw [← sq_le_sq₀ dist_nonneg (norm_nonneg _), dist_sq_eq_dist_sq_epigraphProj_add_sq]
    dsimp only [z₁, z₂]
    rw [epigraphProj_verticalShift, epigraphProj_verticalShift, epigraphLast_verticalShift,
      epigraphLast_verticalShift, heq, sub_self, zero_pow two_ne_zero, add_zero, ← dist_eq_norm]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (dist_epigraphProj_le n x y)
  rcases eq_or_ne x y with rfl | hxy
  · have hdist0 : dist z₁ z₂ = 0 := by
      have h0 : dist z₁ z₂ ≤ 0 := by simpa using hdist_le
      exact le_antisymm h0 dist_nonneg
    rw [rectifiableDensityIntegral_eq_integral _ zero_le_one hbv, hseg.eVariationOn_eq, edist_dist,
      hdist0, ENNReal.ofReal_zero, ENNReal.toReal_zero, intervalIntegral.integral_same]
    exact Real.rpow_nonneg (norm_nonneg _) α
  · have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    let ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun z ↦ infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1)
    have hρ_cont : ContinuousOn ρ (strictEpigraph Ψ) :=
      continuousOn_infDist_frontier_rpow (isOpen_strictEpigraph hΨ.continuous)
        (frontier_strictEpigraph_nonempty hΨ.continuous) (α - 1)
    have hρ_le : ∀ w ∈ γ '' Icc 0 1, ρ w ≤ ‖x - y‖ ^ (α - 1) := by
      rintro w ⟨t, ht, rfl⟩
      have hdist_w := (norm_sub_le_infDist_frontier_on_segment_of_two_mul hΨ hx hy heq hoff
        (hseg_mem t ht)).2
      exact Real.rpow_le_rpow_of_nonpos hnorm_pos hdist_w (sub_nonpos.mpr hα₁.le)
    calc
      rectifiableDensityIntegral ρ γ 0 1
          ≤ ‖x - y‖ ^ (α - 1) * (eVariationOn γ (Icc 0 1)).toReal :=
        rectifiableDensityIntegral_le_const_mul_length zero_le_one hjoin.continuousOn hbv
          (hρ_cont.mono hmaps.image_subset) hρ_le
      _ = ‖x - y‖ ^ (α - 1) * dist z₁ z₂ := by
        rw [hseg.eVariationOn_eq, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
      _ ≤ ‖x - y‖ ^ (α - 1) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hdist_le (Real.rpow_nonneg hnorm_pos.le _)
      _ = ‖x - y‖ ^ α := by
        rw [← Real.rpow_add_one hnorm_pos.ne' (α - 1), sub_add_cancel]

end CurveIntegrals

/-! ### 2. Gehring--Martio Curve Bound and $\mathrm{Lip}_\alpha$-Extension Property -/

section EpigraphExtensionDomain

/-- **Gehring--Martio curve bound for strict epigraphs**: for an $L$-Lipschitz function
$\Psi : \mathbb{R}^n \to \mathbb{R}$ and $\alpha \in (0, 1)$, `strictEpigraph Ψ` satisfies
`Metric.HasGehringMartioCurveBound (strictEpigraph Ψ) α C_D` with explicit constant
$C_D = ((\cos(\arctan L))^{\alpha - 1} / \alpha)(4L + 3) + 1$. -/
theorem hasGehringMartioCurveBound_strictEpigraph {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    HasGehringMartioCurveBound (strictEpigraph Ψ) α
      (((Real.cos (Real.arctan (L : ℝ))) ^ (α - 1) / α) * (4 * (L : ℝ) + 3) + 1) := by
  let K : ℝ := (Real.cos (Real.arctan (L : ℝ))) ^ (α - 1) / α
  let C_D : ℝ := K * (4 * (L : ℝ) + 3) + 1
  have hK_nn : 0 ≤ K :=
    div_nonneg (Real.rpow_nonneg (Real.cos_arctan_pos _).le _) hα₀.le
  have hCD_nn : 0 ≤ C_D := by
    have hL : 0 ≤ 4 * (L : ℝ) + 3 := by linarith [L.coe_nonneg]
    exact add_nonneg (mul_nonneg hK_nn hL) zero_le_one
  rw [hasGehringMartioCurveBound_iff]
  refine ⟨hCD_nn, fun x hx y hy ↦ ?_⟩
  let ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun z ↦ infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1)
  rcases eq_or_ne x y with rfl | hxy
  · have hbv0 : BoundedVariationOn (fun _ : ℝ ↦ x) (Icc 0 1) := by
      rw [BoundedVariationOn, eVariationOn.constant_on]
      · simp
      · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
        rfl
    have hvar0 : eVariationOn (fun _ : ℝ ↦ x) (Icc 0 1) = 0 :=
      eVariationOn.constant_on fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ ↦ ha.symm.trans hb
    refine ⟨fun _ ↦ x, ⟨continuousOn_const, rfl, rfl⟩, hbv0, fun _ _ ↦ hx, ?_⟩
    rw [rectifiableDensityIntegral_eq_integral ρ zero_le_one hbv0, hvar0, ENNReal.toReal_zero,
      intervalIntegral.integral_same, dist_self]
    exact mul_nonneg hCD_nn (Real.rpow_nonneg le_rfl α)
  · obtain ⟨lam, lam', hlam, hlam', heq, hmin, _, hrpow⟩ :=
      exists_verticalShift_pair_for_segment hxy (c := 1 + 2 * (L : ℝ)) (by linarith [L.coe_nonneg])
    have hoff : (1 + 2 * (L : ℝ)) * ‖x - y‖ ≤ min lam lam' := hmin.ge
    obtain ⟨h1_join, h1_bv, h1_maps, h1_int⟩ :=
      rectifiableDensityIntegral_verticalShift_le hΨ hx hlam.le hα₀ hα₁
    obtain ⟨h2_join, h2_bv, h2_maps, h2_int⟩ :=
      rectifiableDensityIntegral_horizontalSegment_le hΨ hx hy heq hoff hα₁
    obtain ⟨h3_fwd_join, h3_fwd_bv, h3_fwd_maps, h3_fwd_int⟩ :=
      rectifiableDensityIntegral_verticalShift_le hΨ hy hlam'.le hα₀ hα₁
    let γ₁ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ verticalShift n x (t * lam)
    let γ₂ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
      AffineMap.lineMap (k := ℝ) (verticalShift n x lam) (verticalShift n y lam')
    let γ₃_fwd : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ verticalShift n y (t * lam')
    let φ : ℝ → ℝ := fun t ↦ 1 - t
    let γ₃ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := γ₃_fwd ∘ φ
    have hφ_cont : ContinuousOn φ (Icc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn
    have hφ_anti : AntitoneOn φ (Icc 0 1) := fun _ _ _ _ hst ↦ by dsimp only [φ]; linarith
    have hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht ↦
      ⟨sub_nonneg.mpr ht.2, by dsimp only [φ]; linarith [ht.1]⟩
    have hφ_img : φ '' Icc (0 : ℝ) 1 = Icc 0 1 := by
      rw [hφ_cont.image_Icc_of_antitoneOn zero_le_one hφ_anti]
      norm_num [φ]
    have h3_join : IsCurveJoining γ₃ (verticalShift n y lam') y :=
      ⟨h3_fwd_join.continuousOn.comp hφ_cont hφ_maps,
        by simp [γ₃, φ, γ₃_fwd], by simp [γ₃, φ, γ₃_fwd]⟩
    have h3_bv : BoundedVariationOn γ₃ (Icc 0 1) := by
      rw [BoundedVariationOn]
      change eVariationOn (γ₃_fwd ∘ φ) (Icc 0 1) ≠ ⊤
      rw [eVariationOn.comp_eq_of_antitoneOn γ₃_fwd φ hφ_anti, hφ_img]
      exact h3_fwd_bv
    have h3_maps : MapsTo γ₃ (Icc 0 1) (strictEpigraph Ψ) := fun t ht ↦
      h3_fwd_maps (hφ_maps ht)
    have h3_int : rectifiableDensityIntegral ρ γ₃ 0 1 =
        rectifiableDensityIntegral ρ γ₃_fwd 0 1 :=
      rectifiableDensityIntegral_comp_of_antitoneOn ρ zero_le_one zero_le_one
        h3_fwd_join.continuousOn h3_fwd_bv hφ_cont hφ_anti (by norm_num [φ]) (by norm_num [φ])
    have hρ_cont : ContinuousOn ρ (strictEpigraph Ψ) :=
      continuousOn_infDist_frontier_rpow (isOpen_strictEpigraph hΨ.continuous)
        (frontier_strictEpigraph_nonempty hΨ.continuous) (α - 1)
    let γ₁₂ := curveConcat γ₁ γ₂
    have h12_join : IsCurveJoining γ₁₂ x (verticalShift n y lam') :=
      isCurveJoining_curveConcat h1_join h2_join
    have h12_maps : MapsTo γ₁₂ (Icc 0 1) (strictEpigraph Ψ) :=
      mapsTo_curveConcat h1_maps h2_maps
    obtain ⟨h12_bv, h12_int⟩ := boundedVariationOn_and_rectifiableDensityIntegral_curveConcat
      h1_join h2_join h1_bv h2_bv (hρ_cont.mono h1_maps.image_subset)
      (hρ_cont.mono h2_maps.image_subset)
    let γ := curveConcat γ₁₂ γ₃
    have hjoin : IsCurveJoining γ x y := isCurveJoining_curveConcat h12_join h3_join
    have hmaps : MapsTo γ (Icc 0 1) (strictEpigraph Ψ) := mapsTo_curveConcat h12_maps h3_maps
    obtain ⟨hbv, hint⟩ := boundedVariationOn_and_rectifiableDensityIntegral_curveConcat
      h12_join h3_join h12_bv h3_bv (hρ_cont.mono h12_maps.image_subset)
      (hρ_cont.mono h3_maps.image_subset)
    refine ⟨γ, hjoin, hbv, hmaps, ?_⟩
    have hrpow' := hrpow hα₀ hα₁
    have hc_eq : 2 * (1 + 2 * (L : ℝ)) + 1 = 4 * (L : ℝ) + 3 := by ring
    rw [hc_eq] at hrpow'
    calc
      rectifiableDensityIntegral ρ γ 0 1
          = (rectifiableDensityIntegral ρ γ₁ 0 1 + rectifiableDensityIntegral ρ γ₂ 0 1) +
              rectifiableDensityIntegral ρ γ₃ 0 1 := by rw [hint, h12_int]
      _ ≤ (K * lam ^ α + ‖x - y‖ ^ α) + K * lam' ^ α := by
        rw [h3_int]
        exact add_le_add (add_le_add h1_int h2_int) h3_fwd_int
      _ = K * (lam ^ α + lam' ^ α) + ‖x - y‖ ^ α := by ring
      _ ≤ K * ((4 * (L : ℝ) + 3) * ‖x - y‖ ^ α) + ‖x - y‖ ^ α := by
        gcongr
      _ = C_D * dist x y ^ α := by
        rw [dist_eq_norm]
        dsimp only [C_D]
        ring

/-- **Strict epigraphs of Lipschitz functions are $\mathrm{Lip}_\alpha$-extension domains**: for any
$L$-Lipschitz function $\Psi : \mathbb{R}^n \to \mathbb{R}$ and any $\alpha \in (0, 1)$,
`strictEpigraph Ψ` satisfies `Metric.IsLipAlphaExtensionDomain (strictEpigraph Ψ) α`. -/
theorem isLipAlphaExtensionDomain_strictEpigraph {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsLipAlphaExtensionDomain (strictEpigraph Ψ) α :=
  (isLipAlphaExtensionDomain_iff_exists_hasGehringMartioCurveBound
    (isOpen_strictEpigraph hΨ.continuous) (isConnected_strictEpigraph hΨ.continuous)
    (frontier_strictEpigraph_nonempty hΨ.continuous) hα₀ hα₁).mpr
    ⟨_, hasGehringMartioCurveBound_strictEpigraph hΨ hα₀ hα₁⟩

end EpigraphExtensionDomain

/-! ### 3. Gradient-to-Global-Hölder Proposition -/

section GradientToGlobalHolder

/-- **Gradient-to-global-Hölder estimate under the Gehring--Martio curve bound**: if an open set
$D \subseteq E$ in a finite-dimensional real inner product space has nonempty frontier and satisfies
`Metric.HasGehringMartioCurveBound D α C_D` with $0 < \alpha < 1$, and $f : E \to \mathbb{R}$ is
differentiable on $D$ with $\|\nabla f(z)\| \le C_f\,\mathrm{infDist}(z, \partial D)^{\alpha - 1}$
for all $z \in D$, then `Metric.IsGlobalHolderOn α f D` and
$|f(x) - f(y)| \le C_D C_f\,\mathrm{dist}(x, y)^\alpha$ for all $x, y \in D$. -/
theorem abs_sub_le_of_hasGehringMartioCurveBound_of_norm_gradient_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E}
    (hD_open : IsOpen D) (hfront : (frontier D).Nonempty) {α C_D : ℝ}
    (hGM : HasGehringMartioCurveBound D α C_D) (hα₀ : 0 < α) (hα₁ : α < 1) {f : E → ℝ}
    {C_f : ℝ} (hf_diff : DifferentiableOn ℝ f D)
    (hgrad : ∀ z ∈ D, ‖∇ f z‖ ≤ C_f * infDist z (frontier D) ^ (α - 1)) :
    IsGlobalHolderOn α f D ∧ ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ C_D * C_f * dist x y ^ α := by
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    simp at hfront
  obtain ⟨x₀, hx₀⟩ := hD_ne
  have hδ₀_pos : 0 < infDist x₀ (frontier D) :=
    Metric.infDist_frontier_pos_of_isOpen hD_open hfront hx₀
  have hrpow_pos : 0 < infDist x₀ (frontier D) ^ (α - 1) :=
    Real.rpow_pos_of_pos hδ₀_pos (α - 1)
  have hCf : 0 ≤ C_f := by
    have hle : 0 ≤ C_f * infDist x₀ (frontier D) ^ (α - 1) :=
      (norm_nonneg (∇ f x₀)).trans (hgrad x₀ hx₀)
    exact nonneg_of_mul_nonneg_left hle hrpow_pos
  have hf_bound : ∀ z ∈ D, ‖fderiv ℝ f z‖ ≤ C_f * infDist z (frontier D) ^ (α - 1) := by
    intro z hz
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    exact hgrad z hz
  exact ⟨(isGlobalHolderOn_of_hasGehringMartioCurveBound_of_norm_fderiv_le hD_open hfront hGM
      hα₀ hα₁ hf_diff hCf hf_bound).1,
    abs_sub_le_of_hasGehringMartioCurveBound_of_norm_fderiv_le hD_open hfront hGM
      hα₀ hα₁ hf_diff hCf hf_bound⟩

/-- **Gradient-to-global-Hölder proposition on $\mathrm{Lip}_\alpha$-extension domains**: if
$D \subseteq E$ is a $\mathrm{Lip}_\alpha$-extension domain ($0 < \alpha < 1$) in a
finite-dimensional real inner product space $E$, and $f : E \to \mathbb{R}$ is differentiable on
$D$ with $\|\nabla f(z)\| \le C_f\,\mathrm{infDist}(z, \partial D)^{\alpha - 1}$ for all
$z \in D$, then `Metric.IsGlobalHolderOn α f D` and there exists $C_D \ge 0$ satisfying
`Metric.HasGehringMartioCurveBound D α C_D` such that
$|f(x) - f(y)| \le C_D C_f\,\mathrm{dist}(x, y)^\alpha$ for all $x, y \in D$. -/
theorem epigraph_gradient_bound_to_global_holder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E} {α : ℝ}
    (hD : IsLipAlphaExtensionDomain D α) (hα₀ : 0 < α) (hα₁ : α < 1) {f : E → ℝ}
    {C_f : ℝ} (hf_diff : DifferentiableOn ℝ f D)
    (hgrad : ∀ z ∈ D, ‖∇ f z‖ ≤ C_f * infDist z (frontier D) ^ (α - 1)) :
    IsGlobalHolderOn α f D ∧
      ∃ C_D : ℝ, HasGehringMartioCurveBound D α C_D ∧
        ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ C_D * C_f * dist x y ^ α := by
  obtain ⟨C_D, hGM⟩ := (isLipAlphaExtensionDomain_iff_exists_hasGehringMartioCurveBound
    hD.isOpen hD.isConnected hD.frontier_nonempty hα₀ hα₁).mp hD
  obtain ⟨hglob, hbound⟩ := abs_sub_le_of_hasGehringMartioCurveBound_of_norm_gradient_le
    hD.isOpen hD.frontier_nonempty hGM hα₀ hα₁ hf_diff hgrad
  exact ⟨hglob, C_D, hGM, hbound⟩

/-- **Gradient-to-global-Hölder proposition on strict epigraphs**: for an $L$-Lipschitz function
$\Psi : \mathbb{R}^n \to \mathbb{R}$ and $\alpha \in (0, 1)$, if $f : \mathbb{R}^{n+1} \to
\mathbb{R}$ is differentiable on `strictEpigraph Ψ` and satisfies
$\|\nabla f(z)\| \le C_f\,\mathrm{infDist}(z, \partial E_\Psi)^{\alpha - 1}$ for all
$z \in E_\Psi$, then `Metric.IsGlobalHolderOn α f (strictEpigraph Ψ)` and for all
$x, y \in E_\Psi$,
$$|f(x) - f(y)| \le
  \left(\frac{(\cos(\arctan L))^{\alpha - 1}}{\alpha}(4L + 3) + 1\right) C_f \|x - y\|^\alpha.$$ -/
theorem strictEpigraph_gradient_bound_to_global_holder {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {C_f : ℝ} (hf_diff : DifferentiableOn ℝ f (strictEpigraph Ψ))
    (hgrad : ∀ z ∈ strictEpigraph Ψ,
      ‖∇ f z‖ ≤ C_f * infDist z (frontier (strictEpigraph Ψ)) ^ (α - 1)) :
    IsGlobalHolderOn α f (strictEpigraph Ψ) ∧
      ∀ x ∈ strictEpigraph Ψ, ∀ y ∈ strictEpigraph Ψ,
        |f x - f y| ≤
          (((Real.cos (Real.arctan (L : ℝ))) ^ (α - 1) / α) * (4 * (L : ℝ) + 3) + 1) *
            C_f * dist x y ^ α :=
  abs_sub_le_of_hasGehringMartioCurveBound_of_norm_gradient_le
    (isOpen_strictEpigraph hΨ.continuous) (frontier_strictEpigraph_nonempty hΨ.continuous)
    (hasGehringMartioCurveBound_strictEpigraph hΨ hα₀ hα₁) hα₀ hα₁ hf_diff hgrad

end GradientToGlobalHolder

/-! ### 4. Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Concrete $2$-dimensional non-vacuity witness**: on $\mathbb{R}^2$, the $(1/2)$-Lipschitz
map $\Psi(t) = |t_0| / 2$ yields a `Metric.IsLipAlphaExtensionDomain` for $\alpha = 1/2$, and
$f(x) = \sqrt{x_1}$ is differentiable on `strictEpigraph Ψ`, satisfies the gradient estimate
$\|\nabla f(z)\| \le C_f\,\mathrm{infDist}(z, \partial E_\Psi)^{-1/2}$ with $C_f = 1/2$, and is
globally $(1/2)$-Hölder on `strictEpigraph Ψ`, with both $\Psi$ and $f$ non-constant. -/
theorem exists_strictEpigraph_lipAlphaExtensionDomain_gradient_witness :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (C_f : ℝ),
      LipschitzWith (1 / 2) Ψ ∧
      (∃ t : EuclideanSpace ℝ (Fin 1), Ψ t ≠ Ψ 0) ∧
      IsLipAlphaExtensionDomain (strictEpigraph Ψ) (1 / 2) ∧
      DifferentiableOn ℝ f (strictEpigraph Ψ) ∧
      0 < C_f ∧
      (∀ z ∈ strictEpigraph Ψ,
        ‖∇ f z‖ ≤ C_f * infDist z (frontier (strictEpigraph Ψ)) ^ (1 / 2 - 1 : ℝ)) ∧
      IsGlobalHolderOn (1 / 2) f (strictEpigraph Ψ) ∧
      (∃ x ∈ strictEpigraph Ψ, ∃ y ∈ strictEpigraph Ψ, f x ≠ f y) := by
  let Ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ |t 0| / 2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sqrt (x 1)
  have hΨ_lip : LipschitzWith (1 / 2) Ψ := by
    refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
    have h0 : |t 0 - s 0| ≤ dist t s := by
      rw [dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (t - s) 0
    have h1 : |Ψ t - Ψ s| = |(|t 0| - |s 0|)| / 2 := by
      dsimp only [Ψ]
      rw [← sub_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [Real.dist_eq, h1]
    calc
      |(|t 0| - |s 0|)| / 2 ≤ |t 0 - s 0| / 2 :=
        div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) zero_le_two
      _ ≤ dist t s / 2 := div_le_div_of_nonneg_right h0 zero_le_two
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist t s := by norm_num [div_eq_mul_inv, mul_comm]
  have hΨ_nonconst : ∃ t : EuclideanSpace ℝ (Fin 1), Ψ t ≠ Ψ 0 := by
    refine ⟨EuclideanSpace.single 0 2, ?_⟩
    simp [Ψ]
  have hD_ext : IsLipAlphaExtensionDomain (strictEpigraph Ψ) (1 / 2) :=
    isLipAlphaExtensionDomain_strictEpigraph hΨ_lip (by norm_num) (by norm_num)
  have hz_pos : ∀ z ∈ strictEpigraph Ψ, 0 < z 1 := by
    intro z hz
    rw [mem_strictEpigraph_iff, epigraphLast_apply] at hz
    have hψ_nn : 0 ≤ Ψ (epigraphProj 1 z) := by
      dsimp only [Ψ]
      positivity
    change 0 < z (Fin.last 1)
    exact hψ_nn.trans_lt hz
  have hf_hasFDeriv : ∀ z ∈ strictEpigraph Ψ,
      HasFDerivAt f
        ((1 / (2 * Real.sqrt (z 1))) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z := by
    intro z hz
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.sqrt (hz_pos z hz).ne'
  have hf_diff : DifferentiableOn ℝ f (strictEpigraph Ψ) := fun z hz ↦
    (hf_hasFDeriv z hz).differentiableAt.differentiableWithinAt
  have hgrad : ∀ z ∈ strictEpigraph Ψ,
      ‖∇ f z‖ ≤ (1 / 2 : ℝ) * infDist z (frontier (strictEpigraph Ψ)) ^ (1 / 2 - 1 : ℝ) := by
    intro z hz
    have hz1 : 0 < z 1 := hz_pos z hz
    have hnorm_proj : ‖(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      simpa only [EuclideanSpace.coe_proj, Real.norm_eq_abs, one_mul] using
        PiLp.norm_apply_le w (1 : Fin 2)
    have hnorm_grad : ‖∇ f z‖ ≤ 1 / (2 * Real.sqrt (z 1)) := by
      rw [gradient, LinearIsometryEquiv.norm_map, (hf_hasFDeriv z hz).fderiv, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hnorm_proj
    have h_eq : 1 / (2 * Real.sqrt (z 1)) = (1 / 2 : ℝ) * (z 1) ^ (1 / 2 - 1 : ℝ) := by
      have hsqrt_eq : Real.sqrt (z 1) = (z 1) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (z 1)
      have hexp : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by ring
      rw [hexp, Real.rpow_neg hz1.le, ← hsqrt_eq]
      ring
    have hδ_pos : 0 < infDist z (frontier (strictEpigraph Ψ)) :=
      infDist_frontier_strictEpigraph_pos hΨ_lip.continuous hz
    have hδ_le : infDist z (frontier (strictEpigraph Ψ)) ≤ z 1 := by
      have h1 := infDist_frontier_strictEpigraph_le_sub hΨ_lip.continuous hz
      rw [epigraphLast_apply] at h1
      have hψ_nn : 0 ≤ Ψ (epigraphProj 1 z) := by
        dsimp only [Ψ]
        positivity
      change infDist z (frontier (strictEpigraph Ψ)) ≤ z (Fin.last 1)
      linarith
    have hrpow_le : (z 1) ^ (1 / 2 - 1 : ℝ) ≤
        infDist z (frontier (strictEpigraph Ψ)) ^ (1 / 2 - 1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hδ_pos hδ_le (by norm_num)
    calc
      ‖∇ f z‖ ≤ 1 / (2 * Real.sqrt (z 1)) := hnorm_grad
      _ = (1 / 2 : ℝ) * (z 1) ^ (1 / 2 - 1 : ℝ) := h_eq
      _ ≤ (1 / 2 : ℝ) * infDist z (frontier (strictEpigraph Ψ)) ^ (1 / 2 - 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
  have hf_glob : IsGlobalHolderOn (1 / 2) f (strictEpigraph Ψ) :=
    (strictEpigraph_gradient_bound_to_global_holder hΨ_lip (by norm_num) (by norm_num)
      hf_diff hgrad).1
  have hf_nonconst : ∃ x ∈ strictEpigraph Ψ, ∃ y ∈ strictEpigraph Ψ, f x ≠ f y := by
    let x : EuclideanSpace ℝ (Fin 2) := epigraphPoint 1 0 1
    let y : EuclideanSpace ℝ (Fin 2) := epigraphPoint 1 0 4
    have hxE : x ∈ strictEpigraph Ψ := by
      rw [mem_strictEpigraph_iff, epigraphProj_epigraphPoint, epigraphLast_epigraphPoint]
      simp [Ψ]
    have hyE : y ∈ strictEpigraph Ψ := by
      rw [mem_strictEpigraph_iff, epigraphProj_epigraphPoint, epigraphLast_epigraphPoint]
      simp [Ψ]
    have hx1 : x 1 = 1 := epigraphPoint_last 1 0 1
    have hy1 : y 1 = 4 := epigraphPoint_last 1 0 4
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨x, hxE, y, hyE, ?_⟩
    simp only [f, hx1, hy1, Real.sqrt_one, h4]
    norm_num
  exact ⟨Ψ, f, 1 / 2, hΨ_lip, hΨ_nonconst, hD_ext, hf_diff, by norm_num, hgrad, hf_glob,
    hf_nonconst⟩

end NonVacuityWitness

end Papers.arxiv_2507_14511

end
