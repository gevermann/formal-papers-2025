module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Mokanu, "On ergodic property of some
   Lévy-type processes in $\mathbb{R}^d$", arXiv:2509.19177v1, https://arxiv.org/abs/2509.19177.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.19177/README.md.
-/

public import Papers.arxiv_2509_19177.ExampleTwoConeAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.LiminfLimsup

/-!
# Example 4.2 (Part II): $\alpha$-Stable Asymptotic Ratios, Symbol Conditions, and Rates

This module completes Example 4.2 (Section 4) of Yana Mokanu, *On ergodic property of some
Lévy-type processes in $\mathbb{R}^d$* (`arXiv:2509.19177v1`), establishing asymptotic tail-to-drift
ratios, standing pseudo-differential symbol conditions `(A1')` and `(A1'')`, and Foster–Lyapunov
generator inequalities across all three stability regimes:

- **Supercritical regime ($1 < \alpha < 2$)**: `cBig_skewCone_gt_one`, `cLarge_skewCone_gt_one`,
  and `exists_isGeneratorLyapunov_skewCone_gt_one` with concave polynomial rate
  $u \mapsto K u^{(p - 1 + \beta) / p}$.
- **Critical regime ($\alpha = 1$, polynomial and shifted logarithmic rates)**:
  `cBig_skewCone_eq_one`, `cLarge_skewCone_eq_one`, `exists_isGeneratorLyapunov_skewCone_eq_one`,
  `isLyapunovRateFun_rpow_mul_log_shift`, and `exists_isGeneratorLyapunov_skewCone_eq_one_log`
  with shifted logarithmic rate
  $u \mapsto K (u + c)^{(p - 1 + \beta) / p} \ln(u + c)$, $c = e^{2p / (1 - \beta)}$.
- **Subcritical regime ($0 < \alpha < 1$)**: `cBig_skewCone_lt_one`, `cLarge_skewCone_lt_one`,
  `exists_isGeneratorLyapunov_skewCone_lt_one_min`, and
  `exists_isGeneratorLyapunov_skewCone_lt_one` under the quadratic drift-tail condition.
- **Standing symbol conditions `(A1')` and `(A1'')`**:
  `hasBoundedContSymbol_skewConeAlphaStableKernel` and
  `hasVanishingLargeScaleSymbol_skewConeAlphaStableKernel`.
- **Concrete canonical witnesses**: `exists_isGeneratorLyapunov_skewCone_canonical` and
  `exists_isGeneratorLyapunov_skewCone_lt_one_canonical`.

## Source correspondence

- `GeneralArxiv.tex` (`arXiv:2509.19177v1`), Section 4, Example 4.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Bornology Metric
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2509_19177

/-! ### Common Filter and Rate-Function Helpers -/

section Helpers

private lemma eventually_le_of_limsup_ofReal_div {d : ℕ}
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), 0 < g x)
    (htop : Filter.limsup
      (fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x))
      (cobounded (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      f x ≤ ((Filter.limsup
        (fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x))
        (cobounded (EuclideanSpace ℝ (Fin d)))).toReal + δ) * g x := by
  set L := Filter.limsup
    (fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x))
    (cobounded (EuclideanSpace ℝ (Fin d)))
  have hlt : L < ENNReal.ofReal (L.toReal + δ) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right L.toReal hδ)
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt, hg] with x hdiv hgx
  have hle_enn : ENNReal.ofReal (f x) ≤ ENNReal.ofReal ((L.toReal + δ) * g x) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.ofReal_pos.mpr hgx).ne')
      (Or.inr (ENNReal.ofReal_pos.mpr (by positivity)).ne')).mp hdiv.le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hgx.le)).mp hle_enn

private lemma exists_isGeneratorLyapunov_of_rateFun {d : ℕ} (hd : 0 < d)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    {p : ℝ} (hp0 : 0 < p) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hloc : ∀ R : ℝ, BddAbove ((L (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R))
    {f : ℝ → ℝ} (hf : IsLyapunovRateFun f) (hf_top : Tendsto f atTop atTop)
    (hle : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      L (radialPowerLyapunov p φ) x ≤ -f (radialPowerLyapunov p φ x)) :
    ∃ (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      IsGeneratorLyapunov L (radialPowerLyapunov p φ) f K_set C := by
  set V : EuclideanSpace ℝ (Fin d) → ℝ := radialPowerLyapunov p φ
  rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hle
  obtain ⟨R₀, _, hR₀⟩ := hle
  set R₁ : ℝ := max R₀ 2
  have hR₁_gt : 1 < R₁ := by linarith [le_max_right R₀ (2 : ℝ)]
  obtain ⟨M, hM⟩ := hloc R₁
  set C : ℝ := max M 0 + f (1 + R₁ ^ p) + 1
  have hC_pos : 0 < C := by
    have h1 : (1 : ℝ) ≤ 1 + R₁ ^ p := by
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ R₁) p]
    have hf1 : 0 < f (1 + R₁ ^ p) := hf.pos h1
    linarith [le_max_right M 0]
  have hglobal : ∀ x : EuclideanSpace ℝ (Fin d), L V x ≤ -f (V x) + C := by
    intro x
    by_cases hx : ‖x‖ ≤ R₁
    · have hLx : L V x ≤ max M 0 :=
        (hM ⟨x, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx), rfl⟩).trans
          (le_max_left M 0)
      have hVx1 : 1 ≤ V x := one_le_radialPowerLyapunov hφ.1 x
      have hVx_le : V x ≤ 1 + R₁ ^ p :=
        (radialPowerLyapunov_le_one_add_norm_rpow hp0.le hφ x).trans
          (add_le_add_right (Real.rpow_le_rpow (norm_nonneg x) hx hp0.le) 1)
      have hf_le : f (V x) ≤ f (1 + R₁ ^ p) :=
        hf.monotoneOn hVx1 (le_trans hVx1 hVx_le) hVx_le
      dsimp only [C]; linarith
    · have hLx : L V x ≤ -f (V x) :=
        hR₀ (Set.mem_ofPred_eq.mpr ((le_max_left R₀ 2).trans (le_of_not_ge hx)))
      linarith
  have htend_comp : Tendsto (fun R : ℝ ↦ f (1 + R ^ p)) atTop atTop :=
    hf_top.comp (tendsto_atTop_add_const_left _ 1 (tendsto_rpow_atTop hp0))
  obtain ⟨R_big, hR_big⟩ := Filter.eventually_atTop.mp (htend_comp.eventually_gt_atTop (2 * C))
  set R₂ : ℝ := max R₁ (max R_big 2)
  have hR₂_gt1 : 1 < R₂ := hR₁_gt.trans_le (le_max_left R₁ _)
  have hR₂_big : R_big ≤ R₂ := (le_max_left R_big 2).trans (le_max_right R₁ _)
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  set x₀ : EuclideanSpace ℝ (Fin d) := (R₂ + 1) • e
  have hx₀_mem : x₀ ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by linarith), show ‖e‖ = 1 by simp [e], mul_one]
    linarith
  have hV_cont : Continuous V := (contDiff_radialPowerLyapunov hφ).continuous
  refine ⟨Metric.closedBall 0 R₂, C, hV_cont.measurable, one_le_radialPowerLyapunov hφ.1,
    tendsto_radialPowerLyapunov_cobounded hp0 hφ.2.2.1,
    isCompact_closedBall 0 R₂, ⟨x₀, hx₀_mem⟩,
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂).bddAbove_image hV_cont.continuousOn,
    hf, hC_pos, hglobal, ?_⟩
  have hsInf : 1 + R₂ ^ p ≤
      sInf (V '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ) := by
    refine le_csInf ⟨V x₀, x₀, hx₀_mem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hx
    have hx_gt : R₂ < ‖x‖ := lt_of_not_ge hx
    change 1 + R₂ ^ p ≤ radialPowerLyapunov p φ x
    rw [radialPowerLyapunov_eq_of_one_lt_norm hφ.2.2.1 (hR₂_gt1.trans hx_gt)]
    exact add_le_add_right (Real.rpow_le_rpow (by linarith) hx_gt.le hp0.le) 1
  have h1R₂ : (1 : ℝ) ≤ 1 + R₂ ^ p := by linarith [Real.rpow_nonneg (by linarith : 0 ≤ R₂) p]
  have h_le : 1 + R₂ ^ p ≤
      1 + sInf (V '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ) := by
    linarith [hsInf]
  exact (hR_big R₂ hR₂_big).trans_le (hf.monotoneOn h1R₂ (h1R₂.trans h_le) h_le)

end Helpers

/-! ### Case 1: $1 < \alpha < 2$ -/

section CaseGtOne

/-- Asymptotic big-jump-to-drift ratio $C^{\mathrm{big}} = 0$ when $1 < \alpha$. -/
theorem cBig_skewCone_gt_one {d : ℕ} (hd : 0 < d)
    {p lam α β ζ₀ η : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hα1 : 1 < α) (hβ : 1 - p < β) (hηβ : η < β)
    (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    cBig (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p lam = 0 := by
  obtain ⟨hev_eq, hpos_dr, _⟩ := eventually_phiDrift_eq_gt_one hd hp1 hα1 hβ hηβ hζ0 hζ1
  have h1α_neg : 1 - α < 0 := sub_neg.mpr hα1
  have hlam_neg : (1 - α) * lam < 0 := mul_neg_of_neg_of_pos h1α_neg hlam0
  have htend_num : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      (p / 2) * (‖x‖ ^ ((1 - α) * lam) - ‖x‖ ^ (1 - α)))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    simpa only [sub_zero, mul_zero] using
      ((tendsto_norm_rpow_zero_of_neg (d := d) hlam_neg).sub
        (tendsto_norm_rpow_zero_of_neg (d := d) h1α_neg)).const_mul (p / 2)
  have htend_den : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖x‖ ^ (1 - α))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_norm_rpow_zero_of_neg (d := d) h1α_neg)
  have htend_div : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((p / 2) * (‖x‖ ^ ((1 - α) * lam) - ‖x‖ ^ (1 - α))) / (1 - ‖x‖ ^ (1 - α)))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
    (htend_num.div htend_den one_ne_zero).congr' (Eventually.of_forall fun _ ↦ rfl)
      |>.trans (by rw [zero_div])
  have hratio : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      phiBig (skewConeAlphaStableKernel d α β ζ₀) p lam x /
        phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    refine htend_div.congr' ?_
    have hsmall : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
        ‖x‖ ^ (1 - α) < 1 :=
      (tendsto_norm_rpow_zero_of_neg (d := d) h1α_neg).eventually (eventually_lt_nhds zero_lt_one)
    filter_upwards [eventually_norm_gt_cobounded 1, hev_eq, hsmall] with x hx heq hlt
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    have hc_ne : negConeVolRatio d ζ₀ ≠ 0 := (negConeVolRatio_pos hd hζ0 hζ1).ne'
    have hS_ne : unitSphereArea d ≠ 0 := (unitSphereArea_pos hd).ne'
    have hα_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne'
    have hw_ne : ((1 + ‖x‖ ^ 2) ^ (β / 2) : ℝ) ≠ 0 := by positivity
    have hpow_ne : (‖x‖ ^ (p - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    have hsub_ne : 1 - ‖x‖ ^ (1 - α) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [phiBig_eq_mul_phiAnnCone, heq,
      phiAnnCone_skewConeAlphaStableKernel_gt_one hd hα1 β hζ0 hζ1 p hlam0.le hlam1.le hx,
      phiAnnCone_skewConeAlphaStableKernel_gt_one hd hα1 β hζ0 hζ1 p le_rfl zero_le_one hx,
      mul_zero, Real.rpow_zero]
    field_simp [hc_ne, hS_ne, hα_ne, hw_ne, hpow_ne, hsub_ne]
  rw [cBig_def, ← ENNReal.ofReal_zero]
  exact limsup_ofReal_div_eq_of_tendsto hd _ _
    (Eventually.of_forall fun x ↦ phiBig_nonneg _ hp0.le lam x) hpos_dr hratio

/-- Asymptotic large-jump-to-drift ratio $C^{\mathrm{large}} = 0$ when $1 < \alpha$. -/
theorem cLarge_skewCone_gt_one {d : ℕ} (hd : 0 < d)
    {p α β ζ₀ η : ℝ} (hp1 : p < 1) (hα1 : 1 < α)
    (hβ : 1 - p < β) (hηβ : η < β) (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    cLarge (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p = 0 := by
  have hpα : p < α := hp1.trans hα1
  obtain ⟨hev_eq, hpos_dr, _⟩ := eventually_phiDrift_eq_gt_one hd hp1 hα1 hβ hηβ hζ0 hζ1
  have h1α_neg : 1 - α < 0 := sub_neg.mpr hα1
  have htend_num : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((α - 1) / (α - p)) * ‖x‖ ^ (1 - α))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_norm_rpow_zero_of_neg (d := d) h1α_neg).const_mul ((α - 1) / (α - p))
  have htend_den : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖x‖ ^ (1 - α))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_norm_rpow_zero_of_neg (d := d) h1α_neg)
  have htend_div : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      (((α - 1) / (α - p)) * ‖x‖ ^ (1 - α)) / (1 - ‖x‖ ^ (1 - α)))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
    (htend_num.div htend_den one_ne_zero).congr' (Eventually.of_forall fun _ ↦ rfl)
      |>.trans (by rw [zero_div])
  have hratio : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      phiLarge (skewConeAlphaStableKernel d α β ζ₀) p x /
        phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    refine htend_div.congr' ?_
    have hsmall : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
        ‖x‖ ^ (1 - α) < 1 :=
      (tendsto_norm_rpow_zero_of_neg (d := d) h1α_neg).eventually (eventually_lt_nhds zero_lt_one)
    filter_upwards [eventually_norm_gt_cobounded 1, hev_eq, hsmall] with x hx heq hlt
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    have hc_ne : negConeVolRatio d ζ₀ ≠ 0 := (negConeVolRatio_pos hd hζ0 hζ1).ne'
    have hS_ne : unitSphereArea d ≠ 0 := (unitSphereArea_pos hd).ne'
    have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne'
    have hαp_ne : α - p ≠ 0 := sub_ne_zero.mpr hpα.ne'
    have hw_ne : ((1 + ‖x‖ ^ 2) ^ (β / 2) : ℝ) ≠ 0 := by positivity
    have hpow_ne : (‖x‖ ^ (p - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    have hsub_ne : 1 - ‖x‖ ^ (1 - α) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hpow_div : ‖x‖ ^ (p - α) / ‖x‖ ^ (p - 1) = ‖x‖ ^ (1 - α) := by
      rw [← Real.rpow_sub hx_pos]; congr 1; ring
    rw [phiLarge_skewConeAlphaStableKernel_eq hd hpα β hζ0 hζ1 hx, heq,
      phiAnnCone_skewConeAlphaStableKernel_gt_one hd hα1 β hζ0 hζ1 p le_rfl zero_le_one hx,
      mul_zero, Real.rpow_zero, ← hpow_div]
    field_simp [hc_ne, hS_ne, hα1_ne, hαp_ne, hw_ne, hpow_ne, hsub_ne]
  rw [cLarge_def, ← ENNReal.ofReal_zero]
  exact limsup_ofReal_div_eq_of_tendsto hd _ _
    (Eventually.of_forall fun x ↦ phiLarge_nonneg _ p x) hpos_dr hratio

/-- **Foster–Lyapunov generator inequality for negatively skewed $\alpha$-stable jump kernels
($1 < \alpha < 2$)**: for $0 < p < 1$, $0 < \lambda < 1$, $1 < \alpha < 2$,
$\beta \in (1 - p, 1)$, $0 < \eta < \beta$, and $1/2 \le \zeta_0 < 1$, $V(x) = 1 + \varphi(x)^p$
satisfies `IsGeneratorLyapunov` with rate $u \mapsto K u^{(p - 1 + \beta) / p}$. -/
theorem exists_isGeneratorLyapunov_skewCone_gt_one {d : ℕ} (hd : 0 < d)
    {p lam α β ζ₀ η : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hα1 : 1 < α) (hα2 : α < 2) (hβ : β ∈ Set.Ioo (1 - p) 1)
    (hη0 : 0 < η) (hηβ : η < β) (hζ0 : 1 / 2 ≤ ζ₀) (hζ1 : ζ₀ < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov
        (levyTypeOp (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀))
        (radialPowerLyapunov p φ) (fun u : ℝ ↦ K * u ^ ((p - 1 + β) / p)) K_set C := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hpα : p < α := hp1.trans hα1
  have hζ_nn : 0 ≤ ζ₀ := by linarith
  have hcPos := cTildeDriftPos_skewConeAlphaStableKernel_eq_zero hd hp1 hlam0 hlam1
    hα2 hβ.1 hηβ hζ_nn hζ1
  have hcNeg := cTildeDriftNeg_skewConeAlphaStableKernel_eq_zero hd hp1 hlam0 hlam1
    hα0 hα2 hβ.1 hηβ hζ_nn hζ1
  have hcBig := cBig_skewCone_gt_one hd hp0 hp1 hlam0 hlam1 hα1 hβ.1 hηβ hζ_nn hζ1
  have hcLarge := cLarge_skewCone_gt_one hd hp1 hα1 hβ.1 hηβ hζ_nn hζ1
  have hineq : -p * ζ₀ + (p / 2) *
      ((cTildeDriftPos (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p lam).toReal +
        (p - 2) *
          (cTildeDriftNeg (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p lam).toReal) +
      (cBig (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p lam).toReal +
      (cLarge (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p).toReal < 0 := by
    rw [hcPos, hcNeg, hcBig, hcLarge]
    simp only [ENNReal.toReal_zero, mul_zero, add_zero]
    nlinarith
  exact isGeneratorLyapunov_drift hd (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
    hp0 hp1 hlam1 hφ (isLevyMeasure_skewConeAlphaStableKernel hd hα0 hα2 β ζ₀)
    (mem_levyTypeDomain_skewConeAlphaStableKernel hd hp0 hpα hα2 β ζ₀ hφ)
    (bddAbove_levyTypeOp_skewConeAlphaStableKernel hd hp0 hp1 hpα hα2 β ζ₀ hη0.le hφ)
    ((eventually_norm_gt_cobounded 1).mono fun x hx ↦
      driftGen_skewConeAlphaStableKernel_le hd hp0 hα0 hα2 β hζ0 hζ1 η hφ hx)
    (hasDriftLowerBound_skewCone_gt_one hd hp1 hα1 hβ.1 hηβ hζ_nn hζ1)
    (by linarith [hβ.2] : p - 1 + β ≤ p)
    (by rw [hcPos]; exact ENNReal.zero_ne_top)
    (by rw [hcNeg]; exact ENNReal.zero_ne_top)
    (by rw [hcBig]; exact ENNReal.zero_ne_top)
    (by rw [hcLarge]; exact ENNReal.zero_ne_top)
    hineq

end CaseGtOne

/-! ### Case 2: $\alpha = 1$ (Polynomial and Shifted Logarithmic Rates) -/

section CaseEqOne

/-- Asymptotic big-jump-to-drift ratio $C^{\mathrm{big}} = \frac{p}{2}(1 - \lambda)$ when
$\alpha = 1$. -/
theorem cBig_skewCone_eq_one {d : ℕ} (hd : 0 < d)
    {p lam β ζ₀ η : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hβ : 1 - p < β) (hηβ : η < β) (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    cBig (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀) p lam =
      ENNReal.ofReal ((p / 2) * (1 - lam)) := by
  obtain ⟨hev_eq, hpos_dr, _⟩ := eventually_phiDrift_eq_eq_one hd hp1 hβ hηβ hζ0 hζ1
  have hratio : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      phiBig (skewConeAlphaStableKernel d 1 β ζ₀) p lam x /
        phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀) p x)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 ((p / 2) * (1 - lam))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_norm_gt_cobounded (Real.exp 1), hev_eq] with x hx heq
    have hx1 : 1 < ‖x‖ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hx
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log ‖x‖ := Real.log_pos hx1
    have hc_ne : negConeVolRatio d ζ₀ ≠ 0 := (negConeVolRatio_pos hd hζ0 hζ1).ne'
    have hS_ne : unitSphereArea d ≠ 0 := (unitSphereArea_pos hd).ne'
    have hw_ne : ((1 + ‖x‖ ^ 2) ^ (β / 2) : ℝ) ≠ 0 := by positivity
    have hpow_ne : (‖x‖ ^ (p - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    rw [phiBig_eq_mul_phiAnnCone, heq,
      phiAnnCone_skewConeAlphaStableKernel_eq_one hd β hζ0 hζ1 p hlam0.le hlam1.le hx1,
      phiAnnCone_skewConeAlphaStableKernel_eq_one hd β hζ0 hζ1 p le_rfl zero_le_one hx1,
      sub_zero, mul_one]
    field_simp [hc_ne, hS_ne, hw_ne, hpow_ne, hlog_pos.ne']
  rw [cBig_def]
  exact limsup_ofReal_div_eq_of_tendsto hd _ _
    (Eventually.of_forall fun x ↦ phiBig_nonneg _ hp0.le lam x) hpos_dr hratio

/-- Asymptotic large-jump-to-drift ratio $C^{\mathrm{large}} = 0$ when $\alpha = 1$. -/
theorem cLarge_skewCone_eq_one {d : ℕ} (hd : 0 < d)
    {p β ζ₀ η : ℝ} (hp1 : p < 1) (hβ : 1 - p < β) (hηβ : η < β) (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    cLarge (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀) p = 0 := by
  obtain ⟨hev_eq, hpos_dr, _⟩ := eventually_phiDrift_eq_eq_one hd hp1 hβ hηβ hζ0 hζ1
  have htend_log : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.log ‖x‖)⁻¹)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop).inv_tendsto_atTop
  have htend_div : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 - p)⁻¹ * (Real.log ‖x‖)⁻¹)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    simpa only [mul_zero] using htend_log.const_mul (1 - p)⁻¹
  have hratio : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      phiLarge (skewConeAlphaStableKernel d 1 β ζ₀) p x /
        phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀) p x)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    refine htend_div.congr' ?_
    filter_upwards [eventually_norm_gt_cobounded (Real.exp 1), hev_eq] with x hx heq
    have hx1 : 1 < ‖x‖ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hx
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log ‖x‖ := Real.log_pos hx1
    have hc_ne : negConeVolRatio d ζ₀ ≠ 0 := (negConeVolRatio_pos hd hζ0 hζ1).ne'
    have hS_ne : unitSphereArea d ≠ 0 := (unitSphereArea_pos hd).ne'
    have h1p_ne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have hw_ne : ((1 + ‖x‖ ^ 2) ^ (β / 2) : ℝ) ≠ 0 := by positivity
    have hpow_ne : (‖x‖ ^ (p - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    rw [phiLarge_skewConeAlphaStableKernel_eq hd hp1 β hζ0 hζ1 hx1, heq,
      phiAnnCone_skewConeAlphaStableKernel_eq_one hd β hζ0 hζ1 p le_rfl zero_le_one hx1,
      sub_zero, mul_one]
    field_simp [hc_ne, hS_ne, h1p_ne, hw_ne, hpow_ne, hlog_pos.ne']
  rw [cLarge_def, ← ENNReal.ofReal_zero]
  exact limsup_ofReal_div_eq_of_tendsto hd _ _
    (Eventually.of_forall fun x ↦ phiLarge_nonneg _ p x) hpos_dr hratio

/-- **Foster–Lyapunov generator inequality for negatively skewed $1$-stable jump kernels
($\alpha = 1$, polynomial rate)**: for $0 < p < 1$, $0 < \lambda < 1$, $\beta \in (1 - p, 1)$,
$0 < \eta < \beta$, and $1/2 \le \zeta_0 < 1$, $V(x) = 1 + \varphi(x)^p$ satisfies
`IsGeneratorLyapunov` with rate $u \mapsto K u^{(p - 1 + \beta) / p}$. -/
theorem exists_isGeneratorLyapunov_skewCone_eq_one {d : ℕ} (hd : 0 < d)
    {p lam β ζ₀ η : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hβ : β ∈ Set.Ioo (1 - p) 1) (hη0 : 0 < η) (hηβ : η < β)
    (hζ0 : 1 / 2 ≤ ζ₀) (hζ1 : ζ₀ < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov
        (levyTypeOp (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀))
        (radialPowerLyapunov p φ) (fun u : ℝ ↦ K * u ^ ((p - 1 + β) / p)) K_set C := by
  have hζ_nn : 0 ≤ ζ₀ := by linarith
  have hcPos := cTildeDriftPos_skewConeAlphaStableKernel_eq_zero hd hp1 hlam0 hlam1
    one_lt_two hβ.1 hηβ hζ_nn hζ1
  have hcNeg := cTildeDriftNeg_skewConeAlphaStableKernel_eq_zero hd hp1 hlam0 hlam1
    zero_lt_one one_lt_two hβ.1 hηβ hζ_nn hζ1
  have hcBig := cBig_skewCone_eq_one hd hp0 hp1 hlam0 hlam1 hβ.1 hηβ hζ_nn hζ1
  have hcLarge := cLarge_skewCone_eq_one hd hp1 hβ.1 hηβ hζ_nn hζ1
  have hbig_nn : 0 ≤ (p / 2) * (1 - lam) := by nlinarith
  have hineq : -p * ζ₀ + (p / 2) *
      ((cTildeDriftPos (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀) p lam).toReal +
        (p - 2) *
          (cTildeDriftNeg (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀) p lam).toReal) +
      (cBig (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀) p lam).toReal +
      (cLarge (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀) p).toReal < 0 := by
    rw [hcPos, hcNeg, hcBig, hcLarge]
    simp only [ENNReal.toReal_zero, mul_zero, add_zero, ENNReal.toReal_ofReal hbig_nn]
    nlinarith
  exact isGeneratorLyapunov_drift hd (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀)
    hp0 hp1 hlam1 hφ
    (isLevyMeasure_skewConeAlphaStableKernel hd zero_lt_one one_lt_two β ζ₀)
    (mem_levyTypeDomain_skewConeAlphaStableKernel hd hp0 hp1 one_lt_two β ζ₀ hφ)
    (bddAbove_levyTypeOp_skewConeAlphaStableKernel hd hp0 hp1 hp1 one_lt_two β ζ₀ hη0.le hφ)
    ((eventually_norm_gt_cobounded 1).mono fun x hx ↦
      driftGen_skewConeAlphaStableKernel_le hd hp0 zero_lt_one one_lt_two β hζ0 hζ1 η hφ hx)
    (hasDriftLowerBound_skewCone_eq_one hd hp1 hβ.1 hηβ hζ_nn hζ1)
    (by linarith [hβ.2] : p - 1 + β ≤ p)
    (by rw [hcPos]; exact ENNReal.zero_ne_top)
    (by rw [hcNeg]; exact ENNReal.zero_ne_top)
    (by rw [hcBig]; exact ENNReal.ofReal_ne_top)
    (by rw [hcLarge]; exact ENNReal.zero_ne_top)
    hineq

/-- Shifted power-logarithmic functions $u \mapsto K (u + c)^\theta \ln(u + c)$ with $K > 0$,
$\theta \in (0, 1)$, and $c \ge e^{2 / (1 - \theta)}$ are positive, increasing, and concave on
$[0, \infty)$, hence define valid Lyapunov rate functions `IsLyapunovRateFun`. -/
theorem isLyapunovRateFun_rpow_mul_log_shift {K θ c : ℝ}
    (hK : 0 < K) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hc : Real.exp (2 / (1 - θ)) ≤ c) :
    IsLyapunovRateFun (fun u : ℝ ↦ K * ((u + c) ^ θ * Real.log (u + c))) := by
  have hθ0 : 0 < θ := hθ.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hc_gt1 : 1 < c := (Real.one_lt_exp_iff.mpr (div_pos zero_lt_two h1θ)).trans_le hc
  let g : ℝ → ℝ := fun u ↦ K * ((u + c) ^ θ * Real.log (u + c))
  let g' : ℝ → ℝ := fun u ↦ K * ((u + c) ^ (θ - 1) * (θ * Real.log (u + c) + 1))
  let g'' : ℝ → ℝ :=
    fun u ↦ K * ((u + c) ^ (θ - 2) * (2 * θ - 1 - θ * (1 - θ) * Real.log (u + c)))
  have hg_pos : ∀ u ∈ Set.Ici (0 : ℝ), 0 < g u := fun u hu ↦ by
    have hpos : 0 < u + c := by linarith [mem_Ici.mp hu]
    have hlog : 0 < Real.log (u + c) := Real.log_pos (by linarith [mem_Ici.mp hu])
    exact mul_pos hK (mul_pos (Real.rpow_pos_of_pos hpos θ) hlog)
  have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' u) u := fun u hu ↦ by
    have hpos : 0 < u + c := by linarith [mem_Ici.mp hu]
    have h1 : HasDerivAt (fun x : ℝ ↦ x + c) 1 u := (hasDerivAt_id u).add_const c
    have h2 : HasDerivAt (fun x : ℝ ↦ (x + c) ^ θ) (1 * θ * (u + c) ^ (θ - 1)) u :=
      h1.rpow_const (Or.inl hpos.ne')
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.log (x + c)) (1 / (u + c)) u := h1.log hpos.ne'
    have hpow : (u + c) ^ θ * (u + c)⁻¹ = (u + c) ^ (θ - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hpos, sub_eq_add_neg]
    refine ((h2.mul h3).const_mul K).congr_deriv ?_
    calc
      K * ((1 * θ * (u + c) ^ (θ - 1)) * Real.log (u + c) + (u + c) ^ θ * (1 / (u + c)))
          = K * (θ * (u + c) ^ (θ - 1) * Real.log (u + c) + (u + c) ^ θ * (u + c)⁻¹) := by ring
      _ = K * (θ * (u + c) ^ (θ - 1) * Real.log (u + c) + (u + c) ^ (θ - 1)) := by rw [hpow]
      _ = g' u := by dsimp only [g']; ring
  have hg'_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g' (g'' u) u := fun u hu ↦ by
    have hpos : 0 < u + c := by linarith [mem_Ici.mp hu]
    have h1 : HasDerivAt (fun x : ℝ ↦ x + c) 1 u := (hasDerivAt_id u).add_const c
    have h2 : HasDerivAt (fun x : ℝ ↦ (x + c) ^ (θ - 1))
        (1 * (θ - 1) * (u + c) ^ (θ - 1 - 1)) u :=
      h1.rpow_const (Or.inl hpos.ne')
    have h3 : HasDerivAt (fun x : ℝ ↦ θ * Real.log (x + c) + 1) (θ * (1 / (u + c))) u :=
      ((h1.log hpos.ne').const_mul θ).add_const 1
    have hpow1 : (u + c) ^ (θ - 1 - 1) = (u + c) ^ (θ - 2) := by congr 1; ring
    have hpow2 : (u + c) ^ (θ - 1) * (u + c)⁻¹ = (u + c) ^ (θ - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring
    refine ((h2.mul h3).const_mul K).congr_deriv ?_
    calc
      K * (((1 * (θ - 1) * (u + c) ^ (θ - 1 - 1)) * (θ * Real.log (u + c) + 1)) +
          (u + c) ^ (θ - 1) * (θ * (1 / (u + c))))
          = K * ((θ - 1) * (u + c) ^ (θ - 2) * (θ * Real.log (u + c) + 1) +
              θ * ((u + c) ^ (θ - 1) * (u + c)⁻¹)) := by rw [hpow1]; ring
      _ = K * ((θ - 1) * (u + c) ^ (θ - 2) * (θ * Real.log (u + c) + 1) +
              θ * (u + c) ^ (θ - 2)) := by rw [hpow2]
      _ = g'' u := by dsimp only [g'']; ring
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont
      (fun u hu ↦ (hg_deriv u (interior_subset hu)).hasDerivWithinAt) fun u hu ↦ ?_
    have hu0 : (0 : ℝ) ≤ u := interior_subset hu
    have hlog : 0 < Real.log (u + c) := Real.log_pos (by linarith)
    dsimp only [g']; positivity
  have hg_conc : ConcaveOn ℝ (Set.Ici 0) g := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0) hg_cont
      (fun u hu ↦ (hg_deriv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ (hg'_deriv u (interior_subset hu)).hasDerivWithinAt) fun u hu ↦ ?_
    have hu0 : (0 : ℝ) ≤ u := interior_subset hu
    have hpos : 0 < u + c := by linarith
    have hlog_ge : 2 / (1 - θ) ≤ Real.log (u + c) :=
      (Real.log_exp (2 / (1 - θ))) ▸
        Real.log_le_log (Real.exp_pos _) (hc.trans (le_add_of_nonneg_left hu0))
    have hmul_ge : 2 * θ ≤ θ * (1 - θ) * Real.log (u + c) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_ge (mul_pos hθ0 h1θ).le
      have hid : θ * (1 - θ) * (2 / (1 - θ)) = 2 * θ := by field_simp [h1θ.ne']
      linarith
    dsimp only [g'']
    exact mul_nonpos_of_nonneg_of_nonpos hK.le
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hpos.le _) (by linarith))
  exact ⟨fun u hu ↦ hg_pos u (le_trans zero_le_one hu), g, fun _ _ ↦ rfl,
    fun u hu ↦ (hg_pos u hu).le, hg_mono, hg_conc⟩

/-- **Foster–Lyapunov generator inequality for negatively skewed $1$-stable jump kernels
($\alpha = 1$, shifted logarithmic rate)**: for $0 < p < 1$, $\beta \in (1 - p, 1)$,
$0 < \eta < \beta$, and $1/2 \le \zeta_0 < 1$, $V(x) = 1 + \varphi(x)^p$ satisfies
`IsGeneratorLyapunov` with the shifted logarithmic rate
$u \mapsto K (u + c)^{(p - 1 + \beta) / p} \ln(u + c)$, where $c = e^{2p / (1 - \beta)}$. -/
theorem exists_isGeneratorLyapunov_skewCone_eq_one_log {d : ℕ} (hd : 0 < d)
    {p β ζ₀ η : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : β ∈ Set.Ioo (1 - p) 1) (hη0 : 0 < η) (hηβ : η < β)
    (hζ0 : 1 / 2 ≤ ζ₀) (hζ1 : ζ₀ < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov
        (levyTypeOp (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀))
        (radialPowerLyapunov p φ)
        (fun u : ℝ ↦
          K * ((u + Real.exp (2 * p / (1 - β))) ^ ((p - 1 + β) / p) *
            Real.log (u + Real.exp (2 * p / (1 - β)))))
        K_set C := by
  set ℓ := radialNegDrift η
  set ν := skewConeAlphaStableKernel d 1 β ζ₀
  set V := radialPowerLyapunov p φ
  set θ : ℝ := (p - 1 + β) / p
  set c : ℝ := Real.exp (2 * p / (1 - β))
  have hζ_nn : 0 ≤ ζ₀ := by linarith
  have hβ_pos : 0 < β := by linarith [hβ.1]
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hβ.1]) hp0, (div_lt_one hp0).mpr (by linarith [hβ.2])⟩
  have hc_ge : Real.exp (2 / (1 - θ)) ≤ c := by
    have h1θ : 1 - θ = (1 - β) / p := by dsimp only [θ]; field_simp [hp0.ne']; ring
    have hexp_eq : 2 / (1 - θ) = 2 * p / (1 - β) := by
      rw [h1θ]; field_simp [hp0.ne', h1β_pos.ne']
    rw [hexp_eq]
  have hν : ∀ x, IsLevyMeasure (ν x) :=
    isLevyMeasure_skewConeAlphaStableKernel hd zero_lt_one one_lt_two β ζ₀
  have hV : V ∈ levyTypeDomain ν :=
    mem_levyTypeDomain_skewConeAlphaStableKernel hd hp0 hp1 one_lt_two β ζ₀ hφ
  have hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      driftGen ℓ ν V x ≤ -p * ζ₀ * phiDrift ℓ ν p x :=
    (eventually_norm_gt_cobounded 1).mono fun x hx ↦
      driftGen_skewConeAlphaStableKernel_le hd hp0 zero_lt_one one_lt_two β hζ0 hζ1 η hφ hx
  obtain ⟨hev_eq, hpos_dr, _⟩ := eventually_phiDrift_eq_eq_one hd hp1 hβ.1 hηβ hζ_nn hζ1
  have hcPos : cTildeDriftPos ℓ ν p (1 / 2) = 0 :=
    cTildeDriftPos_skewConeAlphaStableKernel_eq_zero hd hp1 (by norm_num) (by norm_num)
      one_lt_two hβ.1 hηβ hζ_nn hζ1
  have hcBig : cBig ℓ ν p (1 / 2) = ENNReal.ofReal ((p / 2) * (1 - 1 / 2)) :=
    cBig_skewCone_eq_one hd hp0 hp1 (by norm_num) (by norm_num) hβ.1 hηβ hζ_nn hζ1
  have hcLarge : cLarge ℓ ν p = 0 :=
    cLarge_skewCone_eq_one hd hp1 hβ.1 hηβ hζ_nn hζ1
  set δ : ℝ := p / 16
  have hδ0 : 0 < δ := by positivity
  have hba_ev : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      phiBallPos ν p (1 / 2) x ≤ δ * phiDrift ℓ ν p x := by
    have htop : cTildeDriftPos ℓ ν p (1 / 2) ≠ ⊤ := by rw [hcPos]; exact ENNReal.zero_ne_top
    have h := eventually_le_of_limsup_ofReal_div (phiBallPos ν p (1 / 2)) (phiDrift ℓ ν p)
      hpos_dr htop hδ0
    filter_upwards [h] with x hx
    change phiBallPos ν p (1 / 2) x ≤
      ((cTildeDriftPos ℓ ν p (1 / 2)).toReal + δ) * phiDrift ℓ ν p x at hx
    rwa [hcPos, ENNReal.toReal_zero, zero_add] at hx
  have hbi_ev : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      phiBig ν p (1 / 2) x ≤ (p / 4 + δ) * phiDrift ℓ ν p x := by
    have h := eventually_le_of_limsup_ofReal_div (phiBig ν p (1 / 2)) (phiDrift ℓ ν p)
      hpos_dr (by change cBig ℓ ν p (1 / 2) ≠ ⊤; rw [hcBig]; exact ENNReal.ofReal_ne_top) hδ0
    filter_upwards [h] with x hx
    change phiBig ν p (1 / 2) x ≤ ((cBig ℓ ν p (1 / 2)).toReal + δ) * phiDrift ℓ ν p x at hx
    have hbig_eq : (cBig ℓ ν p (1 / 2)).toReal = p / 4 := by
      rw [hcBig, ENNReal.toReal_ofReal (by positivity)]; ring
    rwa [hbig_eq] at hx
  have hla_ev : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      phiLarge ν p x ≤ δ * phiDrift ℓ ν p x := by
    have h := eventually_le_of_limsup_ofReal_div (phiLarge ν p) (phiDrift ℓ ν p)
      hpos_dr (by change cLarge ℓ ν p ≠ ⊤; rw [hcLarge]; exact ENNReal.zero_ne_top) hδ0
    filter_upwards [h] with x hx
    change phiLarge ν p x ≤ ((cLarge ℓ ν p).toReal + δ) * phiDrift ℓ ν p x at hx
    rwa [hcLarge, ENNReal.toReal_zero, zero_add] at hx
  have hcomb := eventually_levyTypeOp_radialPowerLyapunov_le_add_eps ℓ ν hp0 hp1
    (by norm_num : (1 / 2 : ℝ) < 1)
    hφ hν hV hdrift (by norm_num : (0 : ℝ) < 1 / 2)
  have hop_dr : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      levyTypeOp ℓ ν V x ≤ -((5 / 64 : ℝ) * p) * phiDrift ℓ ν p x := by
    filter_upwards [hcomb, hba_ev, hbi_ev, hla_ev, hpos_dr]
      with x hx_op hx_ba hx_bi hx_la hx_pos
    have hneg_le : (p - 2) * (1 - (1 / 2 : ℝ)) * phiBallNeg ν p (1 / 2) x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (phiBallNeg_nonneg ν p (1 / 2) x)
    have hba_mul : (p / 2) * ((1 + (1 / 2 : ℝ)) * phiBallPos ν p (1 / 2) x +
        (p - 2) * (1 - (1 / 2 : ℝ)) * phiBallNeg ν p (1 / 2) x) ≤
        ((3 / 4 : ℝ) * p * δ) * phiDrift ℓ ν p x := by
      have h1 : (1 + (1 / 2 : ℝ)) * phiBallPos ν p (1 / 2) x +
          (p - 2) * (1 - (1 / 2 : ℝ)) * phiBallNeg ν p (1 / 2) x ≤
          (3 / 2 : ℝ) * (δ * phiDrift ℓ ν p x) := by linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    have hcoeff : -p * ζ₀ + (3 / 4 : ℝ) * p * δ + (p / 4 + δ) + δ ≤ -((5 / 64 : ℝ) * p) := by
      have hpζ : -p * ζ₀ ≤ -(1 / 2 : ℝ) * p := by nlinarith
      have hpδ : (3 / 4 : ℝ) * p * δ ≤ (3 / 4 : ℝ) * 1 * δ := by nlinarith
      dsimp only [δ] at hpδ ⊢; linarith
    calc
      levyTypeOp ℓ ν V x
          ≤ -p * ζ₀ * phiDrift ℓ ν p x +
              (p / 2) * ((1 + (1 / 2 : ℝ)) * phiBallPos ν p (1 / 2) x +
                (p - 2) * (1 - (1 / 2 : ℝ)) * phiBallNeg ν p (1 / 2) x) +
              phiBig ν p (1 / 2) x + phiLarge ν p x := hx_op
      _ ≤ (-p * ζ₀ + (3 / 4 : ℝ) * p * δ + (p / 4 + δ) + δ) * phiDrift ℓ ν p x := by
            linarith [hba_mul, hx_bi, hx_la]
      _ ≤ -((5 / 64 : ℝ) * p) * phiDrift ℓ ν p x := mul_le_mul_of_nonneg_right hcoeff hx_pos.le
  set K₀ : ℝ := negConeVolRatio d ζ₀ * unitSphereArea d
  have hK₀ : 0 < K₀ := mul_pos (negConeVolRatio_pos hd hζ_nn hζ1) (unitSphereArea_pos hd)
  set K : ℝ := (((5 / 64 : ℝ) * p) * K₀) / 4
  have hK : 0 < K := by positivity
  have hp_top : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      1 + c ≤ ‖x‖ ^ p :=
    ((tendsto_rpow_atTop hp0).comp tendsto_norm_cobounded_atTop).eventually
      (eventually_ge_atTop (1 + c))
  have hle_rate : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      levyTypeOp ℓ ν V x ≤ -(K * ((V x + c) ^ θ * Real.log (V x + c))) := by
    filter_upwards [eventually_norm_gt_cobounded 2, hev_eq, hop_dr, hp_top]
      with x hx2 heq hx_op hx_p
    have hx1 : 1 < ‖x‖ := by linarith
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log ‖x‖ := Real.log_pos hx1
    have hpow_comb : ‖x‖ ^ (p - 1 + β) = ‖x‖ ^ β * ‖x‖ ^ (p - 1) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hdr_low : K₀ * (‖x‖ ^ (p - 1 + β) * Real.log ‖x‖) ≤ phiDrift ℓ ν p x := by
      rw [heq,
        phiAnnCone_skewConeAlphaStableKernel_eq_one hd β hζ_nn hζ1 p le_rfl zero_le_one hx1,
        sub_zero, mul_one]
      have hpre_nn : 0 ≤ K₀ * ‖x‖ ^ (p - 1) * Real.log ‖x‖ := by
        have := Real.rpow_nonneg hx_pos.le (p - 1); positivity
      calc
        K₀ * (‖x‖ ^ (p - 1 + β) * Real.log ‖x‖)
            = (K₀ * ‖x‖ ^ (p - 1) * Real.log ‖x‖) * ‖x‖ ^ β := by rw [hpow_comb]; ring
        _ ≤ (K₀ * ‖x‖ ^ (p - 1) * Real.log ‖x‖) * (1 + ‖x‖ ^ 2) ^ (β / 2) :=
              mul_le_mul_of_nonneg_left (norm_rpow_le_one_add_norm_sq_rpow hβ_pos.le x) hpre_nn
        _ = negConeVolRatio d ζ₀ * unitSphereArea d *
              (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1) * Real.log ‖x‖ := by
              dsimp only [K₀]; ring
    have hVx : V x = 1 + ‖x‖ ^ p := radialPowerLyapunov_eq_of_one_lt_norm hφ.2.2.1 hx1
    have hVc_gt1 : 1 < V x + c := by
      have := Real.exp_pos (2 * p / (1 - β))
      linarith [one_le_radialPowerLyapunov (p := p) hφ.1 x]
    have hVc_le : V x + c ≤ 2 * ‖x‖ ^ p := by rw [hVx]; linarith
    have hrpow_le : (V x + c) ^ θ ≤ 2 * ‖x‖ ^ (p - 1 + β) := by
      have h1 : (V x + c) ^ θ ≤ (2 * ‖x‖ ^ p) ^ θ :=
        Real.rpow_le_rpow (by linarith) hVc_le hθ_mem.1.le
      have h2 : (2 * ‖x‖ ^ p) ^ θ = 2 ^ θ * ‖x‖ ^ (p - 1 + β) := by
        rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hx_pos.le p), ← Real.rpow_mul hx_pos.le]
        rw [show p * θ = p - 1 + β by dsimp only [θ]; field_simp [hp0.ne']]
      have h2θ : (2 : ℝ) ^ θ ≤ 2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hθ_mem.2.le
      exact (h1.trans_eq h2).trans
        (mul_le_mul_of_nonneg_right h2θ (Real.rpow_nonneg hx_pos.le _))
    have hlog_le : Real.log (V x + c) ≤ 2 * Real.log ‖x‖ := by
      have hxp_le : ‖x‖ ^ p ≤ ‖x‖ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1.le hp1.le
      have h2x_le : 2 * ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_le_log (by linarith) (by linarith : V x + c ≤ ‖x‖ ^ 2)
    have hprod_le : (V x + c) ^ θ * Real.log (V x + c) ≤
        4 * (‖x‖ ^ (p - 1 + β) * Real.log ‖x‖) := by
      calc
        (V x + c) ^ θ * Real.log (V x + c)
            ≤ (2 * ‖x‖ ^ (p - 1 + β)) * (2 * Real.log ‖x‖) :=
              mul_le_mul hrpow_le hlog_le (Real.log_pos hVc_gt1).le (by positivity)
        _ = 4 * (‖x‖ ^ (p - 1 + β) * Real.log ‖x‖) := by ring
    calc
      levyTypeOp ℓ ν V x ≤ -((5 / 64 : ℝ) * p) * phiDrift ℓ ν p x := hx_op
      _ ≤ -((5 / 64 : ℝ) * p) * (K₀ * (‖x‖ ^ (p - 1 + β) * Real.log ‖x‖)) :=
            mul_le_mul_of_nonpos_left hdr_low (neg_nonpos.mpr (by positivity))
      _ = -(K * (4 * (‖x‖ ^ (p - 1 + β) * Real.log ‖x‖))) := by dsimp only [K]; ring
      _ ≤ -(K * ((V x + c) ^ θ * Real.log (V x + c))) := by
            linarith [mul_le_mul_of_nonpos_left hprod_le (neg_nonpos.mpr hK.le)]
  have hf_top : Tendsto (fun u : ℝ ↦ K * ((u + c) ^ θ * Real.log (u + c))) atTop atTop := by
    have hshift : Tendsto (fun u : ℝ ↦ u + c) atTop atTop :=
      tendsto_atTop_add_const_right atTop c tendsto_id
    exact (((tendsto_rpow_atTop hθ_mem.1).comp hshift).atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp hshift)).const_mul_atTop hK
  obtain ⟨K_set, C, hgen⟩ := exists_isGeneratorLyapunov_of_rateFun hd (levyTypeOp ℓ ν) hp0 hφ
    (bddAbove_levyTypeOp_skewConeAlphaStableKernel hd hp0 hp1 hp1 one_lt_two β ζ₀ hη0.le hφ)
    (isLyapunovRateFun_rpow_mul_log_shift hK hθ_mem hc_ge) hf_top hle_rate
  exact ⟨K, K_set, C, hK, hgen⟩

end CaseEqOne

/-! ### Case 3: $0 < \alpha < 1$ -/

section CaseLtOne

/-- Asymptotic big-jump-to-drift ratio $C^{\mathrm{big}} = \frac{p}{2}$ when $\alpha < 1$. -/
theorem cBig_skewCone_lt_one {d : ℕ} (hd : 0 < d)
    {p lam α β ζ₀ η : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hα1 : α < 1) (hβ : 1 - p < β) (hηβ : η < β)
    (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    cBig (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p lam =
      ENNReal.ofReal (p / 2) := by
  obtain ⟨hev_eq, hpos_dr, _⟩ := eventually_phiDrift_eq_lt_one hd hp1 hα1 hβ hηβ hζ0 hζ1
  have hα1_neg : α - 1 < 0 := sub_neg.mpr hα1
  have hlam_neg : (1 - α) * (lam - 1) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hα1) (sub_neg.mpr hlam1)
  have htend_num : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      (p / 2) * (1 - ‖x‖ ^ ((1 - α) * (lam - 1))))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 (p / 2)) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_norm_rpow_zero_of_neg (d := d) hlam_neg)).const_mul (p / 2)
  have htend_den : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖x‖ ^ (α - 1))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_norm_rpow_zero_of_neg (d := d) hα1_neg)
  have htend_div : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((p / 2) * (1 - ‖x‖ ^ ((1 - α) * (lam - 1)))) / (1 - ‖x‖ ^ (α - 1)))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 (p / 2)) :=
    (htend_num.div htend_den one_ne_zero).congr' (Eventually.of_forall fun _ ↦ rfl)
      |>.trans (by rw [div_one])
  have hratio : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      phiBig (skewConeAlphaStableKernel d α β ζ₀) p lam x /
        phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 (p / 2)) := by
    refine htend_div.congr' ?_
    have hsmall : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
        ‖x‖ ^ (α - 1) < 1 :=
      (tendsto_norm_rpow_zero_of_neg (d := d) hα1_neg).eventually (eventually_lt_nhds zero_lt_one)
    filter_upwards [eventually_norm_gt_cobounded 1, hev_eq, hsmall] with x hx heq hlt
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    have hc_ne : negConeVolRatio d ζ₀ ≠ 0 := (negConeVolRatio_pos hd hζ0 hζ1).ne'
    have hS_ne : unitSphereArea d ≠ 0 := (unitSphereArea_pos hd).ne'
    have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    have hw_ne : ((1 + ‖x‖ ^ 2) ^ (β / 2) : ℝ) ≠ 0 := by positivity
    have hpow_ne : (‖x‖ ^ (p - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    have h1α_pos : (‖x‖ ^ (1 - α) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    have hsub_ne : 1 - ‖x‖ ^ (α - 1) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have h1 : ‖x‖ ^ (1 - α) - ‖x‖ ^ ((1 - α) * lam) =
        ‖x‖ ^ (1 - α) * (1 - ‖x‖ ^ ((1 - α) * (lam - 1))) := by
      rw [mul_sub, mul_one, ← Real.rpow_add hx_pos]; congr 2; ring
    have h2 : ‖x‖ ^ (1 - α) - 1 = ‖x‖ ^ (1 - α) * (1 - ‖x‖ ^ (α - 1)) := by
      rw [mul_sub, mul_one, ← Real.rpow_add hx_pos]; simp
    rw [phiBig_eq_mul_phiAnnCone, heq,
      phiAnnCone_skewConeAlphaStableKernel_lt_one hd hα1 β hζ0 hζ1 p hlam0.le hlam1.le hx,
      phiAnnCone_skewConeAlphaStableKernel_lt_one hd hα1 β hζ0 hζ1 p le_rfl zero_le_one hx,
      mul_zero, Real.rpow_zero, h1, h2]
    field_simp [hc_ne, hS_ne, h1α_ne, hw_ne, hpow_ne, h1α_pos, hsub_ne]
  rw [cBig_def]
  exact limsup_ofReal_div_eq_of_tendsto hd _ _
    (Eventually.of_forall fun x ↦ phiBig_nonneg _ hp0.le lam x) hpos_dr hratio

/-- Asymptotic large-jump-to-drift ratio $C^{\mathrm{large}} = \frac{1 - \alpha}{\alpha - p}$
when $\alpha < 1$ and $p < \alpha$. -/
theorem cLarge_skewCone_lt_one {d : ℕ} (hd : 0 < d)
    {p α β ζ₀ η : ℝ} (hp1 : p < 1) (hα1 : α < 1) (hpα : p < α)
    (hβ : 1 - p < β) (hηβ : η < β) (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    cLarge (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p =
      ENNReal.ofReal ((1 - α) / (α - p)) := by
  obtain ⟨hev_eq, hpos_dr, _⟩ := eventually_phiDrift_eq_lt_one hd hp1 hα1 hβ hηβ hζ0 hζ1
  have hα1_neg : α - 1 < 0 := sub_neg.mpr hα1
  have htend_den : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖x‖ ^ (α - 1))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_norm_rpow_zero_of_neg (d := d) hα1_neg)
  have htend_div : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((1 - α) / (α - p)) / (1 - ‖x‖ ^ (α - 1)))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 ((1 - α) / (α - p))) :=
    ((tendsto_const_nhds (x := (1 - α) / (α - p))).div htend_den one_ne_zero).congr'
      (Eventually.of_forall fun _ ↦ rfl) |>.trans (by rw [div_one])
  have hratio : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      phiLarge (skewConeAlphaStableKernel d α β ζ₀) p x /
        phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 ((1 - α) / (α - p))) := by
    refine htend_div.congr' ?_
    have hsmall : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
        ‖x‖ ^ (α - 1) < 1 :=
      (tendsto_norm_rpow_zero_of_neg (d := d) hα1_neg).eventually (eventually_lt_nhds zero_lt_one)
    filter_upwards [eventually_norm_gt_cobounded 1, hev_eq, hsmall] with x hx heq hlt
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    have hc_ne : negConeVolRatio d ζ₀ ≠ 0 := (negConeVolRatio_pos hd hζ0 hζ1).ne'
    have hS_ne : unitSphereArea d ≠ 0 := (unitSphereArea_pos hd).ne'
    have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    have hαp_ne : α - p ≠ 0 := sub_ne_zero.mpr hpα.ne'
    have hw_ne : ((1 + ‖x‖ ^ 2) ^ (β / 2) : ℝ) ≠ 0 := by positivity
    have hpow_ne : (‖x‖ ^ (p - α) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    have hsub_ne : 1 - ‖x‖ ^ (α - 1) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hden_eq : ‖x‖ ^ (p - 1) * (‖x‖ ^ (1 - α) - 1) =
        ‖x‖ ^ (p - α) * (1 - ‖x‖ ^ (α - 1)) := by
      rw [mul_sub, mul_sub, mul_one, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos,
        show p - 1 + (1 - α) = p - α by ring, show p - α + (α - 1) = p - 1 by ring]
      ring
    rw [phiLarge_skewConeAlphaStableKernel_eq hd hpα β hζ0 hζ1 hx, heq,
      phiAnnCone_skewConeAlphaStableKernel_lt_one hd hα1 β hζ0 hζ1 p le_rfl zero_le_one hx,
      mul_zero, Real.rpow_zero, mul_assoc _ (‖x‖ ^ (p - 1)) _, hden_eq]
    field_simp [hc_ne, hS_ne, h1α_ne, hαp_ne, hw_ne, hpow_ne, hsub_ne]
  rw [cLarge_def]
  exact limsup_ofReal_div_eq_of_tendsto hd _ _
    (Eventually.of_forall fun x ↦ phiLarge_nonneg _ p x) hpos_dr hratio

/-- **Foster–Lyapunov generator inequality for negatively skewed $\alpha$-stable jump kernels
($0 < \alpha < 1$, $\min$ exponent variant)**: under the quadratic drift-tail condition
$p^2(1 - 2\zeta_0) - p\alpha(1 - 2\zeta_0) - 2(1 - \alpha) > 0$, $V(x) = 1 + \varphi(x)^p$
satisfies `IsGeneratorLyapunov` with rate $u \mapsto K u^{\min(p + \beta - \alpha, p) / p}$ for
all $\beta \in (1 - p, 1)$ and $0 < \eta < \beta$. -/
theorem exists_isGeneratorLyapunov_skewCone_lt_one_min {d : ℕ} (hd : 0 < d)
    {p lam α β ζ₀ η : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hα1 : α < 1) (hβ : β ∈ Set.Ioo (1 - p) 1)
    (hη0 : 0 < η) (hηβ : η < β) (hζ0 : 1 / 2 ≤ ζ₀) (hζ1 : ζ₀ < 1)
    (hquad : 0 < p ^ 2 * (1 - 2 * ζ₀) - p * α * (1 - 2 * ζ₀) - 2 * (1 - α))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov
        (levyTypeOp (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀))
        (radialPowerLyapunov p φ) (fun u : ℝ ↦ K * u ^ (min (p + β - α) p / p)) K_set C := by
  have hα2 : α < 2 := hα1.trans one_lt_two
  have hζ_nn : 0 ≤ ζ₀ := by linarith
  obtain ⟨hpα, _⟩ := (alphaStable_quad_pos_iff hp0 hα1 hζ0).mp hquad
  have hα0 : 0 < α := hp0.trans hpα
  have hcPos := cTildeDriftPos_skewConeAlphaStableKernel_eq_zero hd hp1 hlam0 hlam1
    hα2 hβ.1 hηβ hζ_nn hζ1
  have hcNeg := cTildeDriftNeg_skewConeAlphaStableKernel_eq_zero hd hp1 hlam0 hlam1
    hα0 hα2 hβ.1 hηβ hζ_nn hζ1
  have hcBig := cBig_skewCone_lt_one hd hp0 hp1 hlam0 hlam1 hα1 hβ.1 hηβ hζ_nn hζ1
  have hcLarge := cLarge_skewCone_lt_one hd hp1 hα1 hpα hβ.1 hηβ hζ_nn hζ1
  have hlarge_nn : 0 ≤ (1 - α) / (α - p) := div_nonneg (by linarith) (by linarith)
  have hineq : -p * ζ₀ + (p / 2) *
      ((cTildeDriftPos (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p lam).toReal +
        (p - 2) *
          (cTildeDriftNeg (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p lam).toReal) +
      (cBig (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p lam).toReal +
      (cLarge (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p).toReal < 0 := by
    rw [hcPos, hcNeg, hcBig, hcLarge]
    simp only [ENNReal.toReal_zero, mul_zero, add_zero,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ p / 2), ENNReal.toReal_ofReal hlarge_nn]
    linarith
  exact isGeneratorLyapunov_drift_min hd (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
    hp0 hp1 hlam1 hφ (isLevyMeasure_skewConeAlphaStableKernel hd hα0 hα2 β ζ₀)
    (mem_levyTypeDomain_skewConeAlphaStableKernel hd hp0 hpα hα2 β ζ₀ hφ)
    (bddAbove_levyTypeOp_skewConeAlphaStableKernel hd hp0 hp1 hpα hα2 β ζ₀ hη0.le hφ)
    ((eventually_norm_gt_cobounded 1).mono fun x hx ↦
      driftGen_skewConeAlphaStableKernel_le hd hp0 hα0 hα2 β hζ0 hζ1 η hφ hx)
    (hasDriftLowerBound_skewCone_lt_one hd hp1 hα1 hβ.1 hηβ hζ_nn hζ1)
    (by rw [hcPos]; exact ENNReal.zero_ne_top)
    (by rw [hcNeg]; exact ENNReal.zero_ne_top)
    (by rw [hcBig]; exact ENNReal.ofReal_ne_top)
    (by rw [hcLarge]; exact ENNReal.ofReal_ne_top)
    hineq

/-- **Foster–Lyapunov generator inequality for negatively skewed $\alpha$-stable jump kernels
($0 < \alpha < 1$, $\beta \le \alpha$ variant)**: under $\beta \le \alpha$ and the quadratic
drift-tail condition $p^2(1 - 2\zeta_0) - p\alpha(1 - 2\zeta_0) - 2(1 - \alpha) > 0$,
$V(x) = 1 + \varphi(x)^p$ satisfies `IsGeneratorLyapunov` with rate
$u \mapsto K u^{(p + \beta - \alpha) / p}$. -/
theorem exists_isGeneratorLyapunov_skewCone_lt_one {d : ℕ} (hd : 0 < d)
    {p lam α β ζ₀ η : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hα1 : α < 1) (hβ : β ∈ Set.Ioo (1 - p) 1) (hβα : β ≤ α)
    (hη0 : 0 < η) (hηβ : η < β) (hζ0 : 1 / 2 ≤ ζ₀) (hζ1 : ζ₀ < 1)
    (hquad : 0 < p ^ 2 * (1 - 2 * ζ₀) - p * α * (1 - 2 * ζ₀) - 2 * (1 - α))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov
        (levyTypeOp (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀))
        (radialPowerLyapunov p φ) (fun u : ℝ ↦ K * u ^ ((p + β - α) / p)) K_set C := by
  have hmin : min (p + β - α) p = p + β - α := min_eq_left (by linarith)
  simpa only [hmin] using exists_isGeneratorLyapunov_skewCone_lt_one_min hd hp0 hp1 hlam0 hlam1
    hα1 hβ hη0 hηβ hζ0 hζ1 hquad hφ

end CaseLtOne

/-! ### Standing Symbol Conditions `(A1')` and `(A1'')` -/

section StandingSymbolConditions

private lemma norm_radialNegDrift_le_rpow {d : ℕ} {η R : ℝ} (hη : 0 ≤ η)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ‖radialNegDrift η x‖ ≤ R ^ η := by
  rw [radialNegDrift_eq, neg_smul, norm_neg, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) η)]
  exact (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg x) η)
    (norm_unitVec_le_one x)).trans (Real.rpow_le_rpow (norm_nonneg x) hx hη)

private lemma continuous_radialNegDrift {d : ℕ} {η : ℝ} (hη : 0 < η) :
    Continuous (radialNegDrift η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ η :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hη.le
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hc0.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    have hr := hδ hx
    simp only [norm_zero, Real.zero_rpow hη.ne', Real.dist_0_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) η)] at hr
    have h0 : radialNegDrift η (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp
    rw [h0, dist_zero_right]
    exact (norm_radialNegDrift_le_rpow hη.le le_rfl).trans_lt hr
  · have hcont : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin d) ↦ -(‖x‖ ^ (η - 1)) • x) x₀ :=
      (((continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx₀))).neg).smul
        continuous_id.continuousAt)
    refine hcont.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx₀] with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpow : ‖x‖ ^ (η - 1) = ‖x‖ ^ η * ‖x‖⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_neg_one]
    rw [radialNegDrift_apply, hpow, neg_smul]

private lemma volume_coneBoundary_eq_zero {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ≠ 0) {ζ₀ : ℝ} (hζ_gt : -1 < ζ₀) (hζ1 : ζ₀ < 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {u | ⟪x₀, u⟫ = -ζ₀ * ‖x₀‖ * ‖u‖} = 0 := by
  set B : Set (EuclideanSpace ℝ (Fin d)) := {u | ⟪x₀, u⟫ = -ζ₀ * ‖x₀‖ * ‖u‖}
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hB_meas : MeasurableSet B :=
    measurableSet_eq_fun (continuous_const.inner continuous_id).measurable
      ((continuous_const.mul continuous_norm).measurable)
  by_cases hζ0 : ζ₀ = 0
  · subst hζ0
    have hsub : B = ((ℝ ∙ x₀)ᗮ : Set (EuclideanSpace ℝ (Fin d))) := by
      ext u; simp [B, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [hsub]
    refine Measure.addHaar_submodule volume (ℝ ∙ x₀)ᗮ fun htop ↦ hx₀ ?_
    exact inner_self_eq_zero.mp
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (htop ▸ Submodule.mem_top))
  · set c : ℝ := 1 / 2
    have hc0 : 0 < c := by norm_num
    have hc1 : c < 1 := by norm_num
    have hbd : Bornology.IsBounded (Set.range fun n : ℕ ↦ (c ^ n) • x₀) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨‖x₀‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hc0.le n)]
      exact mul_le_of_le_one_left hx₀_pos.le (pow_le_one₀ hc0.le hc1.le)
    refine Measure.addHaar_eq_zero_of_disjoint_translates volume
      (fun n : ℕ ↦ (c ^ n) • x₀) hbd ?_ hB_meas
    intro m n hmn
    simp only [Function.onFun, image_add_left, singleton_add, disjoint_left, mem_preimage]
    intro y hym hyn
    set u₁ : EuclideanSpace ℝ (Fin d) := -((c ^ m) • x₀) + y
    set u₂ : EuclideanSpace ℝ (Fin d) := -((c ^ n) • x₀) + y
    set t : ℝ := c ^ m - c ^ n
    have ht_ne : t ≠ 0 := sub_ne_zero.mpr fun heq ↦
      hmn (StrictAnti.injective (pow_right_strictAnti₀ hc0 hc1) heq)
    have hu₂_eq : u₂ = u₁ + t • x₀ := by dsimp only [u₁, u₂, t]; rw [sub_smul]; abel
    have hm_eq : ⟪x₀, u₁⟫ = -ζ₀ * ‖x₀‖ * ‖u₁‖ := hym
    have hn_eq : ⟪x₀, u₂⟫ = -ζ₀ * ‖x₀‖ * ‖u₂‖ := hyn
    have hinner2 : ⟪x₀, u₂⟫ = ⟪x₀, u₁⟫ + t * ‖x₀‖ ^ 2 := by
      rw [hu₂_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_rel : -ζ₀ * ‖u₂‖ = -ζ₀ * ‖u₁‖ + t * ‖x₀‖ := by
      apply mul_right_cancel₀ hx₀_pos.ne'
      calc (-ζ₀ * ‖u₂‖) * ‖x₀‖ = -ζ₀ * ‖x₀‖ * ‖u₂‖ := by ring
        _ = ⟪x₀, u₁⟫ + t * ‖x₀‖ ^ 2 := hn_eq.symm.trans hinner2
        _ = (-ζ₀ * ‖u₁‖ + t * ‖x₀‖) * ‖x₀‖ := by rw [hm_eq]; ring
    have hsq_diff : ζ₀ ^ 2 * (‖u₂‖ ^ 2 - ‖u₁‖ ^ 2) =
        2 * t * ‖x₀‖ * (-ζ₀ * ‖u₁‖) + t ^ 2 * ‖x₀‖ ^ 2 := by
      have hsq : (-ζ₀ * ‖u₂‖) ^ 2 = (-ζ₀ * ‖u₁‖ + t * ‖x₀‖) ^ 2 := by rw [hnorm_rel]
      linear_combination hsq
    have hnorm2_sq : ‖u₂‖ ^ 2 - ‖u₁‖ ^ 2 = 2 * t * ⟪x₀, u₁⟫ + t ^ 2 * ‖x₀‖ ^ 2 := by
      rw [hu₂_eq, norm_add_sq_real, inner_smul_right, real_inner_comm u₁ x₀, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hsub : ‖u₂‖ ^ 2 - ‖u₁‖ ^ 2 = 2 * t * ‖x₀‖ * (-ζ₀ * ‖u₁‖) + t ^ 2 * ‖x₀‖ ^ 2 := by
      rw [hnorm2_sq, hm_eq]; ring
    have hdiff0 : ‖u₂‖ ^ 2 - ‖u₁‖ ^ 2 = 0 := by
      have heq : ζ₀ ^ 2 * (‖u₂‖ ^ 2 - ‖u₁‖ ^ 2) = ‖u₂‖ ^ 2 - ‖u₁‖ ^ 2 := hsq_diff.trans hsub.symm
      have hfac : (1 - ζ₀ ^ 2) * (‖u₂‖ ^ 2 - ‖u₁‖ ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (by nlinarith)
    have hnorm_eq : ‖u₂‖ = ‖u₁‖ := by nlinarith [norm_nonneg u₁, norm_nonneg u₂]
    have htx0 : t * ‖x₀‖ = 0 := by have := hnorm_rel; rw [hnorm_eq] at this; linarith
    exact ht_ne ((mul_eq_zero.mp htx0).resolve_right hx₀_pos.ne')

private lemma integrable_min_one_sq_alphaStable {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(d : ℝ) - α))
      volume := by
  have h1 : IntegrableOn
      (fun u : EuclideanSpace ℝ (Fin d) ↦ min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(d : ℝ) - α))
      (Metric.ball 0 1) volume := by
    refine (integrableOn_ball_alphaStable_sq hd hα2 zero_le_one).congr_fun (fun u hu ↦ ?_)
      measurableSet_ball
    rw [Metric.mem_ball, dist_zero_right] at hu; rw [min_eq_right (by nlinarith [norm_nonneg u])]
  have h2 : IntegrableOn
      (fun u : EuclideanSpace ℝ (Fin d) ↦ min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(d : ℝ) - α))
      (Metric.ball 0 1)ᶜ volume := by
    refine (integrableOn_complBall_alphaStable_rpow (p := 0) hd hα0 zero_lt_one).congr_fun
      (fun u hu ↦ ?_) measurableSet_ball.compl
    have hu1 : 1 ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    dsimp only; rw [min_eq_left (by nlinarith), Real.rpow_zero]
  exact integrableOn_univ.mp (by simpa only [union_compl_self] using h1.union h2)

private lemma norm_symbolIntegrand_le_small {d : ℕ} {ξ u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ < 1) : ‖levyTypeSymbolIntegrand ξ u‖ ≤ 3 * ‖ξ‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [levyTypeSymbolIntegrand_apply, ite_eq_left_iff.mpr (fun h ↦ (h hu).elim)]
  set θ : ℝ := ⟪ξ, u⟫
  have hrew : 1 - Complex.exp ((θ : ℂ) * Complex.I) + (θ : ℂ) * Complex.I =
      -(Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I) := by ring
  rw [hrew, norm_neg]
  have hcexp : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 3 * θ ^ 2 := by
    by_cases hθ : |θ| ≤ 1
    · have hnorm : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hθ
      have h1 := Complex.norm_exp_sub_one_sub_id_le hnorm
      have hsq : ‖(θ : ℂ) * Complex.I‖ ^ 2 = θ ^ 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
      rw [hsq] at h1; nlinarith [sq_nonneg θ]
    · have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp_ofReal_mul_I]
      calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
          ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ + ‖(θ : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ ≤ (‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) + |θ| :=
            add_le_add (norm_sub_le _ _) (by simp [Complex.norm_real, Real.norm_eq_abs])
        _ = 2 + |θ| := by rw [hexp, norm_one]; ring
        _ ≤ 3 * θ ^ 2 := by nlinarith [not_le.mp hθ, sq_abs θ]
  have hcs : |θ| ≤ ‖ξ‖ * ‖u‖ := abs_real_inner_le_norm ξ u
  calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
      ≤ 3 * |θ| ^ 2 := by rwa [sq_abs]
    _ ≤ 3 * (‖ξ‖ * ‖u‖) ^ 2 := by gcongr
    _ = 3 * ‖ξ‖ ^ 2 * ‖u‖ ^ 2 := by ring

private lemma norm_symbolIntegrand_le_large {d : ℕ} {ξ u : EuclideanSpace ℝ (Fin d)}
    (hu : 1 ≤ ‖u‖) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ‖levyTypeSymbolIntegrand ξ u‖ ≤ 2 * ‖ξ‖ ^ q * ‖u‖ ^ q := by
  have hnot : ¬ ‖u‖ < 1 := not_lt.mpr hu
  rw [levyTypeSymbolIntegrand_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), add_zero]
  set θ : ℝ := ⟪ξ, u⟫
  have h1 : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 2 := by
    have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp_ofReal_mul_I]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_one, hexp]; ring)
  by_cases hprod : ‖ξ‖ * ‖u‖ ≤ 1
  · have hcs : |θ| ≤ ‖ξ‖ * ‖u‖ := abs_real_inner_le_norm ξ u
    have hnorm_z : ‖(θ : ℂ) * Complex.I‖ = |θ| := by simp [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 2 * |θ| := by
      rw [norm_sub_rev, ← hnorm_z]
      exact Complex.norm_exp_sub_one_le (hnorm_z ▸ hcs.trans hprod)
    have hpow : ‖ξ‖ * ‖u‖ ≤ (‖ξ‖ * ‖u‖) ^ q := by
      by_cases h0 : ‖ξ‖ * ‖u‖ = 0
      · rw [h0]; exact Real.rpow_nonneg le_rfl q
      · exact (Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (by positivity) (Ne.symm h0)) hprod hq1)
    calc ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 2 * (‖ξ‖ * ‖u‖) ^ q := by linarith
      _ = 2 * ‖ξ‖ ^ q * ‖u‖ ^ q := by rw [Real.mul_rpow (norm_nonneg ξ) (norm_nonneg u)]; ring
  · have hpow : 1 ≤ ‖ξ‖ ^ q * ‖u‖ ^ q := by
      rw [← Real.mul_rpow (norm_nonneg ξ) (norm_nonneg u)]
      exact Real.one_le_rpow (not_le.mp hprod).le hq0
    nlinarith

private lemma symbol_jumpIntegral_eq {d : ℕ} (α β ζ₀ : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ u, levyTypeSymbolIntegrand ξ u ∂(skewConeAlphaStableKernel d α β ζ₀ x) =
      ∫ u, ((negCone x ζ₀).indicator (fun v : EuclideanSpace ℝ (Fin d) ↦
          originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖v‖ ^ (-(d : ℝ) - α)) u) •
        levyTypeSymbolIntegrand ξ u ∂volume := by
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖v‖ ^ (-(d : ℝ) - α)
  have hw_nn : ∀ v, 0 ≤ w v := fun v ↦
    mul_nonneg (mul_nonneg (originCutoff_nonneg x) (by positivity))
      (Real.rpow_nonneg (norm_nonneg v) _)
  rw [skewConeAlphaStableKernel_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator (measurableSet_negCone x ζ₀)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ negCone x ζ₀
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, ENNReal.toReal_ofReal (hw_nn u)]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, zero_smul]

/-- Standing pseudo-differential symbol regularity `(A1')` (`HasBoundedContSymbol`) for
`radialNegDrift η` and `skewConeAlphaStableKernel d α β ζ₀` when $0 < d$, $0 < \alpha < 2$,
$-1 < \zeta_0 < 1$, and $0 < \eta$. -/
theorem hasBoundedContSymbol_skewConeAlphaStableKernel {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (β : ℝ)
    {ζ₀ : ℝ} (hζ_gt : -1 < ζ₀) (hζ1 : ζ₀ < 1) {η : ℝ} (hη : 0 < η) :
    HasBoundedContSymbol
      (levyTypeSymbol (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)) := by
  rw [hasBoundedContSymbol_iff]
  have hI_int := integrable_min_one_sq_alphaStable hd hα0 hα2
  set I₀ : ℝ :=
    ∫ u : EuclideanSpace ℝ (Fin d), min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(d : ℝ) - α) ∂volume
  have hI₀_nn : 0 ≤ I₀ :=
    integral_nonneg fun u ↦ mul_nonneg (le_min zero_le_one (sq_nonneg _))
      (Real.rpow_nonneg (norm_nonneg u) _)
  have hmeas_sym : ∀ ξ : EuclideanSpace ℝ (Fin d), Measurable (levyTypeSymbolIntegrand ξ) :=
    fun ξ ↦ ((by fun_prop : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
      1 - Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I)).add
      (Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        (by fun_prop) measurable_const))
  refine ⟨fun R ↦ ?_, fun ξ ↦ ?_,
    fun x ↦ levyTypeSymbol_zero (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) x⟩
  · set R₀ : ℝ := max R 0
    set W_R : ℝ := max 1 ((1 + R₀ ^ 2) ^ (β / 2))
    have hWR_nn : 0 ≤ W_R := zero_le_one.trans (le_max_left _ _)
    refine ⟨R₀ ^ η * R₀ + (2 + 3 * R₀ ^ 2) * (W_R * I₀), fun x hx ξ hξ ↦ ?_⟩
    have hxR : ‖x‖ ≤ R₀ := hx.trans (le_max_left R 0)
    have hξR : ‖ξ‖ ≤ R₀ := hξ.trans (le_max_left R 0)
    have hν := isLevyMeasure_skewConeAlphaStableKernel hd hα0 hα2 β ζ₀ x
    have hdr : ‖radialNegDrift η x‖ ≤ R₀ ^ η := norm_radialNegDrift_le_rpow hη.le hxR
    have hwt : originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ W_R := by
      have h1 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
      have h2 : 1 + ‖x‖ ^ 2 ≤ 1 + R₀ ^ 2 := by gcongr
      have hr : (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ W_R := by
        rcases le_or_gt 0 (β / 2) with hβ0 | hβ0
        · exact (Real.rpow_le_rpow (by positivity) h2 hβ0).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one h1 hβ0.le).trans_eq (Real.one_rpow _)
            |>.trans (le_max_left _ _)
      exact (mul_le_of_le_one_left (by positivity) (originCutoff_le_one x)).trans hr
    have hjump : ∫ u, min (1 : ℝ) (‖u‖ ^ 2) ∂(skewConeAlphaStableKernel d α β ζ₀ x) ≤
        W_R * I₀ := by
      set w : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
        originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖v‖ ^ (-(d : ℝ) - α)
      have hw_nn : ∀ v, 0 ≤ w v := fun v ↦
        mul_nonneg (mul_nonneg (originCutoff_nonneg x) (by positivity))
          (Real.rpow_nonneg (norm_nonneg v) _)
      rw [skewConeAlphaStableKernel_apply,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        ← integral_indicator (measurableSet_negCone x ζ₀)]
      have hle_pt : ∀ u : EuclideanSpace ℝ (Fin d),
          (negCone x ζ₀).indicator
            (fun v ↦ (ENNReal.ofReal (w v)).toReal • min (1 : ℝ) (‖v‖ ^ 2)) u ≤
          W_R * (min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(d : ℝ) - α)) := fun u ↦ by
        by_cases hu : u ∈ negCone x ζ₀
        · rw [Set.indicator_of_mem hu, ENNReal.toReal_ofReal (hw_nn u), smul_eq_mul]
          dsimp only [w]
          exact (mul_le_mul_of_nonneg_right hwt
            (mul_nonneg (le_min zero_le_one (sq_nonneg _))
              (Real.rpow_nonneg (norm_nonneg u) _))).trans_eq' (by ring)
        · rw [Set.indicator_of_notMem hu]
          exact mul_nonneg hWR_nn (mul_nonneg (le_min zero_le_one (sq_nonneg _))
            (Real.rpow_nonneg (norm_nonneg u) _))
      have hint_ind : Integrable
          (fun u : EuclideanSpace ℝ (Fin d) ↦ (negCone x ζ₀).indicator
            (fun v ↦ (ENNReal.ofReal (w v)).toReal • min (1 : ℝ) (‖v‖ ^ 2)) u) volume := by
        refine (hI_int.const_mul W_R).mono'
          ((Measurable.indicator (by fun_prop) (measurableSet_negCone x ζ₀)).aestronglyMeasurable)
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_of_nonneg (by
          by_cases hu : u ∈ negCone x ζ₀
          · rw [Set.indicator_of_mem hu, smul_eq_mul]
            exact mul_nonneg ENNReal.toReal_nonneg (le_min zero_le_one (sq_nonneg _))
          · simp [Set.indicator_of_notMem hu])]
        exact hle_pt u
      exact (integral_mono hint_ind (hI_int.const_mul W_R) hle_pt).trans_eq
        (integral_const_mul W_R _)
    exact (norm_levyTypeSymbol_le (radialNegDrift η) hν ξ).trans (by gcongr)
  · have hdr_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        -((⟪radialNegDrift η x, ξ⟫ : ℂ) * Complex.I) :=
      ((Complex.continuous_ofReal.comp
        ((continuous_radialNegDrift hη).inner continuous_const)).mul continuous_const).neg
    have hjump_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ u, levyTypeSymbolIntegrand ξ u ∂(skewConeAlphaStableKernel d α β ζ₀ x) := by
      rw [continuous_iff_continuousAt]; intro x₀
      by_cases hx₀ : x₀ = 0
      · subst hx₀
        refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
          (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        rw [symbol_jumpIntegral_eq, originCutoff_eq_zero_of_le_half hx.le]; simp
      · set R₁ : ℝ := ‖x₀‖ + 1
        set W₁ : ℝ := max 1 ((1 + R₁ ^ 2) ^ (β / 2))
        have hW₁_nn : 0 ≤ W₁ := zero_le_one.trans (le_max_left _ _)
        let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
          (W₁ * (2 + 3 * ‖ξ‖ ^ 2)) * (min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(d : ℝ) - α))
        simp_rw [fun x ↦ symbol_jumpIntegral_eq α β ζ₀ x ξ]
        refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_
          (hI_int.const_mul (W₁ * (2 + 3 * ‖ξ‖ ^ 2))) ?_
        · refine Eventually.of_forall fun x ↦ ?_
          have hm : Measurable fun v : EuclideanSpace ℝ (Fin d) ↦
              originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖v‖ ^ (-(d : ℝ) - α) := by fun_prop
          exact ((hm.indicator (measurableSet_negCone x ζ₀)).smul
            (hmeas_sym ξ)).aestronglyMeasurable
        · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
          have hxR₁ : ‖x‖ ≤ R₁ := by
            rw [Metric.mem_ball, dist_eq_norm] at hx; linarith [norm_sub_norm_le x x₀]
          have hwt : originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ W₁ := by
            have h1 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
            have h2 : 1 + ‖x‖ ^ 2 ≤ 1 + R₁ ^ 2 := by gcongr
            have hr : (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ W₁ := by
              rcases le_or_gt 0 (β / 2) with hβ0 | hβ0
              · exact (Real.rpow_le_rpow (by positivity) h2 hβ0).trans (le_max_right _ _)
              · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one h1 hβ0.le).trans_eq
                  (Real.one_rpow _) |>.trans (le_max_left _ _)
            exact (mul_le_of_le_one_left (by positivity) (originCutoff_le_one x)).trans hr
          refine ae_of_all _ fun u ↦ ?_
          dsimp only [bound]
          by_cases hu : u ∈ negCone x ζ₀
          · rw [Set.indicator_of_mem hu, norm_smul,
              Real.norm_of_nonneg (mul_nonneg (mul_nonneg (originCutoff_nonneg x) (by positivity))
                (Real.rpow_nonneg (norm_nonneg u) _))]
            have hsym : ‖levyTypeSymbolIntegrand ξ u‖ ≤
                (2 + 3 * ‖ξ‖ ^ 2) * min (1 : ℝ) (‖u‖ ^ 2) := by
              by_cases hu1 : ‖u‖ < 1
              · rw [min_eq_right (by nlinarith [norm_nonneg u])]
                exact (norm_symbolIntegrand_le_small hu1).trans (by nlinarith [sq_nonneg ‖u‖])
              · rw [min_eq_left (by nlinarith [not_lt.mp hu1]), mul_one]
                have hl := norm_symbolIntegrand_le_large (ξ := ξ) (not_lt.mp hu1) le_rfl zero_le_one
                rw [Real.rpow_zero, Real.rpow_zero, mul_one, mul_one] at hl
                exact hl.trans (by nlinarith [sq_nonneg ‖ξ‖])
            refine (mul_le_mul (mul_le_mul_of_nonneg_right hwt (Real.rpow_nonneg (norm_nonneg u) _))
              hsym (norm_nonneg _) (mul_nonneg hW₁_nn
                (Real.rpow_nonneg (norm_nonneg u) _))).trans_eq (by ring)
          · rw [Set.indicator_of_notMem hu, zero_smul, norm_zero]
            exact mul_nonneg (by positivity)
              (mul_nonneg (le_min zero_le_one (sq_nonneg _))
                (Real.rpow_nonneg (norm_nonneg u) _))
        · have hB0 := volume_coneBoundary_eq_zero hx₀ hζ_gt hζ1
          have h00 : (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := by
            have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd; exact measure_singleton 0
          have hae_not : ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume,
              u ≠ 0 ∧ ⟪x₀, u⟫ ≠ -ζ₀ * ‖x₀‖ * ‖u‖ := by
            rw [MeasureTheory.ae_iff]
            refine measure_mono_null (fun u hu ↦ ?_) (measure_union_null h00 hB0)
            by_cases hu0 : u = 0
            · exact Or.inl hu0
            · exact Or.inr (Classical.not_not.mp fun hne ↦ hu ⟨hu0, hne⟩)
          filter_upwards [hae_not] with u ⟨_, hne⟩
          have hw_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
              ((originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖u‖ ^ (-(d : ℝ) - α)) •
                levyTypeSymbolIntegrand ξ u) := by
            have hbase : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) + ‖x‖ ^ 2 :=
              continuous_const.add (continuous_norm.pow 2)
            exact ((continuous_originCutoff.mul
              (hbase.rpow_const fun y ↦ Or.inl (by linarith [sq_nonneg ‖y‖]))).mul
              continuous_const).smul continuous_const
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine (hw_cont.continuousAt (x := x₀)).congr ?_
            have ho : IsOpen {x : EuclideanSpace ℝ (Fin d) | ⟪x, u⟫ < -ζ₀ * ‖x‖ * ‖u‖} :=
              isOpen_lt (continuous_id.inner continuous_const)
                ((continuous_const.mul continuous_norm).mul continuous_const)
            filter_upwards [ho.mem_nhds hlt] with x hx_lt
            rw [Set.indicator_of_mem (mem_negCone_iff.mpr (le_of_lt hx_lt))]
          · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
            have ho : IsOpen {x : EuclideanSpace ℝ (Fin d) | -ζ₀ * ‖x‖ * ‖u‖ < ⟪x, u⟫} :=
              isOpen_lt ((continuous_const.mul continuous_norm).mul continuous_const)
                (continuous_id.inner continuous_const)
            filter_upwards [ho.mem_nhds hgt] with x hx_gt
            have hnot : u ∉ negCone x ζ₀ := fun hc ↦ not_le_of_gt hx_gt (mem_negCone_iff.mp hc)
            rw [Set.indicator_of_notMem hnot, zero_smul]
    exact hdr_cont.add hjump_cont

/-- Standing large-scale vanishing symbol condition `(A1'')` (`HasVanishingLargeScaleSymbol`) for
`radialNegDrift η` and `skewConeAlphaStableKernel d α β ζ₀` when $0 < d$, $0 < \alpha < 2$,
$\beta < \min(\alpha, 1)$, and $0 \le \eta < 1$. -/
theorem hasVanishingLargeScaleSymbol_skewConeAlphaStableKernel {d : ℕ} (hd : 0 < d)
    {α β : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hβ : β < min α 1) (ζ₀ : ℝ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    HasVanishingLargeScaleSymbol
      (levyTypeSymbol (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)) := by
  rw [hasVanishingLargeScaleSymbol_iff]
  have hmax_lt : max β 0 < min α 1 := max_lt hβ (lt_min hα0 zero_lt_one)
  set q : ℝ := (max β 0 + min α 1) / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith [le_max_right β 0]
  have hq_le1 : q ≤ 1 := by dsimp only [q]; linarith [min_le_right α 1, hmax_lt]
  have hq_lt_α : q < α := by dsimp only [q]; linarith [min_le_left α 1, hmax_lt]
  have hβ_lt_q : max β 0 < q := by dsimp only [q]; linarith
  have hmeas_sym : ∀ ξ : EuclideanSpace ℝ (Fin d), Measurable (levyTypeSymbolIntegrand ξ) :=
    fun ξ ↦ ((by fun_prop : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
      1 - Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I)).add
      (Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        (by fun_prop) measurable_const))
  set C_w : ℝ := max 1 ((2 : ℝ) ^ (β / 2))
  have hCw_nn : 0 ≤ C_w := zero_le_one.trans (le_max_left _ _)
  set C_b : ℝ := C_w * (3 * (unitSphereArea d / (2 - α)))
  set C_c : ℝ := C_w * (2 * (unitSphereArea d / (α - q)))
  have htend1 : Tendsto (fun R : ℝ ↦ R ^ (η - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hη1)
  have htend2 : Tendsto (fun R : ℝ ↦ C_b * R ^ (max β 0 - 2)) atTop (𝓝 0) := by
    have hneg : 0 < -(max β 0 - 2) := by linarith [min_le_right α 1, hmax_lt]
    simpa only [mul_zero, neg_neg] using (tendsto_rpow_neg_atTop hneg).const_mul C_b
  have htend3 : Tendsto (fun R : ℝ ↦ C_c * R ^ (max β 0 - q)) atTop (𝓝 0) := by
    have hneg : 0 < -(max β 0 - q) := by linarith
    simpa only [mul_zero, neg_neg] using (tendsto_rpow_neg_atTop hneg).const_mul C_c
  have htend : Tendsto
      (fun R : ℝ ↦ R ^ (η - 1) + (C_b * R ^ (max β 0 - 2) + C_c * R ^ (max β 0 - q)))
      atTop (𝓝 0) := by
    simpa only [add_zero] using htend1.add (htend2.add htend3)
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (htend.eventually (eventually_le_nhds hε)))
  refine ⟨max R₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1), fun R hR x hx ξ hξ ↦ ?_⟩
  have hR_ge1 : 1 ≤ R := (le_max_right R₁ 1).trans hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hR_eps : R ^ (η - 1) + (C_b * R ^ (max β 0 - 2) + C_c * R ^ (max β 0 - q)) ≤ ε :=
    (hR₁ R ((le_max_left R₁ 1).trans hR)).2
  have hdr_le : ‖-((⟪radialNegDrift η x, ξ⟫ : ℂ) * Complex.I)‖ ≤ R ^ (η - 1) := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hpow : R ^ η * R⁻¹ = R ^ (η - 1) := by
      rw [← Real.rpow_neg_one R, ← Real.rpow_add hR_pos, sub_eq_add_neg]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (norm_radialNegDrift_le_rpow hη0 hx) hξ
        (norm_nonneg _) (Real.rpow_nonneg hR_pos.le η)).trans_eq hpow)
  have hwt_le : originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ C_w * R ^ (max β 0) := by
    have h1 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    have h2R : 1 + ‖x‖ ^ 2 ≤ 2 * R ^ 2 := by
      have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
      have h1R : 1 ≤ R ^ 2 := one_le_pow₀ hR_ge1
      linarith
    have hbase : (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ C_w * R ^ (max β 0) := by
      rcases le_or_gt β 0 with hβ0 | hβ0
      · rw [max_eq_right hβ0, Real.rpow_zero, mul_one]
        exact (Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by linarith)).trans_eq
          (Real.one_rpow _) |>.trans (le_max_left _ _)
      · rw [max_eq_left hβ0.le]
        have hr : (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ (2 * R ^ 2) ^ (β / 2) :=
          Real.rpow_le_rpow (by positivity) h2R (by linarith)
        have hsp : (2 * R ^ 2) ^ (β / 2) = (2 : ℝ) ^ (β / 2) * R ^ β := by
          rw [Real.mul_rpow zero_le_two (sq_nonneg R), ← Real.rpow_natCast R 2,
            ← Real.rpow_mul hR_pos.le, Nat.cast_ofNat]
          ring_nf
        exact hr.trans (hsp ▸ mul_le_mul_of_nonneg_right (le_max_right 1 _)
          (Real.rpow_nonneg hR_pos.le β))
    exact (mul_le_of_le_one_left (by positivity) (originCutoff_le_one x)).trans hbase
  let dom : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    if ‖u‖ < 1 then 3 * (R⁻¹) ^ 2 * (‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α))
    else 2 * (R⁻¹) ^ q * (‖u‖ ^ q * ‖u‖ ^ (-(d : ℝ) - α))
  have hdom_nn : ∀ u, 0 ≤ dom u := fun u ↦ by dsimp only [dom]; split_ifs <;> positivity
  have hdom_ball : IntegrableOn dom (Metric.ball 0 1) volume := by
    have hb0 : IntegrableOn
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          3 * (R⁻¹) ^ 2 * (‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α))) (Metric.ball 0 1) volume :=
      (integrableOn_ball_alphaStable_sq hd hα2 zero_le_one).const_mul (3 * (R⁻¹) ^ 2)
    refine hb0.congr_fun (fun u hu ↦ ?_) measurableSet_ball
    rw [Metric.mem_ball, dist_zero_right] at hu; simp [dom, hu]
  have hdom_compl : IntegrableOn dom (Metric.ball 0 1)ᶜ volume := by
    have hc0 : IntegrableOn
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          2 * (R⁻¹) ^ q * (‖u‖ ^ q * ‖u‖ ^ (-(d : ℝ) - α))) (Metric.ball 0 1)ᶜ volume :=
      (integrableOn_complBall_alphaStable_rpow hd hq_lt_α zero_lt_one).const_mul (2 * (R⁻¹) ^ q)
    refine hc0.congr_fun (fun u hu ↦ ?_) measurableSet_ball.compl
    have hu1 : ¬ ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    simp [dom, hu1]
  have hdom_int : Integrable dom volume :=
    integrableOn_univ.mp (by simpa only [union_compl_self] using hdom_ball.union hdom_compl)
  have hb : ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, dom u ∂volume =
      3 * (R⁻¹) ^ 2 * (unitSphereArea d / (2 - α)) := by
    have hcg : ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, dom u ∂volume =
        ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          (3 * (R⁻¹) ^ 2) * (‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α)) ∂volume :=
      setIntegral_congr_fun measurableSet_ball fun u hu ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hu; simp [dom, hu]
    rw [hcg, integral_const_mul, integral_ball_alphaStable_sq hd hα2 zero_le_one,
      Real.one_rpow, mul_one]
  have hc : ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ, dom u ∂volume =
      2 * (R⁻¹) ^ q * (unitSphereArea d / (α - q)) := by
    have hcg : ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ, dom u ∂volume =
        ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
          (2 * (R⁻¹) ^ q) * (‖u‖ ^ q * ‖u‖ ^ (-(d : ℝ) - α)) ∂volume :=
      setIntegral_congr_fun measurableSet_ball.compl fun u hu ↦ by
        have hu1 : ¬ ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
        simp [dom, hu1]
    rw [hcg, integral_const_mul, integral_complBall_alphaStable_rpow hd hq_lt_α zero_lt_one,
      Real.one_rpow, mul_one]
  have hdom_val : ∫ u, dom u ∂volume =
      3 * (R⁻¹) ^ 2 * (unitSphereArea d / (2 - α)) +
        2 * (R⁻¹) ^ q * (unitSphereArea d / (α - q)) := by
    rw [← integral_add_compl measurableSet_ball hdom_int, hb, hc]
  have hpt : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖levyTypeSymbolIntegrand ξ u‖ * ‖u‖ ^ (-(d : ℝ) - α) ≤ dom u := fun u ↦ by
    dsimp only [dom]
    split_ifs with hu
    · have hξ2 : ‖ξ‖ ^ 2 ≤ (R⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hξ 2
      have h2 : ‖levyTypeSymbolIntegrand ξ u‖ ≤ 3 * (R⁻¹) ^ 2 * ‖u‖ ^ 2 :=
        (norm_symbolIntegrand_le_small hu).trans (by gcongr)
      exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg u) _)).trans_eq (by ring)
    · have hξq : ‖ξ‖ ^ q ≤ (R⁻¹) ^ q := Real.rpow_le_rpow (norm_nonneg ξ) hξ hq_pos.le
      have h2 : ‖levyTypeSymbolIntegrand ξ u‖ ≤ 2 * (R⁻¹) ^ q * ‖u‖ ^ q :=
        (norm_symbolIntegrand_le_large (not_lt.mp hu) hq_pos.le hq_le1).trans (by gcongr)
      exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg u) _)).trans_eq (by ring)
  have hjump_le : ‖∫ u, levyTypeSymbolIntegrand ξ u ∂(skewConeAlphaStableKernel d α β ζ₀ x)‖ ≤
      C_b * R ^ (max β 0 - 2) + C_c * R ^ (max β 0 - q) := by
    rw [symbol_jumpIntegral_eq]
    have hle_pt : ∀ u : EuclideanSpace ℝ (Fin d),
        ‖((negCone x ζ₀).indicator
          (fun v : EuclideanSpace ℝ (Fin d) ↦
            originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖v‖ ^ (-(d : ℝ) - α)) u) •
          levyTypeSymbolIntegrand ξ u‖ ≤ (C_w * R ^ (max β 0)) * dom u := fun u ↦ by
      by_cases hu : u ∈ negCone x ζ₀
      · rw [Set.indicator_of_mem hu, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (originCutoff_nonneg x) (by positivity))
            (Real.rpow_nonneg (norm_nonneg u) _))]
        exact (mul_le_mul hwt_le (hpt u)
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg u) _))
          (mul_nonneg hCw_nn (Real.rpow_nonneg hR_pos.le _))).trans_eq' (by ring)
      · rw [Set.indicator_of_notMem hu, zero_smul, norm_zero]
        exact mul_nonneg (mul_nonneg hCw_nn (Real.rpow_nonneg hR_pos.le _)) (hdom_nn u)
    have hnorm_int : Integrable
        (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖((negCone x ζ₀).indicator
          (fun v : EuclideanSpace ℝ (Fin d) ↦
            originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖v‖ ^ (-(d : ℝ) - α)) u) •
          levyTypeSymbolIntegrand ξ u‖) volume := by
      have hm : Measurable fun v : EuclideanSpace ℝ (Fin d) ↦
          originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖v‖ ^ (-(d : ℝ) - α) := by fun_prop
      refine (hdom_int.const_mul (C_w * R ^ (max β 0))).mono'
        ((hm.indicator (measurableSet_negCone x ζ₀)).smul
          (hmeas_sym ξ)).norm.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hle_pt u
    have hpow2 : R ^ (max β 0) * (R⁻¹) ^ 2 = R ^ (max β 0 - 2) := by
      rw [← Real.rpow_neg_one R, ← Real.rpow_natCast (R ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul hR_pos.le, Nat.cast_ofNat, ← Real.rpow_add hR_pos]
      congr 1; ring
    have hpowq : R ^ (max β 0) * (R⁻¹) ^ q = R ^ (max β 0 - q) := by
      rw [← Real.rpow_neg_one R, ← Real.rpow_mul hR_pos.le, ← Real.rpow_add hR_pos]
      congr 1; ring
    calc
      ‖∫ u, ((negCone x ζ₀).indicator
          (fun v : EuclideanSpace ℝ (Fin d) ↦
            originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖v‖ ^ (-(d : ℝ) - α)) u) •
          levyTypeSymbolIntegrand ξ u ∂volume‖
          ≤ ∫ u, (C_w * R ^ (max β 0)) * dom u ∂volume :=
            (norm_integral_le_integral_norm _).trans
              (integral_mono hnorm_int (hdom_int.const_mul _) hle_pt)
      _ = C_b * R ^ (max β 0 - 2) + C_c * R ^ (max β 0 - q) := by
          rw [integral_const_mul, hdom_val]
          dsimp only [C_b, C_c]
          rw [← hpow2, ← hpowq]; ring
  rw [levyTypeSymbol_apply]
  exact (norm_add_le _ _).trans ((add_le_add hdr_le hjump_le).trans hR_eps)

end StandingSymbolConditions

/-! ### Concrete Canonical Instantiations -/

section CanonicalWitnesses

/-- Concrete canonical instantiation of the multivariate skewed-cone $\alpha$-stable example
with $d = 2$, $p = 1/2$, $\zeta_0 = 3/4$, $\alpha = 3/2$, $\beta = 3/4$, and $\eta = 1/2$ (via
$\lambda = 1/2$), jointly satisfying `(A1')`, `(A1'')`, and `IsGeneratorLyapunov`. -/
theorem exists_isGeneratorLyapunov_skewCone_canonical :
    let d : ℕ := 2
    let α : ℝ := 3 / 2
    let β : ℝ := 3 / 4
    let ζ₀ : ℝ := 3 / 4
    let η : ℝ := 1 / 2
    let p : ℝ := 1 / 2
    let V : EuclideanSpace ℝ (Fin d) → ℝ :=
      radialPowerLyapunov p (canonicalRadialCutoff d p)
    HasBoundedContSymbol
      (levyTypeSymbol (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)) ∧
    HasVanishingLargeScaleSymbol
      (levyTypeSymbol (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)) ∧
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov
        (levyTypeOp (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀))
        V (fun u : ℝ ↦ K * u ^ ((p - 1 + β) / p)) K_set C := by
  dsimp only
  refine ⟨hasBoundedContSymbol_skewConeAlphaStableKernel (by norm_num) (by norm_num)
      (by norm_num) _ (by norm_num) (by norm_num) (by norm_num),
    hasVanishingLargeScaleSymbol_skewConeAlphaStableKernel (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) _ (by norm_num) (by norm_num), ?_⟩
  exact exists_isGeneratorLyapunov_skewCone_gt_one (by norm_num) (by norm_num) (by norm_num)
    (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isRadialCutoff_canonicalRadialCutoff (by norm_num))

/-- Concrete canonical instantiation of the multivariate skewed-cone $\alpha$-stable example in
the $0 < \alpha < 1$ regime with $d = 2$, $p = 1/2$, $\zeta_0 = 3/4$, $\alpha = 19/20$,
$\beta = 3/4$, and $\eta = 1/2$ (via $\lambda = 1/2$), jointly satisfying `(A1')`, `(A1'')`,
and `IsGeneratorLyapunov`. -/
theorem exists_isGeneratorLyapunov_skewCone_lt_one_canonical :
    let d : ℕ := 2
    let α : ℝ := 19 / 20
    let β : ℝ := 3 / 4
    let ζ₀ : ℝ := 3 / 4
    let η : ℝ := 1 / 2
    let p : ℝ := 1 / 2
    let V : EuclideanSpace ℝ (Fin d) → ℝ :=
      radialPowerLyapunov p (canonicalRadialCutoff d p)
    HasBoundedContSymbol
      (levyTypeSymbol (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)) ∧
    HasVanishingLargeScaleSymbol
      (levyTypeSymbol (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)) ∧
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov
        (levyTypeOp (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀))
        V (fun u : ℝ ↦ K * u ^ ((p + β - α) / p)) K_set C := by
  dsimp only
  refine ⟨hasBoundedContSymbol_skewConeAlphaStableKernel (by norm_num) (by norm_num)
      (by norm_num) _ (by norm_num) (by norm_num) (by norm_num),
    hasVanishingLargeScaleSymbol_skewConeAlphaStableKernel (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) _ (by norm_num) (by norm_num), ?_⟩
  exact exists_isGeneratorLyapunov_skewCone_lt_one (by norm_num) (by norm_num) (by norm_num)
    (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (isRadialCutoff_canonicalRadialCutoff (by norm_num))

end CanonicalWitnesses

end Papers.arxiv_2509_19177
