module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00544.Hyperbolic.Geometry
public import Papers.arxiv_2510_00544.Spherical.Geometry
public import Papers.arxiv_2510_00544.Variational

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Energy Minimizers in $\mathbb{H}^2$ and $\mathbb{S}^2$

Global minimization results for the $\alpha$-moment-of-inertia energy functional
$$E_\alpha[\gamma] = \int_a^b \mathrm{dist}(\gamma(t), N)^\alpha |\gamma'(t)|\, dt$$
for curves joining two points $p_1, p_2$ collinear with the north pole $N$ in the hyperbolic plane
$\mathbb{H}^2$ (`HypPlane`) and the unit $2$-sphere $\mathbb{S}^2$ (`Sphere2`), together with the
south-pole geodesic energy computation in $\mathbb{S}^2$.

## Main declarations

* `dist_le_integral_hypSpeed`, `dist_le_integral_sphSpeed`: intrinsic distance is bounded above by
  arc-length for $C^1$ curves in $\mathbb{H}^2$ and $\mathbb{S}^2$.
* `hypEnergy_ray_eq`, `hypEnergy_ray_minimizer`, `hypEnergy_ray_minimizer_coord`: for all
  $\alpha \in \mathbb{R}$, the radial geodesic segment joining two points on a ray from
  $N \in \mathbb{H}^2$ globally minimizes $E_\alpha$ among all $C^1$ curves in
  $\mathbb{H}^2 \setminus \{N\}$.
* `hypNorthPoleGeodesic`, `hypNorthPoleGeodesic_def`, `dist_hypPsi_opposite`,
  `hypEnergy_geodesic_through_northPole_eq`, `hypEnergy_geodesic_through_northPole_minimizer`:
  for $\alpha > 0$, the geodesic segment through $N \in \mathbb{H}^2$ globally minimizes $E_\alpha$
  among all $C^1$ curves joining $p_1$ and $p_2$.
* `sphEnergy_ray_eq`, `sphEnergy_ray_minimizer`, `sphEnergy_ray_minimizer_coord`: for all
  $\alpha \in \mathbb{R}$, the minimizing radial geodesic segment from $N \in \mathbb{S}^2$
  globally minimizes $E_\alpha$ among all $C^1$ curves in $\mathbb{S}^2 \setminus \{N\}$.
* `sphNorthPoleGeodesic`, `sphNorthPoleGeodesic_def`, `dist_sphPsi_opposite`,
  `sphEnergy_geodesic_through_northPole_eq`, `sphEnergy_geodesic_through_northPole_minimizer`:
  for $\alpha > 0$, the minimizing geodesic through $N \in \mathbb{S}^2$ globally minimizes
  $E_\alpha$.
* `sphSouthPoleGeodesic`, `sphSouthPoleGeodesic_def`, `dist_sphPsi_opposite_south`,
  `sphSouthPoleGeodesic_mid_eq_southPole`, `sphEnergy_geodesic_through_southPole`: minimizing
  geodesic passing through the south pole $-N \in \mathbb{S}^2$ and its exact $\alpha$-energy.

## Source correspondence

* `stationary-curves-s2h2-submission.tex` (`arXiv:2510.00544v1`):
  Section 2.5 and Section 3.5 (`\label{ts1}` and south-pole remark).
-/

@[expose] public section

namespace Papers.arxiv_2510_00544

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

/-! ### Common Calculus and Arc-Length Helpers -/

section CommonHelpers

private lemma hasDerivAt_posPart_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max 0 y ^ p) (p * max 0 x ^ (p - 1)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (p * max 0 x ^ (p - 1)) x := by
      rw [max_eq_left hx.le, Real.zero_rpow hp1.ne', mul_zero]; exact hasDerivAt_const x 0
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [max_eq_left hy.le, Real.zero_rpow hp0.ne']
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [max_self, Real.zero_rpow hp0.ne', Real.zero_rpow hp1.ne',
      mul_zero, smul_zero, sub_zero, zero_add]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : Continuous (fun y : ℝ ↦ |y| ^ (p - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le
    have htend : Tendsto (fun y : ℝ ↦ |y| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [hp1.ne'] using (hcont.continuousAt (x := 0)).tendsto
    filter_upwards [htend.eventually (gt_mem_nhds hc)] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_left 0 y) p), Real.norm_eq_abs]
    calc max 0 y ^ p ≤ |y| ^ p := Real.rpow_le_rpow (le_max_left 0 y)
          (max_le (abs_nonneg y) (le_abs_self y)) hp0.le
      _ = |y| ^ (p - 1) * |y| := by
        rw [← Real.rpow_add_one' (abs_nonneg y) (by linarith), sub_add_cancel]
      _ ≤ c * |y| := mul_le_mul_of_nonneg_right hy.le (abs_nonneg y)
  · have hd : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * max 0 x ^ (p - 1)) x := by
      rw [max_eq_right hx.le]; exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [max_eq_right hy.le]

private lemma integral_max_rpow_mul_deriv {α u₁ u₂ : ℝ} (hα : 0 < α) (hu : u₁ ≤ u₂)
    {f f' : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc u₁ u₂))
    (hf' : ContinuousOn f' (Set.Icc u₁ u₂))
    (hderiv : ∀ t ∈ Set.Ioo u₁ u₂, HasDerivAt f (f' t) t) :
    ∫ t in u₁..u₂, max 0 (f t) ^ α * f' t =
      (max 0 (f u₂) ^ (α + 1) - max 0 (f u₁) ^ (α + 1)) / (α + 1) := by
  have hcont : ContinuousOn (fun t ↦ max 0 (f t) ^ (α + 1) / (α + 1)) (Set.Icc u₁ u₂) :=
    ((continuous_zero.max continuous_id).comp_continuousOn hf |>.rpow_const
      fun _ _ ↦ Or.inr (by linarith)).div_const _
  have hint : IntervalIntegrable (fun t ↦ max 0 (f t) ^ α * f' t) volume u₁ u₂ :=
    ((((continuous_zero.max continuous_id).comp_continuousOn hf).rpow_const
      fun _ _ ↦ Or.inr hα.le).mul hf').intervalIntegrable_of_Icc hu
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hcont (fun t ht ↦ by
    have hd := ((hasDerivAt_posPart_rpow (by linarith : 1 < α + 1) (f t)).comp t
      (hderiv t ht)).div_const (α + 1)
    refine hd.congr_deriv ?_
    change ((α + 1) * max 0 (f t) ^ (α + 1 - 1) * f' t) / (α + 1) = max 0 (f t) ^ α * f' t
    rw [add_sub_cancel_right]
    field_simp) hint
  rw [hftc, sub_div]

private lemma integral_rpow_eq_sub_div {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ t in a..b, t ^ α = (b ^ (α + 1) - a ^ (α + 1)) / (α + 1) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this hb ha (le_of_not_ge hab)]; ring
  calc ∫ t in a..b, t ^ α
      = ∫ t in a..b, max 0 t ^ α * 1 := intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hab] at ht; rw [max_eq_right (ha.trans ht.1), mul_one]
    _ = (max 0 b ^ (α + 1) - max 0 a ^ (α + 1)) / (α + 1) :=
        integral_max_rpow_mul_deriv hα hab continuousOn_id continuousOn_const
          fun t _ ↦ hasDerivAt_id t
    _ = (b ^ (α + 1) - a ^ (α + 1)) / (α + 1) := by rw [max_eq_right ha, max_eq_right hb]

private lemma hasDerivAt_integral_rpow (α a₁ : ℝ) (ha₁ : 0 < a₁) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ ∫ s in a₁..x, s ^ α) (y ^ α) y := by
  set c : ℝ := min a₁ (y / 2)
  have hc_pos : 0 < c := lt_min ha₁ (half_pos hy)
  have hcy : c < y := (min_le_right _ _).trans_lt (half_lt_self hy)
  have hc1 : c ≤ y + 1 := by linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ α) (Set.Icc c (y + 1)) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (hc_pos.trans_le hs.1).ne'
  have hint_c : IntervalIntegrable (fun s : ℝ ↦ s ^ α) volume c (y + 1) :=
    hcont.intervalIntegrable_of_Icc hc1
  have hcont_ac : ContinuousOn (fun s : ℝ ↦ s ^ α) (Set.uIcc a₁ c) :=
    continuousOn_id.rpow_const fun s hs ↦ by
      rcases mem_uIcc.mp hs with hs | hs
      · exact Or.inl (ha₁.trans_le hs.1).ne'
      · exact Or.inl (hc_pos.trans_le hs.1).ne'
  have hint_ac : IntervalIntegrable (fun s : ℝ ↦ s ^ α) volume a₁ c :=
    hcont_ac.intervalIntegrable
  have hnhds : Set.Icc c (y + 1) ∈ 𝓝 y := Icc_mem_nhds hcy (by linarith)
  have hsm : StronglyMeasurableAtFilter (fun s : ℝ ↦ s ^ α) (𝓝 y) volume := by
    rw [← nhdsWithin_eq_nhds.mpr hnhds]
    exact hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y
  have hd : HasDerivAt (fun x : ℝ ↦ ∫ s in c..x, s ^ α) (y ^ α) y :=
    intervalIntegral.integral_hasDerivAt_right
      (hint_c.mono_set (by
        rw [uIcc_of_le hc1, uIcc_of_le hcy.le]; exact Set.Icc_subset_Icc_right (by linarith)))
      hsm (hcont.continuousAt hnhds)
  have hev : (fun x : ℝ ↦ ∫ s in a₁..x, s ^ α) =ᶠ[𝓝 y]
      fun x : ℝ ↦ (∫ s in a₁..c, s ^ α) + ∫ s in c..x, s ^ α := by
    filter_upwards [Ioo_mem_nhds hcy (by linarith : y < y + 1)] with x hx
    exact (intervalIntegral.integral_add_adjacent_intervals hint_ac
      (hint_c.mono_set (by
        rw [uIcc_of_le hc1, uIcc_of_le hx.1.le]; exact Set.Icc_subset_Icc_right hx.2.le))).symm
  exact (hd.const_add _).congr_of_eventuallyEq hev

private lemma intervalIntegrable_of_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (hfg : ∀ t ∈ Set.Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b := by
  refine (hg.intervalIntegrable_of_Icc hab).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  exact Ioo_ae_eq_Ioc.mono fun t hteq htIoc ↦ (hfg t (hteq.mpr (uIoc_of_le hab ▸ htIoc))).symm

private lemma intervalIntegral_mono_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ t ∈ Set.Ioo a b, f t ≤ g t) :
    ∫ t in a..b, f t ≤ ∫ t in a..b, g t := by
  classical
  set f' : ℝ → ℝ := fun t ↦ if a < t ∧ t < b then f t else g t
  have hff' : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → f t = f' t :=
    Ioo_ae_eq_Ioc.mono fun t hteq htIoc ↦ by
      have ht : a < t ∧ t < b := hteq.mpr (uIoc_of_le hab ▸ htIoc)
      dsimp only [f']; split_ifs; rfl
  have hf'_int : IntervalIntegrable f' volume a b :=
    hf.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hff')
  rw [intervalIntegral.integral_congr_ae hff']
  refine intervalIntegral.integral_mono_ae hab hf'_int hg (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [f']; split_ifs with ht <;> [exact h t ht; exact le_rfl]

private lemma continuousOn_le_of_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfg : ∀ t ∈ Set.Ioo a b, f t ≤ g t) : ∀ t ∈ Set.Icc a b, f t ≤ g t := fun t ht ↦ by
  have hne : (𝓝[Set.Ioo a b] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ht)
  exact le_of_tendsto_of_tendsto ((hf t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    ((hg t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (eventually_nhdsWithin_of_forall hfg)

private lemma contDiffOn_one_derivWithin_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) :
    ContinuousOn f (Set.Icc a b) ∧
      ((a < b → ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b)) ∧
        ∀ t ∈ Set.Ioo a b, HasDerivAt f (deriv f t) t ∧
          deriv f t = derivWithin f (Set.Icc a b) t) := by
  refine ⟨hf.continuousOn, fun hab' ↦
    (hf.derivWithin (uniqueDiffOn_Icc hab') (m := 0) le_rfl).continuousOn, fun t ht ↦ ?_⟩
  have hmem : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hd : HasDerivAt f (derivWithin f (Set.Icc a b) t) t :=
    ((hf.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      hmem).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hmem).symm
  exact ⟨hd.congr_deriv hd.deriv.symm, hd.deriv⟩

private lemma metric_geodesic_through_basepoint_minimizer
    {X : Type*} [MetricSpace X] {N : X} {γ : ℝ → X} {spd : ℝ → ℝ}
    {α a₁ a₂ t₁ t₂ : ℝ} (hα : 0 < α) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ht : t₁ ≤ t₂)
    (hspd_cont : ContinuousOn spd (Set.Icc t₁ t₂))
    (hspd_nonneg : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ spd t)
    (hdist_spd : ∀ x y, t₁ ≤ x → x ≤ y → y ≤ t₂ → dist (γ x) (γ y) ≤ ∫ r in x..y, spd r)
    (hγ1 : dist (γ t₁) N = a₁) (hγ2 : dist (γ t₂) N = a₂)
    (h12 : dist (γ t₁) (γ t₂) = a₁ + a₂) :
    (a₁ ^ (α + 1) + a₂ ^ (α + 1)) / (α + 1) ≤
      ∫ t in t₁..t₂, dist (γ t) N ^ α * spd t := by
  have hint_spd : IntervalIntegrable spd volume t₁ t₂ := hspd_cont.intervalIntegrable_of_Icc ht
  set s : ℝ → ℝ := fun t ↦ ∫ r in t₁..t, spd r
  have hs_cont : ContinuousOn s (Set.Icc t₁ t₂) := by
    have hprim := intervalIntegral.continuousOn_primitive_Icc (μ := volume)
      (hspd_cont.integrableOn_Icc (μ := volume))
    refine hprim.congr fun x hx ↦ ?_
    dsimp only [s]
    rw [intervalIntegral.integral_of_le hx.1, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hs_deriv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt s (spd t) t := fun t ht' ↦ by
    have hnhds : Set.Icc t₁ t₂ ∈ 𝓝 t := Icc_mem_nhds ht'.1 ht'.2
    have hsm : StronglyMeasurableAtFilter spd (𝓝 t) volume := by
      rw [← nhdsWithin_eq_nhds.mpr hnhds]
      exact hspd_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    exact intervalIntegral.integral_hasDerivAt_right
      (hint_spd.mono_set (by
        rw [uIcc_of_le ht, uIcc_of_le ht'.1.le]; exact Set.Icc_subset_Icc_right ht'.2.le))
      hsm (hspd_cont.continuousAt hnhds)
  have hs_t1 : s t₁ = 0 := intervalIntegral.integral_same
  have hs_sub : ∀ x y, t₁ ≤ x → x ≤ y → y ≤ t₂ → s y - s x = ∫ r in x..y, spd r :=
    fun x y hx hxy hy ↦ by
      have h1 : IntervalIntegrable spd volume t₁ x :=
        hint_spd.mono_set (by
          rw [uIcc_of_le ht, uIcc_of_le hx]; exact Set.Icc_subset_Icc_right (hxy.trans hy))
      have h2 : IntervalIntegrable spd volume x y :=
        hint_spd.mono_set (by
          rw [uIcc_of_le ht, uIcc_of_le hxy]; exact Set.Icc_subset_Icc hx hy)
      dsimp only [s]
      rw [sub_eq_iff_eq_add', ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  set L : ℝ := s t₂
  have hL : a₁ + a₂ ≤ L := by simpa [s, h12] using hdist_spd t₁ t₂ le_rfl ht le_rfl
  obtain ⟨c₁, hc₁, hsc₁⟩ : ∃ c₁ ∈ Set.Icc t₁ t₂, s c₁ = a₁ := by
    apply intermediate_value_Icc ht hs_cont
    rw [hs_t1]; exact ⟨ha₁, by linarith⟩
  obtain ⟨c₂, hc₂, hsc₂⟩ : ∃ c₂ ∈ Set.Icc c₁ t₂, s c₂ = L - a₂ := by
    apply intermediate_value_Icc hc₁.2 (hs_cont.mono (Set.Icc_subset_Icc_left hc₁.1))
    rw [hsc₁]; exact ⟨by linarith, by linarith⟩
  have hcont_en : ContinuousOn (fun t ↦ dist (γ t) N ^ α * spd t) (Set.Icc t₁ t₂) := by
    have hγ_cont : ContinuousOn γ (Set.Icc t₁ t₂) := by
      refine Metric.continuousOn_iff.mpr fun t ht ε hε ↦ ?_
      obtain ⟨δ, hδ, hδs⟩ := Metric.continuousWithinAt_iff.mp (hs_cont t ht) ε hε
      refine ⟨δ, hδ, fun y hy hdy ↦ ?_⟩
      rcases le_total t y with hty | hyt
      · calc dist (γ y) (γ t) = dist (γ t) (γ y) := dist_comm _ _
          _ ≤ ∫ r in t..y, spd r := hdist_spd t y ht.1 hty hy.2
          _ = s y - s t := (hs_sub t y ht.1 hty hy.2).symm
          _ ≤ |s y - s t| := le_abs_self _
          _ < ε := by simpa [Real.dist_eq] using hδs hy hdy
      · calc dist (γ y) (γ t) ≤ ∫ r in y..t, spd r := hdist_spd y t hy.1 hyt ht.2
          _ = s t - s y := (hs_sub y t hy.1 hyt ht.2).symm
          _ ≤ |s t - s y| := le_abs_self _
          _ < ε := by simpa [Real.dist_eq, abs_sub_comm] using hδs hy hdy
    have hdist_c : ContinuousOn (fun t ↦ dist (γ t) N) (Set.Icc t₁ t₂) :=
      continuous_dist.comp_continuousOn (hγ_cont.prodMk continuousOn_const)
    exact (hdist_c.rpow_const fun _ _ ↦ Or.inr hα.le).mul hspd_cont
  have hint_en : IntervalIntegrable (fun t ↦ dist (γ t) N ^ α * spd t) volume t₁ t₂ :=
    hcont_en.intervalIntegrable_of_Icc ht
  have hpiece1 : a₁ ^ (α + 1) / (α + 1) ≤ ∫ t in t₁..c₁, dist (γ t) N ^ α * spd t := by
    have hle : ∫ t in t₁..c₁, max 0 (a₁ - s t) ^ α * spd t ≤
        ∫ t in t₁..c₁, dist (γ t) N ^ α * spd t := by
      have hint_m : IntervalIntegrable (fun t ↦ max 0 (a₁ - s t) ^ α * spd t) volume t₁ c₁ :=
        ((((continuous_zero.max continuous_id).comp_continuousOn
          (continuousOn_const.sub (hs_cont.mono (Set.Icc_subset_Icc_right hc₁.2)))).rpow_const
          fun _ _ ↦ Or.inr hα.le).mul
          (hspd_cont.mono (Set.Icc_subset_Icc_right hc₁.2))).intervalIntegrable_of_Icc hc₁.1
      have hint_r : IntervalIntegrable (fun t ↦ dist (γ t) N ^ α * spd t) volume t₁ c₁ :=
        hint_en.mono_set (by
          rw [uIcc_of_le ht, uIcc_of_le hc₁.1]; exact Set.Icc_subset_Icc_right hc₁.2)
      refine intervalIntegral.integral_mono_on hc₁.1 hint_m hint_r fun t ht' ↦ ?_
      have htIcc : t ∈ Set.Icc t₁ t₂ := Set.Icc_subset_Icc_right hc₁.2 ht'
      have hdist_lo : a₁ - s t ≤ dist (γ t) N := by
        have htri := dist_triangle (γ t₁) (γ t) N
        have h1t := (hdist_spd t₁ t le_rfl ht'.1 htIcc.2).trans_eq
          (hs_sub t₁ t le_rfl ht'.1 htIcc.2).symm
        rw [hs_t1, sub_zero] at h1t
        linarith
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (le_max_left 0 _)
        (max_le dist_nonneg hdist_lo) hα.le) (hspd_nonneg t htIcc)
    have heq : ∫ t in t₁..c₁, max 0 (a₁ - s t) ^ α * spd t = a₁ ^ (α + 1) / (α + 1) := by
      have hneg := integral_max_rpow_mul_deriv hα hc₁.1
        (f := fun t ↦ a₁ - s t) (f' := fun t ↦ -spd t)
        (continuousOn_const.sub (hs_cont.mono (Set.Icc_subset_Icc_right hc₁.2)))
        (hspd_cont.mono (Set.Icc_subset_Icc_right hc₁.2)).neg
        fun t ht' ↦ ((hasDerivAt_const t a₁).sub
          (hs_deriv t (Set.Ioo_subset_Ioo_right hc₁.2 ht'))).congr_deriv (zero_sub (spd t))
      simp only [mul_neg, intervalIntegral.integral_neg, neg_eq_iff_eq_neg] at hneg
      rw [hneg, hs_t1, hsc₁, sub_zero, sub_self, max_self, Real.zero_rpow (by linarith),
        max_eq_right ha₁]
      ring
    linarith
  have hpiece2 : 0 ≤ ∫ t in c₁..c₂, dist (γ t) N ^ α * spd t :=
    intervalIntegral.integral_nonneg hc₂.1 fun t ht' ↦
      mul_nonneg (Real.rpow_nonneg dist_nonneg α)
        (hspd_nonneg t (Set.Icc_subset_Icc hc₁.1 hc₂.2 ht'))
  have hc2_ge : t₁ ≤ c₂ := hc₁.1.trans hc₂.1
  have hpiece3 : a₂ ^ (α + 1) / (α + 1) ≤ ∫ t in c₂..t₂, dist (γ t) N ^ α * spd t := by
    have hle : ∫ t in c₂..t₂, max 0 (a₂ - (L - s t)) ^ α * spd t ≤
        ∫ t in c₂..t₂, dist (γ t) N ^ α * spd t := by
      have hint_m : IntervalIntegrable (fun t ↦ max 0 (a₂ - (L - s t)) ^ α * spd t)
          volume c₂ t₂ :=
        ((((continuous_zero.max continuous_id).comp_continuousOn
          (continuousOn_const.sub (continuousOn_const.sub
            (hs_cont.mono (Set.Icc_subset_Icc_left hc2_ge))))).rpow_const
          fun _ _ ↦ Or.inr hα.le).mul
          (hspd_cont.mono (Set.Icc_subset_Icc_left hc2_ge))).intervalIntegrable_of_Icc hc₂.2
      have hint_r : IntervalIntegrable (fun t ↦ dist (γ t) N ^ α * spd t) volume c₂ t₂ :=
        hint_en.mono_set (by
          rw [uIcc_of_le ht, uIcc_of_le hc₂.2]; exact Set.Icc_subset_Icc_left hc2_ge)
      refine intervalIntegral.integral_mono_on hc₂.2 hint_m hint_r fun t ht' ↦ ?_
      have htIcc : t ∈ Set.Icc t₁ t₂ := Set.Icc_subset_Icc_left hc2_ge ht'
      have hdist_lo : a₂ - (L - s t) ≤ dist (γ t) N := by
        have htri := dist_triangle (γ t₂) (γ t) N
        have ht2 := (hdist_spd t t₂ htIcc.1 ht'.2 le_rfl).trans_eq
          (hs_sub t t₂ htIcc.1 ht'.2 le_rfl).symm
        rw [dist_comm (γ t₂) (γ t)] at htri
        linarith
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (le_max_left 0 _)
        (max_le dist_nonneg hdist_lo) hα.le) (hspd_nonneg t htIcc)
    have heq : ∫ t in c₂..t₂, max 0 (a₂ - (L - s t)) ^ α * spd t = a₂ ^ (α + 1) / (α + 1) := by
      have hpos := integral_max_rpow_mul_deriv hα hc₂.2
        (continuousOn_const.sub (continuousOn_const.sub
          (hs_cont.mono (Set.Icc_subset_Icc_left hc2_ge))))
        (hspd_cont.mono (Set.Icc_subset_Icc_left hc2_ge))
        fun t ht' ↦ ((hasDerivAt_const t a₂).sub ((hasDerivAt_const t L).sub
          (hs_deriv t (Set.Ioo_subset_Ioo_left hc2_ge ht')))).congr_deriv (by simp)
      simp only [Pi.sub_apply] at hpos
      rw [hpos, hsc₂, sub_self, sub_zero, max_eq_right ha₂,
        show a₂ - (L - (L - a₂)) = 0 by ring, max_self, Real.zero_rpow (by linarith), sub_zero]
    linarith
  have hsplit : ∫ t in t₁..t₂, dist (γ t) N ^ α * spd t =
      (∫ t in t₁..c₁, dist (γ t) N ^ α * spd t) + (∫ t in c₁..c₂, dist (γ t) N ^ α * spd t) +
        (∫ t in c₂..t₂, dist (γ t) N ^ α * spd t) := by
    have h1 : IntervalIntegrable (fun t ↦ dist (γ t) N ^ α * spd t) volume t₁ c₁ :=
      hint_en.mono_set (by
        rw [uIcc_of_le ht, uIcc_of_le hc₁.1]; exact Set.Icc_subset_Icc_right hc₁.2)
    have h2 : IntervalIntegrable (fun t ↦ dist (γ t) N ^ α * spd t) volume c₁ c₂ :=
      hint_en.mono_set (by
        rw [uIcc_of_le ht, uIcc_of_le hc₂.1]; exact Set.Icc_subset_Icc hc₁.1 hc₂.2)
    have h3 : IntervalIntegrable (fun t ↦ dist (γ t) N ^ α * spd t) volume c₂ t₂ :=
      hint_en.mono_set (by
        rw [uIcc_of_le ht, uIcc_of_le hc₂.2]; exact Set.Icc_subset_Icc_left hc2_ge)
    rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [add_div]
  linarith

private lemma tendsto_arcosh_add_right {y : ℝ} (hy : 1 ≤ y) :
    Tendsto (fun ε : ℝ ↦ Real.arcosh (y + ε)) (𝓝[>] 0) (𝓝 (Real.arcosh y)) := by
  have hcont : ContinuousWithinAt Real.arcosh (Set.Ici 1) y := Real.continuousOn_arcosh y hy
  have hf : ContinuousAt (fun ε : ℝ ↦ y + ε) 0 := continuousAt_const.add continuousAt_id
  have htend : Tendsto (fun ε : ℝ ↦ y + ε) (𝓝[>] 0) (𝓝[Set.Ici 1] (y + 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_nhdsWithin_of_forall fun _ (hε : 0 < _) ↦ by simp only [Set.mem_Ici]; linarith)
  exact hcont.tendsto.comp (by simpa using htend)

private lemma tendsto_arccos_div_one_add (y : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.arccos (y / (1 + ε))) (𝓝[>] 0) (𝓝 (Real.arccos y)) := by
  have hf : ContinuousAt (fun ε : ℝ ↦ y / (1 + ε)) 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have htend : Tendsto (fun ε : ℝ ↦ y / (1 + ε)) (𝓝[>] 0) (𝓝 y) := by
    have h := hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hy0 : y / (1 + (0 : ℝ)) = y := by norm_num
    rwa [hy0] at h
  exact (Real.continuous_arccos.continuousAt (x := y)).tendsto.comp htend

end CommonHelpers

/-! ### Hyperbolic Arc-Length Inequality and Energy Minimization (`th1`) -/

section HyperbolicMinimization

private lemma lorentzForm_eq (p q : LorentzSpace) :
    TauCeti.lorentzForm p q = ⟪p.2, q.2⟫ - p.1 * q.1 :=
  TauCeti.lorentzForm_apply p q

private lemma lorentzForm_coord (p q : LorentzSpace) :
    TauCeti.lorentzForm p q = p.2 0 * q.2 0 + p.2 1 * q.2 1 - p.1 * q.1 := by
  rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma lorentzForm_self_pos_of_mem_hyperboloid {w v : LorentzSpace}
    (hw : w ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)))
    (hwv : TauCeti.lorentzForm w v = 0) :
    0 ≤ TauCeti.lorentzForm v v := by
  have hw_mem := TauCeti.mem_hyperboloid.mp hw
  have hw_sq : w.1 ^ 2 - ‖w.2‖ ^ 2 = 1 := by
    simpa [TauCeti.minkowskiNormSq_def] using hw_mem.2
  have hinner : w.1 * v.1 = ⟪w.2, v.2⟫ := by
    rw [lorentzForm_eq] at hwv; linarith
  have hcs : ⟪w.2, v.2⟫ ^ 2 ≤ ‖w.2‖ ^ 2 * ‖v.2‖ ^ 2 := by
    simpa [mul_pow, sq_abs] using sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (norm_nonneg w.2) (norm_nonneg v.2)) |>.mpr (abs_real_inner_le_norm w.2 v.2)
  have hmul : 0 ≤ w.1 ^ 2 * (‖v.2‖ ^ 2 - v.1 ^ 2) := by
    have h1 : w.1 ^ 2 * v.1 ^ 2 = ⟪w.2, v.2⟫ ^ 2 := by rw [← hinner]; ring
    have h2 : w.1 ^ 2 * (‖v.2‖ ^ 2 - v.1 ^ 2) =
        ‖v.2‖ ^ 2 + (‖w.2‖ ^ 2 * ‖v.2‖ ^ 2 - ⟪w.2, v.2⟫ ^ 2) := by
      linear_combination -h1 + ‖v.2‖ ^ 2 * hw_sq
    rw [h2]
    exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr hcs)
  have hlt : 0 ≤ ‖v.2‖ ^ 2 - v.1 ^ 2 := nonneg_of_mul_nonneg_right hmul (sq_pos_of_pos hw_mem.1)
  have hlt' : v.1 * v.1 ≤ ‖v.2‖ ^ 2 := by nlinarith
  simpa [lorentzForm_eq, real_inner_self_eq_norm_sq] using sub_nonneg.mpr hlt'

private lemma lorentzForm_cauchy_schwarz {p₀ w v : LorentzSpace}
    (hp₀ : p₀ ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)))
    (hw : w ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)))
    (hwv : TauCeti.lorentzForm w v = 0) :
    TauCeti.lorentzForm p₀ v ^ 2 ≤
      (TauCeti.lorentzForm p₀ w ^ 2 - 1) * TauCeti.lorentzForm v v := by
  have hp₀_self : TauCeti.lorentzForm p₀ p₀ = -1 :=
    TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one ⟨p₀, hp₀⟩
  have hw_self : TauCeti.lorentzForm w w = -1 :=
    TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one ⟨w, hw⟩
  have hvw : TauCeti.lorentzForm v w = 0 := by rw [TauCeti.lorentzForm_comm, hwv]
  set h : ℝ := -TauCeti.lorentzForm p₀ w
  set u : LorentzSpace := p₀ - h • w
  have huw : TauCeti.lorentzForm u w = 0 := by
    simp only [u, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hw_self]; ring
  have huu : TauCeti.lorentzForm u u = h ^ 2 - 1 := by
    have hwp : TauCeti.lorentzForm w p₀ = -h := by
      dsimp only [h]; rw [TauCeti.lorentzForm_comm, neg_neg]
    simp only [u, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hp₀_self, hw_self, hwp]
    ring
  have huv : TauCeti.lorentzForm u v = TauCeti.lorentzForm p₀ v := by
    simp only [u, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hwv, mul_zero, sub_zero]
  set S : ℝ := TauCeti.lorentzForm v v
  have hS : 0 ≤ S := lorentzForm_self_pos_of_mem_hyperboloid hw hwv
  set z : LorentzSpace := S • u - TauCeti.lorentzForm u v • v
  have hwz : TauCeti.lorentzForm w z = 0 := by
    rw [TauCeti.lorentzForm_comm]
    simp only [z, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      huw, hvw, mul_zero, sub_zero]
  have hzz : 0 ≤ TauCeti.lorentzForm z z := lorentzForm_self_pos_of_mem_hyperboloid hw hwz
  have hvu : TauCeti.lorentzForm v u = TauCeti.lorentzForm u v := TauCeti.lorentzForm_comm v u
  have hquad : TauCeti.lorentzForm z z = S * (S * (h ^ 2 - 1) - TauCeti.lorentzForm u v ^ 2) := by
    simp only [z, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, huu, hvu]
    change S * (S * (h ^ 2 - 1) - TauCeti.lorentzForm u v * TauCeti.lorentzForm u v) -
      TauCeti.lorentzForm u v * (S * TauCeti.lorentzForm u v - TauCeti.lorentzForm u v * S) =
      S * (S * (h ^ 2 - 1) - TauCeti.lorentzForm u v ^ 2)
    ring
  rw [hquad] at hzz
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · rw [← hS0, mul_zero]
    have hw_sq : w.1 ^ 2 - ‖w.2‖ ^ 2 = 1 := by
      simpa [TauCeti.minkowskiNormSq_def] using (TauCeti.mem_hyperboloid.mp hw).2
    have hinner : w.1 * v.1 = ⟪w.2, v.2⟫ := by rw [lorentzForm_eq] at hwv; linarith
    have hcs : ⟪w.2, v.2⟫ ^ 2 ≤ ‖w.2‖ ^ 2 * ‖v.2‖ ^ 2 := by
      simpa [mul_pow, sq_abs] using sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (norm_nonneg w.2) (norm_nonneg v.2)) |>.mpr (abs_real_inner_le_norm w.2 v.2)
    have hv_self : ‖v.2‖ ^ 2 - v.1 ^ 2 = 0 := by
      have h' : ‖v.2‖ ^ 2 - v.1 * v.1 = 0 := by
        simpa [S, lorentzForm_eq, real_inner_self_eq_norm_sq] using hS0.symm
      simpa [sq] using h'
    have hv2_zero : ‖v.2‖ ^ 2 = 0 := by
      have h1 : w.1 ^ 2 * v.1 ^ 2 = ⟪w.2, v.2⟫ ^ 2 := by
        linear_combination (w.1 * v.1 + ⟪w.2, v.2⟫) * hinner
      nlinarith
    have hv2 : v.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv2_zero)
    have hv1 : v.1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hvz : v = 0 := Prod.ext hv1 hv2
    simp [hvz]
  · have hsub : 0 ≤ S * (h ^ 2 - 1) - TauCeti.lorentzForm u v ^ 2 :=
      nonneg_of_mul_nonneg_right hzz hSpos
    rw [huv] at hsub
    have hh : h ^ 2 = TauCeti.lorentzForm p₀ w ^ 2 := by dsimp only [h]; ring
    linarith

private lemma lorentzForm_deriv_self_eq_zero {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s ↦ (γ s).toHyperboloid.1) t) :
    TauCeti.lorentzForm (γ t).toHyperboloid.1 (deriv (fun s ↦ (γ s).toHyperboloid.1) t) = 0 := by
  have hderiv := (TauCeti.hasFDerivAt_minkowskiNormSq
    (γ t).toHyperboloid.1).comp_hasDerivAt t hγ.hasDerivAt
  have hzero : deriv (TauCeti.minkowskiNormSq ∘ fun s ↦ (γ s).toHyperboloid.1) t = 0 := by
    rw [show (TauCeti.minkowskiNormSq ∘ fun s ↦ (γ s).toHyperboloid.1) = fun _ ↦ (1 : ℝ) from
      funext fun s ↦ (γ s).minkowskiNormSq_eq_one, deriv_const]
  rw [hderiv.deriv] at hzero
  have hmul : (-2 : ℝ) * TauCeti.lorentzForm (γ t).toHyperboloid.1
      (deriv (fun s ↦ (γ s).toHyperboloid.1) t) = 0 := by
    simpa [smul_eq_mul] using hzero
  exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)

private lemma continuousOn_hypSpeed_of_contDiffOn {γ : ℝ → HypPlane} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 (fun s ↦ (γ s).toHyperboloid.1) (Set.Icc a b)) :
    ∃ spd : ℝ → ℝ, ContinuousOn spd (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, 0 ≤ spd t) ∧
      (∀ t ∈ Set.Ioo a b, hypSpeed γ t = spd t) := by
  set w : ℝ → LorentzSpace := fun s ↦ (γ s).toHyperboloid.1
  obtain ⟨-, hw1, hw_deriv⟩ := contDiffOn_one_derivWithin_props hγ
  have hw1_c : ContinuousOn (derivWithin w (Set.Icc a b)) (Set.Icc a b) := hw1 hab
  set spd : ℝ → ℝ := fun t ↦ Real.sqrt (TauCeti.lorentzForm (derivWithin w (Set.Icc a b) t)
    (derivWithin w (Set.Icc a b) t))
  have hspd_c : ContinuousOn spd (Set.Icc a b) := by
    have hform : ContinuousOn (fun t ↦ TauCeti.lorentzForm (derivWithin w (Set.Icc a b) t)
        (derivWithin w (Set.Icc a b) t)) (Set.Icc a b) := by
      simp_rw [lorentzForm_eq]
      exact (hw1_c.snd.inner hw1_c.snd).sub (hw1_c.fst.mul hw1_c.fst)
    exact hform.sqrt
  refine ⟨spd, hspd_c, fun t _ ↦ Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  rw [hypSpeed_def, (hw_deriv t ht).2]

/-- Intrinsic hyperbolic distance is bounded above by the arc-length integral of `hypSpeed`
for any `C^1` curve on `[a, b]`. -/
theorem dist_le_integral_hypSpeed {γ : ℝ → HypPlane} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (fun s ↦ (γ s).toHyperboloid.1) (Set.Icc a b)) :
    dist (γ a) (γ b) ≤ ∫ t in a..b, hypSpeed γ t := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  set w : ℝ → LorentzSpace := fun s ↦ (γ s).toHyperboloid.1
  obtain ⟨hw_c, hw1, hw_deriv⟩ := contDiffOn_one_derivWithin_props hγ
  have hw1_c : ContinuousOn (derivWithin w (Set.Icc a b)) (Set.Icc a b) := hw1 hab'
  obtain ⟨spd, hspd_c, hspd_nn, hspd_eq⟩ := continuousOn_hypSpeed_of_contDiffOn hab' hγ
  have hint_spd : IntervalIntegrable spd volume a b := hspd_c.intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_congr_Ioo_of_le hab hspd_eq]
  set p₀ : LorentzSpace := w a
  set h : ℝ → ℝ := fun t ↦ -TauCeti.lorentzForm p₀ (w t)
  have hh_eq : ∀ t : ℝ, h t = Real.cosh (dist (γ a) (γ t)) := fun t ↦
    (TauCeti.HyperboloidSpace.cosh_dist (γ a) (γ t)).symm
  have hh_ge : ∀ t : ℝ, 1 ≤ h t := fun t ↦ by rw [hh_eq t]; exact Real.one_le_cosh _
  have hh_c : ContinuousOn h (Set.Icc a b) := by
    simp_rw [h, lorentzForm_eq]
    exact ((continuousOn_const.inner hw_c.snd).sub (continuousOn_const.mul hw_c.fst)).neg
  have hh_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt h (-TauCeti.lorentzForm p₀ (deriv w t)) t := fun t ht ↦ by
    have h2 : HasDerivAt (fun s ↦ (w s).2) (deriv w t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t
        (hw_deriv t ht).1
    have h1 : HasDerivAt (fun s ↦ (w s).1) (deriv w t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t
        (hw_deriv t ht).1
    have hL : HasDerivAt (fun s ↦ TauCeti.lorentzForm p₀ (w s))
        (TauCeti.lorentzForm p₀ (deriv w t)) t := by
      have hp1 : HasDerivAt (fun s : ℝ ↦ p₀.1 * (w s).1) (p₀.1 * (deriv w t).1) t :=
        h1.const_mul p₀.1
      simp_rw [lorentzForm_eq]
      exact ((innerSL ℝ p₀.2).hasFDerivAt.comp_hasDerivAt t h2).sub hp1
    exact hL.neg
  have hbound : ∀ ε : ℝ, 0 < ε → Real.arcosh (h b + ε) - Real.arcosh (h a + ε) ≤
      ∫ t in a..b, spd t := fun ε hε ↦ by
    set φ : ℝ → ℝ := fun t ↦ Real.arcosh (h t + ε)
    set φ' : ℝ → ℝ := fun t ↦ -TauCeti.lorentzForm p₀ (derivWithin w (Set.Icc a b) t) /
      Real.sqrt ((h t + ε) ^ 2 - 1)
    have hpos_den : ∀ t ∈ Set.Icc a b, 0 < Real.sqrt ((h t + ε) ^ 2 - 1) := fun t _ ↦
      Real.sqrt_pos.mpr (by nlinarith [hh_ge t])
    have hφ_c : ContinuousOn φ (Set.Icc a b) :=
      Real.continuousOn_arcosh.comp (hh_c.add continuousOn_const)
        fun t _ ↦ by simp only [Set.mem_Ici]; linarith [hh_ge t]
    have hnum_c : ContinuousOn (fun t ↦ -TauCeti.lorentzForm p₀ (derivWithin w (Set.Icc a b) t))
        (Set.Icc a b) := by
      simp_rw [lorentzForm_eq]
      exact ((continuousOn_const.inner hw1_c.snd).sub (continuousOn_const.mul hw1_c.fst)).neg
    have hφ'_c : ContinuousOn φ' (Set.Icc a b) :=
      hnum_c.div (((hh_c.add continuousOn_const).pow 2 |>.sub continuousOn_const).sqrt)
        fun t ht ↦ (hpos_den t ht).ne'
    have hφ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (φ' t) t := fun t ht ↦ by
      have hlt : 1 < h t + ε := by linarith [hh_ge t]
      have hd := (Real.hasDerivAt_arcosh hlt).comp t ((hh_deriv t ht).add_const ε)
      refine hd.congr_deriv ?_
      change (Real.sqrt ((h t + ε) ^ 2 - 1))⁻¹ * -TauCeti.lorentzForm p₀ (deriv w t) =
        -TauCeti.lorentzForm p₀ (derivWithin w (Set.Icc a b) t) / Real.sqrt ((h t + ε) ^ 2 - 1)
      rw [(hw_deriv t ht).2, div_eq_inv_mul]
    have hint_φ' : IntervalIntegrable φ' volume a b := hφ'_c.intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hφ_c hφ_deriv hint_φ']
    refine intervalIntegral.integral_mono_on hab hint_φ' hint_spd fun t ht ↦ ?_
    rw [div_le_iff₀ (hpos_den t ht)]
    refine continuousOn_le_of_Ioo hab' hnum_c
      (hspd_c.mul (((hh_c.add continuousOn_const).pow 2 |>.sub continuousOn_const).sqrt))
      (fun s hs ↦ ?_) t ht
    have hdw : DifferentiableAt ℝ w s := (hw_deriv s hs).1.differentiableAt
    have hwv : TauCeti.lorentzForm (w s) (deriv w s) = 0 := lorentzForm_deriv_self_eq_zero hdw
    have hcs := lorentzForm_cauchy_schwarz (γ a).toHyperboloid.2 (γ s).toHyperboloid.2 hwv
    have hspd_sq : spd s ^ 2 = TauCeti.lorentzForm (deriv w s) (deriv w s) := by
      rw [← hspd_eq s hs, hypSpeed_def, Real.sq_sqrt
        (lorentzForm_self_pos_of_mem_hyperboloid (γ s).toHyperboloid.2 hwv)]
    have hcs' : (-TauCeti.lorentzForm p₀ (derivWithin w (Set.Icc a b) s)) ^ 2 ≤
        ((h s + ε) ^ 2 - 1) * spd s ^ 2 := by
      rw [← (hw_deriv s hs).2]
      have hht : h s ^ 2 ≤ (h s + ε) ^ 2 := by nlinarith [hh_ge s]
      have hh_sq : TauCeti.lorentzForm p₀ (w s) ^ 2 = h s ^ 2 := by dsimp only [h]; ring
      rw [hh_sq] at hcs
      have hS_nn : 0 ≤ TauCeti.lorentzForm (deriv w s) (deriv w s) :=
        lorentzForm_self_pos_of_mem_hyperboloid (γ s).toHyperboloid.2 hwv
      calc (-TauCeti.lorentzForm p₀ (deriv w s)) ^ 2
          = TauCeti.lorentzForm p₀ (deriv w s) ^ 2 := by ring
        _ ≤ (h s ^ 2 - 1) * TauCeti.lorentzForm (deriv w s) (deriv w s) := hcs
        _ ≤ ((h s + ε) ^ 2 - 1) * TauCeti.lorentzForm (deriv w s) (deriv w s) :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right hht 1) hS_nn
        _ = ((h s + ε) ^ 2 - 1) * spd s ^ 2 := by rw [hspd_sq]
    calc -TauCeti.lorentzForm p₀ (derivWithin w (Set.Icc a b) s)
        ≤ |-TauCeti.lorentzForm p₀ (derivWithin w (Set.Icc a b) s)| := le_abs_self _
      _ = Real.sqrt ((-TauCeti.lorentzForm p₀ (derivWithin w (Set.Icc a b) s)) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (((h s + ε) ^ 2 - 1) * spd s ^ 2) := Real.sqrt_le_sqrt hcs'
      _ = Real.sqrt ((h s + ε) ^ 2 - 1) * spd s := by
          rw [Real.sqrt_mul (by nlinarith [hh_ge s]),
            Real.sqrt_sq (hspd_nn s (Ioo_subset_Icc_self hs))]
      _ = spd s * Real.sqrt ((h s + ε) ^ 2 - 1) := mul_comm _ _
  have htend : Tendsto (fun ε : ℝ ↦ Real.arcosh (h b + ε) - Real.arcosh (h a + ε))
      (𝓝[>] 0) (𝓝 (dist (γ a) (γ b))) := by
    have hb_lim := tendsto_arcosh_add_right (hh_ge b)
    have ha_lim := tendsto_arcosh_add_right (hh_ge a)
    have hb_eq : Real.arcosh (h b) = dist (γ a) (γ b) := by
      rw [hh_eq b, Real.arcosh_cosh dist_nonneg]
    have ha_eq : Real.arcosh (h a) = 0 := by
      rw [hh_eq a, dist_self, Real.arcosh_cosh (le_refl (0 : ℝ))]
    rw [hb_eq] at hb_lim
    rw [ha_eq] at ha_lim
    simpa only [sub_zero] using hb_lim.sub ha_lim
  exact le_of_tendsto_of_tendsto htend tendsto_const_nhds (eventually_nhdsWithin_of_forall hbound)

/-- Energy of a radial geodesic ray `t ↦ hypPsi t v₀` over `[a₁, a₂]` (`0 < a₁ ≤ a₂`) equals
`∫ t in a₁..a₂, t ^ α` for every `α : ℝ` (Theorem `th1`(1), first equation). -/
theorem hypEnergy_ray_eq (α : ℝ) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (v₀ : ℝ) :
    hypEnergy α (fun t ↦ hypPsi t v₀) a₁ a₂ = ∫ t in a₁..a₂, t ^ α := by
  rw [hypEnergy_def]
  refine intervalIntegral.integral_congr_Ioo_of_le ha fun t ht ↦ ?_
  have hd := hypSpeed_hypPsi (u := fun s ↦ s) (v := fun _ ↦ v₀) (t := t)
    differentiableAt_id (differentiableAt_const v₀)
  rw [dist_hypPsi_northPole (ha₁.trans ht.1).le v₀, hd]
  simp

/-- Theorem `th1`(1) of Aydin–Bueno–López (`arXiv:2510.00544`): if `p₁ = hypPsi a₁ v₀` and
`p₂ = hypPsi a₂ v₀` (`0 < a₁ ≤ a₂`) lie on the same radial geodesic from `hypNorthPole`, then the
radial ray segment globally minimizes `hypEnergy α` for **all** `α : ℝ` among all `C^1` curves in
`HypPlane \ {hypNorthPole}` joining `p₁` to `p₂`. -/
theorem hypEnergy_ray_minimizer (α : ℝ) {a₁ a₂ t₁ t₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂)
    (ht : t₁ ≤ t₂) (v₀ : ℝ) {γ : ℝ → HypPlane}
    (hγ : ContDiffOn ℝ 1 (fun s ↦ (γ s).toHyperboloid.1) (Set.Icc t₁ t₂))
    (hγ1 : γ t₁ = hypPsi a₁ v₀) (hγ2 : γ t₂ = hypPsi a₂ v₀)
    (hN : ∀ t ∈ Set.Icc t₁ t₂, γ t ≠ hypNorthPole) :
    hypEnergy α (fun t ↦ hypPsi t v₀) a₁ a₂ ≤ hypEnergy α γ t₁ t₂ := by
  rw [hypEnergy_ray_eq α ha₁ ha v₀]
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have ha12 : a₁ = a₂ := by
      simpa [dist_hypPsi_northPole ha₁.le v₀, dist_hypPsi_northPole (ha₁.trans_le ha).le v₀] using
        congrArg (fun p : HypPlane ↦ dist p hypNorthPole) (hγ1.symm.trans hγ2)
    rw [ha12, intervalIntegral.integral_same, hypEnergy_def, intervalIntegral.integral_same]
  set w : ℝ → LorentzSpace := fun s ↦ (γ s).toHyperboloid.1
  obtain ⟨hw_c, hw1, hw_deriv⟩ := contDiffOn_one_derivWithin_props hγ
  obtain ⟨spd, hspd_c, -, hspd_eq⟩ := continuousOn_hypSpeed_of_contDiffOn ht' hγ
  set u : ℝ → ℝ := fun t ↦ dist (γ t) hypNorthPole
  have hu_eq : ∀ t : ℝ, u t = Real.arcosh ((w t).1) := fun t ↦ by
    dsimp only [u, w]
    rw [dist_comm, hypNorthPole_def, TauCeti.HyperboloidSpace.dist_origin_left]
  have hu_pos : ∀ t ∈ Set.Icc t₁ t₂, 0 < u t := fun t htIcc ↦ dist_pos.mpr (hN t htIcc)
  have hw1_gt : ∀ t ∈ Set.Icc t₁ t₂, 1 < (w t).1 := fun t htIcc ↦ by
    have h : Real.cosh (dist (γ t) hypNorthPole) = (w t).1 := by
      simp [w, hypNorthPole_def]
    rw [← Real.cosh_zero, ← h]
    exact Real.cosh_strictMonoOn (le_refl 0) dist_nonneg (hu_pos t htIcc)
  have hu_c : ContinuousOn u (Set.Icc t₁ t₂) := by
    have hu_fun : u = fun t ↦ Real.arcosh ((w t).1) := funext hu_eq
    rw [hu_fun]
    exact Real.continuousOn_arcosh.comp hw_c.fst fun t htIcc ↦ (hw1_gt t htIcc).le
  set u' : ℝ → ℝ := fun t ↦ (derivWithin w (Set.Icc t₁ t₂) t).1 / Real.sqrt ((w t).1 ^ 2 - 1)
  have hu'_c : ContinuousOn u' (Set.Icc t₁ t₂) :=
    (hw1 ht').fst.div ((hw_c.fst.pow 2 |>.sub continuousOn_const).sqrt)
      fun t htIcc ↦ Real.sqrt_ne_zero'.mpr (by nlinarith [hw1_gt t htIcc])
  have hu_deriv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt u (u' t) t := fun t htIoo ↦ by
    have h1 : HasDerivAt (fun s ↦ (w s).1) (deriv w t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t
        (hw_deriv t htIoo).1
    have hd := (Real.hasDerivAt_arcosh (x := (w t).1) (hw1_gt t (Ioo_subset_Icc_self htIoo))).comp
      t h1
    have hcomp : u = (Real.arcosh ∘ fun s ↦ (w s).1) := funext hu_eq
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hcomp))).congr_deriv ?_
    change (Real.sqrt ((w t).1 ^ 2 - 1))⁻¹ * (deriv w t).1 =
      (derivWithin w (Set.Icc t₁ t₂) t).1 / Real.sqrt ((w t).1 ^ 2 - 1)
    rw [(hw_deriv t htIoo).2, div_eq_inv_mul]
  have hu'_le_spd : ∀ t ∈ Set.Ioo t₁ t₂, u' t ≤ spd t := fun t htIoo ↦ by
    have htIcc := Ioo_subset_Icc_self htIoo
    change (derivWithin w (Set.Icc t₁ t₂) t).1 / Real.sqrt ((w t).1 ^ 2 - 1) ≤ spd t
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by nlinarith [hw1_gt t htIcc]))]
    have hdw : DifferentiableAt ℝ w t := (hw_deriv t htIoo).1.differentiableAt
    have hwv : TauCeti.lorentzForm (w t) (deriv w t) = 0 := lorentzForm_deriv_self_eq_zero hdw
    have hcs := lorentzForm_cauchy_schwarz hypNorthPole.toHyperboloid.2 (γ t).toHyperboloid.2 hwv
    have hp0 : TauCeti.lorentzForm hypNorthPole.toHyperboloid.1 (w t) = -(w t).1 := by
      rw [val_hypNorthPole, lorentzForm_eq]; simp
    have hpv : TauCeti.lorentzForm hypNorthPole.toHyperboloid.1 (deriv w t) = -(deriv w t).1 := by
      rw [val_hypNorthPole, lorentzForm_eq]; simp
    rw [hp0, hpv] at hcs
    have hspd_sq : spd t ^ 2 = TauCeti.lorentzForm (deriv w t) (deriv w t) := by
      rw [← hspd_eq t htIoo, hypSpeed_def, Real.sq_sqrt
        (lorentzForm_self_pos_of_mem_hyperboloid (γ t).toHyperboloid.2 hwv)]
    have hsq : (derivWithin w (Set.Icc t₁ t₂) t).1 ^ 2 ≤ ((w t).1 ^ 2 - 1) * spd t ^ 2 := by
      rw [← (hw_deriv t htIoo).2, hspd_sq]; linear_combination hcs
    calc (derivWithin w (Set.Icc t₁ t₂) t).1
        ≤ |(derivWithin w (Set.Icc t₁ t₂) t).1| := le_abs_self _
      _ = Real.sqrt ((derivWithin w (Set.Icc t₁ t₂) t).1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (((w t).1 ^ 2 - 1) * spd t ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((w t).1 ^ 2 - 1) * spd t := by
          rw [Real.sqrt_mul (by nlinarith [hw1_gt t htIcc]), Real.sqrt_sq
            (by rw [← hspd_eq t htIoo]; exact hypSpeed_nonneg γ t)]
      _ = spd t * Real.sqrt ((w t).1 ^ 2 - 1) := mul_comm _ _
  have huα_c : ContinuousOn (fun t ↦ u t ^ α) (Set.Icc t₁ t₂) :=
    hu_c.rpow_const fun t htIcc ↦ Or.inl (hu_pos t htIcc).ne'
  have hint_lhs : IntervalIntegrable (fun t ↦ u t ^ α * u' t) volume t₁ t₂ :=
    (huα_c.mul hu'_c).intervalIntegrable_of_Icc ht
  have hint_rhs : IntervalIntegrable (fun t ↦ dist (γ t) hypNorthPole ^ α * hypSpeed γ t)
      volume t₁ t₂ :=
    intervalIntegrable_of_Ioo ht (huα_c.mul hspd_c) fun t htIoo ↦
      show dist (γ t) hypNorthPole ^ α * hypSpeed γ t = dist (γ t) hypNorthPole ^ α * spd t by
        rw [hspd_eq t htIoo]
  have hle_int := intervalIntegral_mono_Ioo ht hint_lhs hint_rhs fun t htIoo ↦ by
    dsimp only [u]
    rw [hspd_eq t htIoo]
    exact mul_le_mul_of_nonneg_left (hu'_le_spd t htIoo)
      (Real.rpow_nonneg (hu_pos t (Ioo_subset_Icc_self htIoo)).le α)
  set G : ℝ → ℝ := fun y ↦ ∫ s in a₁..y, s ^ α
  have hG_c : ContinuousOn G (Set.Ioi 0) :=
    fun y hy ↦ (hasDerivAt_integral_rpow α a₁ ha₁ hy).continuousAt.continuousWithinAt
  have hGu_deriv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt (fun s ↦ G (u s)) (u t ^ α * u' t) t :=
    fun t htIoo ↦
      (hasDerivAt_integral_rpow α a₁ ha₁ (hu_pos t (Ioo_subset_Icc_self htIoo))).comp t
        (hu_deriv t htIoo)
  have hftc : ∫ t in t₁..t₂, u t ^ α * u' t = G (u t₂) - G (u t₁) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hG_c.comp hu_c fun t htIcc ↦ hu_pos t htIcc) hGu_deriv hint_lhs
  have hu1_val : u t₁ = a₁ := by
    dsimp only [u]; rw [hγ1, dist_hypPsi_northPole ha₁.le v₀]
  have hu2_val : u t₂ = a₂ := by
    dsimp only [u]; rw [hγ2, dist_hypPsi_northPole (ha₁.trans_le ha).le v₀]
  rw [hftc, hu1_val, hu2_val, show G a₁ = 0 from intervalIntegral.integral_same, sub_zero]
    at hle_int
  exact hle_int.trans_eq (hypEnergy_def α γ t₁ t₂).symm

/-- Coordinate version of Theorem `th1`(1): for all `α : ℝ`, among all `C^1` coordinate curves
`t ↦ hypPsi (u t) (v t)` on `[t₁, t₂]` with `u > 0` joining `hypPsi a₁ v₀` to `hypPsi a₂ v₀`
(`0 < a₁ ≤ a₂`), the radial ray `t ↦ hypPsi t v₀` minimizes `polarEnergy α Real.sinh u v t₁ t₂`. -/
theorem hypEnergy_ray_minimizer_coord (α : ℝ) {a₁ a₂ t₁ t₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂)
    (ht : t₁ ≤ t₂) (v₀ : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc t₁ t₂)) (hv : ContDiffOn ℝ 1 v (Set.Icc t₁ t₂))
    (hu_pos : ∀ t ∈ Set.Icc t₁ t₂, 0 < u t)
    (hγ1 : hypPsi (u t₁) (v t₁) = hypPsi a₁ v₀)
    (hγ2 : hypPsi (u t₂) (v t₂) = hypPsi a₂ v₀) :
    hypEnergy α (fun t ↦ hypPsi t v₀) a₁ a₂ ≤ polarEnergy α Real.sinh u v t₁ t₂ := by
  have hγ : ContDiffOn ℝ 1 (fun s ↦ (hypPsi (u s) (v s)).toHyperboloid.1) (Set.Icc t₁ t₂) :=
    (contDiff_hypPsiVec.of_le le_top).comp_contDiffOn (hu.prodMk hv)
  have hN : ∀ t ∈ Set.Icc t₁ t₂, hypPsi (u t) (v t) ≠ hypNorthPole := fun t htIcc h ↦
    (hu_pos t htIcc).ne' (hypPsi_eq_northPole_iff.mp h)
  refine (hypEnergy_ray_minimizer α ha₁ ha ht v₀ hγ hγ1 hγ2 hN).trans_eq ?_
  rw [polarEnergy_def, hypEnergy_eq_coord ht (fun s ↦ hypPsi (u s) (v s)) (fun _ _ ↦ rfl)
    (hu.differentiableOn one_ne_zero) (hv.differentiableOn one_ne_zero) hu_pos]
  simp [polarLagrangian_def, polarSpeedSq_def]

/-- Unit-speed geodesic through `hypNorthPole` joining `hypPsi a₁ v₀` at `-a₁` to
`hypPsi a₂ (v₀ + π)` at `a₂` (Eq. `\eqref{beta}` in `arXiv:2510.00544`). -/
noncomputable def hypNorthPoleGeodesic (v₀ t : ℝ) : HypPlane :=
  if t ≤ 0 then hypPsi (-t) v₀ else hypPsi t (v₀ + Real.pi)

/-- Definitional unfolding of `hypNorthPoleGeodesic`. -/
theorem hypNorthPoleGeodesic_def (v₀ t : ℝ) :
    hypNorthPoleGeodesic v₀ t = if t ≤ 0 then hypPsi (-t) v₀ else hypPsi t (v₀ + Real.pi) := rfl

/-- Hyperbolic distance between two opposite-ray points `hypPsi a₁ v₀` and `hypPsi a₂ (v₀ + π)`
equals `a₁ + a₂` for `0 ≤ a₁, a₂`. -/
theorem dist_hypPsi_opposite {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (v₀ : ℝ) :
    dist (hypPsi a₁ v₀) (hypPsi a₂ (v₀ + Real.pi)) = a₁ + a₂ := by
  have hcosh : Real.cosh (dist (hypPsi a₁ v₀) (hypPsi a₂ (v₀ + Real.pi))) =
      Real.cosh (a₁ + a₂) := by
    rw [TauCeti.HyperboloidSpace.cosh_dist, val_hypPsi, val_hypPsi, lorentzForm_coord]
    simp only [hypPsiVec_fst, hypPsiVec_snd_zero, hypPsiVec_snd_one,
      Real.cos_add_pi, Real.sin_add_pi]
    calc -(Real.sinh a₁ * Real.cos v₀ * (Real.sinh a₂ * -Real.cos v₀) +
          Real.sinh a₁ * Real.sin v₀ * (Real.sinh a₂ * -Real.sin v₀) -
          Real.cosh a₁ * Real.cosh a₂)
        = Real.cosh a₁ * Real.cosh a₂ +
            Real.sinh a₁ * Real.sinh a₂ * (Real.cos v₀ ^ 2 + Real.sin v₀ ^ 2) := by ring
      _ = Real.cosh a₁ * Real.cosh a₂ + Real.sinh a₁ * Real.sinh a₂ := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = Real.cosh (a₁ + a₂) := (Real.cosh_add a₁ a₂).symm
  have h := congrArg Real.arcosh hcosh
  rwa [Real.arcosh_cosh dist_nonneg, Real.arcosh_cosh (add_nonneg ha₁ ha₂)] at h

private lemma hypEnergy_branch_eq {α p q : ℝ} (hpq : p ≤ q)
    {γ : ℝ → HypPlane} {u f : ℝ → ℝ} {v₀ : ℝ}
    (hev : ∀ t ∈ Set.Ioo p q, γ =ᶠ[𝓝 t] fun s ↦ hypPsi (u s) v₀)
    (hu_nonneg : ∀ t ∈ Set.Ioo p q, 0 ≤ u t)
    (hu_diff : Differentiable ℝ u)
    (hu_deriv_sq : ∀ t ∈ Set.Ioo p q, deriv u t ^ 2 = 1)
    (hf_cont : ContinuousOn f (Set.Icc p q))
    (hfu : ∀ t ∈ Set.Ioo p q, u t ^ α = f t) :
    IntervalIntegrable (fun t ↦ dist (γ t) hypNorthPole ^ α * hypSpeed γ t) volume p q ∧
      ∫ t in p..q, dist (γ t) hypNorthPole ^ α * hypSpeed γ t = ∫ t in p..q, f t := by
  have hmatch : ∀ t ∈ Set.Ioo p q, dist (γ t) hypNorthPole ^ α * hypSpeed γ t = f t :=
    fun t ht ↦ by
      have h' := hev t ht
      have hsp : hypSpeed γ t = 1 := by
        have hderiv_eq : deriv (fun s ↦ (γ s).toHyperboloid.1) t =
            deriv (fun s ↦ (hypPsi (u s) v₀).toHyperboloid.1) t :=
          (h'.fun_comp (fun x : HypPlane ↦ x.toHyperboloid.1)).deriv_eq
        rw [hypSpeed_def, hderiv_eq, ← hypSpeed_def,
          hypSpeed_hypPsi (hu_diff t) (differentiableAt_const v₀),
          deriv_const, zero_pow two_ne_zero, mul_zero, add_zero, hu_deriv_sq t ht, Real.sqrt_one]
      rw [h'.eq_of_nhds, dist_hypPsi_northPole (hu_nonneg t ht) v₀, hsp, mul_one, hfu t ht]
  exact ⟨intervalIntegrable_of_Ioo hpq hf_cont hmatch,
    intervalIntegral.integral_congr_Ioo_of_le hpq hmatch⟩

/-- Energy of `hypNorthPoleGeodesic v₀` over `[-a₁, a₂]` (`0 < a₁, a₂`, `α > 0`) equals
`(a₁ ^ (α + 1) + a₂ ^ (α + 1)) / (α + 1)`. -/
theorem hypEnergy_geodesic_through_northPole_eq {α a₁ a₂ : ℝ} (hα : 0 < α)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (v₀ : ℝ) :
    hypEnergy α (hypNorthPoleGeodesic v₀) (-a₁) a₂ =
      (a₁ ^ (α + 1) + a₂ ^ (α + 1)) / (α + 1) := by
  obtain ⟨hint_l, hl_eq⟩ := hypEnergy_branch_eq (by linarith : -a₁ ≤ 0)
    (γ := hypNorthPoleGeodesic v₀) (u := fun s ↦ -s) (f := fun t ↦ (-t) ^ α) (v₀ := v₀)
    (fun _ ht ↦ Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun s (hs : s < 0) ↦ by
      rw [hypNorthPoleGeodesic_def]
      split_ifs with hcond <;> first | rfl | exact absurd hs.le hcond)
    (fun _ ht ↦ by linarith [ht.2])
    differentiable_id.neg (fun _ _ ↦ by simp)
    (continuousOn_neg.rpow_const fun _ _ ↦ Or.inr hα.le) (fun _ _ ↦ rfl)
  obtain ⟨hint_r, hr_eq⟩ := hypEnergy_branch_eq ha₂.le
    (γ := hypNorthPoleGeodesic v₀) (u := fun s ↦ s) (f := fun t ↦ t ^ α) (v₀ := v₀ + Real.pi)
    (fun _ ht ↦ Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun s (hs : 0 < s) ↦ by
      rw [hypNorthPoleGeodesic_def]
      split_ifs with hcond <;> first | exact absurd hcond (not_le.mpr hs) | rfl)
    (fun _ ht ↦ ht.1.le)
    differentiable_id (fun _ _ ↦ by simp)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le) (fun _ _ ↦ rfl)
  rw [hypEnergy_def, ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r,
    hl_eq, hr_eq]
  have hl' : ∫ t in (-a₁)..0, (-t) ^ α = a₁ ^ (α + 1) / (α + 1) := by
    rw [intervalIntegral.integral_comp_neg (fun t : ℝ ↦ t ^ α), neg_zero, neg_neg,
      integral_rpow_eq_sub_div hα le_rfl ha₁.le, Real.zero_rpow (by linarith), sub_zero]
  have hr' : ∫ t in (0 : ℝ)..a₂, t ^ α = a₂ ^ (α + 1) / (α + 1) := by
    rw [integral_rpow_eq_sub_div hα le_rfl ha₂.le, Real.zero_rpow (by linarith), sub_zero]
  rw [hl', hr', add_div]

/-- Theorem `th1`(2) of Aydin–Bueno–López (`arXiv:2510.00544`): for `α > 0`, if
`p₁ = hypPsi a₁ v₀` and `p₂ = hypPsi a₂ (v₀ + π)` (`0 < a₁, a₂`) lie on opposite rays from
`hypNorthPole`, then `hypNorthPoleGeodesic v₀` globally minimizes `hypEnergy α` among all `C^1`
curves in `HypPlane` joining `p₁` to `p₂`. -/
theorem hypEnergy_geodesic_through_northPole_minimizer {α a₁ a₂ t₁ t₂ : ℝ} (hα : 0 < α)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht : t₁ ≤ t₂) (v₀ : ℝ) {γ : ℝ → HypPlane}
    (hγ : ContDiffOn ℝ 1 (fun s ↦ (γ s).toHyperboloid.1) (Set.Icc t₁ t₂))
    (hγ1 : γ t₁ = hypPsi a₁ v₀) (hγ2 : γ t₂ = hypPsi a₂ (v₀ + Real.pi)) :
    hypEnergy α (hypNorthPoleGeodesic v₀) (-a₁) a₂ ≤ hypEnergy α γ t₁ t₂ := by
  rw [hypEnergy_geodesic_through_northPole_eq hα ha₁ ha₂ v₀]
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have hzero : dist (hypPsi a₁ v₀) (hypPsi a₂ (v₀ + Real.pi)) = 0 := by
      rw [← hγ1, ← hγ2, dist_self]
    rw [dist_hypPsi_opposite ha₁.le ha₂.le v₀] at hzero
    linarith
  obtain ⟨spd, hspd_c, hspd_nn, hspd_eq⟩ := continuousOn_hypSpeed_of_contDiffOn ht' hγ
  have hmin := metric_geodesic_through_basepoint_minimizer (N := hypNorthPole) (γ := γ) (spd := spd)
    hα ha₁.le ha₂.le ht hspd_c hspd_nn
    (fun x y hx hxy hy ↦
      (dist_le_integral_hypSpeed hxy (hγ.mono (Set.Icc_subset_Icc hx hy))).trans_eq
        (intervalIntegral.integral_congr_Ioo_of_le hxy fun r hr ↦
          hspd_eq r (Set.Ioo_subset_Ioo hx hy hr)))
    (by rw [hγ1, dist_hypPsi_northPole ha₁.le v₀])
    (by rw [hγ2, dist_hypPsi_northPole ha₂.le (v₀ + Real.pi)])
    (by rw [hγ1, hγ2, dist_hypPsi_opposite ha₁.le ha₂.le v₀])
  refine hmin.trans_eq ?_
  rw [hypEnergy_def]
  exact intervalIntegral.integral_congr_Ioo_of_le ht fun t htIoo ↦ by rw [hspd_eq t htIoo]

end HyperbolicMinimization

/-! ### Spherical Arc-Length Inequality, Energy Minimization (`ts1`), and South Pole -/

section SphericalMinimization

private lemma inner_euc3 (x y : Euc3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    Fin.sum_univ_three]

private lemma norm_sq_euc3 (x : Euc3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc3]; ring

private lemma abs_coord_two_le_one (p : Sphere2) : |(p.val : Euc3) 2| ≤ 1 := by
  have hsq : (p.val : Euc3) 2 ^ 2 ≤ 1 ^ 2 := by
    have h1 : ‖(p.val : Euc3)‖ ^ 2 = 1 := by rw [p.norm_val, one_pow]
    rw [norm_sq_euc3] at h1
    nlinarith [sq_nonneg ((p.val : Euc3) 0), sq_nonneg ((p.val : Euc3) 1)]
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using hsq)

private lemma inner_pos_deriv_eq_zero {γ : ℝ → Sphere2} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s ↦ (γ s).val.1) t) :
    ⟪(γ t).val.1, deriv (fun s ↦ (γ s).val.1) t⟫ = 0 := by
  have hd : HasDerivAt (fun s ↦ ‖(γ s).val.1‖ ^ 2)
      (2 * ⟪(γ t).val.1, deriv (fun s ↦ (γ s).val.1) t⟫) t :=
    hγ.hasDerivAt.norm_sq
  have hzero : deriv (fun s ↦ ‖(γ s).val.1‖ ^ 2) t = 0 := by
    rw [show (fun s ↦ ‖(γ s).val.1‖ ^ 2) = fun _ ↦ (1 : ℝ) from
      funext fun s ↦ by rw [(γ s).norm_val, one_pow], deriv_const]
  rw [hd.deriv] at hzero
  linarith

private lemma inner_sph_cauchy_schwarz {p₀ w v : Euc3}
    (hp₀ : ‖p₀‖ = 1) (hw : ‖w‖ = 1) (hwv : ⟪w, v⟫ = 0) :
    |⟪p₀, v⟫| ≤ Real.sqrt (1 - ⟪p₀, w⟫ ^ 2) * ‖v‖ := by
  set h : ℝ := ⟪p₀, w⟫
  set u : Euc3 := p₀ - h • w
  have hu_sq : ‖u‖ ^ 2 = 1 - h ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [u, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hp₀, hw, one_pow, starRingEnd_apply, star_trivial]
    have hwp : ⟪w, p₀⟫ = ⟪p₀, w⟫ := (real_inner_comm w p₀).symm
    dsimp only [h]
    rw [hwp]; ring
  have huv : ⟪u, v⟫ = ⟪p₀, v⟫ := by
    simp only [u, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hwv,
      mul_zero, sub_zero]
  have hu_norm : ‖u‖ = Real.sqrt (1 - h ^ 2) := by rw [← hu_sq, Real.sqrt_sq (norm_nonneg u)]
  calc |⟪p₀, v⟫| = |⟪u, v⟫| := by rw [huv]
    _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ = Real.sqrt (1 - h ^ 2) * ‖v‖ := by rw [hu_norm]

private lemma continuousOn_sphSpeed_of_contDiffOn {γ : ℝ → Sphere2} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 (fun s ↦ (γ s).val.1) (Set.Icc a b)) :
    ∃ spd : ℝ → ℝ, ContinuousOn spd (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, 0 ≤ spd t) ∧
      (∀ t ∈ Set.Ioo a b, sphSpeed γ t = spd t) := by
  set w : ℝ → Euc3 := fun s ↦ (γ s).val.1
  obtain ⟨-, hw1, hw_deriv⟩ := contDiffOn_one_derivWithin_props hγ
  set spd : ℝ → ℝ := fun t ↦ ‖derivWithin w (Set.Icc a b) t‖
  refine ⟨spd, (hw1 hab).norm, fun t _ ↦ norm_nonneg _, fun t ht ↦ ?_⟩
  rw [sphSpeed_def, (hw_deriv t ht).2]

/-- Intrinsic spherical distance is bounded above by the arc-length integral of `sphSpeed`
for any `C^1` curve on `[a, b]`. -/
theorem dist_le_integral_sphSpeed {γ : ℝ → Sphere2} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (fun s ↦ (γ s).val.1) (Set.Icc a b)) :
    dist (γ a) (γ b) ≤ ∫ t in a..b, sphSpeed γ t := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  set w : ℝ → Euc3 := fun s ↦ (γ s).val.1
  obtain ⟨hw_c, hw1, hw_deriv⟩ := contDiffOn_one_derivWithin_props hγ
  obtain ⟨spd, hspd_c, _, hspd_eq⟩ := continuousOn_sphSpeed_of_contDiffOn hab' hγ
  have hint_spd : IntervalIntegrable spd volume a b := hspd_c.intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_congr_Ioo_of_le hab hspd_eq]
  set p₀ : Euc3 := w a
  set h : ℝ → ℝ := fun t ↦ ⟪p₀, w t⟫
  have hh_eq : ∀ t : ℝ, h t = Real.cos (dist (γ a) (γ t)) := fun t ↦ by
    have hcos := SpaceForm.SphereSpace.cos_sqrt_mul_dist zero_lt_one (γ a) (γ t)
    rw [Real.sqrt_one, one_mul] at hcos
    exact hcos.symm
  have hh_abs : ∀ t : ℝ, |h t| ≤ 1 := fun t ↦ by rw [hh_eq t]; exact Real.abs_cos_le_one _
  have hh_c : ContinuousOn h (Set.Icc a b) := continuousOn_const.inner hw_c
  have hh_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt h ⟪p₀, deriv w t⟫ t := fun t ht ↦
    (innerSL ℝ p₀).hasFDerivAt.comp_hasDerivAt t (hw_deriv t ht).1
  have hbound : ∀ ε : ℝ, 0 < ε →
      Real.arccos (h b / (1 + ε)) - Real.arccos (h a / (1 + ε)) ≤ ∫ t in a..b, spd t :=
    fun ε hε ↦ by
      set ψ : ℝ → ℝ := fun t ↦ Real.arccos (h t / (1 + ε))
      set ψ' : ℝ → ℝ := fun t ↦
        -⟪p₀, derivWithin w (Set.Icc a b) t⟫ / Real.sqrt ((1 + ε) ^ 2 - h t ^ 2)
      have hden_pos : ∀ t ∈ Set.Icc a b, 0 < Real.sqrt ((1 + ε) ^ 2 - h t ^ 2) := fun t _ ↦ by
        refine Real.sqrt_pos.mpr ?_
        have hsq : h t ^ 2 ≤ 1 := by
          simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hh_abs t)
        nlinarith
      have hψ_c : ContinuousOn ψ (Set.Icc a b) :=
        Real.continuous_arccos.comp_continuousOn (hh_c.div_const _)
      have hnum_c : ContinuousOn (fun t ↦ -⟪p₀, derivWithin w (Set.Icc a b) t⟫) (Set.Icc a b) :=
        (continuousOn_const.inner (hw1 hab')).neg
      have hψ'_c : ContinuousOn ψ' (Set.Icc a b) :=
        hnum_c.div ((continuousOn_const.sub (hh_c.pow 2)).sqrt) fun t ht ↦ (hden_pos t ht).ne'
      have hψ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
        have hpos1 : 0 < 1 + ε := by linarith
        have habs : |h t / (1 + ε)| < 1 := by
          rw [abs_div, abs_of_pos hpos1, div_lt_one hpos1]
          exact (hh_abs t).trans_lt (by linarith)
        obtain ⟨hne_m1, hne_1⟩ := abs_lt.mp habs
        have hd := (Real.hasDerivAt_arccos hne_m1.ne' hne_1.ne).comp t
          ((hh_deriv t ht).div_const (1 + ε))
        refine hd.congr_deriv ?_
        have h1 : 1 + ε ≠ 0 := hpos1.ne'
        have hsqrt : Real.sqrt (1 - (h t / (1 + ε)) ^ 2) =
            Real.sqrt ((1 + ε) ^ 2 - h t ^ 2) / (1 + ε) := by
          rw [show 1 - (h t / (1 + ε)) ^ 2 = ((1 + ε) ^ 2 - h t ^ 2) / (1 + ε) ^ 2 by field_simp,
            Real.sqrt_div (by
              have hsq : h t ^ 2 ≤ 1 := by
                simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hh_abs t)
              nlinarith),
            Real.sqrt_sq hpos1.le]
        change -(1 / Real.sqrt (1 - (h t / (1 + ε)) ^ 2)) * (⟪p₀, deriv w t⟫ / (1 + ε)) =
          -⟪p₀, derivWithin w (Set.Icc a b) t⟫ / Real.sqrt ((1 + ε) ^ 2 - h t ^ 2)
        rw [hsqrt, (hw_deriv t ht).2]
        field_simp
      have hint_ψ' : IntervalIntegrable ψ' volume a b := hψ'_c.intervalIntegrable_of_Icc hab
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hψ_c hψ_deriv hint_ψ']
      refine intervalIntegral.integral_mono_on hab hint_ψ' hint_spd fun t ht ↦ ?_
      rw [div_le_iff₀ (hden_pos t ht)]
      refine continuousOn_le_of_Ioo hab' hnum_c
        (hspd_c.mul ((continuousOn_const.sub (hh_c.pow 2)).sqrt)) (fun s hs ↦ ?_) t ht
      have hdw : DifferentiableAt ℝ w s := (hw_deriv s hs).1.differentiableAt
      have hwv : ⟪w s, deriv w s⟫ = 0 := inner_pos_deriv_eq_zero hdw
      have hcs := inner_sph_cauchy_schwarz (γ a).norm_val (γ s).norm_val hwv
      dsimp only [p₀, w] at hcs
      simp only [Pi.mul_apply, Pi.sub_apply]
      rw [← (hw_deriv s hs).2, ← hspd_eq s hs, sphSpeed_def]
      have hsq : Real.sqrt (1 - h s ^ 2) ≤ Real.sqrt ((1 + ε) ^ 2 - h s ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      calc -⟪p₀, deriv w s⟫
          ≤ |-⟪p₀, deriv w s⟫| := le_abs_self _
        _ = |⟪p₀, deriv w s⟫| := abs_neg _
        _ ≤ Real.sqrt (1 - ⟪(γ a).val.1, (γ s).val.1⟫ ^ 2) *
              ‖deriv (fun s ↦ (γ s).val.1) s‖ := hcs
        _ ≤ Real.sqrt ((1 + ε) ^ 2 - h s ^ 2) * ‖deriv (fun s ↦ (γ s).val.1) s‖ :=
            mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
        _ = ‖deriv (fun s ↦ (γ s).val.1) s‖ * Real.sqrt ((1 + ε) ^ 2 - h s ^ 2) := mul_comm _ _
  have htend : Tendsto (fun ε : ℝ ↦ Real.arccos (h b / (1 + ε)) - Real.arccos (h a / (1 + ε)))
      (𝓝[>] 0) (𝓝 (dist (γ a) (γ b))) := by
    have hb_lim := tendsto_arccos_div_one_add (h b)
    have ha_lim := tendsto_arccos_div_one_add (h a)
    rw [SpaceForm.SphereSpace.dist_eq_of_pos zero_lt_one, Real.sqrt_one, div_one]
    have ha_eq : Real.arccos (h a) = 0 := by
      rw [hh_eq a, dist_self, Real.cos_zero, Real.arccos_one]
    rw [ha_eq] at ha_lim
    simpa only [sub_zero] using hb_lim.sub ha_lim
  exact le_of_tendsto_of_tendsto htend tendsto_const_nhds (eventually_nhdsWithin_of_forall hbound)

/-- Energy of a minimizing radial geodesic ray `t ↦ sphPsi t v₀` over `[a₁, a₂]`
(`0 < a₁ ≤ a₂ < π`) equals `∫ t in a₁..a₂, t ^ α` for every `α : ℝ` (Theorem `ts1`(1)). -/
theorem sphEnergy_ray_eq (α : ℝ) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂)
    (ha₂ : a₂ < Real.pi) (v₀ : ℝ) :
    sphEnergy α (fun t ↦ sphPsi t v₀) a₁ a₂ = ∫ t in a₁..a₂, t ^ α := by
  rw [sphEnergy_def]
  refine intervalIntegral.integral_congr_Ioo_of_le ha fun t ht ↦ ?_
  have hd := sphSpeed_sphPsi (u := fun s ↦ s) (v := fun _ ↦ v₀) (t := t) (fun _ ↦ rfl)
    differentiableAt_id (differentiableAt_const v₀)
  rw [dist_sphPsi_northPole (ha₁.trans ht.1).le (ht.2.trans ha₂).le v₀, hd]
  simp

private lemma coord_two_lt_one_of_ne_northPole {p : Sphere2} (hp : p ≠ sphNorthPole) :
    (p.val : Euc3) 2 < 1 := by
  have hle : (p.val : Euc3) 2 ≤ 1 := (abs_le.mp (abs_coord_two_le_one p)).2
  refine lt_of_le_of_ne hle fun h1 ↦ hp ?_
  have hnorm : (p.val : Euc3) 0 ^ 2 + (p.val : Euc3) 1 ^ 2 + (p.val : Euc3) 2 ^ 2 = 1 := by
    rw [← norm_sq_euc3, p.norm_val, one_pow]
  have h01 : (p.val : Euc3) 0 ^ 2 + (p.val : Euc3) 1 ^ 2 = 0 := by rw [h1] at hnorm; linarith
  have hsq0 : 0 ≤ (p.val : Euc3) 0 ^ 2 := sq_nonneg _
  have hsq1 : 0 ≤ (p.val : Euc3) 1 ^ 2 := sq_nonneg _
  have h0 : (p.val : Euc3) 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h1' : (p.val : Euc3) 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hval : (p.val : Euc3) = (sphNorthPole.val : Euc3) := by
    rw [coe_sphNorthPole]
    exact PiLp.ext fun i ↦ by fin_cases i <;> simp [h0, h1', h1]
  exact SpaceForm.SphereSpace.ext (Subtype.ext hval)

/-- Theorem `ts1`(1) of Aydin–Bueno–López (`arXiv:2510.00544`): if `p₁ = sphPsi a₁ v₀` and
`p₂ = sphPsi a₂ v₀` (`0 < a₁ ≤ a₂ < π`) lie on the same minimizing radial geodesic from
`sphNorthPole`, then the radial ray segment globally minimizes `sphEnergy α` for **all** `α : ℝ`
among all `C^1` curves in `Sphere2 \ {sphNorthPole}` joining `p₁` to `p₂`. -/
theorem sphEnergy_ray_minimizer (α : ℝ) {a₁ a₂ t₁ t₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂)
    (ha₂ : a₂ < Real.pi) (ht : t₁ ≤ t₂) (v₀ : ℝ) {γ : ℝ → Sphere2}
    (hγ : ContDiffOn ℝ 1 (fun s ↦ (γ s).val.1) (Set.Icc t₁ t₂))
    (hγ1 : γ t₁ = sphPsi a₁ v₀) (hγ2 : γ t₂ = sphPsi a₂ v₀)
    (hN : ∀ t ∈ Set.Icc t₁ t₂, γ t ≠ sphNorthPole) :
    sphEnergy α (fun t ↦ sphPsi t v₀) a₁ a₂ ≤ sphEnergy α γ t₁ t₂ := by
  rw [sphEnergy_ray_eq α ha₁ ha ha₂ v₀]
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have ha12 : a₁ = a₂ := by
      simpa [dist_sphPsi_northPole ha₁.le (ha.trans ha₂.le) v₀,
        dist_sphPsi_northPole (ha₁.trans_le ha).le ha₂.le v₀] using
        congrArg (fun p : Sphere2 ↦ dist p sphNorthPole) (hγ1.symm.trans hγ2)
    rw [ha12, intervalIntegral.integral_same, sphEnergy_def, intervalIntegral.integral_same]
  set w : ℝ → Euc3 := fun s ↦ (γ s).val.1
  obtain ⟨hw_c, hw1, hw_deriv⟩ := contDiffOn_one_derivWithin_props hγ
  obtain ⟨spd, hspd_c, hspd_nn, hspd_eq⟩ := continuousOn_sphSpeed_of_contDiffOn ht' hγ
  have hint_spd : IntervalIntegrable spd volume t₁ t₂ := hspd_c.intervalIntegrable_of_Icc ht
  set pN : Euc3 := !₂[0, 0, 1]
  set z : ℝ → ℝ := fun t ↦ (w t) 2
  have hz_sq : ∀ t : ℝ, z t ^ 2 ≤ 1 := fun t ↦ by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (abs_coord_two_le_one (γ t))
  have hz_eq_inner : ∀ t : ℝ, z t = ⟪pN, w t⟫ := fun t ↦ by
    dsimp only [z]; rw [inner_euc3]; simp [pN]
  have hz_c : ContinuousOn z (Set.Icc t₁ t₂) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp_continuousOn hw_c
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₁, left_mem_Icc.mpr ht⟩ hz_c
  set M : ℝ := max (z t_max) 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_lt_one : M < 1 := max_lt (coord_two_lt_one_of_ne_northPole (hN t_max ht_max)) zero_lt_one
  set δ₀ : ℝ := Real.arccos M
  have hδ₀_pos : 0 < δ₀ := by
    have hlt : M < 1 := hM_lt_one
    rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨by linarith, hlt.le⟩ ⟨by norm_num, by norm_num⟩ hlt
  set G : ℝ → ℝ := fun y ↦ ∫ s in a₁..y, s ^ α
  have hG_c : ContinuousOn G (Set.Ioi 0) :=
    fun y hy ↦ (hasDerivAt_integral_rpow α a₁ ha₁ hy).continuousAt.continuousWithinAt
  set φ : ℝ → ℝ → ℝ := fun ε t ↦ Real.arccos (z t / (1 + ε))
  have hφ_bounds : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc t₁ t₂,
      δ₀ ≤ φ ε t ∧ φ ε t ≤ Real.pi := fun ε hε t htIcc ↦ by
    have hq_le : z t / (1 + ε) ≤ M := by
      rcases le_total (z t) 0 with hzt | hzt
      · exact (div_nonpos_of_nonpos_of_nonneg hzt (by linarith [hε.1])).trans hM_nonneg
      · exact (div_le_self hzt (by linarith [hε.1])).trans ((hmax htIcc).trans (le_max_left _ _))
    exact ⟨Real.arccos_le_arccos hq_le, Real.arccos_le_pi _⟩
  have hε_ineq : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      G (φ ε t₂) - G (φ ε t₁) ≤ ∫ t in t₁..t₂, φ ε t ^ α * spd t := fun ε hε ↦ by
    have hden_pos : ∀ t ∈ Set.Icc t₁ t₂, 0 < Real.sqrt ((1 + ε) ^ 2 - z t ^ 2) := fun t _ ↦
      Real.sqrt_pos.mpr (by nlinarith [hz_sq t, hε.1])
    set φ' : ℝ → ℝ := fun t ↦
      -(derivWithin w (Set.Icc t₁ t₂) t) 2 / Real.sqrt ((1 + ε) ^ 2 - z t ^ 2)
    have hφ_c : ContinuousOn (φ ε) (Set.Icc t₁ t₂) :=
      Real.continuous_arccos.comp_continuousOn (hz_c.div_const _)
    have hφ'_c : ContinuousOn φ' (Set.Icc t₁ t₂) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp_continuousOn (hw1 ht')).neg.div
        ((continuousOn_const.sub (hz_c.pow 2)).sqrt) fun t htIcc ↦ (hden_pos t htIcc).ne'
    have hφ_deriv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt (φ ε) (φ' t) t := fun t htIoo ↦ by
      have hpos1 : 0 < 1 + ε := by linarith [hε.1]
      have habs : |z t / (1 + ε)| < 1 := by
        rw [abs_div, abs_of_pos hpos1, div_lt_one hpos1]
        exact (abs_coord_two_le_one (γ t)).trans_lt (by linarith [hε.1])
      obtain ⟨hne_m1, hne_1⟩ := abs_lt.mp habs
      have hz_d : HasDerivAt z ((deriv w t) 2) t := by
        have h := (innerSL ℝ pN).hasFDerivAt.comp_hasDerivAt t (hw_deriv t htIoo).1
        have hpv : ⟪pN, deriv w t⟫ = (deriv w t) 2 := by rw [inner_euc3]; simp [pN]
        have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hz_eq_inner x)
        simpa [hpv] using h'
      have hd := (Real.hasDerivAt_arccos hne_m1.ne' hne_1.ne).comp t (hz_d.div_const (1 + ε))
      refine hd.congr_deriv ?_
      have h1 : 1 + ε ≠ 0 := hpos1.ne'
      have hsqrt : Real.sqrt (1 - (z t / (1 + ε)) ^ 2) =
          Real.sqrt ((1 + ε) ^ 2 - z t ^ 2) / (1 + ε) := by
        rw [show 1 - (z t / (1 + ε)) ^ 2 = ((1 + ε) ^ 2 - z t ^ 2) / (1 + ε) ^ 2 by field_simp,
          Real.sqrt_div (by nlinarith [hz_sq t, hε.1]), Real.sqrt_sq hpos1.le]
      change -(1 / Real.sqrt (1 - (z t / (1 + ε)) ^ 2)) * ((deriv w t) 2 / (1 + ε)) =
        -(derivWithin w (Set.Icc t₁ t₂) t) 2 / Real.sqrt ((1 + ε) ^ 2 - z t ^ 2)
      rw [hsqrt, (hw_deriv t htIoo).2]
      field_simp
    have hφ'_le : ∀ t ∈ Set.Ioo t₁ t₂, φ' t ≤ spd t := fun t htIoo ↦ by
      have htIcc := Ioo_subset_Icc_self htIoo
      change -(derivWithin w (Set.Icc t₁ t₂) t) 2 / Real.sqrt ((1 + ε) ^ 2 - z t ^ 2) ≤ spd t
      rw [div_le_iff₀ (hden_pos t htIcc)]
      have hdw : DifferentiableAt ℝ w t := (hw_deriv t htIoo).1.differentiableAt
      have hwv : ⟪w t, deriv w t⟫ = 0 := inner_pos_deriv_eq_zero hdw
      have hpN_norm : ‖pN‖ = 1 := by
        have h : ‖pN‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_euc3]; simp [pN]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h
      have hcs := inner_sph_cauchy_schwarz hpN_norm (γ t).norm_val hwv
      have hpv : ⟪pN, deriv w t⟫ = (deriv w t) 2 := by rw [inner_euc3]; simp [pN]
      rw [← hz_eq_inner t, hpv] at hcs
      rw [← (hw_deriv t htIoo).2, ← hspd_eq t htIoo, sphSpeed_def]
      have hsq : Real.sqrt (1 - z t ^ 2) ≤ Real.sqrt ((1 + ε) ^ 2 - z t ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hε.1])
      calc -(deriv w t) 2 ≤ |-(deriv w t) 2| := le_abs_self _
        _ = |(deriv w t) 2| := abs_neg _
        _ ≤ Real.sqrt (1 - z t ^ 2) * ‖deriv w t‖ := hcs
        _ ≤ Real.sqrt ((1 + ε) ^ 2 - z t ^ 2) * ‖deriv w t‖ :=
            mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
        _ = ‖deriv w t‖ * Real.sqrt ((1 + ε) ^ 2 - z t ^ 2) := mul_comm _ _
    have hφα_c : ContinuousOn (fun t ↦ φ ε t ^ α) (Set.Icc t₁ t₂) :=
      hφ_c.rpow_const fun t htIcc ↦ Or.inl (hδ₀_pos.trans_le (hφ_bounds ε hε t htIcc).1).ne'
    have hint_lhs : IntervalIntegrable (fun t ↦ φ ε t ^ α * φ' t) volume t₁ t₂ :=
      (hφα_c.mul hφ'_c).intervalIntegrable_of_Icc ht
    have hint_rhs : IntervalIntegrable (fun t ↦ φ ε t ^ α * spd t) volume t₁ t₂ :=
      (hφα_c.mul hspd_c).intervalIntegrable_of_Icc ht
    have hftc : ∫ t in t₁..t₂, φ ε t ^ α * φ' t = G (φ ε t₂) - G (φ ε t₁) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        (hG_c.comp hφ_c fun t htIcc ↦ hδ₀_pos.trans_le (hφ_bounds ε hε t htIcc).1)
        (fun t htIoo ↦ (hasDerivAt_integral_rpow α a₁ ha₁ (hδ₀_pos.trans_le
          (hφ_bounds ε hε t (Ioo_subset_Icc_self htIoo)).1)).comp t (hφ_deriv t htIoo))
        hint_lhs
    rw [← hftc]
    exact intervalIntegral_mono_Ioo ht hint_lhs hint_rhs fun t htIoo ↦
      mul_le_mul_of_nonneg_left (hφ'_le t htIoo)
        (Real.rpow_nonneg (hδ₀_pos.trans_le (hφ_bounds ε hε t (Ioo_subset_Icc_self htIoo)).1).le α)
  have hL_tend : Tendsto (fun ε : ℝ ↦ G (φ ε t₂) - G (φ ε t₁)) (𝓝[>] 0)
      (𝓝 (∫ s in a₁..a₂, s ^ α)) := by
    have htend_at : ∀ a₀ ∈ Set.Icc a₁ a₂, ∀ t₀ ∈ Set.Icc t₁ t₂,
        γ t₀ = sphPsi a₀ v₀ → Tendsto (fun ε : ℝ ↦ φ ε t₀) (𝓝[>] 0) (𝓝 a₀) :=
      fun a₀ ha₀ t₀ _ hγt₀ ↦ by
        have hlim := tendsto_arccos_div_one_add (z t₀)
        have hcos : Real.arccos (z t₀) = a₀ := by
          simp [z, w, hγt₀, coe_sphPsi, sphPsiVec_apply_two,
            Real.arccos_cos (ha₁.le.trans ha₀.1) (ha₀.2.trans ha₂.le)]
        rwa [hcos] at hlim
    have hG2 : Tendsto (fun ε : ℝ ↦ G (φ ε t₂)) (𝓝[>] 0) (𝓝 (G a₂)) :=
      (hG_c.continuousAt (Ioi_mem_nhds (ha₁.trans_le ha))).tendsto.comp
        (htend_at a₂ ⟨ha, le_rfl⟩ t₂ (right_mem_Icc.mpr ht) hγ2)
    have hG1 : Tendsto (fun ε : ℝ ↦ G (φ ε t₁)) (𝓝[>] 0) (𝓝 (G a₁)) :=
      (hG_c.continuousAt (Ioi_mem_nhds ha₁)).tendsto.comp
        (htend_at a₁ ⟨le_rfl, ha⟩ t₁ (left_mem_Icc.mpr ht) hγ1)
    simpa [G] using hG2.sub hG1
  have hR_tend : Tendsto (fun ε : ℝ ↦ ∫ t in t₁..t₂, φ ε t ^ α * spd t) (𝓝[>] 0)
      (𝓝 (sphEnergy α γ t₁ t₂)) := by
    set C : ℝ := max (δ₀ ^ α) (Real.pi ^ α)
    have hdom_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (fun t ↦ φ ε t ^ α * spd t) (volume.restrict (Set.Ioc t₁ t₂)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hφ_c : ContinuousOn (φ ε) (Set.Icc t₁ t₂) :=
        Real.continuous_arccos.comp_continuousOn (hz_c.div_const _)
      exact ((hφ_c.rpow_const fun t htIcc ↦
        Or.inl (hδ₀_pos.trans_le (hφ_bounds ε hε t htIcc).1).ne').mul hspd_c).mono
        Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc
    have hdom_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ᵐ t ∂(volume.restrict (Set.Ioc t₁ t₂)), ‖φ ε t ^ α * spd t‖ ≤ C * spd t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with t htIoc
      have htIcc := Ioc_subset_Icc_self htIoc
      obtain ⟨hlo, hhi⟩ := hφ_bounds ε hε t htIcc
      have hpos := hδ₀_pos.trans_le hlo
      have hrpow_le : φ ε t ^ α ≤ C := by
        rcases le_total 0 α with hα_nn | hα_np
        · exact (Real.rpow_le_rpow hpos.le hhi hα_nn).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hδ₀_pos hlo hα_np).trans (le_max_left _ _)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le α) (hspd_nn t htIcc))]
      exact mul_le_mul_of_nonneg_right hrpow_le (hspd_nn t htIcc)
    have hdom_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc t₁ t₂)),
        Tendsto (fun ε ↦ φ ε t ^ α * spd t) (𝓝[>] 0)
          (𝓝 (dist (γ t) sphNorthPole ^ α * spd t)) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with t htIoc
      have ht_pos : 0 < dist (γ t) sphNorthPole := dist_pos.mpr (hN t (Ioc_subset_Icc_self htIoc))
      have hφ_lim : Tendsto (fun ε : ℝ ↦ φ ε t) (𝓝[>] 0) (𝓝 (dist (γ t) sphNorthPole)) := by
        have h1 := tendsto_arccos_div_one_add (z t)
        have hdist : Real.arccos (z t) = dist (γ t) sphNorthPole := by
          rw [SpaceForm.SphereSpace.dist_eq_of_pos zero_lt_one, Real.sqrt_one, div_one,
            inner_sphNorthPole]
        rwa [hdist] at h1
      exact (hφ_lim.rpow_const (Or.inl ht_pos.ne')).mul_const (spd t)
    have htend_int := tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ C * spd t) hdom_meas hdom_bound (hint_spd.const_mul C).1 hdom_ae
    have hR_eq : sphEnergy α γ t₁ t₂ =
        ∫ t in Set.Ioc t₁ t₂, dist (γ t) sphNorthPole ^ α * spd t := by
      rw [sphEnergy_def, intervalIntegral.integral_of_le ht]
      refine MeasureTheory.integral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      exact Ioo_ae_eq_Ioc.mono fun t hteq htIoc ↦ by rw [hspd_eq t (hteq.mpr htIoc)]
    rw [hR_eq]
    simpa only [intervalIntegral.integral_of_le ht] using htend_int
  exact le_of_tendsto_of_tendsto hL_tend hR_tend
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hε_ineq)

/-- Coordinate version of Theorem `ts1`(1): for all `α : ℝ`, among all `C^1` coordinate curves
`t ↦ sphPsi (u t) (v t)` on `[t₁, t₂]` with `u t ∈ (0, π)` joining `sphPsi a₁ v₀` to
`sphPsi a₂ v₀` (`0 < a₁ ≤ a₂ < π`), the radial ray minimizes `polarEnergy α Real.sin u v t₁ t₂`. -/
theorem sphEnergy_ray_minimizer_coord (α : ℝ) {a₁ a₂ t₁ t₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂)
    (ha₂ : a₂ < Real.pi) (ht : t₁ ≤ t₂) (v₀ : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc t₁ t₂)) (hv : ContDiffOn ℝ 1 v (Set.Icc t₁ t₂))
    (hu_mem : ∀ t ∈ Set.Icc t₁ t₂, u t ∈ Set.Ioo 0 Real.pi)
    (hγ1 : sphPsi (u t₁) (v t₁) = sphPsi a₁ v₀)
    (hγ2 : sphPsi (u t₂) (v t₂) = sphPsi a₂ v₀) :
    sphEnergy α (fun t ↦ sphPsi t v₀) a₁ a₂ ≤ polarEnergy α Real.sin u v t₁ t₂ := by
  have hγ : ContDiffOn ℝ 1 (fun s ↦ (sphPsi (u s) (v s)).val.1) (Set.Icc t₁ t₂) :=
    (contDiff_sphPsiVec.of_le le_top).comp_contDiffOn (hu.prodMk hv)
  have hN : ∀ t ∈ Set.Icc t₁ t₂, sphPsi (u t) (v t) ≠ sphNorthPole := fun t htIcc h ↦ by
    have hcos := congrArg (fun p : Sphere2 ↦ (p.val : Euc3) 2) h
    have hcos_eq : Real.cos (u t) = 1 := by
      simpa [coe_sphPsi, sphPsiVec_apply_two, coe_sphNorthPole] using hcos
    have hcos_lt :=
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hu_mem t htIcc).2.le (hu_mem t htIcc).1
    rw [Real.cos_zero] at hcos_lt
    linarith
  refine (sphEnergy_ray_minimizer α ha₁ ha ha₂ ht v₀ hγ hγ1 hγ2 hN).trans_eq ?_
  rw [polarEnergy_def, sphEnergy_sphPsi_Icc α ht (fun _ _ ↦ rfl)
    (fun t htIcc ↦ Ioo_subset_Icc_self (hu_mem t htIcc))
    (hu.differentiableOn one_ne_zero) (hv.differentiableOn one_ne_zero)]
  simp [polarLagrangian_def, polarSpeedSq_def]

/-- Unit-speed minimizing geodesic through `sphNorthPole` joining `sphPsi a₁ v₀` at `-a₁` to
`sphPsi a₂ (v₀ + π)` at `a₂` (`0 < a₁, a₂`, `a₁ + a₂ ≤ π`). -/
noncomputable def sphNorthPoleGeodesic (v₀ t : ℝ) : Sphere2 :=
  if t ≤ 0 then sphPsi (-t) v₀ else sphPsi t (v₀ + Real.pi)

/-- Definitional unfolding of `sphNorthPoleGeodesic`. -/
theorem sphNorthPoleGeodesic_def (v₀ t : ℝ) :
    sphNorthPoleGeodesic v₀ t = if t ≤ 0 then sphPsi (-t) v₀ else sphPsi t (v₀ + Real.pi) := rfl

private lemma inner_sphPsi_opposite (a₁ a₂ v₀ : ℝ) :
    ⟪(sphPsi a₁ v₀).val.1, (sphPsi a₂ (v₀ + Real.pi)).val.1⟫ = Real.cos (a₁ + a₂) := by
  rw [coe_sphPsi, coe_sphPsi, inner_euc3]
  simp only [sphPsiVec_apply_zero, sphPsiVec_apply_one, sphPsiVec_apply_two,
    Real.cos_add_pi, Real.sin_add_pi]
  calc (Real.sin a₁ * Real.cos v₀) * (Real.sin a₂ * -Real.cos v₀) +
        (Real.sin a₁ * Real.sin v₀) * (Real.sin a₂ * -Real.sin v₀) + Real.cos a₁ * Real.cos a₂
      = Real.cos a₁ * Real.cos a₂ -
          Real.sin a₁ * Real.sin a₂ * (Real.cos v₀ ^ 2 + Real.sin v₀ ^ 2) := by ring
    _ = Real.cos a₁ * Real.cos a₂ - Real.sin a₁ * Real.sin a₂ := by
        rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = Real.cos (a₁ + a₂) := (Real.cos_add a₁ a₂).symm

/-- Spherical distance between `sphPsi a₁ v₀` and `sphPsi a₂ (v₀ + π)` equals `a₁ + a₂` when
`0 ≤ a₁, a₂` and `a₁ + a₂ ≤ π`. -/
theorem dist_sphPsi_opposite {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ + a₂ ≤ Real.pi) (v₀ : ℝ) :
    dist (sphPsi a₁ v₀) (sphPsi a₂ (v₀ + Real.pi)) = a₁ + a₂ := by
  rw [SpaceForm.SphereSpace.dist_eq_of_pos zero_lt_one, Real.sqrt_one, div_one,
    inner_sphPsi_opposite, Real.arccos_cos (add_nonneg ha₁ ha₂) hsum]

private lemma sphEnergy_branch_eq {α p q : ℝ} (hpq : p ≤ q)
    {γ : ℝ → Sphere2} {u f : ℝ → ℝ} {v₀ : ℝ}
    (hev : ∀ t ∈ Set.Ioo p q, γ =ᶠ[𝓝 t] fun s ↦ sphPsi (u s) v₀)
    (hu_mem : ∀ t ∈ Set.Ioo p q, 0 ≤ u t ∧ u t ≤ Real.pi)
    (hu_diff : Differentiable ℝ u)
    (hu_deriv_sq : ∀ t ∈ Set.Ioo p q, deriv u t ^ 2 = 1)
    (hf_cont : ContinuousOn f (Set.Icc p q))
    (hfu : ∀ t ∈ Set.Ioo p q, u t ^ α = f t) :
    IntervalIntegrable (fun t ↦ dist (γ t) sphNorthPole ^ α * sphSpeed γ t) volume p q ∧
      ∫ t in p..q, dist (γ t) sphNorthPole ^ α * sphSpeed γ t = ∫ t in p..q, f t := by
  have hmatch : ∀ t ∈ Set.Ioo p q, dist (γ t) sphNorthPole ^ α * sphSpeed γ t = f t :=
    fun t ht ↦ by
      have h' := hev t ht
      have hsp : sphSpeed γ t = 1 := by
        rw [sphSpeed_sphPsi_of_eventuallyEq h' (hu_diff t) (differentiableAt_const v₀),
          deriv_const, zero_pow two_ne_zero, mul_zero, add_zero, hu_deriv_sq t ht, Real.sqrt_one]
      rw [h'.eq_of_nhds, dist_sphPsi_northPole (hu_mem t ht).1 (hu_mem t ht).2 v₀, hsp,
        mul_one, hfu t ht]
  exact ⟨intervalIntegrable_of_Ioo hpq hf_cont hmatch,
    intervalIntegral.integral_congr_Ioo_of_le hpq hmatch⟩

/-- Energy of `sphNorthPoleGeodesic v₀` over `[-a₁, a₂]` (`0 < a₁, a₂`, `a₁ + a₂ ≤ π`, `α > 0`)
equals `(a₁ ^ (α + 1) + a₂ ^ (α + 1)) / (α + 1)`. -/
theorem sphEnergy_geodesic_through_northPole_eq {α a₁ a₂ : ℝ} (hα : 0 < α)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hsum : a₁ + a₂ ≤ Real.pi) (v₀ : ℝ) :
    sphEnergy α (sphNorthPoleGeodesic v₀) (-a₁) a₂ =
      (a₁ ^ (α + 1) + a₂ ^ (α + 1)) / (α + 1) := by
  obtain ⟨hint_l, hl_eq⟩ := sphEnergy_branch_eq (by linarith : -a₁ ≤ 0)
    (γ := sphNorthPoleGeodesic v₀) (u := fun s ↦ -s) (f := fun t ↦ (-t) ^ α) (v₀ := v₀)
    (fun _ ht ↦ Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun s (hs : s < 0) ↦ by
      rw [sphNorthPoleGeodesic_def]
      split_ifs with hcond <;> first | rfl | exact absurd hs.le hcond)
    (fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1, ha₂, hsum]⟩)
    differentiable_id.neg (fun _ _ ↦ by simp)
    (continuousOn_neg.rpow_const fun _ _ ↦ Or.inr hα.le) (fun _ _ ↦ rfl)
  obtain ⟨hint_r, hr_eq⟩ := sphEnergy_branch_eq ha₂.le
    (γ := sphNorthPoleGeodesic v₀) (u := fun s ↦ s) (f := fun t ↦ t ^ α) (v₀ := v₀ + Real.pi)
    (fun _ ht ↦ Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun s (hs : 0 < s) ↦ by
      rw [sphNorthPoleGeodesic_def]
      split_ifs with hcond <;> first | exact absurd hcond (not_le.mpr hs) | rfl)
    (fun _ ht ↦ ⟨ht.1.le, by linarith [ht.2, ha₁, hsum]⟩)
    differentiable_id (fun _ _ ↦ by simp)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le) (fun _ _ ↦ rfl)
  rw [sphEnergy_def, ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r,
    hl_eq, hr_eq]
  have hl' : ∫ t in (-a₁)..0, (-t) ^ α = a₁ ^ (α + 1) / (α + 1) := by
    rw [intervalIntegral.integral_comp_neg (fun t : ℝ ↦ t ^ α), neg_zero, neg_neg,
      integral_rpow_eq_sub_div hα le_rfl ha₁.le, Real.zero_rpow (by linarith), sub_zero]
  have hr' : ∫ t in (0 : ℝ)..a₂, t ^ α = a₂ ^ (α + 1) / (α + 1) := by
    rw [integral_rpow_eq_sub_div hα le_rfl ha₂.le, Real.zero_rpow (by linarith), sub_zero]
  rw [hl', hr', add_div]

/-- Theorem `ts1`(2) of Aydin–Bueno–López (`arXiv:2510.00544`): for `α > 0`, if the minimizing
geodesic between `p₁ = sphPsi a₁ v₀` and `p₂ = sphPsi a₂ (v₀ + π)` (`0 < a₁, a₂`,
`a₁ + a₂ ≤ π`) passes through `sphNorthPole`, then `sphNorthPoleGeodesic v₀` globally minimizes
`sphEnergy α` among all `C^1` curves in `Sphere2` joining `p₁` to `p₂`. -/
theorem sphEnergy_geodesic_through_northPole_minimizer {α a₁ a₂ t₁ t₂ : ℝ} (hα : 0 < α)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hsum : a₁ + a₂ ≤ Real.pi) (ht : t₁ ≤ t₂) (v₀ : ℝ)
    {γ : ℝ → Sphere2} (hγ : ContDiffOn ℝ 1 (fun s ↦ (γ s).val.1) (Set.Icc t₁ t₂))
    (hγ1 : γ t₁ = sphPsi a₁ v₀) (hγ2 : γ t₂ = sphPsi a₂ (v₀ + Real.pi)) :
    sphEnergy α (sphNorthPoleGeodesic v₀) (-a₁) a₂ ≤ sphEnergy α γ t₁ t₂ := by
  rw [sphEnergy_geodesic_through_northPole_eq hα ha₁ ha₂ hsum v₀]
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have hzero : dist (sphPsi a₁ v₀) (sphPsi a₂ (v₀ + Real.pi)) = 0 := by
      rw [← hγ1, ← hγ2, dist_self]
    rw [dist_sphPsi_opposite ha₁.le ha₂.le hsum v₀] at hzero
    linarith
  obtain ⟨spd, hspd_c, hspd_nn, hspd_eq⟩ := continuousOn_sphSpeed_of_contDiffOn ht' hγ
  have hmin := metric_geodesic_through_basepoint_minimizer (N := sphNorthPole) (γ := γ) (spd := spd)
    hα ha₁.le ha₂.le ht hspd_c hspd_nn
    (fun x y hx hxy hy ↦
      (dist_le_integral_sphSpeed hxy (hγ.mono (Set.Icc_subset_Icc hx hy))).trans_eq
        (intervalIntegral.integral_congr_Ioo_of_le hxy fun r hr ↦
          hspd_eq r (Set.Ioo_subset_Ioo hx hy hr)))
    (by rw [hγ1, dist_sphPsi_northPole ha₁.le (by linarith) v₀])
    (by rw [hγ2, dist_sphPsi_northPole ha₂.le (by linarith) (v₀ + Real.pi)])
    (by rw [hγ1, hγ2, dist_hypPsi_opposite_eq_sph ha₁.le ha₂.le hsum v₀])
  refine hmin.trans_eq ?_
  rw [sphEnergy_def]
  exact intervalIntegral.integral_congr_Ioo_of_le ht fun t htIoo ↦ by rw [hspd_eq t htIoo]
where
  dist_hypPsi_opposite_eq_sph := dist_sphPsi_opposite

/-- Unit-speed minimizing geodesic through `-sphNorthPole` joining `sphPsi a v₀` at `s = 0` to
`sphPsi b (v₀ + π)` at `s = 2 * π - a - b` (Section 3.5 south-pole remark in `arXiv:2510.00544`). -/
noncomputable def sphSouthPoleGeodesic (a v₀ s : ℝ) : Sphere2 :=
  if s ≤ Real.pi - a then sphPsi (a + s) v₀
  else sphPsi (2 * Real.pi - a - s) (v₀ + Real.pi)

/-- Definitional unfolding of `sphSouthPoleGeodesic`. -/
theorem sphSouthPoleGeodesic_def (a v₀ s : ℝ) :
    sphSouthPoleGeodesic a v₀ s =
      if s ≤ Real.pi - a then sphPsi (a + s) v₀
      else sphPsi (2 * Real.pi - a - s) (v₀ + Real.pi) := rfl

/-- When `a ≤ π`, `b ≤ π`, and `π ≤ a + b`, the minimizing geodesic between `sphPsi a v₀` and
`sphPsi b (v₀ + π)` passes through the south pole and has length `2 * π - a - b`. -/
theorem dist_sphPsi_opposite_south {a b : ℝ} (ha : a ≤ Real.pi) (hb : b ≤ Real.pi)
    (hsum : Real.pi ≤ a + b) (v₀ : ℝ) :
    dist (sphPsi a v₀) (sphPsi b (v₀ + Real.pi)) = 2 * Real.pi - a - b := by
  rw [SpaceForm.SphereSpace.dist_eq_of_pos zero_lt_one, Real.sqrt_one, div_one,
    inner_sphPsi_opposite]
  have hcos : Real.cos (a + b) = Real.cos (2 * Real.pi - a - b) := by
    rw [show 2 * Real.pi - a - b = 2 * Real.pi - (a + b) by ring, Real.cos_two_pi_sub]
  rw [hcos, Real.arccos_cos (by linarith) (by linarith)]

/-- At `s = π - a`, `sphSouthPoleGeodesic a v₀` passes through the south pole `-sphNorthPole`. -/
theorem sphSouthPoleGeodesic_mid_eq_southPole (a v₀ : ℝ) :
    sphSouthPoleGeodesic a v₀ (Real.pi - a) = -sphNorthPole := by
  rw [sphSouthPoleGeodesic_def]
  split_ifs
  · rw [show a + (Real.pi - a) = Real.pi by ring, sphPsi_pi]
  · linarith

/-- Exact energy formula in Section 3.5 of Aydin–Bueno–López (`arXiv:2510.00544`): for `α > 0`,
`0 ≤ a ≤ π`, and `0 ≤ b ≤ π`, the south-pole geodesic joining `sphPsi a v₀` and
`sphPsi b (v₀ + π)` (which is minimizing when `π ≤ a + b`, see `dist_sphPsi_opposite_south`) has
energy `(2 * π ^ (α + 1) - a ^ (α + 1) - b ^ (α + 1)) / (α + 1)`. -/
theorem sphEnergy_geodesic_through_southPole {α a b : ℝ} (hα : 0 < α)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.pi) (hb0 : 0 ≤ b) (hb : b ≤ Real.pi) (v₀ : ℝ) :
    sphEnergy α (sphSouthPoleGeodesic a v₀) 0 (2 * Real.pi - a - b) =
      (2 * Real.pi ^ (α + 1) - a ^ (α + 1) - b ^ (α + 1)) / (α + 1) := by
  set c : ℝ := Real.pi - a
  set L : ℝ := 2 * Real.pi - a - b
  obtain ⟨hint_l, hl_eq⟩ := sphEnergy_branch_eq (by linarith : 0 ≤ c)
    (γ := sphSouthPoleGeodesic a v₀) (u := fun s ↦ a + s) (f := fun s ↦ (a + s) ^ α) (v₀ := v₀)
    (fun _ hs ↦ Filter.eventually_of_mem (Iio_mem_nhds hs.2) fun s (ht : s < Real.pi - a) ↦ by
      rw [sphSouthPoleGeodesic_def]
      split_ifs with hcond <;> first | rfl | exact absurd ht.le hcond)
    (fun _ hs ↦ ⟨by linarith [hs.1, ha0], by linarith [hs.2]⟩)
    (differentiable_id.const_add a) (fun _ _ ↦ by simp)
    ((continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα.le)
    (fun _ _ ↦ rfl)
  obtain ⟨hint_r, hr_eq⟩ := sphEnergy_branch_eq (by linarith : c ≤ L)
    (γ := sphSouthPoleGeodesic a v₀) (u := fun s ↦ 2 * Real.pi - a - s)
    (f := fun s ↦ (2 * Real.pi - a - s) ^ α) (v₀ := v₀ + Real.pi)
    (fun _ hs ↦ Filter.eventually_of_mem (Ioi_mem_nhds hs.1) fun s (ht : Real.pi - a < s) ↦ by
      rw [sphSouthPoleGeodesic_def]
      split_ifs with hcond <;> first | exact absurd hcond (not_le.mpr ht) | rfl)
    (fun _ hs ↦ ⟨by linarith [hs.2, hb0], by linarith [hs.1]⟩)
    ((differentiable_const _).sub differentiable_id) (fun _ _ ↦ by simp)
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα.le)
    (fun _ _ ↦ rfl)
  rw [sphEnergy_def, ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r,
    hl_eq, hr_eq]
  have hadd : ∫ s in (0 : ℝ)..c, (a + s) ^ α =
      (Real.pi ^ (α + 1) - a ^ (α + 1)) / (α + 1) := by
    rw [show (fun s : ℝ ↦ (a + s) ^ α) = fun s ↦ (s + a) ^ α from
        funext fun s ↦ by rw [add_comm],
      intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ α) a]
    simp [c, integral_rpow_eq_sub_div hα ha0 Real.pi_pos.le]
  have hsub : ∫ s in c..L, (2 * Real.pi - a - s) ^ α =
      (Real.pi ^ (α + 1) - b ^ (α + 1)) / (α + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ α) (2 * Real.pi - a),
      show (2 * Real.pi - a) - L = b by dsimp only [L]; ring,
      show (2 * Real.pi - a) - c = Real.pi by dsimp only [c]; ring,
      integral_rpow_eq_sub_div hα hb0 Real.pi_pos.le]
  rw [hadd, hsub, ← add_div, sub_add_sub_comm, ← two_mul, sub_add_eq_sub_sub]

end SphericalMinimization

end Papers.arxiv_2510_00544
