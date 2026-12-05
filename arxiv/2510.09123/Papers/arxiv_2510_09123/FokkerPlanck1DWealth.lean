module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giuseppe Toscani,
   "Energy distance and evolution problems: a promising tool for kinetic equations",
   arXiv:2510.09123, https://arxiv.org/abs/2510.09123v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2510_09123.FokkerPlanck1DCalc
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Wealth-Distribution 1D Fokker–Planck Equation on `(0, ∞)`

This module formalizes Section 3.3 (the wealth-distribution Fokker–Planck equation on `(0, ∞)` and
Inverse-Gamma stationary equilibrium) of Auricchio and Toscani, *"Energy distance and evolution
problems: a promising tool for kinetic equations"* (`arXiv:2510.09123`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2510_09123.WealthFP1D`,
  `Papers.arxiv_2510_09123.WealthFP1D.cdfPos`,
  `Papers.arxiv_2510_09123.WealthFP1D.hasDerivAt_cdfPos`,
  `Papers.arxiv_2510_09123.WealthFP1D.hasDerivAt_cramerDistPos`,
  `Papers.arxiv_2510_09123.WealthFP1D.cramerDistPos_exp_decay`: classical solution structure,
  CDF form, Cramér dissipation identity, and exponential convergence at rate `e^{-λ t}`.
* `Papers.arxiv_2510_09123.wealthEquilibriumDensity`,
  `Papers.arxiv_2510_09123.wealthEquilibriumDensity_stationary`,
  `Papers.arxiv_2510_09123.wealthEquilibriumWealthFP1D`: Pareto-tail Inverse-Gamma equilibrium
  density and concrete stationary `WealthFP1D` instance.
* `Papers.arxiv_2510_09123.wealthLinearDecaySol`,
  `Papers.arxiv_2510_09123.wealthLinearDecay_cramerDistPos_exp_decay`: explicit non-stationary
  `WealthFP1D` solution and non-degenerate exponential convergence to equilibrium for `σ < 2 λ`.

## Source correspondence

- `Energy-RM.tex`, Section 3 (`\label{sec:FP}`, lines 411–437):
  - Eq. `(3.8)`–`(3.10)`: `WealthFP1D`,
    `WealthFP1D.hasDerivAt_cdfPos`, `WealthFP1D.hasDerivAt_cramerDistPos`,
    `WealthFP1D.cramerDistPos_exp_decay`, `wealthEquilibriumDensity`,
    `wealthEquilibriumDensity_stationary`, `wealthEquilibriumWealthFP1D`,
    `wealthLinearDecaySol`, `wealthLinearDecay_cramerDistPos_exp_decay`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2510_09123

noncomputable section

/-! ### 1. Wealth-distribution Fokker–Planck equation on `(0, ∞)` -/

/-- A regular classical probability-density solution family `f(t, x)` on `(0, ∞)` to the wealth
distribution Fokker–Planck equation `∂_t f = (σ/2) ∂_{xx}(x² f) + λ ∂_x((x - 1) f)` with
`σ > 0` and `λ > 0`. -/
structure WealthFP1D (σ lam : ℝ) where
  /-- Probability density `f(t, x)` on `(0, ∞)`. -/
  f : ℝ → ℝ → ℝ
  /-- Time derivative `∂_t f(t, x)`. -/
  ft : ℝ → ℝ → ℝ
  /-- First spatial derivative `∂_x f(t, x)`. -/
  fx : ℝ → ℝ → ℝ
  /-- Second spatial derivative `∂_{xx} f(t, x)`. -/
  fxx : ℝ → ℝ → ℝ
  /-- Left time extension margin so `[0, ∞) ⊂ (-tNeg, ∞)`. -/
  tNeg : ℝ
  htNeg : 0 < tNeg
  hσ : 0 < σ
  hlam : 0 < lam
  nonneg : ∀ t, -tNeg < t → ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f t x
  integrable : ∀ t, -tNeg < t → IntegrableOn (f t) (Ioi 0)
  mass_one : ∀ t, -tNeg < t → ∫ x in Ioi (0 : ℝ), f t x = 1
  hasDerivAt_t : ∀ t, -tNeg < t → ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ f s x) (ft t x) t
  hasDerivAt_x : ∀ t, -tNeg < t → ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (f t) (fx t x) x
  hasDerivAt_xx : ∀ t, -tNeg < t → ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fx t) (fxx t x) x
  continuous_fx : ∀ t, -tNeg < t → ContinuousOn (fx t) (Ioi 0)
  continuous_fxx : ∀ t, -tNeg < t → ContinuousOn (fxx t) (Ioi 0)
  integrable_ft : ∀ t, -tNeg < t → IntegrableOn (ft t) (Ioi 0)
  integrable_mul_x : ∀ t, -tNeg < t → IntegrableOn (fun x ↦ x * f t x) (Ioi 0)
  integrable_sq_mul_fx : ∀ t, -tNeg < t → IntegrableOn (fun x ↦ x ^ 2 * fx t x) (Ioi 0)
  integrable_sq_mul_f_sq : ∀ t, -tNeg < t → IntegrableOn (fun x ↦ x ^ 2 * (f t x) ^ 2) (Ioi 0)
  pde : ∀ t, -tNeg < t → ∀ x ∈ Ioi (0 : ℝ),
    ft t x = (σ / 2) * (2 * f t x + 4 * x * fx t x + x ^ 2 * fxx t x) +
      lam * (f t x + (x - 1) * fx t x)
  loc_dom_ft : ∀ t₀, -tNeg < t₀ → ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (f t) (volume.restrict (Ioi 0))) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (ft t) (volume.restrict (Ioi 0))) ∧
    (∀ᵐ x ∂volume.restrict (Ioi 0), ∀ t ∈ Metric.ball t₀ ε, ‖ft t x‖ ≤ bound x) ∧
    (∀ᵐ x ∂volume.restrict (Ioi 0), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ f s x) (ft t x) t)
  loc_dom_flux : ∀ t₀ ≥ 0, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
    ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ t ∈ Metric.ball t₀ ε,
      ‖(σ / 2) * (2 * x * f t x + x ^ 2 * fx t x) + lam * (x - 1) * f t x‖ ≤ bound x
  tendsto_flux_zero : ∀ t, -tNeg < t →
    Tendsto (fun x ↦ (σ / 2) * (2 * x * f t x + x ^ 2 * fx t x) + lam * (x - 1) * f t x)
      (𝓝[>] 0) (𝓝 0)
  tendsto_sq_mul_f_zero : ∀ t, -tNeg < t →
    Tendsto (fun x ↦ x ^ 2 * f t x) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x ↦ x ^ 2 * f t x) atTop (𝓝 0)

namespace WealthFP1D

/-- Cumulative distribution function on `(0, ∞)` for a solution `sol : WealthFP1D σ lam`. -/
def cdfPos {σ lam : ℝ} (sol : WealthFP1D σ lam) (t x : ℝ) : ℝ :=
  ∫ y in Ioc (0 : ℝ) x, sol.f t y

private def extPos (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then f x else 0

private lemma extPos_eq_indicator (f : ℝ → ℝ) : extPos f = (Ioi (0 : ℝ)).indicator f := by
  ext x; simp [extPos, Set.indicator_apply, mem_Ioi]

private lemma extPos_nonneg {σ lam : ℝ} (sol : WealthFP1D σ lam) {t : ℝ} (ht : -sol.tNeg < t)
    (x : ℝ) : 0 ≤ extPos (sol.f t) x := by
  dsimp only [extPos]; split_ifs with h
  · exact sol.nonneg t ht x h
  · exact le_rfl

private lemma extPos_integrable {σ lam : ℝ} (sol : WealthFP1D σ lam) {t : ℝ} (ht : -sol.tNeg < t) :
    Integrable (extPos (sol.f t)) := by
  rw [extPos_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Ioi).mpr (sol.integrable t ht)

private lemma extPos_mass_one {σ lam : ℝ} (sol : WealthFP1D σ lam) {t : ℝ} (ht : -sol.tNeg < t) :
    ∫ x, extPos (sol.f t) x = 1 := by
  rw [extPos_eq_indicator, integral_indicator measurableSet_Ioi, sol.mass_one t ht]

private lemma extPos_integrable_mul_x {σ lam : ℝ} (sol : WealthFP1D σ lam) {t : ℝ}
    (ht : -sol.tNeg < t) : Integrable (fun x ↦ x * extPos (sol.f t) x) := by
  have heq : (fun x ↦ x * extPos (sol.f t) x) =
      (Ioi (0 : ℝ)).indicator (fun x ↦ x * sol.f t x) := by
    ext x; dsimp only [extPos]; simp [Set.indicator_apply, mem_Ioi]
  rw [heq]
  exact (integrable_indicator_iff measurableSet_Ioi).mpr (sol.integrable_mul_x t ht)

private lemma densityCDF_extPos_eq_cdfPos {σ lam : ℝ} (sol : WealthFP1D σ lam) (t : ℝ)
    {x : ℝ} (_hx : x ∈ Ioi (0 : ℝ)) :
    densityCDF (extPos (sol.f t)) x = sol.cdfPos t x := by
  rw [densityCDF_def, extPos_eq_indicator, setIntegral_indicator measurableSet_Ioi]
  have hinter : Iic x ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) x := by
    ext y; simp [mem_Iic, mem_Ioi, mem_Ioc, and_comm]
  rw [hinter, cdfPos]

private lemma cdfPos_nonneg {σ lam : ℝ} (sol : WealthFP1D σ lam) {t : ℝ} (ht : -sol.tNeg < t)
    (x : ℝ) : 0 ≤ sol.cdfPos t x := by
  refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ sol.nonneg t ht y hy.1

private lemma cdfPos_le_one {σ lam : ℝ} (sol : WealthFP1D σ lam) {t : ℝ} (ht : -sol.tNeg < t)
    (x : ℝ) : sol.cdfPos t x ≤ 1 := by
  rw [cdfPos, ← sol.mass_one t ht]
  exact setIntegral_mono_set (sol.integrable t ht)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ sol.nonneg t ht y hy)
    (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioi_self h)

private lemma abs_cdfPos_sub_le_one {σ lam : ℝ} (sol₁ sol₂ : WealthFP1D σ lam) {s : ℝ}
    (hs1 : -sol₁.tNeg < s) (hs2 : -sol₂.tNeg < s) (x : ℝ) :
    |sol₁.cdfPos s x - sol₂.cdfPos s x| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [sol₁.cdfPos_nonneg hs1 x, sol₂.cdfPos_le_one hs2 x],
    by linarith [sol₂.cdfPos_nonneg hs2 x, sol₁.cdfPos_le_one hs1 x]⟩

private lemma continuousOn_f_of_gt {σ lam : ℝ} (sol : WealthFP1D σ lam) {t : ℝ}
    (ht : -sol.tNeg < t) : ContinuousOn (sol.f t) (Ioi 0) := fun x hx ↦
  (sol.hasDerivAt_x t ht x hx).continuousAt.continuousWithinAt

private theorem hasDerivAt_cdfPos_x_of_gt {σ lam : ℝ} (sol : WealthFP1D σ lam) {t : ℝ}
    (ht : -sol.tNeg < t) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivAt (sol.cdfPos t) (sol.f t x) x := by
  have hc := sol.continuousOn_f_of_gt ht
  have hx0 : 0 < x := hx
  have ha : 0 < x / 2 := half_pos hx0
  have h1 : HasDerivAt (fun z ↦ ∫ y in (x / 2)..z, sol.f t y) (sol.f t x) x := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hc.continuousAt (Ioi_mem_nhds hx0))
    · exact ((sol.integrable t ht).mono_set (by
        intro y hy; rw [Set.uIcc_of_le (by linarith : x / 2 ≤ x)] at hy
        exact lt_of_lt_of_le ha hy.1)).intervalIntegrable
    · exact hc.stronglyMeasurableAtFilter isOpen_Ioi x hx
  have hrew : sol.cdfPos t =ᶠ[𝓝 x]
      fun z ↦ (∫ y in Ioc (0 : ℝ) (x / 2), sol.f t y) + ∫ y in (x / 2)..z, sol.f t y := by
    filter_upwards [Ioi_mem_nhds (by linarith : x / 2 < x)] with z (hz : x / 2 < z)
    have hsplit : Ioc (0 : ℝ) (x / 2) ∪ Ioc (x / 2) z = Ioc (0 : ℝ) z := by
      ext y; simp only [mem_union, mem_Ioc]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hz.le⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨ha.trans h1, h2⟩),
        fun ⟨h1, h2⟩ ↦ le_or_gt y (x / 2) |>.imp (fun h' ↦ ⟨h1, h'⟩) (fun h' ↦ ⟨h', h2⟩)⟩
    have hdisj : Disjoint (Ioc (0 : ℝ) (x / 2)) (Ioc (x / 2) z) := by
      rw [disjoint_left]; intro y h1 h2; exact h2.1.not_ge h1.2
    rw [cdfPos, ← hsplit, setIntegral_union hdisj measurableSet_Ioc
      ((sol.integrable t ht).mono_set Ioc_subset_Ioi_self)
      ((sol.integrable t ht).mono_set (fun y hy ↦ ha.trans hy.1)),
      intervalIntegral.integral_of_le hz.le]
  exact ((hasDerivAt_const x (∫ y in Ioc (0 : ℝ) (x / 2), sol.f t y)).add h1 |>.congr_deriv
    (by simp)).congr_of_eventuallyEq hrew

/-- Spatial derivative of `sol.cdfPos t` on `(0, ∞)` is `sol.f t`. -/
theorem hasDerivAt_cdfPos_x {σ lam : ℝ} (sol : WealthFP1D σ lam) {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivAt (sol.cdfPos t) (sol.f t x) x :=
  sol.hasDerivAt_cdfPos_x_of_gt (by linarith [sol.htNeg]) hx

private theorem hasDerivAt_cdfPos_of_gt {σ lam : ℝ} (sol : WealthFP1D σ lam) {t : ℝ}
    (ht : -sol.tNeg < t) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun s ↦ sol.cdfPos s x)
      ((σ / 2) * (2 * x * sol.f t x + x ^ 2 * sol.fx t x) + lam * (x - 1) * sol.f t x) t := by
  obtain ⟨ε, hε, bound, hb, hm, _, hbd, hder⟩ := sol.loc_dom_ft t ht
  have hd : HasDerivAt (fun s ↦ sol.cdfPos s x) (∫ y in Ioc (0 : ℝ) x, sol.ft t y) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 x))
      (F := sol.f) (F' := sol.ft) (Metric.ball_mem_nhds t hε)
      (Filter.mem_of_superset (Metric.ball_mem_nhds t hε) fun s hs ↦
        (hm s hs).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
      ((sol.integrable t ht).mono_set Ioc_subset_Ioi_self)
      ((sol.integrable_ft t ht).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
      (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hbd)
      (hb.mono_set Ioc_subset_Ioi_self)
      (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hder)).2
  have hflux : ∫ y in Ioc (0 : ℝ) x, sol.ft t y =
      (σ / 2) * (2 * x * sol.f t x + x ^ 2 * sol.fx t x) + lam * (x - 1) * sol.f t x := by
    have hderiv_J (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun z ↦ (σ / 2) * (2 * z * sol.f t z + z ^ 2 * sol.fx t z) +
            lam * (z - 1) * sol.f t z) (sol.ft t y) y := by
      rw [sol.pde t ht y hy]
      have hf' := sol.hasDerivAt_x t ht y hy
      have hfx' := sol.hasDerivAt_xx t ht y hy
      have h1 := ((hasDerivAt_id' y).const_mul 2).fun_mul hf'
      have h2 := (hasDerivAt_pow 2 y).fun_mul hfx'
      have h3 := (((hasDerivAt_id' y).sub_const 1).const_mul lam).fun_mul hf'
      refine (((h1.fun_add h2).const_mul (σ / 2)).fun_add h3).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hc_ft : ContinuousOn (sol.ft t) (Ioi 0) := by
      have heq : EqOn (sol.ft t) (fun y ↦ (σ / 2) * (2 * sol.f t y + 4 * y * sol.fx t y +
          y ^ 2 * sol.fxx t y) + lam * (sol.f t y + (y - 1) * sol.fx t y)) (Ioi 0) :=
        fun y hy ↦ sol.pde t ht y hy
      refine ContinuousOn.congr ?_ heq
      have hcf := sol.continuousOn_f_of_gt ht
      exact (continuousOn_const.mul (((continuousOn_const.mul hcf).add
        ((continuousOn_const.mul continuousOn_id).mul (sol.continuous_fx t ht))).add
          ((continuousOn_id.pow 2).mul (sol.continuous_fxx t ht)))).add
        (continuousOn_const.mul (hcf.add ((continuousOn_id.sub continuousOn_const).mul
          (sol.continuous_fx t ht))))
    have ha_tend : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ by
        simp only [mem_Ioi]; exact div_pos hx (by positivity)⟩
      simpa using (tendsto_const_nhds (x := x)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hle_n (n : ℕ) : x / ((n : ℝ) + 2) ≤ x :=
      div_le_self hx.le (by linarith)
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ y in Ioc (x / ((n : ℝ) + 2)) x, sol.ft t y)
        atTop (𝓝 (∫ y in Ioc (0 : ℝ) x, sol.ft t y)) := by
      have hi_Ioc : IntegrableOn (sol.ft t) (Ioc 0 x) :=
        (sol.integrable_ft t ht).mono_set Ioc_subset_Ioi_self
      have hrew : (fun n : ℕ ↦ ∫ y in Ioc (x / ((n : ℝ) + 2)) x, sol.ft t y) =
          fun n : ℕ ↦ ∫ y in Ioc (0 : ℝ) x,
            (Ioc (x / ((n : ℝ) + 2)) x).indicator (sol.ft t) y := by
        ext n
        have hpos : 0 ≤ x / ((n : ℝ) + 2) := div_nonneg hx.le (by positivity)
        rw [setIntegral_indicator measurableSet_Ioc,
          inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hpos)]
      rw [hrew]
      refine tendsto_integral_of_dominated_convergence (bound := fun y ↦ ‖sol.ft t y‖)
        (fun n ↦ hi_Ioc.aestronglyMeasurable.indicator measurableSet_Ioc) hi_Ioc.norm
        (fun n ↦ ae_of_all _ fun y ↦ by
          by_cases hy : y ∈ Ioc (x / ((n : ℝ) + 2)) x
          · simp only [Set.indicator_of_mem hy, le_rfl]
          · simp only [Set.indicator_of_notMem hy, norm_zero, norm_nonneg]) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ha_tend.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hy.1))] with n hn
      exact (Set.indicator_of_mem (⟨hn, hy.2⟩ : y ∈ Ioc (x / ((n : ℝ) + 2)) x)
        (sol.ft t)).symm
    have hlim_ftc : Tendsto (fun n : ℕ ↦ ∫ y in Ioc (x / ((n : ℝ) + 2)) x, sol.ft t y)
        atTop (𝓝 ((σ / 2) * (2 * x * sol.f t x + x ^ 2 * sol.fx t x) +
          lam * (x - 1) * sol.f t x)) := by
      have hftc : (fun n : ℕ ↦ ∫ y in Ioc (x / ((n : ℝ) + 2)) x, sol.ft t y) =
          fun n : ℕ ↦ ((σ / 2) * (2 * x * sol.f t x + x ^ 2 * sol.fx t x) +
              lam * (x - 1) * sol.f t x) -
            ((σ / 2) * (2 * (x / ((n : ℝ) + 2)) * sol.f t (x / ((n : ℝ) + 2)) +
              (x / ((n : ℝ) + 2)) ^ 2 * sol.fx t (x / ((n : ℝ) + 2))) +
              lam * ((x / ((n : ℝ) + 2)) - 1) * sol.f t (x / ((n : ℝ) + 2))) := by
        ext n
        rw [← intervalIntegral.integral_of_le (hle_n n)]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun z ↦ (σ / 2) * (2 * z * sol.f t z + z ^ 2 * sol.fx t z) +
            lam * (z - 1) * sol.f t z) (fun y hy ↦ ?_) ?_
        · rw [Set.uIcc_of_le (hle_n n)] at hy
          exact hderiv_J y (lt_of_lt_of_le (div_pos hx (by positivity)) hy.1)
        · exact (hc_ft.mono fun y (hy : y ∈ Icc (x / ((n : ℝ) + 2)) x) ↦
            lt_of_lt_of_le (div_pos hx (by positivity)) hy.1).intervalIntegrable_of_Icc (hle_n n)
      rw [hftc]
      simpa using tendsto_const_nhds.sub ((sol.tendsto_flux_zero t ht).comp ha_tend)
    exact tendsto_nhds_unique hlim_int hlim_ftc
  rwa [hflux] at hd

/-- CDF form of the wealth-distribution Fokker–Planck equation on `(0, ∞)`:
`∂_t F(t, x) = (σ/2)(2 x f + x² ∂_x f) + λ(x - 1) f`. -/
theorem hasDerivAt_cdfPos {σ lam : ℝ} (sol : WealthFP1D σ lam) {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun s ↦ sol.cdfPos s x)
      ((σ / 2) * (2 * x * sol.f t x + x ^ 2 * sol.fx t x) + lam * (x - 1) * sol.f t x) t :=
  sol.hasDerivAt_cdfPos_of_gt (by linarith [sol.htNeg]) hx

private lemma integrableOn_cdfPos_sub_sq {σ lam : ℝ} (sol₁ sol₂ : WealthFP1D σ lam) {t : ℝ}
    (ht1 : -sol₁.tNeg < t) (ht2 : -sol₂.tNeg < t) :
    IntegrableOn (fun x ↦ (sol₁.cdfPos t x - sol₂.cdfPos t x) ^ 2) (Ioi 0) := by
  have hfull := integrable_cramerDistDensity1D (sol₁.extPos_nonneg ht1) (sol₂.extPos_nonneg ht2)
    (sol₁.extPos_integrable ht1) (sol₂.extPos_integrable ht2) (sol₁.extPos_mass_one ht1)
    (sol₂.extPos_mass_one ht2) (sol₁.extPos_integrable_mul_x ht1)
    (sol₂.extPos_integrable_mul_x ht2)
  refine hfull.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [sol₁.densityCDF_extPos_eq_cdfPos t hx, sol₂.densityCDF_extPos_eq_cdfPos t hx]

/-- Cramér dissipation identity for the wealth-distribution Fokker–Planck equation on `(0, ∞)`:
`d/dt ∫_0^∞ (F - G)² = -σ ∫_0^∞ x² (f - g)² - λ ∫_0^∞ (F - G)²`. -/
theorem hasDerivAt_cramerDistPos {σ lam : ℝ} (sol₁ sol₂ : WealthFP1D σ lam) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ ∫ x in Ioi (0 : ℝ), (sol₁.cdfPos s x - sol₂.cdfPos s x) ^ 2)
      (-σ * (∫ x in Ioi (0 : ℝ), x ^ 2 * (sol₁.f t x - sol₂.f t x) ^ 2) -
        lam * (∫ x in Ioi (0 : ℝ), (sol₁.cdfPos t x - sol₂.cdfPos t x) ^ 2)) t := by
  have ht1 : -sol₁.tNeg < t := by linarith [sol₁.htNeg]
  have ht2 : -sol₂.tNeg < t := by linarith [sol₂.htNeg]
  have h_cramer : IntegrableOn (fun x ↦ (sol₁.cdfPos t x - sol₂.cdfPos t x) ^ 2) (Ioi 0) :=
    integrableOn_cdfPos_sub_sq sol₁ sol₂ ht1 ht2
  obtain ⟨ε₁, hε₁, b₁, hb₁, hbd₁⟩ := sol₁.loc_dom_flux t ht
  obtain ⟨ε₂, hε₂, b₂, hb₂, hbd₂⟩ := sol₂.loc_dom_flux t ht
  set ε := min ε₁ (min ε₂ (min sol₁.tNeg sol₂.tNeg / 2))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (half_pos (lt_min sol₁.htNeg sol₂.htNeg)))
  have hs_gt1 : ∀ s ∈ Metric.ball t ε, -sol₁.tNeg < s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hle : ε ≤ sol₁.tNeg / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two))
    linarith
  have hs_gt2 : ∀ s ∈ Metric.ball t ε, -sol₂.tNeg < s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hle : ε ≤ sol₂.tNeg / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two))
    linarith
  have hcont_cdf (sol : WealthFP1D σ lam) {s : ℝ} (hs : -sol.tNeg < s) :
      ContinuousOn (sol.cdfPos s) (Ioi 0) := fun x hx ↦
    (sol.hasDerivAt_cdfPos_x_of_gt hs hx).continuousAt.continuousWithinAt
  have hm : ∀ s ∈ Metric.ball t ε, AEStronglyMeasurable
      (fun x ↦ sol₁.cdfPos s x - sol₂.cdfPos s x) (volume.restrict (Ioi 0)) := fun s hs ↦
    ((hcont_cdf sol₁ (hs_gt1 s hs)).sub
      (hcont_cdf sol₂ (hs_gt2 s hs))).aestronglyMeasurable measurableSet_Ioi
  have hc1 := sol₁.continuousOn_f_of_gt ht1
  have hc2 := sol₂.continuousOn_f_of_gt ht2
  have hcdf1 := hcont_cdf sol₁ ht1
  have hcdf2 := hcont_cdf sol₂ ht2
  have hJ_cont (sol : WealthFP1D σ lam) {s : ℝ} (hs : -sol.tNeg < s) :
      ContinuousOn (fun x ↦ (σ / 2) * (2 * x * sol.f s x + x ^ 2 * sol.fx s x) +
        lam * (x - 1) * sol.f s x) (Ioi 0) := by
    have hcf := sol.continuousOn_f_of_gt hs
    exact (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id |>.mul hcf).add
      ((continuousOn_id.pow 2).mul (sol.continuous_fx s hs)))).add
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul hcf)
  have hm' : AEStronglyMeasurable (fun x ↦
      2 * (sol₁.cdfPos t x - sol₂.cdfPos t x) *
        (((σ / 2) * (2 * x * sol₁.f t x + x ^ 2 * sol₁.fx t x) +
            lam * (x - 1) * sol₁.f t x) -
          ((σ / 2) * (2 * x * sol₂.f t x + x ^ 2 * sol₂.fx t x) +
            lam * (x - 1) * sol₂.f t x))) (volume.restrict (Ioi 0)) :=
    ((hcdf1.sub hcdf2).const_mul 2 |>.mul
      ((hJ_cont sol₁ ht1).sub (hJ_cont sol₂ ht2))).aestronglyMeasurable measurableSet_Ioi
  have hbd : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball t ε,
      ‖2 * (sol₁.cdfPos s x - sol₂.cdfPos s x) *
        (((σ / 2) * (2 * x * sol₁.f s x + x ^ 2 * sol₁.fx s x) +
            lam * (x - 1) * sol₁.f s x) -
          ((σ / 2) * (2 * x * sol₂.f s x + x ^ 2 * sol₂.fx s x) +
            lam * (x - 1) * sol₂.f s x))‖ ≤ 2 * (b₁ x + b₂ x) := by
    filter_upwards [hbd₁, hbd₂] with x hx1 hx2 s hs
    have hs1 : s ∈ Metric.ball t ε₁ := Metric.ball_subset_ball (min_le_left _ _) hs
    have hs2 : s ∈ Metric.ball t ε₂ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hs
    have hdiff := abs_cdfPos_sub_le_one sol₁ sol₂ (hs_gt1 s hs) (hs_gt2 s hs) x
    have hflux : ‖((σ / 2) * (2 * x * sol₁.f s x + x ^ 2 * sol₁.fx s x) +
          lam * (x - 1) * sol₁.f s x) -
        ((σ / 2) * (2 * x * sol₂.f s x + x ^ 2 * sol₂.fx s x) +
          lam * (x - 1) * sol₂.f s x)‖ ≤ b₁ x + b₂ x :=
      (norm_sub_le _ _).trans (add_le_add (hx1 s hs1) (hx2 s hs2))
    rw [norm_mul, norm_mul, Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hdiff zero_le_two) hflux (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hder : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball t ε,
      HasDerivAt (fun r ↦ sol₁.cdfPos r x - sol₂.cdfPos r x)
        (((σ / 2) * (2 * x * sol₁.f s x + x ^ 2 * sol₁.fx s x) +
            lam * (x - 1) * sol₁.f s x) -
          ((σ / 2) * (2 * x * sol₂.f s x + x ^ 2 * sol₂.fx s x) +
            lam * (x - 1) * sol₂.f s x)) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    exact (sol₁.hasDerivAt_cdfPos_of_gt (hs_gt1 s hs) hx).sub
      (sol₂.hasDerivAt_cdfPos_of_gt (hs_gt2 s hs) hx)
  have hd := hasDerivAt_setIntegral_sq_of_dominated measurableSet_Ioi hε
    (hb₁.add hb₂ |>.const_mul 2) hm h_cramer hm' hbd hder
  have h_int_cdf_x2fx : IntegrableOn (fun x ↦ (sol₁.cdfPos t x - sol₂.cdfPos t x) *
      (2 * x * (sol₁.f t x - sol₂.f t x) + x ^ 2 * (sol₁.fx t x - sol₂.fx t x))) (Ioi 0) := by
    have hdom_int : IntegrableOn (fun x ↦ 2 * (‖x * sol₁.f t x‖ + ‖x * sol₂.f t x‖) +
        (‖x ^ 2 * sol₁.fx t x‖ + ‖x ^ 2 * sol₂.fx t x‖)) (Ioi 0) :=
      (((sol₁.integrable_mul_x t ht1).norm.add (sol₂.integrable_mul_x t ht2).norm).const_mul 2).add
        ((sol₁.integrable_sq_mul_fx t ht1).norm.add (sol₂.integrable_sq_mul_fx t ht2).norm)
    refine hdom_int.mono' (((hcdf1.sub hcdf2).mul
      ((continuousOn_const.mul continuousOn_id |>.mul (hc1.sub hc2)).add
        ((continuousOn_id.pow 2).mul ((sol₁.continuous_fx t ht1).sub
          (sol₂.continuous_fx t ht2))))).aestronglyMeasurable measurableSet_Ioi)
      (ae_of_all _ fun x ↦ ?_)
    have hdiff := abs_cdfPos_sub_le_one sol₁ sol₂ ht1 ht2 x
    rw [Real.norm_eq_abs, abs_mul,
      show 2 * x * (sol₁.f t x - sol₂.f t x) + x ^ 2 * (sol₁.fx t x - sol₂.fx t x) =
        2 * (x * sol₁.f t x - x * sol₂.f t x) + (x ^ 2 * sol₁.fx t x - x ^ 2 * sol₂.fx t x)
        by ring]
    refine (mul_le_mul hdiff ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using abs_sub (x * sol₁.f t x) (x * sol₂.f t x))
        zero_le_two
    · simpa only [Real.norm_eq_abs] using abs_sub (x ^ 2 * sol₁.fx t x) (x ^ 2 * sol₂.fx t x)
  have h_int_x2f2 : IntegrableOn (fun x ↦ x ^ 2 * (sol₁.f t x - sol₂.f t x) ^ 2) (Ioi 0) := by
    refine (((sol₁.integrable_sq_mul_f_sq t ht1).add
      (sol₂.integrable_sq_mul_f_sq t ht2)).const_mul 2).mono'
      (((continuousOn_id.pow 2).mul ((hc1.sub hc2).pow 2)).aestronglyMeasurable measurableSet_Ioi)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg _))]
    have hsq : (sol₁.f t x - sol₂.f t x) ^ 2 ≤ 2 * (sol₁.f t x ^ 2 + sol₂.f t x ^ 2) := by
      nlinarith [sq_nonneg (sol₁.f t x + sol₂.f t x)]
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg x)).trans_eq
      (by dsimp only [Pi.add_apply]; ring)
  have h_int_x1_cdf_f : IntegrableOn (fun x ↦
      (x - 1) * (sol₁.cdfPos t x - sol₂.cdfPos t x) * (sol₁.f t x - sol₂.f t x)) (Ioi 0) := by
    have hdom_int : IntegrableOn (fun x ↦ (‖x * sol₁.f t x‖ + ‖x * sol₂.f t x‖) +
        (‖sol₁.f t x‖ + ‖sol₂.f t x‖)) (Ioi 0) :=
      ((sol₁.integrable_mul_x t ht1).norm.add (sol₂.integrable_mul_x t ht2).norm).add
        ((sol₁.integrable t ht1).norm.add (sol₂.integrable t ht2).norm)
    refine hdom_int.mono' ((((continuousOn_id.sub continuousOn_const).mul
      (hcdf1.sub hcdf2)).mul (hc1.sub hc2)).aestronglyMeasurable measurableSet_Ioi)
      (ae_of_all _ fun x ↦ ?_)
    have hdiff := abs_cdfPos_sub_le_one sol₁ sol₂ ht1 ht2 x
    rw [Real.norm_eq_abs, show (x - 1) * (sol₁.cdfPos t x - sol₂.cdfPos t x) *
        (sol₁.f t x - sol₂.f t x) = (sol₁.cdfPos t x - sol₂.cdfPos t x) *
          ((x * sol₁.f t x - x * sol₂.f t x) - (sol₁.f t x - sol₂.f t x)) by ring, abs_mul]
    refine (mul_le_mul hdiff ((abs_sub _ _).trans (add_le_add ?_ ?_))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simpa only [Real.norm_eq_abs] using abs_sub (x * sol₁.f t x) (x * sol₂.f t x)
    · simpa only [Real.norm_eq_abs] using abs_sub (sol₁.f t x) (sol₂.f t x)
  have h_ibp1 :
      ∫ x in Ioi (0 : ℝ), (sol₁.cdfPos t x - sol₂.cdfPos t x) *
          (2 * x * (sol₁.f t x - sol₂.f t x) + x ^ 2 * (sol₁.fx t x - sol₂.fx t x)) =
        -∫ x in Ioi (0 : ℝ), x ^ 2 * (sol₁.f t x - sol₂.f t x) ^ 2 := by
    have hderiv_phi (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun y ↦ y ^ 2 * (sol₁.f t y - sol₂.f t y))
          (2 * x * (sol₁.f t x - sol₂.f t x) + x ^ 2 * (sol₁.fx t x - sol₂.fx t x)) x :=
      ((hasDerivAt_pow 2 x).fun_mul ((sol₁.hasDerivAt_x t ht1 x hx).fun_sub
        (sol₂.hasDerivAt_x t ht2 x hx))).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
    have h_ten (F : Filter ℝ) (h1 : Tendsto (fun x ↦ x ^ 2 * sol₁.f t x) F (𝓝 0))
        (h2 : Tendsto (fun x ↦ x ^ 2 * sol₂.f t x) F (𝓝 0)) :
        Tendsto (fun x ↦ (x ^ 2 * (sol₁.f t x - sol₂.f t x)) *
          (sol₁.cdfPos t x - sol₂.cdfPos t x)) F (𝓝 0) := by
      have hlim : Tendsto (fun x ↦ |x ^ 2 * sol₁.f t x| + |x ^ 2 * sol₂.f t x|) F (𝓝 0) := by
        simpa using h1.abs.add h2.abs
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun x ↦ ?_) hlim)
      have hdiff := abs_cdfPos_sub_le_one sol₁ sol₂ ht1 ht2 x
      rw [Real.norm_eq_abs, abs_mul,
        show x ^ 2 * (sol₁.f t x - sol₂.f t x) = x ^ 2 * sol₁.f t x - x ^ 2 * sol₂.f t x by ring]
      exact (mul_le_mul (abs_sub _ _) hdiff (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    rw [show (fun x ↦ (sol₁.cdfPos t x - sol₂.cdfPos t x) *
          (2 * x * (sol₁.f t x - sol₂.f t x) + x ^ 2 * (sol₁.fx t x - sol₂.fx t x))) =
        fun x ↦ (2 * x * (sol₁.f t x - sol₂.f t x) + x ^ 2 * (sol₁.fx t x - sol₂.fx t x)) *
          (sol₁.cdfPos t x - sol₂.cdfPos t x) by ext x; ring,
      show (fun x ↦ x ^ 2 * (sol₁.f t x - sol₂.f t x) ^ 2) =
        fun x ↦ (x ^ 2 * (sol₁.f t x - sol₂.f t x)) * (sol₁.f t x - sol₂.f t x) by ext x; ring]
    exact setIntegral_Ioi_deriv_mul_eq_neg hderiv_phi
      (fun x hx ↦ (sol₁.hasDerivAt_cdfPos_x_of_gt ht1 hx).fun_sub
        (sol₂.hasDerivAt_cdfPos_x_of_gt ht2 hx))
      ((continuousOn_const.mul continuousOn_id |>.mul (hc1.sub hc2)).add
        ((continuousOn_id.pow 2).mul ((sol₁.continuous_fx t ht1).sub
          (sol₂.continuous_fx t ht2))))
      (hc1.sub hc2) ((continuousOn_id.pow 2).mul (hc1.sub hc2)) (hcdf1.sub hcdf2)
      (h_int_cdf_x2fx.congr_fun (fun x _ ↦ by dsimp only; ring) measurableSet_Ioi)
      (h_int_x2f2.congr_fun (fun x _ ↦ by dsimp only; ring) measurableSet_Ioi)
      (h_ten (𝓝[>] 0) (sol₁.tendsto_sq_mul_f_zero t ht1).1 (sol₂.tendsto_sq_mul_f_zero t ht2).1)
      (h_ten atTop (sol₁.tendsto_sq_mul_f_zero t ht1).2 (sol₂.tendsto_sq_mul_f_zero t ht2).2)
  have h_ibp2 :
      2 * ∫ x in Ioi (0 : ℝ), (x - 1) * (sol₁.cdfPos t x - sol₂.cdfPos t x) *
          (sol₁.f t x - sol₂.f t x) =
        -∫ x in Ioi (0 : ℝ), (sol₁.cdfPos t x - sol₂.cdfPos t x) ^ 2 := by
    have hderiv_sq (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun y ↦ (sol₁.cdfPos t y - sol₂.cdfPos t y) ^ 2)
          (2 * (sol₁.cdfPos t x - sol₂.cdfPos t x) * (sol₁.f t x - sol₂.f t x)) x :=
      (((sol₁.hasDerivAt_cdfPos_x_of_gt ht1 hx).fun_sub
        (sol₂.hasDerivAt_cdfPos_x_of_gt ht2 hx)).fun_pow 2).congr_deriv (by ring)
    have h_ten0 : Tendsto (fun x ↦ (sol₁.cdfPos t x - sol₂.cdfPos t x) ^ 2 * (x - 1))
        (𝓝[>] 0) (𝓝 0) := by
      have hc1_0 := tendsto_setIntegral_Ioc_sub_zero_of_integrableOn (sol₁.integrable t ht1)
      have hc2_0 := tendsto_setIntegral_Ioc_sub_zero_of_integrableOn (sol₂.integrable t ht2)
      have hlim : Tendsto (fun x : ℝ ↦ (sol₁.cdfPos t x - sol₂.cdfPos t x) ^ 2 * (x - 1))
          (𝓝[>] 0) (𝓝 ((0 - 0) ^ 2 * (0 - 1))) :=
        (((hc1_0.sub hc2_0).pow 2).mul
          (continuousWithinAt_id.tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))))
      simpa using hlim
    have h_tentop : Tendsto (fun x ↦ (sol₁.cdfPos t x - sol₂.cdfPos t x) ^ 2 * (x - 1))
        atTop (𝓝 0) := by
      have hfull := (tendsto_mul_cdf_sub_sq_zero (sol₁.extPos_nonneg ht1)
        (sol₂.extPos_nonneg ht2) (sol₁.extPos_integrable ht1) (sol₂.extPos_integrable ht2)
        (sol₁.extPos_mass_one ht1) (sol₂.extPos_mass_one ht2)
        (sol₁.extPos_integrable_mul_x ht1) (sol₂.extPos_integrable_mul_x ht2)).2
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hfull.norm))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : x ∈ Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one hx
      rw [sol₁.densityCDF_extPos_eq_cdfPos t hx0, sol₂.densityCDF_extPos_eq_cdfPos t hx0,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx)),
        abs_of_nonneg (zero_le_one.trans hx)]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h_int2 : IntegrableOn (fun x ↦ 2 * ((x - 1) * (sol₁.cdfPos t x - sol₂.cdfPos t x) *
        (sol₁.f t x - sol₂.f t x))) (Ioi (0 : ℝ)) := h_int_x1_cdf_f.const_mul 2
    have hibp := setIntegral_Ioi_deriv_mul_eq_neg hderiv_sq
      (fun x _ ↦ (hasDerivAt_id' x).sub_const 1)
      (((hcdf1.sub hcdf2).const_mul 2).mul (hc1.sub hc2)) continuousOn_const
      ((hcdf1.sub hcdf2).pow 2) (continuousOn_id.sub continuousOn_const)
      (h_int2.congr_fun (fun x _ ↦ by dsimp only; ring) measurableSet_Ioi)
      (by simpa only [mul_one] using h_cramer) h_ten0 h_tentop
    simp only [mul_one] at hibp
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi
      (fun x _ ↦ by ring : EqOn _ (fun x ↦ (2 * (sol₁.cdfPos t x - sol₂.cdfPos t x) *
        (sol₁.f t x - sol₂.f t x)) * (x - 1)) _), hibp]
  have hsplit :
      2 * (∫ x in Ioi (0 : ℝ), (sol₁.cdfPos t x - sol₂.cdfPos t x) *
          (((σ / 2) * (2 * x * sol₁.f t x + x ^ 2 * sol₁.fx t x) +
              lam * (x - 1) * sol₁.f t x) -
            ((σ / 2) * (2 * x * sol₂.f t x + x ^ 2 * sol₂.fx t x) +
              lam * (x - 1) * sol₂.f t x))) =
        -σ * (∫ x in Ioi (0 : ℝ), x ^ 2 * (sol₁.f t x - sol₂.f t x) ^ 2) -
          lam * (∫ x in Ioi (0 : ℝ), (sol₁.cdfPos t x - sol₂.cdfPos t x) ^ 2) := by
    have hrw : (fun x ↦ (sol₁.cdfPos t x - sol₂.cdfPos t x) *
          (((σ / 2) * (2 * x * sol₁.f t x + x ^ 2 * sol₁.fx t x) +
              lam * (x - 1) * sol₁.f t x) -
            ((σ / 2) * (2 * x * sol₂.f t x + x ^ 2 * sol₂.fx t x) +
              lam * (x - 1) * sol₂.f t x))) =
        fun x ↦ (σ / 2) * ((sol₁.cdfPos t x - sol₂.cdfPos t x) *
          (2 * x * (sol₁.f t x - sol₂.f t x) + x ^ 2 * (sol₁.fx t x - sol₂.fx t x))) +
          lam * ((x - 1) * (sol₁.cdfPos t x - sol₂.cdfPos t x) *
            (sol₁.f t x - sol₂.f t x)) := by ext x; ring
    have hconv : ∫ x in Ioi (0 : ℝ), (sol₁.cdfPos t x - sol₂.cdfPos t x) *
          (((σ / 2) * (2 * x * sol₁.f t x + x ^ 2 * sol₁.fx t x) +
              lam * (x - 1) * sol₁.f t x) -
            ((σ / 2) * (2 * x * sol₂.f t x + x ^ 2 * sol₂.fx t x) +
              lam * (x - 1) * sol₂.f t x)) =
        (σ / 2) * (∫ x in Ioi (0 : ℝ), (sol₁.cdfPos t x - sol₂.cdfPos t x) *
          (2 * x * (sol₁.f t x - sol₂.f t x) + x ^ 2 * (sol₁.fx t x - sol₂.fx t x))) +
          lam * (∫ x in Ioi (0 : ℝ), (x - 1) * (sol₁.cdfPos t x - sol₂.cdfPos t x) *
            (sol₁.f t x - sol₂.f t x)) := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ congrFun hrw x,
        integral_add (h_int_cdf_x2fx.const_mul (σ / 2)) (h_int_x1_cdf_f.const_mul lam),
        integral_const_mul, integral_const_mul]
    rw [hconv, mul_add,
      show 2 * ((σ / 2) * (∫ x in Ioi (0 : ℝ), (sol₁.cdfPos t x - sol₂.cdfPos t x) *
        (2 * x * (sol₁.f t x - sol₂.f t x) + x ^ 2 * (sol₁.fx t x - sol₂.fx t x)))) =
        σ * (∫ x in Ioi (0 : ℝ), (sol₁.cdfPos t x - sol₂.cdfPos t x) *
          (2 * x * (sol₁.f t x - sol₂.f t x) + x ^ 2 * (sol₁.fx t x - sol₂.fx t x))) by ring,
      show 2 * (lam * (∫ x in Ioi (0 : ℝ), (x - 1) * (sol₁.cdfPos t x - sol₂.cdfPos t x) *
        (sol₁.f t x - sol₂.f t x))) =
        lam * (2 * (∫ x in Ioi (0 : ℝ), (x - 1) * (sol₁.cdfPos t x - sol₂.cdfPos t x) *
          (sol₁.f t x - sol₂.f t x))) by ring,
      h_ibp1, h_ibp2]
    ring
  rwa [hsplit] at hd

/-- Exponential Cramér-distance decay at rate `e^{-λ t}` for the wealth-distribution
Fokker–Planck equation on `(0, ∞)`. -/
theorem cramerDistPos_exp_decay {σ lam : ℝ} (sol₁ sol₂ : WealthFP1D σ lam) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioi (0 : ℝ), (sol₁.cdfPos t x - sol₂.cdfPos t x) ^ 2 ≤
      (∫ x in Ioi (0 : ℝ), (sol₁.cdfPos 0 x - sol₂.cdfPos 0 x) ^ 2) * Real.exp (-lam * t) := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt
      (fun r ↦ ∫ x in Ioi (0 : ℝ), (sol₁.cdfPos r x - sol₂.cdfPos r x) ^ 2)
      (-σ * (∫ x in Ioi (0 : ℝ), x ^ 2 * (sol₁.f s x - sol₂.f s x) ^ 2) -
        lam * (∫ x in Ioi (0 : ℝ), (sol₁.cdfPos s x - sol₂.cdfPos s x) ^ 2)) s :=
    fun s hs ↦ hasDerivAt_cramerDistPos sol₁ sol₂ hs
  have hle : ∀ s ∈ Ici (0 : ℝ),
      -σ * (∫ x in Ioi (0 : ℝ), x ^ 2 * (sol₁.f s x - sol₂.f s x) ^ 2) -
        lam * (∫ x in Ioi (0 : ℝ), (sol₁.cdfPos s x - sol₂.cdfPos s x) ^ 2) ≤
        -lam * (∫ x in Ioi (0 : ℝ), (sol₁.cdfPos s x - sol₂.cdfPos s x) ^ 2) := by
    intro s _
    have hnn : 0 ≤ σ * ∫ x in Ioi (0 : ℝ), x ^ 2 * (sol₁.f s x - sol₂.f s x) ^ 2 :=
      mul_nonneg sol₁.hσ.le (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity)
    linarith
  simpa only [sub_zero, neg_mul] using TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hd hle ht

end WealthFP1D

/-- Inverse-Gamma stationary density for the wealth-distribution Fokker–Planck equation on
`(0, ∞)`, with Pareto parameter `μ = 1 + 2λ/σ > 1`. -/
def wealthEquilibriumDensity (σ lam w : ℝ) : ℝ :=
  TauCeti.Probability.inverseGammaPDFReal (1 + 2 * lam / σ) (2 * lam / σ) w

lemma wealthEquilibriumDensity_def (σ lam w : ℝ) :
    wealthEquilibriumDensity σ lam w =
      TauCeti.Probability.inverseGammaPDFReal (1 + 2 * lam / σ) (2 * lam / σ) w := rfl

private lemma wealthEquilibriumDensity_nonneg (σ lam x : ℝ) :
    0 ≤ wealthEquilibriumDensity σ lam x :=
  TauCeti.Probability.inverseGammaPDFReal_nonneg _ _ x

private lemma inverseGammaMeasure_eq_withDensity_ofReal (μ r : ℝ) :
    TauCeti.Probability.inverseGammaMeasure μ r = volume.withDensity
      (fun x ↦ ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal μ r x)) := by
  rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity]
  congr 1
  exact funext (TauCeti.Probability.inverseGammaPDF_eq_ofReal μ r)

private lemma integrableOn_rpow_mul_wealthEquilibrium {σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hq : q < 1 + 2 * lam / σ) :
    IntegrableOn (fun x ↦ x ^ q * wealthEquilibriumDensity σ lam x) (Ioi 0) := by
  set μ := 1 + 2 * lam / σ
  set r := 2 * lam / σ
  have hr : 0 < r := div_pos (mul_pos zero_lt_two hlam) hσ
  have hμ0 : 0 < μ := by dsimp only [μ]; linarith
  have hmom := (TauCeti.Probability.integrable_rpow_inverseGammaMeasure_iff hμ0 hr q).mpr hq
  rw [inverseGammaMeasure_eq_withDensity_ofReal μ r] at hmom
  have heq := (TauCeti.Probability.integrable_withDensity_ofReal_iff
    (TauCeti.Probability.measurable_inverseGammaPDFReal μ r).aemeasurable
    (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg μ r))).mp hmom
  refine (heq.congr (ae_of_all _ fun x ↦ ?_)).integrableOn
  dsimp only
  rw [smul_eq_mul, mul_comm, wealthEquilibriumDensity_def]

private lemma wealthEquilibrium_integrableOn {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    IntegrableOn (wealthEquilibriumDensity σ lam) (Ioi 0) :=
  (integrableOn_rpow_mul_wealthEquilibrium hσ hlam (q := 0)
    (by linarith [div_pos (mul_pos zero_lt_two hlam) hσ])).congr_fun
    (fun _ _ ↦ by dsimp only; rw [Real.rpow_zero, one_mul]) measurableSet_Ioi

private lemma wealthEquilibrium_integrableOn_id {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    IntegrableOn (fun x ↦ x * wealthEquilibriumDensity σ lam x) (Ioi 0) :=
  (integrableOn_rpow_mul_wealthEquilibrium hσ hlam (q := 1)
    (by linarith [div_pos (mul_pos zero_lt_two hlam) hσ])).congr_fun
    (fun _ _ ↦ by dsimp only; rw [Real.rpow_one]) measurableSet_Ioi

private lemma wealthEquilibrium_integrableOn_sq {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hlt : σ < 2 * lam) :
    IntegrableOn (fun x ↦ x ^ 2 * wealthEquilibriumDensity σ lam x) (Ioi 0) :=
  (integrableOn_rpow_mul_wealthEquilibrium hσ hlam (q := 2)
    (by linarith [(one_lt_div hσ).mpr hlt])).congr_fun
    (fun _ _ ↦ by dsimp only; rw [Real.rpow_two]) measurableSet_Ioi

private lemma integral_mul_wealthEquilibrium_eq_one {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    ∫ x in Ioi (0 : ℝ), x * wealthEquilibriumDensity σ lam x = 1 := by
  set μ := 1 + 2 * lam / σ; set r := 2 * lam / σ
  have hr : 0 < r := div_pos (mul_pos zero_lt_two hlam) hσ
  have hμ : 1 < μ := by dsimp only [μ]; linarith
  have hmean := TauCeti.Probability.integral_id_inverseGammaMeasure hr hμ
  rw [inverseGammaMeasure_eq_withDensity_ofReal μ r, TauCeti.Probability.integral_withDensity_ofReal
    (TauCeti.Probability.measurable_inverseGammaPDFReal μ r).aemeasurable
    (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg μ r)) (fun x : ℝ ↦ x)] at hmean
  have hcompl : ∀ x ∉ Ioi (0 : ℝ), x * wealthEquilibriumDensity σ lam x = 0 := fun x hx ↦ by
    rw [wealthEquilibriumDensity_def,
      TauCeti.Probability.inverseGammaPDFReal_of_nonpos (not_lt.mp hx) μ r, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have heq : (fun x : ℝ ↦ x * wealthEquilibriumDensity σ lam x) =
      fun x ↦ TauCeti.Probability.inverseGammaPDFReal μ r x • x := by
    ext x; rw [smul_eq_mul, mul_comm, wealthEquilibriumDensity_def]
  rw [heq, hmean, show μ - 1 = r by dsimp only [μ, r]; ring, div_self hr.ne']

private lemma rpow_mul_wealthEquilibrium_le {σ lam p : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hp : p < 2 + 2 * lam / σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ioi (0 : ℝ), x ^ p * wealthEquilibriumDensity σ lam x ≤ M := by
  set μ := 1 + 2 * lam / σ; set r := 2 * lam / σ; set α := μ + 1 - p
  have hr : 0 < r := div_pos (mul_pos zero_lt_two hlam) hσ
  have hμ0 : 0 < μ := by dsimp only [μ]; linarith
  have hα : 0 < α := by dsimp only [α, μ]; linarith
  set C := r ^ μ / Real.Gamma μ; set m : ℕ := Nat.ceil α
  refine ⟨C * r ^ (-α) * max 1 (Nat.factorial m : ℝ), by positivity, fun x (hx : 0 < x) ↦ ?_⟩
  rw [wealthEquilibriumDensity_def,
    TauCeti.Probability.inverseGammaPDFReal_of_pos hμ0 hr hx, neg_div]
  set u := r / x
  have hu : 0 < u := div_pos hr hx
  have hxp : x ^ p * x ^ (-μ - 1) = r ^ (-α) * u ^ α := by
    have h1 : x ^ p * x ^ (-μ - 1) = x ^ (-α) := by
      rw [← Real.rpow_add hx]; congr 1; dsimp only [α]; ring
    rw [h1, show u = r * x⁻¹ by rfl, Real.mul_rpow hr.le (inv_nonneg.mpr hx.le),
      Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← mul_assoc, ← Real.rpow_add hr, neg_add_cancel,
      Real.rpow_zero, one_mul]
  have hu_le : u ^ α * Real.exp (-u) ≤ max 1 (Nat.factorial m : ℝ) := by
    rcases le_or_gt u 1 with h | h
    · exact (mul_le_mul (Real.rpow_le_one hu.le h hα.le) (Real.exp_le_one_iff.mpr (by linarith))
        (Real.exp_pos _).le zero_le_one).trans (by norm_num)
    · have hpow : u ^ α ≤ u ^ m := by
        rw [← Real.rpow_natCast u m]; exact Real.rpow_le_rpow_of_exponent_le h.le (Nat.le_ceil α)
      have hexp := Real.pow_div_factorial_le_exp u hu.le m
      have hfac : u ^ m * Real.exp (-u) ≤ (Nat.factorial m : ℝ) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
        rw [div_le_iff₀ (by positivity)] at hexp; linarith
      exact ((mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans hfac).trans
        (le_max_right _ _)
  calc x ^ p * (C * x ^ (-μ - 1) * Real.exp (-u))
      = C * (x ^ p * x ^ (-μ - 1)) * Real.exp (-u) := by ring
    _ = C * r ^ (-α) * (u ^ α * Real.exp (-u)) := by rw [hxp]; ring
    _ ≤ C * r ^ (-α) * max 1 (Nat.factorial m : ℝ) :=
      mul_le_mul_of_nonneg_left hu_le (by positivity)

private lemma tendsto_rpow_mul_wealthEquilibrium {σ lam p : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hp : p < 2 + 2 * lam / σ) :
    Tendsto (fun x ↦ x ^ p * wealthEquilibriumDensity σ lam x) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun x ↦ x ^ p * wealthEquilibriumDensity σ lam x) atTop (𝓝 0) := by
  set μ := 1 + 2 * lam / σ
  set r := 2 * lam / σ
  set α := μ + 1 - p
  have hr : 0 < r := div_pos (mul_pos zero_lt_two hlam) hσ
  have hμ0 : 0 < μ := by dsimp only [μ]; linarith
  have hα : 0 < α := by dsimp only [α, μ]; linarith
  set C := r ^ μ / Real.Gamma μ
  constructor
  · set m : ℕ := Nat.ceil α
    have hu_atTop : Tendsto (fun x : ℝ ↦ r / x) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hr
    have hpow_lim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hu_atTop
    have hbd : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖x ^ p * wealthEquilibriumDensity σ lam x‖ ≤
        (C * r ^ (-α)) * ((r / x) ^ m * Real.exp (-(r / x))) := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r)] with x hx
      have h1u : 1 ≤ r / x := (one_le_div hx.1).mpr hx.2.le
      have hpow_le : (r / x) ^ α ≤ (r / x) ^ m := by
        rw [← Real.rpow_natCast (r / x) m]
        exact Real.rpow_le_rpow_of_exponent_le h1u (Nat.le_ceil α)
      have hx_pow : x ^ p * x ^ (-μ - 1) = x ^ (-α) := by
        rw [← Real.rpow_add hx.1]; congr 1; dsimp only [α]; ring
      have hxu : x ^ (-α) = r ^ (-α) * (r / x) ^ α := by
        rw [show r / x = r * x⁻¹ by rfl, Real.mul_rpow hr.le (inv_nonneg.mpr hx.1.le),
          Real.inv_rpow hx.1.le, ← Real.rpow_neg hx.1.le, ← mul_assoc, ← Real.rpow_add hr,
          neg_add_cancel, Real.rpow_zero, one_mul]
      rw [wealthEquilibriumDensity_def,
        TauCeti.Probability.inverseGammaPDFReal_of_pos hμ0 hr hx.1, neg_div,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
          (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le _))
            (Real.exp_pos _).le))]
      calc x ^ p * (C * x ^ (-μ - 1) * Real.exp (-(r / x)))
          = C * (x ^ p * x ^ (-μ - 1)) * Real.exp (-(r / x)) := by ring
        _ = C * r ^ (-α) * ((r / x) ^ α * Real.exp (-(r / x))) := by
            rw [hx_pow, hxu]; ring
        _ ≤ C * r ^ (-α) * ((r / x) ^ m * Real.exp (-(r / x))) := by gcongr
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd (by simpa using hpow_lim.const_mul _))
  · have hrp : Tendsto (fun x : ℝ ↦ C * x ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα).const_mul C
    have hbd : ∀ᶠ x in atTop, ‖x ^ p * wealthEquilibriumDensity σ lam x‖ ≤ C * x ^ (-α) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx_pow : x ^ p * x ^ (-μ - 1) = x ^ (-α) := by
        rw [← Real.rpow_add hx]; congr 1; dsimp only [α]; ring
      rw [wealthEquilibriumDensity_def, TauCeti.Probability.inverseGammaPDFReal_of_pos hμ0 hr hx,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _)
          (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx.le _))
            (Real.exp_pos _).le)),
        show x ^ p * (C * x ^ (-μ - 1) * Real.exp (-r / x)) =
          C * (x ^ p * x ^ (-μ - 1)) * Real.exp (-r / x) by ring, hx_pow]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hx.le)) (by positivity)).trans_eq
        (mul_one _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hrp)

/-- Verification that `wealthEquilibriumDensity σ lam` has unit mass on `(0, ∞)` and satisfies
the stationary wealth flux balance `(σ/2)(2 x f + x² f_x) + λ(x - 1) f = 0`. -/
theorem wealthEquilibriumDensity_stationary {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    {w : ℝ} (hw : 0 < w) :
    let μ := 1 + 2 * lam / σ
    let r := 2 * lam / σ
    let f := wealthEquilibriumDensity σ lam
    let fx := fun x : ℝ ↦
      (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) * Real.exp (-r / x)
    ∫ x in Ioi (0 : ℝ), f x = 1 ∧
      HasDerivAt f (fx w) w ∧
      (σ / 2) * (2 * w * f w + w ^ 2 * fx w) + lam * (w - 1) * f w = 0 := by
  intro μ r f fx
  have hr : 0 < r := div_pos (mul_pos zero_lt_two hlam) hσ
  have hμ0 : 0 < μ := by dsimp only [μ]; linarith
  have hmass : ∫ x in Ioi (0 : ℝ), f x = 1 := by
    have _ := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hμ0 hr
    have h1 : ∫ x, f x = 1 := by
      have hdens := TauCeti.Probability.integral_withDensity_ofReal (μ := volume)
        (TauCeti.Probability.measurable_inverseGammaPDFReal μ r).aemeasurable
        (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg μ r)) (fun _ ↦ (1 : ℝ))
      rw [← inverseGammaMeasure_eq_withDensity_ofReal μ r] at hdens
      simpa [f, wealthEquilibriumDensity_def] using hdens.symm
    have hcompl : ∀ x ∉ Ioi (0 : ℝ), f x = 0 := fun x hx ↦
      TauCeti.Probability.inverseGammaPDFReal_of_nonpos (not_lt.mp hx) μ r
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, h1]
  have hev : f =ᶠ[𝓝 w] fun x : ℝ ↦
      (r ^ μ / Real.Gamma μ) * x ^ (-μ - 1) * Real.exp (-r / x) := by
    filter_upwards [Ioi_mem_nhds hw] with x (hx : 0 < x)
    exact TauCeti.Probability.inverseGammaPDFReal_of_pos hμ0 hr hx
  have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (-μ - 1)) ((-μ - 1) * w ^ (-μ - 2)) w := by
    refine (Real.hasDerivAt_rpow_const (p := -μ - 1) (Or.inl hw.ne')).congr_deriv ?_
    rw [show -μ - 1 - 1 = -μ - 2 by ring]
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-r / x))
      ((r * w ^ (-2 : ℝ)) * Real.exp (-r / w)) w := by
    have harg : HasDerivAt (fun x : ℝ ↦ -r / x) (r * w ^ (-2 : ℝ)) w := by
      rw [show (fun x : ℝ ↦ -r / x) = fun x ↦ -r * x⁻¹ by ext x; ring]
      refine ((hasDerivAt_inv hw.ne').const_mul (-r)).congr_deriv ?_
      rw [show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg hw.le, Real.rpow_two]; ring
    exact harg.exp.congr_deriv (by ring)
  have hd_f : HasDerivAt f (fx w) w := by
    refine (((hd_pow.const_mul (r ^ μ / Real.Gamma μ)).mul hd_exp).congr_of_eventuallyEq
      hev).congr_deriv ?_
    have hw_pow : w ^ (-μ - 1) * w ^ (-2 : ℝ) = w ^ (-μ - 3) := by
      rw [← Real.rpow_add hw]; congr 1; ring
    dsimp only [fx]
    rw [show (r ^ μ / Real.Gamma μ * ((-μ - 1) * w ^ (-μ - 2))) * Real.exp (-r / w) +
        (r ^ μ / Real.Gamma μ * w ^ (-μ - 1)) * (r * w ^ (-2 : ℝ) * Real.exp (-r / w)) =
      (r ^ μ / Real.Gamma μ) * (-(μ + 1) * w ^ (-μ - 2) +
        r * (w ^ (-μ - 1) * w ^ (-2 : ℝ))) * Real.exp (-r / w) by ring, hw_pow]
  have hflux : (σ / 2) * (2 * w * f w + w ^ 2 * fx w) + lam * (w - 1) * f w = 0 := by
    have hw1 : w * w ^ (-μ - 1) = w ^ (-μ) := by
      nth_rw 1 [← Real.rpow_one w]; rw [← Real.rpow_add hw]; congr 1; ring
    have hw2 : w ^ 2 * w ^ (-μ - 2) = w ^ (-μ) := by
      rw [← Real.rpow_natCast w 2, ← Real.rpow_add hw]; congr 1; ring
    have hw3 : w ^ 2 * w ^ (-μ - 3) = w ^ (-μ - 1) := by
      rw [← Real.rpow_natCast w 2, ← Real.rpow_add hw]; congr 1; ring
    dsimp only [f, wealthEquilibriumDensity]
    rw [TauCeti.Probability.inverseGammaPDFReal_of_pos hμ0 hr hw]
    dsimp only [fx]
    rw [show (σ / 2) * (2 * w * ((r ^ μ / Real.Gamma μ) * w ^ (-μ - 1) * Real.exp (-r / w)) +
          w ^ 2 * ((r ^ μ / Real.Gamma μ) * (-(μ + 1) * w ^ (-μ - 2) + r * w ^ (-μ - 3)) *
            Real.exp (-r / w))) +
        lam * (w - 1) * ((r ^ μ / Real.Gamma μ) * w ^ (-μ - 1) * Real.exp (-r / w)) =
      (r ^ μ / Real.Gamma μ) * Real.exp (-r / w) *
        ((σ / 2) * (2 * (w * w ^ (-μ - 1)) - (μ + 1) * (w ^ 2 * w ^ (-μ - 2)) +
          r * (w ^ 2 * w ^ (-μ - 3))) + lam * (w * w ^ (-μ - 1)) - lam * w ^ (-μ - 1)) by ring,
      hw1, hw2, hw3,
      show (σ / 2) * (2 * w ^ (-μ) - (μ + 1) * w ^ (-μ) + r * w ^ (-μ - 1)) +
          lam * w ^ (-μ) - lam * w ^ (-μ - 1) = 0 by
        dsimp only [μ, r]; field_simp [hσ.ne']; ring, mul_zero]
  exact ⟨hmass, hd_f, hflux⟩

private lemma wealthEquilibrium_continuousOn {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    ContinuousOn (wealthEquilibriumDensity σ lam) (Ioi 0) := fun _ hx ↦
  (wealthEquilibriumDensity_stationary hσ hlam hx).2.1.continuousAt.continuousWithinAt

private lemma wealthEquilibrium_hasDerivAt_xx {σ lam : ℝ}
    {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    let μ := 1 + 2 * lam / σ
    let r := 2 * lam / σ
    HasDerivAt
      (fun y : ℝ ↦ (r ^ μ / Real.Gamma μ) * (-(μ + 1) * y ^ (-μ - 2) + r * y ^ (-μ - 3)) *
        Real.exp (-r / y))
      ((r ^ μ / Real.Gamma μ) * ((μ + 1) * (μ + 2) * x ^ (-μ - 3) -
        (2 * μ + 4) * r * x ^ (-μ - 4) + r ^ 2 * x ^ (-μ - 5)) * Real.exp (-r / x)) x := by
  intro μ r
  set C := r ^ μ / Real.Gamma μ
  have hx' : (x : ℝ) ≠ 0 := ne_of_gt hx
  have hp1 : HasDerivAt (fun y : ℝ ↦ -(μ + 1) * y ^ (-μ - 2))
      ((μ + 1) * (μ + 2) * x ^ (-μ - 3)) x := by
    refine ((Real.hasDerivAt_rpow_const (p := -μ - 2) (Or.inl hx')).const_mul
      (-(μ + 1))).congr_deriv ?_
    rw [show -μ - 2 - 1 = -μ - 3 by ring]; ring
  have hp2 : HasDerivAt (fun y : ℝ ↦ r * y ^ (-μ - 3))
      (-r * (μ + 3) * x ^ (-μ - 4)) x := by
    refine ((Real.hasDerivAt_rpow_const (p := -μ - 3) (Or.inl hx')).const_mul r).congr_deriv ?_
    rw [show -μ - 3 - 1 = -μ - 4 by ring]; ring
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-r / y))
      ((r * x ^ (-2 : ℝ)) * Real.exp (-r / x)) x := by
    have harg : HasDerivAt (fun y : ℝ ↦ -r / y) (r * x ^ (-2 : ℝ)) x := by
      rw [show (fun y : ℝ ↦ -r / y) = fun y ↦ -r * y⁻¹ by ext y; ring]
      refine ((hasDerivAt_inv hx').const_mul (-r)).congr_deriv ?_
      rw [show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg hx.le, Real.rpow_two]; ring
    exact harg.exp.congr_deriv (by ring)
  refine (((hp1.fun_add hp2).const_mul C).fun_mul hd_exp).congr_deriv ?_
  have hw1 : x ^ (-μ - 2) * x ^ (-2 : ℝ) = x ^ (-μ - 4) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hw2 : x ^ (-μ - 3) * x ^ (-2 : ℝ) = x ^ (-μ - 5) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [show C * ((μ + 1) * (μ + 2) * x ^ (-μ - 3) + -r * (μ + 3) * x ^ (-μ - 4)) *
        Real.exp (-r / x) +
      C * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) * (r * x ^ (-2 : ℝ) * Real.exp (-r / x)) =
    C * ((μ + 1) * (μ + 2) * x ^ (-μ - 3) - r * (μ + 3) * x ^ (-μ - 4) -
      (μ + 1) * r * (x ^ (-μ - 2) * x ^ (-2 : ℝ)) + r ^ 2 * (x ^ (-μ - 3) * x ^ (-2 : ℝ))) *
      Real.exp (-r / x) by ring, hw1, hw2]; ring

private lemma wealthEquilibrium_continuousOn_fx (σ lam : ℝ) :
    let μ := 1 + 2 * lam / σ
    let r := 2 * lam / σ
    ContinuousOn (fun x : ℝ ↦ (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) +
      r * x ^ (-μ - 3)) * Real.exp (-r / x)) (Ioi 0) := fun x (hx : 0 < x) ↦ by
  refine ContinuousAt.continuousWithinAt ?_
  have hne : x ≠ 0 := hx.ne'
  refine ContinuousAt.mul ?_
    (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hne))
  exact continuousAt_const.mul ((continuousAt_const.mul
    (Real.continuousAt_rpow_const x _ (Or.inl hne))).add
    (continuousAt_const.mul (Real.continuousAt_rpow_const x _ (Or.inl hne))))

private lemma wealthEquilibrium_continuousOn_fxx (σ lam : ℝ) :
    let μ := 1 + 2 * lam / σ
    let r := 2 * lam / σ
    ContinuousOn (fun x : ℝ ↦ (r ^ μ / Real.Gamma μ) * ((μ + 1) * (μ + 2) * x ^ (-μ - 3) -
      (2 * μ + 4) * r * x ^ (-μ - 4) + r ^ 2 * x ^ (-μ - 5)) * Real.exp (-r / x)) (Ioi 0) :=
  fun x (hx : 0 < x) ↦ by
  refine ContinuousAt.continuousWithinAt ?_
  have hne : x ≠ 0 := hx.ne'
  refine ContinuousAt.mul ?_
    (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hne))
  exact continuousAt_const.mul (((continuousAt_const.mul
    (Real.continuousAt_rpow_const x _ (Or.inl hne))).sub
    (continuousAt_const.mul (Real.continuousAt_rpow_const x _ (Or.inl hne)))).add
    (continuousAt_const.mul (Real.continuousAt_rpow_const x _ (Or.inl hne))))

private lemma wealthEquilibrium_pde {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    let μ := 1 + 2 * lam / σ
    let r := 2 * lam / σ
    let f := wealthEquilibriumDensity σ lam x
    let fx := (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) *
      Real.exp (-r / x)
    let fxx := (r ^ μ / Real.Gamma μ) * ((μ + 1) * (μ + 2) * x ^ (-μ - 3) -
      (2 * μ + 4) * r * x ^ (-μ - 4) + r ^ 2 * x ^ (-μ - 5)) * Real.exp (-r / x)
    (σ / 2) * (2 * f + 4 * x * fx + x ^ 2 * fxx) + lam * (f + (x - 1) * fx) = 0 := by
  intro μ r f fx fxx
  let fxFun := fun y : ℝ ↦
    (r ^ μ / Real.Gamma μ) * (-(μ + 1) * y ^ (-μ - 2) + r * y ^ (-μ - 3)) * Real.exp (-r / y)
  let J := fun y : ℝ ↦ (σ / 2) * (2 * y * wealthEquilibriumDensity σ lam y + y ^ 2 * fxFun y) +
    lam * (y - 1) * wealthEquilibriumDensity σ lam y
  have hJ0 : J =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (wealthEquilibriumDensity_stationary hσ hlam hy).2.2
  have hd0 : HasDerivAt J 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hJ0
  have hf' := (wealthEquilibriumDensity_stationary hσ hlam hx).2.1
  have hfx' : HasDerivAt fxFun fxx x := wealthEquilibrium_hasDerivAt_xx hx
  have hdJ : HasDerivAt J
      ((σ / 2) * (2 * f + 4 * x * fx + x ^ 2 * fxx) + lam * (f + (x - 1) * fx)) x := by
    have h1 := ((hasDerivAt_id' x).const_mul 2).fun_mul hf'
    have h2 := (hasDerivAt_pow 2 x).fun_mul hfx'
    have h3 := (((hasDerivAt_id' x).sub_const 1).const_mul lam).fun_mul hf'
    refine (((h1.fun_add h2).const_mul (σ / 2)).fun_add h3).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  exact (hd0.unique hdJ).symm

private lemma wealthEquilibrium_sq_mul_fx_eq {σ lam x : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hx : x ∈ Ioi (0 : ℝ)) :
    let μ := 1 + 2 * lam / σ
    let r := 2 * lam / σ
    x ^ 2 * ((r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) *
      Real.exp (-r / x)) =
      -(2 * (x * wealthEquilibriumDensity σ lam x) +
        (2 * lam / σ) * (x * wealthEquilibriumDensity σ lam x -
          wealthEquilibriumDensity σ lam x)) := by
  intro μ r
  have h0 := (wealthEquilibriumDensity_stationary hσ hlam hx).2.2
  set f0 := wealthEquilibriumDensity σ lam x
  set fx0 := (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) *
    Real.exp (-r / x)
  have hs : (2 / σ) * (σ / 2) = 1 := by field_simp [hσ.ne']
  have hl : (2 / σ) * lam = 2 * lam / σ := by ring
  calc x ^ 2 * fx0
      = (2 / σ) * (σ / 2) * (2 * x * f0 + x ^ 2 * fx0) - 2 * (x * f0) := by
        rw [hs, one_mul]; ring
    _ = (2 / σ) * ((σ / 2) * (2 * x * f0 + x ^ 2 * fx0) + lam * (x - 1) * f0) -
          (2 * (x * f0) + (2 / σ) * lam * (x * f0 - f0)) := by ring
    _ = -(2 * (x * f0) + (2 * lam / σ) * (x * f0 - f0)) := by
        dsimp only [f0, fx0] at h0 ⊢
        rw [h0, mul_zero, zero_sub, hl]

private lemma wealthEquilibrium_integrable_sq_mul_fx {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    let μ := 1 + 2 * lam / σ
    let r := 2 * lam / σ
    IntegrableOn (fun x ↦ x ^ 2 * ((r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) +
      r * x ^ (-μ - 3)) * Real.exp (-r / x))) (Ioi 0) := by
  have hf_int := wealthEquilibrium_integrableOn hσ hlam
  have hxf_int := wealthEquilibrium_integrableOn_id hσ hlam
  have heq : EqOn (fun x ↦ x ^ 2 * (((2 * lam / σ) ^ (1 + 2 * lam / σ) /
        Real.Gamma (1 + 2 * lam / σ)) * (-(1 + 2 * lam / σ + 1) * x ^ (-(1 + 2 * lam / σ) - 2) +
        (2 * lam / σ) * x ^ (-(1 + 2 * lam / σ) - 3)) * Real.exp (-(2 * lam / σ) / x)))
      (fun x ↦ -(2 * (x * wealthEquilibriumDensity σ lam x) +
        (2 * lam / σ) * (x * wealthEquilibriumDensity σ lam x -
          wealthEquilibriumDensity σ lam x))) (Ioi 0) :=
    fun _ hx ↦ wealthEquilibrium_sq_mul_fx_eq hσ hlam hx
  have hint : IntegrableOn (fun x ↦ -(2 * (x * wealthEquilibriumDensity σ lam x) +
      (2 * lam / σ) * (x * wealthEquilibriumDensity σ lam x -
        wealthEquilibriumDensity σ lam x))) (Ioi 0) :=
    ((hxf_int.const_mul 2).add ((hxf_int.sub hf_int).const_mul (2 * lam / σ))).neg
  exact hint.congr_fun heq.symm measurableSet_Ioi

private lemma wealthEquilibrium_integrable_sq_mul_f_sq {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    IntegrableOn (fun x ↦ x ^ 2 * wealthEquilibriumDensity σ lam x ^ 2) (Ioi 0) := by
  have hxf_int := wealthEquilibrium_integrableOn_id hσ hlam
  obtain ⟨M, _, hM_le⟩ := rpow_mul_wealthEquilibrium_le hσ hlam (p := 1)
    (by linarith [div_pos (mul_pos zero_lt_two hlam) hσ])
  refine (hxf_int.const_mul M).mono'
    (((continuousOn_id.pow 2).mul ((wealthEquilibrium_continuousOn hσ hlam).pow
      2)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  have hle := hM_le x hx
  rw [Real.rpow_one] at hle
  have hxf_nn : 0 ≤ x * wealthEquilibriumDensity σ lam x :=
    mul_nonneg hx.le (wealthEquilibriumDensity_nonneg _ _ x)
  calc x ^ 2 * wealthEquilibriumDensity σ lam x ^ 2
      = (x * wealthEquilibriumDensity σ lam x) * (x * wealthEquilibriumDensity σ lam x) := by ring
    _ ≤ M * (x * wealthEquilibriumDensity σ lam x) := mul_le_mul_of_nonneg_right hle hxf_nn

/-- Concrete stationary `WealthFP1D σ lam` instance given by the Inverse-Gamma equilibrium
`wealthEquilibriumDensity σ lam` for any `σ > 0` and `λ > 0`. -/
def wealthEquilibriumWealthFP1D {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    WealthFP1D σ lam where
  f _ x := wealthEquilibriumDensity σ lam x
  ft _ _ := 0
  fx _ x :=
    let μ := 1 + 2 * lam / σ
    let r := 2 * lam / σ
    (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) * Real.exp (-r / x)
  fxx _ x :=
    let μ := 1 + 2 * lam / σ
    let r := 2 * lam / σ
    (r ^ μ / Real.Gamma μ) * ((μ + 1) * (μ + 2) * x ^ (-μ - 3) -
      (2 * μ + 4) * r * x ^ (-μ - 4) + r ^ 2 * x ^ (-μ - 5)) * Real.exp (-r / x)
  tNeg := 1
  htNeg := one_pos
  hσ := hσ
  hlam := hlam
  nonneg _ _ x _ := by exact wealthEquilibriumDensity_nonneg _ _ x
  integrable _ _ := by exact wealthEquilibrium_integrableOn hσ hlam
  mass_one _ _ := (wealthEquilibriumDensity_stationary hσ hlam zero_lt_one).1
  hasDerivAt_t _ _ x _ := hasDerivAt_const _ _
  hasDerivAt_x _ _ x hx := (wealthEquilibriumDensity_stationary hσ hlam hx).2.1
  hasDerivAt_xx _ _ x hx := by exact wealthEquilibrium_hasDerivAt_xx hx
  continuous_fx _ _ := by exact wealthEquilibrium_continuousOn_fx σ lam
  continuous_fxx _ _ := by exact wealthEquilibrium_continuousOn_fxx σ lam
  integrable_ft _ _ := integrableOn_zero
  integrable_mul_x _ _ := by exact wealthEquilibrium_integrableOn_id hσ hlam
  integrable_sq_mul_fx _ _ := by exact wealthEquilibrium_integrable_sq_mul_fx hσ hlam
  integrable_sq_mul_f_sq _ _ := by exact wealthEquilibrium_integrable_sq_mul_f_sq hσ hlam
  pde _ _ x hx := by exact (wealthEquilibrium_pde hσ hlam hx).symm
  loc_dom_ft _ _ := ⟨1, one_pos, fun _ ↦ 0, integrableOn_zero,
    fun _ _ ↦
      (TauCeti.Probability.measurable_inverseGammaPDFReal _ _).aestronglyMeasurable.restrict,
    fun _ _ ↦ aestronglyMeasurable_zero, ae_of_all _ fun _ _ _ ↦ by simp,
    ae_restrict_of_forall_mem measurableSet_Ioi fun x _ s _ ↦ hasDerivAt_const s _⟩
  loc_dom_flux _ _ := ⟨1, one_pos, fun _ ↦ 0, integrableOn_zero,
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx _ _ ↦ by
      rw [Real.norm_eq_abs, (wealthEquilibriumDensity_stationary hσ hlam hx).2.2, abs_zero]⟩
  tendsto_flux_zero _ _ := by
    have hev : (fun x ↦ (σ / 2) * (2 * x * wealthEquilibriumDensity σ lam x + x ^ 2 *
          ((2 * lam / σ) ^ (1 + 2 * lam / σ) / Real.Gamma (1 + 2 * lam / σ) *
            (-(1 + 2 * lam / σ + 1) * x ^ (-(1 + 2 * lam / σ) - 2) +
              2 * lam / σ * x ^ (-(1 + 2 * lam / σ) - 3)) * Real.exp (-(2 * lam / σ) / x))) +
          lam * (x - 1) * wealthEquilibriumDensity σ lam x) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (wealthEquilibriumDensity_stationary hσ hlam hx).2.2
    exact tendsto_const_nhds.congr' hev.symm
  tendsto_sq_mul_f_zero _ _ := by
    have h := tendsto_rpow_mul_wealthEquilibrium hσ hlam (p := 2)
      (by linarith [div_pos (mul_pos zero_lt_two hlam) hσ])
    refine ⟨h.1.congr' (Eventually.of_forall fun x ↦ by rw [Real.rpow_two]),
      h.2.congr' (Eventually.of_forall fun x ↦ by rw [Real.rpow_two])⟩

private lemma half_exp_neg_mul_lt_one {lam t : ℝ} (hlam : 0 < lam)
    (ht : -(1 / (2 * lam)) < t) : (1 / 2 : ℝ) * Real.exp (-lam * t) < 1 := by
  have h1 : -lam * t < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_left ht hlam
    have hsimp : lam * (-(1 / (2 * lam))) = -(1 / 2 : ℝ) := by field_simp [hlam.ne']
    linarith
  have hhalf := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
  rw [Real.exp_neg] at hhalf
  have hexp_half : Real.exp (1 / 2) < 2 := by
    have hmul : (-(1 / 2 : ℝ) + 1) * Real.exp (1 / 2) < (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
      mul_lt_mul_of_pos_right hhalf (Real.exp_pos _)
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  linarith [(Real.exp_lt_exp.mpr h1).trans hexp_half]

private lemma wealthLinearDecay_pde_aux {σ lam t x : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hx : x ∈ Ioi (0 : ℝ)) :
    let μ := 1 + 2 * lam / σ; let r := 2 * lam / σ; let f0 := wealthEquilibriumDensity σ lam x
    let fx0 := (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) *
      Real.exp (-r / x)
    let fxx0 := (r ^ μ / Real.Gamma μ) * ((μ + 1) * (μ + 2) * x ^ (-μ - 3) -
      (2 * μ + 4) * r * x ^ (-μ - 4) + r ^ 2 * x ^ (-μ - 5)) * Real.exp (-r / x)
    let c := (1 / 2 : ℝ) * Real.exp (-lam * t)
    let f := (1 + c * (x - 1)) * f0; let fx := c * f0 + (1 + c * (x - 1)) * fx0
    let fxx := Real.exp (-lam * t) * fx0 + (1 + c * (x - 1)) * fxx0
    (-(lam / 2) * Real.exp (-lam * t) * (x - 1) * f0 =
      (σ / 2) * (2 * f + 4 * x * fx + x ^ 2 * fxx) + lam * (f + (x - 1) * fx)) := by
  intro μ r f0 fx0 fxx0 c f fx fxx
  have hpde0 := wealthEquilibrium_pde hσ hlam hx
  have hflux0 := (wealthEquilibriumDensity_stationary hσ hlam hx).2.2
  dsimp only [f, fx, fxx, c]
  have hcomb : (σ / 2) * (2 * ((1 + 1 / 2 * Real.exp (-lam * t) * (x - 1)) * f0) +
        4 * x * (1 / 2 * Real.exp (-lam * t) * f0 +
          (1 + 1 / 2 * Real.exp (-lam * t) * (x - 1)) * fx0) +
        x ^ 2 * (Real.exp (-lam * t) * fx0 +
          (1 + 1 / 2 * Real.exp (-lam * t) * (x - 1)) * fxx0)) +
        lam * ((1 + 1 / 2 * Real.exp (-lam * t) * (x - 1)) * f0 +
          (x - 1) * (1 / 2 * Real.exp (-lam * t) * f0 +
            (1 + 1 / 2 * Real.exp (-lam * t) * (x - 1)) * fx0)) -
      (-(lam / 2) * Real.exp (-lam * t) * (x - 1) * f0) =
    (1 + 1 / 2 * Real.exp (-lam * t) * (x - 1)) *
      ((σ / 2) * (2 * f0 + 4 * x * fx0 + x ^ 2 * fxx0) + lam * (f0 + (x - 1) * fx0)) +
      Real.exp (-lam * t) *
        ((σ / 2) * (2 * x * f0 + x ^ 2 * fx0) + lam * (x - 1) * f0) := by ring
  dsimp only [μ, r, f0, fx0, fxx0] at hcomb hpde0 hflux0
  rw [hpde0, hflux0, mul_zero, mul_zero, add_zero] at hcomb
  linarith

private lemma wealthLinearDecay_flux_eq {σ lam t x : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hx : x ∈ Ioi (0 : ℝ)) :
    let μ := 1 + 2 * lam / σ; let r := 2 * lam / σ; let f0 := wealthEquilibriumDensity σ lam x
    let fx0 := (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) *
      Real.exp (-r / x)
    let c := (1 / 2 : ℝ) * Real.exp (-lam * t)
    (σ / 2) * (2 * x * ((1 + c * (x - 1)) * f0) + x ^ 2 * (c * f0 + (1 + c * (x - 1)) * fx0)) +
      lam * (x - 1) * ((1 + c * (x - 1)) * f0) = c * (σ / 2) * (x ^ 2 * f0) := by
  intro μ r f0 fx0 c
  have hflux0 := (wealthEquilibriumDensity_stationary hσ hlam hx).2.2
  calc (σ / 2) * (2 * x * ((1 + c * (x - 1)) * f0) +
          x ^ 2 * (c * f0 + (1 + c * (x - 1)) * fx0)) +
        lam * (x - 1) * ((1 + c * (x - 1)) * f0)
      = (1 + c * (x - 1)) *
          ((σ / 2) * (2 * x * f0 + x ^ 2 * fx0) + lam * (x - 1) * f0) +
          c * (σ / 2) * (x ^ 2 * f0) := by ring
    _ = c * (σ / 2) * (x ^ 2 * f0) := by
        dsimp only [μ, r, f0, fx0] at hflux0 ⊢; rw [hflux0, mul_zero, zero_add]

private lemma wealthLinearDecay_hasDerivAt_xx {σ lam t x : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hx : x ∈ Ioi (0 : ℝ)) :
    let μ := 1 + 2 * lam / σ; let r := 2 * lam / σ
    HasDerivAt (fun y : ℝ ↦
        let fx0 := (r ^ μ / Real.Gamma μ) * (-(μ + 1) * y ^ (-μ - 2) + r * y ^ (-μ - 3)) *
          Real.exp (-r / y)
        (1 / 2 : ℝ) * Real.exp (-lam * t) * wealthEquilibriumDensity σ lam y +
          (1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (y - 1)) * fx0)
      (let fx0 := (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) *
          Real.exp (-r / x)
       let fxx0 := (r ^ μ / Real.Gamma μ) * ((μ + 1) * (μ + 2) * x ^ (-μ - 3) -
          (2 * μ + 4) * r * x ^ (-μ - 4) + r ^ 2 * x ^ (-μ - 5)) * Real.exp (-r / x)
       Real.exp (-lam * t) * fx0 + (1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) * fxx0) x := by
  dsimp only
  have hd_f0 := (wealthEquilibriumDensity_stationary hσ hlam hx).2.1
  have hd_fx0 := wealthEquilibrium_hasDerivAt_xx hx (σ := σ) (lam := lam)
  have hd_phi : HasDerivAt (fun y : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (y - 1))
      ((1 / 2 : ℝ) * Real.exp (-lam * t)) x := by
    simpa using (((hasDerivAt_id' x).sub_const 1).const_mul ((1 / 2 : ℝ) *
      Real.exp (-lam * t))).const_add (1 : ℝ)
  exact ((hd_f0.const_mul ((1 / 2 : ℝ) * Real.exp (-lam * t))).fun_add
    (hd_phi.fun_mul hd_fx0)).congr_deriv (by dsimp only; ring)

private lemma wealthLinearDecay_integrable_sq_mul_fx {σ lam t : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hlt : σ < 2 * lam) :
    let μ := 1 + 2 * lam / σ; let r := 2 * lam / σ
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * (
      let fx0 := (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) *
        Real.exp (-r / x)
      (1 / 2 : ℝ) * Real.exp (-lam * t) * wealthEquilibriumDensity σ lam x +
        (1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) * fx0)) (Ioi 0) := by
  have h0 := wealthEquilibrium_integrableOn hσ hlam
  have h1 := wealthEquilibrium_integrableOn_id hσ hlam
  have h2 := wealthEquilibrium_integrableOn_sq hσ hlam hlt
  set c := (1 / 2 : ℝ) * Real.exp (-lam * t)
  have hx1 := h1.sub h0
  have hx2 := h2.sub h1
  have h_fx0 := ((h1.const_mul 2).add (hx1.const_mul (2 * lam / σ))).neg
  have h_xfx0 := ((hx2.const_mul 2).add ((hx2.sub hx1).const_mul (2 * lam / σ))).neg
  refine ((h2.const_mul c).add (h_fx0.add (h_xfx0.const_mul c))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hfx := wealthEquilibrium_sq_mul_fx_eq hσ hlam hx
  set μ := 1 + 2 * lam / σ
  set r := 2 * lam / σ
  set fx0 := (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) *
    Real.exp (-r / x)
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hfx ⊢
  rw [show x ^ 2 * (c * wealthEquilibriumDensity σ lam x + (1 + c * (x - 1)) * fx0) =
      c * (x ^ 2 * wealthEquilibriumDensity σ lam x) + (1 + c * (x - 1)) * (x ^ 2 * fx0) by ring,
    hfx]
  ring

private lemma wealthLinearDecay_loc_dom_ft {σ lam t₀ : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
      (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (fun x ↦
        (1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) * wealthEquilibriumDensity σ lam x)
        (volume.restrict (Ioi 0))) ∧
      (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (fun x ↦
        -(lam / 2) * Real.exp (-lam * t) * (x - 1) * wealthEquilibriumDensity σ lam x)
        (volume.restrict (Ioi 0))) ∧
      (∀ᵐ x ∂volume.restrict (Ioi 0), ∀ t ∈ Metric.ball t₀ ε,
        ‖-(lam / 2) * Real.exp (-lam * t) * (x - 1) * wealthEquilibriumDensity σ lam x‖ ≤
          bound x) ∧
      (∀ᵐ x ∂volume.restrict (Ioi 0), ∀ t ∈ Metric.ball t₀ ε,
        HasDerivAt (fun s ↦ (1 + (1 / 2 : ℝ) * Real.exp (-lam * s) * (x - 1)) *
          wealthEquilibriumDensity σ lam x)
          (-(lam / 2) * Real.exp (-lam * t) * (x - 1) * wealthEquilibriumDensity σ lam x) t) := by
  have h0 := wealthEquilibrium_integrableOn hσ hlam
  have h1 := wealthEquilibrium_integrableOn_id hσ hlam
  have hm_f0 : AEStronglyMeasurable (wealthEquilibriumDensity σ lam) volume :=
    (TauCeti.Probability.measurable_inverseGammaPDFReal (1 + 2 * lam / σ)
      (2 * lam / σ)).aestronglyMeasurable
  refine ⟨1, one_pos, fun x ↦ (lam / 2) * Real.exp (-lam * (t₀ - 1)) * (x + 1) *
      wealthEquilibriumDensity σ lam x,
    ((h1.add h0).const_mul ((lam / 2) * Real.exp (-lam * (t₀ - 1)))).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring),
    fun s _ ↦ ((by fun_prop : Measurable fun x : ℝ ↦
        1 + (1 / 2 : ℝ) * Real.exp (-lam * s) * (x - 1)).aestronglyMeasurable.mul
      hm_f0).restrict,
    fun s _ ↦ ((by fun_prop : Measurable fun x : ℝ ↦
        -(lam / 2) * Real.exp (-lam * s) * (x - 1)).aestronglyMeasurable.mul hm_f0).restrict,
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx s hs ↦ ?_,
    ae_restrict_of_forall_mem measurableSet_Ioi fun x _ s _ ↦ ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (half_pos hlam), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (wealthEquilibriumDensity_nonneg _ _ x)]
    have hexp : Real.exp (-lam * s) ≤ Real.exp (-lam * (t₀ - 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hx_le : |x - 1| ≤ x + 1 := abs_le.mpr ⟨by linarith [show (0 : ℝ) < x from hx], by linarith⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
      hx_le (abs_nonneg _) (by positivity)) (wealthEquilibriumDensity_nonneg _ _ x)
  · have harg : HasDerivAt (fun r : ℝ ↦ -lam * r) (-lam) s := by
      simpa using (hasDerivAt_id' s).const_mul (-lam)
    exact (((harg.exp.const_mul (1 / 2 : ℝ)).mul_const (x - 1)).const_add (1 : ℝ) |>.mul_const
      (wealthEquilibriumDensity σ lam x)).congr_deriv (by ring)

/-- Explicit non-stationary solution `f(t, x) = (1 + (1/2) e^{-λ t} (x - 1)) f_∞(x)` to the
wealth-distribution Fokker–Planck equation `WealthFP1D σ lam` on `(0, ∞)` when `σ < 2 λ`. -/
def wealthLinearDecaySol {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hlt : σ < 2 * lam) :
    WealthFP1D σ lam where
  f t x := (1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) * wealthEquilibriumDensity σ lam x
  ft t x := -(lam / 2) * Real.exp (-lam * t) * (x - 1) * wealthEquilibriumDensity σ lam x
  fx t x :=
    let μ := 1 + 2 * lam / σ; let r := 2 * lam / σ
    let fx0 := (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) *
      Real.exp (-r / x)
    (1 / 2 : ℝ) * Real.exp (-lam * t) * wealthEquilibriumDensity σ lam x +
      (1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) * fx0
  fxx t x :=
    let μ := 1 + 2 * lam / σ; let r := 2 * lam / σ
    let fx0 := (r ^ μ / Real.Gamma μ) * (-(μ + 1) * x ^ (-μ - 2) + r * x ^ (-μ - 3)) *
      Real.exp (-r / x)
    let fxx0 := (r ^ μ / Real.Gamma μ) * ((μ + 1) * (μ + 2) * x ^ (-μ - 3) -
      (2 * μ + 4) * r * x ^ (-μ - 4) + r ^ 2 * x ^ (-μ - 5)) * Real.exp (-r / x)
    Real.exp (-lam * t) * fx0 + (1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) * fxx0
  tNeg := 1 / (2 * lam)
  htNeg := by positivity
  hσ := hσ
  hlam := hlam
  nonneg t ht x hx := by
    have hc := half_exp_neg_mul_lt_one hlam ht
    have hc0 : 0 ≤ (1 / 2 : ℝ) * Real.exp (-lam * t) := by positivity
    have hx0 : 0 < x := hx
    exact mul_nonneg (by nlinarith) (wealthEquilibriumDensity_nonneg _ _ x)
  integrable t _ := by
    have h0 := wealthEquilibrium_integrableOn hσ hlam
    have h1 := wealthEquilibrium_integrableOn_id hσ hlam
    exact (h0.add ((h1.sub h0).const_mul ((1 / 2 : ℝ) * Real.exp (-lam * t)))).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  mass_one t _ := by
    have h0 := wealthEquilibrium_integrableOn hσ hlam
    have h1 := wealthEquilibrium_integrableOn_id hσ hlam
    have hm0 := (wealthEquilibriumDensity_stationary hσ hlam zero_lt_one).1
    have hdiff : ∫ x in Ioi (0 : ℝ), (x - 1) * wealthEquilibriumDensity σ lam x = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by ring : EqOn _
        (fun x ↦ x * wealthEquilibriumDensity σ lam x - wealthEquilibriumDensity σ lam x) _),
        integral_sub h1 h0, integral_mul_wealthEquilibrium_eq_one hσ hlam, hm0, sub_self]
    have hrw : EqOn (fun x ↦ (1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) *
          wealthEquilibriumDensity σ lam x)
        (fun x ↦ wealthEquilibriumDensity σ lam x + ((1 / 2 : ℝ) * Real.exp (-lam * t)) *
          ((x - 1) * wealthEquilibriumDensity σ lam x)) (Ioi 0) := fun x _ ↦ by ring
    have hsub_int : IntegrableOn (fun x ↦ (x - 1) * wealthEquilibriumDensity σ lam x) (Ioi 0) :=
      (h1.sub h0).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [setIntegral_congr_fun measurableSet_Ioi hrw,
      integral_add h0 (hsub_int.const_mul _), integral_const_mul, hm0, hdiff, mul_zero, add_zero]
  hasDerivAt_t t _ x _ := by
    have harg : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id' t).const_mul (-lam)
    exact (((harg.exp.const_mul (1 / 2 : ℝ)).mul_const (x - 1)).const_add (1 : ℝ) |>.mul_const
      (wealthEquilibriumDensity σ lam x)).congr_deriv (by ring)
  hasDerivAt_x t _ x hx := by
    have hd1 : HasDerivAt (fun y : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (y - 1))
        ((1 / 2 : ℝ) * Real.exp (-lam * t)) x := by
      simpa using (((hasDerivAt_id' x).sub_const 1).const_mul ((1 / 2 : ℝ) *
        Real.exp (-lam * t))).const_add (1 : ℝ)
    exact (hd1.fun_mul (wealthEquilibriumDensity_stationary hσ hlam hx).2.1).congr_deriv (by ring)
  hasDerivAt_xx t _ x hx := by exact wealthLinearDecay_hasDerivAt_xx hσ hlam hx
  continuous_fx t _ := by
    exact (continuousOn_const.mul (wealthEquilibrium_continuousOn hσ hlam)).add
      ((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).mul (wealthEquilibrium_continuousOn_fx σ lam))
  continuous_fxx t _ := by
    exact (continuousOn_const.mul (wealthEquilibrium_continuousOn_fx σ lam)).add
      ((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).mul (wealthEquilibrium_continuousOn_fxx σ lam))
  integrable_ft t _ := by
    exact (((wealthEquilibrium_integrableOn_id hσ hlam).sub
      (wealthEquilibrium_integrableOn hσ hlam)).const_mul
      (-(lam / 2) * Real.exp (-lam * t))).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  integrable_mul_x t _ := by
    have h1 := wealthEquilibrium_integrableOn_id hσ hlam
    have h2 := wealthEquilibrium_integrableOn_sq hσ hlam hlt
    exact (h1.add ((h2.sub h1).const_mul ((1 / 2 : ℝ) * Real.exp (-lam * t)))).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  integrable_sq_mul_fx t _ := by exact wealthLinearDecay_integrable_sq_mul_fx hσ hlam hlt
  integrable_sq_mul_f_sq t ht := by
    have h1 := wealthEquilibrium_integrableOn_id hσ hlam
    have h2 := wealthEquilibrium_integrableOn_sq hσ hlam hlt
    obtain ⟨M₁, hM₁, hle₁⟩ := rpow_mul_wealthEquilibrium_le hσ hlam (p := 1)
      (by linarith [div_pos (mul_pos zero_lt_two hlam) hσ])
    obtain ⟨M₂, hM₂, hle₂⟩ := rpow_mul_wealthEquilibrium_le hσ hlam (p := 2)
      (by linarith [div_pos (mul_pos zero_lt_two hlam) hσ])
    have hcont : ContinuousOn (fun x ↦ x ^ 2 * ((1 + (1 / 2 : ℝ) * Real.exp (-lam * t) *
        (x - 1)) * wealthEquilibriumDensity σ lam x) ^ 2) (Ioi 0) :=
      (continuousOn_id.pow 2).mul (((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).mul
        (wealthEquilibrium_continuousOn hσ hlam)).pow 2)
    refine ((h1.add h2).const_mul (M₁ + M₂)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hc := half_exp_neg_mul_lt_one hlam ht
    have hc0 : 0 ≤ (1 / 2 : ℝ) * Real.exp (-lam * t) := by positivity
    have hx0 : 0 < x := hx
    have hfac_nn : 0 ≤ 1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1) := by nlinarith
    have hfac_le : 1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1) ≤ 1 + x := by nlinarith
    have hf0_nn := wealthEquilibriumDensity_nonneg σ lam x
    have hle1x := hle₁ x hx; rw [Real.rpow_one] at hle1x
    have hle2x := hle₂ x hx; rw [Real.rpow_two] at hle2x
    have hxf_nn : 0 ≤ x * ((1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) *
        wealthEquilibriumDensity σ lam x) := mul_nonneg hx0.le (mul_nonneg hfac_nn hf0_nn)
    have hxf_le : x * ((1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) *
        wealthEquilibriumDensity σ lam x) ≤
        x * wealthEquilibriumDensity σ lam x + x ^ 2 * wealthEquilibriumDensity σ lam x :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac_le hf0_nn) hx0.le).trans_eq
        (by ring)
    rw [Real.norm_of_nonneg (by positivity)]
    calc x ^ 2 * ((1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) *
          wealthEquilibriumDensity σ lam x) ^ 2
        = (x * ((1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) *
            wealthEquilibriumDensity σ lam x)) * (x * ((1 + (1 / 2 : ℝ) * Real.exp (-lam * t) *
              (x - 1)) * wealthEquilibriumDensity σ lam x)) := by ring
      _ ≤ (M₁ + M₂) * (x * wealthEquilibriumDensity σ lam x +
          x ^ 2 * wealthEquilibriumDensity σ lam x) :=
          mul_le_mul (hxf_le.trans (add_le_add hle1x hle2x)) hxf_le hxf_nn (by positivity)
  pde t _ x hx := by exact wealthLinearDecay_pde_aux hσ hlam hx
  loc_dom_ft t₀ _ := by exact wealthLinearDecay_loc_dom_ft hσ hlam
  loc_dom_flux t₀ _ := by
    refine ⟨1, one_pos, fun x ↦ (1 / 2 : ℝ) * Real.exp (-lam * (t₀ - 1)) * (σ / 2) *
        (x ^ 2 * wealthEquilibriumDensity σ lam x),
      (wealthEquilibrium_integrableOn_sq hσ hlam hlt).const_mul _,
      ae_restrict_of_forall_mem measurableSet_Ioi fun x hx s hs ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    rw [wealthLinearDecay_flux_eq hσ hlam hx]
    have hf_nn : 0 ≤ x ^ 2 * wealthEquilibriumDensity σ lam x :=
      mul_nonneg (sq_nonneg x) (wealthEquilibriumDensity_nonneg _ _ x)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hf_nn)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)) (by positivity)) hf_nn
  tendsto_flux_zero t _ := by
    have hlim := (tendsto_rpow_mul_wealthEquilibrium hσ hlam (p := 2)
      (by linarith [div_pos (mul_pos zero_lt_two hlam) hσ])).1.const_mul
      ((1 / 2 : ℝ) * Real.exp (-lam * t) * (σ / 2))
    have hev : (fun x ↦ (σ / 2) * (2 * x * ((1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) *
          wealthEquilibriumDensity σ lam x) + x ^ 2 * ((1 / 2 : ℝ) * Real.exp (-lam * t) *
          wealthEquilibriumDensity σ lam x + (1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) *
          ((2 * lam / σ) ^ (1 + 2 * lam / σ) / Real.Gamma (1 + 2 * lam / σ) *
            (-(1 + 2 * lam / σ + 1) * x ^ (-(1 + 2 * lam / σ) - 2) +
              2 * lam / σ * x ^ (-(1 + 2 * lam / σ) - 3)) * Real.exp (-(2 * lam / σ) / x)))) +
          lam * (x - 1) * ((1 + (1 / 2 : ℝ) * Real.exp (-lam * t) * (x - 1)) *
            wealthEquilibriumDensity σ lam x)) =ᶠ[𝓝[>] 0]
        fun x ↦ (1 / 2 : ℝ) * Real.exp (-lam * t) * (σ / 2) *
          (x ^ (2 : ℝ) * wealthEquilibriumDensity σ lam x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [wealthLinearDecay_flux_eq hσ hlam hx, Real.rpow_two]
    exact Tendsto.congr' hev.symm (by simpa only [mul_zero] using hlim)
  tendsto_sq_mul_f_zero t _ := by
    have hmu3 : (3 : ℝ) < 2 + 2 * lam / σ := by linarith [(one_lt_div hσ).mpr hlt]
    have h2 := tendsto_rpow_mul_wealthEquilibrium hσ hlam (p := 2)
      (by linarith [div_pos (mul_pos zero_lt_two hlam) hσ])
    have h3 := tendsto_rpow_mul_wealthEquilibrium hσ hlam (p := 3) hmu3
    set c := (1 / 2 : ℝ) * Real.exp (-lam * t)
    have hcongr : ∀ x : ℝ, 0 < x →
        x ^ 2 * ((1 + c * (x - 1)) * wealthEquilibriumDensity σ lam x) =
          (1 - c) * (x ^ (2 : ℝ) * wealthEquilibriumDensity σ lam x) +
            c * (x ^ (3 : ℝ) * wealthEquilibriumDensity σ lam x) := fun x _ ↦ by
      rw [Real.rpow_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    refine ⟨Tendsto.congr'
        (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (hcongr x hx).symm)
        (by simpa only [mul_zero, add_zero] using (h2.1.const_mul (1 - c)).add (h3.1.const_mul c)),
      Tendsto.congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact (hcongr x hx).symm)
        (by simpa only [mul_zero, add_zero] using (h2.2.const_mul (1 - c)).add (h3.2.const_mul c))⟩

/-- Non-degenerate application of `WealthFP1D.cramerDistPos_exp_decay` between
`wealthLinearDecaySol` and the Inverse-Gamma equilibrium `wealthEquilibriumWealthFP1D` when
`σ < 2 λ`: the initial Cramér distance on `(0, ∞)` is strictly positive and decays at least as
fast as `e^{-λ t}` for all `t ≥ 0`. -/
theorem wealthLinearDecay_cramerDistPos_exp_decay {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hlt : σ < 2 * lam) {t : ℝ} (ht : 0 ≤ t) :
    let sol₁ := wealthLinearDecaySol hσ hlam hlt
    let sol₂ := wealthEquilibriumWealthFP1D hσ hlam
    0 < ∫ x in Ioi (0 : ℝ), (sol₁.cdfPos 0 x - sol₂.cdfPos 0 x) ^ 2 ∧
      ∫ x in Ioi (0 : ℝ), (sol₁.cdfPos t x - sol₂.cdfPos t x) ^ 2 ≤
        (∫ x in Ioi (0 : ℝ), (sol₁.cdfPos 0 x - sol₂.cdfPos 0 x) ^ 2) * Real.exp (-lam * t) := by
  intro sol₁ sol₂
  refine ⟨?_, WealthFP1D.cramerDistPos_exp_decay sol₁ sol₂ ht⟩
  have h1_neg : sol₁.cdfPos 0 1 - sol₂.cdfPos 0 1 < 0 := by
    have hsub : sol₁.cdfPos 0 1 - sol₂.cdfPos 0 1 =
        ∫ y in Ioc (0 : ℝ) 1, (sol₁.f 0 y - sol₂.f 0 y) := by
      rw [WealthFP1D.cdfPos, WealthFP1D.cdfPos, ← integral_sub
        ((sol₁.integrable 0 (by linarith [sol₁.htNeg])).mono_set Ioc_subset_Ioi_self)
        ((sol₂.integrable 0 (by linarith [sol₂.htNeg])).mono_set Ioc_subset_Ioi_self)]
    have hpos_int : 0 < ∫ y in (1 / 4 : ℝ)..(3 / 4),
        (1 / 2 : ℝ) * (1 - y) * wealthEquilibriumDensity σ lam y := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun y hy ↦ ?_) (by norm_num)
      · refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) fun y hy ↦ ?_
        exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul
          (wealthEquilibriumDensity_stationary hσ hlam (by linarith [hy.1])).2.1.continuousAt
          ).continuousWithinAt
      · have hμ0 : 0 < 1 + 2 * lam / σ := by positivity
        have hr : 0 < 2 * lam / σ := by positivity
        have hy0 : 0 < y := by linarith [hy.1]
        have hΓ : 0 < Real.Gamma (1 + 2 * lam / σ) := Real.Gamma_pos_of_pos hμ0
        have hf0_pos : 0 < wealthEquilibriumDensity σ lam y := by
          rw [wealthEquilibriumDensity_def,
            TauCeti.Probability.inverseGammaPDFReal_of_pos hμ0 hr hy0]
          positivity
        exact mul_pos (mul_pos (by positivity) (by linarith [hy.2])) hf0_pos
    have hsub_le : ∫ y in (1 / 4 : ℝ)..(3 / 4),
          (1 / 2 : ℝ) * (1 - y) * wealthEquilibriumDensity σ lam y ≤
        ∫ y in Ioc (0 : ℝ) 1, -(sol₁.f 0 y - sol₂.f 0 y) := by
      have hi_Ioc : IntegrableOn (fun y ↦ -(sol₁.f 0 y - sol₂.f 0 y)) (Ioc 0 1) :=
        (((sol₁.integrable 0 (by linarith [sol₁.htNeg])).sub
          (sol₂.integrable 0 (by linarith [sol₂.htNeg]))).neg).mono_set Ioc_subset_Ioi_self
      have hcongr : EqOn (fun y ↦ -(sol₁.f 0 y - sol₂.f 0 y))
          (fun y ↦ (1 / 2 : ℝ) * (1 - y) * wealthEquilibriumDensity σ lam y) (Ioc 0 1) := by
        intro y _
        dsimp only [sol₁, sol₂, wealthLinearDecaySol, wealthEquilibriumWealthFP1D]
        simp only [mul_zero, Real.exp_zero, mul_one]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
      refine setIntegral_mono_set (hi_Ioc.congr_fun hcongr measurableSet_Ioc)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ mul_nonneg (mul_nonneg
          (by positivity) (by linarith [hy.2])) (wealthEquilibriumDensity_nonneg _ _ y))
        (Eventually.of_forall fun y (hy : y ∈ Ioc (1 / 4) (3 / 4)) ↦
          ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    linarith [show 0 < -(sol₁.cdfPos 0 1 - sol₂.cdfPos 0 1) by
      rw [hsub, ← integral_neg]; exact hpos_int.trans_le hsub_le]
  set φ : ℝ → ℝ := fun x ↦ (sol₁.cdfPos 0 x - sol₂.cdfPos 0 x) ^ 2
  have hφ1 : 0 < φ 1 := sq_pos_of_neg h1_neg
  have hcont : ContinuousAt φ 1 :=
    ((sol₁.hasDerivAt_cdfPos_x le_rfl (by norm_num : (1 : ℝ) ∈ Ioi 0)).sub
      (sol₂.hasDerivAt_cdfPos_x le_rfl (by norm_num : (1 : ℝ) ∈ Ioi 0))).continuousAt.pow 2
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont (Ioi_mem_nhds (by linarith : φ 1 / 2 < φ 1)))
  set η := min (δ / 2) (1 / 2 : ℝ)
  have hη : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hI_sub : Icc (1 - η) (1 + η) ⊆ Ioi (0 : ℝ) := fun x hx ↦
    mem_Ioi.mpr (by linarith [hx.1, min_le_right (δ / 2) (1 / 2 : ℝ)])
  have hint_φ : IntegrableOn φ (Ioi 0) := WealthFP1D.integrableOn_cdfPos_sub_sq sol₁ sol₂
    (by linarith [sol₁.htNeg]) (by linarith [sol₂.htNeg])
  have hmono : ∫ x in Icc (1 - η) (1 + η), (φ 1 / 2) ≤ ∫ x in Icc (1 - η) (1 + η), φ x := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint_φ.mono_set hI_sub) measurableSet_Icc fun x hx ↦ ?_
    have hηδ : η ≤ δ / 2 := min_le_left _ _
    exact (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1],
      by linarith [hx.2]⟩)).le
  have hsub_int : ∫ x in Icc (1 - η) (1 + η), φ x ≤ ∫ x in Ioi (0 : ℝ), φ x :=
    setIntegral_mono_set hint_φ (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall hI_sub)
  have hconst_val : ∫ _ in Icc (1 - η) (1 + η), (φ 1 / 2) = (φ 1 / 2) * (2 * η) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
  rw [hconst_val] at hmono
  exact lt_of_lt_of_le (mul_pos (half_pos hφ1) (mul_pos zero_lt_two hη)) (hmono.trans hsub_int)

end

end Papers.arxiv_2510_09123
