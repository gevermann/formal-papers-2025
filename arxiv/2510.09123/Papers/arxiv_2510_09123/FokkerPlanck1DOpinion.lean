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

public import Papers.arxiv_2510_09123.FokkerPlanck1DCalc

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Opinion-Formation 1D Fokker–Planck Equation on `(-1, 1)`

This module formalizes the core PDE and Cramér-distance decay theorem of Section 3.4 (the
opinion-formation Fokker–Planck equation on `(-1, 1)`) of Auricchio and Toscani, *"Energy distance
and evolution problems: a promising tool for kinetic equations"* (`arXiv:2510.09123`), in Lean with
standard axioms. Stationary Beta equilibria and the Eq. `(3.13)` coefficient counterexample are
formalized in `Papers/arxiv_2510_09123/FokkerPlanck1DSocioEcon.lean`.

## Main declarations

* `Papers.arxiv_2510_09123.OpinionFP1D`,
  `Papers.arxiv_2510_09123.OpinionFP1D.cdfIoo`,
  `Papers.arxiv_2510_09123.OpinionFP1D.hasDerivAt_cdfIoo_x`,
  `Papers.arxiv_2510_09123.OpinionFP1D.hasDerivAt_cdfIoo`,
  `Papers.arxiv_2510_09123.OpinionFP1D.hasDerivAt_cramerDist`,
  `Papers.arxiv_2510_09123.OpinionFP1D.cramerDist_exp_decay`: classical solution structure on
  `(-1, 1)`, CDF form, repaired Cramér dissipation identity with coefficient `-λ` (correcting
  `-λ / 2` in Eq. `(3.13)`), and exponential convergence at rate `e^{-t}` for all `(λ, m)`.

## Source correspondence

- `Energy-RM.tex`, Section 3 (`\label{sec:FP}`, lines 438–466):
  - Eq. `(3.11)`, `(3.13)`: `OpinionFP1D`,
    `OpinionFP1D.hasDerivAt_cdfIoo`, `OpinionFP1D.hasDerivAt_cramerDist`,
    `OpinionFP1D.cramerDist_exp_decay`.

## Formalization Notes

* In Section 3 (`\label{dec-op}`, Eq. `(3.13)`), the diffusion dissipation coefficient in the
  opinion-formation Cramér decay identity for `\label{op-FP}` is printed as `-λ / 2`. Multiplying
  `∂_t (F - G) = (λ / 2) ∂_x((1 - x²)(f - g)) + (x - m)(f - g)` by `2(F - G)` and integrating by
  parts gives `-λ ∫_{-1}^1 (1 - x²)(f - g)² dx - ∫_{-1}^1 (F - G)² dx`, with coefficient `-λ`
  rather than `-λ / 2`. Repaired in `OpinionFP1D.hasDerivAt_cramerDist`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2510_09123

noncomputable section

/-! ### 2. Opinion-formation Fokker–Planck equation on `(-1, 1)` -/

/-- A regular classical probability-density solution family `f(t, x)` on `(-1, 1)` to the opinion
formation Fokker–Planck equation `∂_t f = (λ/2) ∂_{xx}((1 - x²) f) + ∂_x((x - m) f)` with
`λ > 0` and `-1 < m < 1`. -/
structure OpinionFP1D (lam m : ℝ) where
  /-- Probability density `f(t, x)` on `(-1, 1)`. -/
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
  hlam : 0 < lam
  hm : m ∈ Ioo (-1 : ℝ) 1
  nonneg : ∀ t, -tNeg < t → ∀ x ∈ Ioo (-1 : ℝ) 1, 0 ≤ f t x
  integrable : ∀ t, -tNeg < t → IntegrableOn (f t) (Ioo (-1) 1)
  mass_one : ∀ t, -tNeg < t → ∫ x in Ioo (-1 : ℝ) 1, f t x = 1
  hasDerivAt_t : ∀ t, -tNeg < t → ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun s ↦ f s x) (ft t x) t
  hasDerivAt_x : ∀ t, -tNeg < t → ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (f t) (fx t x) x
  hasDerivAt_xx : ∀ t, -tNeg < t → ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fx t) (fxx t x) x
  continuous_fx : ∀ t, -tNeg < t → ContinuousOn (fx t) (Ioo (-1) 1)
  continuous_fxx : ∀ t, -tNeg < t → ContinuousOn (fxx t) (Ioo (-1) 1)
  integrable_ft : ∀ t, -tNeg < t → IntegrableOn (ft t) (Ioo (-1) 1)
  integrable_weight_fx : ∀ t, -tNeg < t →
    IntegrableOn (fun x ↦ (1 - x ^ 2) * fx t x) (Ioo (-1) 1)
  integrable_weight_f_sq : ∀ t, -tNeg < t →
    IntegrableOn (fun x ↦ (1 - x ^ 2) * (f t x) ^ 2) (Ioo (-1) 1)
  pde : ∀ t, -tNeg < t → ∀ x ∈ Ioo (-1 : ℝ) 1,
    ft t x = (lam / 2) * (-2 * f t x - 4 * x * fx t x + (1 - x ^ 2) * fxx t x) +
      (f t x + (x - m) * fx t x)
  loc_dom_ft : ∀ t₀, -tNeg < t₀ → ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioo (-1) 1) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (f t) (volume.restrict (Ioo (-1) 1))) ∧
    (∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (ft t) (volume.restrict (Ioo (-1) 1))) ∧
    (∀ᵐ x ∂volume.restrict (Ioo (-1) 1), ∀ t ∈ Metric.ball t₀ ε, ‖ft t x‖ ≤ bound x) ∧
    (∀ᵐ x ∂volume.restrict (Ioo (-1) 1), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ f s x) (ft t x) t)
  loc_dom_flux : ∀ t₀ ≥ 0, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioo (-1) 1) ∧
    ∀ᵐ x ∂volume.restrict (Ioo (-1) 1), ∀ t ∈ Metric.ball t₀ ε,
      ‖(lam / 2) * (-2 * x * f t x + (1 - x ^ 2) * fx t x) + (x - m) * f t x‖ ≤ bound x
  tendsto_flux_zero : ∀ t, -tNeg < t →
    Tendsto (fun x ↦ (lam / 2) * (-2 * x * f t x + (1 - x ^ 2) * fx t x) +
      (x - m) * f t x) (𝓝[>] (-1)) (𝓝 0)
  tendsto_weight_f_zero : ∀ t, -tNeg < t →
    Tendsto (fun x ↦ (1 - x ^ 2) * f t x) (𝓝[>] (-1)) (𝓝 0) ∧
    Tendsto (fun x ↦ (1 - x ^ 2) * f t x) (𝓝[<] 1) (𝓝 0)

namespace OpinionFP1D

/-- Cumulative distribution function on `(-1, 1)` for a solution `sol : OpinionFP1D lam m`. -/
def cdfIoo {lam m : ℝ} (sol : OpinionFP1D lam m) (t x : ℝ) : ℝ :=
  ∫ y in Ioc (-1 : ℝ) x, sol.f t y

lemma cdfIoo_def {lam m : ℝ} (sol : OpinionFP1D lam m) (t x : ℝ) :
    sol.cdfIoo t x = ∫ y in Ioc (-1 : ℝ) x, sol.f t y := rfl

private lemma continuousOn_f_of_gt {lam m : ℝ} (sol : OpinionFP1D lam m) {t : ℝ}
    (ht : -sol.tNeg < t) : ContinuousOn (sol.f t) (Ioo (-1) 1) := fun x hx ↦
  (sol.hasDerivAt_x t ht x hx).continuousAt.continuousWithinAt

private lemma cdfIoo_nonneg {lam m : ℝ} (sol : OpinionFP1D lam m) {t : ℝ} (ht : -sol.tNeg < t)
    {x : ℝ} (hx : x ≤ 1) : 0 ≤ sol.cdfIoo t x := by
  rw [cdfIoo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun y hy ↦
    sol.nonneg t ht y ⟨hy.1, lt_of_lt_of_le hy.2 hx⟩

private lemma cdfIoo_nonneg_of_mem {lam m : ℝ} (sol : OpinionFP1D lam m) {t : ℝ}
    (ht : -sol.tNeg < t) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 ≤ sol.cdfIoo t x :=
  sol.cdfIoo_nonneg ht hx.2.le

private lemma cdfIoo_le_one_of_mem {lam m : ℝ} (sol : OpinionFP1D lam m) {t : ℝ}
    (ht : -sol.tNeg < t) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : sol.cdfIoo t x ≤ 1 := by
  rw [cdfIoo, integral_Ioc_eq_integral_Ioo]
  conv_rhs => rw [← sol.mass_one t ht]
  exact setIntegral_mono_set (sol.integrable t ht)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ sol.nonneg t ht y hy)
    (Eventually.of_forall fun y (hy : y ∈ Ioo (-1 : ℝ) x) ↦ ⟨hy.1, hy.2.trans hx.2⟩)

private lemma abs_cdfIoo_sub_le_one {lam m : ℝ} (sol₁ sol₂ : OpinionFP1D lam m) {s : ℝ}
    (hs1 : -sol₁.tNeg < s) (hs2 : -sol₂.tNeg < s) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    |sol₁.cdfIoo s x - sol₂.cdfIoo s x| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [sol₁.cdfIoo_nonneg_of_mem hs1 hx, sol₂.cdfIoo_le_one_of_mem hs2 hx],
    by linarith [sol₂.cdfIoo_nonneg_of_mem hs2 hx, sol₁.cdfIoo_le_one_of_mem hs1 hx]⟩

private theorem hasDerivAt_cdfIoo_x_of_gt {lam m : ℝ} (sol : OpinionFP1D lam m) {t : ℝ}
    (ht : -sol.tNeg < t) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (sol.cdfIoo t) (sol.f t x) x := by
  have hc := sol.continuousOn_f_of_gt ht
  let a : ℝ := (-1 + x) / 2
  have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp only [a]; linarith [hx.1],
    by dsimp only [a]; linarith [hx.2]⟩
  have hax : a < x := by dsimp only [a]; linarith [hx.1]
  have h1 : HasDerivAt (fun z ↦ ∫ y in a..z, sol.f t y) (sol.f t x) x := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_
      (hc.continuousAt (Ioo_mem_nhds hx.1 hx.2))
    · exact ((sol.integrable t ht).mono_set (fun y hy ↦ by
        rw [Set.uIcc_of_le hax.le] at hy
        exact ⟨ha.1.trans_le hy.1, hy.2.trans_lt hx.2⟩)).intervalIntegrable
    · exact hc.stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hrew : sol.cdfIoo t =ᶠ[𝓝 x]
      fun z ↦ (∫ y in Ioc (-1 : ℝ) a, sol.f t y) + ∫ y in a..z, sol.f t y := by
    filter_upwards [Ioo_mem_nhds hax hx.2] with z hz
    have hsplit : Ioc (-1 : ℝ) a ∪ Ioc a z = Ioc (-1 : ℝ) z := by
      ext y; simp only [mem_union, mem_Ioc]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hz.1.le⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨ha.1.trans h1, h2⟩),
        fun ⟨h1, h2⟩ ↦ le_or_gt y a |>.imp (fun h' ↦ ⟨h1, h'⟩) (fun h' ↦ ⟨h', h2⟩)⟩
    have hdisj : Disjoint (Ioc (-1 : ℝ) a) (Ioc a z) := by
      rw [disjoint_left]; intro y h1 h2; exact h2.1.not_ge h1.2
    rw [cdfIoo, ← hsplit, setIntegral_union hdisj measurableSet_Ioc
      ((sol.integrable t ht).mono_set (fun y hy ↦ ⟨hy.1, hy.2.trans_lt ha.2⟩))
      ((sol.integrable t ht).mono_set (fun y hy ↦ ⟨ha.1.trans hy.1, hy.2.trans_lt hz.2⟩)),
      intervalIntegral.integral_of_le hz.1.le]
  exact ((hasDerivAt_const x (∫ y in Ioc (-1 : ℝ) a, sol.f t y)).add h1 |>.congr_deriv
    (by simp)).congr_of_eventuallyEq hrew

/-- Spatial derivative of `sol.cdfIoo t` on `(-1, 1)` is `sol.f t`. -/
theorem hasDerivAt_cdfIoo_x {lam m : ℝ} (sol : OpinionFP1D lam m) {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (sol.cdfIoo t) (sol.f t x) x :=
  sol.hasDerivAt_cdfIoo_x_of_gt (by linarith [sol.htNeg]) hx

private theorem hasDerivAt_cdfIoo_of_gt {lam m : ℝ} (sol : OpinionFP1D lam m) {t : ℝ}
    (ht : -sol.tNeg < t) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s ↦ sol.cdfIoo s x)
      ((lam / 2) * (-2 * x * sol.f t x + (1 - x ^ 2) * sol.fx t x) +
        (x - m) * sol.f t x) t := by
  obtain ⟨ε, hε, bound, hb, hm, _, hbd, hder⟩ := sol.loc_dom_ft t ht
  have hsub : Ioc (-1 : ℝ) x ⊆ Ioo (-1 : ℝ) 1 := fun y hy ↦ ⟨hy.1, hy.2.trans_lt hx.2⟩
  have hd : HasDerivAt (fun s ↦ sol.cdfIoo s x) (∫ y in Ioc (-1 : ℝ) x, sol.ft t y) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (-1) x))
      (F := sol.f) (F' := sol.ft) (Metric.ball_mem_nhds t hε)
      (Filter.mem_of_superset (Metric.ball_mem_nhds t hε) fun s hs ↦
        (hm s hs).mono_measure (Measure.restrict_mono hsub le_rfl))
      ((sol.integrable t ht).mono_set hsub)
      ((sol.integrable_ft t ht).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hsub le_rfl))
      (ae_mono (Measure.restrict_mono hsub le_rfl) hbd)
      (hb.mono_set hsub)
      (ae_mono (Measure.restrict_mono hsub le_rfl) hder)).2
  have hflux : ∫ y in Ioc (-1 : ℝ) x, sol.ft t y =
      (lam / 2) * (-2 * x * sol.f t x + (1 - x ^ 2) * sol.fx t x) +
        (x - m) * sol.f t x := by
    have hderiv_J (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
        HasDerivAt (fun z ↦ (lam / 2) * (-2 * z * sol.f t z + (1 - z ^ 2) * sol.fx t z) +
            (z - m) * sol.f t z) (sol.ft t y) y := by
      rw [sol.pde t ht y hy]
      have hf' := sol.hasDerivAt_x t ht y hy
      have hfx' := sol.hasDerivAt_xx t ht y hy
      have h1 := ((hasDerivAt_id' y).const_mul (-2)).fun_mul hf'
      have h2 := ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y)).fun_mul hfx'
      have h3 := ((hasDerivAt_id' y).sub_const m).fun_mul hf'
      refine (((h1.fun_add h2).const_mul (lam / 2)).fun_add h3).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hc_ft : ContinuousOn (sol.ft t) (Ioo (-1) 1) := by
      have heq : EqOn (sol.ft t) (fun y ↦ (lam / 2) * (-2 * sol.f t y - 4 * y * sol.fx t y +
          (1 - y ^ 2) * sol.fxx t y) + (sol.f t y + (y - m) * sol.fx t y)) (Ioo (-1) 1) :=
        fun y hy ↦ sol.pde t ht y hy
      refine ContinuousOn.congr ?_ heq
      have hcf := sol.continuousOn_f_of_gt ht
      exact (continuousOn_const.mul (((continuousOn_const.mul hcf).sub
        (continuousOn_const.mul continuousOn_id |>.mul (sol.continuous_fx t ht))).add
        ((continuousOn_const.sub (continuousOn_id.pow 2)).mul
          (sol.continuous_fxx t ht)))).add
        (hcf.add ((continuousOn_id.sub continuousOn_const).mul (sol.continuous_fx t ht)))
    have ha_tend : Tendsto (fun n : ℕ ↦ (-1 : ℝ) + (x + 1) / ((n : ℝ) + 2)) atTop (𝓝[>] (-1)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ by
        simp only [mem_Ioi]; linarith [show (0 : ℝ) < (x + 1) / ((n : ℝ) + 2) by
          exact div_pos (by linarith [hx.1]) (by positivity)]⟩
      have hdiv : Tendsto (fun n : ℕ ↦ (x + 1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add hdiv
    have hle_n (n : ℕ) : (-1 : ℝ) + (x + 1) / ((n : ℝ) + 2) ≤ x := by
      have : (x + 1) / ((n : ℝ) + 2) ≤ x + 1 :=
        div_le_self (by linarith [hx.1]) (by linarith)
      linarith
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ y in Ioc (-1 + (x + 1) / ((n : ℝ) + 2)) x, sol.ft t y)
        atTop (𝓝 (∫ y in Ioc (-1 : ℝ) x, sol.ft t y)) := by
      have hi_Ioc : IntegrableOn (sol.ft t) (Ioc (-1) x) :=
        (sol.integrable_ft t ht).mono_set hsub
      have hrew : (fun n : ℕ ↦ ∫ y in Ioc (-1 + (x + 1) / ((n : ℝ) + 2)) x, sol.ft t y) =
          fun n : ℕ ↦ ∫ y in Ioc (-1 : ℝ) x,
            (Ioc (-1 + (x + 1) / ((n : ℝ) + 2)) x).indicator (sol.ft t) y := by
        ext n
        have hpos : 0 ≤ (x + 1) / ((n : ℝ) + 2) :=
          div_nonneg (by linarith [hx.1]) (by positivity)
        rw [setIntegral_indicator measurableSet_Ioc,
          inter_eq_self_of_subset_right (Ioc_subset_Ioc_left (by linarith))]
      rw [hrew]
      refine tendsto_integral_of_dominated_convergence (bound := fun y ↦ ‖sol.ft t y‖)
        (fun n ↦ hi_Ioc.aestronglyMeasurable.indicator measurableSet_Ioc) hi_Ioc.norm
        (fun n ↦ ae_of_all _ fun y ↦ by
          by_cases hy : y ∈ Ioc (-1 + (x + 1) / ((n : ℝ) + 2)) x
          · simp only [Set.indicator_of_mem hy, le_rfl]
          · simp only [Set.indicator_of_notMem hy, norm_zero, norm_nonneg]) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ha_tend.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hy.1))] with n hn
      exact (Set.indicator_of_mem (⟨hn, hy.2⟩ : y ∈ Ioc (-1 + (x + 1) / ((n : ℝ) + 2)) x)
        (sol.ft t)).symm
    have hlim_ftc : Tendsto (fun n : ℕ ↦ ∫ y in Ioc (-1 + (x + 1) / ((n : ℝ) + 2)) x, sol.ft t y)
        atTop (𝓝 ((lam / 2) * (-2 * x * sol.f t x + (1 - x ^ 2) * sol.fx t x) +
          (x - m) * sol.f t x)) := by
      have hftc : (fun n : ℕ ↦ ∫ y in Ioc (-1 + (x + 1) / ((n : ℝ) + 2)) x, sol.ft t y) =
          fun n : ℕ ↦
            ((lam / 2) * (-2 * x * sol.f t x + (1 - x ^ 2) * sol.fx t x) +
              (x - m) * sol.f t x) -
            ((lam / 2) * (-2 * (-1 + (x + 1) / ((n : ℝ) + 2)) *
                sol.f t (-1 + (x + 1) / ((n : ℝ) + 2)) +
              (1 - (-1 + (x + 1) / ((n : ℝ) + 2)) ^ 2) *
                sol.fx t (-1 + (x + 1) / ((n : ℝ) + 2))) +
              ((-1 + (x + 1) / ((n : ℝ) + 2)) - m) *
                sol.f t (-1 + (x + 1) / ((n : ℝ) + 2))) := by
        ext n
        rw [← intervalIntegral.integral_of_le (hle_n n)]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun z ↦ (lam / 2) * (-2 * z * sol.f t z + (1 - z ^ 2) * sol.fx t z) +
            (z - m) * sol.f t z) (fun y hy ↦ ?_) ?_
        · rw [Set.uIcc_of_le (hle_n n)] at hy
          have hpos : 0 < (x + 1) / ((n : ℝ) + 2) := div_pos (by linarith [hx.1]) (by positivity)
          exact hderiv_J y ⟨by linarith [hy.1], hy.2.trans_lt hx.2⟩
        · refine (hc_ft.mono fun y hy ↦ ?_).intervalIntegrable_of_Icc (hle_n n)
          have hpos : 0 < (x + 1) / ((n : ℝ) + 2) := div_pos (by linarith [hx.1]) (by positivity)
          exact ⟨by linarith [hy.1], hy.2.trans_lt hx.2⟩
      rw [hftc]
      simpa using tendsto_const_nhds.sub ((sol.tendsto_flux_zero t ht).comp ha_tend)
    exact tendsto_nhds_unique hlim_int hlim_ftc
  rwa [hflux] at hd

/-- CDF form of the opinion-formation Fokker–Planck equation on `(-1, 1)`:
`∂_t F(t, x) = (λ/2)(-2 x f + (1 - x²) ∂_x f) + (x - m) f`. -/
theorem hasDerivAt_cdfIoo {lam m : ℝ} (sol : OpinionFP1D lam m) {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s ↦ sol.cdfIoo s x)
      ((lam / 2) * (-2 * x * sol.f t x + (1 - x ^ 2) * sol.fx t x) +
        (x - m) * sol.f t x) t :=
  sol.hasDerivAt_cdfIoo_of_gt (by linarith [sol.htNeg]) hx

/-- Repaired Cramér dissipation identity for the opinion-formation Fokker–Planck equation on
`(-1, 1)`: `d/dt ∫_{-1}^1 (F - G)² = -λ ∫_{-1}^1 (1 - x²)(f - g)² - ∫_{-1}^1 (F - G)²`
(correcting the coefficient `-λ/2` in Eq. `(3.13)`). -/
theorem hasDerivAt_cramerDist {lam m : ℝ} (sol₁ sol₂ : OpinionFP1D lam m) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo s x - sol₂.cdfIoo s x) ^ 2)
      (-lam * (∫ x in Ioo (-1 : ℝ) 1, (1 - x ^ 2) * (sol₁.f t x - sol₂.f t x) ^ 2) -
        ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo t x - sol₂.cdfIoo t x) ^ 2) t := by
  have ht1 : -sol₁.tNeg < t := by linarith [sol₁.htNeg]
  have ht2 : -sol₂.tNeg < t := by linarith [sol₂.htNeg]
  have hc1 := sol₁.continuousOn_f_of_gt ht1
  have hc2 := sol₂.continuousOn_f_of_gt ht2
  have hcont_cdf (sol : OpinionFP1D lam m) {s : ℝ} (hs : -sol.tNeg < s) :
      ContinuousOn (sol.cdfIoo s) (Ioo (-1) 1) := fun x hx ↦
    (sol.hasDerivAt_cdfIoo_x_of_gt hs hx).continuousAt.continuousWithinAt
  have hcdf1 := hcont_cdf sol₁ ht1
  have hcdf2 := hcont_cdf sol₂ ht2
  have h_cramer : IntegrableOn (fun x ↦ (sol₁.cdfIoo t x - sol₂.cdfIoo t x) ^ 2) (Ioo (-1) 1) := by
    refine IntegrableOn.of_bound
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (((hcdf1.sub hcdf2).pow 2).aestronglyMeasurable measurableSet_Ioo) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hdiff := abs_cdfIoo_sub_le_one sol₁ sol₂ ht1 ht2 hx
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
    exact hdiff
  obtain ⟨ε₁, hε₁, b₁, hb₁, hbd₁⟩ := sol₁.loc_dom_flux t ht
  obtain ⟨ε₂, hε₂, b₂, hb₂, hbd₂⟩ := sol₂.loc_dom_flux t ht
  set ε := min ε₁ (min ε₂ (min sol₁.tNeg sol₂.tNeg / 2))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (half_pos (lt_min sol₁.htNeg sol₂.htNeg)))
  have hs_gt1 : ∀ s ∈ Metric.ball t ε, -sol₁.tNeg < s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hle : ε ≤ sol₁.tNeg / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (by gcongr; exact min_le_left _ _))
    linarith
  have hs_gt2 : ∀ s ∈ Metric.ball t ε, -sol₂.tNeg < s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hle : ε ≤ sol₂.tNeg / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (by gcongr; exact min_le_right _ _))
    linarith
  have hm : ∀ s ∈ Metric.ball t ε, AEStronglyMeasurable
      (fun x ↦ sol₁.cdfIoo s x - sol₂.cdfIoo s x) (volume.restrict (Ioo (-1) 1)) := fun s hs ↦
    ((hcont_cdf sol₁ (hs_gt1 s hs)).sub
      (hcont_cdf sol₂ (hs_gt2 s hs))).aestronglyMeasurable measurableSet_Ioo
  have hJ_cont (sol : OpinionFP1D lam m) {s : ℝ} (hs : -sol.tNeg < s) :
      ContinuousOn (fun x ↦ (lam / 2) * (-2 * x * sol.f s x + (1 - x ^ 2) * sol.fx s x) +
        (x - m) * sol.f s x) (Ioo (-1) 1) := by
    have hcf := sol.continuousOn_f_of_gt hs
    exact (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id |>.mul hcf).add
      ((continuousOn_const.sub (continuousOn_id.pow 2)).mul (sol.continuous_fx s hs)))).add
      ((continuousOn_id.sub continuousOn_const).mul hcf)
  have hm' : AEStronglyMeasurable (fun x ↦
      2 * (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
        (((lam / 2) * (-2 * x * sol₁.f t x + (1 - x ^ 2) * sol₁.fx t x) +
            (x - m) * sol₁.f t x) -
          ((lam / 2) * (-2 * x * sol₂.f t x + (1 - x ^ 2) * sol₂.fx t x) +
            (x - m) * sol₂.f t x))) (volume.restrict (Ioo (-1) 1)) :=
    ((hcdf1.sub hcdf2).const_mul 2 |>.mul
      ((hJ_cont sol₁ ht1).sub (hJ_cont sol₂ ht2))).aestronglyMeasurable measurableSet_Ioo
  have hbd : ∀ᵐ x ∂volume.restrict (Ioo (-1) 1), ∀ s ∈ Metric.ball t ε,
      ‖2 * (sol₁.cdfIoo s x - sol₂.cdfIoo s x) *
        (((lam / 2) * (-2 * x * sol₁.f s x + (1 - x ^ 2) * sol₁.fx s x) +
            (x - m) * sol₁.f s x) -
          ((lam / 2) * (-2 * x * sol₂.f s x + (1 - x ^ 2) * sol₂.fx s x) +
            (x - m) * sol₂.f s x))‖ ≤ 2 * (b₁ x + b₂ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hbd₁, hbd₂] with x hx hx1 hx2 s hs
    have hs1 : s ∈ Metric.ball t ε₁ := Metric.ball_subset_ball (min_le_left _ _) hs
    have hs2 : s ∈ Metric.ball t ε₂ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hs
    have hdiff := abs_cdfIoo_sub_le_one sol₁ sol₂ (hs_gt1 s hs) (hs_gt2 s hs) hx
    have hflux : ‖((lam / 2) * (-2 * x * sol₁.f s x + (1 - x ^ 2) * sol₁.fx s x) +
          (x - m) * sol₁.f s x) -
        ((lam / 2) * (-2 * x * sol₂.f s x + (1 - x ^ 2) * sol₂.fx s x) +
          (x - m) * sol₂.f s x)‖ ≤ b₁ x + b₂ x :=
      (norm_sub_le _ _).trans (add_le_add (hx1 s hs1) (hx2 s hs2))
    rw [norm_mul, norm_mul, Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs]
    calc 2 * |sol₁.cdfIoo s x - sol₂.cdfIoo s x| * _ ≤ 2 * 1 * (b₁ x + b₂ x) := by gcongr
      _ = 2 * (b₁ x + b₂ x) := by ring
  have hder : ∀ᵐ x ∂volume.restrict (Ioo (-1) 1), ∀ s ∈ Metric.ball t ε,
      HasDerivAt (fun r ↦ sol₁.cdfIoo r x - sol₂.cdfIoo r x)
        (((lam / 2) * (-2 * x * sol₁.f s x + (1 - x ^ 2) * sol₁.fx s x) +
            (x - m) * sol₁.f s x) -
          ((lam / 2) * (-2 * x * sol₂.f s x + (1 - x ^ 2) * sol₂.fx s x) +
            (x - m) * sol₂.f s x)) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx s hs
    exact (sol₁.hasDerivAt_cdfIoo_of_gt (hs_gt1 s hs) hx).sub
      (sol₂.hasDerivAt_cdfIoo_of_gt (hs_gt2 s hs) hx)
  have hd := hasDerivAt_setIntegral_sq_of_dominated measurableSet_Ioo hε
    (hb₁.add hb₂ |>.const_mul 2) hm h_cramer hm' hbd hder
  have h_int_cdf_dx : IntegrableOn (fun x ↦ (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
      (-2 * x * (sol₁.f t x - sol₂.f t x) + (1 - x ^ 2) * (sol₁.fx t x - sol₂.fx t x)))
      (Ioo (-1) 1) := by
    have hdom_int : IntegrableOn (fun x ↦ 2 * (‖sol₁.f t x‖ + ‖sol₂.f t x‖) +
        (‖(1 - x ^ 2) * sol₁.fx t x‖ + ‖(1 - x ^ 2) * sol₂.fx t x‖)) (Ioo (-1) 1) :=
      (((sol₁.integrable t ht1).norm.add (sol₂.integrable t ht2).norm).const_mul 2).add
        ((sol₁.integrable_weight_fx t ht1).norm.add (sol₂.integrable_weight_fx t ht2).norm)
    refine hdom_int.mono' (((hcdf1.sub hcdf2).mul
      ((continuousOn_const.mul continuousOn_id |>.mul (hc1.sub hc2)).add
        ((continuousOn_const.sub (continuousOn_id.pow 2)).mul
          ((sol₁.continuous_fx t ht1).sub (sol₂.continuous_fx t ht2))))).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hdiff := abs_cdfIoo_sub_le_one sol₁ sol₂ ht1 ht2 hx
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    rw [Real.norm_eq_abs, abs_mul,
      show -2 * x * (sol₁.f t x - sol₂.f t x) + (1 - x ^ 2) * (sol₁.fx t x - sol₂.fx t x) =
        (-2 * x) * (sol₁.f t x - sol₂.f t x) +
          ((1 - x ^ 2) * sol₁.fx t x - (1 - x ^ 2) * sol₂.fx t x) by ring]
    calc |sol₁.cdfIoo t x - sol₂.cdfIoo t x| * _ ≤ 1 * (2 * (‖sol₁.f t x‖ + ‖sol₂.f t x‖) +
          (‖(1 - x ^ 2) * sol₁.fx t x‖ + ‖(1 - x ^ 2) * sol₂.fx t x‖)) := by
          refine mul_le_mul hdiff ((abs_add_le _ _).trans (add_le_add ?_ ?_))
            (abs_nonneg _) zero_le_one
          · rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
            calc 2 * |x| * |sol₁.f t x - sol₂.f t x| ≤ 2 * 1 * (‖sol₁.f t x‖ + ‖sol₂.f t x‖) := by
                  gcongr; simpa [Real.norm_eq_abs] using abs_sub (sol₁.f t x) (sol₂.f t x)
              _ = 2 * (‖sol₁.f t x‖ + ‖sol₂.f t x‖) := by ring
          · simpa only [Real.norm_eq_abs] using
              abs_sub ((1 - x ^ 2) * sol₁.fx t x) ((1 - x ^ 2) * sol₂.fx t x)
      _ = _ := one_mul _
  have h_int_w_f2 : IntegrableOn (fun x ↦ (1 - x ^ 2) * (sol₁.f t x - sol₂.f t x) ^ 2)
      (Ioo (-1) 1) := by
    refine (((sol₁.integrable_weight_f_sq t ht1).add
      (sol₂.integrable_weight_f_sq t ht2)).const_mul 2).mono'
      (((continuousOn_const.sub (continuousOn_id.pow 2)).mul
        ((hc1.sub hc2).pow 2)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hw : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _))]
    have hsq : (sol₁.f t x - sol₂.f t x) ^ 2 ≤ 2 * (sol₁.f t x ^ 2 + sol₂.f t x ^ 2) := by
      nlinarith [sq_nonneg (sol₁.f t x + sol₂.f t x)]
    calc (1 - x ^ 2) * (sol₁.f t x - sol₂.f t x) ^ 2
        ≤ (1 - x ^ 2) * (2 * (sol₁.f t x ^ 2 + sol₂.f t x ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq hw
      _ = 2 * ((1 - x ^ 2) * sol₁.f t x ^ 2 + (1 - x ^ 2) * sol₂.f t x ^ 2) := by ring
  have h_int_xm_cdf_f : IntegrableOn (fun x ↦
      (x - m) * (sol₁.cdfIoo t x - sol₂.cdfIoo t x) * (sol₁.f t x - sol₂.f t x))
      (Ioo (-1) 1) := by
    have hdom_int : IntegrableOn (fun x ↦ 2 * (‖sol₁.f t x‖ + ‖sol₂.f t x‖)) (Ioo (-1) 1) :=
      ((sol₁.integrable t ht1).norm.add (sol₂.integrable t ht2).norm).const_mul 2
    refine hdom_int.mono' ((((continuousOn_id.sub continuousOn_const).mul
      (hcdf1.sub hcdf2)).mul (hc1.sub hc2)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hdiff := abs_cdfIoo_sub_le_one sol₁ sol₂ ht1 ht2 hx
    have hxm : |x - m| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, sol₁.hm.2],
      by linarith [hx.2, sol₁.hm.1]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |x - m| * |sol₁.cdfIoo t x - sol₂.cdfIoo t x| * |sol₁.f t x - sol₂.f t x|
        ≤ 2 * 1 * (‖sol₁.f t x‖ + ‖sol₂.f t x‖) := by
          gcongr; simpa [Real.norm_eq_abs] using abs_sub (sol₁.f t x) (sol₂.f t x)
      _ = 2 * (‖sol₁.f t x‖ + ‖sol₂.f t x‖) := by ring
  have h_ibp1 :
      ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
          (-2 * x * (sol₁.f t x - sol₂.f t x) + (1 - x ^ 2) * (sol₁.fx t x - sol₂.fx t x)) =
        -∫ x in Ioo (-1 : ℝ) 1, (1 - x ^ 2) * (sol₁.f t x - sol₂.f t x) ^ 2 := by
    have hderiv_phi (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
        HasDerivAt (fun y ↦ (1 - y ^ 2) * (sol₁.f t y - sol₂.f t y))
          (-2 * x * (sol₁.f t x - sol₂.f t x) + (1 - x ^ 2) * (sol₁.fx t x - sol₂.fx t x)) x :=
      (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).fun_mul
        ((sol₁.hasDerivAt_x t ht1 x hx).fun_sub (sol₂.hasDerivAt_x t ht2 x hx))).congr_deriv (by
        norm_num)
    have h_ten (F : Filter ℝ) (hF : ∀ᶠ x in F, x ∈ Ioo (-1 : ℝ) 1)
        (h1 : Tendsto (fun x ↦ (1 - x ^ 2) * sol₁.f t x) F (𝓝 0))
        (h2 : Tendsto (fun x ↦ (1 - x ^ 2) * sol₂.f t x) F (𝓝 0)) :
        Tendsto (fun x ↦ ((1 - x ^ 2) * (sol₁.f t x - sol₂.f t x)) *
          (sol₁.cdfIoo t x - sol₂.cdfIoo t x)) F (𝓝 0) := by
      have hlim : Tendsto (fun x ↦ |(1 - x ^ 2) * sol₁.f t x| + |(1 - x ^ 2) * sol₂.f t x|)
          F (𝓝 0) := by simpa using h1.abs.add h2.abs
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
      filter_upwards [hF] with x hx
      have hdiff := abs_cdfIoo_sub_le_one sol₁ sol₂ ht1 ht2 hx
      rw [Real.norm_eq_abs, abs_mul,
        show (1 - x ^ 2) * (sol₁.f t x - sol₂.f t x) =
          (1 - x ^ 2) * sol₁.f t x - (1 - x ^ 2) * sol₂.f t x by ring]
      calc |(1 - x ^ 2) * sol₁.f t x - (1 - x ^ 2) * sol₂.f t x| *
            |sol₁.cdfIoo t x - sol₂.cdfIoo t x|
          ≤ (|(1 - x ^ 2) * sol₁.f t x| + |(1 - x ^ 2) * sol₂.f t x|) * 1 :=
            mul_le_mul (abs_sub _ _) hdiff (abs_nonneg _) (by positivity)
        _ = |(1 - x ^ 2) * sol₁.f t x| + |(1 - x ^ 2) * sol₂.f t x| := mul_one _
    rw [show (fun x ↦ (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
          (-2 * x * (sol₁.f t x - sol₂.f t x) + (1 - x ^ 2) * (sol₁.fx t x - sol₂.fx t x))) =
        fun x ↦ (-2 * x * (sol₁.f t x - sol₂.f t x) +
          (1 - x ^ 2) * (sol₁.fx t x - sol₂.fx t x)) * (sol₁.cdfIoo t x - sol₂.cdfIoo t x) by
          ext x; ring,
      show (fun x ↦ (1 - x ^ 2) * (sol₁.f t x - sol₂.f t x) ^ 2) =
        fun x ↦ ((1 - x ^ 2) * (sol₁.f t x - sol₂.f t x)) * (sol₁.f t x - sol₂.f t x) by
          ext x; ring]
    exact setIntegral_Ioo_neg_one_one_deriv_mul_eq_neg hderiv_phi
      (fun x hx ↦ (sol₁.hasDerivAt_cdfIoo_x_of_gt ht1 hx).fun_sub
        (sol₂.hasDerivAt_cdfIoo_x_of_gt ht2 hx))
      ((continuousOn_const.mul continuousOn_id |>.mul (hc1.sub hc2)).add
        ((continuousOn_const.sub (continuousOn_id.pow 2)).mul
          ((sol₁.continuous_fx t ht1).sub (sol₂.continuous_fx t ht2))))
      (hc1.sub hc2) ((continuousOn_const.sub (continuousOn_id.pow 2)).mul (hc1.sub hc2))
      (hcdf1.sub hcdf2)
      (h_int_cdf_dx.congr_fun (fun x _ ↦ by dsimp only; ring) measurableSet_Ioo)
      (h_int_w_f2.congr_fun (fun x _ ↦ by dsimp only; ring) measurableSet_Ioo)
      (h_ten (𝓝[>] (-1)) (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1))
        (sol₁.tendsto_weight_f_zero t ht1).1 (sol₂.tendsto_weight_f_zero t ht2).1)
      (h_ten (𝓝[<] 1) (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1))
        (sol₁.tendsto_weight_f_zero t ht1).2 (sol₂.tendsto_weight_f_zero t ht2).2)
  have h_ibp2 :
      2 * ∫ x in Ioo (-1 : ℝ) 1, (x - m) * (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
          (sol₁.f t x - sol₂.f t x) =
        -∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo t x - sol₂.cdfIoo t x) ^ 2 := by
    have hderiv_sq (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
        HasDerivAt (fun y ↦ (sol₁.cdfIoo t y - sol₂.cdfIoo t y) ^ 2)
          (2 * (sol₁.cdfIoo t x - sol₂.cdfIoo t x) * (sol₁.f t x - sol₂.f t x)) x :=
      (((sol₁.hasDerivAt_cdfIoo_x_of_gt ht1 hx).fun_sub
        (sol₂.hasDerivAt_cdfIoo_x_of_gt ht2 hx)).pow 2).congr_deriv (by ring)
    have h_cdf_left (sol : OpinionFP1D lam m) (hs : -sol.tNeg < t) :
        Tendsto (sol.cdfIoo t) (𝓝[>] (-1)) (𝓝 0) := by
      have hi := sol.integrable t hs
      have hrew : sol.cdfIoo t =ᶠ[𝓝[>] (-1)]
          fun x ↦ ∫ y in Ioo (-1 : ℝ) 1, (Ioc (-1 : ℝ) x).indicator (sol.f t) y := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with x hx
        rw [cdfIoo, setIntegral_indicator measurableSet_Ioc,
          inter_eq_self_of_subset_right
            (show Ioc (-1 : ℝ) x ⊆ Ioo (-1 : ℝ) 1 from fun y hy ↦ ⟨hy.1, hy.2.trans_lt hx.2⟩)]
      refine Tendsto.congr' hrew.symm ?_
      simpa only [integral_zero] using
        tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (-1 : ℝ))
          (F := fun x y ↦ (Ioc (-1 : ℝ) x).indicator (sol.f t) y) (f := fun _ ↦ (0 : ℝ))
          (fun y ↦ ‖sol.f t y‖)
          (Eventually.of_forall fun _ ↦ hi.aestronglyMeasurable.indicator measurableSet_Ioc)
          (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
            by_cases hy : y ∈ Ioc (-1 : ℝ) x
            · simp only [Set.indicator_of_mem hy, le_rfl]
            · simp only [Set.indicator_of_notMem hy, norm_zero, norm_nonneg])
          hi.norm (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hy.1)] with x hx
            exact (Set.indicator_of_notMem (fun h : y ∈ Ioc (-1 : ℝ) x ↦ hx.not_ge h.2)
              (sol.f t)).symm)
    have h_cdf_right (sol : OpinionFP1D lam m) (hs : -sol.tNeg < t) :
        Tendsto (sol.cdfIoo t) (𝓝[<] 1) (𝓝 1) := by
      have hi := sol.integrable t hs
      have hsurv : ∀ᶠ x in 𝓝[<] (1 : ℝ),
          1 - sol.cdfIoo t x = ∫ y in Ioo (-1 : ℝ) 1, (Ioo x 1).indicator (sol.f t) y := by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
        have hI : Ioc (-1 : ℝ) x ∪ Ioo x 1 = Ioo (-1 : ℝ) 1 := by
          ext y; simp only [mem_union, mem_Ioc, mem_Ioo]
          exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_lt hx.2⟩)
              (fun ⟨h1, h2⟩ ↦ ⟨hx.1.trans h1, h2⟩),
            fun ⟨h1, h2⟩ ↦ le_or_gt y x |>.imp (fun h' ↦ ⟨h1, h'⟩) (fun h' ↦ ⟨h', h2⟩)⟩
        have hdisj : Disjoint (Ioc (-1 : ℝ) x) (Ioo x 1) := by
          rw [disjoint_left]; intro y h1 h2; exact h2.1.not_ge h1.2
        have hu := setIntegral_union hdisj measurableSet_Ioo
          (hi.mono_set (fun y hy ↦ ⟨hy.1, hy.2.trans_lt hx.2⟩))
          (hi.mono_set (fun y hy ↦ ⟨hx.1.trans hy.1, hy.2⟩))
        rw [hI, sol.mass_one t hs, ← cdfIoo] at hu
        rw [setIntegral_indicator measurableSet_Ioo,
          inter_eq_self_of_subset_right
            (show Ioo x (1 : ℝ) ⊆ Ioo (-1 : ℝ) 1 from fun y hy ↦ ⟨hx.1.trans hy.1, hy.2⟩)]
        linarith
      have hdom : Tendsto (fun x ↦ ∫ y in Ioo (-1 : ℝ) 1, (Ioo x 1).indicator (sol.f t) y)
          (𝓝[<] 1) (𝓝 0) := by
        simpa only [integral_zero] using
          tendsto_integral_filter_of_dominated_convergence (l := 𝓝[<] (1 : ℝ))
            (F := fun x y ↦ (Ioo x 1).indicator (sol.f t) y) (f := fun _ ↦ (0 : ℝ))
            (fun y ↦ ‖sol.f t y‖)
            (Eventually.of_forall fun _ ↦ hi.aestronglyMeasurable.indicator measurableSet_Ioo)
            (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
              by_cases hy : y ∈ Ioo x 1
              · simp only [Set.indicator_of_mem hy, le_rfl]
              · simp only [Set.indicator_of_notMem hy, norm_zero, norm_nonneg])
            hi.norm (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hy.2)] with x hx
              exact (Set.indicator_of_notMem (fun h : y ∈ Ioo x 1 ↦ hx.not_gt h.1)
                (sol.f t)).symm)
      have hsub := Tendsto.congr' (hsurv.mono fun _ hx ↦ hx.symm) hdom
      have hlim : Tendsto (fun x ↦ 1 - (1 - sol.cdfIoo t x)) (𝓝[<] 1) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hsub
      simpa using hlim
    have h_ten_left : Tendsto (fun x ↦ (sol₁.cdfIoo t x - sol₂.cdfIoo t x) ^ 2 * (x - m))
        (𝓝[>] (-1)) (𝓝 0) := by
      have hlim := (((h_cdf_left sol₁ ht1).sub (h_cdf_left sol₂ ht2)).pow 2).mul
        (continuousWithinAt_id.tendsto.sub (tendsto_const_nhds (x := m)))
      simpa using hlim
    have h_ten_right : Tendsto (fun x ↦ (sol₁.cdfIoo t x - sol₂.cdfIoo t x) ^ 2 * (x - m))
        (𝓝[<] 1) (𝓝 0) := by
      have hlim := (((h_cdf_right sol₁ ht1).sub (h_cdf_right sol₂ ht2)).pow 2).mul
        (continuousWithinAt_id.tendsto.sub (tendsto_const_nhds (x := m)))
      simpa using hlim
    have h_int2 : IntegrableOn (fun x ↦ 2 * ((x - m) * (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
        (sol₁.f t x - sol₂.f t x))) (Ioo (-1 : ℝ) 1) := h_int_xm_cdf_f.const_mul 2
    have hibp := setIntegral_Ioo_neg_one_one_deriv_mul_eq_neg hderiv_sq
      (fun x _ ↦ (hasDerivAt_id' x).sub_const m)
      (((hcdf1.sub hcdf2).const_mul 2).mul (hc1.sub hc2)) continuousOn_const
      ((hcdf1.sub hcdf2).pow 2) (continuousOn_id.sub continuousOn_const)
      (h_int2.congr_fun (fun x _ ↦ by dsimp only; ring) measurableSet_Ioo)
      (by simpa only [mul_one] using h_cramer) h_ten_left h_ten_right
    have hleft_eq :
        2 * ∫ x in Ioo (-1 : ℝ) 1, (x - m) * (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
            (sol₁.f t x - sol₂.f t x) =
          ∫ x in Ioo (-1 : ℝ) 1, (2 * (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
            (sol₁.f t x - sol₂.f t x)) * (x - m) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      ring
    rw [hleft_eq, hibp]
    simp only [mul_one]
  have hsplit :
      2 * (∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
          (((lam / 2) * (-2 * x * sol₁.f t x + (1 - x ^ 2) * sol₁.fx t x) +
              (x - m) * sol₁.f t x) -
            ((lam / 2) * (-2 * x * sol₂.f t x + (1 - x ^ 2) * sol₂.fx t x) +
              (x - m) * sol₂.f t x))) =
        -lam * (∫ x in Ioo (-1 : ℝ) 1, (1 - x ^ 2) * (sol₁.f t x - sol₂.f t x) ^ 2) -
          ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo t x - sol₂.cdfIoo t x) ^ 2 := by
    have hrw : (fun x ↦ (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
          (((lam / 2) * (-2 * x * sol₁.f t x + (1 - x ^ 2) * sol₁.fx t x) +
              (x - m) * sol₁.f t x) -
            ((lam / 2) * (-2 * x * sol₂.f t x + (1 - x ^ 2) * sol₂.fx t x) +
              (x - m) * sol₂.f t x))) =
        fun x ↦ (lam / 2) * ((sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
          (-2 * x * (sol₁.f t x - sol₂.f t x) +
            (1 - x ^ 2) * (sol₁.fx t x - sol₂.fx t x))) +
          ((x - m) * (sol₁.cdfIoo t x - sol₂.cdfIoo t x) * (sol₁.f t x - sol₂.f t x)) := by
      ext x; ring
    have hconv : ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
          (((lam / 2) * (-2 * x * sol₁.f t x + (1 - x ^ 2) * sol₁.fx t x) +
              (x - m) * sol₁.f t x) -
            ((lam / 2) * (-2 * x * sol₂.f t x + (1 - x ^ 2) * sol₂.fx t x) +
              (x - m) * sol₂.f t x)) =
        (lam / 2) * (∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
          (-2 * x * (sol₁.f t x - sol₂.f t x) +
            (1 - x ^ 2) * (sol₁.fx t x - sol₂.fx t x))) +
          ∫ x in Ioo (-1 : ℝ) 1, (x - m) * (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
            (sol₁.f t x - sol₂.f t x) := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ congrFun hrw x,
        integral_add (h_int_cdf_dx.const_mul (lam / 2)) h_int_xm_cdf_f, integral_const_mul]
    rw [hconv, mul_add,
      show 2 * ((lam / 2) * (∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
        (-2 * x * (sol₁.f t x - sol₂.f t x) + (1 - x ^ 2) * (sol₁.fx t x - sol₂.fx t x)))) =
        lam * (∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo t x - sol₂.cdfIoo t x) *
          (-2 * x * (sol₁.f t x - sol₂.f t x) + (1 - x ^ 2) * (sol₁.fx t x - sol₂.fx t x))) by
        ring,
      h_ibp1, h_ibp2]
    ring
  rwa [hsplit] at hd

/-- Exponential Cramér-distance decay at rate `e^{-t}` for the opinion-formation Fokker–Planck
equation on `(-1, 1)` for any `λ > 0` and `m ∈ (-1, 1)`. -/
theorem cramerDist_exp_decay {lam m : ℝ} (sol₁ sol₂ : OpinionFP1D lam m) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo t x - sol₂.cdfIoo t x) ^ 2 ≤
      (∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo 0 x - sol₂.cdfIoo 0 x) ^ 2) * Real.exp (-t) := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt
      (fun r ↦ ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo r x - sol₂.cdfIoo r x) ^ 2)
      (-lam * (∫ x in Ioo (-1 : ℝ) 1, (1 - x ^ 2) * (sol₁.f s x - sol₂.f s x) ^ 2) -
        ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo s x - sol₂.cdfIoo s x) ^ 2) s :=
    fun s hs ↦ hasDerivAt_cramerDist sol₁ sol₂ hs
  have hle : ∀ s ∈ Ici (0 : ℝ),
      -lam * (∫ x in Ioo (-1 : ℝ) 1, (1 - x ^ 2) * (sol₁.f s x - sol₂.f s x) ^ 2) -
        ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo s x - sol₂.cdfIoo s x) ^ 2 ≤
        -(1 : ℝ) * ∫ x in Ioo (-1 : ℝ) 1, (sol₁.cdfIoo s x - sol₂.cdfIoo s x) ^ 2 := by
    intro s _
    have hnn : 0 ≤ lam * ∫ x in Ioo (-1 : ℝ) 1, (1 - x ^ 2) * (sol₁.f s x - sol₂.f s x) ^ 2 := by
      refine mul_nonneg sol₁.hlam.le (setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_)
      have hw : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      exact mul_nonneg hw (sq_nonneg _)
    linarith
  simpa using TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hd hle ht

end OpinionFP1D

end

end Papers.arxiv_2510_09123
