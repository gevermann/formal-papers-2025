module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point
   sets depends polynomially on the dimension", arXiv:2509.15877 (v2),
   https://arxiv.org/abs/2509.15877, DOI: https://doi.org/10.1016/j.jco.2026.102032. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Bernstein

/-!
# Bennett and Bernstein Concentration Bounds for Korobov Discrepancy

This module develops the analytic and probabilistic concentration bounds underlying the star
discrepancy estimates for multiset unions of randomly digitally shifted Korobov polynomial lattice
point sets:

- **Monotonicity and variance-capped two-sided concentration**: strict monotonicity of
  `ProbabilityTheory.bennettRate` on `[0, ∞)`, strict antitonicity of the scaled rate
  `v ↦ v * bennettRate (t / v)` on `(0, ∞)`, and two-sided Bennett and Bernstein tail bounds under
  an upper bound `∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ B` on the variance sum (including the zero-variance
  regime `v = 0` and `B = 0`).
- **Quadratic Bernstein threshold and uniform family concentration**: the exact positive root
  `bernsteinThreshold M B δ` of the quadratic tail equation
  `t₀ ^ 2 - t₀ * (2 * L / 3) - 2 * B * L = 0` (`L = log (2 * M) - log (1 - δ)`), the exponential
  identity `2 * M * exp (-t₀ ^ 2 / (2 * B + 2 * t₀ / 3)) = 1 - δ`, and the high-probability union
  bound across finite families of centered bounded independent sums.
- **Dick–Pillichshammer constant and logarithmic discrepancy bounds**: the explicit constant
  `dickPillichshammerConst = (1 + √(1 + 18 / log 3)) / 3`, certified decimal enclosure
  `1.723 < dickPillichshammerConst < 1.724`, and normalized threshold bounds at `N = 2 ^ (2 * m)`
  across all dimensions `s : ℕ` (including `s = 0`).

The coarse-grid Bennett concentration bounds at depth `m - 1` live in
`Papers.«arxiv-2509.15877».CoarseGridBennett`. All results use standard Lean axioms only.

## Main declarations

- `Papers.«arxiv-2509.15877».strictMonoOn_bennettRate`,
  `Papers.«arxiv-2509.15877».strictAntiOn_mul_bennettRate_div`,
  `Papers.«arxiv-2509.15877».antitoneOn_mul_bennettRate_div`: monotonicity of the Bennett rate and
  antitonicity of its variance-scaled perspective.
- `Papers.«arxiv-2509.15877».measureReal_abs_sum_ge_eq_zero_of_var_zero`,
  `Papers.«arxiv-2509.15877».measureReal_abs_sum_ge_le_two_mul_exp_bennettRate_of_var_le`,
  `Papers.«arxiv-2509.15877».measureReal_abs_sum_gt_le_two_mul_exp_bennettRate_of_var_le`,
  `Papers.«arxiv-2509.15877».measureReal_abs_sum_ge_le_two_mul_exp_bernstein`,
  `Papers.«arxiv-2509.15877».measureReal_abs_sum_gt_le_two_mul_exp_bernstein`: variance-capped
  two-sided Bennett and Bernstein tail inequalities.
- `Papers.«arxiv-2509.15877».bernsteinThreshold`,
  `Papers.«arxiv-2509.15877».bernsteinThreshold_pos`,
  `Papers.«arxiv-2509.15877».bernsteinThreshold_quad_eq`,
  `Papers.«arxiv-2509.15877».two_mul_exp_neg_bernsteinThreshold_eq`,
  `Papers.«arxiv-2509.15877».measureReal_forall_le_of_tail_le`,
  `Papers.«arxiv-2509.15877».measureReal_forall_abs_sum_le_bernsteinThreshold`: quadratic threshold
  identities and uniform high-probability concentration for finite families of independent sums.
- `Papers.«arxiv-2509.15877».dickPillichshammerConst`,
  `Papers.«arxiv-2509.15877».one_lt_dickPillichshammerConst`,
  `Papers.«arxiv-2509.15877».dickPillichshammerConst_bounds`,
  `Papers.«arxiv-2509.15877».bernsteinThreshold_div_two_pow_le`,
  `Papers.«arxiv-2509.15877».bernsteinThreshold_div_add_le`,
  `Papers.«arxiv-2509.15877».bernsteinThreshold_div_add_le_div_sqrt`: explicit constant enclosure
  and dyadic discrepancy threshold bounds.

## Source correspondence

- `Lat_Star_Dis_acc.tex` (`arXiv:2509.15877v2`), Section 2.3
  (`\label{sec:main}`):
  - Equation `\label{defH}` and Bennett/Bernstein discussion:
    `Papers.«arxiv-2509.15877».strictMonoOn_bennettRate`,
    `Papers.«arxiv-2509.15877».strictAntiOn_mul_bennettRate_div`,
    `Papers.«arxiv-2509.15877».antitoneOn_mul_bennettRate_div`,
    `Papers.«arxiv-2509.15877».measureReal_abs_sum_ge_le_two_mul_exp_bennettRate_of_var_le`,
    `Papers.«arxiv-2509.15877».measureReal_abs_sum_gt_le_two_mul_exp_bennettRate_of_var_le`,
    `Papers.«arxiv-2509.15877».measureReal_abs_sum_ge_le_two_mul_exp_bernstein`,
    `Papers.«arxiv-2509.15877».measureReal_abs_sum_gt_le_two_mul_exp_bernstein`.
  - Quadratic threshold `t_0` and union bound:
    `Papers.«arxiv-2509.15877».bernsteinThreshold`,
    `Papers.«arxiv-2509.15877».bernsteinThreshold_def`,
    `Papers.«arxiv-2509.15877».bernsteinThreshold_zero_var`,
    `Papers.«arxiv-2509.15877».bernsteinThreshold_pos`,
    `Papers.«arxiv-2509.15877».bernsteinThreshold_quad_eq`,
    `Papers.«arxiv-2509.15877».two_mul_exp_neg_bernsteinThreshold_eq`,
    `Papers.«arxiv-2509.15877».measureReal_forall_abs_sum_le_bernsteinThreshold`.
  - Equations `\label{Yr_var_bound2}` and `\label{bound_ave_Yr}`:
    `Papers.«arxiv-2509.15877».dickPillichshammerConst`,
    `Papers.«arxiv-2509.15877».dickPillichshammerConst_def`,
    `Papers.«arxiv-2509.15877».one_lt_dickPillichshammerConst`,
    `Papers.«arxiv-2509.15877».dickPillichshammerConst_bounds`,
    `Papers.«arxiv-2509.15877».bernsteinThreshold_div_two_pow_le`,
    `Papers.«arxiv-2509.15877».bernsteinThreshold_div_add_le`,
    `Papers.«arxiv-2509.15877».bernsteinThreshold_div_add_le_div_sqrt`.
-/

public section

namespace Papers.arxiv_2509_15877

open MeasureTheory ProbabilityTheory Real Set

/-! ### 1. Bennett Function Monotonicity and Variance-Capped Two-Sided Tail Bounds -/

section BennettMonotonicityAndTails

private lemma hasDerivAt_bennettRate_local {u : ℝ} (hu : -1 < u) :
    HasDerivAt ProbabilityTheory.bennettRate (Real.log (1 + u)) u := by
  have h1u : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
    simpa using (hasDerivAt_id u).const_add 1
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u :=
    h1.log h1u.ne'
  have hprod : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u :=
    h1.mul hlog
  have hsub : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x)
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u)) - 1) u :=
    HasDerivAt.sub hprod (hasDerivAt_id u)
  have hfn : ProbabilityTheory.bennettRate = fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x :=
    funext ProbabilityTheory.bennettRate_def
  have hval : 1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u)) - 1 = Real.log (1 + u) := by
    field_simp [h1u.ne']
    ring
  rw [hfn, ← hval]
  exact hsub

/-- The Bennett rate function `u ↦ (1 + u) * log (1 + u) - u` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_bennettRate : StrictMonoOn ProbabilityTheory.bennettRate (Set.Ici 0) := by
  have hcont : ContinuousOn ProbabilityTheory.bennettRate (Set.Ici 0) :=
    fun x (hx : 0 ≤ x) ↦
      (hasDerivAt_bennettRate_local (by linarith)).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_
  rw [interior_Ici]
  intro x (hx : 0 < x)
  rw [(hasDerivAt_bennettRate_local (by linarith)).deriv]
  exact Real.log_pos (by linarith)

/-- For every `t > 0`, the variance-scaled Bennett rate `v ↦ v * bennettRate (t / v)` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_mul_bennettRate_div {t : ℝ} (ht : 0 < t) :
    StrictAntiOn (fun v : ℝ ↦ v * ProbabilityTheory.bennettRate (t / v)) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun v ↦ v * ProbabilityTheory.bennettRate (t / v)
  have hg_deriv : ∀ v : ℝ, 0 < v → HasDerivAt g (Real.log (1 + t / v) - t / v) v := by
    intro v hv
    have htv_pos : 0 < t / v := div_pos ht hv
    have hdiv : HasDerivAt (fun y : ℝ ↦ t / y) (-t / v ^ 2) v := by
      have hmul := ((hasDerivAt_id' v).inv hv.ne').const_mul t
      have hfn : (fun y : ℝ ↦ t * (fun x : ℝ ↦ x)⁻¹ y) = fun y ↦ t / y := by
        ext y
        exact (div_eq_mul_inv t y).symm
      have hval : t * (-1 / v ^ 2) = -t / v ^ 2 := by ring
      rwa [hfn, hval] at hmul
    have hcomp : HasDerivAt (fun y : ℝ ↦ ProbabilityTheory.bennettRate (t / y))
        (Real.log (1 + t / v) * (-t / v ^ 2)) v :=
      (hasDerivAt_bennettRate_local (u := t / v) (by linarith)).comp v hdiv
    have hprod := (hasDerivAt_id' v).mul hcomp
    have hfn_g : ((fun x : ℝ ↦ x) * fun y : ℝ ↦ ProbabilityTheory.bennettRate (t / y)) = g := rfl
    have hval : 1 * ProbabilityTheory.bennettRate (t / v) +
        v * (Real.log (1 + t / v) * (-t / v ^ 2)) = Real.log (1 + t / v) - t / v := by
      rw [ProbabilityTheory.bennettRate_def]
      field_simp [hv.ne']
      ring
    rwa [hfn_g, hval] at hprod
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    fun v (hv : 0 < v) ↦ (hg_deriv v hv).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hg_cont ?_
  rw [interior_Ioi]
  intro v (hv : 0 < v)
  rw [(hg_deriv v hv).deriv]
  have htv_pos : 0 < t / v := div_pos ht hv
  have hexp : 1 + t / v < Real.exp (t / v) := by
    linarith [Real.add_one_lt_exp htv_pos.ne']
  have hlog : Real.log (1 + t / v) < t / v := by
    calc
      Real.log (1 + t / v) < Real.log (Real.exp (t / v)) :=
        Real.log_lt_log (by linarith) hexp
      _ = t / v := Real.log_exp (t / v)
  linarith

/-- For every `t ≥ 0`, the variance-scaled Bennett rate `v ↦ v * bennettRate (t / v)` is
nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_mul_bennettRate_div {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (fun v : ℝ ↦ v * ProbabilityTheory.bennettRate (t / v)) (Set.Ioi 0) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hfn : (fun v : ℝ ↦ v * ProbabilityTheory.bennettRate (0 / v)) = fun _ ↦ 0 := by
      ext v
      simp
    rw [hfn]
    exact antitoneOn_const
  · exact (strictAntiOn_mul_bennettRate_div ht_pos).antitoneOn

/-- If mutually independent bounded random variables `(X i)_{i ∈ s}` have vanishing second-moment
sum, then for every `t > 0` the two-sided tail event `t ≤ |∑ i ∈ s, X i ω|` has probability `0`. -/
theorem measureReal_abs_sum_ge_eq_zero_of_var_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι} {c t : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ c)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ = 0) (ht : 0 < t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} = 0 := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable c (by simpa using hb i hi)
  have hup := h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv ht
  have hneg_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hlow := hneg_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
    (fun i hi ↦ (hL2 i hi).neg) (by simpa only [neg_sq] using hv) ht
  simp only [Finset.sum_neg_distrib] at hlow
  have hle : μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤ 0 := by
    calc
      μ.real {ω | t ≤ |∑ i ∈ s, X i ω|}
        ≤ μ.real {ω | t ≤ ∑ i ∈ s, X i ω} + μ.real {ω | t ≤ -∑ i ∈ s, X i ω} :=
          TauCeti.measureReal_le_abs_le_add
      _ = 0 := by rw [hup, hlow, add_zero]
  exact le_antisymm hle measureReal_nonneg

/-- **Two-sided variance-capped Bennett concentration inequality (`≤` tail)**: for mutually
independent centered random variables `(X i)_{i ∈ s}` bounded almost everywhere by `c > 0` whose
second-moment sum is at most `B > 0`, and every `t > 0`,
`μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-(B / c ^ 2) * bennettRate (c * t / B))`. -/
theorem measureReal_abs_sum_ge_le_two_mul_exp_bennettRate_of_var_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι} {c B t : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ c) (hc : 0 < c) (hB : 0 < B)
    (hvar : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ B) (ht : 0 < t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-(B / c ^ 2) * ProbabilityTheory.bennettRate (c * t / B)) := by
  set v : ℝ := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  rcases hv0.eq_or_lt with hv_eq | hv_pos
  · rw [measureReal_abs_sum_ge_eq_zero_of_var_zero h_indep hX hb hv_eq.symm ht]
    positivity
  · calc
      μ.real {ω | t ≤ |∑ i ∈ s, X i ω|}
        ≤ 2 * Real.exp (-(v / c ^ 2) * ProbabilityTheory.bennettRate (c * t / v)) :=
          h_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate hX hmean hb hc hv_pos ht.le
      _ ≤ 2 * Real.exp (-(B / c ^ 2) * ProbabilityTheory.bennettRate (c * t / B)) := by
          have hanti : B * ProbabilityTheory.bennettRate (c * t / B) ≤
              v * ProbabilityTheory.bennettRate (c * t / v) :=
            antitoneOn_mul_bennettRate_div (mul_pos hc ht).le hv_pos hB hvar
          have hdiv : (B / c ^ 2) * ProbabilityTheory.bennettRate (c * t / B) ≤
              (v / c ^ 2) * ProbabilityTheory.bennettRate (c * t / v) := by
            have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
            have hstep := div_le_div_of_nonneg_right hanti hc2.le
            simpa only [mul_div_right_comm] using hstep
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two

/-- **Two-sided variance-capped Bennett concentration inequality (`<` tail)**: for mutually
independent centered random variables `(X i)_{i ∈ s}` bounded almost everywhere by `c > 0` whose
second-moment sum is at most `B > 0`, and every `t > 0`,
`μ.real {ω | t < |∑ i ∈ s, X i ω|} ≤ 2 * exp (-(B / c ^ 2) * bennettRate (c * t / B))`. -/
theorem measureReal_abs_sum_gt_le_two_mul_exp_bennettRate_of_var_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι} {c B t : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ c) (hc : 0 < c) (hB : 0 < B)
    (hvar : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ B) (ht : 0 < t) :
    μ.real {ω | t < |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-(B / c ^ 2) * ProbabilityTheory.bennettRate (c * t / B)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_abs_sum_ge_le_two_mul_exp_bennettRate_of_var_le h_indep hX hmean hb hc hB hvar ht)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

/-- **Two-sided variance-capped Bernstein concentration inequality (`≤` tail)**: for mutually
independent centered random variables `(X i)_{i ∈ s}` bounded almost everywhere by `c > 0` whose
second-moment sum is at most `B ≥ 0`, and every `t > 0`,
`μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-t ^ 2 / (2 * (B + c * t / 3)))`. -/
theorem measureReal_abs_sum_ge_le_two_mul_exp_bernstein
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι} {c B t : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ c) (hc : 0 < c) (hB : 0 ≤ B)
    (hvar : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ B) (ht : 0 < t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (B + c * t / 3))) := by
  set v : ℝ := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hv_eq : v = 0 := le_antisymm hvar hv0
    simpa [v, hv_eq] using h_indep.measureReal_abs_sum_ge_le_of_abs_le hX hmean hb ht.le
  · calc
      μ.real {ω | t ≤ |∑ i ∈ s, X i ω|}
        ≤ 2 * Real.exp (-t ^ 2 / (2 * (v + c * t / 3))) :=
          h_indep.measureReal_abs_sum_ge_le_of_abs_le hX hmean hb ht.le
      _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (B + c * t / 3))) := by
          have hden : 0 < 2 * (v + c * t / 3) := by positivity
          have hdenB : 0 < 2 * (B + c * t / 3) := by positivity
          have hdiv : t ^ 2 / (2 * (B + c * t / 3)) ≤ t ^ 2 / (2 * (v + c * t / 3)) :=
            div_le_div_of_nonneg_left (sq_nonneg t) hden (by linarith)
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by rw [neg_div, neg_div]; linarith [hdenB])) zero_le_two

/-- **Two-sided variance-capped Bernstein concentration inequality (`<` tail)**: for mutually
independent centered random variables `(X i)_{i ∈ s}` bounded almost everywhere by `c > 0` whose
second-moment sum is at most `B ≥ 0`, and every `t > 0`,
`μ.real {ω | t < |∑ i ∈ s, X i ω|} ≤ 2 * exp (-t ^ 2 / (2 * (B + c * t / 3)))`. -/
theorem measureReal_abs_sum_gt_le_two_mul_exp_bernstein
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι} {c B t : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ c) (hc : 0 < c) (hB : 0 ≤ B)
    (hvar : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ B) (ht : 0 < t) :
    μ.real {ω | t < |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (B + c * t / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_abs_sum_ge_le_two_mul_exp_bernstein h_indep hX hmean hb hc hB hvar ht)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

end BennettMonotonicityAndTails

/-! ### 2. Quadratic Bernstein Threshold and Uniform Family Concentration -/

section BernsteinThreshold

/-- Positive quadratic Bernstein threshold `t₀(M, B, δ)` solving
`2 * M * exp (-t₀ ^ 2 / (2 * B + 2 * t₀ / 3)) = 1 - δ` for candidate count `M`, variance cap `B`,
and confidence parameter `δ`. -/
noncomputable def bernsteinThreshold (M : ℕ) (B δ : ℝ) : ℝ :=
  ((Real.log (2 * (M : ℝ)) - Real.log (1 - δ)) / 3) *
    (1 + Real.sqrt (1 + 18 * B / (Real.log (2 * (M : ℝ)) - Real.log (1 - δ))))

/-- Definitional unfolding of `bernsteinThreshold`. -/
theorem bernsteinThreshold_def (M : ℕ) (B δ : ℝ) :
    bernsteinThreshold M B δ =
      ((Real.log (2 * (M : ℝ)) - Real.log (1 - δ)) / 3) *
        (1 + Real.sqrt (1 + 18 * B / (Real.log (2 * (M : ℝ)) - Real.log (1 - δ)))) := by
  rfl

@[simp, grind =]
theorem bernsteinThreshold_zero_var (M : ℕ) (δ : ℝ) :
    bernsteinThreshold M 0 δ = 2 * (Real.log (2 * (M : ℝ)) - Real.log (1 - δ)) / 3 := by
  rw [bernsteinThreshold_def]
  simp
  ring

/-- For `1 ≤ M` and `δ ∈ (0, 1)`, the logarithmic parameter `log (2 * M) - log (1 - δ)` is
strictly positive. -/
theorem log_two_mul_sub_log_one_sub_pos {M : ℕ} {δ : ℝ} (hM : 1 ≤ M) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    0 < Real.log (2 * (M : ℝ)) - Real.log (1 - δ) := by
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hlogM : 0 < Real.log (2 * (M : ℝ)) := Real.log_pos (by linarith)
  have hlogδ : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
  linarith

/-- For `1 ≤ M`, `0 ≤ B`, and `δ ∈ (0, 1)`, the quadratic threshold `bernsteinThreshold M B δ` is
strictly positive. -/
theorem bernsteinThreshold_pos {M : ℕ} {B δ : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < bernsteinThreshold M B δ := by
  have hL : 0 < Real.log (2 * (M : ℝ)) - Real.log (1 - δ) :=
    log_two_mul_sub_log_one_sub_pos hM hδ0 hδ1
  rw [bernsteinThreshold_def]
  have hrad : 0 ≤ Real.sqrt (1 + 18 * B / (Real.log (2 * (M : ℝ)) - Real.log (1 - δ))) :=
    Real.sqrt_nonneg _
  positivity

/-- The threshold `t₀ = bernsteinThreshold M B δ` satisfies the exact quadratic equation
`t₀ ^ 2 - t₀ * (2 * L / 3) - 2 * B * L = 0`, where `L = log (2 * M) - log (1 - δ)`. -/
theorem bernsteinThreshold_quad_eq {M : ℕ} {B δ : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    bernsteinThreshold M B δ ^ 2 -
      bernsteinThreshold M B δ * (2 * (Real.log (2 * (M : ℝ)) - Real.log (1 - δ)) / 3) -
      2 * B * (Real.log (2 * (M : ℝ)) - Real.log (1 - δ)) = 0 := by
  set L : ℝ := Real.log (2 * (M : ℝ)) - Real.log (1 - δ)
  have hL : 0 < L := log_two_mul_sub_log_one_sub_pos hM hδ0 hδ1
  set r : ℝ := Real.sqrt (1 + 18 * B / L)
  have hr_sq : r ^ 2 = 1 + 18 * B / L := Real.sq_sqrt (by positivity)
  have ht0 : bernsteinThreshold M B δ = (L / 3) * (1 + r) := bernsteinThreshold_def M B δ
  rw [ht0]
  calc
    ((L / 3) * (1 + r)) ^ 2 - (L / 3) * (1 + r) * (2 * L / 3) - 2 * B * L
      = (L ^ 2 / 9) * (r ^ 2 - 1) - 2 * B * L := by ring
    _ = (L ^ 2 / 9) * (18 * B / L) - 2 * B * L := by rw [hr_sq]; ring
    _ = 0 := by
        field_simp [hL.ne']
        ring

/-- At `t₀ = bernsteinThreshold M B δ`, the Bernstein union-bound tail expression equals `1 - δ`:
`2 * M * exp (-t₀ ^ 2 / (2 * B + 2 * t₀ / 3)) = 1 - δ`. -/
theorem two_mul_exp_neg_bernsteinThreshold_eq {M : ℕ} {B δ : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 * (M : ℝ) *
      Real.exp (-bernsteinThreshold M B δ ^ 2 /
        (2 * B + 2 * bernsteinThreshold M B δ / 3)) = 1 - δ := by
  set L : ℝ := Real.log (2 * (M : ℝ)) - Real.log (1 - δ)
  set t0 : ℝ := bernsteinThreshold M B δ
  have ht0 : 0 < t0 := bernsteinThreshold_pos hM hB hδ0 hδ1
  have hden : 0 < 2 * B + 2 * t0 / 3 := by positivity
  have hquad := bernsteinThreshold_quad_eq hM hB hδ0 hδ1
  have hsq : t0 ^ 2 = (2 * B + 2 * t0 / 3) * L := by linarith
  have hexp_arg : -t0 ^ 2 / (2 * B + 2 * t0 / 3) = Real.log (1 - δ) - Real.log (2 * (M : ℝ)) := by
    rw [hsq]
    have hcancel : -(2 * B + 2 * t0 / 3) * L / (2 * B + 2 * t0 / 3) = -L := by
      field_simp [hden.ne']
    have hneg : -((2 * B + 2 * t0 / 3) * L) = -(2 * B + 2 * t0 / 3) * L := by ring
    rw [hneg, hcancel]
    dsimp only [L]
    ring
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by
    have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  rw [hexp_arg, Real.exp_sub, Real.exp_log h1δ_pos, Real.exp_log h2M_pos]
  field_simp [h2M_pos.ne']

/-- Union-bound lower estimate for the probability that a finite family of measurable real-valued
random variables `(f a)_{a ∈ ℐ}` simultaneously satisfies `|f a ω| ≤ t`, given a uniform per-index
tail bound `q`. -/
theorem measureReal_forall_le_of_tail_le
    {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℐ : Finset α) {f : α → Ω → ℝ} {t q : ℝ}
    (hf_meas : ∀ a ∈ ℐ, Measurable (f a))
    (htail : ∀ a ∈ ℐ, μ.real {ω | t < |f a ω|} ≤ q) :
    1 - (ℐ.card : ℝ) * q ≤ μ.real {ω | ∀ a ∈ ℐ, |f a ω| ≤ t} := by
  have hG_eq : {ω | ∀ a ∈ ℐ, |f a ω| ≤ t} = ⋂ a ∈ ℐ, {ω | |f a ω| ≤ t} := by
    ext ω
    simp
  have hG_meas : MeasurableSet {ω | ∀ a ∈ ℐ, |f a ω| ≤ t} := by
    rw [hG_eq]
    exact Finset.measurableSet_biInter ℐ fun a ha ↦
      (continuous_abs.measurable.comp (hf_meas a ha)) measurableSet_Iic
  have hcompl_eq : {ω | ∀ a ∈ ℐ, |f a ω| ≤ t}ᶜ = ⋃ a ∈ ℐ, {ω | t < |f a ω|} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    push Not
    rfl
  have hcompl_le : μ.real {ω | ∀ a ∈ ℐ, |f a ω| ≤ t}ᶜ ≤ (ℐ.card : ℝ) * q := by
    rw [hcompl_eq]
    calc
      μ.real (⋃ a ∈ ℐ, {ω | t < |f a ω|})
        ≤ ∑ a ∈ ℐ, μ.real {ω | t < |f a ω|} :=
          measureReal_biUnion_finset_le ℐ (fun a ↦ {ω | t < |f a ω|})
      _ ≤ ∑ _a ∈ ℐ, q := Finset.sum_le_sum htail
      _ = (ℐ.card : ℝ) * q := by simp
  have hprob : μ.real {ω | ∀ a ∈ ℐ, |f a ω| ≤ t} + μ.real {ω | ∀ a ∈ ℐ, |f a ω| ≤ t}ᶜ = 1 := by
    rw [measureReal_compl hG_meas, probReal_univ]
    ring
  linarith

/-- **Uniform high-probability Bernstein concentration across a finite index family**: if `ℐ` has at
most `M ≥ 1` indices and for each `a ∈ ℐ` the family `(X a i)_{i ∈ s}` is mutually independent,
measurable, centered, almost everywhere bounded in absolute value by `1`, and has second-moment sum
at most `B ≥ 0`, then for every `δ ∈ (0, 1)`,
`δ ≤ μ.real {ω | ∀ a ∈ ℐ, |∑ i ∈ s, X a i ω| ≤ bernsteinThreshold M B δ}`. -/
theorem measureReal_forall_abs_sum_le_bernsteinThreshold
    {Ω α ι : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (ℐ : Finset α) {M : ℕ} (hM_pos : 1 ≤ M)
    (hcard : ℐ.card ≤ M) (s : Finset ι) {X : α → ι → Ω → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h_indep : ∀ a ∈ ℐ, ProbabilityTheory.iIndepFun (X a) μ)
    (h_meas : ∀ a ∈ ℐ, ∀ i ∈ s, Measurable (X a i))
    (h_mean : ∀ a ∈ ℐ, ∀ i ∈ s, μ[X a i] = 0)
    (h_bdd : ∀ a ∈ ℐ, ∀ i ∈ s, ∀ᵐ ω ∂μ, |X a i ω| ≤ 1)
    (h_var : ∀ a ∈ ℐ, ∑ i ∈ s, ∫ ω, (X a i ω) ^ 2 ∂μ ≤ B) :
    δ ≤ μ.real {ω | ∀ a ∈ ℐ, |∑ i ∈ s, X a i ω| ≤ bernsteinThreshold M B δ} := by
  set t0 : ℝ := bernsteinThreshold M B δ
  have ht0 : 0 < t0 := bernsteinThreshold_pos hM_pos hB hδ0 hδ1
  set q : ℝ := 2 * Real.exp (-t0 ^ 2 / (2 * (B + 1 * t0 / 3)))
  have hq_nonneg : 0 ≤ q := by positivity
  have hsum_meas : ∀ a ∈ ℐ, Measurable (fun ω ↦ ∑ i ∈ s, X a i ω) :=
    fun a ha ↦ Finset.measurable_sum s (h_meas a ha)
  have htail : ∀ a ∈ ℐ, μ.real {ω | t0 < |∑ i ∈ s, X a i ω|} ≤ q := fun a ha ↦
    measureReal_abs_sum_gt_le_two_mul_exp_bernstein (h_indep a ha)
      (fun i hi ↦ (h_meas a ha i hi).aemeasurable) (h_mean a ha) (h_bdd a ha)
      zero_lt_one hB (h_var a ha) ht0
  have hunion := measureReal_forall_le_of_tail_le ℐ hsum_meas htail
  have hcard_real : (ℐ.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hcard
  have hMq : (M : ℝ) * q = 1 - δ := by
    have heq := two_mul_exp_neg_bernsteinThreshold_eq hM_pos hB hδ0 hδ1
    dsimp only [q, t0]
    have hden : 2 * (B + 1 * bernsteinThreshold M B δ / 3) =
        2 * B + 2 * bernsteinThreshold M B δ / 3 := by ring
    rw [hden]
    linarith
  have hprod : (ℐ.card : ℝ) * q ≤ 1 - δ := by
    calc
      (ℐ.card : ℝ) * q ≤ (M : ℝ) * q := mul_le_mul_of_nonneg_right hcard_real hq_nonneg
      _ = 1 - δ := hMq
  linarith

end BernsteinThreshold

/-! ### 3. Dick–Pillichshammer Constant and Logarithmic Discrepancy Bounds -/

section DickPillichshammerBounds

/-- Explicit constant `(1 + √(1 + 18 / log 3)) / 3 = 1.723149...` governing the leading star
discrepancy factor for randomly shifted Korobov polynomial lattice unions. -/
noncomputable def dickPillichshammerConst : ℝ :=
  (1 + Real.sqrt (1 + 18 / Real.log 3)) / 3

/-- Definitional unfolding of `dickPillichshammerConst`. -/
theorem dickPillichshammerConst_def :
    dickPillichshammerConst = (1 + Real.sqrt (1 + 18 / Real.log 3)) / 3 := by
  rfl

/-- Certified decimal enclosure `1.098 < log 3 < 1.0987`. -/
theorem log_three_bounds : (1098 : ℝ) / 1000 < Real.log 3 ∧ Real.log 3 < 10987 / 10000 := by
  have h3_eq : ((1 : ℝ) + 1 / 2) / (1 - 1 / 2) = 3 := by norm_num
  constructor
  · have hlo := Real.sum_range_le_log_div (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 4
    rw [h3_eq] at hlo
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo
    linarith
  · have hhi := Real.log_div_le_sum_range_add (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 7
    rw [h3_eq] at hhi
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hhi
    linarith

/-- Certified decimal enclosure `1.723 < dickPillichshammerConst < 1.724`. -/
theorem dickPillichshammerConst_bounds :
    (1723 : ℝ) / 1000 < dickPillichshammerConst ∧
      dickPillichshammerConst < (1724 : ℝ) / 1000 := by
  obtain ⟨hlog_lo, hlog_hi⟩ := log_three_bounds
  have hlog_pos : 0 < Real.log 3 := by linarith
  rw [dickPillichshammerConst_def]
  constructor
  · have hdiv : 18 / (10987 / 10000 : ℝ) < 18 / Real.log 3 :=
      div_lt_div_of_pos_left (by norm_num) hlog_pos hlog_hi
    have hsq : ((4169 : ℝ) / 1000) ^ 2 < 1 + 18 / Real.log 3 := by linarith
    have hrt : (4169 : ℝ) / 1000 < Real.sqrt (1 + 18 / Real.log 3) :=
      (Real.lt_sqrt (by norm_num)).mpr hsq
    linarith
  · have hdiv : 18 / Real.log 3 < 18 / (1098 / 1000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog_lo
    have hsq : 1 + 18 / Real.log 3 < ((4172 : ℝ) / 1000) ^ 2 := by linarith
    have hrt : Real.sqrt (1 + 18 / Real.log 3) < (4172 : ℝ) / 1000 :=
      (Real.sqrt_lt' (by norm_num)).mpr hsq
    linarith

/-- The Dick–Pillichshammer constant strictly exceeds `1`. -/
theorem one_lt_dickPillichshammerConst : 1 < dickPillichshammerConst := by
  linarith [dickPillichshammerConst_bounds.1]

private lemma sqrt_two_pow_two_mul (m : ℕ) :
    Real.sqrt ((2 ^ (2 * m) : ℕ) : ℝ) = (2 : ℝ) ^ m := by
  have hcast : ((2 ^ (2 * m) : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
    push_cast
    rw [mul_comm, pow_mul]
  rw [hcast, Real.sqrt_sq (by positivity)]

private lemma rpow_half_two_pow_two_mul (m : ℕ) :
    ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ m := by
  rw [← Real.sqrt_eq_rpow, sqrt_two_pow_two_mul]

/-- Normalized dyadic bound for `bernsteinThreshold ((2 ^ m + 1) ^ s) s δ / 2 ^ m` in terms of
`dickPillichshammerConst` and `N = 2 ^ (2 * m)` for every `m ≥ 1`, every dimension `s : ℕ`
(including `s = 0`), and every `δ ∈ (0, 1)`. -/
theorem bernsteinThreshold_div_two_pow_le {m s : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    bernsteinThreshold ((2 ^ m + 1) ^ s) (s : ℝ) δ / (2 : ℝ) ^ m ≤
      dickPillichshammerConst *
        ((s : ℝ) * Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + Real.log 2 -
          Real.log (1 - δ)) /
        ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  rw [rpow_half_two_pow_two_mul]
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine div_le_div_of_nonneg_right ?_ h2m_pos.le
  have hM_pos : 1 ≤ (2 ^ m + 1) ^ s := Nat.one_le_pow s (2 ^ m + 1) (by positivity)
  set L : ℝ := Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) - Real.log (1 - δ)
  have hL_pos : 0 < L := log_two_mul_sub_log_one_sub_pos hM_pos hδ0 hδ1
  have hbase_le : 2 ^ m + 1 ≤ 2 * 2 ^ (2 * m) := by
    have hm_le : 2 ^ m ≤ 2 ^ (2 * m) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1_le : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hbase_pos : (0 : ℝ) < ((2 ^ m + 1 : ℕ) : ℝ) := by positivity
  have h2N_pos : (0 : ℝ) < 2 * ((2 ^ (2 * m) : ℕ) : ℝ) := by positivity
  have hlog_pow : Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) =
      Real.log 2 + (s : ℝ) * Real.log ((2 ^ m + 1 : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hL_le : L ≤ (s : ℝ) * Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + Real.log 2 -
      Real.log (1 - δ) := by
    have hlog_le : Real.log ((2 ^ m + 1 : ℕ) : ℝ) ≤ Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) := by
      refine Real.log_le_log hbase_pos ?_
      exact_mod_cast hbase_le
    have hmul_le : (s : ℝ) * Real.log ((2 ^ m + 1 : ℕ) : ℝ) ≤
        (s : ℝ) * Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg s)
    dsimp only [L]
    linarith [hlog_pow]
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hratio_le : 18 * (s : ℝ) / L ≤ 18 / Real.log 3 := by
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp only [Nat.cast_zero, mul_zero, zero_div]
      positivity
    · have h3_le : (3 : ℕ) ≤ 2 ^ m + 1 := by
        have h2 : 2 ≤ 2 ^ m := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        omega
      have hlog3_le : Real.log 3 ≤ Real.log ((2 ^ m + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast h3_le)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog1δ_neg : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
      have hs_log3_le : (s : ℝ) * Real.log 3 ≤ L := by
        have hmul : (s : ℝ) * Real.log 3 ≤ (s : ℝ) * Real.log ((2 ^ m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog3_le (Nat.cast_nonneg s)
        dsimp only [L]
        linarith [hlog_pow]
      have hs_real_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      calc
        18 * (s : ℝ) / L ≤ 18 * (s : ℝ) / ((s : ℝ) * Real.log 3) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hs_real_pos hlog3_pos) hs_log3_le
        _ = 18 / Real.log 3 := by
            field_simp [hs_real_pos.ne', hlog3_pos.ne']
  have hfac_le : (1 + Real.sqrt (1 + 18 * (s : ℝ) / L)) / 3 ≤ dickPillichshammerConst := by
    rw [dickPillichshammerConst_def]
    have hsqrt : Real.sqrt (1 + 18 * (s : ℝ) / L) ≤ Real.sqrt (1 + 18 / Real.log 3) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hc_nonneg : 0 ≤ dickPillichshammerConst := by linarith [one_lt_dickPillichshammerConst]
  calc
    bernsteinThreshold ((2 ^ m + 1) ^ s) (s : ℝ) δ
      = L * ((1 + Real.sqrt (1 + 18 * (s : ℝ) / L)) / 3) := by
          rw [bernsteinThreshold_def]
          ring
    _ ≤ L * dickPillichshammerConst := mul_le_mul_of_nonneg_left hfac_le hL_pos.le
    _ ≤ ((s : ℝ) * Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + Real.log 2 - Real.log (1 - δ)) *
          dickPillichshammerConst := mul_le_mul_of_nonneg_right hL_le hc_nonneg
    _ = dickPillichshammerConst *
          ((s : ℝ) * Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + Real.log 2 - Real.log (1 - δ)) :=
        mul_comm _ _

/-- Combined discrepancy bound absorbing the dyadic box-discretization term `s / 2 ^ m` into
`dickPillichshammerConst * (s * (log (2 * N) + 1) + log 2 - log (1 - δ)) / N ^ (1 / 2)` for
`N = 2 ^ (2 * m)` across all `m ≥ 1`, all `s : ℕ` (including `s = 0`), and `δ ∈ (0, 1)`. -/
theorem bernsteinThreshold_div_add_le {m s : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    bernsteinThreshold ((2 ^ m + 1) ^ s) (s : ℝ) δ / (2 : ℝ) ^ m +
        (s : ℝ) / (2 : ℝ) ^ m ≤
      dickPillichshammerConst *
        ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
          Real.log (1 - δ)) /
        ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  have hmain := bernsteinThreshold_div_two_pow_le (s := s) hm hδ0 hδ1
  rw [rpow_half_two_pow_two_mul] at hmain ⊢
  have hs_le : (s : ℝ) / (2 : ℝ) ^ m ≤ dickPillichshammerConst * (s : ℝ) / (2 : ℝ) ^ m := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [one_lt_dickPillichshammerConst, Nat.cast_nonneg (α := ℝ) s]
  calc
    bernsteinThreshold ((2 ^ m + 1) ^ s) (s : ℝ) δ / (2 : ℝ) ^ m + (s : ℝ) / (2 : ℝ) ^ m
      ≤ dickPillichshammerConst *
          ((s : ℝ) * Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + Real.log 2 - Real.log (1 - δ)) /
          (2 : ℝ) ^ m + dickPillichshammerConst * (s : ℝ) / (2 : ℝ) ^ m :=
        add_le_add hmain hs_le
    _ = dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) /
          (2 : ℝ) ^ m := by ring

/-- Square-root companion to `bernsteinThreshold_div_add_le` formulated with
`Real.sqrt ((2 ^ (2 * m) : ℕ) : ℝ)` in the denominator. -/
theorem bernsteinThreshold_div_add_le_div_sqrt {m s : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    bernsteinThreshold ((2 ^ m + 1) ^ s) (s : ℝ) δ / (2 : ℝ) ^ m +
        (s : ℝ) / (2 : ℝ) ^ m ≤
      dickPillichshammerConst *
        ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
          Real.log (1 - δ)) /
        Real.sqrt ((2 ^ (2 * m) : ℕ) : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact bernsteinThreshold_div_add_le hm hδ0 hδ1

end DickPillichshammerBounds

end Papers.arxiv_2509_15877
