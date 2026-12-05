module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter M. Koolen, Muriel Felipe
   Pérez-Ortiz, Tyron Lardy, "A Generalisation of Ville's Inequality to Monotonic Lower Bounds
   and Thresholds", arXiv:2502.16019, https://arxiv.org/abs/2502.16019. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_16019.VilleMonotonic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Ville Bound, Reparametrisation Invariance, and Quadratic Thresholds

This module formalizes Section 3 of Koolen, Pérez-Ortiz, and Lardy,
*A Generalisation of Ville's Inequality to Monotonic Lower Bounds and Thresholds*
(`arXiv:2502.16019v1`), under standard Lean axioms (Appendix A exp-concave dampeners live in
`Papers.arxiv_2502_16019.ExpConcaveDampeners`).

## Main declarations

- `Papers.arxiv_2502_16019.continuousVilleIntegral`,
  `Papers.arxiv_2502_16019.continuousVilleFactor`,
  `Papers.arxiv_2502_16019.ville_continuous_upper_bound`,
  `Papers.arxiv_2502_16019.ville_continuous_upper_bound_nonneg`,
  `Papers.arxiv_2502_16019.ville_continuous_upper_bound_unconditional`.
- `Papers.arxiv_2502_16019.integral_Ioi_deriv_div_comp_of_bijOn`,
  `Papers.arxiv_2502_16019.integral_Ioi_deriv_div_comp_strictMono`,
  `Papers.arxiv_2502_16019.ville_continuous_rhs_comp_of_bijOn`.
- `Papers.arxiv_2502_16019.quadraticThreshold`,
  `Papers.arxiv_2502_16019.monotoneOn_quadraticThreshold`,
  `Papers.arxiv_2502_16019.integral_Ioi_deriv_div_quadraticThreshold`,
  `Papers.arxiv_2502_16019.ville_quadratic_upper_bound`,
  `Papers.arxiv_2502_16019.ville_quadratic_upper_bound_delta`.
- `Papers.arxiv_2502_16019.lintegral_deriv_div_eq_top_of_linear_growth`,
  `Papers.arxiv_2502_16019.continuousVilleFactor_eq_zero_of_linear_growth`,
  `Papers.arxiv_2502_16019.linear_threshold_survival_eq_zero`.

## Source correspondence

From `main.tex` (`arXiv:2502.16019v1`, lines 428–505):
`\label{sec:continuous-bound}`, and Example 3.3.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_16019

/-! ### Continuous Ville integral, survival factor, and stepwise log-product comparison -/

private lemma zero_mem_Ici : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl

private lemma gap_pos_of_monotoneOn {f g : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 < g t + f s := by
  linarith [hf zero_mem_Ici hs hs, hg zero_mem_Ici ht ht]

private lemma deriv_nonneg_of_monotoneOn_Ici {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) : 0 ≤ deriv f t := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact hf.derivWithin_nonneg

private lemma differentiableAt_of_differentiableOn_Ici {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ f t :=
  (hf t ht.le).differentiableAt (Ici_mem_nhds ht)

private lemma aestronglyMeasurable_deriv_div {f g : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Set.Ici 0) :
    AEStronglyMeasurable (fun t ↦ deriv f t / (g t + f t)) (volume.restrict s) :=
  ((measurable_deriv f).aemeasurable.div
    ((aemeasurable_restrict_of_monotoneOn hs (hg.mono hsub)).add
      (aemeasurable_restrict_of_monotoneOn hs (hf.mono hsub)))).aestronglyMeasurable

/-- Extended non-negative improper Lebesgue integral
`∫⁻ t in Set.Ioi 0, ENNReal.ofReal (deriv f t / (g t + f t))` governing the continuous Ville
relaxation, taking value `⊤` whenever the improper integral diverges to `+∞`. -/
noncomputable def continuousVilleIntegral (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (deriv f t / (g t + f t))

theorem continuousVilleIntegral_def (f g : ℝ → ℝ) :
    continuousVilleIntegral f g =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (deriv f t / (g t + f t)) := rfl

@[simp, grind =]
theorem continuousVilleIntegral_apply (f g : ℝ → ℝ) :
    continuousVilleIntegral f g =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (deriv f t / (g t + f t)) := rfl

/-- Continuous-time exponential survival lower bound `exp(-∫_0^∞ f'(t) / (g(t) + f(t)) dt)`,
evaluating to `0` when `continuousVilleIntegral f g = ⊤` and to
`Real.exp (-∫ t in Set.Ioi 0, deriv f t / (g t + f t))` when the integrand is integrable. -/
noncomputable def continuousVilleFactor (f g : ℝ → ℝ) : ℝ :=
  if continuousVilleIntegral f g = ⊤ then 0 else Real.exp (-(continuousVilleIntegral f g).toReal)

theorem continuousVilleFactor_def (f g : ℝ → ℝ) :
    continuousVilleFactor f g =
      if continuousVilleIntegral f g = ⊤ then 0
      else Real.exp (-(continuousVilleIntegral f g).toReal) := rfl

/-- `continuousVilleFactor f g` always lies in `[0, 1]`. -/
theorem continuousVilleFactor_mem_Icc (f g : ℝ → ℝ) :
    continuousVilleFactor f g ∈ Set.Icc (0 : ℝ) 1 := by
  rw [continuousVilleFactor_def]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

/-- Under `MonotoneOn f (Set.Ici 0)`, `MonotoneOn g (Set.Ici 0)`, and `-f 0 < g 0`, integrability
of `t ↦ deriv f t / (g t + f t)` on `(0, ∞)` is equivalent to `continuousVilleIntegral f g ≠ ⊤`. -/
theorem integrableOn_deriv_div_iff_continuousVilleIntegral_ne_top {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0) :
    IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0) ↔
      continuousVilleIntegral f g ≠ ⊤ := by
  have hmeas := aestronglyMeasurable_deriv_div hf hg
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) Ioi_subset_Ici_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t ↦ deriv f t / (g t + f t) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with t ht
    exact div_nonneg (deriv_nonneg_of_monotoneOn_Ici hf ht)
      (gap_pos_of_monotoneOn hf hg hfg0 ht.le ht.le).le
  rw [IntegrableOn, Integrable, and_iff_right hmeas, hasFiniteIntegral_iff_ofReal hnn,
    continuousVilleIntegral_def, lt_top_iff_ne_top]

/-- Under `IntegrableOn`, `continuousVilleIntegral f g` equals `ENNReal.ofReal` of the Bochner
integral. -/
theorem continuousVilleIntegral_eq_ofReal_integral {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0)
    (hint : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0)) :
    continuousVilleIntegral f g =
      ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t)) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t ↦ deriv f t / (g t + f t) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with t ht
    exact div_nonneg (deriv_nonneg_of_monotoneOn_Ici hf ht)
      (gap_pos_of_monotoneOn hf hg hfg0 ht.le ht.le).le
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm

/-- Under `IntegrableOn`, `continuousVilleFactor f g` equals
`Real.exp (-∫ t in Set.Ioi 0, deriv f t / (g t + f t))`. -/
theorem continuousVilleFactor_eq_exp_neg_integral {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0)
    (hint : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0)) :
    continuousVilleFactor f g =
      Real.exp (-∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t)) := by
  have hne := (integrableOn_deriv_div_iff_continuousVilleIntegral_ne_top hf hg hfg0).mp hint
  have hint_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t) :=
    setIntegral_nonneg (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) fun t ht ↦
      div_nonneg (deriv_nonneg_of_monotoneOn_Ici hf ht)
        (gap_pos_of_monotoneOn hf hg hfg0 ht.le ht.le).le
  rw [continuousVilleFactor_def, ite_eq_right hne,
    continuousVilleIntegral_eq_ofReal_integral hf hg hfg0 hint, ENNReal.toReal_ofReal hint_nn]

/-- When `continuousVilleIntegral f g = ⊤`, `continuousVilleFactor f g = 0`. -/
theorem continuousVilleFactor_eq_zero_of_eq_top {f g : ℝ → ℝ}
    (htop : continuousVilleIntegral f g = ⊤) : continuousVilleFactor f g = 0 := by
  rw [continuousVilleFactor_def, ite_eq_left htop]

/-- When `t ↦ deriv f t / (g t + f t)` is not integrable on `(0, ∞)`,
`continuousVilleFactor f g = 0`. -/
theorem continuousVilleFactor_eq_zero_of_not_integrableOn {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0)
    (hnot : ¬ IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0)) :
    continuousVilleFactor f g = 0 :=
  continuousVilleFactor_eq_zero_of_eq_top <| by
    by_contra hne
    exact hnot ((integrableOn_deriv_div_iff_continuousVilleIntegral_ne_top hf hg hfg0).mpr hne)

/-- On any interval `[a, b] ⊆ [0, ∞)`, `t ↦ deriv f t / (g t + f t)` is interval integrable when
`f` is monotone and differentiable on `[0, ∞)`, `g` is monotone on `[0, ∞)`, and `-f 0 < g 0`. -/
theorem intervalIntegrable_deriv_div_on_Icc {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ deriv f t / (g t + f t)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hsub_cc : Set.Icc a b ⊆ Set.Ici 0 := fun x hx ↦ ha.trans hx.1
  have hsub_oc : Set.Ioc a b ⊆ Set.Ici 0 := fun x hx ↦ ha.trans hx.1.le
  have hf_int : IntegrableOn (deriv f) (Set.Ioc a b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg (hf_diff.continuousOn.mono hsub_cc)
      (fun x hx ↦ (differentiableAt_of_differentiableOn_Ici hf_diff (ha.trans_lt hx.1)).hasDerivAt)
      (fun x hx ↦ deriv_nonneg_of_monotoneOn_Ici hf (ha.trans_lt hx.1))
  have hc_pos : 0 < g 0 + f 0 := by linarith
  refine (hf_int.div_const (g 0 + f 0)).mono'
    (aestronglyMeasurable_deriv_div hf hg measurableSet_Ioc hsub_oc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ha.trans_lt ht.1
  have hdf : 0 ≤ deriv f t := deriv_nonneg_of_monotoneOn_Ici hf ht0
  have hden : g 0 + f 0 ≤ g t + f t :=
    add_le_add (hg zero_mem_Ici ht0.le ht0.le) (hf zero_mem_Ici ht0.le ht0.le)
  rw [Real.norm_of_nonneg (div_nonneg hdf (hc_pos.trans_le hden).le)]
  exact div_le_div_of_nonneg_left hdf hc_pos hden

/-- Exact Fundamental Theorem of Calculus identity on `[k, k + 1]` for any differentiable monotone
`f` on `[0, ∞)` (requiring no continuity hypothesis on `deriv f`):
`∫ t in k..(k + 1), deriv f t / (c + f t) = -Real.log (1 - (f (k + 1) - f k) / (c + f (k + 1)))`. -/
theorem integral_deriv_div_const_add_eq_neg_log {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    {c : ℝ} {k : ℕ} (hck : 0 < c + f k) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), deriv f t / (c + f t) =
      -Real.log (1 - (f ((k : ℝ) + 1) - f k) / (c + f ((k : ℝ) + 1))) := by
  let a : ℝ := k
  let b : ℝ := (k : ℝ) + 1
  have ha0 : 0 ≤ a := Nat.cast_nonneg k
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun t ht ↦ ha0.trans ht.1
  have hpos_on : ∀ t ∈ Set.Icc a b, 0 < c + f t := fun t ht ↦ by
    linarith [hf ha0 (ha0.trans ht.1) ht.1]
  let F : ℝ → ℝ := fun t ↦ Real.log (c + f t)
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    (continuousOn_const.add (hf_diff.continuousOn.mono hsub)).log fun t ht ↦ (hpos_on t ht).ne'
  have hF_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt F (deriv f t / (c + f t)) t := fun t ht ↦ by
    have hdf := (differentiableAt_of_differentiableOn_Ici hf_diff (ha0.trans_lt ht.1)).hasDerivAt
    exact (hdf.const_add c).log (hpos_on t (Ioo_subset_Icc_self ht)).ne'
  have hF'_nn : ∀ t ∈ Set.Ioo a b, 0 ≤ deriv f t / (c + f t) := fun t ht ↦
    div_nonneg (deriv_nonneg_of_monotoneOn_Ici hf (ha0.trans_lt ht.1))
      (hpos_on t (Ioo_subset_Icc_self ht)).le
  have hF'_int : IntervalIntegrable (fun t ↦ deriv f t / (c + f t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv hF'_nn)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv hF'_int]
  have hpb : 0 < c + f b := hpos_on b (right_mem_Icc.mpr hab)
  have hquot : 1 - (f b - f a) / (c + f b) = (c + f a) / (c + f b) := by
    have hne : c + f b ≠ 0 := hpb.ne'
    field_simp; ring
  rw [hquot, Real.log_div hck.ne' hpb.ne']
  dsimp [F, a, b]; ring

/-- Stepwise integral-logarithm inequality on `[k, k + 1]`:
`-∫ t in k..(k + 1), deriv f t / (g t + f t) ≤ Real.log (1 - p_k)`. -/
theorem neg_integral_deriv_div_le_log_one_sub {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0) (k : ℕ) :
    -(∫ t in (k : ℝ)..((k : ℝ) + 1), deriv f t / (g t + f t)) ≤
      Real.log (1 - (f ((k : ℝ) + 1) - f k) / (g ((k : ℝ) + 1) + f ((k : ℝ) + 1))) := by
  let a : ℝ := k
  let b : ℝ := (k : ℝ) + 1
  have ha0 : 0 ≤ a := Nat.cast_nonneg k
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb0 : 0 ≤ b := ha0.trans hab
  have hck : 0 < g b + f a := gap_pos_of_monotoneOn hf hg hfg0 ha0 hb0
  have hgb0 : -f 0 < g b := by linarith [gap_pos_of_monotoneOn hf hg hfg0 le_rfl hb0]
  have hint1 := intervalIntegrable_deriv_div_on_Icc hf hf_diff hg hfg0 ha0 hab
  have hint2 := intervalIntegrable_deriv_div_on_Icc hf hf_diff (monotoneOn_const (c := g b))
    hgb0 ha0 hab
  have hle : ∫ t in a..b, deriv f t / (g b + f t) ≤ ∫ t in a..b, deriv f t / (g t + f t) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_mono_on hint2.1 hint1.1 measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := ha0.trans_lt ht.1
    exact div_le_div_of_nonneg_left (deriv_nonneg_of_monotoneOn_Ici hf ht0)
      (gap_pos_of_monotoneOn hf hg hfg0 ht0.le ht0.le) (add_le_add_left (hg ht0.le hb0 ht.2) (f t))
  have heq := integral_deriv_div_const_add_eq_neg_log hf hf_diff hck
  dsimp [a, b] at hle ⊢
  linarith

/-- Finite-horizon exponential lower bound on the discrete partial products. -/
theorem exp_neg_intervalIntegral_le_prod_range {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0) (N : ℕ) :
    Real.exp (-(∫ t in (0 : ℝ)..(N : ℝ), deriv f t / (g t + f t))) ≤
      ∏ k ∈ Finset.range N,
        (g ((k + 1 : ℕ) : ℝ) + f k) / (g ((k + 1 : ℕ) : ℝ) + f ((k + 1 : ℕ) : ℝ)) := by
  have hlog_le : -(∫ t in (0 : ℝ)..(N : ℝ), deriv f t / (g t + f t)) ≤
      ∑ k ∈ Finset.range N, Real.log
        ((g ((k + 1 : ℕ) : ℝ) + f k) / (g ((k + 1 : ℕ) : ℝ) + f ((k + 1 : ℕ) : ℝ))) := by
    induction N with
    | zero => simp
    | succ n ih =>
      have hint_0n := intervalIntegrable_deriv_div_on_Icc hf hf_diff hg hfg0 le_rfl
        (Nat.cast_nonneg n)
      have hint_n1 := intervalIntegrable_deriv_div_on_Icc hf hf_diff hg hfg0 (Nat.cast_nonneg n)
        (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_0n hint_n1, neg_add,
        Finset.sum_range_succ]
      refine add_le_add ih ?_
      have hstep := neg_integral_deriv_div_le_log_one_sub hf hf_diff hg hfg0 n
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      have hden : g ((n : ℝ) + 1) + f ((n : ℝ) + 1) ≠ 0 :=
        (gap_pos_of_monotoneOn hf hg hfg0 (by positivity) (by positivity)).ne'
      have hrew : 1 - (f ((n : ℝ) + 1) - f n) / (g ((n : ℝ) + 1) + f ((n : ℝ) + 1)) =
          (g ((n : ℝ) + 1) + f n) / (g ((n : ℝ) + 1) + f ((n : ℝ) + 1)) := by
        field_simp; ring
      rw [hcast]; rwa [hrew] at hstep
  have hpos : ∀ k ∈ Finset.range N,
      0 < (g ((k + 1 : ℕ) : ℝ) + f k) / (g ((k + 1 : ℕ) : ℝ) + f ((k + 1 : ℕ) : ℝ)) :=
    fun k _ ↦ div_pos (gap_pos_of_monotoneOn hf hg hfg0 (Nat.cast_nonneg k) (Nat.cast_nonneg _))
      (gap_pos_of_monotoneOn hf hg hfg0 (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [← Real.log_prod fun k hk ↦ (hpos k hk).ne'] at hlog_le
  exact (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log (Finset.prod_pos hpos))

private lemma monotone_nat_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) :
    Monotone (fun n : ℕ ↦ f n) :=
  fun i j hij ↦ hf (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Nat.cast_le.mpr hij)

/-- Under `IntegrableOn`, `floorHuggerSurvival` at `0` is bounded below by
`Real.exp (-∫ t in Set.Ioi 0, deriv f t / (g t + f t))`. -/
theorem exp_neg_integral_Ioi_le_floorHuggerSurvival {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0)
    (hint : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0)) :
    Real.exp (-(∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t))) ≤
      floorHuggerSurvival (fun n : ℕ ↦ f n) (fun n : ℕ ↦ g n) 0 := by
  have hfd := monotone_nat_of_monotoneOn hf
  have hgd := monotone_nat_of_monotoneOn hg
  have hfgd0 : -f (0 : ℕ) < g (0 : ℕ) := by simpa using hfg0
  have htend_int : Tendsto
      (fun N : ℕ ↦ Real.exp (-(∫ t in (0 : ℝ)..(N : ℝ), deriv f t / (g t + f t))))
      atTop (𝓝 (Real.exp (-(∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t))))) :=
    (Real.continuous_exp.tendsto _).comp
      ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_natCast_atTop_atTop).neg)
  have htend_prod := (tendsto_prod_range_floorHuggerSurvival hfd hgd hfgd0 0).congr fun N ↦
    Finset.prod_congr rfl fun k _ ↦ by
      rw [Nat.zero_add, one_sub_floorHuggerJumpProb hfd hgd hfgd0 k]
  exact le_of_tendsto_of_tendsto htend_int htend_prod
    (Eventually.of_forall (exp_neg_intervalIntegral_le_prod_range hf hf_diff hg hfg0))

/-- Unconditional lower bound `continuousVilleFactor f g ≤ floorHuggerSurvival ... 0`. -/
theorem continuousVilleFactor_le_floorHuggerSurvival {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0) :
    continuousVilleFactor f g ≤ floorHuggerSurvival (fun n : ℕ ↦ f n) (fun n : ℕ ↦ g n) 0 := by
  by_cases hint : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0)
  · rw [continuousVilleFactor_eq_exp_neg_integral hf hg hfg0 hint]
    exact exp_neg_integral_Ioi_le_floorHuggerSurvival hf hf_diff hg hfg0 hint
  · rw [continuousVilleFactor_eq_zero_of_not_integrableOn hf hg hfg0 hint]
    exact (floorHuggerSurvival_mem_Icc (monotone_nat_of_monotoneOn hf)
      (monotone_nat_of_monotoneOn hg) (by simpa using hfg0) 0).1

/-- Almost-everywhere unconditional continuous Ville upper bound via `continuousVilleFactor`. -/
theorem ville_continuous_upper_bound_unconditional_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0)
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, (fun _ ↦ -f n) ≤ᵐ[P] M n) (hM0_le : ∫ ω, M 0 ω ∂P ≤ g 0) :
    P.real {ω | ∃ n : ℕ, g n ≤ M n ω} ≤
      1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) * continuousVilleFactor f g := by
  have hfd := monotone_nat_of_monotoneOn hf
  have hgd := monotone_nat_of_monotoneOn hg
  have hfgd0 : -f (0 : ℕ) < g (0 : ℕ) := by simpa using hfg0
  have hdisc := ville_monotonic_upper_bound_ae hfd hgd hfgd0 hM hM_low
  rw [← floorHuggerSurvival_zero_eq_tprod hfd hgd hfgd0, Nat.cast_zero] at hdisc
  have hmul := mul_le_mul_of_nonneg_left
    (continuousVilleFactor_le_floorHuggerSurvival hf hf_diff hg hfg0)
    (div_nonneg (sub_nonneg.mpr hM0_le) (by linarith : 0 ≤ g 0 + f 0))
  linarith

/-- **Unconditional continuous Ville upper bound** (extended-integral form). -/
theorem ville_continuous_upper_bound_unconditional {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0)
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, ∀ ω, -f n ≤ M n ω) (hM0_le : ∫ ω, M 0 ω ∂P ≤ g 0) :
    P.real {ω | ∃ n : ℕ, g n ≤ M n ω} ≤
      1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) * continuousVilleFactor f g :=
  ville_continuous_upper_bound_unconditional_ae hf hf_diff hg hfg0 hM
    (fun n ↦ Eventually.of_forall (hM_low n)) hM0_le

/-- Almost-everywhere continuous Ville upper bound in Bochner-integral form. -/
theorem ville_continuous_upper_bound_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0)
    (hint : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0))
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, (fun _ ↦ -f n) ≤ᵐ[P] M n) (hM0_le : ∫ ω, M 0 ω ∂P ≤ g 0) :
    P.real {ω | ∃ n : ℕ, g n ≤ M n ω} ≤
      1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) *
        Real.exp (-(∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t))) := by
  rw [← continuousVilleFactor_eq_exp_neg_integral hf hg hfg0 hint]
  exact ville_continuous_upper_bound_unconditional_ae hf hf_diff hg hfg0 hM hM_low hM0_le

/-- **Continuous Ville inequality** (Bochner-integral form): under `IntegrableOn` on `(0, ∞)`, any
supermartingale `M` bounded below by `-f(n)` with `∫ ω, M 0 ω ∂P ≤ g 0` obeys
`P.real {ω | ∃ n, g n ≤ M n ω} ≤ 1 - (g 0 - ∫ M 0) / (g 0 + f 0) * exp(-∫_{0}^∞ f' / (g + f))`. -/
theorem ville_continuous_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0)
    (hint : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0))
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, ∀ ω, -f n ≤ M n ω) (hM0_le : ∫ ω, M 0 ω ∂P ≤ g 0) :
    P.real {ω | ∃ n : ℕ, g n ≤ M n ω} ≤
      1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) *
        Real.exp (-(∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t))) :=
  ville_continuous_upper_bound_ae hf hf_diff hg hfg0 hint hM
    (fun n ↦ Eventually.of_forall (hM_low n)) hM0_le

/-- Continuous Ville upper bound with `(∫ ω, M 0 ω ∂P) ∈ Set.Icc (-f 0) (g 0)` and `[0, 1]` range
certificate. -/
theorem ville_continuous_upper_bound_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0)
    (hint : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0))
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, ∀ ω, -f n ≤ M n ω)
    (hM0 : (∫ ω, M 0 ω ∂P) ∈ Set.Icc (-f 0) (g 0)) :
    P.real {ω | ∃ n : ℕ, g n ≤ M n ω} ≤
        1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) *
          Real.exp (-(∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t))) ∧
      1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) *
          Real.exp (-(∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t))) ∈ Set.Icc 0 1 := by
  refine ⟨ville_continuous_upper_bound hf hf_diff hg hfg0 hint hM hM_low hM0.2, ?_⟩
  rw [← continuousVilleFactor_eq_exp_neg_integral hf hg hfg0 hint]
  have hden : 0 < g 0 + f 0 := by linarith
  have hfac := continuousVilleFactor_mem_Icc f g
  have hdiv_le : (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) ≤ 1 :=
    (div_le_one hden).mpr (by linarith [hM0.1])
  have hprod_le : (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) * continuousVilleFactor f g ≤ 1 :=
    (mul_le_mul hdiv_le hfac.2 hfac.1 zero_le_one).trans_eq (one_mul 1)
  exact ⟨sub_nonneg.mpr hprod_le,
    sub_le_self 1 (mul_nonneg (div_nonneg (sub_nonneg.mpr hM0.2) hden.le) hfac.1)⟩

/-- Specialization of `ville_continuous_upper_bound` to non-negative curves `f, g : ℝ_+ → ℝ_+`. -/
theorem ville_continuous_upper_bound_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f g : ℝ → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hg_nn : ∀ t ≥ 0, 0 ≤ g t)
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0)
    (hint : IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0))
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, ∀ ω, -f n ≤ M n ω)
    (hM0 : (∫ ω, M 0 ω ∂P) ∈ Set.Icc (-f 0) (g 0)) :
    (∀ t ≥ 0, 0 ≤ f t ∧ 0 ≤ g t) ∧
      P.real {ω | ∃ n : ℕ, g n ≤ M n ω} ≤
        1 - (g 0 - ∫ ω, M 0 ω ∂P) / (g 0 + f 0) *
          Real.exp (-(∫ t in Set.Ioi (0 : ℝ), deriv f t / (g t + f t))) :=
  ⟨fun t ht ↦ ⟨hf_nn t ht, hg_nn t ht⟩,
    ville_continuous_upper_bound hf hf_diff hg hfg0 hint hM hM_low hM0.2⟩

/-! ### Invariance under increasing differentiable time reparametrisations -/

private lemma apply_zero_eq_zero_of_monotoneOn_bijOn {φ : ℝ → ℝ}
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ_bij : Set.BijOn φ (Set.Ici 0) (Set.Ici 0)) :
    φ 0 = 0 := by
  obtain ⟨t₀, ht₀, hφt₀⟩ := hφ_bij.surjOn zero_mem_Ici
  have h0 : 0 ≤ φ 0 := hφ_bij.mapsTo zero_mem_Ici
  have hle : φ 0 ≤ φ t₀ := hφ_mono zero_mem_Ici ht₀ ht₀
  linarith

private lemma image_Ioi_zero_of_monotoneOn_bijOn {φ : ℝ → ℝ}
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ_bij : Set.BijOn φ (Set.Ici 0) (Set.Ici 0)) :
    φ '' Set.Ioi 0 = Set.Ioi (0 : ℝ) := by
  have h0 := apply_zero_eq_zero_of_monotoneOn_bijOn hφ_mono hφ_bij
  have hstrict := hφ_mono.strictMonoOn_of_injOn hφ_bij.injOn
  ext u; simp only [Set.mem_image, Set.mem_Ioi]
  refine ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ h0 ▸ hstrict zero_mem_Ici ht.le ht, fun hu ↦ ?_⟩
  obtain ⟨t, ht, htu⟩ := hφ_bij.surjOn hu.le
  exact ⟨t, lt_of_le_of_ne ht (fun hr ↦ hu.ne' (htu.symm.trans (hr ▸ h0))), htu⟩

private lemma deriv_div_comp_eq_of_bijOn {f g φ : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ_bij : Set.BijOn φ (Set.Ici 0) (Set.Ici 0))
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ici 0)) {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (f ∘ φ) t / (g (φ t) + f (φ t)) =
      deriv φ t * (deriv f (φ t) / (g (φ t) + f (φ t))) := by
  have himg := image_Ioi_zero_of_monotoneOn_bijOn hφ_mono hφ_bij
  have hφt_pos : 0 < φ t := by
    change φ t ∈ Set.Ioi (0 : ℝ); rw [← himg]; exact Set.mem_image_of_mem φ ht
  rw [deriv_comp t (differentiableAt_of_differentiableOn_Ici hf_diff hφt_pos)
    (differentiableAt_of_differentiableOn_Ici hφ_diff ht)]
  ring

/-- Time-reparametrisation invariance of `continuousVilleIntegral`. -/
theorem continuousVilleIntegral_comp_of_bijOn {f g φ : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ_bij : Set.BijOn φ (Set.Ici 0) (Set.Ici 0))
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ici 0)) :
    continuousVilleIntegral (f ∘ φ) (g ∘ φ) = continuousVilleIntegral f g := by
  have hs_meas : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  have himg := image_Ioi_zero_of_monotoneOn_bijOn hφ_mono hφ_bij
  have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hs_meas
    (fun t ht ↦ (differentiableAt_of_differentiableOn_Ici hφ_diff ht).hasDerivAt.hasDerivWithinAt)
    (hφ_mono.mono Ioi_subset_Ici_self) (fun t ↦ ENNReal.ofReal (deriv f t / (g t + f t)))
  rw [himg] at hcov
  rw [continuousVilleIntegral_def, continuousVilleIntegral_def, hcov]
  refine setLIntegral_congr_fun hs_meas fun t ht ↦ ?_
  dsimp only [Function.comp_apply]
  rw [deriv_div_comp_eq_of_bijOn hf_diff hφ_mono hφ_bij hφ_diff ht,
    ENNReal.ofReal_mul (deriv_nonneg_of_monotoneOn_Ici hφ_mono ht)]

/-- Time-reparametrisation invariance of `continuousVilleFactor`. -/
theorem continuousVilleFactor_comp_of_bijOn {f g φ : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ_bij : Set.BijOn φ (Set.Ici 0) (Set.Ici 0))
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ici 0)) :
    continuousVilleFactor (f ∘ φ) (g ∘ φ) = continuousVilleFactor f g := by
  simp only [continuousVilleFactor_def,
    continuousVilleIntegral_comp_of_bijOn hf_diff hφ_mono hφ_bij hφ_diff]

/-- Integrability preservation under increasing differentiable bijections of `[0, ∞)`. -/
theorem integrableOn_deriv_div_comp_iff_of_bijOn {f g φ : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ_bij : Set.BijOn φ (Set.Ici 0) (Set.Ici 0))
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ici 0)) :
    IntegrableOn (fun t ↦ deriv (f ∘ φ) t / (g (φ t) + f (φ t))) (Set.Ioi 0) ↔
      IntegrableOn (fun u ↦ deriv f u / (g u + f u)) (Set.Ioi 0) := by
  have hs_meas : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  have himg := image_Ioi_zero_of_monotoneOn_bijOn hφ_mono hφ_bij
  have hcov := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn (F := ℝ) hs_meas
    (fun t ht ↦ (differentiableAt_of_differentiableOn_Ici hφ_diff ht).hasDerivAt.hasDerivWithinAt)
    (hφ_mono.mono Ioi_subset_Ici_self) (fun u ↦ deriv f u / (g u + f u))
  rw [himg] at hcov
  rw [hcov]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) hs_meas
  rw [smul_eq_mul, ← deriv_div_comp_eq_of_bijOn hf_diff hφ_mono hφ_bij hφ_diff ht]

/-- Time-reparametrisation invariance of the improper Bochner integral on `(0, ∞)`. -/
theorem integral_Ioi_deriv_div_comp_of_bijOn {f g φ : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ_bij : Set.BijOn φ (Set.Ici 0) (Set.Ici 0))
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ici 0)) :
    (∫ t in Set.Ioi (0 : ℝ), deriv (f ∘ φ) t / (g (φ t) + f (φ t))) =
      ∫ u in Set.Ioi (0 : ℝ), deriv f u / (g u + f u) := by
  have hs_meas : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  have himg := image_Ioi_zero_of_monotoneOn_bijOn hφ_mono hφ_bij
  have hcov := integral_image_eq_integral_deriv_smul_of_monotoneOn (F := ℝ) hs_meas
    (fun t ht ↦ (differentiableAt_of_differentiableOn_Ici hφ_diff ht).hasDerivAt.hasDerivWithinAt)
    (hφ_mono.mono Ioi_subset_Ici_self) (fun u ↦ deriv f u / (g u + f u))
  rw [himg] at hcov
  rw [hcov]
  refine setIntegral_congr_fun hs_meas fun t ht ↦ ?_
  rw [smul_eq_mul, ← deriv_div_comp_eq_of_bijOn hf_diff hφ_mono hφ_bij hφ_diff ht]

/-- Invariance of the entire continuous Ville right-hand side under increasing bijections. -/
theorem ville_continuous_rhs_comp_of_bijOn {f g φ : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ_bij : Set.BijOn φ (Set.Ici 0) (Set.Ici 0))
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ici 0)) (m : ℝ) :
    1 - ((g ∘ φ) 0 - m) / ((g ∘ φ) 0 + (f ∘ φ) 0) * continuousVilleFactor (f ∘ φ) (g ∘ φ) =
      1 - (g 0 - m) / (g 0 + f 0) * continuousVilleFactor f g := by
  simp only [Function.comp_apply, apply_zero_eq_zero_of_monotoneOn_bijOn hφ_mono hφ_bij,
    continuousVilleFactor_comp_of_bijOn hf_diff hφ_mono hφ_bij hφ_diff]

/-- Strictly increasing filter-limit criterion for time-reparametrisation invariance. -/
theorem integral_Ioi_deriv_div_comp_strictMono {f g φ : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hφ_strict : StrictMonoOn φ (Set.Ici 0)) (hφ_diff : DifferentiableOn ℝ φ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hφ_top : Tendsto φ atTop atTop) (m : ℝ) :
    Set.BijOn φ (Set.Ici 0) (Set.Ici 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), deriv (f ∘ φ) t / (g (φ t) + f (φ t))) =
        (∫ u in Set.Ioi (0 : ℝ), deriv f u / (g u + f u)) ∧
      1 - (g (φ 0) - m) / (g (φ 0) + f (φ 0)) *
          Real.exp (-(∫ t in Set.Ioi (0 : ℝ), deriv (f ∘ φ) t / (g (φ t) + f (φ t)))) =
        1 - (g 0 - m) / (g 0 + f 0) *
          Real.exp (-(∫ u in Set.Ioi (0 : ℝ), deriv f u / (g u + f u))) := by
  have hbij : Set.BijOn φ (Set.Ici 0) (Set.Ici 0) := by
    refine ⟨fun t ht ↦ ?_, hφ_strict.injOn, ?_⟩
    · change 0 ≤ φ t; rw [← hφ0]; exact hφ_strict.monotoneOn zero_mem_Ici ht ht
    · have hsub : Set.Ici (φ 0) ⊆ φ '' Set.Ici 0 :=
        IsPreconnected.intermediate_value_Ici isPreconnected_Ici zero_mem_Ici
          (le_principal_iff.mpr (Ici_mem_atTop 0)) hφ_diff.continuousOn hφ_top
      rwa [hφ0] at hsub
  have hint_eq : (∫ t in Set.Ioi (0 : ℝ), deriv (f ∘ φ) t / (g (φ t) + f (φ t))) =
      ∫ u in Set.Ioi (0 : ℝ), deriv f u / (g u + f u) :=
    integral_Ioi_deriv_div_comp_of_bijOn (g := g) hf_diff hφ_strict.monotoneOn hbij hφ_diff
  exact ⟨hbij, hint_eq, by rw [hφ0, hint_eq]⟩

/-! ### Quadratic threshold family -/

/-- For monotone `f` on `[0, ∞)`, `Tendsto f atTop atTop` is equivalent to
`Tendsto (fun n : ℕ ↦ f n) atTop atTop`. -/
theorem tendsto_atTop_iff_nat_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) :
    Tendsto f atTop atTop ↔ Tendsto (fun n : ℕ ↦ f n) atTop atTop := by
  refine ⟨fun h ↦ h.comp tendsto_natCast_atTop_atTop, fun h ↦ tendsto_atTop.mpr fun B ↦ ?_⟩
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp h B).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (N : ℝ)] with t ht
  exact (hN N le_rfl).trans (hf (Nat.cast_nonneg N) ((Nat.cast_nonneg N).trans ht) ht)

/-- Quadratic threshold `g(t) = (a f(t) + b)^2 - f(t)` paired with a lower-bound curve `f`. -/
def quadraticThreshold (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (a * f t + b) ^ 2 - f t

theorem quadraticThreshold_def (a b : ℝ) (f : ℝ → ℝ) :
    quadraticThreshold a b f = fun t ↦ (a * f t + b) ^ 2 - f t := rfl

@[simp, grind =]
theorem quadraticThreshold_apply (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    quadraticThreshold a b f t = (a * f t + b) ^ 2 - f t := rfl

/-- Whenever `f` is non-decreasing on `[0, ∞)` with `0 ≤ f 0` and `1 ≤ 2 * a * b`,
`quadraticThreshold a b f` is non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_quadraticThreshold {a b : ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf0 : 0 ≤ f 0) (hab : 1 ≤ 2 * a * b) :
    MonotoneOn (quadraticThreshold a b f) (Set.Ici 0) := by
  intro s hs t ht hst
  have hfs0 : 0 ≤ f s := hf0.trans (hf zero_mem_Ici hs hs)
  have hft0 : 0 ≤ f t := hf0.trans (hf zero_mem_Ici ht ht)
  have hdiff : quadraticThreshold a b f t - quadraticThreshold a b f s =
      (f t - f s) * (a ^ 2 * (f s + f t) + (2 * a * b - 1)) := by
    simp only [quadraticThreshold_apply]; ring
  have hnn : 0 ≤ (f t - f s) * (a ^ 2 * (f s + f t) + (2 * a * b - 1)) :=
    mul_nonneg (sub_nonneg.mpr (hf hs ht hst))
      (add_nonneg (mul_nonneg (sq_nonneg a) (add_nonneg hfs0 hft0)) (by linarith))
  linarith

/-- Positivity of `quadraticThreshold a b f` on `[0, ∞)` when `f 0 = 0` and `1 ≤ 2 * a * b`. -/
theorem quadraticThreshold_pos {a b : ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0) (hab : 1 ≤ 2 * a * b)
    {t : ℝ} (ht : 0 ≤ t) : 0 < quadraticThreshold a b f t := by
  have hb_ne : b ≠ 0 := by intro hb0; rw [hb0, mul_zero] at hab; linarith
  have h0_pos : 0 < quadraticThreshold a b f 0 := by
    simp only [quadraticThreshold_apply, hf0, mul_zero, zero_add, sub_zero]
    exact sq_pos_of_ne_zero hb_ne
  exact h0_pos.trans_le (monotoneOn_quadraticThreshold hf hf0.symm.le hab zero_mem_Ici ht ht)

/-- Integrability and exact evaluation of the improper continuous Ville integral for
`quadraticThreshold`:
`∫ t in Set.Ioi 0, deriv f t / (quadraticThreshold a b f t + f t) = 1 / (a * b)`. -/
theorem integral_Ioi_deriv_div_quadraticThreshold {a b : ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf0 : f 0 = 0) (hf_lim : Tendsto f atTop atTop) (hab : 1 ≤ 2 * a * b) :
    IntegrableOn (fun t ↦ deriv f t / (quadraticThreshold a b f t + f t)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), deriv f t / (quadraticThreshold a b f t + f t)) = 1 / (a * b) ∧
      -(∫ t in Set.Ioi (0 : ℝ), deriv f t / (quadraticThreshold a b f t + f t)) = -1 / (a * b) := by
  have ha_ne : a ≠ 0 := by intro ha0; rw [ha0, mul_zero, zero_mul] at hab; linarith
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha_ne
  let Φ : ℝ → ℝ := fun t ↦ -(a * (a * f t + b))⁻¹
  have hden_pos : ∀ t ≥ 0, 0 < a * (a * f t + b) := fun t ht ↦ by
    have hft : 0 ≤ f t := by rw [← hf0]; exact hf zero_mem_Ici ht ht
    have h1 : 0 ≤ a ^ 2 * f t := mul_nonneg (sq_nonneg a) hft
    nlinarith
  have hcont : ContinuousWithinAt Φ (Set.Ici 0) 0 :=
    ((continuousWithinAt_const.mul
      ((continuousWithinAt_const.mul (hf_diff.continuousOn 0 zero_mem_Ici)).add
        continuousWithinAt_const)).inv₀ (hden_pos 0 le_rfl).ne').neg
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt Φ (deriv f t / (quadraticThreshold a b f t + f t)) t := fun t ht ↦ by
    have hdf := (differentiableAt_of_differentiableOn_Ici hf_diff ht).hasDerivAt
    have hlin : HasDerivAt (fun u ↦ a * (a * f u + b)) (a ^ 2 * deriv f t) t := by
      convert ((hdf.const_mul a).add_const b).const_mul a using 1; ring
    have hinv : HasDerivAt Φ (-(-(a ^ 2 * deriv f t) / (a * (a * f t + b)) ^ 2)) t :=
      (hlin.inv (hden_pos t ht.le).ne').neg
    refine hinv.congr_deriv ?_
    simp only [quadraticThreshold_apply, sub_add_cancel]
    have hne : a * f t + b ≠ 0 := fun h0 ↦ (hden_pos t ht.le).ne' (by rw [h0, mul_zero])
    field_simp
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ deriv f t / (quadraticThreshold a b f t + f t) := fun t ht ↦ by
    simp only [quadraticThreshold_apply, sub_add_cancel]
    exact div_nonneg (deriv_nonneg_of_monotoneOn_Ici hf ht) (sq_nonneg _)
  have hlim_den : Tendsto (fun t ↦ a * (a * f t + b)) atTop atTop := by
    have heq : (fun t ↦ a * (a * f t + b)) = fun t ↦ a ^ 2 * f t + a * b := by ext t; ring
    rw [heq]
    exact (hf_lim.const_mul_atTop ha2_pos).atTop_add tendsto_const_nhds
  have hlim_Φ : Tendsto Φ atTop (𝓝 0) := by
    have h0 : Tendsto (fun t ↦ (a * (a * f t + b))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlim_den
    simpa only [Φ, neg_zero] using h0.neg
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim_Φ
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim_Φ
  have h0 : 0 - Φ 0 = 1 / (a * b) := by simp [Φ, hf0, one_div]
  rw [h0] at heval
  exact ⟨hint, heval, by rw [heval, neg_div]⟩

/-- Integrability projection for `quadraticThreshold`. -/
theorem integrableOn_deriv_div_quadraticThreshold {a b : ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf0 : f 0 = 0) (hf_lim : Tendsto f atTop atTop) (hab : 1 ≤ 2 * a * b) :
    IntegrableOn (fun t ↦ deriv f t / (quadraticThreshold a b f t + f t)) (Set.Ioi 0) :=
  (integral_Ioi_deriv_div_quadraticThreshold hf hf_diff hf0 hf_lim hab).1

/-- Crossing-probability upper bound for `quadraticThreshold`. -/
theorem ville_quadratic_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf0 : f 0 = 0) (hf_lim : Tendsto f atTop atTop) (hab : 1 ≤ 2 * a * b)
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, ∀ ω, -f n ≤ M n ω) (hM0 : ∫ ω, M 0 ω ∂P ≤ 0) :
    P.real {ω | ∃ n : ℕ, quadraticThreshold a b f n ≤ M n ω} ≤ 1 - Real.exp (-1 / (a * b)) := by
  have hg_mono := monotoneOn_quadraticThreshold hf hf0.symm.le hab
  have hg0_pos := quadraticThreshold_pos hf hf0 hab le_rfl
  obtain ⟨hint, _, heval⟩ := integral_Ioi_deriv_div_quadraticThreshold hf hf_diff hf0 hf_lim hab
  have hM0_ge : 0 ≤ ∫ ω, M 0 ω ∂P := by
    simpa [hf0] using integral_zero_ge_neg_floor (f := fun n : ℕ ↦ f n) (hM.integrable 0) (hM_low 0)
  have hM0_eq : ∫ ω, M 0 ω ∂P = 0 := le_antisymm hM0 hM0_ge
  have hb := ville_continuous_upper_bound hf hf_diff hg_mono (by linarith) hint hM hM_low
    (hM0.trans hg0_pos.le)
  rw [hM0_eq, hf0, sub_zero, add_zero, div_self hg0_pos.ne', one_mul, heval] at hb
  exact hb

/-- Calibration equivalence for the quadratic threshold bound (`0 < a * b`, `δ ∈ (0, 1)`). -/
theorem quadratic_calibration_iff {a b δ : ℝ} (hab : 0 < a * b) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - Real.exp (-1 / (a * b)) = δ ↔ a * b = 1 / (-Real.log (1 - δ)) := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hnl_pos : 0 < -Real.log (1 - δ) := neg_pos.mpr (Real.log_neg h1δ_pos (by linarith [hδ.1]))
  have hab_ne : a * b ≠ 0 := hab.ne'
  have hnl_ne : Real.log (1 - δ) ≠ 0 := (neg_pos.mp hnl_pos).ne
  constructor
  · intro heq
    have hlog := congr_arg Real.log (show Real.exp (-1 / (a * b)) = 1 - δ by linarith)
    rw [Real.log_exp] at hlog
    rw [one_div, inv_neg, eq_neg_iff_add_eq_zero]
    have hmul : a * b * Real.log (1 - δ) = -1 := by
      have htmp := congr_arg (· * (a * b)) hlog
      change (-1 / (a * b)) * (a * b) = Real.log (1 - δ) * (a * b) at htmp
      rw [div_mul_cancel₀ _ hab_ne, mul_comm] at htmp
      exact htmp.symm
    field_simp; linarith
  · intro hab_eq
    have hexp_arg : -1 / (a * b) = Real.log (1 - δ) := by rw [hab_eq]; field_simp
    rw [hexp_arg, Real.exp_log h1δ_pos]; ring

/-- Calibrated `δ`-level quadratic crossing bound (`δ ∈ Set.Ioc 0 (1 - Real.exp (-2))`). -/
theorem ville_quadratic_upper_bound_delta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {a b δ : ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf0 : f 0 = 0) (hf_lim : Tendsto f atTop atTop)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 - Real.exp (-2))) (hab_eq : a * b = 1 / (-Real.log (1 - δ)))
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, ∀ ω, -f n ≤ M n ω) (hM0 : ∫ ω, M 0 ω ∂P ≤ 0) :
    1 ≤ 2 * a * b ∧ P.real {ω | ∃ n : ℕ, quadraticThreshold a b f n ≤ M n ω} ≤ δ := by
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt hδ.2 (sub_lt_self 1 (Real.exp_pos (-2)))
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  have hlog_ge : -2 ≤ Real.log (1 - δ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-2)) (by linarith [hδ.2])
  have hnl_pos : 0 < -Real.log (1 - δ) :=
    neg_pos.mpr (Real.log_neg h1δ_pos (by linarith [hδ.1]))
  have hab : 1 ≤ 2 * a * b := by
    rw [mul_assoc, hab_eq, mul_one_div, le_div_iff₀ hnl_pos]; linarith
  refine ⟨hab, (ville_quadratic_upper_bound hf hf_diff hf0 hf_lim hab hM hM_low hM0).trans_eq ?_⟩
  exact (quadratic_calibration_iff (by linarith) ⟨hδ.1, hδ_lt_one⟩).mpr hab_eq

/-! ### Linear-growth divergence (`g = O(f)`) and sharpness of the Bochner guard -/

/-- When `g t ≤ c * f t` (`t ≥ t₀ ≥ 0`, `c > 0`) and `Tendsto f atTop atTop`,
`continuousVilleIntegral f g = ⊤`. -/
theorem lintegral_deriv_div_eq_top_of_linear_growth {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_lim : Tendsto f atTop atTop) {t₀ c : ℝ} (_ht₀ : 0 ≤ t₀) (hc : 0 < c)
    (hg_pos : ∀ t ≥ t₀, 0 < g t + f t) (hg_le : ∀ t ≥ t₀, g t ≤ c * f t) :
    continuousVilleIntegral f g = ⊤ := by
  obtain ⟨t₁, hft₁, ht₁_ge⟩ :=
    ((tendsto_atTop.mp hf_lim 1).and (eventually_ge_atTop (max t₀ 1))).exists
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le zero_lt_one ((le_max_right t₀ 1).trans ht₁_ge)
  have ht₀_le_t₁ : t₀ ≤ t₁ := (le_max_left t₀ 1).trans ht₁_ge
  have h1c_pos : 0 < 1 + c := by linarith
  have hstep_le : ∀ R ≥ t₁,
      ENNReal.ofReal ((Real.log (f R) - Real.log (f t₁)) / (1 + c)) ≤
        continuousVilleIntegral f g := fun R hR ↦ by
    let L : ℝ → ℝ := fun t ↦ Real.log (f t) / (1 + c)
    have hsub : Set.Icc t₁ R ⊆ Set.Ici 0 := fun t ht ↦ ht₁_pos.le.trans ht.1
    have hft_pos : ∀ t ∈ Set.Icc t₁ R, 0 < f t := fun t ht ↦
      lt_of_lt_of_le zero_lt_one (hft₁.trans (hf ht₁_pos.le (ht₁_pos.le.trans ht.1) ht.1))
    have hL_cont : ContinuousOn L (Set.Icc t₁ R) :=
      ((hf_diff.continuousOn.mono hsub).log fun t ht ↦ (hft_pos t ht).ne').div_const (1 + c)
    have hL_deriv : ∀ t ∈ Set.Ioo t₁ R, HasDerivAt L (deriv f t / ((1 + c) * f t)) t :=
      fun t ht ↦ by
        have hdf :=
          (differentiableAt_of_differentiableOn_Ici hf_diff (ht₁_pos.trans ht.1)).hasDerivAt
        refine ((hdf.log (hft_pos t (Ioo_subset_Icc_self ht)).ne').div_const (1 + c)).congr_deriv ?_
        rw [div_div, mul_comm (f t) (1 + c)]
    have hL_nn : ∀ t ∈ Set.Ioo t₁ R, 0 ≤ deriv f t / ((1 + c) * f t) := fun t ht ↦
      div_nonneg (deriv_nonneg_of_monotoneOn_Ici hf (ht₁_pos.trans ht.1))
        (mul_pos h1c_pos (hft_pos t (Ioo_subset_Icc_self ht))).le
    have hL_int := intervalIntegral.integrableOn_deriv_of_nonneg hL_cont hL_deriv hL_nn
    have hL_eval : ∫ t in Set.Ioc t₁ R, deriv f t / ((1 + c) * f t) =
        (Real.log (f R) - Real.log (f t₁)) / (1 + c) := by
      rw [← intervalIntegral.integral_of_le hR,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hL_cont hL_deriv
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hL_int)]
      dsimp [L]; ring
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc t₁ R)] fun t ↦ deriv f t / ((1 + c) * f t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact div_nonneg (deriv_nonneg_of_monotoneOn_Ici hf (ht₁_pos.trans ht.1))
        (mul_pos h1c_pos (hft_pos t (Ioc_subset_Icc_self ht))).le
    rw [← hL_eval, ofReal_integral_eq_lintegral_ofReal hL_int hnn_ae, continuousVilleIntegral_def]
    calc ∫⁻ t in Set.Ioc t₁ R, ENNReal.ofReal (deriv f t / ((1 + c) * f t))
        ≤ ∫⁻ t in Set.Ioc t₁ R, ENNReal.ofReal (deriv f t / (g t + f t)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
          have ht_t0 : t₀ ≤ t := ht₀_le_t₁.trans ht.1.le
          exact div_le_div_of_nonneg_left (deriv_nonneg_of_monotoneOn_Ici hf (ht₁_pos.trans ht.1))
            (hg_pos t ht_t0) (by linarith [hg_le t ht_t0])
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (deriv f t / (g t + f t)) :=
          lintegral_mono_set (fun t ht ↦ ht₁_pos.trans ht.1)
  by_contra hne
  let M : ℝ := (continuousVilleIntegral f g).toReal + 1
  have hlim_log : Tendsto (fun R ↦ (Real.log (f R) - Real.log (f t₁)) / (1 + c)) atTop atTop :=
    ((Real.tendsto_log_atTop.comp hf_lim).atTop_add tendsto_const_nhds).atTop_div_const h1c_pos
  obtain ⟨R, hRM, hR₁⟩ := ((tendsto_atTop.mp hlim_log M).and (eventually_ge_atTop t₁)).exists
  have hM_nn : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg zero_le_one
  have htoReal := ENNReal.toReal_mono hne ((ENNReal.ofReal_le_ofReal hRM).trans (hstep_le R hR₁))
  rw [ENNReal.toReal_ofReal hM_nn] at htoReal
  linarith

/-- Non-integrability of `t ↦ deriv f t / (g t + f t)` on `(0, ∞)` when `g = O(f)` and `f`
diverges. -/
theorem not_integrableOn_deriv_div_of_linear_growth {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hg : MonotoneOn g (Set.Ici 0)) (hfg0 : -f 0 < g 0) (hf_lim : Tendsto f atTop atTop)
    {t₀ c : ℝ} (ht₀ : 0 ≤ t₀) (hc : 0 < c) (hg_le : ∀ t ≥ t₀, g t ≤ c * f t) :
    ¬ IntegrableOn (fun t ↦ deriv f t / (g t + f t)) (Set.Ioi 0) := by
  rw [integrableOn_deriv_div_iff_continuousVilleIntegral_ne_top hf hg hfg0, not_not]
  exact lintegral_deriv_div_eq_top_of_linear_growth hf hf_diff hf_lim ht₀ hc
    (fun t ht ↦ gap_pos_of_monotoneOn hf hg hfg0 (ht₀.trans ht) (ht₀.trans ht)) hg_le

/-- When `g = O(f)` and `f` diverges, `continuousVilleFactor f g = 0` and the continuous Ville
bound trivializes to `1`. -/
theorem continuousVilleFactor_eq_zero_of_linear_growth {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_lim : Tendsto f atTop atTop) {t₀ c : ℝ} (ht₀ : 0 ≤ t₀) (hc : 0 < c)
    (hg_pos : ∀ t ≥ t₀, 0 < g t + f t) (hg_le : ∀ t ≥ t₀, g t ≤ c * f t) (m : ℝ) :
    continuousVilleFactor f g = 0 ∧
      1 - (g 0 - m) / (g 0 + f 0) * continuousVilleFactor f g = 1 := by
  have h0 := continuousVilleFactor_eq_zero_of_eq_top
    (lintegral_deriv_div_eq_top_of_linear_growth hf hf_diff hf_lim ht₀ hc hg_pos hg_le)
  exact ⟨h0, by rw [h0, mul_zero, sub_zero]⟩

/-- Strictly increasing linear pair `f(t) = t`, `g(t) = t + 1`: both `continuousVilleFactor` and
discrete `floorHuggerSurvival` vanish, and `floorHuggerMartingale` starting at `0` crosses `n + 1`
with probability `1`. -/
theorem linear_threshold_survival_eq_zero :
    continuousVilleIntegral id (fun t ↦ t + 1) = ⊤ ∧
      continuousVilleFactor id (fun t ↦ t + 1) = 0 ∧
      ¬ IntegrableOn (fun t : ℝ ↦ deriv id t / ((t + 1) + t)) (Set.Ioi 0) ∧
      floorHuggerSurvival Nat.cast (fun n : ℕ ↦ (n : ℝ) + 1) 0 = 0 ∧
      (floorHuggerMeasure Nat.cast (fun n : ℕ ↦ (n : ℝ) + 1) 0).real
        {ω | ∃ n : ℕ, (n : ℝ) + 1 ≤
          floorHuggerMartingale Nat.cast (fun k : ℕ ↦ (k : ℝ) + 1) n ω} = 1 := by
  have hf : MonotoneOn (id : ℝ → ℝ) (Set.Ici 0) := monotone_id.monotoneOn _
  have hg : MonotoneOn (fun t : ℝ ↦ t + 1) (Set.Ici 0) :=
    (monotone_id.add_const 1).monotoneOn _
  have hfg0 : -(id (0 : ℝ)) < (0 : ℝ) + 1 := by norm_num
  have htop : continuousVilleIntegral id (fun t ↦ t + 1) = ⊤ :=
    lintegral_deriv_div_eq_top_of_linear_growth (g := fun t ↦ t + 1) hf differentiableOn_id
      tendsto_id (t₀ := 1) (c := 2) zero_le_one two_pos (fun t ht ↦ by dsimp; linarith)
      (fun t ht ↦ by dsimp; linarith)
  have hnot := (integrableOn_deriv_div_iff_continuousVilleIntegral_ne_top hf hg hfg0).not.mpr
    (not_not.mpr htop)
  let fd : ℕ → ℝ := Nat.cast
  let gd : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hfd : Monotone fd := Nat.mono_cast
  have hgd : Monotone gd := fun i j hij ↦ by dsimp [gd]; linarith [Nat.cast_le (α := ℝ).mpr hij]
  have hfgd0 : -fd 0 < gd 0 := by norm_num [fd, gd]
  have hm0 : (0 : ℝ) ∈ Set.Icc (-fd 0) (gd 0) := by norm_num [fd, gd]
  have hsq_le (N : ℕ) :
      (∏ k ∈ Finset.range N, (1 - floorHuggerJumpProb fd gd (0 + k))) ^ 2 ≤ ((N : ℝ) + 1)⁻¹ := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.prod_range_succ, mul_pow, Nat.zero_add,
        one_sub_floorHuggerJumpProb hfd hgd hfgd0 N]
      have hstep : ((gd (N + 1) + fd N) / (gd (N + 1) + fd (N + 1))) ^ 2 ≤
          ((N : ℝ) + 1) / ((N : ℝ) + 2) := by
        simp only [fd, gd, Nat.cast_add, Nat.cast_one]
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (∏ k ∈ Finset.range N, (1 - floorHuggerJumpProb fd gd (0 + k))) ^ 2 *
              ((gd (N + 1) + fd N) / (gd (N + 1) + fd (N + 1))) ^ 2
          ≤ ((N : ℝ) + 1)⁻¹ * (((N : ℝ) + 1) / ((N : ℝ) + 2)) :=
            mul_le_mul ih hstep (sq_nonneg _) (by positivity)
        _ = (((N + 1 : ℕ) : ℝ) + 1)⁻¹ := by
            push_cast
            have hn1 : (N : ℝ) + 1 ≠ 0 := by positivity
            have hn2 : (N : ℝ) + 2 ≠ 0 := by positivity
            field_simp; ring
  have hs0 : floorHuggerSurvival fd gd 0 = 0 := by
    have htend1 := (tendsto_prod_range_floorHuggerSurvival hfd hgd hfgd0 0).pow 2
    have htend_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsq0 : floorHuggerSurvival fd gd 0 ^ 2 = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto htend1 htend_inv (Eventually.of_forall hsq_le))
        (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  refine ⟨htop, continuousVilleFactor_eq_zero_of_eq_top htop, hnot, hs0, ?_⟩
  rw [measureReal_exists_ge_floorHuggerMartingale hfd hgd hfgd0 hm0,
    ← floorHuggerSurvival_zero_eq_tprod hfd hgd hfgd0, hs0]
  norm_num


end Papers.arxiv_2502_16019
