module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06294.PathwiseTraining

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic, Optimal Importance Sampling, and Variance Pathwise Representations

Logarithmic pathwise identity (`eq:fc_int_log_mean`), optimal importance-sampling pathwise identity
(`eq:is_for_training`), inhomogeneous backward PDE representation (`eq:integral_output`),
König–Huygens variance identity (`eq:kh_var`), pathwise variance identity (`eq:fc_int_var`), and
integral representation of output variance (`eq:variance_int_rep`) under standard Lean axioms.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Supplementary Section 4 (`eq:fc_int_log_mean`–`eq:fc_int_var`) and Appendix A.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### 1. Logarithmic and Optimal Importance-Sampling Pathwise Identities -/

section LogarithmicAndOptimalIS

/-- General trajectory-level logarithmic pathwise identity (`eq:fc_int_log_mean`, Steps 1–3) on
`IsReactionTrajectoryOn` for any strictly positive solution `V` of the KBE. -/
theorem pathwise_fc_log_mean_of_kbe_on {N M : ℕ} {net : StochasticReactionNetwork N M}
    {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {x₀ : Fin N → ℕ}
    {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x₀ X R) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (ht_max : t_max ≤ T)
    (f : (Fin N → ℕ) → ℝ) (V V' : (Fin N → ℕ) → ℝ → ℝ)
    (hV_pos : ∀ y, ∀ s ∈ Set.Icc t_min t_max, 0 < V y s)
    (hcont : ∀ y, ContinuousOn (V y) (Set.Icc t_min t_max))
    (hderiv : ∀ y, ∀ s ∈ Set.Ioo t_min t_max, HasDerivAt (V y) (V' y s) s)
    (hkbe : ∀ y, ∀ s ∈ Set.Icc t_min t_max, net.generator (fun z ↦ V z s) y + V' y s = 0)
    (hterm : ∀ y, V y t_max = f y) :
    Real.log (f (X t_max)) = Real.log (V (X t_min) t_min) +
      (∑ k : Fin M, ∫ s in t_min..t_max,
        net.propensity k (X s) * (1 - shiftRatio (net.stoich k) (fun z ↦ V z s) (X s))) +
      ∑ k : Fin M, countingIntegral (R k)
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ Real.log (V y s))
          (rtcPreJumpState net x₀ R s)) t_min t_max := by
  let Vcal (y : Fin N → ℕ) (s : ℝ) : ℝ := -Real.log (V y s)
  let Vcal' (y : Fin N → ℕ) (s : ℝ) : ℝ :=
    ∑ k : Fin M, net.propensity k y * (shiftRatio (net.stoich k) (fun z ↦ V z s) y - 1)
  have hVcal_cont : ∀ y, ContinuousOn (Vcal y) (Set.Icc t_min t_max) := fun y ↦
    ((hcont y).log fun s hs ↦ (hV_pos y s hs).ne').neg
  have hVcal_deriv : ∀ y, ∀ s ∈ Set.Ioo t_min t_max, HasDerivAt (Vcal y) (Vcal' y s) s := by
    intro y s hs
    have hs_Icc : s ∈ Set.Icc t_min t_max := ⟨hs.1.le, hs.2.le⟩
    have hVs_pos : 0 < V y s := hV_pos y s hs_Icc
    refine ((hderiv y s hs).log hVs_pos.ne').neg.congr_deriv ?_
    have hk := hkbe y s hs_Icc; rw [StochasticReactionNetwork.generator_apply] at hk
    have hV'_neg : -V' y s =
        ∑ k : Fin M, net.propensity k y * shiftDiff (net.stoich k) (fun z ↦ V z s) y := by
      linarith
    calc -(V' y s / V y s)
        = (-V' y s) / V y s := by ring
      _ = (∑ k : Fin M, net.propensity k y * shiftDiff (net.stoich k) (fun z ↦ V z s) y) /
            V y s := by rw [hV'_neg]
      _ = ∑ k : Fin M, net.propensity k y *
            (shiftDiff (net.stoich k) (fun z ↦ V z s) y / V y s) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = Vcal' y s := Finset.sum_congr rfl fun k _ ↦ by
          rw [shiftRatio_sub_one (net.stoich k) hVs_pos.ne']
  have hVcal_ii : ∀ y, IntervalIntegrable (Vcal' y) volume t_min t_max := fun y ↦ by
    refine ContinuousOn.intervalIntegrable_of_Icc ht_minmax
      (continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul ?_)
    simp only [shiftRatio_apply]
    exact (((hcont _).div (hcont y) fun s hs ↦ (hV_pos y s hs).ne').sub continuousOn_const)
  have hito := pathwise_jump_formula_raw htraj ht_min ht_minmax ht_max Vcal Vcal'
    hVcal_cont hVcal_deriv hVcal_ii
  have hdrift_sum : (∫ s in t_min..t_max, Vcal' (X s) s) =
      ∑ k : Fin M, ∫ s in t_min..t_max,
        net.propensity k (X s) * (shiftRatio (net.stoich k) (fun z ↦ V z s) (X s) - 1) := by
    have hterm_ii : ∀ k : Fin M, IntervalIntegrable (fun s ↦
        net.propensity k (X s) * (shiftRatio (net.stoich k) (fun z ↦ V z s) (X s) - 1))
        volume t_min t_max := fun k ↦
      htraj.intervalIntegrable_comp_state ht_min ht_minmax ht_max
        (φ := fun y s ↦ net.propensity k y * (shiftRatio (net.stoich k) (fun z ↦ V z s) y - 1))
        fun y ↦ ContinuousOn.intervalIntegrable_of_Icc ht_minmax (by
          simp only [shiftRatio_apply]
          exact continuousOn_const.mul
            (((hcont _).div (hcont y) fun s hs ↦ (hV_pos y s hs).ne').sub continuousOn_const))
    have heq : (fun s ↦ Vcal' (X s) s) = fun s ↦ ∑ k : Fin M,
        net.propensity k (X s) * (shiftRatio (net.stoich k) (fun z ↦ V z s) (X s) - 1) := rfl
    rw [heq, intervalIntegral.integral_finsetSum fun k _ ↦ hterm_ii k]
  have hdrift_neg : - (∑ k : Fin M, ∫ s in t_min..t_max,
        net.propensity k (X s) * (shiftRatio (net.stoich k) (fun z ↦ V z s) (X s) - 1)) =
      ∑ k : Fin M, ∫ s in t_min..t_max,
        net.propensity k (X s) * (1 - shiftRatio (net.stoich k) (fun z ↦ V z s) (X s)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hjump_neg : - (∑ k : Fin M, countingIntegral (R k)
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ Vcal y s)
          (rtcPreJumpState net x₀ R s)) t_min t_max) =
      ∑ k : Fin M, countingIntegral (R k)
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ Real.log (V y s))
          (rtcPreJumpState net x₀ R s)) t_min t_max := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_eq_neg_one_mul, ← countingIntegral_const_mul (htraj.count_mono k) (-1)]
    congr 1; ext s; simp only [shiftDiff_apply, Vcal]; ring
  rw [hdrift_sum] at hito
  have hVmax : Vcal (X t_max) t_max = -Real.log (f (X t_max)) := by simp only [Vcal, hterm]
  have hVmin : Vcal (X t_min) t_min = -Real.log (V (X t_min) t_min) := rfl
  rw [hVmax, hVmin] at hito; linarith [hdrift_neg, hjump_neg]

/-- Time-homogeneous logarithmic pathwise identity (`eq:fc_int_log_mean`) along an
`IsReactionTrajectory`. -/
theorem pathwise_fc_log_mean_of_kbe {N M : ℕ} {net : StochasticReactionNetwork N M}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectory net x₀ X R) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (f : (Fin N → ℕ) → ℝ)
    (V V' : (Fin N → ℕ) → ℝ → ℝ)
    (hV_pos : ∀ y, ∀ s ∈ Set.Icc t_min t_max, 0 < V y s)
    (hcont : ∀ y, ContinuousOn (V y) (Set.Icc t_min t_max))
    (hderiv : ∀ y, ∀ s ∈ Set.Ioo t_min t_max, HasDerivAt (V y) (V' y s) s)
    (hkbe : ∀ y, ∀ s ∈ Set.Icc t_min t_max, net.generator (fun z ↦ V z s) y + V' y s = 0)
    (hterm : ∀ y, V y t_max = f y) :
    Real.log (f (X t_max)) = Real.log (V (X t_min) t_min) +
      (∑ k : Fin M, ∫ s in t_min..t_max,
        net.propensity k (X s) * (1 - shiftRatio (net.stoich k) (fun z ↦ V z s) (X s))) +
      ∑ k : Fin M, countingIntegral (R k)
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ Real.log (V y s))
          (rtcPreJumpState net x₀ R s)) t_min t_max :=
  pathwise_fc_log_mean_of_kbe_on (htraj.toOn t_max) ht_min ht_minmax le_rfl f V V' hV_pos
    hcont hderiv hkbe hterm

/-- Strict positivity of `expectedOutput` for any bounded positive observable `f`. -/
theorem IsReactionProcess.expectedOutput_pos {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {f : (Fin N → ℕ) → ℝ}
    (hf_bdd : ∃ B : ℝ, ∀ y, |f y| ≤ B) (hf_pos : ∀ y, 0 < f y) (y : Fin N → ℕ) (t : ℝ) :
    0 < expectedOutput P X y f t := by
  have : IsProbabilityMeasure (P y) := hproc.isProbabilityMeasure y
  obtain ⟨B, hB⟩ := hf_bdd
  have hf_int : Integrable (fun ω ↦ f (X t ω)) (P y) :=
    Integrable.of_bound ((measurable_of_countable f).comp
      (hproc.measurable_state_at t)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω ↦ hB _)
  have hnn : 0 ≤ expectedOutput P X y f t := by
    rw [expectedOutput_apply]; exact integral_nonneg fun ω ↦ (hf_pos _).le
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  rw [expectedOutput_apply] at hzero; symm at hzero
  rw [integral_eq_zero_iff_of_nonneg (fun ω ↦ (hf_pos _).le) hf_int] at hzero
  obtain ⟨ω, hω⟩ := Filter.Eventually.exists hzero; exact (hf_pos (X t ω)).ne' hω

/-- Uniform lower bound `c ≤ expectedOutput` when `∀ y, c ≤ f y` and `f` is bounded. -/
theorem IsReactionProcess.le_expectedOutput {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {f : (Fin N → ℕ) → ℝ}
    (hf_bdd : ∃ B : ℝ, ∀ y, |f y| ≤ B) {c : ℝ} (hcf : ∀ y, c ≤ f y)
    (y : Fin N → ℕ) (t : ℝ) :
    c ≤ expectedOutput P X y f t := by
  have : IsProbabilityMeasure (P y) := hproc.isProbabilityMeasure y
  obtain ⟨B, hB⟩ := hf_bdd
  have hf_int : Integrable (fun ω ↦ f (X t ω)) (P y) :=
    Integrable.of_bound ((measurable_of_countable f).comp
      (hproc.measurable_state_at t)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω ↦ hB _)
  calc c = ∫ _, c ∂(P y) := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ expectedOutput P X y f t := by
        rw [expectedOutput_apply]; exact integral_mono (integrable_const c) hf_int fun ω ↦ hcf _

/-- Shifted observable expectation `U(x, f + ε, t) = U(x, f, t) + ε` (`line 1406`). -/
theorem IsReactionProcess.expectedOutput_add_const {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {f : (Fin N → ℕ) → ℝ}
    (hf_bdd : ∃ B : ℝ, ∀ y, |f y| ≤ B) (ε : ℝ) (x : Fin N → ℕ) (t : ℝ) :
    expectedOutput P X x (fun y ↦ f y + ε) t = expectedOutput P X x f t + ε := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨B, hB⟩ := hf_bdd
  have hf_int : Integrable (fun ω ↦ f (X t ω)) (P x) :=
    Integrable.of_bound ((measurable_of_countable f).comp
      (hproc.measurable_state_at t)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω ↦ hB _)
  rw [expectedOutput_apply, expectedOutput_apply, integral_add hf_int (integrable_const ε),
    integral_const, probReal_univ, one_smul]

/-- Strict positivity of `U(x, f + ε, t)` for any bounded nonnegative observable `f` and
`ε > 0` (`line 1406`). -/
theorem IsReactionProcess.expectedOutput_add_const_pos {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {f : (Fin N → ℕ) → ℝ}
    (hf_bdd : ∃ B : ℝ, ∀ y, |f y| ≤ B) (hf_nonneg : ∀ y, 0 ≤ f y)
    {ε : ℝ} (hε : 0 < ε) (x : Fin N → ℕ) (t : ℝ) :
    0 < expectedOutput P X x (fun y ↦ f y + ε) t := by
  obtain ⟨B, hB⟩ := hf_bdd
  have hshift_bdd : ∃ B' : ℝ, ∀ y, |f y + ε| ≤ B' :=
    ⟨B + |ε|, fun y ↦ by linarith [abs_add_le (f y) ε, hB y]⟩
  exact hproc.expectedOutput_pos hshift_bdd
    (fun y ↦ add_pos_of_nonneg_of_pos (hf_nonneg y) hε) x t

/-- Almost sure logarithmic pathwise identity (`eq:fc_int_log_mean`) along an `IsReactionProcess`
for any bounded strictly positive observable `f`. -/
theorem IsReactionProcess.pathwise_fc_log_mean {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) {f : (Fin N → ℕ) → ℝ}
    (hf_bdd : ∃ B : ℝ, ∀ y, |f y| ≤ B) (hf_pos : ∀ y, 0 < f y) :
    ∀ᵐ ω ∂(P x),
      Real.log (f (X t_max ω)) =
        Real.log (expectedOutput P X (X t_min ω) f (t_max - t_min)) +
        (∑ k : Fin M, ∫ s in t_min..t_max, net.propensity k (X s ω) *
          (1 - shiftRatio (net.stoich k) (fun z ↦ expectedOutput P X z f (t_max - s))
            (X s ω))) +
        ∑ k : Fin M, countingIntegral (R k · ω)
          (fun s ↦ shiftDiff (net.stoich k)
            (fun y ↦ Real.log (expectedOutput P X y f (t_max - s)))
            (rtcPreJumpState net x (R · · ω) s)) t_min t_max := by
  let V (y : Fin N → ℕ) (s : ℝ) : ℝ := expectedOutput P X y f (t_max - s)
  let V' (y : Fin N → ℕ) (s : ℝ) : ℝ :=
    - net.generator (fun z ↦ expectedOutput P X z f (t_max - s)) y
  refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
  exact pathwise_fc_log_mean_of_kbe htraj ht_min ht_minmax f V V'
    (fun y _ _ ↦ hproc.expectedOutput_pos hf_bdd hf_pos y _)
    (fun y ↦ hproc.continuousOn_backwardExpectedOutput hf_bdd y t_min t_max)
    (fun y s hs ↦ hproc.hasDerivAt_backwardExpectedOutput hf_bdd y hs.2)
    (fun y s _ ↦ add_neg_cancel _)
    (fun y ↦ by dsimp only [V]; rw [sub_self, hproc.expectedOutput_zero])

/-- Optimal Importance Sampling pathwise identity (`eq:is_for_training`) along any orderly RTC
trajectory `(X*, R*)` driven by `q*_k(y, s) = Π_{ζ_k} V(y, s) λ_k(y)` for a positive solution `V`
of the Kolmogorov backward equation. -/
theorem optimalIS_pathwise_identity {N M : ℕ} {net : StochasticReactionNetwork N M}
    {T : ℝ} {qStar : Fin M → (Fin N → ℕ) → ℝ → ℝ} {x₀ : Fin N → ℕ}
    {XStar : ℝ → (Fin N → ℕ)} {RStar : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T qStar x₀ XStar RStar) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (ht_max : t_max ≤ T)
    (f : (Fin N → ℕ) → ℝ) (V V' : (Fin N → ℕ) → ℝ → ℝ)
    (hqStar : ∀ k y, ∀ s ∈ Set.Icc t_min t_max,
      qStar k y s = shiftRatio (net.stoich k) (fun z ↦ V z s) y * net.propensity k y)
    (hV_pos : ∀ y, ∀ s ∈ Set.Icc t_min t_max, 0 < V y s)
    (hcont : ∀ y, ContinuousOn (V y) (Set.Icc t_min t_max))
    (hderiv : ∀ y, ∀ s ∈ Set.Ioo t_min t_max, HasDerivAt (V y) (V' y s) s)
    (hkbe : ∀ y, ∀ s ∈ Set.Icc t_min t_max, net.generator (fun z ↦ V z s) y + V' y s = 0)
    (hterm : ∀ y, V y t_max = f y) :
    V (XStar t_min) t_min = f (XStar t_max) *
      Real.exp (
        (∑ k : Fin M, countingIntegral (RStar k)
          (fun s ↦ Real.log (net.propensity k (rtcPreJumpState net x₀ RStar s) /
            qStar k (rtcPreJumpState net x₀ RStar s) s)) t_min t_max) -
        ∑ k : Fin M, ∫ s in t_min..t_max, (net.propensity k (XStar s) - qStar k (XStar s) s)) := by
  have hlog := pathwise_fc_log_mean_of_kbe_on htraj ht_min ht_minmax ht_max f V V' hV_pos hcont
    hderiv hkbe hterm
  have hdrift : (∑ k : Fin M, ∫ s in t_min..t_max,
      net.propensity k (XStar s) * (1 - shiftRatio (net.stoich k) (fun z ↦ V z s) (XStar s))) =
      ∑ k : Fin M, ∫ s in t_min..t_max, (net.propensity k (XStar s) - qStar k (XStar s) s) := by
    refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun s hsI ↦ ?_)
    rw [Set.uIoc_of_le ht_minmax] at hsI; rw [hqStar k (XStar s) s ⟨hsI.1.le, hsI.2⟩]; ring
  have hcount : (∑ k : Fin M, countingIntegral (RStar k)
      (fun s ↦ Real.log (net.propensity k (rtcPreJumpState net x₀ RStar s) /
        qStar k (rtcPreJumpState net x₀ RStar s) s)) t_min t_max) =
      - ∑ k : Fin M, countingIntegral (RStar k)
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ Real.log (V y s))
          (rtcPreJumpState net x₀ RStar s)) t_min t_max := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    symm
    rw [neg_eq_neg_one_mul, ← countingIntegral_const_mul (htraj.count_mono k) (-1),
      countingIntegral_eq_sum_toFinset (htraj.count_mono k),
      countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Set.Finite.mem_toFinset] at hs
    have hs_Icc : s ∈ Set.Icc t_min t_max := ⟨hs.1.1.le, hs.1.2⟩
    have hq_pos := htraj.jump_propensity_pos k s (lt_of_le_of_lt ht_min hs.1.1)
      (hs.1.2.trans ht_max) hs.2
    have hsr_pos : 0 < shiftRatio (net.stoich k) (fun z ↦ V z s)
        (rtcPreJumpState net x₀ RStar s) := by
      rw [shiftRatio_apply]; exact div_pos (hV_pos _ s hs_Icc) (hV_pos _ s hs_Icc)
    have hlam_pos : 0 < net.propensity k (rtcPreJumpState net x₀ RStar s) := by
      rw [hqStar k _ s hs_Icc] at hq_pos; exact pos_of_mul_pos_right hq_pos hsr_pos.le
    have hdiv : net.propensity k (rtcPreJumpState net x₀ RStar s) /
          qStar k (rtcPreJumpState net x₀ RStar s) s =
        (shiftRatio (net.stoich k) (fun z ↦ V z s) (rtcPreJumpState net x₀ RStar s))⁻¹ := by
      rw [hqStar k _ s hs_Icc]; field_simp [hlam_pos.ne', hsr_pos.ne']
    rw [hdiv, Real.log_inv, ← shiftDiff_log (net.stoich k) (hV_pos _ s hs_Icc)
      (hV_pos _ s hs_Icc)]; ring
  have hVmin_pos : 0 < V (XStar t_min) t_min := hV_pos _ t_min ⟨le_rfl, ht_minmax⟩
  have hfmax_pos : 0 < f (XStar t_max) := by
    rw [← hterm (XStar t_max)]; exact hV_pos _ t_max ⟨ht_minmax, le_rfl⟩
  have hlog_eq : Real.log (V (XStar t_min) t_min) = Real.log (f (XStar t_max)) +
      ((∑ k : Fin M, countingIntegral (RStar k)
        (fun s ↦ Real.log (net.propensity k (rtcPreJumpState net x₀ RStar s) /
          qStar k (rtcPreJumpState net x₀ RStar s) s)) t_min t_max) -
      ∑ k : Fin M, ∫ s in t_min..t_max, (net.propensity k (XStar s) - qStar k (XStar s) s)) := by
    linarith [hlog, hdrift, hcount]
  have hexp := congrArg Real.exp hlog_eq
  rwa [Real.exp_log hVmin_pos, Real.exp_add, Real.exp_log hfmax_pos] at hexp

/-- Optimal-IS pathwise identity (`eq:is_for_training`) expressed in terms of
`pathwiseLikelihoodRatio`. -/
theorem optimalIS_pathwise_identity_likelihoodRatio {N M : ℕ} {net : StochasticReactionNetwork N M}
    {T : ℝ} {qStar : Fin M → (Fin N → ℕ) → ℝ → ℝ} {x₀ : Fin N → ℕ}
    {XStar : ℝ → (Fin N → ℕ)} {RStar : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T qStar x₀ XStar RStar) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (ht_max : t_max ≤ T)
    (f : (Fin N → ℕ) → ℝ) (V V' : (Fin N → ℕ) → ℝ → ℝ)
    (hqStar : ∀ k y, ∀ s ∈ Set.Icc t_min t_max,
      qStar k y s = shiftRatio (net.stoich k) (fun z ↦ V z s) y * net.propensity k y)
    (hV_pos : ∀ y, ∀ s ∈ Set.Icc t_min t_max, 0 < V y s)
    (hcont : ∀ y, ContinuousOn (V y) (Set.Icc t_min t_max))
    (hderiv : ∀ y, ∀ s ∈ Set.Ioo t_min t_max, HasDerivAt (V y) (V' y s) s)
    (hkbe : ∀ y, ∀ s ∈ Set.Icc t_min t_max, net.generator (fun z ↦ V z s) y + V' y s = 0)
    (hterm : ∀ y, V y t_max = f y) :
    V (XStar t_min) t_min =
      f (XStar t_max) * pathwiseLikelihoodRatio net qStar x₀ XStar RStar t_min t_max := by
  simpa only [pathwiseLikelihoodRatio_apply] using
    optimalIS_pathwise_identity htraj ht_min ht_minmax ht_max f V V' hqStar hV_pos hcont hderiv
      hkbe hterm

/-- Optimal-IS pathwise identity (`eq:is_for_training`) specialized to the exact expected output `U`
of a bounded positive observable `f`. -/
theorem IsReactionProcess.optimalIS_pathwise_identity {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {T : ℝ} {qStar : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {x₀ : Fin N → ℕ} {XStar : ℝ → (Fin N → ℕ)} {RStar : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T qStar x₀ XStar RStar) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (ht_max : t_max ≤ T)
    {f : (Fin N → ℕ) → ℝ} (hf_bdd : ∃ B : ℝ, ∀ y, |f y| ≤ B) (hf_pos : ∀ y, 0 < f y)
    (hqStar : ∀ k y, ∀ s ∈ Set.Icc t_min t_max,
      qStar k y s = shiftRatio (net.stoich k)
        (fun z ↦ expectedOutput P X z f (t_max - s)) y * net.propensity k y) :
    expectedOutput P X (XStar t_min) f (t_max - t_min) =
      f (XStar t_max) * pathwiseLikelihoodRatio net qStar x₀ XStar RStar t_min t_max :=
  optimalIS_pathwise_identity_likelihoodRatio htraj ht_min ht_minmax ht_max f
    (fun y s ↦ expectedOutput P X y f (t_max - s))
    (fun y s ↦ - net.generator (fun z ↦ expectedOutput P X z f (t_max - s)) y)
    hqStar (fun y _ _ ↦ hproc.expectedOutput_pos hf_bdd hf_pos y _)
    (fun y ↦ hproc.continuousOn_backwardExpectedOutput hf_bdd y t_min t_max)
    (fun y s hs ↦ hproc.hasDerivAt_backwardExpectedOutput hf_bdd y hs.2)
    (fun y s _ ↦ add_neg_cancel _)
    (fun y ↦ by rw [sub_self, hproc.expectedOutput_zero])

end LogarithmicAndOptimalIS

/-! ### 2. Inhomogeneous Backward PDE, Variance Pathwise Identity, and Variance Integral -/

section VariancePathwiseAndIntegral

/-- Inhomogeneous backward PDE pathwise representation (`eq:fc_starting_point_implication` implies
`eq:integral_output`): if `0 = forcing + 𝔸W + ∂_s W` with terminal condition `W(·, t_max) = 0`,
then `∫_{t_min}^{t_max} forcing(X(s), s) ds = W(X(t_min), t_min) + ∑_k ∫ Δ_{ζ_k} W dR̃_k`. -/
theorem pathwise_integral_output_of_inhomogeneous_kbe {N M : ℕ}
    {net : StochasticReactionNetwork N M} {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)}
    {R : Fin M → ℝ → ℕ} (htraj : IsReactionTrajectory net x₀ X R) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max)
    (forcing W W' : (Fin N → ℕ) → ℝ → ℝ)
    (hcont : ∀ y, ContinuousOn (W y) (Set.Icc t_min t_max))
    (hderiv : ∀ y, ∀ s ∈ Set.Ioo t_min t_max, HasDerivAt (W y) (W' y s) s)
    (hint_W' : ∀ y, IntervalIntegrable (W' y) volume t_min t_max)
    (hint_forcing : ∀ y, IntervalIntegrable (forcing y) volume t_min t_max)
    (hpde : ∀ y, ∀ s ∈ Set.Icc t_min t_max,
      forcing y s + net.generator (fun z ↦ W z s) y + W' y s = 0)
    (hterm : ∀ y, W y t_max = 0) :
    (∫ s in t_min..t_max, forcing (X s) s) = W (X t_min) t_min +
      ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ W y s)
          (rtcPreJumpState net x₀ R s)) t_min t_max := by
  have hf_ii := (htraj.toOn t_max).intervalIntegrable_comp_state ht_min ht_minmax
    le_rfl hint_forcing
  have hwg_ii : IntervalIntegrable
      (fun s ↦ W' (X s) s + net.generator (fun z ↦ W z s) (X s)) volume t_min t_max :=
    ((htraj.toOn t_max).intervalIntegrable_comp_state ht_min ht_minmax le_rfl hint_W').add
      ((htraj.toOn t_max).intervalIntegrable_comp_state ht_min ht_minmax le_rfl fun y ↦
        (net.continuousOn_generator W hcont y).intervalIntegrable_of_Icc ht_minmax)
  have hsum_zero : (∫ s in t_min..t_max, forcing (X s) s) +
      ∫ s in t_min..t_max, (W' (X s) s + net.generator (fun z ↦ W z s) (X s)) = 0 := by
    rw [← intervalIntegral.integral_add hf_ii hwg_ii,
      intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ht_minmax] at hs
    linarith [hpde (X s) s hs]
  have hito := pathwise_jump_formula_generator htraj ht_min ht_minmax W W' hcont hderiv hint_W'
  rw [hterm, zero_sub] at hito; linarith

/-- Four-step König–Huygens + `generator_sq` derivation of the pathwise variance identity
(`eq:fc_int_var`, Appendix A.2) from first- and second-moment KBE solutions `(V1, V1')` and
`(V2, V2')`. -/
theorem pathwise_fc_var_of_kbe {N M : ℕ} {net : StochasticReactionNetwork N M}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectory net x₀ X R) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (f : (Fin N → ℕ) → ℝ)
    (V1 V1' V2 V2' : (Fin N → ℕ) → ℝ → ℝ)
    (hcont1 : ∀ y, ContinuousOn (V1 y) (Set.Icc t_min t_max))
    (hderiv1 : ∀ y, ∀ s ∈ Set.Ioo t_min t_max, HasDerivAt (V1 y) (V1' y s) s)
    (hkbe1 : ∀ y, ∀ s ∈ Set.Icc t_min t_max, net.generator (fun z ↦ V1 z s) y + V1' y s = 0)
    (hterm1 : ∀ y, V1 y t_max = f y)
    (hcont2 : ∀ y, ContinuousOn (V2 y) (Set.Icc t_min t_max))
    (hderiv2 : ∀ y, ∀ s ∈ Set.Ioo t_min t_max, HasDerivAt (V2 y) (V2' y s) s)
    (hkbe2 : ∀ y, ∀ s ∈ Set.Icc t_min t_max, net.generator (fun z ↦ V2 z s) y + V2' y s = 0)
    (hterm2 : ∀ y, V2 y t_max = f y ^ 2) :
    let W : (Fin N → ℕ) → ℝ → ℝ := fun y s ↦ V2 y s - V1 y s ^ 2
    ∑ k : Fin M, ∫ s in t_min..t_max, net.propensity k (X s) *
        (shiftDiff (net.stoich k) (fun z ↦ V1 z s) (X s)) ^ 2 =
      W (X t_min) t_min + ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ W y s)
          (rtcPreJumpState net x₀ R s)) t_min t_max := by
  intro W
  let W' (y : Fin N → ℕ) (s : ℝ) : ℝ := V2' y s - 2 * V1 y s * V1' y s
  let forcing (y : Fin N → ℕ) (s : ℝ) : ℝ :=
    ∑ k : Fin M, net.propensity k y * (shiftDiff (net.stoich k) (fun z ↦ V1 z s) y) ^ 2
  have hW_cont : ∀ y, ContinuousOn (W y) (Set.Icc t_min t_max) := fun y ↦
    (hcont2 y).fun_sub ((hcont1 y).fun_pow 2)
  have hW_deriv : ∀ y, ∀ s ∈ Set.Ioo t_min t_max, HasDerivAt (W y) (W' y s) s := fun y s hs ↦
    (hderiv2 y s hs).fun_sub (((hderiv1 y s hs).fun_pow 2).congr_deriv (by ring))
  have hW'_cont : ∀ y, ContinuousOn (W' y) (Set.Icc t_min t_max) := fun y ↦ by
    have heq : Set.EqOn (W' y) (fun s ↦ - net.generator (fun z ↦ V2 z s) y +
        2 * V1 y s * net.generator (fun z ↦ V1 z s) y) (Set.Icc t_min t_max) := fun s hs ↦ by
      have h1 : V1' y s = - net.generator (fun z ↦ V1 z s) y := by linarith [hkbe1 y s hs]
      have h2 : V2' y s = - net.generator (fun z ↦ V2 z s) y := by linarith [hkbe2 y s hs]
      dsimp only [W']; rw [h1, h2]; ring
    exact ((net.continuousOn_generator V2 hcont2 y).neg.add
      ((continuousOn_const.mul (hcont1 y)).mul
        (net.continuousOn_generator V1 hcont1 y))).congr heq
  have hforcing_cont : ∀ y, ContinuousOn (forcing y) (Set.Icc t_min t_max) := fun y ↦ by
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul ?_
    simp only [shiftDiff_apply]; exact ((hcont1 _).fun_sub (hcont1 y)).fun_pow 2
  have hpde : ∀ y, ∀ s ∈ Set.Icc t_min t_max,
      forcing y s + net.generator (fun z ↦ W z s) y + W' y s = 0 := fun y s hs ↦ by
    have hsq := net.generator_sq (fun z ↦ V1 z s) y
    have hsub := net.generator_sub (fun z ↦ V2 z s) (fun z ↦ V1 z s ^ 2) y
    have h1 : V1' y s = - net.generator (fun z ↦ V1 z s) y := by linarith [hkbe1 y s hs]
    have h2 : V2' y s = - net.generator (fun z ↦ V2 z s) y := by linarith [hkbe2 y s hs]
    change net.generator (fun z ↦ W z s) y =
        net.generator (fun z ↦ V2 z s) y - net.generator (fun z ↦ V1 z s ^ 2) y at hsub
    dsimp only [W', forcing]; rw [hsub, hsq, h1, h2]; ring
  have himp := pathwise_integral_output_of_inhomogeneous_kbe htraj ht_min ht_minmax forcing W W'
    hW_cont hW_deriv (fun y ↦ (hW'_cont y).intervalIntegrable_of_Icc ht_minmax)
    (fun y ↦ (hforcing_cont y).intervalIntegrable_of_Icc ht_minmax) hpde
    (fun y ↦ by dsimp only [W]; rw [hterm2 y, hterm1 y, sub_self])
  have hlhs : (∫ s in t_min..t_max, forcing (X s) s) =
      ∑ k : Fin M, ∫ s in t_min..t_max, net.propensity k (X s) *
        (shiftDiff (net.stoich k) (fun z ↦ V1 z s) (X s)) ^ 2 := by
    have hterm_X : ∀ k : Fin M, IntervalIntegrable (fun s ↦
        net.propensity k (X s) * (shiftDiff (net.stoich k) (fun z ↦ V1 z s) (X s)) ^ 2)
        volume t_min t_max := fun k ↦
      (htraj.toOn t_max).intervalIntegrable_comp_state ht_min ht_minmax le_rfl
        (φ := fun y s ↦ net.propensity k y * (shiftDiff (net.stoich k) (fun z ↦ V1 z s) y) ^ 2)
        fun y ↦ ContinuousOn.intervalIntegrable_of_Icc ht_minmax (by
          simp only [shiftDiff_apply]
          exact continuousOn_const.mul (((hcont1 _).fun_sub (hcont1 y)).fun_pow 2))
    have hfun : (fun s ↦ forcing (X s) s) = fun s ↦ ∑ k : Fin M,
        net.propensity k (X s) * (shiftDiff (net.stoich k) (fun z ↦ V1 z s) (X s)) ^ 2 := rfl
    rw [hfun, intervalIntegral.integral_finsetSum fun k _ ↦ hterm_X k]
  rwa [← hlhs]

/-- König–Huygens variance identity `𝒲(y, f, t) = U(y, f², t) - U(y, f, t)²` (`eq:kh_var`) for
any bounded observable `f`. -/
theorem IsReactionProcess.varianceOutput_eq_sub_expectedOutput_sq {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {f : (Fin N → ℕ) → ℝ}
    (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) (y : Fin N → ℕ) (t : ℝ) :
    varianceOutput P X y f t =
      expectedOutput P X y (fun z ↦ f z ^ 2) t - expectedOutput P X y f t ^ 2 := by
  have : IsProbabilityMeasure (P y) := hproc.isProbabilityMeasure y
  obtain ⟨B, hB⟩ := hf
  have hmem : MemLp (fun ω ↦ f (X t ω)) 2 (P y) :=
    MemLp.of_bound ((measurable_of_countable f).comp
      (hproc.measurable_state_at t)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hB _)
  rw [varianceOutput_apply, ProbabilityTheory.variance_eq_sub hmem]
  simp only [expectedOutput_apply, Pi.pow_apply]

/-- Almost sure pathwise variance identity (`eq:fc_int_var`) along an `IsReactionProcess` for any
bounded observable `f`. -/
theorem IsReactionProcess.pathwise_fc_var {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂(P x),
      ∑ k : Fin M, ∫ s in t_min..t_max, net.propensity k (X s ω) *
          (shiftDiff (net.stoich k)
            (fun z ↦ expectedOutput P X z f (t_max - s)) (X s ω)) ^ 2 =
        varianceOutput P X (X t_min ω) f (t_max - t_min) +
          ∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
            (fun s ↦ shiftDiff (net.stoich k)
              (fun y ↦ varianceOutput P X y f (t_max - s))
              (rtcPreJumpState net x (R · · ω) s)) t_min t_max := by
  obtain ⟨B, hB⟩ := hf
  have hf2 : ∃ B' : ℝ, ∀ y, |f y ^ 2| ≤ B' := ⟨B ^ 2, fun y ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2⟩
  let V1 (y : Fin N → ℕ) (s : ℝ) : ℝ := expectedOutput P X y f (t_max - s)
  let V1' (y : Fin N → ℕ) (s : ℝ) : ℝ :=
    - net.generator (fun z ↦ expectedOutput P X z f (t_max - s)) y
  let V2 (y : Fin N → ℕ) (s : ℝ) : ℝ := expectedOutput P X y (fun z ↦ f z ^ 2) (t_max - s)
  let V2' (y : Fin N → ℕ) (s : ℝ) : ℝ :=
    - net.generator (fun z ↦ expectedOutput P X z (fun z ↦ f z ^ 2) (t_max - s)) y
  have hvar_eq : ∀ y s, V2 y s - V1 y s ^ 2 = varianceOutput P X y f (t_max - s) := fun y s ↦
    (hproc.varianceOutput_eq_sub_expectedOutput_sq ⟨B, hB⟩ y (t_max - s)).symm
  refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
  have hpf := pathwise_fc_var_of_kbe htraj ht_min ht_minmax f V1 V1' V2 V2'
    (fun y ↦ hproc.continuousOn_backwardExpectedOutput ⟨B, hB⟩ y t_min t_max)
    (fun y s hs ↦ hproc.hasDerivAt_backwardExpectedOutput ⟨B, hB⟩ y hs.2)
    (fun y s _ ↦ add_neg_cancel _)
    (fun y ↦ by dsimp only [V1]; rw [sub_self, hproc.expectedOutput_zero])
    (fun y ↦ hproc.continuousOn_backwardExpectedOutput hf2 y t_min t_max)
    (fun y s hs ↦ hproc.hasDerivAt_backwardExpectedOutput hf2 y hs.2)
    (fun y s _ ↦ add_neg_cancel _)
    (fun y ↦ by dsimp only [V2]; rw [sub_self, hproc.expectedOutput_zero])
  dsimp only at hpf; simpa only [hvar_eq] using hpf

/-- Integral representation of the output variance (`eq:variance_int_rep`):
`𝒲(x, f, t) = 𝔼_x[∑_k ∫_0^t λ_k(X(s)) (Δ_{ζ_k} U(X(s), f, t - s))² ds]`. -/
theorem IsReactionProcess.varianceOutput_eq_expected_integral {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    varianceOutput P X x f t =
      ∫ ω, (∑ k : Fin M, ∫ s in (0 : ℝ)..t, net.propensity k (X s ω) *
        (shiftDiff (net.stoich k)
          (fun z ↦ expectedOutput P X z f (t - s)) (X s ω)) ^ 2) ∂(P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨B, hB⟩ := hf
  have hf2 : ∃ B' : ℝ, ∀ y, |f y ^ 2| ≤ B' := ⟨B ^ 2, fun y ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2⟩
  have hvar_cont : ∀ y, ContinuousOn (fun s ↦ varianceOutput P X y f (t - s)) (Set.Icc 0 t) :=
    fun y ↦ by
      have heq : (fun s ↦ varianceOutput P X y f (t - s)) =
          fun s ↦ expectedOutput P X y (fun z ↦ f z ^ 2) (t - s) -
            expectedOutput P X y f (t - s) ^ 2 := by
        ext s; exact hproc.varianceOutput_eq_sub_expectedOutput_sq ⟨B, hB⟩ y (t - s)
      rw [heq]
      exact (hproc.continuousOn_backwardExpectedOutput hf2 y 0 t).fun_sub
        ((hproc.continuousOn_backwardExpectedOutput ⟨B, hB⟩ y 0 t).fun_pow 2)
  have hvar_bdd : ∀ y s, |varianceOutput P X y f (t - s)| ≤ 2 * B ^ 2 := fun y s ↦ by
    have : IsProbabilityMeasure (P y) := hproc.isProbabilityMeasure y
    rw [hproc.varianceOutput_eq_sub_expectedOutput_sq ⟨B, hB⟩ y (t - s)]
    have h1 : |expectedOutput P X y f (t - s)| ≤ B := by
      rw [expectedOutput_apply]
      calc |∫ ω, f (X (t - s) ω) ∂(P y)|
          ≤ ∫ ω, |f (X (t - s) ω)| ∂(P y) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, B ∂(P y) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const B) (Filter.Eventually.of_forall fun ω ↦ hB _)
        _ = B := by rw [integral_const, probReal_univ, one_smul]
    have h2 : |expectedOutput P X y (fun z ↦ f z ^ 2) (t - s)| ≤ B ^ 2 := by
      rw [expectedOutput_apply]
      calc |∫ ω, f (X (t - s) ω) ^ 2 ∂(P y)|
          ≤ ∫ ω, |f (X (t - s) ω) ^ 2| ∂(P y) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, B ^ 2 ∂(P y) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const (B ^ 2)) (Filter.Eventually.of_forall fun ω ↦ by
                dsimp only; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2)
        _ = B ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    have h1sq : |expectedOutput P X y f (t - s)| ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact (abs_sub _ _).trans (by rw [abs_pow]; linarith)
  have hcomp : ∀ k : Fin M,
      Integrable (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ varianceOutput P X y f (t - s))
          (rtcPreJumpState net x (R · · ω) s)) 0 t) (P x) ∧
      ∫ ω, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ varianceOutput P X y f (t - s))
          (rtcPreJumpState net x (R · · ω) s)) 0 t ∂(P x) = 0 := fun k ↦
    hproc.integrable_and_integral_compensated_of_continuousOn x k le_rfl ht
      (fun y s ↦ shiftDiff (net.stoich k) (fun z ↦ varianceOutput P X z f (t - s)) y)
      (fun y ↦ by simp only [shiftDiff_apply]; exact (hvar_cont _).fun_sub (hvar_cont y))
      ⟨4 * B ^ 2, fun y s _ ↦ by
        rw [shiftDiff_apply]
        have ha := hvar_bdd (displaceState y (net.stoich k)) s
        have hb := hvar_bdd y s
        exact (abs_sub _ _).trans (by linarith)⟩
  have h0_ae : (fun ω ↦ varianceOutput P X (X 0 ω) f (t - 0)) =ᵐ[P x]
      fun _ ↦ varianceOutput P X x f t :=
    (hproc.ae_trajectory x).mono fun ω htraj ↦ by
      dsimp only; rw [htraj.state_nonpos 0 le_rfl, sub_zero]
  have h0_int : Integrable (fun ω ↦ varianceOutput P X (X 0 ω) f (t - 0)) (P x) :=
    (integrable_const (varianceOutput P X x f t)).congr h0_ae.symm
  have hsum_int := MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hcomp k).1
  rw [integral_congr_ae (hproc.pathwise_fc_var x le_rfl ht ⟨B, hB⟩), integral_add h0_int hsum_int,
    integral_congr_ae h0_ae, integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ fun k _ ↦ (hcomp k).1]
  simp_rw [fun k ↦ (hcomp k).2, Finset.sum_const_zero, add_zero]

end VariancePathwiseAndIntegral

end Papers.arxiv_2512_06294
