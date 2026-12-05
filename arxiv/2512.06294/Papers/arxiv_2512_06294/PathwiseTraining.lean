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

public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import Papers.arxiv_2512_06294.DynkinAndIsometry

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pathwise Training Identities, Huber Loss, Reinforcement Learning, and Well-Posedness

Pathwise backward Feynman–Kac identities (`eq:fc_pde_mean`, `eq:intermediate_pinn`,
`eq:fc_int_mean`), continuous and grid training predictors (`eq:predictor_fc_int_mean`,
`eq:predictor_fc_int_mean_approx`), continuous-time RL agent state (`eq:rl_connection`), Huber
penalty and training objective (`eq:training_penalty`, `eq:training_objective`), well-posedness, and
absolute-continuity invariance under standard Lean axioms. Logarithmic, optimal importance-sampling,
and variance pathwise identities live in `Papers.arxiv_2512_06294.VarianceTraining`.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Main results (`eq:almost_sure_relationship_main`), Supplementary Section 4
  (`eq:fc_int_mean`–`eq:fc_pde_mean`), Supplementary Figures 3–4, and Appendix A.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### 1. Regularity of Backward Expected Outputs and Integrability Helpers -/

section BackwardRegularityAndHelpers

/-- Backward expected output `s ↦ U(y, f, t_max - s)` is continuous on `[t_min, t_max]` for
any bounded observable `f`. -/
theorem IsReactionProcess.continuousOn_backwardExpectedOutput {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (y : Fin N → ℕ) (t_min t_max : ℝ) :
    ContinuousOn (fun s ↦ expectedOutput P X y f (t_max - s)) (Set.Icc t_min t_max) := fun s hs ↦
  (hproc.hasDerivWithinAt_expectedOutput f hf y (t_max - s)
    (sub_nonneg.mpr hs.2)).continuousWithinAt.comp
    (continuous_const.sub continuous_id).continuousWithinAt (fun _ hu ↦ sub_nonneg.mpr hu.2)

/-- Backward time derivative of `s ↦ U(y, f, t_max - s)` at any `s < t_max` for a bounded
observable `f`. -/
theorem IsReactionProcess.hasDerivAt_backwardExpectedOutput {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (y : Fin N → ℕ) {t_max s : ℝ} (hs : s < t_max) :
    HasDerivAt (fun u ↦ expectedOutput P X y f (t_max - u))
      (- net.generator (fun z ↦ expectedOutput P X z f (t_max - s)) y) s := by
  have hτ : 0 < t_max - s := sub_pos.mpr hs
  have hd_U := (hproc.hasDerivWithinAt_expectedOutput f hf y (t_max - s) hτ.le).hasDerivAt
    (Ici_mem_nhds hτ)
  have hd_sub : HasDerivAt (fun u : ℝ ↦ t_max - u) (-1) s := by
    simpa using (hasDerivAt_const s t_max).fun_sub (hasDerivAt_id s)
  exact (hd_U.comp s hd_sub).congr_deriv (by ring)

/-- Continuity of `s ↦ net.generator (fun z ↦ V z s) y` on `[a, b]` when each `s ↦ V z s` is
continuous on `[a, b]`. -/
theorem StochasticReactionNetwork.continuousOn_generator {N M : ℕ}
    (net : StochasticReactionNetwork N M) (V : (Fin N → ℕ) → ℝ → ℝ) {a b : ℝ}
    (hcont : ∀ y, ContinuousOn (V y) (Set.Icc a b)) (y : Fin N → ℕ) :
    ContinuousOn (fun s ↦ net.generator (fun z ↦ V z s) y) (Set.Icc a b) := by
  simp only [StochasticReactionNetwork.generator_apply, shiftDiff_apply]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦
    continuousOn_const.mul ((hcont _).fun_sub (hcont y))

/-- Integrability of a single compensated stochastic jump integral for a bounded measurable
integrand `Φ(X(s⁻), s)` on `(a, b]`. -/
theorem IsReactionProcess.integrable_compensatedIntegral_state {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (k : Fin M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (Φ : (Fin N → ℕ) → ℝ → ℝ) (hΦ_meas : ∀ y, Measurable (Φ y))
    (hΦ_bdd : ∃ B : ℝ, ∀ y, ∀ s ∈ Set.Icc a b, |Φ y s| ≤ B) :
    Integrable (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b) (P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨B, hB⟩ := hΦ_bdd
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB x a ⟨le_rfl, hab⟩)
  let Φ' (y : Fin N → ℕ) (s : ℝ) : ℝ := if s ∈ Set.Icc a b then Φ y s else 0
  have hΦ'_meas : ∀ y, Measurable (Φ' y) := fun y ↦
    Measurable.ite measurableSet_Icc (hΦ_meas y) measurable_const
  have hΦ'_bdd : ∀ y s, |Φ' y s| ≤ B := fun y s ↦ by
    dsimp only [Φ']
    split_ifs with hs
    · exact hB y s hs
    · simpa using hB0
  have hc_aesm := aesm_countingIntegral_state (hproc.toInhomogeneous (ha.trans hab)) x k ha hab
    le_rfl Φ' hΦ'_meas
  have hi_aesm := aesm_intervalIntegral_propensity_rtc hproc x k ha hab Φ' hΦ'_meas
  have hcomp_aesm : AEStronglyMeasurable (fun ω ↦ compensatedIntegral (R k · ω)
      (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b) (P x) := by
    refine (hc_aesm.sub hi_aesm).congr ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [← compensatedIntegral_apply, compensatedIntegral_ite_Icc_eq (htraj.count_mono k) hab]
  have hmaj : Integrable (fun ω ↦ B * ((R k b ω : ℝ) + (R k a ω : ℝ)) +
      B * ∫ s in (0 : ℝ)..b, net.propensity k (X s ω)) (P x) :=
    (((((hproc.memLp_count x k b (ha.trans hab)).add
      (hproc.memLp_count x k a ha)).const_mul B).add
      ((hproc.memLp_integratedPropensity x k b (ha.trans hab)).const_mul B))).integrable
        (by norm_num)
  refine hmaj.mono' hcomp_aesm ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
  rw [Real.norm_eq_abs, compensatedIntegral_apply]
  have hc_le := countingIntegral_abs_le_const_mul (htraj.count_mono k)
    (htraj.count_right_continuous k) hab hB0
    (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) fun s hs ↦ hB _ s ⟨hs.1.le, hs.2⟩
  have h1_ii : IntervalIntegrable (fun s ↦ net.propensity k (X s ω) *
      Φ (rtcPreJumpState net x (R · · ω) s) s) volume a b := by
    have hbase : IntervalIntegrable (fun s ↦ net.propensity k (X s ω) * Φ' (X s ω) s)
        volume a b := by
      refine (htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
        (φ := fun y s ↦ net.propensity k y * Φ' y s) fun y ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        ((hΦ'_meas y).const_mul (net.propensity k y) |>.aestronglyMeasurable)
        (|net.propensity k y| * B) (Filter.Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hΦ'_bdd y s) (abs_nonneg _))
    refine hbase.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
      ((htraj.toOn b).rtcPreJumpState_ae_eq ha le_rfl)] with s hs hsI
    rw [Set.uIoc_of_le hab] at hsI; rw [hs hsI]
    dsimp only [Φ']; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hsI.1.le, hsI.2⟩).elim]
  exact (abs_sub _ _).trans (add_le_add hc_le (intervalIntegral_propensity_mul_abs_le htraj k ha
    hab hB0 (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) h1_ii fun s hs ↦
      hB _ s ⟨hs.1.le, hs.2⟩))

/-- Integrability and zero expectation of a single compensated stochastic jump integral when the
pre-jump state-time integrand `Φ y` is continuous and bounded on `[a, b]`. -/
theorem IsReactionProcess.integrable_and_integral_compensated_of_continuousOn {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (k : Fin M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (Φ : (Fin N → ℕ) → ℝ → ℝ)
    (hΦ_cont : ∀ y, ContinuousOn (Φ y) (Set.Icc a b))
    (hΦ_bdd : ∃ B : ℝ, ∀ y, ∀ s ∈ Set.Icc a b, |Φ y s| ≤ B) :
    Integrable (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b) (P x) ∧
      ∫ ω, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b ∂(P x) = 0 := by
  obtain ⟨B, hB⟩ := hΦ_bdd
  let Φ' (y : Fin N → ℕ) (s : ℝ) : ℝ := if s ∈ Set.Icc a b then Φ y s else 0
  have hΦ'_meas : ∀ y, Measurable (Φ' y) := fun y ↦
    ContinuousOn.measurable_piecewise (hΦ_cont y) continuousOn_const measurableSet_Icc
  have hΦ'_bdd : ∃ B' : ℝ, ∀ y, ∀ s ∈ Set.Icc a b, |Φ' y s| ≤ B' := ⟨B, fun y s hs ↦ by
    dsimp only [Φ']; rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]; exact hB y s hs⟩
  have hcongr : (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ Φ' (rtcPreJumpState net x (R · · ω) s) s) a b) =ᵐ[P x]
      fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b :=
    (hproc.ae_trajectory x).mono fun ω htraj ↦
      compensatedIntegral_ite_Icc_eq (htraj.count_mono k) hab _ _
  refine ⟨(hproc.integrable_compensatedIntegral_state x k ha hab Φ' hΦ'_meas hΦ'_bdd).congr
    hcongr, ?_⟩
  rw [← integral_congr_ae hcongr]
  exact hproc.integral_compensated_state_eq_zero x k ha hab Φ' hΦ'_meas hΦ'_bdd

end BackwardRegularityAndHelpers

/-! ### 2. Pathwise Expected-Output Identities (`eq:fc_pde_mean`, `eq:fc_int_mean`) -/

section ExpectedOutputPathwise

/-- Integrated Kolmogorov backward equation along a reaction trajectory (`eq:intermediate_pinn`).
-/
theorem pathwise_intermediate_pinn_of_kbe {N M : ℕ} {net : StochasticReactionNetwork N M}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectory net x₀ X R) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (V V' : (Fin N → ℕ) → ℝ → ℝ)
    (hcont : ∀ y, ContinuousOn (V y) (Set.Icc t_min t_max))
    (hint : ∀ y, IntervalIntegrable (V' y) volume t_min t_max)
    (hkbe : ∀ y, ∀ s ∈ Set.Icc t_min t_max, net.generator (fun z ↦ V z s) y + V' y s = 0) :
    0 = (∫ s in t_min..t_max, net.generator (fun z ↦ V z s) (X s)) +
      ∫ s in t_min..t_max, V' (X s) s := by
  have hgen_ii := (htraj.toOn t_max).intervalIntegrable_comp_state ht_min ht_minmax le_rfl fun y ↦
    (net.continuousOn_generator V hcont y).intervalIntegrable_of_Icc ht_minmax
  have hV'_ii := (htraj.toOn t_max).intervalIntegrable_comp_state ht_min ht_minmax le_rfl hint
  rw [← intervalIntegral.integral_add hgen_ii hV'_ii]
  symm
  rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
  rw [Set.uIcc_of_le ht_minmax] at hs
  exact hkbe (X s) s hs

/-- Stochastic PINN identity along a reaction trajectory (`eq:fc_pde_mean`). -/
theorem pathwise_fc_pde_mean_of_kbe {N M : ℕ} {net : StochasticReactionNetwork N M}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectory net x₀ X R) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (V V' : (Fin N → ℕ) → ℝ → ℝ)
    (hcont : ∀ y, ContinuousOn (V y) (Set.Icc t_min t_max))
    (hint : ∀ y, IntervalIntegrable (V' y) volume t_min t_max)
    (hkbe : ∀ y, ∀ s ∈ Set.Icc t_min t_max, net.generator (fun z ↦ V z s) y + V' y s = 0) :
    (∫ s in t_min..t_max, (-V' (X s) s)) =
      ∫ s in t_min..t_max, net.generator (fun z ↦ V z s) (X s) := by
  have hpinn := pathwise_intermediate_pinn_of_kbe htraj ht_min ht_minmax V V' hcont hint hkbe
  rw [intervalIntegral.integral_neg]; linarith

/-- General pathwise Feynman–Kac expected-output identity (`eq:fc_int_mean`) from any KBE
solution `(V, V')` with terminal condition `V(y, t_max) = f(y)`. -/
theorem pathwise_fc_mean_of_kbe {N M : ℕ} {net : StochasticReactionNetwork N M}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectory net x₀ X R) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (f : (Fin N → ℕ) → ℝ)
    (V V' : (Fin N → ℕ) → ℝ → ℝ)
    (hcont : ∀ y, ContinuousOn (V y) (Set.Icc t_min t_max))
    (hderiv : ∀ y, ∀ s ∈ Set.Ioo t_min t_max, HasDerivAt (V y) (V' y s) s)
    (hint : ∀ y, IntervalIntegrable (V' y) volume t_min t_max)
    (hkbe : ∀ y, ∀ s ∈ Set.Icc t_min t_max, net.generator (fun z ↦ V z s) y + V' y s = 0)
    (hterm : ∀ y, V y t_max = f y) :
    f (X t_max) = V (X t_min) t_min +
      ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ V y s)
          (rtcPreJumpState net x₀ R s)) t_min t_max := by
  have hito := pathwise_jump_formula_generator htraj ht_min ht_minmax V V' hcont hderiv hint
  have hzero : (∫ s in t_min..t_max,
      (V' (X s) s + net.generator (fun z ↦ V z s) (X s))) = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ht_minmax] at hs
    linarith [hkbe (X s) s hs]
  rw [hterm, hzero, zero_add] at hito
  linarith

/-- Almost sure stochastic PINN identity (`eq:fc_pde_mean`) for the exact expected output `U` of
a bounded observable `f` along an `IsReactionProcess`. -/
theorem IsReactionProcess.pathwise_fc_pde_mean {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (f : (Fin N → ℕ) → ℝ)
    (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂(P x),
      (∫ s in t_min..t_max, deriv (fun τ ↦ expectedOutput P X (X s ω) f τ) (t_max - s)) =
        ∫ s in t_min..t_max, ∑ k : Fin M, net.propensity k (X s ω) *
          shiftDiff (net.stoich k) (fun z ↦ expectedOutput P X z f (t_max - s)) (X s ω) := by
  let V (y : Fin N → ℕ) (s : ℝ) : ℝ := expectedOutput P X y f (t_max - s)
  let V' (y : Fin N → ℕ) (s : ℝ) : ℝ :=
    - net.generator (fun z ↦ expectedOutput P X z f (t_max - s)) y
  refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
  have hpde := pathwise_fc_pde_mean_of_kbe htraj ht_min ht_minmax V V'
    (fun y ↦ hproc.continuousOn_backwardExpectedOutput hf y t_min t_max)
    (fun y ↦ ((net.continuousOn_generator V
      (fun z ↦ hproc.continuousOn_backwardExpectedOutput hf z t_min t_max) y).neg
      ).intervalIntegrable_of_Icc ht_minmax)
    (fun y s _ ↦ add_neg_cancel _)
  have hlhs : (∫ s in t_min..t_max, deriv (fun τ ↦ expectedOutput P X (X s ω) f τ) (t_max - s)) =
      ∫ s in t_min..t_max, (-V' (X s ω) s) := by
    refine intervalIntegral_congr_Ioo ht_minmax fun s hs ↦ ?_
    have hτ : 0 < t_max - s := sub_pos.mpr hs.2
    have hd := (hproc.hasDerivWithinAt_expectedOutput f hf (X s ω) (t_max - s) hτ.le).hasDerivAt
      (Ici_mem_nhds hτ)
    dsimp only [V']; rw [hd.deriv, neg_neg]
  rw [hlhs, hpde]; simp only [V, StochasticReactionNetwork.generator_apply]

/-- Pathwise almost sure relationship for the exact expected output `U` (`eq:fc_int_mean`,
`eq:almost_sure_relationship_main`) along an `IsReactionProcess` for any bounded observable `f`.
-/
theorem IsReactionProcess.pathwise_fc_mean {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t_min t_max : ℝ}
    (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (f : (Fin N → ℕ) → ℝ)
    (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂(P x),
      f (X t_max ω) = expectedOutput P X (X t_min ω) f (t_max - t_min) +
        ∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
          (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ expectedOutput P X y f (t_max - s))
            (rtcPreJumpState net x (R · · ω) s)) t_min t_max := by
  let V (y : Fin N → ℕ) (s : ℝ) : ℝ := expectedOutput P X y f (t_max - s)
  let V' (y : Fin N → ℕ) (s : ℝ) : ℝ :=
    - net.generator (fun z ↦ expectedOutput P X z f (t_max - s)) y
  refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
  exact pathwise_fc_mean_of_kbe htraj ht_min ht_minmax f V V'
    (fun y ↦ hproc.continuousOn_backwardExpectedOutput hf y t_min t_max)
    (fun y s hs ↦ hproc.hasDerivAt_backwardExpectedOutput hf y hs.2)
    (fun y ↦ ((net.continuousOn_generator V
      (fun z ↦ hproc.continuousOn_backwardExpectedOutput hf z t_min t_max) y).neg
      ).intervalIntegrable_of_Icc ht_minmax)
    (fun y s _ ↦ add_neg_cancel _)
    (fun y ↦ by dsimp only [V]; rw [sub_self, hproc.expectedOutput_zero])

/-- Preservation of the almost sure relationship (`eq:fc_int_mean`) under any measure `Q ≪ P x`. -/
theorem IsReactionProcess.pathwise_fc_mean_of_ac {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {x : Fin N → ℕ} {Q : Measure Ω} (hQ : Q ≪ P x)
    {t_min t_max : ℝ} (ht_min : 0 ≤ t_min) (ht_minmax : t_min ≤ t_max) (f : (Fin N → ℕ) → ℝ)
    (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂Q,
      f (X t_max ω) = expectedOutput P X (X t_min ω) f (t_max - t_min) +
        ∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
          (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ expectedOutput P X y f (t_max - s))
            (rtcPreJumpState net x (R · · ω) s)) t_min t_max :=
  Filter.Eventually.filter_mono hQ.ae_le (hproc.pathwise_fc_mean x ht_min ht_minmax f hf)

end ExpectedOutputPathwise

/-! ### 3. Predictors, RL Agent, Huber Loss, Training Penalty, and Well-Posedness -/

section TrainingMethod

/-- Two-network pathwise training predictor `ℱ_{ᾱ, β}` (`eq:predictor_fc_int_mean`, line 1309)
with separate value and difference approximators `uHat` and `deltaUHat`. -/
noncomputable def pathwisePredictorWithDiff {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (deltaUHat : Fin M → (Fin N → ℕ) → ℝ → ℝ) (t_a t_b : ℝ) : ℝ :=
  uHat (X t_a) (t_b - t_a) + ∑ k : Fin M, compensatedIntegral (R k)
    (fun s ↦ net.propensity k (X s)) (fun s ↦ deltaUHat k (rtcPreJumpState net x₀ R s) (t_b - s))
    t_a t_b

/-- Definitional expansion of `pathwisePredictorWithDiff`. -/
theorem pathwisePredictorWithDiff_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (deltaUHat : Fin M → (Fin N → ℕ) → ℝ → ℝ) (t_a : ℝ) :
    pathwisePredictorWithDiff net x₀ X R uHat deltaUHat t_a = fun t_b ↦
      uHat (X t_a) (t_b - t_a) + ∑ k : Fin M, compensatedIntegral (R k)
        (fun s ↦ net.propensity k (X s))
        (fun s ↦ deltaUHat k (rtcPreJumpState net x₀ R s) (t_b - s)) t_a t_b := by rfl

/-- Pointwise evaluation rule for `pathwisePredictorWithDiff`. -/
@[simp] theorem pathwisePredictorWithDiff_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (deltaUHat : Fin M → (Fin N → ℕ) → ℝ → ℝ) (t_a t_b : ℝ) :
    pathwisePredictorWithDiff net x₀ X R uHat deltaUHat t_a t_b =
      uHat (X t_a) (t_b - t_a) + ∑ k : Fin M, compensatedIntegral (R k)
        (fun s ↦ net.propensity k (X s))
        (fun s ↦ deltaUHat k (rtcPreJumpState net x₀ R s) (t_b - s)) t_a t_b := by rfl

/-- Single-network pathwise training predictor `ℱ_{ᾱ, β}` (`eq:predictor_fc_int_mean`). -/
noncomputable def pathwisePredictor {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (t_a t_b : ℝ) : ℝ :=
  pathwisePredictorWithDiff net x₀ X R uHat
    (fun k y τ ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z τ) y) t_a t_b

/-- Definitional expansion of `pathwisePredictor`. -/
theorem pathwisePredictor_def {N M : ℕ} (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ) :
    pathwisePredictor net x₀ X R uHat = fun t_a t_b ↦
      pathwisePredictorWithDiff net x₀ X R uHat
        (fun k y τ ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z τ) y) t_a t_b := by rfl

/-- Pointwise evaluation rule for `pathwisePredictor`. -/
@[simp] theorem pathwisePredictor_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (t_a t_b : ℝ) :
    pathwisePredictor net x₀ X R uHat t_a t_b =
      uHat (X t_a) (t_b - t_a) + ∑ k : Fin M, compensatedIntegral (R k)
        (fun s ↦ net.propensity k (X s))
        (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s))
          (rtcPreJumpState net x₀ R s)) t_a t_b := by rfl

/-- Discrete Riemann–Stieltjes grid approximation of `ℱ_{ᾱ, β}`
(`eq:predictor_fc_int_mean_approx`). -/
noncomputable def gridPredictor {N M K : ℕ} (net : StochasticReactionNetwork N M)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (pts : Fin (K + 1) → ℝ) (a b : Fin (K + 1)) : ℝ :=
  uHat (X (pts a)) (pts b - pts a) + ∑ q : Fin (b.1 - a.1), ∑ k : Fin M,
    shiftDiff (net.stoich k) (fun z ↦ uHat z (pts b - pts ⟨a.1 + q.1, by omega⟩))
      (X (pts ⟨a.1 + q.1, by omega⟩)) *
      (compensatedReactionCount net X R k (pts ⟨a.1 + q.1 + 1, by omega⟩) -
        compensatedReactionCount net X R k (pts ⟨a.1 + q.1, by omega⟩))

/-- Definitional expansion of `gridPredictor`. -/
theorem gridPredictor_def {N M K : ℕ} (net : StochasticReactionNetwork N M) (X : ℝ → (Fin N → ℕ))
    (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ) (pts : Fin (K + 1) → ℝ)
    (a : Fin (K + 1)) :
    gridPredictor net X R uHat pts a = fun b ↦ uHat (X (pts a)) (pts b - pts a) +
      ∑ q : Fin (b.1 - a.1), ∑ k : Fin M,
        shiftDiff (net.stoich k) (fun z ↦ uHat z (pts b - pts ⟨a.1 + q.1, by omega⟩))
          (X (pts ⟨a.1 + q.1, by omega⟩)) *
          (compensatedReactionCount net X R k (pts ⟨a.1 + q.1 + 1, by omega⟩) -
            compensatedReactionCount net X R k (pts ⟨a.1 + q.1, by omega⟩)) := by rfl

/-- Pointwise evaluation rule for `gridPredictor`. -/
@[simp] theorem gridPredictor_apply {N M K : ℕ} (net : StochasticReactionNetwork N M)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (pts : Fin (K + 1) → ℝ) (a b : Fin (K + 1)) :
    gridPredictor net X R uHat pts a b = uHat (X (pts a)) (pts b - pts a) +
      ∑ q : Fin (b.1 - a.1), ∑ k : Fin M,
        shiftDiff (net.stoich k) (fun z ↦ uHat z (pts b - pts ⟨a.1 + q.1, by omega⟩))
          (X (pts ⟨a.1 + q.1, by omega⟩)) *
          (compensatedReactionCount net X R k (pts ⟨a.1 + q.1 + 1, by omega⟩) -
            compensatedReactionCount net X R k (pts ⟨a.1 + q.1, by omega⟩)) := by rfl

/-- At a degenerate grid interval `a = b`, `gridPredictor` reduces to `uHat (X (pts a)) 0`. -/
theorem gridPredictor_self {N M K : ℕ} (net : StochasticReactionNetwork N M)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (pts : Fin (K + 1) → ℝ) (a : Fin (K + 1)) :
    gridPredictor net X R uHat pts a a = uHat (X (pts a)) 0 := by
  simp only [gridPredictor_apply, sub_self]
  rw [Finset.sum_eq_zero (fun q _ ↦ absurd q.isLt (by omega)), add_zero]

/-- Telescoping sum of grid compensator increments
`∑_q (R̃_k(t_{a+q+1}) - R̃_k(t_{a+q})) = R̃_k(t_b) - R̃_k(t_a)` (`line 1307`). -/
theorem gridPredictor_compensator_sum {N M K : ℕ} (net : StochasticReactionNetwork N M)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (pts : Fin (K + 1) → ℝ)
    {a b : Fin (K + 1)} (hab : a ≤ b) (k : Fin M) :
    ∑ q : Fin (b.1 - a.1),
      (compensatedReactionCount net X R k (pts ⟨a.1 + q.1 + 1, by omega⟩) -
        compensatedReactionCount net X R k (pts ⟨a.1 + q.1, by omega⟩)) =
    compensatedReactionCount net X R k (pts b) -
      compensatedReactionCount net X R k (pts a) := by
  have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (K + 1)) = b := by ext; simp; omega
  have ha_eq : (⟨a.1 + 0, by omega⟩ : Fin (K + 1)) = a := by ext; simp
  suffices h : ∀ (d : ℕ) (hd : a.1 + d ≤ K),
      ∑ q : Fin d,
        (compensatedReactionCount net X R k (pts ⟨a.1 + q.1 + 1, by omega⟩) -
          compensatedReactionCount net X R k (pts ⟨a.1 + q.1, by omega⟩)) =
      compensatedReactionCount net X R k (pts ⟨a.1 + d, by omega⟩) -
        compensatedReactionCount net X R k (pts ⟨a.1 + 0, by omega⟩) by
    have h1 := h (b.1 - a.1) (by omega)
    rwa [hb_eq, ha_eq] at h1
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    have hlast1 : (⟨a.1 + d + 1, by omega⟩ : Fin (K + 1)) =
        ⟨a.1 + (d + 1), by omega⟩ := by ext; simp; omega
    rw [hlast1]
    ring

/-- Zero expectation `𝔼_x[R̃_k(t)] = 0` of the compensated Poisson reaction count for `t ≥ 0`
(`eq:compensated_poisson`, `line 1307`). -/
theorem IsReactionProcess.integral_compensatedReactionCount_eq_zero {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (k : Fin M)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, compensatedReactionCount net (X · ω) (R · · ω) k t ∂(P x) = 0 := by
  have hae : (fun ω ↦ compensatedReactionCount net (X · ω) (R · · ω) k t) =ᵐ[P x]
      fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun _ ↦ 1) 0 t :=
    (hproc.ae_trajectory x).mono fun ω htraj ↦
      (compensatedIntegral_one_eq_compensatedReactionCount net (X · ω) (R · · ω) k
        (htraj.count_mono k) (htraj.count_right_continuous k)
        (htraj.count_nonpos k 0 le_rfl) ht).symm
  rw [integral_congr_ae hae]
  exact hproc.integral_compensated_state_eq_zero x k le_rfl ht (fun _ _ ↦ 1)
    (fun _ ↦ measurable_const) ⟨1, fun _ _ _ ↦ by norm_num⟩

/-- Continuous-time RL target-reaching agent state `𝒳(t)` on `[t_a, t_b]` (`eq:rl_connection`). -/
noncomputable def rlAgentState {N M : ℕ} (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (t_a t_b t : ℝ) : ℝ :=
  uHat (X t_a) (t_b - t_a) + ∑ k : Fin M, compensatedIntegral (R k)
    (fun s ↦ net.propensity k (X s))
    (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s)) (rtcPreJumpState net x₀ R s))
    t_a t

/-- Definitional expansion of `rlAgentState`. -/
theorem rlAgentState_def {N M : ℕ} (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ) (t_a t_b : ℝ) :
    rlAgentState net x₀ X R uHat t_a t_b = fun t ↦ uHat (X t_a) (t_b - t_a) +
      ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
        (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s))
          (rtcPreJumpState net x₀ R s)) t_a t := by rfl

/-- Pointwise evaluation rule for `rlAgentState`. -/
@[simp] theorem rlAgentState_apply {N M : ℕ} (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (t_a t_b t : ℝ) :
    rlAgentState net x₀ X R uHat t_a t_b t = uHat (X t_a) (t_b - t_a) +
      ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
        (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s))
          (rtcPreJumpState net x₀ R s)) t_a t := by rfl

/-- At the initial time `t = t_a`, the RL agent state equals `uHat (X t_a) (t_b - t_a)`. -/
theorem rlAgentState_at_start {N M : ℕ} (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ) (t_a t_b : ℝ) :
    rlAgentState net x₀ X R uHat t_a t_b t_a = uHat (X t_a) (t_b - t_a) := by
  simp [rlAgentState_apply, compensatedIntegral_apply]

/-- At the terminal time `t = t_b`, `rlAgentState` equals `pathwisePredictor` (`eq:rl_connection`).
-/
theorem rlAgentState_at_end {N M : ℕ} (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ℝ → ℝ) (t_a t_b : ℝ) :
    rlAgentState net x₀ X R uHat t_a t_b t_b = pathwisePredictor net x₀ X R uHat t_a t_b := by
  rfl

/-- Increment property of the RL agent state `𝒳(t_2) - 𝒳(t_1)` over `[t_1, t_2] ⊆ [t_a, ∞)`
along an orderly RTC trajectory. -/
theorem rlAgentState_sub_of_trajectory {N M : ℕ} {net : StochasticReactionNetwork N M}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectory net x₀ X R) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    {t_a t_b t_1 t_2 : ℝ} (hta : 0 ≤ t_a) (ht1 : t_a ≤ t_1) (ht12 : t_1 ≤ t_2)
    (hcont : ∀ y, ContinuousOn (uHat y) (Set.Icc (t_b - t_2) (t_b - t_a))) :
    rlAgentState net x₀ X R uHat t_a t_b t_2 - rlAgentState net x₀ X R uHat t_a t_b t_1 =
      ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
        (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s))
          (rtcPreJumpState net x₀ R s)) t_1 t_2 := by
  simp only [rlAgentState_apply]
  have hii : ∀ (l r : ℝ) (k : Fin M), t_a ≤ l → l ≤ r → r ≤ t_2 →
      IntervalIntegrable (fun s ↦ net.propensity k (X s) *
        shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s))
          (rtcPreJumpState net x₀ R s)) volume l r := fun l r k hal hlr hrt2 ↦ by
    have hbase : IntervalIntegrable (fun s ↦ net.propensity k (X s) *
        shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s)) (X s)) volume l r := by
      refine (htraj.toOn t_2).intervalIntegrable_comp_state (hta.trans hal) hlr hrt2
        (φ := fun y s ↦ net.propensity k y * shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s)) y)
        fun y ↦ ContinuousOn.intervalIntegrable_of_Icc hlr ?_
      simp only [shiftDiff_apply]
      have hmaps : Set.MapsTo (fun s : ℝ ↦ t_b - s) (Set.Icc l r)
          (Set.Icc (t_b - t_2) (t_b - t_a)) := fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact continuousOn_const.mul
        (((hcont _).comp (continuous_const.sub continuous_id).continuousOn hmaps).fun_sub
          ((hcont y).comp (continuous_const.sub continuous_id).continuousOn hmaps))
    refine hbase.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
      ((htraj.toOn t_2).rtcPreJumpState_ae_eq (hta.trans hal) hrt2)] with s hs hsI
    rw [Set.uIoc_of_le hlr] at hsI; rw [hs hsI]
  have hsplit : ∀ k : Fin M,
      compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
        (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s))
          (rtcPreJumpState net x₀ R s)) t_a t_1 +
      compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
        (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s))
          (rtcPreJumpState net x₀ R s)) t_1 t_2 =
      compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
        (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s))
          (rtcPreJumpState net x₀ R s)) t_a t_2 := fun k ↦
    compensatedIntegral_add_adjacent (htraj.count_mono k) ht1 ht12
      (hii t_a t_1 k le_rfl ht1 ht12) (hii t_1 t_2 k ht1 ht12 le_rfl)
  simp_rw [← hsplit, Finset.sum_add_distrib]; ring

/-- Huber-type penalty kernel `𝔏(x) = 2 * Optimization.huber 1 x` (`eq:1293`). -/
noncomputable def trainingLossKernel (x : ℝ) : ℝ := 2 * Optimization.huber 1 x

/-- Definitional expansion of `trainingLossKernel`. -/
theorem trainingLossKernel_def :
    trainingLossKernel = fun x ↦ 2 * Optimization.huber 1 x := by rfl

/-- Pointwise evaluation rule for `trainingLossKernel`. -/
@[simp] theorem trainingLossKernel_apply (x : ℝ) :
    trainingLossKernel x = 2 * Optimization.huber 1 x := by rfl

/-- Exact piecewise formula `𝔏(x) = if |x| < 1 then x ^ 2 else 2 * |x| - 1` (`eq:1293`). -/
theorem trainingLossKernel_eq_piecewise (x : ℝ) :
    trainingLossKernel x = if |x| < 1 then x ^ 2 else 2 * |x| - 1 := by
  rw [trainingLossKernel_apply]
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), Optimization.huber_of_abs_le hlt.le]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), Optimization.huber_of_abs_le heq.le]
    have hxsq : x ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), Optimization.huber_of_lt_abs hgt]; ring

/-- Evenness of `trainingLossKernel`: `𝔏(-x) = 𝔏(x)`. -/
theorem trainingLossKernel_neg (x : ℝ) :
    trainingLossKernel (-x) = trainingLossKernel x := by
  simp [trainingLossKernel_apply]

/-- Value of `trainingLossKernel` at `0`. -/
theorem trainingLossKernel_zero : trainingLossKernel 0 = 0 := by
  simp [trainingLossKernel_apply]

/-- Global nonnegativity of `trainingLossKernel`. -/
theorem trainingLossKernel_nonneg (x : ℝ) : 0 ≤ trainingLossKernel x :=
  mul_nonneg (by norm_num) (Optimization.huber_nonneg zero_le_one x)

/-- Exact zero characterization `𝔏(x) = 0 ↔ x = 0`. -/
theorem trainingLossKernel_eq_zero_iff {x : ℝ} : trainingLossKernel x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [trainingLossKernel_eq_piecewise] at h
    split_ifs at h with hlt
    · exact sq_eq_zero_iff.mp h
    · exfalso; have hge : 1 ≤ |x| := not_lt.mp hlt; linarith
  · rintro rfl; exact trainingLossKernel_zero

/-- Global linear domination `𝔏(x) ≤ 2 * |x|`. -/
theorem trainingLossKernel_le_two_mul_abs (x : ℝ) : trainingLossKernel x ≤ 2 * |x| := by
  rw [trainingLossKernel_eq_piecewise]
  split_ifs with hlt
  · rw [← sq_abs]; nlinarith [abs_nonneg x]
  · linarith

/-- Everywhere differentiability of `trainingLossKernel` with derivative
`2 * Optimization.huberDeriv 1 x`. -/
theorem hasDerivAt_trainingLossKernel (x : ℝ) :
    HasDerivAt trainingLossKernel (2 * Optimization.huberDeriv 1 x) x := by
  rw [trainingLossKernel_def]; exact (Optimization.hasDerivAt_huber zero_le_one x).const_mul 2

/-- Global convexity of `trainingLossKernel` on `ℝ`. -/
theorem convexOn_trainingLossKernel : ConvexOn ℝ Set.univ trainingLossKernel := by
  rw [trainingLossKernel_def]
  simpa only [smul_eq_mul] using
    (Optimization.convexOn_huber zero_le_one).smul (by norm_num : (0 : ℝ) ≤ 2)

/-- Sample mean `ℳ̂` over a finite batch of `n` scalar trajectory outputs. -/
noncomputable def sampleMean {n : ℕ} (vals : Fin n → ℝ) : ℝ :=
  if n = 0 then 0 else (∑ i : Fin n, vals i) / (n : ℝ)

/-- Definitional expansion of `sampleMean`. -/
theorem sampleMean_def {n : ℕ} :
    (sampleMean : (Fin n → ℝ) → ℝ) = fun vals ↦
      if n = 0 then 0 else (∑ i : Fin n, vals i) / (n : ℝ) := by rfl

/-- Pointwise evaluation rule for `sampleMean`. -/
theorem sampleMean_apply {n : ℕ} (vals : Fin n → ℝ) :
    sampleMean vals = if n = 0 then 0 else (∑ i : Fin n, vals i) / (n : ℝ) := by rfl

/-- Empirical standard deviation `𝒮̂` over a finite batch of `n` scalar trajectory outputs. -/
noncomputable def sampleStdDev {n : ℕ} (vals : Fin n → ℝ) : ℝ :=
  if n = 0 then 0 else Real.sqrt ((∑ i : Fin n, (vals i - sampleMean vals) ^ 2) / (n : ℝ))

/-- Definitional expansion of `sampleStdDev`. -/
theorem sampleStdDev_def {n : ℕ} :
    (sampleStdDev : (Fin n → ℝ) → ℝ) = fun vals ↦
      if n = 0 then 0
      else Real.sqrt ((∑ i : Fin n, (vals i - sampleMean vals) ^ 2) / (n : ℝ)) := by rfl

/-- Pointwise evaluation rule for `sampleStdDev`. -/
theorem sampleStdDev_apply {n : ℕ} (vals : Fin n → ℝ) :
    sampleStdDev vals =
      if n = 0 then 0
      else Real.sqrt ((∑ i : Fin n, (vals i - sampleMean vals) ^ 2) / (n : ℝ)) := by rfl

/-- Nonnegativity of `sampleStdDev`. -/
theorem sampleStdDev_nonneg {n : ℕ} (vals : Fin n → ℝ) : 0 ≤ sampleStdDev vals := by
  rw [sampleStdDev_apply]
  split_ifs
  · exact le_rfl
  · exact Real.sqrt_nonneg _

/-- Scaling factor `δ(f, t_β) = 1 + |mean| + 2 * stdDev` (`line 1333`). -/
noncomputable def trainingScale (mean stdDev : ℝ) : ℝ := 1 + |mean| + 2 * stdDev

/-- Definitional expansion of `trainingScale`. -/
theorem trainingScale_def :
    trainingScale = fun mean stdDev ↦ 1 + |mean| + 2 * stdDev := by rfl

/-- Pointwise evaluation rule for `trainingScale`. -/
@[simp] theorem trainingScale_apply (mean stdDev : ℝ) :
    trainingScale mean stdDev = 1 + |mean| + 2 * stdDev := by rfl

/-- Empirical scaling factor `δ` computed from `n` sampled outputs. -/
noncomputable def trainingScaleFromSamples {n : ℕ} (vals : Fin n → ℝ) : ℝ :=
  trainingScale (sampleMean vals) (sampleStdDev vals)

/-- Definitional expansion of `trainingScaleFromSamples`. -/
theorem trainingScaleFromSamples_def {n : ℕ} :
    (trainingScaleFromSamples : (Fin n → ℝ) → ℝ) =
      fun vals ↦ trainingScale (sampleMean vals) (sampleStdDev vals) := by rfl

/-- Pointwise evaluation rule for `trainingScaleFromSamples`. -/
theorem trainingScaleFromSamples_apply {n : ℕ} (vals : Fin n → ℝ) :
    trainingScaleFromSamples vals = trainingScale (sampleMean vals) (sampleStdDev vals) := by rfl

/-- Strict positivity `0 < trainingScale mean stdDev` whenever `0 ≤ stdDev`. -/
theorem trainingScale_pos {mean stdDev : ℝ} (hstd : 0 ≤ stdDev) :
    0 < trainingScale mean stdDev := by
  rw [trainingScale_apply]; linarith [abs_nonneg mean]

/-- Strict positivity of `trainingScaleFromSamples`. -/
theorem trainingScaleFromSamples_pos {n : ℕ} (vals : Fin n → ℝ) :
    0 < trainingScaleFromSamples vals :=
  trainingScale_pos (sampleStdDev_nonneg vals)

/-- Pathwise training penalty `ℒ_β` on `[t_a, t_b]` (`eq:training_penalty`). -/
noncomputable def trainingPenalty {N M K : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (f : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ℝ → ℝ) (pts : Fin (K + 1) → ℝ) (a b : Fin (K + 1)) (δ : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 1) ↦ a ≤ i ∧ i < b),
    trainingLossKernel ((f (X (pts b)) - pathwisePredictor net x₀ X R uHat (pts i) (pts b)) / δ)

/-- Definitional expansion of `trainingPenalty`. -/
theorem trainingPenalty_def {N M K : ℕ} (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (f : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ℝ → ℝ) (pts : Fin (K + 1) → ℝ) (a b : Fin (K + 1)) :
    trainingPenalty net x₀ X R f uHat pts a b = fun δ ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 1) ↦ a ≤ i ∧ i < b),
        trainingLossKernel ((f (X (pts b)) -
          pathwisePredictor net x₀ X R uHat (pts i) (pts b)) / δ) := by rfl

/-- Pointwise evaluation rule for `trainingPenalty`. -/
theorem trainingPenalty_apply {N M K : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (f : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ℝ → ℝ) (pts : Fin (K + 1) → ℝ) (a b : Fin (K + 1)) (δ : ℝ) :
    trainingPenalty net x₀ X R f uHat pts a b δ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 1) ↦ a ≤ i ∧ i < b),
        trainingLossKernel ((f (X (pts b)) -
          pathwisePredictor net x₀ X R uHat (pts i) (pts b)) / δ) := by rfl

/-- Nonnegativity of `trainingPenalty`. -/
theorem trainingPenalty_nonneg {N M K : ℕ} (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (f : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ℝ → ℝ) (pts : Fin (K + 1) → ℝ) (a b : Fin (K + 1)) (δ : ℝ) :
    0 ≤ trainingPenalty net x₀ X R f uHat pts a b δ := by
  rw [trainingPenalty_apply]; exact Finset.sum_nonneg fun _ _ ↦ trainingLossKernel_nonneg _

/-- Zero penalty characterization: for `δ ≠ 0`, `ℒ_β = 0` iff `f(X(t_β)) = ℱ_{i, β}` for every
grid index `i` with `a ≤ i < b`. -/
theorem trainingPenalty_eq_zero_iff {N M K : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (f : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ℝ → ℝ) (pts : Fin (K + 1) → ℝ) (a b : Fin (K + 1)) {δ : ℝ}
    (hδ : δ ≠ 0) :
    trainingPenalty net x₀ X R f uHat pts a b δ = 0 ↔
      ∀ i : Fin (K + 1), a ≤ i → i < b →
        f (X (pts b)) = pathwisePredictor net x₀ X R uHat (pts i) (pts b) := by
  rw [trainingPenalty_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ trainingLossKernel_nonneg _]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, trainingLossKernel_eq_zero_iff,
    div_eq_zero_iff, hδ, or_false, sub_eq_zero]
  exact ⟨fun h i hai hib ↦ h i ⟨hai, hib⟩, fun h i ⟨hai, hib⟩ ↦ h i hai hib⟩

/-- Discrete hypercube `𝒞 = ∏_i [xLo_i, xHi_i] ⊂ ℕ^N`. -/
def stateHypercube {N : ℕ} (xLo xHi : Fin N → ℕ) : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun i : Fin N ↦ Finset.Icc (xLo i) (xHi i)

/-- Definitional expansion of `stateHypercube`. -/
theorem stateHypercube_def {N : ℕ} (xLo : Fin N → ℕ) :
    stateHypercube xLo = fun xHi ↦
      Fintype.piFinset fun i : Fin N ↦ Finset.Icc (xLo i) (xHi i) := by rfl

/-- Membership characterization for `stateHypercube`. -/
@[simp] theorem mem_stateHypercube {N : ℕ} {xLo xHi x : Fin N → ℕ} :
    x ∈ stateHypercube xLo xHi ↔ ∀ i : Fin N, xLo i ≤ x i ∧ x i ≤ xHi i := by
  simp [stateHypercube_def]

/-- Nonemptiness characterization for `stateHypercube`. -/
theorem stateHypercube_nonempty_iff {N : ℕ} {xLo xHi : Fin N → ℕ} :
    (stateHypercube xLo xHi).Nonempty ↔ xLo ≤ xHi := by
  constructor
  · rintro ⟨x, hx⟩ i; exact (mem_stateHypercube.mp hx i).1.trans (mem_stateHypercube.mp hx i).2
  · intro hle; exact ⟨xLo, mem_stateHypercube.mpr fun i ↦ ⟨le_rfl, hle i⟩⟩

/-- Training objective `Υ` (`eq:training_objective`): expectation of `ℒ_β` under uniform draws of
initial state `x ∈ 𝒞`, window length `w ∈ {1, ..., J}`, start index `a ∈ {0, ..., J - w}`, and
process law `P x`. -/
noncomputable def trainingObjective {N M J : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω)
    (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ) (f : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ℝ → ℝ) (pts : Fin (J + 1) → ℝ) (delta : Fin (J + 1) → ℝ)
    (xLo xHi : Fin N → ℕ) : ℝ :=
  let C := stateHypercube xLo xHi
  ((C.card : ℝ)⁻¹) * ∑ x ∈ C, ((J : ℝ)⁻¹) * ∑ w ∈ Finset.Icc 1 J,
    (((J - w + 1 : ℕ) : ℝ)⁻¹) * ∑ a ∈ Finset.Icc 0 (J - w),
      if h : a + w ≤ J then
        ∫ ω, trainingPenalty net x (X · ω) (R · · ω) f uHat pts
          ⟨a, by omega⟩ ⟨a + w, by omega⟩ (delta ⟨a + w, by omega⟩) ∂(P x)
      else 0

/-- Definitional expansion of `trainingObjective`. -/
theorem trainingObjective_def {N M J : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω)
    (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ) (f : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ℝ → ℝ) (pts : Fin (J + 1) → ℝ) (delta : Fin (J + 1) → ℝ)
    (xLo : Fin N → ℕ) :
    trainingObjective net P X R f uHat pts delta xLo = fun xHi ↦
      let C := stateHypercube xLo xHi
      ((C.card : ℝ)⁻¹) * ∑ x ∈ C, ((J : ℝ)⁻¹) * ∑ w ∈ Finset.Icc 1 J,
        (((J - w + 1 : ℕ) : ℝ)⁻¹) * ∑ a ∈ Finset.Icc 0 (J - w),
          if h : a + w ≤ J then
            ∫ ω, trainingPenalty net x (X · ω) (R · · ω) f uHat pts
              ⟨a, by omega⟩ ⟨a + w, by omega⟩ (delta ⟨a + w, by omega⟩) ∂(P x)
          else 0 := by rfl

/-- Pointwise evaluation rule for `trainingObjective`. -/
theorem trainingObjective_apply {N M J : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω)
    (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ) (f : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ℝ → ℝ) (pts : Fin (J + 1) → ℝ) (delta : Fin (J + 1) → ℝ)
    (xLo xHi : Fin N → ℕ) :
    trainingObjective net P X R f uHat pts delta xLo xHi =
      let C := stateHypercube xLo xHi
      ((C.card : ℝ)⁻¹) * ∑ x ∈ C, ((J : ℝ)⁻¹) * ∑ w ∈ Finset.Icc 1 J,
        (((J - w + 1 : ℕ) : ℝ)⁻¹) * ∑ a ∈ Finset.Icc 0 (J - w),
          if h : a + w ≤ J then
            ∫ ω, trainingPenalty net x (X · ω) (R · · ω) f uHat pts
              ⟨a, by omega⟩ ⟨a + w, by omega⟩ (delta ⟨a + w, by omega⟩) ∂(P x)
          else 0 := by rfl

/-- Nonnegativity of `trainingObjective`. -/
theorem trainingObjective_nonneg {N M J : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω)
    (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ) (f : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ℝ → ℝ) (pts : Fin (J + 1) → ℝ) (delta : Fin (J + 1) → ℝ)
    (xLo xHi : Fin N → ℕ) :
    0 ≤ trainingObjective net P X R f uHat pts delta xLo xHi := by
  rw [trainingObjective_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun w _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun a _ ↦ ?_)))
  split_ifs
  · exact integral_nonneg fun ω ↦ trainingPenalty_nonneg _ _ _ _ _ _ _ _ _ _
  · exact le_rfl

/-- Integrability and expected value of `pathwisePredictor` for a bounded measurable `uHat`. -/
theorem IsReactionProcess.integrable_and_integral_pathwisePredictor {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t_a t_b : ℝ}
    (hta : 0 ≤ t_a) (htab : t_a ≤ t_b) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (hu_meas : ∀ y, Measurable (uHat y)) (hu_bdd : ∃ B : ℝ, ∀ y s, |uHat y s| ≤ B) :
    Integrable (fun ω ↦ pathwisePredictor net x (X · ω) (R · · ω) uHat t_a t_b) (P x) ∧
      ∫ ω, pathwisePredictor net x (X · ω) (R · · ω) uHat t_a t_b ∂(P x) =
        ∫ ω, uHat (X t_a ω) (t_b - t_a) ∂(P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨B, hB⟩ := hu_bdd
  have hu_int : Integrable (fun ω ↦ uHat (X t_a ω) (t_b - t_a)) (P x) :=
    Integrable.of_bound ((measurable_of_countable (fun y ↦ uHat y (t_b - t_a))).comp
      (hproc.measurable_state_at t_a)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω ↦ hB _ _)
  have hcomp : ∀ k : Fin M,
      Integrable (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s))
          (rtcPreJumpState net x (R · · ω) s)) t_a t_b) (P x) ∧
      ∫ ω, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s))
          (rtcPreJumpState net x (R · · ω) s)) t_a t_b ∂(P x) = 0 := fun k ↦ by
    let Φ (y : Fin N → ℕ) (s : ℝ) : ℝ := shiftDiff (net.stoich k) (fun z ↦ uHat z (t_b - s)) y
    have hΦ_meas : ∀ y, Measurable (Φ y) := fun y ↦ by
      simp only [Φ, shiftDiff_apply]
      exact ((hu_meas _).comp (measurable_const.sub measurable_id)).fun_sub
        ((hu_meas y).comp (measurable_const.sub measurable_id))
    have hΦ_bdd : ∃ B' : ℝ, ∀ y, ∀ s ∈ Set.Icc t_a t_b, |Φ y s| ≤ B' := ⟨2 * B, fun y s _ ↦ by
      dsimp only [Φ]; rw [shiftDiff_apply]
      have h1 := hB (displaceState y (net.stoich k)) (t_b - s)
      have h2 := hB y (t_b - s)
      exact (abs_sub _ _).trans (by linarith)⟩
    exact ⟨hproc.integrable_compensatedIntegral_state x k hta htab Φ hΦ_meas hΦ_bdd,
      hproc.integral_compensated_state_eq_zero x k hta htab Φ hΦ_meas hΦ_bdd⟩
  have hsum_int := MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hcomp k).1
  refine ⟨hu_int.add hsum_int, ?_⟩
  simp only [pathwisePredictor_apply]
  rw [integral_add hu_int hsum_int, integral_finsetSum Finset.univ fun k _ ↦ (hcomp k).1]
  simp_rw [fun k ↦ (hcomp k).2, Finset.sum_const_zero, add_zero]

/-- Integrability of `trainingPenalty` under `P x` when `pts` is nondecreasing with `0 ≤ pts i`,
`f` is bounded, and `uHat` is bounded and measurable in time. -/
theorem IsReactionProcess.integrable_trainingPenalty {N M K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ Bf : ℝ, ∀ y, |f y| ≤ Bf)
    {uHat : (Fin N → ℕ) → ℝ → ℝ} (hu_meas : ∀ y, Measurable (uHat y))
    (hu_bdd : ∃ Bu : ℝ, ∀ y s, |uHat y s| ≤ Bu) {pts : Fin (K + 1) → ℝ}
    (hpts_mono : Monotone pts) (hpts_nn : ∀ i, 0 ≤ pts i) (a b : Fin (K + 1)) (δ : ℝ) :
    Integrable (fun ω ↦ trainingPenalty net x (X · ω) (R · · ω) f uHat pts a b δ) (P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨Bf, hBf⟩ := hf
  simp_rw [trainingPenalty_apply]
  refine MeasureTheory.integrable_finsetSum
    (Finset.univ.filter fun i : Fin (K + 1) ↦ a ≤ i ∧ i < b) fun i hi ↦ ?_
  have hib : i ≤ b := ((Finset.mem_filter.mp hi).2.2).le
  have hpred := (hproc.integrable_and_integral_pathwisePredictor x (hpts_nn i) (hpts_mono hib)
    uHat hu_meas hu_bdd).1
  have hf_int : Integrable (fun ω ↦ f (X (pts b) ω)) (P x) :=
    Integrable.of_bound ((measurable_of_countable f).comp
      (hproc.measurable_state_at (pts b))).aestronglyMeasurable Bf
      (Filter.Eventually.of_forall fun ω ↦ hBf _)
  have hdiff := (hf_int.sub hpred).div_const δ
  have haesm : AEStronglyMeasurable (fun ω ↦ trainingLossKernel ((f (X (pts b) ω) -
      pathwisePredictor net x (X · ω) (R · · ω) uHat (pts i) (pts b)) / δ)) (P x) :=
    (continuous_iff_continuousAt.mpr fun x₀ ↦
      (hasDerivAt_trainingLossKernel x₀).continuousAt).comp_aestronglyMeasurable
      hdiff.aestronglyMeasurable
  refine (hdiff.norm.const_mul 2).mono' haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (trainingLossKernel_nonneg _)]
  exact trainingLossKernel_le_two_mul_abs _

/-- Almost sure `f(X(t_β)) = ℱ_{i, β}` (`lines 174, 269`) from `trainingPenalty = 0` a.s. -/
theorem IsReactionProcess.eq_pathwisePredictor_ae_of_penalty_eq_zero {N M K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (_hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ℝ → ℝ) (pts : Fin (K + 1) → ℝ) {a b : Fin (K + 1)} {δ : ℝ}
    (hδ : δ ≠ 0)
    (hpen : ∀ᵐ ω ∂(P x), trainingPenalty net x (X · ω) (R · · ω) f uHat pts a b δ = 0) :
    ∀ᵐ ω ∂(P x), ∀ i : Fin (K + 1), a ≤ i → i < b →
      f (X (pts b) ω) = pathwisePredictor net x (X · ω) (R · · ω) uHat (pts i) (pts b) :=
  hpen.mono fun ω hω ↦
    (trainingPenalty_eq_zero_iff net x (X · ω) (R · · ω) f uHat pts a b hδ).mp hω

/-- Well-posedness / identification (`lines 174, 269`): if `f(X(T)) = ℱ_{0, T}` a.s. under `P x`
for a bounded measurable `uHat`, then `uHat x T = U(x, f, T)`. -/
theorem IsReactionProcess.eq_expectedOutput_of_eq_pathwisePredictor_ae {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {T : ℝ} (hT : 0 ≤ T)
    (f : (Fin N → ℕ) → ℝ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (hu_meas : ∀ y, Measurable (uHat y)) (hu_bdd : ∃ B : ℝ, ∀ y s, |uHat y s| ≤ B)
    (heq : ∀ᵐ ω ∂(P x), f (X T ω) = pathwisePredictor net x (X · ω) (R · · ω) uHat 0 T) :
    uHat x T = expectedOutput P X x f T := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hint := hproc.integrable_and_integral_pathwisePredictor x le_rfl hT uHat hu_meas hu_bdd
  have h0 : (fun ω ↦ uHat (X 0 ω) (T - 0)) =ᵐ[P x] fun _ ↦ uHat x T :=
    (hproc.ae_trajectory x).mono fun ω htraj ↦ by
      dsimp only; rw [htraj.state_nonpos 0 le_rfl, sub_zero]
  rw [expectedOutput_apply, integral_congr_ae heq, hint.2, integral_congr_ae h0,
    integral_const, probReal_univ, one_smul]

/-- Well-posedness from vanishing expected penalty (`lines 174, 269`): if
`∫ ω, ℒ_b(ω) dP_x(ω) = 0` on `[0, T]` with `δ ≠ 0`, `f` bounded, and `uHat` bounded and
measurable in time, then `uHat x T = U(x, f, T)`. -/
theorem IsReactionProcess.eq_expectedOutput_of_integral_penalty_eq_zero {N M K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {T : ℝ} (hT : 0 ≤ T)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ Bf : ℝ, ∀ y, |f y| ≤ Bf)
    {uHat : (Fin N → ℕ) → ℝ → ℝ} (hu_meas : ∀ y, Measurable (uHat y))
    (hu_bdd : ∃ Bu : ℝ, ∀ y s, |uHat y s| ≤ Bu) {pts : Fin (K + 1) → ℝ}
    (hpts_mono : Monotone pts) (hpts_nn : ∀ i, 0 ≤ pts i) {a b : Fin (K + 1)} (hab : a < b)
    (hpa : pts a = 0) (hpb : pts b = T) {δ : ℝ} (hδ : δ ≠ 0)
    (hint_zero : ∫ ω, trainingPenalty net x (X · ω) (R · · ω) f uHat pts a b δ ∂(P x) = 0) :
    uHat x T = expectedOutput P X x f T := by
  have hint := hproc.integrable_trainingPenalty x hf hu_meas hu_bdd hpts_mono hpts_nn a b δ
  have hpen_ae : ∀ᵐ ω ∂(P x), trainingPenalty net x (X · ω) (R · · ω) f uHat pts a b δ = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ trainingPenalty_nonneg _ _ _ _ _ _ _ _ _ _)
      hint).mp hint_zero
  have heq := (hproc.eq_pathwisePredictor_ae_of_penalty_eq_zero x f uHat pts hδ hpen_ae).mono
    fun ω hω ↦ by simpa only [hpa, hpb] using hω a le_rfl hab
  exact hproc.eq_expectedOutput_of_eq_pathwisePredictor_ae x hT f uHat hu_meas hu_bdd heq

/-- Global identification on a hypercube `𝒞` from `trainingObjective = 0` (`eq:training_objective`,
`lines 174, 269`): every `x ∈ 𝒞` and every `w > 0` satisfies `uHat x (pts w) = U(x, f, pts w)`. -/
theorem IsReactionProcess.eq_expectedOutput_of_trainingObjective_eq_zero {N M J : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (hJ : 1 ≤ J) {f : (Fin N → ℕ) → ℝ}
    (hf : ∃ Bf : ℝ, ∀ y, |f y| ≤ Bf) {uHat : (Fin N → ℕ) → ℝ → ℝ}
    (hu_meas : ∀ y, Measurable (uHat y)) (hu_bdd : ∃ Bu : ℝ, ∀ y s, |uHat y s| ≤ Bu)
    {pts : Fin (J + 1) → ℝ} (hpts_mono : Monotone pts) (hpts_nn : ∀ i, 0 ≤ pts i)
    (hpts0 : pts 0 = 0) {delta : Fin (J + 1) → ℝ} (hdelta : ∀ j, delta j ≠ 0)
    {xLo xHi : Fin N → ℕ} (hx_le : xLo ≤ xHi)
    (hobj : trainingObjective net P X R f uHat pts delta xLo xHi = 0) :
    ∀ x ∈ stateHypercube xLo xHi, ∀ w : Fin (J + 1), 0 < w →
      uHat x (pts w) = expectedOutput P X x f (pts w) := by
  have hC_pos : (0 : ℝ) < (stateHypercube xLo xHi).card :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos (stateHypercube_nonempty_iff.mpr hx_le))
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  let T (x : Fin N → ℕ) (w a : ℕ) : ℝ :=
    if h : a + w ≤ J then ∫ ω, trainingPenalty net x (X · ω) (R · · ω) f uHat pts
      ⟨a, by omega⟩ ⟨a + w, by omega⟩ (delta ⟨a + w, by omega⟩) ∂(P x) else 0
  have hT_nn : ∀ x w a, 0 ≤ T x w a := fun x w a ↦ by
    dsimp only [T]; split_ifs
    · exact integral_nonneg fun ω ↦ trainingPenalty_nonneg _ _ _ _ _ _ _ _ _ _
    · exact le_rfl
  rw [trainingObjective_apply] at hobj
  have hsum_x : ∑ x ∈ stateHypercube xLo xHi, ((J : ℝ)⁻¹) * ∑ w ∈ Finset.Icc 1 J,
      (((J - w + 1 : ℕ) : ℝ)⁻¹) * ∑ a ∈ Finset.Icc 0 (J - w), T x w a = 0 :=
    (mul_eq_zero.mp hobj).resolve_left (inv_ne_zero hC_pos.ne')
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg (inv_nonneg.mpr hJ_pos.le)
    (Finset.sum_nonneg fun w _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun a _ ↦ hT_nn x w a))] at hsum_x
  intro x hx w hw
  have hw_mem : w.1 ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨hw, Nat.le_of_lt_succ w.isLt⟩
  have hsum_w := (mul_eq_zero.mp (hsum_x x hx)).resolve_left (inv_ne_zero hJ_pos.ne')
  rw [Finset.sum_eq_zero_iff_of_nonneg fun w' _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun a _ ↦ hT_nn x w' a)] at hsum_w
  have hden_pos : (0 : ℝ) < (J - w.1 + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsum_a := (mul_eq_zero.mp (hsum_w w.1 hw_mem)).resolve_left (inv_ne_zero hden_pos.ne')
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hT_nn x w.1 a] at hsum_a
  have h0_eq := hsum_a 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
  dsimp only [T] at h0_eq
  split_ifs at h0_eq with hleJ
  · have hwa : (⟨0 + w.1, by omega⟩ : Fin (J + 1)) = w := by ext; simp
    rw [hwa] at h0_eq
    exact hproc.eq_expectedOutput_of_integral_penalty_eq_zero x (hpts_nn w) hf hu_meas hu_bdd
      hpts_mono hpts_nn (show (0 : Fin (J + 1)) < w from hw) hpts0 rfl (hdelta w) h0_eq
  · exact absurd (show 0 + w.1 ≤ J by simpa using Nat.le_of_lt_succ w.isLt) hleJ

/-- Absolute-continuity invariance (`line 1378`): any `Q ≪ P x` preserves the a.s. predictor
identity `f(X(t_b)) = ℱ_{t_a, t_b}` under `Q`. -/
theorem eq_pathwisePredictor_ae_of_ac {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} {x : Fin N → ℕ} {Q : Measure Ω}
    (hQ : Q ≪ P x) (f : (Fin N → ℕ) → ℝ) (uHat : (Fin N → ℕ) → ℝ → ℝ) (t_a t_b : ℝ)
    (heq : ∀ᵐ ω ∂(P x),
      f (X t_b ω) = pathwisePredictor net x (X · ω) (R · · ω) uHat t_a t_b) :
    ∀ᵐ ω ∂Q, f (X t_b ω) = pathwisePredictor net x (X · ω) (R · · ω) uHat t_a t_b :=
  Filter.Eventually.filter_mono hQ.ae_le heq

/-- Mutual absolute-continuity identification (`line 1378`): if `P x ≪ Q` and `trainingPenalty = 0`
holds `Q`-a.e., then `uHat x T = U(x, f, T)` still holds. -/
theorem IsReactionProcess.eq_expectedOutput_of_penalty_ae_under_ac {N M K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {x : Fin N → ℕ} {Q : Measure Ω} (hPQ : P x ≪ Q)
    {T : ℝ} (hT : 0 ≤ T) (f : (Fin N → ℕ) → ℝ) (uHat : (Fin N → ℕ) → ℝ → ℝ)
    (hu_meas : ∀ y, Measurable (uHat y)) (hu_bdd : ∃ Bu : ℝ, ∀ y s, |uHat y s| ≤ Bu)
    (pts : Fin (K + 1) → ℝ) {a b : Fin (K + 1)} (hab : a < b) (hpa : pts a = 0) (hpb : pts b = T)
    {δ : ℝ} (hδ : δ ≠ 0)
    (hpen_Q : ∀ᵐ ω ∂Q, trainingPenalty net x (X · ω) (R · · ω) f uHat pts a b δ = 0) :
    uHat x T = expectedOutput P X x f T := by
  have heq := (hproc.eq_pathwisePredictor_ae_of_penalty_eq_zero x f uHat pts hδ
    (Filter.Eventually.filter_mono hPQ.ae_le hpen_Q)).mono fun ω hω ↦ by
      simpa only [hpa, hpb] using hω a le_rfl hab
  exact hproc.eq_expectedOutput_of_eq_pathwisePredictor_ae x hT f uHat hu_meas hu_bdd heq

end TrainingMethod

end Papers.arxiv_2512_06294
