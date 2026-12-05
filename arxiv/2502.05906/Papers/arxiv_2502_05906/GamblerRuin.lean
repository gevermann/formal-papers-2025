module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio D'Andrea, Marco Scarsini,
   "Strategic Queues with Priority Classes", arXiv:2502.05906 (v2),
   https://arxiv.org/abs/2502.05906. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.GamblerRuin.IntegerWalk
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.Kernel.Reachability

/-!
# Gambler's Ruin, Hitting-Time Systems, and Bounded Queueing Walks

This file formalizes Appendices B and C of Maurizio D'Andrea and Marco Scarsini, *Strategic Queues
with Priority Classes* (`arXiv:2502.05906v2`), under standard Lean axioms.

First (Appendix B), we connect i.i.d. `±1`-step partial sums `gamblerCumulativeProfit Y` to the
nearest-neighbor random walk `TauCeti.Probability.integerWalk p` via
`hasLaw_gamblerCumulativeProfit`, and derive the classical two-barrier ruin probability
(`theoGamblerRuin1`), finite-barrier expected duration (`theoGamblerRuin2`), and one-sided
infinite-barrier expected durations (`corGamblerRuinRight`, `corGamblerRuinLeft`) for both the
Markov kernel `integerWalk p` and arbitrary i.i.d. Bernoulli `±1` step processes.

Second (Appendix C), for an arbitrary Markov kernel on a countable state space with measurable
singletons, we package the linear boundary-value equations and minimal nonnegative solutions for
hitting probabilities (`hittingProbEq_and_minimal`) and mean hitting times
(`meanHittingTime_and_minimal`). We then define the reflected one-dimensional bounded walk kernel
`boundedWalkKernel` and the two-dimensional rectangular walk kernel `rectangleWalkKernel`, and
prove the closed-form expected hitting times to `0` (`boundedWalk_meanSetHittingTime_zero`) and
`(0, 0)` (`rectangleWalk_meanSetHittingTime_zero`) along with their monotonicity and worst-case
comparison inequalities.

## Main declarations

* `Papers.«arxiv-2502.05906».gamblerCumulativeProfit`,
  `Papers.«arxiv-2502.05906».gamblerStoppingTime`,
  `Papers.«arxiv-2502.05906».hasLaw_gamblerCumulativeProfit`: cumulative profit of i.i.d. `±1` bets,
  two-sided ruin stopping time, and path-law identification with `integerWalk p`.
* `Papers.«arxiv-2502.05906».theoGamblerRuin1`,
  `Papers.«arxiv-2502.05906».theoGamblerRuin1_process`,
  `Papers.«arxiv-2502.05906».theoGamblerRuin2`,
  `Papers.«arxiv-2502.05906».theoGamblerRuin2_process`: gambler's ruin probability and expected
  duration on `integerWalk p` and i.i.d. `±1` processes.
* `Papers.«arxiv-2502.05906».corGamblerRuinRight`,
  `Papers.«arxiv-2502.05906».corGamblerRuinRight_process`,
  `Papers.«arxiv-2502.05906».corGamblerRuinLeft`,
  `Papers.«arxiv-2502.05906».corGamblerRuinLeft_process`: one-sided expected hitting times under
  favorable and unfavorable drift.
* `Papers.«arxiv-2502.05906».hittingProbEq_and_minimal`,
  `Papers.«arxiv-2502.05906».meanHittingTime_and_minimal`: linear systems and minimal nonnegative
  solution characterizations for countable-state Markov chains.
* `Papers.«arxiv-2502.05906».boundedWalkKernel`, `Papers.«arxiv-2502.05906».uTimeClosedForm`,
  `Papers.«arxiv-2502.05906».boundedWalk_meanSetHittingTime_zero`,
  `Papers.«arxiv-2502.05906».uTimeClosedForm_mono`,
  `Papers.«arxiv-2502.05906».uTimeClosedForm_sub_le`: reflected 1D bounded walk and closed-form
  expected time to `0`.
* `Papers.«arxiv-2502.05906».rectangleWalkKernel`, `Papers.«arxiv-2502.05906».rectTimeClosedForm`,
  `Papers.«arxiv-2502.05906».rectUnitTime`,
  `Papers.«arxiv-2502.05906».rectangleWalk_meanSetHittingTime_zero`,
  `Papers.«arxiv-2502.05906».rectTimeClosedForm_eq_uTime_add`,
  `Papers.«arxiv-2502.05906».rectTimeClosedForm_mono_left`,
  `Papers.«arxiv-2502.05906».rectTimeClosedForm_mono_right`,
  `Papers.«arxiv-2502.05906».rectTimeClosedForm_le_of_add_ge`: 2D rectangular walk, closed-form
  expected hitting time to `(0, 0)`, and monotonicity/comparison inequalities.

## Source correspondence

`arXiv20250314.tex` (`arXiv:2502.05906v2`):
* `\label{se:GamblerRuin}`: `gamblerCumulativeProfit`, `gamblerStoppingTime`,
  `hasLaw_gamblerCumulativeProfit`.
* `\label{theo:GamblerRuin1}`, `\label{eq:ProbGamblerRuin}`: `theoGamblerRuin1`,
  `theoGamblerRuin1_hasLaw`, `theoGamblerRuin1_process`, `theoGamblerRuin1_process_stopped`.
* `\label{theo:GamblerRuin2}`, `\label{eq:DurationGamblerRuin}`: `theoGamblerRuin2`,
  `theoGamblerRuin2_ennreal`, `theoGamblerRuin2_hasLaw`, `theoGamblerRuin2_process`,
  `theoGamblerRuin2_process_integral`.
* `\label{cor:GamblersRuin}`, `\label{eq:DurationGamblerLinf}`, `\label{eq:DurationGamblerWinf}`:
  `corGamblerRuinRight`, `corGamblerRuinRight_toReal`, `corGamblerRuinRight_zero`,
  `corGamblerRuinRight_zero_toReal`, `corGamblerRuinRight_process`, `corGamblerRuinLeft`,
  `corGamblerRuinLeft_toReal`, `corGamblerRuinLeft_zero`, `corGamblerRuinLeft_zero_toReal`,
  `corGamblerRuinLeft_process`.
* `\label{se:appendix-proofs}` and `\label{Theo:hittingTime}` (`\label{eq:hitting time1}`,
  `\label{eq:hitting time2}`): `hittingProbEq_and_minimal`, `meanHittingTime_and_minimal`.
* `\label{fig:ruin-4}`, `\label{le:UtimeFullyStrat}`, `\label{eq:Utime}`: `boundedWalkKernel`,
  `uTimeClosedForm`, `boundedWalk_meanSetHittingTime_zero_ne_top`,
  `boundedWalk_meanSetHittingTime_zero`, `uTimeClosedForm_mono`, `uTimeClosedForm_sub_le`.
* `\label{fig:ruin-3}`, `\label{le:E-time}`, `\label{eq:Etime}`: `rectangleWalkKernel`,
  `rectTimeClosedForm`, `rectUnitTime`, `rectangleWalk_meanSetHittingTime_zero_ne_top`,
  `rectangleWalk_meanSetHittingTime_zero`, `rectTimeClosedForm_eq_uTime_add`,
  `rectTimeClosedForm_mono_left`, `rectTimeClosedForm_mono_right`,
  `rectTimeClosedForm_le_of_add_ge`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2502_05906

/-! ### Appendix B: Gambler's Ruin on `integerWalk` and i.i.d. `±1` Partial Sums -/

section GamblerRuinProcess

variable {Ω : Type*}

/-- The gambler's cumulative profit `S_n = Y_0 + ⋯ + Y_{n-1}` after `n` bets, with `S_0 = 0`. -/
def gamblerCumulativeProfit (Y : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  ∑ k ∈ Finset.range n, Y k ω

/-- Unfolding identity for `gamblerCumulativeProfit`. -/
theorem gamblerCumulativeProfit_def (Y : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    gamblerCumulativeProfit Y n ω = ∑ k ∈ Finset.range n, Y k ω := by rfl

/-- At time `0`, cumulative profit is `0`. -/
@[simp, grind =]
theorem gamblerCumulativeProfit_zero (Y : ℕ → Ω → ℤ) (ω : Ω) :
    gamblerCumulativeProfit Y 0 ω = 0 := by
  simp [gamblerCumulativeProfit_def]

/-- Cumulative profit increases by `Y n ω` at step `n + 1`. -/
@[simp, grind =]
theorem gamblerCumulativeProfit_succ (Y : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    gamblerCumulativeProfit Y (n + 1) ω = gamblerCumulativeProfit Y n ω + Y n ω := by
  simp [gamblerCumulativeProfit_def, Finset.sum_range_succ]

/-- The stopping time `T(-L, W)` at which cumulative profit first reaches `-L` or `W`. -/
noncomputable def gamblerStoppingTime (Y : ℕ → Ω → ℤ) (L W : ℕ) (ω : Ω) : WithTop ℕ :=
  hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) ({-(L : ℤ), (W : ℤ)} : Set ℤ) 0 ω

/-- Unfolding identity for `gamblerStoppingTime`. -/
theorem gamblerStoppingTime_def (Y : ℕ → Ω → ℤ) (L W : ℕ) (ω : Ω) :
    gamblerStoppingTime Y L W ω =
      hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) ({-(L : ℤ), (W : ℤ)} : Set ℤ) 0 ω :=
  by rfl

private lemma aemeasurable_gamblerCumulativeProfit [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℤ} (hY : ∀ k : ℕ, AEMeasurable (Y k) P) (n : ℕ) :
    AEMeasurable (gamblerCumulativeProfit Y n) P := by
  induction n with
  | zero =>
    rw [show gamblerCumulativeProfit Y 0 = fun _ ↦ 0 from
      funext fun _ ↦ gamblerCumulativeProfit_zero Y _]
    exact aemeasurable_const
  | succ n ih =>
    rw [show gamblerCumulativeProfit Y (n + 1) = fun ω ↦ gamblerCumulativeProfit Y n ω + Y n ω from
      funext fun ω ↦ gamblerCumulativeProfit_succ Y n ω]
    exact ih.add (hY n)

private lemma bernoulli_pm_one_eq_integerWalk (p : unitInterval) (x y : ℤ) :
    bernoulliMeasure (1 : ℤ) (-1) p {y - x} = integerWalk p x {y} := by
  classical
  simp only [integerWalk_apply, bernoulliMeasure_apply p MeasurableSet.of_discrete,
    Set.mem_singleton_iff]
  split_ifs <;> first | rfl | omega

/-- If `(Y k)` are independent `±1` random variables with law `bernoulliMeasure 1 (-1) p`, then
the cumulative profit path `n ↦ gamblerCumulativeProfit Y n` has the Markov chain path law of
`TauCeti.Probability.integerWalk p` started at `0`. -/
theorem hasLaw_gamblerCumulativeProfit [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℤ} {p : unitInterval} (hindep : iIndepFun Y P)
    (hlaw : ∀ k : ℕ, HasLaw (Y k) (bernoulliMeasure (1 : ℤ) (-1) p) P) :
    HasLaw (fun ω n ↦ gamblerCumulativeProfit Y n ω)
      (markovChainLaw (Measure.dirac 0) (integerWalk p)) P := by
  have hP : IsProbabilityMeasure P := hindep.iIndep.isProbabilityMeasure
  have hS : ∀ n : ℕ, AEMeasurable (gamblerCumulativeProfit Y n) P :=
    aemeasurable_gamblerCumulativeProfit fun k ↦ (hlaw k).aemeasurable
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton (Measure.dirac 0) (integerWalk p) hS]
  intro n w
  rw [prefixLaw_singleton_eq_measure hS w]
  by_cases hw0 : w 0 = 0
  · have hdirac : (Measure.dirac (0 : ℤ)) {w 0} = 1 := by simp [hw0]
    rw [hdirac, one_mul]
    have hevent : {ω : Ω | ∀ i : Fin (n + 1), gamblerCumulativeProfit Y i.1 ω = w i} =
        ⋂ i : Fin n, (fun ω ↦ Y i.1 ω) ⁻¹' {w i.succ - w i.castSucc} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
      · have h1 := h i.succ
        have h0 := h i.castSucc
        simp only [Fin.val_succ, Fin.val_castSucc, gamblerCumulativeProfit_succ] at h0 h1
        omega
      · have hrec : ∀ k : ℕ, (hk : k ≤ n) → gamblerCumulativeProfit Y k ω = w ⟨k, by omega⟩ := by
          intro k hk
          induction k with
          | zero => simp [hw0]
          | succ m ih =>
            have hprev := ih (by omega)
            have hstep := h ⟨m, by omega⟩
            change Y m ω = w ⟨m + 1, by omega⟩ - w ⟨m, by omega⟩ at hstep
            rw [gamblerCumulativeProfit_succ, hprev, hstep]
            omega
        exact hrec i.1 (Nat.lt_succ_iff.mp i.2)
    rw [hevent]
    have hind_fin : iIndepFun (fun i : Fin n ↦ Y i.1) P := hindep.precomp Fin.val_injective
    have hs_meas : ∀ i : Fin n,
        MeasurableSet[(inferInstance : MeasurableSpace ℤ).comap (fun ω ↦ Y i.1 ω)]
          ((fun ω ↦ Y i.1 ω) ⁻¹' {w i.succ - w i.castSucc}) :=
      fun i ↦ ⟨{w i.succ - w i.castSucc}, measurableSet_singleton _, rfl⟩
    rw [hind_fin.meas_iInter hs_meas]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hme := (hlaw i.1).measure_eq (p := fun z ↦ z = w i.succ - w i.castSucc)
      MeasurableSet.of_discrete
    change P ((fun ω ↦ Y i.1 ω) ⁻¹' {w i.succ - w i.castSucc}) =
      integerWalk p (w i.castSucc) {w i.succ}
    simpa [Set.preimage, Set.mem_singleton_iff, bernoulli_pm_one_eq_integerWalk] using hme
  · have hempty : {ω : Ω | ∀ i : Fin (n + 1), gamblerCumulativeProfit Y i.1 ω = w i} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hw0 ((h 0).symm.trans (gamblerCumulativeProfit_zero Y ω))
    have hdirac : (Measure.dirac (0 : ℤ)) {w 0} = 0 := by
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), Ne.symm hw0]
    rw [hempty, measure_empty, hdirac, zero_mul]

end GamblerRuinProcess

section GamblerRuinTheorems

private lemma one_sub_rho_pow_ne_zero {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hp_ne : (p : ℝ) ≠ 1 - (p : ℝ)) {N : ℕ} (hN : 0 < N) :
    ((1 - (p : ℝ)) / p) ^ N - 1 ≠ 0 := by
  have hρ_pos : 0 < (1 - (p : ℝ)) / p := div_pos (sub_pos.mpr hp1) hp0
  have hρ_ne : (1 - (p : ℝ)) / p ≠ 1 := fun h ↦ by
    rw [div_eq_one_iff_eq hp0.ne'] at h
    exact hp_ne h.symm
  exact sub_ne_zero.mpr fun h ↦ hρ_ne ((pow_eq_one_iff_of_nonneg hρ_pos.le hN.ne').mp h)

private lemma gambler_lintegral_to_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℤ} {p : unitInterval}
    (hX : HasLaw (fun ω n ↦ gamblerCumulativeProfit Y n ω)
      (markovChainLaw (Measure.dirac 0) (integerWalk p)) P)
    {A : Set ℤ} (hfin : (integerWalk p).meanSetHittingTime A 0 ≠ ⊤) :
    ∫ ω, (ENat.toENNReal
        (hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) A 0 ω)).toReal ∂P =
      (∫⁻ ω, ENat.toENNReal
        (hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) A 0 ω) ∂P).toReal := by
  have hm_top : (∫⁻ ω, ENat.toENNReal
      (hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) A 0 ω) ∂P) ≠ ⊤ := by
    rw [hX.lintegral_hittingAfter_eq MeasurableSet.of_discrete,
      lintegral_dirac' 0 ((integerWalk p).measurable_meanSetHittingTime MeasurableSet.of_discrete)]
    exact hfin
  have hm_path : Measurable (fun w : ℕ → ℤ ↦
      ENat.toENNReal (hittingAfter (fun k u ↦ u k) A 0 w)) :=
    (measurable_of_countable _).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (MeasurableSet.of_discrete : MeasurableSet A)).measurable'
  have hτ_aem : AEMeasurable (fun ω ↦ ENat.toENNReal
      (hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) A 0 ω)) P :=
    hm_path.aemeasurable.comp_aemeasurable hX.aemeasurable
  exact integral_toReal hτ_aem (ae_lt_top' hτ_aem hm_top)

/-- **Gambler's ruin probability (`integerWalk p`).** For `0 < (p : ℝ) < 1` and `0 < L + W`,
the probability that `integerWalk p` started at `0` reaches `-L` strictly before `W` equals
`W / (L + W)` when `p = 1 - p` and `1 - ((1 - p) / p)^L - 1` over `((1 - p) / p)^(L + W) - 1`
otherwise. -/
theorem theoGamblerRuin1 {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {L W : ℕ} (hLW : 0 < L + W) :
    (integerWalk p).hitBeforeProb {-(L : ℤ)} {(W : ℤ)} 0 =
      if (p : ℝ) = 1 - (p : ℝ) then (W : ℝ) / (L + W : ℝ)
      else 1 - (((1 - (p : ℝ)) / p) ^ L - 1) / (((1 - (p : ℝ)) / p) ^ (L + W) - 1) := by
  by_cases hL0 : L = 0
  · subst hL0
    have hW0 : (W : ℤ) ≠ 0 := by omega
    rw [Nat.cast_zero, neg_zero, (integerWalk p).hitBeforeProb_of_mem_left MeasurableSet.of_discrete
      MeasurableSet.of_discrete rfl (by simpa [eq_comm] using hW0)]
    split_ifs with hp_eq
    · have hWpos : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hWpos]
    · simp
  · by_cases hW0 : W = 0
    · subst hW0
      rw [Nat.cast_zero, (integerWalk p).hitBeforeProb_of_mem_right MeasurableSet.of_discrete rfl]
      split_ifs with hp_eq
      · simp
      · have hden : ((1 - (p : ℝ)) / p) ^ L - 1 ≠ 0 :=
          one_sub_rho_pow_ne_zero hp0 hp1 hp_eq (Nat.pos_of_ne_zero hL0)
        simp [div_self hden]
    · have hab : -(L : ℤ) < (W : ℤ) := by omega
      have hax : -(L : ℤ) ≤ 0 := by omega
      have hxb : (0 : ℤ) ≤ (W : ℤ) := by omega
      by_cases hp_eq : (p : ℝ) = 1 - (p : ℝ)
      · rw [ite_eq_left hp_eq]
        have hp_half : (p : ℝ) = 1 / 2 := by linarith
        rw [integerWalk_hitBeforeProb_left_of_eq_half hp_half hab hax hxb]
        push_cast; ring
      · rw [ite_eq_right hp_eq]
        have hp_ne : (p : ℝ) ≠ 1 / 2 := fun h ↦ hp_eq (by linarith)
        rw [integerWalk_hitBeforeProb_left_of_ne_half hp0 hp1 hp_ne hab hax hxb]
        have h1 : (0 : ℤ) - -(L : ℤ) = (L : ℤ) := by omega
        have h2 : (W : ℤ) - -(L : ℤ) = ((L + W : ℕ) : ℤ) := by omega
        rw [h1, h2, zpow_natCast, zpow_natCast]
        have hden1 : 1 - ((1 - (p : ℝ)) / p) ^ (L + W) ≠ 0 := by
          have := one_sub_rho_pow_ne_zero hp0 hp1 hp_eq hLW
          intro h; exact this (by linarith)
        have hden2 : ((1 - (p : ℝ)) / p) ^ (L + W) - 1 ≠ 0 :=
          one_sub_rho_pow_ne_zero hp0 hp1 hp_eq hLW
        field_simp [hden1, hden2]; ring

/-- **Gambler's ruin probability (`HasLaw` process form).** Any stochastic process `X` whose path
has law `markovChainLaw (Measure.dirac 0) (integerWalk p)` hits `-L` strictly before `W` with the
probability given by `theoGamblerRuin1`. -/
theorem theoGamblerRuin1_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac 0) (integerWalk p)) P)
    {L W : ℕ} (hLW : 0 < L + W) :
    P.real {ω | hittingAfter X {-(L : ℤ)} 0 ω < hittingAfter X {(W : ℤ)} 0 ω} =
      if (p : ℝ) = 1 - (p : ℝ) then (W : ℝ) / (L + W : ℝ)
      else 1 - (((1 - (p : ℝ)) / p) ^ L - 1) / (((1 - (p : ℝ)) / p) ^ (L + W) - 1) := by
  have hm : MeasurableSet (hitBeforeEvent ({-(L : ℤ)} : Set ℤ) {(W : ℤ)}) :=
    measurableSet_hitBeforeEvent MeasurableSet.of_discrete MeasurableSet.of_discrete
  have heq : {ω | hittingAfter X {-(L : ℤ)} 0 ω < hittingAfter X {(W : ℤ)} 0 ω} =
      (fun ω n ↦ X n ω) ⁻¹' hitBeforeEvent ({-(L : ℤ)} : Set ℤ) {(W : ℤ)} := by
    ext ω; simp [mem_hitBeforeEvent_iff]; rfl
  rw [heq, measureReal_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hm, hX.map_eq,
    ← measureReal_def, ← Kernel.hitBeforeProb_def]
  exact theoGamblerRuin1 hp0 hp1 hLW

/-- **Gambler's ruin probability for i.i.d. `±1` partial sums.** For i.i.d. `±1` step variables
`(Y k)` with success probability `p`, the cumulative profit `S_n = Y_0 + ⋯ + Y_{n-1}` hits `-L`
strictly before `W` with the probability given by `theoGamblerRuin1`. -/
theorem theoGamblerRuin1_process {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℤ} {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k : ℕ, HasLaw (Y k) (bernoulliMeasure (1 : ℤ) (-1) p) P)
    {L W : ℕ} (hLW : 0 < L + W) :
    P.real {ω |
        hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) {-(L : ℤ)} 0 ω <
          hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) {(W : ℤ)} 0 ω} =
      if (p : ℝ) = 1 - (p : ℝ) then (W : ℝ) / (L + W : ℝ)
      else 1 - (((1 - (p : ℝ)) / p) ^ L - 1) / (((1 - (p : ℝ)) / p) ^ (L + W) - 1) :=
  theoGamblerRuin1_hasLaw hp0 hp1 (hasLaw_gamblerCumulativeProfit hindep hlaw) hLW

/-- For `0 < L + W`, hitting `-L` strictly before `W` coincides pathwise with stopping at `T(-L, W)`
at value `-L`. -/
theorem hittingAfter_lt_iff_gamblerStoppingTime_eq {Ω : Type*} {S : ℕ → Ω → ℤ} {L W : ℕ}
    (hLW : 0 < L + W) (ω : Ω) :
    hittingAfter S {-(L : ℤ)} 0 ω < hittingAfter S {(W : ℤ)} 0 ω ↔
      ∃ n : ℕ, hittingAfter S ({-(L : ℤ), (W : ℤ)} : Set ℤ) 0 ω = (n : WithTop ℕ) ∧
        S n ω = -(L : ℤ) := by
  have hdisj : Disjoint ({-(L : ℤ)} : Set ℤ) {(W : ℤ)} := by
    rw [Set.disjoint_singleton]; omega
  set tL := hittingAfter S {-(L : ℤ)} 0 ω
  set tW := hittingAfter S {(W : ℤ)} 0 ω
  have hmin : hittingAfter S ({-(L : ℤ), (W : ℤ)} : Set ℤ) 0 ω = min tL tW := by
    rw [Set.insert_eq, hittingAfter_union]
  constructor
  · intro hlt
    have hne : tL ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hmem := hittingAfter_mem_set_of_ne_top (u := S) (s := {-(L : ℤ)}) (n := 0) (ω := ω) hne
    have hn'' : tL = WithTop.some n := hn.symm
    have hSn : S n ω = -(L : ℤ) := by
      change S (WithTop.some n).untopA ω ∈ ({-(L : ℤ)} : Set ℤ)
      exact hn'' ▸ hmem
    refine ⟨n, ?_, hSn⟩
    rw [hmin, min_eq_left hlt.le, ← hn]; rfl
  · rintro ⟨n, hn, hSn⟩
    rw [hmin] at hn
    have hL_le : tL ≤ (n : WithTop ℕ) :=
      hittingAfter_le_of_mem (u := S) (Nat.zero_le n) (by simp [hSn])
    have hW_ge : (n : WithTop ℕ) ≤ tW := hn ▸ min_le_right tL tW
    have hL_eq : tL = (n : WithTop ℕ) := le_antisymm hL_le (hn ▸ min_le_left tL tW)
    refine lt_of_eq_of_lt hL_eq ?_
    rcases eq_or_lt_of_le hW_ge with hW_eq | hW_lt
    · exfalso
      have hneW : tW ≠ ⊤ := by rw [← hW_eq]; exact WithTop.coe_ne_top
      have hmemW := hittingAfter_mem_set_of_ne_top (u := S) (s := {(W : ℤ)}) (n := 0) (ω := ω) hneW
      have hW_eq'' : tW = WithTop.some n := hW_eq.symm
      have hSnW : S n ω = (W : ℤ) := by
        change S (WithTop.some n).untopA ω ∈ ({(W : ℤ)} : Set ℤ)
        exact hW_eq'' ▸ hmemW
      exact Set.disjoint_left.mp hdisj hSn hSnW
    · exact hW_lt

/-- **Gambler's ruin probability (`S_{T(-L, W)} = -L` event form).** For i.i.d. `±1` step
variables `(Y k)`, the real probability of `{ω | ∃ n, T(-L, W) ω = n ∧ S_n ω = -L}` equals the
formula of `theoGamblerRuin1`. -/
theorem theoGamblerRuin1_process_stopped {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℤ} {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k : ℕ, HasLaw (Y k) (bernoulliMeasure (1 : ℤ) (-1) p) P)
    {L W : ℕ} (hLW : 0 < L + W) :
    P.real {ω | ∃ n : ℕ, gamblerStoppingTime Y L W ω = (n : WithTop ℕ) ∧
        gamblerCumulativeProfit Y n ω = -(L : ℤ)} =
      if (p : ℝ) = 1 - (p : ℝ) then (W : ℝ) / (L + W : ℝ)
      else 1 - (((1 - (p : ℝ)) / p) ^ L - 1) / (((1 - (p : ℝ)) / p) ^ (L + W) - 1) := by
  have heq : {ω | ∃ n : ℕ, gamblerStoppingTime Y L W ω = (n : WithTop ℕ) ∧
        gamblerCumulativeProfit Y n ω = -(L : ℤ)} =
      {ω | hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) {-(L : ℤ)} 0 ω <
        hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) {(W : ℤ)} 0 ω} := by
    ext ω
    exact (hittingAfter_lt_iff_gamblerStoppingTime_eq hLW ω).symm
  rw [heq]
  exact theoGamblerRuin1_process hp0 hp1 hindep hlaw hLW

/-- **Expected gambler's ruin duration (`integerWalk p`).** For `0 < (p : ℝ) < 1` and any
`L W : ℕ`, the real expected hitting time of `{-L, W}` started at `0` equals `L * W` when
`p = 1 - p` and `((L + W) / ((1 - p) - p)) * (L / (L + W) - (((1 - p) / p)^L - 1) /
(((1 - p) / p)^(L + W) - 1))` otherwise. -/
theorem theoGamblerRuin2 {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {L W : ℕ} :
    ((integerWalk p).meanSetHittingTime ({-(L : ℤ), (W : ℤ)} : Set ℤ) 0).toReal =
      if (p : ℝ) = 1 - (p : ℝ) then (L : ℝ) * W
      else ((L + W : ℝ) / ((1 - (p : ℝ)) - p)) *
        ((L : ℝ) / (L + W) -
          (((1 - (p : ℝ)) / p) ^ L - 1) / (((1 - (p : ℝ)) / p) ^ (L + W) - 1)) := by
  by_cases hL0 : L = 0
  · subst hL0
    rw [(integerWalk p).meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete
      (by simp), ENNReal.toReal_zero]
    split_ifs <;> simp
  · by_cases hW0 : W = 0
    · subst hW0
      rw [(integerWalk p).meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete
        (by simp), ENNReal.toReal_zero]
      split_ifs with hp_eq
      · simp
      · have hLpos : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0
        have hden : ((1 - (p : ℝ)) / p) ^ L - 1 ≠ 0 :=
          one_sub_rho_pow_ne_zero hp0 hp1 hp_eq (Nat.pos_of_ne_zero hL0)
        simp [div_self hLpos, div_self hden]
    · have hab : -(L : ℤ) < (W : ℤ) := by omega
      have hax : -(L : ℤ) ≤ 0 := by omega
      have hxb : (0 : ℤ) ≤ (W : ℤ) := by omega
      by_cases hp_eq : (p : ℝ) = 1 - (p : ℝ)
      · rw [ite_eq_left hp_eq]
        have hp_half : (p : ℝ) = 1 / 2 := by linarith
        rw [integerWalk_toReal_meanSetHittingTime_pair_of_eq_half hp_half hab hax hxb]
        push_cast; ring
      · rw [ite_eq_right hp_eq]
        have hp_ne : (p : ℝ) ≠ 1 / 2 := fun h ↦ hp_eq (by linarith)
        rw [integerWalk_toReal_meanSetHittingTime_pair_of_ne_half hp0 hp1 hp_ne hab hax hxb]
        have h1 : (0 : ℤ) - -(L : ℤ) = (L : ℤ) := by omega
        have h2 : (W : ℤ) - -(L : ℤ) = ((L + W : ℕ) : ℤ) := by omega
        rw [h1, h2, zpow_natCast, zpow_natCast]
        have hLW_pos : 0 < L + W := by omega
        have hLW_ne : (L : ℝ) + (W : ℝ) ≠ 0 := by positivity
        have hqmp_ne : (1 - (p : ℝ)) - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp_eq)
        have h1m2p_ne : 1 - 2 * (p : ℝ) ≠ 0 := fun h ↦ hp_eq (by linarith)
        have hden1 : 1 - ((1 - (p : ℝ)) / p) ^ (L + W) ≠ 0 := by
          have := one_sub_rho_pow_ne_zero hp0 hp1 hp_eq hLW_pos
          intro h; exact this (by linarith)
        have hden2 : ((1 - (p : ℝ)) / p) ^ (L + W) - 1 ≠ 0 :=
          one_sub_rho_pow_ne_zero hp0 hp1 hp_eq hLW_pos
        push_cast; field_simp [hLW_ne, hqmp_ne, h1m2p_ne, hden1, hden2]; ring

/-- **Finiteness and `ℝ≥0∞` form of the expected gambler's ruin duration (`integerWalk p`).** -/
theorem theoGamblerRuin2_ennreal {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {L W : ℕ} :
    (integerWalk p).meanSetHittingTime ({-(L : ℤ), (W : ℤ)} : Set ℤ) 0 ≠ ⊤ ∧
      (integerWalk p).meanSetHittingTime ({-(L : ℤ), (W : ℤ)} : Set ℤ) 0 =
        ENNReal.ofReal (if (p : ℝ) = 1 - (p : ℝ) then (L : ℝ) * W
          else ((L + W : ℝ) / ((1 - (p : ℝ)) - p)) *
            ((L : ℝ) / (L + W) -
              (((1 - (p : ℝ)) / p) ^ L - 1) / (((1 - (p : ℝ)) / p) ^ (L + W) - 1))) := by
  have hne : (integerWalk p).meanSetHittingTime ({-(L : ℤ), (W : ℤ)} : Set ℤ) 0 ≠ ⊤ := by
    by_cases hL0 : L = 0
    · subst hL0
      rw [(integerWalk p).meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete (by simp)]
      exact ENNReal.zero_ne_top
    · by_cases hW0 : W = 0
      · subst hW0
        rw [(integerWalk p).meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete (by simp)]
        exact ENNReal.zero_ne_top
      · exact integerWalk_meanSetHittingTime_pair_ne_top hp0 (by omega) (by omega) (by omega)
  refine ⟨hne, ?_⟩
  rw [← theoGamblerRuin2 hp0 hp1, ENNReal.ofReal_toReal hne]

/-- **Expected gambler's ruin duration (`HasLaw` process form).** -/
theorem theoGamblerRuin2_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac 0) (integerWalk p)) P)
    {L W : ℕ} :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X ({-(L : ℤ), (W : ℤ)} : Set ℤ) 0 ω) ∂P).toReal =
      if (p : ℝ) = 1 - (p : ℝ) then (L : ℝ) * W
      else ((L + W : ℝ) / ((1 - (p : ℝ)) - p)) *
        ((L : ℝ) / (L + W) -
          (((1 - (p : ℝ)) / p) ^ L - 1) / (((1 - (p : ℝ)) / p) ^ (L + W) - 1)) := by
  rw [hX.lintegral_hittingAfter_eq MeasurableSet.of_discrete,
    lintegral_dirac' 0 ((integerWalk p).measurable_meanSetHittingTime MeasurableSet.of_discrete),
    theoGamblerRuin2 hp0 hp1]

/-- **Expected gambler's ruin duration for i.i.d. `±1` partial sums (`lintegral.toReal` form).** -/
theorem theoGamblerRuin2_process {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℤ} {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k : ℕ, HasLaw (Y k) (bernoulliMeasure (1 : ℤ) (-1) p) P)
    {L W : ℕ} :
    (∫⁻ ω, ENat.toENNReal (gamblerStoppingTime Y L W ω) ∂P).toReal =
      if (p : ℝ) = 1 - (p : ℝ) then (L : ℝ) * W
      else ((L + W : ℝ) / ((1 - (p : ℝ)) - p)) *
        ((L : ℝ) / (L + W) -
          (((1 - (p : ℝ)) / p) ^ L - 1) / (((1 - (p : ℝ)) / p) ^ (L + W) - 1)) :=
  theoGamblerRuin2_hasLaw hp0 hp1 (hasLaw_gamblerCumulativeProfit hindep hlaw)

/-- **Expected gambler's ruin duration for i.i.d. `±1` partial sums (Bochner integral form).** -/
theorem theoGamblerRuin2_process_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℤ} {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k : ℕ, HasLaw (Y k) (bernoulliMeasure (1 : ℤ) (-1) p) P)
    {L W : ℕ} :
    ∫ ω, (ENat.toENNReal (gamblerStoppingTime Y L W ω)).toReal ∂P =
      if (p : ℝ) = 1 - (p : ℝ) then (L : ℝ) * W
      else ((L + W : ℝ) / ((1 - (p : ℝ)) - p)) *
        ((L : ℝ) / (L + W) -
          (((1 - (p : ℝ)) / p) ^ L - 1) / (((1 - (p : ℝ)) / p) ^ (L + W) - 1)) := by
  simp_rw [gamblerStoppingTime_def]
  rw [gambler_lintegral_to_integral (hasLaw_gamblerCumulativeProfit hindep hlaw)
    (theoGamblerRuin2_ennreal hp0 hp1).1]
  exact theoGamblerRuin2_process hp0 hp1 hindep hlaw

end GamblerRuinTheorems

section OneSidedLimits

private lemma lintegral_bernoulliMeasure {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (u v : α) (p : unitInterval) (f : α → ℝ≥0∞) :
    ∫⁻ y, f y ∂bernoulliMeasure u v p =
      ENNReal.ofReal (p : ℝ) * f u + ENNReal.ofReal (1 - (p : ℝ)) * f v := by
  rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable f),
    lintegral_dirac' _ (measurable_of_countable f)]
  simp only [ENNReal.smul_def, smul_eq_mul]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

private lemma lintegral_integerWalk_apply (p : unitInterval) (z : ℤ) (f : ℤ → ℝ≥0∞) :
    ∫⁻ y, f y ∂integerWalk p z =
      ENNReal.ofReal (p : ℝ) * f (z + 1) + ENNReal.ofReal (1 - (p : ℝ)) * f (z - 1) := by
  rw [integerWalk_apply, lintegral_bernoulliMeasure]

private lemma ae_unit_steps_integerWalk (p : unitInterval) (x : ℤ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (integerWalk p),
      ω 0 = x ∧ ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1 := by
  refine Filter.Eventually.and (markovChainLaw_dirac_ae_apply_zero (integerWalk p) x) ?_
  rw [ae_all_iff]; intro n
  let s : Set (ℤ × ℤ) := {q | q.2 = q.1 + 1 ∨ q.2 = q.1 - 1}
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  change ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (integerWalk p), (ω n, ω (n + 1)) ∈ s
  rw [ae_iff]
  change markovChainLaw (Measure.dirac x) (integerWalk p)
    ((fun ω : ℕ → ℤ ↦ (ω n, ω (n + 1))) ⁻¹' sᶜ) = 0
  rw [← Measure.map_apply (by fun_prop) hs.compl, markovChainLaw_map_pair_succ,
    Measure.compProd_apply hs.compl]
  have hzero : ∀ z : ℤ, (integerWalk p) z (Prod.mk z ⁻¹' s)ᶜ = 0 := fun z ↦ by
    rw [integerWalk_apply]
    apply bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete <;> simp [s]
  simp_rw [Set.preimage_compl, hzero, lintegral_zero]

private lemma hittingAfter_Ici_eq_singleton {b : ℤ} {ω : ℕ → ℤ} (h0 : ω 0 ≤ b)
    (hstep : ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1) :
    hittingAfter (fun k w ↦ w k) (Set.Ici b) 0 ω =
      hittingAfter (fun k w ↦ w k) {b} 0 ω := by
  refine le_antisymm
    (hittingAfter_apply_anti _ 0 ω (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))) ?_
  induction h : hittingAfter (fun k w ↦ w k) (Set.Ici b) 0 ω using WithTop.recTopCoe with
  | top => exact le_top
  | coe m =>
    have hm_mem : b ≤ ω m := by
      have hm' := hittingAfter_mem_set_of_ne_top (u := fun k (w : ℕ → ℤ) ↦ w k)
        (s := Set.Ici b) (n := 0) (ω := ω) (by simp [h])
      rwa [h] at hm'
    refine hittingAfter_le_of_mem (u := fun k (w : ℕ → ℤ) ↦ w k) (Nat.zero_le m) ?_
    rw [Set.mem_singleton_iff]
    cases m with
    | zero => exact le_antisymm h0 hm_mem
    | succ k =>
      have hnot : ¬ hittingAfter (fun j w ↦ w j) (Set.Ici b) 0 ω ≤ WithTop.some k := by
        rw [h]; exact not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k))
      rw [hittingAfter_le_iff (i := k)] at hnot; push Not at hnot
      have hk_lt : ω k < b := lt_of_not_ge (hnot k ⟨Nat.zero_le k, le_rfl⟩)
      rcases hstep k with hk1 | hk2 <;> omega

private lemma meanSetHittingTime_Ici_eq_singleton (p : unitInterval) {b x : ℤ} (hxb : x ≤ b) :
    (integerWalk p).meanSetHittingTime (Set.Ici b) x =
      (integerWalk p).meanSetHittingTime {b} x := by
  rw [Kernel.meanSetHittingTime_def, Kernel.meanSetHittingTime_def]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_unit_steps_integerWalk p x] with ω ⟨h0, hstep⟩
  rw [hittingAfter_Ici_eq_singleton (h0 ▸ hxb) hstep]

private lemma meanSetHittingTime_integerWalk_one_eq (k : ℕ) (x b : ℤ) (h : x + k = b) :
    (integerWalk 1).meanSetHittingTime {b} x = k := by
  induction k generalizing x with
  | zero =>
    have hxb : x = b := by omega
    rw [Nat.cast_zero]
    exact (integerWalk 1).meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete hxb
  | succ k ih =>
    have hne : x ∉ ({b} : Set ℤ) := by simp; omega
    have hstep : integerWalk 1 x = Measure.dirac (x + 1) := by
      rw [integerWalk_one, Kernel.deterministic_apply]
    have hmeas := (integerWalk 1).measurable_meanSetHittingTime (A := {b}) MeasurableSet.of_discrete
    rw [(integerWalk 1).meanSetHittingTime_eq_one_add_lintegral MeasurableSet.of_discrete hne,
      hstep, lintegral_dirac' _ hmeas, ih (x + 1) (by omega), Nat.cast_add, Nat.cast_one, add_comm]

private lemma meanSetHittingTime_integerWalk_symm (p : unitInterval) (a x : ℤ) :
    (integerWalk p).meanSetHittingTime {a} x =
      (integerWalk (unitInterval.symm p)).meanSetHittingTime {-a} (-x) := by
  have hmap_k : ∀ z : ℤ, (integerWalk p z).map (fun y ↦ -y) =
      integerWalk (unitInterval.symm p) (-z) := fun z ↦ by
    rw [integerWalk_apply, map_bernoulliMeasure' _ _ measurable_neg, integerWalk_apply,
      bernoulliMeasure_def, bernoulliMeasure_def, unitInterval.symm_symm, add_comm]
    simp [sub_eq_add_neg, add_comm]
  let negPath : (ℕ → ℤ) → (ℕ → ℤ) := fun ω n ↦ -(ω n)
  have hnegPath : Measurable negPath :=
    measurable_pi_iff.mpr fun n ↦ measurable_neg.comp (measurable_pi_apply n)
  have hlaw : (markovChainLaw (Measure.dirac x) (integerWalk p)).map negPath =
      markovChainLaw (Measure.dirac (-x)) (integerWalk (unitInterval.symm p)) := by
    rw [Measure.markovChainLaw_map_comp _ _ _ measurable_neg hmap_k,
      Measure.map_dirac' measurable_neg]
  have hhit : ∀ ω : ℕ → ℤ,
      ENat.toENNReal (hittingAfter (fun k (w : ℕ → ℤ) ↦ w k) {-a} 0 (negPath ω)) =
        ENat.toENNReal (hittingAfter (fun k (w : ℕ → ℤ) ↦ w k) {a} 0 ω) := fun ω ↦ by
    congr 1
    apply WithTop.eq_of_forall_le_coe_iff; intro m
    simp only [hittingAfter_le_iff, Set.mem_singleton_iff, negPath]
    exact exists_congr fun j ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have hm : Measurable (fun w : ℕ → ℤ ↦
      ENat.toENNReal (hittingAfter (fun k u ↦ u k) {-a} 0 w)) :=
    (measurable_of_countable _).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton (-a))).measurable'
  rw [Kernel.meanSetHittingTime_def, Kernel.meanSetHittingTime_def, ← hlaw,
    lintegral_map hm hnegPath]
  exact lintegral_congr fun ω ↦ (hhit ω).symm

private lemma tendsto_geom_diff_rem {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ ((d : ℝ) + (n : ℝ) + 1) *
        ((r ^ (n + 1) - r ^ (d + n + 1)) / (1 - r ^ (d + n + 1))))
      Filter.atTop (nhds 0) := by
  have hadd : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + ((d : ℝ) + 1)) * r ^ n)
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun n : ℕ ↦ ((d : ℝ) + 1) * r ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    have h12 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n + ((d : ℝ) + 1) * r ^ n)
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).add h2
    exact h12.congr fun n ↦ by ring
  have hnum1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + ((d : ℝ) + 1)) * r ^ (n + 1))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ r * (((n : ℝ) + ((d : ℝ) + 1)) * r ^ n))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := r)).mul hadd
    exact h1.congr fun n ↦ by rw [pow_succ']; ring
  have hnum2 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + ((d : ℝ) + 1)) * r ^ (d + n + 1))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun n : ℕ ↦ r ^ d * (((n : ℝ) + ((d : ℝ) + 1)) * r ^ (n + 1)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := r ^ d)).mul hnum1
    exact h2.congr fun n ↦ by rw [show d + n + 1 = d + (n + 1) by omega, pow_add]; ring
  have hden : Filter.Tendsto (fun n : ℕ ↦ 1 - r ^ (d + n + 1)) Filter.atTop (nhds 1) := by
    have hp0' : Filter.Tendsto (fun n : ℕ ↦ r ^ (d + n + 1)) Filter.atTop (nhds 0) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
        (Filter.tendsto_add_atTop_nat (d + 1))).congr fun n ↦ by
        dsimp [Function.comp_def]; congr 1; omega
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp0'
  have hq : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) + ((d : ℝ) + 1)) * r ^ (n + 1) -
        ((n : ℝ) + ((d : ℝ) + 1)) * r ^ (d + n + 1)) / (1 - r ^ (d + n + 1)))
      Filter.atTop (nhds 0) := by
    simpa only [Pi.div_def, sub_zero, zero_div] using (hnum1.sub hnum2).div hden one_ne_zero
  exact hq.congr fun n ↦ by ring

/-- **One-sided expected hitting time under upward drift (`integerWalk p`, `ℝ≥0∞` form).**
When `1 - p < p` and `x ≤ W`, the mean hitting time of `{W}` from `x` is
`ENNReal.ofReal ((W - x) / (p - (1 - p)))`. -/
theorem corGamblerRuinRight {p : unitInterval} (hp : 1 - (p : ℝ) < (p : ℝ))
    {W : ℕ} {x : ℤ} (hxW : x ≤ (W : ℤ)) :
    (integerWalk p).meanSetHittingTime {(W : ℤ)} x =
      ENNReal.ofReal (((W - x : ℤ) : ℝ) / ((p : ℝ) - (1 - p))) := by
  have hp0 : 0 < (p : ℝ) := by linarith [unitInterval.nonneg p]
  have hdrift : 0 < (p : ℝ) - (1 - p) := sub_pos.mpr hp
  by_cases hp1_eq : (p : ℝ) = 1
  · have hp_one : p = 1 := Subtype.ext hp1_eq
    subst hp_one
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxW)
    rw [meanSetHittingTime_integerWalk_one_eq k x (W : ℤ) (by omega), hk]
    simp [ENNReal.ofReal_natCast]
  · have hp1 : (p : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one p) hp1_eq
    have hupper : (integerWalk p).meanSetHittingTime {(W : ℤ)} x ≤
        ENNReal.ofReal (((W - x : ℤ) : ℝ) / ((p : ℝ) - (1 - p))) := by
      let φ : ℤ → ℝ := fun z ↦ (((W : ℤ) - z : ℤ) : ℝ) / ((p : ℝ) - (1 - p))
      let g : ℤ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (if z < (W : ℤ) then φ z else 0)
      have hg_val : ∀ {z : ℤ}, z ≤ (W : ℤ) → g z = ENNReal.ofReal (φ z) := fun {z} hz ↦ by
        dsimp only [g]
        rcases eq_or_lt_of_le hz with rfl | hlt
        · simp [φ]
        · rw [ite_eq_left hlt]
      have hφ_nn : ∀ {z : ℤ}, z ≤ (W : ℤ) → 0 ≤ φ z := fun {z} hz ↦
        div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (W : ℤ) - z)) hdrift.le
      have hsuper := (integerWalk p).meanSetHittingTime_le_of_superharmonic (A := Set.Ici (W : ℤ))
        MeasurableSet.of_discrete (measurable_of_countable g) (fun z hz ↦ by
          simp only [Set.mem_Ici, not_le] at hz
          rw [lintegral_integerWalk_apply, hg_val hz.le, hg_val (by omega), hg_val (by omega),
            ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1.le),
            ← ENNReal.ofReal_add (mul_nonneg hp0.le (hφ_nn (by omega)))
              (mul_nonneg (sub_nonneg.mpr hp1.le) (hφ_nn (by omega))),
            ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (add_nonneg
              (mul_nonneg hp0.le (hφ_nn (by omega)))
              (mul_nonneg (sub_nonneg.mpr hp1.le) (hφ_nn (by omega))))]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          dsimp only [φ]; push_cast; field_simp [hdrift.ne']; ring)
        x
      rw [meanSetHittingTime_Ici_eq_singleton p hxW, hg_val hxW] at hsuper
      exact hsuper
    refine le_antisymm hupper ?_
    rcases eq_or_lt_of_le hxW with rfl | hlt
    · simp
    · let ρ : ℝ := (1 - (p : ℝ)) / p
      have hρ0 : 0 ≤ ρ := (div_pos (sub_pos.mpr hp1) hp0).le
      have hρ1 : ρ < 1 := (div_lt_one hp0).mpr hp
      have hp_ne : (p : ℝ) ≠ 1 / 2 := by linarith
      let d : ℕ := ((W : ℤ) - x).toNat
      have hd : (d : ℤ) = (W : ℤ) - x := Int.toNat_of_nonneg (by omega)
      let f : ℕ → ℝ := fun n ↦
        (1 / (1 - 2 * (p : ℝ))) *
          ((((n + 1 : ℕ) : ℤ) : ℝ) - ((((d + n + 1 : ℕ) : ℤ) : ℝ) *
            ((1 - ρ ^ (n + 1)) / (1 - ρ ^ (d + n + 1)))))
      have hle_f : ∀ n : ℕ, ENNReal.ofReal (f n) ≤ (integerWalk p).meanSetHittingTime {(W : ℤ)} x :=
        fun n ↦ by
        let a : ℤ := x - ((n + 1 : ℕ) : ℤ)
        have hsub : ({(W : ℤ)} : Set ℤ) ⊆ ({a, (W : ℤ)} : Set ℤ) := by
          intro y hy; simp only [Set.mem_singleton_iff] at hy; simp [hy]
        have hanti := (integerWalk p).meanSetHittingTime_anti x hsub
        have hpair := integerWalk_meanSetHittingTime_pair_of_ne_half hp0 hp1 hp_ne
          (by omega : a < (W : ℤ)) (by omega : a ≤ x) hxW
        rw [show x - a = ((n + 1 : ℕ) : ℤ) by omega,
          show (W : ℤ) - a = ((d + n + 1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast] at hpair
        exact hpair ▸ hanti
      have hf_eq : f = fun n : ℕ ↦ (((W : ℤ) - x : ℤ) : ℝ) / ((p : ℝ) - (1 - p)) +
          (((d : ℝ) + (n : ℝ) + 1) * ((ρ ^ (n + 1) - ρ ^ (d + n + 1)) / (1 - ρ ^ (d + n + 1)))) /
            (1 - 2 * (p : ℝ)) := by
        ext n; dsimp only [f]
        have hden_ne : 1 - ρ ^ (d + n + 1) ≠ 0 := by
          have := pow_lt_one₀ hρ0 hρ1 (show d + n + 1 ≠ 0 by omega); linarith
        have h12p : 1 - 2 * (p : ℝ) ≠ 0 := by linarith
        have hdx : (((W : ℤ) - x : ℤ) : ℝ) = (d : ℝ) := by rw [← hd, Int.cast_natCast]
        rw [hdx]; push_cast; field_simp [hden_ne, h12p]; ring
      have htend_f : Filter.Tendsto f Filter.atTop
          (nhds ((((W : ℤ) - x : ℤ) : ℝ) / ((p : ℝ) - (1 - p)))) := by
        rw [hf_eq]
        simpa only [zero_div, add_zero] using tendsto_const_nhds.add
          ((tendsto_geom_diff_rem hρ0 hρ1 d).div_const (1 - 2 * (p : ℝ)))
      exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_f) hle_f

/-- **One-sided expected hitting time under upward drift (`integerWalk p`, `toReal` form).** -/
theorem corGamblerRuinRight_toReal {p : unitInterval} (hp : 1 - (p : ℝ) < (p : ℝ))
    {W : ℕ} {x : ℤ} (hxW : x ≤ (W : ℤ)) :
    ((integerWalk p).meanSetHittingTime {(W : ℤ)} x).toReal =
      (((W - x : ℤ) : ℝ) / ((p : ℝ) - (1 - p))) := by
  rw [corGamblerRuinRight hp hxW, ENNReal.toReal_ofReal]
  exact div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (W : ℤ) - x)) (sub_nonneg.mpr hp.le)

/-- **One-sided expected hitting time from `0` under upward drift (`ℝ≥0∞` form).** -/
theorem corGamblerRuinRight_zero {p : unitInterval} (hp : 1 - (p : ℝ) < (p : ℝ)) (W : ℕ) :
    (integerWalk p).meanSetHittingTime {(W : ℤ)} 0 =
      ENNReal.ofReal ((W : ℝ) / ((p : ℝ) - (1 - p))) := by
  simpa using corGamblerRuinRight hp (W := W) (x := 0) (by omega)

/-- **One-sided expected hitting time from `0` under upward drift (`toReal` form).** -/
theorem corGamblerRuinRight_zero_toReal {p : unitInterval} (hp : 1 - (p : ℝ) < (p : ℝ)) (W : ℕ) :
    ((integerWalk p).meanSetHittingTime {(W : ℤ)} 0).toReal =
      (W : ℝ) / ((p : ℝ) - (1 - p)) := by
  simpa using corGamblerRuinRight_toReal hp (W := W) (x := 0) (by omega)

/-- **One-sided expected hitting time under upward drift (`HasLaw` process form).** -/
theorem corGamblerRuinRight_process {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℤ} {p : unitInterval} (hp : 1 - (p : ℝ) < (p : ℝ))
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k : ℕ, HasLaw (Y k) (bernoulliMeasure (1 : ℤ) (-1) p) P) (W : ℕ) :
    (∫⁻ ω, ENat.toENNReal
        (hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) {(W : ℤ)} 0 ω) ∂P).toReal =
      (W : ℝ) / ((p : ℝ) - (1 - p)) := by
  have hX := hasLaw_gamblerCumulativeProfit hindep hlaw
  rw [hX.lintegral_hittingAfter_eq MeasurableSet.of_discrete,
    lintegral_dirac' 0 ((integerWalk p).measurable_meanSetHittingTime MeasurableSet.of_discrete)]
  exact corGamblerRuinRight_zero_toReal hp W

/-- **One-sided expected hitting time under upward drift (Bochner integral form).** -/
theorem corGamblerRuinRight_process_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℤ} {p : unitInterval} (hp : 1 - (p : ℝ) < (p : ℝ))
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k : ℕ, HasLaw (Y k) (bernoulliMeasure (1 : ℤ) (-1) p) P) (W : ℕ) :
    ∫ ω, (ENat.toENNReal
        (hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) {(W : ℤ)} 0 ω)).toReal ∂P =
      (W : ℝ) / ((p : ℝ) - (1 - p)) := by
  rw [gambler_lintegral_to_integral (hasLaw_gamblerCumulativeProfit hindep hlaw)
    (by rw [corGamblerRuinRight_zero hp W]; exact ENNReal.ofReal_ne_top)]
  exact corGamblerRuinRight_process hp hindep hlaw W

/-- **One-sided expected hitting time under downward drift (`integerWalk p`, `ℝ≥0∞` form).**
When `p < 1 - p` and `-L ≤ x`, the mean hitting time of `{-L}` from `x` is
`ENNReal.ofReal ((x - (-L)) / ((1 - p) - p))`. -/
theorem corGamblerRuinLeft {p : unitInterval} (hp : (p : ℝ) < 1 - (p : ℝ))
    {L : ℕ} {x : ℤ} (hLx : -(L : ℤ) ≤ x) :
    (integerWalk p).meanSetHittingTime {-(L : ℤ)} x =
      ENNReal.ofReal (((x - (-(L : ℤ)) : ℤ) : ℝ) / ((1 - (p : ℝ)) - p)) := by
  rw [meanSetHittingTime_integerWalk_symm]
  have hsym : 1 - ((unitInterval.symm p : unitInterval) : ℝ) < (unitInterval.symm p : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hright := corGamblerRuinRight hsym (W := L) (x := -x) (by omega)
  simp only [neg_neg, unitInterval.coe_symm_eq] at hright ⊢
  rw [hright]
  congr 1
  have hnum : (((L : ℤ) - -x : ℤ) : ℝ) = ((x - -(L : ℤ) : ℤ) : ℝ) := by push_cast; ring
  have hden : (1 - (p : ℝ)) - (1 - (1 - (p : ℝ))) = (1 - (p : ℝ)) - p := by ring
  rw [hnum, hden]

/-- **One-sided expected hitting time under downward drift (`integerWalk p`, `toReal` form).** -/
theorem corGamblerRuinLeft_toReal {p : unitInterval} (hp : (p : ℝ) < 1 - (p : ℝ))
    {L : ℕ} {x : ℤ} (hLx : -(L : ℤ) ≤ x) :
    ((integerWalk p).meanSetHittingTime {-(L : ℤ)} x).toReal =
      (((x - (-(L : ℤ)) : ℤ) : ℝ) / ((1 - (p : ℝ)) - p)) := by
  rw [corGamblerRuinLeft hp hLx, ENNReal.toReal_ofReal]
  exact div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ x - -(L : ℤ))) (sub_nonneg.mpr hp.le)

/-- **One-sided expected hitting time from `0` under downward drift (`ℝ≥0∞` form).** -/
theorem corGamblerRuinLeft_zero {p : unitInterval} (hp : (p : ℝ) < 1 - (p : ℝ)) (L : ℕ) :
    (integerWalk p).meanSetHittingTime {-(L : ℤ)} 0 =
      ENNReal.ofReal ((L : ℝ) / ((1 - (p : ℝ)) - p)) := by
  simpa using corGamblerRuinLeft hp (L := L) (x := 0) (by omega)

/-- **One-sided expected hitting time from `0` under downward drift (`toReal` form).** -/
theorem corGamblerRuinLeft_zero_toReal {p : unitInterval} (hp : (p : ℝ) < 1 - (p : ℝ)) (L : ℕ) :
    ((integerWalk p).meanSetHittingTime {-(L : ℤ)} 0).toReal =
      (L : ℝ) / ((1 - (p : ℝ)) - p) := by
  simpa using corGamblerRuinLeft_toReal hp (L := L) (x := 0) (by omega)

/-- **One-sided expected hitting time under downward drift (`HasLaw` process form).** -/
theorem corGamblerRuinLeft_process {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℤ} {p : unitInterval} (hp : (p : ℝ) < 1 - (p : ℝ))
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k : ℕ, HasLaw (Y k) (bernoulliMeasure (1 : ℤ) (-1) p) P) (L : ℕ) :
    (∫⁻ ω, ENat.toENNReal
        (hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) {-(L : ℤ)} 0 ω) ∂P).toReal =
      (L : ℝ) / ((1 - (p : ℝ)) - p) := by
  have hX := hasLaw_gamblerCumulativeProfit hindep hlaw
  rw [hX.lintegral_hittingAfter_eq MeasurableSet.of_discrete,
    lintegral_dirac' 0 ((integerWalk p).measurable_meanSetHittingTime MeasurableSet.of_discrete)]
  exact corGamblerRuinLeft_zero_toReal hp L

/-- **One-sided expected hitting time under downward drift (Bochner integral form).** -/
theorem corGamblerRuinLeft_process_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℤ} {p : unitInterval} (hp : (p : ℝ) < 1 - (p : ℝ))
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k : ℕ, HasLaw (Y k) (bernoulliMeasure (1 : ℤ) (-1) p) P) (L : ℕ) :
    ∫ ω, (ENat.toENNReal
        (hittingAfter (fun k w ↦ gamblerCumulativeProfit Y k w) {-(L : ℤ)} 0 ω)).toReal ∂P =
      (L : ℝ) / ((1 - (p : ℝ)) - p) := by
  rw [gambler_lintegral_to_integral (hasLaw_gamblerCumulativeProfit hindep hlaw)
    (by rw [corGamblerRuinLeft_zero hp L]; exact ENNReal.ofReal_ne_top)]
  exact corGamblerRuinLeft_process hp hindep hlaw L

end OneSidedLimits

/-! ### Appendix C: Minimal Nonnegative Solutions of Hitting Systems -/

section CountableHittingSystems

/-- On any measurable space, `κ.ennrealHitBeforeProb J ∅ i` equals the path probability that
the coordinate chain started at `i` hits `J` in finite time. -/
theorem ennrealHitBeforeProb_empty_eq_hittingAfter_ne_top {I : Type*} [MeasurableSpace I]
    (κ : Kernel I I) [IsMarkovKernel κ] (J : Set I) (i : I) :
    κ.ennrealHitBeforeProb J ∅ i =
      markovChainLaw (Measure.dirac i) κ
        {ω | hittingAfter (fun k ω ↦ ω k) J 0 ω ≠ ⊤} := by
  rw [Kernel.ennrealHitBeforeProb_def, hitBeforeEvent_def]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, hittingAfter_empty, lt_top_iff_ne_top]

/-- **Minimal nonnegative linear system for hitting probabilities.** On a countable state space
with measurable singletons, `i ↦ κ.ennrealHitBeforeProb J ∅ i` equals `1` on `J`, satisfies
`η i = ∑' j, κ i {j} * η j` off `J`, and lies pointwise below every nonnegative superharmonic
function `g` with `1 ≤ g` on `J`. -/
theorem hittingProbEq_and_minimal {I : Type*} [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] (κ : Kernel I I) [IsMarkovKernel κ] (J : Set I) :
    (∀ i ∈ J, κ.ennrealHitBeforeProb J ∅ i = 1) ∧
    (∀ i ∉ J, κ.ennrealHitBeforeProb J ∅ i =
      ∑' j : I, κ i {j} * κ.ennrealHitBeforeProb J ∅ j) ∧
    (∀ g : I → ℝ≥0∞, (∀ i ∈ J, 1 ≤ g i) →
      (∀ i ∉ J, ∑' j : I, κ i {j} * g j ≤ g i) →
      ∀ i : I, κ.ennrealHitBeforeProb J ∅ i ≤ g i) := by
  have hJ : MeasurableSet J := J.to_countable.measurableSet
  refine ⟨fun i hi ↦ κ.ennrealHitBeforeProb_of_mem_left hJ MeasurableSet.empty hi
      (Set.notMem_empty i),
    fun i hi ↦ ?_, fun g hgJ hgstep i ↦ ?_⟩
  · have hi' : i ∉ J ∪ ∅ := by simpa using hi
    rw [κ.ennrealHitBeforeProb_eq_lintegral hJ MeasurableSet.empty hi', lintegral_countable']
    refine tsum_congr fun j ↦ mul_comm _ _
  · refine κ.ennrealHitBeforeProb_le_of_superharmonic hJ MeasurableSet.empty
      (measurable_of_countable g) (fun z hz ↦ hgJ z hz.1) (fun z hz ↦ ?_) i
    have hz' : z ∉ J := fun h ↦ hz (Or.inl h)
    rw [lintegral_countable']
    simpa only [mul_comm] using hgstep z hz'

/-- **Minimal nonnegative linear system for mean hitting times.** On a countable state space with
measurable singletons, `i ↦ κ.meanSetHittingTime J i` vanishes on `J`, satisfies
`k i = 1 + ∑' j, κ i {j} * k j` off `J`, and lies pointwise below every nonnegative function `g`
satisfying `1 + ∑' j, κ i {j} * g j ≤ g i` off `J`. -/
theorem meanHittingTime_and_minimal {I : Type*} [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] (κ : Kernel I I) [IsMarkovKernel κ] (J : Set I) :
    (∀ i ∈ J, κ.meanSetHittingTime J i = 0) ∧
    (∀ i ∉ J, κ.meanSetHittingTime J i =
      1 + ∑' j : I, κ i {j} * κ.meanSetHittingTime J j) ∧
    (∀ g : I → ℝ≥0∞, (∀ i ∉ J, 1 + ∑' j : I, κ i {j} * g j ≤ g i) →
      ∀ i : I, κ.meanSetHittingTime J i ≤ g i) := by
  have hJ : MeasurableSet J := J.to_countable.measurableSet
  refine ⟨fun i hi ↦ κ.meanSetHittingTime_eq_zero_of_mem hJ hi,
    fun i hi ↦ ?_, fun g hgstep i ↦ ?_⟩
  · rw [κ.meanSetHittingTime_eq_one_add_lintegral hJ hi, lintegral_countable']
    congr 1; exact tsum_congr fun j ↦ mul_comm _ _
  · refine κ.meanSetHittingTime_le_of_superharmonic hJ (measurable_of_countable g) (fun z hz ↦ ?_) i
    rw [lintegral_countable']
    simpa only [mul_comm] using hgstep z hz

end CountableHittingSystems

/-! ### Appendix C: Bounded 1D Walk and Rectangular 2D Walk -/

section BoundedAndRectangleWalks

private lemma bernoulliMeasure_snd_pos {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (u v : α) {p : unitInterval} (hp1 : (p : ℝ) < 1) :
    0 < bernoulliMeasure u v p {v} := by
  classical
  rw [bernoulliMeasure_apply p (measurableSet_singleton v)]
  simp only [Set.mem_singleton_iff]
  split_ifs
  · exact zero_lt_one
  · rw [ENNReal.coe_pos, ← NNReal.coe_pos, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    exact sub_pos.mpr hp1

private lemma bernoulli_ofReal_poisson {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {ψ : α → ℝ} (hψ : ∀ x, 0 ≤ ψ x) {p : unitInterval}
    (hp1 : (p : ℝ) < 1) {u v a : α}
    (hpoiss : ψ a = 1 + (p : ℝ) * ψ u + (1 - (p : ℝ)) * ψ v) :
    ENNReal.ofReal (ψ a) = 1 + ∫⁻ y, ENNReal.ofReal (ψ y) ∂bernoulliMeasure u v p := by
  rw [lintegral_bernoulliMeasure, ← ENNReal.ofReal_mul (unitInterval.nonneg p),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1.le),
    ← ENNReal.ofReal_add (mul_nonneg (unitInterval.nonneg p) (hψ u))
      (mul_nonneg (sub_nonneg.mpr hp1.le) (hψ v)),
    ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (add_nonneg
      (mul_nonneg (unitInterval.nonneg p) (hψ u))
      (mul_nonneg (sub_nonneg.mpr hp1.le) (hψ v)))]
  exact congrArg ENNReal.ofReal (by linarith)

/-- The reflected one-dimensional bounded random walk kernel on `{0, ..., L}`, stepping right with
probability `p` (looping at `L`) and left with probability `1 - p` (looping at `0`). -/
noncomputable def boundedWalkKernel (L : ℕ) (p : unitInterval) :
    Kernel (Fin (L + 1)) (Fin (L + 1)) :=
  Kernel.ofFunOfCountable fun i ↦
    bernoulliMeasure ⟨min (i.1 + 1) L, by omega⟩ ⟨i.1 - 1, by omega⟩ p

/-- Evaluation of `boundedWalkKernel` at a state `i : Fin (L + 1)`. -/
theorem boundedWalkKernel_apply (L : ℕ) (p : unitInterval) (i : Fin (L + 1)) :
    boundedWalkKernel L p i =
      bernoulliMeasure ⟨min (i.1 + 1) L, by omega⟩ ⟨i.1 - 1, by omega⟩ p := by rfl

instance (L : ℕ) (p : unitInterval) : IsMarkovKernel (boundedWalkKernel L p) :=
  ⟨fun i ↦ by rw [boundedWalkKernel_apply]; infer_instance⟩

/-- Closed-form expected hitting time `U_{n_A}` to `0` for the reflected bounded walk on
`{0, ..., L}` with arrival rate `lamA` and service rate `mu`. -/
noncomputable def uTimeClosedForm (L : ℕ) (lamA mu : ℝ) (nA : ℕ) : ℝ :=
  let rhoA : ℝ := lamA / mu
  if lamA = mu then
    (nA : ℝ) * (2 * (L : ℝ) + 1 - (nA : ℝ)) / (2 * mu)
  else
    (1 / (mu * (1 - rhoA))) *
      ((nA : ℝ) - (rhoA ^ (L + 1) / (1 - rhoA)) * (rhoA ^ (-(nA : ℤ)) - 1))

/-- Unfolding identity for `uTimeClosedForm`. -/
theorem uTimeClosedForm_def (L : ℕ) (lamA mu : ℝ) (nA : ℕ) :
    uTimeClosedForm L lamA mu nA =
      let rhoA : ℝ := lamA / mu
      if lamA = mu then
        (nA : ℝ) * (2 * (L : ℝ) + 1 - (nA : ℝ)) / (2 * mu)
      else
        (1 / (mu * (1 - rhoA))) *
          ((nA : ℝ) - (rhoA ^ (L + 1) / (1 - rhoA)) * (rhoA ^ (-(nA : ℤ)) - 1)) := by rfl

/-- At `n_A = 0`, `uTimeClosedForm` vanishes. -/
@[simp, grind =]
theorem uTimeClosedForm_zero (L : ℕ) (lamA mu : ℝ) :
    uTimeClosedForm L lamA mu 0 = 0 := by
  dsimp only [uTimeClosedForm]
  split_ifs <;> simp

/-- Closed-form expected hitting time `H(n_A, n_B)` to `(0, 0)` for the rectangular 2D walk of
base `L`, arrival rate `lamA`, and service rate `mu`. -/
noncomputable def rectTimeClosedForm (L : ℕ) (lamA mu : ℝ) (nA nB : ℕ) : ℝ :=
  let rhoA : ℝ := lamA / mu
  if lamA = mu then
    ((nA : ℝ) * (2 * (L : ℝ) + 1 - (nA : ℝ)) + 2 * (nB : ℝ) * (1 + (L : ℝ))) / (2 * mu)
  else
    (1 / (mu * (1 - rhoA))) *
      ((nB : ℝ) * (1 - rhoA ^ (L + 1)) + (nA : ℝ) -
        (rhoA ^ (L + 1) / (1 - rhoA)) * (rhoA ^ (-(nA : ℤ)) - 1))

/-- Unfolding identity for `rectTimeClosedForm`. -/
theorem rectTimeClosedForm_def (L : ℕ) (lamA mu : ℝ) (nA nB : ℕ) :
    rectTimeClosedForm L lamA mu nA nB =
      let rhoA : ℝ := lamA / mu
      if lamA = mu then
        ((nA : ℝ) * (2 * (L : ℝ) + 1 - (nA : ℝ)) + 2 * (nB : ℝ) * (1 + (L : ℝ))) / (2 * mu)
      else
        (1 / (mu * (1 - rhoA))) *
          ((nB : ℝ) * (1 - rhoA ^ (L + 1)) + (nA : ℝ) -
            (rhoA ^ (L + 1) / (1 - rhoA)) * (rhoA ^ (-(nA : ℤ)) - 1)) := by rfl

/-- Unit vertical step duration `H(0, 1) = rectTimeClosedForm L lamA mu 0 1`. -/
noncomputable def rectUnitTime (L : ℕ) (lamA mu : ℝ) : ℝ :=
  rectTimeClosedForm L lamA mu 0 1

/-- Unfolding identity for `rectUnitTime`. -/
theorem rectUnitTime_def (L : ℕ) (lamA mu : ℝ) :
    rectUnitTime L lamA mu = rectTimeClosedForm L lamA mu 0 1 := by rfl

/-- Decomposition `H(n_A, n_B) = U_{n_A} + n_B * H(0, 1)`. -/
theorem rectTimeClosedForm_eq_uTime_add (L : ℕ) (lamA mu : ℝ) (nA nB : ℕ) :
    rectTimeClosedForm L lamA mu nA nB =
      uTimeClosedForm L lamA mu nA + (nB : ℝ) * rectTimeClosedForm L lamA mu 0 1 := by
  dsimp only [rectTimeClosedForm, uTimeClosedForm]
  split_ifs <;> simp <;> ring

private lemma uTimeClosedForm_zpow_diff {L i : ℕ} (hi : i < L) {ρ : ℝ} (hρ_ne : ρ ≠ 0)
    (h1ρ_ne : 1 - ρ ≠ 0) :
    ((i + 1 : ℕ) : ℝ) - ρ ^ (L + 1) / (1 - ρ) * (ρ ^ (-((i + 1 : ℕ) : ℤ)) - 1) -
        ((i : ℝ) - ρ ^ (L + 1) / (1 - ρ) * (ρ ^ (-(i : ℤ)) - 1)) =
      1 - ρ ^ (L - i) := by
  have hpow : ρ ^ (L + 1) = ρ ^ (L - i) * ρ ^ (i + 1) := by
    rw [← pow_add]; congr 1; omega
  have hz1 : ρ ^ (i + 1) * ρ ^ (-((i + 1 : ℕ) : ℤ)) = 1 := by
    rw [← zpow_natCast ρ (i + 1), ← zpow_add₀ hρ_ne, add_neg_cancel, zpow_zero]
  have hz2 : ρ ^ (i + 1) * ρ ^ (-(i : ℤ)) = ρ := by
    rw [← zpow_natCast ρ (i + 1), ← zpow_add₀ hρ_ne,
      show ((i + 1 : ℕ) : ℤ) + -(i : ℤ) = 1 by omega, zpow_one]
  have hcalc1 : ρ ^ (L + 1) * ρ ^ (-((i + 1 : ℕ) : ℤ)) = ρ ^ (L - i) := by
    rw [hpow, mul_assoc, hz1, mul_one]
  have hcalc2 : ρ ^ (L + 1) * ρ ^ (-(i : ℤ)) = ρ ^ (L - i) * ρ := by
    rw [hpow, mul_assoc, hz2]
  have h1 : ρ ^ (L + 1) / (1 - ρ) * (ρ ^ (-((i + 1 : ℕ) : ℤ)) - 1) =
      (ρ ^ (L - i) - ρ ^ (L + 1)) / (1 - ρ) := by
    rw [div_mul_eq_mul_div, mul_sub, mul_one, hcalc1]
  have h2 : ρ ^ (L + 1) / (1 - ρ) * (ρ ^ (-(i : ℤ)) - 1) =
      (ρ ^ (L - i) * ρ - ρ ^ (L + 1)) / (1 - ρ) := by
    rw [div_mul_eq_mul_div, mul_sub, mul_one, hcalc2]
  rw [h1, h2]
  push_cast
  field_simp [h1ρ_ne]
  ring

private lemma uTimeClosedForm_succ_sub (L : ℕ) {lamA mu : ℝ} (hlam : 0 < lamA) (hmu : 0 < mu)
    {i : ℕ} (hi : i < L) :
    uTimeClosedForm L lamA mu (i + 1) - uTimeClosedForm L lamA mu i =
      (1 / mu) * ∑ k ∈ Finset.range (L - i), (lamA / mu) ^ k := by
  by_cases hEq : lamA = mu
  · subst hEq
    simp only [uTimeClosedForm, ite_true, div_self hmu.ne', one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_sub hi.le]
    push_cast; field_simp [hmu.ne']; ring
  · simp only [uTimeClosedForm, ite_eq_right hEq]
    have hρ_ne : lamA / mu ≠ 0 := (div_pos hlam hmu).ne'
    have h1ρ_ne : 1 - lamA / mu ≠ 0 := fun h ↦ hEq (by
      rw [sub_eq_zero] at h; exact ((div_eq_one_iff_eq hmu.ne').mp h.symm))
    have hρ1_ne : lamA / mu - 1 ≠ 0 := fun h ↦ h1ρ_ne (by linarith)
    have hsum : ∑ k ∈ Finset.range (L - i), (lamA / mu) ^ k =
        (1 - (lamA / mu) ^ (L - i)) / (1 - lamA / mu) := by
      rw [eq_div_of_mul_eq hρ1_ne (geom_sum_mul (lamA / mu) (L - i))]
      field_simp [h1ρ_ne, hρ1_ne]; ring
    rw [hsum, ← mul_sub, uTimeClosedForm_zpow_diff hi hρ_ne h1ρ_ne]
    field_simp [hmu.ne', h1ρ_ne]

/-- **Geometric sum representation of `rectUnitTime`.** For `0 < lamA` and `0 < mu`,
`rectUnitTime L lamA mu = (1 / mu) * ∑ k ∈ range (L + 1), (lamA / mu) ^ k`. -/
theorem rectUnitTime_eq_sum (L : ℕ) {lamA mu : ℝ} (hlam : 0 < lamA) (hmu : 0 < mu) :
    rectUnitTime L lamA mu =
      (1 / mu) * ∑ k ∈ Finset.range (L + 1), (lamA / mu) ^ k := by
  rw [rectUnitTime_def, rectTimeClosedForm_def]
  by_cases hEq : lamA = mu
  · subst hEq
    simp only [ite_true, div_self hmu.ne', Nat.cast_zero, zero_mul, sub_zero, zero_add,
      Nat.cast_one, mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp [hmu.ne']; ring
  · rw [ite_eq_right hEq]
    have h1ρ_ne : 1 - lamA / mu ≠ 0 := fun h ↦ by
      rw [sub_eq_zero] at h; exact hEq ((div_eq_one_iff_eq hmu.ne').mp h.symm)
    have hρ1_ne : lamA / mu - 1 ≠ 0 := fun h ↦ h1ρ_ne (by linarith)
    have hsum : ∑ k ∈ Finset.range (L + 1), (lamA / mu) ^ k =
        (1 - (lamA / mu) ^ (L + 1)) / (1 - lamA / mu) := by
      rw [eq_div_of_mul_eq hρ1_ne (geom_sum_mul (lamA / mu) (L + 1))]
      field_simp [h1ρ_ne, hρ1_ne]; ring
    rw [hsum]
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero, neg_zero, zpow_zero, sub_self,
      mul_zero, sub_zero]
    field_simp [hmu.ne', h1ρ_ne]

/-- For `0 < lamA` and `0 < mu`, `0 < rectUnitTime L lamA mu`. -/
theorem rectUnitTime_pos (L : ℕ) {lamA mu : ℝ} (hlam : 0 < lamA) (hmu : 0 < mu) :
    0 < rectUnitTime L lamA mu := by
  rw [rectUnitTime_eq_sum L hlam hmu]
  refine mul_pos (one_div_pos.mpr hmu) ?_
  rw [Finset.sum_range_succ']
  have hrest : 0 ≤ ∑ x ∈ Finset.range L, (lamA / mu) ^ (x + 1) :=
    Finset.sum_nonneg fun x _ ↦ pow_nonneg (div_pos hlam hmu).le _
  linarith [pow_zero (lamA / mu)]

/-- **Monotonicity of `uTimeClosedForm` on `[0, L]`.** -/
theorem uTimeClosedForm_mono (L : ℕ) {lamA mu : ℝ} (hlam : 0 < lamA) (hmu : 0 < mu)
    {i j : ℕ} (hij : i ≤ j) (hjL : j ≤ L) :
    uTimeClosedForm L lamA mu i ≤ uTimeClosedForm L lamA mu j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    have hkL : k < L := by omega
    have hstep : 0 ≤ uTimeClosedForm L lamA mu (k + 1) - uTimeClosedForm L lamA mu k := by
      rw [uTimeClosedForm_succ_sub L hlam hmu hkL]
      exact mul_nonneg (one_div_nonneg.mpr hmu.le)
        (Finset.sum_nonneg fun m _ ↦ pow_nonneg (div_pos hlam hmu).le m)
    linarith [ih hkL.le]

/-- **Nonnegativity of `uTimeClosedForm` on `[0, L]`.** -/
theorem uTimeClosedForm_nonneg (L : ℕ) {lamA mu : ℝ} (hlam : 0 < lamA) (hmu : 0 < mu)
    {nA : ℕ} (hnA : nA ≤ L) :
    0 ≤ uTimeClosedForm L lamA mu nA := by
  simpa only [uTimeClosedForm_zero] using
    uTimeClosedForm_mono L hlam hmu (Nat.zero_le nA) hnA

/-- **Increment bound for `uTimeClosedForm`.** For `0 < lamA`, `0 < mu`, and `i ≤ j ≤ L`,
`uTimeClosedForm L lamA mu j - uTimeClosedForm L lamA mu i ≤ (j - i) * rectUnitTime L lamA mu`. -/
theorem uTimeClosedForm_sub_le (L : ℕ) {lamA mu : ℝ} (hlam : 0 < lamA) (hmu : 0 < mu)
    {i j : ℕ} (hij : i ≤ j) (hjL : j ≤ L) :
    uTimeClosedForm L lamA mu j - uTimeClosedForm L lamA mu i ≤
      ((j : ℝ) - (i : ℝ)) * rectUnitTime L lamA mu := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have hkL : k < L := by omega
    have hstep_le : uTimeClosedForm L lamA mu (k + 1) - uTimeClosedForm L lamA mu k ≤
        rectUnitTime L lamA mu := by
      rw [uTimeClosedForm_succ_sub L hlam hmu hkL, rectUnitTime_eq_sum L hlam hmu]
      refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hmu.le)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : L - k ≤ L + 1))
        fun m _ _ ↦ pow_nonneg (div_pos hlam hmu).le m
    have ihk := ih hkL.le
    push_cast
    linarith

/-- **Monotonicity of `rectTimeClosedForm` in `n_A` on `[0, L]`.** -/
theorem rectTimeClosedForm_mono_left (L : ℕ) {lamA mu : ℝ} (hlam : 0 < lamA) (hmu : 0 < mu)
    {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (hiL : i₂ ≤ L) (nB : ℕ) :
    rectTimeClosedForm L lamA mu i₁ nB ≤ rectTimeClosedForm L lamA mu i₂ nB := by
  rw [rectTimeClosedForm_eq_uTime_add L lamA mu i₁ nB,
    rectTimeClosedForm_eq_uTime_add L lamA mu i₂ nB]
  exact add_le_add_left (uTimeClosedForm_mono L hlam hmu hi hiL) _

/-- **Monotonicity of `rectTimeClosedForm` in `n_B`.** -/
theorem rectTimeClosedForm_mono_right (L : ℕ) {lamA mu : ℝ} (hlam : 0 < lamA) (hmu : 0 < mu)
    (nA : ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    rectTimeClosedForm L lamA mu nA j₁ ≤ rectTimeClosedForm L lamA mu nA j₂ := by
  rw [rectTimeClosedForm_eq_uTime_add L lamA mu nA j₁,
    rectTimeClosedForm_eq_uTime_add L lamA mu nA j₂, ← rectUnitTime_def]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (rectUnitTime_pos L hlam hmu).le) _

/-- **Worst-case comparison for `rectTimeClosedForm`.** Whenever `nA ≤ L` and
`L + V_B ≤ nA + nB`, `rectTimeClosedForm L lamA mu L V_B ≤ rectTimeClosedForm L lamA mu nA nB`. -/
theorem rectTimeClosedForm_le_of_add_ge (L : ℕ) {lamA mu : ℝ} (hlam : 0 < lamA) (hmu : 0 < mu)
    {nA nB V_B : ℕ} (hnA : nA ≤ L) (hle : L + V_B ≤ nA + nB) :
    rectTimeClosedForm L lamA mu L V_B ≤ rectTimeClosedForm L lamA mu nA nB := by
  rw [rectTimeClosedForm_eq_uTime_add L lamA mu L V_B,
    rectTimeClosedForm_eq_uTime_add L lamA mu nA nB, ← rectUnitTime_def]
  have hsub := uTimeClosedForm_sub_le L hlam hmu hnA le_rfl
  have hV_le : (V_B : ℝ) + ((L : ℝ) - (nA : ℝ)) ≤ (nB : ℝ) := by
    have hnat : (V_B : ℝ) + (L : ℝ) ≤ (nA : ℝ) + (nB : ℝ) := by
      exact_mod_cast (by omega : V_B + L ≤ nA + nB)
    linarith
  linarith [mul_le_mul_of_nonneg_right hV_le (rectUnitTime_pos L hlam hmu).le]

private lemma uTimeClosedForm_poisson (L : ℕ) {lamA mu : ℝ} (hlam : 0 < lamA) (hmu : 0 < mu)
    {n : ℕ} (hn0 : 0 < n) (hnL : n ≤ L) :
    (lamA + mu) * uTimeClosedForm L lamA mu n =
      1 + lamA * uTimeClosedForm L lamA mu (min (n + 1) L) +
        mu * uTimeClosedForm L lamA mu (n - 1) := by
  have hsub1 : uTimeClosedForm L lamA mu n - uTimeClosedForm L lamA mu (n - 1) =
      (1 / mu) * ∑ k ∈ Finset.range (L - (n - 1)), (lamA / mu) ^ k := by
    simpa [show n - 1 + 1 = n by omega] using
      uTimeClosedForm_succ_sub L hlam hmu (by omega : n - 1 < L)
  by_cases hn_eq : n = L
  · subst hn_eq
    rw [show min (n + 1) n = n by omega]
    rw [show n - (n - 1) = 1 by omega, Finset.sum_range_one, pow_zero, mul_one] at hsub1
    have hmul : mu * (uTimeClosedForm n lamA mu n - uTimeClosedForm n lamA mu (n - 1)) = 1 := by
      rw [hsub1]; field_simp [hmu.ne']
    linarith
  · have hn_lt : n < L := lt_of_le_of_ne hnL hn_eq
    rw [show min (n + 1) L = n + 1 by omega]
    have h1 : mu * (uTimeClosedForm L lamA mu n - uTimeClosedForm L lamA mu (n - 1)) =
        ∑ k ∈ Finset.range (L - n + 1), (lamA / mu) ^ k := by
      rw [hsub1, show L - (n - 1) = L - n + 1 by omega]; field_simp [hmu.ne']
    have h2 : lamA * (uTimeClosedForm L lamA mu (n + 1) - uTimeClosedForm L lamA mu n) =
        ∑ k ∈ Finset.range (L - n), (lamA / mu) ^ (k + 1) := by
      rw [uTimeClosedForm_succ_sub L hlam hmu hn_lt, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; field_simp [hmu.ne']
    have hsum : ∑ k ∈ Finset.range (L - n + 1), (lamA / mu) ^ k -
        ∑ k ∈ Finset.range (L - n), (lamA / mu) ^ (k + 1) = 1 := by
      rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_left]
    linarith

private lemma boundedWalkKernel_reaches_zero (L : ℕ) {p : unitInterval} (hp1 : (p : ℝ) < 1)
    (i : Fin (L + 1)) : (boundedWalkKernel L p).Reaches i 0 := by
  induction k : i.1 generalizing i with
  | zero => exact (Fin.ext k : i = 0).symm ▸ Kernel.Reaches.refl 0
  | succ m ih =>
    let prev : Fin (L + 1) := ⟨m, by omega⟩
    have hmem : (⟨i.1 - 1, by omega⟩ : Fin (L + 1)) = prev := Fin.ext (by simp [prev, k])
    have hstep_pos : 0 < boundedWalkKernel L p i {prev} := by
      rw [boundedWalkKernel_apply, hmem]; exact bernoulliMeasure_snd_pos _ prev hp1
    exact (Kernel.reaches_of_pos hstep_pos).trans (ih prev rfl)

/-- **Finiteness of the mean hitting time of `0` for `boundedWalkKernel`.** -/
theorem boundedWalk_meanSetHittingTime_zero_ne_top (L : ℕ) {lamA mu : ℝ}
    (hlam : 0 < lamA) (hmu : 0 < mu) {p : unitInterval} (hp : (p : ℝ) = lamA / (lamA + mu))
    (nA : Fin (L + 1)) : (boundedWalkKernel L p).meanSetHittingTime {0} nA ≠ ⊤ := by
  have hp1 : (p : ℝ) < 1 := by rw [hp, div_lt_one (by linarith)]; linarith
  exact (boundedWalkKernel L p).meanSetHittingTime_ne_top_of_finite MeasurableSet.of_discrete
    (fun i ↦ (Kernel.reaches_def _ _).mp (boundedWalkKernel_reaches_zero L hp1 i)) nA

/-- **Closed-form expected hitting time of `0` for `boundedWalkKernel`.** When `0 < lamA`,
`0 < mu`, and `p = lamA / (lamA + mu)`, the expected hitting time of `{0}` from `n_A` divided by
`lamA + mu` equals `uTimeClosedForm L lamA mu n_A`. -/
theorem boundedWalk_meanSetHittingTime_zero (L : ℕ) {lamA mu : ℝ}
    (hlam : 0 < lamA) (hmu : 0 < mu) {p : unitInterval} (hp : (p : ℝ) = lamA / (lamA + mu))
    (nA : Fin (L + 1)) :
    ((boundedWalkKernel L p).meanSetHittingTime {0} nA).toReal / (lamA + mu) =
      uTimeClosedForm L lamA mu nA.1 := by
  have hsum_pos : 0 < lamA + mu := by linarith
  have hp1 : (p : ℝ) < 1 := by rw [hp, div_lt_one hsum_pos]; linarith
  have h1mp : 1 - (p : ℝ) = mu / (lamA + mu) := by rw [hp]; field_simp [hsum_pos.ne']; ring
  let ψ : Fin (L + 1) → ℝ := fun i ↦ (lamA + mu) * uTimeClosedForm L lamA mu i.1
  let g : Fin (L + 1) → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (ψ i)
  have hψ_nn : ∀ i : Fin (L + 1), 0 ≤ ψ i := fun i ↦
    mul_nonneg hsum_pos.le (uTimeClosedForm_nonneg L hlam hmu (by omega))
  have hg_eq : g nA = (boundedWalkKernel L p).meanSetHittingTime {0} nA := by
    refine (boundedWalkKernel L p).eq_meanSetHittingTime_of_finite MeasurableSet.of_discrete
      (measurable_of_countable g) (fun _ ↦ ENNReal.ofReal_ne_top)
      (fun i hi ↦ by simp only [Set.mem_singleton_iff] at hi; subst hi; simp [g, ψ])
      (fun i hi ↦ by
        simp only [Set.mem_singleton_iff] at hi
        have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
        rw [boundedWalkKernel_apply]
        refine bernoulli_ofReal_poisson hψ_nn hp1 ?_
        dsimp only [ψ]; rw [h1mp, hp]; simp_rw [← mul_assoc, div_mul_cancel₀ _ hsum_pos.ne']
        exact uTimeClosedForm_poisson L hlam hmu hi0 (by omega))
      (fun i ↦ (Kernel.reaches_def _ _).mp (boundedWalkKernel_reaches_zero L hp1 i)) nA
  rw [← hg_eq]; dsimp only [g, ψ]
  rw [ENNReal.toReal_ofReal (hψ_nn nA), mul_div_cancel_left₀ _ hsum_pos.ne']

/-- The two-dimensional rectangular random walk kernel on `{0, ..., L} × {0, ..., Bmax}`:
absorbing at `(0, 0)`, moving from `(0, j + 1)` to `(min 1 L, j + 1)` w.p. `p` and `(0, j)`
w.p. `1 - p`, and from `(i + 1, j)` to `(min (i + 2) L, j)` w.p. `p` and `(i, j)` w.p. `1 - p`. -/
noncomputable def rectangleWalkKernel (L Bmax : ℕ) (p : unitInterval) :
    Kernel (Fin (L + 1) × Fin (Bmax + 1)) (Fin (L + 1) × Fin (Bmax + 1)) :=
  Kernel.ofFunOfCountable fun q ↦
    if q.1.1 = 0 then
      if q.2.1 = 0 then Measure.dirac (0, 0)
      else bernoulliMeasure (⟨min 1 L, by omega⟩, q.2) (0, ⟨q.2.1 - 1, by omega⟩) p
    else
      bernoulliMeasure (⟨min (q.1.1 + 1) L, by omega⟩, q.2) (⟨q.1.1 - 1, by omega⟩, q.2) p

/-- Evaluation of `rectangleWalkKernel` at any state `q`. -/
theorem rectangleWalkKernel_apply (L Bmax : ℕ) (p : unitInterval)
    (q : Fin (L + 1) × Fin (Bmax + 1)) :
    rectangleWalkKernel L Bmax p q =
      if q.1.1 = 0 then
        if q.2.1 = 0 then Measure.dirac (0, 0)
        else bernoulliMeasure (⟨min 1 L, by omega⟩, q.2) (0, ⟨q.2.1 - 1, by omega⟩) p
      else
        bernoulliMeasure (⟨min (q.1.1 + 1) L, by omega⟩, q.2)
          (⟨q.1.1 - 1, by omega⟩, q.2) p := by rfl

/-- Evaluation of `rectangleWalkKernel` at `(0, 0)`. -/
@[simp]
theorem rectangleWalkKernel_apply_zero_zero (L Bmax : ℕ) (p : unitInterval) :
    rectangleWalkKernel L Bmax p (0, 0) = Measure.dirac (0, 0) := by
  rw [rectangleWalkKernel_apply]; simp

/-- Evaluation of `rectangleWalkKernel` at `(0, j.succ)`. -/
@[simp]
theorem rectangleWalkKernel_apply_zero_succ (L Bmax : ℕ) (p : unitInterval) (j : Fin Bmax) :
    rectangleWalkKernel L Bmax p (0, j.succ) =
      bernoulliMeasure (⟨min 1 L, by omega⟩, j.succ) (0, j.castSucc) p := by
  rw [rectangleWalkKernel_apply]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel]
  rfl

/-- Evaluation of `rectangleWalkKernel` at `(i.succ, j)`. -/
@[simp]
theorem rectangleWalkKernel_apply_succ (L Bmax : ℕ) (p : unitInterval) (i : Fin L)
    (j : Fin (Bmax + 1)) :
    rectangleWalkKernel L Bmax p (i.succ, j) =
      bernoulliMeasure (⟨min (i.1 + 2) L, by omega⟩, j) (i.castSucc, j) p := by
  rw [rectangleWalkKernel_apply]
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, Nat.add_assoc]
  rfl

instance (L Bmax : ℕ) (p : unitInterval) : IsMarkovKernel (rectangleWalkKernel L Bmax p) :=
  ⟨fun q ↦ by
    rw [rectangleWalkKernel_apply]
    by_cases h1 : q.1.1 = 0
    · rw [ite_eq_left h1]
      by_cases h2 : q.2.1 = 0
      · rw [ite_eq_left h2]; infer_instance
      · rw [ite_eq_right h2]; infer_instance
    · rw [ite_eq_right h1]; infer_instance⟩

private lemma rectangleWalkKernel_reaches_zero_col (L Bmax : ℕ) {p : unitInterval}
    (hp1 : (p : ℝ) < 1) (nA : Fin (L + 1)) (nB : Fin (Bmax + 1)) :
    (rectangleWalkKernel L Bmax p).Reaches (nA, nB) (0, nB) := by
  induction k : nA.1 generalizing nA with
  | zero => exact (Fin.ext k : nA = 0).symm ▸ Kernel.Reaches.refl (0, nB)
  | succ m ih =>
    let i : Fin L := ⟨m, by omega⟩
    have hi : nA = i.succ := Fin.ext (by simp [i, k])
    have hstep_pos : 0 < rectangleWalkKernel L Bmax p (i.succ, nB) {(i.castSucc, nB)} := by
      rw [rectangleWalkKernel_apply_succ]; exact bernoulliMeasure_snd_pos _ (i.castSucc, nB) hp1
    rw [← hi] at hstep_pos
    exact (Kernel.reaches_of_pos hstep_pos).trans (ih i.castSucc rfl)

private lemma rectangleWalkKernel_reaches_zero (L Bmax : ℕ) {p : unitInterval} (hp1 : (p : ℝ) < 1)
    (q : Fin (L + 1) × Fin (Bmax + 1)) : (rectangleWalkKernel L Bmax p).Reaches q (0, 0) := by
  obtain ⟨nA, nB⟩ := q
  refine (rectangleWalkKernel_reaches_zero_col L Bmax hp1 nA nB).trans ?_
  induction k : nB.1 generalizing nB with
  | zero => exact (Fin.ext k : nB = 0).symm ▸ Kernel.Reaches.refl (0, 0)
  | succ m ih =>
    let j : Fin Bmax := ⟨m, by omega⟩
    have hj : nB = j.succ := Fin.ext (by simp [j, k])
    have hstep_pos : 0 < rectangleWalkKernel L Bmax p (0, j.succ) {(0, j.castSucc)} := by
      rw [rectangleWalkKernel_apply_zero_succ]; exact bernoulliMeasure_snd_pos _ (0, j.castSucc) hp1
    rw [← hj] at hstep_pos
    exact (Kernel.reaches_of_pos hstep_pos).trans (ih j.castSucc rfl)

private lemma mu_mul_rectUnitTime (L : ℕ) {lamA mu : ℝ} (hlam : 0 < lamA) (hmu : 0 < mu) :
    mu * rectUnitTime L lamA mu = 1 + lamA * uTimeClosedForm L lamA mu (min 1 L) := by
  rw [rectUnitTime_eq_sum L hlam hmu]
  have hL : mu * ((1 / mu) * ∑ k ∈ Finset.range (L + 1), (lamA / mu) ^ k) =
      ∑ k ∈ Finset.range (L + 1), (lamA / mu) ^ k := by field_simp [hmu.ne']
  rw [hL]
  cases L with
  | zero => simp
  | succ m =>
    rw [show min 1 (m + 1) = 1 by omega]
    have h1 := uTimeClosedForm_succ_sub (m + 1) hlam hmu (i := 0) (by omega)
    rw [uTimeClosedForm_zero, sub_zero, Nat.sub_zero] at h1
    rw [h1, ← mul_assoc, Finset.mul_sum, Finset.sum_range_succ', pow_zero, add_comm _ (1 : ℝ)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; field_simp [hmu.ne']

/-- **Finiteness of the mean hitting time of `(0, 0)` for `rectangleWalkKernel`.** -/
theorem rectangleWalk_meanSetHittingTime_zero_ne_top (L Bmax : ℕ) {lamA mu : ℝ}
    (hlam : 0 < lamA) (hmu : 0 < mu) {p : unitInterval} (hp : (p : ℝ) = lamA / (lamA + mu))
    (nA : Fin (L + 1)) (nB : Fin (Bmax + 1)) :
    (rectangleWalkKernel L Bmax p).meanSetHittingTime {(0, 0)} (nA, nB) ≠ ⊤ := by
  have hp1 : (p : ℝ) < 1 := by rw [hp, div_lt_one (by linarith)]; linarith
  exact (rectangleWalkKernel L Bmax p).meanSetHittingTime_ne_top_of_finite MeasurableSet.of_discrete
    (fun q ↦ (Kernel.reaches_def _ _).mp (rectangleWalkKernel_reaches_zero L Bmax hp1 q))
    (nA, nB)

/-- **Closed-form expected hitting time of `(0, 0)` for `rectangleWalkKernel`.** When `0 < lamA`,
`0 < mu`, and `p = lamA / (lamA + mu)`, the expected hitting time of `{(0, 0)}` from `(n_A, n_B)`
divided by `lamA + mu` equals `rectTimeClosedForm L lamA mu n_A n_B`. -/
theorem rectangleWalk_meanSetHittingTime_zero (L Bmax : ℕ) {lamA mu : ℝ}
    (hlam : 0 < lamA) (hmu : 0 < mu) {p : unitInterval} (hp : (p : ℝ) = lamA / (lamA + mu))
    (nA : Fin (L + 1)) (nB : Fin (Bmax + 1)) :
    ((rectangleWalkKernel L Bmax p).meanSetHittingTime {(0, 0)} (nA, nB)).toReal / (lamA + mu) =
      rectTimeClosedForm L lamA mu nA.1 nB.1 := by
  have hsum_pos : 0 < lamA + mu := by linarith
  have hp1 : (p : ℝ) < 1 := by rw [hp, div_lt_one hsum_pos]; linarith
  have h1mp : 1 - (p : ℝ) = mu / (lamA + mu) := by
    rw [hp]; field_simp [hsum_pos.ne']; ring
  let ψ : Fin (L + 1) × Fin (Bmax + 1) → ℝ :=
    fun q ↦ (lamA + mu) * (uTimeClosedForm L lamA mu q.1.1 + (q.2.1 : ℝ) * rectUnitTime L lamA mu)
  let g : Fin (L + 1) × Fin (Bmax + 1) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (ψ q)
  have hψ_nn : ∀ q : Fin (L + 1) × Fin (Bmax + 1), 0 ≤ ψ q := fun q ↦
    mul_nonneg hsum_pos.le (add_nonneg (uTimeClosedForm_nonneg L hlam hmu (by omega))
      (mul_nonneg (Nat.cast_nonneg _) (rectUnitTime_pos L hlam hmu).le))
  have hg_eq :
      g (nA, nB) = (rectangleWalkKernel L Bmax p).meanSetHittingTime {(0, 0)} (nA, nB) := by
    refine (rectangleWalkKernel L Bmax p).eq_meanSetHittingTime_of_finite MeasurableSet.of_discrete
      (measurable_of_countable g) (fun _ ↦ ENNReal.ofReal_ne_top)
      (fun q hq ↦ by
        simp only [Set.mem_singleton_iff] at hq; subst hq; simp [g, ψ])
      (fun q hq ↦ by
        simp only [Set.mem_singleton_iff] at hq
        obtain ⟨a, b⟩ := q
        cases ha : a.1 with
        | zero =>
          have ha0 : a = 0 := Fin.ext ha
          subst ha0
          cases hb : b.1 with
          | zero =>
            have hb0 : b = 0 := Fin.ext hb
            subst hb0; exact absurd rfl hq
          | succ m =>
            let j : Fin Bmax := ⟨m, by omega⟩
            have hb_eq : b = j.succ := Fin.ext (by simp [j, hb])
            rw [hb_eq, rectangleWalkKernel_apply_zero_succ]
            refine bernoulli_ofReal_poisson hψ_nn hp1 ?_
            dsimp only [ψ]
            simp only [Fin.val_zero, uTimeClosedForm_zero, zero_add, Fin.val_succ,
              Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
            have hunit := mu_mul_rectUnitTime L hlam hmu
            rw [h1mp, hp]
            simp_rw [← mul_assoc, div_mul_cancel₀ _ hsum_pos.ne']
            linear_combination hunit
        | succ m =>
          let i : Fin L := ⟨m, by omega⟩
          have ha_eq : a = i.succ := Fin.ext (by simp [i, ha])
          rw [ha_eq, rectangleWalkKernel_apply_succ]
          refine bernoulli_ofReal_poisson hψ_nn hp1 ?_
          dsimp only [ψ]
          simp only [Fin.val_succ, Fin.val_castSucc]
          have hpoiss := uTimeClosedForm_poisson L hlam hmu (n := i.1 + 1) (by omega) (by omega)
          rw [show min (i.1 + 1 + 1) L = min (i.1 + 2) L by omega,
            show i.1 + 1 - 1 = i.1 by omega] at hpoiss
          rw [h1mp, hp]
          simp_rw [← mul_assoc, div_mul_cancel₀ _ hsum_pos.ne']
          dsimp only [i] at hpoiss
          linear_combination hpoiss)
      (fun q ↦ (Kernel.reaches_def _ _).mp (rectangleWalkKernel_reaches_zero L Bmax hp1 q))
      (nA, nB)
  rw [← hg_eq]
  dsimp only [g, ψ]
  rw [ENNReal.toReal_ofReal (hψ_nn (nA, nB)), mul_div_cancel_left₀ _ hsum_pos.ne',
    rectTimeClosedForm_eq_uTime_add L lamA mu nA.1 nB.1, ← rectUnitTime_def]

end BoundedAndRectangleWalks

end Papers.arxiv_2502_05906

end
