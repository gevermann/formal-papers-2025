module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, Xiaolong Xu,
   "Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
   Delay-Tail Control", arXiv:2510.11291 (v2), https://arxiv.org/abs/2510.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2510_11291.Defs
public import Papers.arxiv_2510_11291.SystemAndKernel

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Augmented-State NOS Markov Kernel and One-Step Foster–Lyapunov Drift

This module formalizes the genuine discrete-slot augmented-state Markov transition kernel on
`NOSAugmentedState N M` for Network-Optimised Spiking Neural Network (NOS) scheduling from
Section IV-D (`arXiv:2510.11291v2`, `References.tex:475–496`), together with its quadratic
Foster–Lyapunov weight and one-step geometric drift bound, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_11291.nosDelayLineDelayed`,
  `Papers.arxiv_2510_11291.nosDelayLinePush`,
  `Papers.arxiv_2510_11291.nosSlotEulerV`,
  `Papers.arxiv_2510_11291.nosSlotEulerU`,
  `Papers.arxiv_2510_11291.nosSlotStep`,
  `Papers.arxiv_2510_11291.compoundPoissonArrivals`,
  `Papers.arxiv_2510_11291.nosSlotKernel`:
  explicit-Euler + conditional soft-reset + $M$-slot delay-line shift transition map, product
  compound-Poisson arrival law, and canonical NOS Markov transition kernel.
* `Papers.arxiv_2510_11291.nosDelayLineEnergy`,
  `Papers.arxiv_2510_11291.nosLyapunovWeight`,
  `Papers.arxiv_2510_11291.IsSmallSlotStepForDrift`,
  `Papers.arxiv_2510_11291.nosLyapunovWeight_slotStep_le`,
  `Papers.arxiv_2510_11291.nosSlotKernel_foster_lyapunov_drift`:
  quadratic Foster–Lyapunov weight with geometrically discounted delay-line energy, pointwise
  one-step inequality, and 1-step geometric drift bound under stabilizing leak $\beta < \chi$
  and small slot step $h$.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory.Kernel

namespace Papers.arxiv_2510_11291

/-! ## Section 1: Canonical NOS Slot Transition and Markov Kernel -/

/-- Delayed neighbour spike indicator extracted from the tail of the $M$-slot delay line $\xi$
(returning `0` when $M = 0$). -/
@[expose] def nosDelayLineDelayed {N M : ℕ} (ξ : Fin M → Fin N → ℝ) (j : Fin N) : ℝ :=
  if hm : 0 < M then ξ ⟨M - 1, Nat.sub_lt hm zero_lt_one⟩ j else 0

lemma nosDelayLineDelayed_def {N M : ℕ} (ξ : Fin M → Fin N → ℝ) (j : Fin N) :
    nosDelayLineDelayed ξ j =
      if hm : 0 < M then ξ ⟨M - 1, Nat.sub_lt hm zero_lt_one⟩ j else 0 := rfl

@[simp, grind =] lemma nosDelayLineDelayed_zero {N : ℕ} (ξ : Fin 0 → Fin N → ℝ) (j : Fin N) :
    nosDelayLineDelayed ξ j = 0 := rfl

@[simp, grind =] lemma nosDelayLineDelayed_succ {N M : ℕ} (ξ : Fin (M + 1) → Fin N → ℝ)
    (j : Fin N) :
    nosDelayLineDelayed ξ j = ξ (Fin.last M) j := by
  simp only [nosDelayLineDelayed_def, Nat.succ_pos, ↓reduceDIte]
  rfl

lemma measurable_nosDelayLineDelayed {N M : ℕ} (j : Fin N) :
    Measurable fun ξ : Fin M → Fin N → ℝ ↦ nosDelayLineDelayed ξ j := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [measurable_const]
  · have heq : (fun ξ : Fin M → Fin N → ℝ ↦ nosDelayLineDelayed ξ j) =
        fun ξ ↦ ξ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ j := by
      ext ξ
      simp only [nosDelayLineDelayed_def, hM, ↓reduceDIte]
    rw [heq]
    exact (measurable_pi_apply (X := fun _ : Fin N ↦ ℝ) j).comp
      (measurable_pi_apply (X := fun _ : Fin M ↦ Fin N → ℝ) ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)

/-- One-slot shift of the $M$-slot spike delay line inserting current spike vector `sCurr` at
slot `0`. -/
@[expose] def nosDelayLinePush {N M : ℕ} (sCurr : Fin N → ℝ) (ξ : Fin M → Fin N → ℝ) :
    Fin M → Fin N → ℝ :=
  fun m i ↦ if _ : m.val = 0 then sCurr i else
    ξ ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ i

lemma nosDelayLinePush_def {N M : ℕ} (sCurr : Fin N → ℝ) (ξ : Fin M → Fin N → ℝ) :
    nosDelayLinePush sCurr ξ = fun m i ↦
      if _ : m.val = 0 then sCurr i else
        ξ ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ i := rfl

@[simp, grind =] lemma nosDelayLinePush_zero {N M : ℕ} (sCurr : Fin N → ℝ)
    (ξ : Fin (M + 1) → Fin N → ℝ) (i : Fin N) :
    nosDelayLinePush sCurr ξ 0 i = sCurr i := rfl

@[simp, grind =] lemma nosDelayLinePush_succ {N M : ℕ} (sCurr : Fin N → ℝ)
    (ξ : Fin (M + 1) → Fin N → ℝ) (m : Fin M) (i : Fin N) :
    nosDelayLinePush sCurr ξ m.succ i = ξ m.castSucc i := by
  change (if _ : (m.succ).val = 0 then sCurr i else ξ ⟨(m.succ).val - 1, _⟩ i) = ξ m.castSucc i
  split_ifs with h
  · exact False.elim (Nat.succ_ne_zero m.val h)
  · rfl

@[simp] lemma nosDelayLinePush_const_one {N M : ℕ} :
    nosDelayLinePush (fun _ : Fin N ↦ (1 : ℝ)) (fun (_ : Fin M) (_ : Fin N) ↦ (1 : ℝ)) =
      fun _ _ ↦ 1 := by
  ext m i
  change (if _ : m.val = 0 then (1 : ℝ) else 1) = 1
  split_ifs <;> rfl

lemma measurable_nosDelayLinePush {N M : ℕ} :
    Measurable fun p : (Fin N → ℝ) × (Fin M → Fin N → ℝ) ↦ nosDelayLinePush p.1 p.2 := by
  refine Measurable.of_eval fun m ↦ Measurable.of_eval fun i ↦ ?_
  change Measurable fun p : (Fin N → ℝ) × (Fin M → Fin N → ℝ) ↦
    if _ : m.val = 0 then p.1 i else
      p.2 ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ i
  by_cases hm : m.val = 0
  · simp only [hm, ↓reduceDIte]
    exact (measurable_pi_apply (X := fun _ : Fin N ↦ ℝ) i).comp measurable_fst
  · simp only [hm, ↓reduceDIte]
    exact ((measurable_pi_apply (X := fun _ : Fin N ↦ ℝ) i).comp
      (measurable_pi_apply (X := fun _ : Fin M ↦ Fin N → ℝ)
        ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩)).comp measurable_snd

/-- Explicit-Euler excitability update $v_i^{(1)}$ before conditional soft reset. -/
@[expose] noncomputable def nosSlotEulerV {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (X : NOSAugmentedState N M) (η : Fin N → ℝ) (i : Fin N) : ℝ :=
  X.1 i + h * nosExcitabilityDrift P.α P.κ P.β P.χ P.vRef P.g P.W
    X.1 X.2.1 (nosDelayLineDelayed X.2.2) (fun j ↦ η j / P.ς) i

lemma nosSlotEulerV_def {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (X : NOSAugmentedState N M) (η : Fin N → ℝ) (i : Fin N) :
    nosSlotEulerV P h X η i =
      X.1 i + h * nosExcitabilityDrift P.α P.κ P.β P.χ P.vRef P.g P.W
        X.1 X.2.1 (nosDelayLineDelayed X.2.2) (fun j ↦ η j / P.ς) i := rfl

private lemma measurable_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma measurable_nosSlotEulerV_uncurry {N M : ℕ} (P : NOSParameters N) (h : ℝ) (i : Fin N) :
    Measurable fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦ nosSlotEulerV P h p.2 p.1 i := by
  simp only [nosSlotEulerV_def, nosExcitabilityDrift_def]
  have hv : Measurable fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦ p.2.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hu : Measurable fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦ p.2.2.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hξ : Measurable fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦
      ∑ j : Fin N, P.W i j * nosDelayLineDelayed p.2.2.2 j :=
    measurable_finset_sum Finset.univ fun j _ ↦
      ((measurable_nosDelayLineDelayed j).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))).const_mul (P.W i j)
  have hη0 : Measurable fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hη : Measurable fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦ p.1 i / P.ς :=
    hη0.div_const P.ς
  have hfsat : Measurable fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦
      fSat P.α P.κ (p.2.1 i) := by
    simp only [fSat_def]
    exact ((hv.pow_const 2).const_mul P.α).div (((hv.pow_const 2).const_mul P.κ).const_add 1)
  have hdrift : Measurable fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦
      fSat P.α P.κ (p.2.1 i) + P.β * p.2.1 i - p.2.2.1 i - P.χ * (p.2.1 i - P.vRef) +
        P.g * (∑ j : Fin N, P.W i j * nosDelayLineDelayed p.2.2.2 j) + p.1 i / P.ς :=
    ((((hfsat.add (hv.const_mul P.β)).sub hu).sub
      ((hv.sub_const P.vRef).const_mul P.χ)).add (hξ.const_mul P.g)).add hη
  exact hv.add (hdrift.const_mul h)

/-- Explicit-Euler recovery credit update $u_i^{(1)}$ before conditional spike increment. -/
@[expose] def nosSlotEulerU {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (X : NOSAugmentedState N M) (i : Fin N) : ℝ :=
  X.2.1 i + h * nosRecoveryDrift P.a P.b (X.1 i) (X.2.1 i)

lemma nosSlotEulerU_def {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (X : NOSAugmentedState N M) (i : Fin N) :
    nosSlotEulerU P h X i = X.2.1 i + h * nosRecoveryDrift P.a P.b (X.1 i) (X.2.1 i) := rfl

lemma measurable_nosSlotEulerU {N M : ℕ} (P : NOSParameters N) (h : ℝ) (i : Fin N) :
    Measurable fun X : NOSAugmentedState N M ↦ nosSlotEulerU P h X i := by
  simp only [nosSlotEulerU_def, nosRecoveryDrift_def]
  have hv : Measurable fun X : NOSAugmentedState N M ↦ X.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hu : Measurable fun X : NOSAugmentedState N M ↦ X.2.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp continuous_snd.measurable)
  exact hu.add ((((hv.const_mul P.b).sub hu).const_mul P.a).const_mul h)

/-- One full discrete slot step on `NOSAugmentedState N M`: explicit-Euler integration followed by
threshold spike detection, conditional soft reset `(v, u)`, and $M$-slot delay-line shift. -/
@[expose] noncomputable def nosSlotStep {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ) (η : Fin N → ℝ) (X : NOSAugmentedState N M) :
    NOSAugmentedState N M :=
  let v1 := nosSlotEulerV P h X η
  let u1 := nosSlotEulerU P h X
  let sCurr := fun i ↦ spikeIndicator vTh (μ i) (v1 i) (rBar i) ε
  let vu2 := fun i ↦ nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε (v1 i) (u1 i)
  (fun i ↦ (vu2 i).1, fun i ↦ (vu2 i).2, nosDelayLinePush sCurr X.2.2)

lemma nosSlotStep_def {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ) (η : Fin N → ℝ) (X : NOSAugmentedState N M) :
    nosSlotStep P h μ rBar ε vTh η X =
      (fun i ↦ (nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
          (nosSlotEulerV P h X η i) (nosSlotEulerU P h X i)).1,
       fun i ↦ (nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
          (nosSlotEulerV P h X η i) (nosSlotEulerU P h X i)).2,
       nosDelayLinePush
          (fun i ↦ spikeIndicator vTh (μ i) (nosSlotEulerV P h X η i) (rBar i) ε) X.2.2) := rfl

lemma measurable_nosSlotStep_uncurry {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ) :
    Measurable fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦
      nosSlotStep P h μ rBar ε vTh p.1 p.2 := by
  have hv1 := measurable_nosSlotEulerV_uncurry (M := M) P h
  have hu1 : ∀ i, Measurable fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦
      nosSlotEulerU P h p.2 i := fun i ↦ (measurable_nosSlotEulerU P h i).comp measurable_snd
  have htrig : ∀ i, MeasurableSet {p : (Fin N → ℝ) × NOSAugmentedState N M |
      vTh ≤ spikeTriggerRatio (μ i) (nosSlotEulerV P h p.2 p.1 i) (rBar i) ε} := fun i ↦ by
    simp only [spikeTriggerRatio_def]
    exact measurableSet_le measurable_const (((hv1 i).const_mul (μ i)).div_const (rBar i + ε))
  refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_)
      (Measurable.prodMk (Measurable.of_eval fun i ↦ ?_) ?_)
  · have hb : (fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦
        (nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
          (nosSlotEulerV P h p.2 p.1 i) (nosSlotEulerU P h p.2 i)).1) =
        fun p ↦ if vTh ≤ spikeTriggerRatio (μ i) (nosSlotEulerV P h p.2 p.1 i) (rBar i) ε
          then softResetV P.c P.ν P.τRst (nosSlotEulerV P h p.2 p.1 i)
          else nosSlotEulerV P h p.2 p.1 i := by
      ext p; simp only [nosResetState_def]; split_ifs <;> rfl
    rw [hb]
    refine Measurable.ite (htrig i) ?_ (hv1 i)
    simp only [softResetV_def]
    exact measurable_const.add (((hv1 i).sub_const P.c).mul_const _)
  · have hb : (fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦
        (nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
          (nosSlotEulerV P h p.2 p.1 i) (nosSlotEulerU P h p.2 i)).2) =
        fun p ↦ if vTh ≤ spikeTriggerRatio (μ i) (nosSlotEulerV P h p.2 p.1 i) (rBar i) ε
          then softResetU P.d (nosSlotEulerU P h p.2 i)
          else nosSlotEulerU P h p.2 i := by
      ext p; simp only [nosResetState_def]; split_ifs <;> rfl
    rw [hb]
    exact Measurable.ite (htrig i) ((hu1 i).add_const P.d) (hu1 i)
  · have hs : Measurable fun p : (Fin N → ℝ) × NOSAugmentedState N M ↦
        fun i ↦ spikeIndicator vTh (μ i) (nosSlotEulerV P h p.2 p.1 i) (rBar i) ε :=
      Measurable.of_eval fun i ↦ Measurable.ite (htrig i) measurable_const measurable_const
    exact measurable_nosDelayLinePush.comp
      (hs.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))

lemma measurable_nosSlotStep_apply {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ) (X : NOSAugmentedState N M) :
    Measurable fun η : Fin N → ℝ ↦ nosSlotStep P h μ rBar ε vTh η X :=
  (measurable_nosSlotStep_uncurry P h μ rBar ε vTh).comp (measurable_id.prodMk measurable_const)

/-- Independent per-bearer compound-Poisson arrival measure on $\mathbb{R}^N$. -/
@[expose] noncomputable def compoundPoissonArrivals {N : ℕ} (r : Fin N → ℝ≥0) (γ : Fin N → ℝ) :
    Measure (Fin N → ℝ) :=
  Measure.pi fun i ↦ compoundPoissonArrivalLaw (r i) (γ i)

lemma compoundPoissonArrivals_def {N : ℕ} (r : Fin N → ℝ≥0) (γ : Fin N → ℝ) :
    compoundPoissonArrivals r γ = Measure.pi fun i ↦ compoundPoissonArrivalLaw (r i) (γ i) := rfl

lemma isProbabilityMeasure_compoundPoissonArrivals {N : ℕ} (r : Fin N → ℝ≥0) {γ : Fin N → ℝ}
    (hγ : ∀ i, 0 < γ i) :
    IsProbabilityMeasure (compoundPoissonArrivals r γ) := by
  have : ∀ i, IsProbabilityMeasure (compoundPoissonArrivalLaw (r i) (γ i)) :=
    fun i ↦ isProbabilityMeasure_compoundPoissonArrivalLaw (r i) (hγ i)
  rw [compoundPoissonArrivals_def]
  infer_instance

lemma integrable_sq_compoundPoissonArrivals {N : ℕ} (r : Fin N → ℝ≥0) {γ : Fin N → ℝ}
    (hγ : ∀ i, 0 < γ i) (i : Fin N) :
    Integrable (fun η : Fin N → ℝ ↦ (η i) ^ 2) (compoundPoissonArrivals r γ) := by
  have : ∀ j, IsProbabilityMeasure (compoundPoissonArrivalLaw (r j) (γ j)) :=
    fun j ↦ isProbabilityMeasure_compoundPoissonArrivalLaw (r j) (hγ j)
  have hexp_prob : IsProbabilityMeasure (expMeasure (γ i)) :=
    isProbabilityMeasure_expMeasure (hγ i)
  have hmem_exp : MemLp (id : ℝ → ℝ) 2 (expMeasure (γ i)) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (TauCeti.Probability.integrable_pow_expMeasure (hγ i) 2)
  have hmem_cp : MemLp (id : ℝ → ℝ) 2 (compoundPoissonArrivalLaw (r i) (γ i)) :=
    TauCeti.Probability.memLp_two_id_compoundPoissonMeasure hmem_exp (r i)
  have hsq_cp : Integrable (fun x : ℝ ↦ x ^ 2) (compoundPoissonArrivalLaw (r i) (γ i)) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp hmem_cp
  have hmp : MeasurePreserving (Function.eval i)
      (compoundPoissonArrivals r γ) (compoundPoissonArrivalLaw (r i) (γ i)) :=
    measurePreserving_eval _ i
  exact (hmp.integrable_comp hsq_cp.aestronglyMeasurable).mpr hsq_cp

lemma integrable_exp_mul_coord_compoundPoissonArrivals {N : ℕ} (r : Fin N → ℝ≥0) {γ : Fin N → ℝ}
    (hγ : ∀ i, 0 < γ i) (i : Fin N) {t : ℝ} (ht : t < γ i) :
    Integrable (fun η : Fin N → ℝ ↦ Real.exp (t * η i)) (compoundPoissonArrivals r γ) := by
  have : ∀ j, IsProbabilityMeasure (compoundPoissonArrivalLaw (r j) (γ j)) :=
    fun j ↦ isProbabilityMeasure_compoundPoissonArrivalLaw (r j) (hγ j)
  have h1 : Integrable (fun a : ℝ ↦ Real.exp (t * a)) (compoundPoissonArrivalLaw (r i) (γ i)) :=
    integrable_exp_mul_compoundPoissonArrivalLaw (r i) (hγ i) ht
  have hmp : MeasurePreserving (Function.eval i)
      (compoundPoissonArrivals r γ) (compoundPoissonArrivalLaw (r i) (γ i)) :=
    measurePreserving_eval _ i
  exact (hmp.integrable_comp h1.aestronglyMeasurable).mpr h1

lemma integral_coord_compoundPoissonArrivals {N : ℕ} (r : Fin N → ℝ≥0) {γ : Fin N → ℝ}
    (hγ : ∀ i, 0 < γ i) (i : Fin N) :
    ∫ η : Fin N → ℝ, η i ∂compoundPoissonArrivals r γ = (r i : ℝ) / γ i := by
  have : ∀ j, IsProbabilityMeasure (compoundPoissonArrivalLaw (r j) (γ j)) :=
    fun j ↦ isProbabilityMeasure_compoundPoissonArrivalLaw (r j) (hγ j)
  have hmp : MeasurePreserving (Function.eval i)
      (compoundPoissonArrivals r γ) (compoundPoissonArrivalLaw (r i) (γ i)) :=
    measurePreserving_eval _ i
  have heq : (∫ η : Fin N → ℝ, η i ∂compoundPoissonArrivals r γ) =
      ∫ x : ℝ, x ∂((compoundPoissonArrivals r γ).map (Function.eval i)) :=
    (integral_map (μ := compoundPoissonArrivals r γ) (φ := Function.eval i)
      (f := fun x : ℝ ↦ x) (measurable_pi_apply i).aemeasurable
      measurable_id.aestronglyMeasurable).symm
  rw [heq, hmp.map_eq]
  exact integral_compoundPoissonArrivalLaw (r i) (hγ i)

/-- Canonical discrete-slot Markov transition kernel on `NOSAugmentedState N M` driven by
arrival distribution `arrLaw`. -/
@[expose] noncomputable def nosSlotKernel {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ) (arrLaw : Measure (Fin N → ℝ)) :
    Kernel (NOSAugmentedState N M) (NOSAugmentedState N M) :=
  (Kernel.id ×ₖ Kernel.const (NOSAugmentedState N M) arrLaw).map
    (fun p : NOSAugmentedState N M × (Fin N → ℝ) ↦ nosSlotStep P h μ rBar ε vTh p.2 p.1)

lemma nosSlotKernel_def {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ) (arrLaw : Measure (Fin N → ℝ)) :
    nosSlotKernel P h μ rBar ε vTh arrLaw =
      (Kernel.id ×ₖ Kernel.const (NOSAugmentedState N M) arrLaw).map
        (fun p : NOSAugmentedState N M × (Fin N → ℝ) ↦ nosSlotStep P h μ rBar ε vTh p.2 p.1) := rfl

instance isMarkovKernel_nosSlotKernel {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ) (arrLaw : Measure (Fin N → ℝ))
    [IsProbabilityMeasure arrLaw] :
    IsMarkovKernel (nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw) := by
  rw [nosSlotKernel_def]
  exact Kernel.IsMarkovKernel.map _
    ((measurable_nosSlotStep_uncurry P h μ rBar ε vTh).comp measurable_swap)

theorem nosSlotKernel_apply {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ) (arrLaw : Measure (Fin N → ℝ)) [SFinite arrLaw]
    (X : NOSAugmentedState N M) :
    nosSlotKernel P h μ rBar ε vTh arrLaw X =
      arrLaw.map (fun η ↦ nosSlotStep P h μ rBar ε vTh η X) := by
  have hmeas : Measurable fun p : NOSAugmentedState N M × (Fin N → ℝ) ↦
      nosSlotStep P h μ rBar ε vTh p.2 p.1 :=
    (measurable_nosSlotStep_uncurry P h μ rBar ε vTh).comp measurable_swap
  have hmeas_X := measurable_nosSlotStep_apply P h μ rBar ε vTh X
  rw [nosSlotKernel_def, Kernel.map_apply _ hmeas]
  ext E hE
  rw [Measure.map_apply hmeas hE, Measure.map_apply hmeas_X hE,
    Kernel.id_prod_apply' _ X (hmeas hE), Kernel.const_apply]
  rfl

/-! ## Section 2: Quadratic Foster–Lyapunov Weight and One-Step Drift -/

/-- Geometrically discounted $L^2$ delay-line energy
$\sum_{m=0}^{M-1} 2^{-m} \sum_{i=1}^N \xi_{m,i}^2$. -/
@[expose] noncomputable def nosDelayLineEnergy {N M : ℕ} (ξ : Fin M → Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, (1 / 2 : ℝ) ^ m.val * ∑ i : Fin N, (ξ m i) ^ 2

lemma nosDelayLineEnergy_def {N M : ℕ} (ξ : Fin M → Fin N → ℝ) :
    nosDelayLineEnergy ξ = ∑ m : Fin M, (1 / 2 : ℝ) ^ m.val * ∑ i : Fin N, (ξ m i) ^ 2 := rfl

lemma nosDelayLineEnergy_nonneg {N M : ℕ} (ξ : Fin M → Fin N → ℝ) :
    0 ≤ nosDelayLineEnergy ξ :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (ξ m i))

/-- Quadratic Foster–Lyapunov weight function on `NOSAugmentedState N M`:
$V(v, u, \xi) = 1 + \sum_i v_i^2 + \frac{1}{ab} \sum_i u_i^2
+ c_\xi \sum_m 2^{-m} \sum_i \xi_{m,i}^2$. -/
@[expose] noncomputable def nosLyapunovWeight {N M : ℕ} (P : NOSParameters N) (cξ : ℝ)
    (X : NOSAugmentedState N M) : ℝ :=
  1 + (∑ i : Fin N, (stateV X i) ^ 2) + (1 / (P.a * P.b)) * (∑ i : Fin N, (stateU X i) ^ 2) +
    cξ * nosDelayLineEnergy (stateDelayLine X)

lemma nosLyapunovWeight_def {N M : ℕ} (P : NOSParameters N) (cξ : ℝ)
    (X : NOSAugmentedState N M) :
    nosLyapunovWeight P cξ X =
      1 + (∑ i : Fin N, (stateV X i) ^ 2) + (1 / (P.a * P.b)) * (∑ i : Fin N, (stateU X i) ^ 2) +
        cξ * nosDelayLineEnergy (stateDelayLine X) := rfl

@[simp, grind =] lemma nosLyapunovWeight_apply {N M : ℕ} (P : NOSParameters N) (cξ : ℝ)
    (X : NOSAugmentedState N M) :
    nosLyapunovWeight P cξ X =
      1 + (∑ i : Fin N, (X.1 i) ^ 2) + (1 / (P.a * P.b)) * (∑ i : Fin N, (X.2.1 i) ^ 2) +
        cξ * ∑ m : Fin M, (1 / 2 : ℝ) ^ m.val * ∑ i : Fin N, (X.2.2 m i) ^ 2 := rfl

lemma measurable_nosLyapunovWeight {N M : ℕ} (P : NOSParameters N) (cξ : ℝ) :
    Measurable (@nosLyapunovWeight N M P cξ) := by
  rw [show (@nosLyapunovWeight N M P cξ) = fun X ↦
      1 + (∑ i : Fin N, (stateV X i) ^ 2) + (1 / (P.a * P.b)) * (∑ i : Fin N, (stateU X i) ^ 2) +
        cξ * ∑ m : Fin M, (1 / 2 : ℝ) ^ m.val * ∑ i : Fin N, (stateDelayLine X m i) ^ 2 from rfl]
  refine (((measurable_const.add ?_).add ?_).add ?_)
  · exact measurable_finset_sum Finset.univ fun i _ ↦ (measurable_stateV_apply i).pow_const 2
  · exact (measurable_finset_sum Finset.univ
      fun i _ ↦ (measurable_stateU_apply i).pow_const 2).const_mul _
  · refine (measurable_finset_sum Finset.univ fun m _ ↦ ?_).const_mul cξ
    exact (measurable_finset_sum Finset.univ
      fun i _ ↦ (measurable_stateDelayLine_apply m i).pow_const 2).const_mul _

lemma one_le_nosLyapunovWeight {N M : ℕ} {P : NOSParameters N} (ha : 0 < P.a) (hb : 0 < P.b)
    {cξ : ℝ} (hcξ : 0 ≤ cξ) (X : NOSAugmentedState N M) :
    1 ≤ nosLyapunovWeight P cξ X := by
  rw [nosLyapunovWeight_def]
  have h1 : 0 ≤ ∑ i : Fin N, (stateV X i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h2 : 0 ≤ (1 / (P.a * P.b)) * ∑ i : Fin N, (stateU X i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have h3 : 0 ≤ cξ * nosDelayLineEnergy (stateDelayLine X) :=
    mul_nonneg hcξ (nosDelayLineEnergy_nonneg _)
  linarith

lemma nosLyapunovWeight_nonneg {N M : ℕ} {P : NOSParameters N} (ha : 0 < P.a) (hb : 0 < P.b)
    {cξ : ℝ} (hcξ : 0 ≤ cξ) (X : NOSAugmentedState N M) :
    0 ≤ nosLyapunovWeight P cξ X :=
  zero_le_one.trans (one_le_nosLyapunovWeight ha hb hcξ X)

lemma nosLyapunovWeight_pos {N M : ℕ} {P : NOSParameters N} (ha : 0 < P.a) (hb : 0 < P.b)
    {cξ : ℝ} (hcξ : 0 ≤ cξ) (X : NOSAugmentedState N M) :
    0 < nosLyapunovWeight P cξ X :=
  lt_of_lt_of_le zero_lt_one (one_le_nosLyapunovWeight ha hb hcξ X)

lemma sq_stateV_le_nosLyapunovWeight {N M : ℕ} {P : NOSParameters N} (ha : 0 < P.a) (hb : 0 < P.b)
    {cξ : ℝ} (hcξ : 0 ≤ cξ) (X : NOSAugmentedState N M) (i : Fin N) :
    (stateV X i) ^ 2 ≤ nosLyapunovWeight P cξ X := by
  rw [nosLyapunovWeight_def]
  have h1 : (stateV X i) ^ 2 ≤ ∑ j : Fin N, (stateV X j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (stateV X j)) (Finset.mem_univ i)
  have h2 : 0 ≤ (1 / (P.a * P.b)) * ∑ j : Fin N, (stateU X j) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have h3 : 0 ≤ cξ * nosDelayLineEnergy (stateDelayLine X) :=
    mul_nonneg hcξ (nosDelayLineEnergy_nonneg _)
  linarith

lemma sq_stateU_le_nosLyapunovWeight {N M : ℕ} {P : NOSParameters N} (ha : 0 < P.a) (hb : 0 < P.b)
    {cξ : ℝ} (hcξ : 0 ≤ cξ) (X : NOSAugmentedState N M) (i : Fin N) :
    (stateU X i) ^ 2 ≤ P.a * P.b * nosLyapunovWeight P cξ X := by
  have hab : 0 < P.a * P.b := mul_pos ha hb
  have hle : (1 / (P.a * P.b)) * (stateU X i) ^ 2 ≤ nosLyapunovWeight P cξ X := by
    rw [nosLyapunovWeight_def]
    have h1 : 0 ≤ ∑ j : Fin N, (stateV X j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have h2 : (stateU X i) ^ 2 ≤ ∑ j : Fin N, (stateU X j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (stateU X j)) (Finset.mem_univ i)
    have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (P.a * P.b))
    have h3 : 0 ≤ cξ * nosDelayLineEnergy (stateDelayLine X) :=
      mul_nonneg hcξ (nosDelayLineEnergy_nonneg _)
    linarith
  calc (stateU X i) ^ 2
      = (P.a * P.b) * ((1 / (P.a * P.b)) * (stateU X i) ^ 2) := by field_simp [hab.ne']
    _ ≤ P.a * P.b * nosLyapunovWeight P cξ X := mul_le_mul_of_nonneg_left hle hab.le

lemma sq_stateDelayLine_le_nosLyapunovWeight {N M : ℕ} {P : NOSParameters N}
    (ha : 0 < P.a) (hb : 0 < P.b) {cξ : ℝ} (hcξ : 0 < cξ)
    (X : NOSAugmentedState N M) (m : Fin M) (i : Fin N) :
    (stateDelayLine X m i) ^ 2 ≤ 2 ^ M * nosLyapunovWeight P cξ X / cξ := by
  have h12 : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ m.val :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) m.isLt.le
  have hle1 : cξ * (1 / 2 : ℝ) ^ M * (stateDelayLine X m i) ^ 2 ≤ nosLyapunovWeight P cξ X := by
    rw [nosLyapunovWeight_def, nosDelayLineEnergy_def]
    have h1 : 0 ≤ ∑ j : Fin N, (stateV X j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have h2 : 0 ≤ (1 / (P.a * P.b)) * ∑ j : Fin N, (stateU X j) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    have hi : (stateDelayLine X m i) ^ 2 ≤ ∑ j : Fin N, (stateDelayLine X m j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (stateDelayLine X m j)) (Finset.mem_univ i)
    have hm_term : (1 / 2 : ℝ) ^ M * (stateDelayLine X m i) ^ 2 ≤
        (1 / 2 : ℝ) ^ m.val * ∑ j : Fin N, (stateDelayLine X m j) ^ 2 :=
      mul_le_mul h12 hi (sq_nonneg _) (by positivity)
    have hm_sum : (1 / 2 : ℝ) ^ m.val * ∑ j : Fin N, (stateDelayLine X m j) ^ 2 ≤
        ∑ m' : Fin M, (1 / 2 : ℝ) ^ m'.val * ∑ j : Fin N, (stateDelayLine X m' j) ^ 2 :=
      Finset.single_le_sum
        (f := fun m' : Fin M ↦ (1 / 2 : ℝ) ^ m'.val * ∑ j : Fin N, (stateDelayLine X m' j) ^ 2)
        (fun m' _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
        (Finset.mem_univ m)
    have hc_mul := mul_le_mul_of_nonneg_left (hm_term.trans hm_sum) hcξ.le
    linarith
  rw [le_div_iff₀ hcξ]
  have hpow : ((1 / 2 : ℝ) ^ M) * (2 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
  calc (stateDelayLine X m i) ^ 2 * cξ
      = (cξ * (1 / 2 : ℝ) ^ M * (stateDelayLine X m i) ^ 2) * 2 ^ M := by
          calc (stateDelayLine X m i) ^ 2 * cξ
              = (stateDelayLine X m i) ^ 2 * cξ * (((1 / 2 : ℝ) ^ M) * 2 ^ M) := by
                  rw [hpow, mul_one]
            _ = (cξ * (1 / 2 : ℝ) ^ M * (stateDelayLine X m i) ^ 2) * 2 ^ M := by ring
    _ ≤ nosLyapunovWeight P cξ X * 2 ^ M := mul_le_mul_of_nonneg_right hle1 (by positivity)
    _ = 2 ^ M * nosLyapunovWeight P cξ X := by ring

/-- Explicit slot-step admissibility predicate ensuring quadratic Foster–Lyapunov contraction of
the coupled $(v, u)$ explicit-Euler update under stabilizing leak $\beta < \chi$. -/
@[expose] def IsSmallSlotStepForDrift {N : ℕ} (P : NOSParameters N) (h : ℝ) : Prop :=
  0 < h ∧
  h * ((P.β - P.χ) ^ 2 + P.a * P.b + |(P.β - P.χ) + P.a|) ≤ P.χ - P.β ∧
  h * (P.a ^ 2 + P.a * P.b + P.a * P.b * |(P.β - P.χ) + P.a|) ≤ P.a

lemma isSmallSlotStepForDrift_def {N : ℕ} (P : NOSParameters N) (h : ℝ) :
    IsSmallSlotStepForDrift P h =
      (0 < h ∧
       h * ((P.β - P.χ) ^ 2 + P.a * P.b + |(P.β - P.χ) + P.a|) ≤ P.χ - P.β ∧
       h * (P.a ^ 2 + P.a * P.b + P.a * P.b * |(P.β - P.χ) + P.a|) ≤ P.a) := rfl

@[simp, grind =] lemma isSmallSlotStepForDrift_iff {N : ℕ} (P : NOSParameters N) (h : ℝ) :
    IsSmallSlotStepForDrift P h ↔
      0 < h ∧
      h * ((P.β - P.χ) ^ 2 + P.a * P.b + |(P.β - P.χ) + P.a|) ≤ P.χ - P.β ∧
      h * (P.a ^ 2 + P.a * P.b + P.a * P.b * |(P.β - P.χ) + P.a|) ≤ P.a := Iff.rfl

theorem exists_isSmallSlotStepForDrift {N : ℕ} {P : NOSParameters N}
    (hLeak : P.β < P.χ) (ha : 0 < P.a) (hb : 0 < P.b) :
    ∃ h : ℝ, IsSmallSlotStepForDrift P h := by
  set D₁ : ℝ := (P.β - P.χ) ^ 2 + P.a * P.b + |(P.β - P.χ) + P.a| + 1
  set D₂ : ℝ := P.a ^ 2 + P.a * P.b + P.a * P.b * |(P.β - P.χ) + P.a| + 1
  have hD₁ : 0 < D₁ := by positivity
  have hD₂ : 0 < D₂ := by positivity
  have hs : 0 < P.χ - P.β := sub_pos.mpr hLeak
  set h : ℝ := min ((P.χ - P.β) / D₁) (P.a / D₂)
  refine ⟨h, lt_min (div_pos hs hD₁) (div_pos ha hD₂), ?_, ?_⟩
  · have h1 : h ≤ (P.χ - P.β) / D₁ := min_le_left _ _
    have h2 : (P.β - P.χ) ^ 2 + P.a * P.b + |(P.β - P.χ) + P.a| ≤ D₁ := by dsimp [D₁]; linarith
    calc h * ((P.β - P.χ) ^ 2 + P.a * P.b + |(P.β - P.χ) + P.a|)
        ≤ ((P.χ - P.β) / D₁) * D₁ := mul_le_mul h1 h2 (by positivity) (div_nonneg hs.le hD₁.le)
      _ = P.χ - P.β := div_mul_cancel₀ _ hD₁.ne'
  · have h1 : h ≤ P.a / D₂ := min_le_right _ _
    have h2 : P.a ^ 2 + P.a * P.b + P.a * P.b * |(P.β - P.χ) + P.a| ≤ D₂ := by
      dsimp [D₂]; linarith
    calc h * (P.a ^ 2 + P.a * P.b + P.a * P.b * |(P.β - P.χ) + P.a|)
        ≤ (P.a / D₂) * D₂ := mul_le_mul h1 h2 (by positivity) (div_nonneg ha.le hD₂.le)
      _ = P.a := div_mul_cancel₀ _ hD₂.ne'

private lemma young_sq_add_le {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
  have hsq : 0 ≤ (ε * a - b) ^ 2 := sq_nonneg _
  have hid : ε * ((1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 - (a + b) ^ 2) = (ε * a - b) ^ 2 := by
    field_simp [hε.ne']; ring
  nlinarith

private lemma three_add_sq_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

private lemma softResetV_sq_le {ρ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (v : ℝ) :
    (c + (v - c) * ρ) ^ 2 ≤ v ^ 2 + c ^ 2 := by
  have h1 : 0 ≤ ρ * (1 - ρ) * (v - c) ^ 2 :=
    mul_nonneg (mul_nonneg hρ0 (sub_nonneg.mpr hρ1)) (sq_nonneg _)
  have hid : ρ * v ^ 2 + (1 - ρ) * c ^ 2 - (c + (v - c) * ρ) ^ 2 = ρ * (1 - ρ) * (v - c) ^ 2 := by
    ring
  have hv : ρ * v ^ 2 ≤ v ^ 2 := mul_le_of_le_one_left (sq_nonneg v) hρ1
  have hc : (1 - ρ) * c ^ 2 ≤ c ^ 2 := mul_le_of_le_one_left (sq_nonneg c) (by linarith)
  linarith

private lemma linearEuler_quad_ident {a b d0 h v u : ℝ} (hab : a * b ≠ 0) :
    ((1 + h * d0) * v - h * u) ^ 2 + (1 / (a * b)) * (u + h * (a * (b * v - u))) ^ 2 =
      (1 + 2 * h * d0 + h ^ 2 * (d0 ^ 2 + a * b)) * v ^ 2 - 2 * h ^ 2 * (d0 + a) * v * u +
      (1 - 2 * h * a + h ^ 2 * (a ^ 2 + a * b)) * ((1 / (a * b)) * u ^ 2) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  field_simp [ha, hb]; ring

private lemma linearEuler_cross_le {a b d0 h v u : ℝ} (hab : a * b ≠ 0) :
    -2 * h ^ 2 * (d0 + a) * v * u ≤
      h ^ 2 * |d0 + a| * v ^ 2 + (a * b * h ^ 2 * |d0 + a|) * ((1 / (a * b)) * u ^ 2) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hvu : 2 * (|v| * |u|) ≤ v ^ 2 + u ^ 2 := by
    rw [← sq_abs v, ← sq_abs u, ← mul_assoc]; exact two_mul_le_add_sq |v| |u|
  have hle1 : -2 * h ^ 2 * (d0 + a) * v * u ≤ h ^ 2 * |d0 + a| * (2 * (|v| * |u|)) := by
    have hsub : -((d0 + a) * (v * u)) ≤ |(d0 + a) * (v * u)| := neg_le_abs _
    rw [abs_mul, abs_mul] at hsub
    linarith [mul_le_mul_of_nonneg_left hsub (sq_nonneg h)]
  have hmul2 := mul_le_mul_of_nonneg_left hvu (by positivity : 0 ≤ h ^ 2 * |d0 + a|)
  have heq : h ^ 2 * |d0 + a| * (v ^ 2 + u ^ 2) =
      h ^ 2 * |d0 + a| * v ^ 2 + (a * b * h ^ 2 * |d0 + a|) * ((1 / (a * b)) * u ^ 2) := by
    field_simp [ha, hb]
  linarith

private lemma linearEuler_unscaled_le {a b β χ h v u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh0 : 0 < h)
    (hh1 : h * ((β - χ) ^ 2 + a * b + |(β - χ) + a|) ≤ χ - β)
    (hh2 : h * (a ^ 2 + a * b + a * b * |(β - χ) + a|) ≤ a) :
    ((1 + h * (β - χ)) * v - h * u) ^ 2 +
        (1 / (a * b)) * (u + h * (a * (b * v - u))) ^ 2 ≤
      (1 - h * (χ - β)) * v ^ 2 + (1 - h * a) * ((1 / (a * b)) * u ^ 2) := by
  have hab : a * b ≠ 0 := (mul_pos ha hb).ne'
  have hid := linearEuler_quad_ident (a := a) (b := b) (d0 := β - χ) (h := h) (v := v) (u := u) hab
  have hcross := linearEuler_cross_le (a := a) (b := b) (d0 := β - χ) (h := h) (v := v) (u := u) hab
  have hcv : 1 + 2 * h * (β - χ) + h ^ 2 * ((β - χ) ^ 2 + a * b) + h ^ 2 * |(β - χ) + a| ≤
      1 - h * (χ - β) := by
    have hmul := mul_le_mul_of_nonneg_left hh1 hh0.le
    nlinarith
  have hcu : 1 - 2 * h * a + h ^ 2 * (a ^ 2 + a * b) + a * b * h ^ 2 * |(β - χ) + a| ≤
      1 - h * a := by
    have hmul := mul_le_mul_of_nonneg_left hh2 hh0.le
    nlinarith
  have hv_mul := mul_le_mul_of_nonneg_right hcv (sq_nonneg v)
  have hu_mul := mul_le_mul_of_nonneg_right hcu
    (mul_nonneg (by positivity : 0 ≤ 1 / (a * b)) (sq_nonneg u))
  linarith

private lemma one_add_mul_one_sub_le {ε x : ℝ} (hx : 0 ≤ 1 - x) (hε : ε ≤ x / 2) :
    (1 + ε) * (1 - x) ≤ 1 - x / 2 := by
  have h1 : 1 + ε ≤ 1 + x / 2 := by linarith
  have hm := mul_le_mul_of_nonneg_right h1 hx
  nlinarith [sq_nonneg x]

private lemma scaled_linearEuler_le {a b β χ h ε₀ v u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (_hLeak : β < χ) (hh0 : 0 < h)
    (hh1 : h * ((β - χ) ^ 2 + a * b + |(β - χ) + a|) ≤ χ - β)
    (hh2 : h * (a ^ 2 + a * b + a * b * |(β - χ) + a|) ≤ a)
    (hε₀ : 0 ≤ ε₀) (hεv : ε₀ ≤ (h * (χ - β)) / 2) (hεu : ε₀ ≤ (h * a) / 2) :
    (1 + ε₀) * (((1 + h * (β - χ)) * v - h * u) ^ 2 +
        (1 / (a * b)) * (u + h * (a * (b * v - u))) ^ 2) ≤
      (1 - h * (χ - β) / 2) * v ^ 2 + (1 - h * a / 2) * ((1 / (a * b)) * u ^ 2) := by
  have hab : a * b ≠ 0 := (mul_pos ha hb).ne'
  have hcv0 : 1 + 2 * h * (β - χ) + h ^ 2 * ((β - χ) ^ 2 + a * b) + h ^ 2 * |(β - χ) + a| ≤
      1 - h * (χ - β) := by
    have hmul := mul_le_mul_of_nonneg_left hh1 hh0.le
    nlinarith
  have hcu0 : 1 - 2 * h * a + h ^ 2 * (a ^ 2 + a * b) + a * b * h ^ 2 * |(β - χ) + a| ≤
      1 - h * a := by
    have hmul := mul_le_mul_of_nonneg_left hh2 hh0.le
    nlinarith
  have hqv0 : 0 ≤ 1 - h * (χ - β) := by
    have h10 : (0 : ℝ) ≤ (1 + h * (β - χ)) ^ 2 + h ^ 2 * a * b := by positivity
    have hnn : 0 ≤ h ^ 2 * |(β - χ) + a| := by positivity
    linarith
  have hqu0 : 0 ≤ 1 - h * a := by
    have h01 : (0 : ℝ) ≤ (1 - h * a) ^ 2 + h ^ 2 * a * b := by positivity
    have hnn : 0 ≤ a * b * h ^ 2 * |(β - χ) + a| := by positivity
    linarith
  have hlin' := mul_le_mul_of_nonneg_left
    (linearEuler_unscaled_le ha hb hh0 hh1 hh2 (v := v) (u := u)) (by linarith : 0 ≤ 1 + ε₀)
  have hv_term := mul_le_mul_of_nonneg_right (one_add_mul_one_sub_le hqv0 hεv) (sq_nonneg v)
  have hu_term := mul_le_mul_of_nonneg_right (one_add_mul_one_sub_le hqu0 hεu)
    (mul_nonneg (by positivity : 0 ≤ 1 / (a * b)) (sq_nonneg u))
  calc (1 + ε₀) * (((1 + h * (β - χ)) * v - h * u) ^ 2 +
          (1 / (a * b)) * (u + h * (a * (b * v - u))) ^ 2)
      ≤ (1 + ε₀) * ((1 - h * (χ - β)) * v ^ 2 + (1 - h * a) * ((1 / (a * b)) * u ^ 2)) := hlin'
    _ = (1 + ε₀) * (1 - h * (χ - β)) * v ^ 2 +
          (1 + ε₀) * (1 - h * a) * ((1 / (a * b)) * u ^ 2) := by ring
    _ ≤ (1 - h * (χ - β) / 2) * v ^ 2 + (1 - h * a / 2) * ((1 / (a * b)) * u ^ 2) :=
        add_le_add hv_term hu_term

private lemma coord_quad_step_le
    {v_next u_next v1 u1 v_lin v u sat gW2 ξ2 η2 P_c2 P_d2 C_rem inv_ab c_u γ_v γ_u C_η : ℝ}
    (h1 : v_next ^ 2 ≤ v1 ^ 2 + P_c2)
    (h2 : u_next ^ 2 ≤ c_u * u1 ^ 2 + P_d2)
    (h3 : v1 ^ 2 ≤ c_u * v_lin ^ 2 + C_rem * (sat + gW2 * ξ2) + C_η * η2)
    (h4 : c_u * (v_lin ^ 2 + inv_ab * u1 ^ 2) ≤ γ_v * v ^ 2 + γ_u * (inv_ab * u ^ 2))
    (hab : 0 ≤ inv_ab) :
    v_next ^ 2 + inv_ab * u_next ^ 2 ≤
      γ_v * v ^ 2 + γ_u * (inv_ab * u ^ 2) + C_rem * gW2 * ξ2 + C_η * η2 +
        (P_c2 + C_rem * sat + inv_ab * P_d2) := by
  have hu2 := mul_le_mul_of_nonneg_left h2 hab
  have heq1 : inv_ab * (c_u * u1 ^ 2 + P_d2) = c_u * (inv_ab * u1 ^ 2) + inv_ab * P_d2 := by ring
  have heq2 : c_u * (v_lin ^ 2 + inv_ab * u1 ^ 2) = c_u * v_lin ^ 2 + c_u * (inv_ab * u1 ^ 2) := by
    ring
  have heq3 : C_rem * (sat + gW2 * ξ2) = C_rem * sat + C_rem * gW2 * ξ2 := by ring
  linarith

private lemma delayLineEnergy_push_le {N M : ℕ} (sCurr : Fin N → ℝ) (ξ : Fin M → Fin N → ℝ) :
    nosDelayLineEnergy (nosDelayLinePush sCurr ξ) ≤
      (∑ i : Fin N, (sCurr i) ^ 2) + (1 / 2 : ℝ) * nosDelayLineEnergy ξ -
        (1 / 2 : ℝ) ^ M * ∑ i : Fin N, (nosDelayLineDelayed ξ i) ^ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [nosDelayLineEnergy_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      nosDelayLineDelayed_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    have h0 : (∑ _i : Fin N, (0 : ℝ)) = 0 := Finset.sum_const_zero
    rw [h0, mul_zero, sub_zero]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (sCurr i)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    rw [nosDelayLineEnergy_def, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, nosDelayLinePush_zero,
      Fin.val_succ, nosDelayLinePush_succ, pow_succ', mul_assoc, ← Finset.mul_sum]
    rw [nosDelayLineEnergy_def, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, nosDelayLineDelayed_succ]
    ring_nf
    exact le_rfl

/-- Effective contraction rate $\min(\chi - \beta, a)$ of the coupled $(v, u)$ subsystem. -/
@[expose] def nosLeakRate {N : ℕ} (P : NOSParameters N) : ℝ := min (P.χ - P.β) P.a

lemma nosLeakRate_def {N : ℕ} (P : NOSParameters N) :
    nosLeakRate P = min (P.χ - P.β) P.a := rfl

lemma nosLeakRate_pos {N : ℕ} {P : NOSParameters N} (hLeak : P.β < P.χ) (ha : 0 < P.a) :
    0 < nosLeakRate P := lt_min (sub_pos.mpr hLeak) ha

/-- Canonical delay-line Lyapunov weight coefficient $c_\xi > 0$ absorbing delayed neighbour-spike
coupling in one slot step. -/
@[expose] noncomputable def nosDelayLyapunovCoeff {N : ℕ} (P : NOSParameters N) (M : ℕ)
    (h : ℝ) : ℝ :=
  2 ^ M * ((1 + 2 / (h * nosLeakRate P)) * h ^ 2 * 3 * P.g ^ 2 *
    (∑ i : Fin N, ∑ j : Fin N, (P.W i j) ^ 2) + 1)

lemma nosDelayLyapunovCoeff_def {N : ℕ} (P : NOSParameters N) (M : ℕ) (h : ℝ) :
    nosDelayLyapunovCoeff P M h =
      2 ^ M * ((1 + 2 / (h * nosLeakRate P)) * h ^ 2 * 3 * P.g ^ 2 *
        (∑ i : Fin N, ∑ j : Fin N, (P.W i j) ^ 2) + 1) := rfl

lemma nosDelayLyapunovCoeff_pos {N : ℕ} {P : NOSParameters N} (M : ℕ) {h : ℝ}
    (hh : 0 < h) (hLeak : P.β < P.χ) (ha : 0 < P.a) :
    0 < nosDelayLyapunovCoeff P M h := by
  have hrate : 0 < nosLeakRate P := nosLeakRate_pos hLeak ha
  have hsum : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (P.W i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [nosDelayLyapunovCoeff]
  positivity

/-- Noise-sensitivity coefficient $C_\eta > 0$ multiplying $\sum_i \eta_i^2$ in the 1-step quadratic
Lyapunov bound. -/
@[expose] noncomputable def nosNoiseSensitivity {N : ℕ} (P : NOSParameters N) (h : ℝ) : ℝ :=
  (1 + 2 / (h * nosLeakRate P)) * h ^ 2 * 3 / P.ς ^ 2

lemma nosNoiseSensitivity_def {N : ℕ} (P : NOSParameters N) (h : ℝ) :
    nosNoiseSensitivity P h =
      (1 + 2 / (h * nosLeakRate P)) * h ^ 2 * 3 / P.ς ^ 2 := rfl

lemma nosNoiseSensitivity_pos {N : ℕ} {P : NOSParameters N} (hς : 0 < P.ς)
    {h : ℝ} (hh : 0 < h) (hLeak : P.β < P.χ) (ha : 0 < P.a) :
    0 < nosNoiseSensitivity P h := by
  have hrate : 0 < nosLeakRate P := nosLeakRate_pos hLeak ha
  rw [nosNoiseSensitivity]
  positivity

private lemma fSat_add_leak_sq_le {α κ χ vRef : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ) (v : ℝ) :
    (fSat α κ v + χ * vRef) ^ 2 ≤ (α / κ + |χ * vRef|) ^ 2 := by
  have h0 : 0 ≤ fSat α κ v := fSat_nonneg hα hκ _
  have htop : fSat α κ v ≤ α / κ := by
    rcases eq_or_lt_of_le hα with hα0 | hαpos
    · simp [← hα0, fSat_apply]
    · exact (fSat_lt_div hαpos hκ _).le
  have habs : |fSat α κ v + χ * vRef| ≤ α / κ + |χ * vRef| := by
    have htri := abs_add_le (fSat α κ v) (χ * vRef)
    rw [abs_of_nonneg h0] at htri
    linarith
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma nosSlotEulerV_sq_le {N M : ℕ} {P : NOSParameters N} {h : ℝ}
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ) (hh0 : 0 < h)
    (X : NOSAugmentedState N M) (η : Fin N → ℝ) (i : Fin N) :
    (nosSlotEulerV P h X η i) ^ 2 ≤
      (1 + h * nosLeakRate P / 2) * ((1 + h * (P.β - P.χ)) * stateV X i - h * stateU X i) ^ 2 +
        (1 + 2 / (h * nosLeakRate P)) * h ^ 2 * 3 *
          ((P.α / P.κ + |P.χ * P.vRef|) ^ 2 +
            (P.g ^ 2 * ∑ j : Fin N, (P.W i j) ^ 2) *
              ∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2) +
        nosNoiseSensitivity P h * (η i) ^ 2 := by
  have hrate : 0 < nosLeakRate P := nosLeakRate_pos hLeak hAs.a_pos
  set ε₀ : ℝ := h * nosLeakRate P / 2
  have hε₀ : 0 < ε₀ := by positivity
  have h1ε₀ : 1 + 1 / ε₀ = 1 + 2 / (h * nosLeakRate P) := by dsimp [ε₀]; field_simp
  set v_lin : ℝ := (1 + h * (P.β - P.χ)) * stateV X i - h * stateU X i
  set a1 : ℝ := fSat P.α P.κ (stateV X i) + P.χ * P.vRef
  set a2 : ℝ := P.g * ∑ j : Fin N, P.W i j * nosDelayLineDelayed X.2.2 j
  set a3 : ℝ := η i / P.ς
  have hv1_eq : nosSlotEulerV P h X η i = v_lin + h * (a1 + a2 + a3) := by
    simp only [nosSlotEulerV_def, nosExcitabilityDrift_def, stateV_apply, stateU_apply,
      v_lin, a1, a2, a3]
    ring
  have ha1 : a1 ^ 2 ≤ (P.α / P.κ + |P.χ * P.vRef|) ^ 2 :=
    fSat_add_leak_sq_le hAs.α_nonneg hAs.κ_pos _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ P.W i j)
    (fun j ↦ nosDelayLineDelayed X.2.2 j)
  have ha2 : a2 ^ 2 ≤ (P.g ^ 2 * ∑ j : Fin N, (P.W i j) ^ 2) *
      ∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2 := by
    dsimp [a2]
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcs (sq_nonneg P.g)
  have ha3 : a3 ^ 2 = (η i) ^ 2 / P.ς ^ 2 := by dsimp [a3]; ring
  have h3 := three_add_sq_le a1 a2 a3
  have hsum3 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 ≤
      ((P.α / P.κ + |P.χ * P.vRef|) ^ 2 +
        (P.g ^ 2 * ∑ j : Fin N, (P.W i j) ^ 2) *
          ∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2) +
      (η i) ^ 2 / P.ς ^ 2 := by
    linarith
  have hrem_mul :=
    mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hsum3 (by norm_num)))
    (by positivity : 0 ≤ (1 + 1 / ε₀) * h ^ 2)
  have hy := young_sq_add_le hε₀ v_lin (h * (a1 + a2 + a3))
  have hid1 : (1 + 1 / ε₀) * (h * (a1 + a2 + a3)) ^ 2 =
      (1 + 1 / ε₀) * h ^ 2 * (a1 + a2 + a3) ^ 2 := by ring
  have hid2 : (1 + 1 / ε₀) * h ^ 2 * (3 * (((P.α / P.κ + |P.χ * P.vRef|) ^ 2 +
      (P.g ^ 2 * ∑ j : Fin N, (P.W i j) ^ 2) *
        ∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2) + (η i) ^ 2 / P.ς ^ 2)) =
      (1 + 2 / (h * nosLeakRate P)) * h ^ 2 * 3 *
        ((P.α / P.κ + |P.χ * P.vRef|) ^ 2 +
          (P.g ^ 2 * ∑ j : Fin N, (P.W i j) ^ 2) *
            ∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2) +
      nosNoiseSensitivity P h * (η i) ^ 2 := by
    rw [h1ε₀, nosNoiseSensitivity_def]
    ring
  rw [hv1_eq]
  linarith

private lemma nosSlotStep_coord_quad_le {N M : ℕ} {P : NOSParameters N} {h : ℝ}
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ)
    (hh : IsSmallSlotStepForDrift P h)
    (X : NOSAugmentedState N M) (η : Fin N → ℝ) (i : Fin N) :
    let X' := nosSlotStep P h μ rBar ε vTh η X
    let ε₀ := h * nosLeakRate P / 2
    let C_rem := (1 + 2 / (h * nosLeakRate P)) * h ^ 2 * 3
    let satBound := (P.α / P.κ + |P.χ * P.vRef|) ^ 2
    let inv_ab := 1 / (P.a * P.b)
    let γ_v := 1 - h * (P.χ - P.β) / 2
    let γ_u := 1 - h * P.a / 2
    (stateV X' i) ^ 2 + inv_ab * (stateU X' i) ^ 2 ≤
      γ_v * (stateV X i) ^ 2 + γ_u * (inv_ab * (stateU X i) ^ 2) +
        C_rem * (P.g ^ 2 * ∑ j : Fin N, (P.W i j) ^ 2) *
          (∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2) +
        nosNoiseSensitivity P h * (η i) ^ 2 +
        (P.c ^ 2 + C_rem * satBound + inv_ab * ((1 + 1 / ε₀) * P.d ^ 2)) := by
  intro X' ε₀ C_rem satBound inv_ab γ_v γ_u
  obtain ⟨hh0, hh1, hh2⟩ := hh
  have hrate : 0 < nosLeakRate P := nosLeakRate_pos hLeak hAs.a_pos
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hab_pos : 0 < inv_ab := by
    dsimp [inv_ab]; exact one_div_pos.mpr (mul_pos hAs.a_pos hAs.b_pos)
  set v1 := nosSlotEulerV P h X η
  set u1 := nosSlotEulerU P h X
  have hv_reset : (stateV X' i) ^ 2 ≤ (v1 i) ^ 2 + P.c ^ 2 := by
    change (nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε (v1 i) (u1 i)).1 ^ 2 ≤
      (v1 i) ^ 2 + P.c ^ 2
    rw [nosResetState_def]
    split_ifs
    · exact softResetV_sq_le (Real.exp_pos _).le hAs.softResetV_contraction_factor.le (v1 i)
    · exact le_add_of_nonneg_right (sq_nonneg P.c)
  have hu_reset : (stateU X' i) ^ 2 ≤ (1 + ε₀) * (u1 i) ^ 2 + (1 + 1 / ε₀) * P.d ^ 2 := by
    change (nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε (v1 i) (u1 i)).2 ^ 2 ≤
      (1 + ε₀) * (u1 i) ^ 2 + (1 + 1 / ε₀) * P.d ^ 2
    rw [nosResetState_def]
    split_ifs
    · exact young_sq_add_le hε₀ (u1 i) P.d
    · exact (le_mul_of_one_le_left (sq_nonneg _) (by linarith)).trans
        (le_add_of_nonneg_right (by positivity))
  have hv1_sq : (v1 i) ^ 2 ≤ (1 + ε₀) * ((1 + h * (P.β - P.χ)) * stateV X i - h * stateU X i) ^ 2 +
      C_rem * (satBound + (P.g ^ 2 * ∑ j : Fin N, (P.W i j) ^ 2) *
        ∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2) +
      nosNoiseSensitivity P h * (η i) ^ 2 :=
    nosSlotEulerV_sq_le hAs hLeak hh0 X η i
  have hε_v : ε₀ ≤ (h * (P.χ - P.β)) / 2 := by
    dsimp [ε₀, nosLeakRate]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hh0.le)
      (by norm_num)
  have hε_u : ε₀ ≤ (h * P.a) / 2 := by
    dsimp [ε₀, nosLeakRate]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hh0.le)
      (by norm_num)
  have hlin_scaled : (1 + ε₀) * (((1 + h * (P.β - P.χ)) * stateV X i - h * stateU X i) ^ 2 +
      inv_ab * (u1 i) ^ 2) ≤
      γ_v * (stateV X i) ^ 2 + γ_u * (inv_ab * (stateU X i) ^ 2) := by
    change (1 + ε₀) * (((1 + h * (P.β - P.χ)) * stateV X i - h * stateU X i) ^ 2 +
        (1 / (P.a * P.b)) * (stateU X i + h * (P.a * (P.b * stateV X i - stateU X i))) ^ 2) ≤
      (1 - h * (P.χ - P.β) / 2) * (stateV X i) ^ 2 +
        (1 - h * P.a / 2) * ((1 / (P.a * P.b)) * (stateU X i) ^ 2)
    exact scaled_linearEuler_le hAs.a_pos hAs.b_pos hLeak hh0 hh1 hh2 hε₀.le hε_v hε_u
  exact coord_quad_step_le hv_reset hu_reset hv1_sq hlin_scaled hab_pos.le

/-- Deterministic pointwise 1-step quadratic Lyapunov inequality for `nosSlotStep` under
`NOSArrivalAndDriftAssumptions`, stabilizing leak `P.β < P.χ`, and `IsSmallSlotStepForDrift P h`. -/
theorem nosLyapunovWeight_slotStep_le {N M : ℕ} {P : NOSParameters N} {h : ℝ}
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ)
    (hh : IsSmallSlotStepForDrift P h) :
    ∃ γ_V ∈ Set.Ico (0 : ℝ) 1, ∃ K_det ≥ 0,
      ∀ (X : NOSAugmentedState N M) (η : Fin N → ℝ),
        nosLyapunovWeight P (nosDelayLyapunovCoeff P M h) (nosSlotStep P h μ rBar ε vTh η X) ≤
          γ_V * nosLyapunovWeight P (nosDelayLyapunovCoeff P M h) X + K_det +
            nosNoiseSensitivity P h * ∑ i : Fin N, (η i) ^ 2 := by
  have hh0 : 0 < h := hh.1
  have hrate : 0 < nosLeakRate P := nosLeakRate_pos hLeak hAs.a_pos
  set cξ : ℝ := nosDelayLyapunovCoeff P M h
  set C_rem : ℝ := (1 + 2 / (h * nosLeakRate P)) * h ^ 2 * 3
  set C_ξ : ℝ := C_rem * P.g ^ 2 * (∑ i : Fin N, ∑ j : Fin N, (P.W i j) ^ 2)
  set C_η : ℝ := nosNoiseSensitivity P h
  set ε₀ : ℝ := (h * nosLeakRate P) / 2
  have hε₀ : 0 < ε₀ := by positivity
  set γ_v : ℝ := 1 - (h * (P.χ - P.β)) / 2
  set γ_u : ℝ := 1 - (h * P.a) / 2
  set γ_V : ℝ := max γ_v (max γ_u (1 / 2 : ℝ))
  have hγV_ge : 1 / 2 ≤ γ_V := (le_max_right _ _).trans (le_max_right _ _)
  have hγV_lt : γ_V < 1 := by
    have hhp : 0 < h * (P.χ - P.β) := mul_pos hh0 (sub_pos.mpr hLeak)
    have hha : 0 < h * P.a := mul_pos hh0 hAs.a_pos
    exact max_lt (by dsimp [γ_v]; linarith) (max_lt (by dsimp [γ_u]; linarith) (by norm_num))
  set satBound : ℝ := (P.α / P.κ + |P.χ * P.vRef|) ^ 2
  set inv_ab : ℝ := 1 / (P.a * P.b)
  set K_det : ℝ :=
    (1 - γ_V) + (N : ℝ) *
      (P.c ^ 2 + C_rem * satBound + inv_ab * ((1 + 1 / ε₀) * P.d ^ 2) + cξ)
  have hcξ_pos : 0 < cξ := nosDelayLyapunovCoeff_pos M hh0 hLeak hAs.a_pos
  have hab_pos : 0 < inv_ab := by
    dsimp [inv_ab]; exact one_div_pos.mpr (mul_pos hAs.a_pos hAs.b_pos)
  have hK_det_nn : 0 ≤ K_det := by
    have h1γ : 0 ≤ 1 - γ_V := sub_nonneg.mpr hγV_lt.le
    have hCrem_nn : 0 ≤ C_rem := by dsimp [C_rem]; positivity
    have hsat_nn : 0 ≤ satBound := sq_nonneg _
    have hpd_nn : 0 ≤ inv_ab * ((1 + 1 / ε₀) * P.d ^ 2) := by positivity
    positivity
  refine ⟨γ_V, ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hγV_ge, hγV_lt⟩, K_det, hK_det_nn, ?_⟩
  intro X η
  set sCurr := fun i ↦ spikeIndicator vTh (μ i) (nosSlotEulerV P h X η i) (rBar i) ε
  set X' := nosSlotStep P h μ rBar ε vTh η X
  have hsum_coord :
      (∑ i : Fin N, (stateV X' i) ^ 2) + inv_ab * (∑ i : Fin N, (stateU X' i) ^ 2) ≤
        γ_v * (∑ i : Fin N, (stateV X i) ^ 2) +
          γ_u * (inv_ab * (∑ i : Fin N, (stateU X i) ^ 2)) +
          C_ξ * (∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2) +
          C_η * (∑ i : Fin N, (η i) ^ 2) +
          (N : ℝ) * (P.c ^ 2 + C_rem * satBound + inv_ab * ((1 + 1 / ε₀) * P.d ^ 2)) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      nosSlotStep_coord_quad_le μ rBar ε vTh hAs hLeak hh X η i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hCξ_eq : (1 + 2 / (h * nosLeakRate P)) * h ^ 2 * 3 *
        (P.g ^ 2 * ∑ i : Fin N, ∑ j : Fin N, P.W i j ^ 2) = C_ξ := by
      dsimp [C_ξ, C_rem]; ring
    have hN_eq : (N : ℝ) * P.c ^ 2 + (1 + 2 / (h * nosLeakRate P)) * h ^ 2 * 3 *
        ((N : ℝ) * (P.α / P.κ + |P.χ * P.vRef|) ^ 2) +
        1 / (P.a * P.b) * ((1 + 1 / (h * nosLeakRate P / 2)) * ((N : ℝ) * P.d ^ 2)) =
        (N : ℝ) * (P.c ^ 2 + (1 + 2 / (h * nosLeakRate P)) * h ^ 2 * 3 *
          (P.α / P.κ + |P.χ * P.vRef|) ^ 2 +
          1 / (P.a * P.b) * ((1 + 1 / (h * nosLeakRate P / 2)) * P.d ^ 2)) := by ring
    rw [hCξ_eq, hN_eq] at hsum
    dsimp [C_η, C_rem, satBound, inv_ab, ε₀, γ_v, γ_u] at hsum ⊢
    linarith
  have hs_sq_sum : ∑ i : Fin N, (sCurr i) ^ 2 ≤ (N : ℝ) := by
    calc ∑ i : Fin N, (sCurr i) ^ 2
        ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have h0 := spikeIndicator_nonneg vTh (μ i) (nosSlotEulerV P h X η i) (rBar i) ε
          have h1 := spikeIndicator_le_one vTh (μ i) (nosSlotEulerV P h X η i) (rBar i) ε
          nlinarith
      _ = (N : ℝ) := by simp
  have hdel_le : cξ * nosDelayLineEnergy (stateDelayLine X') ≤
      cξ * (N : ℝ) + (1 / 2 : ℝ) * (cξ * nosDelayLineEnergy (stateDelayLine X)) -
        cξ * (1 / 2 : ℝ) ^ M * ∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2 := by
    have hpush := mul_le_mul_of_nonneg_left (delayLineEnergy_push_le sCurr (stateDelayLine X))
      hcξ_pos.le
    have h1 := mul_le_mul_of_nonneg_left hs_sq_sum hcξ_pos.le
    have heq_push : nosDelayLineEnergy (stateDelayLine X') =
        nosDelayLineEnergy (nosDelayLinePush sCurr (stateDelayLine X)) := rfl
    have heq_del : nosDelayLineDelayed (stateDelayLine X) = nosDelayLineDelayed X.2.2 := rfl
    rw [heq_push]; rw [heq_del] at hpush; linarith
  have hcancel_ξ : C_ξ * (∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2) -
      cξ * (1 / 2 : ℝ) ^ M * ∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2 ≤ 0 := by
    have hpow : (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
    have heq : cξ * (1 / 2 : ℝ) ^ M = C_ξ + 1 := by
      calc cξ * (1 / 2 : ℝ) ^ M
          = ((2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M) * (C_ξ + 1) := by
              dsimp [cξ, nosDelayLyapunovCoeff, C_ξ, C_rem]; ring
        _ = C_ξ + 1 := by rw [hpow, one_mul]
    have hnn : 0 ≤ ∑ j : Fin N, (nosDelayLineDelayed X.2.2 j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    rw [heq]; linarith
  have hv_γV := mul_le_mul_of_nonneg_right (le_max_left γ_v (max γ_u (1 / 2 : ℝ)))
    (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (stateV X i))
  have hu_γV := mul_le_mul_of_nonneg_right
    ((le_max_left γ_u (1 / 2 : ℝ)).trans (le_max_right γ_v _))
    (mul_nonneg hab_pos.le
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (stateU X i)))
  have hξ_γV := mul_le_mul_of_nonneg_right hγV_ge
    (mul_nonneg hcξ_pos.le (nosDelayLineEnergy_nonneg (stateDelayLine X)))
  rw [nosLyapunovWeight_def, nosLyapunovWeight_def]
  have hK_eq : (N : ℝ) * (P.c ^ 2 + C_rem * satBound + inv_ab * ((1 + 1 / ε₀) * P.d ^ 2)) +
      cξ * (N : ℝ) + (1 - γ_V) = K_det := by dsimp [K_det]; ring
  change 1 + ∑ i, stateV X' i ^ 2 + inv_ab * ∑ i, stateU X' i ^ 2 +
      cξ * nosDelayLineEnergy (stateDelayLine X') ≤
    γ_V * (1 + ∑ i, stateV X i ^ 2 + inv_ab * ∑ i, stateU X i ^ 2 +
      cξ * nosDelayLineEnergy (stateDelayLine X)) + K_det + C_η * ∑ i, η i ^ 2
  linarith

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) π) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) π ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂π) = ∑ i ∈ s, ∫ ω, f i ω ∂π := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) π := hf a (Finset.mem_insert_self a s)
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum_eq]
    exact ⟨hfa.add hint_s, by rw [integral_add hfa hint_s, heq_s, Finset.sum_insert ha]⟩

/-- One-step quadratic Foster–Lyapunov geometric drift for `nosSlotKernel` whenever
`P.β < P.χ`, `IsSmallSlotStepForDrift P h`, and `arrLaw` has finite second moments. -/
theorem nosSlotKernel_foster_lyapunov_drift {N M : ℕ} {P : NOSParameters N} {h : ℝ}
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ) (arrLaw : Measure (Fin N → ℝ))
    [IsProbabilityMeasure arrLaw]
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ)
    (hh : IsSmallSlotStepForDrift P h)
    (hMom2 : ∀ i : Fin N, Integrable (fun η : Fin N → ℝ ↦ (η i) ^ 2) arrLaw) :
    ∃ γ_V ∈ Set.Ico (0 : ℝ) 1, ∃ K_V ≥ 0,
      ∀ X : NOSAugmentedState N M,
        Integrable (nosLyapunovWeight P (nosDelayLyapunovCoeff P M h))
          (nosSlotKernel P h μ rBar ε vTh arrLaw X) ∧
        ∫ Y, nosLyapunovWeight P (nosDelayLyapunovCoeff P M h) Y
          ∂(nosSlotKernel P h μ rBar ε vTh arrLaw X) ≤
          γ_V * nosLyapunovWeight P (nosDelayLyapunovCoeff P M h) X + K_V := by
  set cξ : ℝ := nosDelayLyapunovCoeff P M h
  have hcξ_pos : 0 < cξ := nosDelayLyapunovCoeff_pos M hh.1 hLeak hAs.a_pos
  obtain ⟨γ_V, hγV, K_det, hK_det, hpt⟩ :=
    nosLyapunovWeight_slotStep_le (M := M) μ rBar ε vTh hAs hLeak hh
  set C_η : ℝ := nosNoiseSensitivity P h
  have hC_η_nn : 0 ≤ C_η := (nosNoiseSensitivity_pos hAs.ς_pos hh.1 hLeak hAs.a_pos).le
  obtain ⟨hsum_int, hsum_eq⟩ :=
    integrable_and_integral_finset_sum (π := arrLaw) Finset.univ
      (f := fun i (η : Fin N → ℝ) ↦ (η i) ^ 2) (fun i _ ↦ hMom2 i)
  set K_V : ℝ := K_det + C_η * ∑ i : Fin N, ∫ η, (η i) ^ 2 ∂arrLaw
  have hK_V_nn : 0 ≤ K_V := by
    have hsum_nn : 0 ≤ ∑ i : Fin N, ∫ η, (η i) ^ 2 ∂arrLaw :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun η ↦ sq_nonneg _
    positivity
  refine ⟨γ_V, hγV, K_V, hK_V_nn, fun X ↦ ?_⟩
  have hV_meas : Measurable (nosLyapunovWeight (M := M) P cξ) :=
    measurable_nosLyapunovWeight P cξ
  have hstep_meas := measurable_nosSlotStep_apply P h μ rBar ε vTh X
  have hdom_int : Integrable (fun η : Fin N → ℝ ↦
      γ_V * nosLyapunovWeight P cξ X + K_det + C_η * ∑ i : Fin N, (η i) ^ 2) arrLaw :=
    (integrable_const _).add (hsum_int.const_mul C_η)
  have hcomp_int : Integrable (fun η : Fin N → ℝ ↦
      nosLyapunovWeight P cξ (nosSlotStep P h μ rBar ε vTh η X)) arrLaw := by
    refine hdom_int.mono' (hV_meas.comp hstep_meas).aestronglyMeasurable
      (ae_of_all _ fun η ↦ ?_)
    have hnn := nosLyapunovWeight_nonneg hAs.a_pos hAs.b_pos hcξ_pos.le
      (nosSlotStep P h μ rBar ε vTh η X)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hpt X η
  rw [nosSlotKernel_apply P h μ rBar ε vTh arrLaw X]
  refine ⟨(integrable_map_measure hV_meas.aestronglyMeasurable
    hstep_meas.aemeasurable).mpr hcomp_int, ?_⟩
  rw [integral_map hstep_meas.aemeasurable hV_meas.aestronglyMeasurable]
  have hint_le := integral_mono hcomp_int hdom_int (hpt X)
  rw [integral_add (integrable_const _) (hsum_int.const_mul C_η),
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, hsum_eq] at hint_le
  have heq : γ_V * nosLyapunovWeight P cξ X + K_det + C_η * ∑ i : Fin N, ∫ η, (η i) ^ 2 ∂arrLaw =
      γ_V * nosLyapunovWeight P cξ X + K_V := by dsimp [K_V]; ring
  linarith

end Papers.arxiv_2510_11291
