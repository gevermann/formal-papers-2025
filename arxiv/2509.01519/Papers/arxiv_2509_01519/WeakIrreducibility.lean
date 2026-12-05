module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01519.LevyDecomposition
public import Papers.arxiv_2509_01519.PathwiseSolutions
public import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# First Large-Jump Time and Weak Irreducibility of Pure-Jump SDDEs

This module formalizes the first large-jump time $\tau^1_\epsilon$, Assumption 2.1, and
Theorem 2.1 of Hao Yang and Jian Wang, *Weak irreducibility of stochastic delay differential
equation driven by pure jump noise* (`arXiv:2509.01519`, Sections 1 and 2).

## Main declarations

* `firstLargeJumpTime`: first large-jump time $\tau^1_\epsilon$, its exponential tail law,
  zero-intensity degeneracy characterization, independence from `smallJumpSigma`, and pathwise
  agreement $L(t) = L^\epsilon(t)$ on $[0, \tau^1_\epsilon)$.
* `resolvent`, `IsWeaklyIrreducibleTo`: resolvent operator $R_\lambda(\xi, U)$ and weak
  irreducibility (accessibility) to $\xi_0 \in D_r$ (Section 1).
* `AssumptionA`, `weakIrreducibility_to_zero`: Assumption 2.1 (`(A0)`, `(A1-1)`, `(A1-2)`) and
  Theorem 2.1 establishing weak irreducibility to $0 \in D_r$ without condition `(A1-3)`.

## Source correspondence

* `8-31.tex`, Section 1: resolvent $R_\lambda(\xi, U)$ and
  weak irreducibility.
* `8-31.tex`, Section 2: first large-jump time $\tau^1_\epsilon$
  in `(2.4)`, Assumption 2.1 (`Assumption \ref{A}`), and Theorem 2.1 (`Theorem \ref{thm1}`).

## Formalization notes

* Equation `(2.4)` asserts $\mathbb{P}(0 < \tau^1_{\tilde{\epsilon}} < \infty) = 1$, which fails
  when $\nu(\{z : \|z\| > \tilde{\epsilon}\}) = 0$, as formalized in
  `measureReal_firstLargeJumpTime_pos_lt_top_iff` and
  `measureReal_firstLargeJumpTime_pos_lt_top_eq_zero_of_measure_zero`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_01519

/-! ### First large-jump time $\tau^1_\epsilon$, independence, and Eq. (2.4) characterization -/

section FirstLargeJump

variable {Ω : Type*} {n : ℕ}

/-- First large-jump time
$\tau^1_\epsilon = \inf \{t \ge 0 : \int_0^t \int_{\|z\| > \epsilon} N(dz, ds) \ge 1\}$
(Equation `(2.4)` in `arXiv:2509.01519`). -/
noncomputable def firstLargeJumpTime (N : Ω → Measure (Euc n × ℝ≥0)) (ε : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd).occurrenceTime 0

private lemma measurable_largeJumpTimes [MeasurableSpace Ω]
    {N : Ω → Measure (Euc n × ℝ≥0)} (hN : Measurable N) (ε : ℝ) :
    Measurable fun ω ↦ ((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd := by
  have hS : MeasurableSet ({z : Euc n | ε < ‖z‖} ×ˢ (Set.univ : Set ℝ≥0)) :=
    (measurableSet_lt measurable_const continuous_norm.measurable).prod .univ
  refine (Measure.measurable_map _ measurable_snd).comp
    ((Measure.measurable_measure.mpr fun A hA ↦ ?_).comp hN)
  change Measurable fun b : Measure (Euc n × ℝ≥0) ↦
    (b.restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)) A
  simp_rw [Measure.restrict_apply hA]
  exact Measure.measurable_coe (hA.inter hS)

/-- Measurability of $\tau^1_\epsilon$ when $N$ is measurable. -/
theorem measurable_firstLargeJumpTime [MeasurableSpace Ω]
    {N : Ω → Measure (Euc n × ℝ≥0)} (hN : Measurable N) (ε : ℝ) :
    Measurable (firstLargeJumpTime N ε) :=
  (Measure.measurable_occurrenceTime 0).comp (measurable_largeJumpTimes hN ε)

/-- The first large-jump time $\tau^1_\epsilon$ is independent of the small-jump $\sigma$-algebra
`smallJumpSigma N ε` (`0 < ε`). -/
theorem indep_smallJumpSigma_firstLargeJumpTime [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)}
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {ε : ℝ} (_hε : 0 < ε) :
    Indep (smallJumpSigma N ε)
      (MeasurableSpace.comap (firstLargeJumpTime N ε) inferInstance) P := by
  let U₁ : Set (Euc n × ℝ≥0) := {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} ×ˢ Set.univ
  let U₂ : Set (Euc n × ℝ≥0) := {z : Euc n | ε < ‖z‖} ×ˢ Set.univ
  have hU₁ : MeasurableSet U₁ :=
    ((measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)).prod .univ
  have hU₂ : MeasurableSet U₂ :=
    (measurableSet_lt measurable_const continuous_norm.measurable).prod .univ
  have hdisj : Disjoint U₁ U₂ :=
    Set.disjoint_prod.mpr (.inl (disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1.2))
  have hind := (IndepFun_iff_Indep _ _ _).mp (hprm.indepFun_restrict hU₁ hU₂ hdisj)
  have hm_tau : Measurable[MeasurableSpace.comap (fun ω ↦ (N ω).restrict U₂) inferInstance]
      (firstLargeJumpTime N ε) :=
    ((Measure.measurable_occurrenceTime 0).comp (Measure.measurable_map _ measurable_snd)).comp
      (measurable_iff_comap_le.mpr le_rfl)
  exact indep_of_indep_of_le_right hind (Measurable.comap_le hm_tau)

/-- Any `smallJumpSigma N ε`-measurable random variable (such as $L^\epsilon_t$ or
$X^{\epsilon,\xi}_t$) is independent of $\tau^1_\epsilon$. -/
theorem indepFun_of_measurable_smallJumpSigma [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)}
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {ε : ℝ} (hε : 0 < ε)
    {β : Type*} [MeasurableSpace β] {Y : Ω → β} (hY : Measurable[smallJumpSigma N ε] Y) :
    IndepFun Y (firstLargeJumpTime N ε) P :=
  (IndepFun_iff_Indep Y (firstLargeJumpTime N ε) P).mpr
    (indep_of_indep_of_le_left (indep_smallJumpSigma_firstLargeJumpTime hprm hε)
      (Measurable.comap_le hY))

private lemma isPoissonRandomMeasure_largeJumpTimes [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {ε : ℝ} (hε : 0 < ε) :
    IsPoissonRandomMeasure P
      (fun ω ↦ ((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd)
      ((ν {z : Euc n | ε < ‖z‖}) • nnvolume) := by
  have := hν.sigmaFinite
  let S : Set (Euc n) := {z | ε < ‖z‖}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  have hUm : MeasurableSet (S ×ˢ (Set.univ : Set ℝ≥0)) := hSm.prod .univ
  have : IsFiniteMeasure (ν.restrict S) :=
    isFiniteMeasure_restrict.mpr (hν.measure_norm_gt_lt_top hε).ne
  have hmap := (hprm.restrict hUm).map measurable_snd
  have hint_eq : ((ν.prod nnvolume).restrict (S ×ˢ Set.univ)).map Prod.snd = (ν S) • nnvolume := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.map_snd_prod,
      Measure.restrict_apply_univ]
  rwa [hint_eq] at hmap

private lemma isPoissonRandomMeasure_largeJumpTimes_nnreal [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {ε : ℝ} (hε : 0 < ε) :
    IsPoissonRandomMeasure P
      (fun ω ↦ ((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd)
      (((ν {z : Euc n | ε < ‖z‖}).toNNReal : ℝ≥0∞) • nnvolume) := by
  have hr_coe : (((ν {z : Euc n | ε < ‖z‖}).toNNReal : ℝ≥0) : ℝ≥0∞) = ν {z : Euc n | ε < ‖z‖} :=
    ENNReal.coe_toNNReal (hν.measure_norm_gt_lt_top hε).ne
  rw [hr_coe]
  exact isPoissonRandomMeasure_largeJumpTimes hν hprm hε

/-- Exponential tail probability of the first large-jump time (Equation `(2.4)`, first
identity): $\mathbb{P}(\tau^1_\epsilon > s) = \exp(-\nu(\{z : \|z\| > \epsilon\}) \, s)$ for
every $s \ge 0$. -/
theorem measureReal_firstLargeJumpTime_gt [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {ε : ℝ} (hε : 0 < ε) (s : ℝ≥0) :
    P.real {ω | (s : ℝ≥0∞) < firstLargeJumpTime N ε ω} =
      Real.exp (-(ν.real {z : Euc n | ε < ‖z‖} * (s : ℝ))) := by
  have := hprm.isProbabilityMeasure
  let r : ℝ≥0 := (ν {z : Euc n | ε < ‖z‖}).toNNReal
  have hle :=
    (isPoissonRandomMeasure_largeJumpTimes_nnreal hν hprm hε).measureReal_occurrenceTime_le 0 s
  dsimp only [firstLargeJumpTime] at *
  have hgam : regularizedGamma (↑(0 : ℕ) + 1) ((r : ℝ) * (s : ℝ)) =
      1 - Real.exp (-((r : ℝ) * (s : ℝ))) := by
    rw [Nat.cast_zero, zero_add, regularizedGamma_one (by positivity)]
  have hm_le : MeasurableSet
      {ω | (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd).occurrenceTime 0 ≤
        (s : ℝ≥0∞)} :=
    measurableSet_le (measurable_firstLargeJumpTime hprm.measurable ε) measurable_const
  have hcompl :
      {ω | (s : ℝ≥0∞) <
        (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd).occurrenceTime 0} =
      {ω | (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd).occurrenceTime 0 ≤
        (s : ℝ≥0∞)}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl, measureReal_def, prob_compl_eq_one_sub hm_le,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    ← measureReal_def, hle, hgam]
  have hr_real : (r : ℝ) = ν.real {z : Euc n | ε < ‖z‖} := rfl
  rw [hr_real]; ring

/-- For every $s \ge 0$ and $\epsilon > 0$, $\mathbb{P}(\tau^1_\epsilon > s) > 0$. -/
theorem measureReal_firstLargeJumpTime_gt_pos [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {ε : ℝ} (hε : 0 < ε) (s : ℝ≥0) :
    0 < P.real {ω | (s : ℝ≥0∞) < firstLargeJumpTime N ε ω} := by
  rw [measureReal_firstLargeJumpTime_gt hν hprm hε s]
  exact Real.exp_pos _

/-- Sharp characterization of the second identity in Equation `(2.4)`:
$\mathbb{P}(0 < \tau^1_\epsilon < \infty) = 1$ holds if and only if
$\nu(\{z : \|z\| > \epsilon\}) > 0$. -/
theorem measureReal_firstLargeJumpTime_pos_lt_top_iff [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | 0 < firstLargeJumpTime N ε ω ∧ firstLargeJumpTime N ε ω < ⊤} = 1 ↔
      0 < ν {z : Euc n | ε < ‖z‖} := by
  have := hprm.isProbabilityMeasure
  let r : ℝ≥0 := (ν {z : Euc n | ε < ‖z‖}).toNNReal
  have hr_coe : (r : ℝ≥0∞) = ν {z : Euc n | ε < ‖z‖} :=
    ENNReal.coe_toNNReal (hν.measure_norm_gt_lt_top hε).ne
  have hprm' := isPoissonRandomMeasure_largeJumpTimes_nnreal hν hprm hε
  constructor
  · intro h1; by_contra hle0
    have h0 : ν {z : Euc n | ε < ‖z‖} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
    have hr0 : (ν {z : Euc n | ε < ‖z‖}).toNNReal = 0 := by ext; simp [h0]
    rw [hr0, ENNReal.coe_zero, zero_smul] at hprm'
    have hN0 : ∀ᵐ ω ∂P,
        (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd) = 0 := by
      have hl := hprm'.hasLaw MeasurableSet.univ (by simp)
      have hae0 : ∀ᵐ ω ∂P,
          (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd) Set.univ = 0 := by
        have hm_univ : Measurable fun ω ↦
            (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd) Set.univ :=
          (Measure.measurable_coe MeasurableSet.univ).comp
            (measurable_largeJumpTimes hprm.measurable ε)
        have hset_eq :
            {a | ¬(((N a).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd)
              Set.univ = 0} =
            (fun ω ↦ (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd)
              Set.univ) ⁻¹' ({(0 : ℝ≥0∞)}ᶜ) := rfl
        rw [ae_iff, hset_eq,
          ← Measure.map_apply hm_univ (measurableSet_singleton (0 : ℝ≥0∞)).compl, hl.map_eq]
        simp [poissonMeasure_zero]
      exact hae0.mono fun ω hω ↦ Measure.measure_univ_eq_zero.mp hω
    have hnull : P.real {ω | 0 < firstLargeJumpTime N ε ω ∧ firstLargeJumpTime N ε ω < ⊤} = 0 := by
      have hae_top : ∀ᵐ ω ∂P, firstLargeJumpTime N ε ω = ⊤ :=
        hN0.mono fun ω hω ↦ by simp [firstLargeJumpTime, hω]
      have hsub : {ω | 0 < firstLargeJumpTime N ε ω ∧ firstLargeJumpTime N ε ω < ⊤} ⊆
          {ω | firstLargeJumpTime N ε ω ≠ ⊤} := fun _ h ↦ h.2.ne
      have hm0 : P {ω | firstLargeJumpTime N ε ω ≠ ⊤} = 0 := ae_iff.mp hae_top
      simp [measureReal_def, measure_mono_null hsub hm0]
    linarith
  · intro hpos
    have hr_pos : 0 < r := by
      rw [← ENNReal.coe_pos, hr_coe]; exact hpos
    have hae := hprm'.ae_forall_occurrenceTime_pos_lt_top hr_pos
    have hae0 : ∀ᵐ ω ∂P, 0 < firstLargeJumpTime N ε ω ∧ firstLargeJumpTime N ε ω < ⊤ :=
      hae.mono fun ω hω ↦ hω 0
    have hm1 : P {ω | 0 < firstLargeJumpTime N ε ω ∧ firstLargeJumpTime N ε ω < ⊤} = 1 := by
      have hm_set :
          MeasurableSet {ω | 0 < firstLargeJumpTime N ε ω ∧ firstLargeJumpTime N ε ω < ⊤} :=
        (measurableSet_lt measurable_const (measurable_firstLargeJumpTime hprm.measurable ε)).inter
          (measurableSet_lt (measurable_firstLargeJumpTime hprm.measurable ε) measurable_const)
      rw [← prob_compl_eq_zero_iff hm_set]
      exact ae_iff.mp hae0
    simp [measureReal_def, hm1]

/-- Counterexample lemma for the second identity in Equation `(2.4)` of `arXiv:2509.01519`:
whenever $\nu(\{z : \|z\| > \epsilon\}) = 0$, $\tau^1_\epsilon = \infty$ almost surely, so
$\mathbb{P}(0 < \tau^1_\epsilon < \infty) = 0 \ne 1$. -/
theorem measureReal_firstLargeJumpTime_pos_lt_top_eq_zero_of_measure_zero [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {ε : ℝ} (hε : 0 < ε)
    (h0 : ν {z : Euc n | ε < ‖z‖} = 0) :
    P.real {ω | 0 < firstLargeJumpTime N ε ω ∧ firstLargeJumpTime N ε ω < ⊤} = 0 := by
  have := hprm.isProbabilityMeasure
  have hr0 : (ν {z : Euc n | ε < ‖z‖}).toNNReal = 0 := by ext; simp [h0]
  have hprm' := isPoissonRandomMeasure_largeJumpTimes_nnreal hν hprm hε
  rw [hr0, ENNReal.coe_zero, zero_smul] at hprm'
  have hl := hprm'.hasLaw MeasurableSet.univ (by simp)
  have hm_univ : Measurable fun ω ↦
      (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd) Set.univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_largeJumpTimes hprm.measurable ε)
  have hae0 : ∀ᵐ ω ∂P,
      (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd) = 0 := by
    have h1 : ∀ᵐ ω ∂P,
        (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd) Set.univ = 0 := by
      have hset_eq :
          {a | ¬(((N a).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd) Set.univ = 0} =
          (fun ω ↦ (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd) Set.univ) ⁻¹'
            ({(0 : ℝ≥0∞)}ᶜ) := rfl
      rw [ae_iff, hset_eq, ← Measure.map_apply hm_univ (measurableSet_singleton (0 : ℝ≥0∞)).compl,
        hl.map_eq]
      simp [poissonMeasure_zero]
    exact h1.mono fun ω hω ↦ Measure.measure_univ_eq_zero.mp hω
  have hsub : {ω | 0 < firstLargeJumpTime N ε ω ∧ firstLargeJumpTime N ε ω < ⊤} ⊆
      {ω | firstLargeJumpTime N ε ω ≠ ⊤} := fun _ h ↦ h.2.ne
  have hm0 : P {ω | firstLargeJumpTime N ε ω ≠ ⊤} = 0 :=
    ae_iff.mp (hae0.mono fun ω hω ↦ by simp [firstLargeJumpTime, hω])
  simp [measureReal_def, measure_mono_null hsub hm0]

/-- Under symmetry `(A0)` of `ν`, on $[0, \tau^1_\epsilon)$ there are no jumps of size $> \epsilon$,
so $L(t) = L^\epsilon(t)$ for all $t < \tau^1_\epsilon$ almost surely. -/
theorem levyProcess_ae_eq_smallJumpLevy_before_firstLargeJumpTime [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hsym : IsSymmetricMeasure ν) (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < firstLargeJumpTime N ε ω →
      levyProcess N ν t ω = smallJumpLevy N ν ε t ω := by
  have := hprm.isProbabilityMeasure
  have hprm' := isPoissonRandomMeasure_largeJumpTimes_nnreal hν hprm hε
  have hae_nat : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ q → ∃ k : ℕ,
      (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd)
        (Set.Iic (Real.toNNReal q)) = k := by
    rw [ae_all_iff]; intro q
    by_cases hq : 0 ≤ q
    · have hl := hprm'.hasLaw (A := Set.Iic (Real.toNNReal q)) measurableSet_Iic
        (by simp only [smul_apply, smul_eq_mul, nnvolume_Iic]; finiteness)
      have hm_q : Measurable fun ω ↦
          (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd)
            (Set.Iic (Real.toNNReal q)) :=
        (Measure.measurable_coe measurableSet_Iic).comp
          (measurable_largeJumpTimes hprm.measurable ε)
      have hmem : ∀ᵐ ω ∂P,
          (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd)
            (Set.Iic (Real.toNNReal q)) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
        have hset_eq : {a | (((N a).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd)
            (Set.Iic (Real.toNNReal q)) ∉ Set.range (Nat.cast : ℕ → ℝ≥0∞)} =
            (fun ω ↦ (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd)
              (Set.Iic (Real.toNNReal q))) ⁻¹' (Set.range (Nat.cast : ℕ → ℝ≥0∞))ᶜ := rfl
        rw [ae_iff, hset_eq,
          ← Measure.map_apply hm_q (Set.countable_range _).measurableSet.compl, hl.map_eq,
          Measure.map_apply Measurable.of_discrete (Set.countable_range _).measurableSet.compl]
        have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' (Set.range (Nat.cast : ℕ → ℝ≥0∞))ᶜ = ∅ := by
          ext k; simp
        rw [hpre]; simp
      exact hmem.mono fun ω ⟨k, hk⟩ _ ↦ ⟨k, hk.symm⟩
    · exact ae_of_all _ fun _ h ↦ absurd h hq
  filter_upwards [levyProcess_ae_eq_split hν hsym hprm hε, hae_nat] with ω hsplit hnat t ht
  rw [hsplit t]
  let μ := ((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd
  have hex_q : ∃ q : ℚ, (t : ℝ) < q ∧
      ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < firstLargeJumpTime N ε ω := by
    cases htau : firstLargeJumpTime N ε ω with
    | top =>
      obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_one (t : ℝ))
      exact ⟨q, hq1, ENNReal.coe_lt_top⟩
    | coe u =>
      have htu : (t : ℝ) < (u : ℝ) := by
        rw [htau] at ht; exact NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp ht)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn htu
      have hq0 : (0 : ℝ) ≤ q := le_trans t.2 hq1.le
      refine ⟨q, hq1, ENNReal.coe_lt_coe.mpr ?_⟩
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq2
  obtain ⟨q, hq1, hq_tau⟩ := hex_q
  have hq0 : (0 : ℝ) ≤ q := le_trans t.2 hq1.le
  have hq0_rat : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp hq0
  let tq : ℝ≥0 := Real.toNNReal q
  have ht_le_tq : t ≤ tq := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le
  obtain ⟨k_q, hk_q⟩ := hnat q hq0_rat
  obtain ⟨k_q1, hk_q1⟩ := hnat (q + 1) (by linarith)
  have htq_lt : tq < Real.toNNReal ((q + 1 : ℚ) : ℝ) := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0,
      Real.coe_toNNReal _ (by exact_mod_cast (by linarith : (0 : ℚ) ≤ q + 1))]
    exact_mod_cast lt_add_one q
  have hfin : μ (Set.Iic (Real.toNNReal ((q + 1 : ℚ) : ℝ))) ≠ ∞ := by
    change (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd)
      (Set.Iic (Real.toNNReal ((q + 1 : ℚ) : ℝ))) ≠ ∞
    rw [hk_q1]; exact ENNReal.natCast_ne_top k_q1
  have hnot_le : ¬ μ.occurrenceTime 0 ≤ tq := not_le.mpr hq_tau
  rw [μ.occurrenceTime_le_iff_of_measure_Iic_ne_top 0 tq
    ⟨Real.toNNReal ((q + 1 : ℚ) : ℝ), htq_lt, hfin⟩] at hnot_le
  have hk0 : k_q = 0 := by
    by_contra hne
    have h1 : (↑(0 : ℕ) : ℝ≥0∞) + 1 ≤ k_q := by
      rw [Nat.cast_zero, zero_add]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    exact hnot_le (hk_q ▸ h1)
  have hμ0 : μ (Set.Iic t) = 0 := by
    have hμtq : μ (Set.Iic tq) = 0 := by
      change (((N ω).restrict ({z : Euc n | ε < ‖z‖} ×ˢ Set.univ)).map Prod.snd)
        (Set.Iic (Real.toNNReal q)) = 0
      rw [hk_q, hk0, Nat.cast_zero]
    exact nonpos_iff_eq_zero.mp ((measure_mono (Set.Iic_subset_Iic.mpr ht_le_tq)).trans hμtq.le)
  have hN0 : (N ω) ({z : Euc n | ε < ‖z‖} ×ˢ Set.Iic t) = 0 := by
    have hmap_eq : μ (Set.Iic t) = (N ω) ({z : Euc n | ε < ‖z‖} ×ˢ Set.Iic t) := by
      rw [Measure.map_apply measurable_snd measurableSet_Iic,
        Measure.restrict_apply (measurable_snd measurableSet_Iic)]
      congr 1; ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_prod, Set.mem_univ,
        and_true]
      exact and_comm
    rwa [hmap_eq] at hμ0
  rw [finJumpSum_eq_zero_of_measure_eq_zero hN0 le_rfl, add_zero]

end FirstLargeJump

/-! ### Resolvent, weak irreducibility, Assumption 2.1, and Theorem 2.1 -/

section WeakIrreducibility

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {r : ℝ}

private lemma integrable_exp_neg_mul {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun t : ℝ≥0 ↦ Real.exp (-lam * (t : ℝ))) nnvolume := by
  have hmap := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).integrable
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici, ← map_coe_nnvolume] at hmap
  exact (integrable_map_measure
    (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-lam * x)).aestronglyMeasurable
    measurable_subtype_coe.aemeasurable).mp hmap

private lemma lintegral_exp_mul_prob_lt_top {P : Measure Ω} [IsFiniteMeasure P]
    (X : ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r)
    {lam : ℝ} (hlam : 0 < lam) (ξ : ExpCadlagPath n r)
    (U : Set (ExpCadlagPath n r)) :
    (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-lam * (t : ℝ))) * P {ω | X ξ t ω ∈ U}
      ∂nnvolume) < ⊤ := by
  have hexp := (integrable_exp_neg_mul hlam).2
  have hle : ∀ t : ℝ≥0,
      ENNReal.ofReal (Real.exp (-lam * (t : ℝ))) * P {ω | X ξ t ω ∈ U} ≤
        P Set.univ * ‖Real.exp (-lam * (t : ℝ))‖ₑ := fun t ↦ by
    rw [mul_comm, Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    exact mul_le_mul (measure_mono (Set.subset_univ _)) le_rfl zero_le zero_le
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ (measure_ne_top P Set.univ)]
  exact ENNReal.mul_lt_top (measure_lt_top P Set.univ) hexp

/-- Resolvent operator $R_\lambda(\xi, U) = \lambda \int_0^\infty e^{-\lambda t}
\mathbb{P}(X^\xi(t) \in U) \, dt$ on the phase space $D_r$ (`ExpCadlagPath n r`)
(Section 1, display on p. 2), defined via the Lebesgue integral of outer probabilities so that
$R_\lambda(\xi, U)$ is monotone on all subsets $U \subseteq D_r$ and agrees with the Bochner
integral on all cylindrically measurable sets $U$. -/
noncomputable def resolvent (P : Measure Ω)
    (X : ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r)
    (lam : ℝ) (ξ : ExpCadlagPath n r) (U : Set (ExpCadlagPath n r)) : ℝ :=
  lam * (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-lam * (t : ℝ))) * P {ω | X ξ t ω ∈ U}
    ∂nnvolume).toReal

/-- Monotonicity of the resolvent $R_\lambda(\xi, \cdot)$ on arbitrary subsets
$U \subseteq V \subseteq D_r$ when $\lambda > 0$ and $P$ is a finite measure. -/
theorem resolvent_mono {P : Measure Ω} [IsFiniteMeasure P]
    (X : ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r)
    {lam : ℝ} (hlam : 0 < lam) (ξ : ExpCadlagPath n r)
    {U V : Set (ExpCadlagPath n r)} (hUV : U ⊆ V) :
    resolvent P X lam ξ U ≤ resolvent P X lam ξ V := by
  dsimp only [resolvent]
  refine mul_le_mul_of_nonneg_left ?_ hlam.le
  refine ENNReal.toReal_mono (lintegral_exp_mul_prob_lt_top X hlam ξ V).ne ?_
  exact lintegral_mono fun t ↦ mul_le_mul_of_nonneg_left
    (measure_mono fun ω (hω : X ξ t ω ∈ U) ↦ hUV hω) zero_le

/-- On every cylindrically measurable subset $U \subseteq D_r$, `resolvent` coincides with the
Bochner integral $\lambda \int_0^\infty e^{-\lambda t}\,\mathbb{P}(X^\xi(t) \in U)\,dt$. -/
theorem resolvent_eq_bochner_of_cylindrical {P : Measure Ω} [IsFiniteMeasure P]
    {X : ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r}
    (hX_meas : ∀ ξ : ExpCadlagPath n r,
      Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod ‹MeasurableSpace Ω›,
        cylindricalMeasurableSpace n r] (Function.uncurry (X ξ)))
    (lam : ℝ) (ξ : ExpCadlagPath n r)
    {U : Set (ExpCadlagPath n r)} (hU : MeasurableSet[cylindricalMeasurableSpace n r] U) :
    resolvent P X lam ξ U =
      lam * ∫ t : ℝ≥0, Real.exp (-lam * (t : ℝ)) * P.real {ω | X ξ t ω ∈ U} ∂nnvolume := by
  have hset : MeasurableSet {p : ℝ≥0 × Ω | X ξ p.1 p.2 ∈ U} := hX_meas ξ hU
  have hp_meas : Measurable fun t : ℝ≥0 ↦ P.real {ω | X ξ t ω ∈ U} := by
    have heq : (fun t : ℝ≥0 ↦ P.real {ω | X ξ t ω ∈ U}) = fun t : ℝ≥0 ↦
        (∫⁻ ω, {p : ℝ≥0 × Ω | X ξ p.1 p.2 ∈ U}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (t, ω) ∂P).toReal := by
      ext t
      have hsec : {ω | X ξ t ω ∈ U} = Prod.mk t ⁻¹' {p : ℝ≥0 × Ω | X ξ p.1 p.2 ∈ U} := rfl
      rw [measureReal_def, hsec, ← lintegral_indicator_one (measurable_prodMk_left hset)]
      simp [indicator]
    rw [heq]
    exact (Measurable.lintegral_prod_right'
      (Measurable.indicator measurable_const hset)).ennreal_toReal
  have hf_meas : Measurable fun t : ℝ≥0 ↦
      Real.exp (-lam * (t : ℝ)) * P.real {ω | X ξ t ω ∈ U} :=
    (by fun_prop : Measurable fun t : ℝ≥0 ↦ Real.exp (-lam * (t : ℝ))).mul hp_meas
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    hf_meas.aestronglyMeasurable]
  dsimp only [resolvent]
  congr 2
  refine lintegral_congr fun t ↦ ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- A $D_r$-valued family $\{X^\xi(t), t \ge 0; \xi \in D_r\}$ is **weakly irreducible**
(also called **accessible**) to $\xi_0 \in D_r$ if $R_\lambda(\xi, U) > 0$ for every initial
datum $\xi \in D_r$, every open neighborhood $U$ of $\xi_0$, and every $\lambda > 0$
(Section 1, Definition on p. 2). -/
def IsWeaklyIrreducibleTo (P : Measure Ω)
    (X : ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r)
    (ξ₀ : ExpCadlagPath n r) : Prop :=
  ∀ (ξ : ExpCadlagPath n r) (U : Set (ExpCadlagPath n r)),
    IsOpen U → ξ₀ ∈ U → ∀ lam : ℝ, 0 < lam → 0 < resolvent P X lam ξ U

/-- Weak irreducibility over open neighborhoods of $\xi_0$ is equivalent to $R_\lambda(\xi, U) > 0$
over all neighborhoods $U \in \mathcal{N}(\xi_0)$ (`U ∈ 𝓝 ξ₀`). -/
theorem isWeaklyIrreducibleTo_iff_mem_nhds {P : Measure Ω} [IsFiniteMeasure P]
    {X : ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r}
    {ξ₀ : ExpCadlagPath n r} :
    IsWeaklyIrreducibleTo P X ξ₀ ↔
      ∀ (ξ : ExpCadlagPath n r) (U : Set (ExpCadlagPath n r)),
        U ∈ 𝓝 ξ₀ → ∀ lam : ℝ, 0 < lam → 0 < resolvent P X lam ξ U := by
  refine ⟨fun h ξ U hU lam hlam ↦ ?_, fun h ξ U hU_open hξU lam hlam ↦
    h ξ U (hU_open.mem_nhds hξU) lam hlam⟩
  obtain ⟨V, hVU, hV_open, hξV⟩ := mem_nhds_iff.mp hU
  exact (h ξ V hV_open hξV lam hlam).trans_le (resolvent_mono X hlam ξ hVU)

/-- A $D_r$-valued process $Y(t)$ is adapted to the small-jump $\sigma$-algebra
`smallJumpSigma N ε` if $Y(t)$ is measurable with respect to `smallJumpSigma N ε` for every
$t \ge 0$. -/
def IsAdaptedToSmallJump (N : Ω → Measure (Euc n × ℝ≥0)) (ε : ℝ)
    (Y : ℝ≥0 → Ω → ExpCadlagPath n r) : Prop :=
  ∀ t : ℝ≥0, Measurable[smallJumpSigma N ε, cylindricalMeasurableSpace n r] (Y t)

/-- **Assumption 2.1** (`arXiv:2509.01519`, Section 2):
- **(A0)** The Lévy intensity measure $\nu$ is symmetric (`IsSymmetricMeasure ν`).
- **(A1)** For every initial datum $\xi \in D_r$, the processes $x^\xi$, $X^{\epsilon, \xi}$
  ($\epsilon > 0$), and $X^\xi$ are the unique global càdlàg integral solutions (`IsForcedDelaySol`)
  to `(2.1)`, `(2.2)`, and `(2.3)` with drift $f$, with $x^\xi_t$ cylindrically measurable,
  $X^{\epsilon, \xi}$ adapted to `smallJumpSigma N ε`, and satisfying:
  - **(A1-1)** $\lim_{t \to \infty} \|X^\xi_t\|_r = 0$ for every $\xi \in D_r$;
  - **(A1-2)** $\lim_{\epsilon \downarrow 0} \|X^{\epsilon, \xi}_t - X^\xi_t\|_r = 0$ in
    probability for every $t > 0$ and $\xi \in D_r$. -/
structure AssumptionA (P : Measure Ω) (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n))
    (f : ExpCadlagPath n r → Euc n)
    (x : ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r)
    (Xeps : ℝ → ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r)
    (Xdet : ExpCadlagPath n r → ℝ≥0 → ExpCadlagPath n r) : Prop where
  /-- **(A0)**: Symmetry of the Lévy measure $\nu$. -/
  symmetric_nu : IsSymmetricMeasure ν
  /-- **(A1)** (Eq. `(2.1)`): Global càdlàg integral solution representation for $x^\xi$ driven by
  `levyProcess N ν`. -/
  full_isForcedDelaySol : ∀ (ξ : ExpCadlagPath n r) (ω : Ω),
    IsForcedDelaySol f ξ (fun s ↦ levyProcess N ν s ω) (fun s ↦ x ξ s ω ⟨0, le_rfl⟩) ∧
      ∀ t : ℝ≥0, x ξ t ω = segment ξ (fun s ↦ x ξ s ω ⟨0, le_rfl⟩) t
  /-- **(A1)** (Eq. `(2.2)`): Global càdlàg integral solution representation for $X^{\epsilon, \xi}$
  driven by `smallJumpLevy N ν ε` ($\epsilon > 0$). -/
  smallJump_isForcedDelaySol : ∀ {ε : ℝ}, 0 < ε → ∀ (ξ : ExpCadlagPath n r) (ω : Ω),
    IsForcedDelaySol f ξ (fun s ↦ smallJumpLevy N ν ε s ω)
        (fun s ↦ Xeps ε ξ s ω ⟨0, le_rfl⟩) ∧
      ∀ t : ℝ≥0, Xeps ε ξ t ω = segment ξ (fun s ↦ Xeps ε ξ s ω ⟨0, le_rfl⟩) t
  /-- **(A1)** (Eq. `(2.3)`): Global càdlàg integral solution representation for the deterministic
  delay equation $X^\xi$. -/
  det_isForcedDelaySol : ∀ ξ : ExpCadlagPath n r,
    IsForcedDelaySol f ξ 0 (fun s ↦ Xdet ξ s ⟨0, le_rfl⟩) ∧
      ∀ t : ℝ≥0, Xdet ξ t = segment ξ (fun s ↦ Xdet ξ s ⟨0, le_rfl⟩) t
  /-- **(A1)** (Uniqueness): Local pathwise uniqueness on compact intervals $[0, T]$ for càdlàg
  integral solutions with drift $f$ whenever the driving paths agree on $[0, T]$. -/
  unique_on_Iic : ∀ (ξ : ExpCadlagPath n r) {w₁ w₂ y₁ y₂ : ℝ≥0 → Euc n} {T : ℝ≥0},
    w₁ 0 = 0 → w₂ 0 = 0 → (∀ s ≤ T, w₁ s = w₂ s) →
    IsForcedDelaySol f ξ w₁ y₁ → IsForcedDelaySol f ξ w₂ y₂ →
    ∀ s ≤ T, y₁ s = y₂ s
  /-- Cylindrical measurability of each $D_r$-valued state $x^\xi_t$. -/
  measurable_full : ∀ (ξ : ExpCadlagPath n r) (t : ℝ≥0),
    Measurable[‹MeasurableSpace Ω›, cylindricalMeasurableSpace n r] (x ξ t)
  /-- Each truncated-noise solution $X^{\epsilon, \xi}$ is adapted to `smallJumpSigma N ε`. -/
  adapted_smallJump : ∀ {ε : ℝ}, 0 < ε → ∀ ξ : ExpCadlagPath n r,
    IsAdaptedToSmallJump N ε (Xeps ε ξ)
  /-- **(A1-1)**: Global asymptotic stability of the deterministic delay equation to $0 \in D_r$. -/
  det_tendsto_zero : ∀ ξ : ExpCadlagPath n r,
    Tendsto (fun t : ℝ≥0 ↦ ‖Xdet ξ t‖) atTop (𝓝 0)
  /-- **(A1-2)**: Small-noise convergence in probability as $\epsilon \downarrow 0$ for $t > 0$. -/
  smallJump_tendstoInMeasure : ∀ t : ℝ≥0, 0 < t → ∀ ξ : ExpCadlagPath n r,
    TendstoInMeasure P (fun ε : ℝ ↦ Xeps ε ξ t) (𝓝[>] 0) (fun _ ↦ Xdet ξ t)

/-- Under `AssumptionA`, symmetry `(A0)` of $\nu$, the Lévy–Itô decomposition before
$\tau^1_\epsilon$, and local pathwise uniqueness of `(2.2)` imply that
$x^\xi_t = X^{\epsilon,\xi}_t$ for all $t < \tau^1_\epsilon$ almost surely
(`arXiv:2509.01519`, proof of Theorem 2.1). -/
theorem AssumptionA.eq_before_firstLargeJumpTime {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)}
    {f : ExpCadlagPath n r → Euc n}
    {x : ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r}
    {Xeps : ℝ → ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r}
    {Xdet : ExpCadlagPath n r → ℝ≥0 → ExpCadlagPath n r}
    (hA : AssumptionA P N ν f x Xeps Xdet) (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    {ε : ℝ} (hε : 0 < ε) (ξ : ExpCadlagPath n r) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < firstLargeJumpTime N ε ω →
      x ξ t ω = Xeps ε ξ t ω := by
  filter_upwards [levyProcess_ae_eq_smallJumpLevy_before_firstLargeJumpTime
    hν hA.symmetric_nu hprm hε] with ω hL t ht
  let y₁ : ℝ≥0 → Euc n := fun s ↦ x ξ s ω ⟨0, le_rfl⟩
  let y₂ : ℝ≥0 → Euc n := fun s ↦ Xeps ε ξ s ω ⟨0, le_rfl⟩
  obtain ⟨hy₁, hx_seg⟩ := hA.full_isForcedDelaySol ξ ω
  obtain ⟨hy₂, hX_seg⟩ := hA.smallJump_isForcedDelaySol hε ξ ω
  have hy_eq : ∀ s ≤ t, y₁ s = y₂ s :=
    hA.unique_on_Iic ξ (levyProcess_zero N ν ω) (smallJumpLevy_zero N ν ε ω)
      (fun s hs ↦ hL s (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hs) ht)) hy₁ hy₂
  have hy₁0 : y₁ 0 = ξ ⟨0, le_rfl⟩ := hy₁.at_zero (levyProcess_zero N ν ω)
  have hy₂0 : y₂ 0 = ξ ⟨0, le_rfl⟩ := hy₂.at_zero (smallJumpLevy_zero N ν ε ω)
  rw [hx_seg t, hX_seg t]
  refine ExpCadlagPath.ext fun θ ↦ ?_
  rw [segment_apply hy₁.1 hy₁0 t θ, segment_apply hy₂.1 hy₂0 t θ]
  by_cases hle : (t : ℝ) + (θ : ℝ) ≤ 0
  · rw [splicePath_of_nonpos _ _ hle, splicePath_of_nonpos _ _ hle]
  · have hpos := not_le.mp hle
    rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos]
    refine hy_eq _ (Subtype.coe_le_coe.mp ?_)
    change (t : ℝ) + (θ : ℝ) ≤ (t : ℝ)
    linarith [show (θ : ℝ) ≤ 0 from θ.2]

/-- Under `AssumptionA`, right-continuity of the càdlàg solution trajectories combined with
state-level measurability at each time implies joint $(t, \omega)$-measurability of $x^\xi$ into
`cylindricalMeasurableSpace n r`. -/
theorem AssumptionA.measurable_uncurry_full {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)}
    {f : ExpCadlagPath n r → Euc n}
    {x : ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r}
    {Xeps : ℝ → ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r}
    {Xdet : ExpCadlagPath n r → ℝ≥0 → ExpCadlagPath n r}
    (hA : AssumptionA P N ν f x Xeps Xdet) (ξ : ExpCadlagPath n r) :
    Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod ‹MeasurableSpace Ω›,
      cylindricalMeasurableSpace n r] (Function.uncurry (x ξ)) := by
  let y : Ω → ℝ≥0 → Euc n := fun ω s ↦ x ξ s ω ⟨0, le_rfl⟩
  have hsp_meas : ∀ u : ℝ, Measurable fun ω : Ω ↦ splicePath ξ (y ω) u := fun u ↦ by
    by_cases hu : u ≤ 0
    · simp_rw [splicePath_of_nonpos ξ _ hu]; exact measurable_const
    · have hpos := not_le.mp hu
      simp_rw [splicePath_of_pos ξ _ hpos]
      exact (measurable_eval_cylindrical ⟨0, le_rfl⟩).comp (hA.measurable_full ξ ⟨u, hpos.le⟩)
  rw [measurable_cylindrical_iff]
  intro θ
  let approx : ℕ → ℝ → ℝ := fun m u ↦ (((⌊u * (2 : ℝ) ^ m⌋ : ℤ) + 1 : ℝ) / (2 : ℝ) ^ m)
  refine measurable_of_tendsto_metrizable
    (f := fun m (p : ℝ≥0 × Ω) ↦ splicePath ξ (y p.2) (approx m ((p.1 : ℝ) + (θ : ℝ))))
    (fun m ↦ ?_) (tendsto_pi_nhds.mpr fun p ↦ ?_)
  · let F : ℤ × Ω → Euc n := fun q ↦ splicePath ξ (y q.2) (((q.1 : ℝ) + 1) / (2 : ℝ) ^ m)
    have hF : Measurable F :=
      measurable_from_prod_countable_right fun k ↦ hsp_meas (((k : ℝ) + 1) / (2 : ℝ) ^ m)
    have hk : Measurable fun p : ℝ≥0 × Ω ↦ (⌊((p.1 : ℝ) + (θ : ℝ)) * (2 : ℝ) ^ m⌋, p.2) :=
      (Int.measurable_floor.comp
        (((NNReal.continuous_coe.measurable.comp measurable_fst).add measurable_const).mul_const
          _)).prodMk measurable_snd
    exact hF.comp hk
  · obtain ⟨hy_sol, hx_seg⟩ := hA.full_isForcedDelaySol ξ p.2
    have hy0 : y p.2 0 = ξ ⟨0, le_rfl⟩ := hy_sol.at_zero (levyProcess_zero N ν p.2)
    have hrc := (isCadlag_splicePath ξ hy_sol.1 hy0).isRightContinuous ((p.1 : ℝ) + (θ : ℝ))
    have heq : Function.uncurry (x ξ) p θ = splicePath ξ (y p.2) ((p.1 : ℝ) + (θ : ℝ)) := by
      change x ξ p.1 p.2 θ = _
      rw [hx_seg p.1, segment_apply hy_sol.1 hy0 p.1 θ]
    rw [heq]
    refine hrc.tendsto.comp ?_
    set u : ℝ := (p.1 : ℝ) + (θ : ℝ)
    have hgt : ∀ m : ℕ, u < approx m u := fun m ↦ by
      dsimp only [approx]; rw [lt_div_iff₀ (by positivity)]; exact Int.lt_floor_add_one _
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_) (Eventually.of_forall hgt)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
    have hdiv : (⌊u * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m ≤ u :=
      (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
    have hpow := pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hm
    have h2 : approx m u = (⌊u * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m := by
      dsimp only [approx]; rw [add_div, one_div_pow]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hgt m).le)]; linarith

/-- **Theorem 2.1** (`arXiv:2509.01519`, Section 2):
Under Assumption 2.1 (`AssumptionA`), the solution family $\{x^\xi\}_{\xi \in D_r}$ of `(2.1)` is
weakly irreducible to $0 \in D_r$ (`IsWeaklyIrreducibleTo P x 0`). -/
theorem weakIrreducibility_to_zero {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    {f : ExpCadlagPath n r → Euc n}
    {x : ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r}
    {Xeps : ℝ → ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r}
    {Xdet : ExpCadlagPath n r → ℝ≥0 → ExpCadlagPath n r}
    (hA : AssumptionA P N ν f x Xeps Xdet) :
    IsWeaklyIrreducibleTo P x 0 := by
  intro ξ U hU_open h0U lam hlam
  have := hprm.isProbabilityMeasure
  obtain ⟨κ, hκ, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let B₀ : Set (ExpCadlagPath n r) := Metric.closedBall 0 (κ / 2)
  have hcl_sub : B₀ ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hκ)).trans hball
  have hB₀_cyl : MeasurableSet[cylindricalMeasurableSpace n r] B₀ :=
    measurableSet_closedBall_cylindrical 0 (κ / 2)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (hA.det_tendsto_zero ξ) (κ / 4) (by positivity)
  let Tmin : ℝ≥0 := max T₀ 1
  have hprob_pos : ∀ T : ℝ≥0, Tmin ≤ T → 0 < P.real {ω | x ξ T ω ∈ B₀} := by
    intro T hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans hT)
    have hdet_le : ‖Xdet ξ T‖ ≤ κ / 4 := by
      have := hT₀ T ((le_max_left T₀ 1).trans hT)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
      exact this.le
    have hmeas_in := (tendstoInMeasure_iff_norm.mp
      (hA.smallJump_tendstoInMeasure T hT_pos ξ)) (κ / 8) (by positivity)
    have hev := hmeas_in.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨ε, hε_small, hε_mem⟩ := (hev.and self_mem_nhdsWithin).exists
    have hε : 0 < ε := hε_mem
    let E_small : Set Ω := (Xeps ε ξ T) ⁻¹' Metric.closedBall (Xdet ξ T) (κ / 8)
    let E_tau : Set Ω := {ω | (T : ℝ≥0∞) < firstLargeJumpTime N ε ω}
    have hm_small : MeasurableSet[smallJumpSigma N ε] E_small :=
      (hA.adapted_smallJump hε ξ T) (measurableSet_closedBall_cylindrical (Xdet ξ T) (κ / 8))
    have hm_tau :
        MeasurableSet[MeasurableSpace.comap (firstLargeJumpTime N ε) inferInstance] E_tau :=
      ⟨Set.Ioi (T : ℝ≥0∞), measurableSet_Ioi, rfl⟩
    have hm_small_amb : MeasurableSet E_small := smallJumpSigma_le hprm.measurable ε _ hm_small
    have hsmall_ge : 1 / 2 ≤ P.real E_small := by
      have hcompl_sub : E_smallᶜ ⊆ {ω | κ / 8 ≤ ‖Xeps ε ξ T ω - Xdet ξ T‖} := by
        intro ω hω
        simp only [E_small, mem_compl_iff, mem_preimage, Metric.mem_closedBall, dist_eq_norm,
          not_le] at hω
        exact hω.le
      have hlt_half : P.real E_smallᶜ ≤ 1 / 2 := by
        have hlt := (measure_mono hcompl_sub).trans_lt hε_small
        rw [measureReal_def]
        exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _)
          ENNReal.ofReal_ne_top).mpr hlt.le).trans (by simp)
      rw [measureReal_def, prob_compl_eq_one_sub hm_small_amb,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        ← measureReal_def] at hlt_half
      linarith
    have hind := indep_smallJumpSigma_firstLargeJumpTime hprm hε
    have hinter_prob : P.real (E_small ∩ E_tau) = P.real E_small * P.real E_tau := by
      have h_eq := hind E_small E_tau hm_small hm_tau
      simp only [Kernel.const_apply, ae_dirac_eq, Filter.eventually_pure] at h_eq
      simp only [measureReal_def, h_eq, ENNReal.toReal_mul]
    have hinter_pos : 0 < P.real (E_small ∩ E_tau) := by
      rw [hinter_prob]
      exact mul_pos (by linarith) (measureReal_firstLargeJumpTime_gt_pos hν hprm hε T)
    have hsub_ae : ∀ᵐ ω ∂P, ω ∈ E_small ∩ E_tau → ω ∈ {ω | x ξ T ω ∈ B₀} := by
      filter_upwards [hA.eq_before_firstLargeJumpTime hν hprm hε ξ] with ω heq ⟨hs, ht⟩
      simp only [E_small, mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hs
      simp only [B₀, Metric.mem_closedBall, dist_zero_right]
      rw [heq T ht]
      calc ‖Xeps ε ξ T ω‖ = ‖(Xeps ε ξ T ω - Xdet ξ T) + Xdet ξ T‖ := by simp
        _ ≤ ‖Xeps ε ξ T ω - Xdet ξ T‖ + ‖Xdet ξ T‖ := norm_add_le _ _
        _ ≤ κ / 8 + κ / 4 := add_le_add hs hdet_le
        _ ≤ κ / 2 := by linarith
    have hle_B₀ : P.real (E_small ∩ E_tau) ≤ P.real {ω | x ξ T ω ∈ B₀} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    exact lt_of_lt_of_le hinter_pos hle_B₀
  have hp_meas : Measurable fun t : ℝ≥0 ↦ P.real {ω | x ξ t ω ∈ B₀} := by
    have hset : MeasurableSet {p : ℝ≥0 × Ω | x ξ p.1 p.2 ∈ B₀} :=
      hA.measurable_uncurry_full ξ hB₀_cyl
    have heq : (fun t : ℝ≥0 ↦ P.real {ω | x ξ t ω ∈ B₀}) = fun t : ℝ≥0 ↦
        (∫⁻ ω, {p : ℝ≥0 × Ω | x ξ p.1 p.2 ∈ B₀}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (t, ω) ∂P).toReal := by
      ext t
      have hsec : {ω | x ξ t ω ∈ B₀} = Prod.mk t ⁻¹' {p : ℝ≥0 × Ω | x ξ p.1 p.2 ∈ B₀} := rfl
      rw [measureReal_def, hsec, ← lintegral_indicator_one (measurable_prodMk_left hset)]
      simp [indicator]
    rw [heq]
    exact (Measurable.lintegral_prod_right'
      (Measurable.indicator measurable_const hset)).ennreal_toReal
  let g (t : ℝ≥0) : ℝ := Real.exp (-lam * (t : ℝ)) * P.real {ω | x ξ t ω ∈ B₀}
  have hg_int : Integrable g nnvolume := by
    refine (integrable_exp_neg_mul hlam).mono'
      ((by fun_prop : Measurable fun t : ℝ≥0 ↦ Real.exp (-lam * (t : ℝ))).mul
        hp_meas).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  have hg_pos : 0 < ∫ t : ℝ≥0, g t ∂nnvolume := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg) hg_int]
    have hsub_supp : Set.Ioi Tmin ⊆ Function.support g := by
      intro t ht
      rw [Function.mem_support]
      exact ne_of_gt (mul_pos (Real.exp_pos _) (hprob_pos t (le_of_lt ht)))
    have hioi : nnvolume (Set.Ioi Tmin) = ⊤ := by
      rw [nnvolume_apply, eq_top_iff, ← Real.volume_Ioi (a := (Tmin : ℝ))]
      exact measure_mono fun x (hx : (Tmin : ℝ) < x) ↦
        ⟨⟨x, le_trans Tmin.2 hx.le⟩, hx, rfl⟩
    exact lt_of_lt_of_le (by simp [hioi]) (measure_mono hsub_supp)
  have hB₀_pos : 0 < resolvent P x lam ξ B₀ := by
    rw [resolvent_eq_bochner_of_cylindrical hA.measurable_uncurry_full lam ξ hB₀_cyl]
    exact mul_pos hlam hg_pos
  exact hB₀_pos.trans_le (resolvent_mono x hlam ξ hcl_sub)

/-- Corollary of `weakIrreducibility_to_zero` for open balls $B(0, \kappa) \subset D_r$
($\kappa > 0$). -/
theorem weakIrreducibility_to_zero_ball {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    {f : ExpCadlagPath n r → Euc n}
    {x : ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r}
    {Xeps : ℝ → ExpCadlagPath n r → ℝ≥0 → Ω → ExpCadlagPath n r}
    {Xdet : ExpCadlagPath n r → ℝ≥0 → ExpCadlagPath n r}
    (hA : AssumptionA P N ν f x Xeps Xdet)
    (ξ : ExpCadlagPath n r) {κ : ℝ} (hκ : 0 < κ) {lam : ℝ} (hlam : 0 < lam) :
    0 < resolvent P x lam ξ (Metric.ball 0 κ) :=
  weakIrreducibility_to_zero hν hprm hA ξ (Metric.ball 0 κ)
    Metric.isOpen_ball (Metric.mem_ball_self hκ) lam hlam

end WeakIrreducibility

end Papers.arxiv_2509_01519
