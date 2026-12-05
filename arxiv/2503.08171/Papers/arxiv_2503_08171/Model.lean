module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Hod, "Sisyphus random walks in the
   presence of moving traps", arXiv:2503.08171 (v1), https://arxiv.org/abs/2503.08171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.Probability.Process.MarkovChain

/-!
# Sisyphus Random Walk Model in the Presence of a Moving Trap

This module formalizes the stochastic process, absorption boundary conditions, population
distribution, survival probability, and one-step Markov dynamics for Sisyphus random walkers in
the presence of a moving trap `xT : ℕ → ℕ` in `arXiv:2503.08171v1`, under standard Lean axioms.

At each discrete time step, an unabsorbed Sisyphus walker starting from `0` moves right by `1`
with probability `q ∈ [0, 1]` and resets to the origin `0` with complementary probability `1 - q`.
A walker survives up to time `t` if its position stays strictly below `xT s` for every time
`s ≤ t`. We construct both the unabsorbed path law on `ℕ → ℕ` (via
`TauCeti.Probability.markovChainLaw`) and the canonical absorbed chain on `ℕ → Option ℕ` (via
`ProbabilityTheory.Kernel.trajMeasure`, with `none` as the cemetery state), and prove that they
induce identical position distributions and survival probabilities.

## Main declarations

* `sisyphusKernel`, `sisyphusPathLaw`: one-step transition kernel and path law of the unabsorbed
  Sisyphus random walk starting at `0`.
* `survivesUpTo`, `popAt`, `totalPop`, `survivalProb`: survival event up to time `t`, surviving
  population mass at position `k`, total surviving mass, and survival probability.
* `totalPop_eq_sum_popAt`: finite sum decomposition of total surviving mass over `0 ≤ k < xT t`.
* `popAt_succ_zero`, `popAt_succ_succ`, `survivalProb_succ`: one-step Markov evolution equations.
* `survivalProb_pos`, `survivalProb_eq_one_of_forall_lt`, `survivalProb_eq_one_of_lt_initial`:
  strict positivity of survival for `q < 1` and sharp unit-survival boundary conditions.
* `trappedSisyphusStep`, `trappedSisyphusInit`, `trappedSisyphusTrajLaw`,
  `popAt_eq_trappedSisyphusTrajLaw`, `totalPop_eq_trappedSisyphusTrajLaw`: canonical absorbed
  Markov trajectory law on `Option ℕ` and its exact equivalence with `popAt` and `totalPop`.

## Source correspondence

* Section 2, Eq. (4) `\label{Eq4}`: `sisyphusKernel`, `sisyphusPathLaw`.
* Section 2, Eq. (5) `\label{Eq5}` (repaired): `survivalProb_eq_one_of_forall_lt`,
  `survivalProb_eq_one_of_lt_initial` (see also `totalPop_eq_one_of_lt` in `Recurrence.lean`).
* Section 2, Eq. (6) `\label{Eq6}`: `totalPop_eq_sum_popAt`.
* Section 3, Eq. (7) `\label{Eq7}`: `survivalProb`.
* Section 3, Eq. (11) `\label{Eq11}` (one-step origin reset mass): `popAt_succ_zero`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2503_08171

/-! ### Unabsorbed Sisyphus walk -/

/-- One-step Markov kernel of the unabsorbed Sisyphus random walk with forward-step probability
`q`: from state `k`, it transitions to `k + 1` with probability `q` and resets to `0` with
probability `1 - q`. -/
@[expose]
noncomputable def sisyphusKernel (q : unitInterval) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun k ↦ ProbabilityTheory.bernoulliMeasure (k + 1) 0 q

/-- Definitional expansion of `sisyphusKernel`. -/
theorem sisyphusKernel_def (q : unitInterval) :
    sisyphusKernel q =
      Kernel.ofFunOfCountable fun k ↦ ProbabilityTheory.bernoulliMeasure (k + 1) 0 q :=
  rfl

/-- Applying `sisyphusKernel q` to state `k` yields `bernoulliMeasure (k + 1) 0 q`. -/
@[simp]
theorem sisyphusKernel_apply (q : unitInterval) (k : ℕ) :
    sisyphusKernel q k = ProbabilityTheory.bernoulliMeasure (k + 1) 0 q :=
  rfl

/-- `sisyphusKernel q` is a Markov kernel. -/
instance instIsMarkovKernelSisyphusKernel (q : unitInterval) :
    IsMarkovKernel (sisyphusKernel q) :=
  ⟨fun k ↦ by rw [sisyphusKernel_apply]; infer_instance⟩

private theorem sisyphusKernel_apply_zero (q : unitInterval) (k : ℕ) :
    sisyphusKernel q k {0} = (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) := by
  rw [sisyphusKernel_apply]
  exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem q
    (measurableSet_singleton 0) (by simp) (by simp)

private theorem sisyphusKernel_apply_succ (q : unitInterval) (k m : ℕ) :
    sisyphusKernel q k {m + 1} = if k = m then (unitInterval.toNNReal q : ℝ≥0∞) else 0 := by
  rw [sisyphusKernel_apply]
  by_cases hkm : k = m
  · subst hkm
    rw [ite_eq_left rfl]
    exact ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem q
      (measurableSet_singleton (k + 1)) (by simp) (by simp)
  · rw [ite_eq_right hkm]
    exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem q
      (measurableSet_singleton (m + 1)) (by simpa using hkm) (by simp)

private theorem sisyphusKernel_ae_le (q : unitInterval) (k : ℕ) :
    ∀ᵐ m ∂(sisyphusKernel q k), m ≤ k + 1 := by
  rw [sisyphusKernel_apply, ae_iff]
  exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem q
    (Set.to_countable _).measurableSet (by simp) (by simp)

/-- Path law on `ℕ → ℕ` of the unabsorbed Sisyphus random walk initialized deterministically at
`0`. -/
@[expose]
noncomputable def sisyphusPathLaw (q : unitInterval) : Measure (ℕ → ℕ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac 0) (sisyphusKernel q)

/-- Definitional expansion of `sisyphusPathLaw`. -/
theorem sisyphusPathLaw_def (q : unitInterval) :
    sisyphusPathLaw q = TauCeti.Probability.markovChainLaw (Measure.dirac 0) (sisyphusKernel q) :=
  rfl

/-- `sisyphusPathLaw q` is a probability measure on `ℕ → ℕ`. -/
instance instIsProbabilityMeasureSisyphusPathLaw (q : unitInterval) :
    IsProbabilityMeasure (sisyphusPathLaw q) := by
  rw [sisyphusPathLaw_def]
  infer_instance

/-- Marginal distribution of `sisyphusPathLaw q` at time `0` is `Measure.dirac 0`. -/
@[simp]
theorem sisyphusPathLaw_map_eval_zero (q : unitInterval) :
    (sisyphusPathLaw q).map (fun x ↦ x 0) = Measure.dirac 0 :=
  TauCeti.Probability.markovChainLaw_map_eval_zero (Measure.dirac 0) (sisyphusKernel q)

/-- Almost every trajectory under `sisyphusPathLaw q` starts at `x 0 = 0`. -/
theorem sisyphusPathLaw_zero_ae (q : unitInterval) :
    ∀ᵐ x ∂(sisyphusPathLaw q), x 0 = 0 :=
  TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (sisyphusKernel q) 0

private theorem sisyphusPathLaw_step_le_ae (q : unitInterval) (t : ℕ) :
    ∀ᵐ x ∂(sisyphusPathLaw q), x (t + 1) ≤ x t + 1 := by
  have hpair : ∀ᵐ z ∂((sisyphusPathLaw q).map (fun x ↦ (x t, x (t + 1)))), z.2 ≤ z.1 + 1 := by
    rw [sisyphusPathLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ]
    refine Measure.ae_compProd_of_ae_ae (Set.to_countable _).measurableSet ?_
    exact ae_of_all _ (sisyphusKernel_ae_le q)
  exact ae_of_ae_map (by fun_prop) hpair

/-- Almost every trajectory of the unabsorbed Sisyphus walk satisfies `x t ≤ t` at every step
`t`. -/
theorem sisyphusPathLaw_le_ae (q : unitInterval) :
    ∀ᵐ x ∂(sisyphusPathLaw q), ∀ t, x t ≤ t := by
  have hstep : ∀ᵐ x ∂(sisyphusPathLaw q), ∀ t, x (t + 1) ≤ x t + 1 :=
    ae_all_iff.2 fun t ↦ sisyphusPathLaw_step_le_ae q t
  filter_upwards [sisyphusPathLaw_zero_ae q, hstep] with x hx0 hxs t
  induction t with
  | zero => simp [hx0]
  | succ t ih => exact (hxs t).trans (Nat.add_le_add_right ih 1)

/-! ### Survival event, population distribution, and survival probability -/

/-- A trajectory `x` survives the moving trap `xT` up to time `t` if `x s < xT s` for every
`s ≤ t`. -/
@[expose]
def survivesUpTo (xT : ℕ → ℕ) (t : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ s ≤ t, x s < xT s

/-- Definitional characterization of `survivesUpTo`. -/
theorem survivesUpTo_def (xT : ℕ → ℕ) (t : ℕ) (x : ℕ → ℕ) :
    survivesUpTo xT t x ↔ ∀ s ≤ t, x s < xT s :=
  Iff.rfl

/-- Survival up to time `0` is equivalent to `x 0 < xT 0`. -/
@[simp]
theorem survivesUpTo_zero (xT : ℕ → ℕ) (x : ℕ → ℕ) :
    survivesUpTo xT 0 x ↔ x 0 < xT 0 := by
  simp [survivesUpTo_def]

/-- Inductive decomposition of `survivesUpTo xT (t + 1) x`. -/
@[simp]
theorem survivesUpTo_succ (xT : ℕ → ℕ) (t : ℕ) (x : ℕ → ℕ) :
    survivesUpTo xT (t + 1) x ↔ survivesUpTo xT t x ∧ x (t + 1) < xT (t + 1) := by
  simp only [survivesUpTo_def]
  constructor
  · intro h
    exact ⟨fun s hs ↦ h s (Nat.le_succ_of_le hs), h (t + 1) le_rfl⟩
  · rintro ⟨h1, h2⟩ s hs
    rcases Nat.le_succ_iff.1 hs with hle | rfl
    · exact h1 s hle
    · exact h2

/-- Survival up to time `t` implies survival up to any earlier time `s ≤ t`. -/
theorem survivesUpTo_antitone (xT : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) {x : ℕ → ℕ}
    (hx : survivesUpTo xT t x) : survivesUpTo xT s x :=
  fun r hr ↦ hx r (hr.trans hst)

/-- Measurability of the cylinder survival event `{x | survivesUpTo xT t x}`. -/
@[measurability]
theorem measurableSet_survivesUpTo (xT : ℕ → ℕ) (t : ℕ) :
    MeasurableSet {x : ℕ → ℕ | survivesUpTo xT t x} := by
  have heq : {x : ℕ → ℕ | survivesUpTo xT t x} =
      ⋂ s ∈ Finset.Iic t, (fun x : ℕ → ℕ ↦ x s) ⁻¹' {k | k < xT s} := by
    ext x
    simp [survivesUpTo_def]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun s _ ↦
    (Set.to_countable _).measurableSet.preimage (measurable_pi_apply s)

/-- Surviving population probability mass at position `k` at time `t`. -/
@[expose]
noncomputable def popAt (q : unitInterval) (xT : ℕ → ℕ) (t k : ℕ) : ℝ :=
  (sisyphusPathLaw q).real {x | survivesUpTo xT t x ∧ x t = k}

/-- Total surviving population mass up to time `t`. -/
@[expose]
noncomputable def totalPop (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) : ℝ :=
  (sisyphusPathLaw q).real {x | survivesUpTo xT t x}

/-- Survival probability up to time `t`, equal to the total surviving population mass. -/
@[expose]
noncomputable def survivalProb (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) : ℝ :=
  totalPop q xT t

/-- Definitional expansion of `popAt`. -/
theorem popAt_def (q : unitInterval) (xT : ℕ → ℕ) (t k : ℕ) :
    popAt q xT t k = (sisyphusPathLaw q).real {x | survivesUpTo xT t x ∧ x t = k} :=
  rfl

/-- Definitional expansion of `totalPop`. -/
theorem totalPop_def (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    totalPop q xT t = (sisyphusPathLaw q).real {x | survivesUpTo xT t x} :=
  rfl

/-- Definitional expansion of `survivalProb`. -/
theorem survivalProb_def (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    survivalProb q xT t = totalPop q xT t :=
  rfl

/-- Non-negativity of `popAt q xT t k`. -/
theorem popAt_nonneg (q : unitInterval) (xT : ℕ → ℕ) (t k : ℕ) :
    0 ≤ popAt q xT t k :=
  measureReal_nonneg

/-- Non-negativity of `totalPop q xT t`. -/
theorem totalPop_nonneg (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    0 ≤ totalPop q xT t :=
  measureReal_nonneg

/-- Non-negativity of `survivalProb q xT t`. -/
theorem survivalProb_nonneg (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    0 ≤ survivalProb q xT t :=
  measureReal_nonneg

/-- Upper bound `popAt q xT t k ≤ 1`. -/
theorem popAt_le_one (q : unitInterval) (xT : ℕ → ℕ) (t k : ℕ) :
    popAt q xT t k ≤ 1 := by
  rw [popAt_def, ← probReal_univ (μ := sisyphusPathLaw q)]
  exact measureReal_mono (Set.subset_univ _)

/-- Upper bound `totalPop q xT t ≤ 1`. -/
theorem totalPop_le_one (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    totalPop q xT t ≤ 1 := by
  rw [totalPop_def, ← probReal_univ (μ := sisyphusPathLaw q)]
  exact measureReal_mono (Set.subset_univ _)

/-- Upper bound `survivalProb q xT t ≤ 1`. -/
theorem survivalProb_le_one (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    survivalProb q xT t ≤ 1 :=
  totalPop_le_one q xT t

/-- Vanishing of `popAt q xT t k` at or beyond the trap position `xT t ≤ k`. -/
theorem popAt_eq_zero_of_le (q : unitInterval) (xT : ℕ → ℕ) (t k : ℕ) (hk : xT t ≤ k) :
    popAt q xT t k = 0 := by
  have hempty : {x | survivesUpTo xT t x ∧ x t = k} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hxt
    exact Nat.not_lt.2 hk (hxt ▸ hx t le_rfl)
  rw [popAt_def, hempty, measureReal_empty]

/-- The survival probability is non-increasing in time `t`. -/
theorem antitone_survivalProb (q : unitInterval) (xT : ℕ → ℕ) :
    Antitone (survivalProb q xT) := by
  intro s t hst
  rw [survivalProb_def, totalPop_def, survivalProb_def, totalPop_def]
  exact measureReal_mono fun x hx ↦ survivesUpTo_antitone xT hst hx

/-- At time `0`, the survival probability is `1` if `0 < xT 0` and `0` otherwise. -/
theorem survivalProb_zero (q : unitInterval) (xT : ℕ → ℕ) :
    survivalProb q xT 0 = if 0 < xT 0 then 1 else 0 := by
  rw [survivalProb_def, totalPop_def]
  split_ifs with h0
  · have hae : {x | survivesUpTo xT 0 x} =ᵐ[sisyphusPathLaw q] Set.univ := by
      filter_upwards [sisyphusPathLaw_zero_ae q] with x hx
      simp [hx, h0]
    rw [measureReal_congr hae, probReal_univ]
  · have hempty : {x | survivesUpTo xT 0 x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, survivesUpTo_zero, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hempty, measureReal_empty]

/-- At time `0`, the population mass at site `k` is `1` if `0 < xT 0 ∧ k = 0` and `0` otherwise. -/
theorem popAt_zero (q : unitInterval) (xT : ℕ → ℕ) (k : ℕ) :
    popAt q xT 0 k = if 0 < xT 0 ∧ k = 0 then 1 else 0 := by
  rw [popAt_def]
  split_ifs with hk
  · have hae : {x | survivesUpTo xT 0 x ∧ x 0 = k} =ᵐ[sisyphusPathLaw q] Set.univ := by
      filter_upwards [sisyphusPathLaw_zero_ae q] with x hx
      simp [hx, hk.1, hk.2]
    rw [measureReal_congr hae, probReal_univ]
  · have hae : {x | survivesUpTo xT 0 x ∧ x 0 = k} =ᵐ[sisyphusPathLaw q] (∅ : Set (ℕ → ℕ)) := by
      filter_upwards [sisyphusPathLaw_zero_ae q] with x hx
      rw [survivesUpTo_zero, hx, Set.mem_empty_iff_false]
      exact iff_false_intro fun h ↦ hk ⟨h.1, h.2.symm⟩
    rw [measureReal_congr hae, measureReal_empty]

/-- Total surviving population mass at time `t` decomposes as the sum of `popAt` over all
positions `k < xT t`. -/
theorem totalPop_eq_sum_popAt (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    totalPop q xT t = ∑ k ∈ Finset.range (xT t), popAt q xT t k := by
  have hunion : {x | survivesUpTo xT t x} =
      ⋃ k ∈ Finset.range (xT t), {x | survivesUpTo xT t x ∧ x t = k} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro hx
      exact ⟨x t, hx t le_rfl, hx, rfl⟩
    · rintro ⟨k, _, hx, _⟩
      exact hx
  have hdisj : Set.PairwiseDisjoint (Finset.range (xT t) : Set ℕ)
      fun k ↦ {x : ℕ → ℕ | survivesUpTo xT t x ∧ x t = k} := by
    intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro x ⟨_, hk1⟩ ⟨_, hk2⟩
    exact hne (hk1.symm.trans hk2)
  have hmeas : ∀ k ∈ Finset.range (xT t),
      MeasurableSet {x : ℕ → ℕ | survivesUpTo xT t x ∧ x t = k} := by
    intro k _
    exact (measurableSet_survivesUpTo xT t).inter
      ((measurableSet_singleton k).preimage (measurable_pi_apply t))
  rw [totalPop_def, hunion, measureReal_biUnion_finset hdisj hmeas]
  rfl

/-- The survival probability at time `t` equals the sum of surviving population masses over
`0 ≤ k < xT t`. -/
theorem survivalProb_eq_sum_popAt (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    survivalProb q xT t = ∑ k ∈ Finset.range (xT t), popAt q xT t k :=
  totalPop_eq_sum_popAt q xT t

/-! ### One-step Markov dynamics -/

private theorem sisyphusPathLaw_survivesUpTo_inter_succ (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    {C : Set ℕ} (hC : MeasurableSet C) :
    sisyphusPathLaw q {x | survivesUpTo xT t x ∧ x (t + 1) ∈ C} =
      ∫⁻ x in {x | survivesUpTo xT t x}, sisyphusKernel q (x t) C ∂(sisyphusPathLaw q) := by
  let P : (ℕ → ℕ) → Fin (t + 1) → ℕ := fun x i ↦ x i.1
  let A : Set (Fin (t + 1) → ℕ) := {w | ∀ i : Fin (t + 1), w i < xT i.1}
  have hP : Measurable P := by fun_prop
  have hA : MeasurableSet A := by
    have heq : A = ⋂ i : Fin (t + 1), (fun w : Fin (t + 1) → ℕ ↦ w i) ⁻¹' {k | k < xT i.1} := by
      ext w
      simp [A]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (Set.to_countable _).measurableSet.preimage (measurable_pi_apply i)
  have hpreA : P ⁻¹' A = {x | survivesUpTo xT t x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, P, survivesUpTo_def]
    constructor
    · intro h s hs
      exact h ⟨s, Nat.lt_succ_of_le hs⟩
    · intro h i
      exact h i.1 (Nat.lt_succ_iff.1 i.2)
  have hpreProd : (fun x ↦ (P x, x (t + 1))) ⁻¹' (A ×ˢ C) =
      {x | survivesUpTo xT t x ∧ x (t + 1) ∈ C} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]
    rw [← Set.mem_preimage (f := P) (s := A), hpreA]
    rfl
  have hmap : Measurable (fun x : ℕ → ℕ ↦ (P x, x (t + 1))) := hP.prodMk (measurable_pi_apply _)
  rw [← hpreProd, ← Measure.map_apply hmap (hA.prod hC), sisyphusPathLaw_def,
    TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
    Measure.compProd_apply_prod hA hC]
  simp only [Kernel.comap_apply]
  rw [setLIntegral_map (f := fun w : Fin (t + 1) → ℕ ↦ sisyphusKernel q (w (Fin.last t)) C) hA
    (((sisyphusKernel q).measurable_coe hC).comp (measurable_pi_apply _)) hP, hpreA]
  rfl

/-- One-step origin reset mass: whenever `0 < xT (t + 1)`, surviving walkers at position `0` at
time `t + 1` arise precisely from the reset branch of probability `1 - q` out of any surviving
state at time `t`. -/
theorem popAt_succ_zero (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) (ht : 0 < xT (t + 1)) :
    popAt q xT (t + 1) 0 = (1 - (q : ℝ)) * totalPop q xT t := by
  have hset : {x | survivesUpTo xT (t + 1) x ∧ x (t + 1) = 0} =
      {x | survivesUpTo xT t x ∧ x (t + 1) ∈ ({0} : Set ℕ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, survivesUpTo_succ, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx, _⟩, h0⟩
      exact ⟨hx, h0⟩
    · rintro ⟨hx, h0⟩
      exact ⟨⟨hx, h0 ▸ ht⟩, h0⟩
  have hmeas : sisyphusPathLaw q {x | survivesUpTo xT (t + 1) x ∧ x (t + 1) = 0} =
      (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) *
        sisyphusPathLaw q {x | survivesUpTo xT t x} := by
    rw [hset, sisyphusPathLaw_survivesUpTo_inter_succ q xT t (measurableSet_singleton 0)]
    simp_rw [sisyphusKernel_apply_zero, setLIntegral_const]
  rw [popAt_def, totalPop_def, Measure.real, Measure.real, hmeas,
    ENNReal.toReal_mul, ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- One-step forward-drift mass: whenever `k + 1 < xT (t + 1)`, surviving walkers at position
`k + 1` at time `t + 1` arise precisely from surviving walkers at position `k` at time `t` taking
a forward step with probability `q`. -/
theorem popAt_succ_succ (q : unitInterval) (xT : ℕ → ℕ) (t k : ℕ) (hk : k + 1 < xT (t + 1)) :
    popAt q xT (t + 1) (k + 1) = (q : ℝ) * popAt q xT t k := by
  have hset : {x | survivesUpTo xT (t + 1) x ∧ x (t + 1) = k + 1} =
      {x | survivesUpTo xT t x ∧ x (t + 1) ∈ ({k + 1} : Set ℕ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, survivesUpTo_succ, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx, _⟩, hk1⟩
      exact ⟨hx, hk1⟩
    · rintro ⟨hx, hk1⟩
      exact ⟨⟨hx, hk1 ▸ hk⟩, hk1⟩
  have hfun : (fun x : ℕ → ℕ ↦ sisyphusKernel q (x t) {k + 1}) =
      Set.indicator {x : ℕ → ℕ | x t = k} (fun _ ↦ (unitInterval.toNNReal q : ℝ≥0∞)) := by
    ext x
    rw [sisyphusKernel_apply_succ]
    by_cases hxt : x t = k
    · simp [hxt]
    · simp [hxt]
  have hkmeas : MeasurableSet {x : ℕ → ℕ | x t = k} :=
    (measurableSet_singleton k).preimage (measurable_pi_apply t)
  have hmeas : sisyphusPathLaw q {x | survivesUpTo xT (t + 1) x ∧ x (t + 1) = k + 1} =
      (unitInterval.toNNReal q : ℝ≥0∞) *
        sisyphusPathLaw q {x | survivesUpTo xT t x ∧ x t = k} := by
    rw [hset, sisyphusPathLaw_survivesUpTo_inter_succ q xT t (measurableSet_singleton (k + 1)),
      hfun, setLIntegral_indicator hkmeas, setLIntegral_const]
    simp only [Set.inter_comm, Set.ofPred_and]
  rw [popAt_def, popAt_def, Measure.real, Measure.real, hmeas, ENNReal.toReal_mul,
    ENNReal.coe_toReal, unitInterval.coe_toNNReal]

/-- One-step evolution of the survival probability when the next trap position is positive. -/
theorem survivalProb_succ_of_pos (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) (ht : 0 < xT (t + 1)) :
    survivalProb q xT (t + 1) =
      (1 - (q : ℝ)) * survivalProb q xT t +
        (q : ℝ) * ∑ k ∈ Finset.range (xT (t + 1) - 1), popAt q xT t k := by
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [survivalProb_eq_sum_popAt, hM, Finset.sum_range_succ', Nat.succ_sub_one,
    popAt_succ_zero q xT t (hM ▸ Nat.succ_pos M)]
  have hsum : ∑ k ∈ Finset.range M, popAt q xT (t + 1) (k + 1) =
      (q : ℝ) * ∑ k ∈ Finset.range M, popAt q xT t k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact popAt_succ_succ q xT t k (by omega)
  rw [hsum, survivalProb_def]
  ring

/-- One-step evolution of the survival probability for an arbitrary trap trajectory `xT`. -/
theorem survivalProb_succ (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    survivalProb q xT (t + 1) =
      (1 - (q : ℝ)) * (if 0 < xT (t + 1) then survivalProb q xT t else 0) +
        (q : ℝ) * ∑ k ∈ Finset.range (xT (t + 1) - 1), popAt q xT t k := by
  by_cases ht : 0 < xT (t + 1)
  · rw [ite_eq_left ht]
    exact survivalProb_succ_of_pos q xT t ht
  · have hzero : xT (t + 1) = 0 := Nat.eq_zero_of_not_pos ht
    rw [ite_eq_right ht, survivalProb_eq_sum_popAt, hzero]
    simp

/-- Strict positivity of the survival probability up to time `t` whenever `q < 1` and the trap
remains strictly positive up to time `t`. -/
theorem survivalProb_pos (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (hq : (q : ℝ) < 1) (hxT : ∀ s ≤ t, 0 < xT s) :
    0 < survivalProb q xT t := by
  induction t with
  | zero =>
    rw [survivalProb_zero, ite_eq_left (hxT 0 le_rfl)]
    norm_num
  | succ t ih =>
    have iht : 0 < survivalProb q xT t := ih fun s hs ↦ hxT s (Nat.le_succ_of_le hs)
    have ht1 : 0 < xT (t + 1) := hxT (t + 1) le_rfl
    rw [survivalProb_succ_of_pos q xT t ht1]
    have h1 : 0 < (1 - (q : ℝ)) * survivalProb q xT t :=
      mul_pos (sub_pos.2 hq) iht
    have h2 : 0 ≤ (q : ℝ) * ∑ k ∈ Finset.range (xT (t + 1) - 1), popAt q xT t k :=
      mul_nonneg q.2.1 (Finset.sum_nonneg fun k _ ↦ popAt_nonneg q xT t k)
    linarith

/-- Certain survival up to time `t` whenever the trap stays strictly ahead of the deterministic
upper bound `s < xT s` for every `s ≤ t`. -/
theorem survivalProb_eq_one_of_forall_lt (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (hxT : ∀ s ≤ t, s < xT s) : survivalProb q xT t = 1 := by
  have hae : ∀ᵐ x ∂(sisyphusPathLaw q), survivesUpTo xT t x := by
    filter_upwards [sisyphusPathLaw_le_ae q] with x hx s hs
    exact (hx s).trans_lt (hxT s hs)
  have hcompl : (sisyphusPathLaw q).real {x | survivesUpTo xT t x}ᶜ = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.1 hae
  rw [survivalProb_def, totalPop_def]
  have h := measureReal_add_measureReal_compl (μ := sisyphusPathLaw q)
    (measurableSet_survivesUpTo xT t)
  rw [hcompl, add_zero, probReal_univ] at h
  exact h

/-- Certain survival up to time `t` for a non-decreasing trap satisfying `t < xT 0`. -/
theorem survivalProb_eq_one_of_lt_initial (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ)
    (ht : t < xT 0) (hm : Monotone xT) : survivalProb q xT t = 1 :=
  survivalProb_eq_one_of_forall_lt q xT t fun s hs ↦
    (hs.trans_lt ht).trans_le (hm (Nat.zero_le s))

/-! ### Canonical absorbed chain on `Option ℕ` -/

private noncomputable def trappedStepKernel (q : unitInterval) (bound : ℕ) :
    Kernel (Option ℕ) (Option ℕ) where
  toFun
    | none => Measure.dirac none
    | some k => ProbabilityTheory.bernoulliMeasure
        (if k + 1 < bound then some (k + 1) else none)
        (if 0 < bound then some 0 else none) q
  measurable' := Option.measurable_iff.2 (measurable_of_countable _)

private instance instIsMarkovKernelTrappedStepKernel (q : unitInterval) (bound : ℕ) :
    IsMarkovKernel (trappedStepKernel q bound) :=
  ⟨fun x ↦ by cases x <;> dsimp [trappedStepKernel] <;> infer_instance⟩

/-- One-step Ionescu–Tulcea transition kernel of the absorbed Sisyphus walk on `Option ℕ`, where
`none` is an absorbing cemetery state and `some k` tracks a surviving position `k < xT n`. -/
noncomputable def trappedSisyphusStep (q : unitInterval) (xT : ℕ → ℕ) (n : ℕ) :
    Kernel ((_ : ↥(Finset.Iic n)) → Option ℕ) (Option ℕ) :=
  (trappedStepKernel q (xT (n + 1))).comap
    (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

/-- `trappedSisyphusStep q xT n` is a Markov kernel. -/
instance instIsMarkovKernelTrappedSisyphusStep (q : unitInterval) (xT : ℕ → ℕ) (n : ℕ) :
    IsMarkovKernel (trappedSisyphusStep q xT n) :=
  inferInstanceAs (IsMarkovKernel ((trappedStepKernel q (xT (n + 1))).comap _ _))

/-- Evaluating the absorbed transition kernel from an already absorbed state stays at `none`. -/
theorem trappedSisyphusStep_apply_none (q : unitInterval) (xT : ℕ → ℕ) (n : ℕ)
    {u : (_ : ↥(Finset.Iic n)) → Option ℕ} (hu : u ⟨n, Finset.mem_Iic.2 le_rfl⟩ = none) :
    trappedSisyphusStep q xT n u = Measure.dirac none := by
  rw [trappedSisyphusStep, Kernel.comap_apply, hu]
  rfl

/-- Evaluating the absorbed transition kernel from a surviving position `some k` gives the
Bernoulli step-or-reset distribution clipped by the next trap location. -/
theorem trappedSisyphusStep_apply_some (q : unitInterval) (xT : ℕ → ℕ) (n : ℕ)
    {u : (_ : ↥(Finset.Iic n)) → Option ℕ} {k : ℕ}
    (hu : u ⟨n, Finset.mem_Iic.2 le_rfl⟩ = some k) :
    trappedSisyphusStep q xT n u =
      ProbabilityTheory.bernoulliMeasure
        (if k + 1 < xT (n + 1) then some (k + 1) else none)
        (if 0 < xT (n + 1) then some 0 else none) q := by
  rw [trappedSisyphusStep, Kernel.comap_apply, hu]
  rfl

/-- Initial distribution on `Option ℕ` of the absorbed Sisyphus walk at time `0`: `some 0` if
`0 < xT 0`, and `none` otherwise. -/
@[expose]
noncomputable def trappedSisyphusInit (xT : ℕ → ℕ) : Measure (Option ℕ) :=
  if 0 < xT 0 then Measure.dirac (some 0) else Measure.dirac none

/-- Definitional expansion of `trappedSisyphusInit`. -/
theorem trappedSisyphusInit_def (xT : ℕ → ℕ) :
    trappedSisyphusInit xT = if 0 < xT 0 then Measure.dirac (some 0) else Measure.dirac none :=
  rfl

/-- `trappedSisyphusInit xT` is a probability measure on `Option ℕ`. -/
instance instIsProbabilityMeasureTrappedSisyphusInit (xT : ℕ → ℕ) :
    IsProbabilityMeasure (trappedSisyphusInit xT) := by
  rw [trappedSisyphusInit_def]
  split_ifs <;> infer_instance

/-- Canonical path law on `ℕ → Option ℕ` of the absorbed Sisyphus walk via Ionescu–Tulcea
(`ProbabilityTheory.Kernel.trajMeasure`). -/
@[expose]
noncomputable def trappedSisyphusTrajLaw (q : unitInterval) (xT : ℕ → ℕ) :
    Measure (ℕ → Option ℕ) :=
  ProbabilityTheory.Kernel.trajMeasure (trappedSisyphusInit xT) (trappedSisyphusStep q xT)

/-- Definitional expansion of `trappedSisyphusTrajLaw`. -/
theorem trappedSisyphusTrajLaw_def (q : unitInterval) (xT : ℕ → ℕ) :
    trappedSisyphusTrajLaw q xT =
      ProbabilityTheory.Kernel.trajMeasure (trappedSisyphusInit xT) (trappedSisyphusStep q xT) :=
  rfl

/-- `trappedSisyphusTrajLaw q xT` is a probability measure on `ℕ → Option ℕ`. -/
instance instIsProbabilityMeasureTrappedSisyphusTrajLaw (q : unitInterval) (xT : ℕ → ℕ) :
    IsProbabilityMeasure (trappedSisyphusTrajLaw q xT) := by
  rw [trappedSisyphusTrajLaw_def]
  infer_instance

private def absorbPath (xT : ℕ → ℕ) (x : ℕ → ℕ) (t : ℕ) : Option ℕ :=
  if ∀ s ≤ t, x s < xT s then some (x t) else none

private theorem measurable_absorbPath (xT : ℕ → ℕ) : Measurable (absorbPath xT) := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  have hcond : MeasurableSet {x : ℕ → ℕ | ∀ s ≤ t, x s < xT s} :=
    measurableSet_survivesUpTo xT t
  exact Measurable.ite hcond (Option.measurable_some.comp (measurable_pi_apply t)) measurable_const

private def absorbPrefix (xT : ℕ → ℕ) (n : ℕ) (u : (_ : ↥(Finset.Iic n)) → ℕ)
    (j : ↥(Finset.Iic n)) : Option ℕ :=
  if ∀ i : ↥(Finset.Iic n), i.1 ≤ j.1 → u i < xT i.1 then some (u j) else none

private theorem measurable_absorbPrefix (xT : ℕ → ℕ) (n : ℕ) : Measurable (absorbPrefix xT n) := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  have heq : {u : (_ : ↥(Finset.Iic n)) → ℕ | ∀ i : ↥(Finset.Iic n), i.1 ≤ j.1 → u i < xT i.1} =
      ⋂ i : ↥(Finset.Iic n), ⋂ (_ : i.1 ≤ j.1),
        (fun u : (_ : ↥(Finset.Iic n)) → ℕ ↦ u i) ⁻¹' {k | k < xT i.1} := by
    ext u
    simp
  have hcond : MeasurableSet
      {u : (_ : ↥(Finset.Iic n)) → ℕ | ∀ i : ↥(Finset.Iic n), i.1 ≤ j.1 → u i < xT i.1} := by
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      (Set.to_countable _).measurableSet.preimage (measurable_pi_apply i)
  exact Measurable.ite hcond (Option.measurable_some.comp (measurable_pi_apply j)) measurable_const

private def absorbNext (xT : ℕ → ℕ) (n : ℕ) (u : (_ : ↥(Finset.Iic n)) → ℕ) (y : ℕ) :
    Option ℕ :=
  if (∀ i : ↥(Finset.Iic n), u i < xT i.1) ∧ y < xT (n + 1) then some y else none

private theorem measurable_absorbNext (xT : ℕ → ℕ) (n : ℕ) :
    Measurable (Function.uncurry (absorbNext xT n)) := by
  have heq : {p : ((_ : ↥(Finset.Iic n)) → ℕ) × ℕ |
      (∀ i : ↥(Finset.Iic n), p.1 i < xT i.1) ∧ p.2 < xT (n + 1)} =
      (⋂ i : ↥(Finset.Iic n), (fun u : (_ : ↥(Finset.Iic n)) → ℕ ↦ u i) ⁻¹' {k | k < xT i.1}) ×ˢ
        {k | k < xT (n + 1)} := by
    ext p
    simp
  have hcond : MeasurableSet {p : ((_ : ↥(Finset.Iic n)) → ℕ) × ℕ |
      (∀ i : ↥(Finset.Iic n), p.1 i < xT i.1) ∧ p.2 < xT (n + 1)} := by
    rw [heq]
    refine (MeasurableSet.iInter fun i ↦ ?_).prod (Set.to_countable _).measurableSet
    exact (Set.to_countable _).measurableSet.preimage (measurable_pi_apply i)
  exact Measurable.ite hcond (Option.measurable_some.comp measurable_snd) measurable_const

private theorem frestrictLe_absorbPath (xT : ℕ → ℕ) (n : ℕ) (x : ℕ → ℕ) :
    Preorder.frestrictLe n (absorbPath xT x) = absorbPrefix xT n (Preorder.frestrictLe n x) := by
  funext j
  change absorbPath xT x j.1 = absorbPrefix xT n (Preorder.frestrictLe n x) j
  unfold absorbPath absorbPrefix
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 fun i hi ↦ h1 i.1 hi)
  · exact False.elim
      (h1 fun s hs ↦ h2 ⟨s, Finset.mem_Iic.2 (hs.trans (Finset.mem_Iic.1 j.2))⟩ hs)
  · rfl

private theorem absorbPath_succ (xT : ℕ → ℕ) (n : ℕ) (x : ℕ → ℕ) :
    absorbPath xT x (n + 1) = absorbNext xT n (Preorder.frestrictLe n x) (x (n + 1)) := by
  unfold absorbPath absorbNext
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨fun i ↦ h1 i.1 (Nat.le_succ_of_le (Finset.mem_Iic.1 i.2)),
      h1 (n + 1) le_rfl⟩ h2
  · refine absurd (fun s hs ↦ ?_) h1
    rcases Nat.le_succ_iff.1 hs with hle | rfl
    · exact h2.1 ⟨s, Finset.mem_Iic.2 hle⟩
    · exact h2.2
  · rfl

private theorem map_sisyphusKernel_absorbNext (q : unitInterval) (xT : ℕ → ℕ) (n : ℕ)
    (u : (_ : ↥(Finset.Iic n)) → ℕ) :
    (sisyphusKernel q (u ⟨n, Finset.mem_Iic.2 le_rfl⟩)).map (absorbNext xT n u) =
      trappedSisyphusStep q xT n (absorbPrefix xT n u) := by
  rw [trappedSisyphusStep, Kernel.comap_apply]
  by_cases hu : ∀ i : ↥(Finset.Iic n), u i < xT i.1
  · have hpref : absorbPrefix xT n u ⟨n, Finset.mem_Iic.2 le_rfl⟩ =
        some (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) := by
      simp [absorbPrefix, hu]
    have hfun : absorbNext xT n u = fun y ↦ if y < xT (n + 1) then some y else none := by
      ext y
      simp [absorbNext, hu]
    have hm1 : Measurable (fun y : ℕ ↦ if y < xT (n + 1) then some y else none) :=
      measurable_of_countable _
    rw [hpref, hfun, sisyphusKernel_apply, ProbabilityTheory.map_bernoulliMeasure' _ _ hm1]
    rfl
  · have hnot : ¬ ∀ i : ↥(Finset.Iic n), i.1 ≤ n → u i < xT i.1 := by
      intro h
      exact hu fun i ↦ h i (Finset.mem_Iic.1 i.2)
    have hpref : absorbPrefix xT n u ⟨n, Finset.mem_Iic.2 le_rfl⟩ = none := by
      rw [absorbPrefix, ite_eq_right hnot]
    have hfun : absorbNext xT n u = fun _ ↦ none := by
      ext y
      rw [absorbNext, ite_eq_right (fun h ↦ hu h.1)]
    rw [hpref, hfun, Measure.map_const, measure_univ, one_smul]
    rfl

private def finEquivIic (α : Type*) [MeasurableSpace α] (n : ℕ) :
    (Fin (n + 1) → α) ≃ᵐ ((_ : ↥(Finset.Iic n)) → α) where
  toFun w j := w ⟨j.1, Nat.lt_succ_iff.2 (Finset.mem_Iic.1 j.2)⟩
  invFun u i := u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

private noncomputable def sisyphusStepIic (q : unitInterval) (n : ℕ) :
    Kernel ((_ : ↥(Finset.Iic n)) → ℕ) ℕ :=
  (sisyphusKernel q).comap (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

private instance instIsMarkovKernelSisyphusStepIic (q : unitInterval) (n : ℕ) :
    IsMarkovKernel (sisyphusStepIic q n) :=
  inferInstanceAs (IsMarkovKernel ((sisyphusKernel q).comap _ _))

private theorem sisyphusPathLaw_map_frestrictLe_succ (q : unitInterval) (n : ℕ) :
    (sisyphusPathLaw q).map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) =
      ((sisyphusPathLaw q).map (Preorder.frestrictLe n)) ⊗ₘ sisyphusStepIic q n := by
  let e : (Fin (n + 1) → ℕ) ≃ᵐ ((_ : ↥(Finset.Iic n)) → ℕ) := finEquivIic ℕ n
  have hcomp : (fun x : ℕ → ℕ ↦ (Preorder.frestrictLe n x, x (n + 1))) =
      Prod.map e id ∘ (fun x : ℕ → ℕ ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) :=
    rfl
  have hk : (sisyphusKernel q).comap (fun w : Fin (n + 1) → ℕ ↦ w (Fin.last n))
      (measurable_pi_apply (Fin.last n)) = (sisyphusStepIic q n).comap e e.measurable :=
    rfl
  have hpe : Measurable (Prod.map (e : (Fin (n + 1) → ℕ) → ((_ : ↥(Finset.Iic n)) → ℕ))
      (id : ℕ → ℕ)) := e.measurable.prodMap measurable_id
  have hm : Measurable (fun x : ℕ → ℕ ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) := by
    fun_prop
  rw [hcomp, ← Measure.map_map hpe hm, sisyphusPathLaw_def,
    TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
    hk, Measure.map_prodMap_compProd_comap _ _ e.measurable,
    Measure.map_map e.measurable (by fun_prop)]
  rfl

private theorem map_compProd_eq_compProd {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (κ : Kernel α β) [IsMarkovKernel κ]
    (f : α → γ) (hf : Measurable f) (g : α → β → δ) (hg : Measurable (Function.uncurry g))
    (η : Kernel γ δ) [IsMarkovKernel η] (hfg : ∀ a, (κ a).map (g a) = η (f a)) :
    (ρ ⊗ₘ κ).map (fun p ↦ (f p.1, g p.1 p.2)) = (ρ.map f) ⊗ₘ η := by
  classical
  have hm : Measurable (fun p : α × β ↦ (f p.1, g p.1 p.2)) :=
    (hf.comp measurable_fst).prodMk hg
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hm (hs.prod ht), Measure.compProd_apply ((hs.prod ht).preimage hm),
    Measure.compProd_apply_prod hs ht,
    setLIntegral_map hs (η.measurable_coe ht) hf]
  have hpre : ∀ a, Prod.mk a ⁻¹' ((fun p : α × β ↦ (f p.1, g p.1 p.2)) ⁻¹' (s ×ˢ t)) =
      if f a ∈ s then g a ⁻¹' t else ∅ := by
    intro a
    ext b
    by_cases ha : f a ∈ s <;> simp [ha]
  have hind : (fun a ↦ κ a (Prod.mk a ⁻¹' ((fun p : α × β ↦ (f p.1, g p.1 p.2)) ⁻¹' (s ×ˢ t)))) =
      (f ⁻¹' s).indicator (fun a ↦ η (f a) t) := by
    ext a
    rw [hpre a]
    by_cases ha : f a ∈ s
    · have ha' : a ∈ f ⁻¹' s := ha
      have hga : Measurable (g a) := hg.comp (measurable_const.prodMk measurable_id)
      rw [ite_eq_left ha, Set.indicator_of_mem ha', ← Measure.map_apply hga ht, hfg a]
    · have ha' : a ∉ f ⁻¹' s := ha
      rw [ite_eq_right ha, Set.indicator_of_notMem ha', measure_empty]
  rw [hind, lintegral_indicator (hs.preimage hf)]

private def frestrictSuccEquiv (α : Type*) [MeasurableSpace α] (n : ℕ) :
    ((_ : ↥(Finset.Iic (n + 1))) → α) ≃ᵐ ((_ : ↥(Finset.Iic n)) → α) × α where
  toFun u :=
    (fun i ↦ u ⟨i.1, Finset.mem_Iic.2 (Nat.le_succ_of_le (Finset.mem_Iic.1 i.2))⟩,
      u ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩)
  invFun p i := if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.2 h⟩ else p.2
  left_inv u := by
    ext i
    dsimp
    split_ifs with h
    · rfl
    · have hi : i.1 = n + 1 := by
        have := Finset.mem_Iic.1 i.2
        omega
      congr 1
      ext
      exact hi.symm
  right_inv p := by
    refine Prod.ext (funext fun i ↦ dite_eq_left (Finset.mem_Iic.1 i.2))
      (dite_eq_right (Nat.not_succ_le_self n))
  measurable_toFun :=
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    dsimp
    split_ifs <;> fun_prop

private theorem map_absorbPath_sisyphusPathLaw (q : unitInterval) (xT : ℕ → ℕ) :
    (sisyphusPathLaw q).map (absorbPath xT) = trappedSisyphusTrajLaw q xT := by
  have hfrestrict : ∀ n, ((sisyphusPathLaw q).map (absorbPath xT)).map (Preorder.frestrictLe n) =
      (trappedSisyphusTrajLaw q xT).map (Preorder.frestrictLe n) := by
    intro n
    induction n with
    | zero =>
      have hl : (Preorder.frestrictLe 0 ∘ absorbPath xT) =
          (fun k ↦ (MeasurableEquiv.piUnique
            (fun _ : ↥(Finset.Iic 0) ↦ Option ℕ)).symm
            (if k < xT 0 then some k else none)) ∘ (fun x : ℕ → ℕ ↦ x 0) := by
        ext x i
        have hi : i = ⟨0, Finset.mem_Iic.2 le_rfl⟩ := by
          ext
          exact Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 i.2)
        subst hi
        simp [absorbPath, MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
      have hm0 : Measurable (fun k : ℕ ↦ (MeasurableEquiv.piUnique
          (fun _ : ↥(Finset.Iic 0) ↦ Option ℕ)).symm
          (if k < xT 0 then some k else none)) :=
        (MeasurableEquiv.measurable _).comp (Measurable.ite
          (Set.to_countable _).measurableSet Option.measurable_some measurable_const)
      rw [Measure.map_map (Preorder.measurable_frestrictLe 0) (measurable_absorbPath xT), hl,
        ← Measure.map_map hm0 (measurable_pi_apply 0), sisyphusPathLaw_map_eval_zero,
        Measure.map_dirac' hm0 0]
      rw [trappedSisyphusTrajLaw_def, Kernel.trajMeasure,
        Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
        trappedSisyphusInit_def]
      split_ifs with h0
      · rw [Measure.map_dirac' (MeasurableEquiv.measurable _) _]
      · rw [Measure.map_dirac' (MeasurableEquiv.measurable _) _]
    | succ n ih =>
      let e := frestrictSuccEquiv (Option ℕ) n
      suffices h : (((sisyphusPathLaw q).map (absorbPath xT)).map
          (Preorder.frestrictLe (n + 1))).map e =
          ((trappedSisyphusTrajLaw q xT).map (Preorder.frestrictLe (n + 1))).map e by
        have := congrArg (Measure.map e.symm) h
        simpa only [Measure.map_map e.symm.measurable e.measurable,
          MeasurableEquiv.symm_comp_self, Measure.map_id] using this
      have hleft : ∀ ρ : Measure (ℕ → Option ℕ),
          (ρ.map (Preorder.frestrictLe (n + 1))).map e =
            ρ.map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) := by
        intro ρ
        rw [Measure.map_map e.measurable (Preorder.measurable_frestrictLe (n + 1))]
        rfl
      have hpair_opt : Measurable (fun ω : ℕ → Option ℕ ↦ (Preorder.frestrictLe n ω, ω (n + 1))) :=
        by fun_prop
      have hpair_nat : Measurable (fun x : ℕ → ℕ ↦ (Preorder.frestrictLe n x, x (n + 1))) := by
        fun_prop
      rw [hleft, hleft, trappedSisyphusTrajLaw_def,
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        ← trappedSisyphusTrajLaw_def, ← ih, Measure.map_map hpair_opt (measurable_absorbPath xT)]
      have hcomp : (fun ω : ℕ → Option ℕ ↦ (Preorder.frestrictLe n ω, ω (n + 1))) ∘ absorbPath xT =
          (fun p : ((_ : ↥(Finset.Iic n)) → ℕ) × ℕ ↦
            (absorbPrefix xT n p.1, absorbNext xT n p.1 p.2)) ∘
            (fun x : ℕ → ℕ ↦ (Preorder.frestrictLe n x, x (n + 1))) := by
        ext x
        · simp [frestrictLe_absorbPath]
        · simp [absorbPath_succ]
      have hm1 : Measurable (fun p : ((_ : ↥(Finset.Iic n)) → ℕ) × ℕ ↦
          (absorbPrefix xT n p.1, absorbNext xT n p.1 p.2)) :=
        ((measurable_absorbPrefix xT n).comp measurable_fst).prodMk (measurable_absorbNext xT n)
      rw [hcomp, ← Measure.map_map hm1 hpair_nat, sisyphusPathLaw_map_frestrictLe_succ,
        map_compProd_eq_compProd _ _ (absorbPrefix xT n) (measurable_absorbPrefix xT n)
          (absorbNext xT n) (measurable_absorbNext xT n) (trappedSisyphusStep q xT n)
          (map_sisyphusKernel_absorbNext q xT n),
        Measure.map_map (measurable_absorbPrefix xT n) (Preorder.measurable_frestrictLe n),
        Measure.map_map (Preorder.measurable_frestrictLe n) (measurable_absorbPath xT)]
      congr 2
      funext x j
      exact (congrFun (frestrictLe_absorbPath xT n x) j).symm
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
  have hcomp : TauCeti.Probability.prefixProj (Option ℕ) n =
      (fun (u : (_ : ↥(Finset.Iic n)) → Option ℕ) (i : Fin n) ↦
        u ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt i.2)⟩) ∘ Preorder.frestrictLe n :=
    rfl
  have hproj : Measurable (fun (u : (_ : ↥(Finset.Iic n)) → Option ℕ) (i : Fin n) ↦
      u ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt i.2)⟩) := by
    fun_prop
  rw [hcomp, ← Measure.map_map hproj (Preorder.measurable_frestrictLe n),
    ← Measure.map_map hproj (Preorder.measurable_frestrictLe n), hfrestrict n]

/-- The surviving population mass at position `k` at time `t` equals the probability that the
absorbed Ionescu–Tulcea chain on `Option ℕ` occupies `some k` at time `t`. -/
theorem popAt_eq_trappedSisyphusTrajLaw (q : unitInterval) (xT : ℕ → ℕ) (t k : ℕ) :
    popAt q xT t k = (trappedSisyphusTrajLaw q xT).real {ω | ω t = some k} := by
  have hmeas : MeasurableSet ({ω : ℕ → Option ℕ | ω t = some k}) := by
    have hsome : MeasurableSet ({some k} : Set (Option ℕ)) := by
      simpa using Option.measurableEmbedding_some.measurableSet_image.2
        (measurableSet_singleton k)
    exact hsome.preimage (measurable_pi_apply t)
  have hpre : absorbPath xT ⁻¹' {ω : ℕ → Option ℕ | ω t = some k} =
      {x | survivesUpTo xT t x ∧ x t = k} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, absorbPath, survivesUpTo_def]
    by_cases hx : ∀ s ≤ t, x s < xT s
    · rw [ite_eq_left hx, Option.some.injEq]
      exact ⟨fun h ↦ ⟨hx, h⟩, And.right⟩
    · rw [ite_eq_right hx]
      exact ⟨fun h ↦ (by simp at h), fun h ↦ absurd h.1 hx⟩
  rw [← map_absorbPath_sisyphusPathLaw,
    map_measureReal_apply (measurable_absorbPath xT) hmeas, hpre, popAt_def]

/-- The total surviving population mass up to time `t` equals the probability that the absorbed
Ionescu–Tulcea chain on `Option ℕ` remains unabsorbed (`isSome`) at time `t`. -/
theorem totalPop_eq_trappedSisyphusTrajLaw (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    totalPop q xT t = (trappedSisyphusTrajLaw q xT).real {ω | (ω t).isSome} := by
  have hmeas : MeasurableSet ({ω : ℕ → Option ℕ | (ω t).isSome}) := by
    have hsome : MeasurableSet {a : Option ℕ | a.isSome} := by
      have : {a : Option ℕ | a.isSome} = ({none} : Set (Option ℕ))ᶜ := by
        ext a
        cases a <;> simp
      rw [this]
      exact Option.measurableSet_none.compl
    exact hsome.preimage (measurable_pi_apply t)
  have hpre : absorbPath xT ⁻¹' {ω : ℕ → Option ℕ | (ω t).isSome} =
      {x | survivesUpTo xT t x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, absorbPath, survivesUpTo_def]
    by_cases hx : ∀ s ≤ t, x s < xT s
    · rw [ite_eq_left hx]
      exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
    · rw [ite_eq_right hx]
      exact ⟨fun h ↦ (by simp at h), fun h ↦ absurd h hx⟩
  rw [← map_absorbPath_sisyphusPathLaw,
    map_measureReal_apply (measurable_absorbPath xT) hmeas, hpre, totalPop_def]

/-- The survival probability at time `t` equals the non-absorption probability of the canonical
absorbed Ionescu–Tulcea chain on `Option ℕ`. -/
theorem survivalProb_eq_trappedSisyphusTrajLaw (q : unitInterval) (xT : ℕ → ℕ) (t : ℕ) :
    survivalProb q xT t = (trappedSisyphusTrajLaw q xT).real {ω | (ω t).isSome} :=
  totalPop_eq_trappedSisyphusTrajLaw q xT t

end Papers.arxiv_2503_08171
