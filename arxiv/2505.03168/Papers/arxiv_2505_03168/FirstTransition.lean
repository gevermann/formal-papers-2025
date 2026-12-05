module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter W. Glynn, Zeyu Zheng, "Approximation
   of Markov chain expectations and the key role of stationary distribution convergence",
   arXiv:2505.03168, https://arxiv.org/abs/2505.03168, DOI:
   https://doi.org/10.1017/jpr.2026.10093. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03168.CountableInterchange
public import PaperLib.Probability.MarkovChain.PositiveRecurrence

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# First Transition Expectations, Bellman System, and Cylinder Convergence

Formalizes Sections 3.1–3.2 of Peter W. Glynn and Zeyu Zheng, *Approximation of Markov Chain
Expectations and the Key Role of Stationary Distribution Convergence* (`arXiv:2505.03168`,
`main_in_template.tex`, lines 437–530), under standard Lean axioms.
Convergence limits (Theorem 2, Proposition 3, Eq. `(3.9)`, and the countable `ℕ` benchmark) are
formalized in `Papers.arxiv_2505_03168.FirstTransitionLimits`.

## Source correspondence (`arXiv:2505.03168v1`, Sections 3.1–3.2)

* Lines 441–460 (Eqs. `(3.1)`–`(3.2)` & special cases): `firstExitTime`, `discountedStepMatrix`,
  `firstTransitionPathReward`, `firstTransitionExpectation`,
  `firstTransitionExpectation_of_notMem`, `firstTransitionExpectation_eq_bellman`,
  `firstTransitionExpectation_le_of_bellman`, `firstTransitionExpectation_univ_const`,
  `firstTransitionExpectation_of_eq_zero_on_mem`, `firstTransitionExpectation_zero_indicator_one`,
  `firstTransitionExpectation_zero_one`.
* Lines 461–530 (Cylinder TV convergence & excursion renewal Eqs. `(3.3)`–`(3.8)`):
  `tendsto_tvDist_map_prefix`, `tendsto_tvDist_map_firstTransitionPathReward`, `firstReturnTime`,
  `excursionReward`, `excursionDiscount`, `firstTransitionExpectation_eq_excursion_add`,
  `firstTransitionExpectation_eq_tsum_excursion`, `firstTransitionExpectation_eq_inv_one_sub_mul`,
  `firstTransitionExpectation_toReal_eq_div`, `excursionDiscount_eq_one_and_pos_of_eq_top`.

## Formalization notes

* `main_in_template.tex`, Section 3, line 457 (`arXiv:2505.03168v1`):
  Setting `α = 0` and `r = e` (`fun _ ↦ 1`) in Eq. `(3.1)` gives `E_{n,x}[T] + P_{n,x}(T < ∞)`
  (`firstTransitionExpectation_zero_one`) rather than `E_{n,x}[T]`, because the sum includes
  `j = T`. On the 2-state flip chain on `Bool` with `C = {true}`
  (`exists_markovKernel_meanHittingTime_ne_firstTransitionExpectation`), `E_{true}[T] = 1 ≠ 2` and
  `E_{false}[T] = 0 ≠ 1`. The exact reward recovering `E_{n,x}[T]` is `r = C.indicator 1`
  (`firstTransitionExpectation_zero_indicator_one`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_03168

private lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) : ∑' j, f j = f 0 + ∑' i, f (i + 1) := by
  simpa using (CompleteLattice.summable (f := fun n ↦ f (n + 1))).sum_add_tsum_nat_add'.symm

/-- On a countable measurable space with finite measure `μ` and nonnegative integrable `w`,
`∫⁻ y, ENNReal.ofReal (w y) ∂μ = ENNReal.ofReal (∑' y, μ.real {y} * w y)`. -/
theorem lintegral_ofReal_eq_ofReal_tsum {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsFiniteMeasure μ] {w : S → ℝ}
    (hw_nn : ∀ y, 0 ≤ w y) (hw_sum : Summable (fun y ↦ μ.real {y} * w y)) :
    ∫⁻ y, ENNReal.ofReal (w y) ∂μ = ENNReal.ofReal (∑' y, μ.real {y} * w y) := by
  rw [lintegral_countable', ENNReal.ofReal_tsum_of_nonneg
    (fun y ↦ mul_nonneg measureReal_nonneg (hw_nn y)) hw_sum]
  exact tsum_congr fun y ↦ by
    rw [mul_comm, ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Measurability of the canonical-process hitting time `hittingAfter (fun n w ↦ w n) A m`. -/
theorem measurable_hittingAfter_coord {S : Type*} [MeasurableSpace S] {A : Set S}
    (hA : MeasurableSet A) (m : ℕ) : Measurable (hittingAfter (fun n (w : ℕ → S) ↦ w n) A m) :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter hA).measurable'

/-- Coordinate projection `ω ↦ (ω 0, ..., ω m)` from path space `ℕ → S` to `Fin (m + 1) → S`. -/
def prefixProj {S : Type*} (m : ℕ) (w : ℕ → S) (i : Fin (m + 1)) : S := w i.1

theorem prefixProj_def {S : Type*} (m : ℕ) :
    prefixProj (S := S) m = fun w (i : Fin (m + 1)) ↦ w i.1 := by rfl

@[simp, grind =]
theorem prefixProj_apply {S : Type*} (m : ℕ) (w : ℕ → S) (i : Fin (m + 1)) :
    prefixProj m w i = w i.1 := by rfl

/-- Measurability of the finite-horizon path projection `prefixProj m`. -/
theorem measurable_prefixProj {S : Type*} [MeasurableSpace S] (m : ℕ) :
    Measurable (prefixProj (S := S) m) := Measurable.of_eval fun i ↦ measurable_pi_apply i.1

private lemma markovChainLaw_map_prefix_real {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Kernel S S) [IsMarkovKernel Q] (x : S) (m : ℕ)
    (v : Fin (m + 1) → S) :
    ((markovChainLaw (Measure.dirac x) Q).map (prefixProj m)).real {v} =
      (Measure.dirac x).real {v 0} * ∏ i : Fin m, (Q (v i.castSucc)).real {v i.succ} := by
  change ((Measure.map (fun w (i : Fin (m + 1)) ↦ w i.1)
    (markovChainLaw (Measure.dirac x) Q)) {v}).toReal = _
  simp [Measure.real, markovChainLaw_map_prefix_apply_singleton, ENNReal.toReal_prod]

/-- Entrywise convergence of Markov transition kernels implies pointwise convergence of
finite-horizon cylinder probabilities under `markovChainLaw (Measure.dirac x)`. -/
theorem tendsto_markovChainLaw_map_prefix_singleton {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (x : S) (m : ℕ) (v : Fin (m + 1) → S) :
    Tendsto (fun n ↦ ((markovChainLaw (Measure.dirac x) (P n)).map (prefixProj m)).real {v})
      atTop (𝓝 (((markovChainLaw (Measure.dirac x) P_inf).map (prefixProj m)).real {v})) := by
  simp_rw [markovChainLaw_map_prefix_real]
  exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ ↦ h1 (v i.castSucc) (v i.succ))

/-! ### 1. First Transition Expectations, Bellman System, Special Cases, and Hitting-Time Repair -/
section BellmanAndSpecialCases
variable {S : Type*}

/-- First hitting time `inf {n ≥ 0 : ω n ∈ Cᶜ}` of `Cᶜ` on path space `ℕ → S`. -/
def firstExitTime (C : Set S) (ω : ℕ → S) : WithTop ℕ :=
  hittingAfter (fun n (w : ℕ → S) ↦ w n) Cᶜ 0 ω
theorem firstExitTime_def (C : Set S) :
    firstExitTime C = hittingAfter (fun n (w : ℕ → S) ↦ w n) Cᶜ 0 := by rfl
@[simp, grind =] theorem firstExitTime_apply (C : Set S) (ω : ℕ → S) :
    firstExitTime C ω = hittingAfter (fun n (w : ℕ → S) ↦ w n) Cᶜ 0 ω := by rfl

/-- Cumulative `α`-discounted reward along a trajectory up to `firstExitTime C ω`. -/
def firstTransitionPathReward (C : Set S) (α r : S → ℝ) (ω : ℕ → S) : ℝ≥0∞ :=
  ∑' j : ℕ, if (j : WithTop ℕ) ≤ firstExitTime C ω then
    ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j)) else 0
theorem firstTransitionPathReward_def (C : Set S) (α r : S → ℝ) :
    firstTransitionPathReward C α r = fun ω ↦ ∑' j : ℕ, if (j : WithTop ℕ) ≤ firstExitTime C ω then
      ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j)) else 0 := by rfl
@[simp, grind =] theorem firstTransitionPathReward_apply (C : Set S) (α r : S → ℝ) (ω : ℕ → S) :
    firstTransitionPathReward C α r ω = ∑' j : ℕ, if (j : WithTop ℕ) ≤ firstExitTime C ω then
      ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j)) else 0 := by rfl

/-- When the continuation region is `Set.univ`, `firstExitTime Set.univ` is identically `⊤`. -/
theorem firstExitTime_univ (ω : ℕ → S) : firstExitTime (Set.univ : Set S) ω = ⊤ := by
  simp [firstExitTime_apply]

/-- `n ≤ firstExitTime C ω` holds iff `ω k ∈ C` for every `k < n`. -/
theorem coe_le_firstExitTime_iff {C : Set S} {ω : ℕ → S} {n : ℕ} :
    (n : WithTop ℕ) ≤ firstExitTime C ω ↔ ∀ k < n, ω k ∈ C := by
  rw [firstExitTime_apply, Nat.cast_withTop, ← not_lt, hittingAfter_lt_iff]; simp

private lemma firstExitTime_of_notMem_zero {C : Set S} {ω : ℕ → S} (h0 : ω 0 ∉ C) :
    firstExitTime C ω = 0 :=
  le_antisymm (hittingAfter_le_of_mem (Nat.zero_le 0) h0) (le_hittingAfter ω)

private def truncFirstTransitionReward (N : ℕ) (C : Set S) (α r : S → ℝ) (ω : ℕ → S) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range N, if (j : WithTop ℕ) ≤ firstExitTime C ω then
    ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j)) else 0

private lemma truncFirstTransitionReward_succ_of_mem_zero {N : ℕ} {C : Set S} {α r : S → ℝ}
    {ω : ℕ → S} (h0 : ω 0 ∈ C) :
    truncFirstTransitionReward (N + 1) C α r ω = ENNReal.ofReal (r (ω 0)) +
      ENNReal.ofReal (Real.exp (-α (ω 0))) * truncFirstTransitionReward N C α r (shift S ω) := by
  have h0_le : (0 : WithTop ℕ) ≤ hittingAfter (fun n (w : ℕ → S) ↦ w n) Cᶜ 0 ω := le_hittingAfter ω
  unfold truncFirstTransitionReward; rw [Finset.sum_range_succ', add_comm]
  simp only [Nat.cast_zero, firstExitTime_apply, h0_le, ↓reduceIte, Finset.range_zero,
    Finset.sum_empty, neg_zero, Real.exp_zero, one_mul]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : ((j + 1 : ℕ) : WithTop ℕ) ≤ firstExitTime C ω ↔
      (j : WithTop ℕ) ≤ firstExitTime C (shift S ω) := by
    simp only [coe_le_firstExitTime_iff]
    refine ⟨fun h k hk ↦ by simpa [shift_iterate_apply 1 k ω] using h (k + 1) (Nat.succ_lt_succ hk),
      fun h k hk ↦ ?_⟩
    rcases k with _ | k
    · exact h0
    · simpa [shift_iterate_apply 1 k ω] using h k (Nat.lt_of_succ_lt_succ hk)
  simp only [firstExitTime_apply, Nat.cast_add, Nat.cast_one] at hiff ⊢; simp only [hiff]; split_ifs
  · rw [Finset.sum_range_succ', add_comm _ (α (ω 0)), neg_add, Real.exp_add, mul_assoc,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]; congr 2
  · simp

private lemma truncFirstTransitionReward_add_of_forall_mem {m N : ℕ} {C : Set S} {α r : S → ℝ}
    {ω : ℕ → S} (hm : ∀ k < m, ω k ∈ C) :
    truncFirstTransitionReward (m + N) C α r ω =
      (∑ j ∈ Finset.range m,
        ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j))) +
        ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range m, α (ω k))) *
          truncFirstTransitionReward N C α r ((shift S)^[m] ω) := by
  induction m generalizing ω with
  | zero => simp [truncFirstTransitionReward]
  | succ m ih =>
    have hsh : ∀ k < m, shift S ω k ∈ C := fun k hk ↦ by
      simpa [shift_iterate_apply 1 k ω] using hm (k + 1) (Nat.succ_lt_succ hk)
    rw [Nat.succ_add, truncFirstTransitionReward_succ_of_mem_zero (hm 0 (Nat.zero_lt_succ m)),
      ih hsh, mul_add, ← add_assoc, Function.iterate_succ_apply, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← neg_add]
    have hα0 : ∑ k ∈ Finset.range m, α (shift S ω k) = ∑ k ∈ Finset.range m, α (ω (k + 1)) := rfl
    rw [hα0, Finset.sum_range_succ' (fun k ↦ α (ω k)) m, add_comm (α (ω 0))]
    congr 1; rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hαj : ∑ k ∈ Finset.range j, α (shift S ω k) = ∑ k ∈ Finset.range j, α (ω (k + 1)) := rfl
      have hrj : shift S ω j = ω (j + 1) := rfl
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add, ← neg_add, hαj,
        Finset.sum_range_succ' (fun k ↦ α (ω k)) j, add_comm (α (ω 0)), hrj]
    · simp

private lemma firstTransitionPathReward_eq_sum_add_shift {m : ℕ} {C : Set S} {α r : S → ℝ}
    {ω : ℕ → S} (hm : ∀ k < m, ω k ∈ C) :
    firstTransitionPathReward C α r ω =
      (∑ j ∈ Finset.range m,
        ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j))) +
        ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range m, α (ω k))) *
          firstTransitionPathReward C α r ((shift S)^[m] ω) := by
  have hiSup : ∀ w, firstTransitionPathReward C α r w = ⨆ N, truncFirstTransitionReward N C α r w :=
    fun _ ↦ by rw [firstTransitionPathReward_def]; exact ENNReal.tsum_eq_iSup_nat
  rw [hiSup ω, hiSup ((shift S)^[m] ω), ENNReal.mul_iSup, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun N ↦ ?_)
  · refine (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N m))).trans ?_
    change truncFirstTransitionReward (m + N) C α r ω ≤ _
    rw [truncFirstTransitionReward_add_of_forall_mem hm]
    exact le_iSup (fun K ↦ _ + _ * truncFirstTransitionReward K C α r ((shift S)^[m] ω)) N
  · rw [← truncFirstTransitionReward_add_of_forall_mem hm]
    exact le_iSup (fun K ↦ truncFirstTransitionReward K C α r ω) (m + N)

section MeasurableKernel
variable [MeasurableSpace S]

/-- Discounted one-step transition matrix `exp(-α x) * Q x {y}` for kernel `Q` and rate `α`. -/
def discountedStepMatrix (Q : Kernel S S) (α : S → ℝ) (x y : S) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-α x)) * Q x {y}
theorem discountedStepMatrix_def (Q : Kernel S S) (α : S → ℝ) :
    discountedStepMatrix Q α = fun x y ↦ ENNReal.ofReal (Real.exp (-α x)) * Q x {y} := by rfl
@[simp, grind =] theorem discountedStepMatrix_apply (Q : Kernel S S) (α : S → ℝ) (x y : S) :
    discountedStepMatrix Q α x y = ENNReal.ofReal (Real.exp (-α x)) * Q x {y} := by rfl

/-- Extended first transition expectation `∫⁻ ω, firstTransitionPathReward C α r ω ∂P_x`. -/
def firstTransitionExpectation (Q : Kernel S S) [IsMarkovKernel Q] (C : Set S) (α r : S → ℝ)
    (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, firstTransitionPathReward C α r ω ∂markovChainLaw (Measure.dirac x) Q
theorem firstTransitionExpectation_def (Q : Kernel S S) [IsMarkovKernel Q] (C : Set S)
    (α r : S → ℝ) : firstTransitionExpectation Q C α r = fun x ↦
      ∫⁻ ω, firstTransitionPathReward C α r ω ∂markovChainLaw (Measure.dirac x) Q := by rfl
@[simp, grind =] theorem firstTransitionExpectation_apply (Q : Kernel S S) [IsMarkovKernel Q]
    (C : Set S) (α r : S → ℝ) (x : S) : firstTransitionExpectation Q C α r x =
      ∫⁻ ω, firstTransitionPathReward C α r ω ∂markovChainLaw (Measure.dirac x) Q := by rfl

/-- Infinite-horizon constant-rate discounted reward (`C = Set.univ`, `α = fun _ ↦ α₀`). -/
theorem firstTransitionExpectation_univ_const (Q : Kernel S S) [IsMarkovKernel Q] (α₀ : ℝ)
    (r : S → ℝ) (x : S) :
    firstTransitionExpectation Q Set.univ (fun _ ↦ α₀) r x =
      ∫⁻ ω, (∑' j : ℕ, ENNReal.ofReal (Real.exp (-(j : ℝ) * α₀) * r (ω j)))
        ∂markovChainLaw (Measure.dirac x) Q := by
  rw [firstTransitionExpectation_apply]; congr 1; ext ω; rw [firstTransitionPathReward_apply]
  exact tsum_congr fun _ ↦ by simp [neg_mul]

/-- Series representation `∑' j, if j < t then 1 else 0 = ENat.toENNReal t` on `WithTop ℕ`. -/
theorem tsum_lt_withTop_one : ∀ t : WithTop ℕ,
    (∑' j : ℕ, if (j : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0) = ENat.toENNReal t
  | ⊤ => by
    have h1 : (fun j : ℕ ↦ if (j : WithTop ℕ) < (⊤ : WithTop ℕ) then (1 : ℝ≥0∞) else 0) =
        fun _ ↦ 1 := funext fun j ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (Nat.cast_withTop j ▸ WithTop.coe_lt_top j) h
    exact (congrArg tsum h1).trans
      ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).trans ENat.toENNReal_top.symm)
  | (m : ℕ) =>
    (tsum_eq_sum (s := Finset.range m) fun j hj ↦ ite_eq_right_iff.mpr fun hlt ↦ False.elim
      (hj (Finset.mem_range.mpr (WithTop.coe_lt_coe.mp (Nat.cast_withTop j ▸ hlt))))).trans <|
      (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun j hj ↦ ite_eq_left_iff.mpr fun hnot ↦
        False.elim (hnot (Nat.cast_withTop j ▸ WithTop.coe_lt_coe.mpr
          (Finset.mem_range.mp hj)))).trans <| by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; rfl

/-- Sharp mean hitting time formula: `α = 0`, `r = C.indicator 1` yield `E_x[firstExitTime C]`. -/
theorem firstTransitionExpectation_zero_indicator_one (Q : Kernel S S) [IsMarkovKernel Q]
    (C : Set S) (x : S) :
    firstTransitionExpectation Q C 0 (C.indicator 1) x =
      ∫⁻ ω, ENat.toENNReal (firstExitTime C ω) ∂markovChainLaw (Measure.dirac x) Q := by
  rw [firstTransitionExpectation_apply]; congr 1; ext ω
  rw [firstTransitionPathReward_apply, ← tsum_lt_withTop_one (firstExitTime C ω)]
  refine tsum_congr fun j ↦ ?_
  by_cases hlt : (j : WithTop ℕ) < firstExitTime C ω
  · have hjC : ω j ∈ C := Classical.not_not.mp (notMem_of_lt_hittingAfter hlt (Nat.zero_le j))
    have hle : (j : WithTop ℕ) ≤ firstExitTime C ω := hlt.le
    simp only [firstExitTime_apply] at hlt hle ⊢; simp [hlt, hle, hjC]
  · by_cases hle : (j : WithTop ℕ) ≤ firstExitTime C ω
    · have heq : firstExitTime C ω = (j : WithTop ℕ) := le_antisymm (not_lt.mp hlt) hle
      have hne : hittingAfter (fun n (w : ℕ → S) ↦ w n) Cᶜ 0 ω ≠ ⊤ := by
        rw [← firstExitTime_apply, heq]; exact WithTop.coe_ne_top
      have hmem : ω (hittingAfter (fun n (w : ℕ → S) ↦ w n) Cᶜ 0 ω).untopA ∈ Cᶜ :=
        hittingAfter_mem_set_of_ne_top hne
      have huntop : (hittingAfter (fun n (w : ℕ → S) ↦ w n) Cᶜ 0 ω).untopA = j := by
        rw [← firstExitTime_apply, heq]; rfl
      rw [huntop] at hmem; simp only [firstExitTime_apply] at hlt hle ⊢
      simp [hlt, hle, Set.indicator_of_notMem hmem]
    · simp only [firstExitTime_apply] at hlt hle ⊢; simp [hlt, hle]

/-- Terminal hitting reward when `r` vanishes on `C`. -/
theorem firstTransitionExpectation_of_eq_zero_on_mem (Q : Kernel S S) [IsMarkovKernel Q]
    {C : Set S} (α : S → ℝ) {r : S → ℝ} (hr : ∀ y ∈ C, r y = 0) (x : S) :
    firstTransitionExpectation Q C α r x =
      ∫⁻ ω, {w | firstExitTime C w ≠ ⊤}.indicator (fun w ↦
        ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range (firstExitTime C w).untopA, α (w k)) *
          r (w (firstExitTime C w).untopA))) ω ∂markovChainLaw (Measure.dirac x) Q := by
  rw [firstTransitionExpectation_apply]; congr 1; ext ω; rw [firstTransitionPathReward_apply]
  by_cases htop : firstExitTime C ω = ⊤
  · have hall : ∀ j : ℕ, ω j ∈ C := fun j ↦
      Classical.not_not.mp (hittingAfter_eq_top_iff.mp htop j (Nat.zero_le j))
    rw [Set.indicator_of_notMem (not_not.mpr htop)]; simp [fun j ↦ hr (ω j) (hall j)]
  · rw [Set.indicator_of_mem (show ω ∈ {w : ℕ → S | firstExitTime C w ≠ ⊤} from htop)]
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
    have huntop : (firstExitTime C ω).untopA = m := by rw [← hm]; rfl
    rw [huntop, tsum_eq_single m fun j hj ↦ ?_]
    · simp only [firstExitTime_apply] at hm ⊢; rw [← hm, Nat.cast_withTop]; simp
    · by_cases hjm : j < m
      · simp [hr (ω j) (Classical.not_not.mp
          (notMem_of_lt_hittingAfter (hm ▸ WithTop.coe_lt_coe.mpr hjm) (Nat.zero_le j)))]
      · have hnotle : ¬ ((j : WithTop ℕ) ≤ firstExitTime C ω) := by
          rw [Nat.cast_withTop, ← hm, WithTop.coe_le_coe]; omega
        simp only [firstExitTime_apply] at hnotle ⊢; simp [hnotle]

/-- Outside `C`, `firstTransitionExpectation Q C α r x` equals `ENNReal.ofReal (r x)`. -/
theorem firstTransitionExpectation_of_notMem [MeasurableSingletonClass S] (Q : Kernel S S)
    [IsMarkovKernel Q] {C : Set S} (α r : S → ℝ) {x : S} (hx : x ∉ C) :
    firstTransitionExpectation Q C α r x = ENNReal.ofReal (r x) := by
  rw [firstTransitionExpectation_apply]
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) Q,
      firstTransitionPathReward C α r ω = ENNReal.ofReal (r x) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (κ := Q) x] with ω hω
    have hT := firstExitTime_of_notMem_zero (C := C) (hω ▸ hx)
    rw [firstTransitionPathReward_apply, hT, tsum_eq_single 0 fun j hj ↦ by simp [hj], hω]; simp
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

section CountableBellman
variable [Countable S] [MeasurableSingletonClass S]

private lemma measurable_exp_sum_mul (α r : S → ℝ) (j : ℕ) :
    Measurable fun ω : ℕ → S ↦
      ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j)) :=
  ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp (Measurable.neg
    (Finset.measurable_sum _ fun k _ ↦ (measurable_of_countable α).comp
      (measurable_pi_apply k)))).mul ((measurable_of_countable r).comp (measurable_pi_apply j)))

private lemma measurable_firstTransitionPathReward (C : Set S) (α r : S → ℝ) :
    Measurable (firstTransitionPathReward C α r) :=
  Measurable.tsum fun j ↦ Measurable.ite
    (measurableSet_Ici.preimage (measurable_hittingAfter_coord MeasurableSet.of_discrete 0))
    (measurable_exp_sum_mul α r j) measurable_const

private lemma measurable_truncFirstTransitionReward (N : ℕ) (C : Set S) (α r : S → ℝ) :
    Measurable (truncFirstTransitionReward N C α r) :=
  Finset.measurable_sum _ fun j _ ↦ Measurable.ite
    (measurableSet_Ici.preimage (measurable_hittingAfter_coord MeasurableSet.of_discrete 0))
    (measurable_exp_sum_mul α r j) measurable_const

private lemma lintegral_shift_markovChainLaw_dirac (Q : Kernel S S) [IsMarkovKernel Q] (x : S)
    {f : (ℕ → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (shift S ω) ∂markovChainLaw (Measure.dirac x) Q =
      ∑' y : S, Q x {y} * ∫⁻ w, f w ∂markovChainLaw (Measure.dirac y) Q := by
  have hmap := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) Q 1
  simp only [Function.iterate_one, pow_one, Measure.dirac_bind (Kernel.measurable Q)] at hmap
  have hm1 : Measurable (shift S) := by
    simpa only [Function.iterate_one] using measurable_shift_iterate 1
  rw [← lintegral_map hf hm1, hmap, Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind Q.markovChainKernel.measurable.aemeasurable hf.aemeasurable,
    lintegral_countable']
  exact tsum_congr fun y ↦ by rw [Kernel.markovChainKernel_apply, mul_comm]

/-- First-step Bellman equation for `firstTransitionExpectation` at states `x ∈ C`. -/
theorem firstTransitionExpectation_eq_bellman (Q : Kernel S S) [IsMarkovKernel Q] {C : Set S}
    (α r : S → ℝ) {x : S} (hx : x ∈ C) :
    firstTransitionExpectation Q C α r x = ENNReal.ofReal (r x) +
      (∑' y : S, Cᶜ.indicator (fun z ↦ discountedStepMatrix Q α x z * ENNReal.ofReal (r z)) y) +
      (∑' y : S, C.indicator
        (fun z ↦ discountedStepMatrix Q α x z * firstTransitionExpectation Q C α r z) y) := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) Q, firstTransitionPathReward C α r ω =
      ENNReal.ofReal (r x) + ENNReal.ofReal (Real.exp (-α x)) *
        firstTransitionPathReward C α r (shift S ω) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (κ := Q) x] with ω hω
    have h := firstTransitionPathReward_eq_sum_add_shift (m := 1) (C := C) (α := α) (r := r)
      (ω := ω) (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk, hω]; exact hx)
    simpa [hω] using h
  rw [firstTransitionExpectation_apply, lintegral_congr_ae hae, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_shift_markovChainLaw_dirac Q x (measurable_firstTransitionPathReward C α r),
    ← ENNReal.tsum_mul_left, add_assoc]
  congr 1; rw [← tsum_add]; refine tsum_congr fun y ↦ ?_
  by_cases hy : y ∈ C
  · simp [hy, mul_assoc]
  · have hnot := firstTransitionExpectation_of_notMem Q α r hy
    rw [firstTransitionExpectation_apply] at hnot; rw [hnot]; simp [hy, mul_assoc]

private lemma lintegral_firstTransitionPathReward_eq_iSup_trunc (Q : Kernel S S) [IsMarkovKernel Q]
    (C : Set S) (α r : S → ℝ) (x : S) :
    firstTransitionExpectation Q C α r x =
      ⨆ N : ℕ, ∫⁻ ω, truncFirstTransitionReward N C α r ω ∂markovChainLaw (Measure.dirac x) Q := by
  have hiSup : (fun ω ↦ ⨆ N : ℕ, truncFirstTransitionReward N C α r ω) =
      firstTransitionPathReward C α r := by
    ext ω; rw [firstTransitionPathReward_def]; exact ENNReal.tsum_eq_iSup_nat.symm
  rw [firstTransitionExpectation_apply, ← hiSup, lintegral_iSup
    (measurable_truncFirstTransitionReward · C α r)
    (fun _ _ hMN _ ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hMN))]

/-- Minimal nonnegative solution property for the Bellman equation on `C`. -/
theorem firstTransitionExpectation_le_of_bellman (Q : Kernel S S) [IsMarkovKernel Q] {C : Set S}
    {α r : S → ℝ} {u : S → ℝ≥0∞}
    (hu : ∀ x ∈ C, u x = ENNReal.ofReal (r x) +
      (∑' y : S, Cᶜ.indicator (fun z ↦ discountedStepMatrix Q α x z * ENNReal.ofReal (r z)) y) +
      (∑' y : S, C.indicator (fun z ↦ discountedStepMatrix Q α x z * u z) y))
    {x : S} (hx : x ∈ C) : firstTransitionExpectation Q C α r x ≤ u x := by
  classical
  let uExt : S → ℝ≥0∞ := fun y ↦ if y ∈ C then u y else ENNReal.ofReal (r y)
  have huExt : ∀ z ∈ C, uExt z =
      ENNReal.ofReal (r z) + ∑' y : S, discountedStepMatrix Q α z y * uExt y := fun z hz ↦ by
    simp only [uExt, hz, ↓reduceIte, hu z hz, add_assoc]; congr 1; rw [← tsum_add]
    exact tsum_congr fun y ↦ by by_cases hy : y ∈ C <;> simp [hy]
  have hind : ∀ (N : ℕ) (z : S),
      (∫⁻ ω, truncFirstTransitionReward N C α r ω ∂markovChainLaw (Measure.dirac z) Q) ≤
        uExt z := by
    intro N
    induction N with
    | zero => intro _; simp [truncFirstTransitionReward]
    | succ N ih =>
      intro z
      by_cases hz : z ∈ C
      · have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) Q,
            truncFirstTransitionReward (N + 1) C α r ω = ENNReal.ofReal (r z) +
              ENNReal.ofReal (Real.exp (-α z)) *
                truncFirstTransitionReward N C α r (shift S ω) := by
          filter_upwards [markovChainLaw_dirac_ae_apply_zero (κ := Q) z] with ω hω
          have h := truncFirstTransitionReward_succ_of_mem_zero (N := N) (C := C) (α := α) (r := r)
            (hω ▸ hz)
          rwa [hω] at h
        rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, lintegral_const,
          measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_shift_markovChainLaw_dirac Q z (measurable_truncFirstTransitionReward N C α r),
          ← ENNReal.tsum_mul_left, huExt z hz]
        refine add_le_add le_rfl (tsum_le_tsum fun y ↦ ?_)
        rw [← mul_assoc, ← discountedStepMatrix_apply]; gcongr; exact ih y
      · have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) Q,
            truncFirstTransitionReward (N + 1) C α r ω = ENNReal.ofReal (r z) := by
          filter_upwards [markovChainLaw_dirac_ae_apply_zero (κ := Q) z] with ω hω
          have hT := firstExitTime_of_notMem_zero (C := C) (hω ▸ hz)
          unfold truncFirstTransitionReward; rw [hT, Finset.sum_range_succ', hω]; simp
        rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]; simp [uExt, hz]
  rw [lintegral_firstTransitionPathReward_eq_iSup_trunc]
  simpa [uExt, hx] using iSup_le fun N ↦ hind N x

/-- Unit-reward identity (`α = 0`, `r = fun _ ↦ 1`): `firstTransitionExpectation` equals the mean
hitting time plus `P_x(firstExitTime C ≠ ⊤)`. -/
theorem firstTransitionExpectation_zero_one (Q : Kernel S S) [IsMarkovKernel Q] (C : Set S)
    (x : S) :
    firstTransitionExpectation Q C 0 (fun _ ↦ 1) x =
      (∫⁻ ω, ENat.toENNReal (firstExitTime C ω) ∂markovChainLaw (Measure.dirac x) Q) +
        markovChainLaw (Measure.dirac x) Q {ω | firstExitTime C ω ≠ ⊤} := by
  have hsplit : ∀ ω, firstTransitionPathReward C 0 (fun _ ↦ 1) ω =
      firstTransitionPathReward C 0 (C.indicator 1) ω +
        firstTransitionPathReward C 0 (Cᶜ.indicator 1) ω := fun ω ↦ by
    simp only [firstTransitionPathReward_apply, ← tsum_add]
    exact tsum_congr fun j ↦ by by_cases hj : ω j ∈ C <;> simp [hj]
  have hterm := firstTransitionExpectation_of_eq_zero_on_mem Q (C := C) 0 (r := Cᶜ.indicator 1)
    (fun _ hy ↦ indicator_of_notMem (notMem_compl_iff.mpr hy) _) x
  have hT_meas : MeasurableSet {ω : ℕ → S | firstExitTime C ω ≠ ⊤} :=
    measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0
  have hind_eq : {w : ℕ → S | firstExitTime C w ≠ ⊤}.indicator (fun w ↦
      ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range (firstExitTime C w).untopA, (0 : S → ℝ) (w k)) *
        Cᶜ.indicator 1 (w (firstExitTime C w).untopA))) =
      {w : ℕ → S | firstExitTime C w ≠ ⊤}.indicator 1 := by
    ext w; by_cases hw : firstExitTime C w ≠ ⊤
    · have hm : w (firstExitTime C w).untopA ∈ Cᶜ := hittingAfter_mem_set_of_ne_top hw
      rw [indicator_of_mem (show w ∈ {u | firstExitTime C u ≠ ⊤} from hw),
        indicator_of_mem (show w ∈ {u | firstExitTime C u ≠ ⊤} from hw), Pi.one_apply]
      simp only [firstExitTime_apply] at hm ⊢; simp [hm]
    · rw [indicator_of_notMem (show w ∉ {u | firstExitTime C u ≠ ⊤} from hw),
        indicator_of_notMem (show w ∉ {u | firstExitTime C u ≠ ⊤} from hw)]
  rw [firstTransitionExpectation_apply, lintegral_congr hsplit,
    lintegral_add_left (measurable_firstTransitionPathReward C 0 _),
    ← firstTransitionExpectation_apply, ← firstTransitionExpectation_apply,
    firstTransitionExpectation_zero_indicator_one, hterm, hind_eq, lintegral_indicator_one hT_meas]

private def boolFlipKernel : Kernel Bool Bool := Kernel.ofPMF fun b ↦ PMF.pure (!b)
private instance isMarkovKernel_boolFlipKernel : IsMarkovKernel boolFlipKernel := by
  unfold boolFlipKernel; infer_instance
private instance isIrreducible_boolFlipKernel :
    Kernel.IsIrreducible Measure.count boolFlipKernel := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro b₁ b₂
  by_cases h : b₁ = b₂; · subst h; exact Kernel.Reaches.refl b₁
  refine Kernel.reaches_of_pos ?_
  have hb : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
  subst hb; simp [boolFlipKernel, Kernel.deterministic_apply]

/-- Genuine-carrier counterexample on `Bool` showing `firstTransitionExpectation Q {true} 0 1`
differs strictly from `E[firstExitTime {true}]` at both `true` (`2 ≠ 1`) and `false` (`1 ≠ 0`). -/
theorem exists_markovKernel_meanHittingTime_ne_firstTransitionExpectation :
    ∃ (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q) (_ : Kernel.IsIrreducible Measure.count Q)
      (C : Set Bool), C.Nonempty ∧ (∃! π : Measure Bool, IsProbabilityMeasure π ∧ Q.Invariant π) ∧
      (∫⁻ ω, ENat.toENNReal (firstExitTime C ω) ∂markovChainLaw (Measure.dirac true) Q) = 1 ∧
      firstTransitionExpectation Q C 0 (fun _ ↦ 1) true = 2 ∧
      (∫⁻ ω, ENat.toENNReal (firstExitTime C ω) ∂markovChainLaw (Measure.dirac false) Q) = 0 ∧
      firstTransitionExpectation Q C 0 (fun _ ↦ 1) false = 1 := by
  refine ⟨boolFlipKernel, inferInstance, inferInstance, {true}, singleton_nonempty true,
    Kernel.existsUnique_invariant_probabilityMeasure boolFlipKernel, ?_, ?_, ?_, ?_⟩
  · rw [← firstTransitionExpectation_zero_indicator_one, firstTransitionExpectation_eq_bellman
      boolFlipKernel 0 (({true} : Set Bool).indicator 1) (mem_singleton true),
      tsum_fintype, tsum_fintype]
    simp [boolFlipKernel, Kernel.deterministic_apply]
  · rw [firstTransitionExpectation_eq_bellman boolFlipKernel 0 (fun _ ↦ 1) (mem_singleton true),
      tsum_fintype, tsum_fintype]
    simp [boolFlipKernel, Kernel.deterministic_apply]; norm_num
  · rw [← firstTransitionExpectation_zero_indicator_one, firstTransitionExpectation_of_notMem
      boolFlipKernel 0 (({true} : Set Bool).indicator 1) (by simp)]; simp
  · rw [firstTransitionExpectation_of_notMem boolFlipKernel 0 (fun _ ↦ 1) (by simp)]; simp

end CountableBellman
end MeasurableKernel
end BellmanAndSpecialCases

/-! ### 2. Excursion Renewal Equations and Finite-Horizon Cylinder Total-Variation Convergence -/
section ExcursionAndCylinderTV
variable {S : Type*}

/-- First positive-time return time `inf {n ≥ 1 : ω n = x}` to state `x : S`. -/
def firstReturnTime (x : S) (ω : ℕ → S) : WithTop ℕ :=
  hittingAfter (fun n (w : ℕ → S) ↦ w n) {x} 1 ω
theorem firstReturnTime_def (x : S) :
    firstReturnTime x = hittingAfter (fun n (w : ℕ → S) ↦ w n) {x} 1 := by rfl
@[simp, grind =] theorem firstReturnTime_apply (x : S) (ω : ℕ → S) :
    firstReturnTime x ω = hittingAfter (fun n (w : ℕ → S) ↦ w n) {x} 1 ω := by rfl

/-- Pathwise `α`-discounted reward over `0 ≤ j ≤ firstExitTime C ω` before `firstReturnTime x ω`. -/
def excursionPathReward (C : Set S) (α r : S → ℝ) (x : S) (ω : ℕ → S) : ℝ≥0∞ :=
  ∑' j : ℕ, if (j : WithTop ℕ) ≤ firstExitTime C ω ∧ (j : WithTop ℕ) < firstReturnTime x ω then
    ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j)) else 0
theorem excursionPathReward_def (C : Set S) (α r : S → ℝ) (x : S) :
    excursionPathReward C α r x = fun ω ↦
      ∑' j : ℕ, if (j : WithTop ℕ) ≤ firstExitTime C ω ∧ (j : WithTop ℕ) < firstReturnTime x ω
        then ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j)) else 0 := by rfl
@[simp, grind =] theorem excursionPathReward_apply (C : Set S) (α r : S → ℝ) (x : S) (ω : ℕ → S) :
    excursionPathReward C α r x ω =
      ∑' j : ℕ, if (j : WithTop ℕ) ≤ firstExitTime C ω ∧ (j : WithTop ℕ) < firstReturnTime x ω
        then ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j)) else 0 := by rfl

/-- Pathwise discount factor `exp(-∑_{k < firstReturnTime x ω} α(ω k))` on
`{firstReturnTime x ω < firstExitTime C ω}`. -/
def excursionPathDiscount (C : Set S) (α : S → ℝ) (x : S) (ω : ℕ → S) : ℝ≥0∞ :=
  if firstReturnTime x ω < firstExitTime C ω then
    ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range (firstReturnTime x ω).untopA, α (ω k))) else 0
theorem excursionPathDiscount_def (C : Set S) (α : S → ℝ) (x : S) :
    excursionPathDiscount C α x = fun ω ↦ if firstReturnTime x ω < firstExitTime C ω then
      ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range (firstReturnTime x ω).untopA, α (ω k)))
      else 0 := by rfl
@[simp, grind =] theorem excursionPathDiscount_apply (C : Set S) (α : S → ℝ) (x : S) (ω : ℕ → S) :
    excursionPathDiscount C α x ω = if firstReturnTime x ω < firstExitTime C ω then
      ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range (firstReturnTime x ω).untopA, α (ω k)))
      else 0 := by rfl

/-- For nonnegative discount rates `0 ≤ α`, the pathwise excursion discount is at most `1`. -/
theorem excursionPathDiscount_le_one {C : Set S} {α : S → ℝ} (hα : ∀ y, 0 ≤ α y) (x : S)
    (ω : ℕ → S) : excursionPathDiscount C α x ω ≤ 1 := by
  rw [excursionPathDiscount_def]; dsimp only; split_ifs
  · exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun k _ ↦ hα (ω k))))
  · exact bot_le

/-- Characterization of `(j : WithTop ℕ) < firstReturnTime x ω` as no hits of `x` in `1..j`. -/
theorem coe_lt_firstReturnTime_iff {x : S} {ω : ℕ → S} {j : ℕ} :
    (j : WithTop ℕ) < firstReturnTime x ω ↔ ∀ k, 1 ≤ k → k ≤ j → ω k ≠ x := by
  rw [firstReturnTime_apply, Nat.cast_withTop, ← not_le, hittingAfter_le_iff]; push Not; simp

/-- Characterization of `firstReturnTime x ω = WithTop.some m`. -/
theorem firstReturnTime_eq_some_iff {x : S} {ω : ℕ → S} {m : ℕ} :
    firstReturnTime x ω = WithTop.some m ↔
      1 ≤ m ∧ ω m = x ∧ ∀ k, 1 ≤ k → k < m → ω k ≠ x := by
  constructor
  · intro hm
    have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp (Nat.cast_withTop 1 ▸ hm ▸ le_hittingAfter ω)
    have hmem := mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top (hm ▸ WithTop.coe_ne_top))
    have huntop : (hittingAfter (fun n (w : ℕ → S) ↦ w n) {x} 1 ω).untopA = m := by
      simp only [firstReturnTime_apply] at hm; rw [hm]; rfl
    rw [huntop] at hmem
    exact ⟨hm1, hmem, fun k hk1 hkm ↦
      notMem_of_lt_hittingAfter (hm ▸ Nat.cast_withTop k ▸ WithTop.coe_lt_coe.mpr hkm) hk1⟩
  · rintro ⟨hm1, hmx, hprev⟩
    refine le_antisymm (Nat.cast_withTop m ▸ hittingAfter_le_of_mem hm1 hmx) ?_
    rw [firstReturnTime_apply, ← not_lt, hittingAfter_lt_iff]
    rintro ⟨k, ⟨hk1, hkm⟩, hkx⟩; exact hprev k hk1 hkm hkx

private lemma some_lt_firstExitTime_iff {C : Set S} {ω : ℕ → S} {m : ℕ} :
    WithTop.some m < firstExitTime C ω ↔ ∀ k ≤ m, ω k ∈ C := by
  have hle : WithTop.some m < firstExitTime C ω ↔
      ((m + 1 : ℕ) : WithTop ℕ) ≤ firstExitTime C ω := by
    cases firstExitTime C ω with
    | top => simp
    | coe n =>
      rw [Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_le_coe]
      exact Nat.lt_iff_add_one_le
  rw [hle, coe_le_firstExitTime_iff]
  exact ⟨fun h k hkm ↦ h k (Nat.lt_succ_of_le hkm), fun h k hkm ↦ h k (Nat.lt_succ_iff.mp hkm)⟩

/-- Finite-horizon `(m + 1)`-step cylinder term for `excursionPathDiscount C α x`. -/
def cylExcursionDisc (C : Set S) (α : S → ℝ) (x : S) (m : ℕ) (v : Fin (m + 1) → S) :
    ℝ≥0∞ := by
  classical exact if (1 ≤ m ∧ v (Fin.last m) = x ∧ (∀ i : Fin m, 1 ≤ i.1 → v i.castSucc ≠ x) ∧
      ∀ i : Fin (m + 1), v i ∈ C) then
    ENNReal.ofReal (Real.exp (-∑ i : Fin m, α (v i.castSucc))) else 0

theorem cylExcursionDisc_def (C : Set S) (α : S → ℝ) (x : S) (m : ℕ) (v : Fin (m + 1) → S) :
    cylExcursionDisc C α x m v = by
      classical exact if (1 ≤ m ∧ v (Fin.last m) = x ∧
          (∀ i : Fin m, 1 ≤ i.1 → v i.castSucc ≠ x) ∧ ∀ i : Fin (m + 1), v i ∈ C) then
        ENNReal.ofReal (Real.exp (-∑ i : Fin m, α (v i.castSucc))) else 0 := by rfl

/-- When `0 ≤ α`, `cylExcursionDisc C α x m v` is bounded above by the first-return indicator
on `(m + 1)`-step prefixes. -/
theorem cylExcursionDisc_le_ret_ite (C : Set S) {α : S → ℝ} (hα : ∀ y, 0 ≤ α y) (x : S)
    (m : ℕ) (v : Fin (m + 1) → S)
    [Decidable (1 ≤ m ∧ v (Fin.last m) = x ∧ ∀ i : Fin m, 1 ≤ i.1 → v i.castSucc ≠ x)] :
    cylExcursionDisc C α x m v ≤
      if 1 ≤ m ∧ v (Fin.last m) = x ∧ ∀ i : Fin m, 1 ≤ i.1 → v i.castSucc ≠ x then 1 else 0 := by
  dsimp only [cylExcursionDisc]
  split_ifs with h₁ h₂
  · exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Finset.sum_nonneg fun i _ ↦ hα (v i.castSucc))))
  · exact False.elim (h₂ ⟨h₁.1, h₁.2.1, h₁.2.2.1⟩)
  · exact bot_le
  · exact bot_le

private lemma cylExcursionDisc_ne_zero_iff {C : Set S} {α : S → ℝ} {x : S} {m : ℕ}
    {v : Fin (m + 1) → S} : cylExcursionDisc C α x m v ≠ 0 →
      1 ≤ m ∧ v (Fin.last m) = x ∧ (∀ i : Fin m, 1 ≤ i.1 → v i.castSucc ≠ x) ∧
        ∀ i : Fin (m + 1), v i ∈ C := by
  unfold cylExcursionDisc; split_ifs with h
  · exact fun _ ↦ h
  · exact fun hc ↦ absurd rfl hc

private lemma cylExcursionDisc_prefix_iff {C : Set S} {x : S} {m : ℕ} {ω : ℕ → S} :
    (1 ≤ m ∧ ω m = x ∧ (∀ i : Fin m, 1 ≤ i.1 → ω i.1 ≠ x) ∧ ∀ i : Fin (m + 1), ω i.1 ∈ C) ↔
      firstReturnTime x ω = WithTop.some m ∧ WithTop.some m < firstExitTime C ω := by
  rw [firstReturnTime_eq_some_iff, some_lt_firstExitTime_iff]
  exact ⟨fun ⟨h1, hmx, hne, hC⟩ ↦ ⟨⟨h1, hmx, fun k hk1 hkm ↦ hne ⟨k, hkm⟩ hk1⟩,
    fun k hkm ↦ hC ⟨k, Nat.lt_succ_of_le hkm⟩⟩,
    fun ⟨⟨h1, hmx, hne⟩, hC⟩ ↦ ⟨h1, hmx, fun i hi1 ↦ hne i.1 hi1 i.2,
      fun i ↦ hC i.1 (Nat.lt_succ_iff.mp i.2)⟩⟩

private lemma firstExitTime_ne_firstReturnTime_of_mem {C : Set S} {x : S} (hx : x ∈ C)
    {ω : ℕ → S} (hfin : firstReturnTime x ω ≠ ⊤) : firstExitTime C ω ≠ firstReturnTime x ω := by
  intro hEq
  have h1 : ω (firstExitTime C ω).untopA ∈ Cᶜ := hittingAfter_mem_set_of_ne_top (hEq ▸ hfin)
  have h2 : ω (firstReturnTime x ω).untopA = x :=
    mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hfin)
  have hu : (hittingAfter (fun n (w : ℕ → S) ↦ w n) Cᶜ 0 ω).untopA =
      (hittingAfter (fun n (w : ℕ → S) ↦ w n) {x} 1 ω).untopA := congrArg WithTop.untopA hEq
  simp only [firstExitTime_apply] at h1; simp only [firstReturnTime_apply] at h2
  rw [hu, h2] at h1; exact h1 hx

private lemma excursionPathReward_eq_sum_of_lt {C : Set S} {α r : S → ℝ} {x : S} {ω : ℕ → S}
    {m : ℕ} (hm : firstReturnTime x ω = WithTop.some m) (hlt : WithTop.some m < firstExitTime C ω) :
    excursionPathReward C α r x ω = ∑ j ∈ Finset.range m,
      ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j)) := by
  rw [excursionPathReward_apply]
  refine (tsum_eq_sum (s := Finset.range m) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
    have := h.2; rw [hm, Nat.cast_withTop, WithTop.coe_lt_coe] at this; simp at hj; omega).trans
    (Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ?_))
  have hj_m := Finset.mem_range.mp hj
  have hc : (j : WithTop ℕ) ≤ firstExitTime C ω ∧ (j : WithTop ℕ) < firstReturnTime x ω :=
    ⟨(Nat.cast_withTop j ▸ WithTop.coe_le_coe.mpr hj_m.le).trans hlt.le,
      hm ▸ Nat.cast_withTop j ▸ WithTop.coe_lt_coe.mpr hj_m⟩
  simpa [firstExitTime_apply, firstReturnTime_apply] using hc

private lemma firstTransitionPathReward_eq_excursion_of_not_lt {C : Set S} {α r : S → ℝ} {x : S}
    (hx : x ∈ C) {ω : ℕ → S} (hnot : ¬ firstReturnTime x ω < firstExitTime C ω) :
    firstTransitionPathReward C α r ω = excursionPathReward C α r x ω := by
  rw [firstTransitionPathReward_apply, excursionPathReward_apply]
  refine tsum_congr fun j ↦ ?_
  have hiff : ((j : WithTop ℕ) ≤ firstExitTime C ω ∧ (j : WithTop ℕ) < firstReturnTime x ω) ↔
      (j : WithTop ℕ) ≤ firstExitTime C ω :=
    ⟨And.left, fun hj ↦ ⟨hj, lt_of_not_ge fun hle ↦
      firstExitTime_ne_firstReturnTime_of_mem hx (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
        (le_antisymm (not_lt.mp hnot) (hle.trans hj))⟩⟩
  simp only [firstExitTime_apply, firstReturnTime_apply] at hiff ⊢; simp [hiff]

private lemma firstTransitionPathReward_eq_excursion_add {C : Set S} {α r : S → ℝ} {x : S}
    (hx : x ∈ C) (ω : ℕ → S) :
    firstTransitionPathReward C α r ω = excursionPathReward C α r x ω +
      excursionPathDiscount C α x ω *
        firstTransitionPathReward C α r
          (stoppedValue (fun n ↦ (shift S)^[n]) (firstReturnTime x) ω) := by
  by_cases hlt : firstReturnTime x ω < firstExitTime C ω
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hlt_m : WithTop.some m < firstExitTime C ω := hm ▸ hlt
    have hmC : ∀ k < m, ω k ∈ C := fun k hk ↦ (some_lt_firstExitTime_iff.mp hlt_m) k hk.le
    have huntop : (firstReturnTime x ω).untopA = m := by rw [← hm]; rfl
    rw [firstTransitionPathReward_eq_sum_add_shift hmC,
      excursionPathReward_eq_sum_of_lt hm.symm hlt_m, stoppedValue_of_eq hm.symm,
      excursionPathDiscount_apply]
    simp only [firstExitTime_apply, firstReturnTime_apply] at hlt huntop ⊢
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, huntop]
  · rw [firstTransitionPathReward_eq_excursion_of_not_lt hx hlt, excursionPathDiscount_apply]
    simp only [firstExitTime_apply, firstReturnTime_apply] at hlt ⊢
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, zero_mul, add_zero]

private lemma truncFirstTransitionReward_le_excursion_add {N : ℕ} {C : Set S} {α r : S → ℝ}
    {x : S} (hx : x ∈ C) (ω : ℕ → S) :
    truncFirstTransitionReward (N + 1) C α r ω ≤ excursionPathReward C α r x ω +
      excursionPathDiscount C α x ω *
        truncFirstTransitionReward N C α r
          (stoppedValue (fun n ↦ (shift S)^[n]) (firstReturnTime x) ω) := by
  by_cases hlt : firstReturnTime x ω < firstExitTime C ω
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hm1 : 1 ≤ m := (firstReturnTime_eq_some_iff.mp hm.symm).1
    have hlt_m : WithTop.some m < firstExitTime C ω := hm ▸ hlt
    have hmC : ∀ k < m, ω k ∈ C := fun k hk ↦ (some_lt_firstExitTime_iff.mp hlt_m) k hk.le
    have huntop : (firstReturnTime x ω).untopA = m := by rw [← hm]; rfl
    refine (show truncFirstTransitionReward (N + 1) C α r ω ≤
        truncFirstTransitionReward (m + N) C α r ω from
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans ?_
    rw [truncFirstTransitionReward_add_of_forall_mem hmC,
      excursionPathReward_eq_sum_of_lt hm.symm hlt_m, stoppedValue_of_eq hm.symm,
      excursionPathDiscount_apply]
    simp only [firstExitTime_apply, firstReturnTime_apply] at hlt huntop ⊢
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, huntop]
  · refine (sum_le_tsum (Finset.range (N + 1))).trans ?_
    change firstTransitionPathReward C α r ω ≤ _
    rw [firstTransitionPathReward_eq_excursion_of_not_lt hx hlt]; exact le_self_add

private lemma ofReal_exp_mul_le_ofReal_weight {α r w : S → ℝ} (hα : ∀ y, 0 ≤ α y)
    (hr : ∀ y, |r y| ≤ w y) (ω : ℕ → S) (j : ℕ) :
    ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range j, α (ω k)) * r (ω j)) ≤
      ENNReal.ofReal (w (ω j)) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : Real.exp (-∑ k ∈ Finset.range j, α (ω k)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun k _ ↦ hα (ω k)))
  by_cases hnn : 0 ≤ r (ω j)
  · exact (mul_le_of_le_one_left hnn hexp).trans ((le_abs_self _).trans (hr (ω j)))
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (le_of_lt (not_le.mp hnn))).trans
      ((abs_nonneg _).trans (hr (ω j)))

section MeasurableExcursion
variable [MeasurableSpace S]

/-- Expected excursion reward `∫⁻ ω, excursionPathReward C α r x ω ∂P_x`. -/
def excursionReward (Q : Kernel S S) [IsMarkovKernel Q] (C : Set S) (α r : S → ℝ) (x : S) :
    ℝ≥0∞ :=
  ∫⁻ ω, excursionPathReward C α r x ω ∂markovChainLaw (Measure.dirac x) Q
theorem excursionReward_def (Q : Kernel S S) [IsMarkovKernel Q] (C : Set S) (α r : S → ℝ) :
    excursionReward Q C α r = fun x ↦
      ∫⁻ ω, excursionPathReward C α r x ω ∂markovChainLaw (Measure.dirac x) Q := by rfl
@[simp, grind =] theorem excursionReward_apply (Q : Kernel S S) [IsMarkovKernel Q] (C : Set S)
    (α r : S → ℝ) (x : S) : excursionReward Q C α r x =
      ∫⁻ ω, excursionPathReward C α r x ω ∂markovChainLaw (Measure.dirac x) Q := by rfl

/-- Expected excursion discount `∫⁻ ω, excursionPathDiscount C α x ω ∂P_x`. -/
def excursionDiscount (Q : Kernel S S) [IsMarkovKernel Q] (C : Set S) (α : S → ℝ) (x : S) :
    ℝ≥0∞ :=
  ∫⁻ ω, excursionPathDiscount C α x ω ∂markovChainLaw (Measure.dirac x) Q
theorem excursionDiscount_def (Q : Kernel S S) [IsMarkovKernel Q] (C : Set S) (α : S → ℝ) :
    excursionDiscount Q C α = fun x ↦
      ∫⁻ ω, excursionPathDiscount C α x ω ∂markovChainLaw (Measure.dirac x) Q := by rfl
@[simp, grind =] theorem excursionDiscount_apply (Q : Kernel S S) [IsMarkovKernel Q] (C : Set S)
    (α : S → ℝ) (x : S) : excursionDiscount Q C α x =
      ∫⁻ ω, excursionPathDiscount C α x ω ∂markovChainLaw (Measure.dirac x) Q := by rfl

/-- For `r ∈ weightedBoundedSet w` and `0 ≤ α`, `excursionPathReward` is dominated by the
pre-return sum `∑' j, if j < firstReturnTime x ω then ENNReal.ofReal (w (ω j)) else 0`. -/
theorem excursionPathReward_le_tsum_weight {C : Set S} {α r w : S → ℝ}
    (hα : ∀ y, 0 ≤ α y) (hr : r ∈ weightedBoundedSet w) (x : S) (ω : ℕ → S) :
    excursionPathReward C α r x ω ≤
      ∑' j : ℕ, if (j : WithTop ℕ) < firstReturnTime x ω then ENNReal.ofReal (w (ω j)) else 0 := by
  rw [excursionPathReward_apply]; refine tsum_le_tsum fun j ↦ ?_
  split_ifs with h₁ h₂
  · exact ofReal_exp_mul_le_ofReal_weight hα (mem_weightedBoundedSet_iff.mp hr).2 ω j
  · exact False.elim (h₂ h₁.2)
  · exact bot_le
  · exact bot_le

/-- For `r ∈ unitBoundedSet` and `0 ≤ α`, `excursionPathReward` is at most
`ENat.toENNReal (firstReturnTime x ω)`. -/
theorem excursionPathReward_le_firstReturnTime
    {C : Set S} {α r : S → ℝ} (hα : ∀ y, 0 ≤ α y) (hr : r ∈ unitBoundedSet) (x : S) (ω : ℕ → S) :
    excursionPathReward C α r x ω ≤ ENat.toENNReal (firstReturnTime x ω) := by
  rw [unitBoundedSet_def] at hr
  exact (excursionPathReward_le_tsum_weight hα hr x ω).trans
    (by simpa using (tsum_lt_withTop_one (firstReturnTime x ω)).le)

/-- For nonnegative discount rates `0 ≤ α`, `excursionDiscount` is at most `1`. -/
theorem excursionDiscount_le_one (Q : Kernel S S) [IsMarkovKernel Q] (C : Set S) {α : S → ℝ}
    (hα : ∀ y, 0 ≤ α y) (x : S) : excursionDiscount Q C α x ≤ 1 := by
  rw [excursionDiscount_apply]
  exact (lintegral_mono (excursionPathDiscount_le_one hα x)).trans (by simp)

section CountableExcursion
variable [Countable S] [MeasurableSingletonClass S]

/-- Measurability of `excursionPathReward C α r x` on path space `ℕ → S`. -/
theorem measurable_excursionPathReward (C : Set S) (α r : S → ℝ) (x : S) :
    Measurable (excursionPathReward C α r x) :=
  Measurable.tsum fun j ↦ Measurable.ite
    ((measurableSet_Ici.preimage (measurable_hittingAfter_coord MeasurableSet.of_discrete 0)).inter
      (measurableSet_Ioi.preimage (measurable_hittingAfter_coord (measurableSet_singleton x) 1)))
    (measurable_exp_sum_mul α r j) measurable_const

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
/-- Cylinder series expansion of `excursionPathDiscount C α x ω` in terms of `cylExcursionDisc`. -/
theorem excursionPathDiscount_eq_tsum_cyl (C : Set S) (α : S → ℝ) (x : S) (ω : ℕ → S) :
    excursionPathDiscount C α x ω = ∑' m : ℕ, cylExcursionDisc C α x m (prefixProj m ω) := by
  classical
  have hterm : ∀ m : ℕ, cylExcursionDisc C α x m (prefixProj m ω) =
      if firstReturnTime x ω = WithTop.some m ∧ WithTop.some m < firstExitTime C ω then
        ENNReal.ofReal (Real.exp (-∑ k ∈ Finset.range m, α (ω k))) else 0 := fun m ↦ by
    unfold cylExcursionDisc; dsimp only [prefixProj, Fin.last, Fin.val_castSucc]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ α (ω k)) m]; simp [cylExcursionDisc_prefix_iff]
  simp_rw [hterm]
  by_cases hlt : firstReturnTime x ω < firstExitTime C ω
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have huntop : (firstReturnTime x ω).untopA = m := by rw [← hm]; rfl
    rw [tsum_eq_single m fun n hn ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (hm.trans h.1) (WithTop.coe_injective.ne (Ne.symm hn))]
    have hcond : firstReturnTime x ω = WithTop.some m ∧ WithTop.some m < firstExitTime C ω :=
      ⟨hm.symm, hm ▸ hlt⟩
    rw [excursionPathDiscount_apply]
    simp only [firstExitTime_apply, firstReturnTime_apply] at hlt hcond huntop ⊢
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
      huntop]
  · rw [excursionPathDiscount_apply]
    simp only [firstExitTime_apply, firstReturnTime_apply] at hlt ⊢
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; symm; rw [tsum_eq_zero_iff]
    intro m; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hlt (h.1.symm ▸ h.2))

/-- Measurability of `excursionPathDiscount C α x` on path space `ℕ → S`. -/
theorem measurable_excursionPathDiscount (C : Set S) (α : S → ℝ) (x : S) :
    Measurable (excursionPathDiscount C α x) := by
  rw [funext (excursionPathDiscount_eq_tsum_cyl C α x)]
  exact Measurable.tsum fun m ↦
    (Measurable.of_discrete (f := cylExcursionDisc C α x m)).comp (measurable_prefixProj m)

private lemma lintegral_excursionPathDiscount_mul_stoppedShift (Q : Kernel S S)
    [IsMarkovKernel Q] (C : Set S) (α : S → ℝ) (x : S) {f : (ℕ → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, excursionPathDiscount C α x ω *
        f (stoppedValue (fun n ↦ (shift S)^[n]) (firstReturnTime x) ω)
        ∂markovChainLaw (Measure.dirac x) Q =
      excursionDiscount Q C α x * ∫⁻ w, f w ∂markovChainLaw (Measure.dirac x) Q := by
  classical
  let P_x := markovChainLaw (Measure.dirac x) Q
  have hcyl_shift : ∀ (m : ℕ) (v : Fin (m + 1) → S), v (Fin.last m) = x →
      ∫⁻ ω in prefixProj m ⁻¹' {v}, f ((shift S)^[m] ω) ∂P_x =
        P_x (prefixProj m ⁻¹' {v}) * ∫⁻ w, f w ∂P_x := fun m v hvx ↦ by
    have hmap := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) Q m
      (measurableSet_singleton v)
    change Measure.map (shift S)^[m] (P_x.restrict (prefixProj m ⁻¹' {v})) =
      markovChainLaw (Measure.map (fun w ↦ w m) (P_x.restrict (prefixProj m ⁻¹' {v}))) Q at hmap
    have hconst : ∀ᵐ w ∂P_x.restrict (prefixProj m ⁻¹' {v}), w m = x :=
      (ae_restrict_mem ((measurableSet_singleton v).preimage (measurable_prefixProj m))).mono
        fun w hw ↦ (congrFun hw (Fin.last m)).trans hvx
    rw [← lintegral_map hf (measurable_shift_iterate m), hmap, Measure.map_congr hconst,
      Measure.map_const, Measure.restrict_apply_univ, Measure.markovChainLaw_eq_comp,
      Measure.bind_smul _ _ Q.markovChainKernel.measurable.aemeasurable,
      ← Measure.markovChainLaw_eq_comp, lintegral_smul_measure, smul_eq_mul]
  have hpath : ∀ ω, excursionPathDiscount C α x ω *
      f (stoppedValue (fun n ↦ (shift S)^[n]) (firstReturnTime x) ω) =
      ∑' m : ℕ, ∑' v : Fin (m + 1) → S, (prefixProj m ⁻¹' {v}).indicator
        (fun w ↦ cylExcursionDisc C α x m v * f ((shift S)^[m] w)) ω := fun ω ↦ by
    rw [excursionPathDiscount_eq_tsum_cyl C α x ω, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    rw [tsum_eq_single (prefixProj m ω) fun v hv ↦ by simp [hv.symm],
      Set.indicator_of_mem (mem_preimage.mpr (mem_singleton _))]
    by_cases hc : cylExcursionDisc C α x m (prefixProj m ω) = 0
    · rw [hc, zero_mul, zero_mul]
    · rw [stoppedValue_of_eq (cylExcursionDisc_prefix_iff.mp (cylExcursionDisc_ne_zero_iff hc)).1]
  have hexp : excursionDiscount Q C α x =
      ∑' m : ℕ, ∑' v : Fin (m + 1) → S,
        cylExcursionDisc C α x m v * P_x (prefixProj m ⁻¹' {v}) := by
    rw [excursionDiscount_apply]; simp_rw [excursionPathDiscount_eq_tsum_cyl C α x]
    have hm1 : ∀ m, AEMeasurable (fun ω ↦ cylExcursionDisc C α x m (prefixProj m ω)) P_x := fun m ↦
      ((Measurable.of_discrete (f := cylExcursionDisc C α x m)).comp
        (measurable_prefixProj m)).aemeasurable
    rw [lintegral_tsum hm1]; refine tsum_congr fun m ↦ ?_
    have hm2 := lintegral_map (μ := P_x) (f := cylExcursionDisc C α x m)
      Measurable.of_discrete (measurable_prefixProj m)
    rw [← hm2, lintegral_countable']
    exact tsum_congr fun v ↦ by
      rw [Measure.map_apply (measurable_prefixProj m) (measurableSet_singleton v)]
  simp_rw [hpath]
  have hmeas_ind : ∀ m v, Measurable ((prefixProj m ⁻¹' {v}).indicator
      fun w ↦ cylExcursionDisc C α x m v * f ((shift S)^[m] w)) := fun m v ↦
    ((hf.comp (measurable_shift_iterate m)).const_mul _).indicator
      ((measurableSet_singleton v).preimage (measurable_prefixProj m))
  rw [lintegral_tsum fun m ↦ (Measurable.tsum fun v ↦ hmeas_ind m v).aemeasurable, hexp,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  rw [lintegral_tsum fun v ↦ (hmeas_ind m v).aemeasurable, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun v ↦ ?_
  rw [lintegral_indicator ((measurableSet_singleton v).preimage (measurable_prefixProj m))]
  by_cases hc : cylExcursionDisc C α x m v = 0; · simp [hc]
  have hf_sh : Measurable (fun a : ℕ → S ↦ f ((shift S)^[m] a)) :=
    hf.comp (measurable_shift_iterate m)
  rw [lintegral_const_mul _ hf_sh, hcyl_shift m v (cylExcursionDisc_ne_zero_iff hc).2.1, mul_assoc]

/-- Strong Markov excursion equation for `firstTransitionExpectation` at states `x ∈ C`. -/
theorem firstTransitionExpectation_eq_excursion_add (Q : Kernel S S) [IsMarkovKernel Q]
    {C : Set S} (α r : S → ℝ) {x : S} (hx : x ∈ C) :
    firstTransitionExpectation Q C α r x = excursionReward Q C α r x +
      excursionDiscount Q C α x * firstTransitionExpectation Q C α r x := by
  nth_rw 1 [firstTransitionExpectation_apply]
  rw [lintegral_congr fun ω ↦ firstTransitionPathReward_eq_excursion_add hx ω,
    lintegral_add_left (measurable_excursionPathReward C α r x),
    lintegral_excursionPathDiscount_mul_stoppedShift Q C α x
      (measurable_firstTransitionPathReward C α r),
    ← excursionReward_apply, ← firstTransitionExpectation_apply]

/-- Geometric excursion renewal series for `firstTransitionExpectation` at states `x ∈ C`. -/
theorem firstTransitionExpectation_eq_tsum_excursion (Q : Kernel S S) [IsMarkovKernel Q]
    {C : Set S} (α r : S → ℝ) {x : S} (hx : x ∈ C) :
    firstTransitionExpectation Q C α r x =
      ∑' m : ℕ, (excursionDiscount Q C α x) ^ m * excursionReward Q C α r x := by
  let A := excursionReward Q C α r x
  let B := excursionDiscount Q C α x
  let u := firstTransitionExpectation Q C α r x
  have hrec : u = A + B * u := firstTransitionExpectation_eq_excursion_add Q α r hx
  refine le_antisymm ?_ ?_
  · let S_inf := ∑' m : ℕ, B ^ m * A
    have hS_eq : A + B * S_inf = S_inf := by
      dsimp only [S_inf]; rw [← ENNReal.tsum_mul_left]; nth_rw 2 [ennreal_tsum_eq_zero_add]
      rw [pow_zero, one_mul]; congr 1; exact tsum_congr fun m ↦ by rw [pow_succ', mul_assoc]
    have hind : ∀ N : ℕ,
        (∫⁻ ω, truncFirstTransitionReward N C α r ω ∂markovChainLaw (Measure.dirac x) Q) ≤
          S_inf := fun N ↦ by
      induction N with
      | zero => simp [truncFirstTransitionReward]
      | succ N ih =>
        refine (lintegral_mono (truncFirstTransitionReward_le_excursion_add hx)).trans ?_
        rw [lintegral_add_left (measurable_excursionPathReward C α r x),
          lintegral_excursionPathDiscount_mul_stoppedShift Q C α x
            (measurable_truncFirstTransitionReward N C α r), ← excursionReward_apply]
        exact (add_le_add_right (mul_le_mul_right ih B) A).trans_eq hS_eq
    rw [lintegral_firstTransitionPathReward_eq_iSup_trunc]; exact iSup_le hind
  · have hiter : ∀ K : ℕ, (∑ m ∈ Finset.range K, B ^ m * A) + B ^ K * u = u := fun K ↦ by
      induction K with
      | zero => simp
      | succ K ih =>
        nth_rw 2 [← ih]; rw [Finset.sum_range_succ, pow_succ, mul_assoc, add_assoc]
        congr 1; rw [← mul_add, ← hrec]
    rw [ENNReal.tsum_eq_iSup_nat]; exact iSup_le fun K ↦ le_self_add.trans_eq (hiter K)

/-- Closed-form geometric ratio `(1 - excursionDiscount)⁻¹ * excursionReward` for `x ∈ C`. -/
theorem firstTransitionExpectation_eq_inv_one_sub_mul (Q : Kernel S S) [IsMarkovKernel Q]
    {C : Set S} (α r : S → ℝ) {x : S} (hx : x ∈ C) :
    firstTransitionExpectation Q C α r x =
      (1 - excursionDiscount Q C α x)⁻¹ * excursionReward Q C α r x := by
  rw [firstTransitionExpectation_eq_tsum_excursion Q α r hx, ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric]

/-- Real-valued ratio formula for finite `firstTransitionExpectation` at `x ∈ C` when
`excursionDiscount Q C α x < 1`. -/
theorem firstTransitionExpectation_toReal_eq_div (Q : Kernel S S) [IsMarkovKernel Q] {C : Set S}
    {α : S → ℝ} (hα : ∀ y, 0 ≤ α y) (r : S → ℝ) {x : S} (hx : x ∈ C)
    (_hfin : firstTransitionExpectation Q C α r x ≠ ⊤) (_hB : excursionDiscount Q C α x < 1) :
    (firstTransitionExpectation Q C α r x).toReal =
      (excursionReward Q C α r x).toReal / (1 - (excursionDiscount Q C α x).toReal) := by
  rw [firstTransitionExpectation_eq_inv_one_sub_mul Q α r hx, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_sub_of_le (excursionDiscount_le_one Q C hα x)
      ENNReal.one_ne_top, ENNReal.toReal_one, div_eq_inv_mul]

/-- Infinite-expectation dichotomy: if `x ∈ C`, `0 ≤ α`, `excursionReward Q C α r x ≠ ⊤`, and
`firstTransitionExpectation Q C α r x = ⊤`, then `excursionDiscount Q C α x = 1` and
`0 < excursionReward Q C α r x`. -/
theorem excursionDiscount_eq_one_and_pos_of_eq_top (Q : Kernel S S) [IsMarkovKernel Q]
    {C : Set S} {α : S → ℝ} (hα : ∀ y, 0 ≤ α y) (r : S → ℝ) {x : S} (hx : x ∈ C)
    (hA_fin : excursionReward Q C α r x ≠ ⊤)
    (htop : firstTransitionExpectation Q C α r x = ⊤) :
    excursionDiscount Q C α x = 1 ∧ 0 < excursionReward Q C α r x := by
  rw [firstTransitionExpectation_eq_inv_one_sub_mul Q α r hx, ENNReal.mul_eq_top] at htop
  rcases htop with ⟨_, hA_top⟩ | ⟨hinv_top, hA_ne0⟩
  · exact False.elim (hA_fin hA_top)
  · exact ⟨le_antisymm (excursionDiscount_le_one Q C hα x)
      (tsub_eq_zero_iff_le.mp (ENNReal.inv_eq_top.mp hinv_top)), pos_iff_ne_zero.mpr hA_ne0⟩

/-- Finite-horizon cylinder total-variation convergence of `(m + 1)`-step path prefix laws. -/
theorem tendsto_tvDist_map_prefix (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    (m : ℕ) (x : S) :
    Tendsto (fun n ↦ tvDist
      ((markovChainLaw (Measure.dirac x) (P n)).map fun ω (i : Fin (m + 1)) ↦ ω i.1)
      ((markovChainLaw (Measure.dirac x) P_inf).map fun ω (i : Fin (m + 1)) ↦ ω i.1))
      atTop (𝓝 0) := by
  simp_rw [tvDist_eq_tsum_abs_singleton]
  exact tendsto_tsum_abs_measureReal_singleton_sub_of_pointwise _ _
    (tendsto_markovChainLaw_map_prefix_singleton P P_inf h1 x m)

omit [Countable S] [MeasurableSingletonClass S] in
private lemma tvDist_map_le_of_eqOn {M : ℕ} {μ ν : Measure (ℕ → S)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {Φ : (ℕ → S) → ℝ≥0∞} (hΦ : Measurable Φ)
    {ψ : (Fin (M + 1) → S) → ℝ≥0∞} (hψ : Measurable ψ) {E : Set (ℕ → S)} (hE : MeasurableSet E)
    (heq : ∀ ω ∈ E, Φ ω = ψ (prefixProj M ω)) :
    tvDist (μ.map Φ) (ν.map Φ) ≤
      tvDist (μ.map (prefixProj M)) (ν.map (prefixProj M)) + 2 * μ.real Eᶜ + 2 * ν.real Eᶜ := by
  have hnn : 0 ≤ tvDist (μ.map (prefixProj M)) (ν.map (prefixProj M)) + 2 * μ.real Eᶜ +
      2 * ν.real Eᶜ :=
    add_nonneg (add_nonneg tvDist_nonneg (mul_nonneg zero_le_two measureReal_nonneg))
      (mul_nonneg zero_le_two measureReal_nonneg)
  rw [← ipmDist_unitBoundedSet_eq_tvDist]; refine ipmDist_le_of_forall_le hnn fun g hg ↦ ?_
  obtain ⟨hg_meas, hg_bdd⟩ := mem_unitBoundedSet_iff.mp hg
  have herr : ∀ (η : Measure (ℕ → S)) [IsProbabilityMeasure η],
      |(∫ t, g t ∂η.map Φ) - ∫ v, g (ψ v) ∂η.map (prefixProj M)| ≤ 2 * η.real Eᶜ := fun η _ ↦ by
    have hψm : Measurable (fun v : Fin (M + 1) → S ↦ g (ψ v)) := hg_meas.comp hψ
    have hi1 : Integrable (fun w ↦ g (Φ w)) η := Integrable.of_bound
      (hg_meas.comp hΦ).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w ↦ by
        simpa [Real.norm_eq_abs] using hg_bdd (Φ w))
    have hi2 : Integrable (fun w ↦ g (ψ (prefixProj M w))) η := Integrable.of_bound
      (hψm.comp (measurable_prefixProj M)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hg_bdd _)
    rw [integral_map hΦ.aemeasurable hg_meas.aestronglyMeasurable,
      integral_map (measurable_prefixProj M).aemeasurable hψm.aestronglyMeasurable,
      ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_const (2 : ℝ)).indicator hE.compl)
        (Filter.Eventually.of_forall fun w ↦ ?_)).trans ?_
    · by_cases hw : w ∈ E
      · simp [hw, heq w hw]
      · simp only [mem_compl_iff, hw, not_false_eq_true, indicator_of_mem, Real.norm_eq_abs]
        linarith [abs_sub (g (Φ w)) (g (ψ (prefixProj M w))), hg_bdd (Φ w),
          hg_bdd (ψ (prefixProj M w))]
    · rw [integral_indicator_const _ hE.compl, smul_eq_mul, mul_comm]
  have hmid : |(∫ v, g (ψ v) ∂μ.map (prefixProj M)) - ∫ v, g (ψ v) ∂ν.map (prefixProj M)| ≤
      tvDist (μ.map (prefixProj M)) (ν.map (prefixProj M)) := by
    rw [← ipmDist_unitBoundedSet_eq_tvDist]
    exact abs_integral_sub_le_ipmDist isUniversallyBounded_unitBoundedSet
      (mem_unitBoundedSet_iff.mpr ⟨hg_meas.comp hψ, fun v ↦ hg_bdd _⟩)
  have herr_ν := herr ν; rw [abs_sub_comm] at herr_ν
  linarith [herr μ, herr_ν, hmid,
    abs_sub_le (∫ t, g t ∂μ.map Φ) (∫ v, g (ψ v) ∂μ.map (prefixProj M)) (∫ t, g t ∂ν.map Φ),
    abs_sub_le (∫ v, g (ψ v) ∂μ.map (prefixProj M)) (∫ v, g (ψ v) ∂ν.map (prefixProj M))
      (∫ t, g t ∂ν.map Φ)]

/-- Total-variation convergence of the path-reward distribution under entrywise transition
convergence whenever `firstExitTime C` is `P_inf`-almost surely finite from `x`. -/
theorem tendsto_tvDist_map_firstTransitionPathReward
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)]
    (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    (h1 : ∀ z y : S, Tendsto (fun n ↦ (P n z).real {y}) atTop (𝓝 ((P_inf z).real {y})))
    {C : Set S} (α r : S → ℝ) {x : S}
    (hT_fin : markovChainLaw (Measure.dirac x) P_inf {ω | firstExitTime C ω = ⊤} = 0) :
    Tendsto (fun n ↦ tvDist
      ((markovChainLaw (Measure.dirac x) (P n)).map (firstTransitionPathReward C α r))
      ((markovChainLaw (Measure.dirac x) P_inf).map (firstTransitionPathReward C α r)))
      atTop (𝓝 0) := by
  classical
  let Φ := firstTransitionPathReward C α r
  let B : ∀ M : ℕ, Set (Fin (M + 1) → S) := fun M ↦ {v | ∃ i : Fin (M + 1), v i ∈ Cᶜ}
  let E : ℕ → Set (ℕ → S) := fun M ↦ {ω | firstExitTime C ω ≤ WithTop.some M}
  have hEB : ∀ M, E M = prefixProj M ⁻¹' B M := fun M ↦ by
    ext ω; simp only [E, B, mem_ofPred_eq, mem_preimage, prefixProj, firstExitTime_apply,
      hittingAfter_le_iff]
    exact ⟨fun ⟨j, ⟨_, hjM⟩, hjC⟩ ↦ ⟨⟨j, Nat.lt_succ_of_le hjM⟩, hjC⟩,
      fun ⟨i, hiC⟩ ↦ ⟨i.1, ⟨Nat.zero_le _, Nat.lt_succ_iff.mp i.2⟩, hiC⟩⟩
  let ψ : ∀ M : ℕ, (Fin (M + 1) → S) → ℝ≥0∞ := fun M v ↦
    ∑ j : Fin (M + 1), if ∀ i : Fin (M + 1), i.1 < j.1 → v i ∈ C then
      ENNReal.ofReal (Real.exp (-∑ i : Fin (M + 1), if i.1 < j.1 then α (v i) else 0) * r (v j))
    else 0
  have hΦ_eq : ∀ M, ∀ ω ∈ E M, Φ ω = ψ M (prefixProj M ω) := fun M ω hω ↦ by
    dsimp only [Φ]; rw [firstTransitionPathReward_apply]
    rw [tsum_eq_sum (s := Finset.range (M + 1)) fun j hj ↦ ite_eq_right_iff.mpr fun hle ↦ by
      simp at hj
      exact absurd (WithTop.coe_le_coe.mp ((Nat.cast_withTop j ▸ hle).trans hω)) (by omega)]
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : (j.1 : WithTop ℕ) ≤ firstExitTime C ω ↔
        ∀ i : Fin (M + 1), i.1 < j.1 → prefixProj M ω i ∈ C := by
      rw [coe_le_firstExitTime_iff]
      exact ⟨fun h i hi ↦ h i.1 hi, fun h k hk ↦ h ⟨k, lt_trans hk j.2⟩ hk⟩
    simp only [firstExitTime_apply] at hiff ⊢; simp only [hiff]; split_ifs
    · congr 2; congr 1; congr 1; dsimp only [prefixProj]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < j.1 then α (ω k) else 0) (M + 1),
        ← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
    · rfl
  have htail_tend : Tendsto (fun M : ℕ ↦
      (markovChainLaw (Measure.dirac x) P_inf).real (E M)ᶜ) atTop (𝓝 0) := by
    have hiInter : (⋂ M : ℕ, (E M)ᶜ) = {ω | firstExitTime C ω = ⊤} := by
      ext ω; simp only [mem_iInter, mem_compl_iff, E, mem_ofPred_eq]
      cases firstExitTime C ω with
      | top => simp
      | coe m =>
        simp only [WithTop.coe_le_coe, not_le]
        exact ⟨fun h ↦ absurd (h m) (lt_irrefl m), fun h ↦ nomatch h⟩
    have hanti : Antitone (fun M ↦ (E M)ᶜ) := fun M₁ M₂ h₁₂ ω hω hle ↦
      hω (hle.trans (WithTop.coe_le_coe.mpr h₁₂))
    have htend := tendsto_measure_iInter_atTop (μ := markovChainLaw (Measure.dirac x) P_inf)
      (fun M ↦ (hEB M ▸ (MeasurableSet.of_discrete.preimage
        (measurable_prefixProj M)).compl).nullMeasurableSet) hanti
      ⟨0, measure_ne_top (markovChainLaw (Measure.dirac x) P_inf) _⟩
    rw [hiInter, hT_fin] at htend
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htail_tend) (ε / 8) (by positivity)
  have htail_inf : (markovChainLaw (Measure.dirac x) P_inf).real (E M)ᶜ < ε / 8 := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hM M le_rfl
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_tvDist_map_prefix P P_inf h1 M x)) (ε / 8)
    (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let μ_n := markovChainLaw (Measure.dirac x) (P n)
  let μ_inf := markovChainLaw (Measure.dirac x) P_inf
  have htv_M : tvDist (μ_n.map (prefixProj M)) (μ_inf.map (prefixProj M)) < ε / 8 := by
    have hN_n := hN n hn
    change dist (tvDist (μ_n.map (prefixProj M)) (μ_inf.map (prefixProj M))) 0 < ε / 8 at hN_n
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hN_n
  have hE_meas : MeasurableSet (E M) :=
    hEB M ▸ MeasurableSet.of_discrete.preimage (measurable_prefixProj M)
  have htail_diff : |μ_n.real (E M)ᶜ - μ_inf.real (E M)ᶜ| ≤
      tvDist (μ_n.map (prefixProj M)) (μ_inf.map (prefixProj M)) := by
    have hmap : ∀ η : Measure (ℕ → S), η.real (E M)ᶜ = (η.map (prefixProj M)).real (B M)ᶜ :=
      fun η ↦ by rw [Measure.real, Measure.real,
        Measure.map_apply (measurable_prefixProj M) MeasurableSet.of_discrete, preimage_compl,
        ← hEB M]
    rw [hmap μ_n, hmap μ_inf]; exact abs_measureReal_sub_le_tvDist MeasurableSet.of_discrete
  have hbound := tvDist_map_le_of_eqOn (measurable_firstTransitionPathReward C α r)
    Measurable.of_discrete hE_meas (hΦ_eq M) (μ := μ_n) (ν := μ_inf)
  change dist (tvDist (μ_n.map Φ) (μ_inf.map Φ)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg]
  change μ_inf.real (E M)ᶜ < ε / 8 at htail_inf
  linarith [le_abs_self (μ_n.real (E M)ᶜ - μ_inf.real (E M)ᶜ)]

end CountableExcursion
end MeasurableExcursion
end ExcursionAndCylinderTV
end Papers.arxiv_2505_03168
