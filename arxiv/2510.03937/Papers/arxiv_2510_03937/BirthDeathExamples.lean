module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Andrei Tudor,
   "A Transience Criterion For Uniformly Bounded Markov Chains With Asymptotically
   Zero Mean Drift", arXiv:2510.03937 (v1), https://arxiv.org/abs/2510.03937v1.
   Original paper copyright (c) 2025 Dan Andrei Tudor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2510_03937.Defs

import Mathlib.Analysis.PSeries
import Papers.arxiv_2510_03937.FosterLyapunov

/-!
# Discrete Birth–Death Chains and Karlin–McGregor Dichotomy (`arXiv:2510.03937`, Example 4.2)

This module formalizes Example 4.2 of Dan Andrei Tudor, *"A Transience Criterion For Uniformly
Bounded Markov Chains With Asymptotically Zero Mean Drift"* (`arXiv:2510.03937v1`), constructing
general discrete birth–death chains on `ℕ`, proving the Karlin–McGregor recurrence/transience
dichotomy in terms of `∑ ρ_i` with `ρ_i = ∏_{j=1}^i (q_j / p_j)`, and instantiating both the
transient chain with drift `1 / (i + 1)` and the recurrent chain with drift `1 / (2 (i + 1))`.

## Main declarations

* `Papers.arxiv_2510_03937.natBirthDeathChain`, `Papers.arxiv_2510_03937.birthDeathRho`:
  general discrete birth–death transition kernel on `ℕ` with uniform jump bound `1` and its
  Karlin–McGregor product ratio `ρ_i = ∏_{j=1}^i (q_j / p_j)`.
* `Papers.arxiv_2510_03937.isRecurrent_natBirthDeathChain_of_not_summable`,
  `Papers.arxiv_2510_03937.isTransient_natBirthDeathChain_of_summable`: Karlin–McGregor
  recurrence (`∑ ρ_i = ∞`) and transience (`∑ ρ_i < ∞`) criteria on `ℕ`.
* `Papers.arxiv_2510_03937.fastDecayBirthDeathChain`: transient birth–death chain with
  `p_i = 1 / 2 + 1 / (2 (i + 1))`, `q_i = 1 / 2 - 1 / (2 (i + 1))`, mean drift `1 / (i + 1)`, and
  summable `ρ_i = 2 / ((i + 1) (i + 2))`.
* `Papers.arxiv_2510_03937.slowDecayBirthDeathChain`: recurrent birth–death chain with
  `p_i = 1 / 2 + 1 / (4 (i + 1))`, `q_i = 1 / 2 - 1 / (4 (i + 1))`, mean drift `1 / (2 (i + 1))`
  for `i ≥ 1`, and divergent `ρ_i = 3 / (2 i + 3)`.

## Source correspondence

In `mean_drift_conditions.tex` (`arXiv:2510.03937v1`):
* Section 4, Example 4.2 (`lines 317–334`):
  `natBirthDeathChain`, `birthDeathRho`, `isRecurrent_natBirthDeathChain_of_not_summable`,
  `isTransient_natBirthDeathChain_of_summable`, `fastDecayBirthDeathChain`,
  `slowDecayBirthDeathChain`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2510_03937

/-! ### Helper lemmas for finitely supported transition measures -/

private lemma summable_and_tsum_ofReal_smul_dirac {w : ℝ} (hw : 0 ≤ w) (a : ℕ) (g : ℕ → ℝ) :
    Summable (fun j : ℕ ↦ ((ENNReal.ofReal w • Measure.dirac a : Measure ℕ).real {j}) * g j) ∧
      (∑' j : ℕ, ((ENNReal.ofReal w • Measure.dirac a : Measure ℕ).real {j}) * g j) =
        w * g a := by
  have hval (j : ℕ) :
      ((ENNReal.ofReal w • Measure.dirac a : Measure ℕ).real {j}) * g j =
        if j = a then w * g a else 0 := by
    rw [measureReal_def, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton j)]
    by_cases hja : j = a
    · subst hja; simp [ENNReal.toReal_ofReal hw]
    · rw [Set.indicator_of_notMem (by simp [Ne.symm hja])]; simp [hja]
  simp_rw [hval]
  have hs := hasSum_ite_eq a (w * g a)
  exact ⟨hs.summable, hs.tsum_eq⟩

private lemma summable_and_tsum_add_measure_mul {μ₁ μ₂ : Measure ℕ}
    (hfin₁ : ∀ j, μ₁ {j} ≠ ∞) (hfin₂ : ∀ j, μ₂ {j} ≠ ∞) {g : ℕ → ℝ}
    (h₁ : Summable fun j : ℕ ↦ μ₁.real {j} * g j)
    (h₂ : Summable fun j : ℕ ↦ μ₂.real {j} * g j) :
    Summable (fun j : ℕ ↦ (μ₁ + μ₂).real {j} * g j) ∧
      (∑' j : ℕ, (μ₁ + μ₂).real {j} * g j) =
        (∑' j : ℕ, μ₁.real {j} * g j) + ∑' j : ℕ, μ₂.real {j} * g j := by
  have hpt (j : ℕ) : (μ₁ + μ₂).real {j} * g j = μ₁.real {j} * g j + μ₂.real {j} * g j := by
    rw [measureReal_def, add_apply, ENNReal.toReal_add (hfin₁ j) (hfin₂ j),
      ← measureReal_def, ← measureReal_def, add_mul]
  simp_rw [hpt]
  exact ⟨h₁.add h₂, h₁.tsum_add h₂⟩

private lemma ofReal_smul_dirac_ne_top (w : ℝ) (a j : ℕ) :
    (ENNReal.ofReal w • Measure.dirac a : Measure ℕ) {j} ≠ ∞ := by
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

private lemma tsum_two_ofReal_dirac {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (a₁ a₂ : ℕ) (g : ℕ → ℝ) :
    (∑' j : ℕ, ((ENNReal.ofReal w₁ • Measure.dirac a₁ +
      ENNReal.ofReal w₂ • Measure.dirac a₂ : Measure ℕ).real {j}) * g j) =
      w₁ * g a₁ + w₂ * g a₂ := by
  obtain ⟨hs1, ht1⟩ := summable_and_tsum_ofReal_smul_dirac hw₁ a₁ g
  obtain ⟨hs2, ht2⟩ := summable_and_tsum_ofReal_smul_dirac hw₂ a₂ g
  obtain ⟨_, ht12⟩ := summable_and_tsum_add_measure_mul
    (ofReal_smul_dirac_ne_top w₁ a₁) (ofReal_smul_dirac_ne_top w₂ a₂) hs1 hs2
  rw [ht12, ht1, ht2]

private lemma tsum_three_ofReal_dirac {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (a₁ a₂ a₃ : ℕ) (g : ℕ → ℝ) :
    (∑' j : ℕ, ((ENNReal.ofReal w₁ • Measure.dirac a₁ +
      ENNReal.ofReal w₂ • Measure.dirac a₂ +
      ENNReal.ofReal w₃ • Measure.dirac a₃ : Measure ℕ).real {j}) * g j) =
      w₁ * g a₁ + w₂ * g a₂ + w₃ * g a₃ := by
  obtain ⟨hs1, ht1⟩ := summable_and_tsum_ofReal_smul_dirac hw₁ a₁ g
  obtain ⟨hs2, ht2⟩ := summable_and_tsum_ofReal_smul_dirac hw₂ a₂ g
  obtain ⟨hs3, ht3⟩ := summable_and_tsum_ofReal_smul_dirac hw₃ a₃ g
  have hf12 (j : ℕ) : (ENNReal.ofReal w₁ • Measure.dirac a₁ +
      ENNReal.ofReal w₂ • Measure.dirac a₂ : Measure ℕ) {j} ≠ ∞ := by
    rw [add_apply]
    exact ENNReal.add_ne_top.mpr ⟨ofReal_smul_dirac_ne_top _ _ j, ofReal_smul_dirac_ne_top _ _ j⟩
  obtain ⟨hs12, ht12⟩ := summable_and_tsum_add_measure_mul
    (ofReal_smul_dirac_ne_top w₁ a₁) (ofReal_smul_dirac_ne_top w₂ a₂) hs1 hs2
  obtain ⟨_, ht123⟩ := summable_and_tsum_add_measure_mul
    hf12 (ofReal_smul_dirac_ne_top w₃ a₃) hs12 hs3
  rw [ht123, ht12, ht1, ht2, ht3]

/-! ### Example 4.2: Discrete birth–death chains and Karlin–McGregor dichotomy -/

/-- **Discrete birth–death transition kernel on `ℕ`** with upward jump probabilities `p : ℕ → ℝ`
and downward jump probabilities `q : ℕ → ℝ` (holding at the current state with remaining probability
`1 - p 0` at `0` and `1 - p i - q i` at `i ≥ 1`, and defaulting to zero-step holding if parameters
fall outside the probability simplex). -/
noncomputable def natBirthDeathChain (p q : ℕ → ℝ) : Kernel ℕ ℕ where
  toFun
    | 0 =>
      if 0 ≤ p 0 ∧ p 0 ≤ 1 then
        ENNReal.ofReal (p 0) • Measure.dirac 1 + ENNReal.ofReal (1 - p 0) • Measure.dirac 0
      else Measure.dirac 0
    | i + 1 =>
      if 0 ≤ p (i + 1) ∧ 0 ≤ q (i + 1) ∧ p (i + 1) + q (i + 1) ≤ 1 then
        ENNReal.ofReal (p (i + 1)) • Measure.dirac (i + 2) +
          ENNReal.ofReal (q (i + 1)) • Measure.dirac i +
          ENNReal.ofReal (1 - p (i + 1) - q (i + 1)) • Measure.dirac (i + 1)
      else Measure.dirac (i + 1)
  measurable' := measurable_of_countable _

/-- Definitional unfolding of `natBirthDeathChain`. -/
theorem natBirthDeathChain_def (p q : ℕ → ℝ) (i : ℕ) :
    natBirthDeathChain p q i = match i with
      | 0 => if 0 ≤ p 0 ∧ p 0 ≤ 1 then
          ENNReal.ofReal (p 0) • Measure.dirac 1 + ENNReal.ofReal (1 - p 0) • Measure.dirac 0
        else Measure.dirac 0
      | k + 1 => if 0 ≤ p (k + 1) ∧ 0 ≤ q (k + 1) ∧ p (k + 1) + q (k + 1) ≤ 1 then
          ENNReal.ofReal (p (k + 1)) • Measure.dirac (k + 2) +
            ENNReal.ofReal (q (k + 1)) • Measure.dirac k +
            ENNReal.ofReal (1 - p (k + 1) - q (k + 1)) • Measure.dirac (k + 1)
        else Measure.dirac (k + 1) := by cases i <;> rfl

/-- Evaluation of `natBirthDeathChain` at `0` for valid boundary probability `0 ≤ p 0 ≤ 1`. -/
theorem natBirthDeathChain_zero_of_mem {p : ℕ → ℝ} (q : ℕ → ℝ) (hp0 : 0 ≤ p 0) (hp1 : p 0 ≤ 1) :
    natBirthDeathChain p q 0 =
      ENNReal.ofReal (p 0) • Measure.dirac 1 + ENNReal.ofReal (1 - p 0) • Measure.dirac 0 := by
  change (if 0 ≤ p 0 ∧ p 0 ≤ 1 then _ else _) = _
  exact ite_eq_left ⟨hp0, hp1⟩

/-- Evaluation of `natBirthDeathChain` at `i + 1` when `0 ≤ p (i + 1)`, `0 ≤ q (i + 1)`, and
`p (i + 1) + q (i + 1) ≤ 1`. -/
theorem natBirthDeathChain_succ_of_valid {p q : ℕ → ℝ} {i : ℕ} (hp : 0 ≤ p (i + 1))
    (hq : 0 ≤ q (i + 1)) (hpq : p (i + 1) + q (i + 1) ≤ 1) :
    natBirthDeathChain p q (i + 1) =
      ENNReal.ofReal (p (i + 1)) • Measure.dirac (i + 2) +
        ENNReal.ofReal (q (i + 1)) • Measure.dirac i +
        ENNReal.ofReal (1 - p (i + 1) - q (i + 1)) • Measure.dirac (i + 1) := by
  change (if 0 ≤ p (i + 1) ∧ 0 ≤ q (i + 1) ∧ p (i + 1) + q (i + 1) ≤ 1 then _ else _) = _
  exact ite_eq_left ⟨hp, hq, hpq⟩

/-- `natBirthDeathChain p q` is unconditionally a Markov kernel for any `p, q : ℕ → ℝ`. -/
instance instIsMarkovKernelNatBirthDeathChain (p q : ℕ → ℝ) :
    IsMarkovKernel (natBirthDeathChain p q) := by
  refine ⟨fun i ↦ ⟨?_⟩⟩
  cases i with
  | zero =>
    change ((if 0 ≤ p 0 ∧ p 0 ≤ 1 then _ else _ : Measure ℕ)) Set.univ = 1
    split_ifs with h0
    · simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add h0.1 (sub_nonneg.mpr h0.2), add_sub_cancel, ENNReal.ofReal_one]
    · simp
  | succ i =>
    change ((if 0 ≤ p (i + 1) ∧ 0 ≤ q (i + 1) ∧ p (i + 1) + q (i + 1) ≤ 1 then _ else _ :
      Measure ℕ)) Set.univ = 1
    split_ifs with h
    · simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add h.1 h.2.1,
        ← ENNReal.ofReal_add (add_nonneg h.1 h.2.1) (by linarith [h.2.2]),
        show p (i + 1) + q (i + 1) + (1 - p (i + 1) - q (i + 1)) = 1 by ring, ENNReal.ofReal_one]
    · simp

/-- Every `natBirthDeathChain p q` has uniform jump bound `1`. -/
theorem isUniformlyBoundedWith_natBirthDeathChain (p q : ℕ → ℝ) :
    IsUniformlyBoundedWith (natBirthDeathChain p q) 1 := by
  rw [isUniformlyBoundedWith_def]
  intro i j hij
  rw [lt_abs] at hij
  cases i with
  | zero =>
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    change ((if 0 ≤ p 0 ∧ p 0 ≤ 1 then _ else _ : Measure ℕ)) {j} = 0
    split_ifs <;> simp [Measure.dirac_apply' _ (measurableSet_singleton j), hj0, hj1]
  | succ i =>
    have h1 : j ≠ i + 2 := by omega
    have h2 : j ≠ i := by omega
    have h3 : j ≠ i + 1 := by omega
    change ((if 0 ≤ p (i + 1) ∧ 0 ≤ q (i + 1) ∧ p (i + 1) + q (i + 1) ≤ 1 then _ else _ :
      Measure ℕ)) {j} = 0
    split_ifs <;> simp [Measure.dirac_apply' _ (measurableSet_singleton j), h1, h2, h3]

/-- When `p 0 > 0`, `p 0 ≤ 1`, and `p i > 0`, `q i > 0`, `p i + q i ≤ 1` for all `i ≥ 1`, the
discrete birth–death chain `natBirthDeathChain p q` is irreducible on `ℕ`. -/
theorem isIrreducible_natBirthDeathChain {p q : ℕ → ℝ} (hp0 : 0 < p 0) (hp0_le : p 0 ≤ 1)
    (hpq : ∀ i ≥ 1, 0 < p i ∧ 0 < q i ∧ p i + q i ≤ 1) :
    (natBirthDeathChain p q).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hup (n : ℕ) : (natBirthDeathChain p q).Reaches n (n + 1) := Kernel.reaches_of_pos <| by
    cases n with
    | zero =>
      rw [natBirthDeathChain_zero_of_mem q hp0.le hp0_le, add_apply]
      exact lt_of_lt_of_le (by simp [ENNReal.ofReal_pos.mpr hp0]) le_self_add
    | succ m =>
      obtain ⟨hpm, hqm, hsum⟩ := hpq (m + 1) (Nat.le_add_left 1 m)
      rw [natBirthDeathChain_succ_of_valid hpm.le hqm.le hsum, add_apply, add_apply]
      exact lt_of_lt_of_le (by simp [ENNReal.ofReal_pos.mpr hpm]) (le_self_add.trans le_self_add)
  have hdown (n : ℕ) : (natBirthDeathChain p q).Reaches (n + 1) n := Kernel.reaches_of_pos <| by
    obtain ⟨hpm, hqm, hsum⟩ := hpq (n + 1) (Nat.le_add_left 1 n)
    rw [natBirthDeathChain_succ_of_valid hpm.le hqm.le hsum, add_apply, add_apply]
    exact lt_of_lt_of_le (by simp [ENNReal.ofReal_pos.mpr hqm]) (le_add_self.trans le_self_add)
  intro a b
  rcases le_total a b with hab | hba
  · induction b, hab using Nat.le_induction with
    | base => exact Kernel.Reaches.refl a
    | succ k _ ih => exact ih.trans (hup k)
  · induction a, hba using Nat.le_induction with
    | base => exact Kernel.Reaches.refl b
    | succ k _ ih => exact (hdown k).trans ih

/-- **Karlin–McGregor product ratio** `ρ_i = ∏_{j=1}^i (q_j / p_j)` for a discrete birth–death
chain with upward probabilities `p` and downward probabilities `q`. -/
noncomputable def birthDeathRho (p q : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 i, (q j / p j)

/-- Definitional unfolding of `birthDeathRho`. -/
theorem birthDeathRho_def (p q : ℕ → ℝ) (i : ℕ) :
    birthDeathRho p q i = ∏ j ∈ Finset.Icc 1 i, (q j / p j) := by rfl

@[simp, grind =]
theorem birthDeathRho_zero (p q : ℕ → ℝ) : birthDeathRho p q 0 = 1 := by
  rw [birthDeathRho_def]; simp

/-- Step recursion `birthDeathRho p q (i + 1) = birthDeathRho p q i * (q (i + 1) / p (i + 1))`. -/
theorem birthDeathRho_succ (p q : ℕ → ℝ) (i : ℕ) :
    birthDeathRho p q (i + 1) = birthDeathRho p q i * (q (i + 1) / p (i + 1)) := by
  rw [birthDeathRho_def, birthDeathRho_def]
  have hins : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.prod_insert (by simp), mul_comm]

private noncomputable def birthDeathScale (p q : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ m ∈ Finset.range i, birthDeathRho p q m

private lemma birthDeathRho_pos {p q : ℕ → ℝ}
    (hpq : ∀ i ≥ 1, 0 < p i ∧ 0 < q i ∧ p i + q i ≤ 1) (m : ℕ) :
    0 < birthDeathRho p q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hpm, hqm, _⟩ := hpq (m + 1) (Nat.le_add_left 1 m)
    rw [birthDeathRho_succ]
    exact mul_pos ih (div_pos hqm hpm)

private lemma tsum_natBirthDeathChain_succ_mul {p q : ℕ → ℝ} {m : ℕ}
    (hpm : 0 ≤ p (m + 1)) (hqm : 0 ≤ q (m + 1)) (hsum : p (m + 1) + q (m + 1) ≤ 1)
    (g : ℕ → ℝ) :
    (∑' j : ℕ, ((natBirthDeathChain p q) (m + 1)).real {j} * g j) =
      p (m + 1) * g (m + 2) + q (m + 1) * g m + (1 - p (m + 1) - q (m + 1)) * g (m + 1) := by
  have hstay : 0 ≤ 1 - p (m + 1) - q (m + 1) := by linarith
  rw [natBirthDeathChain_succ_of_valid hpm hqm hsum,
    tsum_three_ofReal_dirac hpm hqm hstay (m + 2) m (m + 1) g]

private lemma tsum_birthDeathScale_eq_zero {p q : ℕ → ℝ}
    (hpq : ∀ i ≥ 1, 0 < p i ∧ 0 < q i ∧ p i + q i ≤ 1) {i : ℕ} (hi : 1 ≤ i) :
    (∑' j : ℕ, ((natBirthDeathChain p q) i).real {j} *
      (birthDeathScale p q j - birthDeathScale p q i)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  obtain ⟨hpm, hqm, hsum⟩ := hpq (m + 1) (Nat.le_add_left 1 m)
  let g : ℕ → ℝ := fun j ↦ birthDeathScale p q j - birthDeathScale p q (m + 1)
  rw [tsum_natBirthDeathChain_succ_mul hpm.le hqm.le hsum g]
  have hup_diff : g (m + 2) = birthDeathRho p q (m + 1) := by
    simp [g, birthDeathScale, Finset.sum_range_succ]
  have hdn_diff : g m = -birthDeathRho p q m := by
    simp [g, birthDeathScale, Finset.sum_range_succ]
  have hst_diff : g (m + 1) = 0 := sub_self _
  rw [hup_diff, hdn_diff, hst_diff, birthDeathRho_succ, mul_zero, add_zero]
  have hp_ne : p (m + 1) ≠ 0 := hpm.ne'
  field_simp [hp_ne]; ring

/-- **Karlin–McGregor recurrence criterion for discrete birth–death chains on `ℕ`.** If `p 0 > 0`,
`p 0 ≤ 1`, `p i > 0`, `q i > 0`, and `p i + q i ≤ 1` for all `i ≥ 1`, and `∑ ρ_i = ∞`
(`¬ Summable (birthDeathRho p q)`), then every state `x : ℕ` is recurrent. -/
theorem isRecurrent_natBirthDeathChain_of_not_summable {p q : ℕ → ℝ} (hp0 : 0 < p 0)
    (hp0_le : p 0 ≤ 1) (hpq : ∀ i ≥ 1, 0 < p i ∧ 0 < q i ∧ p i + q i ≤ 1)
    (hns : ¬ Summable (birthDeathRho p q)) (x : ℕ) :
    (natBirthDeathChain p q).IsRecurrent x := by
  have := isIrreducible_natBirthDeathChain hp0 hp0_le hpq
  have hub := isUniformlyBoundedWith_natBirthDeathChain p q
  have hnn (m : ℕ) : 0 ≤ birthDeathRho p q m := (birthDeathRho_pos hpq m).le
  have htend : Tendsto (birthDeathScale p q) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hns
  refine isRecurrent_of_mertens_nat (natBirthDeathChain p q) (N := 1) (f := birthDeathScale p q)
    (fun i hi ↦ ⟨hub.summable_mul _ i, (tsum_birthDeathScale_eq_zero hpq hi).le⟩) htend x

/-- **Karlin–McGregor transience criterion for discrete birth–death chains on `ℕ`.** If `p 0 > 0`,
`p 0 ≤ 1`, `p i > 0`, `q i > 0`, and `p i + q i ≤ 1` for all `i ≥ 1`, and
`Summable (birthDeathRho p q)`, then every state `x : ℕ` is transient. -/
theorem isTransient_natBirthDeathChain_of_summable {p q : ℕ → ℝ} (hp0 : 0 < p 0)
    (hp0_le : p 0 ≤ 1) (hpq : ∀ i ≥ 1, 0 < p i ∧ 0 < q i ∧ p i + q i ≤ 1)
    (hs : Summable (birthDeathRho p q)) (x : ℕ) :
    (natBirthDeathChain p q).IsTransient x := by
  have := isIrreducible_natBirthDeathChain hp0 hp0_le hpq
  let f : ℕ → ℝ := fun i ↦ -birthDeathScale p q i
  have hnn (m : ℕ) : 0 ≤ birthDeathRho p q m := (birthDeathRho_pos hpq m).le
  have hbdd : ∃ B : ℝ, ∀ i, |f i| ≤ B := by
    refine ⟨∑' m : ℕ, birthDeathRho p q m, fun i ↦ ?_⟩
    have hscale_nn : 0 ≤ birthDeathScale p q i := Finset.sum_nonneg fun m _ ↦ hnn m
    rw [show |f i| = birthDeathScale p q i by simp [f, abs_of_nonneg hscale_nn]]
    exact hs.sum_le_tsum (Finset.range i) fun m _ ↦ hnn m
  have hdrift (i : ℕ) (hi : 1 ≤ i) :
      (∑' j : ℕ, ((natBirthDeathChain p q) i).real {j} * (f j - f i)) ≤ 0 := by
    have heq (j : ℕ) :
        ((natBirthDeathChain p q) i).real {j} * (f j - f i) =
          -(((natBirthDeathChain p q) i).real {j} *
            (birthDeathScale p q j - birthDeathScale p q i)) := by simp only [f]; ring
    simp_rw [heq, tsum_neg, tsum_birthDeathScale_eq_zero hpq hi, neg_zero, le_rfl]
  have hlt : ∃ k ≥ 1, ∀ i ≤ 1, f k < f i := by
    refine ⟨2, by decide, fun i hi ↦ ?_⟩
    have hρ1 : 0 < birthDeathRho p q 1 := birthDeathRho_pos hpq 1
    have hf2 : f 2 = -(1 + birthDeathRho p q 1) := by
      simp [f, birthDeathScale, Finset.sum_range_succ]
    rw [hf2]
    interval_cases i
    · have hf0 : f 0 = 0 := by simp [f, birthDeathScale]
      rw [hf0]; linarith
    · have hf1 : f 1 = -1 := by simp [f, birthDeathScale]
      rw [hf1]; linarith
  exact isTransient_of_mertens_nat (natBirthDeathChain p q) le_rfl hbdd hdrift hlt x

/-- Upward step probabilities `p_i = 1 / 2 + 1 / (2 (i + 1))` of the transient birth–death chain. -/
noncomputable def fastDecayBirthProb (i : ℕ) : ℝ := 1 / 2 + 1 / (2 * ((i : ℝ) + 1))

/-- Definitional unfolding of `fastDecayBirthProb`. -/
theorem fastDecayBirthProb_def :
    fastDecayBirthProb = fun i : ℕ ↦ 1 / 2 + 1 / (2 * ((i : ℝ) + 1)) := by rfl

@[simp, grind =] theorem fastDecayBirthProb_apply (i : ℕ) :
    fastDecayBirthProb i = 1 / 2 + 1 / (2 * ((i : ℝ) + 1)) := by rfl

/-- Downward probabilities `q_i = 1 / 2 - 1 / (2 (i + 1))` of the transient birth–death chain. -/
noncomputable def fastDecayDeathProb (i : ℕ) : ℝ := 1 / 2 - 1 / (2 * ((i : ℝ) + 1))

/-- Definitional unfolding of `fastDecayDeathProb`. -/
theorem fastDecayDeathProb_def :
    fastDecayDeathProb = fun i : ℕ ↦ 1 / 2 - 1 / (2 * ((i : ℝ) + 1)) := by rfl

@[simp, grind =] theorem fastDecayDeathProb_apply (i : ℕ) :
    fastDecayDeathProb i = 1 / 2 - 1 / (2 * ((i : ℝ) + 1)) := by rfl

/-- **Transient birth–death chain with asymptotically zero drift `1 / (i + 1)`.** -/
noncomputable def fastDecayBirthDeathChain : Kernel ℕ ℕ :=
  natBirthDeathChain fastDecayBirthProb fastDecayDeathProb

/-- Definitional unfolding of `fastDecayBirthDeathChain`. -/
theorem fastDecayBirthDeathChain_def :
    fastDecayBirthDeathChain = natBirthDeathChain fastDecayBirthProb fastDecayDeathProb := by rfl

/-- `fastDecayBirthDeathChain` is a Markov kernel on `ℕ`. -/
instance instIsMarkovKernelFastDecayBirthDeathChain : IsMarkovKernel fastDecayBirthDeathChain := by
  rw [fastDecayBirthDeathChain_def]; infer_instance

private lemma fastDecay_params_valid :
    0 < fastDecayBirthProb 0 ∧ fastDecayBirthProb 0 ≤ 1 ∧
      ∀ i ≥ 1, 0 < fastDecayBirthProb i ∧ 0 < fastDecayDeathProb i ∧
        fastDecayBirthProb i + fastDecayDeathProb i ≤ 1 := by
  refine ⟨by norm_num [fastDecayBirthProb], by norm_num [fastDecayBirthProb], fun i hi ↦ ?_⟩
  have hbound : 1 / (2 * ((i : ℝ) + 1)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by
      have : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi; linarith)
  have hpos : 0 < 1 / (2 * ((i : ℝ) + 1)) := by positivity
  dsimp only [fastDecayBirthProb, fastDecayDeathProb]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `fastDecayBirthDeathChain` is irreducible on `ℕ`. -/
theorem isIrreducible_fastDecayBirthDeathChain :
    fastDecayBirthDeathChain.IsIrreducible Measure.count := by
  obtain ⟨hp0, hp0_le, hpq⟩ := fastDecay_params_valid
  rw [fastDecayBirthDeathChain_def]
  exact isIrreducible_natBirthDeathChain hp0 hp0_le hpq

/-- Mean drift of `fastDecayBirthDeathChain`: `meanDrift i = 1 / (i + 1)` for every `i : ℕ`. -/
theorem meanDrift_fastDecayBirthDeathChain (i : ℕ) :
    meanDrift fastDecayBirthDeathChain i = 1 / ((i : ℝ) + 1) := by
  obtain ⟨hp0, hp0_le, hpq⟩ := fastDecay_params_valid
  rw [meanDrift_def, fastDecayBirthDeathChain_def]
  cases i with
  | zero =>
    rw [natBirthDeathChain_zero_of_mem _ hp0.le hp0_le,
      tsum_two_ofReal_dirac hp0.le (sub_nonneg.mpr hp0_le) 1 0 (fun j ↦ (j : ℝ) - (0 : ℕ))]
    norm_num [fastDecayBirthProb]
  | succ m =>
    obtain ⟨hpm, hqm, hsum⟩ := hpq (m + 1) (Nat.le_add_left 1 m)
    rw [tsum_natBirthDeathChain_succ_mul hpm.le hqm.le hsum
      (fun j ↦ (j : ℝ) - ((m + 1 : ℕ) : ℝ))]
    simp only [fastDecayBirthProb, fastDecayDeathProb]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    push_cast; field_simp; ring

/-- The mean drifts of `fastDecayBirthDeathChain` converge to `0` as `i → ∞`. -/
theorem tendsto_meanDrift_fastDecayBirthDeathChain :
    Tendsto (meanDrift fastDecayBirthDeathChain) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact h.congr fun i ↦ (meanDrift_fastDecayBirthDeathChain i).symm

/-- Closed-form Karlin–McGregor ratio `ρ_i = 2 / ((i + 1) (i + 2))` for
`fastDecayBirthDeathChain`. -/
theorem birthDeathRho_fastDecay (i : ℕ) :
    birthDeathRho fastDecayBirthProb fastDecayDeathProb i =
      2 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
  induction i with
  | zero => norm_num [birthDeathRho_zero]
  | succ m ih =>
    rw [birthDeathRho_succ, ih]
    dsimp only [fastDecayBirthProb, fastDecayDeathProb]
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    push_cast; field_simp; ring

/-- Summability of `birthDeathRho fastDecayBirthProb fastDecayDeathProb`. -/
theorem summable_birthDeathRho_fastDecay :
    Summable (birthDeathRho fastDecayBirthProb fastDecayDeathProb) := by
  have htend : Tendsto (fun N : ℕ ↦ 2 - 2 / ((N : ℝ) + 1)) atTop (𝓝 2) := by
    have h0 : Tendsto (fun N : ℕ ↦ 2 * (1 / ((N : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    have hsub := (tendsto_const_nhds (x := (2 : ℝ))).sub h0
    simpa only [mul_zero, sub_zero, mul_one_div] using hsub
  have hhas : HasSum (birthDeathRho fastDecayBirthProb fastDecayDeathProb) 2 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun i ↦ by rw [birthDeathRho_fastDecay]; positivity]
    refine htend.congr fun N ↦ ?_
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, birthDeathRho_fastDecay]
      have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      push_cast; field_simp; ring
  exact hhas.summable

/-- Every state of `fastDecayBirthDeathChain` is transient. -/
theorem isTransient_fastDecayBirthDeathChain (x : ℕ) :
    fastDecayBirthDeathChain.IsTransient x := by
  obtain ⟨hp0, hp0_le, hpq⟩ := fastDecay_params_valid
  exact isTransient_natBirthDeathChain_of_summable hp0 hp0_le hpq summable_birthDeathRho_fastDecay x

/-- Upward step probabilities `p_i = 1 / 2 + 1 / (4 (i + 1))` of the recurrent birth–death chain. -/
noncomputable def slowDecayBirthProb (i : ℕ) : ℝ := 1 / 2 + 1 / (4 * ((i : ℝ) + 1))

/-- Definitional unfolding of `slowDecayBirthProb`. -/
theorem slowDecayBirthProb_def :
    slowDecayBirthProb = fun i : ℕ ↦ 1 / 2 + 1 / (4 * ((i : ℝ) + 1)) := by rfl

@[simp, grind =] theorem slowDecayBirthProb_apply (i : ℕ) :
    slowDecayBirthProb i = 1 / 2 + 1 / (4 * ((i : ℝ) + 1)) := by rfl

/-- Downward probabilities `q_i = 1 / 2 - 1 / (4 (i + 1))` of the recurrent birth–death chain. -/
noncomputable def slowDecayDeathProb (i : ℕ) : ℝ := 1 / 2 - 1 / (4 * ((i : ℝ) + 1))

/-- Definitional unfolding of `slowDecayDeathProb`. -/
theorem slowDecayDeathProb_def :
    slowDecayDeathProb = fun i : ℕ ↦ 1 / 2 - 1 / (4 * ((i : ℝ) + 1)) := by rfl

@[simp, grind =] theorem slowDecayDeathProb_apply (i : ℕ) :
    slowDecayDeathProb i = 1 / 2 - 1 / (4 * ((i : ℝ) + 1)) := by rfl

/-- **Recurrent birth–death chain with asymptotically zero drift `1 / (2 (i + 1))`.** -/
noncomputable def slowDecayBirthDeathChain : Kernel ℕ ℕ :=
  natBirthDeathChain slowDecayBirthProb slowDecayDeathProb

/-- Definitional unfolding of `slowDecayBirthDeathChain`. -/
theorem slowDecayBirthDeathChain_def :
    slowDecayBirthDeathChain = natBirthDeathChain slowDecayBirthProb slowDecayDeathProb := by rfl

/-- `slowDecayBirthDeathChain` is a Markov kernel on `ℕ`. -/
instance instIsMarkovKernelSlowDecayBirthDeathChain : IsMarkovKernel slowDecayBirthDeathChain := by
  rw [slowDecayBirthDeathChain_def]; infer_instance

private lemma slowDecay_params_valid :
    0 < slowDecayBirthProb 0 ∧ slowDecayBirthProb 0 ≤ 1 ∧
      ∀ i ≥ 1, 0 < slowDecayBirthProb i ∧ 0 < slowDecayDeathProb i ∧
        slowDecayBirthProb i + slowDecayDeathProb i ≤ 1 := by
  refine ⟨by norm_num [slowDecayBirthProb], by norm_num [slowDecayBirthProb], fun i hi ↦ ?_⟩
  have hbound : 1 / (4 * ((i : ℝ) + 1)) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by
      have : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi; linarith)
  have hpos : 0 < 1 / (4 * ((i : ℝ) + 1)) := by positivity
  dsimp only [slowDecayBirthProb, slowDecayDeathProb]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `slowDecayBirthDeathChain` is irreducible on `ℕ`. -/
theorem isIrreducible_slowDecayBirthDeathChain :
    slowDecayBirthDeathChain.IsIrreducible Measure.count := by
  obtain ⟨hp0, hp0_le, hpq⟩ := slowDecay_params_valid
  rw [slowDecayBirthDeathChain_def]
  exact isIrreducible_natBirthDeathChain hp0 hp0_le hpq

/-- For every `i ≥ 1`, `meanDrift slowDecayBirthDeathChain i = 1 / (2 (i + 1))`. -/
theorem meanDrift_slowDecayBirthDeathChain {i : ℕ} (hi : 1 ≤ i) :
    meanDrift slowDecayBirthDeathChain i = 1 / (2 * ((i : ℝ) + 1)) := by
  obtain ⟨_, _, hpq⟩ := slowDecay_params_valid
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  obtain ⟨hpm, hqm, hsum⟩ := hpq (m + 1) (Nat.le_add_left 1 m)
  rw [meanDrift_def, slowDecayBirthDeathChain_def,
    tsum_natBirthDeathChain_succ_mul hpm.le hqm.le hsum
      (fun j ↦ (j : ℝ) - ((m + 1 : ℕ) : ℝ))]
  simp only [slowDecayBirthProb, slowDecayDeathProb]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  push_cast; field_simp; ring

/-- The mean drifts of `slowDecayBirthDeathChain` converge to `0` as `i → ∞`. -/
theorem tendsto_meanDrift_slowDecayBirthDeathChain :
    Tendsto (meanDrift slowDecayBirthDeathChain) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    simpa only [mul_zero] using h0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [meanDrift_slowDecayBirthDeathChain hi]
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  field_simp

/-- Closed-form Karlin–McGregor ratio `ρ_i = 3 / (2 i + 3)` for `slowDecayBirthDeathChain`. -/
theorem birthDeathRho_slowDecay (i : ℕ) :
    birthDeathRho slowDecayBirthProb slowDecayDeathProb i = 3 / (2 * (i : ℝ) + 3) := by
  induction i with
  | zero => norm_num [birthDeathRho_zero]
  | succ m ih =>
    rw [birthDeathRho_succ, ih]
    dsimp only [slowDecayBirthProb, slowDecayDeathProb]
    have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h2 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
    have h3 : (0 : ℝ) < 2 * (m : ℝ) + 5 := by positivity
    push_cast; field_simp; ring

/-- Divergence (`¬ Summable`) of `birthDeathRho slowDecayBirthProb slowDecayDeathProb`. -/
theorem not_summable_birthDeathRho_slowDecay :
    ¬ Summable (birthDeathRho slowDecayBirthProb slowDecayDeathProb) := by
  intro hs
  have hshift : Summable (fun i : ℕ ↦ (((i + 2 : ℕ) : ℝ))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) hs
    rw [birthDeathRho_slowDecay, inv_eq_one_div]
    have hle : (1 : ℝ) / (((i + 2 : ℕ) : ℝ)) ≤ 2 / (2 * (i : ℝ) + 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; linarith
    exact hle.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp hshift)

/-- Every state of `slowDecayBirthDeathChain` is recurrent. -/
theorem isRecurrent_slowDecayBirthDeathChain (x : ℕ) :
    slowDecayBirthDeathChain.IsRecurrent x := by
  obtain ⟨hp0, hp0_le, hpq⟩ := slowDecay_params_valid
  exact isRecurrent_natBirthDeathChain_of_not_summable hp0 hp0_le hpq
    not_summable_birthDeathRho_slowDecay x

end Papers.arxiv_2510_03937
