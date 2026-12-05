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

import Papers.arxiv_2510_03937.FosterLyapunov

/-!
# Positive-Recurrent Chain with Vanishing Positive Drift (`arXiv:2510.03937`, Example 4.1)

This module formalizes Example 4.1 of Dan Andrei Tudor, *"A Transience Criterion For Uniformly
Bounded Markov Chains With Asymptotically Zero Mean Drift"* (`arXiv:2510.03937v1`), constructing an
irreducible positive-recurrent Markov chain on `ℕ` whose one-step mean drift satisfies
`γ_i = 2 / i > 0` for all `i ≥ 8` and converges to `0` as `i → ∞` (showing that unbounded upward
jumps prevent transience under vanishing positive drift).

## Main declarations

* `Papers.arxiv_2510_03937.neg_prob_example_vanishingDrift_of_Icc`,
  `Papers.arxiv_2510_03937.not_exists_markovKernel_vanishingDrift_at_two`: verification that the
  literal transition weight `1 / 8 - 1 / i` for `i ↦ i - 1` is negative for `2 ≤ i ≤ 7`, motivating
  the standing-assumption-compliant piecewise definition on `i < 8`.
* `Papers.arxiv_2510_03937.vanishingDriftErgodicChain`: the irreducible Markov kernel on `ℕ` with
  geometric jumps from `0`, uniform two-point jumps on `1 ≤ i ≤ 7`, and four-point jumps
  `0` (`1 / 2`), `3 i` (`1 / 4`), `i + 1` (`1 / 8 + 1 / i`), `i - 1` (`1 / 8 - 1 / i`) for `i ≥ 8`.
* `Papers.arxiv_2510_03937.isIrreducible_vanishingDriftErgodicChain`,
  `Papers.arxiv_2510_03937.isPositiveRecurrent_vanishingDriftErgodicChain`,
  `Papers.arxiv_2510_03937.meanDrift_vanishingDriftErgodicChain`,
  `Papers.arxiv_2510_03937.tendsto_meanDrift_vanishingDriftErgodicChain`: irreducibility, positive
  recurrence of every state, exact drift formula `meanDrift i = 2 / i` for `i ≥ 8`, and convergence
  `meanDrift i → 0`.

## Source correspondence

In `mean_drift_conditions.tex` (`arXiv:2510.03937v1`):
* Section 4, Example 4.1 (`lines 310–315`):
  `neg_prob_example_vanishingDrift_of_Icc`, `not_exists_markovKernel_vanishingDrift_at_two`,
  `vanishingDriftErgodicChain`, `isIrreducible_vanishingDriftErgodicChain`,
  `isPositiveRecurrent_vanishingDriftErgodicChain`, `meanDrift_vanishingDriftErgodicChain`,
  `tendsto_meanDrift_vanishingDriftErgodicChain`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2510_03937

/-! ### Helper lemmas for finitely supported transition measures -/

private lemma ennreal_one_div_eq_ofReal {b : ℕ} (hb : 0 < b) :
    (1 / (b : ℝ≥0∞)) = ENNReal.ofReal (1 / (b : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hb), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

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

private lemma tsum_four_ofReal_dirac {w₁ w₂ w₃ w₄ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) (a₁ a₂ a₃ a₄ : ℕ) (g : ℕ → ℝ) :
    (∑' j : ℕ, ((ENNReal.ofReal w₁ • Measure.dirac a₁ +
      ENNReal.ofReal w₂ • Measure.dirac a₂ +
      ENNReal.ofReal w₃ • Measure.dirac a₃ +
      ENNReal.ofReal w₄ • Measure.dirac a₄ : Measure ℕ).real {j}) * g j) =
      w₁ * g a₁ + w₂ * g a₂ + w₃ * g a₃ + w₄ * g a₄ := by
  obtain ⟨hs1, ht1⟩ := summable_and_tsum_ofReal_smul_dirac hw₁ a₁ g
  obtain ⟨hs2, ht2⟩ := summable_and_tsum_ofReal_smul_dirac hw₂ a₂ g
  obtain ⟨hs3, ht3⟩ := summable_and_tsum_ofReal_smul_dirac hw₃ a₃ g
  obtain ⟨hs4, ht4⟩ := summable_and_tsum_ofReal_smul_dirac hw₄ a₄ g
  have hf12 (j : ℕ) : (ENNReal.ofReal w₁ • Measure.dirac a₁ +
      ENNReal.ofReal w₂ • Measure.dirac a₂ : Measure ℕ) {j} ≠ ∞ := by
    rw [add_apply]
    exact ENNReal.add_ne_top.mpr ⟨ofReal_smul_dirac_ne_top _ _ j, ofReal_smul_dirac_ne_top _ _ j⟩
  have hf123 (j : ℕ) : (ENNReal.ofReal w₁ • Measure.dirac a₁ +
      ENNReal.ofReal w₂ • Measure.dirac a₂ +
      ENNReal.ofReal w₃ • Measure.dirac a₃ : Measure ℕ) {j} ≠ ∞ := by
    rw [add_apply]; exact ENNReal.add_ne_top.mpr ⟨hf12 j, ofReal_smul_dirac_ne_top _ _ j⟩
  obtain ⟨hs12, ht12⟩ := summable_and_tsum_add_measure_mul
    (ofReal_smul_dirac_ne_top w₁ a₁) (ofReal_smul_dirac_ne_top w₂ a₂) hs1 hs2
  obtain ⟨hs123, ht123⟩ := summable_and_tsum_add_measure_mul
    hf12 (ofReal_smul_dirac_ne_top w₃ a₃) hs12 hs3
  obtain ⟨_, ht1234⟩ := summable_and_tsum_add_measure_mul
    hf123 (ofReal_smul_dirac_ne_top w₄ a₄) hs123 hs4
  rw [ht1234, ht123, ht12, ht1, ht2, ht3, ht4]

/-! ### Example 4.1: Positive-recurrent chain with vanishing positive drift `2 / i` -/

/-- For every integer `i` with `2 ≤ i ≤ 7`, the expression `1 / 8 - 1 / i` is strictly negative. -/
theorem neg_prob_example_vanishingDrift_of_Icc {i : ℕ} (hi2 : 2 ≤ i) (hi7 : i ≤ 7) :
    (1 : ℝ) / 8 - 1 / (i : ℝ) < 0 := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr hi2)
  have hi_lt8 : (i : ℝ) < 8 := lt_of_le_of_lt (Nat.cast_le.mpr hi7) (by norm_num)
  exact sub_neg.mpr (one_div_lt_one_div_of_lt hi_pos hi_lt8)

/-- No transition kernel `κ` on `ℕ` can satisfy `(κ 2).real {1} = 1 / 8 - 1 / 2`. -/
theorem not_exists_markovKernel_vanishingDrift_at_two :
    ¬ ∃ κ : Kernel ℕ ℕ, (κ 2).real {1} = 1 / 8 - 1 / (2 : ℝ) := by
  rintro ⟨κ, hκ⟩
  have hnn : 0 ≤ (κ 2).real {1} := measureReal_nonneg
  linarith

/-- **Positive-recurrent chain with vanishing positive drift `2 / i` for `i ≥ 8`:**
from `0`, jumps to `j + 1` with geometric weight `2^{-(j+1)}`; on `1 ≤ i ≤ 7`, jumps to `0` or
`i + 1` with probability `1 / 2` each; for `i ≥ 8`, jumps to `0` (`1 / 2`), `3 i` (`1 / 4`),
`i + 1` (`1 / 8 + 1 / i`), and `i - 1` (`1 / 8 - 1 / i`). -/
noncomputable def vanishingDriftErgodicChain : Kernel ℕ ℕ where
  toFun i :=
    if i = 0 then
      Measure.sum fun j : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • Measure.dirac (j + 1)
    else if i ≤ 7 then
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (i + 1)
    else
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac (3 * i) +
        ENNReal.ofReal ((1 : ℝ) / 8 + 1 / (i : ℝ)) • Measure.dirac (i + 1) +
        ENNReal.ofReal ((1 : ℝ) / 8 - 1 / (i : ℝ)) • Measure.dirac (i - 1)
  measurable' := measurable_of_countable _

/-- Definitional evaluation of `vanishingDriftErgodicChain`. -/
theorem vanishingDriftErgodicChain_def (i : ℕ) :
    vanishingDriftErgodicChain i =
      if i = 0 then
        Measure.sum fun j : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • Measure.dirac (j + 1)
      else if i ≤ 7 then
        (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (i + 1)
      else
        (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac (3 * i) +
          ENNReal.ofReal ((1 : ℝ) / 8 + 1 / (i : ℝ)) • Measure.dirac (i + 1) +
          ENNReal.ofReal ((1 : ℝ) / 8 - 1 / (i : ℝ)) • Measure.dirac (i - 1) := by rfl

@[simp, grind =]
theorem vanishingDriftErgodicChain_zero :
    vanishingDriftErgodicChain 0 =
      Measure.sum fun j : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • Measure.dirac (j + 1) := by
  rw [vanishingDriftErgodicChain_def, ite_eq_left rfl]

/-- Transition measure of `vanishingDriftErgodicChain` for `1 ≤ i ≤ 7`. -/
theorem vanishingDriftErgodicChain_of_Icc {i : ℕ} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) :
    vanishingDriftErgodicChain i =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (i + 1) := by
  rw [vanishingDriftErgodicChain_def, ite_eq_right (Nat.ne_of_gt hi1), ite_eq_left hi7]

/-- Transition measure of `vanishingDriftErgodicChain` for `i ≥ 8`. -/
theorem vanishingDriftErgodicChain_of_ge_eight {i : ℕ} (hi : 8 ≤ i) :
    vanishingDriftErgodicChain i =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac (3 * i) +
        ENNReal.ofReal ((1 : ℝ) / 8 + 1 / (i : ℝ)) • Measure.dirac (i + 1) +
        ENNReal.ofReal ((1 : ℝ) / 8 - 1 / (i : ℝ)) • Measure.dirac (i - 1) := by
  have hi0 : i ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 8) hi)
  have hi7 : ¬ i ≤ 7 := not_le_of_gt (lt_of_lt_of_le (by decide : 7 < 8) hi)
  rw [vanishingDriftErgodicChain_def, ite_eq_right hi0, ite_eq_right hi7]

/-- `vanishingDriftErgodicChain` is a Markov kernel on `ℕ`. -/
instance instIsMarkovKernelVanishingDriftErgodicChain :
    IsMarkovKernel vanishingDriftErgodicChain := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) :=
    ennreal_one_div_eq_ofReal (b := 2) (by decide)
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) :=
    ennreal_one_div_eq_ofReal (b := 4) (by decide)
  refine ⟨fun i ↦ ⟨?_⟩⟩
  by_cases hi0 : i = 0
  · subst hi0
    rw [vanishingDriftErgodicChain_zero, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, _root_.pow_succ, ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 1 / 2 = ENNReal.ofReal (1 / 2) := by
      rw [h12, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [hsub, h12]
    exact ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne' ENNReal.ofReal_ne_top
  · by_cases hi7 : i ≤ 7
    · rw [vanishingDriftErgodicChain_of_Icc (Nat.pos_of_ne_zero hi0) hi7]
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one]
      rw [h12, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · have hi8 : 8 ≤ i := by omega
      rw [vanishingDriftErgodicChain_of_ge_eight hi8]
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one]
      have hplus : 0 ≤ (1 : ℝ) / 8 + 1 / (i : ℝ) := by positivity
      have hminus : 0 ≤ (1 : ℝ) / 8 - 1 / (i : ℝ) := by
        have : 1 / (i : ℝ) ≤ 1 / 8 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hi8)
        linarith
      rw [h12, h14, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) hplus, ← ENNReal.ofReal_add (by linarith) hminus,
        show (1 : ℝ) / 2 + 1 / 4 + (1 / 8 + 1 / (i : ℝ)) + (1 / 8 - 1 / (i : ℝ)) = 1 by ring,
        ENNReal.ofReal_one]

/-- `vanishingDriftErgodicChain` is irreducible on `ℕ`. -/
theorem isIrreducible_vanishingDriftErgodicChain :
    vanishingDriftErgodicChain.IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hfrom0 (b : ℕ) : vanishingDriftErgodicChain.Reaches 0 b := by
    cases b with
    | zero => exact Kernel.Reaches.refl 0
    | succ m =>
      refine Kernel.reaches_of_pos ?_
      rw [vanishingDriftErgodicChain_zero, Measure.sum_apply _ (measurableSet_singleton (m + 1))]
      refine lt_of_lt_of_le ?_
        (Summable.le_tsum CompleteLattice.summable m fun _ _ ↦ zero_le)
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton (m + 1)),
        mul_one]
      exact ENNReal.pow_pos (by simp) (m + 1)
  have hto0 (a : ℕ) : vanishingDriftErgodicChain.Reaches a 0 := by
    by_cases ha0 : a = 0
    · subst ha0; exact Kernel.Reaches.refl 0
    · refine Kernel.reaches_of_pos ?_
      by_cases ha7 : a ≤ 7
      · rw [vanishingDriftErgodicChain_of_Icc (Nat.pos_of_ne_zero ha0) ha7, add_apply]
        exact lt_of_lt_of_le (by simp) le_self_add
      · rw [vanishingDriftErgodicChain_of_ge_eight (by omega), add_apply, add_apply, add_apply]
        exact lt_of_lt_of_le (by simp)
          (le_self_add.trans (le_self_add.trans le_self_add))
  exact fun a b ↦ Kernel.Reaches.trans (hto0 a) (hfrom0 b)

/-- Every state of `vanishingDriftErgodicChain` is positive recurrent. -/
theorem isPositiveRecurrent_vanishingDriftErgodicChain (x : ℕ) :
    vanishingDriftErgodicChain.IsPositiveRecurrent x := by
  have := isIrreducible_vanishingDriftErgodicChain
  refine isPositiveRecurrent_of_iInf_pos vanishingDriftErgodicChain (j := 0) ?_ x
  have hne : Nonempty {i : ℕ // i ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_ciInf fun ⟨i, hi0⟩ ↦ ?_)
  have hle_enn : (1 / 2 : ℝ≥0∞) ≤ vanishingDriftErgodicChain i {0} := by
    by_cases hi7 : i ≤ 7
    · rw [vanishingDriftErgodicChain_of_Icc (Nat.pos_of_ne_zero hi0) hi7, add_apply]
      exact (by simp : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) {0}).trans_le
        le_self_add
    · rw [vanishingDriftErgodicChain_of_ge_eight (by omega), add_apply, add_apply, add_apply]
      exact (by simp : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) {0}).trans_le
        (le_self_add.trans (le_self_add.trans le_self_add))
  have h12 : (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞).toReal := by
    have h12_enn : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) :=
      ennreal_one_div_eq_ofReal (b := 2) (by decide)
    rw [h12_enn, ENNReal.toReal_ofReal (by norm_num)]
  rw [measureReal_def, h12]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle_enn

/-- For every `i ≥ 8`, `meanDrift vanishingDriftErgodicChain i = 2 / i`. -/
theorem meanDrift_vanishingDriftErgodicChain {i : ℕ} (hi : 8 ≤ i) :
    meanDrift vanishingDriftErgodicChain i = 2 / (i : ℝ) := by
  rw [meanDrift_def, vanishingDriftErgodicChain_of_ge_eight hi]
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) :=
    ennreal_one_div_eq_ofReal (b := 2) (by decide)
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) :=
    ennreal_one_div_eq_ofReal (b := 4) (by decide)
  have hp_pos : 0 ≤ (1 : ℝ) / 8 + 1 / (i : ℝ) := by positivity
  have hm_pos : 0 ≤ (1 : ℝ) / 8 - 1 / (i : ℝ) := by
    have : 1 / (i : ℝ) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hi)
    linarith
  rw [h12, h14, tsum_four_ofReal_dirac (by norm_num) (by norm_num) hp_pos hm_pos
    0 (3 * i) (i + 1) (i - 1) (fun j ↦ (j : ℝ) - (i : ℝ))]
  have hi1 : 1 ≤ i := le_trans (by decide : 1 ≤ 8) hi
  simp only [Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hi1]
  ring

/-- The mean drifts of `vanishingDriftErgodicChain` converge to `0` as `i → ∞`. -/
theorem tendsto_meanDrift_vanishingDriftErgodicChain :
    Tendsto (meanDrift vanishingDriftErgodicChain) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i : ℕ ↦ 2 / (i : ℝ)) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
    simpa only [Function.comp_def, mul_zero, div_eq_mul_inv] using h0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with i hi
  exact (meanDrift_vanishingDriftErgodicChain hi).symm

end Papers.arxiv_2510_03937
