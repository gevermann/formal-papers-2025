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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2510_03937.FosterLyapunov

/-!
# Asymptotically Zero Mean Drifts and Transience Criterion (`arXiv:2510.03937`)

Formalization of the main results of Section 4 of Dan Andrei Tudor, *"A Transience Criterion For
Uniformly Bounded Markov Chains With Asymptotically Zero Mean Drift"* (`arXiv:2510.03937v1`):
the transience criterion for uniformly bounded Markov chains with locally regular monotone drifts,
its power-law drift corollary, and the benchmark `i^{-α}` chain whose second-moment drifts vanish
asymptotically.

## Main declarations

* `Papers.arxiv_2510_03937.isTransient_of_locallyRegular_monotone_drift`: transience of
  uniformly bounded irreducible chains with positive, eventually antitone, square-summable mean
  drifts satisfying `d * driftSqOscillation (meanDrift κ) d i ≤ (1 / 2) * (meanDrift κ i) ^ 3`.
* `Papers.arxiv_2510_03937.exists_locallyRegular_of_asymptotic_rpow_drift`,
  `Papers.arxiv_2510_03937.isTransient_of_asymptotic_rpow_drift`: local regularity and
  transience for asymptotic power-law drifts `C * i^{-α} * (1 + ε i)` with `1 / 2 < α < 1` and
  `localMaxAbs ε d i = O(i⁻¹)`.
* `Papers.arxiv_2510_03937.tudorExampleChain`,
  `Papers.arxiv_2510_03937.instIsMarkovKernelTudorExampleChain`,
  `Papers.arxiv_2510_03937.isIrreducible_tudorExampleChain`,
  `Papers.arxiv_2510_03937.isUniformlyBoundedWith_tudorExampleChain`,
  `Papers.arxiv_2510_03937.meanDrift_tudorExampleChain`,
  `Papers.arxiv_2510_03937.isTransient_tudorExampleChain`,
  `Papers.arxiv_2510_03937.secondMomentDrift_tudorExampleChain`,
  `Papers.arxiv_2510_03937.tendsto_secondMomentDrift_tudorExampleChain`,
  `Papers.arxiv_2510_03937.not_eventually_pos_lower_bound_secondMomentDrift_tudorExampleChain`:
  benchmark `i^{-α}` chain with `meanDrift = (1 / 36) * i^{-α}` and vanishing second-moment
  drifts `secondMomentDrift = (43 / 36) * i^{-α} → 0`.

## Source correspondence

In `mean_drift_conditions.tex` (`arXiv:2510.03937v1`):
* `\label{thm:transience}` (lines 340–386): `isTransient_of_locallyRegular_monotone_drift`.
* `\label{driftfamily}` (lines 391–474): `exists_locallyRegular_of_asymptotic_rpow_drift`,
  `isTransient_of_asymptotic_rpow_drift`.
* Final example (lines 478–489): `tudorExampleChain` and its properties (with boundary transitions
  at `i = 0, 1` specified on `ℕ` so `meanDrift (tudorExampleChain α) i = (1 / 36) * i^{-α}` for
  all `i ≥ 1`).
-/

public section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set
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

private lemma measure_add_ne_top {μ₁ μ₂ : Measure ℕ}
    (h₁ : ∀ j, μ₁ {j} ≠ ∞) (h₂ : ∀ j, μ₂ {j} ≠ ∞) (j : ℕ) : (μ₁ + μ₂) {j} ≠ ∞ := by
  rw [add_apply]; exact ENNReal.add_ne_top.mpr ⟨h₁ j, h₂ j⟩

private lemma tsum_three_ofReal_dirac {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (a₁ a₂ a₃ : ℕ) (g : ℕ → ℝ) :
    (∑' j : ℕ, ((ENNReal.ofReal w₁ • Measure.dirac a₁ +
      ENNReal.ofReal w₂ • Measure.dirac a₂ +
      ENNReal.ofReal w₃ • Measure.dirac a₃ : Measure ℕ).real {j}) * g j) =
      w₁ * g a₁ + w₂ * g a₂ + w₃ * g a₃ := by
  obtain ⟨hs1, ht1⟩ := summable_and_tsum_ofReal_smul_dirac hw₁ a₁ g
  obtain ⟨hs2, ht2⟩ := summable_and_tsum_ofReal_smul_dirac hw₂ a₂ g
  obtain ⟨hs3, ht3⟩ := summable_and_tsum_ofReal_smul_dirac hw₃ a₃ g
  have hf1 := ofReal_smul_dirac_ne_top w₁ a₁
  have hf2 := ofReal_smul_dirac_ne_top w₂ a₂
  obtain ⟨hs12, ht12⟩ := summable_and_tsum_add_measure_mul hf1 hf2 hs1 hs2
  obtain ⟨_, ht123⟩ := summable_and_tsum_add_measure_mul
    (measure_add_ne_top hf1 hf2) (ofReal_smul_dirac_ne_top w₃ a₃) hs12 hs3
  rw [ht123, ht12, ht1, ht2, ht3]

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
  have hf1 := ofReal_smul_dirac_ne_top w₁ a₁
  have hf2 := ofReal_smul_dirac_ne_top w₂ a₂
  have hf3 := ofReal_smul_dirac_ne_top w₃ a₃
  obtain ⟨hs12, ht12⟩ := summable_and_tsum_add_measure_mul hf1 hf2 hs1 hs2
  obtain ⟨hs123, ht123⟩ :=
    summable_and_tsum_add_measure_mul (measure_add_ne_top hf1 hf2) hf3 hs12 hs3
  obtain ⟨_, ht1234⟩ := summable_and_tsum_add_measure_mul
    (measure_add_ne_top (measure_add_ne_top hf1 hf2) hf3)
    (ofReal_smul_dirac_ne_top w₄ a₄) hs123 hs4
  rw [ht1234, ht123, ht12, ht1, ht2, ht3, ht4]

private lemma ennreal_one_div_eq_ofReal {b : ℕ} (hb : 0 < b) :
    (1 / (b : ℝ≥0∞)) = ENNReal.ofReal (1 / (b : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hb), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

private lemma ennreal_one_div_two : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) :=
  ennreal_one_div_eq_ofReal (b := 2) (by decide)
private lemma ennreal_one_div_thirtysix : (1 / 36 : ℝ≥0∞) = ENNReal.ofReal (1 / 36) :=
  ennreal_one_div_eq_ofReal (b := 36) (by decide)

private lemma ennreal_seventeen_div_thirtysix :
    (17 / 36 : ℝ≥0∞) = ENNReal.ofReal (17 / 36) := by
  rw [ENNReal.ofReal_div_of_pos (x := (17 : ℝ)) (by norm_num),
    show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, show (36 : ℝ) = ((36 : ℕ) : ℝ) by norm_num,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]; rfl

/-! ### 1. Main transience criterion for locally regular monotone drifts -/

private lemma tail_tsum_sub_eq_sum_Ico {g : ℕ → ℝ} (hg : Summable g) {a b : ℕ} (hab : a ≤ b) :
    (∑' k : ℕ, g (a + k)) - (∑' k : ℕ, g (b + k)) = ∑ m ∈ Finset.Ico a b, g m := by
  have hsa : Summable fun k : ℕ ↦ g (a + k) :=
    ((summable_nat_add_iff a).mpr hg).congr fun k ↦ congrArg g (Nat.add_comm k a)
  have hsplit := hsa.sum_add_tsum_nat_add (b - a)
  rw [show (fun k : ℕ ↦ g (a + (k + (b - a)))) = fun k : ℕ ↦ g (b + k) by
    ext k; congr 1; omega] at hsplit
  have hsum_eq : (∑ r ∈ Finset.range (b - a), g (a + r)) = ∑ m ∈ Finset.Ico a b, g m := by
    refine Finset.sum_bij (fun r _ ↦ a + r)
      (fun r hr ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right a r, by rw [Finset.mem_range] at hr; omega⟩)
      (fun r₁ _ r₂ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - a, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega),
        by rw [Finset.mem_Ico] at hm; omega⟩)
      (fun _ _ ↦ rfl)
  linarith [hsplit, hsum_eq]

/-- **Transience criterion for uniformly bounded chains with locally regular monotone drifts.**
Let `κ` be an irreducible Markov kernel on `ℕ` uniformly bounded with bound `d`. If there exists
`N : ℕ` such that `(i)` `0 < meanDrift κ i` for all `i ≥ N`, `(ii)` `meanDrift κ` is antitone on
`Set.Ici N`, `(iii)` `∑' k, (meanDrift κ k) ^ 2` is summable, and `(iv)`
`d * driftSqOscillation (meanDrift κ) d i ≤ (1 / 2) * (meanDrift κ i) ^ 3` for all `i ≥ N`, then
every state `x : ℕ` is transient for `κ`. -/
theorem isTransient_of_locallyRegular_monotone_drift
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {d N : ℕ} (hub : IsUniformlyBoundedWith κ d)
    (hpos : ∀ i ≥ N, 0 < meanDrift κ i)
    (hanti : AntitoneOn (meanDrift κ) (Set.Ici N))
    (hsumm : Summable (fun k : ℕ ↦ (meanDrift κ k) ^ 2))
    (hosc : ∀ i ≥ N, (d : ℝ) * driftSqOscillation (meanDrift κ) d i ≤
      (1 / 2 : ℝ) * (meanDrift κ i) ^ 3) (x : ℕ) :
    κ.IsTransient x := by
  let γ : ℕ → ℝ := meanDrift κ
  let f : ℕ → ℝ := fun i ↦ ∑' k : ℕ, (γ (i + k)) ^ 2
  set M : ℕ := max N 1 + d
  have hM1 : 1 ≤ M := by omega
  have hNM : N ≤ M := by omega
  have hf_anti : Antitone f := fun a b hab ↦ by
    have hdiff := tail_tsum_sub_eq_sum_Ico hsumm hab
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico a b, (γ m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change f b ≤ f a; linarith
  have hbdd : ∃ B : ℝ, ∀ i, |f i| ≤ B := ⟨f 0, fun i ↦ by
    rw [abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]; exact hf_anti (Nat.zero_le i)⟩
  have hlt : ∃ k ≥ M, ∀ r ≤ M, f k < f r := by
    refine ⟨M + 1, Nat.le_succ M, fun r hr ↦ lt_of_lt_of_le ?_ (hf_anti hr)⟩
    have hstep := tail_tsum_sub_eq_sum_Ico hsumm (Nat.le_succ M)
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton] at hstep
    have hγM_sq : 0 < (γ M) ^ 2 := sq_pos_of_pos (hpos M hNM)
    change f (M + 1) < f M; linarith
  have hsq_anti {a b : ℕ} (ha : N ≤ a) (hab : a ≤ b) : (γ b) ^ 2 ≤ (γ a) ^ 2 :=
    pow_le_pow_left₀ (hpos b (ha.trans hab)).le (hanti ha (ha.trans hab) hab) 2
  have hdrift (i : ℕ) (hi : M ≤ i) : (∑' j : ℕ, (κ i).real {j} * (f j - f i)) ≤ 0 := by
    have hiN : N ≤ i := hNM.trans hi
    have hpt (j : ℕ) (hj : j ∈ Finset.Icc (i - d) (i + d)) :
        f j - f i ≤ -((j : ℝ) - (i : ℝ)) * (γ i) ^ 2 + (d : ℝ) * driftSqOscillation γ d i := by
      have hj_bounds := Finset.mem_Icc.mp hj
      have hjN : N ≤ j := by omega
      rcases lt_trichotomy j i with hji | rfl | hij
      · have hdiff : f j - f i = ∑ m ∈ Finset.Ico j i, (γ m) ^ 2 :=
          tail_tsum_sub_eq_sum_Ico hsumm hji.le
        have hsum_le : (∑ m ∈ Finset.Ico j i, (γ m) ^ 2) ≤ ((i : ℝ) - (j : ℝ)) * (γ j) ^ 2 := by
          refine (Finset.sum_le_sum fun m hm ↦ hsq_anti hjN (Finset.mem_Ico.mp hm).1).trans_eq ?_
          simp [Nat.cast_sub hji.le]
        have hk_osc : |(γ j) ^ 2 - (γ i) ^ 2| ≤ driftSqOscillation γ d i :=
          abs_sq_sub_sq_le_driftSqOscillation γ (by rw [abs_le]; omega)
        have hij_le_d : (i : ℝ) - (j : ℝ) ≤ (d : ℝ) := by
          rw [← Nat.cast_sub hji.le]; exact_mod_cast (by omega : i - j ≤ d)
        have herr : ((i : ℝ) - (j : ℝ)) * ((γ j) ^ 2 - (γ i) ^ 2) ≤
            (d : ℝ) * driftSqOscillation γ d i :=
          (mul_le_mul_of_nonneg_left (le_abs_self _)
            (sub_nonneg.mpr (Nat.cast_le.mpr hji.le))).trans
            (mul_le_mul hij_le_d hk_osc (abs_nonneg _) (Nat.cast_nonneg d))
        linarith
      · simp only [sub_self, neg_zero, zero_mul, zero_add]
        exact mul_nonneg (Nat.cast_nonneg d) (driftSqOscillation_nonneg γ d j)
      · have hdiff : f i - f j = ∑ m ∈ Finset.Ico i j, (γ m) ^ 2 :=
          tail_tsum_sub_eq_sum_Ico hsumm hij.le
        have hsum_ge : ((j : ℝ) - (i : ℝ)) * (γ (j - 1)) ^ 2 ≤
            ∑ m ∈ Finset.Ico i j, (γ m) ^ 2 := by
          have heq : ((j : ℝ) - (i : ℝ)) * (γ (j - 1)) ^ 2 =
              ∑ _m ∈ Finset.Ico i j, (γ (j - 1)) ^ 2 := by simp [Nat.cast_sub hij.le]
          rw [heq]
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm' := Finset.mem_Ico.mp hm
          exact hsq_anti (hiN.trans hm'.1) (by omega)
        have hk_osc : |(γ (j - 1)) ^ 2 - (γ i) ^ 2| ≤ driftSqOscillation γ d i :=
          abs_sq_sub_sq_le_driftSqOscillation γ (by rw [abs_le]; omega)
        have hji_le_d : (j : ℝ) - (i : ℝ) ≤ (d : ℝ) := by
          rw [← Nat.cast_sub hij.le]; exact_mod_cast (by omega : j - i ≤ d)
        have herr : -(((j : ℝ) - (i : ℝ)) * ((γ (j - 1)) ^ 2 - (γ i) ^ 2)) ≤
            (d : ℝ) * driftSqOscillation γ d i := by
          rw [← mul_neg]
          exact (mul_le_mul_of_nonneg_left (neg_le_abs _)
            (sub_nonneg.mpr (Nat.cast_le.mpr hij.le))).trans
            (mul_le_mul hji_le_d hk_osc (abs_nonneg _) (Nat.cast_nonneg d))
        linarith
    rw [hub.tsum_mul_eq_sum_Icc (fun j ↦ f j - f i) i]
    have hsum_prob : (∑ j ∈ Finset.Icc (i - d) (i + d), (κ i).real {j}) = 1 := by
      have h1 := hub.tsum_mul_eq_sum_Icc (fun _ ↦ (1 : ℝ)) i
      simp only [mul_one] at h1
      rw [← h1]
      simp_rw [measureReal_def]
      rw [← ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top (κ i) {j},
        show (∑' j : ℕ, κ i {j}) = 1 by
          simpa only [Set.indicator_univ, measure_univ] using
            Measure.tsum_indicator_apply_singleton (κ i) Set.univ MeasurableSet.univ,
        ENNReal.toReal_one]
    calc (∑ j ∈ Finset.Icc (i - d) (i + d), (κ i).real {j} * (f j - f i))
        ≤ ∑ j ∈ Finset.Icc (i - d) (i + d), (κ i).real {j} *
            (-((j : ℝ) - (i : ℝ)) * (γ i) ^ 2 + (d : ℝ) * driftSqOscillation γ d i) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hpt j hj) measureReal_nonneg
      _ = -(∑ j ∈ Finset.Icc (i - d) (i + d), (κ i).real {j} * ((j : ℝ) - (i : ℝ))) * (γ i) ^ 2 +
            (∑ j ∈ Finset.Icc (i - d) (i + d), (κ i).real {j}) *
              ((d : ℝ) * driftSqOscillation γ d i) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = -(γ i) ^ 3 + (d : ℝ) * driftSqOscillation γ d i := by
          rw [← hub.meanDrift_eq_sum_Icc i, hsum_prob, one_mul]; dsimp only [γ]; ring
      _ ≤ -(1 / 2 : ℝ) * (γ i) ^ 3 := by linarith [hosc i hiN]
      _ ≤ 0 := by have := pow_pos (hpos i hiN) 3; linarith
  exact isTransient_of_mertens_nat κ hM1 hbdd hdrift hlt x

/-! ### 2. Power-law asymptotically zero drift family corollary -/

private lemma rpow_neg_le_of_ge_half {β x y : ℝ} (hβ : 0 ≤ β) (hy : 0 < y) (hxy : y / 2 ≤ x) :
    x ^ (-β) ≤ 2 ^ β * y ^ (-β) := by
  have hx : 0 < x := lt_of_lt_of_le (half_pos hy) hxy
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos (half_pos hy) β)
    (Real.rpow_le_rpow (half_pos hy).le hxy hβ)
  have hdiv : ((y / 2) ^ β)⁻¹ = 2 ^ β * (y ^ β)⁻¹ := by
    rw [Real.div_rpow hy.le zero_le_two, inv_div, div_eq_mul_inv]
  rwa [hdiv] at hinv

private lemma abs_rpow_neg_sub_le_of_mem_Icc {α : ℝ} (hα : 0 < α) {d i k : ℕ}
    (hi : 2 * d + 2 ≤ i) (hk : k ∈ Finset.Icc (i - d) (i + d)) :
    |(k : ℝ) ^ (-2 * α) - (i : ℝ) ^ (-2 * α)| ≤
      (2 * α * 2 ^ (2 * α + 1) * (d : ℝ)) * (i : ℝ) ^ (-(2 * α + 1)) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_bounds := Finset.mem_Icc.mp hk
  have hhalf_k : (i : ℝ) / 2 ≤ (k : ℝ) := by
    have : (i : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : i ≤ 2 * k)
    linarith
  let C_lip : ℝ := 2 * α * 2 ^ (2 * α + 1) * (i : ℝ) ^ (-(2 * α + 1))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ ↦ x ^ (-2 * α)) (f' := fun x : ℝ ↦ (-2 * α) * x ^ (-2 * α - 1))
    (s := Set.Ici ((i : ℝ) / 2)) (C := C_lip)
    (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl
      (lt_of_lt_of_le (half_pos hi_pos) hx).ne')).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le (half_pos hi_pos) hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_neg (by linarith), show -(-2 * α) = 2 * α by ring,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos _), show -2 * α - 1 = -(2 * α + 1) by ring]
      have hr := rpow_neg_le_of_ge_half (by linarith : 0 ≤ 2 * α + 1) hi_pos hx
      exact (mul_le_mul_of_nonneg_left hr (by linarith)).trans_eq (by dsimp [C_lip]; ring))
    (convex_Ici _) (half_le_self hi_pos.le) hhalf_k
  have hki_le : ‖(k : ℝ) - (i : ℝ)‖ ≤ (d : ℝ) := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by exact_mod_cast (by omega : -(d : ℤ) ≤ (k : ℤ) - (i : ℤ)),
      by exact_mod_cast (by omega : (k : ℤ) - (i : ℤ) ≤ (d : ℤ))⟩
  rw [Real.norm_eq_abs] at hmvt
  have h1 : C_lip * ‖(k : ℝ) - (i : ℝ)‖ ≤
      (2 * α * 2 ^ (2 * α + 1) * (d : ℝ)) * (i : ℝ) ^ (-(2 * α + 1)) :=
    (mul_le_mul_of_nonneg_left hki_le (by dsimp [C_lip]; positivity)).trans_eq
      (by dsimp [C_lip]; ring)
  exact hmvt.trans h1

private lemma driftSqOscillation_le_of_asymptotic_rpow
    {γ ε : ℕ → ℝ} {d M₀ : ℕ} {C α D₀ : ℝ} (hC : 0 ≤ C) (hα_pos : 0 < α) (hD₀ : 0 ≤ D₀)
    (hM₀_1 : 1 ≤ M₀) (hγ : ∀ j ≥ 1, γ j = C * (j : ℝ) ^ (-α) * (1 + ε j))
    (hε_half : ∀ j ≥ M₀, |ε j| ≤ 1 / 2)
    {i : ℕ} (hi_M₀ : M₀ + d ≤ i) (hi_2d : 2 * d + 2 ≤ i)
    (hlmax_O : localMaxAbs ε d i ≤ D₀ * ((i : ℝ))⁻¹) :
    driftSqOscillation γ d i ≤
      (C ^ 2 * (2 * α * 2 ^ (2 * α + 1) * (d : ℝ)) +
        3 * C ^ 2 * (2 ^ (2 * α) + 1) * D₀) * (i : ℝ) ^ (-(2 * α + 1)) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_rpow (j : ℕ) : ((j : ℝ) ^ (-α)) ^ 2 = (j : ℝ) ^ (-2 * α) := by
    rw [← Real.rpow_natCast ((j : ℝ) ^ (-α)) 2, ← Real.rpow_mul (Nat.cast_nonneg j)]
    congr 1; push_cast; ring
  have hquad {u : ℝ} (hu : |u| ≤ 1 / 2) : |(1 + u) ^ 2 - 1| ≤ 3 * |u| := by
    have h2 : |2 + u| ≤ 3 := by rw [abs_le] at hu ⊢; constructor <;> linarith
    rw [show (1 + u) ^ 2 - 1 = u * (2 + u) by ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg u)
  rw [driftSqOscillation_le_iff]
  intro k hk
  have hk_b := Finset.mem_Icc.mp hk
  have hsq_diff : γ k ^ 2 - γ i ^ 2 =
      C ^ 2 * ((k : ℝ) ^ (-2 * α) - (i : ℝ) ^ (-2 * α)) +
        C ^ 2 * ((k : ℝ) ^ (-2 * α) * ((1 + ε k) ^ 2 - 1) -
          (i : ℝ) ^ (-2 * α) * ((1 + ε i) ^ 2 - 1)) := by
    rw [hγ k (by omega), hγ i (by omega), mul_pow, mul_pow, mul_pow, mul_pow,
      hsq_rpow k, hsq_rpow i]; ring
  have hk_max : |ε k| ≤ localMaxAbs ε d i := abs_le_localMaxAbs ε (by rw [abs_le]; omega)
  have hi_max : |ε i| ≤ localMaxAbs ε d i := abs_le_localMaxAbs ε (by simp)
  have hhalf_k : (i : ℝ) / 2 ≤ (k : ℝ) := by
    have : (i : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : i ≤ 2 * k)
    linarith
  have hkr_le : (k : ℝ) ^ (-2 * α) ≤ 2 ^ (2 * α) * (i : ℝ) ^ (-2 * α) := by
    simpa only [neg_mul] using rpow_neg_le_of_ge_half (by positivity : 0 ≤ 2 * α) hi_pos hhalf_k
  have hmain : |C ^ 2 * ((k : ℝ) ^ (-2 * α) - (i : ℝ) ^ (-2 * α))| ≤
      C ^ 2 * (2 * α * 2 ^ (2 * α + 1) * (d : ℝ)) * (i : ℝ) ^ (-(2 * α + 1)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg C), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_rpow_neg_sub_le_of_mem_Icc hα_pos hi_2d hk) (sq_nonneg C)
  have hrem : |C ^ 2 * ((k : ℝ) ^ (-2 * α) * ((1 + ε k) ^ 2 - 1) -
        (i : ℝ) ^ (-2 * α) * ((1 + ε i) ^ 2 - 1))| ≤
      3 * C ^ 2 * (2 ^ (2 * α) + 1) * D₀ * (i : ℝ) ^ (-(2 * α + 1)) := by
    have htri : |(k : ℝ) ^ (-2 * α) * ((1 + ε k) ^ 2 - 1) -
          (i : ℝ) ^ (-2 * α) * ((1 + ε i) ^ 2 - 1)| ≤
        3 * (2 ^ (2 * α) + 1) * (i : ℝ) ^ (-2 * α) * localMaxAbs ε d i := by
      calc |(k : ℝ) ^ (-2 * α) * ((1 + ε k) ^ 2 - 1) -
            (i : ℝ) ^ (-2 * α) * ((1 + ε i) ^ 2 - 1)|
          ≤ |(k : ℝ) ^ (-2 * α) * ((1 + ε k) ^ 2 - 1)| +
              |(i : ℝ) ^ (-2 * α) * ((1 + ε i) ^ 2 - 1)| := abs_sub _ _
        _ = (k : ℝ) ^ (-2 * α) * |(1 + ε k) ^ 2 - 1| +
              (i : ℝ) ^ (-2 * α) * |(1 + ε i) ^ 2 - 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
              abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg i) _)]
        _ ≤ (2 ^ (2 * α) * (i : ℝ) ^ (-2 * α)) * (3 * localMaxAbs ε d i) +
              (i : ℝ) ^ (-2 * α) * (3 * localMaxAbs ε d i) :=
            add_le_add
              (mul_le_mul hkr_le ((hquad (hε_half k (by omega))).trans (by linarith))
                (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left ((hquad (hε_half i (by omega))).trans (by linarith))
                (Real.rpow_nonneg (Nat.cast_nonneg i) _))
        _ = 3 * (2 ^ (2 * α) + 1) * (i : ℝ) ^ (-2 * α) * localMaxAbs ε d i := by ring
    have hexp : (i : ℝ) ^ (-2 * α) * ((i : ℝ))⁻¹ = (i : ℝ) ^ (-(2 * α + 1)) := by
      rw [← Real.rpow_neg_one (i : ℝ), ← Real.rpow_add hi_pos]; congr 1; ring
    rw [abs_mul, abs_of_nonneg (sq_nonneg C)]
    exact (mul_le_mul_of_nonneg_left htri (sq_nonneg C)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlmax_O (by positivity))
        (sq_nonneg C)).trans_eq (by rw [← hexp]; ring))
  have := hC; have := hD₀
  rw [hsq_diff]
  exact (abs_add_le _ _).trans ((add_le_add hmain hrem).trans_eq (by ring))

/-- **Verification of the four local-regularity conditions for power-law asymptotically zero
drifts.** If `C > 0`, `1 / 2 < α < 1`, `ε i → 0`, `γ i = C * i ^ (-α) * (1 + ε i)` for `i ≥ 1`,
`localMaxAbs ε d i = O(i⁻¹)`, and `γ` is antitone on `Set.Ici N₀`, then `∑' k, (γ k) ^ 2` is
summable and there exists `N ≥ 1` on `Set.Ici N` where `γ` is positive, antitone, and satisfies
`d * driftSqOscillation γ d i ≤ (1 / 2) * (γ i) ^ 3`. -/
theorem exists_locallyRegular_of_asymptotic_rpow_drift
    {γ ε : ℕ → ℝ} (d : ℕ) {C α : ℝ} (hC : 0 < C) (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hγ : ∀ i ≥ 1, γ i = C * (i : ℝ) ^ (-α) * (1 + ε i))
    (hO : IsBigO atTop (fun i : ℕ ↦ localMaxAbs ε d i) (fun i : ℕ ↦ ((i : ℝ))⁻¹))
    {N₀ : ℕ} (hanti : AntitoneOn γ (Set.Ici N₀)) :
    Summable (fun k : ℕ ↦ (γ k) ^ 2) ∧
      ∃ N ≥ 1, (∀ i ≥ N, 0 < γ i) ∧ AntitoneOn γ (Set.Ici N) ∧
        ∀ i ≥ N, (d : ℝ) * driftSqOscillation γ d i ≤ (1 / 2 : ℝ) * (γ i) ^ 3 := by
  have hα_pos : 0 < α := by linarith
  have hev_eps : ∀ᶠ i : ℕ in atTop, |ε i| ≤ 1 / 2 := by
    filter_upwards [hε0.eventually
      (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
    simpa [Metric.mem_closedBall, dist_zero_right] using hi
  obtain ⟨i₀, hi₀_eps⟩ := eventually_atTop.mp hev_eps
  set M₀ : ℕ := max i₀ 1
  have hε_half (j : ℕ) (hj : M₀ ≤ j) : |ε j| ≤ 1 / 2 := hi₀_eps j (by omega)
  have hsumm : Summable (fun k : ℕ ↦ (γ k) ^ 2) := by
    have hp_summ : Summable (fun k : ℕ ↦ 4 * C ^ 2 * ((k + M₀ : ℕ) : ℝ) ^ (-2 * α)) :=
      ((summable_nat_add_iff M₀).mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left
        (4 * C ^ 2)
    refine (summable_nat_add_iff M₀).mp <|
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hp_summ
    have hk_eps : |ε (k + M₀)| ≤ 1 / 2 := hε_half (k + M₀) (Nat.le_add_left M₀ k)
    have hsq_le : (1 + ε (k + M₀)) ^ 2 ≤ 4 := by rw [abs_le] at hk_eps; nlinarith
    have hsq_rpow : (((k + M₀ : ℕ) : ℝ) ^ (-α)) ^ 2 = ((k + M₀ : ℕ) : ℝ) ^ (-2 * α) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; push_cast; ring
    rw [hγ (k + M₀) (by omega), mul_pow, mul_pow, hsq_rpow]
    exact (mul_le_mul_of_nonneg_left hsq_le
      (mul_nonneg (sq_nonneg C) (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans_eq (by ring)
  obtain ⟨D₀, hD₀_pos, hD₀_ev⟩ := hO.exists_pos
  obtain ⟨i₁, hi₁_O⟩ := eventually_atTop.mp hD₀_ev.bound
  let A : ℝ := C ^ 2 * (2 * α * 2 ^ (2 * α + 1) * (d : ℝ)) +
    3 * C ^ 2 * (2 ^ (2 * α) + 1) * D₀
  have htend_decay : Tendsto (fun i : ℕ ↦ ((d : ℝ) * A) * (i : ℝ) ^ (-(1 - α))) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (sub_pos.mpr hα2)).comp
      tendsto_natCast_atTop_atTop).const_mul ((d : ℝ) * A)
    simpa only [Function.comp_def, mul_zero] using h0
  obtain ⟨i₂, hi₂_dec⟩ := eventually_atTop.mp
    (htend_decay.eventually (ge_mem_nhds (by positivity : 0 < (1 / 16 : ℝ) * C ^ 3)))
  set N : ℕ := max (max (M₀ + d) (2 * d + 2)) (max (max i₁ i₂) N₀)
  refine ⟨hsumm, N, by omega, fun i hi ↦ ?_, hanti.mono (Set.Ici_subset_Ici.mpr (by omega)),
    fun i hi ↦ ?_⟩
  · have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have heps := hε_half i (by omega)
    rw [abs_le] at heps
    rw [hγ i (by omega)]
    exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos hi_pos _)) (by linarith)
  · have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlmax_O : localMaxAbs ε d i ≤ D₀ * ((i : ℝ))⁻¹ := by
      have h1 := hi₁_O i (by omega)
      rwa [Real.norm_of_nonneg (localMaxAbs_nonneg ε d i),
        Real.norm_of_nonneg (inv_nonneg.mpr hi_pos.le)] at h1
    have hosc_le : driftSqOscillation γ d i ≤ A * (i : ℝ) ^ (-(2 * α + 1)) :=
      driftSqOscillation_le_of_asymptotic_rpow hC.le hα_pos hD₀_pos.le (by omega) hγ hε_half
        (by omega) (by omega) hlmax_O
    have hγ_lower : (1 / 2 : ℝ) * C * (i : ℝ) ^ (-α) ≤ γ i := by
      have hi_eps := hε_half i (by omega)
      rw [abs_le] at hi_eps
      rw [hγ i (by omega),
        show (1 / 2 : ℝ) * C * (i : ℝ) ^ (-α) = C * (i : ℝ) ^ (-α) * (1 / 2) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg hC.le (Real.rpow_nonneg hi_pos.le _))
    have hcube : (1 / 8 : ℝ) * C ^ 3 * (i : ℝ) ^ (-3 * α) ≤ (γ i) ^ 3 := by
      have h3r : ((i : ℝ) ^ (-α)) ^ 3 = (i : ℝ) ^ (-3 * α) := by
        rw [← Real.rpow_natCast ((i : ℝ) ^ (-α)) 3, ← Real.rpow_mul hi_pos.le]
        congr 1; push_cast; ring
      have heq : (1 / 8 : ℝ) * C ^ 3 * (i : ℝ) ^ (-3 * α) =
          ((1 / 2 : ℝ) * C * (i : ℝ) ^ (-α)) ^ 3 := by rw [mul_pow, mul_pow, h3r]; ring
      rw [heq]; exact pow_le_pow_left₀ (by positivity) hγ_lower 3
    have hpow_split : (i : ℝ) ^ (-(2 * α + 1)) =
        (i : ℝ) ^ (-(1 - α)) * (i : ℝ) ^ (-3 * α) := by
      rw [← Real.rpow_add hi_pos]; congr 1; ring
    have h1 : (d : ℝ) * driftSqOscillation γ d i ≤
        (((d : ℝ) * A) * (i : ℝ) ^ (-(1 - α))) * (i : ℝ) ^ (-3 * α) :=
      (mul_le_mul_of_nonneg_left hosc_le (Nat.cast_nonneg d)).trans_eq (by rw [hpow_split]; ring)
    have h2 : (((d : ℝ) * A) * (i : ℝ) ^ (-(1 - α))) * (i : ℝ) ^ (-3 * α) ≤
        ((1 / 16 : ℝ) * C ^ 3) * (i : ℝ) ^ (-3 * α) :=
      mul_le_mul_of_nonneg_right (hi₂_dec i (by omega)) (Real.rpow_nonneg hi_pos.le _)
    linarith

/-- **Transience of uniformly bounded chains with power-law asymptotically zero drift.**
If an irreducible Markov kernel `κ` on `ℕ` has uniform jump bound `d`, and for constants `C > 0`
and `1 / 2 < α < 1` and a sequence `ε i → 0` with `localMaxAbs ε d i = O(i⁻¹)` we have
`meanDrift κ i = C * i ^ (-α) * (1 + ε i)` for all `i ≥ 1` with `meanDrift κ` eventually antitone,
then every state `x : ℕ` is transient. -/
theorem isTransient_of_asymptotic_rpow_drift
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {d : ℕ} (hub : IsUniformlyBoundedWith κ d)
    {C α : ℝ} (hC : 0 < C) (hα1 : 1 / 2 < α) (hα2 : α < 1)
    {ε : ℕ → ℝ} (hε0 : Tendsto ε atTop (𝓝 0))
    (hγ : ∀ i ≥ 1, meanDrift κ i = C * (i : ℝ) ^ (-α) * (1 + ε i))
    (hO : IsBigO atTop (fun i : ℕ ↦ localMaxAbs ε d i) (fun i : ℕ ↦ ((i : ℝ))⁻¹))
    {N₀ : ℕ} (hanti : AntitoneOn (meanDrift κ) (Set.Ici N₀)) (x : ℕ) :
    κ.IsTransient x := by
  obtain ⟨hsumm, N, _, hpos, hantiN, hosc⟩ :=
    exists_locallyRegular_of_asymptotic_rpow_drift d hC hα1 hα2 hε0 hγ hO hanti
  exact isTransient_of_locallyRegular_monotone_drift κ hub hpos hantiN hsumm hosc x

/-! ### 3. Benchmark `i^{-α}` chain failing Lamperti's second-moment condition -/

/-- **Benchmark `i^{-α}` Markov chain on `ℕ`:** for `α > 0`, reflects `0 ↦ 1`, transitions from `1`
with weights `17 / 36` to `0`, `1 / 36` to `1`, and `1 / 2` to `2`, and for `i ≥ 2` jumps to
`i - 2`, `i - 1`, `i`, and `i + 1` with probabilities `(1 / 9) i^{-α}`, `(1 / 4) i^{-α}`,
`1 - (31 / 36) i^{-α}`, and `(1 / 2) i^{-α}` (defaulting to `Measure.dirac i` when `α ≤ 0`). -/
noncomputable def tudorExampleChain (α : ℝ) : Kernel ℕ ℕ where
  toFun i :=
    if α ≤ 0 then Measure.dirac i
    else if i = 0 then Measure.dirac 1
    else if i = 1 then
      (17 / 36 : ℝ≥0∞) • Measure.dirac 0 + (1 / 36 : ℝ≥0∞) • Measure.dirac 1 +
        (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    else
      ENNReal.ofReal ((1 / 9 : ℝ) * (i : ℝ) ^ (-α)) • Measure.dirac (i - 2) +
        ENNReal.ofReal ((1 / 4 : ℝ) * (i : ℝ) ^ (-α)) • Measure.dirac (i - 1) +
        ENNReal.ofReal (1 - (31 / 36 : ℝ) * (i : ℝ) ^ (-α)) • Measure.dirac i +
        ENNReal.ofReal ((1 / 2 : ℝ) * (i : ℝ) ^ (-α)) • Measure.dirac (i + 1)
  measurable' := measurable_of_countable _

/-- Definitional evaluation of `tudorExampleChain`. -/
theorem tudorExampleChain_def (α : ℝ) (i : ℕ) :
    tudorExampleChain α i =
      if α ≤ 0 then Measure.dirac i
      else if i = 0 then Measure.dirac 1
      else if i = 1 then
        (17 / 36 : ℝ≥0∞) • Measure.dirac 0 + (1 / 36 : ℝ≥0∞) • Measure.dirac 1 +
          (1 / 2 : ℝ≥0∞) • Measure.dirac 2
      else
        ENNReal.ofReal ((1 / 9 : ℝ) * (i : ℝ) ^ (-α)) • Measure.dirac (i - 2) +
          ENNReal.ofReal ((1 / 4 : ℝ) * (i : ℝ) ^ (-α)) • Measure.dirac (i - 1) +
          ENNReal.ofReal (1 - (31 / 36 : ℝ) * (i : ℝ) ^ (-α)) • Measure.dirac i +
          ENNReal.ofReal ((1 / 2 : ℝ) * (i : ℝ) ^ (-α)) • Measure.dirac (i + 1) := by rfl

private lemma rpow_neg_le_one_of_pos {α : ℝ} (hα : 0 < α) {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) ^ (-α) ≤ 1 := by
  have hi_ge : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  rw [Real.rpow_neg (lt_of_lt_of_le zero_lt_one hi_ge).le]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hi_ge hα.le)

/-- `tudorExampleChain α` is a Markov kernel for every `α : ℝ`. -/
instance instIsMarkovKernelTudorExampleChain (α : ℝ) :
    IsMarkovKernel (tudorExampleChain α) := by
  refine ⟨fun i ↦ ⟨?_⟩⟩
  rw [tudorExampleChain_def]
  split_ifs with hα hi0 hi1
  · simp
  · simp
  · simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [ennreal_seventeen_div_thirtysix, ennreal_one_div_thirtysix, ennreal_one_div_two,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · have hr_nn : 0 ≤ (i : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg i) _
    have hr_le : (i : ℝ) ^ (-α) ≤ 1 := rpow_neg_le_one_of_pos (not_le.mp hα) (by omega)
    have hstay : 0 ≤ 1 - (31 / 36 : ℝ) * (i : ℝ) ^ (-α) := by linarith
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hstay,
      ← ENNReal.ofReal_add (by linarith) (by positivity),
      show (1 / 9 : ℝ) * (i : ℝ) ^ (-α) + (1 / 4 : ℝ) * (i : ℝ) ^ (-α) +
        (1 - (31 / 36 : ℝ) * (i : ℝ) ^ (-α)) + (1 / 2 : ℝ) * (i : ℝ) ^ (-α) = 1 by ring,
      ENNReal.ofReal_one]

/-- For every `α > 0`, `tudorExampleChain α` is irreducible on `ℕ`. -/
theorem isIrreducible_tudorExampleChain {α : ℝ} (hα : 0 < α) :
    (tudorExampleChain α).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hnle : ¬ α ≤ 0 := not_le_of_gt hα
  have hup (n : ℕ) : (tudorExampleChain α).Reaches n (n + 1) := Kernel.reaches_of_pos <| by
    rw [tudorExampleChain_def, ite_eq_right hnle]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [ite_eq_right hn0]
      by_cases hn1 : n = 1
      · subst hn1; rw [ite_eq_left rfl, add_apply]; exact lt_of_lt_of_le (by simp) le_add_self
      · rw [ite_eq_right hn1, add_apply]
        refine lt_of_lt_of_le ?_ le_add_self
        simpa only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
          mul_one] using ENNReal.ofReal_pos.mpr (mul_pos (by norm_num)
            (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) _))
  have hdown (n : ℕ) : (tudorExampleChain α).Reaches (n + 1) n := Kernel.reaches_of_pos <| by
    rw [tudorExampleChain_def, ite_eq_right hnle, ite_eq_right (Nat.succ_ne_zero n)]
    cases n with
    | zero =>
      rw [ite_eq_left rfl, add_apply, add_apply]
      exact lt_of_lt_of_le (by simp) (le_self_add.trans le_self_add)
    | succ m =>
      rw [ite_eq_right (by omega : m + 1 + 1 ≠ 1), add_apply, add_apply, add_apply,
        show m + 1 + 1 - 1 = m + 1 by omega]
      refine lt_of_lt_of_le ?_ (le_add_self.trans (le_self_add.trans le_self_add))
      simpa only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
        mul_one] using ENNReal.ofReal_pos.mpr (mul_pos (by norm_num)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < m + 2)) _))
  intro a b
  rcases le_total a b with hab | hba
  · induction b, hab using Nat.le_induction with
    | base => exact Kernel.Reaches.refl a
    | succ k _ ih => exact ih.trans (hup k)
  · induction a, hba using Nat.le_induction with
    | base => exact Kernel.Reaches.refl b
    | succ k _ ih => exact (hdown k).trans ih

/-- `tudorExampleChain α` has uniform jump bound `2` for every `α : ℝ`. -/
theorem isUniformlyBoundedWith_tudorExampleChain (α : ℝ) :
    IsUniformlyBoundedWith (tudorExampleChain α) 2 := by
  rw [isUniformlyBoundedWith_def]
  intro i j hij
  rw [lt_abs] at hij
  rw [tudorExampleChain_def]
  split_ifs with hα hi0 hi1 <;> simp [Pi.single_apply] <;> omega

private lemma tsum_tudorExampleChain_ge_two_mul {α : ℝ} (hα : 0 < α) {i : ℕ} (hi : 2 ≤ i)
    (g : ℕ → ℝ) :
    (∑' j : ℕ, ((tudorExampleChain α) i).real {j} * g j) =
      ((1 / 9 : ℝ) * (i : ℝ) ^ (-α)) * g (i - 2) +
        ((1 / 4 : ℝ) * (i : ℝ) ^ (-α)) * g (i - 1) +
        (1 - (31 / 36 : ℝ) * (i : ℝ) ^ (-α)) * g i +
        ((1 / 2 : ℝ) * (i : ℝ) ^ (-α)) * g (i + 1) := by
  have hr_nn : 0 ≤ (i : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg i) _
  have hr_le : (i : ℝ) ^ (-α) ≤ 1 := rpow_neg_le_one_of_pos hα (by omega)
  rw [tudorExampleChain_def, ite_eq_right (not_le_of_gt hα),
    ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 1),
    tsum_four_ofReal_dirac (by positivity) (by positivity) (by linarith) (by positivity)
      (i - 2) (i - 1) i (i + 1) g]

/-- For `α > 0` and every `i ≥ 1`, `meanDrift (tudorExampleChain α) i = (1 / 36) * i ^ (-α)`. -/
theorem meanDrift_tudorExampleChain {α : ℝ} (hα : 0 < α) {i : ℕ} (hi : 1 ≤ i) :
    meanDrift (tudorExampleChain α) i = (1 / 36 : ℝ) * (i : ℝ) ^ (-α) := by
  rw [meanDrift_def]
  by_cases hi1 : i = 1
  · subst hi1
    rw [tudorExampleChain_def, ite_eq_right (not_le_of_gt hα), ite_eq_right one_ne_zero,
      ite_eq_left rfl, ennreal_seventeen_div_thirtysix, ennreal_one_div_thirtysix,
      ennreal_one_div_two, tsum_three_ofReal_dirac (by norm_num) (by norm_num) (by norm_num) 0 1 2
        (fun j ↦ (j : ℝ) - (1 : ℕ))]
    norm_num
  · have hi2 : 2 ≤ i := by omega
    rw [tsum_tudorExampleChain_ge_two_mul hα hi2 (fun j ↦ (j : ℝ) - (i : ℝ))]
    simp only [Nat.cast_sub hi2, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring

/-- **Transience of `tudorExampleChain α` for `1 / 2 < α < 1`.** -/
theorem isTransient_tudorExampleChain {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) (x : ℕ) :
    (tudorExampleChain α).IsTransient x := by
  have hα : 0 < α := by linarith
  have := isIrreducible_tudorExampleChain hα
  have hO : IsBigO atTop (fun i : ℕ ↦ localMaxAbs (fun _ : ℕ ↦ (0 : ℝ)) 2 i)
      (fun i : ℕ ↦ ((i : ℝ))⁻¹) :=
    (isBigO_zero _ _).congr' (Eventually.of_forall fun i ↦
      (le_antisymm (localMaxAbs_le_iff.mpr fun _ _ ↦ by simp) (localMaxAbs_nonneg _ 2 i)).symm)
      EventuallyEq.rfl
  have hanti : AntitoneOn (meanDrift (tudorExampleChain α)) (Set.Ici 1) := by
    intro a ha b hb hab
    rw [meanDrift_tudorExampleChain hα ha, meanDrift_tudorExampleChain hα hb]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ha)
    rw [Real.rpow_neg ha_pos.le, Real.rpow_neg (lt_of_lt_of_le ha_pos (Nat.cast_le.mpr hab)).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos α)
      (Real.rpow_le_rpow ha_pos.le (Nat.cast_le.mpr hab) hα.le)
  exact isTransient_of_asymptotic_rpow_drift (tudorExampleChain α)
    (isUniformlyBoundedWith_tudorExampleChain α) (C := 1 / 36) (by norm_num) hα1 hα2
    tendsto_const_nhds
    (fun i hi ↦ by rw [meanDrift_tudorExampleChain hα hi]; ring) hO hanti x

/-- For `α > 0` and every `i ≥ 2`,
`secondMomentDrift (tudorExampleChain α) i = (43 / 36) * i ^ (-α)`. -/
theorem secondMomentDrift_tudorExampleChain {α : ℝ} (hα : 0 < α) {i : ℕ} (hi : 2 ≤ i) :
    secondMomentDrift (tudorExampleChain α) i = (43 / 36 : ℝ) * (i : ℝ) ^ (-α) := by
  rw [secondMomentDrift_def,
    tsum_tudorExampleChain_ge_two_mul hα hi (fun j ↦ ((j : ℝ) - (i : ℝ)) ^ 2)]
  simp only [Nat.cast_sub hi, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  ring

/-- For `α > 0`, the second-moment drifts `secondMomentDrift (tudorExampleChain α) i` converge to
`0` as `i → ∞`. -/
theorem tendsto_secondMomentDrift_tudorExampleChain {α : ℝ} (hα : 0 < α) :
    Tendsto (secondMomentDrift (tudorExampleChain α)) atTop (𝓝 0) := by
  refine (by simpa only [Function.comp_def, mul_zero] using
    ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul (43 / 36 : ℝ) :
    Tendsto (fun i : ℕ ↦ (43 / 36 : ℝ) * (i : ℝ) ^ (-α)) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with i hi
  exact (secondMomentDrift_tudorExampleChain hα hi).symm

/-- **Failure of Lamperti's uniform second-moment lower bound:** for `α > 0`, the second-moment
drifts of `tudorExampleChain α` admit no positive eventual lower bound. -/
theorem not_eventually_pos_lower_bound_secondMomentDrift_tudorExampleChain {α : ℝ} (hα : 0 < α) :
    ¬ ∃ c > 0, ∀ᶠ i in atTop, c ≤ secondMomentDrift (tudorExampleChain α) i := by
  rintro ⟨c, hc, hev⟩
  obtain ⟨i, hge, hlt⟩ :=
    (hev.and ((tendsto_secondMomentDrift_tudorExampleChain hα).eventually (gt_mem_nhds hc))).exists
  linarith

end Papers.arxiv_2510_03937
