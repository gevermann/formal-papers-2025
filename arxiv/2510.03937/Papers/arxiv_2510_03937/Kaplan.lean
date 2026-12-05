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

import PaperLib.Probability.MarkovChain.FosterDrift
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Kaplan's Generating-Function Condition and Non-Ergodicity Criterion (`arXiv:2510.03937`)

Formalization of Kaplan's generating-function difference quotient, downward uniform boundedness
implies Kaplan's lower bound `-k(k + 1) / 2`, and Kaplan's non-ergodicity criterion for
irreducible discrete-time Markov chains on `ℕ` (`ProbabilityTheory.Kernel ℕ ℕ`), from Section 3 of
Dan Andrei Tudor, *"A Transience Criterion For Uniformly Bounded Markov Chains With Asymptotically
Zero Mean Drift"* (`arXiv:2510.03937v1`).

## Main declarations

* `Papers.arxiv_2510_03937.kaplanFun`, `kaplanFun_def`: Kaplan's generating-function difference
  quotient `K_i(z) = (z ^ i - ∑' j, p_{ij} z ^ j) / (1 - z)`.
* `Papers.arxiv_2510_03937.IsKaplanBoundedBelow`, `isKaplanBoundedBelow_def`,
  `isKaplanBoundedBelow_iff`: uniform lower-boundedness of `kaplanFun κ i z` for `i ≥ N`,
  `z ∈ [c, 1)`.
* `Papers.arxiv_2510_03937.IsDownwardUniformlyBoundedWith.neg_le_kaplanFun`,
  `IsDownwardUniformlyBounded.isKaplanBoundedBelow`: downward jump bound `k` implies
  `-k(k + 1) / 2 ≤ kaplanFun κ i z` on `[0, 1)`.
* `Papers.arxiv_2510_03937.not_isPositiveRecurrent_of_isKaplanBoundedBelow`,
  `not_isPositiveRecurrent_of_kaplan`, `not_exists_invariant_probabilityMeasure_of_kaplan`:
  Kaplan's non-ergodicity criterion and stationary-distribution nonexistence corollary.

## Source correspondence

In `mean_drift_conditions.tex` (`arXiv:2510.03937v1`, Section 3):
* Remark and Lemma after `\label{kaplancriterion}`: `kaplanFun`, `IsKaplanBoundedBelow`,
  `IsDownwardUniformlyBoundedWith.neg_le_kaplanFun`,
  `IsDownwardUniformlyBounded.isKaplanBoundedBelow`.
* `\label{kaplancriterion}`: `not_isPositiveRecurrent_of_isKaplanBoundedBelow`,
  `not_isPositiveRecurrent_of_kaplan`, `not_exists_invariant_probabilityMeasure_of_kaplan`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2510_03937

private lemma summable_and_tsum_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable (fun j : ℕ ↦ μ.real {j}) ∧ (∑' j : ℕ, μ.real {j}) = 1 := by
  have h1 : (∑' j : ℕ, μ {j}) = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
  have hs : Summable fun j : ℕ ↦ μ.real {j} := by
    simp_rw [measureReal_def]
    exact ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  refine ⟨hs, ?_⟩
  simp_rw [measureReal_def]
  rw [← ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top μ {j}, h1, ENNReal.toReal_one]

private lemma one_sub_mul_geom_sum (z : ℝ) (m : ℕ) :
    (1 - z) * (∑ r ∈ Finset.range m, z ^ r) = 1 - z ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma one_sub_pow_le_mul_one_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (m : ℕ) :
    1 - z ^ m ≤ (m : ℝ) * (1 - z) := by
  rw [← one_sub_mul_geom_sum z m, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hz1)
  calc (∑ r ∈ Finset.range m, z ^ r)
      ≤ ∑ _r ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ pow_le_one₀ hz0 hz1
    _ = (m : ℝ) := by simp

private lemma sum_Ico_sub_le_half_mul (i k : ℕ) :
    (∑ j ∈ Finset.Ico (i - k) i, ((i - j : ℕ) : ℝ)) ≤ (k * (k + 1) : ℝ) / 2 := by
  have h1 : ∀ n : ℕ, (∑ m ∈ Finset.range n, ((m : ℝ) + 1)) = (n * (n + 1) : ℝ) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hbij : (∑ j ∈ Finset.Ico (i - k) i, ((i - j : ℕ) : ℝ)) =
      ∑ m ∈ Finset.range (i - (i - k)), ((m : ℝ) + 1) := by
    refine Finset.sum_bij (fun j _ ↦ i - 1 - j)
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun m hm ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · rw [Finset.mem_range] at hm
      exact ⟨i - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hj
      have hsub : i - j = i - 1 - j + 1 := by omega
      rw [hsub]; push_cast; ring
  calc (∑ j ∈ Finset.Ico (i - k) i, ((i - j : ℕ) : ℝ))
      = ∑ m ∈ Finset.range (i - (i - k)), ((m : ℝ) + 1) := hbij
    _ ≤ ∑ m ∈ Finset.range k, ((m : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ ↦ by positivity
    _ = (k * (k + 1) : ℝ) / 2 := h1 k

private lemma summable_measureReal_mul_pow (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable fun j : ℕ ↦ μ.real {j} * z ^ j :=
  Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg measureReal_nonneg (pow_nonneg hz0 j))
    (fun _ ↦ mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ hz0 hz1))
    (summable_and_tsum_measureReal_singleton μ).1

private lemma tendsto_sum_finset {α β : Type*} {l : Filter β} (s : Finset α) {f : α → β → ℝ}
    {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun b ↦ ∑ a ∈ s, f a b) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- **Kaplan's generating-function difference quotient**
`K_i(z) = (z ^ i - ∑' j, (κ i).real {j} * z ^ j) / (1 - z)` at state `i : ℕ` and `z : ℝ`. -/
noncomputable def kaplanFun (κ : Kernel ℕ ℕ) (i : ℕ) (z : ℝ) : ℝ :=
  (z ^ i - ∑' j : ℕ, (κ i).real {j} * z ^ j) / (1 - z)

/-- Definitional unfolding of `kaplanFun`. -/
theorem kaplanFun_def (κ : Kernel ℕ ℕ) (i : ℕ) (z : ℝ) :
    kaplanFun κ i z = (z ^ i - ∑' j : ℕ, (κ i).real {j} * z ^ j) / (1 - z) := by rfl

/-- **Kaplan's uniform lower-boundedness condition**: there exist `B ≥ 0`, `N : ℕ`, and
`c ∈ [0, 1)` such that `-B ≤ kaplanFun κ i z` for all `i ≥ N` and all `z ∈ [c, 1)`. -/
def IsKaplanBoundedBelow (κ : Kernel ℕ ℕ) : Prop :=
  ∃ B ≥ 0, ∃ N : ℕ, ∃ c ∈ Set.Ico (0 : ℝ) 1,
    ∀ i ≥ N, ∀ z ∈ Set.Ico c 1, -B ≤ kaplanFun κ i z

/-- Definitional unfolding of `IsKaplanBoundedBelow`. -/
theorem isKaplanBoundedBelow_def (κ : Kernel ℕ ℕ) :
    IsKaplanBoundedBelow κ ↔
      ∃ B ≥ 0, ∃ N : ℕ, ∃ c ∈ Set.Ico (0 : ℝ) 1,
        ∀ i ≥ N, ∀ z ∈ Set.Ico c 1, -B ≤ kaplanFun κ i z := Iff.rfl

@[simp, grind =]
theorem isKaplanBoundedBelow_iff {κ : Kernel ℕ ℕ} :
    IsKaplanBoundedBelow κ ↔
      ∃ B ≥ 0, ∃ N : ℕ, ∃ c ∈ Set.Ico (0 : ℝ) 1,
        ∀ i ≥ N, ∀ z ∈ Set.Ico c 1, -B ≤ kaplanFun κ i z := Iff.rfl

/-- **Uniform lower bound on Kaplan's function under downward bounded jumps.** If `κ` is a Markov
kernel on `ℕ` with downward jump bound `k`, then `-k(k + 1)/2 ≤ kaplanFun κ i z` for every `i : ℕ`
and every `z ∈ [0, 1)`. -/
theorem IsDownwardUniformlyBoundedWith.neg_le_kaplanFun {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    {k : ℕ} (h : IsDownwardUniformlyBoundedWith κ k) (i : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    -((k * (k + 1) : ℝ) / 2) ≤ kaplanFun κ i z := by
  rw [kaplanFun_def, le_div_iff₀ (sub_pos.mpr hz1)]
  obtain ⟨hp, hp1⟩ := summable_and_tsum_measureReal_singleton (κ i)
  have hpow : Summable fun j : ℕ ↦ (κ i).real {j} * z ^ j :=
    summable_measureReal_mul_pow (κ i) hz0 hz1.le
  have hconst : (∑' j : ℕ, (κ i).real {j} * z ^ i) = z ^ i := by
    rw [tsum_mul_right, hp1, one_mul]
  have hdiff : z ^ i - (∑' j : ℕ, (κ i).real {j} * z ^ j) =
      ∑' j : ℕ, (κ i).real {j} * (z ^ i - z ^ j) := by
    symm
    have hcongr : (fun j : ℕ ↦ (κ i).real {j} * (z ^ i - z ^ j)) =
        fun j : ℕ ↦ (κ i).real {j} * z ^ i - (κ i).real {j} * z ^ j := by ext j; ring
    rw [hcongr, (hp.mul_right (z ^ i)).tsum_sub hpow, hconst]
  rw [hdiff]
  let g : ℕ → ℝ := fun j ↦
    if j ∈ Finset.Ico (i - k) i then -((1 - z) * ((i - j : ℕ) : ℝ)) else 0
  have hg_summ : Summable g :=
    summable_of_ne_finset_zero (s := Finset.Ico (i - k) i) fun j hj ↦ ite_eq_right hj
  have hterm (j : ℕ) : g j ≤ (κ i).real {j} * (z ^ i - z ^ j) := by
    by_cases hij : i ≤ j
    · have hj_not : j ∉ Finset.Ico (i - k) i := fun hm ↦ by
        rw [Finset.mem_Ico] at hm; omega
      simp only [g, ite_eq_right hj_not]
      exact mul_nonneg measureReal_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hz0 hz1.le hij))
    · push Not at hij
      by_cases hjk : i - k ≤ j
      · have hj_mem : j ∈ Finset.Ico (i - k) i := Finset.mem_Ico.mpr ⟨hjk, hij⟩
        simp only [g, ite_eq_left hj_mem]
        have hi_eq : i = j + (i - j) := by omega
        have hstep : z ^ j - z ^ i ≤ ((i - j : ℕ) : ℝ) * (1 - z) := by
          calc z ^ j - z ^ i
              = z ^ j * (1 - z ^ (i - j)) := by
                (conv_lhs => rw [hi_eq, _root_.pow_add]); ring
            _ ≤ 1 * (((i - j : ℕ) : ℝ) * (1 - z)) :=
                mul_le_mul (pow_le_one₀ hz0 hz1.le)
                  (one_sub_pow_le_mul_one_sub hz0 hz1.le (i - j))
                  (sub_nonneg.mpr (pow_le_one₀ hz0 hz1.le)) zero_le_one
            _ = ((i - j : ℕ) : ℝ) * (1 - z) := one_mul _
        have hp_le : (κ i).real {j} ≤ 1 := by
          rw [measureReal_def, ← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        have hprod : (κ i).real {j} * (z ^ j - z ^ i) ≤ (1 - z) * ((i - j : ℕ) : ℝ) := by
          calc (κ i).real {j} * (z ^ j - z ^ i)
              ≤ (κ i).real {j} * (((i - j : ℕ) : ℝ) * (1 - z)) :=
                mul_le_mul_of_nonneg_left hstep measureReal_nonneg
            _ ≤ 1 * (((i - j : ℕ) : ℝ) * (1 - z)) :=
                mul_le_mul_of_nonneg_right hp_le
                  (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hz1.le))
            _ = (1 - z) * ((i - j : ℕ) : ℝ) := by ring
        linarith
      · have hj_not : j ∉ Finset.Ico (i - k) i := fun hm ↦ hjk (Finset.mem_Ico.mp hm).1
        have hk_lt : (k : ℤ) < (i : ℤ) - (j : ℤ) := by omega
        simp only [g, ite_eq_right hj_not, measureReal_def,
          isDownwardUniformlyBoundedWith_iff.mp h i j hk_lt, ENNReal.toReal_zero, zero_mul, le_rfl]
  have hsum_g : (∑' j : ℕ, g j) =
      -(1 - z) * ∑ j ∈ Finset.Ico (i - k) i, ((i - j : ℕ) : ℝ) := by
    rw [tsum_eq_sum (s := Finset.Ico (i - k) i) fun j hj ↦ ite_eq_right hj]
    calc (∑ j ∈ Finset.Ico (i - k) i, g j)
        = ∑ j ∈ Finset.Ico (i - k) i, (-(1 - z) * ((i - j : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun j hj ↦ by dsimp only [g]; rw [ite_eq_left hj, neg_mul]
      _ = -(1 - z) * ∑ j ∈ Finset.Ico (i - k) i, ((i - j : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
  have hbound : -((k * (k + 1) : ℝ) / 2) * (1 - z) ≤ ∑' j : ℕ, g j := by
    rw [hsum_g]
    have hsub := mul_le_mul_of_nonneg_left (sum_Ico_sub_le_half_mul i k) (sub_nonneg.mpr hz1.le)
    linarith
  exact hbound.trans (hg_summ.tsum_le_tsum hterm ((hp.mul_right (z ^ i)).sub hpow |>.congr
    fun j ↦ by ring))

/-- Every downward uniformly bounded Markov kernel on `ℕ` satisfies `IsKaplanBoundedBelow`. -/
theorem IsDownwardUniformlyBounded.isKaplanBoundedBelow {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    (h : IsDownwardUniformlyBounded κ) :
    IsKaplanBoundedBelow κ := by
  obtain ⟨k, hk⟩ := isDownwardUniformlyBounded_iff.mp h
  refine ⟨(k * (k + 1) : ℝ) / 2, by positivity, 0, 0, Set.mem_Ico.mpr ⟨le_rfl, zero_lt_one⟩,
    fun i _ z hz ↦ hk.neg_le_kaplanFun i hz.1 hz.2⟩

private lemma pow_sub_pow_div_one_sub_tendsto {zn : ℕ → ℝ} (hzn1 : ∀ n, zn n < 1)
    (htend : Tendsto zn atTop (𝓝 1)) (i j : ℕ) :
    Tendsto (fun n ↦ (zn n ^ i - zn n ^ j) / (1 - zn n)) atTop (𝓝 ((j : ℝ) - (i : ℝ))) := by
  rcases le_total i j with hij | hji
  · have hpoly (n : ℕ) : (zn n ^ i - zn n ^ j) / (1 - zn n) =
        zn n ^ i * ∑ r ∈ Finset.range (j - i), zn n ^ r := by
      rw [div_eq_iff (sub_pos.mpr (hzn1 n)).ne']
      calc zn n ^ i - zn n ^ j
          = zn n ^ i * (1 - zn n ^ (j - i)) := by
              (conv_lhs => rw [(Nat.add_sub_of_le hij).symm, _root_.pow_add]); ring
        _ = zn n ^ i * ((1 - zn n) * ∑ r ∈ Finset.range (j - i), zn n ^ r) := by
              rw [one_sub_mul_geom_sum]
        _ = zn n ^ i * (∑ r ∈ Finset.range (j - i), zn n ^ r) * (1 - zn n) := by ring
    simp_rw [hpoly]
    rw [← show (1 : ℝ) ^ i * (∑ r ∈ Finset.range (j - i), (1 : ℝ) ^ r) = (j : ℝ) - (i : ℝ) by
      simp [Nat.cast_sub hij]]
    exact (htend.pow i).mul (tendsto_sum_finset _ fun r _ ↦ htend.pow r)
  · have hpoly (n : ℕ) : (zn n ^ i - zn n ^ j) / (1 - zn n) =
        -(zn n ^ j * ∑ r ∈ Finset.range (i - j), zn n ^ r) := by
      rw [div_eq_iff (sub_pos.mpr (hzn1 n)).ne']
      calc zn n ^ i - zn n ^ j
          = -(zn n ^ j * (1 - zn n ^ (i - j))) := by
              (conv_lhs => rw [(Nat.add_sub_of_le hji).symm, _root_.pow_add]); ring
        _ = -(zn n ^ j * ((1 - zn n) * ∑ r ∈ Finset.range (i - j), zn n ^ r)) := by
              rw [one_sub_mul_geom_sum]
        _ = -(zn n ^ j * ∑ r ∈ Finset.range (i - j), zn n ^ r) * (1 - zn n) := by ring
    simp_rw [hpoly]
    rw [← show -((1 : ℝ) ^ j * ∑ r ∈ Finset.range (i - j), (1 : ℝ) ^ r) = (j : ℝ) - (i : ℝ) by
      simp [Nat.cast_sub hji]]
    exact ((htend.pow j).mul (tendsto_sum_finset _ fun r _ ↦ htend.pow r)).neg

private lemma abs_pow_sub_pow_div_one_sub_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    |(z ^ i - z ^ j) / (1 - z)| ≤ (j : ℝ) + (i : ℝ) := by
  have hpos : 0 < 1 - z := sub_pos.mpr hz1
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  rcases le_total i j with hij | hji
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hz0 hz1.le hij))]
    calc z ^ i - z ^ j
        = z ^ i * (1 - z ^ (j - i)) := by
            (conv_lhs => rw [(Nat.add_sub_of_le hij).symm, _root_.pow_add]); ring
      _ ≤ 1 * (((j - i : ℕ) : ℝ) * (1 - z)) :=
          mul_le_mul (pow_le_one₀ hz0 hz1.le)
            (one_sub_pow_le_mul_one_sub hz0 hz1.le (j - i))
            (sub_nonneg.mpr (pow_le_one₀ hz0 hz1.le)) zero_le_one
      _ ≤ ((j : ℝ) + (i : ℝ)) * (1 - z) := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ hpos.le
          have : ((j - i : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.sub_le j i)
          linarith [Nat.cast_nonneg (α := ℝ) i]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hz0 hz1.le hji))]
    calc z ^ j - z ^ i
        = z ^ j * (1 - z ^ (i - j)) := by
            (conv_lhs => rw [(Nat.add_sub_of_le hji).symm, _root_.pow_add]); ring
      _ ≤ 1 * (((i - j : ℕ) : ℝ) * (1 - z)) :=
          mul_le_mul (pow_le_one₀ hz0 hz1.le)
            (one_sub_pow_le_mul_one_sub hz0 hz1.le (i - j))
            (sub_nonneg.mpr (pow_le_one₀ hz0 hz1.le)) zero_le_one
      _ ≤ ((j : ℝ) + (i : ℝ)) * (1 - z) := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ hpos.le
          have : ((i - j : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Nat.sub_le i j)
          linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma tendsto_kaplanFun_of_extMeanDrift_lt_top {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    {i : ℕ} (hfin : extMeanDrift κ i < ⊤) {zn : ℕ → ℝ} (hzn0 : ∀ n, 0 ≤ zn n)
    (hzn1 : ∀ n, zn n < 1) (htend : Tendsto zn atTop (𝓝 1)) :
    Tendsto (fun n ↦ kaplanFun κ i (zn n)) atTop (𝓝 (meanDrift κ i)) := by
  obtain ⟨hp, hp1⟩ := summable_and_tsum_measureReal_singleton (κ i)
  have hs : Summable fun j : ℕ ↦ (κ i).real {j} * (j : ℝ) :=
    (extMeanDrift_lt_top_iff κ i).mp hfin
  have hbound_summ : Summable fun j : ℕ ↦ (κ i).real {j} * ((j : ℝ) + (i : ℝ)) :=
    (hs.add (hp.mul_right (i : ℝ))).congr fun j ↦ by ring
  have hkap_eq (n : ℕ) : kaplanFun κ i (zn n) =
      ∑' j : ℕ, (κ i).real {j} * ((zn n ^ i - zn n ^ j) / (1 - zn n)) := by
    rw [kaplanFun_def]
    have hpow := summable_measureReal_mul_pow (κ i) (hzn0 n) (hzn1 n).le
    have hconst : (∑' j : ℕ, (κ i).real {j} * zn n ^ i) = zn n ^ i := by
      rw [tsum_mul_right, hp1, one_mul]
    have hdiff : zn n ^ i - (∑' j : ℕ, (κ i).real {j} * zn n ^ j) =
        ∑' j : ℕ, (κ i).real {j} * (zn n ^ i - zn n ^ j) := by
      symm
      have hcongr : (fun j : ℕ ↦ (κ i).real {j} * (zn n ^ i - zn n ^ j)) =
          fun j : ℕ ↦ (κ i).real {j} * zn n ^ i - (κ i).real {j} * zn n ^ j := by ext j; ring
      rw [hcongr, (hp.mul_right (zn n ^ i)).tsum_sub hpow, hconst]
    rw [hdiff, div_eq_mul_inv, ← tsum_mul_right]
    exact tsum_congr fun j ↦ by ring
  simp_rw [hkap_eq, meanDrift_def]
  refine tendsto_tsum_of_dominated_convergence hbound_summ
    (fun j ↦ (pow_sub_pow_div_one_sub_tendsto hzn1 htend i j).const_mul ((κ i).real {j}))
    (Eventually.of_forall fun n j ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
  exact mul_le_mul_of_nonneg_left
    (abs_pow_sub_pow_div_one_sub_le (hzn0 n) (hzn1 n) i j) measureReal_nonneg

private noncomputable def kaplanTruncDiff (κ : Kernel ℕ ℕ) (M : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  (z ^ max i M - ∑' j : ℕ, (κ i).real {j} * z ^ max j M) / (1 - z)

private lemma kaplanTruncDiff_tsum_eq_zero {κ : Kernel ℕ ℕ} [IsMarkovKernel κ] {π : Measure ℕ}
    [IsProbabilityMeasure π] (hπ_inv : κ.Invariant π) (M : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    Summable (fun i : ℕ ↦ π.real {i} * kaplanTruncDiff κ M z i) ∧
      (∑' i : ℕ, π.real {i} * kaplanTruncDiff κ M z i) = 0 := by
  have hbdd (i : ℕ) : |z ^ max i M| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hz0 _)]; exact pow_le_one₀ hz0 hz1.le
  obtain ⟨hs0, ht0⟩ := κ.tsum_sub_eq_zero_of_invariant hπ_inv hbdd
  have hcongr (i : ℕ) : π.real {i} * kaplanTruncDiff κ M z i =
      ((π {i}).toReal * ((∑' j : ℕ, (κ i {j}).toReal * z ^ max j M) - z ^ max i M)) *
        (-(1 - z)⁻¹) := by
    simp only [kaplanTruncDiff, measureReal_def, div_eq_mul_inv]; ring
  simp_rw [hcongr]
  exact ⟨hs0.mul_right (-(1 - z)⁻¹), by rw [tsum_mul_right, ht0, zero_mul]⟩

private lemma kaplanTruncDiff_eq_kaplanFun_add (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] {M i : ℕ}
    (hi : M ≤ i) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    kaplanTruncDiff κ M z i = kaplanFun κ i z +
      ∑ j ∈ Finset.range M, (κ i).real {j} * ((z ^ j - z ^ M) / (1 - z)) := by
  have hs_pow := summable_measureReal_mul_pow (κ i) hz0 hz1.le
  have hs_fz : Summable fun j : ℕ ↦ (κ i).real {j} * z ^ max j M :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg measureReal_nonneg (pow_nonneg hz0 _))
      (fun _ ↦ mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ hz0 hz1.le))
      (summable_and_tsum_measureReal_singleton (κ i)).1
  have hsub_eq : (∑' j : ℕ, (κ i).real {j} * z ^ j) -
      (∑' j : ℕ, (κ i).real {j} * z ^ max j M) =
      ∑ j ∈ Finset.range M, (κ i).real {j} * (z ^ j - z ^ M) := by
    rw [← hs_pow.tsum_sub hs_fz]
    have hvanish (j : ℕ) (hj : j ∉ Finset.range M) :
        (κ i).real {j} * z ^ j - (κ i).real {j} * z ^ max j M = 0 := by
      simp [max_eq_left (not_lt.mp (Finset.mem_range.not.mp hj))]
    rw [tsum_eq_sum hvanish]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [max_eq_right (Finset.mem_range.mp hj).le]; ring
  simp only [kaplanTruncDiff, kaplanFun_def, max_eq_left hi]
  have hnum : z ^ i - (∑' j : ℕ, (κ i).real {j} * z ^ max j M) =
      (z ^ i - ∑' j : ℕ, (κ i).real {j} * z ^ j) +
        ∑ j ∈ Finset.range M, (κ i).real {j} * (z ^ j - z ^ M) := by linarith [hsub_eq]
  rw [hnum, add_div, Finset.sum_div]
  simp only [mul_div_assoc]

private lemma kaplanTruncDiff_nonneg_of_lt (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] {M i : ℕ}
    (hi : i < M) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ kaplanTruncDiff κ M z i := by
  obtain ⟨hp, hp1⟩ := summable_and_tsum_measureReal_singleton (κ i)
  have hs_fz : Summable fun j : ℕ ↦ (κ i).real {j} * z ^ max j M :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg measureReal_nonneg (pow_nonneg hz0 _))
      (fun _ ↦ mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ hz0 hz1.le)) hp
  have hle_zM : (∑' j : ℕ, (κ i).real {j} * z ^ max j M) ≤ z ^ M := by
    calc (∑' j : ℕ, (κ i).real {j} * z ^ max j M)
        ≤ ∑' j : ℕ, (κ i).real {j} * z ^ M :=
          hs_fz.tsum_le_tsum
            (fun j ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hz0 hz1.le (le_max_right j M)) measureReal_nonneg)
            (hp.mul_right (z ^ M))
      _ = z ^ M := by rw [tsum_mul_right, hp1, one_mul]
  simp only [kaplanTruncDiff, max_eq_right hi.le]
  exact div_nonneg (by linarith) (sub_pos.mpr hz1).le

private lemma kaplanTruncDiff_finset_le {κ : Kernel ℕ ℕ} [IsMarkovKernel κ] {π : Measure ℕ}
    [IsProbabilityMeasure π] (hπ_inv : κ.Invariant π) (M : ℕ) {B z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (hadd : ∀ i, 0 ≤ kaplanTruncDiff κ M z i + B) (S : Finset ℕ) :
    (∑ i ∈ S, π.real {i} * kaplanTruncDiff κ M z i) ≤ B * (1 - ∑ i ∈ S, π.real {i}) := by
  obtain ⟨hπ_summ, hπ_tsum⟩ := summable_and_tsum_measureReal_singleton π
  obtain ⟨hLz_s, hLz_t⟩ := kaplanTruncDiff_tsum_eq_zero hπ_inv M hz0 hz1
  have hLzB_s : Summable fun i : ℕ ↦ π.real {i} * (kaplanTruncDiff κ M z i + B) :=
    (hLz_s.add (hπ_summ.mul_right B)).congr fun i ↦ by ring
  have hLzB_t : (∑' i : ℕ, π.real {i} * (kaplanTruncDiff κ M z i + B)) = B := by
    have heq : (fun i : ℕ ↦ π.real {i} * (kaplanTruncDiff κ M z i + B)) =
        fun i : ℕ ↦ π.real {i} * kaplanTruncDiff κ M z i + π.real {i} * B := by ext i; ring
    rw [heq, hLz_s.tsum_add (hπ_summ.mul_right B), hLz_t, zero_add, tsum_mul_right,
      hπ_tsum, one_mul]
  have hpart : (∑ i ∈ S, π.real {i} * (kaplanTruncDiff κ M z i + B)) ≤ B :=
    (hLzB_s.sum_le_tsum S fun i _ ↦ mul_nonneg measureReal_nonneg (hadd i)).trans_eq hLzB_t
  have hexp : (∑ i ∈ S, π.real {i} * (kaplanTruncDiff κ M z i + B)) =
      (∑ i ∈ S, π.real {i} * kaplanTruncDiff κ M z i) + (∑ i ∈ S, π.real {i}) * B := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Kaplan's non-ergodicity theorem (general Kaplan lower-bound form).** If `κ` is an irreducible
Markov kernel on `ℕ` satisfying `IsKaplanBoundedBelow κ`, with finite extended mean drift at every
state and nonnegative extended mean drift at all sufficiently large states, then no state is
positive recurrent. -/
theorem not_isPositiveRecurrent_of_isKaplanBoundedBelow
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hK : IsKaplanBoundedBelow κ) (hfin : ∀ i : ℕ, extMeanDrift κ i < ⊤)
    {N : ℕ} (hdrift : ∀ i ≥ N, 0 ≤ extMeanDrift κ i) (x : ℕ) :
    ¬ κ.IsPositiveRecurrent x := by
  intro hx
  let π : Measure ℕ := κ.excursionProbMeasure x
  have hπ_prob : IsProbabilityMeasure π := hx.isProbabilityMeasure_excursionProbMeasure
  have hπ_inv : κ.Invariant π := hx.invariant_excursionProbMeasure
  obtain ⟨hπ_summ, hπ_tsum⟩ := summable_and_tsum_measureReal_singleton π
  obtain ⟨B, hB0, N₁, c, ⟨hc0, hc1⟩, hKB⟩ := hK
  set M : ℕ := max (max N N₁) 1
  have hNM : N ≤ M := (le_max_left N N₁).trans (le_max_left _ 1)
  have hN₁M : N₁ ≤ M := (le_max_right N N₁).trans (le_max_left _ 1)
  have hLz_add_nonneg {z : ℝ} (hz : z ∈ Set.Ico c 1) (i : ℕ) :
      0 ≤ kaplanTruncDiff κ M z i + B := by
    have hz0 : 0 ≤ z := hc0.trans hz.1
    by_cases hi : M ≤ i
    · have hcorr : 0 ≤ ∑ j ∈ Finset.range M, (κ i).real {j} * ((z ^ j - z ^ M) / (1 - z)) :=
        Finset.sum_nonneg fun j hj ↦ mul_nonneg measureReal_nonneg <| div_nonneg
          (sub_nonneg.mpr (pow_le_pow_of_le_one hz0 hz.2.le (Finset.mem_range.mp hj).le))
          (sub_pos.mpr hz.2).le
      linarith [kaplanTruncDiff_eq_kaplanFun_add κ hi hz0 hz.2, hKB i (hN₁M.trans hi) z hz]
    · linarith [kaplanTruncDiff_nonneg_of_lt κ (not_le.mp hi) hz0 hz.2, hB0]
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (1 / (1 - c))
  let zn (n : ℕ) : ℝ := 1 - 1 / (((n + K : ℕ) : ℝ) + 1)
  have hzn_mem (n : ℕ) : zn n ∈ Set.Ico c 1 := by
    have hden_pos : 0 < ((n + K : ℕ) : ℝ) + 1 := by positivity
    have hc_pos : 0 < 1 - c := sub_pos.mpr hc1
    have hK_pos : 0 < (K : ℝ) := lt_trans (div_pos zero_lt_one hc_pos) hK_gt
    have hinv_lt : 1 / (((n + K : ℕ) : ℝ) + 1) < 1 - c := by
      calc 1 / (((n + K : ℕ) : ℝ) + 1)
          ≤ 1 / (K : ℝ) := one_div_le_one_div_of_le hK_pos (by
            rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) n])
        _ < 1 - c := (div_lt_iff₀ hc_pos).mp hK_gt |>.trans_eq (mul_comm _ _)
          |> (div_lt_iff₀ hK_pos).mpr
    exact Set.mem_Ico.mpr
      ⟨by dsimp [zn]; linarith, by dsimp [zn]; linarith [one_div_pos.mpr hden_pos]⟩
  have hzn_tendsto : Tendsto zn atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zn, Function.comp_def, sub_zero] using
      (tendsto_const_nhds.sub h0).comp (tendsto_add_atTop_nat K)
  have hno_down {i₀ j₀ : ℕ} (hi₀ : M ≤ i₀) (hj₀ : j₀ < M) : κ i₀ {j₀} = 0 := by
    by_contra hne0
    have hp_pos : 0 < (κ i₀).real {j₀} :=
      ENNReal.toReal_pos hne0 (measure_ne_top (κ i₀) {j₀})
    have hπ_pos : 0 < π.real {i₀} :=
      ENNReal.toReal_pos (hπ_inv.apply_singleton_pos_of_isIrreducible i₀).ne'
        (measure_ne_top π {i₀})
    have hMj₀_pos : 0 < (M : ℝ) - (j₀ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hj₀)
    set δ : ℝ := π.real {i₀} * ((κ i₀).real {j₀} * ((M : ℝ) - (j₀ : ℝ)))
    have hδ_pos : 0 < δ := mul_pos hπ_pos (mul_pos hp_pos hMj₀_pos)
    have hhas : HasSum (fun i : ℕ ↦ π.real {i}) 1 := hπ_tsum ▸ hπ_summ.hasSum
    have h2B1 : 0 < 2 * (B + 1) := by positivity
    have hev1 : ∀ᶠ S : Finset ℕ in atTop, 1 - δ / (2 * (B + 1)) < ∑ i ∈ S, π.real {i} :=
      hhas.eventually (Ioi_mem_nhds (by linarith [div_pos hδ_pos h2B1]))
    have hev2 : ∀ᶠ S : Finset ℕ in atTop, i₀ ∈ S :=
      eventually_atTop.mpr ⟨{i₀}, fun S hS ↦ hS (Finset.mem_singleton_self i₀)⟩
    obtain ⟨S, hS_sum, hi₀S⟩ := (hev1.and hev2).exists
    have hS_le_one : (∑ i ∈ S, π.real {i}) ≤ 1 :=
      (hπ_summ.sum_le_tsum S fun _ _ ↦ measureReal_nonneg).trans_eq hπ_tsum
    have htail_lt : B * (1 - ∑ i ∈ S, π.real {i}) < δ / 2 := by
      calc B * (1 - ∑ i ∈ S, π.real {i})
          ≤ (B + 1) * (1 - ∑ i ∈ S, π.real {i}) := by nlinarith
        _ < (B + 1) * (δ / (2 * (B + 1))) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
        _ = δ / 2 := by field_simp
    let gn (n : ℕ) (i : ℕ) : ℝ :=
      if M ≤ i then
        if i = i₀ then
          π.real {i₀} * (kaplanFun κ i₀ (zn n) +
            (κ i₀).real {j₀} * ((zn n ^ j₀ - zn n ^ M) / (1 - zn n)))
        else π.real {i} * kaplanFun κ i (zn n)
      else 0
    let glim (i : ℕ) : ℝ :=
      if M ≤ i then
        if i = i₀ then
          π.real {i₀} * (meanDrift κ i₀ + (κ i₀).real {j₀} * ((M : ℝ) - (j₀ : ℝ)))
        else π.real {i} * meanDrift κ i
      else 0
    have hgn_le_sum (n : ℕ) : (∑ i ∈ S, gn n i) ≤ B * (1 - ∑ i ∈ S, π.real {i}) := by
      have hz := hzn_mem n
      have hz0 : 0 ≤ zn n := hc0.trans hz.1
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
        (kaplanTruncDiff_finset_le hπ_inv M hz0 hz.2 (hLz_add_nonneg hz) S)
      dsimp only [gn]
      by_cases hi : M ≤ i
      · rw [ite_eq_left hi]
        have hterm_nn (j : ℕ) (hj : j ∈ Finset.range M) :
            0 ≤ (κ i).real {j} * ((zn n ^ j - zn n ^ M) / (1 - zn n)) :=
          mul_nonneg measureReal_nonneg (div_nonneg
            (sub_nonneg.mpr (pow_le_pow_of_le_one hz0 hz.2.le (Finset.mem_range.mp hj).le))
            (sub_pos.mpr hz.2).le)
        by_cases hii₀ : i = i₀
        · subst hii₀
          rw [ite_eq_left rfl, kaplanTruncDiff_eq_kaplanFun_add κ hi hz0 hz.2]
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) measureReal_nonneg
          exact Finset.single_le_sum hterm_nn (Finset.mem_range.mpr hj₀)
        · rw [ite_eq_right hii₀, kaplanTruncDiff_eq_kaplanFun_add κ hi hz0 hz.2]
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (Finset.sum_nonneg hterm_nn)) measureReal_nonneg
      · rw [ite_eq_right hi]
        exact mul_nonneg measureReal_nonneg
          (kaplanTruncDiff_nonneg_of_lt κ (not_le.mp hi) hz0 hz.2)
    have hgn_tendsto (i : ℕ) : Tendsto (fun n ↦ gn n i) atTop (𝓝 (glim i)) := by
      dsimp only [gn, glim]
      by_cases hi : M ≤ i
      · simp only [ite_eq_left hi]
        have hkap_lim := tendsto_kaplanFun_of_extMeanDrift_lt_top (hfin i)
          (fun n ↦ hc0.trans (hzn_mem n).1) (fun n ↦ (hzn_mem n).2) hzn_tendsto
        by_cases hii₀ : i = i₀
        · subst hii₀; simp only [↓reduceIte]
          have hcorr_lim := pow_sub_pow_div_one_sub_tendsto (fun n ↦ (hzn_mem n).2)
            hzn_tendsto j₀ M
          exact (hkap_lim.add (hcorr_lim.const_mul ((κ i).real {j₀}))).const_mul (π.real {i})
        · simp only [ite_eq_right hii₀]; exact hkap_lim.const_mul (π.real {i})
      · simp only [ite_eq_right hi]; exact tendsto_const_nhds
    have hlim_le : (∑ i ∈ S, glim i) ≤ B * (1 - ∑ i ∈ S, π.real {i}) :=
      le_of_tendsto (tendsto_sum_finset S fun i _ ↦ hgn_tendsto i)
        (Eventually.of_forall hgn_le_sum)
    have hdrift_real {i : ℕ} (hi : M ≤ i) : 0 ≤ meanDrift κ i :=
      EReal.coe_nonneg.mp <|
        (hdrift i (hNM.trans hi)).trans_eq (extMeanDrift_eq_coe_meanDrift (hfin i))
    have hglim_nn (i : ℕ) (_ : i ∈ S) : 0 ≤ glim i := by
      dsimp only [glim]; split_ifs with hi hii₀
      · exact mul_nonneg measureReal_nonneg
          (add_nonneg (hdrift_real hi₀) (mul_nonneg hp_pos.le hMj₀_pos.le))
      · exact mul_nonneg measureReal_nonneg (hdrift_real hi)
      · exact le_rfl
    have hδ_le_i₀ : δ ≤ glim i₀ := by
      simp only [glim, ite_eq_left hi₀, ↓reduceIte, δ]
      linarith [mul_nonneg hπ_pos.le (hdrift_real hi₀)]
    have hδ_le_sum : δ ≤ ∑ i ∈ S, glim i :=
      hδ_le_i₀.trans (Finset.single_le_sum hglim_nn hi₀S)
    linarith
  have hclosed : κ.IsClosedSet {i : ℕ | M ≤ i} := by
    rw [Kernel.isClosedSet_def]
    intro i hi
    refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun j hj ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hj
    exact hno_down hi (not_le.mp hj)
  have h0_mem : 0 ∈ {i : ℕ | M ≤ i} :=
    hclosed.mem_of_reaches MeasurableSet.of_discrete (by simp : M ∈ {i : ℕ | M ≤ i})
      (Kernel.isIrreducible_count_iff_forall_reaches.mp ‹_› M 0)
  rw [Set.mem_ofPred_eq] at h0_mem; omega

/-- **Kaplan's criterion for non-ergodicity.** If an irreducible Markov kernel `κ` on `ℕ` is
downward uniformly bounded, has finite extended mean drift at every state, and has nonnegative
extended mean drift at all sufficiently large states, then no state is positive recurrent. -/
theorem not_isPositiveRecurrent_of_kaplan
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hdown : IsDownwardUniformlyBounded κ) (hfin : ∀ i : ℕ, extMeanDrift κ i < ⊤)
    {N : ℕ} (hdrift : ∀ i ≥ N, 0 ≤ extMeanDrift κ i) (x : ℕ) :
    ¬ κ.IsPositiveRecurrent x :=
  not_isPositiveRecurrent_of_isKaplanBoundedBelow κ hdown.isKaplanBoundedBelow hfin hdrift x

/-- **Stationary-distribution form of Kaplan's criterion.** Under the hypotheses of
`not_isPositiveRecurrent_of_kaplan`, `κ` admits no invariant probability measure on `ℕ`. -/
theorem not_exists_invariant_probabilityMeasure_of_kaplan
    (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hdown : IsDownwardUniformlyBounded κ) (hfin : ∀ i : ℕ, extMeanDrift κ i < ⊤)
    {N : ℕ} (hdrift : ∀ i ≥ N, 0 ≤ extMeanDrift κ i) :
    ¬ ∃ π : Measure ℕ, IsProbabilityMeasure π ∧ κ.Invariant π := by
  rintro ⟨π, hprob, hinv⟩
  have := hprob
  exact not_isPositiveRecurrent_of_kaplan κ hdown hfin hdrift 0
    (hinv.isPositiveRecurrent_of_isIrreducible 0)

end Papers.arxiv_2510_03937
