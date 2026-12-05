module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chijul B. Tripathy, "The Strong Birthday
   Problem Revisited", arXiv:2510.26056, https://arxiv.org/abs/2510.26056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.Birthday.Approx
public import Papers.arxiv_2510_26056.CombinatorialFormula
public import Papers.arxiv_2510_26056.StirlingRecurrence

import PaperLib.Probability.Combinatorics.Birthday.Basic

/-!
# Asymptotic Scaling and Exact Numerical Verification for the Strong Birthday Problem

Formalization of Section 3 (`\label{sec:impl}`, Table `\label{tab:strongBirthday}`, and line 518
asymptotic scaling) of Chijul B. Tripathy, *The Strong Birthday Problem Revisited*
(`StrongBirthday.tex`).

From the double-counting identities in `CombinatorialFormula`, we derive the first two factorial
moments of `singletonDays` and apply Cauchy--Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`) to obtain
the Paley--Zygmund lower bound `one_sub_sbpProb_ge_paleyZygmund` on `1 - sbpProb m n`. Combining
this with the small-population upper bound `sbpProb_le_pred_div` and the union bound
`one_sub_sbpProb_le`, we prove `n_min(m, γ) / (m * log m) → 1` (`tendsto_sbpMinPop_div_mul_log`)
for `0 < γ < 1` and contrast it with the classical `Θ(√m)` birthday collision threshold
(`eventually_sqrt_lt_sbpMinPop`, `tendsto_sqrt_div_sbpMinPop`,
`eventually_classical_birthday_lt_sbpMinPop`). We also define computable evaluators `descFold`,
`sbpCombFast`, and `sbpStirlingDPCount`, prove their equivalence to `exactSingletonsFormula`,
`sbpProb`, and `sbpProbStirlingDP`, and verify by kernel `decide` the `m = 10` rows of Table
`\label{tab:strongBirthday}`, small-`m` thresholds (`m = 1, 2, 3, 4`), and exact cross-method
consistency at `(3, 4)` and `(10, 41)`.

## Main declarations

- `Papers.arxiv_2510_26056.sum_card_singletonDays_eq`,
  `Papers.arxiv_2510_26056.sum_card_singletonDays_choose_two_eq`,
  `Papers.arxiv_2510_26056.sum_card_singletonDays_mul_pred_eq`,
  `Papers.arxiv_2510_26056.one_sub_sbpProb_ge_paleyZygmund`:
  singleton-day moments and Paley--Zygmund bound.
- `Papers.arxiv_2510_26056.sbpProb_le_pred_div`:
  small-`n` upper bound `sbpProb m n ≤ (n - 1) / m`.
- `Papers.arxiv_2510_26056.tendsto_sbpMinPop_div_mul_log`,
  `Papers.arxiv_2510_26056.tendsto_sqrt_div_sbpMinPop`,
  `Papers.arxiv_2510_26056.eventually_sqrt_lt_sbpMinPop`,
  `Papers.arxiv_2510_26056.eventually_classical_birthday_lt_sbpMinPop`:
  `n_min(m, γ) ~ m * log m` scaling and classical `√m` contrast.
- `Papers.arxiv_2510_26056.descFold`, `Papers.arxiv_2510_26056.descFold_eq_descFactorial`,
  `Papers.arxiv_2510_26056.descFold_eq_choose_mul_factorial`,
  `Papers.arxiv_2510_26056.sbpCombFast`,
  `Papers.arxiv_2510_26056.sbpCombFast_eq_exactSingletonsFormula`,
  `Papers.arxiv_2510_26056.sbpProb_eq_sbpCombFast_div`,
  `Papers.arxiv_2510_26056.sbpStirlingDPCount`,
  `Papers.arxiv_2510_26056.sbpProbStirlingDP_eq_count_div`,
  `Papers.arxiv_2510_26056.sbpCombFast_eq_sbpStirlingDPCount`:
  fast computable evaluators and equivalences.
- `Papers.arxiv_2510_26056.sbpProb_ten_fortyOne_ge_half`,
  `Papers.arxiv_2510_26056.sbpMinPop_ten_half_eq`,
  `Papers.arxiv_2510_26056.sbpProb_ten_oneOneTwo_ge`,
  `Papers.arxiv_2510_26056.sbpMinPop_ten_nineNineNine_eq`,
  `Papers.arxiv_2510_26056.sbpMinPop_one_eq_two`,
  `Papers.arxiv_2510_26056.sbpMinPop_two_nineNineNine_eq`,
  `Papers.arxiv_2510_26056.sbpMinPop_three_half_eq`,
  `Papers.arxiv_2510_26056.sbpMinPop_three_nineNineNine_eq`,
  `Papers.arxiv_2510_26056.sbpMinPop_four_half_eq`,
  `Papers.arxiv_2510_26056.sbpProb_three_four_cross_method`,
  `Papers.arxiv_2510_26056.sbpProb_ten_fortyOne_cross_method`:
  Table `\label{tab:strongBirthday}` (`m = 10` and small `m`) and cross-method consistency
  witnesses.

## Source correspondence

- `StrongBirthday.tex` (`\label{sec:impl}`, lines 441--542):
  - Tests 1 & 4 and Table `\label{tab:strongBirthday}` (lines 469--473, 515--542):
    `Papers.arxiv_2510_26056.sbpCombFast`,
    `Papers.arxiv_2510_26056.sbpProb_ten_fortyOne_ge_half`,
    `Papers.arxiv_2510_26056.sbpMinPop_ten_half_eq`,
    `Papers.arxiv_2510_26056.sbpProb_ten_oneOneTwo_ge`,
    `Papers.arxiv_2510_26056.sbpMinPop_ten_nineNineNine_eq`,
    `Papers.arxiv_2510_26056.sbpMinPop_one_eq_two`,
    `Papers.arxiv_2510_26056.sbpMinPop_two_nineNineNine_eq`,
    `Papers.arxiv_2510_26056.sbpMinPop_three_half_eq`,
    `Papers.arxiv_2510_26056.sbpMinPop_three_nineNineNine_eq`,
    `Papers.arxiv_2510_26056.sbpMinPop_four_half_eq`.
  - Cross-method consistency (lines 442, 509, 515--516):
    `Papers.arxiv_2510_26056.sbpCombFast_eq_exactSingletonsFormula`,
    `Papers.arxiv_2510_26056.sbpCombFast_eq_sbpStirlingDPCount`,
    `Papers.arxiv_2510_26056.sbpProb_three_four_cross_method`,
    `Papers.arxiv_2510_26056.sbpProb_ten_fortyOne_cross_method`.
  - Asymptotic threshold scaling `n_min(m, γ) ~ m log m` vs classical `√m` (line 518):
    `Papers.arxiv_2510_26056.sum_card_singletonDays_eq`,
    `Papers.arxiv_2510_26056.sum_card_singletonDays_mul_pred_eq`,
    `Papers.arxiv_2510_26056.one_sub_sbpProb_ge_paleyZygmund`,
    `Papers.arxiv_2510_26056.sbpProb_le_pred_div`,
    `Papers.arxiv_2510_26056.tendsto_sbpMinPop_div_mul_log`,
    `Papers.arxiv_2510_26056.eventually_sqrt_lt_sbpMinPop`,
    `Papers.arxiv_2510_26056.eventually_classical_birthday_lt_sbpMinPop`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Finset

namespace Papers.arxiv_2510_26056

/-! ### Exact Singleton-Day Moments and Paley--Zygmund Lower Bound -/

section MomentsAndPaleyZygmund

/-- Exact first moment sum of singleton-day counts across all `m ^ n` birthday assignments. -/
theorem sum_card_singletonDays_eq (m n : ℕ) :
    ∑ f : Fin n → Fin m, #(singletonDays f) = m * n * (m - 1) ^ (n - 1) := by
  have h := sum_card_filter_subset_singletons_eq m n 1
  simpa [atLeastSingletonsCount_def] using (h.1.symm.trans h.2).symm

/-- Exact second binomial moment sum of singleton-day counts across all `m ^ n` assignments. -/
theorem sum_card_singletonDays_choose_two_eq (m n : ℕ) :
    ∑ f : Fin n → Fin m, (#(singletonDays f)).choose 2 =
      m.choose 2 * n.choose 2 * 2 * (m - 2) ^ (n - 2) := by
  have h := sum_card_filter_subset_singletons_eq m n 2
  simpa [atLeastSingletonsCount_def] using (h.1.symm.trans h.2).symm

/-- Exact second falling factorial moment sum `∑ f, #(singletonDays f) * (#(singletonDays f) - 1)`.
-/
theorem sum_card_singletonDays_mul_pred_eq (m n : ℕ) :
    ∑ f : Fin n → Fin m, #(singletonDays f) * (#(singletonDays f) - 1) =
      m * (m - 1) * n * (n - 1) * (m - 2) ^ (n - 2) := by
  have htwo : ∀ k : ℕ, k * (k - 1) = 2 * k.choose 2 := fun k ↦ by
    have hdf := Nat.descFactorial_eq_factorial_mul_choose k 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at hdf
    linarith
  calc
    ∑ f : Fin n → Fin m, #(singletonDays f) * (#(singletonDays f) - 1)
        = 2 * ∑ f : Fin n → Fin m, (#(singletonDays f)).choose 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ htwo #(singletonDays f)
    _ = (2 * m.choose 2) * (2 * n.choose 2) * (m - 2) ^ (n - 2) := by
          rw [sum_card_singletonDays_choose_two_eq]; ring
    _ = m * (m - 1) * n * (n - 1) * (m - 2) ^ (n - 2) := by
          rw [← htwo m, ← htwo n]; ring

private lemma one_sub_two_div_pow_le {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (1 - 2 / (m : ℝ)) ^ k ≤ (1 - 1 / (m : ℝ)) ^ (2 * k) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnonneg : 0 ≤ 1 - 2 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hmR
  have hbase : 1 - 2 / (m : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ 2 := by
    have hsq : (1 - 1 / (m : ℝ)) ^ 2 = 1 - 2 / (m : ℝ) + (1 / (m : ℝ)) ^ 2 := by ring
    linarith [sq_nonneg (1 / (m : ℝ))]
  calc
    (1 - 2 / (m : ℝ)) ^ k ≤ ((1 - 1 / (m : ℝ)) ^ 2) ^ k := pow_le_pow_left₀ hnonneg hbase k
    _ = (1 - 1 / (m : ℝ)) ^ (2 * k) := by rw [← pow_mul]

/-- Paley--Zygmund lower bound on the failure probability `1 - sbpProb m n` for `2 ≤ m` and
`2 ≤ n`, derived via Cauchy--Schwarz on `{f | 1 ≤ #(singletonDays f)}`. -/
theorem one_sub_sbpProb_ge_paleyZygmund {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let μ₁ : ℝ := (n : ℝ) * (1 - 1 / (m : ℝ)) ^ (n - 1)
    let μ₂ : ℝ := (1 - 1 / (m : ℝ)) * (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (m : ℝ)) ^ (n - 2)
    μ₁ ^ 2 / (μ₁ + μ₂) ≤ 1 - sbpProb m n ∧ μ₂ ≤ μ₁ ^ 2 / (1 - 1 / (m : ℝ)) ^ 2 := by
  intro μ₁ μ₂
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
  have hmpow_pos : (0 : ℝ) < (m : ℝ) ^ n := pow_pos hmpos n
  have h1m_pos : 0 < 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2R
    linarith
  have h1m_le : 1 - 1 / (m : ℝ) ≤ 1 := by linarith [div_pos one_pos hmpos]
  have h2m_nonneg : 0 ≤ 1 - 2 / (m : ℝ) := by
    have : 2 / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr hm2R
    linarith
  have hμ₁_pos : 0 < μ₁ := mul_pos (by linarith) (pow_pos h1m_pos (n - 1))
  have hμ₂_nonneg : 0 ≤ μ₂ := by
    have : 0 ≤ (n : ℝ) - 1 := by linarith
    dsimp [μ₂]; positivity
  let A : Finset (Fin n → Fin m) :=
    Finset.univ.filter fun f : Fin n → Fin m ↦ 1 ≤ #(singletonDays f)
  let X : (Fin n → Fin m) → ℝ := fun f ↦ (#(singletonDays f) : ℝ)
  have hcompl_card : #{f : Fin n → Fin m | #(singletonDays f) = 0} + #A = m ^ n := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Fin m))) (p := fun f ↦ #(singletonDays f) = 0)
    have hcongr : (Finset.univ.filter fun f : Fin n → Fin m ↦ ¬ #(singletonDays f) = 0) = A :=
      Finset.filter_congr fun _ _ ↦ by omega
    rwa [hcongr, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hpart
  have hfail_eq : 1 - sbpProb m n = (#A : ℝ) / (m : ℝ) ^ n := by
    rw [sbpProb_eq_sbpExactSingletonProb_zero, sbpExactSingletonProb_eq_card_div hm1 n 0]
    have hcast : (#{f : Fin n → Fin m | #(singletonDays f) = 0} : ℝ) + (#A : ℝ) = (m : ℝ) ^ n := by
      exact_mod_cast hcompl_card
    rw [one_sub_div hmpow_pos.ne', show (m : ℝ) ^ n -
      (#{f : Fin n → Fin m | #(singletonDays f) = 0} : ℝ) = (#A : ℝ) by linarith]
  have hsub_m1 : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
    rw [Nat.cast_sub hm1, Nat.cast_one]; field_simp [hm0]
  have hsub_m2 : ((m - 2 : ℕ) : ℝ) / (m : ℝ) = 1 - 2 / (m : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_ofNat]; field_simp [hm0]
  have hsum_filter :
      ∀ g : (Fin n → Fin m) → ℝ, (∀ f, #(singletonDays f) = 0 → g f = 0) →
        ∑ f ∈ A, g f = ∑ f : Fin n → Fin m, g f := by
    intro g hg
    refine Finset.sum_subset (Finset.subset_univ A) fun f _ hfA ↦ hg f ?_
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hfA; omega
  have hsum_univ_X : ∑ f : Fin n → Fin m, X f = (m : ℝ) ^ n * μ₁ := by
    have hcast : ∑ f : Fin n → Fin m, X f = ((m * n * (m - 1) ^ (n - 1) : ℕ) : ℝ) := by
      simpa [X, Nat.cast_sum] using congrArg ((↑) : ℕ → ℝ) (sum_card_singletonDays_eq m n)
    have hpow : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn1]
    rw [hcast]; push_cast; dsimp [μ₁]; rw [hpow, ← hsub_m1, div_pow]; field_simp [hm0]
  have hsum_Xsq : ∑ f ∈ A, X f ^ 2 = (m : ℝ) ^ n * (μ₁ + μ₂) := by
    have hsq_nat : ∀ k : ℕ, k ^ 2 = k + k * (k - 1) := fun k ↦ by
      cases k with | zero => rfl | succ k => simp; ring
    have hsum_nat :
        ∑ f : Fin n → Fin m, #(singletonDays f) ^ 2 =
          ∑ f : Fin n → Fin m, #(singletonDays f) +
            ∑ f : Fin n → Fin m, #(singletonDays f) * (#(singletonDays f) - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ hsq_nat #(singletonDays f)
    have h1 :
        ∑ f : Fin n → Fin m, X f ^ 2 =
          (∑ f : Fin n → Fin m, X f) +
            ((m * (m - 1) * n * (n - 1) * (m - 2) ^ (n - 2) : ℕ) : ℝ) := by
      have hcast : ((∑ f : Fin n → Fin m, #(singletonDays f) ^ 2 : ℕ) : ℝ) =
          ((∑ f : Fin n → Fin m, #(singletonDays f) : ℕ) : ℝ) +
            ((∑ f : Fin n → Fin m, #(singletonDays f) * (#(singletonDays f) - 1) : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      rw [sum_card_singletonDays_mul_pred_eq m n] at hcast
      simpa [X, Nat.cast_sum, Nat.cast_pow] using hcast
    have hpow2 : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) * (m : ℝ) ^ (n - 2) := by
      calc (m : ℝ) ^ n = (m : ℝ) ^ ((n - 2) + 2) := by rw [Nat.sub_add_cancel hn]
      _ = (m : ℝ) * (m : ℝ) * (m : ℝ) ^ (n - 2) := by rw [pow_add]; ring
    have hterm2 :
        ((m * (m - 1) * n * (n - 1) * (m - 2) ^ (n - 2) : ℕ) : ℝ) = (m : ℝ) ^ n * μ₂ := by
      push_cast; rw [Nat.cast_sub hn1, Nat.cast_one, hpow2]; dsimp [μ₂]
      rw [← hsub_m1, ← hsub_m2, div_pow]; field_simp [hm0]
    rw [hsum_filter (fun f ↦ X f ^ 2) fun f hf ↦ by simp [X, hf], h1, hsum_univ_X, hterm2]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ)) X
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
  rw [(hsum_filter X fun f hf ↦ by simp [X, hf]).trans hsum_univ_X, hsum_Xsq,
    show (#A : ℝ) = (m : ℝ) ^ n * (1 - sbpProb m n) by rw [hfail_eq]; field_simp [hmpow_pos.ne']]
    at hcs
  have hsq_le : μ₁ ^ 2 ≤ (1 - sbpProb m n) * (μ₁ + μ₂) := by
    have : 0 < ((m : ℝ) ^ n) ^ 2 := pow_pos hmpow_pos 2
    nlinarith
  refine ⟨(div_le_iff₀ (add_pos_of_pos_of_nonneg hμ₁_pos hμ₂_nonneg)).mpr hsq_le, ?_⟩
  have hpow_le := one_sub_two_div_pow_le hm (n - 2)
  have hμ₂_le : μ₂ ≤ (n : ℝ) ^ 2 * (1 - 1 / (m : ℝ)) ^ (2 * (n - 2)) := by
    dsimp [μ₂]
    calc (1 - 1 / (m : ℝ)) * (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (m : ℝ)) ^ (n - 2)
        ≤ 1 * (n : ℝ) * (n : ℝ) * (1 - 1 / (m : ℝ)) ^ (2 * (n - 2)) := by gcongr <;> linarith
    _ = (n : ℝ) ^ 2 * (1 - 1 / (m : ℝ)) ^ (2 * (n - 2)) := by ring
  have hdiv_eq :
      μ₁ ^ 2 / (1 - 1 / (m : ℝ)) ^ 2 = (n : ℝ) ^ 2 * (1 - 1 / (m : ℝ)) ^ (2 * (n - 2)) := by
    dsimp [μ₁]
    rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2, show 2 * (n - 1) = 2 * (n - 2) + 2 by omega,
      pow_add, ← mul_assoc]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 h1m_pos.ne')
  exact hμ₂_le.trans_eq hdiv_eq.symm

end MomentsAndPaleyZygmund

/-! ### Small-Population Upper Bound -/

section SmallPopulationUpperBound

/-- For `1 ≤ m` and `1 ≤ n`, embedding `strongBirthdayEvent` into `personMatchEvent (Fin m) 0`
gives `sbpProb m n ≤ 1 - (1 - 1 / m) ^ (n - 1) ≤ (n - 1) / m`. -/
theorem sbpProb_le_pred_div {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sbpProb m n ≤ 1 - (1 - 1 / (m : ℝ)) ^ (n - 1) ∧
      1 - (1 - 1 / (m : ℝ)) ^ (n - 1) ≤ ((n - 1 : ℕ) : ℝ) / (m : ℝ) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m))
  let _ : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hsub :
      strongBirthdayEvent (Fin n) (Fin m) ⊆
        PaperLib.ProbabilityTheory.personMatchEvent (Fin m) i₀ :=
    fun f hf ↦ PaperLib.ProbabilityTheory.mem_personMatchEvent_iff.mpr
      (mem_strongBirthdayEvent_iff_exists_ne.mp hf i₀)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hprob :
      μ.real (PaperLib.ProbabilityTheory.personMatchEvent (Fin m) i₀) =
        1 - (1 - 1 / (m : ℝ)) ^ (n - 1) := by
    rw [Measure.real_def,
      PaperLib.ProbabilityTheory.uniformOn_personMatchEvent_toReal (κ := Fin m) i₀,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_sub hm, Nat.cast_one]
    congr 2; field_simp [hmpos.ne']
  have hle1 : sbpProb m n ≤ 1 - (1 - 1 / (m : ℝ)) ^ (n - 1) := by
    rw [sbpProb_def, ← hprob, Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
  have hge : (-2 : ℝ) ≤ -(1 / (m : ℝ)) := by
    have : 1 / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr (by exact_mod_cast hm)
    linarith
  have hbern := one_add_mul_le_pow hge (n - 1)
  rw [show 1 + ((n - 1 : ℕ) : ℝ) * (-(1 / (m : ℝ))) = 1 - ((n - 1 : ℕ) : ℝ) / (m : ℝ) by ring,
    show (1 + -(1 / (m : ℝ)) : ℝ) = 1 - 1 / (m : ℝ) by ring] at hbern
  exact ⟨hle1, by linarith⟩

end SmallPopulationUpperBound

/-! ### Asymptotic Threshold Scaling `n_min(m, γ) ~ m * log m` and Contrast with `√m` -/

section Asymptotics

private lemma tendsto_log_atTop_nat :
    Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma mul_exp_neg_le_four_div {u : ℝ} (hu : 0 < u) : u * Real.exp (-u) ≤ 4 / u := by
  have h2 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hsq : (u / 2) ^ 2 ≤ Real.exp u := by
    calc (u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    _ = Real.exp u := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) hu]
  nlinarith

private lemma sbpMinPop_le_eventually_mul_log {γ ε : ℝ} (hγ1 : γ < 1) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop, (sbpMinPop m γ : ℝ) ≤ (1 + ε) * ((m : ℝ) * Real.log m) := by
  have hlog_atTop := tendsto_log_atTop_nat
  have hev_eps : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ (ε / 2) * ((m : ℝ) * Real.log m) :=
    (Filter.Tendsto.const_mul_atTop (by linarith)
      (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_atTop)).eventually
      (Filter.eventually_ge_atTop 1)
  have hev_bound :
      ∀ᶠ m : ℕ in Filter.atTop,
        (1 + ε) * (16 / (ε ^ 2 * Real.log (m : ℝ))) * Real.exp 1 ≤ 1 - γ := by
    have hden := Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hε) hlog_atTop
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (1 + ε) * (16 / (ε ^ 2 * Real.log (m : ℝ))) *
        Real.exp 1) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := 1 + ε)).mul
        (tendsto_const_nhds.div_atTop hden)).mul (tendsto_const_nhds (x := Real.exp 1))
    exact (hinv.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 1 - γ))).mono fun _ h ↦ h.le
  filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun _ h ↦ h⟩,
    hlog_atTop.eventually (Filter.eventually_ge_atTop 1), hev_eps, hev_bound] with
    m hm2 hlog1 heps1 hbd
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
  let x : ℝ := (1 + ε / 2) * ((m : ℝ) * Real.log m)
  let n : ℕ := Nat.ceil x
  have hn_ge : x ≤ (n : ℝ) := Nat.le_ceil x
  have hn_lt : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn_le_up : (n : ℝ) ≤ (1 + ε) * ((m : ℝ) * Real.log m) := by dsimp [x] at hn_lt ⊢; nlinarith
  have hn1 : 1 ≤ n := by
    have hx1 : (1 : ℝ) < x := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      dsimp [x]; nlinarith
    exact_mod_cast (lt_of_lt_of_le hx1 hn_ge).le
  have hpow_exp :
      (1 - 1 / (m : ℝ)) ^ (n - 1) ≤ Real.exp (-((n - 1 : ℕ) : ℝ) / (m : ℝ)) := by
    have h1m_nonneg : 0 ≤ 1 - 1 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hmpos]; exact_mod_cast hm1
    have h1 : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (m : ℝ)))]
    calc (1 - 1 / (m : ℝ)) ^ (n - 1) ≤ (Real.exp (-(1 / (m : ℝ)))) ^ (n - 1) :=
          pow_le_pow_left₀ h1m_nonneg h1 (n - 1)
    _ = Real.exp (-((n - 1 : ℕ) : ℝ) / (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_arg :
      -((n - 1 : ℕ) : ℝ) / (m : ℝ) ≤ -(1 + ε / 2) * Real.log m + 1 / (m : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]; dsimp [x] at hn_ge
    have hdiv := div_le_div_of_nonneg_right (by linarith :
      (1 + ε / 2) * ((m : ℝ) * Real.log m) - 1 ≤ (n : ℝ) - 1) hmpos.le
    rw [show ((1 + ε / 2) * ((m : ℝ) * Real.log m) - 1) / (m : ℝ) =
      (1 + ε / 2) * Real.log m - 1 / (m : ℝ) by field_simp [hmpos.ne']] at hdiv
    rw [neg_div]; linarith
  have hexp_split :
      Real.exp (-(1 + ε / 2) * Real.log m + 1 / (m : ℝ)) ≤
        (m : ℝ)⁻¹ * Real.exp (-(ε / 2 * Real.log m)) * Real.exp 1 := by
    have hm_inv : Real.exp (-Real.log (m : ℝ)) = (m : ℝ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hmpos]
    have h1m_le1 : 1 / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr (by exact_mod_cast hm1)
    calc Real.exp (-(1 + ε / 2) * Real.log m + 1 / (m : ℝ))
        = (Real.exp (-Real.log (m : ℝ)) * Real.exp (-(ε / 2 * Real.log m))) *
            Real.exp (1 / (m : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ (m : ℝ)⁻¹ * Real.exp (-(ε / 2 * Real.log m)) * Real.exp 1 := by rw [hm_inv]; gcongr
  have hlog_exp : Real.log m * Real.exp (-(ε / 2 * Real.log m)) ≤ 16 / (ε ^ 2 * Real.log m) := by
    have hmul := mul_exp_neg_le_four_div (by positivity : 0 < ε / 2 * Real.log m)
    calc Real.log m * Real.exp (-(ε / 2 * Real.log m))
        = (2 / ε) * ((ε / 2 * Real.log m) * Real.exp (-(ε / 2 * Real.log m))) := by
          field_simp [hε.ne']
    _ ≤ (2 / ε) * (4 / (ε / 2 * Real.log m)) := by gcongr
    _ = 16 / (ε ^ 2 * Real.log m) := by field_simp [hε.ne', hlog_pos.ne']; ring
  have hnm : (n : ℝ) * (m : ℝ)⁻¹ ≤ (1 + ε) * Real.log m := by
    rw [← div_eq_mul_inv, div_le_iff₀ hmpos]; linarith
  have hfail_le : 1 - sbpProb m n ≤ 1 - γ := by
    calc 1 - sbpProb m n ≤ (n : ℝ) * (1 - 1 / (m : ℝ)) ^ (n - 1) := one_sub_sbpProb_le hm1 hn1
    _ ≤ (n : ℝ) * Real.exp (-((n - 1 : ℕ) : ℝ) / (m : ℝ)) := by gcongr
    _ ≤ (n : ℝ) * Real.exp (-(1 + ε / 2) * Real.log m + 1 / (m : ℝ)) := by gcongr
    _ ≤ (n : ℝ) * ((m : ℝ)⁻¹ * Real.exp (-(ε / 2 * Real.log m)) * Real.exp 1) := by gcongr
    _ = ((n : ℝ) * (m : ℝ)⁻¹) * Real.exp (-(ε / 2 * Real.log m)) * Real.exp 1 := by ring
    _ ≤ ((1 + ε) * Real.log m) * Real.exp (-(ε / 2 * Real.log m)) * Real.exp 1 := by gcongr
    _ = (1 + ε) * (Real.log m * Real.exp (-(ε / 2 * Real.log m))) * Real.exp 1 := by ring
    _ ≤ (1 + ε) * (16 / (ε ^ 2 * Real.log m)) * Real.exp 1 := by gcongr
    _ ≤ 1 - γ := hbd
  exact (Nat.cast_le.mpr ((sbpMinPop_spec hm1 hγ1).2.2 n hn1 (by linarith))).trans hn_le_up

private lemma sbpProb_lt_of_paleyZygmund {m n : ℕ} {γ ε : ℝ} (hm2 : 2 ≤ m) (hn2 : 2 ≤ n)
    (hγ0 : 0 < γ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsmall : (γ / 2) * (m : ℝ) < (n : ℝ)) (hupper : (n : ℝ) < (1 - ε) * ((m : ℝ) * Real.log m))
    (hLbd : 1 - γ < (1 - 1 / (m : ℝ)) ^ 2 *
      (1 - 1 / ((γ / 2) * Real.exp (-1) * Real.exp (ε * Real.log (m : ℝ))))) :
    sbpProb m n < γ := by
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  obtain ⟨hpz, hμ₂_le⟩ := one_sub_sbpProb_ge_paleyZygmund hm2 hn2
  let q : ℝ := 1 - 1 / (m : ℝ)
  let μ₁ : ℝ := (n : ℝ) * q ^ (n - 1)
  let μ₂ : ℝ := q * (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (m : ℝ)) ^ (n - 2)
  have h1m_pos : 0 < q := by
    have : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm2)
    dsimp [q]; linarith
  have hq2_le : q ^ 2 ≤ 1 := by
    have : q ≤ 1 := by dsimp [q]; linarith [div_pos one_pos hmpos]
    nlinarith
  have hμ₁_pos : 0 < μ₁ := mul_pos (by exact_mod_cast hn1) (pow_pos h1m_pos (n - 1))
  have hμ₂_nonneg : 0 ≤ μ₂ := by
    have h1 : 0 ≤ 1 - 2 / (m : ℝ) := by rw [sub_nonneg, div_le_one hmpos]; exact_mod_cast hm2
    have h2 : 0 ≤ (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
    dsimp [μ₂]; positivity
  have hlog_lb : -1 / (m : ℝ) - 1 / (m : ℝ) ^ 2 ≤ Real.log q := by
    have hneg := PaperLib.ProbabilityTheory.neg_sub_sq_le_log_one_sub
      (by positivity : 0 ≤ 1 / (m : ℝ))
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm2))
    have hrew : -(1 / (m : ℝ)) - (1 / (m : ℝ)) ^ 2 = -1 / (m : ℝ) - 1 / (m : ℝ) ^ 2 := by ring
    dsimp [q]; linarith
  have h1m_sq_nonpos : -1 / (m : ℝ) - 1 / (m : ℝ) ^ 2 ≤ 0 := by
    have hrew : -1 / (m : ℝ) - 1 / (m : ℝ) ^ 2 = -(1 / (m : ℝ) + 1 / (m : ℝ) ^ 2) := by ring
    have : 0 ≤ 1 / (m : ℝ) + 1 / (m : ℝ) ^ 2 := by positivity
    linarith
  have hpow_lb : Real.exp (-(1 - ε) * Real.log (m : ℝ)) * Real.exp (-1) ≤ q ^ (n - 1) := by
    have hn_pred_le : ((n - 1 : ℕ) : ℝ) ≤ (1 - ε) * ((m : ℝ) * Real.log m) := by
      rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
    have harg1 :
        (1 - ε) * ((m : ℝ) * Real.log m) * (-1 / (m : ℝ) - 1 / (m : ℝ) ^ 2) ≤
          ((n - 1 : ℕ) : ℝ) * Real.log q :=
      (mul_le_mul_of_nonpos_right hn_pred_le h1m_sq_nonpos).trans
        (mul_le_mul_of_nonneg_left hlog_lb (Nat.cast_nonneg _))
    have harg2 : -(1 - ε) * Real.log (m : ℝ) - 1 ≤
        (1 - ε) * ((m : ℝ) * Real.log m) * (-1 / (m : ℝ) - 1 / (m : ℝ) ^ 2) := by
      rw [show (1 - ε) * ((m : ℝ) * Real.log m) * (-1 / (m : ℝ) - 1 / (m : ℝ) ^ 2) =
        -(1 - ε) * Real.log m - (1 - ε) * (Real.log m / (m : ℝ)) by field_simp [hmpos.ne']]
      have hlogm_le : Real.log (m : ℝ) ≤ (m : ℝ) := by linarith [Real.log_le_sub_one_of_pos hmpos]
      have : Real.log m / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr hlogm_le
      nlinarith
    calc Real.exp (-(1 - ε) * Real.log (m : ℝ)) * Real.exp (-1)
        = Real.exp (-(1 - ε) * Real.log (m : ℝ) - 1) := by rw [← Real.exp_add]; rfl
    _ ≤ Real.exp (((n - 1 : ℕ) : ℝ) * Real.log q) := Real.exp_le_exp.mpr (harg2.trans harg1)
    _ = q ^ (n - 1) := by rw [Real.exp_nat_mul, Real.exp_log h1m_pos]
  set L : ℝ := (γ / 2) * Real.exp (-1) * Real.exp (ε * Real.log (m : ℝ))
  have hL_pos : 0 < L := by positivity
  have hL_le_μ₁ : L ≤ μ₁ := by
    have hm_exp : (m : ℝ) = Real.exp (Real.log (m : ℝ)) := (Real.exp_log hmpos).symm
    have hexp_eq : (γ / 2) * Real.exp (-1) * Real.exp (ε * Real.log (m : ℝ)) =
        (γ / 2) * Real.exp (Real.log (m : ℝ)) *
          (Real.exp (-(1 - ε) * Real.log (m : ℝ)) * Real.exp (-1)) := by
      rw [mul_assoc (γ / 2), mul_assoc (γ / 2), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    have hcalc : L = ((γ / 2) * (m : ℝ)) *
        (Real.exp (-(1 - ε) * Real.log (m : ℝ)) * Real.exp (-1)) := by
      dsimp [L]; rw [hexp_eq, ← hm_exp]
    rw [hcalc]; exact mul_le_mul hsmall.le hpow_lb (by positivity) (by positivity)
  have hPZ_lb : q ^ 2 * (1 - 1 / L) ≤ μ₁ ^ 2 / (μ₁ + μ₂) := by
    have hsum_le : μ₁ + μ₂ ≤ μ₁ + μ₁ ^ 2 / q ^ 2 := by
      change μ₁ + μ₂ ≤ μ₁ + μ₁ ^ 2 / (1 - 1 / (m : ℝ)) ^ 2; linarith
    have hstep1 : μ₁ ^ 2 / (μ₁ + μ₁ ^ 2 / q ^ 2) ≤ μ₁ ^ 2 / (μ₁ + μ₂) :=
      div_le_div_of_nonneg_left (sq_nonneg μ₁)
        (add_pos_of_pos_of_nonneg hμ₁_pos hμ₂_nonneg) hsum_le
    have hstep2 : q ^ 2 * (1 - 1 / μ₁) ≤ μ₁ ^ 2 / (μ₁ + μ₁ ^ 2 / q ^ 2) := by
      rw [show μ₁ ^ 2 / (μ₁ + μ₁ ^ 2 / q ^ 2) = q ^ 2 * μ₁ / (q ^ 2 + μ₁) by
        field_simp [hμ₁_pos.ne', h1m_pos.ne'], le_div_iff₀ (by positivity)]
      have hdiff : q ^ 2 * (1 - 1 / μ₁) * (q ^ 2 + μ₁) =
          q ^ 2 * μ₁ - q ^ 2 * ((1 - q ^ 2) + q ^ 2 / μ₁) := by field_simp [hμ₁_pos.ne']; ring
      have : 0 ≤ q ^ 2 * ((1 - q ^ 2) + q ^ 2 / μ₁) :=
        mul_nonneg (sq_nonneg q) (add_nonneg (sub_nonneg.mpr hq2_le) (by positivity))
      linarith
    have hstep3 : q ^ 2 * (1 - 1 / L) ≤ q ^ 2 * (1 - 1 / μ₁) := by
      have : 1 / μ₁ ≤ 1 / L := one_div_le_one_div_of_le hL_pos hL_le_μ₁
      gcongr
    exact (hstep3.trans hstep2).trans hstep1
  linarith [lt_of_lt_of_le (hLbd.trans_le hPZ_lb) hpz]

private lemma eventually_mul_log_le_sbpMinPop {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ m : ℕ in Filter.atTop, (1 - ε) * ((m : ℝ) * Real.log m) ≤ (sbpMinPop m γ : ℝ) := by
  have hev_m2 : ∀ᶠ m : ℕ in Filter.atTop, 2 ≤ m := Filter.eventually_atTop.mpr ⟨2, fun _ h ↦ h⟩
  have hev_mγ : ∀ᶠ m : ℕ in Filter.atTop, 4 / γ ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (4 / γ))
  have hev_L :
      ∀ᶠ m : ℕ in Filter.atTop,
        (1 - γ) < (1 - 1 / (m : ℝ)) ^ 2 *
          (1 - 1 / ((γ / 2) * Real.exp (-1) * Real.exp (ε * Real.log (m : ℝ)))) := by
    have h1m : Filter.Tendsto (fun m : ℕ ↦ (1 - 1 / (m : ℝ)) ^ 2) Filter.atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).pow 2
    have hL := Filter.Tendsto.const_mul_atTop (by positivity : 0 < γ / 2 * Real.exp (-1))
      (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hε0 tendsto_log_atTop_nat))
    have hL_lim : Filter.Tendsto (fun m : ℕ ↦
        1 - 1 / ((γ / 2) * Real.exp (-1) * Real.exp (ε * Real.log (m : ℝ))))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL)
    have hprod := h1m.mul hL_lim
    rw [mul_one] at hprod
    exact hprod.eventually (lt_mem_nhds (by linarith : 1 - γ < 1))
  filter_upwards [hev_m2, hev_mγ, hev_L] with m hm2 hmγ hLbd
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hspec := sbpMinPop_spec hm1 hγ1
  by_contra hlt
  push Not at hlt
  set n : ℕ := sbpMinPop m γ
  have hn1 : 1 ≤ n := hspec.1
  by_cases hsmall : (n : ℝ) ≤ (γ / 2) * (m : ℝ)
  · have hub := sbpProb_le_pred_div hm1 hn1
    have hpred_lt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
    have hprob_lt : sbpProb m n < γ := by
      calc sbpProb m n ≤ ((n - 1 : ℕ) : ℝ) / (m : ℝ) := hub.1.trans hub.2
      _ < (n : ℝ) / (m : ℝ) := div_lt_div_of_pos_right hpred_lt hmpos
      _ ≤ ((γ / 2) * (m : ℝ)) / (m : ℝ) := div_le_div_of_nonneg_right hsmall hmpos.le
      _ = γ / 2 := by field_simp [hmpos.ne']
      _ < γ := by linarith
    linarith [hspec.2.1]
  · push Not at hsmall
    have hn2 : 2 ≤ n := by
      have hmul : 2 ≤ (γ / 2) * (m : ℝ) := by
        have : 4 ≤ (m : ℝ) * γ := (div_le_iff₀ hγ0).mp hmγ
        linarith
      exact_mod_cast (lt_of_le_of_lt hmul hsmall).le
    exact absurd (sbpProb_lt_of_paleyZygmund hm2 hn2 hγ0 hε0 hε1 hsmall hlt hLbd)
      (not_lt_of_ge hspec.2.1)

/-- Line 518 asymptotic threshold scaling: for every probability threshold `0 < γ < 1`,
`sbpMinPop m γ / (m * Real.log m) → 1` as `m → ∞`. -/
theorem tendsto_sbpMinPop_div_mul_log {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Filter.Tendsto (fun m : ℕ ↦ (sbpMinPop m γ : ℝ) / ((m : ℝ) * Real.log m))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hev_m2 : ∀ᶠ m : ℕ in Filter.atTop, 2 ≤ m := Filter.eventually_atTop.mpr ⟨2, fun _ h ↦ h⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((sbpMinPop_le_eventually_mul_log hγ1 hδ0).and
      ((eventually_mul_log_le_sbpMinPop hγ0 hγ1 hδ0 hδ1).and hev_m2))
  refine ⟨N, fun m hm ↦ ?_⟩
  obtain ⟨hup, hlo, hm2⟩ := hN m hm
  have hden_pos : 0 < (m : ℝ) * Real.log m :=
    mul_pos (by exact_mod_cast (by omega : 1 ≤ m)) (Real.log_pos (by exact_mod_cast hm2))
  have hdiv_up : (sbpMinPop m γ : ℝ) / ((m : ℝ) * Real.log m) ≤ 1 + δ :=
    (div_le_iff₀ hden_pos).mpr hup
  have hdiv_lo : 1 - δ ≤ (sbpMinPop m γ : ℝ) / ((m : ℝ) * Real.log m) :=
    (le_div_iff₀ hden_pos).mpr hlo
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- The classical `√m` birthday scale vanishes relative to `sbpMinPop m (1 / 2)`:
`Real.sqrt m / sbpMinPop m (1 / 2) → 0` as `m → ∞`. -/
theorem tendsto_sqrt_div_sbpMinPop :
    Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ) / (sbpMinPop m (1 / 2) : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog := tendsto_sbpMinPop_div_mul_log (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hsqrt : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (Filter.eventually_ge_atTop (max b 0 ^ 2))] with m hm
      calc b ≤ max b 0 := le_max_left b 0
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm
  have hinv_den : Filter.Tendsto (fun m : ℕ ↦ 1 / (Real.sqrt (m : ℝ) * Real.log (m : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hsqrt.atTop_mul_atTop₀ tendsto_log_atTop_nat)
  have hquot := hinv_den.div hlog one_ne_zero
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun _ h ↦ h⟩] with m hm2
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hsbp_ne : (sbpMinPop m (1 / 2) : ℝ) ≠ 0 := by
    have h := (sbpMinPop_spec (by omega : 1 ≤ m) (by norm_num : (1 / 2 : ℝ) < 1)).1
    exact Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]
  field_simp [hsqrt_pos.ne', hlog_pos.ne', hsbp_ne]
  rw [Real.sq_sqrt hmpos.le]

/-- Line 518 contrast with the classical `√m` birthday threshold: for any constant `c : ℝ`,
`c * √m < sbpMinPop m (1 / 2)` for all sufficiently large `m`. -/
theorem eventually_sqrt_lt_sbpMinPop (c : ℝ) :
    ∀ᶠ m : ℕ in Filter.atTop, c * Real.sqrt (m : ℝ) < (sbpMinPop m (1 / 2) : ℝ) := by
  have hev_m1 : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ m := Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩
  by_cases hc : c ≤ 0
  · filter_upwards [hev_m1] with m hm1
    have hsbp_pos : (0 : ℝ) < (sbpMinPop m (1 / 2) : ℝ) := by
      exact_mod_cast (sbpMinPop_spec hm1 (by norm_num)).1
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hc (Real.sqrt_nonneg _)) hsbp_pos
  · have hc_pos : 0 < c := lt_of_not_ge hc
    filter_upwards [hev_m1, tendsto_sqrt_div_sbpMinPop.eventually
      (gt_mem_nhds (one_div_pos.mpr hc_pos))] with m hm1 hrat
    have hsbp_pos : (0 : ℝ) < (sbpMinPop m (1 / 2) : ℝ) := by
      exact_mod_cast (sbpMinPop_spec hm1 (by norm_num)).1
    have h1 := (div_lt_div_iff₀ hsbp_pos hc_pos).mp hrat
    linarith

/-- Explicit comparison with the classical `1 / 2` birthday threshold from
`PaperLib.Probability.Birthday.Approx`: for `n_class m = ⌈√(2 log 2) * √m + 1⌉`, eventually
the classical birthday collision probability for `n_class m` people over `m` days is at least
`1 / 2` while `n_class m < sbpMinPop m (1 / 2)`. -/
theorem eventually_classical_birthday_lt_sbpMinPop :
    ∀ᶠ m : ℕ in Filter.atTop,
      let nClass : ℕ := Nat.ceil (Real.sqrt (2 * Real.log 2) * Real.sqrt (m : ℝ) + 1)
      (1 / 2 : ℝ) ≤ 1 - (m.descFactorial nClass : ℝ) / (m : ℝ) ^ nClass ∧
        nClass < sbpMinPop m (1 / 2) := by
  have hev_m1 : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ m := Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩
  filter_upwards [hev_m1, eventually_sqrt_lt_sbpMinPop (Real.sqrt (2 * Real.log 2) + 2)] with
    m hm1 hlt
  intro nClass
  have hcoll := PaperLib.ProbabilityTheory.half_le_birthdayCollision_of_ge_sqrt hm1 (Nat.le_ceil _)
  have hsqrt1 : 1 ≤ Real.sqrt (m : ℝ) := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
  have hn_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt (2 * Real.log 2) *
    Real.sqrt (m : ℝ) + 1)
  exact ⟨hcoll, by exact_mod_cast (by nlinarith : (nClass : ℝ) <
    (Real.sqrt (2 * Real.log 2) + 2) * Real.sqrt (m : ℝ)).trans hlt⟩

end Asymptotics

/-! ### Fast Computable Evaluators, Table 3 Rows, and Cross-Method Consistency -/

section ComputableEvaluators

private def foldNat {α : Type*} : ℕ → (ℕ → α → α) → α → α
  | 0, _, a => a
  | n + 1, f, a => f n (foldNat n f a)

private lemma nat_fold_eq_foldNat {α : Type*} (n : ℕ) (f : ℕ → α → α) (a : α) :
    n.fold (fun i _ acc ↦ f i acc) a = foldNat n f a := by
  induction n with
  | zero => simp [foldNat]
  | succ n ih => rw [Nat.fold_succ, foldNat, ih]

/-- Tail-friendly `Nat.fold` evaluator for the descending factorial
`n * (n - 1) * ... * (n - j + 1)`. -/
def descFold (n j : ℕ) : ℕ :=
  j.fold (fun i _ acc ↦ acc * (n - i)) 1

/-- Definitional unfolding of `descFold`. -/
theorem descFold_def (n j : ℕ) : descFold n j = j.fold (fun i _ acc ↦ acc * (n - i)) 1 := rfl

@[simp, grind =]
theorem descFold_zero (n : ℕ) : descFold n 0 = 1 := by simp [descFold_def]

@[simp, grind =]
theorem descFold_succ (n j : ℕ) : descFold n (j + 1) = descFold n j * (n - j) := by
  rw [descFold_def, descFold_def, Nat.fold_succ]

private def descAux (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => descAux n j * (n - j)

private lemma descFold_eq_descAux (n j : ℕ) : descFold n j = descAux n j := by
  induction j with | zero => simp [descAux] | succ j ih => rw [descFold_succ, descAux, ih]

/-- `descFold n j` agrees with `n.descFactorial j`. -/
theorem descFold_eq_descFactorial (n j : ℕ) : descFold n j = n.descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih => rw [descFold_succ, ih, Nat.descFactorial_succ, mul_comm]

/-- `descFold n j` equals `n.choose j * j.factorial`. -/
theorem descFold_eq_choose_mul_factorial (n j : ℕ) : descFold n j = n.choose j * j.factorial := by
  rw [descFold_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-- Fast computable `Nat.fold` evaluator for the inclusion--exclusion count `N_{m, n, 0}`. -/
def sbpCombFast (m n : ℕ) : ℤ :=
  (min m n + 1).fold
    (fun j _ acc ↦
      acc + (-1 : ℤ) ^ j * (m.choose j : ℤ) * (descFold n j : ℤ) * ((m - j : ℕ) : ℤ) ^ (n - j))
    0

/-- Definitional unfolding of `sbpCombFast`. -/
theorem sbpCombFast_def (m n : ℕ) :
    sbpCombFast m n =
      (min m n + 1).fold
        (fun j _ acc ↦ acc + (-1 : ℤ) ^ j * (m.choose j : ℤ) * (descFold n j : ℤ) *
          ((m - j : ℕ) : ℤ) ^ (n - j))
        0 := rfl

private def sbpCombAux (m n : ℕ) : ℤ :=
  foldNat (min m n + 1)
    (fun j acc ↦
      acc + (-1 : ℤ) ^ j * (m.choose j : ℤ) * (descAux n j : ℤ) * ((m - j : ℕ) : ℤ) ^ (n - j))
    0

private lemma sbpCombFast_eq_sbpCombAux (m n : ℕ) : sbpCombFast m n = sbpCombAux m n := by
  rw [sbpCombFast_def, sbpCombAux, ← nat_fold_eq_foldNat]
  congr 1; funext j _ acc; rw [descFold_eq_descAux]

private lemma fold_add_eq_sum_range_int (k : ℕ) (f : ℕ → ℤ) :
    k.fold (fun j _ acc ↦ acc + f j) 0 = ∑ j ∈ Finset.range k, f j := by
  induction k with | zero => simp | succ k ih => rw [Nat.fold_succ, Finset.sum_range_succ, ih]

private lemma fold_add_eq_sum_range_nat (k : ℕ) (f : ℕ → ℕ) :
    k.fold (fun j _ acc ↦ acc + f j) 0 = ∑ j ∈ Finset.range k, f j := by
  induction k with | zero => simp | succ k ih => rw [Nat.fold_succ, Finset.sum_range_succ, ih]

/-- Exact equivalence between `sbpCombFast m n` and `exactSingletonsFormula m n 0`. -/
theorem sbpCombFast_eq_exactSingletonsFormula (m n : ℕ) :
    sbpCombFast m n = exactSingletonsFormula m n 0 := by
  rw [sbpCombFast_def, fold_add_eq_sum_range_int, exactSingletonsFormula_eq_sum,
    ← Finset.Ico_add_one_right_eq_Icc, Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [descFold_eq_choose_mul_factorial, Nat.cast_mul]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]; ring

/-- Expression of `sbpProb m n` via the computable evaluator `sbpCombFast m n` for `1 ≤ m`. -/
theorem sbpProb_eq_sbpCombFast_div {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    sbpProb m n = (sbpCombFast m n : ℝ) / (m : ℝ) ^ n := by
  rw [sbpProb_eq_sbpExactSingletonProb_zero, sbpExactSingletonProb_eq_combinatorial hm n 0,
    sbpCombFast_eq_exactSingletonsFormula]

/-- Computable `ℕ`-valued numerator for the rolling-array associated-Stirling DP
`stirlingAssoc2RollingDP`. -/
def sbpStirlingDPCount (m n : ℕ) : ℕ :=
  let row := stirlingAssoc2RollingDP n
  (n / 2).fold
    (fun k hk acc ↦
      acc + m.choose (k + 1) * (k + 1).factorial * row ⟨k + 1, Nat.succ_lt_succ hk⟩)
    0

/-- Definitional unfolding of `sbpStirlingDPCount`. -/
theorem sbpStirlingDPCount_def (m n : ℕ) :
    sbpStirlingDPCount m n =
      let row := stirlingAssoc2RollingDP n
      (n / 2).fold
        (fun k hk acc ↦
          acc + m.choose (k + 1) * (k + 1).factorial * row ⟨k + 1, Nat.succ_lt_succ hk⟩)
        0 := rfl

/-- Exact formula for `sbpProbStirlingDP m n` via `sbpStirlingDPCount m n`. -/
theorem sbpProbStirlingDP_eq_count_div (m n : ℕ) :
    sbpProbStirlingDP m n = (sbpStirlingDPCount m n : ℝ) / (m : ℝ) ^ n := by
  rw [sbpProbStirlingDP_def, sbpStirlingDPCount_def]; dsimp only; congr 1
  have h1 :
      (n / 2).fold (fun k hk acc ↦ acc + m.choose (k + 1) * (k + 1).factorial *
          stirlingAssoc2RollingDP n ⟨k + 1, Nat.succ_lt_succ hk⟩) 0 =
        (n / 2).fold (fun k _ acc ↦
          acc + m.choose (k + 1) * (k + 1).factorial * Nat.stirlingSecondAssoc2 n (k + 1)) 0 := by
    have haux : ∀ t : ℕ, ∀ ht : t ≤ n / 2,
        t.fold (fun k hk acc ↦ acc + m.choose (k + 1) * (k + 1).factorial *
            stirlingAssoc2RollingDP n ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le hk ht)⟩) 0 =
          t.fold (fun k _ acc ↦ acc + m.choose (k + 1) * (k + 1).factorial *
            Nat.stirlingSecondAssoc2 n (k + 1)) 0 := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih => rw [Nat.fold_succ, Nat.fold_succ, ih (by omega), stirlingAssoc2RollingDP_apply]
    exact haux (n / 2) le_rfl
  rw [h1, fold_add_eq_sum_range_nat, Nat.cast_sum]
  have h2 :
      (∑ k : Fin (n / 2 + 1), if 1 ≤ k.val then
          (m.choose k.val * k.val.factorial * stirlingAssoc2RollingDP n k : ℝ) else 0) =
        ∑ k ∈ Finset.range (n / 2 + 1), if 1 ≤ k then
          (m.choose k * k.factorial * Nat.stirlingSecondAssoc2 n k : ℝ) else 0 := by
    simp_rw [stirlingAssoc2RollingDP_apply]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ if 1 ≤ k then
      (m.choose k * k.factorial * Nat.stirlingSecondAssoc2 n k : ℝ) else 0) (n / 2 + 1)
  rw [h2, Finset.sum_range_succ' _ (n / 2), ite_eq_right (by omega), add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ite_eq_left (by omega : 1 ≤ k + 1)]; push_cast; rfl

/-- General cross-method integer identity: for `1 ≤ m` and `1 ≤ n`, `sbpCombFast m n` agrees with
`(sbpStirlingDPCount m n : ℤ)`. -/
theorem sbpCombFast_eq_sbpStirlingDPCount {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sbpCombFast m n = (sbpStirlingDPCount m n : ℤ) := by
  have hR : (sbpCombFast m n : ℝ) / (m : ℝ) ^ n = (sbpStirlingDPCount m n : ℝ) / (m : ℝ) ^ n := by
    rw [← sbpProb_eq_sbpCombFast_div hm n, sbpProb_eq_sbpProbStirlingDP hm hn,
      sbpProbStirlingDP_eq_count_div]
  have hpow : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  have hcast : (sbpCombFast m n : ℝ) = ((sbpStirlingDPCount m n : ℤ) : ℝ) := by
    have := mul_right_cancel₀ (inv_ne_zero hpow) (by simpa [div_eq_mul_inv] using hR)
    simpa using this
  exact_mod_cast hcast

end ComputableEvaluators

section Table3AndCrossMethod

private lemma sbpProb_ge_rat_of_int {m n d : ℕ} {a : ℤ} (hm : 1 ≤ m) (hd : 0 < d)
    (h : a * ((m ^ n : ℕ) : ℤ) ≤ sbpCombAux m n * (d : ℤ)) :
    (a : ℝ) / (d : ℝ) ≤ sbpProb m n := by
  rw [sbpProb_eq_sbpCombFast_div hm n, sbpCombFast_eq_sbpCombAux]
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (pow_pos (by exact_mod_cast hm) n)]
  exact_mod_cast h

private lemma sbpProb_lt_rat_of_int {m n d : ℕ} {a : ℤ} (hm : 1 ≤ m) (hd : 0 < d)
    (h : sbpCombAux m n * (d : ℤ) < a * ((m ^ n : ℕ) : ℤ)) :
    sbpProb m n < (a : ℝ) / (d : ℝ) := by
  rw [sbpProb_eq_sbpCombFast_div hm n, sbpCombFast_eq_sbpCombAux]
  rw [div_lt_div_iff₀ (pow_pos (by exact_mod_cast hm) n) (by exact_mod_cast hd)]
  exact_mod_cast h

private lemma sbpMinPop_eq_of_int_bounds {m N d : ℕ} {a : ℤ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hd : 0 < d) (hfrac : (a : ℝ) / (d : ℝ) < 1)
    (hge : a * ((m ^ N : ℕ) : ℤ) ≤ sbpCombAux m N * (d : ℤ))
    (hbelow : ∀ k : Fin (N - 1),
      sbpCombAux m (k.val + 1) * (d : ℤ) < a * ((m ^ (k.val + 1) : ℕ) : ℤ)) :
    sbpMinPop m ((a : ℝ) / (d : ℝ)) = N := by
  have hspec := sbpMinPop_spec hm hfrac
  have hle : sbpMinPop m ((a : ℝ) / (d : ℝ)) ≤ N :=
    hspec.2.2 N hN (sbpProb_ge_rat_of_int hm hd hge)
  by_contra hne
  have hlt : sbpMinPop m ((a : ℝ) / (d : ℝ)) < N := Nat.lt_of_le_of_ne hle hne
  have h1 : 1 ≤ sbpMinPop m ((a : ℝ) / (d : ℝ)) := hspec.1
  let k : Fin (N - 1) := ⟨sbpMinPop m ((a : ℝ) / (d : ℝ)) - 1, by omega⟩
  have hk_eq : k.val + 1 = sbpMinPop m ((a : ℝ) / (d : ℝ)) := by
    change sbpMinPop m ((a : ℝ) / (d : ℝ)) - 1 + 1 = _; omega
  linarith [hspec.2.1, sbpProb_lt_rat_of_int hm hd (hk_eq ▸ hbelow k)]

/-- Table `\label{tab:strongBirthday}` row `m = 10` (`P ≥ 0.5`) and Test 1:
`1 / 2 ≤ sbpProb 10 41`. -/
theorem sbpProb_ten_fortyOne_ge_half : (1 / 2 : ℝ) ≤ sbpProb 10 41 := by
  simpa using sbpProb_ge_rat_of_int (m := 10) (n := 41) (d := 2) (a := 1)
    (by decide) (by decide) (by decide)

/-- Table `\label{tab:strongBirthday}` row `m = 10` (`P ≥ 0.5`) and Test 1:
`sbpMinPop 10 (1 / 2) = 41`. -/
theorem sbpMinPop_ten_half_eq : sbpMinPop 10 (1 / 2) = 41 := by
  simpa using sbpMinPop_eq_of_int_bounds (m := 10) (N := 41) (d := 2) (a := 1)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

/-- Table `\label{tab:strongBirthday}` row `m = 10` (`P ≥ 0.999`) and Test 4:
`999 / 1000 ≤ sbpProb 10 112`. -/
theorem sbpProb_ten_oneOneTwo_ge : (999 / 1000 : ℝ) ≤ sbpProb 10 112 := by
  simpa using sbpProb_ge_rat_of_int (m := 10) (n := 112) (d := 1000) (a := 999)
    (by decide) (by decide) (by decide)

/-- Table `\label{tab:strongBirthday}` row `m = 10` (`P ≥ 0.999`) and Test 4:
`sbpMinPop 10 (999 / 1000) = 112`. -/
theorem sbpMinPop_ten_nineNineNine_eq : sbpMinPop 10 (999 / 1000) = 112 := by
  simpa using sbpMinPop_eq_of_int_bounds (m := 10) (N := 112) (d := 1000) (a := 999)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

/-- Small-`m` minimum population at `m = 1`: `sbpMinPop 1 γ = 2` for every `0 < γ ≤ 1`. -/
theorem sbpMinPop_one_eq_two {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : sbpMinPop 1 γ = 2 := by
  have hspec := sbpMinPop_one_spec hγ1
  have hle : sbpMinPop 1 γ ≤ 2 :=
    hspec.2.2 2 (by decide) (by rw [sbpProb_one_of_two_le (by decide)]; exact hγ1)
  have hne1 : sbpMinPop 1 γ ≠ 1 := fun h1 ↦ by
    have hge := hspec.2.1; rw [h1, sbpProb_one_eq] at hge; linarith
  have h1 := hspec.1
  omega

/-- Small-`m` minimum population at `m = 2`, `γ = 999 / 1000`:
`sbpMinPop 2 (999 / 1000) = 15`. -/
theorem sbpMinPop_two_nineNineNine_eq : sbpMinPop 2 (999 / 1000) = 15 := by
  simpa using sbpMinPop_eq_of_int_bounds (m := 2) (N := 15) (d := 1000) (a := 999)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

/-- Small-`m` minimum population at `m = 3`, `γ = 1 / 2`: `sbpMinPop 3 (1 / 2) = 8`. -/
theorem sbpMinPop_three_half_eq : sbpMinPop 3 (1 / 2) = 8 := by
  simpa using sbpMinPop_eq_of_int_bounds (m := 3) (N := 8) (d := 2) (a := 1)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

/-- Small-`m` minimum population at `m = 3`, `γ = 999 / 1000`:
`sbpMinPop 3 (999 / 1000) = 27`. -/
theorem sbpMinPop_three_nineNineNine_eq : sbpMinPop 3 (999 / 1000) = 27 := by
  simpa using sbpMinPop_eq_of_int_bounds (m := 3) (N := 27) (d := 1000) (a := 999)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

/-- Small-`m` minimum population at `m = 4`, `γ = 1 / 2`:
`sbpMinPop 4 (1 / 2) = 12`. -/
theorem sbpMinPop_four_half_eq : sbpMinPop 4 (1 / 2) = 12 := by
  simpa using sbpMinPop_eq_of_int_bounds (m := 4) (N := 12) (d := 2) (a := 1)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

/-- Cross-method consistency at `(m, n) = (3, 4)` between `sbpProb`, `sbpCombFast`, and
`sbpProbStirlingDP`, all evaluating to `7 / 27` (with computable integer count `21`). -/
theorem sbpProb_three_four_cross_method :
    sbpProb 3 4 = (sbpCombFast 3 4 : ℝ) / (3 : ℝ) ^ 4 ∧
      (sbpCombFast 3 4 : ℝ) / (3 : ℝ) ^ 4 = sbpProbStirlingDP 3 4 ∧
      sbpProbStirlingDP 3 4 = 7 / 27 ∧
      sbpCombFast 3 4 = (sbpStirlingDPCount 3 4 : ℤ) ∧
      sbpStirlingDPCount 3 4 = 21 := by
  have h1 : sbpProb 3 4 = (sbpCombFast 3 4 : ℝ) / (3 : ℝ) ^ 4 :=
    sbpProb_eq_sbpCombFast_div (by decide) 4
  have h2 : (sbpCombFast 3 4 : ℝ) / (3 : ℝ) ^ 4 = sbpProbStirlingDP 3 4 := by
    rw [← h1, sbpProb_eq_sbpProbStirlingDP (by decide) (by decide)]
  have h4 : sbpCombFast 3 4 = (sbpStirlingDPCount 3 4 : ℤ) :=
    sbpCombFast_eq_sbpStirlingDPCount (by decide) (by decide)
  have h5 : sbpStirlingDPCount 3 4 = 21 := by
    have hcomb : sbpCombFast 3 4 = 21 := by rw [sbpCombFast_eq_sbpCombAux]; decide
    omega
  exact ⟨h1, h2, sbpProbStirlingDP_three_four_eq, h4, h5⟩

/-- Cross-method consistency at `(m, n) = (10, 41)` (Test 1) between `sbpProb`, `sbpCombFast`,
`sbpProbStirlingDP`, and `sbpStirlingDPCount`. -/
theorem sbpProb_ten_fortyOne_cross_method :
    sbpProb 10 41 = (sbpCombFast 10 41 : ℝ) / (10 : ℝ) ^ 41 ∧
      (sbpCombFast 10 41 : ℝ) / (10 : ℝ) ^ 41 = sbpProbStirlingDP 10 41 ∧
      sbpCombFast 10 41 = (sbpStirlingDPCount 10 41 : ℤ) ∧
      (1 / 2 : ℝ) ≤ sbpProbStirlingDP 10 41 := by
  have h1 : sbpProb 10 41 = (sbpCombFast 10 41 : ℝ) / (10 : ℝ) ^ 41 :=
    sbpProb_eq_sbpCombFast_div (by decide) 41
  have h2 : (sbpCombFast 10 41 : ℝ) / (10 : ℝ) ^ 41 = sbpProbStirlingDP 10 41 := by
    rw [← h1, sbpProb_eq_sbpProbStirlingDP (by decide) (by decide)]
  have h3 : sbpCombFast 10 41 = (sbpStirlingDPCount 10 41 : ℤ) :=
    sbpCombFast_eq_sbpStirlingDPCount (by decide) (by decide)
  have h4 : (1 / 2 : ℝ) ≤ sbpProbStirlingDP 10 41 := by
    rw [← sbpProb_eq_sbpProbStirlingDP (by decide) (by decide)]
    exact sbpProb_ten_fortyOne_ge_half
  exact ⟨h1, h2, h3, h4⟩

end Table3AndCrossMethod

end Papers.arxiv_2510_26056

end
