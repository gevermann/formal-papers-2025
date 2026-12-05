module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali El Kadi, Omar Saadi, "On
   the Almost Sure Convergence of the Stochastic Three Points Algorithm", arXiv:2501.13886,
   https://arxiv.org/abs/2501.13886. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Deterministic and Stochastic Sequence Lemmas for the Stochastic Three Points Algorithm

This module formalizes under standard Lean axioms the deterministic and stochastic sequence
convergence lemmas used in the almost-sure and expectation convergence analyses of the Stochastic
Three Points (STP) optimization algorithm: one-indexed partial-sum bridges, the summation-by-parts
rate lemma for nonincreasing sequences, Riemann power-sum asymptotics and polynomial step-size
schedules, the Alber–Iusem–Solodov / Mairal deterministic sequence convergence lemma, and the
almost-sure polynomial rate for stochastic conditional-expectation recursions.

## Main declarations

* `Papers.arxiv_2501_13886.not_summable_add_one_iff_tendsto_sum_Icc_atTop` and
  `Papers.arxiv_2501_13886.tendsto_sum_Icc_of_summable_add_one`: one-indexed partial-sum bridges.
* `Papers.arxiv_2501_13886.tendsto_mul_sum_Icc_zero`,
  `Papers.arxiv_2501_13886.isLittleO_inv_sum_Icc`, and
  `Papers.arxiv_2501_13886.isLittleO_inv_sum_Icc_of_summable`: summation-by-parts rate lemmas.
* `Papers.arxiv_2501_13886.sum_Icc_one_div_rpow_isEquivalent`,
  `Papers.arxiv_2501_13886.summable_sq_div_rpow_half_add`,
  `Papers.arxiv_2501_13886.not_summable_div_rpow_half_add`, and
  `Papers.arxiv_2501_13886.isLittleO_rpow_of_isLittleO_inv_sum_Icc`: power-sum asymptotics and
  polynomial step-size schedules.
* `Papers.arxiv_2501_13886.tendsto_zero_of_summable_mul_of_not_summable_of_abs_sub_le`:
  deterministic sequence convergence $b_t \to 0$.
* `Papers.arxiv_2501_13886.ae_isLittleO_rpow_of_condExp_rec` and
  `Papers.arxiv_2501_13886.not_ae_isLittleO_of_bigO_only_lemma4`: almost-sure polynomial rate
  under $\alpha_t = \Theta(1 / t^{1-\beta})$ and sharpness counterexample under
  $\alpha_t = O(1 / t^{1-\beta})$ alone.

## Source correspondence

* Appendix `\label{Lem_Reb}` (`iclr2025_conference.tex`, lines 992–1035):
  `tendsto_mul_sum_Icc_zero`, `isLittleO_inv_sum_Icc`, `isLittleO_inv_sum_Icc_of_summable`.
* Appendix `\label{Lemma8}` and `\label{Thm1}` (`iclr2025_conference.tex`, lines 1039–1069):
  `sum_Icc_one_div_rpow_isEquivalent`, `summable_sq_div_rpow_half_add`,
  `not_summable_div_rpow_half_add`, `isLittleO_rpow_of_isLittleO_inv_sum_Icc`,
  `not_summable_add_one_iff_tendsto_sum_Icc_atTop`.
* Appendix `\label{Lemma3}` (`iclr2025_conference.tex`, lines 1074–1115):
  `tendsto_zero_of_summable_mul_of_not_summable_of_abs_sub_le`.
* Appendix `\label{Lemma4}` (`iclr2025_conference.tex`, lines 1177–1186):
  `ae_isLittleO_rpow_of_condExp_rec`, `not_ae_isLittleO_of_bigO_only_lemma4`.

## Formalization Notes

* In `arXiv:2501.13886` (`iclr2025_conference.tex`, lines 1177–1186, citing
  Liu and Yuan 2022, Lemma 1), the step-size condition is written $\alpha_t = O(1 / t^{1-\beta})$
  rather than $\alpha_t = \Theta(1 / t^{1-\beta})$. For summable positive step sizes such as
  $\alpha_t = 2^{-(t+1)} = O(1 / t^{1-\beta})$ ($\beta = 1/4$), the deterministic recursion
  $Y_1 = 1$, $Y_{t+1} = (1 - \alpha_t) Y_t$ satisfies all hypotheses with $c_1 = c_2 = 1$ while
  $Y_t \ge 1/2 + 2^{-t} > 1/2$, violating $Y_t = o(1 / t^{1-\varepsilon})$
  (`not_ae_isLittleO_of_bigO_only_lemma4`). Repaired under $\alpha_t = \Theta(1 / t^{1-\beta})$ in
  `ae_isLittleO_rpow_of_condExp_rec`.
-/

public section

open Filter Finset Set Asymptotics
open scoped Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2501_13886

/-! ### One-indexed finite-sum and series bridges -/

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, f t = ∑ k ∈ Finset.range T, f (k + 1) := by
  induction T with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private lemma sum_Icc_succ_right {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc a (b + 1), f t = (∑ t ∈ Finset.Icc a b, f t) + f (b + 1) := by
  have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b + 1) :
    ∑ t ∈ Finset.Icc a b, (f (t + 1) - f t) = f (b + 1) - f a := by
  induction b with
  | zero =>
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp
  | succ n ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [show Finset.Icc (n + 2) (n + 1) = ∅ by simp, Finset.sum_empty, sub_self]
    · rw [sum_Icc_succ_right (by omega), ih (by omega)]; ring

private lemma sum_Icc_sub_pred (f : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc (a + 1) b, (f i - f (i - 1)) = f b - f a := by
  induction b with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [show Finset.Icc (n + 2) (n + 1) = ∅ by simp, Finset.sum_empty, sub_self]
    · rw [sum_Icc_succ_right (by omega), ih (by omega), Nat.add_sub_cancel]; ring

/-- For a real sequence `g` that is nonnegative at all positive indices, non-summability of the
shifted sequence `t ↦ g (t + 1)` is equivalent to divergence of the one-indexed partial sums
`∑ t ∈ Finset.Icc 1 T, g t` to `+∞`. -/
theorem not_summable_add_one_iff_tendsto_sum_Icc_atTop {g : ℕ → ℝ} (hg : ∀ t ≥ 1, 0 ≤ g t) :
    ¬ Summable (fun t : ℕ ↦ g (t + 1)) ↔
      Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, g t) atTop atTop := by
  simp_rw [sum_Icc_one_eq_sum_range]
  exact not_summable_iff_tendsto_nat_atTop_of_nonneg fun t ↦ hg (t + 1) (Nat.le_add_left 1 t)

/-- If `t ↦ g (t + 1)` is summable, then the one-indexed partial sums `∑ t ∈ Finset.Icc 1 T, g t`
converge to `∑' t : ℕ, g (t + 1)`. -/
theorem tendsto_sum_Icc_of_summable_add_one {g : ℕ → ℝ} (hg : Summable (fun t : ℕ ↦ g (t + 1))) :
    Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, g t) atTop (𝓝 (∑' t : ℕ, g (t + 1))) := by
  simp_rw [sum_Icc_one_eq_sum_range]
  exact hg.hasSum.tendsto_sum_nat

/-! ### Summation-by-parts rate lemma for nonincreasing sequences -/

private lemma sum_Icc_abel_identity (R X : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ i ∈ Finset.Icc 1 T, (R i - R (i + 1)) * (1 / X i) =
      R 1 * (1 / X 1) - R (T + 1) * (1 / X T) +
        ∑ i ∈ Finset.Icc 2 T, R i * (1 / X i - 1 / X (i - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  induction k with
  | zero =>
    rw [show Finset.Icc 2 1 = ∅ by decide, Finset.sum_empty]
    simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton]; ring
  | succ m ih =>
    rw [sum_Icc_succ_right (a := 1) (b := m + 1) (by omega), ih (by omega),
      sum_Icc_succ_right (a := 2) (b := m + 1) (by omega)]
    simp only [Nat.add_sub_cancel]; ring

/-- **Summation-by-parts rate lemma (product form)**: if `X : ℕ → ℝ` is nonnegative on `[1, ∞)`,
nonincreasing on `[1, ∞)`, and converges to `0`, and `α : ℕ → ℝ` is a sequence whose weighted
partial sums `∑ t ∈ Finset.Icc 1 T, α t * X t` converge to a finite limit, then
`X T * ∑ t ∈ Finset.Icc 1 T, α t` converges to `0` as `T → ∞`. -/
theorem tendsto_mul_sum_Icc_zero {X α : ℕ → ℝ} (hX_nonneg : ∀ t ≥ 1, 0 ≤ X t)
    (hX_anti : AntitoneOn X (Set.Ici 1)) (hX_zero : Tendsto X atTop (𝓝 0))
    (hsum_conv : ∃ S : ℝ, Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, α t * X t) atTop (𝓝 S)) :
    Tendsto (fun T : ℕ ↦ X T * ∑ t ∈ Finset.Icc 1 T, α t) atTop (𝓝 0) := by
  by_cases h_vanish : ∃ t₀ ≥ 1, X t₀ = 0
  · obtain ⟨t₀, ht₀, hXt₀⟩ := h_vanish
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with T hT
    have hXT_eq : X T = 0 :=
      le_antisymm ((hX_anti ht₀ (ht₀.trans hT) hT).trans_eq hXt₀) (hX_nonneg T (ht₀.trans hT))
    simp [hXT_eq]
  · push Not at h_vanish
    have hX_pos : ∀ t ≥ 1, 0 < X t := fun t ht ↦
      lt_of_le_of_ne (hX_nonneg t ht) (Ne.symm (h_vanish t ht))
    obtain ⟨S, hS⟩ := hsum_conv
    let R : ℕ → ℝ := fun i ↦ S - ∑ k ∈ Finset.Icc 1 (i - 1), α k * X k
    have hR_zero : Tendsto R atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have h := (tendsto_const_nhds (x := S)).sub hS
      rw [sub_self] at h
      exact h.congr fun T ↦ by simp [R]
    have hR_diff : ∀ i ≥ 1, R i - R (i + 1) = α i * X i := fun i hi ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      simp only [R, Nat.add_sub_cancel]; rw [sum_Icc_succ_right (by omega)]; ring
    have hU_eq : ∀ T ≥ 1, X T * (∑ i ∈ Finset.Icc 1 T, α i) =
        R 1 * (X T / X 1) - R (T + 1) +
          X T * ∑ i ∈ Finset.Icc 2 T, R i * (1 / X i - 1 / X (i - 1)) := fun T hT ↦ by
      have hα_term : ∀ i ∈ Finset.Icc 1 T, α i = (R i - R (i + 1)) * (1 / X i) := fun i hi ↦ by
        have hi1 := (Finset.mem_Icc.mp hi).1
        rw [hR_diff i hi1]; field_simp [(hX_pos i hi1).ne']
      rw [Finset.sum_congr rfl hα_term, sum_Icc_abel_identity R X hT]
      field_simp [(hX_pos T hT).ne', (hX_pos 1 le_rfl).ne']
    have h_tail_zero : Tendsto
        (fun T : ℕ ↦ X T * ∑ i ∈ Finset.Icc 2 T, R i * (1 / X i - 1 / X (i - 1)))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hR_abs_zero : Tendsto (fun i ↦ |R i|) atTop (𝓝 0) := by simpa using hR_zero.abs
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp hR_abs_zero).2 (ε / 2) (half_pos hε))
      let T₀ : ℕ := max N₀ 2
      have hT₀_ge1 : 1 ≤ T₀ := le_trans (by decide : 1 ≤ 2) (le_max_right N₀ 2)
      have hR_le : ∀ i ≥ T₀, |R i| ≤ ε / 2 := fun i hi ↦ (hN₀ i ((le_max_left N₀ 2).trans hi)).le
      let C₀ : ℝ := ∑ i ∈ Finset.Icc 2 T₀, |R i| * (1 / X i - 1 / X (i - 1))
      have hinv_nonneg : ∀ i : ℕ, 2 ≤ i → 0 ≤ 1 / X i - 1 / X (i - 1) := fun i hi ↦
        sub_nonneg.mpr (one_div_le_one_div_of_le (hX_pos i (by omega))
          (hX_anti (show (1 : ℕ) ≤ i - 1 by omega) (show (1 : ℕ) ≤ i by omega) (Nat.sub_le i 1)))
      have hCX_zero : Tendsto (fun T : ℕ ↦ X T * C₀) atTop (𝓝 0) := by
        simpa using hX_zero.mul_const C₀
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp hCX_zero).2 (ε / 2) (half_pos hε))
      refine ⟨max T₀ N₁, fun T hT ↦ ?_⟩
      have hT_ge_T₀ : T₀ ≤ T := (le_max_left T₀ N₁).trans hT
      have hT_ge1 : 1 ≤ T := hT₀_ge1.trans hT_ge_T₀
      rw [Real.dist_eq, sub_zero]
      have hsplit : Finset.Icc 2 T = Finset.Icc 2 T₀ ∪ Finset.Icc (T₀ + 1) T := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 2 T₀) (Finset.Icc (T₀ + 1) T) :=
        Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by simp only [Finset.mem_Icc] at hi1 hi2; omega
      have htel := sum_Icc_sub_pred (fun k ↦ 1 / X k) hT₀_ge1 hT_ge_T₀
      have htail_le : |∑ i ∈ Finset.Icc 2 T, R i * (1 / X i - 1 / X (i - 1))| ≤
          C₀ + (ε / 2) * (1 / X T - 1 / X T₀) := by
        calc |∑ i ∈ Finset.Icc 2 T, R i * (1 / X i - 1 / X (i - 1))|
            ≤ ∑ i ∈ Finset.Icc 2 T, |R i * (1 / X i - 1 / X (i - 1))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.Icc 2 T, |R i| * (1 / X i - 1 / X (i - 1)) :=
              Finset.sum_congr rfl fun i hi ↦ by
                rw [abs_mul, abs_of_nonneg (hinv_nonneg i (Finset.mem_Icc.mp hi).1)]
          _ = C₀ + ∑ i ∈ Finset.Icc (T₀ + 1) T, |R i| * (1 / X i - 1 / X (i - 1)) := by
              rw [hsplit, Finset.sum_union hdisj]
          _ ≤ C₀ + ∑ i ∈ Finset.Icc (T₀ + 1) T, (ε / 2) * (1 / X i - 1 / X (i - 1)) :=
              add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ by
                have hi_b := Finset.mem_Icc.mp hi
                exact mul_le_mul_of_nonneg_right (hR_le i (by omega))
                  (hinv_nonneg i (le_trans (le_max_right N₀ 2) (by omega))))
          _ = C₀ + (ε / 2) * (1 / X T - 1 / X T₀) := by rw [← Finset.mul_sum, htel]
      have hXT_nonneg : 0 ≤ X T := hX_nonneg T hT_ge1
      calc |X T * ∑ i ∈ Finset.Icc 2 T, R i * (1 / X i - 1 / X (i - 1))|
          = X T * |∑ i ∈ Finset.Icc 2 T, R i * (1 / X i - 1 / X (i - 1))| := by
            rw [abs_mul, abs_of_nonneg hXT_nonneg]
        _ ≤ X T * (C₀ + (ε / 2) * (1 / X T - 1 / X T₀)) :=
            mul_le_mul_of_nonneg_left htail_le hXT_nonneg
        _ = X T * C₀ + (ε / 2) * (1 - X T / X T₀) := by
            field_simp [(hX_pos T hT_ge1).ne', (hX_pos T₀ hT₀_ge1).ne']
        _ ≤ X T * C₀ + ε / 2 := by nlinarith [div_nonneg hXT_nonneg (hX_pos T₀ hT₀_ge1).le]
        _ < ε := by linarith [hN₁ T ((le_max_right T₀ N₁).trans hT)]
    have h1_zero : Tendsto (fun T : ℕ ↦ R 1 * (X T / X 1)) atTop (𝓝 0) := by
      simpa using (hX_zero.div_const (X 1)).const_mul (R 1)
    have hcomb : Tendsto (fun T : ℕ ↦ R 1 * (X T / X 1) - R (T + 1) +
        X T * ∑ i ∈ Finset.Icc 2 T, R i * (1 / X i - 1 / X (i - 1))) atTop (𝓝 0) := by
      simpa using (h1_zero.sub ((tendsto_add_atTop_iff_nat 1).mpr hR_zero)).add h_tail_zero
    exact hcomb.congr' (by filter_upwards [eventually_ge_atTop 1] with T hT using (hU_eq T hT).symm)

/-- **Summation-by-parts rate lemma (`=o` form)**: if `X : ℕ → ℝ` is nonnegative on `[1, ∞)`,
nonincreasing on `[1, ∞)`, and converges to `0`, the weighted partial sums
`∑ t ∈ Finset.Icc 1 T, α t * X t` converge to a finite limit, and `∑ t ∈ Finset.Icc 1 T, α t ≠ 0`
eventually, then `X =o[atTop] (fun T ↦ 1 / ∑ t ∈ Finset.Icc 1 T, α t)`. -/
theorem isLittleO_inv_sum_Icc {X α : ℕ → ℝ} (hX_nonneg : ∀ t ≥ 1, 0 ≤ X t)
    (hX_anti : AntitoneOn X (Set.Ici 1)) (hX_zero : Tendsto X atTop (𝓝 0))
    (hsum_conv : ∃ S : ℝ, Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, α t * X t) atTop (𝓝 S))
    (hα_ne : ∀ᶠ T in atTop, ∑ t ∈ Finset.Icc 1 T, α t ≠ 0) :
    X =o[atTop] (fun T : ℕ ↦ 1 / ∑ t ∈ Finset.Icc 1 T, α t) := by
  rw [isLittleO_iff_tendsto']
  · refine (tendsto_mul_sum_Icc_zero hX_nonneg hX_anti hX_zero hsum_conv).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T _ using by rw [div_eq_mul_inv, one_div, inv_inv]
  · filter_upwards [hα_ne] with T hT h_inv
    exact absurd (inv_eq_zero.mp (one_div (∑ t ∈ Finset.Icc 1 T, α t) ▸ h_inv)) hT

/-- **Summation-by-parts rate lemma (summable series specialization)**: if `X : ℕ → ℝ` is
nonnegative on `[1, ∞)`, nonincreasing on `[1, ∞)`, and converges to `0`, the shifted product
sequence `t ↦ α (t + 1) * X (t + 1)` is summable, and `∑ t ∈ Finset.Icc 1 T, α t ≠ 0` eventually,
then `X =o[atTop] (fun T ↦ 1 / ∑ t ∈ Finset.Icc 1 T, α t)`. -/
theorem isLittleO_inv_sum_Icc_of_summable {X α : ℕ → ℝ} (hX_nonneg : ∀ t ≥ 1, 0 ≤ X t)
    (hX_anti : AntitoneOn X (Set.Ici 1)) (hX_zero : Tendsto X atTop (𝓝 0))
    (hsum : Summable (fun t : ℕ ↦ α (t + 1) * X (t + 1)))
    (hα_ne : ∀ᶠ T in atTop, ∑ t ∈ Finset.Icc 1 T, α t ≠ 0) :
    X =o[atTop] (fun T : ℕ ↦ 1 / ∑ t ∈ Finset.Icc 1 T, α t) :=
  isLittleO_inv_sum_Icc hX_nonneg hX_anti hX_zero
    ⟨∑' t : ℕ, α (t + 1) * X (t + 1),
      tendsto_sum_Icc_of_summable_add_one (g := fun t ↦ α t * X t) hsum⟩ hα_ne

/-! ### Riemann power-sum asymptotic equivalence and polynomial step-size schedules -/

private lemma hasDerivAt_rpow_one_sub_div {p x : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ (1 - p) / (1 - p)) (x ^ (-p)) x := by
  convert (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx.ne')).div_const (1 - p) using 1
  rw [show 1 - p - 1 = -p by ring]; field_simp [(sub_pos.mpr hp.2).ne']

private lemma rpow_one_sub_div_step_le_inv_rpow {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) :
    (((t + 1 : ℕ) : ℝ) ^ (1 - p) - (t : ℝ) ^ (1 - p)) / (1 - p) ≤ 1 / (t : ℝ) ^ p := by
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  let g : ℝ → ℝ := fun x ↦ x ^ (1 - p) / (1 - p)
  let B : ℝ → ℝ := fun x ↦ g (t : ℝ) + (1 / (t : ℝ) ^ p) * (x - (t : ℝ))
  have hB_deriv : ∀ x : ℝ, HasDerivAt B (1 / (t : ℝ) ^ p) x := fun x ↦ by
    have hlin := ((hasDerivAt_id x).sub_const (t : ℝ)).const_mul (1 / (t : ℝ) ^ p)
    rw [mul_one] at hlin; exact hlin.const_add (g (t : ℝ))
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun x hx ↦
      (hasDerivAt_rpow_one_sub_div hp (ht_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_rpow_one_sub_div hp (ht_pos.trans_le hx.1)).hasDerivWithinAt)
    (by dsimp [g, B]; linarith)
    (fun x _ ↦ (hB_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hB_deriv x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.rpow_neg (ht_pos.trans_le hx.1).le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos p) (Real.rpow_le_rpow ht_pos.le hx.1 hp.1.le))
    (Set.right_mem_Icc.mpr (show (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ t))
  dsimp only [g, B] at hle
  rw [show ((t + 1 : ℕ) : ℝ) - (t : ℝ) = 1 by push_cast; ring, mul_one] at hle
  linarith [sub_div (((t + 1 : ℕ) : ℝ) ^ (1 - p)) ((t : ℝ) ^ (1 - p)) (1 - p)]

private lemma inv_rpow_le_rpow_one_sub_div_step {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℕ} (ht : 2 ≤ t) :
    1 / (t : ℝ) ^ p ≤ ((t : ℝ) ^ (1 - p) - ((t - 1 : ℕ) : ℝ) ^ (1 - p)) / (1 - p) := by
  have htm1_pos : 0 < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let B : ℝ → ℝ := fun x ↦ x ^ (1 - p) / (1 - p)
  let f : ℝ → ℝ := fun x ↦ B ((t - 1 : ℕ) : ℝ) + (1 / (t : ℝ) ^ p) * (x - ((t - 1 : ℕ) : ℝ))
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (1 / (t : ℝ) ^ p) x := fun x ↦ by
    have hlin := ((hasDerivAt_id x).sub_const ((t - 1 : ℕ) : ℝ)).const_mul (1 / (t : ℝ) ^ p)
    rw [mul_one] at hlin; exact hlin.const_add (B ((t - 1 : ℕ) : ℝ))
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf_deriv x).hasDerivWithinAt) (by dsimp [f, B]; linarith)
    (fun x hx ↦
      (hasDerivAt_rpow_one_sub_div hp (htm1_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_rpow_one_sub_div hp (htm1_pos.trans_le hx.1)).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx_pos := htm1_pos.trans_le hx.1
      rw [Real.rpow_neg hx_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos p) (Real.rpow_le_rpow hx_pos.le hx.2.le hp.1.le))
    (Set.right_mem_Icc.mpr (by exact_mod_cast Nat.sub_le t 1))
  dsimp only [f, B] at hle
  rw [show (t : ℝ) - ((t - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
    mul_one] at hle
  linarith [sub_div ((t : ℝ) ^ (1 - p)) (((t - 1 : ℕ) : ℝ) ^ (1 - p)) (1 - p)]

/-- **Riemann power-sum asymptotic equivalence**: for every `p ∈ (0, 1)`, the one-indexed partial
sums `∑ t ∈ Finset.Icc 1 T, 1 / (t : ℝ) ^ p` are asymptotically equivalent as `T → ∞` to
`(T : ℝ) ^ (1 - p) / (1 - p)`. -/
theorem sum_Icc_one_div_rpow_isEquivalent {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ^ p) ~[atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ (1 - p) / (1 - p)) := by
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hlower : ∀ T : ℕ, 1 ≤ T →
      (((T + 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p) ≤
        ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ^ p := fun T _ ↦ by
    have hsum_le : ∑ t ∈ Finset.Icc 1 T,
        (((t + 1 : ℕ) : ℝ) ^ (1 - p) / (1 - p) - (t : ℝ) ^ (1 - p) / (1 - p)) ≤
        ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ^ p :=
      Finset.sum_le_sum fun t ht ↦ by
        rw [← sub_div]; exact rpow_one_sub_div_step_le_inv_rpow hp (Finset.mem_Icc.mp ht).1
    have htel := sum_Icc_telescope (fun t : ℕ ↦ (t : ℝ) ^ (1 - p) / (1 - p)) (by omega : 1 ≤ T + 1)
    simp only [Nat.cast_one, Real.one_rpow] at htel
    rwa [htel, ← sub_div] at hsum_le
  have hupper : ∀ T : ℕ, 1 ≤ T →
      ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ^ p ≤
        1 + ((T : ℝ) ^ (1 - p) - 1) / (1 - p) := by
    intro T hT
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
    induction k with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_right (by omega)]
      have hstep := inv_rpow_le_rpow_one_sub_div_step hp (t := m + 2) (by omega)
      rw [show m + 2 - 1 = m + 1 by omega] at hstep
      have hih := ih (by omega)
      have h_alg : 1 + ((((m + 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p)) +
          ((((m + 1 + 1 : ℕ) : ℝ) ^ (1 - p) - ((m + 1 : ℕ) : ℝ) ^ (1 - p)) / (1 - p)) =
          1 + ((((m + 1 + 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p)) := by
        field_simp [hp1.ne']; ring
      linarith
  apply isEquivalent_of_tendsto_one
  have hinv_rpow_zero : Tendsto (fun T : ℕ ↦ ((T : ℝ) ^ (1 - p))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hp1).comp tendsto_natCast_atTop_atTop)
  have h_one_add_inv : Tendsto (fun T : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (T : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_atTop_nhds_zero_nat
  have h_ratio_rpow : Tendsto (fun T : ℕ ↦ (((T + 1 : ℕ) : ℝ) / (T : ℝ)) ^ (1 - p))
      atTop (𝓝 1) := by
    have hcongr : (fun T : ℕ ↦ (((T + 1 : ℕ) : ℝ) / (T : ℝ)) ^ (1 - p)) =ᶠ[atTop]
        fun T : ℕ ↦ ((1 : ℝ) + (1 : ℝ) / (T : ℝ)) ^ (1 - p) := by
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      congr 1; push_cast; field_simp [hT0]
    refine Tendsto.congr' hcongr.symm ?_
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1 - p) (Or.inl one_ne_zero)).tendsto.comp h_one_add_inv
  have hlo_lim : Tendsto
      (fun T : ℕ ↦ (((T + 1 : ℕ) : ℝ) / (T : ℝ)) ^ (1 - p) - ((T : ℝ) ^ (1 - p))⁻¹)
      atTop (𝓝 1) := by simpa using h_ratio_rpow.sub hinv_rpow_zero
  have hhi_lim : Tendsto (fun T : ℕ ↦ (1 : ℝ) + (-p) * ((T : ℝ) ^ (1 - p))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hinv_rpow_zero.const_mul (-p))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hTrpow_pos : 0 < (T : ℝ) ^ (1 - p) := Real.rpow_pos_of_pos hT_pos (1 - p)
    have hdiv := div_le_div_of_nonneg_right (hlower T hT) (div_pos hTrpow_pos hp1).le
    have h_eq : ((((T + 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p)) /
        ((T : ℝ) ^ (1 - p) / (1 - p)) =
        (((T + 1 : ℕ) : ℝ) / (T : ℝ)) ^ (1 - p) - ((T : ℝ) ^ (1 - p))⁻¹ := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hT_pos.le]; field_simp [hp1.ne', hTrpow_pos.ne']
    simpa only [Pi.div_apply, h_eq] using hdiv
  · filter_upwards [eventually_ge_atTop 1] with T hT
    have hTrpow_pos : 0 < (T : ℝ) ^ (1 - p) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hT) (1 - p)
    have hdiv := div_le_div_of_nonneg_right (hupper T hT) (div_pos hTrpow_pos hp1).le
    have h_eq : (1 + ((T : ℝ) ^ (1 - p) - 1) / (1 - p)) /
        ((T : ℝ) ^ (1 - p) / (1 - p)) = (1 : ℝ) + (-p) * ((T : ℝ) ^ (1 - p))⁻¹ := by
      field_simp [hp1.ne', hTrpow_pos.ne']; ring
    simpa only [Pi.div_apply, h_eq] using hdiv

/-- For `ε ∈ (0, 1 / 2)` and any `α₀ : ℝ`, the polynomial step-size sequence
`t ↦ α₀ / (t + 1) ^ (1 / 2 + ε)` is square-summable. -/
theorem summable_sq_div_rpow_half_add (α₀ : ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Summable (fun t : ℕ ↦ (α₀ / ((t + 1 : ℕ) : ℝ) ^ (1 / 2 + ε)) ^ 2) := by
  have h1 : 1 < 1 + 2 * ε := by linarith [hε.1]
  have hp : Summable (fun t : ℕ ↦ 1 / ((t + 1 : ℕ) : ℝ) ^ (1 + 2 * ε)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr h1)
  refine (hp.mul_left (α₀ ^ 2)).congr fun t ↦ ?_
  rw [div_pow, ← Real.rpow_natCast (((t + 1 : ℕ) : ℝ) ^ (1 / 2 + ε)) 2,
    ← Real.rpow_mul (Nat.cast_nonneg _),
    show (1 / 2 + ε) * ((2 : ℕ) : ℝ) = 1 + 2 * ε by push_cast; ring, mul_one_div]

/-- For `0 < α₀` and `ε ∈ (0, 1 / 2)`, the polynomial step-size sequence
`t ↦ α₀ / (t + 1) ^ (1 / 2 + ε)` is not summable. -/
theorem not_summable_div_rpow_half_add {α₀ ε : ℝ} (hα₀ : 0 < α₀)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ¬ Summable (fun t : ℕ ↦ α₀ / ((t + 1 : ℕ) : ℝ) ^ (1 / 2 + ε)) := by
  intro hsum
  have hsum1 : Summable (fun t : ℕ ↦ 1 / ((t + 1 : ℕ) : ℝ) ^ (1 / 2 + ε)) :=
    (hsum.mul_left α₀⁻¹).congr fun t ↦ by field_simp [hα₀.ne']
  linarith [hε.2, Real.summable_one_div_nat_rpow.mp ((summable_nat_add_iff 1).mp hsum1)]

/-- Rate transfer for polynomial step sizes: if `X =o[atTop] (fun T ↦ 1 / ∑ t ∈ Icc 1 T, α t)` and
`α t = α₀ / t ^ (1 / 2 + ε)` for all `t ≥ 1` with `0 < α₀` and `ε ∈ (0, 1 / 2)`, then
`X =o[atTop] (fun T ↦ 1 / T ^ (1 / 2 - ε))`. -/
theorem isLittleO_rpow_of_isLittleO_inv_sum_Icc {X α : ℕ → ℝ} {α₀ ε : ℝ}
    (hα₀ : 0 < α₀) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ t ≥ 1, α t = α₀ / (t : ℝ) ^ (1 / 2 + ε))
    (hXo : X =o[atTop] (fun T : ℕ ↦ 1 / ∑ t ∈ Finset.Icc 1 T, α t)) :
    X =o[atTop] (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 / 2 - ε)) := by
  have hp : 1 / 2 + ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hequiv_base := sum_Icc_one_div_rpow_isEquivalent hp
  rw [show 1 - (1 / 2 + ε) = 1 / 2 - ε by ring] at hequiv_base
  have hsum_eq : (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, α t) =ᶠ[atTop]
      fun T : ℕ ↦ α₀ * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ^ (1 / 2 + ε) := by
    filter_upwards [eventually_ge_atTop 1] with T _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [hα t (Finset.mem_Icc.mp ht).1]; ring
  have hsum_equiv : (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, α t) ~[atTop]
      fun T : ℕ ↦ α₀ * ((T : ℝ) ^ (1 / 2 - ε) / (1 / 2 - ε)) :=
    hsum_eq.trans_isEquivalent ((IsEquivalent.refl (u := fun _ : ℕ ↦ α₀)).mul hequiv_base)
  have hne2 : 1 / 2 - ε ≠ 0 := by linarith [hε.2]
  have hinv_equiv : (fun T : ℕ ↦ 1 / ∑ t ∈ Finset.Icc 1 T, α t) ~[atTop]
      fun T : ℕ ↦ ((1 / 2 - ε) / α₀) * (1 / (T : ℝ) ^ (1 / 2 - ε)) := by
    refine (hsum_equiv.inv.congr_left <| Eventually.of_forall fun _ ↦ (one_div _).symm).congr_right
      (Eventually.of_forall fun T ↦ ?_)
    change (α₀ * ((T : ℝ) ^ (1 / 2 - ε) / (1 / 2 - ε)))⁻¹ =
      ((1 / 2 - ε) / α₀) * (1 / (T : ℝ) ^ (1 / 2 - ε))
    rw [mul_inv, inv_div, one_div, mul_comm α₀⁻¹]
    ring
  exact (isLittleO_const_mul_right_iff (div_ne_zero hne2 hα₀.ne')).mp
    (hXo.trans_isEquivalent hinv_equiv)

/-! ### Alber–Iusem–Solodov / Mairal deterministic sequence convergence lemma -/

/-- **Deterministic sequence convergence lemma** (Alber–Iusem–Solodov 1998; Mairal 2013): let
`a b : ℕ → ℝ` be nonnegative on `[1, ∞)` such that `∑_{t=1}^∞ a_t b_t < ∞`,
`∑_{t=1}^∞ a_t = ∞`, and there exists `K ≥ 0` with `|b (t + 1) - b t| ≤ K * a t` for all `t ≥ 1`.
Then `b t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_summable_mul_of_not_summable_of_abs_sub_le {a b : ℕ → ℝ}
    (ha_nonneg : ∀ t ≥ 1, 0 ≤ a t)
    (hb_nonneg : ∀ t ≥ 1, 0 ≤ b t)
    (hab_sum : Summable (fun t : ℕ ↦ a (t + 1) * b (t + 1)))
    (ha_div : ¬ Summable (fun t : ℕ ↦ a (t + 1)))
    (h_lip : ∃ K ≥ 0, ∀ t ≥ 1, |b (t + 1) - b t| ≤ K * a t) :
    Tendsto b atTop (𝓝 0) := by
  classical
  obtain ⟨K, hK0, hK⟩ := h_lip
  let K' : ℝ := K + 1
  have hK'_pos : 0 < K' := by linarith
  have hK'_lip : ∀ t ≥ 1, |b (t + 1) - b t| ≤ K' * a t := fun t ht ↦
    (hK t ht).trans (mul_le_mul_of_nonneg_right (by linarith [hK0]) (ha_nonneg t ht))
  have hex_small : ∀ n ≥ 1, ∀ δ > 0, ∃ m ≥ n, b m ≤ δ := by
    intro n hn δ hδ
    by_contra hno
    push Not at hno
    have hab_tail : Summable (fun k : ℕ ↦ a (n + k) * b (n + k)) := by
      have hshift : (fun k : ℕ ↦ a (n + k) * b (n + k)) =
          fun k : ℕ ↦ a ((k + (n - 1)) + 1) * b ((k + (n - 1)) + 1) :=
        funext fun k ↦ by
          have hk : n + k = k + (n - 1) + 1 := by omega
          rw [hk]
      exact hshift ▸ (summable_nat_add_iff (n - 1)).mpr hab_sum
    have ha_tail_sum : Summable (fun k : ℕ ↦ a (n + k)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ ha_nonneg (n + k) (by omega)) (fun k ↦ ?_)
        (hab_tail.mul_left δ⁻¹)
      have hbm : δ ≤ b (n + k) := (hno (n + k) (Nat.le_add_right n k)).le
      calc a (n + k) = δ⁻¹ * (a (n + k) * δ) := by field_simp [hδ.ne']
        _ ≤ δ⁻¹ * (a (n + k) * b (n + k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbm (ha_nonneg _ (by omega)))
              (inv_nonneg.mpr hδ.le)
    have hshift_a : (fun k : ℕ ↦ a (n + k)) = fun k : ℕ ↦ a ((k + (n - 1)) + 1) :=
      funext fun k ↦ by
        have hk : n + k = k + (n - 1) + 1 := by omega
        rw [hk]
    exact ha_div ((summable_nat_add_iff (n - 1)).mp (hshift_a ▸ ha_tail_sum))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_zero : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, a (k + N + 1) * b (k + N + 1)) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun t ↦ a (t + 1) * b (t + 1))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htail_zero).2 (ε ^ 2 / (8 * K')) (by positivity))
  refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb_nonneg n hn1)]
  by_cases hbn : b n ≤ ε / 2
  · linarith
  · push Not at hbn
    have hex : ∃ m, n ≤ m ∧ b m ≤ ε / 2 := hex_small n hn1 (ε / 2) (half_pos hε)
    have hm_spec : n ≤ Nat.find hex ∧ b (Nat.find hex) ≤ ε / 2 := Nat.find_spec hex
    have hnm_lt : n < Nat.find hex := by
      refine lt_of_le_of_ne hm_spec.1 fun h ↦ ?_
      have hbm : b n ≤ ε / 2 := by simpa [← h] using hm_spec.2
      linarith
    have hbi_gt : ∀ i ∈ Finset.Icc n (Nat.find hex - 1), ε / 2 < b i := fun i hi ↦
      lt_of_not_ge fun hle ↦
        Nat.find_min hex (by have := Finset.mem_Icc.mp hi; omega)
          ⟨(Finset.mem_Icc.mp hi).1, hle⟩
    have hfin_le_tail : ∑ i ∈ Finset.Icc n (Nat.find hex - 1), a i * b i ≤
        ∑' k : ℕ, a (k + (n - 1) + 1) * b (k + (n - 1) + 1) := by
      have hshift_eq : ∑ i ∈ Finset.Icc n (Nat.find hex - 1), a i * b i =
          ∑ k ∈ Finset.range (Nat.find hex - n), a (k + (n - 1) + 1) * b (k + (n - 1) + 1) := by
        refine Finset.sum_bij (fun i _ ↦ i - n)
          (fun i hi ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
          (fun k hk ↦ ⟨k + n, Finset.mem_Icc.mpr (by simp only [Finset.mem_range] at hk; omega),
            by omega⟩)
          fun i hi ↦ ?_
        simp only [Finset.mem_Icc] at hi
        have h_idx : i - n + (n - 1) + 1 = i := by omega
        rw [h_idx]
      rw [hshift_eq]
      have htail_summable : Summable (fun k : ℕ ↦ a (k + (n - 1) + 1) * b (k + (n - 1) + 1)) := by
        simpa only [add_assoc] using (summable_nat_add_iff (n - 1)).mpr hab_sum
      exact htail_summable.sum_le_tsum (Finset.range (Nat.find hex - n)) fun k _ ↦
        mul_nonneg (ha_nonneg _ (by omega)) (hb_nonneg _ (by omega))
    have hdiff_le : |b (Nat.find hex) - b n| ≤ ε / 4 := by
      have htel := sum_Icc_telescope b (a := n) (b := Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] at htel
      calc |b (Nat.find hex) - b n|
          = |∑ i ∈ Finset.Icc n (Nat.find hex - 1), (b (i + 1) - b i)| := by rw [htel]
        _ ≤ ∑ i ∈ Finset.Icc n (Nat.find hex - 1), |b (i + 1) - b i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Icc n (Nat.find hex - 1), K' * a i :=
            Finset.sum_le_sum fun i hi ↦ hK'_lip i (hn1.trans (Finset.mem_Icc.mp hi).1)
        _ = K' * ∑ i ∈ Finset.Icc n (Nat.find hex - 1), a i := (Finset.mul_sum _ _ _).symm
        _ ≤ K' * ∑ i ∈ Finset.Icc n (Nat.find hex - 1), (2 / ε) * (a i * b i) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) hK'_pos.le
            have h1 := mul_le_mul_of_nonneg_left (hbi_gt i hi).le
              (ha_nonneg i (hn1.trans (Finset.mem_Icc.mp hi).1))
            calc a i = (2 / ε) * (a i * (ε / 2)) := by field_simp [hε.ne']
              _ ≤ (2 / ε) * (a i * b i) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * K' / ε) * ∑ i ∈ Finset.Icc n (Nat.find hex - 1), a i * b i := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (2 * K' / ε) * ∑' k : ℕ, a (k + (n - 1) + 1) * b (k + (n - 1) + 1) :=
            mul_le_mul_of_nonneg_left hfin_le_tail (by positivity)
        _ ≤ (2 * K' / ε) * (ε ^ 2 / (8 * K')) :=
            mul_le_mul_of_nonneg_left (hN₀ (n - 1) (by omega)).le (by positivity)
        _ = ε / 4 := by field_simp [hε.ne', hK'_pos.ne']; ring
    have hbn_le : b n - b (Nat.find hex) ≤ ε / 4 :=
      (le_abs_self (b n - b (Nat.find hex))).trans (by rwa [abs_sub_comm])
    linarith [hm_spec.2]

/-! ### Polynomial almost-sure rate for stochastic conditional-expectation recursions -/

private def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : MeasureTheory.Filtration ℕ mΩ) (t₀ : ℕ) : MeasureTheory.Filtration ℕ mΩ where
  seq k := ℱ (t₀ + k)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij t₀)
  le' k := ℱ.le (t₀ + k)

/-- **Polynomial almost-sure rate for stochastic conditional-expectation recursions**:
let `(Y_t)_{t ≥ 1}` be an adapted integrable almost-everywhere nonnegative sequence of random
variables on a finite measure space `(Ω, mΩ, P)` satisfying
`P[Y (t + 1) | ℱ t] ≤ᵐ[P] (1 - c₁ * α t) * Y t + c₂ * (α t) ^ 2` for all `t ≥ 1`, where
`c₁, c₂ > 0`, `β ∈ (0, 1 / 2)`, `α t ≥ 0` for `t ≥ 1`, and
`α =Θ[atTop] (fun t ↦ 1 / (t : ℝ) ^ (1 - β))`. Then for every `ε ∈ (2 * β, 1)`, almost surely
`(fun t ↦ Y t ω) =o[atTop] (fun t ↦ 1 / (t : ℝ) ^ (1 - ε))`. -/
theorem ae_isLittleO_rpow_of_condExp_rec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure P]
    (ℱ : MeasureTheory.Filtration ℕ mΩ) (Y : ℕ → Ω → ℝ) (α : ℕ → ℝ) (β c₁ c₂ : ℝ)
    (hAdapted : ∀ t ≥ 1, StronglyMeasurable[ℱ t] (Y t))
    (hInt : ∀ t ≥ 1, MeasureTheory.Integrable (Y t) P)
    (hNonneg : ∀ t ≥ 1, 0 ≤ᵐ[P] Y t)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t)
    (hα_theta : α =Θ[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - β)))
    (hRec : ∀ t ≥ 1, P[Y (t + 1) | ℱ t] ≤ᵐ[P] fun ω ↦ (1 - c₁ * α t) * Y t ω + c₂ * (α t) ^ 2)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (2 * β) 1) :
    ∀ᵐ ω ∂P, (fun t : ℕ ↦ Y t ω) =o[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - ε)) := by
  let r : ℝ := 1 - ε
  have hr_pos : 0 < r := sub_pos.mpr hε.2
  have hr_lt_one : r < 1 := by linarith [hβ.1, hε.1]
  have h1mβ_pos : 0 < 1 - β := by linarith [hβ.2]
  obtain ⟨C_hi, hC_hi_pos, h_upper⟩ := hα_theta.1.exists_pos
  obtain ⟨C_lo_inv, hC_lo_inv_pos, h_lower⟩ := hα_theta.2.exists_pos
  rw [isBigOWith_iff] at h_upper h_lower
  let c_lo : ℝ := C_lo_inv⁻¹
  have hc_lo_pos : 0 < c_lo := inv_pos.mpr hC_lo_inv_pos
  have hα_bounds_ev : ∀ᶠ t : ℕ in atTop,
      c_lo / (t : ℝ) ^ (1 - β) ≤ α t ∧ α t ≤ C_hi / (t : ℝ) ^ (1 - β) := by
    filter_upwards [eventually_ge_atTop 1, h_upper, h_lower] with t ht hup hlo
    have hrpow_pos : 0 < (t : ℝ) ^ (1 - β) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) (1 - β)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hα_nonneg t ht),
      abs_of_pos (one_div_pos.mpr hrpow_pos)] at hup hlo
    refine ⟨?_, by simpa only [div_eq_mul_inv, one_mul] using hup⟩
    have h1 : (1 / (t : ℝ) ^ (1 - β)) / C_lo_inv ≤ α t :=
      (div_le_iff₀ hC_lo_inv_pos).mpr (by linarith)
    simpa only [c_lo, div_eq_mul_inv, mul_comm, mul_assoc, one_mul] using h1
  have hα_small_ev : ∀ᶠ t : ℕ in atTop, c₁ * α t ≤ 1 / 2 := by
    have h_t_neg : Tendsto (fun t : ℕ ↦ c₁ * (C_hi / (t : ℝ) ^ (1 - β))) atTop (𝓝 0) := by
      have h_atTop := (tendsto_rpow_atTop h1mβ_pos).comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero.comp h_atTop).const_mul C_hi).const_mul c₁
    filter_upwards [hα_bounds_ev, (tendsto_order.mp h_t_neg).2 (1 / 2) (by positivity)] with t hbd h
    exact (mul_le_mul_of_nonneg_left hbd.2 hc₁.le).trans h.le
  have h_inv_le_α_ev : ∀ᶠ t : ℕ in atTop, 1 / (t : ℝ) ≤ (c₁ / 2) * α t := by
    have h_rpow_β : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ β) atTop atTop :=
      (tendsto_rpow_atTop hβ.1).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, hα_bounds_ev,
      h_rpow_β.eventually_ge_atTop (2 / (c₁ * c_lo))] with t ht hbd hge
    have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
    have hrpow_pos : 0 < (t : ℝ) ^ (1 - β) := Real.rpow_pos_of_pos ht_pos (1 - β)
    have hprod_rpow : (t : ℝ) ^ (1 - β) * (t : ℝ) ^ β = (t : ℝ) := by
      rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
    have h1 : 1 / (t : ℝ) ≤ (c₁ / 2) * (c_lo / (t : ℝ) ^ (1 - β)) := by
      rw [div_le_iff₀ ht_pos]
      have h2 := (div_le_iff₀ (mul_pos hc₁ hc_lo_pos)).mp hge
      calc (1 : ℝ) ≤ (c₁ * c_lo / 2) * (t : ℝ) ^ β := by nlinarith
        _ = (c₁ / 2) * (c_lo / (t : ℝ) ^ (1 - β)) * ((t : ℝ) ^ (1 - β) * (t : ℝ) ^ β) := by
            field_simp [hrpow_pos.ne']
        _ = (c₁ / 2) * (c_lo / (t : ℝ) ^ (1 - β)) * (t : ℝ) := by rw [hprod_rpow]
    exact h1.trans (mul_le_mul_of_nonneg_left hbd.1 (by positivity))
  obtain ⟨t₀, ht₀_all⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hα_bounds_ev.and (hα_small_ev.and h_inv_le_α_ev)))
  let Ypos : ℕ → Ω → ℝ := fun t ω ↦ max (Y t ω) 0
  have hYpos_nonneg : ∀ t ω, 0 ≤ Ypos t ω := fun _ _ ↦ le_max_right _ _
  have hYpos_ae_eq : ∀ t ≥ 1, Ypos t =ᵐ[P] Y t := fun t ht ↦ by
    filter_upwards [hNonneg t ht] with ω hω using max_eq_left hω
  let Z : ℕ → Ω → ℝ := fun t ω ↦ (t : ℝ) ^ r * Ypos t ω
  let ξ : ℕ → ℝ := fun t ↦ c₂ * ((t + 1 : ℕ) : ℝ) ^ r * (α t) ^ 2
  have hZ_nonneg : ∀ t ω, 0 ≤ Z t ω := fun t ω ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg t) r) (hYpos_nonneg t ω)
  have hZ_adp : ∀ t ≥ 1, StronglyMeasurable[ℱ t] (Z t) := fun t ht ↦
    MeasureTheory.stronglyMeasurable_const.mul
      (@MeasureTheory.StronglyMeasurable.sup _ _ _ _ (ℱ t) _ _ _
        (hAdapted t ht) MeasureTheory.stronglyMeasurable_const)
  have hZ_int : ∀ t ≥ 1, MeasureTheory.Integrable (Z t) P := fun t ht ↦
    ((hInt t ht).congr (hYpos_ae_eq t ht).symm).const_mul ((t : ℝ) ^ r)
  have hξ_nonneg : ∀ t, 0 ≤ ξ t := fun t ↦ by dsimp [ξ]; positivity
  have hZ_step : ∀ t ≥ t₀,
      P[Z (t + 1) | ℱ t] ≤ᵐ[P] fun ω ↦ (1 - (c₁ / 2) * α t) * Z t ω + ξ t := by
    intro t ht
    obtain ⟨ht1, _, hc1α, hinv_α⟩ := ht₀_all t ht
    have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht1
    have h_ratio : (((t + 1 : ℕ) : ℝ) / (t : ℝ)) ^ r ≤ 1 + (c₁ / 2) * α t := by
      have hdiv_eq : ((t + 1 : ℕ) : ℝ) / (t : ℝ) = 1 + 1 / (t : ℝ) := by
        push_cast; field_simp [ht_pos.ne']
      rw [hdiv_eq]
      have hge1 : 1 ≤ 1 + 1 / (t : ℝ) := le_add_of_nonneg_right (by positivity)
      calc (1 + 1 / (t : ℝ)) ^ r
          ≤ (1 + 1 / (t : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hr_lt_one.le
        _ = 1 + 1 / (t : ℝ) := Real.rpow_one _
        _ ≤ 1 + (c₁ / 2) * α t := add_le_add le_rfl hinv_α
    have h_factor : ((t + 1 : ℕ) : ℝ) ^ r * (1 - c₁ * α t) ≤
        (1 - (c₁ / 2) * α t) * (t : ℝ) ^ r := by
      have hprod_le : (1 + (c₁ / 2) * α t) * (1 - c₁ * α t) ≤ 1 - (c₁ / 2) * α t := by
        nlinarith [sq_nonneg (c₁ * α t)]
      have hmul_rpow : ((t + 1 : ℕ) : ℝ) ^ r =
          (((t + 1 : ℕ) : ℝ) / (t : ℝ)) ^ r * (t : ℝ) ^ r := by
        rw [Real.div_rpow (Nat.cast_nonneg _) ht_pos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht_pos r).ne']
      rw [hmul_rpow]
      calc (((t + 1 : ℕ) : ℝ) / (t : ℝ)) ^ r * (t : ℝ) ^ r * (1 - c₁ * α t)
          = ((((t + 1 : ℕ) : ℝ) / (t : ℝ)) ^ r * (1 - c₁ * α t)) * (t : ℝ) ^ r := by ring
        _ ≤ ((1 + (c₁ / 2) * α t) * (1 - c₁ * α t)) * (t : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_ratio (by linarith))
              (Real.rpow_nonneg ht_pos.le r)
        _ ≤ (1 - (c₁ / 2) * α t) * (t : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg ht_pos.le r)
    have hcond_smul : P[Z (t + 1) | ℱ t] =ᵐ[P]
        fun ω ↦ ((t + 1 : ℕ) : ℝ) ^ r * P[Y (t + 1) | ℱ t] ω := by
      have hZ_eq : Z (t + 1) = (((t + 1 : ℕ) : ℝ) ^ r) • Ypos (t + 1) := rfl
      rw [hZ_eq]
      filter_upwards [MeasureTheory.condExp_smul (μ := P)
          (((t + 1 : ℕ) : ℝ) ^ r) (Ypos (t + 1)) (ℱ t),
        MeasureTheory.condExp_congr_ae (μ := P) (m := ℱ t)
          (hYpos_ae_eq (t + 1) (by omega))] with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [h1, h2]
    filter_upwards [hcond_smul, hRec t ht1, hYpos_ae_eq t ht1] with ω hcs hrω hYtω
    rw [hcs]
    have h1 : ((t + 1 : ℕ) : ℝ) ^ r * P[Y (t + 1) | ℱ t] ω ≤
        ((t + 1 : ℕ) : ℝ) ^ r * ((1 - c₁ * α t) * Ypos t ω + c₂ * (α t) ^ 2) := by
      rw [hYtω]; exact mul_le_mul_of_nonneg_left hrω (Real.rpow_nonneg (Nat.cast_nonneg _) r)
    have h3 : (((t + 1 : ℕ) : ℝ) ^ r * (1 - c₁ * α t)) * Ypos t ω + ξ t ≤
        ((1 - (c₁ / 2) * α t) * (t : ℝ) ^ r) * Ypos t ω + ξ t :=
      add_le_add (mul_le_mul_of_nonneg_right h_factor (hYpos_nonneg t ω)) le_rfl
    dsimp [Z, ξ] at h3 ⊢
    linarith
  have hξ_sum : Summable (fun k : ℕ ↦ ξ (k + t₀)) := by
    let q : ℝ := 2 * (1 - β) - r
    have hq_gt_one : 1 < q := by dsimp [q, r]; linarith [hε.1]
    have hp_sum : Summable (fun k : ℕ ↦ 1 / ((k + t₀ : ℕ) : ℝ) ^ q) :=
      (summable_nat_add_iff t₀).mpr ((Real.summable_one_div_nat_rpow (p := q)).mpr hq_gt_one)
    refine Summable.of_nonneg_of_le (fun k ↦ hξ_nonneg (k + t₀)) (fun k ↦ ?_)
      (hp_sum.mul_left (c₂ * (2 : ℝ) ^ r * C_hi ^ 2))
    obtain ⟨htk1, hbd, _, _⟩ := ht₀_all (k + t₀) (Nat.le_add_left t₀ k)
    have htk_pos : 0 < ((k + t₀ : ℕ) : ℝ) := Nat.cast_pos.mpr htk1
    have h2le : ((k + t₀ + 1 : ℕ) : ℝ) ≤ 2 * ((k + t₀ : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((k + t₀ : ℕ) : ℝ) := Nat.one_le_cast.mpr htk1
      rw [Nat.cast_add ((k + t₀) : ℕ) 1, Nat.cast_one]; linarith
    have hrpow_le : ((k + t₀ + 1 : ℕ) : ℝ) ^ r ≤ (2 : ℝ) ^ r * ((k + t₀ : ℕ) : ℝ) ^ r :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) h2le hr_pos.le).trans_eq
        (Real.mul_rpow zero_le_two htk_pos.le)
    have hα_sq_le : (α (k + t₀)) ^ 2 ≤ C_hi ^ 2 / ((k + t₀ : ℕ) : ℝ) ^ (2 * (1 - β)) := by
      have hsq := pow_le_pow_left₀ (hα_nonneg _ htk1) hbd.2 2
      rw [div_pow, ← Real.rpow_natCast (((k + t₀ : ℕ) : ℝ) ^ (1 - β)) 2,
        ← Real.rpow_mul htk_pos.le, show (1 - β) * ((2 : ℕ) : ℝ) = 2 * (1 - β) by push_cast; ring]
        at hsq
      exact hsq
    have hrpow_div : ((k + t₀ : ℕ) : ℝ) ^ r / ((k + t₀ : ℕ) : ℝ) ^ (2 * (1 - β)) =
        1 / ((k + t₀ : ℕ) : ℝ) ^ q := by
      have hmul : ((k + t₀ : ℕ) : ℝ) ^ r * ((k + t₀ : ℕ) : ℝ) ^ q =
          ((k + t₀ : ℕ) : ℝ) ^ (2 * (1 - β)) := by
        rw [← Real.rpow_add htk_pos]
        congr 1; dsimp [q]; ring
      have hpos1 := (Real.rpow_pos_of_pos htk_pos (2 * (1 - β))).ne'
      have hpos2 := (Real.rpow_pos_of_pos htk_pos q).ne'
      exact (div_eq_div_iff hpos1 hpos2).mpr (by linarith)
    calc ξ (k + t₀)
        ≤ c₂ * ((2 : ℝ) ^ r * ((k + t₀ : ℕ) : ℝ) ^ r) *
            (C_hi ^ 2 / ((k + t₀ : ℕ) : ℝ) ^ (2 * (1 - β))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hc₂.le) hα_sq_le (sq_nonneg _)
            (by positivity)
      _ = (c₂ * (2 : ℝ) ^ r * C_hi ^ 2) * (1 / ((k + t₀ : ℕ) : ℝ) ^ q) := by
          rw [← hrpow_div]; ring
  have hα_not_sum : ¬ Summable (fun k : ℕ ↦ α (k + t₀)) := by
    intro hsum
    have hp_sum : Summable (fun k : ℕ ↦ 1 / ((k + t₀ : ℕ) : ℝ) ^ (1 - β)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (hsum.mul_left c_lo⁻¹)
      obtain ⟨_, hbd, _, _⟩ := ht₀_all (k + t₀) (Nat.le_add_left t₀ k)
      calc 1 / ((k + t₀ : ℕ) : ℝ) ^ (1 - β)
          = c_lo⁻¹ * (c_lo / ((k + t₀ : ℕ) : ℝ) ^ (1 - β)) := by field_simp [hc_lo_pos.ne']
        _ ≤ c_lo⁻¹ * α (k + t₀) := mul_le_mul_of_nonneg_left hbd.1 (inv_nonneg.mpr hc_lo_pos.le)
    have hgt1 : 1 < 1 - β :=
      (Real.summable_one_div_nat_rpow (p := 1 - β)).mp ((summable_nat_add_iff t₀).mp hp_sum)
    linarith [hβ.1]
  have hξ_sum' : Summable (fun k : ℕ ↦ ξ (t₀ + k)) :=
    hξ_sum.congr fun k ↦ by rw [add_comm]
  let ℱ' : MeasureTheory.Filtration ℕ mΩ := shiftFiltration ℱ t₀
  let V : ℕ → Ω → ℝ := fun k ω ↦ Z (t₀ + k) ω
  let D : ℕ → Ω → ℝ := fun k ω ↦ (c₁ / 2) * α (t₀ + k) * V k ω
  let ξ' : ℕ → Ω → ℝ := fun k _ ↦ ξ (t₀ + k)
  have ht₀_ge1 : 1 ≤ t₀ := (ht₀_all t₀ le_rfl).1
  have hRS : MeasureTheory.IsAlmostSupermartingale V 0 D ξ' ℱ' P := by
    refine MeasureTheory.isAlmostSupermartingale_iff.mpr ⟨fun k ↦ hZ_adp (t₀ + k) (by omega),
      MeasureTheory.stronglyAdapted_zero ℝ ℱ',
      fun k ↦ MeasureTheory.stronglyMeasurable_const.mul (hZ_adp (t₀ + k) (by omega)),
      fun _ ↦ MeasureTheory.stronglyMeasurable_const,
      fun k ↦ hZ_int (t₀ + k) (by omega),
      fun k ↦ Eventually.of_forall (hZ_nonneg (t₀ + k)),
      fun _ ↦ EventuallyLE.rfl,
      fun k ↦ Eventually.of_forall fun ω ↦
        mul_nonneg (mul_nonneg (by positivity) (hα_nonneg (t₀ + k) (by omega)))
          (hZ_nonneg (t₀ + k) ω),
      fun k ↦ Eventually.of_forall fun _ ↦ hξ_nonneg (t₀ + k), fun k ↦ ?_⟩
    have hV_succ : V (k + 1) = Z (t₀ + k + 1) := by
      ext ω; dsimp [V]; rw [Nat.add_assoc]
    have hℱ'_eq : ℱ' k = ℱ (t₀ + k) := rfl
    rw [hV_succ, hℱ'_eq]
    filter_upwards [hZ_step (t₀ + k) (Nat.le_add_right t₀ k)] with ω hle
    dsimp [V, D, ξ']
    linarith
  obtain ⟨hD_ae, hV_ae⟩ := hRS.ae_summable_and_exists_tendsto
    (Eventually.of_forall fun _ ↦ summable_zero)
    (Eventually.of_forall fun _ ↦ hξ_sum')
  have hYpos_all : ∀ᵐ ω ∂P, ∀ t : ℕ, 1 ≤ t → Ypos t ω = Y t ω :=
    MeasureTheory.ae_all_iff.mpr fun t : ℕ ↦
      if ht : 1 ≤ t then (hYpos_ae_eq t ht).mono fun _ h ↦ fun _ ↦ h
      else Eventually.of_forall fun _ h ↦ absurd h ht
  filter_upwards [hV_ae, hD_ae, hYpos_all] with ω ⟨z, hz0, hz⟩ hDω hYeq
  have hsumω : Summable (fun k : ℕ ↦ α (k + t₀) * Z (k + t₀) ω) := by
    refine (hDω.mul_left (c₁ / 2)⁻¹).congr fun k ↦ ?_
    dsimp [D, V]
    rw [add_comm t₀ k]
    have hc_ne : c₁ / 2 ≠ 0 := by positivity
    field_simp [hc_ne]
  have hz_eq_zero : z = 0 := by
    by_contra hz_ne
    have hz_pos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz_ne)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hz).1 (z / 2) (half_lt_self hz_pos))
    have hα_tail_sum : Summable (fun j : ℕ ↦ α ((j + K₀) + t₀)) := by
      have hαZ_tail : Summable (fun j : ℕ ↦ α ((j + K₀) + t₀) * Z ((j + K₀) + t₀) ω) :=
        (summable_nat_add_iff K₀).mpr hsumω
      refine Summable.of_nonneg_of_le (fun _ ↦ hα_nonneg _ (by omega)) (fun j ↦ ?_)
        (hαZ_tail.mul_left (2 / z))
      have hZ_gt : z / 2 ≤ Z ((j + K₀) + t₀) ω := by
        rw [add_comm (j + K₀) t₀]
        exact (hK₀ (j + K₀) (Nat.le_add_left K₀ j)).le
      calc α ((j + K₀) + t₀)
          = (2 / z) * (α ((j + K₀) + t₀) * (z / 2)) := by field_simp [hz_pos.ne']
        _ ≤ (2 / z) * (α ((j + K₀) + t₀) * Z ((j + K₀) + t₀) ω) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ_gt (hα_nonneg _ (by omega)))
              (by positivity)
    exact hα_not_sum ((summable_nat_add_iff K₀).mp hα_tail_sum)
  subst hz_eq_zero
  have hZ_zero : Tendsto (fun t : ℕ ↦ Z t ω) atTop (𝓝 0) := by
    have hshift : (fun k : ℕ ↦ Z (k + t₀) ω) = fun k : ℕ ↦ Z (t₀ + k) ω :=
      funext fun k ↦ by rw [add_comm]
    exact (tendsto_add_atTop_iff_nat t₀).mp (hshift ▸ hz)
  have htrY_zero : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ r * Y t ω) atTop (𝓝 0) := by
    refine hZ_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    dsimp [Z]; rw [hYeq t ht]
  rw [isLittleO_iff_tendsto']
  · refine htrY_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t _
    dsimp [r]; rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]
  · filter_upwards [eventually_ge_atTop 1] with t ht h_zero
    exact absurd h_zero
      (one_div_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) (1 - ε)).ne')

/-- Deterministic witness sequence for the `O(1 / t ^ (1 - β))` sharpness counterexample:
`Y_0 = 1`, `Y_1 = 1`, and `Y_{t+1} = (1 - 2^{-(t+1)}) Y_t` for `t ≥ 1`. -/
noncomputable def lemma4CounterexampleSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | t + 2 => (1 - (2⁻¹ : ℝ) ^ (t + 2)) * lemma4CounterexampleSeq (t + 1)

private lemma lemma4CounterexampleSeq_succ {t : ℕ} (ht : 1 ≤ t) :
    lemma4CounterexampleSeq (t + 1) =
      (1 - (2⁻¹ : ℝ) ^ (t + 1)) * lemma4CounterexampleSeq t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rfl

private lemma half_add_inv_two_pow_le_lemma4CounterexampleSeq {t : ℕ} (ht : 1 ≤ t) :
    (1 / 2 : ℝ) + (2⁻¹ : ℝ) ^ t ≤ lemma4CounterexampleSeq t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  induction k with
  | zero => change (1 / 2 : ℝ) + (2⁻¹ : ℝ) ^ 1 ≤ 1; norm_num
  | succ m ih =>
    change (1 / 2 : ℝ) + (2⁻¹ : ℝ) ^ (m + 2) ≤
      (1 - (2⁻¹ : ℝ) ^ (m + 2)) * lemma4CounterexampleSeq (m + 1)
    let u : ℝ := (2⁻¹ : ℝ) ^ (m + 1)
    have hu_le : u ≤ 1 / 2 := by
      dsimp [u]
      calc (2⁻¹ : ℝ) ^ (m + 1) = (2⁻¹ : ℝ) ^ m * (1 / 2) := by rw [pow_succ]; norm_num
        _ ≤ 1 * (1 / 2) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ = 1 / 2 := one_mul _
    rw [show (2⁻¹ : ℝ) ^ (m + 2) = u / 2 by dsimp [u]; rw [pow_succ']; ring]
    calc (1 / 2 : ℝ) + u / 2
        ≤ (1 / 2 : ℝ) + u / 2 + (1 / 4 : ℝ) * u - (1 / 2 : ℝ) * u ^ 2 := by
          nlinarith [show 0 ≤ u by dsimp [u]; positivity]
      _ = (1 - u / 2) * ((1 / 2 : ℝ) + u) := by ring
      _ ≤ (1 - u / 2) * lemma4CounterexampleSeq (m + 1) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)

/-- **Counterexample to the unguarded `O(1 / t ^ (1 - β))` formulation**: on any probability
space `(Ω, P)`, taking `β = 1 / 4`, `ε = 3 / 4`, `c₁ = c₂ = 1`, the summable positive step-size
schedule `α t = 2⁻¹ ^ (t + 1)`, and the constant-in-`ω` sequence `Y t ω = lemma4CounterexampleSeq t`
adapted to the constant filtration `ℱ = Filtration.const ℕ mΩ le_rfl`, all hypotheses of the
literal `O(1 / t ^ (1 - β))` statement hold, yet `Y t ω ≥ 1 / 2 + 2⁻¹ ^ t` for all `t ≥ 1` and
every `ω : Ω`, so `(fun t ↦ Y t ω) =o[atTop] (fun t ↦ 1 / (t : ℝ) ^ (1 - ε))` fails everywhere
and does not hold `P`-almost everywhere. -/
theorem not_ae_isLittleO_of_bigO_only_lemma4 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] :
    let β : ℝ := 1 / 4
    let ε : ℝ := 3 / 4
    let c₁ : ℝ := 1
    let c₂ : ℝ := 1
    let α : ℕ → ℝ := fun t ↦ (2⁻¹ : ℝ) ^ (t + 1)
    let ℱ : MeasureTheory.Filtration ℕ mΩ := MeasureTheory.Filtration.const ℕ mΩ le_rfl
    let Y : ℕ → Ω → ℝ := fun t _ ↦ lemma4CounterexampleSeq t
    β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ ε ∈ Set.Ioo (2 * β) 1 ∧ (∀ t ≥ 1, 0 < α t) ∧
      α =O[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - β)) ∧
      (∀ t ≥ 1, StronglyMeasurable[ℱ t] (Y t)) ∧ (∀ t ≥ 1, MeasureTheory.Integrable (Y t) P) ∧
      (∀ t ≥ 1, 0 ≤ᵐ[P] Y t) ∧
      (∀ t ≥ 1, P[Y (t + 1) | ℱ t] ≤ᵐ[P] fun ω ↦ (1 - c₁ * α t) * Y t ω + c₂ * (α t) ^ 2) ∧
      (∀ t ≥ 1, ∀ ω : Ω, (1 / 2 : ℝ) + (2⁻¹ : ℝ) ^ t ≤ Y t ω) ∧
      (∀ ω : Ω, ¬ ((fun t : ℕ ↦ Y t ω) =o[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - ε)))) ∧
      ¬ (∀ᵐ ω ∂P, (fun t : ℕ ↦ Y t ω) =o[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - ε))) := by
  intro β ε c₁ c₂ α ℱ Y
  have hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2) := by dsimp [β]; constructor <;> norm_num
  have hε : ε ∈ Set.Ioo (2 * β) 1 := by dsimp [β, ε]; constructor <;> norm_num
  have hα_pos : ∀ t ≥ 1, 0 < α t := fun _ _ ↦ by dsimp [α]; positivity
  have hα_bigO : α =O[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - β)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (hα_pos t ht), Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (Real.rpow_pos_of_pos ht_pos _)),
      show α t = 1 / (2 : ℝ) ^ (t + 1) by dsimp [α]; rw [inv_pow, one_div]]
    have ht_le_pow : (t : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
      exact_mod_cast ((Nat.lt_pow_self (by norm_num : 1 < 2)).trans
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self t))).le
    have hrpow_le : (t : ℝ) ^ (1 - β) ≤ (t : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr ht)
        (by dsimp [β]; norm_num : 1 - β ≤ (1 : ℝ))
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht_pos _) (hrpow_le.trans ht_le_pow)
  have hY_lower : ∀ t ≥ 1, ∀ ω : Ω, (1 / 2 : ℝ) + (2⁻¹ : ℝ) ^ t ≤ Y t ω :=
    fun _ ht _ ↦ half_add_inv_two_pow_le_lemma4CounterexampleSeq ht
  have hY_nonneg : ∀ t ≥ 1, 0 ≤ᵐ[P] Y t := fun t ht ↦
    Eventually.of_forall fun ω ↦ by
      simp only [Pi.zero_apply]
      linarith [hY_lower t ht ω, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) t]
  have hY_rec : ∀ t ≥ 1,
      P[Y (t + 1) | ℱ t] ≤ᵐ[P] fun ω ↦ (1 - c₁ * α t) * Y t ω + c₂ * (α t) ^ 2 := fun t ht ↦ by
    rw [MeasureTheory.condExp_const (ℱ.le t) (lemma4CounterexampleSeq (t + 1))]
    refine Eventually.of_forall fun _ ↦ ?_
    dsimp [Y, c₁, c₂, α]; rw [lemma4CounterexampleSeq_succ ht, one_mul, one_mul]
    linarith [sq_nonneg ((2⁻¹ : ℝ) ^ (t + 1))]
  have hY_not_o : ∀ ω : Ω,
      ¬ ((fun t : ℕ ↦ Y t ω) =o[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - ε))) := fun ω ho ↦ by
    have h_inv_zero : Tendsto (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - ε)) atTop (𝓝 0) := by
      have hatTop := (tendsto_rpow_atTop (show 0 < 1 - ε by dsimp [ε]; norm_num)).comp
        tendsto_natCast_atTop_atTop
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hatTop
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp (ho.trans_tendsto h_inv_zero)).2 (1 / 2) (by norm_num))
    linarith [hN (max N 1) (le_max_left N 1), hY_lower (max N 1) (le_max_right N 1) ω,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (max N 1)]
  have hY_not_ae_o :
      ¬ (∀ᵐ ω ∂P, (fun t : ℕ ↦ Y t ω) =o[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - ε))) := fun hae ↦ by
    have hbot : ∀ᵐ ω ∂P, False := hae.mono fun ω hω ↦ hY_not_o ω hω
    rw [eventually_false_iff_eq_bot, MeasureTheory.ae_eq_bot] at hbot
    have huniv : P Set.univ = 0 := by simp [hbot]
    exact one_ne_zero ((MeasureTheory.measure_univ (μ := P)).symm.trans huniv)
  exact ⟨hβ, hε, hα_pos, hα_bigO, fun _ _ ↦ MeasureTheory.stronglyMeasurable_const,
    fun t _ ↦ MeasureTheory.integrable_const (lemma4CounterexampleSeq t),
    hY_nonneg, hY_rec, hY_lower, hY_not_o, hY_not_ae_o⟩

end Papers.arxiv_2501_13886
