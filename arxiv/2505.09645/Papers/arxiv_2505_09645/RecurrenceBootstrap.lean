module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09645.ResolventDecay

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integer Evaluation of `A_g(N)`, Kernel Smoothing, and Pointwise Recurrence Bootstrap

This module formalizes the discrete-to-continuous smoothing and summation-by-parts bootstrap
mechanisms of Sections 4 and 5 of Benoit Cloitre's *On the Orthorecursive Expansion of Unity*
(`arXiv:2505.09645`), entirely within `namespace Papers.arxiv_2505_09645`:
1. **Integer evaluation of `A_g(N)`**: using the 1-indexed Hilbert
   orthogonality relation `\sum_{n=1}^{N+1} a_n / (N + n) = 0`, evaluating the `g`-transform at an
   integer `N ≥ 1` collapses to `A_g(N) = -(2N / (2N + 1)) a_{N + 1}`.
2. **Smoothing bound**: for any exponent `0 < γ < 2`, `a_n = O(n^{-γ})`
   implies `A_g(x) = O(x^{-γ})`, proved by combining integer evaluation at `N = ⌊x⌋₊` with the
   between-integer kernel lip-type increment `|g(k / x) - g(k / N)| ≤ 2k / N²`. Specializing to
   `γ = 3 / 2` yields `\label{lem:Ag_bound}`, and specializing to `γ = 1 / 2` yields the
   unconditional `A_g(x) = O(x^{-1/2})` input from `orthorecursiveCoeff_isBigO_rpow_neg_half`.
3. **Summation-by-parts identity and pointwise bootstrap**: subtracting
   `(2N - 1) ∑_{k=1}^N a_k / (N + k - 1) = 0` from `A_g(N)` and summing by parts against
   `f_N(k) = (N - k) / ((N + k - 1)(N + k))` (`orthorecursiveBootstrapWeight`) gives
   `A_g(N) = ∑_{k=1}^{N-1} A(k) (f_N(k + 1) - f_N(k))` with `|f_N(k + 1) - f_N(k)| ≤ 3 / N²`.
   Consequently, `A(x) = O(x^{-θ})` implies `c_N = O(N^{-(1 + θ)})` in the subcritical regime
   `θ < 1`, and `c_N = O(N^{-2})` in the supercritical regime `θ > 1`.

## Main declarations

- `Papers.arxiv_2505_09645.weightedSumStep_orthorecursiveSeq_nat`,
  `weightedSumStep_orthorecursiveSeq_nat_of_one_le`,
  `weightedSumStep_orthorecursiveSeq_nat_eq_coeff`: integer formula for `A_g(N)`.
- `Papers.arxiv_2505_09645.weightedSumStep_orthorecursiveSeq_isBigO_of_isBigO`,
  `weightedSumStep_orthorecursiveSeq_isBigO_three_halves`,
  `weightedSumStep_orthorecursiveSeq_isBigO_neg_half`: kernel smoothing bounds.
- `Papers.arxiv_2505_09645.partialSumStep_isBigO_of_weightedSumStep_isBigO`,
  `orthorecursivePartialSum_isBigO_of_partialSumStep_isBigO`: pure-`O` Volterra--Mellin transfer
  and partial-sum specialization.
- `Papers.arxiv_2505_09645.orthorecursiveBootstrapWeight`,
  `weightedSumStep_orthorecursiveSeq_nat_eq_sum_diff`,
  `orthorecursiveBootstrapWeight_succ_sub`,
  `abs_orthorecursiveBootstrapWeight_succ_sub_le`,
  `orthorecursiveCoeff_isBigO_of_partialSumStep_isBigO_lt_one`,
  `orthorecursiveSeq_isBigO_of_partialSumStep_isBigO_lt_one`,
  `orthorecursiveCoeff_isBigO_rpow_neg_two_of_gt_one`,
  `orthorecursiveSeq_isBigO_rpow_neg_two_of_gt_one`: Section 5 summation-by-parts identity and
  bootstrap transfer.

## Source correspondence

- Section 2.5: `partialSumStep_isBigO_of_weightedSumStep_isBigO`,
  `orthorecursivePartialSum_isBigO_of_partialSumStep_isBigO`.
- Section 4:
  `weightedSumStep_orthorecursiveSeq_nat_of_one_le`, `weightedSumStep_orthorecursiveSeq_nat`,
  `weightedSumStep_orthorecursiveSeq_nat_eq_coeff`,
  `weightedSumStep_orthorecursiveSeq_isBigO_of_isBigO`,
  `weightedSumStep_orthorecursiveSeq_isBigO_three_halves`,
  `weightedSumStep_orthorecursiveSeq_isBigO_neg_half`.
- Section 5: `orthorecursiveBootstrapWeight`,
  `weightedSumStep_orthorecursiveSeq_nat_eq_neg_sum_weight`,
  `weightedSumStep_orthorecursiveSeq_nat_eq_sum_diff`,
  `orthorecursiveBootstrapWeight_succ_sub`, `abs_orthorecursiveBootstrapWeight_succ_sub_le`,
  `orthorecursiveCoeff_isBigO_of_partialSumStep_isBigO_lt_one`,
  `orthorecursiveSeq_isBigO_of_partialSumStep_isBigO_lt_one`,
  `orthorecursiveCoeff_isBigO_rpow_neg_two_of_gt_one`,
  `orthorecursiveSeq_isBigO_rpow_neg_two_of_gt_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_09645

/-! ### 1. Finite power-sum bounds and index-shift equivalences -/

private theorem exists_pos_forall_one_le_norm_le_rpow_of_isBigO {f : ℕ → ℂ} {α : ℝ}
    (hf : f =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ α) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ‖f k‖ ≤ C * (k : ℝ) ^ α := by
  obtain ⟨C₀, hC₀⟩ := hf.bound
  rw [eventually_atTop] at hC₀
  obtain ⟨K₀, hK₀⟩ := hC₀
  let S : ℝ := ∑ j ∈ Finset.Icc 1 K₀, ‖f j‖ * (j : ℝ) ^ (-α)
  let C : ℝ := max 1 (max C₀ S)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun k hk1 ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  by_cases hkK : K₀ ≤ k
  · have hbound := hK₀ k hkK
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ S).trans (le_max_right 1 _)) (Real.rpow_nonneg hk_pos.le _))
  · push Not at hkK
    have hmem : k ∈ Finset.Icc 1 K₀ := Finset.mem_Icc.mpr ⟨hk1, hkK.le⟩
    have hle_S : ‖f k‖ * (k : ℝ) ^ (-α) ≤ S :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg j) _)) hmem
    have hSC : S ≤ C := (le_max_right C₀ S).trans (le_max_right 1 _)
    calc ‖f k‖
        = ‖f k‖ * ((k : ℝ) ^ (-α) * (k : ℝ) ^ α) := by
          rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ = (‖f k‖ * (k : ℝ) ^ (-α)) * (k : ℝ) ^ α := by ring
      _ ≤ C * (k : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right (hle_S.trans hSC) (Real.rpow_nonneg hk_pos.le _)

private theorem sum_Icc_rpow_le_of_gt_neg_one {p : ℝ} (hp : -1 < p) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ p ≤ C * (N : ℝ) ^ (p + 1) := by
  rcases le_or_gt 0 p with hp0 | hp0
  · refine ⟨1, zero_lt_one, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hcard : (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ p) ≤
        (Finset.Icc 1 N).card • (N : ℝ) ^ p := by
      refine Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ ?_
      exact Real.rpow_le_rpow (Nat.cast_nonneg k)
        (by exact_mod_cast (Finset.mem_Icc.mp hk).2) hp0
    rw [Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul] at hcard
    calc ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ p
        ≤ (N : ℝ) * (N : ℝ) ^ p := hcard
      _ = 1 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ p) := by rw [Real.rpow_one, one_mul]
      _ = 1 * (N : ℝ) ^ (p + 1) := by rw [← Real.rpow_add hN_pos, add_comm]
  · have hp1 : 0 < p + 1 := by linarith
    refine ⟨1 / (p + 1), by positivity, fun N hN ↦ ?_⟩
    suffices hind : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℝ) ^ p ≤
          (1 / (p + 1)) * ((m + 1 : ℕ) : ℝ) ^ (p + 1) by
      simpa [Nat.sub_add_cancel hN] using hind (N - 1)
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow,
        mul_one]
      rw [le_div_iff₀ hp1]
      linarith
    | succ m ih =>
      let a : ℝ := ((m + 1 : ℕ) : ℝ)
      let b : ℝ := ((m + 2 : ℕ) : ℝ)
      have ha1 : 1 ≤ a := by dsimp [a]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
      have hab : b = a + 1 := by dsimp [a, b]; push_cast; ring
      have hle_ab : a ≤ b := by linarith
      have hc : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.uIcc a b) := by
        refine continuousOn_id.rpow_const fun t ht ↦ Or.inl ?_
        rw [Set.uIcc_of_le hle_ab] at ht
        dsimp only [id_eq]
        linarith [ht.1]
      have hstep : b ^ p ≤ (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
        have hmono := intervalIntegral.integral_mono_on (μ := volume) hle_ab
          intervalIntegrable_const hc.intervalIntegrable fun t ht ↦
            Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 hp0.le
        rw [intervalIntegral.integral_const, smul_eq_mul, show b - a = 1 by linarith, one_mul,
          integral_rpow (Or.inl hp)] at hmono
        exact hmono
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega)]
      have hcast_b : (((m + 1 + 1 : ℕ) : ℝ)) = b := rfl
      rw [hcast_b]
      have hdiv_eq : (1 / (p + 1)) * a ^ (p + 1) + (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) =
          (1 / (p + 1)) * b ^ (p + 1) := by ring
      linarith

/-- Transfers a power-law `O(n^{-γ})` bound from the 0-indexed coefficients `orthorecursiveCoeff`
to the 1-indexed sequence `orthorecursiveSeq`. -/
theorem orthorecursiveSeq_isBigO_rpow_of_coeff {γ : ℝ}
    (hc : (fun n : ℕ ↦ orthorecursiveCoeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-γ)) :
    orthorecursiveSeq =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-γ) := by
  obtain ⟨C, hC⟩ := hc.bound
  rw [eventually_atTop] at hC
  obtain ⟨K, hK⟩ := hC
  have hC' : 0 ≤ max C 0 := le_max_right _ _
  refine IsBigO.of_bound (max C 0 * max (2 ^ γ) 1) ?_
  filter_upwards [eventually_ge_atTop (max 2 (K + 1))] with n hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnK : K ≤ n - 1 := by have := (le_max_right 2 (K + 1)).trans hn; omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  rw [orthorecursiveSeq_of_one_le (by omega), Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have h1 := hK (n - 1) hnK
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hnm1_pos.le _)] at h1
  have h1' : |orthorecursiveCoeff (n - 1)| ≤ max C 0 * ((n - 1 : ℕ) : ℝ) ^ (-γ) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hnm1_pos.le _))
  have hrp : ((n - 1 : ℕ) : ℝ) ^ (-γ) ≤ max (2 ^ γ) 1 * (n : ℝ) ^ (-γ) := by
    rcases le_total 0 γ with hγ | hγ
    · have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (neg_nonpos.mpr hγ)
      have hdiv : ((n : ℝ) / 2) ^ (-γ) = 2 ^ γ * (n : ℝ) ^ (-γ) := by
        rw [div_eq_mul_inv, Real.mul_rpow hn_pos.le (by positivity),
          Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
      rw [hdiv] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hn_pos.le _))
    · have hle := Real.rpow_le_rpow hnm1_pos.le (y := (n : ℝ))
        (by exact_mod_cast Nat.sub_le n 1) (neg_nonneg.mpr hγ)
      exact hle.trans (by
        simpa using mul_le_mul_of_nonneg_right (le_max_right (2 ^ γ) 1)
          (Real.rpow_nonneg hn_pos.le (-γ)))
  calc |orthorecursiveCoeff (n - 1)|
      ≤ max C 0 * ((n - 1 : ℕ) : ℝ) ^ (-γ) := h1'
    _ ≤ max C 0 * (max (2 ^ γ) 1 * (n : ℝ) ^ (-γ)) := mul_le_mul_of_nonneg_left hrp hC'
    _ = (max C 0 * max (2 ^ γ) 1) * (n : ℝ) ^ (-γ) := by ring

private theorem add_one_rpow_isBigO (α : ℝ) :
    (fun n : ℕ ↦ ((n : ℝ) + 1) ^ α) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ α := by
  refine IsBigO.of_bound (max 1 (2 ^ α)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnp1_pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  rcases le_total α 0 with hα | hα
  · have hle := Real.rpow_le_rpow_of_nonpos hn_pos (y := (n : ℝ) + 1) (by linarith) hα
    exact hle.trans (by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (2 ^ α))
        (Real.rpow_nonneg hn_pos.le α))
  · have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hle := Real.rpow_le_rpow hnp1_pos.le h2n hα
    rw [Real.mul_rpow zero_le_two hn_pos.le] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hn_pos.le _))

/-- Transfers a power-law `O(n^{-γ})` bound from the 1-indexed sequence `orthorecursiveSeq` back
to the 0-indexed coefficients `orthorecursiveCoeff`. -/
theorem orthorecursiveCoeff_isBigO_rpow_of_seq {γ : ℝ}
    (ha : orthorecursiveSeq =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-γ)) :
    (fun n : ℕ ↦ orthorecursiveCoeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-γ) := by
  have h1 : (fun n : ℕ ↦ orthorecursiveCoeff n) =O[atTop]
      fun n : ℕ ↦ orthorecursiveSeq (n + 1) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards with n
    simp
  refine (h1.trans (ha.comp_tendsto (tendsto_add_atTop_nat 1))).trans ?_
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using add_one_rpow_isBigO (-γ)

/-! ### 2. Integer evaluation of `A_g(N)` -/

private theorem add_natCast_ne_zero_of_one_le {N k : ℕ} (hN : 1 ≤ N) :
    (N : ℂ) + (k : ℂ) ≠ 0 := by
  exact_mod_cast (by omega : N + k ≠ 0)

/-- Integer evaluation of the smoothed orthorecursive sum `A_g(N)` for all `N ≥ 1`
(sharpening `\label{lem:Ag_integer}` to include `N = 1`):
`A_g(N) = -(2N / (2N + 1)) a_{N + 1}`. -/
theorem weightedSumStep_orthorecursiveSeq_nat_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ) =
      -(2 * (N : ℂ) / (2 * (N : ℂ) + 1)) * orthorecursiveSeq (N + 1) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h2N1 : 2 * (N : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by omega : 2 * N + 1 ≠ 0)
  rw [weightedSumStep_natCast]
  have hsum_eq :
      (∑ k ∈ Finset.Icc 1 N,
          orthorecursiveSeq k * orthorecursiveKernel ((k : ℝ) / (N : ℝ))) =
        2 * (N : ℂ) * ∑ k ∈ Finset.Icc 1 N, orthorecursiveSeq k / ((N : ℂ) + k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hNk : (N : ℂ) + (k : ℂ) ≠ 0 := add_natCast_ne_zero_of_one_le hN
    rw [orthorecursiveKernel_apply, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
    field_simp [hN0, hNk]
  have hrec := sum_orthorecursiveSeq_div_eq_zero hN
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), Nat.cast_add, Nat.cast_one,
    show (N : ℂ) + ((N : ℂ) + 1) = 2 * (N : ℂ) + 1 by ring] at hrec
  have hsub : (∑ k ∈ Finset.Icc 1 N, orthorecursiveSeq k / ((N : ℂ) + k)) =
      -(orthorecursiveSeq (N + 1) / (2 * (N : ℂ) + 1)) := by
    linear_combination hrec
  rw [hsum_eq, hsub]
  ring

/-- **Integer evaluation of `A_g(N)`**: for every `N ≥ 2`,
`A_g(N) = -(2N / (2N + 1)) a_{N + 1}`. -/
theorem weightedSumStep_orthorecursiveSeq_nat {N : ℕ} (hN : 2 ≤ N) :
    weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ) =
      -(2 * (N : ℂ) / (2 * (N : ℂ) + 1)) * orthorecursiveSeq (N + 1) :=
  weightedSumStep_orthorecursiveSeq_nat_of_one_le (by omega)

/-- Real-coefficient form of `\label{lem:Ag_integer}` in terms of `orthorecursiveCoeff N` for all
`N ≥ 1`: `A_g(N) = -((2N / (2N + 1)) c_N)`. -/
theorem weightedSumStep_orthorecursiveSeq_nat_eq_coeff {N : ℕ} (hN : 1 ≤ N) :
    weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ) =
      -((2 * (N : ℝ) / (2 * (N : ℝ) + 1) * orthorecursiveCoeff N : ℝ) : ℂ) := by
  rw [weightedSumStep_orthorecursiveSeq_nat_of_one_le hN, orthorecursiveSeq_succ]
  push_cast
  ring

/-- At every positive integer `N ≥ 1`, `‖A_g(N)‖ ≤ ‖a_{N + 1}‖`. -/
theorem norm_weightedSumStep_orthorecursiveSeq_nat_le {N : ℕ} (hN : 1 ≤ N) :
    ‖weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)‖ ≤
      ‖orthorecursiveSeq (N + 1)‖ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [weightedSumStep_orthorecursiveSeq_nat_of_one_le hN, norm_mul, norm_neg]
  have hcast : (2 * (N : ℂ) / (2 * (N : ℂ) + 1)) =
      ((2 * (N : ℝ) / (2 * (N : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle1 : 2 * (N : ℝ) / (2 * (N : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  simpa using mul_le_mul_of_nonneg_right hle1 (norm_nonneg (orthorecursiveSeq (N + 1)))

/-- Reverse comparison `|c_N| ≤ (3 / 2) ‖A_g(N)‖` for `N ≥ 1` deduced from
`weightedSumStep_orthorecursiveSeq_nat_eq_coeff`. -/
theorem abs_orthorecursiveCoeff_le_norm_weightedSumStep_nat {N : ℕ} (hN : 1 ≤ N) :
    |orthorecursiveCoeff N| ≤
      (3 / 2 : ℝ) * ‖weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)‖ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [weightedSumStep_orthorecursiveSeq_nat_eq_coeff hN, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) / (2 * (N : ℝ) + 1))]
  have hge : (1 : ℝ) ≤ (3 / 2 : ℝ) * (2 * (N : ℝ) / (2 * (N : ℝ) + 1)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  calc |orthorecursiveCoeff N|
      = 1 * |orthorecursiveCoeff N| := (one_mul _).symm
    _ ≤ ((3 / 2 : ℝ) * (2 * (N : ℝ) / (2 * (N : ℝ) + 1))) * |orthorecursiveCoeff N| :=
        mul_le_mul_of_nonneg_right hge (abs_nonneg _)
    _ = (3 / 2 : ℝ) * (2 * (N : ℝ) / (2 * (N : ℝ) + 1) * |orthorecursiveCoeff N|) := by ring

/-! ### 3. Smoothing bound `a_n = O(n^{-γ}) ⟹ A_g(x) = O(x^{-γ})` -/

private theorem norm_orthorecursiveKernel_sub_floor_le {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    ‖orthorecursiveKernel ((k : ℝ) / x) - orthorecursiveKernel ((k : ℝ) / (⌊x⌋₊ : ℝ))‖ ≤
      2 * (k : ℝ) / (⌊x⌋₊ : ℝ) ^ 2 := by
  let N : ℕ := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx_pos : 0 < x := by linarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1x : 1 + (k : ℝ) / x ≠ 0 := by positivity
  have h1N : 1 + (k : ℝ) / (N : ℝ) ≠ 0 := by positivity
  have hxpk : 0 < x + (k : ℝ) := by positivity
  have hNpk : 0 < (N : ℝ) + (k : ℝ) := by positivity
  rw [orthorecursiveKernel_def, orthorecursiveKernel_def, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hdiff : 2 / (1 + (k : ℝ) / x) - 2 / (1 + (k : ℝ) / (N : ℝ)) =
      2 * (k : ℝ) * (x - (N : ℝ)) / ((x + (k : ℝ)) * ((N : ℝ) + (k : ℝ))) := by
    field_simp [hx_pos.ne', hN_pos.ne', h1x, h1N, hxpk.ne', hNpk.ne']
    ring
  rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hNx))
    (mul_pos hxpk hNpk).le)]
  have hnum : 2 * (k : ℝ) * (x - (N : ℝ)) ≤ 2 * (k : ℝ) := by
    have hsub1 : x - (N : ℝ) ≤ 1 := by linarith
    calc 2 * (k : ℝ) * (x - (N : ℝ))
        ≤ 2 * (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hsub1 (by positivity)
      _ = 2 * (k : ℝ) := mul_one _
  have hden : (N : ℝ) ^ 2 ≤ (x + (k : ℝ)) * ((N : ℝ) + (k : ℝ)) := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hN_pos.le (by linarith)
  exact (div_le_div_of_nonneg_right hnum (mul_pos hxpk hNpk).le).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hN_pos) hden)

/-- **General smoothing bound for `A_g(x)`**: for any exponent `0 < γ < 2`, if the orthorecursive
sequence satisfies `a_n = O(n^{-γ})`, then its `g`-transform satisfies `A_g(x) = O(x^{-γ})`. -/
theorem weightedSumStep_orthorecursiveSeq_isBigO_of_isBigO {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    (ha : orthorecursiveSeq =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-γ)) :
    weightedSumStep orthorecursiveKernel orthorecursiveSeq =O[atTop] fun x : ℝ ↦ x ^ (-γ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_forall_one_le_norm_le_rpow_of_isBigO ha
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := sum_Icc_rpow_le_of_gt_neg_one (p := 1 - γ) (by linarith)
  refine IsBigO.of_bound ((2 * C * C₁ + C) * 2 ^ γ) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  let N : ℕ := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
  have hAg_N : ‖weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)‖ ≤
      C * (N : ℝ) ^ (-γ) := by
    calc ‖weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)‖
        ≤ ‖orthorecursiveSeq (N + 1)‖ := norm_weightedSumStep_orthorecursiveSeq_nat_le hN1
      _ ≤ C * ((N + 1 : ℕ) : ℝ) ^ (-γ) := hC (N + 1) (by omega)
      _ ≤ C * (N : ℝ) ^ (-γ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hN_pos (y := ((N + 1 : ℕ) : ℝ))
              (by exact_mod_cast Nat.le_succ N) (neg_nonpos.mpr hγ0.le))
            hC_pos.le
  have hAg_diff : ‖weightedSumStep orthorecursiveKernel orthorecursiveSeq x -
      weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)‖ ≤
        (2 * C * C₁) * (N : ℝ) ^ (-γ) := by
    have hsub_eq : weightedSumStep orthorecursiveKernel orthorecursiveSeq x -
        weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ) =
          ∑ k ∈ Finset.Icc 1 N,
            orthorecursiveSeq k * (orthorecursiveKernel ((k : ℝ) / x) -
              orthorecursiveKernel ((k : ℝ) / (N : ℝ))) := by
      rw [weightedSumStep_of_one_le hx1, weightedSumStep_natCast, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (mul_sub _ _ _).symm
    rw [hsub_eq]
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : (∑ k ∈ Finset.Icc 1 N,
        ‖orthorecursiveSeq k * (orthorecursiveKernel ((k : ℝ) / x) -
          orthorecursiveKernel ((k : ℝ) / (N : ℝ)))‖) ≤
        (2 * C / (N : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (1 - γ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      rw [norm_mul]
      calc ‖orthorecursiveSeq k‖ *
            ‖orthorecursiveKernel ((k : ℝ) / x) - orthorecursiveKernel ((k : ℝ) / (N : ℝ))‖
          ≤ (C * (k : ℝ) ^ (-γ)) * (2 * (k : ℝ) / (N : ℝ) ^ 2) :=
            mul_le_mul (hC k hk1) (norm_orthorecursiveKernel_sub_floor_le hx k)
              (norm_nonneg _) (mul_nonneg hC_pos.le (Real.rpow_nonneg hk_pos.le _))
        _ = (2 * C / (N : ℝ) ^ 2) * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-γ)) := by
            rw [Real.rpow_one]; ring
        _ = (2 * C / (N : ℝ) ^ 2) * (k : ℝ) ^ (1 - γ) := by
            rw [← Real.rpow_add hk_pos, ← sub_eq_add_neg]
    refine hterm_le.trans ?_
    have hsum_bound := hC₁ N hN1
    rw [show 1 - γ + 1 = 2 - γ by ring] at hsum_bound
    calc (2 * C / (N : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (1 - γ)
        ≤ (2 * C / (N : ℝ) ^ 2) * (C₁ * (N : ℝ) ^ (2 - γ)) :=
          mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = (2 * C * C₁) * ((N : ℝ) ^ (2 - γ) * ((N : ℝ) ^ (2 : ℕ))⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ = (2 * C * C₁) * ((N : ℝ) ^ (2 - γ) * (N : ℝ) ^ (-2 : ℝ)) := by
          rw [← Real.rpow_natCast (N : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_neg hN_pos.le]
      _ = (2 * C * C₁) * (N : ℝ) ^ (-γ) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
  have hNx_rpow : (N : ℝ) ^ (-γ) ≤ 2 ^ γ * x ^ (-γ) := by
    have hhalf : x / 2 ≤ (N : ℝ) := by
      have hxlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
      have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      linarith
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (neg_nonpos.mpr hγ0.le)
    have hdiv : (x / 2) ^ (-γ) = 2 ^ γ * x ^ (-γ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by positivity),
        Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
    rwa [hdiv] at hle
  calc ‖weightedSumStep orthorecursiveKernel orthorecursiveSeq x‖
      = ‖(weightedSumStep orthorecursiveKernel orthorecursiveSeq x -
          weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)) +
          weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖weightedSumStep orthorecursiveKernel orthorecursiveSeq x -
          weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)‖ +
          ‖weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)‖ := norm_add_le _ _
    _ ≤ (2 * C * C₁) * (N : ℝ) ^ (-γ) + C * (N : ℝ) ^ (-γ) := add_le_add hAg_diff hAg_N
    _ = (2 * C * C₁ + C) * (N : ℝ) ^ (-γ) := by ring
    _ ≤ (2 * C * C₁ + C) * (2 ^ γ * x ^ (-γ)) :=
        mul_le_mul_of_nonneg_left hNx_rpow (by positivity)
    _ = ((2 * C * C₁ + C) * 2 ^ γ) * x ^ (-γ) := by ring

/-- **Smoothing bound at exponent `3 / 2`**: if
`a_n = O(n^{-3/2})`, then `A_g(x) = O(x^{-3/2})`. -/
theorem weightedSumStep_orthorecursiveSeq_isBigO_three_halves
    (ha : orthorecursiveSeq =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-3 / 2 : ℝ)) :
    weightedSumStep orthorecursiveKernel orthorecursiveSeq =O[atTop]
      fun x : ℝ ↦ x ^ (-3 / 2 : ℝ) := by
  simpa [neg_div] using weightedSumStep_orthorecursiveSeq_isBigO_of_isBigO
    (γ := 3 / 2) (by norm_num) (by norm_num) (by simpa [neg_div] using ha)

/-- Unconditional `O(n^{-1/2})` bound on the 1-indexed orthorecursive sequence `a_n` deduced from
`orthorecursiveCoeff_isBigO_rpow_neg_half`. -/
theorem orthorecursiveSeq_isBigO_rpow_neg_half :
    orthorecursiveSeq =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ) := by
  simpa [neg_div] using orthorecursiveSeq_isBigO_rpow_of_coeff (γ := 1 / 2)
    (by simpa [neg_div] using orthorecursiveCoeff_isBigO_rpow_neg_half)

/-- Unconditional `O(x^{-1/2})` smoothing bound on `A_g(x)` obtained by feeding
`orthorecursiveSeq_isBigO_rpow_neg_half` into `weightedSumStep_orthorecursiveSeq_isBigO_of_isBigO`
at `γ = 1 / 2`. -/
theorem weightedSumStep_orthorecursiveSeq_isBigO_neg_half :
    weightedSumStep orthorecursiveKernel orthorecursiveSeq =O[atTop]
      fun x : ℝ ↦ x ^ (-1 / 2 : ℝ) := by
  simpa [neg_div] using weightedSumStep_orthorecursiveSeq_isBigO_of_isBigO
    (γ := 1 / 2) (by norm_num) (by norm_num)
    (by simpa [neg_div] using orthorecursiveSeq_isBigO_rpow_neg_half)

/-- **Pure-`O` Volterra--Mellin transfer**: if `g^*(z)` has no genuine
zeros in `Re(z) < α₁` (`α₁ > 0`) and `A_g(x) = O(x^{-c})`, then `A(x) = O_ε(x^{-min(c, α₁) + ε})`
for every `ε > 0`. -/
theorem partialSumStep_isBigO_of_weightedSumStep_isBigO (a : ℕ → ℂ) {α₁ c ε : ℝ} (hα₁ : 0 < α₁)
    (hzero : ∀ z : ℂ, z.re < α₁ → z ∉ orthorecursiveZeroSet)
    (hAg : weightedSumStep orthorecursiveKernel a =O[atTop] fun x : ℝ ↦ x ^ (-c)) (hε : 0 < ε) :
    partialSumStep a =O[atTop] fun x : ℝ ↦ x ^ (-min c α₁ + ε) :=
  partialSumStep_transfer_of_ge a hα₁ hzero le_rfl 0 (by simpa using hAg) hε

/-- Transfers a step-function bound `A(x) = O(x^{-θ})` on `partialSumStep orthorecursiveSeq` to the
discrete partial sums `C_N = A(N + 1)` (`orthorecursivePartialSum`). -/
theorem orthorecursivePartialSum_isBigO_of_partialSumStep_isBigO {θ : ℝ}
    (hA : partialSumStep orthorecursiveSeq =O[atTop] fun x : ℝ ↦ x ^ (-θ)) :
    (fun N : ℕ ↦ orthorecursivePartialSum N) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-θ) := by
  have h1 : (fun N : ℕ ↦ orthorecursivePartialSum N) =O[atTop]
      fun N : ℕ ↦ partialSumStep orthorecursiveSeq ((N : ℝ) + 1) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards with N
    simp
  exact (h1.trans (hA.comp_tendsto
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).trans
    (add_one_rpow_isBigO (-θ))

/-! ### 4. Summation-by-parts identity and pointwise bootstrap -/

/-- Auxiliary rational weight `f_N(k) := (N - k) / ((N + k - 1)(N + k))` arising in the Section 5
summation-by-parts representation of `A_g(N)`. -/
def orthorecursiveBootstrapWeight (N k : ℕ) : ℝ :=
  ((N : ℝ) - k) / (((N : ℝ) + k - 1) * ((N : ℝ) + k))

/-- Definitional unfolding of `orthorecursiveBootstrapWeight`. -/
theorem orthorecursiveBootstrapWeight_def (N k : ℕ) :
    orthorecursiveBootstrapWeight N k =
      ((N : ℝ) - k) / (((N : ℝ) + k - 1) * ((N : ℝ) + k)) := (rfl)

/-- Boundary vanishing `f_N(N) = 0` of `orthorecursiveBootstrapWeight`. -/
@[simp]
theorem orthorecursiveBootstrapWeight_self (N : ℕ) :
    orthorecursiveBootstrapWeight N N = 0 := by
  simp [orthorecursiveBootstrapWeight_def]

/-- Partial-fraction decomposition
`f_N(k) = (2N - 1) / (N + k - 1) - 2N / (N + k)` for `N ≥ 1` and `k ≥ 1`. -/
theorem orthorecursiveBootstrapWeight_eq_sub {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    orthorecursiveBootstrapWeight N k =
      (2 * (N : ℝ) - 1) / ((N : ℝ) + k - 1) - 2 * (N : ℝ) / ((N : ℝ) + k) := by
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd1 : (N : ℝ) + k - 1 ≠ 0 := by linarith
  have hd2 : (N : ℝ) + k ≠ 0 := by linarith
  rw [orthorecursiveBootstrapWeight_def]
  field_simp [hd1, hd2]
  ring

/-- Representation `A_g(N) = -∑_{k=1}^N a_k f_N(k)` (`N ≥ 2`) obtained by subtracting
`(2N - 1) ∑_{k=1}^N a_k / (N + k - 1) = 0` from `A_g(N)`. -/
theorem weightedSumStep_orthorecursiveSeq_nat_eq_neg_sum_weight {N : ℕ} (hN : 2 ≤ N) :
    weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ) =
      -∑ k ∈ Finset.Icc 1 N,
        orthorecursiveSeq k * (orthorecursiveBootstrapWeight N k : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hrec := sum_orthorecursiveSeq_div_eq_zero (N := N - 1) (by omega : 1 ≤ N - 1)
  rw [show N - 1 + 1 = N by omega] at hrec
  have hrec_mul :
      (∑ k ∈ Finset.Icc 1 N,
          orthorecursiveSeq k * ((2 * (N : ℂ) - 1) / ((N : ℂ) + k - 1))) = 0 := by
    have hcast_sub : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have heq : (∑ k ∈ Finset.Icc 1 N,
          orthorecursiveSeq k * ((2 * (N : ℂ) - 1) / ((N : ℂ) + k - 1))) =
        (2 * (N : ℂ) - 1) *
          ∑ k ∈ Finset.Icc 1 N, orthorecursiveSeq k / (((N - 1 : ℕ) : ℂ) + k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcast_sub]
      ring
    rw [heq, hrec, mul_zero]
  rw [weightedSumStep_natCast, ← sub_zero (∑ k ∈ Finset.Icc 1 N, _), ← hrec_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hNk : (N : ℂ) + (k : ℂ) ≠ 0 := add_natCast_ne_zero_of_one_le (by omega)
  have hg : orthorecursiveKernel ((k : ℝ) / (N : ℝ)) = 2 * (N : ℂ) / ((N : ℂ) + k) := by
    rw [orthorecursiveKernel_apply, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
    field_simp [hN0, hNk]
  rw [hg, orthorecursiveBootstrapWeight_eq_sub (by omega) hk1]
  push_cast
  ring

private theorem neg_sum_Icc_mul_eq_sum_diff_sub (a : ℕ → ℂ) (f : ℕ → ℝ) (m : ℕ) :
    -∑ k ∈ Finset.Icc 1 (m + 1), a k * (f k : ℂ) =
      (∑ k ∈ Finset.Icc 1 m,
          partialSumStep a (k : ℝ) * ((f (k + 1) - f k : ℝ) : ℂ)) -
        partialSumStep a ((m + 1 : ℕ) : ℝ) * (f (m + 1) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : m + 1 + 1 = (m + 1) + 1 := rfl
    rw [h1, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1), neg_add, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hstep : partialSumStep a ((m + 1 + 1 : ℕ) : ℝ) =
        partialSumStep a ((m + 1 : ℕ) : ℝ) + a (m + 1 + 1) := by
      rw [partialSumStep_natCast, partialSumStep_natCast,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
    rw [hstep]
    push_cast
    ring

/-- **Section 5 summation-by-parts identity**: for every `N ≥ 2`,
`A_g(N) = ∑_{k=1}^{N-1} A(k) (f_N(k + 1) - f_N(k))`. -/
theorem weightedSumStep_orthorecursiveSeq_nat_eq_sum_diff {N : ℕ} (hN : 2 ≤ N) :
    weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ) =
      ∑ k ∈ Finset.Icc 1 (N - 1),
        partialSumStep orthorecursiveSeq (k : ℝ) *
          ((orthorecursiveBootstrapWeight N (k + 1) -
            orthorecursiveBootstrapWeight N k : ℝ) : ℂ) := by
  rw [weightedSumStep_orthorecursiveSeq_nat_eq_neg_sum_weight hN]
  have hsub := neg_sum_Icc_mul_eq_sum_diff_sub orthorecursiveSeq
    (orthorecursiveBootstrapWeight N) (N - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N), orthorecursiveBootstrapWeight_self,
    Complex.ofReal_zero, mul_zero, sub_zero] at hsub
  exact hsub

/-- Exact rational expression for the forward difference
`f_N(k + 1) - f_N(k) = (-3N + k + 1) / ((N + k - 1)(N + k)(N + k + 1))` (`N ≥ 1`, `k ≥ 1`). -/
theorem orthorecursiveBootstrapWeight_succ_sub {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    orthorecursiveBootstrapWeight N (k + 1) - orthorecursiveBootstrapWeight N k =
      (-3 * (N : ℝ) + k + 1) /
        (((N : ℝ) + k - 1) * ((N : ℝ) + k) * ((N : ℝ) + k + 1)) := by
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd1 : (N : ℝ) + k - 1 ≠ 0 := by linarith
  have hd2 : (N : ℝ) + k ≠ 0 := by linarith
  have hd3 : (N : ℝ) + k + 1 ≠ 0 := by linarith
  rw [orthorecursiveBootstrapWeight_def, orthorecursiveBootstrapWeight_def, Nat.cast_add,
    Nat.cast_one]
  have hd2' : (N : ℝ) + ((k : ℝ) + 1) - 1 = (N : ℝ) + k := by ring
  have hd3' : (N : ℝ) + ((k : ℝ) + 1) = (N : ℝ) + k + 1 := by ring
  rw [hd2', hd3']
  field_simp [hd1, hd2, hd3]
  ring

/-- Uniform difference bound `|f_N(k + 1) - f_N(k)| ≤ 3 / N²` for `1 ≤ k ≤ N - 1`. -/
theorem abs_orthorecursiveBootstrapWeight_succ_sub_le {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) :
    |orthorecursiveBootstrapWeight N (k + 1) - orthorecursiveBootstrapWeight N k| ≤
      3 / (N : ℝ) ^ 2 := by
  have hN2 : 2 ≤ N := by omega
  have hk_lt : k + 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk1_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk_lt
  have hd1 : 0 < (N : ℝ) + k - 1 := by linarith
  have hd2 : 0 < (N : ℝ) + k := by linarith
  have hd3 : 0 < (N : ℝ) + k + 1 := by linarith
  rw [orthorecursiveBootstrapWeight_succ_sub (by omega) hk1, abs_div,
    abs_of_pos (mul_pos (mul_pos hd1 hd2) hd3)]
  have hnum_neg : -3 * (N : ℝ) + k + 1 ≤ 0 := by linarith
  have hnum_le : |-3 * (N : ℝ) + k + 1| ≤ 3 * (N : ℝ) := by
    rw [abs_of_nonpos hnum_neg]
    linarith
  have hden_ge : (N : ℝ) ^ 3 ≤ ((N : ℝ) + k - 1) * ((N : ℝ) + k) * ((N : ℝ) + k + 1) := by
    have h12 : (N : ℝ) * (N : ℝ) ≤ ((N : ℝ) + k - 1) * ((N : ℝ) + k) :=
      mul_le_mul (by linarith) (by linarith) hN_pos.le hd1.le
    calc (N : ℝ) ^ 3
        = ((N : ℝ) * (N : ℝ)) * (N : ℝ) := by ring
      _ ≤ (((N : ℝ) + k - 1) * ((N : ℝ) + k)) * ((N : ℝ) + k + 1) :=
          mul_le_mul h12 (by linarith) hN_pos.le (mul_pos hd1 hd2).le
  calc |-3 * (N : ℝ) + k + 1| / (((N : ℝ) + k - 1) * ((N : ℝ) + k) * ((N : ℝ) + k + 1))
      ≤ (3 * (N : ℝ)) / (((N : ℝ) + k - 1) * ((N : ℝ) + k) * ((N : ℝ) + k + 1)) :=
        div_le_div_of_nonneg_right hnum_le (mul_pos (mul_pos hd1 hd2) hd3).le
    _ ≤ (3 * (N : ℝ)) / (N : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hN_pos 3) hden_ge
    _ = 3 / (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']

/-- Pointwise summation-by-parts bound `‖A_g(N)‖ ≤ (3 / N²) ∑_{k=1}^{N-1} ‖A(k)‖` for `N ≥ 2`. -/
theorem norm_weightedSumStep_orthorecursiveSeq_nat_le_sum {N : ℕ} (hN : 2 ≤ N) :
    ‖weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)‖ ≤
      (3 / (N : ℝ) ^ 2) *
        ∑ k ∈ Finset.Icc 1 (N - 1), ‖partialSumStep orthorecursiveSeq (k : ℝ)‖ := by
  rw [weightedSumStep_orthorecursiveSeq_nat_eq_sum_diff hN, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (abs_orthorecursiveBootstrapWeight_succ_sub_le hk1 hkN) (norm_nonneg _)

/-- **Subcritical recurrence bootstrap for `orthorecursiveCoeff` (`θ < 1`)**: if
`A(x) = O(x^{-θ})` with `θ < 1`, summation by parts improves the coefficient bound by one power to
`c_N = O(N^{-(1 + θ)})`. -/
theorem orthorecursiveCoeff_isBigO_of_partialSumStep_isBigO_lt_one {θ : ℝ} (hθ : θ < 1)
    (hA : partialSumStep orthorecursiveSeq =O[atTop] fun x : ℝ ↦ x ^ (-θ)) :
    (fun N : ℕ ↦ orthorecursiveCoeff N) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-(1 + θ)) := by
  have hA_nat : (fun k : ℕ ↦ partialSumStep orthorecursiveSeq (k : ℝ)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-θ) :=
    hA.comp_tendsto tendsto_natCast_atTop_atTop
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_forall_one_le_norm_le_rpow_of_isBigO hA_nat
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := sum_Icc_rpow_le_of_gt_neg_one (p := -θ) (by linarith)
  refine IsBigO.of_bound ((9 / 2) * C * C₁) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  have hsum_le : (∑ k ∈ Finset.Icc 1 (N - 1), ‖partialSumStep orthorecursiveSeq (k : ℝ)‖) ≤
      C * C₁ * (N : ℝ) ^ (1 - θ) := by
    calc ∑ k ∈ Finset.Icc 1 (N - 1), ‖partialSumStep orthorecursiveSeq (k : ℝ)‖
        ≤ ∑ k ∈ Finset.Icc 1 (N - 1), C * (k : ℝ) ^ (-θ) :=
          Finset.sum_le_sum fun k hk ↦ hC k (Finset.mem_Icc.mp hk).1
      _ = C * ∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) ^ (-θ) := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (C₁ * ((N - 1 : ℕ) : ℝ) ^ (-θ + 1)) :=
          mul_le_mul_of_nonneg_left (hC₁ (N - 1) (by omega)) hC_pos.le
      _ ≤ C * (C₁ * (N : ℝ) ^ (1 - θ)) := by
          rw [show -θ + 1 = 1 - θ by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1)
                (by linarith))
              hC₁_pos.le)
            hC_pos.le
      _ = C * C₁ * (N : ℝ) ^ (1 - θ) := by ring
  calc |orthorecursiveCoeff N|
      ≤ (3 / 2 : ℝ) * ‖weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)‖ :=
        abs_orthorecursiveCoeff_le_norm_weightedSumStep_nat hN1
    _ ≤ (3 / 2 : ℝ) * ((3 / (N : ℝ) ^ 2) *
          ∑ k ∈ Finset.Icc 1 (N - 1), ‖partialSumStep orthorecursiveSeq (k : ℝ)‖) :=
        mul_le_mul_of_nonneg_left (norm_weightedSumStep_orthorecursiveSeq_nat_le_sum hN)
          (by positivity)
    _ ≤ (3 / 2 : ℝ) * ((3 / (N : ℝ) ^ 2) * (C * C₁ * (N : ℝ) ^ (1 - θ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
    _ = ((9 / 2) * C * C₁) * ((N : ℝ) ^ (1 - θ) * ((N : ℝ) ^ (2 : ℕ))⁻¹) := by
        rw [div_eq_mul_inv]; ring
    _ = ((9 / 2) * C * C₁) * ((N : ℝ) ^ (1 - θ) * (N : ℝ) ^ (-2 : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_neg hN_pos.le]
    _ = ((9 / 2) * C * C₁) * (N : ℝ) ^ (-(1 + θ)) := by
        rw [← Real.rpow_add hN_pos]; congr 2; ring

/-- **Subcritical recurrence bootstrap for `orthorecursiveSeq` (`θ < 1`)**: if
`A(x) = O(x^{-θ})` with `θ < 1`, then `a_n = O(n^{-(1 + θ)})`. -/
theorem orthorecursiveSeq_isBigO_of_partialSumStep_isBigO_lt_one {θ : ℝ} (hθ : θ < 1)
    (hA : partialSumStep orthorecursiveSeq =O[atTop] fun x : ℝ ↦ x ^ (-θ)) :
    orthorecursiveSeq =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 + θ)) :=
  orthorecursiveSeq_isBigO_rpow_of_coeff
    (orthorecursiveCoeff_isBigO_of_partialSumStep_isBigO_lt_one hθ hA)

/-- **Supercritical bootstrap for `A_g(N)` (`θ > 1`)**: if
`A(x) = O(x^{-θ})` with `1 < θ`, then `∑_{k ≥ 1} |A(k)| < ∞`, so `A_g(N) = O(N^{-2})`. -/
theorem weightedSumStep_orthorecursiveSeq_nat_isBigO_of_gt_one {θ : ℝ} (hθ : 1 < θ)
    (hA : partialSumStep orthorecursiveSeq =O[atTop] fun x : ℝ ↦ x ^ (-θ)) :
    (fun N : ℕ ↦ weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ) := by
  have hA_nat : (fun k : ℕ ↦ partialSumStep orthorecursiveSeq (k : ℝ)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-θ) :=
    hA.comp_tendsto tendsto_natCast_atTop_atTop
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_forall_one_le_norm_le_rpow_of_isBigO hA_nat
  have hsumm : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-θ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let S : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-θ)
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  refine IsBigO.of_bound (3 * C * S) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  have hsum_le : (∑ k ∈ Finset.Icc 1 (N - 1), ‖partialSumStep orthorecursiveSeq (k : ℝ)‖) ≤
      C * S := by
    calc ∑ k ∈ Finset.Icc 1 (N - 1), ‖partialSumStep orthorecursiveSeq (k : ℝ)‖
        ≤ ∑ k ∈ Finset.Icc 1 (N - 1), C * (k : ℝ) ^ (-θ) :=
          Finset.sum_le_sum fun k hk ↦ hC k (Finset.mem_Icc.mp hk).1
      _ = C * ∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) ^ (-θ) := (Finset.mul_sum _ _ _).symm
      _ ≤ C * S := mul_le_mul_of_nonneg_left
          (hsumm.sum_le_tsum (Finset.Icc 1 (N - 1)) fun k _ ↦
            Real.rpow_nonneg (Nat.cast_nonneg k) _)
          hC_pos.le
  calc ‖weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)‖
      ≤ (3 / (N : ℝ) ^ 2) *
          ∑ k ∈ Finset.Icc 1 (N - 1), ‖partialSumStep orthorecursiveSeq (k : ℝ)‖ :=
        norm_weightedSumStep_orthorecursiveSeq_nat_le_sum hN
    _ ≤ (3 / (N : ℝ) ^ 2) * (C * S) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (3 * C * S) * ((N : ℝ) ^ (2 : ℕ))⁻¹ := by rw [div_eq_mul_inv]; ring
    _ = (3 * C * S) * (N : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast (N : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_neg hN_pos.le]

private theorem orthorecursiveCoeff_isBigO_weightedSumStep_nat :
    (fun N : ℕ ↦ orthorecursiveCoeff N) =O[atTop]
      fun N : ℕ ↦ weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ) := by
  refine IsBigO.of_bound (3 / 2) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simpa only [Real.norm_eq_abs] using abs_orthorecursiveCoeff_le_norm_weightedSumStep_nat hN

/-- **Supercritical pointwise bootstrap for `orthorecursiveCoeff` (`θ > 1`)**: if `A(x) =
O(x^{-θ})` with `1 < θ`, then `c_N = O(N^{-2})`. -/
theorem orthorecursiveCoeff_isBigO_rpow_neg_two_of_gt_one {θ : ℝ} (hθ : 1 < θ)
    (hA : partialSumStep orthorecursiveSeq =O[atTop] fun x : ℝ ↦ x ^ (-θ)) :
    (fun N : ℕ ↦ orthorecursiveCoeff N) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ) :=
  orthorecursiveCoeff_isBigO_weightedSumStep_nat.trans
    (weightedSumStep_orthorecursiveSeq_nat_isBigO_of_gt_one hθ hA)

/-- **Supercritical pointwise bootstrap for `orthorecursiveSeq` (`θ > 1`)**: if `A(x) =
O(x^{-θ})` with `1 < θ`, then `a_n = O(n^{-2})`. -/
theorem orthorecursiveSeq_isBigO_rpow_neg_two_of_gt_one {θ : ℝ} (hθ : 1 < θ)
    (hA : partialSumStep orthorecursiveSeq =O[atTop] fun x : ℝ ↦ x ^ (-θ)) :
    orthorecursiveSeq =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ) :=
  orthorecursiveSeq_isBigO_rpow_of_coeff
    (orthorecursiveCoeff_isBigO_rpow_neg_two_of_gt_one hθ hA)

end Papers.arxiv_2505_09645
