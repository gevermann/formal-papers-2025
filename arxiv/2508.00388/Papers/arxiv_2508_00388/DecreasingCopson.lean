module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Das, Atanu Manna, "An improved
   Copson inequality", arXiv:2508.00388, https://arxiv.org/abs/2508.00388. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00388.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Improved Discrete Copson Inequality for Decreasing Weight Sequences

This module formalizes Section 3.1 of Bikram Das and Atanu Manna, *An improved Copson inequality*
(`arXiv:2508.00388`), establishing the two-sided improved discrete Copson inequality for any
positive non-increasing weight sequence $(q_n)_{n \ge 1}$ and parameter $\alpha \in [1/3, 1)$.

## Main declarations

* `Papers.arxiv_2508_00388.copsonBinomTerm`: the $k$-th binomial expansion coefficient
  $C_k(q, \alpha)$ from `\ref{CK-equation}`.
* `Papers.arxiv_2508_00388.copsonBinomTerm_pos`: strict positivity $C_k(q, \alpha) > 0$ for all
  $k \ge 3$ and $\alpha \in [1/3, 1)$ when $q$ is positive and non-increasing (Lemma 3.1).
* `Papers.arxiv_2508_00388.copsonWeight_gt_of_antitone`: strict lower bound
  $w_n(q, Q) > \frac{(\alpha - 1)^2}{4} \frac{q_n}{Q_n^{2-\alpha}}$ for $n \ge 1$ (Lemma 3.2).
* `Papers.arxiv_2508_00388.improved_decreasing_copson_le` and
  `Papers.arxiv_2508_00388.improved_decreasing_copson`: the two-sided improved discrete Copson
  inequality for decreasing weight sequences (Theorem 3.3, `\label{COPTHEO}` / `\ref{COPGENIMP}`).
* `Papers.arxiv_2508_00388.improved_decreasing_copson_harmonic_half`: non-vacuity sanity check
  for $q_n = 1/n$, $A_n = \mathbf{1}_{n=1}$, and $\alpha = 1/2$.

## Source correspondence

* Equation `\ref{CK-equation}` (Section 3.1): `copsonBinomTerm`, `copsonBinomTerm_def`.
* Lemma 3.1 (`\label{Positive}`, Section 3.1): `copsonBinomTerm_pos`.
* Lemma 3.2 (`\label{STRICTLYP}`, Section 3.1): `copsonWeight_gt_of_antitone`.
* Theorem 3.3 (`\label{COPTHEO}`, `\ref{COPGENIMP}`, Section 3.1):
  `improved_decreasing_copson_le`, `improved_decreasing_copson`.

## Formalization Notes

None in Section 3.1.
-/

public section

namespace Papers.arxiv_2508_00388

open Finset Filter Real Topology

/-- The $k$-th binomial expansion term $C_k(q, \alpha)$ in the expansion of the Copson weight
factor $T_n$ (`\ref{CK-equation}` in Section 3.1). -/
noncomputable def copsonBinomTerm (q : ℕ → ℝ) (α : ℝ) (n k : ℕ) : ℝ :=
  Ring.choose α k * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) -
    Ring.choose ((1 + α) / 2) k * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) -
    (-1 : ℝ) ^ k * Ring.choose ((1 - α) / 2) k * (q n ^ k / copsonPartialSum q n ^ k)

/-- Definitional unfolding of `copsonBinomTerm`. -/
lemma copsonBinomTerm_def (q : ℕ → ℝ) (α : ℝ) (n k : ℕ) :
    copsonBinomTerm q α n k =
      Ring.choose α k * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) -
        Ring.choose ((1 + α) / 2) k * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) -
        (-1 : ℝ) ^ k * Ring.choose ((1 - α) / 2) k * (q n ^ k / copsonPartialSum q n ^ k) := by
  rfl

/-! ### Generalized Binomial Coefficients and Series on $[-1, 1]$ -/

private lemma choose_two_right (r : ℝ) : Ring.choose r 2 = r * (r - 1) / 2 := by
  have h := Ring.choose_smul_choose r (n := 2) (k := 1) (by omega)
  simp only [Nat.choose_succ_self_right, Nat.reduceSubDiff, Ring.choose_one_right,
    nsmul_eq_mul] at h
  norm_num at h
  linarith

private lemma choose_succ_eq (r : ℝ) (k : ℕ) :
    Ring.choose r (k + 1) = Ring.choose r k * (r - (k : ℝ)) / ((k : ℝ) + 1) := by
  have h := Ring.choose_smul_choose r (n := k + 1) (k := k) (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  exact eq_div_of_mul_eq hk1 (by linarith)

private lemma choose_eq_negOnePow_mul_prod (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Ring.choose r k =
      (-1 : ℝ) ^ (k - 1) * (r / (k.factorial : ℝ)) *
        ∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - r) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [choose_succ_eq, ih]
    have hm_sub : m + 1 - 1 = m := by omega
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hm_sub, hIcc, Finset.prod_insert hnotmem, Nat.factorial_succ]
    push_cast
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hpow : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hpow]
    field_simp [hm_pos.ne', hfac_ne]
    ring

private lemma neg_negOnePow_choose_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    0 < -(Ring.choose r (m + 1) * (-1 : ℝ) ^ (m + 1)) := by
  induction m with
  | zero =>
    simp only [Nat.reduceAdd, Ring.choose_one_right, pow_one, mul_neg, mul_one, neg_neg]
    exact hr0
  | succ k ih =>
    rw [choose_succ_eq]
    have hpow : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) := by rw [pow_succ]
    have hk_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hsub_pos : 0 < ((k + 1 : ℕ) : ℝ) - r := by linarith
    have hden_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hfactor_pos : 0 < (((k + 1 : ℕ) : ℝ) - r) / (((k + 1 : ℕ) : ℝ) + 1) :=
      div_pos hsub_pos hden_pos
    have heq :
        -(Ring.choose r (k + 1) * (r - ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) + 1) *
            (-1 : ℝ) ^ (k + 1 + 1)) =
          (-(Ring.choose r (k + 1) * (-1 : ℝ) ^ (k + 1))) *
            ((((k + 1 : ℕ) : ℝ) - r) / (((k + 1 : ℕ) : ℝ) + 1)) := by
      rw [hpow]
      ring
    rw [heq]
    exact mul_pos ih hfactor_pos

private lemma binomialSeries_eval_eq (r x : ℝ) (k : ℕ) :
    binomialSeries ℝ r k (fun _ : Fin k ↦ x) = Ring.choose r k * x ^ k := by
  rw [binomialSeries_apply]
  have hprod : (List.ofFn (fun _ : Fin k ↦ x)).prod = x ^ k := by
    induction k with
    | zero => simp
    | succ m _ => simp [List.ofFn_succ, pow_succ']
  rw [hprod, smul_eq_mul]

private lemma hasSum_choose_Ioo {r x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun k ↦ Ring.choose r k * x ^ k) ((1 + x) ^ r) := by
  have hx_ball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
      Real.norm_eq_abs, abs_lt]
    exact hx
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := r)).hasSum hx_ball
  simpa only [binomialSeries_eval_eq, zero_add] using hs

private lemma hasSum_choose_neg_one_and_summable_abs {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun k ↦ Ring.choose r k * (-1 : ℝ) ^ k) ((1 + (-1 : ℝ)) ^ r) ∧
      Summable (fun k ↦ |Ring.choose r k|) := by
  let t : ℕ → ℝ := fun N ↦ 1 - 1 / ((N : ℝ) + 2)
  have ht_pos : ∀ N : ℕ, 0 < t N := by
    intro N
    dsimp only [t]
    have h2 : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hlt : 1 / ((N : ℝ) + 2) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have ht_lt_one : ∀ N : ℕ, t N < 1 := by
    intro N
    dsimp only [t]
    have hpos : 0 < 1 / ((N : ℝ) + 2) := by positivity
    linarith
  have ht_tendsto : Tendsto t atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 2)) atTop (𝓝 0) := by
      convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1) using 2
      dsimp
      push_cast
      ring
    simpa [t] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  obtain ⟨g, hg_def⟩ :
      ∃ g : ℕ → ℝ, ∀ m, g m = -(Ring.choose r (m + 1) * (-1 : ℝ) ^ (m + 1)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hg_pos : ∀ m : ℕ, 0 < g m := fun m ↦ by
    rw [hg_def]
    exact neg_negOnePow_choose_pos hr0 hr1 m
  have hN_sum : ∀ N : ℕ, HasSum (fun m ↦ g m * t N ^ (m + 1)) (1 - (1 - t N) ^ r) := by
    intro N
    have hmem : -t N ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht_lt_one N], by linarith [ht_pos N]⟩
    have hs := hasSum_choose_Ioo (r := r) hmem
    have hs_sub :
        HasSum (fun k ↦ Ring.choose r k * (-t N) ^ k)
          (((1 + -t N) ^ r - ∑ i ∈ Finset.range 1, Ring.choose r i * (-t N) ^ i) +
            ∑ i ∈ Finset.range 1, Ring.choose r i * (-t N) ^ i) := by
      rwa [sub_add_cancel]
    have hs_shift :
        HasSum (fun m ↦ Ring.choose r (m + 1) * (-t N) ^ (m + 1))
          ((1 + -t N) ^ r - ∑ i ∈ Finset.range 1, Ring.choose r i * (-t N) ^ i) :=
      (hasSum_nat_add_iff 1).mpr hs_sub
    have hs' := hs_shift.neg
    have hfn :
        (fun m ↦ -(Ring.choose r (m + 1) * (-t N) ^ (m + 1))) =
          fun m ↦ g m * t N ^ (m + 1) := by
      ext m
      rw [hg_def]
      have hpow : (-t N) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * t N ^ (m + 1) := by
        rw [← mul_pow, neg_one_mul]
      rw [hpow]
      ring
    rw [hfn] at hs'
    simp only [Finset.sum_range_one, Ring.choose_zero_right, pow_zero, mul_one] at hs'
    convert hs' using 1
    ring
  have hg_sum_le : ∀ s : Finset ℕ, ∑ m ∈ s, g m ≤ 1 := by
    intro s
    have hlim_s : Tendsto (fun N ↦ ∑ m ∈ s, g m * t N ^ (m + 1)) atTop (𝓝 (∑ m ∈ s, g m)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        simp only [Finset.sum_insert ha]
        have ha_lim : Tendsto (fun N ↦ g a * t N ^ (a + 1)) atTop (𝓝 (g a)) := by
          simpa using (tendsto_const_nhds (x := g a)).mul (ht_tendsto.pow (a + 1))
        exact ha_lim.add ih
    refine le_of_tendsto_of_tendsto hlim_s tendsto_const_nhds (Eventually.of_forall fun N ↦ ?_)
    have hle_tsum : ∑ m ∈ s, g m * t N ^ (m + 1) ≤ ∑' m, g m * t N ^ (m + 1) :=
      Summable.sum_le_tsum s (fun m _ ↦ mul_nonneg (hg_pos m).le (pow_nonneg (ht_pos N).le _))
        (hN_sum N).summable
    rw [(hN_sum N).tsum_eq] at hle_tsum
    have hrpow_nn : 0 ≤ (1 - t N) ^ r := rpow_nonneg (by linarith [ht_lt_one N]) r
    linarith
  have hg_summable : Summable g := summable_of_sum_le (fun m ↦ (hg_pos m).le) hg_sum_le
  have hlim_tsum :
      Tendsto (fun N ↦ ∑' m, g m * t N ^ (m + 1)) atTop (𝓝 (∑' m, g m)) := by
    refine tendsto_tsum_of_dominated_convergence hg_summable (fun m ↦ ?_)
      (Eventually.of_forall fun N m ↦ ?_)
    · simpa using (tendsto_const_nhds (x := g m)).mul (ht_tendsto.pow (m + 1))
    · rw [Real.norm_of_nonneg (mul_nonneg (hg_pos m).le (pow_nonneg (ht_pos N).le _))]
      exact mul_le_of_le_one_right (hg_pos m).le (pow_le_one₀ (ht_pos N).le (ht_lt_one N).le)
  have hlim_rhs : Tendsto (fun N ↦ 1 - (1 - t N) ^ r) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N ↦ 1 - t N) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht_tendsto
    have hrpow : Tendsto (fun N ↦ (1 - t N) ^ r) atTop (𝓝 ((0 : ℝ) ^ r)) :=
      (Real.continuous_rpow_const hr0.le).continuousAt.tendsto.comp h0
    rw [Real.zero_rpow hr0.ne'] at hrpow
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrpow
  have hlim_lhs : Tendsto (fun N ↦ ∑' m, g m * t N ^ (m + 1)) atTop (𝓝 1) := by
    simpa only [fun N ↦ (hN_sum N).tsum_eq] using hlim_rhs
  have hg_tsum_eq : ∑' m, g m = 1 := tendsto_nhds_unique hlim_tsum hlim_lhs
  have hg_hasSum : HasSum g 1 := hg_tsum_eq ▸ hg_summable.hasSum
  have h_neg_hasSum : HasSum (fun k ↦ Ring.choose r k * (-1 : ℝ) ^ k) ((1 + (-1 : ℝ)) ^ r) := by
    have h1 : HasSum (fun m ↦ Ring.choose r (m + 1) * (-1 : ℝ) ^ (m + 1)) (-1) := by
      have hneg := hg_hasSum.neg
      have heq : (fun m ↦ -g m) = fun m ↦ Ring.choose r (m + 1) * (-1 : ℝ) ^ (m + 1) := by
        ext m
        rw [hg_def, neg_neg]
      rwa [heq] at hneg
    have h2 :
        HasSum (fun k ↦ Ring.choose r k * (-1 : ℝ) ^ k)
          (-1 + ∑ i ∈ Finset.range 1, Ring.choose r i * (-1 : ℝ) ^ i) :=
      (hasSum_nat_add_iff 1).mp h1
    rw [Finset.sum_range_one, Ring.choose_zero_right, pow_zero, mul_one, neg_add_cancel] at h2
    rwa [add_neg_cancel, Real.zero_rpow hr0.ne']
  have habs_summable : Summable (fun k ↦ |Ring.choose r k|) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun m ↦ |Ring.choose r (m + 1)|) = g := by
      ext m
      have hneg : Ring.choose r (m + 1) * (-1 : ℝ) ^ (m + 1) < 0 := by
        have hp := hg_pos m
        rw [hg_def] at hp
        exact neg_pos.mp hp
      have habs : |Ring.choose r (m + 1)| = |Ring.choose r (m + 1) * (-1 : ℝ) ^ (m + 1)| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      rw [habs, abs_of_neg hneg, hg_def]
    rwa [heq]
  exact ⟨h_neg_hasSum, habs_summable⟩

private lemma hasSum_choose_Icc {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k ↦ Ring.choose r k * x ^ k) ((1 + x) ^ r) := by
  obtain ⟨h_neg_one, habs_summ⟩ := hasSum_choose_neg_one_and_summable_abs hr0 hr1
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · exact h_neg_one
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · have hsumm : Summable (fun k ↦ Ring.choose r k) := Summable.of_abs habs_summ
      have hnat :
          Tendsto (fun N ↦ ∑ k ∈ Finset.range N, Ring.choose r k) atTop
            (𝓝 (∑' k, Ring.choose r k)) :=
        hsumm.tendsto_sum_tsum_nat
      have hlim1 :
          Tendsto (fun y : ℝ ↦ ∑' k, Ring.choose r k * y ^ k) (𝓝[<] 1)
            (𝓝 (∑' k, Ring.choose r k)) :=
        Real.tendsto_tsum_powerSeries_nhdsWithin_lt hnat
      have hev :
          (fun y : ℝ ↦ ∑' k, Ring.choose r k * y ^ k) =ᶠ[𝓝[<] 1] fun y : ℝ ↦ (1 + y) ^ r := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
        exact (hasSum_choose_Ioo (r := r) ⟨by linarith [hy.1], hy.2⟩).tsum_eq
      have hlim2 : Tendsto (fun y : ℝ ↦ (1 + y) ^ r) (𝓝[<] 1) (𝓝 ((1 + (1 : ℝ)) ^ r)) := by
        have hcont : ContinuousAt (fun y : ℝ ↦ (1 + y) ^ r) 1 :=
          (continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      have htsum_eq : ∑' k, Ring.choose r k = (1 + (1 : ℝ)) ^ r :=
        tendsto_nhds_unique (hlim1.congr' hev) hlim2
      simpa only [one_pow, mul_one] using htsum_eq ▸ hsumm.hasSum
    · exact hasSum_choose_Ioo ⟨hx1, hx2⟩

/-! ### Lemma 3.1: Strict Positivity of $C_k(q, \alpha)$ for $k \ge 3$ -/

private lemma copsonBinomTerm_prod_form (q : ℕ → ℝ) (α : ℝ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    copsonBinomTerm q α n k =
      (-1 : ℝ) ^ (k - 1) *
          ((α / (k.factorial : ℝ)) * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) *
            ∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - α)) +
        (((1 - α) / 2 / (k.factorial : ℝ)) * (q n ^ k / copsonPartialSum q n ^ k) *
          ∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - (1 - α) / 2)) -
        (-1 : ℝ) ^ (k - 1) *
          (((1 + α) / 2 / (k.factorial : ℝ)) *
            (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) *
            ∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - (1 + α) / 2)) := by
  rw [copsonBinomTerm_def, choose_eq_negOnePow_mul_prod α hk,
    choose_eq_negOnePow_mul_prod ((1 + α) / 2) hk,
    choose_eq_negOnePow_mul_prod ((1 - α) / 2) hk]
  have hsign : -((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - 1)) = 1 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hpow_k : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) := by
      conv_lhs => rw [hk_eq, pow_succ]
    have hsq : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1) = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_pow (even_two_mul _), one_pow]
    rw [hpow_k]
    linarith
  calc
    (-1 : ℝ) ^ (k - 1) * (α / ↑k.factorial) *
          (∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - α)) *
          (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) -
        (-1 : ℝ) ^ (k - 1) * ((1 + α) / 2 / ↑k.factorial) *
          (∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - (1 + α) / 2)) *
          (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) -
        (-1 : ℝ) ^ k *
          ((-1 : ℝ) ^ (k - 1) * ((1 - α) / 2 / ↑k.factorial) *
            ∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - (1 - α) / 2)) *
          (q n ^ k / copsonPartialSum q n ^ k)
      = (-1 : ℝ) ^ (k - 1) *
            ((α / ↑k.factorial) * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) *
              ∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - α)) +
          (-((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - 1))) *
            (((1 - α) / 2 / ↑k.factorial) * (q n ^ k / copsonPartialSum q n ^ k) *
              ∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - (1 - α) / 2)) -
          (-1 : ℝ) ^ (k - 1) *
            (((1 + α) / 2 / ↑k.factorial) *
              (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) *
              ∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - (1 + α) / 2)) := by ring
    _ = _ := by rw [hsign, one_mul]

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_f : 0 ≤ f a := hf a (Finset.mem_insert_self a s')
    have ha_fg : f a ≤ g a := hfg a (Finset.mem_insert_self a s')
    have hs_f : ∀ i ∈ s', 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs_fg : ∀ i ∈ s', f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul ha_fg (ih hs_f hs_fg) (Finset.prod_nonneg hs_f) (le_trans ha_f ha_fg)

private lemma finset_prod_lt_prod_of_pos {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) (hs : s.Nonempty) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_f : 0 < f a := hf a (Finset.mem_insert_self a s')
    have ha_fg : f a < g a := hfg a (Finset.mem_insert_self a s')
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simpa using ha_fg
    · have hs_f : ∀ i ∈ s', 0 < f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hs_fg : ∀ i ∈ s', f i < g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
      exact mul_lt_mul'' ha_fg (ih hs_f hs_fg hs') ha_f.le (Finset.prod_pos hs_f).le

private lemma copsonBinomTerm_pos_of_odd {q : ℕ → ℝ} (hq_pos : ∀ m ≥ 1, 0 < q m)
    (hq_anti : ∀ m ≥ 1, q (m + 1) ≤ q m) {α : ℝ} (hα : α ∈ Set.Ico (1 / 3 : ℝ) 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) (hk_odd : Odd k) :
    0 < copsonBinomTerm q α n k := by
  have hk_even : Even (k - 1) := by
    obtain ⟨m, rfl⟩ := hk_odd
    simp
  rw [copsonBinomTerm_prod_form q α n (by omega), hk_even.neg_one_pow, one_mul, one_mul]
  have hα0 : 0 < α := by linarith [hα.1]
  have hα1 : α < 1 := hα.2
  have hqn_pos : 0 < q n := hq_pos n hn
  have hqn1_pos : 0 < q (n + 1) := hq_pos (n + 1) (by omega)
  have hQn_pos : 0 < copsonPartialSum q n := copsonPartialSum_pos hq_pos hn
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hI1_pos :
      0 < (α / (k.factorial : ℝ)) * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) *
        ∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - α) := by
    refine mul_pos (mul_pos (div_pos hα0 hfac_pos) (div_pos (mul_pos hqn_pos (pow_pos hqn1_pos _))
      (pow_pos hQn_pos _))) (Finset.prod_pos fun i hi ↦ ?_)
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hi).1
    linarith
  have hIcc_split : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_notmem : (1 : ℕ) ∉ Finset.Icc 2 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hprod_lt :
      ∏ i ∈ Finset.Icc 2 (k - 1), ((i : ℝ) - (1 + α) / 2) <
        ∏ i ∈ Finset.Icc 2 (k - 1), ((i : ℝ) - (1 - α) / 2) := by
    refine finset_prod_lt_prod_of_pos (Finset.Icc 2 (k - 1)) (fun i hi ↦ ?_) (fun i _ ↦ ?_)
      ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    · have hi2 : (2 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr (Finset.mem_Icc.mp hi).1
      linarith
    · linarith
  have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.Icc 2 (k - 1), ((i : ℝ) - (1 + α) / 2) := by
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have hi2 : (2 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr (Finset.mem_Icc.mp hi).1
    linarith
  have hq_pow_le : q n * q (n + 1) ^ (k - 1) ≤ q n ^ k := by
    calc
      q n * q (n + 1) ^ (k - 1) ≤ q n * q n ^ (k - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqn1_pos.le (hq_anti n hn) _) hqn_pos.le
      _ = q n ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hI3_lt_I2 :
      ((1 + α) / 2 / (k.factorial : ℝ)) *
          (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) *
          ∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - (1 + α) / 2) <
        ((1 - α) / 2 / (k.factorial : ℝ)) * (q n ^ k / copsonPartialSum q n ^ k) *
          ∏ i ∈ Finset.Icc 1 (k - 1), ((i : ℝ) - (1 - α) / 2) := by
    rw [hIcc_split, Finset.prod_insert h1_notmem, Finset.prod_insert h1_notmem]
    simp only [Nat.cast_one]
    have hcoeff_eq :
        ((1 + α) / 2 / (k.factorial : ℝ)) * (1 - (1 + α) / 2) =
          ((1 - α) / 2 / (k.factorial : ℝ)) * (1 - (1 - α) / 2) := by ring
    have hcoeff_pos : 0 < ((1 - α) / 2 / (k.factorial : ℝ)) * (1 - (1 - α) / 2) := by
      have h1 : 0 < (1 - α) / 2 := by linarith
      have h2 : 0 < 1 - (1 - α) / 2 := by linarith
      exact mul_pos (div_pos h1 hfac_pos) h2
    calc
      ((1 + α) / 2 / ↑k.factorial) * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) *
          ((1 - (1 + α) / 2) * ∏ i ∈ Finset.Icc 2 (k - 1), ((i : ℝ) - (1 + α) / 2))
        = (((1 - α) / 2 / ↑k.factorial) * (1 - (1 - α) / 2)) *
            ((q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) *
              ∏ i ∈ Finset.Icc 2 (k - 1), ((i : ℝ) - (1 + α) / 2)) := by
          rw [← hcoeff_eq]
          ring
      _ < (((1 - α) / 2 / ↑k.factorial) * (1 - (1 - α) / 2)) *
            ((q n ^ k / copsonPartialSum q n ^ k) *
              ∏ i ∈ Finset.Icc 2 (k - 1), ((i : ℝ) - (1 - α) / 2)) := by
          refine mul_lt_mul_of_pos_left ?_ hcoeff_pos
          exact mul_lt_mul'
            (div_le_div_of_nonneg_right hq_pow_le (pow_pos hQn_pos _).le)
            hprod_lt hprod_nonneg (div_pos (pow_pos hqn_pos _) (pow_pos hQn_pos _))
      _ = ((1 - α) / 2 / ↑k.factorial) * (q n ^ k / copsonPartialSum q n ^ k) *
            ((1 - (1 - α) / 2) * ∏ i ∈ Finset.Icc 2 (k - 1), ((i : ℝ) - (1 - α) / 2)) := by ring
  linarith

private lemma copsonBinomTerm_pos_four {q : ℕ → ℝ} (hq_pos : ∀ m ≥ 1, 0 < q m)
    (hq_anti : ∀ m ≥ 1, q (m + 1) ≤ q m) {α : ℝ} (hα : α ∈ Set.Ico (1 / 3 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < copsonBinomTerm q α n 4 := by
  rw [copsonBinomTerm_prod_form q α n (by omega)]
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc3]
  simp only [Finset.prod_insert, Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_singleton, Nat.cast_one,
    Nat.cast_ofNat]
  have hqn_pos : 0 < q n := hq_pos n hn
  have hqn1_pos : 0 < q (n + 1) := hq_pos (n + 1) (by omega)
  have hQn_pos : 0 < copsonPartialSum q n := copsonPartialSum_pos hq_pos hn
  have hq4 : q n * q (n + 1) ^ 3 ≤ q n ^ 4 := by
    calc
      q n * q (n + 1) ^ 3 ≤ q n * q n ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqn1_pos.le (hq_anti n hn) 3) hqn_pos.le
      _ = q n ^ 4 := by ring
  have hγ1_prod_pos :
      0 < (1 - α) / 2 / ↑(Nat.factorial 4) *
        ((1 - (1 - α) / 2) * ((2 - (1 - α) / 2) * (3 - (1 - α) / 2))) := by
    have h0 : 0 < (1 - α) / 2 := by linarith [hα.2]
    have h1 : 0 < 1 - (1 - α) / 2 := by linarith [hα.1]
    have h2 : 0 < 2 - (1 - α) / 2 := by linarith [hα.1]
    have h3 : 0 < 3 - (1 - α) / 2 := by linarith [hα.1]
    have hfac : (0 : ℝ) < (Nat.factorial 4 : ℝ) := by norm_num
    exact mul_pos (div_pos h0 hfac) (mul_pos h1 (mul_pos h2 h3))
  have hJ1_pos :
      0 < (α ^ 2 - 6 * α + 5) * (7 * α ^ 2 - 6 * α + 3) / 192 := by
    have hf1 : 0 < α ^ 2 - 6 * α + 5 := by nlinarith [hα.1, hα.2]
    have hf2 : 0 < 7 * α ^ 2 - 6 * α + 3 := by nlinarith [sq_nonneg (α - 3 / 7)]
    exact div_pos (mul_pos hf1 hf2) (by norm_num)
  have hbase_pos : 0 < q n * q (n + 1) ^ 3 / copsonPartialSum q n ^ 4 :=
    div_pos (mul_pos hqn_pos (pow_pos hqn1_pos 3)) (pow_pos hQn_pos 4)
  have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  have h4 : (4 - 1 : ℕ) = 3 := rfl
  rw [h4]
  rw [hfac4] at hγ1_prod_pos ⊢
  have hmono :
      ((1 - α) / 2 / 24 * ((1 - (1 - α) / 2) * ((2 - (1 - α) / 2) * (3 - (1 - α) / 2)))) *
          (q n * q (n + 1) ^ 3 / copsonPartialSum q n ^ 4) ≤
        ((1 - α) / 2 / 24 * ((1 - (1 - α) / 2) * ((2 - (1 - α) / 2) * (3 - (1 - α) / 2)))) *
          (q n ^ 4 / copsonPartialSum q n ^ 4) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hq4 (pow_pos hQn_pos 4).le) hγ1_prod_pos.le
  have hpoly_id :
      ((α ^ 2 - 6 * α + 5) * (7 * α ^ 2 - 6 * α + 3) / 192) *
          (q n * q (n + 1) ^ 3 / copsonPartialSum q n ^ 4) =
        (-1 : ℝ) ^ 3 *
            (α / 24 * (q n * q (n + 1) ^ 3 / copsonPartialSum q n ^ 4) *
              ((1 - α) * ((2 - α) * (3 - α)))) +
          (1 - α) / 2 / 24 * (q n * q (n + 1) ^ 3 / copsonPartialSum q n ^ 4) *
            ((1 - (1 - α) / 2) * ((2 - (1 - α) / 2) * (3 - (1 - α) / 2))) -
          (-1 : ℝ) ^ 3 *
            ((1 + α) / 2 / 24 * (q n * q (n + 1) ^ 3 / copsonPartialSum q n ^ 4) *
              ((1 - (1 + α) / 2) * ((2 - (1 + α) / 2) * (3 - (1 + α) / 2)))) := by ring
  linarith [mul_pos hJ1_pos hbase_pos]

private lemma J2_poly_pos_left {α : ℝ} (hα1 : 1 / 3 ≤ α) (hα2 : α ≤ 27 / 50) :
    0 < 31 * α ^ 6 - 480 * α ^ 5 + 2515 * α ^ 4 - 7200 * α ^ 3 +
      8029 * α ^ 2 - 3840 * α + 945 := by
  let p : ℝ → ℝ := fun x ↦
    31 * x ^ 6 - 480 * x ^ 5 + 2515 * x ^ 4 - 7200 * x ^ 3 + 8029 * x ^ 2 - 3840 * x + 945
  let p1 : ℝ → ℝ := fun x ↦
    186 * x ^ 5 - 2400 * x ^ 4 + 10060 * x ^ 3 - 21600 * x ^ 2 + 16058 * x - 3840
  let p2 : ℝ → ℝ := fun x ↦
    930 * x ^ 4 - 9600 * x ^ 3 + 30180 * x ^ 2 - 43200 * x + 16058
  let p3 : ℝ → ℝ := fun x ↦
    3720 * x ^ 3 - 28800 * x ^ 2 + 60360 * x - 43200
  let p4 : ℝ → ℝ := fun x ↦
    11160 * x ^ 2 - 57600 * x + 60360
  have hp : ∀ x : ℝ, HasDerivAt p (p1 x) x := by
    intro x
    dsimp only [p, p1]
    convert ((((((hasDerivAt_pow 6 x).const_mul 31).sub ((hasDerivAt_pow 5 x).const_mul 480)).add
      ((hasDerivAt_pow 4 x).const_mul 2515)).sub ((hasDerivAt_pow 3 x).const_mul 7200)).add
      ((hasDerivAt_pow 2 x).const_mul 8029)).sub ((hasDerivAt_id x).const_mul 3840)
      |>.add (hasDerivAt_const x 945) using 1
    · funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · ring
  have hp1 : ∀ x : ℝ, HasDerivAt p1 (p2 x) x := by
    intro x
    dsimp only [p1, p2]
    convert (((((hasDerivAt_pow 5 x).const_mul 186).sub ((hasDerivAt_pow 4 x).const_mul 2400)).add
      ((hasDerivAt_pow 3 x).const_mul 10060)).sub ((hasDerivAt_pow 2 x).const_mul 21600)).add
      ((hasDerivAt_id x).const_mul 16058) |>.sub (hasDerivAt_const x 3840) using 1
    · funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · ring
  have hp2 : ∀ x : ℝ, HasDerivAt p2 (p3 x) x := by
    intro x
    dsimp only [p2, p3]
    convert ((((hasDerivAt_pow 4 x).const_mul 930).sub ((hasDerivAt_pow 3 x).const_mul 9600)).add
      ((hasDerivAt_pow 2 x).const_mul 30180)).sub ((hasDerivAt_id x).const_mul 43200)
      |>.add (hasDerivAt_const x 16058) using 1
    · funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · ring
  have hp3 : ∀ x : ℝ, HasDerivAt p3 (p4 x) x := by
    intro x
    dsimp only [p3, p4]
    convert (((hasDerivAt_pow 3 x).const_mul 3720).sub ((hasDerivAt_pow 2 x).const_mul 28800)).add
      ((hasDerivAt_id x).const_mul 60360) |>.sub (hasDerivAt_const x 43200) using 1
    · funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · ring
  have hp4_pos : ∀ x ∈ Set.Ioo (1 / 3 : ℝ) (27 / 50), 0 < p4 x := by
    intro x hx
    dsimp only [p4]
    nlinarith [hx.1, hx.2, sq_nonneg x]
  have hmono3 : StrictMonoOn p3 (Set.Icc (1 / 3 : ℝ) (27 / 50)) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (fun x _ ↦ hp3 x) hp4_pos
  have hp3_end : p3 (27 / 50) < 0 := by dsimp only [p3]; norm_num
  have hp3_neg : ∀ x ∈ Set.Ioo (1 / 3 : ℝ) (27 / 50), p3 x < 0 := fun x hx ↦
    lt_trans (hmono3 ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2) hp3_end
  have hmono2 : StrictMonoOn (fun x ↦ -p2 x) (Set.Icc (1 / 3 : ℝ) (27 / 50)) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (fun x _ ↦ (hp2 x).neg)
      (fun x hx ↦ neg_pos.mpr (hp3_neg x hx))
  have hp2_end : 0 < p2 (27 / 50) := by dsimp only [p2]; norm_num
  have hp2_pos : ∀ x ∈ Set.Ioo (1 / 3 : ℝ) (27 / 50), 0 < p2 x := by
    intro x hx
    have hlt := hmono2 ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2
    linarith
  have hmono1 : StrictMonoOn p1 (Set.Icc (1 / 3 : ℝ) (27 / 50)) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (fun x _ ↦ hp1 x) hp2_pos
  have hp1_end : p1 (27 / 50) < 0 := by dsimp only [p1]; norm_num
  have hp1_neg : ∀ x ∈ Set.Ioo (1 / 3 : ℝ) (27 / 50), p1 x < 0 := fun x hx ↦
    lt_trans (hmono1 ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2) hp1_end
  have hmono0 : StrictMonoOn (fun x ↦ -p x) (Set.Icc (1 / 3 : ℝ) (27 / 50)) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (fun x _ ↦ (hp x).neg)
      (fun x hx ↦ neg_pos.mpr (hp1_neg x hx))
  have hp_end : 0 < p (27 / 50) := by dsimp only [p]; norm_num
  rcases eq_or_lt_of_le hα2 with rfl | hlt
  · exact hp_end
  · have hstep := hmono0 ⟨hα1, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
    linarith

private lemma J2_poly_pos_right {α : ℝ} (hα1 : 27 / 50 ≤ α) (hα2 : α < 1) :
    0 < 31 * α ^ 6 - 480 * α ^ 5 + 2515 * α ^ 4 - 7200 * α ^ 3 +
      8029 * α ^ 2 - 3840 * α + 945 := by
  let f : ℝ → ℝ := fun x ↦
    -31 * x ^ 5 + 201 * x ^ 4 - 706 * x ^ 3 + 846 * x ^ 2 - 415 * x + 105
  let f' : ℝ → ℝ := fun x ↦
    -155 * x ^ 4 + 804 * x ^ 3 - 2118 * x ^ 2 + 1692 * x - 415
  have hf : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    dsimp only [f, f']
    convert (((((hasDerivAt_pow 5 x).const_mul (-31)).add ((hasDerivAt_pow 4 x).const_mul 201)).sub
      ((hasDerivAt_pow 3 x).const_mul 706)).add ((hasDerivAt_pow 2 x).const_mul 846)).sub
      ((hasDerivAt_id x).const_mul 415) |>.add (hasDerivAt_const x 105) using 1
    · funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · ring
  have hf'_neg : ∀ x ∈ Set.Ioo (27 / 50 : ℝ) 1, f' x < 0 := by
    intro x hx
    dsimp only [f']
    have hu : 0 < x - 27 / 50 := sub_pos.mpr hx.1
    have hsq1 : 0 ≤ (x - 27 / 50) ^ 2 * (5 * (x - 27 / 50) - 8) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsq2 : 0 ≤ (x - 27 / 50 - 1 / 100) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  have hmono : StrictMonoOn (fun x ↦ -f x) (Set.Icc (27 / 50 : ℝ) 1) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (fun x _ ↦ (hf x).neg)
      (fun x hx ↦ neg_pos.mpr (hf'_neg x hx))
  have hf_one : f 1 = 0 := by dsimp only [f]; norm_num
  have hlt := hmono ⟨hα1, hα2.le⟩ ⟨by norm_num, le_rfl⟩ hα2
  have hf_pos : 0 < f α := by linarith
  have hfac :
      31 * α ^ 6 - 480 * α ^ 5 + 2515 * α ^ 4 - 7200 * α ^ 3 +
        8029 * α ^ 2 - 3840 * α + 945 = (9 - α) * f α := by
    dsimp only [f]
    ring
  rw [hfac]
  exact mul_pos (by linarith) hf_pos

private lemma copsonBinomTerm_pos_six {q : ℕ → ℝ} (hq_pos : ∀ m ≥ 1, 0 < q m)
    (hq_anti : ∀ m ≥ 1, q (m + 1) ≤ q m) {α : ℝ} (hα : α ∈ Set.Ico (1 / 3 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < copsonBinomTerm q α n 6 := by
  rw [copsonBinomTerm_prod_form q α n (by omega)]
  have hIcc5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [hIcc5]
  simp only [Finset.prod_insert, Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_singleton, Nat.cast_one,
    Nat.cast_ofNat]
  have hqn_pos : 0 < q n := hq_pos n hn
  have hqn1_pos : 0 < q (n + 1) := hq_pos (n + 1) (by omega)
  have hQn_pos : 0 < copsonPartialSum q n := copsonPartialSum_pos hq_pos hn
  have hq6 : q n * q (n + 1) ^ 5 ≤ q n ^ 6 := by
    calc
      q n * q (n + 1) ^ 5 ≤ q n * q n ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqn1_pos.le (hq_anti n hn) 5) hqn_pos.le
      _ = q n ^ 6 := by ring
  have hγ1_prod_pos :
      0 < (1 - α) / 2 / ↑(Nat.factorial 6) *
        ((1 - (1 - α) / 2) * ((2 - (1 - α) / 2) *
          ((3 - (1 - α) / 2) * ((4 - (1 - α) / 2) * (5 - (1 - α) / 2))))) := by
    have h0 : 0 < (1 - α) / 2 := by linarith [hα.2]
    have h1 : 0 < 1 - (1 - α) / 2 := by linarith [hα.1]
    have h2 : 0 < 2 - (1 - α) / 2 := by linarith [hα.1]
    have h3 : 0 < 3 - (1 - α) / 2 := by linarith [hα.1]
    have h4 : 0 < 4 - (1 - α) / 2 := by linarith [hα.1]
    have h5 : 0 < 5 - (1 - α) / 2 := by linarith [hα.1]
    have hfac : (0 : ℝ) < (Nat.factorial 6 : ℝ) := by norm_num
    exact mul_pos (div_pos h0 hfac) (mul_pos h1 (mul_pos h2 (mul_pos h3 (mul_pos h4 h5))))
  have hpoly_pos :
      0 < (31 * α ^ 6 - 480 * α ^ 5 + 2515 * α ^ 4 - 7200 * α ^ 3 +
        8029 * α ^ 2 - 3840 * α + 945) / 23040 := by
    refine div_pos ?_ (by norm_num)
    rcases le_or_gt α (27 / 50 : ℝ) with hle | hgt
    · exact J2_poly_pos_left hα.1 hle
    · exact J2_poly_pos_right hgt.le hα.2
  have hbase_pos : 0 < q n * q (n + 1) ^ 5 / copsonPartialSum q n ^ 6 :=
    div_pos (mul_pos hqn_pos (pow_pos hqn1_pos 5)) (pow_pos hQn_pos 6)
  have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num
  have h6 : (6 - 1 : ℕ) = 5 := rfl
  rw [h6]
  rw [hfac6] at hγ1_prod_pos ⊢
  have hmono :
      ((1 - α) / 2 / 720 * ((1 - (1 - α) / 2) * ((2 - (1 - α) / 2) *
          ((3 - (1 - α) / 2) * ((4 - (1 - α) / 2) * (5 - (1 - α) / 2)))))) *
          (q n * q (n + 1) ^ 5 / copsonPartialSum q n ^ 6) ≤
        ((1 - α) / 2 / 720 * ((1 - (1 - α) / 2) * ((2 - (1 - α) / 2) *
            ((3 - (1 - α) / 2) * ((4 - (1 - α) / 2) * (5 - (1 - α) / 2)))))) *
          (q n ^ 6 / copsonPartialSum q n ^ 6) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hq6 (pow_pos hQn_pos 6).le) hγ1_prod_pos.le
  have hpoly_id :
      ((31 * α ^ 6 - 480 * α ^ 5 + 2515 * α ^ 4 - 7200 * α ^ 3 +
          8029 * α ^ 2 - 3840 * α + 945) / 23040) *
          (q n * q (n + 1) ^ 5 / copsonPartialSum q n ^ 6) =
        (-1 : ℝ) ^ 5 *
            (α / 720 * (q n * q (n + 1) ^ 5 / copsonPartialSum q n ^ 6) *
              ((1 - α) * ((2 - α) * ((3 - α) * ((4 - α) * (5 - α)))))) +
          (1 - α) / 2 / 720 * (q n * q (n + 1) ^ 5 / copsonPartialSum q n ^ 6) *
            ((1 - (1 - α) / 2) * ((2 - (1 - α) / 2) *
              ((3 - (1 - α) / 2) * ((4 - (1 - α) / 2) * (5 - (1 - α) / 2))))) -
          (-1 : ℝ) ^ 5 *
            ((1 + α) / 2 / 720 * (q n * q (n + 1) ^ 5 / copsonPartialSum q n ^ 6) *
              ((1 - (1 + α) / 2) * ((2 - (1 + α) / 2) *
                ((3 - (1 + α) / 2) * ((4 - (1 + α) / 2) * (5 - (1 + α) / 2)))))) := by ring
  linarith [mul_pos hpoly_pos hbase_pos]

private lemma H_poly_pos {α : ℝ} (hα : α ∈ Set.Ico (1 / 3 : ℝ) 1) :
    0 < 85 * α ^ 5 - 1187 * α ^ 4 + 8654 * α ^ 3 - 24898 * α ^ 2 + 46941 * α - 10395 := by
  let h : ℝ → ℝ := fun x ↦
    85 * x ^ 5 - 1187 * x ^ 4 + 8654 * x ^ 3 - 24898 * x ^ 2 + 46941 * x - 10395
  let h1 : ℝ → ℝ := fun x ↦
    425 * x ^ 4 - 4748 * x ^ 3 + 25962 * x ^ 2 - 49796 * x + 46941
  let h2 : ℝ → ℝ := fun x ↦
    1700 * x ^ 3 - 14244 * x ^ 2 + 51924 * x - 49796
  let h3 : ℝ → ℝ := fun x ↦
    12 * (425 * x ^ 2 - 2374 * x + 4327)
  have hh : ∀ x : ℝ, HasDerivAt h (h1 x) x := by
    intro x
    dsimp only [h, h1]
    convert (((((hasDerivAt_pow 5 x).const_mul 85).sub ((hasDerivAt_pow 4 x).const_mul 1187)).add
      ((hasDerivAt_pow 3 x).const_mul 8654)).sub ((hasDerivAt_pow 2 x).const_mul 24898)).add
      ((hasDerivAt_id x).const_mul 46941) |>.sub (hasDerivAt_const x 10395) using 1
    · funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · ring
  have hh1 : ∀ x : ℝ, HasDerivAt h1 (h2 x) x := by
    intro x
    dsimp only [h1, h2]
    convert ((((hasDerivAt_pow 4 x).const_mul 425).sub ((hasDerivAt_pow 3 x).const_mul 4748)).add
      ((hasDerivAt_pow 2 x).const_mul 25962)).sub ((hasDerivAt_id x).const_mul 49796)
      |>.add (hasDerivAt_const x 46941) using 1
    · funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · ring
  have hh2 : ∀ x : ℝ, HasDerivAt h2 (h3 x) x := by
    intro x
    dsimp only [h2, h3]
    convert (((hasDerivAt_pow 3 x).const_mul 1700).sub ((hasDerivAt_pow 2 x).const_mul 14244)).add
      ((hasDerivAt_id x).const_mul 51924) |>.sub (hasDerivAt_const x 49796) using 1
    · funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    · ring
  have hh3_pos : ∀ x ∈ Set.Ioo (1 / 3 : ℝ) 1, 0 < h3 x := by
    intro x _
    dsimp only [h3]
    nlinarith [sq_nonneg (x - 1187 / 425)]
  have hmono2 : StrictMonoOn h2 (Set.Icc (1 / 3 : ℝ) 1) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (fun x _ ↦ hh2 x) hh3_pos
  have hh2_end : h2 1 < 0 := by dsimp only [h2]; norm_num
  have hh2_neg : ∀ x ∈ Set.Ioo (1 / 3 : ℝ) 1, h2 x < 0 := fun x hx ↦
    lt_trans (hmono2 ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2) hh2_end
  have hmono1 : StrictMonoOn (fun x ↦ -h1 x) (Set.Icc (1 / 3 : ℝ) 1) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (fun x _ ↦ (hh1 x).neg)
      (fun x hx ↦ neg_pos.mpr (hh2_neg x hx))
  have hh1_end : 0 < h1 1 := by dsimp only [h1]; norm_num
  have hh1_pos : ∀ x ∈ Set.Ioo (1 / 3 : ℝ) 1, 0 < h1 x := by
    intro x hx
    have hlt := hmono1 ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2
    linarith
  have hmono0 : StrictMonoOn h (Set.Icc (1 / 3 : ℝ) 1) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (fun x _ ↦ hh x) hh1_pos
  have hh_start : 0 < h (1 / 3) := by dsimp only [h]; norm_num
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · exact hh_start
  · exact lt_trans hh_start (hmono0 ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hα.2.le⟩ hgt)

private lemma M1_poly_nonneg {α : ℝ} (hα : α ∈ Set.Ico (1 / 3 : ℝ) 1) :
    α * ∏ i ∈ Finset.Icc (1 : ℕ) 7, ((i : ℝ) - α) ≤
      ((1 - α) / 2) * ∏ i ∈ Finset.Icc (1 : ℕ) 7, ((i : ℝ) - (1 - α) / 2) := by
  have hIcc7 : Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hIcc7]
  simp only [Finset.prod_insert, Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_singleton, Nat.cast_one,
    Nat.cast_ofNat]
  have hH : 0 < 85 * α ^ 5 - 1187 * α ^ 4 + 8654 * α ^ 3 - 24898 * α ^ 2 + 46941 * α - 10395 :=
    H_poly_pos hα
  have hfac1 : 0 ≤ 1 - α := by linarith [hα.2]
  have hfac2 : 0 ≤ 3 * α - 1 := by linarith [hα.1]
  have hfac3 : 0 ≤ 13 - α := by linarith [hα.2]
  have hM1 :
      0 ≤ ((1 - α) * (3 * α - 1) * (13 - α) / 256) *
        (85 * α ^ 5 - 1187 * α ^ 4 + 8654 * α ^ 3 - 24898 * α ^ 2 + 46941 * α - 10395) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hfac1 hfac2) hfac3) (by norm_num)) hH.le
  linarith

private lemma copsonBinomTerm_pos_of_even_ge_eight {q : ℕ → ℝ} (hq_pos : ∀ m ≥ 1, 0 < q m)
    (hq_anti : ∀ m ≥ 1, q (m + 1) ≤ q m) {α : ℝ} (hα : α ∈ Set.Ico (1 / 3 : ℝ) 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 8 ≤ k) (hk_even : Even k) :
    0 < copsonBinomTerm q α n k := by
  have hk_odd : Odd (k - 1) := by
    obtain ⟨m, rfl⟩ := hk_even
    rw [show m + m - 1 = 2 * (m - 1) + 1 by omega]
    exact odd_two_mul_add_one (m - 1)
  rw [copsonBinomTerm_prod_form q α n (by omega), hk_odd.neg_one_pow]
  have hqn_pos : 0 < q n := hq_pos n hn
  have hqn1_pos : 0 < q (n + 1) := hq_pos (n + 1) (by omega)
  have hQn_pos : 0 < copsonPartialSum q n := copsonPartialSum_pos hq_pos hn
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hI3_pos :
      0 < ((1 + α) / 2 / (k.factorial : ℝ)) *
        (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) *
        ∏ i ∈ Finset.Icc (1 : ℕ) (k - 1), ((i : ℝ) - (1 + α) / 2) := by
    refine mul_pos (mul_pos (div_pos (by linarith [hα.1]) hfac_pos)
      (div_pos (mul_pos hqn_pos (pow_pos hqn1_pos _)) (pow_pos hQn_pos _)))
      (Finset.prod_pos fun i hi ↦ ?_)
    have hi1_nat : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi1_nat
    linarith [hα.2]
  have hIcc_split :
      Finset.Icc (1 : ℕ) (k - 1) = Finset.Icc (1 : ℕ) 7 ∪ Finset.Icc (8 : ℕ) (k - 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (1 : ℕ) 7) (Finset.Icc (8 : ℕ) (k - 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2
    omega
  have hprod_tail_nonneg : 0 ≤ ∏ i ∈ Finset.Icc (8 : ℕ) (k - 1), ((i : ℝ) - α) := by
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have hi8_nat : 8 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi8 : (8 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr hi8_nat
    linarith [hα.2]
  have hprod_tail_le :
      ∏ i ∈ Finset.Icc (8 : ℕ) (k - 1), ((i : ℝ) - α) ≤
        ∏ i ∈ Finset.Icc (8 : ℕ) (k - 1), ((i : ℝ) - (1 - α) / 2) := by
    refine finset_prod_le_prod_of_nonneg (Finset.Icc (8 : ℕ) (k - 1)) (fun i hi ↦ ?_) (fun i _ ↦ ?_)
    · have hi8_nat : 8 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi8 : (8 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr hi8_nat
      linarith [hα.2]
    · linarith [hα.1]
  have hprod_head_nonneg : 0 ≤ α * ∏ i ∈ Finset.Icc (1 : ℕ) 7, ((i : ℝ) - α) := by
    refine mul_nonneg (by linarith [hα.1]) (Finset.prod_nonneg fun i hi ↦ ?_)
    have hi1_nat : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi1_nat
    linarith [hα.2]
  have hq_pow_le : q n * q (n + 1) ^ (k - 1) ≤ q n ^ k := by
    calc
      q n * q (n + 1) ^ (k - 1) ≤ q n * q n ^ (k - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqn1_pos.le (hq_anti n hn) _) hqn_pos.le
      _ = q n ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hI1_le_I2 :
      (α / (k.factorial : ℝ)) * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) *
          ∏ i ∈ Finset.Icc (1 : ℕ) (k - 1), ((i : ℝ) - α) ≤
        ((1 - α) / 2 / (k.factorial : ℝ)) * (q n ^ k / copsonPartialSum q n ^ k) *
          ∏ i ∈ Finset.Icc (1 : ℕ) (k - 1), ((i : ℝ) - (1 - α) / 2) := by
    rw [hIcc_split, Finset.prod_union hdisj, Finset.prod_union hdisj]
    have hprod_le :
        (α * ∏ i ∈ Finset.Icc (1 : ℕ) 7, ((i : ℝ) - α)) *
            ∏ i ∈ Finset.Icc (8 : ℕ) (k - 1), ((i : ℝ) - α) ≤
          (((1 - α) / 2) * ∏ i ∈ Finset.Icc (1 : ℕ) 7, ((i : ℝ) - (1 - α) / 2)) *
            ∏ i ∈ Finset.Icc (8 : ℕ) (k - 1), ((i : ℝ) - (1 - α) / 2) :=
      mul_le_mul (M1_poly_nonneg hα) hprod_tail_le hprod_tail_nonneg
        (le_trans hprod_head_nonneg (M1_poly_nonneg hα))
    have hbase_le :
        (1 / (k.factorial : ℝ)) * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) ≤
          (1 / (k.factorial : ℝ)) * (q n ^ k / copsonPartialSum q n ^ k) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hq_pow_le (pow_pos hQn_pos _).le) (by positivity)
    calc
      (α / ↑k.factorial) * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k) *
          ((∏ i ∈ Finset.Icc (1 : ℕ) 7, ((i : ℝ) - α)) *
            ∏ i ∈ Finset.Icc (8 : ℕ) (k - 1), ((i : ℝ) - α))
        = ((1 / ↑k.factorial) * (q n * q (n + 1) ^ (k - 1) / copsonPartialSum q n ^ k)) *
            ((α * ∏ i ∈ Finset.Icc (1 : ℕ) 7, ((i : ℝ) - α)) *
              ∏ i ∈ Finset.Icc (8 : ℕ) (k - 1), ((i : ℝ) - α)) := by ring
      _ ≤ ((1 / ↑k.factorial) * (q n ^ k / copsonPartialSum q n ^ k)) *
            ((((1 - α) / 2) * ∏ i ∈ Finset.Icc (1 : ℕ) 7, ((i : ℝ) - (1 - α) / 2)) *
              ∏ i ∈ Finset.Icc (8 : ℕ) (k - 1), ((i : ℝ) - (1 - α) / 2)) :=
          mul_le_mul hbase_le hprod_le
            (mul_nonneg hprod_head_nonneg hprod_tail_nonneg)
            (by positivity)
      _ = ((1 - α) / 2 / ↑k.factorial) * (q n ^ k / copsonPartialSum q n ^ k) *
            ((∏ i ∈ Finset.Icc (1 : ℕ) 7, ((i : ℝ) - (1 - α) / 2)) *
              ∏ i ∈ Finset.Icc (8 : ℕ) (k - 1), ((i : ℝ) - (1 - α) / 2)) := by ring
  linarith

/-- Strict positivity of the binomial expansion coefficients $C_k(q, \alpha) > 0$ for all $k \ge 3$
and $\alpha \in [1/3, 1)$ when $(q_n)$ is positive and non-increasing (Lemma 3.1). -/
theorem copsonBinomTerm_pos {q : ℕ → ℝ} (hq_pos : ∀ m ≥ 1, 0 < q m)
    (hq_anti : ∀ m ≥ 1, q (m + 1) ≤ q m) {α : ℝ} (hα : α ∈ Set.Ico (1 / 3 : ℝ) 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    0 < copsonBinomTerm q α n k := by
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · obtain ⟨m, rfl⟩ := hk_even
    rcases eq_or_lt_of_le (show 2 ≤ m by omega) with rfl | hm2
    · exact copsonBinomTerm_pos_four hq_pos hq_anti hα hn
    · rcases eq_or_lt_of_le (show 3 ≤ m by omega) with rfl | hm3
      · exact copsonBinomTerm_pos_six hq_pos hq_anti hα hn
      · exact copsonBinomTerm_pos_of_even_ge_eight hq_pos hq_anti hα hn (by omega) ⟨m, rfl⟩
  · exact copsonBinomTerm_pos_of_odd hq_pos hq_anti hα hn hk hk_odd

/-! ### Lemma 3.2 and Theorem 3.3: Pointwise Weight Bound and Improved Copson Inequality -/

/-- Strict lower bound on the Copson weight $w_n(q, Q)$ for positive non-increasing $(q_n)$ and
$\alpha \in [1/3, 1)$ (Lemma 3.2). -/
theorem copsonWeight_gt_of_antitone {q : ℕ → ℝ} (hq_pos : ∀ m ≥ 1, 0 < q m)
    (hq_anti : ∀ m ≥ 1, q (m + 1) ≤ q m) {α : ℝ} (hα : α ∈ Set.Ico (1 / 3 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ((α - 1) ^ 2 / 4) * (q n / copsonPartialSum q n ^ (2 - α)) < copsonWeight q α n := by
  have hqn_pos : 0 < q n := hq_pos n hn
  have hqn1_pos : 0 < q (n + 1) := hq_pos (n + 1) (by omega)
  have hQn_pos : 0 < copsonPartialSum q n := copsonPartialSum_pos hq_pos hn
  have hqn_le_Qn : q n ≤ copsonPartialSum q n := self_le_copsonPartialSum hq_pos hn
  have hqn1_le_qn : q (n + 1) ≤ q n := hq_anti n hn
  let x : ℝ := q (n + 1) / copsonPartialSum q n
  let y : ℝ := -(q n / copsonPartialSum q n)
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have : 0 < x := div_pos hqn1_pos hQn_pos
      linarith
    · rw [div_le_one hQn_pos]
      exact le_trans hqn1_le_qn hqn_le_Qn
  have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp only [y]
      rw [neg_le, neg_neg, div_le_one hQn_pos]
      exact hqn_le_Qn
    · dsimp only [y]
      have : 0 < q n / copsonPartialSum q n := div_pos hqn_pos hQn_pos
      linarith
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  have hγ2_mem : (1 + α) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hγ1_mem : (1 - α) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hs1 := (hasSum_choose_Icc hα_mem.1 hα_mem.2 hx_mem).mul_left (q n / q (n + 1))
  have hs2 := (hasSum_choose_Icc hγ2_mem.1 hγ2_mem.2 hx_mem).mul_left (q n / q (n + 1))
  have hs3 := hasSum_choose_Icc hγ1_mem.1 hγ1_mem.2 hy_mem
  let term : ℕ → ℝ := fun k ↦
    (q n / q (n + 1)) * (Ring.choose α k * x ^ k) -
      Ring.choose ((1 - α) / 2) k * y ^ k -
      (q n / q (n + 1)) * (Ring.choose ((1 + α) / 2) k * x ^ k)
  have hs_comb :
      HasSum term
        ((q n / q (n + 1)) * (1 + x) ^ α - (1 + y) ^ ((1 - α) / 2) -
          (q n / q (n + 1)) * (1 + x) ^ ((1 + α) / 2)) :=
    (hs1.sub hs3).sub hs2
  have h012 :
      ∑ k ∈ Finset.range 3, term k =
        -1 + ((1 - α ^ 2) / 8 * (q n ^ 2 / copsonPartialSum q n ^ 2) -
          (1 - α) * (3 * α - 1) / 8 * (q n * q (n + 1) / copsonPartialSum q n ^ 2)) := by
    dsimp only [term]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Ring.choose_zero_right, Ring.choose_one_right, choose_two_right, pow_zero, pow_one,
      mul_one]
    dsimp only [x, y]
    field_simp [hqn_pos.ne', hqn1_pos.ne', hQn_pos.ne']
    ring
  have htail_eq :
      (fun m : ℕ ↦ term (m + 3)) = fun m : ℕ ↦ copsonBinomTerm q α n (m + 3) := by
    ext m
    dsimp only [term]
    rw [copsonBinomTerm_def]
    dsimp only [x, y]
    have hm_sub : m + 3 - 1 = m + 2 := rfl
    rw [hm_sub]
    have hx_pow :
        (q (n + 1) / copsonPartialSum q n) ^ (m + 3) =
          q (n + 1) * q (n + 1) ^ (m + 2) / copsonPartialSum q n ^ (m + 3) := by
      rw [div_pow, pow_succ']
    have hy_pow :
        (-(q n / copsonPartialSum q n)) ^ (m + 3) =
          (-1 : ℝ) ^ (m + 3) * (q n ^ (m + 3) / copsonPartialSum q n ^ (m + 3)) := by
      rw [neg_eq_neg_one_mul (q n / copsonPartialSum q n), mul_pow, div_pow]
    rw [hx_pow, hy_pow]
    field_simp [hqn1_pos.ne', hQn_pos.ne']
    ring
  have hs_tail :
      HasSum (fun m : ℕ ↦ copsonBinomTerm q α n (m + 3))
        ((q n / q (n + 1)) * (1 + x) ^ α - (1 + y) ^ ((1 - α) / 2) -
            (q n / q (n + 1)) * (1 + x) ^ ((1 + α) / 2) -
          (-1 + ((1 - α ^ 2) / 8 * (q n ^ 2 / copsonPartialSum q n ^ 2) -
            (1 - α) * (3 * α - 1) / 8 * (q n * q (n + 1) / copsonPartialSum q n ^ 2)))) := by
    rw [← htail_eq, ← h012]
    refine (hasSum_nat_add_iff (f := term) 3).mpr ?_
    simpa only [sub_add_cancel] using hs_comb
  have htail_pos : 0 < ∑' m : ℕ, copsonBinomTerm q α n (m + 3) :=
    hs_tail.summable.tsum_pos
      (fun m ↦ (copsonBinomTerm_pos hq_pos hq_anti hα hn (by omega)).le) 0
      (copsonBinomTerm_pos hq_pos hq_anti hα hn (by omega))
  rw [hs_tail.tsum_eq] at htail_pos
  have hquad_le :
      ((α - 1) ^ 2 / 4) * (q n ^ 2 / copsonPartialSum q n ^ 2) ≤
        (1 - α ^ 2) / 8 * (q n ^ 2 / copsonPartialSum q n ^ 2) -
          (1 - α) * (3 * α - 1) / 8 * (q n * q (n + 1) / copsonPartialSum q n ^ 2) := by
    have hcoeff_nn : 0 ≤ (1 - α) * (3 * α - 1) / 8 := by
      have h1 : 0 ≤ 1 - α := by linarith [hα.2]
      have h2 : 0 ≤ 3 * α - 1 := by linarith [hα.1]
      positivity
    have hq_prod :
        q n * q (n + 1) / copsonPartialSum q n ^ 2 ≤ q n ^ 2 / copsonPartialSum q n ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    have hstep := mul_le_mul_of_nonneg_left hq_prod hcoeff_nn
    linarith [show ((α - 1) ^ 2 / 4) * (q n ^ 2 / copsonPartialSum q n ^ 2) =
        (1 - α ^ 2) / 8 * (q n ^ 2 / copsonPartialSum q n ^ 2) -
          (1 - α) * (3 * α - 1) / 8 * (q n ^ 2 / copsonPartialSum q n ^ 2) by ring]
  have hTn_lt :
      ((α - 1) ^ 2 / 4) * (q n ^ 2 / copsonPartialSum q n ^ 2) <
        1 + (q n / q (n + 1)) * (1 + q (n + 1) / copsonPartialSum q n) ^ α -
          (1 - q n / copsonPartialSum q n) ^ ((1 - α) / 2) -
          (q n / q (n + 1)) * (1 + q (n + 1) / copsonPartialSum q n) ^ ((1 + α) / 2) := by
    dsimp only [x, y] at htail_pos
    simp only [sub_eq_add_neg] at htail_pos ⊢
    linarith
  rw [copsonWeight_def]
  have hscale_pos : 0 < copsonPartialSum q n ^ α / q n :=
    div_pos (rpow_pos_of_pos hQn_pos α) hqn_pos
  have hlhs_eq :
      ((α - 1) ^ 2 / 4) * (q n / copsonPartialSum q n ^ (2 - α)) =
        (copsonPartialSum q n ^ α / q n) *
          (((α - 1) ^ 2 / 4) * (q n ^ 2 / copsonPartialSum q n ^ 2)) := by
    rw [Real.rpow_sub hQn_pos, Real.rpow_two]
    have hQα_ne : copsonPartialSum q n ^ α ≠ 0 := (rpow_pos_of_pos hQn_pos α).ne'
    field_simp [hqn_pos.ne', hQn_pos.ne', hQα_ne]
  rw [hlhs_eq]
  exact mul_lt_mul_of_pos_left hTn_lt hscale_pos

private lemma tsum_quad_lower_eq (A : ℕ → ℂ) (q : ℕ → ℝ) (α : ℝ) :
    ((α - 1) ^ 2 / 4) *
        ∑' m : ℕ, (q (m + 1) / copsonPartialSum q (m + 1) ^ (2 - α)) * ‖A (m + 1)‖ ^ 2 =
      ∑' m : ℕ,
        (((α - 1) ^ 2 / 4) * (q (m + 1) / copsonPartialSum q (m + 1) ^ (2 - α))) *
          ‖A (m + 1)‖ ^ 2 := by
  rw [← tsum_mul_left]
  congr 1
  ext m
  ring

/-- Non-strict two-sided improved discrete Copson inequality for any finitely supported sequence
$A : \mathbb{N} \to \mathbb{C}$ with $A_0 = 0$, positive non-increasing weight sequence $(q_n)$,
and $\alpha \in [1/3, 1)$ (Theorem 3.3, `\label{COPTHEO}` / `\ref{COPGENIMP}`). -/
theorem improved_decreasing_copson_le {A : ℕ → ℂ} (hA : HasCompactSupport A) (hA0 : A 0 = 0)
    {q : ℕ → ℝ} (hq_pos : ∀ m ≥ 1, 0 < q m) (hq_anti : ∀ m ≥ 1, q (m + 1) ≤ q m)
    {α : ℝ} (hα : α ∈ Set.Ico (1 / 3 : ℝ) 1) :
    ((α - 1) ^ 2 / 4) *
        ∑' n : ℕ, (q (n + 1) / copsonPartialSum q (n + 1) ^ (2 - α)) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, copsonWeight q α (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
    ∑' n : ℕ, copsonWeight q α (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, copsonPartialSum q (n + 1) ^ α * ‖A (n + 1) - A n‖ ^ 2 / q (n + 1) := by
  refine ⟨?_, copson_extended_hardy_le hA hA0 hq_pos hα.2⟩
  by_cases hAne : A = 0
  · subst hAne
    simp
  · rw [tsum_quad_lower_eq]
    exact (tsum_weight_lt_of_forall_lt hA hA0 hAne
      (fun m hm ↦ copsonWeight_gt_of_antitone hq_pos hq_anti hα hm)).le

/-- Strict two-sided improved discrete Copson inequality for any nontrivial finitely supported
sequence $A : \mathbb{N} \to \mathbb{C}$ with $A_0 = 0$, positive non-increasing weight sequence
$(q_n)$, and $\alpha \in [1/3, 1)$ (Theorem 3.3, `\label{COPTHEO}` / `\ref{COPGENIMP}`). -/
theorem improved_decreasing_copson {A : ℕ → ℂ} (hA : HasCompactSupport A) (hA0 : A 0 = 0)
    (hAne : A ≠ 0) {q : ℕ → ℝ} (hq_pos : ∀ m ≥ 1, 0 < q m)
    (hq_anti : ∀ m ≥ 1, q (m + 1) ≤ q m) {α : ℝ} (hα : α ∈ Set.Ico (1 / 3 : ℝ) 1) :
    ((α - 1) ^ 2 / 4) *
        ∑' n : ℕ, (q (n + 1) / copsonPartialSum q (n + 1) ^ (2 - α)) * ‖A (n + 1)‖ ^ 2 <
      ∑' n : ℕ, copsonWeight q α (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
    ∑' n : ℕ, copsonWeight q α (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, copsonPartialSum q (n + 1) ^ α * ‖A (n + 1) - A n‖ ^ 2 / q (n + 1) := by
  refine ⟨?_, copson_extended_hardy_le hA hA0 hq_pos hα.2⟩
  rw [tsum_quad_lower_eq]
  exact tsum_weight_lt_of_forall_lt hA hA0 hAne
    (fun m hm ↦ copsonWeight_gt_of_antitone hq_pos hq_anti hα hm)

/-! ### Non-Vacuity Check -/

/-- Non-vacuity check instantiating `improved_decreasing_copson` on the harmonic weight sequence
$q_n = 1/n$, $A_n = \mathbf{1}_{n=1}$, and $\alpha = 1/2$. -/
theorem improved_decreasing_copson_harmonic_half :
    let q : ℕ → ℝ := fun n ↦ 1 / (n : ℝ)
    let A : ℕ → ℂ := fun n ↦ if n = 1 then (1 : ℂ) else 0
    (((1 / 2 : ℝ) - 1) ^ 2 / 4) *
        ∑' n : ℕ, (q (n + 1) / copsonPartialSum q (n + 1) ^ (2 - (1 / 2 : ℝ))) * ‖A (n + 1)‖ ^ 2 <
      ∑' n : ℕ, copsonWeight q (1 / 2 : ℝ) (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
    ∑' n : ℕ, copsonWeight q (1 / 2 : ℝ) (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, copsonPartialSum q (n + 1) ^ (1 / 2 : ℝ) * ‖A (n + 1) - A n‖ ^ 2 / q (n + 1) := by
  intro q A
  have hA : HasCompactSupport A := by
    have hsub : Function.support A ⊆ ({1} : Set ℕ) := by
      intro n hn
      simp only [Function.mem_support, ne_eq, A] at hn
      split_ifs at hn with h1
      · exact Set.mem_singleton_iff.mpr h1
      · simp at hn
    have hfin : (Function.support A).Finite := (Set.finite_singleton 1).subset hsub
    simpa [HasCompactSupport, tsupport] using hfin.isCompact
  have hA0 : A 0 = 0 := by simp [A]
  have hAne : A ≠ 0 := by
    intro h0
    have h1 : A 1 = 0 := congrFun h0 1
    simp [A] at h1
  have hq_pos : ∀ m ≥ 1, 0 < q m := by
    intro m hm
    dsimp only [q]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hq_anti : ∀ m ≥ 1, q (m + 1) ≤ q m := by
    intro m hm
    dsimp only [q]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact one_div_le_one_div_of_le hm_pos (by exact_mod_cast Nat.le_succ m)
  have hα : (1 / 2 : ℝ) ∈ Set.Ico (1 / 3 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact improved_decreasing_copson hA hA0 hAne hq_pos hq_anti hα

end Papers.arxiv_2508_00388
