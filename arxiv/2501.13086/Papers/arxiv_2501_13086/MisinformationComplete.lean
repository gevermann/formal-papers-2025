module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh Srivastava,
   and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2501_13086.CompleteHopCount
public import Papers.arxiv_2501_13086.MisinformationBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Misinformation Bounds and Thresholds on the Complete Gossip Network $K_n$

This module formalizes the complete-network misinformation results in Section IV
(`\label{thm:k_n}`, equation (10), and the constant-fraction threshold on line 228) of Thomas
Jacob Maranzatto, Arunabh Srivastava, and Sennur Ulukus, *"Information Degradation and
Misinformation in Gossip Networks"* (`arXiv:2501.13086v1`), working directly on canonical
`SimpleGraph.completeGraph (Fin n)` under standard Lean axioms only:

1. **Exact PGF identity and $\Theta(\log n)$ expected hopcount on $K_n$**:
   - `limitingTruthfulProp_completeGraph_eq`: exact stage-stopping probability generating
     function formula for `limitingTruthfulProp (completeGraph (Fin n)) rate p`, independent of
     `rate > 0`.
   - `expectedAuxHopCount_completeGraph_bounds`: two-sided bounds
     $\frac{1}{4} \log n \le \mathbb{E}[H(i, n_0)] \le 1 + \log n$ for $n \ge 2$, wired to the
     Dijkstra peeling coupling in `CompleteHopCount.lean`.
2. **Theorem 3 (`\label{thm:k_n}`, equation (10)) directly on `limitingTruthfulProp`**:
   - `rpow_completeExpectedHopCount_le_limitingTruthfulProp` and
     `limitingTruthfulProp_completeGraph_lower`:
     $p^{\mathrm{completeExpectedHopCount}\ n} \le P(K_n)$ and
     $\max(p^{1 + \log n}, \frac{p}{n + 1}) \le P(K_n)$ for $n \ge 2$ and $p \in (0, 1]$.
   - `limitingTruthfulProp_completeGraph_upper`:
     $P(K_n) \le 3 n^{-(1 - p) / 2}$ for all $n \ge 4$ and $p \in (0, 1]$, via the URT PGF
     estimate $\prod_{j = 0}^{k - 1} \frac{j + p}{j + 1} \le (k + 1)^{-(1 - p)}$ and splitting
     at $m = \lfloor \sqrt{n} \rfloor$.
   - `limitingTruthfulProp_completeGraph_rpow_bounds`:
     for every fixed $p \in (0, 1)$ and $\lambda > 0$, eventually as $n \to \infty$,
     $p^{2 \log n} \le P(K_n) \le p^{\frac{1 - p}{4 (-\log p)} \log n}$, establishing
     $P(K_n) = p^{\Theta(\log n)}$ directly on the equilibrium FPP quantity.
   - `eventually_rpow_log_lt_limitingTruthfulProp_completeGraph_of_small_p` and
     `not_limitingTruthfulProp_completeGraph_le_rpow_uniform_c`:
     demonstrate that the upper exponent constant must depend on $p$ as $p \to 0^+$, since
     $p^{c \log n} < \frac{p}{n + 1} \le P(K_n)$ eventually whenever $c (-\log p) > 1$.
3. **Repaired constant-fraction threshold and forward-process lower bound**:
   - `limitingTruthfulProp_completeGraph_ge_of_threshold`:
     for $n \ge 2$, $C > 0$, and $p \le 1$, $p \ge C^{1 / (1 + \log n)} \implies P(K_n) \ge C$.
   - `rpow_neg_gt_one_of_mem_Ioo`: sign discrepancy witness $C^{-a} > 1$ for $C \in (0, 1)$ and
     $a > 0$.
   - `forwardExpectedTruthfulProp_completeGraph_lower`: direct 1-hop lower bound on
     `forwardExpectedTruthfulProp (completeGraph (Fin n)) rate p hp0 hp1 t`.
   - `complete_standingHypotheses_nonvacuous`: joint non-vacuity witness on `completeGraph (Fin 4)`.

See `Papers/arxiv_2501_13086/README.md` (`## Formalization Notes`) for full discussion of the
fixed-$p$ exponent dependence and the line-228 threshold sign repair.
-/

public section

namespace Papers.arxiv_2501_13086

open Filter Finset SimpleGraph
open scoped BigOperators NNReal

/-! ### 1. Exact PGF Identity and Expected Hopcount Bounds on `completeGraph (Fin n)` -/

section CompletePGFAndHopCount

/-- Exact probability generating function identity for the equilibrium truthful proportion
`limitingTruthfulProp (completeGraph (Fin n)) rate p` (independent of `rate > 0`). -/
theorem limitingTruthfulProp_completeGraph_eq {n : ℕ} (hn : 2 ≤ n) {rate : ℝ} (hrate : 0 < rate)
    (p : ℝ) :
    limitingTruthfulProp (SimpleGraph.completeGraph (Fin n)) rate p =
      ∑ k ∈ Finset.Icc 1 n,
        completeStageStopProb n k * ∏ j ∈ Finset.range k, ((j : ℝ) + p) / ((j : ℝ) + 1) := by
  rw [limitingTruthfulProp_def]
  simp_rw [fun i ↦ integral_pow_auxHopCount_completeGraph hn hrate i p, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (n : ℝ) ≠ 0)]

/-- Two-sided $\Theta(\log n)$ bounds on `expectedAuxHopCount (completeGraph (Fin n)) rate i`
for all $n \ge 2$, $\mathrm{rate} > 0$, and $i \in \mathrm{Fin}\, n$ (Section IV, line 219). -/
theorem expectedAuxHopCount_completeGraph_bounds {n : ℕ} (hn : 2 ≤ n) {rate : ℝ}
    (hrate : 0 < rate) (i : Fin n) :
    (1 / 4 : ℝ) * Real.log (n : ℝ) ≤
        expectedAuxHopCount (SimpleGraph.completeGraph (Fin n)) rate i ∧
      expectedAuxHopCount (SimpleGraph.completeGraph (Fin n)) rate i ≤ 1 + Real.log (n : ℝ) := by
  rw [expectedAuxHopCount_def, expectedAuxHopCount_completeGraph hn hrate i]
  exact ⟨quarter_log_le_completeExpectedHopCount hn, (completeExpectedHopCount_bounds hn).2⟩

end CompletePGFAndHopCount

/-! ### 2. Two-Sided Theorem 3 Bounds Directly on `limitingTruthfulProp` -/

section CompleteTheorem3Bounds

/-- Jensen lower bound on `limitingTruthfulProp (completeGraph (Fin n)) rate p` via
`completeExpectedHopCount n`: for $n \ge 2$, $\mathrm{rate} > 0$, and $p > 0$,
$p^{\mathrm{completeExpectedHopCount}\ n} \le
\mathrm{limitingTruthfulProp}\ (K_n)\ \mathrm{rate}\ p$. -/
theorem rpow_completeExpectedHopCount_le_limitingTruthfulProp {n : ℕ} (hn : 2 ≤ n)
    {rate : ℝ} (hrate : 0 < rate) {p : ℝ} (hp0 : 0 < p) :
    p ^ (completeExpectedHopCount n) ≤
      limitingTruthfulProp (SimpleGraph.completeGraph (Fin n)) rate p := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have havg : (Fintype.card (Fin n) : ℝ)⁻¹ *
      ∑ i : Fin n, expectedAuxHopCount (SimpleGraph.completeGraph (Fin n)) rate i =
      completeExpectedHopCount n := by
    simp_rw [expectedAuxHopCount_def, fun i ↦ expectedAuxHopCount_completeGraph hn hrate i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity : (n : ℝ) ≠ 0)]
  simpa only [havg] using
    rpow_expectedHopCount_le_limitingTruthfulProp (SimpleGraph.completeGraph (Fin n)) hrate hp0

/-- **Theorem 3 (`\label{thm:k_n}`, lower bound)**:
For all $n \ge 2$, $\mathrm{rate} > 0$, and $p \in (0, 1]$,
$$\max\Big(p^{1 + \log n},\, \frac{p}{n + 1}\Big) \le
  \mathrm{limitingTruthfulProp}\ (K_n)\ \mathrm{rate}\ p.$$ -/
theorem limitingTruthfulProp_completeGraph_lower {n : ℕ} (hn : 2 ≤ n)
    {rate : ℝ} (hrate : 0 < rate) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    max (p ^ (1 + Real.log (n : ℝ))) (p / ((n : ℝ) + 1)) ≤
      limitingTruthfulProp (SimpleGraph.completeGraph (Fin n)) rate p := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  refine max_le ?_ ?_
  · exact (Real.rpow_le_rpow_of_exponent_ge hp0 hp1
      (completeExpectedHopCount_bounds hn).2).trans
      (rpow_completeExpectedHopCount_le_limitingTruthfulProp hn hrate hp0)
  · have h := div_card_add_one_le_limitingTruthfulProp (SimpleGraph.completeGraph (Fin n))
      (isRegularOfDegree_completeGraph n) (by omega : 0 < n - 1) hrate hp0.le
    rwa [Fintype.card_fin] at h

private lemma harmonic_cast_eq_sum_range (k : ℕ) :
    (harmonic k : ℝ) = ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [harmonic_succ, Finset.sum_range_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih]
    push_cast
    rfl

private lemma prod_range_add_div_add_one_le_rpow (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∏ j ∈ Finset.range k, ((j : ℝ) + p) / ((j : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ (-(1 - p)) := by
  have hterm : ∀ j ∈ Finset.range k,
      ((j : ℝ) + p) / ((j : ℝ) + 1) ≤ Real.exp (-((1 - p) / ((j : ℝ) + 1))) := by
    intro j _
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    have hrew : ((j : ℝ) + p) / ((j : ℝ) + 1) = -((1 - p) / ((j : ℝ) + 1)) + 1 := by
      field_simp
      ring
    rw [hrew]
    exact Real.add_one_le_exp (-((1 - p) / ((j : ℝ) + 1)))
  have hprod : ∏ j ∈ Finset.range k, ((j : ℝ) + p) / ((j : ℝ) + 1) ≤
      ∏ j ∈ Finset.range k, Real.exp (-((1 - p) / ((j : ℝ) + 1))) :=
    Finset.prod_le_prod₀ (fun j _ ↦ by positivity) hterm
  have hexp_sum : ∏ j ∈ Finset.range k, Real.exp (-((1 - p) / ((j : ℝ) + 1))) =
      Real.exp (-(1 - p) * (harmonic k : ℝ)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [harmonic_cast_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlog : Real.log ((k : ℝ) + 1) ≤ (harmonic k : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic k
  have hle_exp : Real.exp (-(1 - p) * (harmonic k : ℝ)) ≤
      Real.exp (Real.log ((k : ℝ) + 1) * (-(1 - p))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [mul_comm (Real.log ((k : ℝ) + 1)) (-(1 - p))]
    exact mul_le_mul_of_nonpos_left hlog (by linarith)
  rw [hexp_sum] at hprod
  exact hprod.trans (hle_exp.trans_eq (Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    (-(1 - p))).symm)

private lemma completeStageStopProb_le_two_div {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ n / 2) :
    completeStageStopProb n k ≤ 2 / (n : ℝ) := by
  rw [completeStageStopProb_of_pos n hk1]
  have hprod_le : ∏ j ∈ Finset.Ico 1 k, (1 - completeStageAbsorbProb n j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (completeStageAbsorbProb_mem_Icc hn j).2)
      (fun j _ ↦ sub_le_self _ (completeStageAbsorbProb_mem_Icc hn j).1)
  have habs_nn : 0 ≤ completeStageAbsorbProb n k := (completeStageAbsorbProb_mem_Icc hn k).1
  exact (mul_le_of_le_one_left habs_nn hprod_le).trans (completeStageAbsorbProb_le_two_div hn hk)

/-- **Theorem 3 (`\label{thm:k_n}`, upper bound)**:
For all $n \ge 4$, $\mathrm{rate} > 0$, and $p \in (0, 1]$,
$$\mathrm{limitingTruthfulProp}\ (K_n)\ \mathrm{rate}\ p \le 3 n^{-(1 - p) / 2}.$$ -/
theorem limitingTruthfulProp_completeGraph_upper {n : ℕ} (hn : 4 ≤ n)
    {rate : ℝ} (hrate : 0 < rate) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    limitingTruthfulProp (SimpleGraph.completeGraph (Fin n)) rate p ≤
      3 * (n : ℝ) ^ (-(1 - p) / 2) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let m := Nat.sqrt n
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hle1 : m + 1 ≤ 2 := by omega
    have hsq : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
    have hmul : (m + 1) * (m + 1) ≤ 4 := by nlinarith
    omega
  have hm_half : m ≤ n / 2 := by
    have h2m : 2 * m ≤ m * m := by nlinarith
    have hle : 2 * m ≤ n := h2m.trans (Nat.sqrt_le n)
    omega
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
  let W : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, ((j : ℝ) + p) / ((j : ℝ) + 1)
  have hlow : ∑ k ∈ Finset.Icc 1 m, completeStageStopProb n k * W k ≤
      2 * (n : ℝ) ^ (-(1 - p) / 2) := by
    have hsum_le : ∑ k ∈ Finset.Icc 1 m, completeStageStopProb n k * W k ≤
        ∑ _k ∈ Finset.Icc 1 m, (2 / (n : ℝ)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hw1 : W k ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ by positivity) fun j _ ↦
        (div_le_one (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr (by linarith)
      exact (mul_le_of_le_one_right (completeStageStopProb_nonneg hn2 k) hw1).trans
        (completeStageStopProb_le_two_div hn2 hk_mem.1 (hk_mem.2.trans hm_half))
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum_le
    have hm_sqrt : (m : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hmsq : (m : ℝ) ^ 2 ≤ (n : ℝ) := by
        simpa [sq] using (by exact_mod_cast Nat.sqrt_le n : (m : ℝ) * (m : ℝ) ≤ (n : ℝ))
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_sq (Nat.cast_nonneg m)).symm.trans_le (Real.sqrt_le_sqrt hmsq)
    have hrpow_half : (n : ℝ) ^ (1 / 2 : ℝ) * (2 / (n : ℝ)) = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc
        (n : ℝ) ^ (1 / 2 : ℝ) * (2 / (n : ℝ))
          = 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) := by
              rw [Real.rpow_neg_one]; ring
        _ = 2 * (n : ℝ) ^ (1 / 2 + (-1 : ℝ)) := by rw [← Real.rpow_add hn_pos]
        _ = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
    have hexp_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 - p) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc
      ∑ k ∈ Finset.Icc 1 m, completeStageStopProb n k * W k
        ≤ (m : ℝ) * (2 / (n : ℝ)) := hsum_le
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hm_sqrt (by positivity)
      _ = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := hrpow_half
      _ ≤ 2 * (n : ℝ) ^ (-(1 - p) / 2) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  have hhigh : ∑ k ∈ Finset.Icc (m + 1) n, completeStageStopProb n k * W k ≤
      (n : ℝ) ^ (-(1 - p) / 2) := by
    have hnsqrt_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hrpow_half : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (-(1 - p)) = (n : ℝ) ^ (-(1 - p) / 2) := by
      rw [← Real.rpow_mul hn_pos.le]
      congr 1
      ring
    have hsum_le : ∑ k ∈ Finset.Icc (m + 1) n, completeStageStopProb n k * W k ≤
        ∑ k ∈ Finset.Icc (m + 1) n, completeStageStopProb n k * (n : ℝ) ^ (-(1 - p) / 2) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hmk : m + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlt_sq : (n : ℝ) < ((m : ℝ) + 1) ^ 2 := by
        simpa [sq, Nat.cast_add, Nat.cast_one] using
          (by exact_mod_cast Nat.lt_succ_sqrt n : (n : ℝ) < ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))
      have hsqrt_le_k : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) + 1 := by
        have hm_le_k : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 ≤ k + 1)
        have hlt : Real.sqrt (n : ℝ) < (m : ℝ) + 1 :=
          (Real.sqrt_lt_sqrt (Nat.cast_nonneg n) hlt_sq).trans_eq (Real.sqrt_sq (by positivity))
        rw [← Real.sqrt_eq_rpow]
        exact hlt.le.trans hm_le_k
      have hwk : W k ≤ (n : ℝ) ^ (-(1 - p) / 2) := by
        refine (prod_range_add_div_add_one_le_rpow k hp0 hp1).trans ?_
        rw [← hrpow_half]
        exact Real.rpow_le_rpow_of_nonpos hnsqrt_pos hsqrt_le_k (by linarith)
      exact mul_le_mul_of_nonneg_left hwk (completeStageStopProb_nonneg hn2 k)
    have hsub_sum : ∑ k ∈ Finset.Icc (m + 1) n, completeStageStopProb n k ≤ 1 := by
      rw [← sum_completeStageStopProb_eq_one (by omega : 1 ≤ n)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
        fun k _ _ ↦ completeStageStopProb_nonneg hn2 k
    calc
      ∑ k ∈ Finset.Icc (m + 1) n, completeStageStopProb n k * W k
        ≤ ∑ k ∈ Finset.Icc (m + 1) n, completeStageStopProb n k * (n : ℝ) ^ (-(1 - p) / 2) :=
          hsum_le
      _ = (∑ k ∈ Finset.Icc (m + 1) n, completeStageStopProb n k) * (n : ℝ) ^ (-(1 - p) / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (n : ℝ) ^ (-(1 - p) / 2) :=
          mul_le_mul_of_nonneg_right hsub_sum (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(1 - p) / 2) := one_mul _
  rw [limitingTruthfulProp_completeGraph_eq hn2 hrate p]
  change ∑ k ∈ Finset.Icc 1 n, completeStageStopProb n k * W k ≤ 3 * (n : ℝ) ^ (-(1 - p) / 2)
  rw [hsplit, Finset.sum_union hdisj]
  linarith

end CompleteTheorem3Bounds

/-! ### 3. Fixed-$p$ Two-Sided $p^{\Theta(\log n)}$ Law and Small-$p$ Exponent Caveat -/

section FixedPAndSmallPCaveat

/-- **Theorem 3 (`\label{thm:k_n}`, equation (10), fixed-$p$ law)**:
For every fixed $p \in (0, 1)$ and $\mathrm{rate} > 0$, eventually for all sufficiently large $n$,
$$p^{2 \log n} \le \mathrm{limitingTruthfulProp}\ (K_n)\ \mathrm{rate}\ p \le
  p^{\frac{1 - p}{4 (-\log p)} \log n}.$$ -/
theorem limitingTruthfulProp_completeGraph_rpow_bounds {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop,
      p ^ (2 * Real.log (n : ℝ)) ≤
          limitingTruthfulProp (SimpleGraph.completeGraph (Fin n)) rate p ∧
        limitingTruthfulProp (SimpleGraph.completeGraph (Fin n)) rate p ≤
          p ^ (((1 - p) / (4 * (-Real.log p))) * Real.log (n : ℝ)) := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have hlogp_neg : Real.log p < 0 := Real.log_neg hp0 hp1
  have hten : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 - p) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < (1 - p) / 4)).comp tendsto_natCast_atTop_atTop
  have hev_pow : ∀ᶠ n : ℕ in atTop, (3 : ℝ) ≤ (n : ℝ) ^ ((1 - p) / 4) :=
    (tendsto_atTop.mp hten) 3
  filter_upwards [eventually_ge_atTop 4, hev_pow] with n hn4 h3
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
    have hlt : Real.exp 1 < (n : ℝ) :=
      Real.exp_one_lt_d9.trans
        (lt_of_lt_of_le (by norm_num : (2.7182818286 : ℝ) < 3)
          (by exact_mod_cast (by omega : 3 ≤ n)))
    exact (Real.le_log_iff_exp_le hn_pos).mpr hlt.le
  refine ⟨?_, ?_⟩
  · have hexp_ge : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
    exact (Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hexp_ge).trans
      ((le_max_left _ _).trans
        (limitingTruthfulProp_completeGraph_lower (by omega : 2 ≤ n) hrate hp0 hp1.le))
  · have hup := limitingTruthfulProp_completeGraph_upper hn4 hrate hp0 hp1.le
    have hrhs_eq :
        p ^ (((1 - p) / (4 * (-Real.log p))) * Real.log (n : ℝ)) =
          (n : ℝ) ^ (-(1 - p) / 4) := by
      rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hn_pos]
      congr 1
      field_simp [hlogp_neg.ne]
    have hmul : 3 * (n : ℝ) ^ (-(1 - p) / 2) ≤
        (n : ℝ) ^ ((1 - p) / 4) * (n : ℝ) ^ (-(1 - p) / 2) :=
      mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hn_pos.le _)
    have hadd : (n : ℝ) ^ ((1 - p) / 4) * (n : ℝ) ^ (-(1 - p) / 2) =
        (n : ℝ) ^ (-(1 - p) / 4) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      ring
    linarith [hup, hmul, hadd, hrhs_eq]

/-- Uniform-in-$p$ caveat for Theorem 3: for any constant $c$ and
$p \in (0, 1)$ with $c (-\log p) > 1$ (equivalently $p < \exp(-1 / c)$ when $c > 0$),
eventually $p^{c \log n} < \frac{p}{n + 1} \le
\mathrm{limitingTruthfulProp}\ (K_n)\ \mathrm{rate}\ p$, so the upper exponent constant in
Theorem 3 necessarily depends on $p$ as $p \to 0^+$. -/
theorem eventually_rpow_log_lt_limitingTruthfulProp_completeGraph_of_small_p
    {rate : ℝ} (hrate : 0 < rate) {c p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hcp : 1 < c * (-Real.log p)) :
    ∀ᶠ n : ℕ in atTop,
      p ^ (c * Real.log (n : ℝ)) < p / ((n : ℝ) + 1) ∧
        p / ((n : ℝ) + 1) ≤ limitingTruthfulProp (SimpleGraph.completeGraph (Fin n)) rate p := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have hten : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (c * (-Real.log p) - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hcp)).comp tendsto_natCast_atTop_atTop
  have hev_gt : ∀ᶠ n : ℕ in atTop, 2 / p < (n : ℝ) ^ (c * (-Real.log p) - 1) :=
    (tendsto_atTop.mp hten) (2 / p + 1) |>.mono fun n hn ↦ by linarith
  filter_upwards [eventually_ge_atTop 2, hev_gt] with n hn2 hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hrpow_eq : p ^ (c * Real.log (n : ℝ)) = (n : ℝ) ^ (-(c * (-Real.log p))) := by
    rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hn_pos]
    congr 1
    ring
  have hmul_pow : p ^ (c * Real.log (n : ℝ)) * ((n : ℝ) + 1) < p := by
    have h2_lt : 2 < p * (n : ℝ) ^ (c * (-Real.log p) - 1) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hp0).mp hgt
    have hpow_pos : 0 < (n : ℝ) ^ (c * (-Real.log p) - 1) := Real.rpow_pos_of_pos hn_pos _
    have hdiv : 2 / (n : ℝ) ^ (c * (-Real.log p) - 1) < p := (div_lt_iff₀ hpow_pos).mpr h2_lt
    have hprod_eq : (n : ℝ) ^ (-(c * (-Real.log p))) * (2 * (n : ℝ)) =
        2 / (n : ℝ) ^ (c * (-Real.log p) - 1) := by
      calc
        (n : ℝ) ^ (-(c * (-Real.log p))) * (2 * (n : ℝ))
          = 2 * ((n : ℝ) ^ (-(c * (-Real.log p))) * (n : ℝ) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
        _ = 2 * (n : ℝ) ^ (-(c * (-Real.log p)) + 1) := by rw [← Real.rpow_add hn_pos]
        _ = 2 / (n : ℝ) ^ (c * (-Real.log p) - 1) := by
            rw [show -(c * (-Real.log p)) + 1 = -(c * (-Real.log p) - 1) by ring,
              Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    calc
      p ^ (c * Real.log (n : ℝ)) * ((n : ℝ) + 1)
        ≤ (n : ℝ) ^ (-(c * (-Real.log p))) * (2 * (n : ℝ)) := by
            rw [hrpow_eq]
            exact mul_le_mul_of_nonneg_left h1n (Real.rpow_nonneg hn_pos.le _)
      _ = 2 / (n : ℝ) ^ (c * (-Real.log p) - 1) := hprod_eq
      _ < p := hdiv
  refine ⟨(lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hmul_pow, ?_⟩
  exact (le_max_right _ _).trans (limitingTruthfulProp_completeGraph_lower hn2 hrate hp0 hp1.le)

/-- No single positive constant $c > 0$ makes $P(K_n) \le p^{c \log n}$ hold eventually for
all $p \in (0, 1)$ uniformly. -/
theorem not_limitingTruthfulProp_completeGraph_le_rpow_uniform_c
    {rate : ℝ} (hrate : 0 < rate) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      limitingTruthfulProp (SimpleGraph.completeGraph (Fin n)) rate p ≤
        p ^ (c * Real.log (n : ℝ)) := by
  rintro ⟨c, hc, hbound⟩
  let p := Real.exp (-2 / c)
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by
    exact div_neg_of_neg_of_pos (by norm_num) hc)⟩
  have hcp : 1 < c * (-Real.log p) := by
    have hlog : Real.log p = -2 / c := Real.log_exp _
    rw [hlog, show c * -(-2 / c) = 2 by field_simp [hc.ne']]
    norm_num
  have hev_lt :=
    eventually_rpow_log_lt_limitingTruthfulProp_completeGraph_of_small_p hrate hp_mem hcp
  have hev_up := hbound p hp_mem
  obtain ⟨n, hlt, hup⟩ := (hev_lt.and hev_up).exists
  linarith [hlt.1, hlt.2, hup]

end FixedPAndSmallPCaveat

/-! ### 4. Repaired Threshold, Forward-Process Lower Bound, and Non-Vacuity Witness -/

section ThresholdForwardAndWitness

/-- **Repaired Constant-Fraction Threshold for $K_n$ (Section IV, line 228)**:
For any target fraction $C > 0$, $n \ge 2$, $\mathrm{rate} > 0$, and $p \le 1$, if
$p \ge C^{1 / (1 + \log n)}$, then
$C \le \mathrm{limitingTruthfulProp}\ (K_n)\ \mathrm{rate}\ p$. -/
theorem limitingTruthfulProp_completeGraph_ge_of_threshold {n : ℕ} (hn : 2 ≤ n)
    {rate : ℝ} (hrate : 0 < rate) {C p : ℝ} (hC0 : 0 < C) (hp1 : p ≤ 1)
    (hp : C ^ (1 / (1 + Real.log (n : ℝ))) ≤ p) :
    C ≤ limitingTruthfulProp (SimpleGraph.completeGraph (Fin n)) rate p := by
  have hlog_pos : 0 < 1 + Real.log (n : ℝ) := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  have hp0 : 0 < p := lt_of_lt_of_le (Real.rpow_pos_of_pos hC0 _) hp
  have h1 : C ≤ p ^ (1 + Real.log (n : ℝ)) := by
    calc
      C = (C ^ (1 / (1 + Real.log (n : ℝ)))) ^ (1 + Real.log (n : ℝ)) := by
        rw [← Real.rpow_mul hC0.le, one_div_mul_cancel hlog_pos.ne', Real.rpow_one]
      _ ≤ p ^ (1 + Real.log (n : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hC0.le _) hp hlog_pos.le
  exact h1.trans
    ((le_max_left _ _).trans (limitingTruthfulProp_completeGraph_lower hn hrate hp0 hp1))

/-- **Sign Discrepancy Witness for Threshold Exponent (Section IV, lines 228 and 281)**:
For any $C \in (0, 1)$ and $a > 0$, $1 < C^{-a}$, so $p = C^{-a}$ cannot lie in $[0, 1]$. -/
theorem rpow_neg_gt_one_of_mem_Ioo {C a : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (ha : 0 < a) :
    1 < C ^ (-a) :=
  Real.one_lt_rpow_of_pos_of_lt_one_of_neg hC0 hC1 (neg_lt_zero.mpr ha)

/-- Finite-time 1-hop lower bound in the continuous-time forward Poisson gossip model on
`completeGraph (Fin n)`: for $n \ge 2$, $\mathrm{rate} > 0$, $p \in [0, 1]$, and
$t \in \mathbb{R}_{\ge 0}$,
$$\frac{p}{n + 1}\big(1 - e^{-\frac{n + 1}{n}\mathrm{rate}\, t}\big) \le
  \mathrm{forwardExpectedTruthfulProp}\ (K_n)\ \mathrm{rate}\ p\ hp_0\ hp_1\ t.$$ -/
theorem forwardExpectedTruthfulProp_completeGraph_lower {n : ℕ} (hn : 2 ≤ n)
    {rate : ℝ} (hrate : 0 < rate) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ≥0) :
    (p / ((n : ℝ) + 1)) *
        (1 - Real.exp (-(((n : ℝ) + 1) / (n : ℝ) * rate * (t : ℝ)))) ≤
      forwardExpectedTruthfulProp (SimpleGraph.completeGraph (Fin n)) rate p hp0 hp1 t := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  simpa only [Fintype.card_fin] using div_card_add_one_mul_le_forwardExpectedTruthfulProp
    (SimpleGraph.completeGraph (Fin n)) (isRegularOfDegree_completeGraph n)
    (by omega : 0 < n - 1) hrate hp0 hp1 t

/-- Joint non-vacuity witness showing that all standing complete-network hypotheses are jointly
satisfied on `SimpleGraph.completeGraph (Fin 4)` with $\mathrm{rate} = 1$ and $p = 1 / 2$. -/
theorem complete_standingHypotheses_nonvacuous :
    4 ≤ 4 ∧ (SimpleGraph.completeGraph (Fin 4)).Connected ∧
      (SimpleGraph.completeGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨le_rfl, connected_completeGraph (by omega), isRegularOfDegree_completeGraph 4,
    zero_lt_one, ⟨by norm_num, by norm_num⟩⟩

end ThresholdForwardAndWitness

end Papers.arxiv_2501_13086
