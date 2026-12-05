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
public import Papers.arxiv_2501_13086.CycleHopCount
public import Papers.arxiv_2501_13086.MisinformationBase

/-!
# Cycle-Network Misinformation Bounds, Thresholds, and Fixed-$p$ Refutation

This module formalizes the cycle-network misinformation results in Section IV (`\label{lem:cycle}`,
Theorem 4, eq. (24), and the constant-fraction threshold on line 281) of Thomas Jacob Maranzatto,
Arunabh Srivastava, and Sennur Ulukus, *"Information Degradation and Misinformation in Gossip
Networks"* (`arXiv:2501.13086v1`), working directly on canonical `SimpleGraph.cycleGraph n` under
standard Lean axioms only:

1. **Expected hopcount bounds on `SimpleGraph.cycleGraph n`**:
   - `expectedAuxHopCount_cycleGraph_bounds`: for $n \ge 3$, $\lambda > 0$, and $i \in \mathrm{Fin}
     \, n$, $\frac{1}{16} \sqrt{n} \le \mathbb{E}[H(i, n_0)] \le 3 \sqrt{n}$, wired directly to the
     Dijkstra peeling coupling in `CycleHopCount.lean`.
   - `rpow_expectedAuxHopCount_cycleGraph_bounds`: corresponding two-sided bounds on
     $p^{\mathbb{E}[H(i, n_0)]}$ for $p \in (0, 1]$.
2. **Cycle exploration truthful probability (`cycleTruthfulProb`)**:
   - `cycleTruthfulProb`, `cycleTruthfulProb_def`,
     `rpow_cycleExpectedHopCount_le_cycleTruthfulProb` (Jensen lower bound), and
     `cycleTruthfulProb_le_add_pow` (short-path cutoff upper bound
     $\mathrm{cycleTruthfulProb}\ n\ p \le \frac{m(m + 1)}{2n} + p^m$ for $m \le n$).
3. **Genuine FPP lower bounds and repaired constant-fraction threshold (eq. (24), line 281)**:
   - `limitingTruthfulProp_cycleGraph_lower`: for $n \ge 3$, $\lambda > 0$, and $p \in (0, 1]$,
     $\max(p^{3 \sqrt{n}}, \frac{p}{n + 1}) \le P(C_n)$.
   - `limitingTruthfulProp_cycleGraph_ge_of_threshold`: for $n \ge 3$, $\lambda > 0$, $C > 0$, and
     $p \in (0, 1]$ with $C^{1 / (3 \sqrt{n})} \le p$, both $C \le P(C_n)$ and
     $C \le \mathrm{cycleTruthfulProb}\ n\ p$ hold.
   - `forwardExpectedTruthfulProp_cycleGraph_ge_of_ge_log_two_div`: explicit time-$t$ forward
     gossip lower bound $\frac{p}{2(n + 1)} \le \mathbb{E}[P_{C_n}(t)]$ for
     $t \ge \frac{\log 2}{\lambda}$.
4. **Fixed-$p$ refutations of $P(C_n) = p^{\Theta(\sqrt{n})}$ (Theorem 4, eq. (24))**:
   - `eventually_rpow_sqrt_lt_limitingTruthfulProp_cycleGraph` and
     `not_thm4_limitingTruthfulProp_fixed_p`: for every fixed $\lambda > 0$ and $p \in (0, 1)$, the
     1-hop contribution $\frac{p}{n + 1}$ strictly dominates $p^{c \sqrt{n}}$ for every $c > 0$ and
     all sufficiently large $n$, refuting $P(C_n) \le p^{c \sqrt{n}}$ in the auxiliary FPP limit.
   - `eventually_rpow_sqrt_lt_forwardExpectedTruthfulProp_cycleGraph` and
     `not_thm4_forwardExpectedTruthfulProp_fixed_p`: analogous unconditional refutation directly on
     `forwardExpectedTruthfulProp (cycleGraph n) rate p`.
   - `cycle_standingHypotheses_nonvacuous`: concrete witness inhabiting all standing hypotheses on
     `cycleGraph 5`.

See `Papers/arxiv_2501_13086/README.md` (`## Formalization Notes`) for full discussion of the
fixed-$p$ refutation and threshold repair.
-/

public section

namespace Papers.arxiv_2501_13086

open Filter SimpleGraph
open scoped BigOperators NNReal

/-! ### 1. Expected Hopcount on `SimpleGraph.cycleGraph n` -/

section CycleExpectedHopCount

/-- Two-sided $\Theta(\sqrt{n})$ bounds on `expectedAuxHopCount (cycleGraph n) rate i` for all
$n \ge 3$, $\mathrm{rate} > 0$, and $i \in \mathrm{Fin}\, n$. -/
theorem expectedAuxHopCount_cycleGraph_bounds {n : ℕ} (hn : 3 ≤ n) {rate : ℝ} (hrate : 0 < rate)
    (i : Fin n) :
    (1 / 16 : ℝ) * Real.sqrt (n : ℝ) ≤ expectedAuxHopCount (cycleGraph n) rate i ∧
      expectedAuxHopCount (cycleGraph n) rate i ≤ 3 * Real.sqrt (n : ℝ) := by
  rw [expectedAuxHopCount_def]
  exact auxHopCount_cycleGraph_bounds hn hrate i

/-- Two-sided $p^{\Theta(\sqrt{n})}$ bounds on $p^{\mathbb{E}[H(i, n_0)]}$ for `cycleGraph n`,
$n \ge 3$, $\mathrm{rate} > 0$, and $p \in (0, 1]$. -/
theorem rpow_expectedAuxHopCount_cycleGraph_bounds {n : ℕ} (hn : 3 ≤ n) {rate : ℝ}
    (hrate : 0 < rate) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (i : Fin n) :
    p ^ (3 * Real.sqrt (n : ℝ)) ≤ p ^ (expectedAuxHopCount (cycleGraph n) rate i) ∧
      p ^ (expectedAuxHopCount (cycleGraph n) rate i) ≤ p ^ ((1 / 16 : ℝ) * Real.sqrt (n : ℝ)) := by
  have hb := expectedAuxHopCount_cycleGraph_bounds hn hrate i
  exact ⟨Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hb.2,
    Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hb.1⟩

end CycleExpectedHopCount

/-! ### 2. Cycle Exploration Truthful Probability and Short-Path Bounds -/

section CycleExplorationTruthfulProb

private lemma rpow_tangent_le {p : ℝ} (hp : 0 < p) (m x : ℝ) :
    p ^ m * (1 + (x - m) * Real.log p) ≤ p ^ x := by
  have hexp : 1 + (x - m) * Real.log p ≤ p ^ (x - m) := by
    rw [Real.rpow_def_of_pos hp, mul_comm (Real.log p) (x - m)]
    linarith [Real.add_one_le_exp ((x - m) * Real.log p)]
  exact (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hp.le m)).trans_eq
    (by rw [← Real.rpow_add hp, add_sub_cancel])

private lemma sum_cycleStageStopProb_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, cycleStageStopProb n k * (k : ℝ) = cycleExpectedHopCount n := by
  have h : ∀ m : ℕ, (∑ k ∈ Finset.Icc 1 m, cycleStageStopProb n k * (k : ℝ)) +
      (m : ℝ) * cycleStageSurvProb n m = ∑ j ∈ Finset.range m, cycleStageSurvProb n j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.sum_range_succ,
        cycleStageStopProb_eq_sub (Nat.succ_pos m)]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      push_cast
      linarith
  have hn0 := h n
  rw [cycleStageSurvProb_eq_zero_of_le hn le_rfl, mul_zero, add_zero] at hn0
  rw [hn0, ← cycleExpectedHopCount_eq_sum_survProb hn]

/-- Expected truthful probability $\sum_{k = 1}^n \mathbb{P}(\tau_{C_n} = k) p^k$ under the
corrected cycle boundary-exploration stopping distribution `cycleStageStopProb n`. -/
noncomputable def cycleTruthfulProb (n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, cycleStageStopProb n k * p ^ k

/-- Definitional expansion of `cycleTruthfulProb`. -/
lemma cycleTruthfulProb_def (n : ℕ) (p : ℝ) :
    cycleTruthfulProb n p = ∑ k ∈ Finset.Icc 1 n, cycleStageStopProb n k * p ^ k := by rfl

/-- Jensen lower bound for the cycle exploration chain: for all $n \ge 1$ and $p > 0$,
$p^{\mathrm{cycleExpectedHopCount}\ n} \le \mathrm{cycleTruthfulProb}\ n\ p$. -/
theorem rpow_cycleExpectedHopCount_le_cycleTruthfulProb {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 < p) :
    p ^ (cycleExpectedHopCount n) ≤ cycleTruthfulProb n p := by
  let m := cycleExpectedHopCount n
  have hsum1 := sum_cycleStageStopProb_eq_one hn
  have hmean : ∑ k ∈ Finset.Icc 1 n, cycleStageStopProb n k * (k : ℝ) = m :=
    sum_cycleStageStopProb_mul_eq hn
  have htangent :
      ∑ k ∈ Finset.Icc 1 n,
        cycleStageStopProb n k * (p ^ m * (1 + ((k : ℝ) - m) * Real.log p)) = p ^ m := by
    have hcongr : ∀ k ∈ Finset.Icc 1 n,
        cycleStageStopProb n k * (p ^ m * (1 + ((k : ℝ) - m) * Real.log p)) =
          p ^ m * (cycleStageStopProb n k +
            (cycleStageStopProb n k * (k : ℝ) - cycleStageStopProb n k * m) * Real.log p) := by
      intro k _
      ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, hmean, one_mul, sub_self, zero_mul,
      add_zero, mul_one]
  rw [← htangent, cycleTruthfulProb_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (cycleStageStopProb_nonneg hn k)
  rw [← Real.rpow_natCast]
  exact rpow_tangent_le hp0 m (k : ℝ)

/-- Short-path cutoff upper bound on `cycleTruthfulProb`: for all $n \ge 1$, $m \le n$, and
$p \in [0, 1]$, $\mathrm{cycleTruthfulProb}\ n\ p \le \frac{m(m + 1)}{2n} + p^m$. -/
theorem cycleTruthfulProb_le_add_pow {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    cycleTruthfulProb n p ≤ (m : ℝ) * ((m : ℝ) + 1) / (2 * (n : ℝ)) + p ^ m := by
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [cycleTruthfulProb_def, hsplit, Finset.sum_union hdisj]
  have hhead : ∑ k ∈ Finset.Icc 1 m, cycleStageStopProb n k * p ^ k ≤
      (m : ℝ) * ((m : ℝ) + 1) / (2 * (n : ℝ)) := by
    calc
      ∑ k ∈ Finset.Icc 1 m, cycleStageStopProb n k * p ^ k
        ≤ ∑ k ∈ Finset.Icc 1 m, cycleStageStopProb n k * 1 :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (pow_le_one₀ hp0 hp1) (cycleStageStopProb_nonneg hn k)
      _ = ∑ k ∈ Finset.Icc 1 m, cycleStageStopProb n k := by simp_rw [mul_one]
      _ ≤ (m : ℝ) * ((m : ℝ) + 1) / (2 * (n : ℝ)) := sum_cycleStageStopProb_le hn m
  have htail : ∑ k ∈ Finset.Icc (m + 1) n, cycleStageStopProb n k * p ^ k ≤ p ^ m := by
    calc
      ∑ k ∈ Finset.Icc (m + 1) n, cycleStageStopProb n k * p ^ k
        ≤ ∑ k ∈ Finset.Icc (m + 1) n, cycleStageStopProb n k * p ^ m := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hmk : m ≤ k := Nat.le_of_succ_le (Finset.mem_Icc.mp hk).1
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1 hmk)
          (cycleStageStopProb_nonneg hn k)
      _ = (∑ k ∈ Finset.Icc (m + 1) n, cycleStageStopProb n k) * p ^ m :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * p ^ m := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 m)
        rw [← sum_cycleStageStopProb_eq_one hn]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
          fun k _ _ ↦ cycleStageStopProb_nonneg hn k
      _ = p ^ m := one_mul _
  exact add_le_add hhead htail

/-- Combined two-sided bounds on $p^{\mathrm{cycleExpectedHopCount}\ n}$ and lower bound on
`cycleTruthfulProb n p` for $n \ge 3$ and $p \in (0, 1]$. -/
theorem cycleTruthfulProb_rpow_bounds {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p ^ (3 * Real.sqrt (n : ℝ)) ≤ p ^ (cycleExpectedHopCount n) ∧
      p ^ (cycleExpectedHopCount n) ≤ p ^ ((1 / 4 : ℝ) * Real.sqrt (n : ℝ)) ∧
      p ^ (cycleExpectedHopCount n) ≤ cycleTruthfulProb n p := by
  have hb := cycleExpectedHopCount_bounds hn
  exact ⟨Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hb.2,
    Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hb.1,
    rpow_cycleExpectedHopCount_le_cycleTruthfulProb (by omega) hp0⟩

end CycleExplorationTruthfulProb

/-! ### 3. FPP Lower Bounds and Repaired Constant-Fraction Threshold on `cycleGraph n` -/

section CycleFPPLowerAndThreshold

/-- Genuine first-passage percolation lower bound on `limitingTruthfulProp (cycleGraph n) rate p`:
for all $n \ge 3$, $\mathrm{rate} > 0$, and $p \in (0, 1]$,
$\max(p^{3 \sqrt{n}}, \frac{p}{n + 1}) \le \mathrm{limitingTruthfulProp}\ (C_n)\ \mathrm{rate}\ p$.
-/
theorem limitingTruthfulProp_cycleGraph_lower {n : ℕ} (hn : 3 ≤ n) {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    max (p ^ (3 * Real.sqrt (n : ℝ))) (p / ((n : ℝ) + 1)) ≤
      limitingTruthfulProp (cycleGraph n) rate p := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  refine max_le ?_ ?_
  · have havg : (Fintype.card (Fin n) : ℝ)⁻¹ *
        ∑ i : Fin n, expectedAuxHopCount (cycleGraph n) rate i ≤ 3 * Real.sqrt (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc
        (Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ i : Fin n, expectedAuxHopCount (cycleGraph n) rate i
          ≤ (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ _i : Fin n, (3 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ (expectedAuxHopCount_cycleGraph_bounds hn hrate i).2)
            (by positivity)
        _ = 3 * Real.sqrt (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn_ne]
    exact (Real.rpow_le_rpow_of_exponent_ge hp0 hp1 havg).trans
      (rpow_expectedHopCount_le_limitingTruthfulProp (cycleGraph n) hrate hp0)
  · have h := div_card_add_one_le_limitingTruthfulProp (cycleGraph n)
      (isRegularOfDegree_cycleGraph hn) zero_lt_two hrate hp0.le
    rwa [Fintype.card_fin] at h

/-- Repaired constant-fraction truthful threshold on `cycleGraph n`: for $n \ge 3$,
$\mathrm{rate} > 0$, $C > 0$, and $p \le 1$, if $C^{1 / (3 \sqrt{n})} \le p$ then both
$C \le \mathrm{limitingTruthfulProp}\ (C_n)\ \mathrm{rate}\ p$ and
$C \le \mathrm{cycleTruthfulProb}\ n\ p$. -/
theorem limitingTruthfulProp_cycleGraph_ge_of_threshold {n : ℕ} (hn : 3 ≤ n) {rate : ℝ}
    (hrate : 0 < rate) {C p : ℝ} (hC0 : 0 < C) (hp1 : p ≤ 1)
    (hp : C ^ (1 / (3 * Real.sqrt (n : ℝ))) ≤ p) :
    C ≤ limitingTruthfulProp (cycleGraph n) rate p ∧ C ≤ cycleTruthfulProb n p := by
  have hsqrt_pos : 0 < 3 * Real.sqrt (n : ℝ) := by
    have : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    positivity
  have hp0 : 0 < p := lt_of_lt_of_le (Real.rpow_pos_of_pos hC0 _) hp
  have hpow : C ≤ p ^ (3 * Real.sqrt (n : ℝ)) := by
    calc
      C = (C ^ (1 / (3 * Real.sqrt (n : ℝ)))) ^ (3 * Real.sqrt (n : ℝ)) := by
        rw [← Real.rpow_mul hC0.le, one_div_mul_cancel hsqrt_pos.ne', Real.rpow_one]
      _ ≤ p ^ (3 * Real.sqrt (n : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hC0.le _) hp hsqrt_pos.le
  have hlim : C ≤ limitingTruthfulProp (cycleGraph n) rate p :=
    hpow.trans ((le_max_left _ _).trans (limitingTruthfulProp_cycleGraph_lower hn hrate hp0 hp1))
  have hcyc : C ≤ cycleTruthfulProb n p :=
    hpow.trans ((cycleTruthfulProb_rpow_bounds hn hp0 hp1).1.trans
      (cycleTruthfulProb_rpow_bounds hn hp0 hp1).2.2)
  exact ⟨hlim, hcyc⟩

/-- Uniform finite-time lower bound in the forward Poisson gossip model on `cycleGraph n`: for
$n \ge 3$, $\mathrm{rate} > 0$, $p \in [0, 1]$, and every time $t \ge \frac{\log 2}{\mathrm{rate}}$,
$\frac{p}{2(n + 1)} \le \mathrm{forwardExpectedTruthfulProp}\ (C_n)\ \mathrm{rate}\ p\ t$. -/
theorem forwardExpectedTruthfulProp_cycleGraph_ge_of_ge_log_two_div {n : ℕ} (hn : 3 ≤ n)
    {rate : ℝ} (hrate : 0 < rate) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ≥0}
    (ht : Real.log 2 / rate ≤ (t : ℝ)) :
    p / (2 * ((n : ℝ) + 1)) ≤ forwardExpectedTruthfulProp (cycleGraph n) rate p hp0 hp1 t := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log 2 ≤ rate * (t : ℝ) := by
    linarith [(div_le_iff₀ hrate).mp ht]
  have hfrac : (1 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ) := by
    rw [one_le_div hn_pos]
    linarith
  have harg : Real.log 2 ≤ ((n : ℝ) + 1) / (n : ℝ) * rate * (t : ℝ) := by
    have hrt : 0 ≤ rate * (t : ℝ) := mul_nonneg hrate.le (NNReal.coe_nonneg t)
    calc
      Real.log 2 ≤ 1 * (rate * (t : ℝ)) := by linarith
      _ ≤ (((n : ℝ) + 1) / (n : ℝ)) * (rate * (t : ℝ)) := mul_le_mul_of_nonneg_right hfrac hrt
      _ = ((n : ℝ) + 1) / (n : ℝ) * rate * (t : ℝ) := by ring
  have hexp : Real.exp (-(((n : ℝ) + 1) / (n : ℝ) * rate * (t : ℝ))) ≤ 1 / 2 := by
    have h1 : Real.exp (-(((n : ℝ) + 1) / (n : ℝ) * rate * (t : ℝ))) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (neg_le_neg harg)
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log zero_lt_two, inv_eq_one_div]
    exact h1.trans_eq h2
  have hhalf : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(((n : ℝ) + 1) / (n : ℝ) * rate * (t : ℝ))) := by
    linarith
  have hbase := div_card_add_one_mul_le_forwardExpectedTruthfulProp (cycleGraph n)
    (isRegularOfDegree_cycleGraph hn) zero_lt_two hrate hp0 hp1 t
  rw [Fintype.card_fin] at hbase
  have hmul : p / (2 * ((n : ℝ) + 1)) ≤
      (p / ((n : ℝ) + 1)) * (1 - Real.exp (-(((n : ℝ) + 1) / (n : ℝ) * rate * (t : ℝ)))) := by
    have heq : p / (2 * ((n : ℝ) + 1)) = (p / ((n : ℝ) + 1)) * (1 / 2) := by
      rw [div_mul_div_comm, mul_one, mul_comm ((n : ℝ) + 1) 2]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hhalf (div_nonneg hp0 (by positivity))
  exact hmul.trans hbase

end CycleFPPLowerAndThreshold

/-! ### 4. Fixed-$p$ Refutations of $P(C_n) = p^{\Theta(\sqrt{n})}$ and Non-Vacuity Witness -/

section FixedPRefutations

private lemma eventually_rpow_sqrt_lt_div_mul {p c k : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ p ^ (c * Real.sqrt (n : ℝ)) < p / (k * ((n : ℝ) + 1)) := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  let a := -(c * Real.log p)
  have hlog_neg : Real.log p < 0 := Real.log_neg hp0 hp1
  have ha_pos : 0 < a := by
    dsimp [a]
    nlinarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((54 * k / (p * a ^ 3)) ^ 2)
  filter_upwards [eventually_ge_atTop (max 3 N₀)] with n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left 3 N₀) hn
  have hnN : N₀ ≤ n := le_trans (le_max_right 3 N₀) hn
  refine ⟨hn3, ?_⟩
  have hsqrt_gt : 54 * k / (p * a ^ 3) < Real.sqrt (n : ℝ) := by
    have hlt_n : (54 * k / (p * a ^ 3)) ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast hnN)
    have hpos : 0 ≤ 54 * k / (p * a ^ 3) := by positivity
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_n
  have hexp_cube : (a * Real.sqrt (n : ℝ) / 3) ^ 3 ≤ Real.exp (a * Real.sqrt (n : ℝ)) := by
    have h1 : a * Real.sqrt (n : ℝ) / 3 ≤ Real.exp (a * Real.sqrt (n : ℝ) / 3) := by
      linarith [Real.add_one_le_exp (a * Real.sqrt (n : ℝ) / 3)]
    have hpow : (a * Real.sqrt (n : ℝ) / 3) ^ 3 ≤ (Real.exp (a * Real.sqrt (n : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have hexp3 : (Real.exp (a * Real.sqrt (n : ℝ) / 3)) ^ 3 = Real.exp (a * Real.sqrt (n : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    linarith
  have hcube_eq : (a * Real.sqrt (n : ℝ) / 3) ^ 3 = (a ^ 3 / 27) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    calc
      (a * Real.sqrt (n : ℝ) / 3) ^ 3
        = (a ^ 3 / 27) * (Real.sqrt (n : ℝ) ^ 2) * Real.sqrt (n : ℝ) := by ring
      _ = (a ^ 3 / 27) * (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hsq]
  have hexp_gt : k * ((n : ℝ) + 1) / p < Real.exp (a * Real.sqrt (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hdiv_le : k * ((n : ℝ) + 1) / p ≤ k * (2 * (n : ℝ)) / p :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn1_le hk.le) hp0.le
    have h2n_lt : k * (2 * (n : ℝ)) / p < (a ^ 3 / 27) * (n : ℝ) * Real.sqrt (n : ℝ) := by
      have hpa : 0 < p * a ^ 3 := by positivity
      have h54 : 54 * k < Real.sqrt (n : ℝ) * (p * a ^ 3) := (div_lt_iff₀ hpa).mp hsqrt_gt
      rw [div_lt_iff₀ hp0]
      nlinarith
    linarith
  have hrpow_eq : p ^ (c * Real.sqrt (n : ℝ)) = (Real.exp (a * Real.sqrt (n : ℝ)))⁻¹ := by
    rw [Real.rpow_def_of_pos hp0, ← Real.exp_neg]
    congr 1
    dsimp [a]
    ring
  rw [hrpow_eq, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
  have hden_pos : 0 < k * ((n : ℝ) + 1) := by positivity
  have hmul := (div_lt_iff₀ hp0).mp hexp_gt
  rw [div_mul_eq_mul_div, one_lt_div hden_pos]
  linarith

/-- For every fixed $\mathrm{rate} > 0$, $p \in (0, 1)$, and $c > 0$, for all sufficiently large
$n \ge 3$, $p^{c \sqrt{n}} < \frac{p}{n + 1} \le
\mathrm{limitingTruthfulProp}\ (C_n)\ \mathrm{rate}\ p$. -/
theorem eventually_rpow_sqrt_lt_limitingTruthfulProp_cycleGraph {rate : ℝ} (hrate : 0 < rate)
    {p c : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧
        p ^ (c * Real.sqrt (n : ℝ)) < p / ((n : ℝ) + 1) ∧
        p / ((n : ℝ) + 1) ≤ limitingTruthfulProp (cycleGraph n) rate p := by
  filter_upwards [eventually_rpow_sqrt_lt_div_mul hp hc zero_lt_one] with n ⟨hn3, hlt⟩
  have hlow : p / ((n : ℝ) + 1) ≤ limitingTruthfulProp (cycleGraph n) rate p :=
    (le_max_right _ _).trans (limitingTruthfulProp_cycleGraph_lower hn3 hrate hp.1 hp.2.le)
  rw [one_mul] at hlt
  exact ⟨hn3, hlt, hlow⟩

/-- Disproof of the upper bound $P(C_n) \le p^{c \sqrt{n}}$ for fixed $p \in (0, 1)$ in the
auxiliary FPP equilibrium model `limitingTruthfulProp (cycleGraph n) rate p`. -/
theorem not_thm4_limitingTruthfulProp_fixed_p {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ n ≥ N, 3 ≤ n →
      limitingTruthfulProp (cycleGraph n) rate p ≤ p ^ (c * Real.sqrt (n : ℝ)) := by
  rintro ⟨c, N, hc, hbound⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (eventually_rpow_sqrt_lt_limitingTruthfulProp_cycleGraph hrate hp hc)
  obtain ⟨hn3, hlt, hle⟩ := hM (max N M) (le_max_right N M)
  have hup := hbound (max N M) (le_max_left N M) hn3
  linarith

/-- For every fixed $\mathrm{rate} > 0$, $p \in (0, 1)$, and $c > 0$, for all sufficiently large
$n \ge 3$, there exists a time threshold $T \in \mathbb{R}_{\ge 0}$ such that for all $t \ge T$,
$p^{c \sqrt{n}} < \mathrm{forwardExpectedTruthfulProp}\ (C_n)\ \mathrm{rate}\ p\ t$. -/
theorem eventually_rpow_sqrt_lt_forwardExpectedTruthfulProp_cycleGraph {rate : ℝ}
    (hrate : 0 < rate) {p c : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧ ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t →
        p ^ (c * Real.sqrt (n : ℝ)) <
          forwardExpectedTruthfulProp (cycleGraph n) rate p hp.1.le hp.2.le t := by
  let T : ℝ≥0 :=
    ⟨Real.log 2 / rate, div_nonneg (Real.log_nonneg (by norm_num)) hrate.le⟩
  filter_upwards [eventually_rpow_sqrt_lt_div_mul hp hc zero_lt_two] with n ⟨hn3, hlt⟩
  refine ⟨hn3, T, fun t ht ↦ ?_⟩
  have hlow := forwardExpectedTruthfulProp_cycleGraph_ge_of_ge_log_two_div hn3 hrate hp.1.le
    hp.2.le (NNReal.coe_le_coe.mpr ht)
  exact lt_of_lt_of_le hlt hlow

/-- Disproof of the upper bound $\mathbb{E}[P_{C_n}(t)] \le p^{c \sqrt{n}}$ at arbitrarily large
times $t$ for fixed $p \in (0, 1)$ in the forward Poisson gossip model
`forwardExpectedTruthfulProp (cycleGraph n) rate p`. -/
theorem not_thm4_forwardExpectedTruthfulProp_fixed_p {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ n ≥ N, 3 ≤ n → ∀ T : ℝ≥0, ∃ t : ℝ≥0, T ≤ t ∧
      forwardExpectedTruthfulProp (cycleGraph n) rate p hp.1.le hp.2.le t ≤
        p ^ (c * Real.sqrt (n : ℝ)) := by
  rintro ⟨c, N, hc, hbound⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (eventually_rpow_sqrt_lt_forwardExpectedTruthfulProp_cycleGraph hrate hp hc)
  obtain ⟨hn3, T, hT⟩ := hM (max N M) (le_max_right N M)
  obtain ⟨t, ht, hle⟩ := hbound (max N M) (le_max_left N M) hn3 T
  exact absurd hle (not_le.mpr (hT t ht))

/-- Non-vacuity witness showing that all standing cycle-network hypotheses are jointly satisfied on
`SimpleGraph.cycleGraph 5` with $\mathrm{rate} = 1$ and $p = 1 / 2$. -/
theorem cycle_standingHypotheses_nonvacuous :
    3 ≤ 5 ∧ (cycleGraph 5).Connected ∧ (cycleGraph 5).IsRegularOfDegree 2 ∧
      (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by omega, connected_cycleGraph (by omega), isRegularOfDegree_cycleGraph (by omega),
    zero_lt_one, ⟨by norm_num, by norm_num⟩⟩

end FixedPRefutations

end Papers.arxiv_2501_13086
