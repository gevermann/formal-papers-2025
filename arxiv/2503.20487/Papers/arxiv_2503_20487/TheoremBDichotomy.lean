module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kateryna Akbash, Ivan Matsak, "On
   asymptotic behavior of almost surely extreme values of independent random variables",
   arXiv:2503.20487, https://arxiv.org/abs/2503.20487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20487/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.Independence.IIDSample
public import Papers.arxiv_2503_20487.Defs
public import Papers.arxiv_2503_20487.ExactLowerHits

import PaperLib.Probability.BorelCantelli.FatouSet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Slow-Tail Counterexample and Bounded-Hazard Dichotomy (Theorem B(ii))

This module formalizes the counterexample to the unguarded statement of Theorem B(ii) and its
positive-lower-bound repair for partial maxima $\bar{\xi}_n = \max_{0 \le i < n} \xi_i$ of
independent identically distributed discrete random variables supported on $\mathbb{N}$, under
standard Lean axioms.

1. **Counterexample to unguarded Theorem B(ii)**: the full-support probability measure
   `log2SlowTailMeasure` ($\nu_{\log 2}([k, \infty)) = \log 2 / \log(k + 2)$) satisfies
   $0 < r(n) \le 1$ and strictly decreasing $r(n)$ for $n \ge 1$, with $a_n = 2^n - 2$, yet
   $\mathbb{P}(\bar{\xi}_n = a_n + m \text{ i.o.}) = 0$ for every $m \in \mathbb{Z}$.
2. **Repaired Theorem B(ii)**: under uniform two-sided step-hazard bounds $0 < c_0 \le r(n) \le C_0$
   for all $n \ge 1$, $\mathbb{P}(\bar{\xi}_n = a_n + m \text{ i.o.}) = 1$ for every
   $m \in \mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2503_20487.log2SlowTailPMF`, `Papers.arxiv_2503_20487.log2SlowTailMeasure`:
  canonical probability distribution on $\mathbb{N}$ with upper tail $\log 2 / \log(k + 2)$.
* `Papers.arxiv_2503_20487.theoremB_part_ii_counterexample`: counterexample disproving the
  unguarded $r(n) \le C_0$ formulation.
* `Papers.arxiv_2503_20487.theoremB_part_ii_repaired`: full hitting for all $m \in \mathbb{Z}$
  under $0 < c_0 \le r(n) \le C_0$.

## Source correspondence

* `main.tex` (`arXiv:2503.20487v1`):
  - Section 1, Theorem B(ii), lines 350–359: `theoremB_part_ii_counterexample`,
    `theoremB_part_ii_repaired`.

## Formalization Notes

* Section 1, Theorem B(ii) (lines 350–359 of `arXiv:2503.20487v1`): the upper-bound hypothesis
  $\exists C_0 < \infty, \forall n \ge 1, r(n) \le C_0$ without a uniform positive lower bound
  $0 < c_0 \le r(n)$ does not imply $\mathbf{P}(\bar{\xi}_n = a_n + m \text{ i.o.}) = 1$. For
  `log2SlowTailMeasure`, $0 < r(n) \le 1$ holds for all $n \ge 1$ and $r(n)$ is strictly
  decreasing, yet $\mathbf{P}(\bar{\xi}_n = a_n + m \text{ i.o.}) = 0$ for every $m \in \mathbb{Z}$
  (`theoremB_part_ii_counterexample`). Adding $0 < c_0 \le r(n)$ restores the conclusion
  (`theoremB_part_ii_repaired`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_20487

section TheoremBPartII

/-- PMF for the slowly-decaying probability distribution `ν_{\log 2}` with upper tail
`ν_{\log 2}([k, ∞)) = log 2 / log (k + 2)`. -/
noncomputable def log2SlowTailPMF : PMF ℕ := by
  refine ⟨fun k ↦ ENNReal.ofReal (Real.log 2 / Real.log ((k : ℝ) + 2) -
      Real.log 2 / Real.log ((k : ℝ) + 3)), ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ k : ℕ, 0 ≤ Real.log 2 / Real.log ((k : ℝ) + 2) -
      Real.log 2 / Real.log ((k : ℝ) + 3) := fun k ↦ by
    have hk2 : 1 < (k : ℝ) + 2 := by linarith
    have hk3 : (k : ℝ) + 2 ≤ (k : ℝ) + 3 := by linarith
    have hlog_k2 : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos hk2
    have hle : Real.log ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) + 3) :=
      Real.log_le_log (by linarith) hk3
    have hdiv_le : Real.log 2 / Real.log ((k : ℝ) + 3) ≤ Real.log 2 / Real.log ((k : ℝ) + 2) :=
      div_le_div_of_nonneg_left hlog2.le hlog_k2 hle
    linarith
  have hsum_partial : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (Real.log 2 / Real.log ((k : ℝ) + 2) -
        Real.log 2 / Real.log ((k : ℝ) + 3))) =
          1 - Real.log 2 / Real.log ((N : ℝ) + 2) := fun N ↦ by
    induction N with
    | zero =>
      simp [div_self hlog2.ne']
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring_nf
  have htend_real : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range N, (Real.log 2 / Real.log ((k : ℝ) + 2) -
        Real.log 2 / Real.log ((k : ℝ) + 3))) atTop (𝓝 1) := by
    have hlog_inf : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hdiv_zero : Tendsto (fun N : ℕ ↦ Real.log 2 / Real.log ((N : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_inf
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_zero).congr (fun N ↦ (hsum_partial N).symm)
  have hhas_real : HasSum (fun k : ℕ ↦ Real.log 2 / Real.log ((k : ℝ) + 2) -
      Real.log 2 / Real.log ((k : ℝ) + 3)) 1 :=
    (hasSum_iff_tendsto_nat_of_nonneg hterm 1).mpr htend_real
  have hhas_nn : HasSum (fun k : ℕ ↦ (Real.log 2 / Real.log ((k : ℝ) + 2) -
      Real.log 2 / Real.log ((k : ℝ) + 3)).toNNReal) 1 := by
    rw [← NNReal.hasSum_coe]
    exact hhas_real.congr_fun fun k ↦ Real.coe_toNNReal _ (hterm k)
  simpa [ENNReal.ofReal] using ENNReal.hasSum_coe.mpr hhas_nn

/-- Canonical probability measure `ν_{\log 2}` on `ℕ` with upper tail `log 2 / log (k + 2)`. -/
noncomputable def log2SlowTailMeasure : Measure ℕ := log2SlowTailPMF.toMeasure

instance isProbabilityMeasure_log2SlowTailMeasure : IsProbabilityMeasure log2SlowTailMeasure :=
  PMF.toMeasure.isProbabilityMeasure log2SlowTailPMF

/-- Exact upper-tail formula `log2SlowTailMeasure.real (Set.Ici k) = log 2 / log (k + 2)`. -/
private lemma measureReal_Ici_log2SlowTailMeasure (k : ℕ) :
    log2SlowTailMeasure.real (Set.Ici k) = Real.log 2 / Real.log ((k : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ i : ℕ, 0 ≤ Real.log 2 / Real.log ((i : ℝ) + 2) -
      Real.log 2 / Real.log ((i : ℝ) + 3) := fun i ↦ by
    have hi2 : 1 < (i : ℝ) + 2 := by linarith
    have hi3 : (i : ℝ) + 2 ≤ (i : ℝ) + 3 := by linarith
    have hlog_i2 : 0 < Real.log ((i : ℝ) + 2) := Real.log_pos hi2
    have hle : Real.log ((i : ℝ) + 2) ≤ Real.log ((i : ℝ) + 3) :=
      Real.log_le_log (by linarith) hi3
    have hdiv_le : Real.log 2 / Real.log ((i : ℝ) + 3) ≤ Real.log 2 / Real.log ((i : ℝ) + 2) :=
      div_le_div_of_nonneg_left hlog2.le hlog_i2 hle
    linarith
  have hcompl : (Set.Ici k)ᶜ = (Finset.range k : Set ℕ) := by
    ext i
    simp only [Set.mem_compl_iff, Set.mem_Ici, not_le, Finset.mem_coe, Finset.mem_range]
  have hfin : log2SlowTailMeasure.real (Finset.range k : Set ℕ) =
      1 - Real.log 2 / Real.log ((k : ℝ) + 2) := by
    rw [log2SlowTailMeasure, measureReal_def,
      log2SlowTailPMF.toMeasure_apply_finset (Finset.range k)]
    have hsum_pmf : (∑ i ∈ Finset.range k, log2SlowTailPMF i) =
        ENNReal.ofReal (∑ i ∈ Finset.range k, (Real.log 2 / Real.log ((i : ℝ) + 2) -
          Real.log 2 / Real.log ((i : ℝ) + 3))) := by
      have hterm_eq : ∀ i ∈ Finset.range k,
          log2SlowTailPMF i = ENNReal.ofReal (Real.log 2 / Real.log ((i : ℝ) + 2) -
            Real.log 2 / Real.log ((i : ℝ) + 3)) := fun _ _ ↦ rfl
      rw [Finset.sum_congr rfl hterm_eq, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hterm i)]
    have hsum_partial : ∀ m : ℕ,
        (∑ i ∈ Finset.range m, (Real.log 2 / Real.log ((i : ℝ) + 2) -
          Real.log 2 / Real.log ((i : ℝ) + 3))) =
            1 - Real.log 2 / Real.log ((m : ℝ) + 2) := fun m ↦ by
      induction m with
      | zero => simp [div_self hlog2.ne']
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring_nf
    have hnonneg : 0 ≤ 1 - Real.log 2 / Real.log ((k : ℝ) + 2) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
      have hlog_k2 : Real.log 2 ≤ Real.log ((k : ℝ) + 2) := Real.log_le_log zero_lt_two hk2
      have hdiv_le1 : Real.log 2 / Real.log ((k : ℝ) + 2) ≤ 1 :=
        (div_le_one (lt_of_lt_of_le hlog2 hlog_k2)).mpr hlog_k2
      linarith
    rw [hsum_pmf, hsum_partial k, ENNReal.toReal_ofReal hnonneg]
  have h_add : log2SlowTailMeasure.real (Set.Ici k) +
      log2SlowTailMeasure.real (Set.Ici k)ᶜ = 1 := by
    rw [probReal_compl_eq_one_sub measurableSet_Ici]; ring
  rw [hcompl, hfin] at h_add
  linarith

/-- Every singleton `{k}` has positive measure under `log2SlowTailMeasure`. -/
private lemma log2SlowTailMeasure_singleton_ne_zero (k : ℕ) :
    log2SlowTailMeasure {k} ≠ 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : Real.log ((k : ℝ) + 2) < Real.log ((k : ℝ) + 3) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hpos_real : 0 < Real.log 2 / Real.log ((k : ℝ) + 2) -
      Real.log 2 / Real.log ((k : ℝ) + 3) := by
    have hdiv_lt : Real.log 2 / Real.log ((k : ℝ) + 3) < Real.log 2 / Real.log ((k : ℝ) + 2) :=
      div_lt_div_of_pos_left hlog2 (Real.log_pos (by linarith : (1 : ℝ) < (k : ℝ) + 2)) hlt
    linarith
  have heq : log2SlowTailMeasure {k} =
      ENNReal.ofReal (Real.log 2 / Real.log ((k : ℝ) + 2) -
        Real.log 2 / Real.log ((k : ℝ) + 3)) := by
    rw [log2SlowTailMeasure,
      log2SlowTailPMF.toMeasure_apply_singleton k (measurableSet_singleton k)]
    rfl
  rw [heq, ne_eq, ENNReal.ofReal_eq_zero]
  linarith

/-- Closed-form cumulative hazard `R(k) = log (log (k + 2) / log 2)` for `log2SlowTailMeasure`. -/
private lemma cumLogTail_log2SlowTailMeasure (k : ℕ) :
    cumLogTail log2SlowTailMeasure k = Real.log (Real.log ((k : ℝ) + 2) / Real.log 2) := by
  rw [cumLogTail_def, measureReal_Ici_log2SlowTailMeasure, ← Real.log_inv, inv_div]

/-- Exact characteristic level `charLevel log2SlowTailMeasure n = 2 ^ n - 2` for `1 ≤ n`. -/
private lemma charLevel_log2SlowTailMeasure {n : ℕ} (hn : 1 ≤ n) :
    charLevel log2SlowTailMeasure n = 2 ^ n - 2 := by
  have hpos := log2SlowTailMeasure_singleton_ne_zero
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow2 : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  rw [charLevel_eq_iff hpos hn]
  have hlo : Real.exp (cumLogTail log2SlowTailMeasure (2 ^ n - 2)) ≤ (n : ℝ) := by
    have heq_sub : ((2 ^ n - 2 : ℕ) : ℝ) + 2 = (2 ^ n : ℝ) := by
      rw [Nat.cast_sub hpow2]; push_cast; ring
    rw [cumLogTail_log2SlowTailMeasure, heq_sub, Real.log_pow,
      show ((n : ℝ) * Real.log 2) / Real.log 2 = (n : ℝ) by field_simp [hlog2.ne'],
      Real.exp_log (Nat.cast_pos.mpr hn)]
  have hhi : (n : ℝ) < Real.exp (cumLogTail log2SlowTailMeasure (2 ^ n - 2 + 1)) := by
    have heq_succ : ((2 ^ n - 2 + 1 : ℕ) : ℝ) + 2 = (2 ^ n : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hpow2]; push_cast; ring
    have hlog_pos : 0 < Real.log ((2 ^ n : ℝ) + 1) := by
      refine Real.log_pos ?_
      have : (2 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hpow2
      linarith
    rw [cumLogTail_log2SlowTailMeasure, heq_succ,
      Real.exp_log (div_pos hlog_pos hlog2), lt_div_iff₀ hlog2]
    have hpow_lt : (2 : ℝ) ^ n < (2 ^ n : ℝ) + 1 := by linarith
    have hlog_lt := Real.log_lt_log (by positivity) hpow_lt
    rwa [Real.log_pow] at hlog_lt
  exact ⟨hlo, hhi⟩

/-- Step hazard properties of `log2SlowTailMeasure`: positive, strictly decreasing for `k ≥ 1`,
and bounded above by `1`. -/
private lemma stepLogTail_log2SlowTailMeasure_props :
    (∀ k : ℕ, 1 ≤ k → 0 < stepLogTail log2SlowTailMeasure k) ∧
      (∀ k : ℕ, 1 ≤ k → stepLogTail log2SlowTailMeasure k ≤ 1) ∧
      (∀ j k : ℕ, 1 ≤ j → j < k →
        stepLogTail log2SlowTailMeasure k < stepLogTail log2SlowTailMeasure j) := by
  have hpos := log2SlowTailMeasure_singleton_ne_zero
  have h_eq : ∀ k : ℕ, 1 ≤ k →
      stepLogTail log2SlowTailMeasure k =
        Real.log (Real.log ((k : ℝ) + 2) / Real.log ((k : ℝ) + 1)) := fun k hk ↦ by
    have hcast : ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 := by
      rw [Nat.cast_sub hk]; push_cast; ring
    have hlog_k2 : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
    have hlog_k1 : 0 < Real.log ((k : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      exact Real.log_pos (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [stepLogTail_def, cumLogTail_log2SlowTailMeasure, cumLogTail_log2SlowTailMeasure,
      hcast, ← Real.log_div (div_pos hlog_k2 hlog2).ne' (div_pos hlog_k1 hlog2).ne']
    congr 1
    field_simp [hlog2.ne']
  have hpos_all : ∀ k : ℕ, 1 ≤ k → 0 < stepLogTail log2SlowTailMeasure k :=
    fun k hk ↦ stepLogTail_pos hpos hk
  have hle_one : ∀ k : ℕ, 1 ≤ k → stepLogTail log2SlowTailMeasure k ≤ 1 := fun k hk ↦ by
    rw [h_eq k hk]
    have h1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hlog_k1 : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
    have hlog_k2 : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
    have hdiv_le_e : Real.log ((k : ℝ) + 2) / Real.log ((k : ℝ) + 1) ≤ Real.exp 1 := by
      rw [div_le_iff₀ hlog_k1]
      have hlog_step : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)
          (by positivity : (0 : ℝ) < (k : ℝ) + 1))
        have hrat : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
          field_simp [(by linarith : (k : ℝ) + 1 ≠ 0)]
          ring
        rw [hrat] at hle
        have hdiv1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have hlog_ge_half : Real.log 2 ≤ Real.log ((k : ℝ) + 1) :=
        Real.log_le_log zero_lt_two (by linarith)
      have he_gt : (5 / 2 : ℝ) < Real.exp 1 := by
        have h3 := Real.sum_le_exp_of_nonneg zero_le_one 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
          Nat.cast_ofNat, div_one] at h3
        norm_num at h3
        linarith
      have hsub1 : (3 / 2 : ℝ) < Real.exp 1 - 1 := by linarith
      have hexp_23 : Real.exp (2 / 3 : ℝ) < 2 := by
        have he1 := Real.exp_one_lt_d9
        have hpow : (Real.exp (2 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          exact congrArg Real.exp (by norm_num)
        have hlt8 : (Real.exp (2 / 3 : ℝ)) ^ 3 < 2 ^ 3 := by
          nlinarith [Real.exp_pos 1]
        nlinarith [Real.exp_pos (2 / 3 : ℝ), sq_nonneg (Real.exp (2 / 3 : ℝ) - 2)]
      have hlog2_23 : (2 / 3 : ℝ) < Real.log 2 :=
        lt_of_eq_of_lt (Real.log_exp (2 / 3 : ℝ)).symm
          (Real.log_lt_log (Real.exp_pos _) hexp_23)
      have hmul_ge2 : (3 / 2 : ℝ) * (2 / 3 : ℝ) ≤ (Real.exp 1 - 1) * Real.log ((k : ℝ) + 1) :=
        mul_le_mul hsub1.le (hlog2_23.le.trans hlog_ge_half) (by norm_num) (by linarith)
      linarith
    exact Real.log_le_iff_le_exp (div_pos hlog_k2 hlog_k1) |>.mpr hdiv_le_e
  have hdec : ∀ j k : ℕ, 1 ≤ j → j < k →
      stepLogTail log2SlowTailMeasure k < stepLogTail log2SlowTailMeasure j := by
    have hstep_dec : ∀ k : ℕ, 1 ≤ k →
        stepLogTail log2SlowTailMeasure (k + 1) < stepLogTail log2SlowTailMeasure k := fun k hk ↦ by
      rw [h_eq (k + 1) (by omega), h_eq k hk]
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hlog1 : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
      have hlog2 : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
      have hlog3 : 0 < Real.log ((k : ℝ) + 3) := Real.log_pos (by linarith)
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast, show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring,
        show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      refine Real.log_lt_log (div_pos hlog3 hlog2) ?_
      rw [div_lt_div_iff₀ hlog2 hlog1]
      have hm_lt : Real.log ((k : ℝ) + 1) + Real.log ((k : ℝ) + 3) <
          2 * Real.log ((k : ℝ) + 2) := by
        rw [← Real.log_mul (by positivity) (by positivity),
          show (2 : ℝ) * Real.log ((k : ℝ) + 2) = Real.log (((k : ℝ) + 2) ^ 2) by
            rw [Real.log_pow]; norm_num]
        refine Real.log_lt_log (by positivity) ?_
        nlinarith
      have hdiff_nn : 0 ≤ (Real.log ((k : ℝ) + 3) - Real.log ((k : ℝ) + 1)) ^ 2 := sq_nonneg _
      nlinarith
    intro j k hj hjk
    have hanti : AntitoneOn (stepLogTail log2SlowTailMeasure) (Set.Ici 1) := by
      refine antitoneOn_nat_Ici_of_succ_le ?_
      intro n hn
      exact (hstep_dec n hn).le
    rcases eq_or_lt_of_le (show j + 1 ≤ k by omega) with rfl | hlt
    · exact hstep_dec j hj
    · have hj1_mem : j + 1 ∈ Set.Ici (1 : ℕ) := Set.mem_Ici.mpr (by omega)
      have hk_mem : k ∈ Set.Ici (1 : ℕ) := Set.mem_Ici.mpr (by omega)
      exact lt_of_le_of_lt (hanti hj1_mem hk_mem hlt.le) (hstep_dec j hj)
  exact ⟨hpos_all, hle_one, hdec⟩

private lemma log2SlowTailMeasure_singleton_real_le {k n : ℕ}
    (hk2_ge : (2 : ℝ) ^ (n - 1) ≤ (k : ℝ) + 2) (hk2_le_2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1)) :
    log2SlowTailMeasure.real {k} ≤ (1 / 2 : ℝ) ^ (n - 1) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlog_k2 : Real.log 2 ≤ Real.log ((k : ℝ) + 2) :=
    Real.log_le_log zero_lt_two (hk2_le_2.trans hk2_ge)
  have hlog_k3 : Real.log 2 ≤ Real.log ((k : ℝ) + 3) :=
    hlog_k2.trans (Real.log_le_log hk2_pos (by linarith))
  have hlog_step : Real.log ((k : ℝ) + 3) - Real.log ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) := by
    rw [← Real.log_div (by positivity) hk2_pos.ne']
    have hle := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : (0 : ℝ) < (k : ℝ) + 3) hk2_pos)
    have hrat : ((k : ℝ) + 3) / ((k : ℝ) + 2) - 1 = 1 / ((k : ℝ) + 2) := by
      field_simp [hk2_pos.ne']; ring
    linarith
  have hνk_eq : log2SlowTailMeasure.real {k} = Real.log 2 / Real.log ((k : ℝ) + 2) -
      Real.log 2 / Real.log ((k : ℝ) + 3) := by
    have hdiff_set : ({k} : Set ℕ) = Set.Ici k \ Set.Ici (k + 1) := by
      ext i; simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]; omega
    have hsub : Set.Ici (k + 1) ⊆ Set.Ici k := Set.Ici_subset_Ici.mpr (Nat.le_succ k)
    rw [hdiff_set,
      measureReal_sdiff hsub measurableSet_Ici (measure_ne_top log2SlowTailMeasure _),
      measureReal_Ici_log2SlowTailMeasure k, measureReal_Ici_log2SlowTailMeasure (k + 1)]
    push_cast; ring_nf
  rw [hνk_eq]
  have hlog_k2_pos : 0 < Real.log ((k : ℝ) + 2) := lt_of_lt_of_le hlog2 hlog_k2
  have hlog_k3_pos : 0 < Real.log ((k : ℝ) + 3) := lt_of_lt_of_le hlog2 hlog_k3
  have hdiff_eq :
      Real.log 2 / Real.log ((k : ℝ) + 2) - Real.log 2 / Real.log ((k : ℝ) + 3) =
        Real.log 2 * (Real.log ((k : ℝ) + 3) - Real.log ((k : ℝ) + 2)) /
          (Real.log ((k : ℝ) + 2) * Real.log ((k : ℝ) + 3)) := by
    field_simp [hlog_k2_pos.ne', hlog_k3_pos.ne']
  rw [hdiff_eq]
  calc Real.log 2 * (Real.log ((k : ℝ) + 3) - Real.log ((k : ℝ) + 2)) /
          (Real.log ((k : ℝ) + 2) * Real.log ((k : ℝ) + 3))
      ≤ Real.log 2 * (1 / ((k : ℝ) + 2)) / (Real.log 2 * Real.log 2) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hlog_step hlog2.le)
          (mul_pos hlog2 hlog2)
          (mul_le_mul hlog_k2 hlog_k3 hlog2.le hlog_k2_pos.le)
    _ = 1 / (((k : ℝ) + 2) * Real.log 2) := by field_simp [hlog2.ne']
    _ ≤ 1 / ((2 : ℝ) ^ (n - 1) * Real.log 2) := by
        refine div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_right hk2_ge hlog2.le)
    _ = (1 / 2 : ℝ) ^ (n - 1) / Real.log 2 := by
        rw [one_div_pow]; field_simp [hlog2.ne']

private lemma log2SlowTailMeasure_hit_prob_le {m : ℤ} {n : ℕ}
    (hn2 : 2 ≤ n) (hr_ge : (2 : ℝ) ^ (n - 1) ≤ (2 ^ n : ℝ) - 2 + (m : ℝ) + 2)
    (hz_pos : (1 : ℤ) ≤ (2 ^ n : ℤ) - 2 + m) :
    (Measure.infinitePi (Function.const ℕ log2SlowTailMeasure)).real
        {ω : ℕ → ℕ | (sampleMax (fun i ω' ↦ ω' i) n ω : ℤ) =
          (charLevel log2SlowTailMeasure n : ℤ) + m} ≤
      (n : ℝ) * ((1 / 2 : ℝ) ^ (n - 1)) / Real.log 2 := by
  have hν : IsProbabilityMeasure log2SlowTailMeasure := isProbabilityMeasure_log2SlowTailMeasure
  have hξ : ProbabilityTheory.IsIIDSample (fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i)
      log2SlowTailMeasure (Measure.infinitePi (Function.const ℕ log2SlowTailMeasure)) :=
    ProbabilityTheory.isIIDSample_eval_infinitePi log2SlowTailMeasure
  have : IsProbabilityMeasure
      (Measure.infinitePi (Function.const ℕ log2SlowTailMeasure)) := hξ.isProbabilityMeasure_left
  let ξ : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
  let μ : Measure (ℕ → ℕ) := Measure.infinitePi (Function.const ℕ log2SlowTailMeasure)
  let ν : Measure ℕ := log2SlowTailMeasure
  have hn1 : 1 ≤ n := Nat.le_of_succ_le hn2
  have hchar : charLevel ν n = 2 ^ n - 2 := charLevel_log2SlowTailMeasure hn1
  have hpow2 : 2 ≤ 2 ^ n := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
    exact le_trans (by decide : 2 ≤ 2 ^ 1) this
  have hcast_char : (charLevel ν n : ℤ) = ((2 ^ n : ℕ) : ℤ) - 2 := by
    rw [hchar, Int.ofNat_sub hpow2]; rfl
  have hpow2z : (1 : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) - 2 + m := by
    simpa only [Int.natCast_pow, Nat.cast_ofNat] using hz_pos
  let k : ℕ := ((charLevel ν n : ℤ) + m).toNat
  have hk_eq : (k : ℤ) = (charLevel ν n : ℤ) + m := by
    dsimp only [k]
    rw [hcast_char]
    exact Int.toNat_of_nonneg (le_trans (by decide : (0 : ℤ) ≤ 1) hpow2z)
  have hk_pos : 1 ≤ k := by
    have hkz : (1 : ℤ) ≤ (k : ℤ) := by rw [hk_eq, hcast_char]; exact hpow2z
    exact Int.ofNat_le.mp hkz
  have hsub_union : {ω : ℕ → ℕ | (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m} ⊆
      ⋃ i ∈ Finset.range n, {ω : ℕ → ℕ | ξ i ω = k} := fun ω hω ↦ by
    have hmax_k : sampleMax ξ n ω = k := by
      have hω' : (sampleMax ξ n ω : ℤ) = (k : ℤ) := by rw [hk_eq]; exact hω
      exact Int.ofNat.inj hω'
    have hex : ∃ i ∈ Finset.range n, ξ i ω = k := by
      by_contra hno
      push Not at hno
      have hlt : sampleMax ξ n ω < k := by
        rw [sampleMax_def, Finset.sup_lt_iff hk_pos]
        intro i hi
        have hile : ξ i ω ≤ k := (sampleMax_le_iff.mp hmax_k.le) i (Finset.mem_range.mp hi)
        exact lt_of_le_of_ne hile (hno i hi)
      exact (ne_of_lt hlt) hmax_k
    obtain ⟨i, hi, hik⟩ := hex
    exact Set.mem_biUnion hi hik
  have hle_union :
      μ.real {ω : ℕ → ℕ | (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m} ≤
        ∑ i ∈ Finset.range n, μ.real {ω : ℕ → ℕ | ξ i ω = k} := by
    calc μ.real {ω : ℕ → ℕ | (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m}
        ≤ μ.real (⋃ i ∈ Finset.range n, {ω : ℕ → ℕ | ξ i ω = k}) :=
          measureReal_mono hsub_union (measure_ne_top μ _)
      _ ≤ ∑ i ∈ Finset.range n, μ.real {ω : ℕ → ℕ | ξ i ω = k} :=
          measureReal_biUnion_finset_le (Finset.range n) _
  have hid : ∀ i : ℕ, μ.real {ω : ℕ → ℕ | ξ i ω = k} = ν.real {k} := fun i ↦ by
    have hset : {ω : ℕ → ℕ | ξ i ω = k} = (ξ i) ⁻¹' {k} := rfl
    have hmap := hξ.map_eq i
    rw [hset, measureReal_def, measureReal_def,
      ← Measure.map_apply (hξ.measurable i) (measurableSet_singleton k), hmap]
  have hsum_eq : (∑ i ∈ Finset.range n, μ.real {ω : ℕ → ℕ | ξ i ω = k}) =
      (n : ℝ) * ν.real {k} := by
    simp only [hid, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk_r : (k : ℝ) + 2 = (2 ^ n : ℝ) - 2 + (m : ℝ) + 2 := by
    have hkz : (k : ℤ) = (2 ^ n : ℤ) - 2 + m := by
      rw [hk_eq, hcast_char]; push_cast; rfl
    have hkr : (k : ℝ) = (2 ^ n : ℝ) - 2 + (m : ℝ) := by exact_mod_cast hkz
    linarith
  have hk2_ge : (2 : ℝ) ^ (n - 1) ≤ (k : ℝ) + 2 := by linarith
  have hk2_le_2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (Nat.le_sub_of_add_le hn2)
    exact_mod_cast this
  have hνk_le : ν.real {k} ≤ (1 / 2 : ℝ) ^ (n - 1) / Real.log 2 :=
    log2SlowTailMeasure_singleton_real_le hk2_ge hk2_le_2
  calc μ.real {ω : ℕ → ℕ | (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m}
      ≤ (n : ℝ) * ν.real {k} := hle_union.trans_eq hsum_eq
    _ ≤ (n : ℝ) * ((1 / 2 : ℝ) ^ (n - 1) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hνk_le (Nat.cast_nonneg _)
    _ = (n : ℝ) * ((1 / 2 : ℝ) ^ (n - 1)) / Real.log 2 := by ring

private lemma log2SlowTailMeasure_summable_hit (m : ℤ) :
    Summable (fun n : ℕ ↦
      (Measure.infinitePi (Function.const ℕ log2SlowTailMeasure)).real
        {ω : ℕ → ℕ | (sampleMax (fun i ω' ↦ ω' i) n ω : ℤ) =
          (charLevel log2SlowTailMeasure n : ℤ) + m}) := by
  have hpow_top : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n - 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_atTop.mpr fun M ↦ (eventually_ge_atTop (M + 1)).mono fun _ hn ↦ by omega)
  obtain ⟨N₀, hN₀⟩ :=
    ((eventually_ge_atTop 2).and
      (hpow_top.eventually_ge_atTop (|(m : ℝ)| + 3))).exists_forall_of_atTop
  have hN₀_bound : ∀ n : ℕ, N₀ ≤ n →
      (1 : ℤ) ≤ (2 ^ n : ℤ) - 2 + m ∧
        ((2 : ℝ) ^ (n - 1) : ℝ) ≤ (2 ^ n : ℝ) - 2 + (m : ℝ) + 2 := fun n hn ↦ by
    obtain ⟨hn2, hpow_ge⟩ := hN₀ n hn
    have h2eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.le_of_succ_le hn2)
      conv_lhs => rw [← hn_eq, pow_succ']
    have hm_le : -(m : ℝ) ≤ |(m : ℝ)| := neg_le_abs (m : ℝ)
    have hr : ((2 : ℝ) ^ (n - 1) : ℝ) ≤ (2 ^ n : ℝ) - 2 + (m : ℝ) + 2 := by linarith
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by positivity
    have h1_r : (1 : ℝ) ≤ (2 ^ n : ℝ) - 2 + (m : ℝ) := by linarith
    have hz : (1 : ℤ) ≤ (2 ^ n : ℤ) - 2 + m := by exact_mod_cast h1_r
    exact ⟨hz, hr⟩
  rw [← summable_nat_add_iff N₀]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) * ((1 / 2 : ℝ) ^ (n - 1)) / Real.log 2) := by
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
    have h2 : Summable (fun n : ℕ ↦ (n : ℝ) * ((1 / 2 : ℝ) ^ (n - 1))) := by
      rw [← summable_nat_add_iff 1]
      have hsum_add :=
        (h1.add (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)))
      refine hsum_add.congr fun n ↦ ?_
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    simpa only [div_eq_mul_inv] using h2.mul_right (Real.log 2)⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun j ↦ ?_)
    ((summable_nat_add_iff N₀).mpr hgeom)
  obtain ⟨hz_pos, hr_ge⟩ := hN₀_bound (j + N₀) (Nat.le_add_left N₀ j)
  exact log2SlowTailMeasure_hit_prob_le (hN₀ (j + N₀) (Nat.le_add_left N₀ j)).1 hr_ge hz_pos

/-- Counterexample disproving the unguarded Theorem B(ii) statement (where only `r(n) ≤ C₀`
is assumed without a positive lower bound `0 < c₀ ≤ r(n)`): on `(ℕ → ℕ, log2SlowTailMeasure^⊗ℕ)`,
`log2SlowTailMeasure` has full support on `ℕ`, step hazards `0 < r(n) ≤ 1` strictly decreasing
for `n ≥ 1`, yet `sampleMax ξ n ω = charLevel log2SlowTailMeasure n + m` occurs infinitely often
with probability `0` for every `m : ℤ`. -/
theorem theoremB_part_ii_counterexample :
    let ν : Measure ℕ := log2SlowTailMeasure
    let μ : Measure (ℕ → ℕ) := Measure.infinitePi (Function.const ℕ ν)
    let ξ : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
    IsProbabilityMeasure ν ∧
      ProbabilityTheory.IsIIDSample ξ ν μ ∧
      (∀ i : ℕ, ν {i} ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → 0 < stepLogTail ν n ∧ stepLogTail ν n ≤ 1) ∧
      (∀ j k : ℕ, 1 ≤ j → j < k → stepLogTail ν k < stepLogTail ν j) ∧
      (∀ m : ℤ,
        μ {ω : ℕ → ℕ | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m} = 0) := by
  intro ν μ ξ
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_log2SlowTailMeasure
  have hξ : ProbabilityTheory.IsIIDSample ξ ν μ :=
    ProbabilityTheory.isIIDSample_eval_infinitePi ν
  have hpos : ∀ i : ℕ, ν {i} ≠ 0 := log2SlowTailMeasure_singleton_ne_zero
  obtain ⟨hpos_r, hle1, hdec⟩ := stepLogTail_log2SlowTailMeasure_props
  refine ⟨hν, hξ, hpos, fun n hn ↦ ⟨hpos_r n hn, hle1 n hn⟩, hdec, fun m ↦ ?_⟩
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  let E : ℕ → Set (ℕ → ℕ) := fun n ↦
    {ω : ℕ → ℕ | (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m}
  have hsum : Summable (fun n : ℕ ↦ μ.real (E n)) := log2SlowTailMeasure_summable_hit m
  have hnull : μ (Filter.limsup E atTop) = 0 :=
    lemma1_borel_cantelli_zero ((summable_nat_add_iff 1).mpr hsum)
  refine le_antisymm ?_ zero_le
  rw [← hnull]
  refine measure_mono fun ω hω ↦ ?_
  rw [mem_limsup_iff_frequently_mem]
  exact hω

/-- Elementary exponential lower bound `exp(-(q / (1 - q))) ≤ 1 - q` for `q < 1`. -/
private lemma exp_neg_div_one_sub_le_one_sub' {q : ℝ} (hq : q < 1) :
    Real.exp (-(q / (1 - q))) ≤ 1 - q := by
  have h1q : 0 < 1 - q := by linarith
  have h1 : 1 / (1 - q) ≤ Real.exp (q / (1 - q)) := by
    have hadd : q / (1 - q) + 1 = 1 / (1 - q) := by field_simp [h1q.ne']; ring
    linarith [Real.add_one_le_exp (q / (1 - q))]
  have h2 : 1 ≤ (1 - q) * Real.exp (q / (1 - q)) := by
    rw [mul_comm]; exact (div_le_iff₀ h1q).mp h1
  calc Real.exp (-(q / (1 - q)))
      ≤ Real.exp (-(q / (1 - q))) * ((1 - q) * Real.exp (q / (1 - q))) :=
        le_mul_of_one_le_right (Real.exp_pos _).le h2
    _ = 1 - q := by
        have hmul : Real.exp (-(q / (1 - q))) * Real.exp (q / (1 - q)) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linear_combination (1 - q) * hmul

/-- Repaired Theorem B(ii): under uniform two-sided step-hazard bounds
`0 < c₀ ≤ stepLogTail ν n ≤ C₀` for all `n ≥ 1`, `sampleMax ξ n ω = charLevel ν n + m`
occurs infinitely often with probability `1` for every `m : ℤ`. -/
theorem theoremB_part_ii_repaired {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hbds : ∀ n : ℕ, 1 ≤ n → c₀ ≤ stepLogTail ν n ∧ stepLogTail ν n ≤ C₀)
    (m : ℤ) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m} = 1 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (lt_of_lt_of_le hc₀ (hbds 1 le_rfl).1) (hbds 1 le_rfl).2
  have hR_ge : ∀ k : ℕ, (k : ℝ) * c₀ ≤ cumLogTail ν k := fun k ↦ by
    rw [← sum_Icc_stepLogTail_eq_cumLogTail ν k]
    calc (k : ℝ) * c₀
        = ∑ _j ∈ Finset.Icc 1 k, c₀ := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show k + 1 - 1 = k by omega]
      _ ≤ ∑ j ∈ Finset.Icc 1 k, stepLogTail ν j :=
            Finset.sum_le_sum fun j hj ↦ (hbds j (Finset.mem_Icc.mp hj).1).1
  have hR_top : Tendsto (cumLogTail ν) atTop atTop :=
    tendsto_atTop_mono hR_ge (tendsto_natCast_atTop_atTop.atTop_mul_const hc₀)
  have hgap : ∀ᶠ k in atTop, 1 ≤ Real.exp (cumLogTail ν (k + 1)) - Real.exp (cumLogTail ν k) := by
    have hev : ∀ᶠ k in atTop, (1 : ℝ) ≤ (Real.exp c₀ - 1) * Real.exp (cumLogTail ν k) := by
      have he_gt : 0 < Real.exp c₀ - 1 := by linarith [Real.add_one_le_exp c₀]
      have htop : Tendsto (fun k : ℕ ↦ (Real.exp c₀ - 1) * Real.exp (cumLogTail ν k)) atTop atTop :=
        (Real.tendsto_exp_atTop.comp hR_top).const_mul_atTop he_gt
      exact htop.eventually_ge_atTop 1
    filter_upwards [hev] with k hk
    have hstep : cumLogTail ν (k + 1) = cumLogTail ν k + stepLogTail ν (k + 1) := by
      rw [stepLogTail_succ]; ring
    have hge_c₀ := (hbds (k + 1) (by omega)).1
    have hexp_ge : Real.exp c₀ ≤ Real.exp (stepLogTail ν (k + 1)) := Real.exp_le_exp.mpr hge_c₀
    calc (1 : ℝ)
        ≤ (Real.exp c₀ - 1) * Real.exp (cumLogTail ν k) := hk
      _ ≤ (Real.exp (stepLogTail ν (k + 1)) - 1) * Real.exp (cumLogTail ν k) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (cumLogTail ν k) * Real.exp (stepLogTail ν (k + 1)) -
            Real.exp (cumLogTail ν k) := by
          ring
      _ = Real.exp (cumLogTail ν (k + 1)) - Real.exp (cumLogTail ν k) := by
          rw [← Real.exp_add, ← hstep]
  let l₀ : ℕ := m.natAbs
  let Kmin : ℕ := l₀ + 1
  let target : ℕ → ℕ := fun k ↦ ((k : ℤ) + m).toNat
  have htarget_ge1 : ∀ k : ℕ, Kmin ≤ k → 1 ≤ target k := fun k hk ↦ by
    dsimp only [target, Kmin, l₀]; omega
  have htarget_cast : ∀ k : ℕ, Kmin ≤ k → (target k : ℤ) = (k : ℤ) + m := fun k hk ↦ by
    dsimp only [target, Kmin, l₀]; omega
  let A : ℕ → Set Ω := fun k ↦ {ω : Ω | sampleMax ξ (firstIndex ν k) ω = target k}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    (measurableSet_singleton (target k)).preimage
      (measurable_sampleMax hξ.measurable (firstIndex ν k))
  have hA_val : ∀ k : ℕ, Kmin ≤ k →
      μ.real (A k) =
        (1 - Real.exp (-cumLogTail ν (target k + 1))) ^ (firstIndex ν k) -
          (1 - Real.exp (-cumLogTail ν (target k))) ^ (firstIndex ν k) := fun k hk ↦ by
    have hk1 := htarget_ge1 k hk
    let S₁ : Set Ω := {ω : Ω | sampleMax ξ (firstIndex ν k) ω ≤ target k}
    let S₀ : Set Ω := {ω : Ω | sampleMax ξ (firstIndex ν k) ω ≤ target k - 1}
    have hS₀_meas : MeasurableSet S₀ :=
      measurableSet_Iic.preimage (measurable_sampleMax hξ.measurable (firstIndex ν k))
    have hS₀₁ : S₀ ⊆ S₁ := fun _ hω ↦ le_trans hω (Nat.sub_le _ 1)
    have hdiff : A k = S₁ \ S₀ := by
      ext ω
      simp only [A, S₁, S₀, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
    rw [hdiff, measureReal_sdiff hS₀₁ hS₀_meas (measure_ne_top μ _),
      measureReal_sampleMax_le_of_isIIDSample hξ (firstIndex ν k) (target k),
      measureReal_sampleMax_le_of_isIIDSample hξ (firstIndex ν k) (target k - 1),
      show target k - 1 + 1 = target k by omega, exp_neg_cumLogTail hpos, exp_neg_cumLogTail hpos]
  let c₁ : ℝ := Real.exp (-(Real.exp ((l₀ : ℝ) * C₀) + 1)) *
    (1 - Real.exp (-(Real.exp (-((l₀ : ℝ) * C₀)) * (1 - Real.exp (-c₀)))))
  have hc₁_pos : 0 < c₁ := by
    have h1 : 0 < Real.exp (-((l₀ : ℝ) * C₀)) * (1 - Real.exp (-c₀)) := by
      have : Real.exp (-c₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact mul_pos (Real.exp_pos _) (by linarith)
    have h2 : Real.exp (-(Real.exp (-((l₀ : ℝ) * C₀)) * (1 - Real.exp (-c₀)))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    exact mul_pos (Real.exp_pos _) (by linarith)
  have hA_lo : ∀ᶠ k in atTop, c₁ ≤ μ.real (A k) := by
    have hR_sub : Tendsto (fun k : ℕ ↦ cumLogTail ν k - 2 * cumLogTail ν (target k + 1))
        atTop atBot := by
      have hlin : Tendsto (fun k : ℕ ↦ (2 * l₀ : ℝ) * C₀ - c₀ * (k : ℝ)) atTop atBot :=
        tendsto_const_nhds.add_atBot
          (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₀))
      refine tendsto_atBot_mono' atTop ?_ hlin
      filter_upwards [eventually_ge_atTop Kmin] with k hk
      have hR_mono : cumLogTail ν k ≤ cumLogTail ν (target k + 1) + ((l₀ : ℝ) * C₀) := by
        rcases le_or_gt k (target k + 1) with hle | hlt
        · have hm := (strictMono_cumLogTail hpos).monotone hle
          have hl0 : 0 ≤ (l₀ : ℝ) * C₀ := by positivity
          linarith
        · have hsub := cumLogTail_sub_cumLogTail_eq_sum ν hlt.le
          have hcard : (Finset.Icc (target k + 1 + 1) k).card ≤ l₀ := by
            rw [Nat.card_Icc]
            have := htarget_cast k hk
            omega
          have hsum_le : cumLogTail ν k - cumLogTail ν (target k + 1) ≤ (l₀ : ℝ) * C₀ := by
            rw [hsub]
            calc ∑ j ∈ Finset.Icc (target k + 1 + 1) k, stepLogTail ν j
                ≤ ∑ _j ∈ Finset.Icc (target k + 1 + 1) k, C₀ :=
                  Finset.sum_le_sum fun j hj ↦
                    (hbds j (by have := (Finset.mem_Icc.mp hj).1; omega)).2
              _ = ((Finset.Icc (target k + 1 + 1) k).card : ℝ) * C₀ := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (l₀ : ℝ) * C₀ :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC₀_pos.le
          linarith
      have h1 := hR_ge k
      have hpos_R : 0 ≤ cumLogTail ν (target k + 1) := cumLogTail_nonneg ν (target k + 1)
      linarith
    have hR_target_top : Tendsto (fun k : ℕ ↦ cumLogTail ν (target k + 1)) atTop atTop :=
      hR_top.comp (tendsto_atTop.mpr fun M ↦ (eventually_ge_atTop (M + Kmin)).mono fun k hk ↦ by
        have := htarget_cast k (by omega)
        omega)
    have hratio_zero : Tendsto (fun k : ℕ ↦
        (firstIndex ν k : ℝ) * (Real.exp (-cumLogTail ν (target k + 1))) ^ 2 /
          (1 - Real.exp (-cumLogTail ν (target k + 1)))) atTop (𝓝 0) := by
      have hnum_zero : Tendsto (fun k : ℕ ↦
          (firstIndex ν k : ℝ) * (Real.exp (-cumLogTail ν (target k + 1))) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦
            Real.exp (cumLogTail ν k - 2 * cumLogTail ν (target k + 1))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hR_sub
        have h2 :
            Tendsto (fun k : ℕ ↦ (Real.exp (-cumLogTail ν (target k + 1))) ^ 2) atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp hR_target_top)).pow 2
        have hsum_add : Tendsto (fun k : ℕ ↦
            Real.exp (cumLogTail ν k - 2 * cumLogTail ν (target k + 1)) +
              (Real.exp (-cumLogTail ν (target k + 1))) ^ 2) atTop (𝓝 0) := by
          simpa only [add_zero] using h1.add h2
        have hub_eq : Tendsto (fun k : ℕ ↦
            (Real.exp (cumLogTail ν k) + 1) * (Real.exp (-cumLogTail ν (target k + 1))) ^ 2)
            atTop (𝓝 0) := by
          refine hsum_add.congr' (Eventually.of_forall fun k ↦ ?_)
          dsimp only
          rw [add_mul, one_mul]
          congr 1
          rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]
          congr 1
          exact congrArg Real.exp (by push_cast; ring)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_eq
          (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun k ↦ ?_)
        have hceil : (firstIndex ν k : ℝ) ≤ Real.exp (cumLogTail ν k) + 1 := by
          rw [firstIndex_def]
          exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
        exact mul_le_mul_of_nonneg_right hceil (sq_nonneg _)
      have hden_one :
          Tendsto (fun k : ℕ ↦ 1 - Real.exp (-cumLogTail ν (target k + 1))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hR_target_top))
      have hdiv := hnum_zero.div hden_one one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    filter_upwards [eventually_ge_atTop Kmin,
      hratio_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hR_target_top.eventually_ge_atTop 1] with k hk hrat_lt hRt1
    rw [hA_val k hk]
    set n : ℕ := firstIndex ν k
    set q₁ : ℝ := Real.exp (-cumLogTail ν (target k + 1))
    set q₀ : ℝ := Real.exp (-cumLogTail ν (target k))
    have hq₁_pos : 0 < q₁ := Real.exp_pos _
    have hq₁_lt1 : q₁ < 1 := by
      dsimp only [q₁]
      rw [exp_neg_cumLogTail hpos]; exact measureReal_Ici_lt_one hpos (by omega)
    have hq₀_le1 : q₀ ≤ 1 := by
      dsimp only [q₀]
      rw [exp_neg_cumLogTail hpos]; exact measureReal_le_one
    have h1q₁_pos : 0 < 1 - q₁ := by linarith
    have hdiff_factor :
        (1 - q₁) ^ n - (1 - q₀) ^ n = (1 - q₁) ^ n * (1 - ((1 - q₀) / (1 - q₁)) ^ n) := by
      rw [mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero n h1q₁_pos.ne')]
    have hV₁_ge : Real.exp (-(Real.exp ((l₀ : ℝ) * C₀) + 1)) ≤ (1 - q₁) ^ n := by
      have hexp_step := exp_neg_div_one_sub_le_one_sub' hq₁_lt1
      have hpow_ge : Real.exp (-((n : ℝ) * (q₁ / (1 - q₁)))) ≤ (1 - q₁) ^ n := by
        calc Real.exp (-((n : ℝ) * (q₁ / (1 - q₁))))
            = (Real.exp (-(q₁ / (1 - q₁)))) ^ n := by
                rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
          _ ≤ (1 - q₁) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hexp_step n
      have hsplit : (n : ℝ) * (q₁ / (1 - q₁)) =
          (n : ℝ) * q₁ + (n : ℝ) * q₁ ^ 2 / (1 - q₁) := by
        field_simp [h1q₁_pos.ne']; ring
      have hR_diff : cumLogTail ν k - cumLogTail ν (target k + 1) ≤ (l₀ : ℝ) * C₀ := by
        rcases le_or_gt k (target k + 1) with hle | hlt
        · have hm := (strictMono_cumLogTail hpos).monotone hle
          have hl0 : 0 ≤ (l₀ : ℝ) * C₀ := by positivity
          linarith
        · rw [cumLogTail_sub_cumLogTail_eq_sum ν hlt.le]
          have hcard : (Finset.Icc (target k + 1 + 1) k).card ≤ l₀ := by
            rw [Nat.card_Icc]
            have := htarget_cast k hk
            omega
          calc ∑ j ∈ Finset.Icc (target k + 1 + 1) k, stepLogTail ν j
              ≤ ∑ _j ∈ Finset.Icc (target k + 1 + 1) k, C₀ :=
                Finset.sum_le_sum fun j hj ↦
                  (hbds j (by have := (Finset.mem_Icc.mp hj).1; omega)).2
            _ = ((Finset.Icc (target k + 1 + 1) k).card : ℝ) * C₀ := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (l₀ : ℝ) * C₀ :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC₀_pos.le
      have hnq₁_le : (n : ℝ) * q₁ ≤ Real.exp ((l₀ : ℝ) * C₀) + 1 / 2 := by
        have hceil : (n : ℝ) ≤ Real.exp (cumLogTail ν k) + 1 := by
          dsimp only [n]; rw [firstIndex_def]; exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
        have hprod1 : Real.exp (cumLogTail ν k) * q₁ =
            Real.exp (cumLogTail ν k - cumLogTail ν (target k + 1)) := by
          dsimp only [q₁]; rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
        have hq₁_half : q₁ ≤ 1 / 2 := by
          have hexp_ge2 : (2 : ℝ) ≤ Real.exp (cumLogTail ν (target k + 1)) := by
            linarith [Real.add_one_le_exp (cumLogTail ν (target k + 1))]
          dsimp only [q₁]; rw [Real.exp_neg, one_div]
          exact (inv_le_inv₀ (Real.exp_pos _) zero_lt_two).mpr hexp_ge2
        calc (n : ℝ) * q₁
            ≤ (Real.exp (cumLogTail ν k) + 1) * q₁ := mul_le_mul_of_nonneg_right hceil hq₁_pos.le
          _ = Real.exp (cumLogTail ν k - cumLogTail ν (target k + 1)) + q₁ := by
              rw [add_mul, one_mul, hprod1]
          _ ≤ Real.exp ((l₀ : ℝ) * C₀) + 1 / 2 :=
              add_le_add (Real.exp_le_exp.mpr hR_diff) hq₁_half
      have hrat' : (n : ℝ) * q₁ ^ 2 / (1 - q₁) ≤ 1 / 2 := by simpa [n, q₁] using hrat_lt.le
      exact (Real.exp_le_exp.mpr (by linarith)).trans hpow_ge
    have hV₂_le :
        ((1 - q₀) / (1 - q₁)) ^ n ≤
          Real.exp (-(Real.exp (-((l₀ : ℝ) * C₀)) * (1 - Real.exp (-c₀)))) := by
      have hnum_eq : (1 - q₀) / (1 - q₁) = 1 - (q₀ - q₁) / (1 - q₁) := by
        field_simp [h1q₁_pos.ne']; ring
      have hexp_le :
          ((1 - q₀) / (1 - q₁)) ^ n ≤ Real.exp (-((n : ℝ) * ((q₀ - q₁) / (1 - q₁)))) := by
        calc ((1 - q₀) / (1 - q₁)) ^ n
            = (1 - (q₀ - q₁) / (1 - q₁)) ^ n := by rw [hnum_eq]
          _ ≤ (Real.exp (-((q₀ - q₁) / (1 - q₁)))) ^ n := by
              refine pow_le_pow_left₀
                (by rw [← hnum_eq]; exact div_nonneg (by linarith) h1q₁_pos.le)
                (Real.one_sub_le_exp_neg _) n
          _ = Real.exp (-((n : ℝ) * ((q₀ - q₁) / (1 - q₁)))) := by
              rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
      have hgap_ge : Real.exp (-((l₀ : ℝ) * C₀)) * (1 - Real.exp (-c₀)) ≤
          (n : ℝ) * ((q₀ - q₁) / (1 - q₁)) := by
        have hsub_R : cumLogTail ν (target k) - cumLogTail ν k ≤ (l₀ : ℝ) * C₀ := by
          rcases le_or_gt (target k) k with hle | hlt
          · have hm := (strictMono_cumLogTail hpos).monotone hle
            have hl0 : 0 ≤ (l₀ : ℝ) * C₀ := by positivity
            linarith
          · rw [cumLogTail_sub_cumLogTail_eq_sum ν hlt.le]
            have hcard : (Finset.Icc (k + 1) (target k)).card ≤ l₀ := by
              rw [Nat.card_Icc]
              have := htarget_cast k hk
              omega
            calc ∑ j ∈ Finset.Icc (k + 1) (target k), stepLogTail ν j
                ≤ ∑ _j ∈ Finset.Icc (k + 1) (target k), C₀ :=
                  Finset.sum_le_sum fun j hj ↦
                    (hbds j (by have := (Finset.mem_Icc.mp hj).1; omega)).2
              _ = ((Finset.Icc (k + 1) (target k)).card : ℝ) * C₀ := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (l₀ : ℝ) * C₀ :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC₀_pos.le
        have hq_diff : q₀ - q₁ = q₀ * (1 - Real.exp (-stepLogTail ν (target k + 1))) := by
          have hadd : -cumLogTail ν (target k + 1) =
              -cumLogTail ν (target k) + (-stepLogTail ν (target k + 1)) := by
            rw [stepLogTail_succ]; ring
          dsimp only [q₀, q₁]; rw [hadd, Real.exp_add]; ring
        have h1c₀ : 1 - Real.exp (-c₀) ≤ 1 - Real.exp (-stepLogTail ν (target k + 1)) := by
          have := (hbds (target k + 1) (by omega)).1
          linarith [Real.exp_le_exp.mpr (by linarith : -stepLogTail ν (target k + 1) ≤ -c₀)]
        have hn_ge : Real.exp (cumLogTail ν k) ≤ (n : ℝ) := by
          dsimp only [n]; rw [firstIndex_def]; exact Nat.le_ceil _
        have hq₀_pos : 0 < q₀ := Real.exp_pos _
        have h1c₀_nn : 0 ≤ 1 - Real.exp (-c₀) := by
          linarith [Real.exp_le_one_iff.mpr (by linarith : -c₀ ≤ 0)]
        have hdiv_ge : q₀ - q₁ ≤ (q₀ - q₁) / (1 - q₁) :=
          le_div_self (by rw [hq_diff]; exact mul_nonneg hq₀_pos.le (by linarith)) h1q₁_pos
            (by linarith)
        calc Real.exp (-((l₀ : ℝ) * C₀)) * (1 - Real.exp (-c₀))
            ≤ Real.exp (cumLogTail ν k - cumLogTail ν (target k)) * (1 - Real.exp (-c₀)) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) h1c₀_nn
          _ = (Real.exp (cumLogTail ν k) * q₀) * (1 - Real.exp (-c₀)) := by
              dsimp only [q₀]; rw [sub_eq_add_neg, Real.exp_add]
          _ ≤ ((n : ℝ) * q₀) * (1 - Real.exp (-stepLogTail ν (target k + 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hn_ge hq₀_pos.le) h1c₀ h1c₀_nn
                (mul_nonneg (Nat.cast_nonneg _) hq₀_pos.le)
          _ = (n : ℝ) * (q₀ - q₁) := by rw [hq_diff]; ring
          _ ≤ (n : ℝ) * ((q₀ - q₁) / (1 - q₁)) :=
              mul_le_mul_of_nonneg_left hdiv_ge (Nat.cast_nonneg _)
      exact hexp_le.trans (Real.exp_le_exp.mpr (neg_le_neg hgap_ge))
    rw [hdiff_factor]
    have h2 : 1 - Real.exp (-(Real.exp (-((l₀ : ℝ) * C₀)) * (1 - Real.exp (-c₀)))) ≤
        1 - ((1 - q₀) / (1 - q₁)) ^ n := by linarith
    have h2_nn : 0 ≤ 1 - Real.exp (-(Real.exp (-((l₀ : ℝ) * C₀)) * (1 - Real.exp (-c₀)))) := by
      have : 0 < Real.exp (-((l₀ : ℝ) * C₀)) * (1 - Real.exp (-c₀)) := by
        have : Real.exp (-c₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        exact mul_pos (Real.exp_pos _) (by linarith)
      linarith [Real.exp_lt_one_iff.mpr (by linarith :
        -(Real.exp (-((l₀ : ℝ) * C₀)) * (1 - Real.exp (-c₀))) < 0)]
    exact mul_le_mul hV₁_ge h2 h2_nn (by positivity)
  have h_not_sum : ¬ Summable (fun k : ℕ ↦ μ.real (A k)) := by
    intro hsum
    obtain ⟨k, hk1, hk2⟩ :=
      (hA_lo.and (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hc₁_pos))).exists
    linarith
  have hdiv1 : ¬ Summable (fun k : ℕ ↦ μ.real (A (k + 1))) := fun h ↦
    h_not_sum ((summable_nat_add_iff 1).mp h)
  let d : ℕ := 2 * l₀ + 1
  let C_inter : ℝ := Real.exp (2 / (1 - ν.real (Set.Ici 1)))
  have hC_inter_pos : 0 < C_inter := Real.exp_pos _
  have hinter_le : ∀ j k : ℕ, Kmin ≤ j → Kmin ≤ k → j ≤ k - d →
      μ.real (A j ∩ A k) ≤ C_inter * μ.real (A j) * μ.real (A k) := fun j k hj hk hjk ↦ by
    set nj : ℕ := firstIndex ν j
    set nk : ℕ := firstIndex ν k
    have hj_lt_k : j < k := by omega
    have hmono_n : nj ≤ nk := monotone_firstIndex hpos hj_lt_k.le
    have htj_lt_tk : target j < target k := by
      have h1 := htarget_cast j hj
      have h2 := htarget_cast k hk
      dsimp only [d, l₀] at hjk ⊢
      omega
    have hj_le_tk : j ≤ target k := by
      have h2 := htarget_cast k hk
      dsimp only [d, l₀] at hjk ⊢
      omega
    by_cases hneq : nj = nk
    · have hempty : A j ∩ A k = ∅ := by
        ext ω
        simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro h1 h2
        have heq_n : firstIndex ν j = firstIndex ν k := hneq
        change sampleMax ξ (firstIndex ν j) ω = target j at h1
        change sampleMax ξ (firstIndex ν k) ω = target k at h2
        rw [heq_n, h2] at h1
        omega
      rw [hempty, measureReal_empty]
      exact mul_nonneg (mul_nonneg hC_inter_pos.le measureReal_nonneg) measureReal_nonneg
    · have hlt : nj < nk := lt_of_le_of_ne hmono_n hneq
      let B : Set Ω := {ω : Ω | (Finset.Ico nj nk).sup (fun i ↦ ξ i ω) = target k}
      let C : Set Ω := {ω : Ω | sampleMax ξ nj ω ≤ target k}
      have hsplit : ∀ ω : Ω,
          sampleMax ξ nk ω = max (sampleMax ξ nj ω) ((Finset.Ico nj nk).sup (fun i ↦ ξ i ω)) := by
        intro ω
        rw [sampleMax_def, sampleMax_def]
        have hunion : Finset.range nk = Finset.range nj ∪ Finset.Ico nj nk := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            Finset.Ico_union_Ico_eq_Ico (Nat.zero_le nj) hlt.le]
        rw [hunion, Finset.sup_union]
      have h_inter_eq : A j ∩ A k = A j ∩ B := by
        ext ω
        simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [hsplit ω, h1] at h2
          rcases max_choice (target j) ((Finset.Ico nj nk).sup (fun i ↦ ξ i ω)) with hm | hm
          · omega
          · linarith
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [hsplit ω, h1, h2]
          exact max_eq_right htj_lt_tk.le
      have h_sub : C ∩ B ⊆ A k := fun ω ⟨hC, hB⟩ ↦ by
        change sampleMax ξ nk ω = target k
        rw [hsplit ω, show (Finset.Ico nj nk).sup (fun i ↦ ξ i ω) = target k from hB]
        exact max_eq_right hC
      have h_meas_sup : ∀ (s : Finset ℕ) (S : Set ℕ), (↑s : Set ℕ) ⊆ S →
          Measurable[TauCeti.Probability.blockSigma ξ S]
            (fun ω ↦ s.sup (fun i ↦ ξ i ω)) := fun s S hs ↦ by
        induction s using Finset.induction with
        | empty => simpa only [Finset.sup_empty] using measurable_const
        | @insert a s' ha ih =>
          have hsub' : (↑s' : Set ℕ) ⊆ S :=
            (Finset.coe_subset.mpr (Finset.subset_insert a s')).trans hs
          have haS : a ∈ S := hs (Finset.mem_coe.mpr (Finset.mem_insert_self a s'))
          have hfn : (fun ω ↦ (insert a s').sup (fun i ↦ ξ i ω)) =
              fun ω ↦ max (ξ a ω) (s'.sup (fun i ↦ ξ i ω)) := by
            ext ω; exact Finset.sup_insert
          rw [hfn]
          exact (TauCeti.Probability.measurable_blockSigma_of_mem haS).max (ih hsub')
      have hAj_block : Measurable[TauCeti.Probability.blockSigma ξ (↑(Finset.range nj) : Set ℕ)]
          (fun ω ↦ sampleMax ξ nj ω) := by
        have hfn : (fun ω ↦ sampleMax ξ nj ω) = fun ω ↦ (Finset.range nj).sup (fun i ↦ ξ i ω) := by
          ext ω; exact sampleMax_def ξ nj ω
        rw [hfn]; exact h_meas_sup (Finset.range nj) _ Set.Subset.rfl
      have hB_block : Measurable[TauCeti.Probability.blockSigma ξ (↑(Finset.Ico nj nk) : Set ℕ)]
          (fun ω ↦ (Finset.Ico nj nk).sup (fun i ↦ ξ i ω)) :=
        h_meas_sup (Finset.Ico nj nk) _ Set.Subset.rfl
      have hdisj : Disjoint (↑(Finset.range nj) : Set ℕ) (↑(Finset.Ico nj nk) : Set ℕ) := by
        rw [Finset.disjoint_coe, Finset.disjoint_left]
        intro i hi1 hi2
        exact absurd (Finset.mem_Ico.mp hi2).1 (not_le_of_gt (Finset.mem_range.mp hi1))
      have h_indep : ProbabilityTheory.IndepFun
          (fun ω ↦ sampleMax ξ nj ω) (fun ω ↦ (Finset.Ico nj nk).sup (fun i ↦ ξ i ω)) μ :=
        TauCeti.Probability.indepFun_of_measurable_blockSigma
          (hξ.iIndepFun.precomp Subtype.val_injective) (fun i _ ↦ hξ.measurable i)
          hdisj hAj_block hB_block
      have hAj_set : A j = (fun ω ↦ sampleMax ξ nj ω) ⁻¹' {target j} := rfl
      have hC_set : C = (fun ω ↦ sampleMax ξ nj ω) ⁻¹' Set.Iic (target k) := rfl
      have hB_set : B = (fun ω ↦ (Finset.Ico nj nk).sup (fun i ↦ ξ i ω)) ⁻¹' {target k} := rfl
      have hμ_AjB : μ.real (A j ∩ B) = μ.real (A j) * μ.real B := by
        rw [hAj_set, hB_set]
        have hmeas := h_indep.measure_inter_preimage_eq_mul {target j} {target k}
          MeasurableSet.of_discrete MeasurableSet.of_discrete
        simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmeas
      have hμ_CB : μ.real (C ∩ B) = μ.real C * μ.real B := by
        rw [hC_set, hB_set]
        have hmeas := h_indep.measure_inter_preimage_eq_mul (Set.Iic (target k)) {target k}
          MeasurableSet.of_discrete MeasurableSet.of_discrete
        simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmeas
      have hC_val : μ.real C = (1 - Real.exp (-cumLogTail ν (target k + 1))) ^ nj := by
        dsimp only [C]
        rw [measureReal_sampleMax_le_of_isIIDSample hξ nj (target k), exp_neg_cumLogTail hpos]
      have hCB_le : μ.real (C ∩ B) ≤ μ.real (A k) := measureReal_mono h_sub (measure_ne_top μ _)
      have hmul : μ.real (A j ∩ A k) * (1 - Real.exp (-cumLogTail ν (target k + 1))) ^ nj ≤
          μ.real (A j) * μ.real (A k) := by
        calc μ.real (A j ∩ A k) * (1 - Real.exp (-cumLogTail ν (target k + 1))) ^ nj
            = μ.real (A j ∩ B) * μ.real C := by rw [h_inter_eq, hC_val]
          _ = (μ.real (A j) * μ.real B) * μ.real C := by rw [hμ_AjB]
          _ = μ.real (A j) * (μ.real C * μ.real B) := by ring
          _ = μ.real (A j) * μ.real (C ∩ B) := by rw [hμ_CB]
          _ ≤ μ.real (A j) * μ.real (A k) := mul_le_mul_of_nonneg_left hCB_le measureReal_nonneg
      set q : ℝ := Real.exp (-cumLogTail ν (target k + 1))
      set q₁ : ℝ := ν.real (Set.Ici 1)
      have hq_pos : 0 < q := Real.exp_pos _
      have hq₁_lt1 : q₁ < 1 := measureReal_Ici_lt_one hpos le_rfl
      have hq_le_q₁ : q ≤ q₁ := by
        dsimp only [q, q₁]; rw [exp_neg_cumLogTail hpos]
        exact measureReal_mono (Set.Ici_subset_Ici.mpr (by omega)) (measure_ne_top ν _)
      have h1q_pos : 0 < 1 - q := by linarith
      have h1q₁_pos : 0 < 1 - q₁ := by linarith
      have hj_le_exp : (nj : ℝ) * q ≤ 2 := by
        have hceil : (nj : ℝ) ≤ Real.exp (cumLogTail ν j) + 1 := by
          dsimp only [nj]; rw [firstIndex_def]; exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
        have hR_le : cumLogTail ν j ≤ cumLogTail ν (target k + 1) :=
          (strictMono_cumLogTail hpos).monotone (by omega)
        have hprod_le1 : Real.exp (cumLogTail ν j) * q ≤ 1 := by
          dsimp only [q]; rw [← Real.exp_add, ← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith)
        have hq_le1 : q ≤ 1 := by
          dsimp only [q]; rw [exp_neg_cumLogTail hpos]; exact measureReal_le_one
        calc (nj : ℝ) * q
            ≤ (Real.exp (cumLogTail ν j) + 1) * q := mul_le_mul_of_nonneg_right hceil hq_pos.le
          _ = Real.exp (cumLogTail ν j) * q + q := by ring
          _ ≤ 2 := by linarith
      have hpow_ge : Real.exp (-(2 / (1 - q₁))) ≤ (1 - q) ^ nj := by
        have hexp_step := exp_neg_div_one_sub_le_one_sub' (by linarith : q < 1)
        have harg_le : (nj : ℝ) * (q / (1 - q)) ≤ 2 / (1 - q₁) := by
          calc (nj : ℝ) * (q / (1 - q))
              = ((nj : ℝ) * q) / (1 - q) := (mul_div_assoc _ _ _).symm
            _ ≤ 2 / (1 - q) := div_le_div_of_nonneg_right hj_le_exp h1q_pos.le
            _ ≤ 2 / (1 - q₁) := div_le_div_of_nonneg_left zero_le_two h1q₁_pos (by linarith)
        calc Real.exp (-(2 / (1 - q₁)))
            ≤ Real.exp (-((nj : ℝ) * (q / (1 - q)))) := Real.exp_le_exp.mpr (neg_le_neg harg_le)
          _ = (Real.exp (-(q / (1 - q)))) ^ nj := by
              rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
          _ ≤ (1 - q) ^ nj := pow_le_pow_left₀ (Real.exp_pos _).le hexp_step nj
      have hle :
          μ.real (A j ∩ A k) * Real.exp (-(2 / (1 - q₁))) ≤ μ.real (A j) * μ.real (A k) :=
        (mul_le_mul_of_nonneg_left hpow_ge measureReal_nonneg).trans hmul
      calc μ.real (A j ∩ A k)
          = (μ.real (A j ∩ A k) * Real.exp (-(2 / (1 - q₁)))) * C_inter := by
              dsimp only [C_inter, q₁]
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ (μ.real (A j) * μ.real (A k)) * C_inter :=
              mul_le_mul_of_nonneg_right hle hC_inter_pos.le
        _ = C_inter * μ.real (A j) * μ.real (A k) := by ring
  have hK_pos : 0 < 2 * C_inter := by positivity
  have hliminf : Filter.liminf (fun n : ℕ ↦
      (((∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, μ.real (A j ∩ A k)) /
        (∑ j ∈ Finset.Icc 1 n, μ.real (A j)) ^ 2 : ℝ) : EReal)) atTop ≤
      ((2 * C_inter : ℝ) : EReal) := by
    refine liminf_doubleSum_div_sq_le_two_mul_of_limsup_pairSum_le hdiv1 ?_
    let S₁ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, μ.real (A k)
    let S₂ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k, μ.real (A j ∩ A k)
    have hS₁_top : Tendsto S₁ atTop atTop := by
      have hEq : S₁ = fun n ↦ ∑ i ∈ Finset.range n, μ.real (A (i + 1)) :=
        funext fun n ↦ sum_Icc_one_eq_sum_range (fun j ↦ μ.real (A j)) n
      rw [hEq]
      exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv1
    have hbound : ∀ n : ℕ, S₂ n ≤ C_inter * (S₁ n) ^ 2 + ((Kmin + d : ℕ) : ℝ) * S₁ n +
        (Kmin : ℝ) := fun n ↦ by
      have hk_le : ∀ k ∈ Finset.Icc 1 n,
          ∑ j ∈ Finset.Ico 1 k, μ.real (A j ∩ A k) ≤
            (∑ j ∈ Finset.Ico 1 k, C_inter * μ.real (A j) * μ.real (A k)) +
              ((Kmin + d : ℕ) : ℝ) * μ.real (A k) := fun k _ ↦ by
        let g : ℕ → ℝ := fun j ↦ C_inter * μ.real (A j) * μ.real (A k)
        have hsplit : ∑ j ∈ Finset.Ico 1 k, μ.real (A j ∩ A k) ≤
            (∑ j ∈ Finset.Ico 1 k, if Kmin ≤ j ∧ Kmin ≤ k ∧ j ≤ k - d then g j else 0) +
              ∑ j ∈ Finset.Ico 1 k,
                if ¬ (Kmin ≤ j ∧ Kmin ≤ k ∧ j ≤ k - d) then μ.real (A k) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hcond : Kmin ≤ j ∧ Kmin ≤ k ∧ j ≤ k - d
          · have h1 : (if Kmin ≤ j ∧ Kmin ≤ k ∧ j ≤ k - d then g j else 0) = g j := by
              split_ifs; rfl
            have h2 : (if ¬ (Kmin ≤ j ∧ Kmin ≤ k ∧ j ≤ k - d) then μ.real (A k) else 0) = 0 := by
              split_ifs; rfl
            rw [h1, h2, add_zero]
            exact hinter_le j k hcond.1 hcond.2.1 hcond.2.2
          · have h1 : (if Kmin ≤ j ∧ Kmin ≤ k ∧ j ≤ k - d then g j else 0) = 0 := by
              split_ifs; rfl
            have h2 : (if ¬ (Kmin ≤ j ∧ Kmin ≤ k ∧ j ≤ k - d) then μ.real (A k) else 0) =
                μ.real (A k) := by
              split_ifs; rfl
            rw [h1, h2, zero_add]
            exact measureReal_mono Set.inter_subset_right (measure_ne_top μ _)
        have h1_le : (∑ j ∈ Finset.Ico 1 k, if Kmin ≤ j ∧ Kmin ≤ k ∧ j ≤ k - d then g j else 0) ≤
            ∑ j ∈ Finset.Ico 1 k, g j :=
          Finset.sum_le_sum fun j _ ↦ by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (mul_nonneg hC_inter_pos.le measureReal_nonneg) measureReal_nonneg
        have h2_le :
            (∑ j ∈ Finset.Ico 1 k,
              if ¬ (Kmin ≤ j ∧ Kmin ≤ k ∧ j ≤ k - d) then μ.real (A k) else 0) ≤
              ((Kmin + d : ℕ) : ℝ) * μ.real (A k) := by
          let F : Finset ℕ :=
            (Finset.Ico 1 k).filter (fun j ↦ ¬ (Kmin ≤ j ∧ Kmin ≤ k ∧ j ≤ k - d))
          have hcard : F.card ≤ Kmin + d := by
            by_cases hk_lt : k < Kmin
            · have hsub : F ⊆ Finset.Ico 1 Kmin := fun j hj ↦ by
                simp only [F, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
                exact ⟨hj.1.1, hj.1.2.trans hk_lt⟩
              exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
            · have hk_ge : Kmin ≤ k := Nat.le_of_not_lt hk_lt
              have hsub : F ⊆ Finset.Ico 1 Kmin ∪ Finset.Ioc (k - d) k := fun j hj ↦ by
                simp only [F, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union,
                  Finset.mem_Ioc] at hj ⊢
                by_cases hj_lt : j < Kmin
                · left; exact ⟨hj.1.1, hj_lt⟩
                · right
                  have hj_ge : Kmin ≤ j := Nat.le_of_not_lt hj_lt
                  have hnot : ¬ j ≤ k - d := fun hle ↦ hj.2 ⟨hj_ge, hk_ge, hle⟩
                  exact ⟨Nat.lt_of_not_ge hnot, hj.1.2.le⟩
              refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
              rw [Nat.card_Ico, Nat.card_Ioc]
              omega
          rw [← Finset.sum_filter]
          calc ∑ _j ∈ F, μ.real (A k)
              = (F.card : ℝ) * μ.real (A k) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((Kmin + d : ℕ) : ℝ) * μ.real (A k) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) measureReal_nonneg
        exact hsplit.trans (add_le_add h1_le h2_le)
      have htri_le :
          (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k, C_inter * μ.real (A j) * μ.real (A k)) ≤
            ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, C_inter * μ.real (A j) * μ.real (A k) := by
        refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro j hj
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
            (Finset.mem_Ico.mp hj).2.le.trans (Finset.mem_Icc.mp hk).2⟩
        · intro _ _ _
          exact mul_nonneg (mul_nonneg hC_inter_pos.le measureReal_nonneg) measureReal_nonneg
      have hsq_eq :
          (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, C_inter * μ.real (A j) * μ.real (A k)) =
            C_inter * (S₁ n) ^ 2 := by
        have hS₁sq :
            C_inter * (S₁ n) ^ 2 =
              C_inter * ((∑ j ∈ Finset.Icc 1 n, μ.real (A j)) *
                (∑ k ∈ Finset.Icc 1 n, μ.real (A k))) := by
          dsimp only [S₁]; rw [sq]
        rw [hS₁sq, Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      calc S₂ n
          ≤ ∑ k ∈ Finset.Icc 1 n,
              ((∑ j ∈ Finset.Ico 1 k, C_inter * μ.real (A j) * μ.real (A k)) +
                ((Kmin + d : ℕ) : ℝ) * μ.real (A k)) := Finset.sum_le_sum hk_le
        _ = (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k, C_inter * μ.real (A j) * μ.real (A k)) +
              ((Kmin + d : ℕ) : ℝ) * S₁ n := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, C_inter * μ.real (A j) * μ.real (A k)) +
              ((Kmin + d : ℕ) : ℝ) * S₁ n := add_le_add_left htri_le _
        _ = C_inter * (S₁ n) ^ 2 + ((Kmin + d : ℕ) : ℝ) * S₁ n := by rw [hsq_eq]
        _ ≤ C_inter * (S₁ n) ^ 2 + ((Kmin + d : ℕ) : ℝ) * S₁ n + (Kmin : ℝ) := by
            linarith [show (0 : ℝ) ≤ (Kmin : ℝ) from Nat.cast_nonneg _]
    have hrem_zero : Tendsto
        (fun n : ℕ ↦ (((Kmin + d : ℕ) : ℝ) * S₁ n + (Kmin : ℝ)) / (S₁ n) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((Kmin + d : ℕ) : ℝ) / S₁ n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hS₁_top
      have h2 : Tendsto (fun n : ℕ ↦ (Kmin : ℝ) / (S₁ n) ^ 2) atTop (𝓝 0) := by
        have hS₁_sq : Tendsto (fun n : ℕ ↦ (S₁ n) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hS₁_top
        exact tendsto_const_nhds.div_atTop hS₁_sq
      have h12 : Tendsto
          (fun n : ℕ ↦ ((Kmin + d : ℕ) : ℝ) / S₁ n + (Kmin : ℝ) / (S₁ n) ^ 2) atTop (𝓝 0) := by
        simpa only [add_zero] using h1.add h2
      refine h12.congr' ?_
      filter_upwards [hS₁_top.eventually_gt_atTop 0] with n hn
      field_simp [hn.ne']
    rcases eq_or_ne (Filter.limsup (fun n : ℕ ↦ ((S₂ n / (S₁ n) ^ 2 : ℝ) : EReal)) atTop) ⊥ with
        hbot | hnbot
    · rw [hbot]; exact bot_le
    rcases eq_or_ne (Filter.limsup (fun n : ℕ ↦ ((S₂ n / (S₁ n) ^ 2 : ℝ) : EReal)) atTop) ⊤ with
        htop | hntop
    · exfalso
      have hev1 : ∀ᶠ n in atTop,
          ((S₂ n / (S₁ n) ^ 2 : ℝ) : EReal) ≤ ((C_inter + 1 : ℝ) : EReal) := by
        filter_upwards [hS₁_top.eventually_gt_atTop 0,
          hrem_zero.eventually (gt_mem_nhds zero_lt_one)] with n hS₁_pos hdiv_lt
        have hdiv_le : S₂ n / (S₁ n) ^ 2 ≤
            C_inter + (((Kmin + d : ℕ) : ℝ) * S₁ n + (Kmin : ℝ)) / (S₁ n) ^ 2 := by
          have hS₁_ne : S₁ n ≠ 0 := hS₁_pos.ne'
          calc S₂ n / (S₁ n) ^ 2
              ≤ (C_inter * (S₁ n) ^ 2 + ((Kmin + d : ℕ) : ℝ) * S₁ n + (Kmin : ℝ)) /
                  (S₁ n) ^ 2 :=
                div_le_div_of_nonneg_right (hbound n) (sq_nonneg _)
            _ = C_inter + (((Kmin + d : ℕ) : ℝ) * S₁ n + (Kmin : ℝ)) / (S₁ n) ^ 2 := by
                field_simp [hS₁_ne]; ring
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      have hle1 := Filter.limsup_le_of_le (h := hev1)
      rw [htop] at hle1
      exact (not_le_of_gt (EReal.coe_lt_top _)) hle1
    · have h_le_eps : ∀ r : ℕ,
          Filter.limsup (fun n : ℕ ↦ ((S₂ n / (S₁ n) ^ 2 : ℝ) : EReal)) atTop ≤
            ((C_inter + 1 / ((r : ℝ) + 1) : ℝ) : EReal) := fun r ↦ by
        set eps : ℝ := 1 / ((r : ℝ) + 1)
        have heps_pos : 0 < eps := by positivity
        refine Filter.limsup_le_of_le (h := ?_)
        filter_upwards [hS₁_top.eventually_gt_atTop 0,
          hrem_zero.eventually (gt_mem_nhds heps_pos)] with n hS₁_pos hdiv_lt
        have hdiv_le : S₂ n / (S₁ n) ^ 2 ≤
            C_inter + (((Kmin + d : ℕ) : ℝ) * S₁ n + (Kmin : ℝ)) / (S₁ n) ^ 2 := by
          have hS₁_ne : S₁ n ≠ 0 := hS₁_pos.ne'
          calc S₂ n / (S₁ n) ^ 2
              ≤ (C_inter * (S₁ n) ^ 2 + ((Kmin + d : ℕ) : ℝ) * S₁ n + (Kmin : ℝ)) /
                  (S₁ n) ^ 2 :=
                div_le_div_of_nonneg_right (hbound n) (sq_nonneg _)
            _ = C_inter + (((Kmin + d : ℕ) : ℝ) * S₁ n + (Kmin : ℝ)) / (S₁ n) ^ 2 := by
                field_simp [hS₁_ne]; ring
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      set z : EReal := Filter.limsup (fun n : ℕ ↦ ((S₂ n / (S₁ n) ^ 2 : ℝ) : EReal)) atTop
      have hz : (z.toReal : EReal) = z := EReal.coe_toReal hntop hnbot
      change z ≤ (C_inter : EReal)
      rw [← hz, EReal.coe_le_coe_iff]
      have hlim : Tendsto (fun r : ℕ ↦ C_inter + 1 / ((r : ℝ) + 1)) atTop (𝓝 C_inter) := by
        have h0 : Tendsto (fun r : ℕ ↦ 1 / ((r : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [add_zero] using (tendsto_const_nhds (x := C_inter)).add h0
      exact ge_of_tendsto hlim (Eventually.of_forall fun r ↦
        EReal.coe_le_coe_iff.mp (hz ▸ h_le_eps r))
  have hks := lemma1_kochen_stone_lower_bound (fun k _ ↦ hA_meas k) hdiv1 hK_pos hliminf
  obtain ⟨K₀, hK₀⟩ := (hgap.and (eventually_ge_atTop Kmin)).exists_forall_of_atTop
  have hsub : Filter.limsup A atTop ⊆
      {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m} := by
    intro ω hω
    rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hω
    rw [Set.mem_ofPred_eq, Filter.frequently_atTop]
    intro N
    obtain ⟨K₁, hK₁⟩ :=
      ((tendsto_firstIndex_atTop hpos).eventually_ge_atTop N).exists_forall_of_atTop
    obtain ⟨k, hk_ge, hk_mem⟩ := hω (max K₀ K₁)
    have hk_K₀ : K₀ ≤ k := (le_max_left K₀ K₁).trans hk_ge
    have hk_K₁ : K₁ ≤ k := (le_max_right K₀ K₁).trans hk_ge
    obtain ⟨hgap_k, hk_min⟩ := hK₀ k hk_K₀
    have hchar : charLevel ν (firstIndex ν k) = k := charLevel_firstIndex_eq hpos hgap_k
    refine ⟨firstIndex ν k, hK₁ k hk_K₁, ?_⟩
    have hhit : sampleMax ξ (firstIndex ν k) ω = target k := hk_mem
    rw [hhit, htarget_cast k hk_min, hchar]
  have hpos_lim : 0 < μ.real (Filter.limsup A atTop) :=
    (one_div_pos.mpr hK_pos).trans_le hks
  have hpos_hit :
      0 < μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m} := by
    have hpos_limsup : 0 < μ (Filter.limsup A atTop) := by
      rw [pos_iff_ne_zero]
      intro h0
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos_lim
      exact lt_irrefl 0 hpos_lim
    exact hpos_limsup.trans_le (measure_mono hsub)
  exact (measure_frequently_sampleMax_sub_eq_zero_or_one hξ m).resolve_left hpos_hit.ne'

end TheoremBPartII

end Papers.arxiv_2503_20487
