module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Krishna
   Jagannathan, "Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate
   Feedback", arXiv:2507.08599 (v3), https://arxiv.org/abs/2507.08599v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08599.NormalApprox

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Geometric Windowing Throughput Bounds, Sharp Repairs, and Regret Comparisons

Formalization of multi-block windowing strategies, Geometric Windowing throughput and regret
bounds, sharp repairs with explicit counterexamples to the unadjusted displayed bounds,
asymptotic regret comparisons, and the rate-one blocklength-weighted block-error identity for
*Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate Feedback*
(`arXiv:2507.08599v3`):

1. **Single-block Gaussian penalty factor and rearrangements**: positivity of
   `gaussianPenaltyFactor` on $(0, 1)$ via Mills' ratio, and rearrangements of
   `leadingThroughputFs`, `leadingSuccessBits`, and `leadingSuccessBitsOfErr`.
2. **Pilot-block-safe windowing representation**: sum-of-blocks decomposition of
   `windowingSuccessBits` over $i > 0$, total and prefix sums of `geomWindowVec`, the $O(\log T)$
   query-count identity, and the exact finite-sum expansion of `geomWindowSuccessBits`.
3. **Sharp Geometric Windowing throughput bounds**: sharp lower and upper bounds
   (`geomWindowSuccessBits_ge_repairedLowerBound`, `geomWindowSuccessBits_ge_lowerBound`,
   `geomWindowSuccessBits_le_repairedUpperBound`) retaining the pilot-block $(T - 1)$ factor and
   geometric-sum boundary offsets.
4. **Counterexamples to the unadjusted Geometric Windowing inequalities**: explicit witnesses for
   Theorem 3.5 showing that dropping $-\sqrt{2}$ from the upper-bound geometric sum violates the
   displayed upper bound (`paperGeomWindowUpperBound_lt_geomWindowSuccessBits_half`, at
   $\delta = \epsilon_{\mathrm{eff}} = 1/2$, all $M \ge 1$) and writing $T = 2^M - 1$ instead of
   the pilot-excluded transmission count $T - 1 = 2^M - 2$ violates the displayed lower bound
   (`geomWindowSuccessBits_lt_paperLowerBound_witness`, at $\delta = 1/100$,
   $\epsilon_{\mathrm{eff}} = 1/2$, $M = 2$).
5. **Two-sided $\Theta(\sqrt{T})$ regret bounds**: against both `capacityOracleBits` ($M \ge 2$)
   and the finite-blocklength `oracleSuccessBits` (all sufficiently large $M$).
6. **Asymptotic regret comparisons and single-query lower bound**: $\sqrt{T} / T^{2/3} \to 0$ and
   $(T - n) / \sqrt{n} \ge \sqrt{T / 2}$ on $(0, T / 2]$.
7. **Weighted block-error interpretation at rate one**: `rate_one_weighted_block_error_throughput`
   verifying the blocklength-weighted block-error identity when every block transmits at rate $1$.

## Source correspondence

- `2_preliminaries_and_problem_statement.tex`:
  `\label{eqn:block_error}`.
- `3.2_windowing.tex`: `\label{thm:geometric_windowing}`.
- `3.3_comparisons_lower_bound.tex` and
  `4_conclusions.tex`: `\label{sec:conclusions}`.
- `appendix_proof_of_theorems.tex`: `\label{appendix:appendix_5}`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2507_08599

/-! ### 1. Single-Block Gaussian Penalty Factor and Rearrangements -/

private lemma unitInterval_mul_one_sub_nonneg (δ : unitInterval) :
    0 ≤ (δ : ℝ) * (1 - (δ : ℝ)) :=
  mul_nonneg δ.2.1 (sub_nonneg.mpr δ.2.2)

private lemma unitInterval_mul_one_sub_pos {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) : 0 < (δ : ℝ) * (1 - (δ : ℝ)) :=
  mul_pos hδ0 (sub_pos.mpr hδ1)

/-- The Gaussian penalty coefficient
$Q^{-1}(\epsilon_{\mathrm{eff}})(1 - \epsilon_{\mathrm{eff}}) +
\frac{e^{-(Q^{-1}(\epsilon_{\mathrm{eff}}))^2 / 2}}{\sqrt{2\pi}}$ is strictly positive for every
$\epsilon_{\mathrm{eff}} \in (0, 1)$. -/
theorem gaussianPenaltyFactor_pos {εeff : ℝ} (hε : εeff ∈ Set.Ioo (0 : ℝ) 1) :
    0 < gaussianPenaltyFactor εeff := by
  rw [gaussianPenaltyFactor_def]
  have hm := ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal (-gaussianQInv εeff)
  rw [gaussianQ_neg, gaussianQ_gaussianQInv hε,
    TauCeti.Probability.gaussianPDFReal_zero_one] at hm
  have hexp : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((-gaussianQInv εeff) ^ 2 / 2)) =
      Real.exp (-(gaussianQInv εeff) ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
    rw [neg_sq, inv_mul_eq_div]; congr 2; ring
  rw [hexp] at hm; linarith

/-- Single-block rearrangement of `leadingThroughputFs`: for
$b = \sqrt{\frac{\delta(1 - \delta)}{T_e}} Q^{-1}(\epsilon_{\mathrm{eff}})$,
$$F_s(b, \delta, T_e) = (1 - \delta)(1 - \epsilon_{\mathrm{eff}}) -
\sqrt{\frac{\delta(1 - \delta)}{T_e}}\,\mathrm{gaussianPenaltyFactor}(\epsilon_{\mathrm{eff}}).$$ -/
theorem leadingThroughputFs_eq_sub_gaussianPenaltyFactor (δ : unitInterval) (Te : ℝ) (εeff : ℝ) :
    leadingThroughputFs δ Te
      (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * gaussianQInv εeff) εeff =
      (1 - (δ : ℝ)) * (1 - εeff) -
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * gaussianPenaltyFactor εeff := by
  rw [leadingThroughputFs_def, gaussianPenaltyFactor_def]
  have hrad : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) =
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) / Real.sqrt (2 * Real.pi) := by
    rcases le_or_gt 0 Te with hTe | hTe
    · rw [show (δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te) =
          ((δ : ℝ) * (1 - (δ : ℝ)) / Te) / (2 * Real.pi) by ring,
        Real.sqrt_div (div_nonneg (unitInterval_mul_one_sub_nonneg δ) hTe)]
    · have h1 : (δ : ℝ) * (1 - (δ : ℝ)) / Te ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (unitInterval_mul_one_sub_nonneg δ) hTe.le
      have h2 : (δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (unitInterval_mul_one_sub_nonneg δ)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hTe.le)
      rw [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos h2, zero_div]
  rw [hrad]; ring

/-- Single-block rearrangement of `leadingSuccessBits` for transmission length $T_t$ following
$T_e$ estimation bits with backoff
$b = \sqrt{\frac{\delta(1 - \delta)}{T_e}} Q^{-1}(\epsilon_{\mathrm{eff}})$. -/
theorem leadingSuccessBits_eq_mul_sub_gaussianPenaltyFactor (δ : unitInterval) (Te Tt εeff : ℝ) :
    leadingSuccessBits δ (Te + Tt) Te
      (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * gaussianQInv εeff) εeff =
      Tt * ((1 - (δ : ℝ)) * (1 - εeff) -
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * gaussianPenaltyFactor εeff) := by
  rw [leadingSuccessBits_def, add_sub_cancel_left,
    leadingThroughputFs_eq_sub_gaussianPenaltyFactor]

/-- Single-block rearrangement of `leadingSuccessBitsOfErr` in terms of
`gaussianPenaltyFactor`. -/
theorem leadingSuccessBitsOfErr_eq_mul_sub_gaussianPenaltyFactor (δ : unitInterval)
    (T Te εeff : ℝ) :
    leadingSuccessBitsOfErr δ T Te εeff =
      (T - Te) * ((1 - (δ : ℝ)) * (1 - εeff) -
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * gaussianPenaltyFactor εeff) := by
  rw [leadingSuccessBitsOfErr_def, leadingSuccessBits_def,
    leadingThroughputFs_eq_sub_gaussianPenaltyFactor]

/-! ### 2. Pilot-Block-Safe Windowing Representation -/

/-- Multi-block windowing throughput `windowingSuccessBits δ εeff M Tvec` is the sum over all
transmission blocks $i \in \{1, \dots, M - 1\}$ (excluding the pilot block $i = 0$) of the
single-block leading throughput with $T_{e, i} = \sum_{j < i} T_j$ and $T_{t, i} = T_i$. -/
theorem windowingSuccessBits_eq_sum_leadingSuccessBits (δ : unitInterval) (εeff : ℝ) (M : ℕ)
    (Tvec : Fin M → ℕ) :
    windowingSuccessBits δ εeff M Tvec =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ 0 < (i : ℕ)),
        leadingSuccessBits δ
          ((∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j < i), (Tvec j : ℝ)) + (Tvec i : ℝ))
          (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j < i), (Tvec j : ℝ))
          (windowBackoff δ (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j < i), Tvec j) εeff)
          εeff := by
  rw [windowingSuccessBits_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [windowBackoff_def, Nat.cast_sum, leadingSuccessBits_eq_mul_sub_gaussianPenaltyFactor]

/-- Total horizon identity $\sum_{i=0}^{M-1} T_i = 2^M - 1$ for `geomWindowVec M`. -/
theorem sum_geomWindowVec (M : ℕ) :
    (∑ i : Fin M, (geomWindowVec M i : ℝ)) = (2 : ℝ) ^ M - 1 := by
  simp only [geomWindowVec_def, Nat.cast_pow, Nat.cast_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (2 : ℝ) ^ i),
    geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  ring

/-- Total transmission-bit identity $\sum_{i > 0} T_i = 2^M - 2$ (excluding the length-$1$ pilot
block $i = 0$) for `geomWindowVec M` when $M \ge 1$. -/
theorem sum_geomWindowVec_pos {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ 0 < (i : ℕ)), (geomWindowVec M i : ℝ)) =
      (2 : ℝ) ^ M - 2 := by
  let z : Fin M := ⟨0, hM⟩
  have hmem : z ∉ Finset.univ.filter (fun i : Fin M ↦ 0 < (i : ℕ)) := by simp [z]
  have huniv : Finset.univ = insert z (Finset.univ.filter (fun i : Fin M ↦ 0 < (i : ℕ))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, z]
    omega
  have htot := sum_geomWindowVec M
  rw [huniv, Finset.sum_insert hmem] at htot
  have hz : (geomWindowVec M z : ℝ) = 1 := by simp [geomWindowVec_def, z]
  linarith

/-- Cumulative prior bits identity $\sum_{j < i} T_j = 2^i - 1$ for block $i$ under
`geomWindowVec M`. -/
theorem sum_filter_lt_geomWindowVec {M : ℕ} (i : Fin M) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j < i), (geomWindowVec M j : ℝ)) =
      (2 : ℝ) ^ (i : ℕ) - 1 := by
  have hbij :
      (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j < i), (geomWindowVec M j : ℝ)) =
        ∑ k ∈ Finset.range (i : ℕ), (2 : ℝ) ^ k := by
    refine Finset.sum_bij (fun (j : Fin M) _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_filter, Fin.lt_def] at hj; exact Finset.mem_range.mpr hj.2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, hk.trans i.isLt⟩, ?_, rfl⟩
      rw [Finset.mem_filter, Fin.lt_def]; exact ⟨Finset.mem_univ _, hk⟩
    · intro j _; rw [geomWindowVec_def, Nat.cast_pow, Nat.cast_ofNat]
  rw [hbij, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring

/-- Exact query-count identity for Geometric Windowing: with $M \ge 1$ blocks and total horizon
$T = 2^M - 1$, the number of feedback queries $M - 1$ equals $\log_2(T + 1) - 1$. -/
theorem geomWindow_queryCount {M : ℕ} (hM : 1 ≤ M) :
    ((M - 1 : ℕ) : ℝ) = Real.logb 2 (((2 : ℝ) ^ M - 1) + 1) - 1 := by
  rw [sub_add_cancel, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_sub hM,
    Nat.cast_one]

/-- Exact finite-sum expansion of `geomWindowSuccessBits δ εeff M` for $M \ge 1$:
$$\mathcal{N}(\epsilon_{\mathrm{eff}}, \delta, M, \vec{T}) =
(2^M - 2)(1 - \delta)(1 - \epsilon_{\mathrm{eff}}) -
\sqrt{\delta(1 - \delta)}\,\mathrm{gaussianPenaltyFactor}(\epsilon_{\mathrm{eff}})
\sum_{i=1}^{M-1} \frac{2^i}{\sqrt{2^i - 1}}.$$ -/
theorem geomWindowSuccessBits_eq_sum_range (δ : unitInterval) (εeff : ℝ) {M : ℕ}
    (hM : 1 ≤ M) :
    geomWindowSuccessBits δ εeff M =
      ((2 : ℝ) ^ M - 2) * (1 - (δ : ℝ)) * (1 - εeff) -
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * gaussianPenaltyFactor εeff *
          ∑ i ∈ Finset.Ico 1 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1) := by
  rw [geomWindowSuccessBits_def, windowingSuccessBits_def]
  have hvar : 0 ≤ (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_nonneg δ
  let S := Finset.univ.filter (fun i : Fin M ↦ 0 < (i : ℕ))
  have hrew :
      (∑ i ∈ S,
        (geomWindowVec M i : ℝ) *
          ((1 - (δ : ℝ)) * (1 - εeff) -
            Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) /
              (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j < i), (geomWindowVec M j : ℝ))) *
              gaussianPenaltyFactor εeff)) =
      (∑ i ∈ S, (geomWindowVec M i : ℝ) * ((1 - (δ : ℝ)) * (1 - εeff))) -
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * gaussianPenaltyFactor εeff *
          ∑ i ∈ S, (2 : ℝ) ^ (i : ℕ) / Real.sqrt ((2 : ℝ) ^ (i : ℕ) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_filter_lt_geomWindowVec i, Real.sqrt_div hvar, geomWindowVec_def,
      Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hrew, ← Finset.sum_mul, sum_geomWindowVec_pos hM, ← mul_assoc]
  congr 2
  refine Finset.sum_bij (fun (i : Fin M) _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_Ico.mpr ⟨hi.2, i.isLt⟩
  · intro _ _ _ _ h; exact Fin.ext h
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
  · intro _ _; rfl

/-! ### 3. Sharp Geometric Windowing Throughput Bounds -/

private lemma sqrt_two_sub_one_pos : 0 < Real.sqrt 2 - 1 := by
  rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

private lemma inv_sqrt_two_sub_one : 1 / (Real.sqrt 2 - 1) = Real.sqrt 2 + 1 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [div_eq_iff sqrt_two_sub_one_pos.ne']; nlinarith

private lemma sqrt_two_pow_eq (k : ℕ) : (Real.sqrt 2) ^ k = Real.sqrt ((2 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity)]

private lemma two_pow_div_sqrt_two_pow (k : ℕ) :
    (2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
  have hpos : 0 < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr (by positivity)
  rw [sqrt_two_pow_eq, div_eq_iff hpos.ne', ← sq, Real.sq_sqrt (by positivity)]

private lemma sum_Ico_sqrt_two_pow {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ Finset.Ico 1 M, (Real.sqrt 2) ^ i) =
      (Real.sqrt ((2 : ℝ) ^ M) - Real.sqrt 2) / (Real.sqrt 2 - 1) := by
  have hne : Real.sqrt 2 - 1 ≠ 0 := sqrt_two_sub_one_pos.ne'
  have h1 := geom_sum_eq (sub_pos.mp sqrt_two_sub_one_pos).ne' M
  rw [← Finset.sum_range_add_sum_Ico _ hM, Finset.sum_range_one, pow_zero] at h1
  rw [← sqrt_two_pow_eq M, eq_div_iff hne]
  have h2 := congrArg (· * (Real.sqrt 2 - 1)) h1
  rw [add_mul, div_mul_cancel₀ _ hne] at h2; linarith

private lemma sum_Ico_two_pow_div_sqrt_ge {M : ℕ} (hM : 1 ≤ M) :
    (Real.sqrt ((2 : ℝ) ^ M) - Real.sqrt 2) / (Real.sqrt 2 - 1) ≤
      ∑ i ∈ Finset.Ico 1 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1) := by
  rw [← sum_Ico_sqrt_two_pow hM]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ i := by
    simpa using pow_le_pow_right₀ one_le_two (Finset.mem_Ico.mp hi).1
  rw [← two_pow_div_sqrt_two_pow i]
  exact div_le_div_of_nonneg_left (by positivity)
    (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))

private lemma sum_Ico_two_pow_div_sqrt_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ Finset.Ico 1 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1)) ≤
      (Real.sqrt (2 * (2 : ℝ) ^ M) - 2) / (Real.sqrt 2 - 1) := by
  have hub : (∑ i ∈ Finset.Ico 1 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1)) ≤
      ∑ i ∈ Finset.Ico 1 M, Real.sqrt 2 * (Real.sqrt 2) ^ i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ i := by
      simpa using pow_le_pow_right₀ one_le_two (Finset.mem_Ico.mp hi).1
    have hdiv_le : (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1) ≤
        (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i / 2) :=
      div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith))
    refine hdiv_le.trans_eq ?_
    rw [Real.sqrt_div (by positivity), div_div_eq_mul_div,
      mul_comm ((2 : ℝ) ^ i), mul_div_assoc, two_pow_div_sqrt_two_pow]
  refine hub.trans_eq ?_
  rw [← Finset.mul_sum, sum_Ico_sqrt_two_pow hM, ← mul_div_assoc]
  congr 1; rw [mul_sub, ← Real.sqrt_mul zero_le_two, Real.mul_self_sqrt zero_le_two]

/-- **Repaired Geometric Windowing throughput lower bound**: for every $M \ge 1$,
$\delta \in [0, 1]$, and $\epsilon_{\mathrm{eff}} \in (0, 1)$, with $T = 2^M - 1$,
$$(T - 1)(1 - \delta)(1 - \epsilon_{\mathrm{eff}}) -
\frac{(\sqrt{2(T + 1)} - 2)\sqrt{\delta(1 - \delta)}}{\sqrt{2} - 1}\,
\mathrm{gaussianPenaltyFactor}(\epsilon_{\mathrm{eff}}) \le
\mathcal{N}(\epsilon_{\mathrm{eff}}, \delta, M, \vec{T}).$$ -/
theorem geomWindowSuccessBits_ge_repairedLowerBound (δ : unitInterval) {εeff : ℝ}
    (hε : εeff ∈ Set.Ioo (0 : ℝ) 1) {M : ℕ} (hM : 1 ≤ M) :
    let T : ℝ := (2 : ℝ) ^ M - 1
    (T - 1) * (1 - (δ : ℝ)) * (1 - εeff) -
      (Real.sqrt (2 * (T + 1)) - 2) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) /
        (Real.sqrt 2 - 1) * gaussianPenaltyFactor εeff ≤
      geomWindowSuccessBits δ εeff M := by
  intro T
  rw [geomWindowSuccessBits_eq_sum_range δ εeff hM]
  have hpen : 0 ≤ gaussianPenaltyFactor εeff := (gaussianPenaltyFactor_pos hε).le
  have hmul := mul_le_mul_of_nonneg_left (sum_Ico_two_pow_div_sqrt_le hM)
    (by positivity : 0 ≤ Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * gaussianPenaltyFactor εeff)
  dsimp only [T]; rw [sub_add_cancel]
  have heq : (Real.sqrt (2 * (2 : ℝ) ^ M) - 2) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) /
      (Real.sqrt 2 - 1) * gaussianPenaltyFactor εeff =
    Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * gaussianPenaltyFactor εeff *
      ((Real.sqrt (2 * (2 : ℝ) ^ M) - 2) / (Real.sqrt 2 - 1)) := by ring
  linarith

/-- **Geometric Windowing throughput lower bound** (dropping the $-2$ boundary offset): for every
$M \ge 1$, $\delta \in [0, 1]$, and $\epsilon_{\mathrm{eff}} \in (0, 1)$, with $T = 2^M - 1$,
$$(T - 1)(1 - \delta)(1 - \epsilon_{\mathrm{eff}}) -
\frac{\sqrt{2(T + 1)\delta(1 - \delta)}}{\sqrt{2} - 1}\,
\mathrm{gaussianPenaltyFactor}(\epsilon_{\mathrm{eff}}) \le
\mathcal{N}(\epsilon_{\mathrm{eff}}, \delta, M, \vec{T}).$$ -/
theorem geomWindowSuccessBits_ge_lowerBound (δ : unitInterval) {εeff : ℝ}
    (hε : εeff ∈ Set.Ioo (0 : ℝ) 1) {M : ℕ} (hM : 1 ≤ M) :
    let T : ℝ := (2 : ℝ) ^ M - 1
    (T - 1) * (1 - (δ : ℝ)) * (1 - εeff) -
      Real.sqrt (2 * (T + 1) * (δ : ℝ) * (1 - (δ : ℝ))) / (Real.sqrt 2 - 1) *
        gaussianPenaltyFactor εeff ≤
      geomWindowSuccessBits δ εeff M := by
  intro T
  have hrep := geomWindowSuccessBits_ge_repairedLowerBound δ hε hM
  dsimp only [T] at hrep ⊢
  have hpen : 0 ≤ gaussianPenaltyFactor εeff := (gaussianPenaltyFactor_pos hε).le
  have hden : 0 < Real.sqrt 2 - 1 := sqrt_two_sub_one_pos
  have hT1 : 0 ≤ 2 * ((2 : ℝ) ^ M - 1 + 1) := by rw [sub_add_cancel]; positivity
  rw [mul_assoc (2 * ((2 : ℝ) ^ M - 1 + 1)), Real.sqrt_mul hT1]
  have hdrop : (Real.sqrt (2 * ((2 : ℝ) ^ M - 1 + 1)) - 2) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) /
        (Real.sqrt 2 - 1) * gaussianPenaltyFactor εeff ≤
      Real.sqrt (2 * ((2 : ℝ) ^ M - 1 + 1)) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) /
        (Real.sqrt 2 - 1) * gaussianPenaltyFactor εeff := by
    gcongr; linarith
  linarith

/-- **Repaired Geometric Windowing throughput upper bound**: for every $M \ge 1$,
$\delta \in [0, 1]$, and $\epsilon_{\mathrm{eff}} \in (0, 1)$, with $T = 2^M - 1$,
$$\mathcal{N}(\epsilon_{\mathrm{eff}}, \delta, M, \vec{T}) \le
(T - 1)(1 - \delta)(1 - \epsilon_{\mathrm{eff}}) -
\frac{(\sqrt{T + 1} - \sqrt{2})\sqrt{\delta(1 - \delta)}}{\sqrt{2} - 1}\,
\mathrm{gaussianPenaltyFactor}(\epsilon_{\mathrm{eff}}).$$ -/
theorem geomWindowSuccessBits_le_repairedUpperBound (δ : unitInterval) {εeff : ℝ}
    (hε : εeff ∈ Set.Ioo (0 : ℝ) 1) {M : ℕ} (hM : 1 ≤ M) :
    let T : ℝ := (2 : ℝ) ^ M - 1
    geomWindowSuccessBits δ εeff M ≤
      (T - 1) * (1 - (δ : ℝ)) * (1 - εeff) -
        (Real.sqrt (T + 1) - Real.sqrt 2) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) /
          (Real.sqrt 2 - 1) * gaussianPenaltyFactor εeff := by
  intro T
  rw [geomWindowSuccessBits_eq_sum_range δ εeff hM]
  have hpen : 0 ≤ gaussianPenaltyFactor εeff := (gaussianPenaltyFactor_pos hε).le
  have hmul := mul_le_mul_of_nonneg_left (sum_Ico_two_pow_div_sqrt_ge hM)
    (by positivity : 0 ≤ Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * gaussianPenaltyFactor εeff)
  dsimp only [T]; rw [sub_add_cancel]
  have heq : (Real.sqrt ((2 : ℝ) ^ M) - Real.sqrt 2) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) /
      (Real.sqrt 2 - 1) * gaussianPenaltyFactor εeff =
    Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * gaussianPenaltyFactor εeff *
      ((Real.sqrt ((2 : ℝ) ^ M) - Real.sqrt 2) / (Real.sqrt 2 - 1)) := by ring
  linarith

/-! ### 4. Counterexamples to the Unadjusted Geometric Windowing Inequalities -/

private lemma gaussianPenaltyFactor_half :
    gaussianPenaltyFactor (1 / 2 : ℝ) = 1 / Real.sqrt (2 * Real.pi) := by
  rw [gaussianPenaltyFactor_def, gaussianQInv_half]; simp

private lemma sum_Ico_two_inv_sqrt_two_pow_sub {M : ℕ} (hM : 2 ≤ M) :
    (∑ i ∈ Finset.Ico 2 M, ((Real.sqrt 2)⁻¹ ^ (i - 1) - (Real.sqrt 2)⁻¹ ^ i)) =
      (Real.sqrt 2)⁻¹ - (Real.sqrt 2)⁻¹ ^ (M - 1) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]; simp only [Nat.add_sub_cancel]; ring

private lemma sum_Ico_two_pow_div_sqrt_gap_ge {M : ℕ} (hM : 1 ≤ M) :
    (3 / 2 : ℝ) <
      Real.sqrt ((2 : ℝ) ^ M) / (Real.sqrt 2 - 1) -
        ∑ i ∈ Finset.Ico 1 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1) := by
  have hden : 0 < Real.sqrt 2 - 1 := sqrt_two_sub_one_pos
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp only [Finset.Ico_self, Finset.sum_empty, sub_zero, pow_one]
    have hval : Real.sqrt 2 / (Real.sqrt 2 - 1) = 2 + Real.sqrt 2 := by
      rw [div_eq_iff hden.ne']; nlinarith
    rw [hval]; linarith
  · have hM_ge2 : 2 ≤ M := hM2
    have hsplit : (∑ i ∈ Finset.Ico 1 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1)) =
        2 + ∑ i ∈ Finset.Ico 2 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hM2]; norm_num
    have hterm_le : ∀ i ∈ Finset.Ico 2 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1) ≤
        (Real.sqrt 2) ^ i + (3 / 4 : ℝ) * (Real.sqrt 2)⁻¹ ^ i := by
      intro i hi
      set x : ℝ := (2 : ℝ) ^ i
      have hx_ge : 4 ≤ x := calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ one_le_two (Finset.mem_Ico.mp hi).1
      have hx_pos : 0 < x := by linarith
      have hx1_pos : 0 < x - 1 := by linarith
      have hsq_le : (x * Real.sqrt x) ^ 2 ≤ ((x + 3 / 4) * Real.sqrt (x - 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hx_pos.le, Real.sq_sqrt hx1_pos.le]; nlinarith
      have hle : x * Real.sqrt x ≤ (x + 3 / 4) * Real.sqrt (x - 1) := by
        have habs := sq_le_sq.mp hsq_le
        rwa [abs_of_pos (by positivity), abs_of_pos (by positivity)] at habs
      have hdiv : x / Real.sqrt (x - 1) ≤ (x + 3 / 4) / Real.sqrt x :=
        (div_le_div_iff₀ (Real.sqrt_pos.mpr hx1_pos) (Real.sqrt_pos.mpr hx_pos)).mpr hle
      refine hdiv.trans_eq ?_
      rw [add_div, two_pow_div_sqrt_two_pow i, ← sqrt_two_pow_eq i, div_eq_mul_inv, inv_pow]
    have hsum_main : (∑ i ∈ Finset.Ico 2 M, (Real.sqrt 2) ^ i) =
        (Real.sqrt ((2 : ℝ) ^ M) - 2) / (Real.sqrt 2 - 1) := by
      have h1 := sum_Ico_sqrt_two_pow hM
      rw [Finset.sum_eq_sum_Ico_succ_bot hM2, pow_one] at h1
      have h2 : (Real.sqrt ((2 : ℝ) ^ M) - Real.sqrt 2) / (Real.sqrt 2 - 1) - Real.sqrt 2 =
          (Real.sqrt ((2 : ℝ) ^ M) - 2) / (Real.sqrt 2 - 1) := by
        rw [sub_eq_iff_eq_add, div_eq_iff hden.ne', add_mul, div_mul_cancel₀ _ hden.ne']; nlinarith
      linarith
    have h2sub_pos : 0 < 2 - Real.sqrt 2 := by nlinarith
    have hinv_sum : (∑ i ∈ Finset.Ico 2 M, (Real.sqrt 2)⁻¹ ^ i) ≤ 1 / (2 - Real.sqrt 2) := by
      rw [le_div_iff₀ h2sub_pos]
      have htel : (∑ i ∈ Finset.Ico 2 M, (Real.sqrt 2)⁻¹ ^ i) * (Real.sqrt 2 - 1) =
          ∑ i ∈ Finset.Ico 2 M, ((Real.sqrt 2)⁻¹ ^ (i - 1) - (Real.sqrt 2)⁻¹ ^ i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := by have := (Finset.mem_Ico.mp hi).1; omega
        have hpow : (Real.sqrt 2)⁻¹ ^ i = (Real.sqrt 2)⁻¹ ^ (i - 1) * (Real.sqrt 2)⁻¹ := by
          conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ]
        rw [hpow, mul_sub, mul_assoc, inv_mul_cancel₀ hsqrt2_pos.ne']; ring
      have hle1 : (∑ i ∈ Finset.Ico 2 M, (Real.sqrt 2)⁻¹ ^ i) * (Real.sqrt 2 - 1) ≤
          (Real.sqrt 2)⁻¹ := by
        rw [htel, sum_Ico_two_inv_sqrt_two_pow_sub hM_ge2]
        linarith [show 0 ≤ (Real.sqrt 2)⁻¹ ^ (M - 1) by positivity]
      have hmul := mul_le_mul_of_nonneg_right hle1 hsqrt2_pos.le
      rw [inv_mul_cancel₀ hsqrt2_pos.ne', mul_assoc] at hmul
      rwa [show (Real.sqrt 2 - 1) * Real.sqrt 2 = 2 - Real.sqrt 2 by nlinarith] at hmul
    have hsum_le : (∑ i ∈ Finset.Ico 2 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1)) ≤
        (Real.sqrt ((2 : ℝ) ^ M) - 2) / (Real.sqrt 2 - 1) +
          (3 / 4 : ℝ) * (1 / (2 - Real.sqrt 2)) := by
      calc (∑ i ∈ Finset.Ico 2 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1))
          ≤ ∑ i ∈ Finset.Ico 2 M, ((Real.sqrt 2) ^ i + (3 / 4 : ℝ) * (Real.sqrt 2)⁻¹ ^ i) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ i ∈ Finset.Ico 2 M, (Real.sqrt 2) ^ i) +
              (3 / 4 : ℝ) * ∑ i ∈ Finset.Ico 2 M, (Real.sqrt 2)⁻¹ ^ i := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := by rw [hsum_main]; gcongr
    have hinv2 : 1 / (2 - Real.sqrt 2) = 1 + Real.sqrt 2 / 2 := by
      rw [div_eq_iff h2sub_pos.ne']; nlinarith
    have hsub : Real.sqrt ((2 : ℝ) ^ M) / (Real.sqrt 2 - 1) -
        (Real.sqrt ((2 : ℝ) ^ M) - 2) / (Real.sqrt 2 - 1) = 2 * (1 / (Real.sqrt 2 - 1)) := by
      rw [← sub_div]; ring
    have hgt : (3 / 2 : ℝ) < (13 / 8 : ℝ) * Real.sqrt 2 - 3 / 4 := by nlinarith
    linarith [hinv2, inv_sqrt_two_sub_one, hsub]

/-- **Counterexample to the unrepaired Geometric Windowing upper bound**: at
$\delta = \epsilon_{\mathrm{eff}} = 1/2$, for every $M \ge 1$ ($T = 2^M - 1$), the paper's
displayed upper-bound expression is strictly smaller than `geomWindowSuccessBits δ εeff M`. -/
theorem paperGeomWindowUpperBound_lt_geomWindowSuccessBits_half {M : ℕ} (hM : 1 ≤ M) :
    let δ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let εeff : ℝ := 1 / 2
    let T : ℝ := (2 : ℝ) ^ M - 1
    T * (1 - (δ : ℝ)) * (1 - εeff) -
      Real.sqrt ((T + 1) * (δ : ℝ) * (1 - (δ : ℝ))) / (Real.sqrt 2 - 1) *
        gaussianPenaltyFactor εeff <
      geomWindowSuccessBits δ εeff M := by
  intro δ εeff T
  rw [geomWindowSuccessBits_eq_sum_range δ εeff hM]
  dsimp only [δ, εeff, T]
  rw [gaussianPenaltyFactor_half, sub_add_cancel]
  have hpi_lt : Real.sqrt (2 * Real.pi) < 3 := by
    calc Real.sqrt (2 * Real.pi) < Real.sqrt (3 ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_d2])
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [mul_assoc ((2 : ℝ) ^ M), Real.sqrt_mul (by positivity), hq]
  have hgap : Real.sqrt (2 * Real.pi) / 2 <
      Real.sqrt ((2 : ℝ) ^ M) / (Real.sqrt 2 - 1) -
        ∑ i ∈ Finset.Ico 1 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1) := by
    linarith [sum_Ico_two_pow_div_sqrt_gap_ge hM]
  have hdiv := (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * Real.sqrt (2 * Real.pi))).mpr
    hgap
  rw [show Real.sqrt (2 * Real.pi) / 2 / (2 * Real.sqrt (2 * Real.pi)) = 1 / 4 by
    field_simp [hpi_pos.ne']; ring] at hdiv
  have halg : (Real.sqrt ((2 : ℝ) ^ M) / (Real.sqrt 2 - 1) -
        ∑ i ∈ Finset.Ico 1 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1)) /
      (2 * Real.sqrt (2 * Real.pi)) =
    Real.sqrt ((2 : ℝ) ^ M) * (1 / 2) / (Real.sqrt 2 - 1) * (1 / Real.sqrt (2 * Real.pi)) -
      1 / 2 * (1 / Real.sqrt (2 * Real.pi)) *
        ∑ i ∈ Finset.Ico 1 M, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1) := by ring
  linarith

/-- **Counterexample to the unadjusted Geometric Windowing lower bound**: at
$\delta = 1/100$, $\epsilon_{\mathrm{eff}} = 1/2$, and $M = 2$ ($T = 3$), `geomWindowSuccessBits`
is strictly smaller than the paper's displayed lower bound with leading factor $T$ instead of
$T - 1$. -/
theorem geomWindowSuccessBits_lt_paperLowerBound_witness :
    let δ : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
    let εeff : ℝ := 1 / 2
    let T : ℝ := (2 : ℝ) ^ 2 - 1
    0 < (δ : ℝ) ∧ (δ : ℝ) < 1 ∧ εeff ∈ Set.Ioo (0 : ℝ) 1 ∧
      geomWindowSuccessBits δ εeff 2 <
        T * (1 - (δ : ℝ)) * (1 - εeff) -
          Real.sqrt (2 * (T + 1) * (δ : ℝ) * (1 - (δ : ℝ))) / (Real.sqrt 2 - 1) *
            gaussianPenaltyFactor εeff := by
  intro δ εeff T
  refine ⟨by norm_num [δ], by norm_num [δ], ⟨by norm_num [εeff], by norm_num [εeff]⟩, ?_⟩
  rw [geomWindowSuccessBits_eq_sum_range δ εeff (by decide : 1 ≤ 2)]
  dsimp only [δ, εeff, T]
  rw [gaussianPenaltyFactor_half,
    show (∑ i ∈ Finset.Ico 1 2, (2 : ℝ) ^ i / Real.sqrt ((2 : ℝ) ^ i - 1)) = 2 by norm_num]
  set v : ℝ := Real.sqrt ((1 / 100 : ℝ) * (1 - 1 / 100))
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpi_gt : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (2 * Real.pi) :=
        Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_gt_d2])
  have hv_lt : v < 1 / 10 := by
    calc v < Real.sqrt ((1 / 10 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 / 10 := Real.sqrt_sq (by norm_num)
  have hrad_eq : Real.sqrt (2 * ((2 : ℝ) ^ 2 - 1 + 1) * (1 / 100) * (1 - 1 / 100)) =
      2 * Real.sqrt 2 * v := by
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
    rw [show 2 * ((2 : ℝ) ^ 2 - 1 + 1) * (1 / 100 : ℝ) * (1 - 1 / 100) =
        8 * ((1 / 100 : ℝ) * (1 - 1 / 100)) by ring, Real.sqrt_mul (by norm_num), h8]
  rw [hrad_eq]
  have hratio : 2 * Real.sqrt 2 / (Real.sqrt 2 - 1) - 2 = 2 * (1 + Real.sqrt 2) := by
    rw [sub_eq_iff_eq_add, div_eq_iff sqrt_two_sub_one_pos.ne']; nlinarith
  have hsub_lt : 2 * (1 + Real.sqrt 2) * v / Real.sqrt (2 * Real.pi) < 1 / 5 := by
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith
    have hnum : 2 * (1 + Real.sqrt 2) * v < 1 / 2 := by
      have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
      nlinarith
    rw [div_lt_iff₀ (by linarith)]; linarith
  have halg : 2 * Real.sqrt 2 * v / (Real.sqrt 2 - 1) * (1 / Real.sqrt (2 * Real.pi)) -
        v * (1 / Real.sqrt (2 * Real.pi)) * 2 =
      2 * (1 + Real.sqrt 2) * v / Real.sqrt (2 * Real.pi) := by
    linear_combination (v / Real.sqrt (2 * Real.pi)) * hratio
  linarith

/-! ### 5. Two-Sided $\Theta(\sqrt{T})$ Regret Bounds -/

private lemma cast_two_pow_sub_one (M : ℕ) :
    (((2 ^ M - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ M - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

private lemma sqrt_add_one_le_two_div_sqrt_three {x : ℝ} (hx : 3 ≤ x) :
    Real.sqrt (x + 1) ≤ (2 / Real.sqrt 3) * Real.sqrt x := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  calc Real.sqrt (x + 1) ≤ Real.sqrt ((4 / 3 : ℝ) * x) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt (4 / 3 : ℝ) * Real.sqrt x := Real.sqrt_mul (by norm_num) x
    _ = (2 / Real.sqrt 3) * Real.sqrt x := by rw [Real.sqrt_div (by norm_num), hsqrt4]

/-- **Two-sided $\Theta(\sqrt{T})$ regret bounds against the capacity oracle**: for every
$M \ge 2$, $\delta \in (0, 1)$, and $\epsilon_{\mathrm{eff}} \in (0, 1)$, with $T = 2^M - 1$,
the Geometric Windowing regret relative to `capacityOracleBits δ T εeff` satisfies
$$c_1 \sqrt{T} \le \mathcal{R} \le c_2 \sqrt{T}$$
with explicit positive constants $c_1, c_2 > 0$. -/
theorem geomWindowRegret_two_sided_sqrt_bounds {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {εeff : ℝ}
    (hε : εeff ∈ Set.Ioo (0 : ℝ) 1) {M : ℕ} (hM : 2 ≤ M) :
    let T : ℕ := 2 ^ M - 1
    let c₁ : ℝ :=
      (2 - Real.sqrt 2) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) /
        (2 * (Real.sqrt 2 - 1)) * gaussianPenaltyFactor εeff
    let c₂ : ℝ :=
      (1 - (δ : ℝ)) * (1 - εeff) +
        2 * Real.sqrt (2 * (δ : ℝ) * (1 - (δ : ℝ))) /
          (Real.sqrt 3 * (Real.sqrt 2 - 1)) * gaussianPenaltyFactor εeff
    0 < c₁ ∧ 0 < c₂ ∧
      c₁ * Real.sqrt (T : ℝ) ≤
        strategyRegret (capacityOracleBits δ T εeff) (geomWindowSuccessBits δ εeff M) ∧
      strategyRegret (capacityOracleBits δ T εeff) (geomWindowSuccessBits δ εeff M) ≤
        c₂ * Real.sqrt (T : ℝ) := by
  intro T c₁ c₂
  have hM1 : 1 ≤ M := by omega
  have hvar : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_pos hδ0 hδ1
  have hpen : 0 < gaussianPenaltyFactor εeff := gaussianPenaltyFactor_pos hε
  have hden : 0 < Real.sqrt 2 - 1 := sqrt_two_sub_one_pos
  have h1δ : 0 < 1 - (δ : ℝ) := sub_pos.mpr hδ1
  have h1ε : 0 < 1 - εeff := sub_pos.mpr hε.2
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h2_sub_sqrt2 : 0 < 2 - Real.sqrt 2 := by
    have := Real.sqrt_lt_sqrt zero_le_two (by norm_num : (2 : ℝ) < 4); linarith
  have hT_cast : (T : ℝ) = (2 : ℝ) ^ M - 1 := cast_two_pow_sub_one M
  have hT_ge3 : 3 ≤ (T : ℝ) := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ M := calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ one_le_two hM
    rw [hT_cast]; linarith
  have hsqrtT_ge1 : 1 ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hT1_ge : 2 ≤ Real.sqrt ((T : ℝ) + 1) := by
    rw [← hsqrt4]; exact Real.sqrt_le_sqrt (by linarith)
  have hlb_sqrt :
      ((2 - Real.sqrt 2) / 2) * Real.sqrt (T : ℝ) ≤ Real.sqrt ((T : ℝ) + 1) - Real.sqrt 2 := by
    have h1 : ((2 - Real.sqrt 2) / 2) * Real.sqrt ((T : ℝ) + 1) ≤
        Real.sqrt ((T : ℝ) + 1) - Real.sqrt 2 := by
      have hm := mul_le_mul_of_nonneg_left hT1_ge (by positivity : 0 ≤ Real.sqrt 2 / 2); linarith
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)).trans h1
  refine ⟨by dsimp only [c₁]; positivity, by dsimp only [c₂]; positivity, ?_, ?_⟩
  · rw [strategyRegret_def, capacityOracleBits_def]
    have hub := geomWindowSuccessBits_le_repairedUpperBound δ hε hM1
    dsimp only at hub; rw [← hT_cast] at hub
    have hmul : c₁ * Real.sqrt (T : ℝ) ≤ (Real.sqrt ((T : ℝ) + 1) - Real.sqrt 2) *
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) / (Real.sqrt 2 - 1) * gaussianPenaltyFactor εeff := by
      have h := mul_le_mul_of_nonneg_right hlb_sqrt (by positivity :
        0 ≤ Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * gaussianPenaltyFactor εeff / (Real.sqrt 2 - 1))
      dsimp only [c₁]; rw [← div_div]; ring_nf at h ⊢; linarith
    have hpilot : 0 ≤ (1 - (δ : ℝ)) * (1 - εeff) := mul_nonneg h1δ.le h1ε.le
    linarith
  · rw [strategyRegret_def, capacityOracleBits_def]
    have hlb := geomWindowSuccessBits_ge_lowerBound δ hε hM1
    dsimp only at hlb; rw [← hT_cast] at hlb
    have hrad : Real.sqrt (2 * ((T : ℝ) + 1) * (δ : ℝ) * (1 - (δ : ℝ))) =
        Real.sqrt ((T : ℝ) + 1) * Real.sqrt (2 * (δ : ℝ) * (1 - (δ : ℝ))) := by
      rw [show 2 * ((T : ℝ) + 1) * (δ : ℝ) * (1 - (δ : ℝ)) =
          ((T : ℝ) + 1) * (2 * (δ : ℝ) * (1 - (δ : ℝ))) by ring, Real.sqrt_mul (by linarith)]
    rw [hrad] at hlb
    have hmul : Real.sqrt ((T : ℝ) + 1) * Real.sqrt (2 * (δ : ℝ) * (1 - (δ : ℝ))) /
          (Real.sqrt 2 - 1) * gaussianPenaltyFactor εeff ≤
        2 * Real.sqrt (2 * (δ : ℝ) * (1 - (δ : ℝ))) /
          (Real.sqrt 3 * (Real.sqrt 2 - 1)) * gaussianPenaltyFactor εeff * Real.sqrt (T : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (sqrt_add_one_le_two_div_sqrt_three hT_ge3)
        (by positivity : 0 ≤ Real.sqrt (2 * (δ : ℝ) * (1 - (δ : ℝ))) *
          gaussianPenaltyFactor εeff / (Real.sqrt 2 - 1))
      rw [← div_div]; ring_nf at h ⊢; linarith
    have hpilot : (1 - (δ : ℝ)) * (1 - εeff) ≤ (1 - (δ : ℝ)) * (1 - εeff) * Real.sqrt (T : ℝ) :=
      le_mul_of_one_le_right (mul_nonneg h1δ.le h1ε.le) hsqrtT_ge1
    dsimp only [c₂]; linarith

/-- **Two-sided $\Theta(\sqrt{T})$ regret bounds against the finite-blocklength oracle**: for any
$\delta \in (0, 1)$ and $\epsilon_{\mathrm{eff}} \in (0, 1)$, there exist constants $c_1, c_2 > 0$
and a threshold $M_0 \in \mathbb{N}$ such that for all $M \ge M_0$ with $T = 2^M - 1$,
$$c_1 \sqrt{T} \le \mathcal{N}^o(\epsilon_{\mathrm{eff}}) -
\mathcal{N}(\epsilon_{\mathrm{eff}}, \delta, M, \vec{T}) \le c_2 \sqrt{T}.$$ -/
theorem exists_geomWindowRegret_oracle_two_sided_sqrt_bounds {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {εeff : ℝ}
    (hε : εeff ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      let T : ℕ := 2 ^ M - 1
      c₁ * Real.sqrt (T : ℝ) ≤
        strategyRegret (oracleSuccessBits δ T εeff) (geomWindowSuccessBits δ εeff M) ∧
      strategyRegret (oracleSuccessBits δ T εeff) (geomWindowSuccessBits δ εeff M) ≤
        c₂ * Real.sqrt (T : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_oracleSuccessBits_sub_capacityOracleBits_le hδ0 hδ1 hε.1 hε.2
  have hvar : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := unitInterval_mul_one_sub_pos hδ0 hδ1
  have hpen : 0 < gaussianPenaltyFactor εeff := gaussianPenaltyFactor_pos hε
  have hden : 0 < Real.sqrt 2 - 1 := sqrt_two_sub_one_pos
  have h1δ : 0 < 1 - (δ : ℝ) := sub_pos.mpr hδ1
  have h1ε : 0 < 1 - εeff := sub_pos.mpr hε.2
  set s : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)))
  set P : ℝ := gaussianPenaltyFactor εeff
  set q : ℝ := gaussianQInv εeff
  set E : ℝ := Real.exp (-q ^ 2 / 2) / Real.sqrt (2 * Real.pi)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hvar
  have hE_pos : 0 < E := by dsimp only [E]; positivity
  have hkey : P / (Real.sqrt 2 - 1) - q * (1 - εeff) = Real.sqrt 2 * P + E := by
    have hP_eq : P = q * (1 - εeff) + E := gaussianPenaltyFactor_def εeff
    have hmul : P / (Real.sqrt 2 - 1) = (Real.sqrt 2 + 1) * P := by
      rw [div_eq_mul_one_div, inv_sqrt_two_sub_one, mul_comm]
    linarith
  set α : ℝ := s * (Real.sqrt 2 * P + E)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set K₁ : ℝ := C + Real.sqrt 2 * P * s / (Real.sqrt 2 - 1)
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  set c₁ : ℝ := α / 2
  set c₂ : ℝ := (1 - (δ : ℝ)) * (1 - εeff) + C +
    (2 * Real.sqrt 2 / (Real.sqrt 3 * (Real.sqrt 2 - 1)) * P + |q| * (1 - εeff)) * s
  refine ⟨c₁, by dsimp only [c₁]; positivity, c₂, by dsimp only [c₂]; positivity,
    max 2 ⌈(2 * K₁ / α) ^ 2⌉₊, fun M hM ↦ ?_⟩
  intro T
  have hM2 : 2 ≤ M := (le_max_left _ _).trans hM
  have hM1 : 1 ≤ M := by omega
  have hM_ceil : ⌈(2 * K₁ / α) ^ 2⌉₊ ≤ M := (le_max_right _ _).trans hM
  have hT_cast : (T : ℝ) = (2 : ℝ) ^ M - 1 := cast_two_pow_sub_one M
  have hT_ge3 : 3 ≤ (T : ℝ) := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ M := calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ one_le_two hM2
    rw [hT_cast]; linarith
  have hT_pos : 1 ≤ T := by
    have : 2 ≤ 2 ^ M := calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM1
    omega
  have hor := abs_le.mp (hC T hT_pos)
  rw [mul_assoc (T : ℝ), Real.sqrt_mul (by linarith)] at hor
  have hsqrtT_ge1 : 1 ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hcap : capacityOracleBits δ T εeff = (T : ℝ) * (1 - (δ : ℝ)) * (1 - εeff) :=
    capacityOracleBits_def δ T εeff
  constructor
  · rw [strategyRegret_def]
    have hub := geomWindowSuccessBits_le_repairedUpperBound δ hε hM1
    dsimp only at hub; rw [← hT_cast] at hub
    have hT_ge_M : (M : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_two_pow_self (n := M))
    have hK_le : K₁ ≤ c₁ * Real.sqrt (T : ℝ) := by
      have hsq_le : (2 * K₁ / α) ^ 2 ≤ (T : ℝ) :=
        (Nat.le_ceil _).trans ((Nat.cast_le.mpr hM_ceil).trans hT_ge_M)
      have hdiv_le : 2 * K₁ / α ≤ Real.sqrt (T : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * K₁ / α)]; exact Real.sqrt_le_sqrt hsq_le
      have hmul := (div_le_iff₀ hα_pos).mp hdiv_le
      dsimp only [c₁]; linarith
    have hpen_step : (Real.sqrt (T : ℝ) - Real.sqrt 2) * s / (Real.sqrt 2 - 1) * P ≤
        (Real.sqrt ((T : ℝ) + 1) - Real.sqrt 2) * s / (Real.sqrt 2 - 1) * P := by gcongr; linarith
    have hpilot : 0 ≤ (1 - (δ : ℝ)) * (1 - εeff) := mul_nonneg h1δ.le h1ε.le
    have hsplit : (Real.sqrt (T : ℝ) - Real.sqrt 2) * s / (Real.sqrt 2 - 1) * P -
          Real.sqrt (T : ℝ) * s * q * (1 - εeff) =
        α * Real.sqrt (T : ℝ) - Real.sqrt 2 * P * s / (Real.sqrt 2 - 1) := by
      dsimp only [α]; linear_combination (s * Real.sqrt (T : ℝ)) * hkey
    dsimp only [K₁, c₁] at hK_le ⊢
    linarith [hor.1, hub, hpen_step, hpilot, hcap, hsplit]
  · rw [strategyRegret_def]
    have hlb := geomWindowSuccessBits_ge_lowerBound δ hε hM1
    dsimp only at hlb; rw [← hT_cast] at hlb
    rw [mul_assoc (2 * ((T : ℝ) + 1)), Real.sqrt_mul (by linarith),
      Real.sqrt_mul zero_le_two] at hlb
    have hterm1 : Real.sqrt 2 * Real.sqrt ((T : ℝ) + 1) * s / (Real.sqrt 2 - 1) * P ≤
        2 * Real.sqrt 2 / (Real.sqrt 3 * (Real.sqrt 2 - 1)) * P * s * Real.sqrt (T : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (sqrt_add_one_le_two_div_sqrt_three hT_ge3)
        (by positivity : 0 ≤ Real.sqrt 2 * s * P / (Real.sqrt 2 - 1))
      rw [← div_div]; ring_nf at h ⊢; linarith
    have hterm2 : -(Real.sqrt (T : ℝ) * s * q * (1 - εeff)) ≤
        |q| * (1 - εeff) * s * Real.sqrt (T : ℝ) := by
      have := mul_le_mul_of_nonneg_right (neg_le_abs q)
        (by positivity : 0 ≤ (1 - εeff) * s * Real.sqrt (T : ℝ))
      linarith
    have hconst : (1 - (δ : ℝ)) * (1 - εeff) + C ≤
        ((1 - (δ : ℝ)) * (1 - εeff) + C) * Real.sqrt (T : ℝ) :=
      le_mul_of_one_le_right (by positivity) hsqrtT_ge1
    dsimp only [c₂]
    linarith [hor.2, hlb, hterm1, hterm2, hconst, hcap]

/-! ### 6. Asymptotic Regret Comparisons and Single-Query Trade-Off Lower Bound -/

/-- **Asymptotic regret dominance of Geometric Windowing over Estimate-then-Transmit**:
$\lim_{T \to \infty} \frac{\sqrt{T}}{T^{2/3}} = 0$. -/
theorem tendsto_sqrt_div_rpow_two_thirds_atTop :
    Filter.Tendsto (fun T : ℝ ↦ Real.sqrt T / T ^ (2 / 3 : ℝ)) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun T : ℝ ↦ T ^ (-(1 / 6 : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hT]
  congr 1; norm_num

/-- **Single-query estimation-versus-transmission trade-off lower bound**: for any horizon $T > 0$
and any estimation phase length $n \in (0, T / 2]$,
$\frac{1}{\sqrt{2}} \sqrt{T} \le \frac{T - n}{\sqrt{n}}$. -/
theorem single_query_regret_tradeoff_lower_bound {T n : ℝ} (hT : 0 < T)
    (hn : n ∈ Set.Ioc 0 (T / 2)) :
    (1 / Real.sqrt 2) * Real.sqrt T ≤ (T - n) / Real.sqrt n := by
  have hdiv : (T / 2) / Real.sqrt (T / 2) ≤ (T - n) / Real.sqrt n :=
    div_le_div₀ (by linarith [hn.2]) (by linarith [hn.2])
      (Real.sqrt_pos.mpr hn.1) (Real.sqrt_le_sqrt hn.2)
  refine hdiv.trans' ?_
  rw [div_sqrt, Real.sqrt_div hT.le, one_div_mul_eq_div]

/-! ### 7. Weighted Block-Error Interpretation at Rate One -/

/-- **Weighted block-error interpretation at rate $1$**: for a multi-block strategy with $M$ blocks
of lengths $T_i$ summing to $T > 0$ where each block transmits at rate $\rho_i = 1$ with block
error probability $\epsilon_{\mathrm{block}, i} = 1 - (1 - \delta)^{T_i}$ and blocklength-weighted
average $\epsilon_{\mathrm{block}} = \frac{1}{T} \sum_i \epsilon_{\mathrm{block}, i} T_i$, the
expected number of successfully decoded bits satisfies
$\sum_i T_i (1 - \epsilon_{\mathrm{block}, i}) = \sum_i T_i (1 - \delta)^{T_i} =
T (1 - \epsilon_{\mathrm{block}})$. -/
theorem rate_one_weighted_block_error_throughput (δ : unitInterval) (M : ℕ) (Tvec : Fin M → ℕ)
    (hT : 0 < ∑ i : Fin M, Tvec i) :
    let T : ℝ := ∑ i : Fin M, (Tvec i : ℝ)
    let εi : Fin M → ℝ := fun i ↦ 1 - (1 - (δ : ℝ)) ^ Tvec i
    let εblock : ℝ := (∑ i : Fin M, εi i * (Tvec i : ℝ)) / T
    (∑ i : Fin M, (Tvec i : ℝ) * (1 - εi i)) =
        ∑ i : Fin M, (Tvec i : ℝ) * (1 - (δ : ℝ)) ^ Tvec i ∧
      (∑ i : Fin M, (Tvec i : ℝ) * (1 - εi i)) = T * (1 - εblock) := by
  intro T εi εblock
  have hT_pos : (0 : ℝ) < T := by
    dsimp only [T]
    rw [← Nat.cast_sum]
    exact Nat.cast_pos.mpr hT
  have hT_ne : T ≠ 0 := hT_pos.ne'
  refine ⟨?_, ?_⟩
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [εi]
    ring
  · have hmul : T * εblock = ∑ i : Fin M, εi i * (Tvec i : ℝ) :=
      mul_div_cancel₀ _ hT_ne
    calc
      ∑ i : Fin M, (Tvec i : ℝ) * (1 - εi i) =
          ∑ i : Fin M, ((Tvec i : ℝ) - εi i * (Tvec i : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ = T - ∑ i : Fin M, εi i * (Tvec i : ℝ) := by
        rw [Finset.sum_sub_distrib]
      _ = T * (1 - εblock) := by
        rw [mul_sub, mul_one, hmul]

end Papers.arxiv_2507_08599

end
