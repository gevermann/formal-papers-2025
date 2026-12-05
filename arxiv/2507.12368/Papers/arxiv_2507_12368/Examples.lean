module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sergey Foss, Dmitriy Kim, and Andrey Turlikov, "Efficient Remote Monitoring through Noisy Random
Access with Retransmissions", arXiv:2507.12368 (v1), https://arxiv.org/abs/2507.12368v1. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2507_12368.OptimalRetransmission

/-!
# Numerical Examples, Intended-Domain Witnesses, and Discrepancy Counterexamples (Section 6)

This module formalizes Section 6 (`\label{sec7}`, lines 513–628) of Foss, Kim, and Turlikov
(`arXiv:2507.12368v1`), provides concrete intended-domain non-vacuity witnesses for all main
theorems on genuine probability spaces, and proves compiling Lean counterexamples on genuine
carriers for all five compiled-source discrepancies documented in `README.md`
(`## Formalization Notes`).

## Main results

* `Papers.arxiv_2507_12368.theorem1_intended_domain_witness`,
  `Papers.arxiv_2507_12368.remark3_intended_domain_witness`,
  `Papers.arxiv_2507_12368.theorem2_poisson_intended_domain_witness`, and
  `Papers.arxiv_2507_12368.section5_newton_intended_domain_witness`: joint
  intended-domain non-vacuity witnesses on non-degenerate parameter tuples ($N = 2, K = 7,
  q = 1/99, \varepsilon = 2/5, \lambda = 1/50$).
* `Papers.arxiv_2507_12368.example1_param_relation`,
  `Papers.arxiv_2507_12368.example1_finite_values`,
  `Papers.arxiv_2507_12368.example1_optimal_k6_values`, and
  `Papers.arxiv_2507_12368.example1_infinite_values`: **Example 1**
  (`\label{ex_1}`, lines 522–549), verifying the parameter relation $N q/(1+q) = 0.02$, the
  non-delivery probabilities $1 - V(0) = 0.406$, $1 - V(6) \in (0.0298, 0.0299)$,
  $1 - V(7) \in (0.0301, 0.0302)$, $1 - V_\infty(0) \in (0.41187, 0.41189)$,
  $1 - V_\infty(6) \in (0.0521, 0.0522)$, and $1 - V_\infty(7) \in (0.05352, 0.05363)$, and the
  order-of-magnitude reduction from $K = 0$ to $K = 7$.
* `Papers.arxiv_2507_12368.example2_close_values`: **Example 2**
  (`\label{ex_2}`, lines 553–562), verifying that for $N = 10$ and $N q/(1+q) = 0.02$ the
  finite-user and infinite-user non-delivery probabilities agree within $2 \times 10^{-3}$.
* `Papers.arxiv_2507_12368.example3_finite_values` and
  `Papers.arxiv_2507_12368.example3_infinite_values`: **Example 3**
  (`\label{ex_3}`, lines 567–594), verifying the parameter relation $N q/(1+q) = 0.005$, the
  non-delivery probabilities $1 - V(0) = 0.30175$, $1 - V(7) \in (0.0052, 0.0054)$,
  $1 - V_\infty(0) \in (0.30348, 0.30350)$, and $1 - V_\infty(7) \in (0.00987, 0.00990)$, and the
  two-order-of-magnitude reduction from $K = 0$ to $K = 8$.
* `Papers.arxiv_2507_12368.example4_nonPreemptive_strictly_better`,
  `Papers.arxiv_2507_12368.example5_nonPreemptive_strictly_better`, and
  `Papers.arxiv_2507_12368.example4_and_example5_plotted_values`: **Examples 4
  and 5** (`\label{ex_4}`, lines 598–627), proving $1 - \widetilde{V} < 1 - V$ for all $K \ge 2$
  and verifying the plotted values in Figures 5 and 6.
* `Papers.arxiv_2507_12368.erratum1_incl_index_mismatch`,
  `Papers.arxiv_2507_12368.erratum2_thu_boundary_counterexample`,
  `Papers.arxiv_2507_12368.erratum3_example1_and_example3_inverted_ratios`,
  `Papers.arxiv_2507_12368.erratum4_example4_and_example5_discrepancies`, and
  `Papers.arxiv_2507_12368.erratum5_appendix2_joint_prob_counterexample`:
  compiling disproofs on genuine carriers for every compiled-source discrepancy.

## Source correspondence

* Section 6 (`\label{sec7}`, lines 513–628): Examples 1–5 (`\label{ex_1}`–`\label{ex_4}`).
* Section 6 & Appendices 1–2 (lines 540, 586, 611, 615–620, 777–780, 794, 848): source
  discrepancy counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_12368

open MeasureTheory ProbabilityTheory Filter Finset TauCeti.Probability
open scoped ENNReal NNReal Topology BigOperators

section HelperBounds

private theorem exp_neg_one_fiftieth_bounds :
    (980197 / 1000000 : ℝ) ≤ Real.exp (-(1 / 50 : ℝ)) ∧
      Real.exp (-(1 / 50 : ℝ)) ≤ (980203 / 1000000 : ℝ) := by
  have hx : |(-(1 / 50 : ℝ))| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx (n := 3) (by omega)
  have hsum :
      (∑ m ∈ Finset.range 3, (-(1 / 50 : ℝ)) ^ m / (m.factorial : ℝ)) = 4901 / 5000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  rw [hsum] at hb
  have herr :
      |-(1 / 50 : ℝ)| ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) ≤
        3 / 1000000 := by
    norm_num
  have habs := abs_sub_le_iff.mp (hb.trans herr)
  constructor <;> linarith

private theorem exp_neg_one_fiftieth_tight_bounds :
    (490099 / 500000 : ℝ) ≤ Real.exp (-(1 / 50 : ℝ)) ∧
      Real.exp (-(1 / 50 : ℝ)) ≤ (980199 / 1000000 : ℝ) := by
  have hx : |(-(1 / 50 : ℝ))| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx (n := 4) (by omega)
  have hsum :
      (∑ m ∈ Finset.range 4, (-(1 / 50 : ℝ)) ^ m / (m.factorial : ℝ)) = 735149 / 750000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  rw [hsum] at hb
  have herr :
      |-(1 / 50 : ℝ)| ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) ≤
        1 / 100000000 := by
    norm_num
  have habs := abs_sub_le_iff.mp (hb.trans herr)
  constructor <;> linarith

private theorem exp_neg_one_two_hundredth_bounds :
    (995012 / 1000000 : ℝ) ≤ Real.exp (-(1 / 200 : ℝ)) ∧
      Real.exp (-(1 / 200 : ℝ)) ≤ (995013 / 1000000 : ℝ) := by
  have hx : |(-(1 / 200 : ℝ))| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx (n := 3) (by omega)
  have hsum :
      (∑ m ∈ Finset.range 3, (-(1 / 200 : ℝ)) ^ m / (m.factorial : ℝ)) = 79601 / 80000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  rw [hsum] at hb
  have herr :
      |-(1 / 200 : ℝ)| ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) ≤
        1 / 10000000 := by
    norm_num
  have habs := abs_sub_le_iff.mp (hb.trans herr)
  constructor <;> linarith

private theorem theorem2IndividualFormula_bounds (K : ℕ) {lam ε E_lo E_hi : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hE_lo_pos : 0 < E_lo) (hE_hi_lt1 : E_hi < 1)
    (hE_lo : E_lo ≤ Real.exp (-lam)) (hE_hi : Real.exp (-lam) ≤ E_hi) :
    ((1 - ε) / (1 - ε * E_lo)) * E_lo ^ (K + 1) *
        ((1 - E_hi) * (K + 1 : ℝ) +
          ((1 - ε) / (1 - ε * E_lo)) * E_lo * (1 - (ε * E_hi) ^ (K + 1))) ≤
      theorem2IndividualFormula K lam ε ∧
    theorem2IndividualFormula K lam ε ≤
      ((1 - ε) / (1 - ε * E_hi)) * E_hi ^ (K + 1) *
        ((1 - E_lo) * (K + 1 : ℝ) +
          ((1 - ε) / (1 - ε * E_hi)) * E_hi * (1 - (ε * E_lo) ^ (K + 1))) := by
  set E : ℝ := Real.exp (-lam)
  have hE_pos : 0 < E := Real.exp_pos (-lam)
  have hE_lt1 : E < 1 := hE_hi.trans_lt hE_hi_lt1
  have hE_lo_lt1 : E_lo < 1 := hE_lo.trans_lt hE_lt1
  have hE_hi_pos : 0 < E_hi := hE_pos.trans_le hE_hi
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mεE_lo_pos : 0 < 1 - ε * E_lo := by
    have : ε * E_lo ≤ 1 * E_lo := mul_le_mul_of_nonneg_right hε₁.le hE_lo_pos.le
    linarith
  have h1mεE_pos : 0 < 1 - ε * E := by
    have : ε * E ≤ 1 * E := mul_le_mul_of_nonneg_right hε₁.le hE_pos.le
    linarith
  have h1mεE_hi_pos : 0 < 1 - ε * E_hi := by
    have : ε * E_hi ≤ 1 * E_hi := mul_le_mul_of_nonneg_right hε₁.le hE_hi_pos.le
    linarith
  have hc_lo_le : (1 - ε) / (1 - ε * E_lo) ≤ (1 - ε) / (1 - ε * E) := by
    refine div_le_div_of_nonneg_left h1mε_pos.le h1mεE_pos ?_
    have : ε * E_lo ≤ ε * E := mul_le_mul_of_nonneg_left hE_lo hε₀
    linarith
  have hc_le_hi : (1 - ε) / (1 - ε * E) ≤ (1 - ε) / (1 - ε * E_hi) := by
    refine div_le_div_of_nonneg_left h1mε_pos.le h1mεE_hi_pos ?_
    have : ε * E ≤ ε * E_hi := mul_le_mul_of_nonneg_left hE_hi hε₀
    linarith
  have hc_lo_nonneg : 0 ≤ (1 - ε) / (1 - ε * E_lo) := div_nonneg h1mε_pos.le h1mεE_lo_pos.le
  have hc_nonneg : 0 ≤ (1 - ε) / (1 - ε * E) := div_nonneg h1mε_pos.le h1mεE_pos.le
  have hc_hi_nonneg : 0 ≤ (1 - ε) / (1 - ε * E_hi) := div_nonneg h1mε_pos.le h1mεE_hi_pos.le
  have hpow_lo : E_lo ^ (K + 1) ≤ E ^ (K + 1) := pow_le_pow_left₀ hE_lo_pos.le hE_lo (K + 1)
  have hpow_hi : E ^ (K + 1) ≤ E_hi ^ (K + 1) := pow_le_pow_left₀ hE_pos.le hE_hi (K + 1)
  have hεE_hi_lt1 : ε * E_hi < 1 := by
    calc
      ε * E_hi ≤ 1 * E_hi := mul_le_mul_of_nonneg_right hε₁.le hE_hi_pos.le
      _ < 1 := by linarith
  have hεE_lo_nonneg : 0 ≤ ε * E_lo := mul_nonneg hε₀ hE_lo_pos.le
  have hεE_nonneg : 0 ≤ ε * E := mul_nonneg hε₀ hE_pos.le
  have hεE_hi_nonneg : 0 ≤ ε * E_hi := mul_nonneg hε₀ hE_hi_pos.le
  have hεpow_lo : (ε * E_lo) ^ (K + 1) ≤ (ε * E) ^ (K + 1) :=
    pow_le_pow_left₀ hεE_lo_nonneg (mul_le_mul_of_nonneg_left hE_lo hε₀) (K + 1)
  have hεpow_hi : (ε * E) ^ (K + 1) ≤ (ε * E_hi) ^ (K + 1) :=
    pow_le_pow_left₀ hεE_nonneg (mul_le_mul_of_nonneg_left hE_hi hε₀) (K + 1)
  have h1mεpow_hi_nonneg : 0 ≤ 1 - (ε * E_hi) ^ (K + 1) :=
    sub_nonneg.mpr (pow_le_one₀ hεE_hi_nonneg hεE_hi_lt1.le)
  have h1mεpow_nonneg : 0 ≤ 1 - (ε * E) ^ (K + 1) := by linarith
  have h1mεpow_lo_nonneg : 0 ≤ 1 - (ε * E_lo) ^ (K + 1) := by linarith
  have hK1_nonneg : (0 : ℝ) ≤ (K + 1 : ℝ) := by positivity
  have hexp_eq : Real.exp (-(K + 1 : ℝ) * lam) = E ^ (K + 1) := by
    dsimp only [E]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [theorem2IndividualFormula_def]
  change ((1 - ε) / (1 - ε * E_lo)) * E_lo ^ (K + 1) *
        ((1 - E_hi) * (K + 1 : ℝ) +
          ((1 - ε) / (1 - ε * E_lo)) * E_lo * (1 - (ε * E_hi) ^ (K + 1))) ≤
      ((1 - ε) / (1 - ε * E)) * Real.exp (-(K + 1 : ℝ) * lam) *
        ((1 - E) * (K + 1 : ℝ) +
          ((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K + 1))) ∧
    ((1 - ε) / (1 - ε * E)) * Real.exp (-(K + 1 : ℝ) * lam) *
        ((1 - E) * (K + 1 : ℝ) +
          ((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K + 1))) ≤
      ((1 - ε) / (1 - ε * E_hi)) * E_hi ^ (K + 1) *
        ((1 - E_lo) * (K + 1 : ℝ) +
          ((1 - ε) / (1 - ε * E_hi)) * E_hi * (1 - (ε * E_lo) ^ (K + 1)))
  rw [hexp_eq]
  refine ⟨?_, ?_⟩
  · refine mul_le_mul (mul_le_mul hc_lo_le hpow_lo (pow_nonneg hE_lo_pos.le _) hc_nonneg)
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hK1_nonneg) ?_) ?_
      (mul_nonneg hc_nonneg (pow_nonneg hE_pos.le _))
    · refine mul_le_mul (mul_le_mul hc_lo_le hE_lo hE_lo_pos.le hc_nonneg)
        (by linarith) h1mεpow_hi_nonneg (mul_nonneg hc_nonneg hE_pos.le)
    · exact add_nonneg (mul_nonneg (by linarith) hK1_nonneg)
        (mul_nonneg (mul_nonneg hc_lo_nonneg hE_lo_pos.le) h1mεpow_hi_nonneg)
  · refine mul_le_mul (mul_le_mul hc_le_hi hpow_hi (pow_nonneg hE_pos.le _) hc_hi_nonneg)
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hK1_nonneg) ?_) ?_
      (mul_nonneg hc_hi_nonneg (pow_nonneg hE_hi_pos.le _))
    · refine mul_le_mul (mul_le_mul hc_le_hi hE_hi hE_pos.le hc_hi_nonneg)
        (by linarith) h1mεpow_nonneg (mul_nonneg hc_hi_nonneg hE_hi_pos.le)
    · exact add_nonneg (mul_nonneg (by linarith) hK1_nonneg)
        (mul_nonneg (mul_nonneg hc_nonneg hE_pos.le) h1mεpow_nonneg)

end HelperBounds

section IntendedDomainWitnesses

/-- Joint intended-domain non-vacuity witness for **Theorem 1**: on the genuine
two-user network `FiniteNetworkSample 2` with $K = 7, q = \frac{1}{99} \in (0, 1),
\varepsilon = \frac{2}{5} \in [0, 1)$, both the individual delivery probability $V$ and the system
delivery probability $W$ lie strictly in $(0, 1)$ and equal their closed-form formulas. -/
theorem theorem1_intended_domain_witness :
    0 < individualDeliveryProb 2 7 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    individualDeliveryProb 2 7 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) < 1 ∧
    0 < systemDeliveryProb 2 7 (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    systemDeliveryProb 2 7 (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) < 1 := by
  rw [theorem1_individual, theorem1_system, theorem1IndividualFormula_def]
  · norm_num
  · omega

/-- Joint intended-domain non-vacuity witness for **Remark 3** and the strict
comparison theorem (`individualDeliveryProb_lt_nonPreemptive`): on `FiniteNetworkSample 2` with
$K = 7, q = \frac{1}{99}, \varepsilon = \frac{2}{5}$, the non-preemptive delivery probabilities
strictly exceed the preemptive ones ($V < \widetilde{V}$ and $W < \widetilde{W}$) and lie in
$(0, 1)$. -/
theorem remark3_intended_domain_witness :
    individualDeliveryProb 2 7 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) <
      nonPreemptiveIndividualProb 2 7 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    nonPreemptiveIndividualProb 2 7 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) < 1 ∧
    systemDeliveryProb 2 7 (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) <
      nonPreemptiveSystemProb 2 7 (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    nonPreemptiveSystemProb 2 7 (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) < 1 := by
  refine ⟨individualDeliveryProb_lt_nonPreemptive 2 7 (by omega) (by omega) (1 / 99) (by norm_num)
    (by norm_num) (2 / 5) (by norm_num) (by norm_num), ?_,
    systemDeliveryProb_lt_nonPreemptive 2 7 (by omega) (by omega) (1 / 99) (by norm_num)
      (by norm_num) (2 / 5) (by norm_num) (by norm_num), ?_⟩
  · rw [remark3_individual, remark3IndividualFormula_def]
    norm_num
  · rw [remark3_system, remark3IndividualFormula_def]
    · norm_num
    · omega

/-- Joint intended-domain non-vacuity witness for **Theorem 2**: on the direct
infinite-user Poisson arrival model `InfiniteNetworkSample` with $K = 7, r = \frac{1}{50},
\varepsilon = \frac{2}{5}$, both $V_\infty$ and $W_\infty$ lie strictly in $(0, 1)$. -/
theorem theorem2_poisson_intended_domain_witness :
    let r : ℝ≥0 := NNReal.mk (1 / 50) (by norm_num)
    0 < poissonIndividualDeliveryProb 7 r (2 / 5) (by norm_num) (by norm_num) ∧
    poissonIndividualDeliveryProb 7 r (2 / 5) (by norm_num) (by norm_num) < 1 ∧
    0 < poissonSystemDeliveryProb 7 r (2 / 5) (by norm_num) (by norm_num) ∧
    poissonSystemDeliveryProb 7 r (2 / 5) (by norm_num) (by norm_num) < 1 := by
  intro r
  rw [theorem2_poisson_individual, theorem2_poisson_system, theorem2SystemFormula_def]
  obtain ⟨hlo, hhi⟩ := exp_neg_one_fiftieth_bounds
  obtain ⟨hv_lo, hv_hi⟩ := theorem2IndividualFormula_bounds 7 (lam := (1 / 50 : ℝ)) (ε := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  have hr : (r : ℝ) = 1 / 50 := rfl
  rw [hr]
  have hv_pos : 0 < theorem2IndividualFormula 7 (1 / 50) (2 / 5) := by linarith
  have hv_lt1 : theorem2IndividualFormula 7 (1 / 50) (2 / 5) < 1 := by linarith
  refine ⟨hv_pos, hv_lt1, ?_, ?_⟩
  · exact mul_pos (by norm_num) hv_pos
  · nlinarith

/-- Joint intended-domain non-vacuity witness for **Section 5**: for $\lambda = \frac{1}{50} > 0$
and $\varepsilon = \frac{2}{5} \in (0, 1)$, there exists a unique positive root $x^* > 0$ of
$F(x) = 0$, and the Newton-Raphson sequence starting at $x_0 = 1/\lambda = 50$ converges to
$x^*$. -/
theorem section5_newton_intended_domain_witness :
    ∃ xStar : ℝ, 0 < xStar ∧ optimalAuxF (1 / 50) (2 / 5) xStar = 0 ∧
      Tendsto (newtonSeq (1 / 50) (2 / 5) 50) atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_pos, hx_eq⟩, _⟩ :=
    existsUnique_optimalAuxF_root (lam := 1 / 50) (ε := 2 / 5)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨xStar, hx_pos, hx_eq,
    tendsto_newtonSeq (by norm_num) (by norm_num) (by norm_num) hx_eq 50⟩

end IntendedDomainWitnesses

section Section6Examples

/-- **Example 1** (`\label{ex_1}`, lines 522–529): for $N = 2$ and $\lambda = 0.02 = \frac{1}{50}$,
setting $q = \frac{\lambda}{N - \lambda} = \frac{1}{99}$ satisfies $N \frac{q}{1+q} = \lambda$. -/
theorem example1_param_relation :
    (2 : ℝ) * ((1 / 99) / (1 + 1 / 99)) = 1 / 50 := by norm_num

/-- **Example 1** (`\label{ex_1}`, lines 540–548, finite-user values): for $\varepsilon = 0.4,
N = 2, q = \frac{1}{99}$, $1 - V(0) = 0.406 = \frac{203}{500}$,
$1 - V(7) \in (0.0301, 0.0302)$, and $(1 - V(0)) / (1 - V(7)) > 13.4$. -/
theorem example1_finite_values :
    1 - individualDeliveryProb 2 0 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) = 203 / 500 ∧
    (301 / 10000 : ℝ) <
      1 - individualDeliveryProb 2 7 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    1 - individualDeliveryProb 2 7 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) < (302 / 10000 : ℝ) ∧
    (134 / 10 : ℝ) <
      (1 - individualDeliveryProb 2 0 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num)) /
      (1 - individualDeliveryProb 2 7 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num)) := by
  rw [theorem1_individual, theorem1_individual,
    theorem1IndividualFormula_def, theorem1IndividualFormula_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Example 1** (`\label{ex_1}`, lines 544–547, minimizer $K = 6$): for $\varepsilon = 0.4,
N = 2, q = \frac{1}{99}, \lambda = 0.02 = \frac{1}{50}$, the rounded values $0.0298$ and $0.0521$
reported on lines 544 and 547 correspond to the minimizer $K = 6$, where
$1 - V(6) \in (0.0298, 0.0299)$ is strictly smaller than $1 - V(7)$ and
$1 - V_\infty(6) \in (0.0521, 0.0522)$ is strictly smaller than $1 - V_\infty(7)$. -/
theorem example1_optimal_k6_values :
    (298 / 10000 : ℝ) <
      1 - individualDeliveryProb 2 6 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    1 - individualDeliveryProb 2 6 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) < (299 / 10000 : ℝ) ∧
    1 - individualDeliveryProb 2 6 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) <
      1 - individualDeliveryProb 2 7 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    (521 / 10000 : ℝ) < 1 - theorem2IndividualFormula 6 (1 / 50) (2 / 5) ∧
    1 - theorem2IndividualFormula 6 (1 / 50) (2 / 5) < (522 / 10000 : ℝ) ∧
    1 - theorem2IndividualFormula 6 (1 / 50) (2 / 5) <
      1 - theorem2IndividualFormula 7 (1 / 50) (2 / 5) := by
  rw [theorem1_individual, theorem1_individual,
    theorem1IndividualFormula_def, theorem1IndividualFormula_def]
  obtain ⟨hlo, hhi⟩ := exp_neg_one_fiftieth_tight_bounds
  obtain ⟨h6_lo, h6_hi⟩ := theorem2IndividualFormula_bounds 6 (lam := (1 / 50 : ℝ)) (ε := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  obtain ⟨h7_lo, h7_hi⟩ := theorem2IndividualFormula_bounds 7 (lam := (1 / 50 : ℝ)) (ε := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith, by linarith⟩

/-- **Example 1** (`\label{ex_1}`, lines 540–548, infinite-user values): for $\varepsilon = 0.4$
and $\lambda = 0.02 = \frac{1}{50}$, $1 - V_\infty(0) \in (0.41187, 0.41189)$ (matching $0.4119$),
$1 - V_\infty(7) \in (0.05352, 0.05363)$, and $(1 - V_\infty(0)) / (1 - V_\infty(7)) > 7.6$. -/
theorem example1_infinite_values :
    (41187 / 100000 : ℝ) < 1 - theorem2IndividualFormula 0 (1 / 50) (2 / 5) ∧
    1 - theorem2IndividualFormula 0 (1 / 50) (2 / 5) < (41189 / 100000 : ℝ) ∧
    (5352 / 100000 : ℝ) < 1 - theorem2IndividualFormula 7 (1 / 50) (2 / 5) ∧
    1 - theorem2IndividualFormula 7 (1 / 50) (2 / 5) < (5363 / 100000 : ℝ) ∧
    (76 / 10 : ℝ) <
      (1 - theorem2IndividualFormula 0 (1 / 50) (2 / 5)) /
        (1 - theorem2IndividualFormula 7 (1 / 50) (2 / 5)) := by
  obtain ⟨hlo, hhi⟩ := exp_neg_one_fiftieth_bounds
  obtain ⟨h0_lo, h0_hi⟩ := theorem2IndividualFormula_bounds 0 (lam := (1 / 50 : ℝ)) (ε := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  obtain ⟨h7_lo, h7_hi⟩ := theorem2IndividualFormula_bounds 7 (lam := (1 / 50 : ℝ)) (ε := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  have h0_1 : (41187 / 100000 : ℝ) < 1 - theorem2IndividualFormula 0 (1 / 50) (2 / 5) := by
    linarith
  have h0_2 : 1 - theorem2IndividualFormula 0 (1 / 50) (2 / 5) < (41189 / 100000 : ℝ) := by
    linarith
  have h7_1 : (5352 / 100000 : ℝ) < 1 - theorem2IndividualFormula 7 (1 / 50) (2 / 5) := by
    linarith
  have h7_2 : 1 - theorem2IndividualFormula 7 (1 / 50) (2 / 5) < (5363 / 100000 : ℝ) := by
    linarith
  refine ⟨h0_1, h0_2, h7_1, h7_2, ?_⟩
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **Example 2** (`\label{ex_2}`, lines 553–562): for $N = 10$ and $q = \frac{1}{499}$ (so
$N \frac{q}{1+q} = 0.02 = \frac{1}{50}$) and $\varepsilon = 0.4$, the finite-user and infinite-user
non-delivery probabilities at $K = 0$ differ by less than $2 \times 10^{-3}$. -/
theorem example2_close_values :
    (10 : ℝ) * ((1 / 499) / (1 + 1 / 499)) = 1 / 50 ∧
    |(1 - individualDeliveryProb 10 0 (by omega) (1 / 499) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num)) -
      (1 - theorem2IndividualFormula 0 (1 / 50) (2 / 5))| < (2 / 1000 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  rw [theorem1_individual, theorem1IndividualFormula_def]
  obtain ⟨hlo, hhi⟩ := exp_neg_one_fiftieth_bounds
  obtain ⟨h0_lo, h0_hi⟩ := theorem2IndividualFormula_bounds 0 (lam := (1 / 50 : ℝ)) (ε := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  rw [abs_lt]
  constructor <;> linarith

/-- **Example 3** (`\label{ex_3}`, lines 567–594): for $\varepsilon = 0.3, N = 2, \lambda = 0.005
= \frac{1}{200}, q = \frac{1}{399}$ (satisfying $N \frac{q}{1+q} = \lambda$), $1 - V(0) = 0.30175$,
$1 - V(7) \in (0.00529, 0.00530)$ (matching $0.0053$), and $(1 - V(0)) / (1 - V(8)) > 56$. -/
theorem example3_finite_values :
    (2 : ℝ) * ((1 / 399) / (1 + 1 / 399)) = 1 / 200 ∧
    1 - individualDeliveryProb 2 0 (by omega) (1 / 399) (by norm_num) (by norm_num)
        (3 / 10) (by norm_num) (by norm_num) = 1207 / 4000 ∧
    (529 / 100000 : ℝ) <
      1 - individualDeliveryProb 2 7 (by omega) (1 / 399) (by norm_num) (by norm_num)
        (3 / 10) (by norm_num) (by norm_num) ∧
    1 - individualDeliveryProb 2 7 (by omega) (1 / 399) (by norm_num) (by norm_num)
        (3 / 10) (by norm_num) (by norm_num) < (530 / 100000 : ℝ) ∧
    (56 : ℝ) <
      (1 - individualDeliveryProb 2 0 (by omega) (1 / 399) (by norm_num) (by norm_num)
        (3 / 10) (by norm_num) (by norm_num)) /
      (1 - individualDeliveryProb 2 8 (by omega) (1 / 399) (by norm_num) (by norm_num)
        (3 / 10) (by norm_num) (by norm_num)) := by
  rw [theorem1_individual, theorem1_individual, theorem1_individual,
    theorem1IndividualFormula_def, theorem1IndividualFormula_def, theorem1IndividualFormula_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Example 3** (`\label{ex_3}`, lines 567–594, infinite-user values): for $\varepsilon = 0.3$
and $\lambda = 0.005 = \frac{1}{200}$, $1 - V_\infty(0) \in (0.30348, 0.30350)$ (matching $0.3035$),
$1 - V_\infty(7) \in (0.00987, 0.00990)$ (matching $0.0098$), and
$(1 - V_\infty(0)) / (1 - V_\infty(8)) > 30$. -/
theorem example3_infinite_values :
    (30348 / 100000 : ℝ) < 1 - theorem2IndividualFormula 0 (1 / 200) (3 / 10) ∧
    1 - theorem2IndividualFormula 0 (1 / 200) (3 / 10) < (30350 / 100000 : ℝ) ∧
    (987 / 100000 : ℝ) < 1 - theorem2IndividualFormula 7 (1 / 200) (3 / 10) ∧
    1 - theorem2IndividualFormula 7 (1 / 200) (3 / 10) < (990 / 100000 : ℝ) ∧
    (30 : ℝ) <
      (1 - theorem2IndividualFormula 0 (1 / 200) (3 / 10)) /
        (1 - theorem2IndividualFormula 8 (1 / 200) (3 / 10)) := by
  obtain ⟨hlo, hhi⟩ := exp_neg_one_two_hundredth_bounds
  obtain ⟨h0_lo, h0_hi⟩ := theorem2IndividualFormula_bounds 0 (lam := (1 / 200 : ℝ)) (ε := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  obtain ⟨h7_lo, h7_hi⟩ := theorem2IndividualFormula_bounds 7 (lam := (1 / 200 : ℝ)) (ε := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  obtain ⟨h8_lo, h8_hi⟩ := theorem2IndividualFormula_bounds 8 (lam := (1 / 200 : ℝ)) (ε := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  have h0_1 : (30348 / 100000 : ℝ) < 1 - theorem2IndividualFormula 0 (1 / 200) (3 / 10) := by
    linarith
  have h0_2 : 1 - theorem2IndividualFormula 0 (1 / 200) (3 / 10) < (30350 / 100000 : ℝ) := by
    linarith
  have h7_1 : (987 / 100000 : ℝ) < 1 - theorem2IndividualFormula 7 (1 / 200) (3 / 10) := by
    linarith
  have h7_2 : 1 - theorem2IndividualFormula 7 (1 / 200) (3 / 10) < (990 / 100000 : ℝ) := by
    linarith
  refine ⟨h0_1, h0_2, h7_1, h7_2, ?_⟩
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **Example 4** (`\label{ex_4}`, lines 598–612): for $\varepsilon = 0.4, N = 2, q = 0.01$ and
every $K \ge 2$, the non-preemptive non-delivery probability $1 - \widetilde{V}$ is strictly
smaller than $1 - V$. -/
theorem example4_nonPreemptive_strictly_better (K : ℕ) (hK : 2 ≤ K) :
    1 - nonPreemptiveIndividualProb 2 K (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) <
      1 - individualDeliveryProb 2 K (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) := by
  linarith [individualDeliveryProb_lt_nonPreemptive 2 K (by omega) hK (1 / 100)
    (by norm_num) (by norm_num) (2 / 5) (by norm_num) (by norm_num)]

/-- **Example 5** (lines 614–627): for $\varepsilon = 0.99, N = 2, q = 0.00526$ and every
$K \ge 2$, the non-preemptive non-delivery probability $1 - \widetilde{V}$ is strictly smaller
than $1 - V$. -/
theorem example5_nonPreemptive_strictly_better (K : ℕ) (hK : 2 ≤ K) :
    1 - nonPreemptiveIndividualProb 2 K (by omega) (526 / 100000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) <
      1 - individualDeliveryProb 2 K (by omega) (526 / 100000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) := by
  linarith [individualDeliveryProb_lt_nonPreemptive 2 K (by omega) hK (526 / 100000)
    (by norm_num) (by norm_num) (99 / 100) (by norm_num) (by norm_num)]

/-- **Examples 4 and 5** (Figures 5 and 6, `Rem_3.png` and `Rem_3_N2_eps0.99_lambda0.01.png`):
quantitative verification of the plotted non-delivery values at $K = 0$ and $K = 7$ in Figure 5
($\varepsilon = 0.4, N = 2, q = 0.01$: $1 - \widetilde{V}(0) = 1 - V(0) \in (0.4059, 0.4060)$,
$1 - V(7) \in (0.0298, 0.0299)$, $1 - \widetilde{V}(7) \in (0.0256, 0.0257)$) and at $K = 0$,
$K = 12$, and $K = 18$ in Figure 6 ($\varepsilon = 0.99, N = 2, q = 0.0526$:
$1 - \widetilde{V}(0) = 1 - V(0) = \frac{5213}{5263} \in (0.99049, 0.9905)$,
$1 - V(12) \in (0.952, 0.953)$, $1 - \widetilde{V}(18) \in (0.9359, 0.9360)$). -/
theorem example4_and_example5_plotted_values :
    1 - nonPreemptiveIndividualProb 2 0 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) =
      1 - individualDeliveryProb 2 0 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    (4059 / 10000 : ℝ) <
      1 - individualDeliveryProb 2 0 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    1 - individualDeliveryProb 2 0 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) < (4060 / 10000 : ℝ) ∧
    (298 / 10000 : ℝ) <
      1 - individualDeliveryProb 2 7 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    1 - individualDeliveryProb 2 7 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) < (299 / 10000 : ℝ) ∧
    (256 / 10000 : ℝ) <
      1 - nonPreemptiveIndividualProb 2 7 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    1 - nonPreemptiveIndividualProb 2 7 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) < (257 / 10000 : ℝ) ∧
    1 - nonPreemptiveIndividualProb 2 0 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) =
      1 - individualDeliveryProb 2 0 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) ∧
    1 - individualDeliveryProb 2 0 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) = 5213 / 5263 ∧
    (99049 / 100000 : ℝ) <
      1 - individualDeliveryProb 2 0 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) ∧
    1 - individualDeliveryProb 2 0 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) < (9905 / 10000 : ℝ) ∧
    (952 / 1000 : ℝ) <
      1 - individualDeliveryProb 2 12 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) ∧
    1 - individualDeliveryProb 2 12 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) < (953 / 1000 : ℝ) ∧
    (9359 / 10000 : ℝ) <
      1 - nonPreemptiveIndividualProb 2 18 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) ∧
    1 - nonPreemptiveIndividualProb 2 18 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) < (9360 / 10000 : ℝ) := by
  have heq_f5_0 :
      individualDeliveryProb 2 0 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) =
      nonPreemptiveIndividualProb 2 0 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) :=
    individualDeliveryProb_eq_nonPreemptive_of_le_one 2 0 (by omega) (by omega)
      (1 / 100) (by norm_num) (by norm_num) (2 / 5) (by norm_num) (by norm_num)
  have heq_f6_0 :
      individualDeliveryProb 2 0 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) =
      nonPreemptiveIndividualProb 2 0 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) :=
    individualDeliveryProb_eq_nonPreemptive_of_le_one 2 0 (by omega) (by omega)
      (526 / 10000) (by norm_num) (by norm_num) (99 / 100) (by norm_num) (by norm_num)
  have hv_f5_0 :
      individualDeliveryProb 2 0 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) = 60 / 101 := by
    rw [theorem1_individual, theorem1IndividualFormula_def]
    norm_num
  have hv_f6_0 :
      individualDeliveryProb 2 0 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) = 50 / 5263 := by
    rw [theorem1_individual, theorem1IndividualFormula_def]
    norm_num
  rw [← heq_f5_0, hv_f5_0, ← heq_f6_0, hv_f6_0]
  rw [theorem1_individual, remark3_individual, theorem1_individual, remark3_individual,
    theorem1IndividualFormula_def, remark3IndividualFormula_def,
    theorem1IndividualFormula_def, remark3IndividualFormula_def]
  refine ⟨rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Section6Examples

section ErrataCounterexamples

private theorem networkMeasure_real_F1_inter_F3 :
    (networkMeasure 2 (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num)).real
      (preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 1 ∩ preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 3) =
      1 / 288 := by
  have hq₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hq₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hε₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hε₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let j₀ : Fin 2 := ⟨0, by omega⟩
  let E₀ : Set (ℤ → Bool) :=
    {w : ℤ → Bool | w 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 3 → w k = false}
  let E₁ : Set (ℤ → Bool) :=
    {w : ℤ → Bool | ∀ t : ℤ, (-1 : ℤ) ≤ t → t ≤ 3 → w t = false}
  have heq :
      preemptiveMsgSuccess 2 2 j₀ 1 ∩ preemptiveMsgSuccess 2 2 j₀ 3 =
        {ω : FiniteNetworkSample 2 |
          (∀ i : Fin 2, ω.1 i ∈ if i = j₀ then E₀ else E₁) ∧ ω.2 ∈ Set.univ} := by
    ext ⟨T, z⟩
    simp only [preemptiveMsgSuccess_def, preemptiveMsgSent_def, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_univ, and_true, E₀, E₁]
    constructor
    · rintro ⟨⟨⟨h0, _⟩, h1_other⟩, ⟨_, h3_sent⟩, h3_other⟩ i
      fin_cases i
      · simp only [j₀, ↓reduceIte]
        exact ⟨h0, h3_sent⟩
      · have hne : (⟨1, by omega⟩ : Fin 2) ≠ j₀ := by decide
        simp only [hne, ↓reduceIte]
        intro t ht1 ht2
        by_cases hle1 : t ≤ 1
        · exact (not_userTransmits_iff 2 (T ⟨1, by omega⟩) 1).mp (h1_other _ hne) t
            (by omega) hle1
        · exact (not_userTransmits_iff 2 (T ⟨1, by omega⟩) 3).mp (h3_other _ hne) t
            (by omega) (by omega)
    · intro h
      have h0 := h ⟨0, by omega⟩
      have h1 := h ⟨1, by omega⟩
      have hne : (⟨1, by omega⟩ : Fin 2) ≠ j₀ := by decide
      simp only [j₀, ↓reduceIte] at h0
      simp only [hne, ↓reduceIte] at h1
      refine ⟨⟨⟨h0.1, fun k hk1 hk2 => h0.2 k hk1 (by omega)⟩, fun j' hj' => ?_⟩,
        ⟨h0.1, h0.2⟩, fun j' hj' => ?_⟩
      · fin_cases j'
        · exact absurd rfl hj'
        · rw [not_userTransmits_iff]
          intro m hm1 hm2
          exact h1 m (by omega) (by omega)
      · fin_cases j'
        · exact absurd rfl hj'
        · rw [not_userTransmits_iff]
          intro m hm1 hm2
          exact h1 m (by omega) (by omega)
  rw [heq, networkMeasure_real_pi_prod, Fin.prod_univ_two]
  have h0_eq : (0 : Fin 2) = j₀ := rfl
  have h1_ne : (1 : Fin 2) ≠ j₀ := by decide
  simp only [h0_eq, ↓reduceIte, h1_ne, probReal_univ, mul_one]
  have hE₀ : (userProcessLaw (1 / 2) hq₀ hq₁).real E₀ = ((1 / 2) / (1 + 1 / 2)) * (1 - 1 / 2) ^ 2 :=
    userProcessLaw_real_zero_true_and_all_false (1 / 2) hq₀ hq₁ 3
  have hE₁ : (userProcessLaw (1 / 2) hq₀ hq₁).real E₁ = (1 / (1 + 1 / 2)) * (1 - 1 / 2) ^ 4 := by
    have h := userProcessLaw_real_all_false_Icc (1 / 2) hq₀ hq₁ (-1) 3 (by omega)
    simpa [E₁] using h
  rw [hE₀, hE₁]
  norm_num

/-- **Erratum 1 Counterexample** (`arXiv:2507.12368v1`, Appendix 1, Eq. `\eqref{incl}`, lines 777
and 780): in the double sum $\sum_{0 \le i \le K-1,\, i < j \le K} \mathbf{P}(F_i F_{i+j})$,
writing $F_{i+j}$ with $i < j \le K$ (instead of $F_j$, or $1 \le j \le K - i$) evaluates
outside the window $\{0, \dots, K\}$ at $(i, j) = (1, 2)$ for $K = 2$, omits $(1, 1)$, and makes
the literal inclusion-exclusion expression on `FiniteNetworkSample 2` ($K = 2, q = \frac{1}{2},
\varepsilon = \frac{1}{2}$) strictly unequal to $\mathbf{P}(\bigcup_{i=0}^2 (F_i \cap D_i))$. -/
theorem erratum1_incl_index_mismatch :
    (0 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 - 1 ∧ (1 : ℕ) < 2 ∧ (2 : ℕ) ≤ 2 ∧ ¬ (1 + 2 ≤ 2)) ∧
    ((1 : ℕ) + 1 ≤ 2 ∧ ¬ ((1 : ℕ) < 1)) ∧
    ((1 - (1 / 2 : ℝ)) *
        ((networkMeasure 2 (1 / 2) (by norm_num) (by norm_num)
            (1 / 2) (by norm_num) (by norm_num)).real (preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 0) +
          (networkMeasure 2 (1 / 2) (by norm_num) (by norm_num)
            (1 / 2) (by norm_num) (by norm_num)).real (preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 1) +
          (networkMeasure 2 (1 / 2) (by norm_num) (by norm_num)
            (1 / 2) (by norm_num) (by norm_num)).real (preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 2)) -
      (1 - (1 / 2 : ℝ)) ^ 2 *
        ((networkMeasure 2 (1 / 2) (by norm_num) (by norm_num)
            (1 / 2) (by norm_num) (by norm_num)).real
            (preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 0 ∩ preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 1) +
          (networkMeasure 2 (1 / 2) (by norm_num) (by norm_num)
            (1 / 2) (by norm_num) (by norm_num)).real
            (preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 0 ∩ preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 2) +
          (networkMeasure 2 (1 / 2) (by norm_num) (by norm_num)
            (1 / 2) (by norm_num) (by norm_num)).real
            (preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 1 ∩ preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 3)) +
      (1 - (1 / 2 : ℝ)) ^ 3 *
        (networkMeasure 2 (1 / 2) (by norm_num) (by norm_num)
          (1 / 2) (by norm_num) (by norm_num)).real
          (preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 0 ∩ preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 1 ∩
            preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 2) ≠
      (networkMeasure 2 (1 / 2) (by norm_num) (by norm_num)
        (1 / 2) (by norm_num) (by norm_num)).real (preemptiveMsgDelivered 2 2 ⟨0, by omega⟩)) := by
  refine ⟨by omega, by omega, ?_⟩
  have hq₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hq₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hε₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hε₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let μ := networkMeasure 2 (1 / 2) hq₀ hq₁ (1 / 2) hε₀ hε₁
  let j₀ : Fin 2 := ⟨0, by omega⟩
  let F : ℕ → Set (FiniteNetworkSample 2) := preemptiveMsgSuccess 2 2 j₀
  change (1 - (1 / 2 : ℝ)) * (μ.real (F 0) + μ.real (F 1) + μ.real (F 2)) -
      (1 - (1 / 2 : ℝ)) ^ 2 *
        (μ.real (F 0 ∩ F 1) + μ.real (F 0 ∩ F 2) + μ.real (F 1 ∩ F 3)) +
      (1 - (1 / 2 : ℝ)) ^ 3 * μ.real (F 0 ∩ F 1 ∩ F 2) ≠
    μ.real (preemptiveMsgDelivered 2 2 j₀)
  have hF0 : μ.real (F 0) = ((1 / 2) / (1 + 1 / 2)) * (1 / (1 + 1 / 2)) ^ (2 - 1) *
      (1 - 1 / 2) ^ ((2 - 1) * (2 + 0)) * 1 := by
    have h := networkMeasure_real_preemptiveMsgSuccess_inter 2 2 j₀ 0 0 (by omega)
      (1 / 2) hq₀ hq₁ (1 / 2) hε₀ hε₁
    simpa only [Nat.add_zero, Set.inter_self, ↓reduceIte] using h
  have hF1 : μ.real (F 1) = ((1 / 2) / (1 + 1 / 2)) * (1 / (1 + 1 / 2)) ^ (2 - 1) *
      (1 - 1 / 2) ^ ((2 - 1) * (2 + 0)) * (1 - 1 / 2) ^ (1 + 0 - 1) := by
    have h := networkMeasure_real_preemptiveMsgSuccess_inter 2 2 j₀ 1 0 (by omega)
      (1 / 2) hq₀ hq₁ (1 / 2) hε₀ hε₁
    simpa only [Nat.add_zero, Set.inter_self, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte] using h
  have hF2 : μ.real (F 2) = ((1 / 2) / (1 + 1 / 2)) * (1 / (1 + 1 / 2)) ^ (2 - 1) *
      (1 - 1 / 2) ^ ((2 - 1) * (2 + 0)) * (1 - 1 / 2) ^ (2 + 0 - 1) := by
    have h := networkMeasure_real_preemptiveMsgSuccess_inter 2 2 j₀ 2 0 (by omega)
      (1 / 2) hq₀ hq₁ (1 / 2) hε₀ hε₁
    simpa only [Nat.add_zero, Set.inter_self, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte] using h
  have hF01 : μ.real (F 0 ∩ F 1) = ((1 / 2) / (1 + 1 / 2)) * (1 / (1 + 1 / 2)) ^ (2 - 1) *
      (1 - 1 / 2) ^ ((2 - 1) * (2 + 1)) * (1 - 1 / 2) ^ (0 + 1 - 1) := by
    have h := networkMeasure_real_preemptiveMsgSuccess_inter 2 2 j₀ 0 1 (by omega)
      (1 / 2) hq₀ hq₁ (1 / 2) hε₀ hε₁
    simpa only [zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using h
  have hF02 : μ.real (F 0 ∩ F 2) = ((1 / 2) / (1 + 1 / 2)) * (1 / (1 + 1 / 2)) ^ (2 - 1) *
      (1 - 1 / 2) ^ ((2 - 1) * (2 + 2)) * (1 - 1 / 2) ^ (0 + 2 - 1) := by
    have h := networkMeasure_real_preemptiveMsgSuccess_inter 2 2 j₀ 0 2 (by omega)
      (1 / 2) hq₀ hq₁ (1 / 2) hε₀ hε₁
    simpa only [zero_add, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte] using h
  have hF13 : μ.real (F 1 ∩ F 3) = 1 / 288 := networkMeasure_real_F1_inter_F3
  have hF012_set : F 0 ∩ F 1 ∩ F 2 = F 0 ∩ F 2 := by
    ext ω
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    exact preemptiveMsgSuccess_inter_subset 2 2 j₀ 0 1 2 (by omega) (by omega) (by omega) h
  have hF012 : μ.real (F 0 ∩ F 1 ∩ F 2) = μ.real (F 0 ∩ F 2) := by
    rw [hF012_set]
  have hdel : μ.real (preemptiveMsgDelivered 2 2 j₀) =
      ((1 / 2) / (1 + 1 / 2)) * theorem1IndividualFormula 2 2 (1 / 2) (1 / 2) := by
    have h1 := cond_real_preemptiveMsgDelivered_eq_individual 2 2 (by omega) j₀
      (1 / 2) hq₀ hq₁ (1 / 2) hε₀ hε₁
    have h2 := theorem1_individual 2 2 (by omega) (1 / 2) hq₀ hq₁ (1 / 2) hε₀ hε₁
    have h3 := networkMeasure_real_userActiveAtZero 2 j₀ (1 / 2) hq₀ hq₁ (1 / 2) hε₀ hε₁
    have hsub := cond_real_of_subset (measurableSet_preemptiveMsgDelivered 2 2 j₀)
      (preemptiveMsgDelivered_subset_userActiveAtZero 2 2 j₀) (μ := μ)
    have hqpos : (0 : ℝ) < (1 / 2) / (1 + 1 / 2) := by norm_num
    change (μ[|userActiveAtZero 2 j₀]).real (preemptiveMsgDelivered 2 2 j₀) = _ at h1
    change μ.real (userActiveAtZero 2 j₀) = _ at h3
    rw [hsub, h3] at h1
    have hmul : μ.real (preemptiveMsgDelivered 2 2 j₀) =
        ((1 / 2) / (1 + 1 / 2)) *
          individualDeliveryProb 2 2 (by omega) (1 / 2) hq₀ hq₁ (1 / 2) hε₀ hε₁ :=
      ((div_eq_iff hqpos.ne').mp h1).trans (mul_comm _ _)
    rw [hmul, h2]
  rw [hF0, hF1, hF2, hF01, hF13, hF012, hF02, hdel, theorem1IndividualFormula_def]
  norm_num

/-- **Erratum 2 Counterexample** (`arXiv:2507.12368v1`, Appendix 1, Eq. `\eqref{thu}`, line 794):
at the boundary index $i = 0, j = 0$ ($i + j = 0 \le K$), the conditional probability
$\mathbf{P}(F_0 \cap F_0 \mid T_0^{(0)} = 1)$ on `FiniteNetworkSample 2` ($K = 2, q = \frac{1}{2},
\varepsilon = \frac{1}{2}$) equals $\frac{1}{6}$, whereas Eq. `\eqref{thu}`'s factor
$(1 - q)^{i + j - 1} = (1 - q)^{-1}$ evaluates to $\frac{1}{3} \ne \frac{1}{6}$. -/
theorem erratum2_thu_boundary_counterexample :
    ((networkMeasure 2 (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num))[|
        userActiveAtZero 2 ⟨0, by omega⟩]).real
        (preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ 0 ∩
          preemptiveMsgSuccess 2 2 ⟨0, by omega⟩ (0 + 0)) ≠
      (1 / (1 + (1 / 2 : ℝ))) ^ (2 - 1) * (1 - (1 / 2 : ℝ)) ^ ((2 - 1) * (2 + 0)) *
        (1 - (1 / 2 : ℝ)) ^ ((0 : ℤ) + (0 : ℤ) - 1) := by
  rw [cond_real_preemptiveMsgSuccess_inter 2 2 ⟨0, by omega⟩ 0 0 (by omega)]
  norm_num

/-- **Erratum 3 Counterexample** (`arXiv:2507.12368v1`, Section 6, lines 540 and 586): in Examples
1 and 3, the displayed non-delivery ratios $\frac{1 - V_\infty(7)}{1 - V_\infty(0)}$,
$\frac{1 - V(7)}{1 - V(0)}$, $\frac{1 - V_\infty(8)}{1 - V_\infty(0)}$, and
$\frac{1 - V(8)}{1 - V(0)}$ are all strictly less than $1$ (their numerators and denominators are
inverted relative to the stated values $7.9, 13.6, 30.76, 58$). -/
theorem erratum3_example1_and_example3_inverted_ratios :
    (1 - theorem2IndividualFormula 7 (1 / 50) (2 / 5)) /
        (1 - theorem2IndividualFormula 0 (1 / 50) (2 / 5)) < 1 ∧
    (1 - individualDeliveryProb 2 7 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num)) /
      (1 - individualDeliveryProb 2 0 (by omega) (1 / 99) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num)) < 1 ∧
    (1 - theorem2IndividualFormula 8 (1 / 200) (3 / 10)) /
        (1 - theorem2IndividualFormula 0 (1 / 200) (3 / 10)) < 1 ∧
    (1 - individualDeliveryProb 2 8 (by omega) (1 / 399) (by norm_num) (by norm_num)
        (3 / 10) (by norm_num) (by norm_num)) /
      (1 - individualDeliveryProb 2 0 (by omega) (1 / 399) (by norm_num) (by norm_num)
        (3 / 10) (by norm_num) (by norm_num)) < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨h0_1, _, _, h7_2, _⟩ := example1_infinite_values
    rw [div_lt_one (by linarith)]
    linarith
  · obtain ⟨h0_eq, _, h7_hi, _⟩ := example1_finite_values
    rw [div_lt_one (by linarith)]
    linarith
  · obtain ⟨hlo, hhi⟩ := exp_neg_one_two_hundredth_bounds
    obtain ⟨h0_lo, h0_hi⟩ := theorem2IndividualFormula_bounds 0 (lam := (1 / 200 : ℝ))
      (ε := 3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hhi
    obtain ⟨h8_lo, h8_hi⟩ := theorem2IndividualFormula_bounds 8 (lam := (1 / 200 : ℝ))
      (ε := 3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo hhi
    rw [div_lt_one (by linarith)]
    linarith
  · rw [theorem1_individual, theorem1_individual,
      theorem1IndividualFormula_def, theorem1IndividualFormula_def]
    norm_num

/-- **Erratum 4 Counterexample** (`arXiv:2507.12368v1`, Section 6, lines 611 and 615 vs 620):
contrary to the prose on line 611 claiming $1 - \widetilde{V}$ is higher than $1 - V$, for
$N = 2, K = 2, q = \frac{1}{100}, \varepsilon = \frac{2}{5}$ we have $1 - \widetilde{V} < 1 - V$
strictly; furthermore, Example 5's text ($q = 0.00526$) and Figure 6 caption ($q = 0.0526$)
disagree by a factor of $10$ and yield distinct delivery probabilities. -/
theorem erratum4_example4_and_example5_discrepancies :
    1 - nonPreemptiveIndividualProb 2 2 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) <
      1 - individualDeliveryProb 2 2 (by omega) (1 / 100) (by norm_num) (by norm_num)
        (2 / 5) (by norm_num) (by norm_num) ∧
    (526 / 100000 : ℝ) ≠ (526 / 10000 : ℝ) ∧
    individualDeliveryProb 2 2 (by omega) (526 / 100000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) ≠
      individualDeliveryProb 2 2 (by omega) (526 / 10000) (by norm_num) (by norm_num)
        (99 / 100) (by norm_num) (by norm_num) := by
  refine ⟨example4_nonPreemptive_strictly_better 2 le_rfl, by norm_num, ?_⟩
  rw [theorem1_individual, theorem1_individual,
    theorem1IndividualFormula_def, theorem1IndividualFormula_def]
  norm_num

/-- **Erratum 5 Counterexample** (`arXiv:2507.12368v1`, Appendix 2, line 848): on the direct
infinite-user Poisson model `InfiniteNetworkSample` with $K = 2, r = 1, \varepsilon = \frac{1}{2}$,
for $i = 1, j = 1$ ($i + j = 2 \le K$), the true joint probability $\mathbf{P}(F_1 \cap F_2)$ is
$e^{-\lambda(K + j + 1)} = e^{-4}$, whereas Appendix 2 line 848's expression
$e^{-\lambda(K + j - i + 1)}$ evaluates to $e^{-3} \ne e^{-4}$. -/
theorem erratum5_appendix2_joint_prob_counterexample :
    let r : ℝ≥0 := NNReal.mk 1 (by norm_num)
    (infiniteNetworkMeasure r (1 / 2) (by norm_num) (by norm_num)).real
      (poissonMsgSuccess 2 1 ∩ poissonMsgSuccess 2 (1 + 1)) ≠
      Real.exp (-(r : ℝ) * ((2 : ℕ) + (1 : ℕ) - (1 : ℕ) + 1)) := by
  intro r
  rw [infiniteNetworkMeasure_real_poissonMsgSuccess_inter 2 1 1 (by omega)]
  intro h
  have hinj := Real.exp_injective h
  have hr : (r : ℝ) = 1 := rfl
  rw [hr] at hinj
  norm_num at hinj

end ErrataCounterexamples

end Papers.arxiv_2507_12368
