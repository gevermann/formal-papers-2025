module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sergey Foss, Dmitriy Kim, and Andrey Turlikov, "Efficient Remote Monitoring through Noisy Random
Access with Retransmissions", arXiv:2507.12368 (v1), https://arxiv.org/abs/2507.12368v1. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2507_12368.NonPreemptive
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# Infinite-User Limit and Poisson Arrival Model (Section 4 & Appendix 2)

This module formalizes Section 4 (`\label{sec5}`, lines 349–425) and Appendix 2 (lines 833–852) of
Foss, Kim, and Turlikov (`arXiv:2507.12368v1`), establishing **Theorem 2**,
**Remarks 4–6**, and **Corollaries 3–4** via both:
1. the infinite-user Poisson scaling limit $N \to \infty$, $q_N \to 0$, $N q_N \to \lambda$ of
   Theorem 1 and Remark 3, and
2. a direct construction of the infinite-user slotted ALOHA system driven by i.i.d.
   $\mathrm{Poisson}(\lambda)$ arrivals $\{\xi_n\}_{n \in \mathbb{Z}}$ and independent slot noise.

## Main definitions

* `Papers.arxiv_2507_12368.theorem2IndividualFormula` ($V_\infty$,
  Eq. `\eqref{V_inf}`) and `Papers.arxiv_2507_12368.theorem2SystemFormula`
  ($W_\infty = \lambda V_\infty$).
* `Papers.arxiv_2507_12368.InfiniteNetworkSample` and
  `Papers.arxiv_2507_12368.infiniteNetworkMeasure`: joint product probability space
  $(\mathbb{Z} \to \mathbb{N}) \times (\mathbb{N} \to \mathrm{Bool})$ of i.i.d.
  $\mathrm{Poisson}(\lambda)$ message arrivals and independent Bernoulli slot noise.
* `Papers.arxiv_2507_12368.poissonMsgSuccess`,
  `Papers.arxiv_2507_12368.poissonMsgDeliveredAt`,
  `Papers.arxiv_2507_12368.poissonMsgDelivered`,
  `Papers.arxiv_2507_12368.poissonIndividualDeliveryProb`, and
  `Papers.arxiv_2507_12368.poissonSystemDeliveryProb`: direct infinite-user
  delivery events and probabilities.

## Main results

* `Papers.arxiv_2507_12368.tendsto_individualDeliveryProb` and
  `tendsto_systemDeliveryProb`: **Theorem 2** proved as the $N \to \infty, q_N \to 0, N q_N \to
  \lambda$ limit of Theorem 1.
* `Papers.arxiv_2507_12368.tendsto_nonPreemptiveIndividualProb` and
  `Papers.arxiv_2507_12368.tendsto_nonPreemptiveSystemProb`: **Remark 6**,
  proving that the non-preemptive delivery probabilities $\widetilde{V}, \widetilde{W}$ converge
  to the same infinite-user limits $V_\infty, W_\infty$.
* `Papers.arxiv_2507_12368.infiniteNetworkMeasure_real_poissonMsgSuccess_inter` and
  `Papers.arxiv_2507_12368.theorem2_poisson_individual`: **Remark 5** and
  **Appendix 2**, proving $\mathbf{P}(F_a \cap F_{a+j}) = e^{-\lambda(K + j + 1)}$ and deriving
  $V_\infty$ and $W_\infty$ directly in the Poisson arrival model.
* `Papers.arxiv_2507_12368.remark4_same_maximizers` and
  `Papers.arxiv_2507_12368.remark4_poisson_same_maximizers`: **Remark 4**.
* `Papers.arxiv_2507_12368.corollary3_individual`,
  `Papers.arxiv_2507_12368.corollary3_system`,
  `Papers.arxiv_2507_12368.corollary3_poisson_individual`, and
  `Papers.arxiv_2507_12368.corollary3_poisson_system`: **Corollary 3** ($\varepsilon = 0$).
* `Papers.arxiv_2507_12368.corollary4_strictAnti_individual`,
  `Papers.arxiv_2507_12368.corollary4_strictAnti_system`, and
  `Papers.arxiv_2507_12368.corollary4_max_at_zero`: **Corollary 4**
  ($\varepsilon = 0, \lambda > 0 \implies K = 0$ is optimal).

## Source correspondence

* Section 4 (`\label{sec5}`, lines 349–425): Eq. `\eqref{Nq}`, Theorem 2 (`\label{T2}`,
  Eq. `\eqref{V_inf}`), Remarks 4–6, and Corollaries 3–4.
* Appendix 2 (lines 833–852): direct Poisson arrival proof of Theorem 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_12368

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

section Theorem2Formulas

/-- Closed-form expression `\eqref{V_inf}` (Theorem 2) for the infinite-user individual message
delivery probability $V_\infty$. -/
def theorem2IndividualFormula (K : ℕ) (lam ε : ℝ) : ℝ :=
  ((1 - ε) / (1 - ε * Real.exp (-lam))) * Real.exp (-(K + 1 : ℝ) * lam) *
    ((1 - Real.exp (-lam)) * (K + 1 : ℝ) +
      ((1 - ε) / (1 - ε * Real.exp (-lam))) * Real.exp (-lam) *
        (1 - (ε * Real.exp (-lam)) ^ (K + 1)))

/-- Defining equation of `theorem2IndividualFormula`. -/
theorem theorem2IndividualFormula_def (K : ℕ) (lam ε : ℝ) :
    theorem2IndividualFormula K lam ε =
      ((1 - ε) / (1 - ε * Real.exp (-lam))) * Real.exp (-(K + 1 : ℝ) * lam) *
        ((1 - Real.exp (-lam)) * (K + 1 : ℝ) +
          ((1 - ε) / (1 - ε * Real.exp (-lam))) * Real.exp (-lam) *
            (1 - (ε * Real.exp (-lam)) ^ (K + 1))) := by rfl

/-- Closed-form expression (Theorem 2) for the infinite-user system delivery probability
$W_\infty = \lambda V_\infty$. -/
def theorem2SystemFormula (K : ℕ) (lam ε : ℝ) : ℝ :=
  lam * theorem2IndividualFormula K lam ε

/-- Defining equation of `theorem2SystemFormula`. -/
theorem theorem2SystemFormula_def (K : ℕ) (lam ε : ℝ) :
    theorem2SystemFormula K lam ε = lam * theorem2IndividualFormula K lam ε := by rfl

end Theorem2Formulas

section InfiniteUserLimit

private theorem tendsto_one_add_pow_sub_one_exp {c : ℕ → ℝ} {r : ℝ}
    (hr : Tendsto (fun N : ℕ => (N : ℝ) * c N) atTop (𝓝 r)) :
    Tendsto (fun N : ℕ => (1 + c N) ^ (N - 1)) atTop (𝓝 (Real.exp r)) := by
  have hpowN : Tendsto (fun N : ℕ => (1 + c N) ^ N) atTop (𝓝 (Real.exp r)) :=
    Real.tendsto_one_add_pow_exp_of_tendsto hr
  have hc0 : Tendsto c atTop (𝓝 0) := tendsto_zero_of_tendsto_mul_atTop hr
  have h1c : Tendsto (fun N : ℕ => 1 + c N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hc0
  have hev : (fun N : ℕ => (1 + c N) ^ N / (1 + c N)) =ᶠ[atTop]
      (fun N : ℕ => (1 + c N) ^ (N - 1)) := by
    have hpos : ∀ᶠ N : ℕ in atTop, 0 < 1 + c N :=
      h1c.eventually (Ioi_mem_nhds zero_lt_one)
    filter_upwards [eventually_ge_atTop 1, hpos] with N hN h1c_pos
    conv_lhs => arg 1; arg 2; rw [← Nat.sub_add_cancel hN]
    rw [pow_succ, mul_div_cancel_right₀ _ h1c_pos.ne']
  refine Tendsto.congr' hev ?_
  have hdiv := hpowN.div h1c one_ne_zero
  rw [Pi.div_def] at hdiv
  simpa using hdiv

private theorem tendsto_geom_sum_sub_one {q : ℕ → ℝ} (hq0 : Tendsto q atTop (𝓝 0))
    (hq_ne : ∀ᶠ N : ℕ in atTop, q N ≠ 0) (K : ℕ) :
    Tendsto (fun N : ℕ => (1 - (1 - q N) ^ K) / q N) atTop (𝓝 (K : ℝ)) := by
  have hb : Tendsto (fun N : ℕ => 1 - q N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hq0
  have hsum : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range K, (1 - q N) ^ r) atTop (𝓝 (K : ℝ)) := by
    induction K with
    | zero => simp
    | succ K ih =>
        simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        simpa using ih.add (hb.pow K)
  have hev : (fun N : ℕ => ∑ r ∈ Finset.range K, (1 - q N) ^ r) =ᶠ[atTop]
      (fun N : ℕ => (1 - (1 - q N) ^ K) / q N) := by
    filter_upwards [hq_ne] with N hqN
    have hb_ne : 1 - q N ≠ 1 := by
      intro h
      apply hqN
      linarith
    rw [geom_sum_eq hb_ne K]
    have h1 : 1 - q N - 1 = -q N := by ring
    have h2 : (1 - q N) ^ K - 1 = -(1 - (1 - q N) ^ K) := by ring
    rw [h1, h2, neg_div_neg_eq]
  exact Tendsto.congr' hev hsum

private theorem exp_neg_mul_nat_succ (K : ℕ) (lam : ℝ) :
    (Real.exp (-lam)) ^ (K + 1) = Real.exp (-(K + 1 : ℝ) * lam) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem exp_neg_mul_nat (K : ℕ) (lam : ℝ) :
    (Real.exp (-lam)) ^ K = Real.exp (-(K : ℝ) * lam) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem limit_bracket_eq_theorem2 (K : ℕ) (lam ε : ℝ)
    (h1eu_ne : 1 - ε * Real.exp (-lam) ≠ 0) :
    (1 - ε) * (Real.exp (-(K : ℝ) * lam) / Real.exp lam) *
        ((1 - (ε * Real.exp (-lam)) ^ (K + 1)) / (1 - ε * Real.exp (-lam)) +
          ((1 - Real.exp (-lam)) / (1 - ε * Real.exp (-lam))) *
            ((K : ℝ) - ε * Real.exp (-lam) *
              ((1 - (ε * Real.exp (-lam)) ^ K) / (1 - ε * Real.exp (-lam))))) =
      theorem2IndividualFormula K lam ε := by
  rw [theorem2IndividualFormula_def]
  have hexp_split :
      Real.exp (-(K : ℝ) * lam) / Real.exp lam = Real.exp (-(K + 1 : ℝ) * lam) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [hexp_split]
  have houter :
      (1 - ε) * Real.exp (-(K + 1 : ℝ) * lam) *
          ((1 - (ε * Real.exp (-lam)) ^ (K + 1)) / (1 - ε * Real.exp (-lam)) +
            ((1 - Real.exp (-lam)) / (1 - ε * Real.exp (-lam))) *
              ((K : ℝ) - ε * Real.exp (-lam) *
                ((1 - (ε * Real.exp (-lam)) ^ K) / (1 - ε * Real.exp (-lam))))) =
        ((1 - ε) / (1 - ε * Real.exp (-lam))) * Real.exp (-(K + 1 : ℝ) * lam) *
          ((1 - (ε * Real.exp (-lam)) ^ (K + 1)) +
            (1 - Real.exp (-lam)) *
              ((K : ℝ) - ε * Real.exp (-lam) *
                ((1 - (ε * Real.exp (-lam)) ^ K) / (1 - ε * Real.exp (-lam))))) := by
    ring
  rw [houter]
  congr 1
  rw [pow_succ (ε * Real.exp (-lam)) K]
  field_simp [h1eu_ne]
  ring

/-- **Theorem 2** (`\label{T2}`, formula limit): as $N \to \infty$ with $N q_N \to \lambda \ge 0$
and $q_N \ne 0$, the finite-user formula `theorem1IndividualFormula N K (q N) ε` converges to
`theorem2IndividualFormula K λ ε`. -/
theorem tendsto_theorem1IndividualFormula (K : ℕ) {q : ℕ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hq_ne : ∀ᶠ N : ℕ in atTop, q N ≠ 0)
    (hNq : Tendsto (fun N : ℕ => (N : ℝ) * q N) atTop (𝓝 lam))
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Tendsto (fun N : ℕ => theorem1IndividualFormula N K (q N) ε) atTop
      (𝓝 (theorem2IndividualFormula K lam ε)) := by
  have hq0 : Tendsto q atTop (𝓝 0) := tendsto_zero_of_tendsto_mul_atTop hNq
  have h1q_pos : Tendsto (fun N : ℕ => (1 + q N) ^ (N - 1)) atTop (𝓝 (Real.exp lam)) :=
    tendsto_one_add_pow_sub_one_exp hNq
  have hNq_neg : Tendsto (fun N : ℕ => (N : ℝ) * (-q N)) atTop (𝓝 (-lam)) := by
    simpa [mul_neg] using hNq.neg
  have h1q_neg_sub :
      Tendsto (fun N : ℕ => (1 - q N) ^ (N - 1)) atTop (𝓝 (Real.exp (-lam))) := by
    simpa [sub_eq_add_neg] using tendsto_one_add_pow_sub_one_exp hNq_neg
  have h1q_neg_N : Tendsto (fun N : ℕ => (1 - q N) ^ N) atTop (𝓝 (Real.exp (-lam))) := by
    simpa [sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto hNq_neg
  have h1q_N1K :
      Tendsto (fun N : ℕ => (1 - q N) ^ ((N - 1) * K)) atTop
        (𝓝 (Real.exp (-(K : ℝ) * lam))) := by
    have h := h1q_neg_sub.pow K
    rw [exp_neg_mul_nat] at h
    simpa [pow_mul] using h
  have h1q_KN :
      Tendsto (fun N : ℕ => (1 - q N) ^ (K * N)) atTop
        (𝓝 (Real.exp (-(K : ℝ) * lam))) := by
    have h := h1q_neg_N.pow K
    rw [exp_neg_mul_nat] at h
    simpa [mul_comm K, pow_mul] using h
  have h1q_NK1 :
      Tendsto (fun N : ℕ => (1 - q N) ^ (N + K - 1)) atTop (𝓝 (Real.exp (-lam))) := by
    have h1_sub : Tendsto (fun N : ℕ => 1 - q N) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hq0
    have h1q_K : Tendsto (fun N : ℕ => (1 - q N) ^ K) atTop (𝓝 1) := by
      simpa using h1_sub.pow K
    have hev : (fun N : ℕ => (1 - q N) ^ (N - 1) * (1 - q N) ^ K) =ᶠ[atTop]
        (fun N : ℕ => (1 - q N) ^ (N + K - 1)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [← pow_add]
      congr 1
      omega
    refine Tendsto.congr' hev ?_
    simpa using h1q_neg_sub.mul h1q_K
  have hgeom : Tendsto (fun N : ℕ => (1 - (1 - q N) ^ K) / q N) atTop (𝓝 (K : ℝ)) :=
    tendsto_geom_sum_sub_one hq0 hq_ne K
  have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
  have h1eu_ne : 1 - ε * Real.exp (-lam) ≠ 0 := by
    have hle1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : ε * Real.exp (-lam) ≤ ε * 1 := mul_le_mul_of_nonneg_left hle1 hε₀
    linarith
  have hinv_pow :
      Tendsto (fun N : ℕ => (1 / (1 + q N)) ^ (N - 1)) atTop (𝓝 (1 / Real.exp lam)) := by
    have hev : (fun N : ℕ => 1 / (1 + q N) ^ (N - 1)) =
        (fun N : ℕ => (1 / (1 + q N)) ^ (N - 1)) := by
      ext N
      rw [one_div, one_div, inv_pow]
    rw [← hev]
    exact tendsto_const_nhds.div h1q_pos hexp_pos.ne'
  have hterm1 :
      Tendsto
        (fun N : ℕ =>
          ε * (1 - q N) ^ (N - 1) *
            ((1 - ε ^ K * (1 - q N) ^ (K * N)) / (1 - ε * (1 - q N) ^ N)))
        atTop
        (𝓝 (ε * Real.exp (-lam) *
          ((1 - ε ^ K * Real.exp (-(K : ℝ) * lam)) / (1 - ε * Real.exp (-lam))))) := by
    refine (tendsto_const_nhds.mul h1q_neg_sub).mul ?_
    refine Tendsto.div ?_ ?_ h1eu_ne
    · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul h1q_KN)
    · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul h1q_neg_N)
  have hterm2 :
      Tendsto
        (fun N : ℕ =>
          ((1 - (1 - q N) ^ (N - 1)) / (1 - ε * (1 - q N) ^ N)) *
            ((1 - (1 - q N) ^ K) / q N -
              ε * (1 - q N) ^ (N + K - 1) *
                ((1 - ε ^ K * (1 - q N) ^ ((N - 1) * K)) / (1 - ε * (1 - q N) ^ (N - 1)))))
        atTop
        (𝓝 (((1 - Real.exp (-lam)) / (1 - ε * Real.exp (-lam))) *
          ((K : ℝ) - ε * Real.exp (-lam) *
            ((1 - ε ^ K * Real.exp (-(K : ℝ) * lam)) / (1 - ε * Real.exp (-lam)))))) := by
    refine Tendsto.mul ?_ ?_
    · refine Tendsto.div (tendsto_const_nhds.sub h1q_neg_sub) ?_ h1eu_ne
      exact tendsto_const_nhds.sub (tendsto_const_nhds.mul h1q_neg_N)
    · refine hgeom.sub ?_
      refine (tendsto_const_nhds.mul h1q_NK1).mul ?_
      refine Tendsto.div ?_ ?_ h1eu_ne
      · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul h1q_N1K)
      · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul h1q_neg_sub)
  have hfull :=
    (((tendsto_const_nhds (x := 1 - ε)).mul hinv_pow).mul h1q_N1K).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add hterm1).add hterm2)
  have heq_lim :
      (1 - ε) * (1 / Real.exp lam) * Real.exp (-(K : ℝ) * lam) *
          (1 + ε * Real.exp (-lam) *
              ((1 - ε ^ K * Real.exp (-(K : ℝ) * lam)) / (1 - ε * Real.exp (-lam))) +
            ((1 - Real.exp (-lam)) / (1 - ε * Real.exp (-lam))) *
              ((K : ℝ) - ε * Real.exp (-lam) *
                ((1 - ε ^ K * Real.exp (-(K : ℝ) * lam)) / (1 - ε * Real.exp (-lam))))) =
        theorem2IndividualFormula K lam ε := by
    rw [← limit_bracket_eq_theorem2 K lam ε h1eu_ne]
    have hdiv_eq :
        (1 - ε) * (1 / Real.exp lam) * Real.exp (-(K : ℝ) * lam) =
          (1 - ε) * (Real.exp (-(K : ℝ) * lam) / Real.exp lam) := by
      ring
    rw [hdiv_eq]
    congr 1
    have hpow_succ :
        (ε * Real.exp (-lam)) ^ (K + 1) =
          (ε * Real.exp (-lam)) * (ε ^ K * Real.exp (-(K : ℝ) * lam)) := by
      rw [pow_succ', mul_pow, exp_neg_mul_nat]
    have hpow_K : (ε * Real.exp (-lam)) ^ K = ε ^ K * Real.exp (-(K : ℝ) * lam) := by
      rw [mul_pow, exp_neg_mul_nat]
    rw [hpow_succ, hpow_K]
    field_simp [h1eu_ne]
    ring
  rw [heq_lim] at hfull
  simpa only [theorem1IndividualFormula_def] using hfull

/-- **Theorem 2**: convergence of the finite-user individual delivery probability
$V$ to $V_\infty$ as $N \to \infty$ with $N q_N \to \lambda \ge 0$. -/
theorem tendsto_individualDeliveryProb (K : ℕ) {q : ℕ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hN_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ N)
    (hq₀ : ∀ᶠ N : ℕ in atTop, 0 < q N)
    (hq₁ : ∀ᶠ N : ℕ in atTop, q N < 1)
    (hNq : Tendsto (fun N : ℕ => (N : ℝ) * q N) atTop (𝓝 lam))
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Tendsto
      (fun N : ℕ =>
        if h : 1 ≤ N ∧ 0 < q N ∧ q N < 1 then
          individualDeliveryProb N K h.1 (q N) h.2.1 h.2.2 ε hε₀ hε₁
        else 0)
      atTop (𝓝 (theorem2IndividualFormula K lam ε)) := by
  have hq_ne : ∀ᶠ N : ℕ in atTop, q N ≠ 0 := by
    filter_upwards [hq₀] with N hN
    exact hN.ne'
  have hev : (fun N : ℕ => theorem1IndividualFormula N K (q N) ε) =ᶠ[atTop]
      (fun N : ℕ =>
        if h : 1 ≤ N ∧ 0 < q N ∧ q N < 1 then
          individualDeliveryProb N K h.1 (q N) h.2.1 h.2.2 ε hε₀ hε₁
        else 0) := by
    filter_upwards [hN_ev, hq₀, hq₁] with N h1 h2 h3
    split_ifs with h_if
    · exact (theorem1_individual N K h1 (q N) h2 h3 ε hε₀ hε₁).symm
    · exact absurd ⟨h1, h2, h3⟩ h_if
  exact Tendsto.congr' hev
    (tendsto_theorem1IndividualFormula K hlam hq_ne hNq ε hε₀ hε₁)

/-- **Theorem 2**: convergence of the finite-user system delivery probability
$W = N \frac{q_N}{1 + q_N} V$ to $W_\infty = \lambda V_\infty$. -/
theorem tendsto_systemDeliveryProb (K : ℕ) {q : ℕ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hN_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ N)
    (hq₀ : ∀ᶠ N : ℕ in atTop, 0 < q N)
    (hq₁ : ∀ᶠ N : ℕ in atTop, q N < 1)
    (hNq : Tendsto (fun N : ℕ => (N : ℝ) * q N) atTop (𝓝 lam))
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Tendsto
      (fun N : ℕ =>
        if h : 1 ≤ N ∧ 0 < q N ∧ q N < 1 then
          systemDeliveryProb N K (q N) h.2.1 h.2.2 ε hε₀ hε₁
        else 0)
      atTop (𝓝 (theorem2SystemFormula K lam ε)) := by
  have hq0 : Tendsto q atTop (𝓝 0) := tendsto_zero_of_tendsto_mul_atTop hNq
  have hrate : Tendsto (fun N : ℕ => (N : ℝ) * (q N / (1 + q N))) atTop (𝓝 lam) := by
    have heq : (fun N : ℕ => ((N : ℝ) * q N) / (1 + q N)) =
        (fun N : ℕ => (N : ℝ) * (q N / (1 + q N))) := by
      ext N; ring
    rw [← heq]
    have hdiv := hNq.div (tendsto_const_nhds.add hq0) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, div_one] at hdiv
    exact hdiv
  have hind := tendsto_individualDeliveryProb K hlam hN_ev hq₀ hq₁ hNq ε hε₀ hε₁
  have hev :
      (fun N : ℕ =>
        ((N : ℝ) * (q N / (1 + q N))) *
          (if h : 1 ≤ N ∧ 0 < q N ∧ q N < 1 then
            individualDeliveryProb N K h.1 (q N) h.2.1 h.2.2 ε hε₀ hε₁
          else 0)) =ᶠ[atTop]
      (fun N : ℕ =>
        if h : 1 ≤ N ∧ 0 < q N ∧ q N < 1 then
          systemDeliveryProb N K (q N) h.2.1 h.2.2 ε hε₀ hε₁
        else 0) := by
    filter_upwards [hN_ev, hq₀, hq₁] with N h1 h2 h3
    split_ifs with h_if
    · exact (systemDeliveryProb_eq_mul_individual N K h1 (q N) h2 h3 ε hε₀ hε₁).symm
    · exact absurd ⟨h1, h2, h3⟩ h_if
  rw [theorem2SystemFormula_def]
  exact Tendsto.congr' hev (hrate.mul hind)

/-- **Remark 6** (lines 406–408): in the infinite-user limit $N \to \infty, q_N \to 0,
N q_N \to \lambda \ge 0$, the non-preemptive delivery probability $\widetilde{V}$ (Remark 3)
converges to the exact same $V_\infty$. -/
theorem tendsto_remark3IndividualFormula (K : ℕ) {q : ℕ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hNq : Tendsto (fun N : ℕ => (N : ℝ) * q N) atTop (𝓝 lam))
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Tendsto (fun N : ℕ => remark3IndividualFormula N K (q N) ε) atTop
      (𝓝 (theorem2IndividualFormula K lam ε)) := by
  have h1q_pos : Tendsto (fun N : ℕ => (1 + q N) ^ (N - 1)) atTop (𝓝 (Real.exp lam)) :=
    tendsto_one_add_pow_sub_one_exp hNq
  have hNq_neg : Tendsto (fun N : ℕ => (N : ℝ) * (-q N)) atTop (𝓝 (-lam)) := by
    simpa [mul_neg] using hNq.neg
  have h1q_neg_sub :
      Tendsto (fun N : ℕ => (1 - q N) ^ (N - 1)) atTop (𝓝 (Real.exp (-lam))) := by
    simpa [sub_eq_add_neg] using tendsto_one_add_pow_sub_one_exp hNq_neg
  have h1q_N1K :
      Tendsto (fun N : ℕ => (1 - q N) ^ ((N - 1) * K)) atTop
        (𝓝 (Real.exp (-(K : ℝ) * lam))) := by
    have h := h1q_neg_sub.pow K
    rw [exp_neg_mul_nat] at h
    simpa [pow_mul] using h
  have h1q_N1K1 :
      Tendsto (fun N : ℕ => (1 - q N) ^ ((N - 1) * (K + 1))) atTop
        (𝓝 (Real.exp (-(K + 1 : ℝ) * lam))) := by
    have h := h1q_neg_sub.pow (K + 1)
    rw [exp_neg_mul_nat_succ] at h
    simpa [pow_mul] using h
  have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
  have h1eu_ne : 1 - ε * Real.exp (-lam) ≠ 0 := by
    have hle1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : ε * Real.exp (-lam) ≤ ε * 1 := mul_le_mul_of_nonneg_left hle1 hε₀
    linarith
  have hterm1 :
      Tendsto
        (fun N : ℕ =>
          (1 - ε ^ (K + 1) * (1 - q N) ^ ((N - 1) * (K + 1))) /
            (1 - ε * (1 - q N) ^ (N - 1)))
        atTop
        (𝓝 ((1 - ε ^ (K + 1) * Real.exp (-(K + 1 : ℝ) * lam)) /
          (1 - ε * Real.exp (-lam)))) := by
    refine Tendsto.div ?_ ?_ h1eu_ne
    · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul h1q_N1K1)
    · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul h1q_neg_sub)
  have hterm2 :
      Tendsto
        (fun N : ℕ =>
          ((1 - (1 - q N) ^ (N - 1)) / (1 - ε * (1 - q N) ^ (N - 1))) *
            ((K : ℝ) - ε * (1 - q N) ^ (N - 1) *
              ((1 - (ε * (1 - q N) ^ (N - 1)) ^ K) / (1 - ε * (1 - q N) ^ (N - 1)))))
        atTop
        (𝓝 (((1 - Real.exp (-lam)) / (1 - ε * Real.exp (-lam))) *
          ((K : ℝ) - ε * Real.exp (-lam) *
            ((1 - (ε * Real.exp (-lam)) ^ K) / (1 - ε * Real.exp (-lam)))))) := by
    refine Tendsto.mul ?_ ?_
    · refine Tendsto.div (tendsto_const_nhds.sub h1q_neg_sub) ?_ h1eu_ne
      exact tendsto_const_nhds.sub (tendsto_const_nhds.mul h1q_neg_sub)
    · refine tendsto_const_nhds.sub ?_
      refine (tendsto_const_nhds.mul h1q_neg_sub).mul ?_
      refine Tendsto.div ?_ ?_ h1eu_ne
      · exact tendsto_const_nhds.sub ((tendsto_const_nhds.mul h1q_neg_sub).pow K)
      · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul h1q_neg_sub)
  have hfull :=
    ((tendsto_const_nhds (x := 1 - ε)).mul (h1q_N1K.div h1q_pos hexp_pos.ne')).mul
      (hterm1.add hterm2)
  have heq_lim :
      (1 - ε) * (Real.exp (-(K : ℝ) * lam) / Real.exp lam) *
          ((1 - ε ^ (K + 1) * Real.exp (-(K + 1 : ℝ) * lam)) /
              (1 - ε * Real.exp (-lam)) +
            ((1 - Real.exp (-lam)) / (1 - ε * Real.exp (-lam))) *
              ((K : ℝ) - ε * Real.exp (-lam) *
                ((1 - (ε * Real.exp (-lam)) ^ K) / (1 - ε * Real.exp (-lam))))) =
        theorem2IndividualFormula K lam ε := by
    rw [← limit_bracket_eq_theorem2 K lam ε h1eu_ne, mul_pow ε (Real.exp (-lam)) (K + 1),
      exp_neg_mul_nat_succ]
  rw [heq_lim] at hfull
  simpa only [remark3IndividualFormula_def, Pi.div_apply] using hfull

/-- **Remark 6**: convergence of the non-preemptive individual delivery probability
$\widetilde{V}$ to $V_\infty$. -/
theorem tendsto_nonPreemptiveIndividualProb (K : ℕ) {q : ℕ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hN_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ N)
    (hq₀ : ∀ᶠ N : ℕ in atTop, 0 < q N)
    (hq₁ : ∀ᶠ N : ℕ in atTop, q N < 1)
    (hNq : Tendsto (fun N : ℕ => (N : ℝ) * q N) atTop (𝓝 lam))
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Tendsto
      (fun N : ℕ =>
        if h : 1 ≤ N ∧ 0 < q N ∧ q N < 1 then
          nonPreemptiveIndividualProb N K h.1 (q N) h.2.1 h.2.2 ε hε₀ hε₁
        else 0)
      atTop (𝓝 (theorem2IndividualFormula K lam ε)) := by
  have hev : (fun N : ℕ => remark3IndividualFormula N K (q N) ε) =ᶠ[atTop]
      (fun N : ℕ =>
        if h : 1 ≤ N ∧ 0 < q N ∧ q N < 1 then
          nonPreemptiveIndividualProb N K h.1 (q N) h.2.1 h.2.2 ε hε₀ hε₁
        else 0) := by
    filter_upwards [hN_ev, hq₀, hq₁] with N h1 h2 h3
    split_ifs with h_if
    · exact (remark3_individual N K h1 (q N) h2 h3 ε hε₀ hε₁).symm
    · exact absurd ⟨h1, h2, h3⟩ h_if
  exact Tendsto.congr' hev (tendsto_remark3IndividualFormula K hlam hNq ε hε₀ hε₁)

/-- **Remark 6**: convergence of the non-preemptive system delivery probability
$\widetilde{W}$ to $W_\infty$. -/
theorem tendsto_nonPreemptiveSystemProb (K : ℕ) {q : ℕ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hN_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ N)
    (hq₀ : ∀ᶠ N : ℕ in atTop, 0 < q N)
    (hq₁ : ∀ᶠ N : ℕ in atTop, q N < 1)
    (hNq : Tendsto (fun N : ℕ => (N : ℝ) * q N) atTop (𝓝 lam))
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Tendsto
      (fun N : ℕ =>
        if h : 1 ≤ N ∧ 0 < q N ∧ q N < 1 then
          nonPreemptiveSystemProb N K (q N) h.2.1 h.2.2 ε hε₀ hε₁
        else 0)
      atTop (𝓝 (theorem2SystemFormula K lam ε)) := by
  have hq0 : Tendsto q atTop (𝓝 0) := tendsto_zero_of_tendsto_mul_atTop hNq
  have hrate : Tendsto (fun N : ℕ => (N : ℝ) * (q N / (1 + q N))) atTop (𝓝 lam) := by
    have heq : (fun N : ℕ => ((N : ℝ) * q N) / (1 + q N)) =
        (fun N : ℕ => (N : ℝ) * (q N / (1 + q N))) := by
      ext N; ring
    rw [← heq]
    have hdiv := hNq.div (tendsto_const_nhds.add hq0) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, div_one] at hdiv
    exact hdiv
  have hind := tendsto_nonPreemptiveIndividualProb K hlam hN_ev hq₀ hq₁ hNq ε hε₀ hε₁
  have hev :
      (fun N : ℕ =>
        ((N : ℝ) * (q N / (1 + q N))) *
          (if h : 1 ≤ N ∧ 0 < q N ∧ q N < 1 then
            nonPreemptiveIndividualProb N K h.1 (q N) h.2.1 h.2.2 ε hε₀ hε₁
          else 0)) =ᶠ[atTop]
      (fun N : ℕ =>
        if h : 1 ≤ N ∧ 0 < q N ∧ q N < 1 then
          nonPreemptiveSystemProb N K (q N) h.2.1 h.2.2 ε hε₀ hε₁
        else 0) := by
    filter_upwards [hN_ev, hq₀, hq₁] with N h1 h2 h3
    split_ifs with h_if
    · exact (nonPreemptiveSystemProb_eq_mul_individual N K h1 (q N) h2 h3 ε hε₀ hε₁).symm
    · exact absurd ⟨h1, h2, h3⟩ h_if
  rw [theorem2SystemFormula_def]
  exact Tendsto.congr' hev (hrate.mul hind)

end InfiniteUserLimit

section DirectPoissonModel

/-- Sample space of the direct infinite-user slotted ALOHA model (Section 4 & Appendix 2):
the first coordinate gives the i.i.d. $\mathrm{Poisson}(\lambda)$ arrival counts
$(\xi_n)_{n \in \mathbb{Z}}$, and the second coordinate gives the slot-noise indicators
$(Z_n)_{n \in \mathbb{N}}$. -/
abbrev InfiniteNetworkSample : Type :=
  (ℤ → ℕ) × (ℕ → Bool)

/-- Joint probability measure of i.i.d. $\mathrm{Poisson}(r)$ arrivals on $\mathbb{Z}$ and
independent Bernoulli slot noise with corruption probability $\varepsilon \in [0, 1)$. -/
def infiniteNetworkMeasure (r : ℝ≥0) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Measure InfiniteNetworkSample :=
  (Measure.infinitePi (fun _ : ℤ => poissonMeasure r)).prod (noiseProcessLaw ε hε₀ hε₁)

/-- Defining equation of `infiniteNetworkMeasure`. -/
theorem infiniteNetworkMeasure_def (r : ℝ≥0) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    infiniteNetworkMeasure r ε hε₀ hε₁ =
      (Measure.infinitePi (fun _ : ℤ => poissonMeasure r)).prod
        (noiseProcessLaw ε hε₀ hε₁) := by rfl

instance instIsProbabilityMeasureInfiniteNetworkMeasure (r : ℝ≥0) (ε : ℝ) (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1) : IsProbabilityMeasure (infiniteNetworkMeasure r ε hε₀ hε₁) := by
  rw [infiniteNetworkMeasure_def]
  infer_instance

/-- Event $F_i$ in the direct infinite-user Poisson model (Appendix 2, line 844): the tagged
message generated at time $n = 0$ is successfully transmitted (without collision) in slot
`i : ℕ`, meaning no other arrivals occur in slots `i - K, ..., i`. -/
def poissonMsgSuccess (K : ℕ) (i : ℕ) : Set InfiniteNetworkSample :=
  {ω | ∀ m : ℤ, (i : ℤ) - K ≤ m → m ≤ i → ω.1 m = 0}

/-- Defining equation of `poissonMsgSuccess`. -/
theorem poissonMsgSuccess_def (K : ℕ) (i : ℕ) :
    poissonMsgSuccess K i = {ω | ∀ m : ℤ, (i : ℤ) - K ≤ m → m ≤ i → ω.1 m = 0} := by rfl

theorem measurableSet_poissonMsgSuccess (K : ℕ) (i : ℕ) :
    MeasurableSet (poissonMsgSuccess K i) := by
  have heq : poissonMsgSuccess K i =
      ⋂ k ∈ (Finset.range (K + 1) : Set ℕ),
        (fun ω : InfiniteNetworkSample => ω.1 ((i : ℤ) - K + (k : ℤ))) ⁻¹' {0} := by
    ext ω
    simp only [poissonMsgSuccess_def, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_coe,
      Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h k hk => h ((i : ℤ) - K + k) (by omega) (by omega), fun h m hm1 hm2 => ?_⟩
    have hk := h (m - ((i : ℤ) - K)).toNat (by omega)
    have hadd : (i : ℤ) - K + ((m - ((i : ℤ) - K)).toNat : ℤ) = m := by omega
    rw [hadd] at hk
    exact hk
  rw [heq]
  exact MeasurableSet.biInter (Finset.range (K + 1)).countable_toSet fun k _ => by
    have hm : Measurable (fun ω : InfiniteNetworkSample => ω.1 ((i : ℤ) - K + (k : ℤ))) :=
      (measurable_pi_apply ((i : ℤ) - K + (k : ℤ))).comp measurable_fst
    exact hm (measurableSet_singleton 0)

/-- Interval contiguity of `poissonMsgSuccess K`: if `a ≤ m ≤ b ≤ K`, then
$F_a \cap F_b \subseteq F_m$. -/
theorem poissonMsgSuccess_inter_subset (K : ℕ) (a m b : ℕ)
    (ham : a ≤ m) (hmb : m ≤ b) (hbK : b ≤ K) :
    poissonMsgSuccess K a ∩ poissonMsgSuccess K b ⊆ poissonMsgSuccess K m := by
  rintro ω ⟨ha, hb⟩ t ht1 ht2
  by_cases hta : t ≤ (a : ℤ)
  · exact ha t (by omega) hta
  · exact hb t (by omega) (by omega)

/-- Event $F_i \cap D_i$ in the direct infinite-user Poisson model: the tagged message is
delivered to the BS in slot `i : ℕ`. -/
def poissonMsgDeliveredAt (K : ℕ) (i : ℕ) : Set InfiniteNetworkSample :=
  poissonMsgSuccess K i ∩ {ω | ω.2 i = true}

/-- Defining equation of `poissonMsgDeliveredAt`. -/
theorem poissonMsgDeliveredAt_def (K : ℕ) (i : ℕ) :
    poissonMsgDeliveredAt K i = poissonMsgSuccess K i ∩ {ω | ω.2 i = true} := by rfl

theorem measurableSet_poissonMsgDeliveredAt (K : ℕ) (i : ℕ) :
    MeasurableSet (poissonMsgDeliveredAt K i) := by
  rw [poissonMsgDeliveredAt_def]
  refine (measurableSet_poissonMsgSuccess K i).inter ?_
  have hm : Measurable (fun ω : InfiniteNetworkSample => ω.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact hm (measurableSet_singleton true)

/-- Event $\bigcup_{i=0}^K (F_i \cap D_i)$ in the direct infinite-user Poisson model: the tagged
message is delivered to the BS within the retransmission window `0, 1, ..., K`. -/
def poissonMsgDelivered (K : ℕ) : Set InfiniteNetworkSample :=
  ⋃ i ∈ Finset.range (K + 1), poissonMsgDeliveredAt K i

/-- Defining equation of `poissonMsgDelivered`. -/
theorem poissonMsgDelivered_def (K : ℕ) :
    poissonMsgDelivered K = ⋃ i ∈ Finset.range (K + 1), poissonMsgDeliveredAt K i := by rfl

theorem measurableSet_poissonMsgDelivered (K : ℕ) : MeasurableSet (poissonMsgDelivered K) := by
  rw [poissonMsgDelivered_def]
  exact MeasurableSet.biUnion (Finset.range (K + 1)).countable_toSet fun i _ =>
    measurableSet_poissonMsgDeliveredAt K i

/-- Individual delivery probability $V_\infty$ in the direct infinite-user Poisson model. -/
def poissonIndividualDeliveryProb (K : ℕ) (r : ℝ≥0) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : ℝ :=
  (infiniteNetworkMeasure r ε hε₀ hε₁).real (poissonMsgDelivered K)

/-- Defining equation of `poissonIndividualDeliveryProb`. -/
theorem poissonIndividualDeliveryProb_def (K : ℕ) (r : ℝ≥0) (ε : ℝ) (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1) :
    poissonIndividualDeliveryProb K r ε hε₀ hε₁ =
      (infiniteNetworkMeasure r ε hε₀ hε₁).real (poissonMsgDelivered K) := by rfl

/-- System delivery probability $W_\infty = \lambda V_\infty$ in the direct Poisson model. -/
def poissonSystemDeliveryProb (K : ℕ) (r : ℝ≥0) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : ℝ :=
  (r : ℝ) * poissonIndividualDeliveryProb K r ε hε₀ hε₁

/-- Defining equation of `poissonSystemDeliveryProb`. -/
theorem poissonSystemDeliveryProb_def (K : ℕ) (r : ℝ≥0) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    poissonSystemDeliveryProb K r ε hε₀ hε₁ =
      (r : ℝ) * poissonIndividualDeliveryProb K r ε hε₀ hε₁ := by rfl

/-- Joint probability in the direct Poisson model (Appendix 2, line 848 corrected): for
`a + j ≤ K`, $F_a \cap F_{a+j} = \{\xi_{-K+a} = 0, \dots, \xi_{a+j} = 0\}$ has probability
$\mathbf{P}(F_a \cap F_{a+j}) = e^{-\lambda(K + j + 1)}$ (independent of $a$). -/
theorem infiniteNetworkMeasure_real_poissonMsgSuccess_inter (K a j : ℕ) (haj : a + j ≤ K)
    (r : ℝ≥0) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (infiniteNetworkMeasure r ε hε₀ hε₁).real
      (poissonMsgSuccess K a ∩ poissonMsgSuccess K (a + j)) =
      Real.exp (-((K + j + 1 : ℕ) : ℝ) * r) := by
  let S : Finset ℤ :=
    (Finset.range (K + j + 1)).image (fun k : ℕ => (a : ℤ) - K + (k : ℤ))
  have hinj : Function.Injective (fun k : ℕ => (a : ℤ) - K + (k : ℤ)) := by
    intro k₁ k₂ h
    dsimp only at h
    have h' : (k₁ : ℤ) = (k₂ : ℤ) := by omega
    exact Nat.cast_injective h'
  have hcard : S.card = K + j + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hset :
      poissonMsgSuccess K a ∩ poissonMsgSuccess K (a + j) =
        ((S : Set ℤ).pi (fun _ => ({0} : Set ℕ))) ×ˢ Set.univ := by
    ext ⟨ξ, z⟩
    simp only [poissonMsgSuccess_def, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_pi, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_singleton_iff,
      Set.mem_univ, and_true, S]
    constructor
    · rintro ⟨ha, haj_s⟩ m ⟨k, hk, rfl⟩
      by_cases hka : (a : ℤ) - K + k ≤ a
      · exact ha ((a : ℤ) - K + k) (by omega) hka
      · exact haj_s ((a : ℤ) - K + k) (by omega) (by omega)
    · intro h
      refine ⟨fun m hm1 hm2 => h m ⟨(m - ((a : ℤ) - K)).toNat, by omega, by omega⟩,
        fun m hm1 hm2 => h m ⟨(m - ((a : ℤ) - K)).toNat, by omega, by omega⟩⟩
  rw [measureReal_def, hset, infiniteNetworkMeasure_def, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton 0), measure_univ, mul_one,
    Finset.prod_const, hcard, ENNReal.toReal_pow, ← measureReal_def,
    poissonMeasure_real_singleton r 0]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ← Real.exp_nat_mul]
  congr 1
  ring

/-- **Theorem 2** (`\label{T2}`, direct Poisson proof, Appendix 2): in the direct infinite-user
Poisson arrival model with rate $r \ge 0$ and noise $\varepsilon \in [0, 1)$, the individual
delivery probability equals $V_\infty$ (`\eqref{V_inf}`). -/
theorem theorem2_poisson_individual (K : ℕ) (r : ℝ≥0) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    poissonIndividualDeliveryProb K r ε hε₀ hε₁ = theorem2IndividualFormula K r ε := by
  let μ := infiniteNetworkMeasure r ε hε₀ hε₁
  have hr0 : 0 ≤ (r : ℝ) := r.2
  have h1eu_ne : 1 - ε * Real.exp (-r) ≠ 0 := by
    have hle1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : ε * Real.exp (-r) ≤ ε * 1 := mul_le_mul_of_nonneg_left hle1 hε₀
    linarith
  have hunion_eq :
      poissonMsgDelivered K =
        ⋃ i ∈ Finset.range (K + 1),
          (poissonMsgSuccess K i ∩ {ω : InfiniteNetworkSample | ω.2 i = true}) := by
    rw [poissonMsgDelivered_def]
    rfl
  have hnoise_factor : ∀ T : Finset ℕ, T ⊆ Finset.range (K + 1) → T.Nonempty →
      μ.real (⋂ i ∈ T, (poissonMsgSuccess K i ∩ {ω : InfiniteNetworkSample | ω.2 i = true})) =
        (1 - ε) ^ T.card * μ.real (⋂ i ∈ T, poissonMsgSuccess K i) := by
    intro T _ _
    let A : Set (ℤ → ℕ) := {ξ : ℤ → ℕ | ∀ i ∈ T, ∀ m : ℤ, (i : ℤ) - K ≤ m → m ≤ i → ξ m = 0}
    let G : Set (ℕ → Bool) := {z : ℕ → Bool | ∀ i ∈ T, z i = true}
    have h1 :
        (⋂ i ∈ T, (poissonMsgSuccess K i ∩ {ω : InfiniteNetworkSample | ω.2 i = true})) =
          A ×ˢ G := by
      ext ⟨ξ, z⟩
      simp only [Set.mem_iInter, poissonMsgSuccess_def, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_prod, A, G]
      exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
        fun ⟨h1, h2⟩ i hi => ⟨h1 i hi, h2 i hi⟩⟩
    have h2 : (⋂ i ∈ T, poissonMsgSuccess K i) = A ×ˢ Set.univ := by
      ext ⟨ξ, z⟩
      simp [poissonMsgSuccess_def, A]
    dsimp only [μ]
    rw [measureReal_def, measureReal_def, h1, h2, infiniteNetworkMeasure_def, Measure.prod_prod,
      Measure.prod_prod, measure_univ, mul_one, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, noiseProcessLaw_real_all_true ε hε₀ hε₁ T]
    ring
  rw [poissonIndividualDeliveryProb_def]
  change μ.real (poissonMsgDelivered K) = _
  rw [hunion_eq, measureReal_biUnion_interval_contiguous μ K ε
    (fun i => poissonMsgSuccess K i)
    (fun i => {ω : InfiniteNetworkSample | ω.2 i = true})
    (fun i _ => measurableSet_poissonMsgSuccess K i)
    (fun i _ => by
      have hm : Measurable (fun ω : InfiniteNetworkSample => ω.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      exact hm (measurableSet_singleton true))
    (fun a m b ham hmb hbK => poissonMsgSuccess_inter_subset K a m b ham hmb hbK)
    hnoise_factor]
  let E : ℝ := Real.exp (-r)
  have hsingle : ∀ i ∈ Finset.range (K + 1),
      μ.real (poissonMsgSuccess K i) = Real.exp (-(K + 1 : ℝ) * r) := by
    intro i hi
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hinter := infiniteNetworkMeasure_real_poissonMsgSuccess_inter K i 0 (by omega) r ε hε₀ hε₁
    change μ.real _ = _ at hinter
    simpa only [Nat.add_zero, Set.inter_self, Nat.cast_add, Nat.cast_one] using hinter
  have hpair : ∀ j ∈ Finset.Icc 1 K, ∀ i ∈ Finset.range (K + 1 - j),
      μ.real (poissonMsgSuccess K i ∩ poissonMsgSuccess K (i + j)) =
        Real.exp (-(K + 1 : ℝ) * r) * E ^ j := by
    intro j hj i hi
    have hijK : i + j ≤ K := by
      have := Finset.mem_range.mp hi
      omega
    have hinter := infiniteNetworkMeasure_real_poissonMsgSuccess_inter K i j hijK r ε hε₀ hε₁
    change μ.real _ = _ at hinter
    rw [hinter]
    dsimp only [E]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hsum_single :
      (∑ i ∈ Finset.range (K + 1), μ.real (poissonMsgSuccess K i)) =
        Real.exp (-(K + 1 : ℝ) * r) * (K + 1 : ℝ) := by
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  have hsum_double :
      (∑ j ∈ Finset.Icc 1 K, ε ^ (j - 1) *
        ∑ i ∈ Finset.range (K + 1 - j),
          μ.real (poissonMsgSuccess K i ∩ poissonMsgSuccess K (i + j))) =
        Real.exp (-(K + 1 : ℝ) * r) *
          (E * ∑ j ∈ Finset.Icc 1 K, ((K + 1 - j : ℕ) : ℝ) * (ε * E) ^ (j - 1)) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Finset.sum_congr rfl (hpair j hj), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hEj : E ^ j = E * E ^ (j - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
      simp [pow_succ, mul_comm]
    rw [hEj, mul_pow]
    ring
  rw [hsum_single, hsum_double]
  have hfactor :
      (1 - ε) * (Real.exp (-(K + 1 : ℝ) * r) * (K + 1 : ℝ)) -
        (1 - ε) ^ 2 * (Real.exp (-(K + 1 : ℝ) * r) *
          (E * ∑ j ∈ Finset.Icc 1 K, ((K + 1 - j : ℕ) : ℝ) * (ε * E) ^ (j - 1))) =
        (1 - ε) * Real.exp (-(K + 1 : ℝ) * r) *
          ((K + 1 : ℝ) -
            (1 - ε) * E * ∑ j ∈ Finset.Icc 1 K, ((K + 1 - j : ℕ) : ℝ) * (ε * E) ^ (j - 1)) := by
    ring
  have hεE_ne : ε * E ≠ 1 := by
    intro h
    apply h1eu_ne
    dsimp only [E] at h
    linarith
  rw [hfactor, remark3_bracket_induct E ε hεE_ne K, theorem2IndividualFormula_def]
  dsimp only [E]
  rw [pow_succ (ε * Real.exp (-r)) K]
  field_simp [h1eu_ne]
  ring

/-- **Theorem 2** (`\label{T2}`, direct Poisson proof): $W_\infty = \lambda V_\infty$. -/
theorem theorem2_poisson_system (K : ℕ) (r : ℝ≥0) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    poissonSystemDeliveryProb K r ε hε₀ hε₁ = theorem2SystemFormula K r ε := by
  rw [poissonSystemDeliveryProb_def, theorem2SystemFormula_def,
    theorem2_poisson_individual K r ε hε₀ hε₁]

/-- Equivalence between the $N \to \infty, N q_N \to r$ limit of the finite-user delivery
probability and the direct Poisson arrival delivery probability. -/
theorem tendsto_individualDeliveryProb_eq_poisson (K : ℕ) (r : ℝ≥0) {q : ℕ → ℝ}
    (hN_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ N)
    (hq₀ : ∀ᶠ N : ℕ in atTop, 0 < q N)
    (hq₁ : ∀ᶠ N : ℕ in atTop, q N < 1)
    (hNq : Tendsto (fun N : ℕ => (N : ℝ) * q N) atTop (𝓝 (r : ℝ)))
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Tendsto
      (fun N : ℕ =>
        if h : 1 ≤ N ∧ 0 < q N ∧ q N < 1 then
          individualDeliveryProb N K h.1 (q N) h.2.1 h.2.2 ε hε₀ hε₁
        else 0)
      atTop (𝓝 (poissonIndividualDeliveryProb K r ε hε₀ hε₁)) := by
  rw [theorem2_poisson_individual K r ε hε₀ hε₁]
  exact tendsto_individualDeliveryProb K r.2 hN_ev hq₀ hq₁ hNq ε hε₀ hε₁

end DirectPoissonModel

section CorollariesAndRemarks

/-- **Remark 4** (lines 393–400): for any $\lambda > 0$, the values of $K$ maximizing $W_\infty$
and $V_\infty$ coincide. -/
theorem remark4_same_maximizers (lam : ℝ) (hlam : 0 < lam) (ε : ℝ) (K₀ : ℕ) :
    IsMaxOn (fun K : ℕ => theorem2SystemFormula K lam ε) Set.univ K₀ ↔
      IsMaxOn (fun K : ℕ => theorem2IndividualFormula K lam ε) Set.univ K₀ := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left]
  refine forall_congr' fun K => ?_
  rw [theorem2SystemFormula_def, theorem2SystemFormula_def]
  exact ⟨fun h => le_of_mul_le_mul_left h hlam, fun h => mul_le_mul_of_nonneg_left h hlam.le⟩

/-- **Remark 4** (lines 393–400, direct Poisson model): for any arrival rate $r > 0$, the values of
$K$ maximizing $W_\infty$ and $V_\infty$ in the direct Poisson arrival model coincide. -/
theorem remark4_poisson_same_maximizers (r : ℝ≥0) (hr : 0 < r) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (K₀ : ℕ) :
    IsMaxOn (fun K : ℕ => poissonSystemDeliveryProb K r ε hε₀ hε₁) Set.univ K₀ ↔
      IsMaxOn (fun K : ℕ => poissonIndividualDeliveryProb K r ε hε₀ hε₁) Set.univ K₀ := by
  have hr_pos : (0 : ℝ) < r := hr
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left]
  refine forall_congr' fun K => ?_
  rw [poissonSystemDeliveryProb_def, poissonSystemDeliveryProb_def]
  exact ⟨fun h => le_of_mul_le_mul_left h hr_pos, fun h => mul_le_mul_of_nonneg_left h hr_pos.le⟩

/-- **Corollary 3** (lines 410–418): in a noiseless channel ($\varepsilon = 0$),
$$V_\infty = e^{-(K+1)\lambda}\left(1 + K(1 - e^{-\lambda})\right).$$ -/
theorem corollary3_individual (K : ℕ) (lam : ℝ) :
    theorem2IndividualFormula K lam 0 =
      Real.exp (-(K + 1 : ℝ) * lam) * (1 + (K : ℝ) * (1 - Real.exp (-lam))) := by
  rw [theorem2IndividualFormula_def]
  simp only [sub_zero, zero_mul, div_one, one_mul, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, not_false_eq_true, zero_pow]
  ring

/-- **Corollary 3** (lines 410–418): in a noiseless channel ($\varepsilon = 0$),
$$W_\infty = \lambda e^{-(K+1)\lambda}\left(1 + K(1 - e^{-\lambda})\right).$$ -/
theorem corollary3_system (K : ℕ) (lam : ℝ) :
    theorem2SystemFormula K lam 0 =
      lam * Real.exp (-(K + 1 : ℝ) * lam) * (1 + (K : ℝ) * (1 - Real.exp (-lam))) := by
  rw [theorem2SystemFormula_def, corollary3_individual]
  ring

/-- **Corollary 3** (lines 410–418, direct Poisson model): in a noiseless channel
($\varepsilon = 0$),
$$V_\infty = e^{-(K+1)r}\left(1 + K(1 - e^{-r})\right).$$ -/
theorem corollary3_poisson_individual (K : ℕ) (r : ℝ≥0) :
    poissonIndividualDeliveryProb K r 0 le_rfl zero_lt_one =
      Real.exp (-(K + 1 : ℝ) * r) * (1 + (K : ℝ) * (1 - Real.exp (-r))) := by
  rw [theorem2_poisson_individual K r 0 le_rfl zero_lt_one, corollary3_individual]

/-- **Corollary 3** (lines 410–418, direct Poisson model): in a noiseless channel
($\varepsilon = 0$),
$$W_\infty = r e^{-(K+1)r}\left(1 + K(1 - e^{-r})\right).$$ -/
theorem corollary3_poisson_system (K : ℕ) (r : ℝ≥0) :
    poissonSystemDeliveryProb K r 0 le_rfl zero_lt_one =
      (r : ℝ) * Real.exp (-(K + 1 : ℝ) * r) * (1 + (K : ℝ) * (1 - Real.exp (-r))) := by
  rw [poissonSystemDeliveryProb_def, corollary3_poisson_individual]
  ring

/-- **Corollary 4** (lines 422–424): for $\varepsilon = 0$ and $\lambda > 0$, $V_\infty$ is
strictly decreasing in $K \ge 0$. -/
theorem corollary4_strictAnti_individual (lam : ℝ) (hlam : 0 < lam) :
    StrictAnti (fun K : ℕ => theorem2IndividualFormula K lam 0) := by
  refine strictAnti_nat_of_succ_lt fun K => ?_
  rw [corollary3_individual (K + 1) lam, corollary3_individual K lam]
  set E : ℝ := Real.exp (-lam)
  have hE_pos : 0 < E := Real.exp_pos (-lam)
  have hE_lt1 : E < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mE_pos : 0 < 1 - E := by linarith
  have hexp_succ :
      Real.exp (-((K + 1 : ℕ) + 1 : ℝ) * lam) = Real.exp (-(K + 1 : ℝ) * lam) * E := by
    dsimp only [E]
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_succ]
  have hdiff :
      Real.exp (-(K + 1 : ℝ) * lam) * (1 + (K : ℝ) * (1 - E)) -
        Real.exp (-(K + 1 : ℝ) * lam) * E * (1 + ((K + 1 : ℕ) : ℝ) * (1 - E)) =
        Real.exp (-(K + 1 : ℝ) * lam) * ((K : ℝ) + 1) * (1 - E) ^ 2 := by
    push_cast
    ring
  have hpos : 0 < Real.exp (-(K + 1 : ℝ) * lam) * ((K : ℝ) + 1) * (1 - E) ^ 2 := by
    positivity
  linarith

/-- **Corollary 4** (lines 422–424): for $\varepsilon = 0$ and $\lambda > 0$, $W_\infty$ is
strictly decreasing in $K \ge 0$. -/
theorem corollary4_strictAnti_system (lam : ℝ) (hlam : 0 < lam) :
    StrictAnti (fun K : ℕ => theorem2SystemFormula K lam 0) := by
  intro K₁ K₂ hlt
  dsimp only
  rw [theorem2SystemFormula_def, theorem2SystemFormula_def]
  exact mul_lt_mul_of_pos_left (corollary4_strictAnti_individual lam hlam hlt) hlam

/-- **Corollary 4** (lines 422–424): for $\varepsilon = 0$ and $\lambda > 0$, both $V_\infty$ and
$W_\infty$ attain their maximum at $K = 0$. -/
theorem corollary4_max_at_zero (K : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    theorem2IndividualFormula K lam 0 ≤ theorem2IndividualFormula 0 lam 0 ∧
    theorem2SystemFormula K lam 0 ≤ theorem2SystemFormula 0 lam 0 := by
  have hind : theorem2IndividualFormula K lam 0 ≤ theorem2IndividualFormula 0 lam 0 :=
    (corollary4_strictAnti_individual lam hlam).antitone (Nat.zero_le K)
  refine ⟨hind, ?_⟩
  rw [theorem2SystemFormula_def, theorem2SystemFormula_def]
  exact mul_le_mul_of_nonneg_left hind hlam.le

end CorollariesAndRemarks

end Papers.arxiv_2507_12368
