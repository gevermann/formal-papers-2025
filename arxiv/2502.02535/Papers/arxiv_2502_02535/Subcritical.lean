module

/- Source paper attribution (adapted work):
Title: Criticality conditions in the Derrida-Retaux model with a random number of terms
Authors: Alexey Lotnikov, Anna Kotova
Source: arXiv:2502.02535 (v1), https://arxiv.org/abs/2502.02535
Journal: Zapiski Nauchnykh Seminarov POMI, 2024, Vol. 535, pp. 141-149
Copyright: Copyright (c) 2025 Alexey Lotnikov, Anna Kotova
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2502_02535.GeneratingFunctions

/-!
# Subcritical Regime of the Derrida–Retaux Model with a Random Number of Terms

This module formalizes the sufficient conditions for subcriticality ($Q = 0$) in the Derrida–Retaux
model with an almost-surely bounded random number of terms (`arXiv:2502.02535v1`, Section 2
Theorem 1(2) and Theorem 2(2), and Section 3.3):

1. **Bernoulli remainder and bounded-count generating-weight bound**:
   for $0 \le p < a$, $M \ge 1$, and $s \ge 1 + (M - 1) / a$, Bernoulli's inequality yields
   $(a - p)(M - 1) + a - a s^{a - p} \le 0$; for an almost-surely bounded count law $N \le M$ and
   $v \ge 0$, direct pointwise domination gives $\mathbb{E}[N v^N] \le M\,\mathbb{E}[v^N]$.
2. **One-step and $n$-step discriminant recurrence inequalities**:
   combining the generating-function and first-moment recurrences for
   `Papers.arxiv_2502_02535.derridaRetauxStep` yields the upper bound with remainder sum and, for
   $s \ge 1 + (M - 1) / a$, the multiplicative contraction bound
   $D_{n+1}(s, M) \le \frac{M G(F_n(s))}{F_n(s) s^a} D_n(s, M)$, preserving nonpositivity and
   strict negativity of `Papers.arxiv_2502_02535.derridaRetauxDiscr` along
   `Papers.arxiv_2502_02535.derridaRetauxLaw`.
3. **Comonotone covariance specialization and uniform mean bound**:
   specializing `Papers.arxiv_2502_02535.offspringMean_mul_pgf_le_pgfFirstMoment` (which
   establishes
   $\mathbb{E}[X s^X] \ge \mathbb{E}[X]\,\mathbb{E}[s^X]$ in general for any finite-mean law on
   $\mathbb{N}$ and $s \ge 1$) shows that $D(s, M) \le 0$ at $s \ge 1$ and $M > 1$ implies
   $\mathbb{E}[X] \le a / (M - 1)$.
4. **Subcritical vanishing of the free energy ($Q = 0$)**:
   under $\nu(\{0\}) = 0$, $\nu_{\mathbb{R}}((1, \infty)) > 0$, $N \le M$ almost surely, and
   integrability of $k \mapsto k s_0^k$ at $s_0 = 1 + (M - 1) / a$, $D_0(s_0, M) \le 0$ (in
   particular $D_0(s_0, M) < 0$) implies $Q = 0$, together with the deterministic-count reductions
   $\nu(\{m_0\}) = 1$ and $\nu = \delta_{m_0}$ for $m_0 > 1$ and an explicit non-constant random
   realization.

## Main declarations

- `Papers.arxiv_2502_02535.sub_mul_pow_nonpos_of_ge`: Bernoulli inequality remainder bound
  $((a - p)(M - 1) + a - a s^{a - p}) \le 0$ for $p < a$, $M \ge 1$, and $s \ge 1 + (M - 1) / a$.
- `Papers.arxiv_2502_02535.pgfFirstMoment_le_mul_pgf_of_ae_le`: direct upper bound
  $\mathrm{pgfFirstMoment}\;v\;\nu \le M\,G_\nu(v)$ from $m \le M$ almost everywhere and $v \ge 0$.
- `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxStep_le_add`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxStep_le`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxLaw_succ_le`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxLaw_nonpos_of_le_zero`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxLaw_neg_of_lt_zero`: one-step and
  $n$-step
  subcritical discriminant recurrence and sign propagation.
- `Papers.arxiv_2502_02535.offspringMean_derridaRetauxLaw_mul_pgf_le_pgfFirstMoment`,
  `Papers.arxiv_2502_02535.offspringMean_le_of_derridaRetauxDiscr_nonpos`: comonotone covariance
  bound on
  `Papers.arxiv_2502_02535.derridaRetauxLaw` and first-moment cap $\mathbb{E}[X] \le a / (M - 1)$
  from
  nonpositive discriminant.
- `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_nonpos`,
  `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_neg`,
  `derridaRetauxFreeEnergy_eq_zero_of_singleton_eq_one_of_derridaRetauxDiscr_neg`,
  `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_eq_zero_of_dirac_of_derridaRetauxDiscr_neg`:
  subcritical vanishing $Q = 0$ for almost-surely bounded and fixed summand counts.
- `Papers.arxiv_2502_02535.offspringMean_mul_pgf_lt_pgfFirstMoment_binaryOffspringMeasure`,
  `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_binaryOffspringMeasure_eq_zero`: strict
  comonotone
  covariance separation on a non-constant bounded count law and non-constant intended-domain
  subcritical realization.

## Source correspondence

`main.tex` (`arXiv:2502.02535v1`):

- Section 2, Theorem 1(2) (line 80):
  `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_neg` (and
  nonstrict
  variant `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_nonpos`).
- Section 2, Theorem 2(2) (lines 85–90):
  `derridaRetauxFreeEnergy_eq_zero_of_singleton_eq_one_of_derridaRetauxDiscr_neg`,
  `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_eq_zero_of_dirac_of_derridaRetauxDiscr_neg`.
- Section 3.3, Bernoulli bound (`\hypertarget{ineq:1}`, lines 276–291):
  `Papers.arxiv_2502_02535.sub_mul_pow_nonpos_of_ge`.
- Section 3.3, auxiliary bound $v G'(v) \le M G(v)$ (line 295):
  `Papers.arxiv_2502_02535.pgfFirstMoment_le_mul_pgf_of_ae_le`.
- Section 3.3, Eq. (7) (line 301) and Lemma 3 (lines 252–254, 259–260, 305–308):
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxStep_le_add`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxStep_le`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxLaw_succ_le`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxLaw_nonpos_of_le_zero`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxLaw_neg_of_lt_zero`.
- Section 3.3, Lemma 4 (lines 255–257, 310–332) and mean bound (lines 262–270):
  `Papers.arxiv_2502_02535.offspringMean_mul_pgf_le_pgfFirstMoment` (in `PgfMoments.lean` for
  general
  finite-mean laws and $s \ge 1$),
  `Papers.arxiv_2502_02535.offspringMean_derridaRetauxLaw_mul_pgf_le_pgfFirstMoment`,
  `Papers.arxiv_2502_02535.offspringMean_le_of_derridaRetauxDiscr_nonpos`.

## Formalization Notes

- In `main.tex` (`arXiv:2502.02535v1`), Section 3.3, lines 297–298,
  the derivation of $v G'(v) \le M G(v)$ writes the intermediate step
  $\mathbb{E}[N v^N] \le \mathbb{E}[N] \cdot \mathbb{E}[v^N]$; for $v > 1$ and non-constant $N$,
  Chebyshev's comonotone covariance inequality gives the strict reverse inequality
  $\mathbb{E}[N v^N] > \mathbb{E}[N] \cdot \mathbb{E}[v^N]$ (compare line 165, and see
  `Papers.arxiv_2502_02535.offspringMean_mul_pgf_lt_pgfFirstMoment_binaryOffspringMeasure`). The
  stated
  bound $v G'(v) = \mathbb{E}[N v^N] \le M\,\mathbb{E}[v^N] = M G(v)$ holds directly from $N \le M$
  almost surely and $v^N \ge 0$ (`Papers.arxiv_2502_02535.pgfFirstMoment_le_mul_pgf_of_ae_le`).
  In addition, on line 301 (Eq. (7)) the left-hand side is printed with $(\mathbb{E}[N] - 1)$ in
  place of $(M - 1)$ before concluding the $(M - 1)$ discriminant inequality on line 307;
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxStep_le_add` formalizes Eq. (7)
  directly for
  $D_{n+1}(s, M) = (M - 1) s F'_{n+1}(s) - a F_{n+1}(s)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2502_02535

open ProbabilityTheory

/-! ### 1. Bernoulli remainder and bounded-count generating-weight bound -/

section BernoulliAndBoundedPgf

/-- For $p < a$, $M \ge 1$, and $s \ge 1 + (M - 1) / a$, Bernoulli's inequality yields
`((a - p : ℕ) : ℝ) * (M - 1) + (a : ℝ) - (a : ℝ) * s ^ (a - p) ≤ 0`. -/
theorem sub_mul_pow_nonpos_of_ge {a p : ℕ} {M s : ℝ} (hp : p < a) (hM : 1 ≤ M)
    (hs : 1 + (M - 1) / (a : ℝ) ≤ s) :
    ((a - p : ℕ) : ℝ) * (M - 1) + (a : ℝ) - (a : ℝ) * s ^ (a - p) ≤ 0 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hp)
  have hdiv_nn : 0 ≤ (M - 1) / (a : ℝ) := div_nonneg (sub_nonneg.mpr hM) ha_pos.le
  have hs_ge_neg1 : -1 ≤ s := by linarith
  have hbern : 1 + ((a - p : ℕ) : ℝ) * (s - 1) ≤ s ^ (a - p) :=
    one_add_mul_sub_le_pow hs_ge_neg1 (a - p)
  have hsub : (M - 1) / (a : ℝ) ≤ s - 1 := by linarith
  have hle : 1 + ((a - p : ℕ) : ℝ) * ((M - 1) / (a : ℝ)) ≤ s ^ (a - p) :=
    (add_le_add_right (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)) 1).trans hbern
  have hmul : (a : ℝ) * (1 + ((a - p : ℕ) : ℝ) * ((M - 1) / (a : ℝ))) ≤
      (a : ℝ) * s ^ (a - p) :=
    mul_le_mul_of_nonneg_left hle ha_pos.le
  have hcancel : (a : ℝ) * (1 + ((a - p : ℕ) : ℝ) * ((M - 1) / (a : ℝ))) =
      ((a - p : ℕ) : ℝ) * (M - 1) + (a : ℝ) := by
    field_simp [ha_pos.ne']
    ring
  linarith

/-- For any measure $\nu$ on $\mathbb{N}$ supported on $m \le M$ almost everywhere and $v \ge 0$
with $m \mapsto v^m$ and $m \mapsto m v^m$ integrable,
$\mathrm{pgfFirstMoment}\;v\;\nu \le M \cdot G_\nu(v)$. -/
theorem pgfFirstMoment_le_mul_pgf_of_ae_le {ν : Measure ℕ} {v M : ℝ} (hv : 0 ≤ v)
    (hM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M) (hpow : Integrable (fun m : ℕ ↦ v ^ m) ν)
    (hmul : Integrable (fun m : ℕ ↦ (m : ℝ) * v ^ m) ν) :
    pgfFirstMoment v ν ≤ M * TauCeti.Probability.pgf id ν v := by
  rw [pgfFirstMoment_def, TauCeti.Probability.pgf_def, ← integral_const_mul]
  refine integral_mono_ae hmul (hpow.const_mul M) ?_
  filter_upwards [hM] with m hm
  exact mul_le_mul_of_nonneg_right hm (pow_nonneg hv (id m))

end BernoulliAndBoundedPgf

/-! ### 2. One-step and $n$-step discriminant recurrence inequalities -/

section DiscriminantRecurrence

/-- For a finite measure $\nu$ on $\mathbb{N}$ supported on $m \le M$ almost everywhere, a
probability measure $\mu$ on $\mathbb{N}$, $s \ge 1$, and $M \ge 1$ with $k \mapsto k s^k$
$\mu$-integrable, the one-step Derrida–Retaux discriminant satisfies the upper bound with boundary
remainder over $p \in \{0, \dots, a - 1\}$. -/
theorem derridaRetauxDiscr_derridaRetauxStep_le_add (a : ℕ) {ν μ : Measure ℕ}
    [IsFiniteMeasure ν] [IsProbabilityMeasure μ] {s M : ℝ} (hs : 1 ≤ s) (hM : 1 ≤ M)
    (hνM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M) (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ) :
    derridaRetauxDiscr a (derridaRetauxStep a ν μ) s M ≤
      (M * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
          (TauCeti.Probability.pgf id μ s * s ^ a)) *
        derridaRetauxDiscr a μ s M +
      ∑ p ∈ Finset.range a,
        (compoundRandomSumMeasure ν μ).real {p} *
          (((a - p : ℕ) : ℝ) * (M - 1) + (a : ℝ) - (a : ℝ) * s ^ (a - p)) /
            s ^ (a - p) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hμ_pow : Integrable (fun k : ℕ ↦ s ^ k) μ := integrable_pow_of_integrable_mul_pow hs hμ
  have hv_ge : 1 ≤ TauCeti.Probability.pgf id μ s := one_le_pgf_of_one_le hs hμ_pow
  have hv_pos : 0 < TauCeti.Probability.pgf id μ s := zero_lt_one.trans_le hv_ge
  have hν_pow : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m) ν :=
    integrable_pow_of_ae_le hv_pos.le hνM
  have hν_mul : Integrable (fun m : ℕ ↦ (m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ m) ν :=
    integrable_mul_pow_of_ae_le hv_pos.le hνM
  have hcomp_pow := integrable_pow_compoundRandomSumMeasure hs_pos.le hμ_pow hν_pow
  have hcomp_mul := integrable_mul_pow_compoundRandomSumMeasure hs hμ_pow hμ hν_mul
  have hν_bound : pgfFirstMoment (TauCeti.Probability.pgf id μ s) ν ≤
      M * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) :=
    pgfFirstMoment_le_mul_pgf_of_ae_le hv_pos.le hνM hν_pow hν_mul
  rw [derridaRetauxDiscr_def, pgfFirstMoment_derridaRetauxStep_eq a hs_pos hcomp_pow hcomp_mul,
    pgf_derridaRetauxStep_eq a hs_pos hcomp_pow,
    pgfFirstMoment_compoundRandomSumMeasure hs hμ_pow hμ hν_mul,
    pgf_compoundRandomSumMeasure_of_integrable hs_pos.le hμ_pow hν_pow, derridaRetauxDiscr_def]
  have hsum_eq :
      (M - 1) * (∑ p ∈ Finset.range a,
        (compoundRandomSumMeasure ν μ).real {p} * (((a : ℝ) - (p : ℝ)) / s ^ (a - p))) -
      (a : ℝ) * (∑ p ∈ Finset.range a,
        (compoundRandomSumMeasure ν μ).real {p} * (1 - 1 / s ^ (a - p))) =
      ∑ p ∈ Finset.range a,
        (compoundRandomSumMeasure ν μ).real {p} *
          (((a - p : ℕ) : ℝ) * (M - 1) + (a : ℝ) - (a : ℝ) * s ^ (a - p)) / s ^ (a - p) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpa : p ≤ a := (Finset.mem_range.mp hp).le
    have hsp : s ^ (a - p) ≠ 0 := (pow_pos hs_pos (a - p)).ne'
    rw [Nat.cast_sub hpa]
    field_simp [hsp]
    ring
  have hmain_le :
      (M - 1) * (pgfFirstMoment (TauCeti.Probability.pgf id μ s) ν /
          TauCeti.Probability.pgf id μ s * pgfFirstMoment s μ / s ^ a -
        (a : ℝ) * (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ a)) -
      (a : ℝ) * (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ a) ≤
      (M * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
          (TauCeti.Probability.pgf id μ s * s ^ a)) *
        ((M - 1) * pgfFirstMoment s μ - (a : ℝ) * TauCeti.Probability.pgf id μ s) := by
    have hstep1 :
        (M - 1) * (pgfFirstMoment (TauCeti.Probability.pgf id μ s) ν /
          TauCeti.Probability.pgf id μ s * pgfFirstMoment s μ / s ^ a) ≤
        (M - 1) * ((M * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s)) /
          TauCeti.Probability.pgf id μ s * pgfFirstMoment s μ / s ^ a) := by
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hM)
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hs_pos.le a)
      refine mul_le_mul_of_nonneg_right ?_ (pgfFirstMoment_nonneg hs_pos.le)
      exact div_le_div_of_nonneg_right hν_bound hv_pos.le
    have halg :
        (M - 1) * ((M * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s)) /
            TauCeti.Probability.pgf id μ s * pgfFirstMoment s μ / s ^ a -
          (a : ℝ) * (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ a)) -
        (a : ℝ) * (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ a) =
        (M * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
            (TauCeti.Probability.pgf id μ s * s ^ a)) *
          ((M - 1) * pgfFirstMoment s μ - (a : ℝ) * TauCeti.Probability.pgf id μ s) := by
      have hsa : s ^ a ≠ 0 := (pow_pos hs_pos a).ne'
      field_simp [hv_pos.ne', hsa]
      ring
    linarith
  linarith

/-- One-step multiplicative discriminant upper bound: for $a > 0$, a finite measure $\nu$ on
$\mathbb{N}$ supported on $m \le M$ almost everywhere, a probability measure $\mu$ on $\mathbb{N}$,
$M \ge 1$, and $s \ge 1 + (M - 1) / a$ with $k \mapsto k s^k$ $\mu$-integrable,
$D_{\mathrm{step}}(s, M) \le \frac{M G_\nu(G_\mu(s))}{G_\mu(s) s^a} D_\mu(s, M)$. -/
theorem derridaRetauxDiscr_derridaRetauxStep_le (a : ℕ) (ha : 0 < a) {ν μ : Measure ℕ}
    [IsFiniteMeasure ν] [IsProbabilityMeasure μ] {s M : ℝ} (hM : 1 ≤ M)
    (hνM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M) (hs : 1 + (M - 1) / (a : ℝ) ≤ s)
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ) :
    derridaRetauxDiscr a (derridaRetauxStep a ν μ) s M ≤
      (M * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
          (TauCeti.Probability.pgf id μ s * s ^ a)) *
        derridaRetauxDiscr a μ s M := by
  have hdiv_nn : 0 ≤ (M - 1) / (a : ℝ) :=
    div_nonneg (sub_nonneg.mpr hM) (Nat.cast_pos.mpr ha).le
  have hs1 : 1 ≤ s := by linarith
  have hadd := derridaRetauxDiscr_derridaRetauxStep_le_add a hs1 hM hνM hμ
  have hrem_nonpos :
      ∑ p ∈ Finset.range a,
        (compoundRandomSumMeasure ν μ).real {p} *
          (((a - p : ℕ) : ℝ) * (M - 1) + (a : ℝ) - (a : ℝ) * s ^ (a - p)) /
            s ^ (a - p) ≤ 0 := by
    refine Finset.sum_nonpos fun p hp ↦ ?_
    have hterm := sub_mul_pow_nonpos_of_ge (Finset.mem_range.mp hp) hM hs
    have hnum : (compoundRandomSumMeasure ν μ).real {p} *
        (((a - p : ℕ) : ℝ) * (M - 1) + (a : ℝ) - (a : ℝ) * s ^ (a - p)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hterm
    exact div_nonpos_of_nonpos_of_nonneg hnum (pow_nonneg (zero_le_one.trans hs1) (a - p))
  linarith

/-- Step-$n$ multiplicative discriminant upper bound along
`Papers.arxiv_2502_02535.derridaRetauxLaw` for
$a > 0$, probability laws $\mu_0, \nu$ on $\mathbb{N}$ with $m \le M$ $\nu$-almost everywhere,
$M \ge 1$, $s \ge 1 + (M - 1) / a$, and $k \mapsto k s^k$ $\mu_0$-integrable. -/
theorem derridaRetauxDiscr_derridaRetauxLaw_succ_le (a : ℕ) (ha : 0 < a) {μ₀ ν : Measure ℕ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] {s M : ℝ} (hM : 1 ≤ M)
    (hνM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M) (hs : 1 + (M - 1) / (a : ℝ) ≤ s)
    (hμ₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ₀) (n : ℕ) :
    derridaRetauxDiscr a (derridaRetauxLaw a μ₀ ν (n + 1)) s M ≤
      (M * TauCeti.Probability.pgf id ν
          (TauCeti.Probability.pgf id (derridaRetauxLaw a μ₀ ν n) s) /
        (TauCeti.Probability.pgf id (derridaRetauxLaw a μ₀ ν n) s * s ^ a)) *
      derridaRetauxDiscr a (derridaRetauxLaw a μ₀ ν n) s M := by
  have hdiv_nn : 0 ≤ (M - 1) / (a : ℝ) :=
    div_nonneg (sub_nonneg.mpr hM) (Nat.cast_pos.mpr ha).le
  have hs1 : 1 ≤ s := by linarith
  rw [derridaRetauxLaw_succ]
  exact derridaRetauxDiscr_derridaRetauxStep_le a ha hM hνM hs
    (integrable_mul_pow_derridaRetauxLaw_of_ae_le a hs1 hνM hμ₀ n)

private lemma prefactor_derridaRetauxLaw_pos (a : ℕ) {μ₀ ν : Measure ℕ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] {s M : ℝ} (hs1 : 1 ≤ s) (hM : 1 ≤ M)
    (hνM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M)
    (hμ₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ₀) (n : ℕ) :
    0 < M * TauCeti.Probability.pgf id ν
        (TauCeti.Probability.pgf id (derridaRetauxLaw a μ₀ ν n) s) /
      (TauCeti.Probability.pgf id (derridaRetauxLaw a μ₀ ν n) s * s ^ a) := by
  have hμn_mul := integrable_mul_pow_derridaRetauxLaw_of_ae_le a hs1 hνM hμ₀ n
  have hμn_pow := integrable_pow_of_integrable_mul_pow hs1 hμn_mul
  have hv_ge : 1 ≤ TauCeti.Probability.pgf id (derridaRetauxLaw a μ₀ ν n) s :=
    one_le_pgf_of_one_le hs1 hμn_pow
  have hν_pow := integrable_pow_of_ae_le (zero_le_one.trans hv_ge) hνM
  have hG_ge : 1 ≤ TauCeti.Probability.pgf id ν
      (TauCeti.Probability.pgf id (derridaRetauxLaw a μ₀ ν n) s) :=
    one_le_pgf_of_one_le hv_ge hν_pow
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hv_pos : 0 < TauCeti.Probability.pgf id (derridaRetauxLaw a μ₀ ν n) s :=
    zero_lt_one.trans_le hv_ge
  have hG_pos : 0 < TauCeti.Probability.pgf id ν
      (TauCeti.Probability.pgf id (derridaRetauxLaw a μ₀ ν n) s) :=
    zero_lt_one.trans_le hG_ge
  have hsa_pos : 0 < s ^ a := pow_pos (zero_lt_one.trans_le hs1) a
  positivity

/-- Propagation of nonpositive discriminant along `Papers.arxiv_2502_02535.derridaRetauxLaw`: if
$D_0(s, M) \le 0$ for $s \ge 1 + (M - 1) / a$ with $a > 0$, $M \ge 1$, $m \le M$ $\nu$-almost
everywhere, and $k \mapsto k s^k$ $\mu_0$-integrable, then $D_n(s, M) \le 0$ for every
$n \in \mathbb{N}$. -/
theorem derridaRetauxDiscr_derridaRetauxLaw_nonpos_of_le_zero (a : ℕ) (ha : 0 < a)
    {μ₀ ν : Measure ℕ} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] {s M : ℝ}
    (hM : 1 ≤ M) (hνM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M) (hs : 1 + (M - 1) / (a : ℝ) ≤ s)
    (hμ₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ₀)
    (hD0 : derridaRetauxDiscr a μ₀ s M ≤ 0) (n : ℕ) :
    derridaRetauxDiscr a (derridaRetauxLaw a μ₀ ν n) s M ≤ 0 := by
  have hdiv_nn : 0 ≤ (M - 1) / (a : ℝ) :=
    div_nonneg (sub_nonneg.mpr hM) (Nat.cast_pos.mpr ha).le
  have hs1 : 1 ≤ s := by linarith
  induction n with
  | zero =>
    rw [derridaRetauxLaw_zero]
    exact hD0
  | succ n ih =>
    exact (derridaRetauxDiscr_derridaRetauxLaw_succ_le a ha hM hνM hs hμ₀ n).trans
      (mul_nonpos_of_nonneg_of_nonpos
        (prefactor_derridaRetauxLaw_pos a hs1 hM hνM hμ₀ n).le ih)

/-- Propagation of strictly negative discriminant along
`Papers.arxiv_2502_02535.derridaRetauxLaw`: if
$D_0(s, M) < 0$ for $s \ge 1 + (M - 1) / a$ with $a > 0$, $M \ge 1$, $m \le M$ $\nu$-almost
everywhere, and $k \mapsto k s^k$ $\mu_0$-integrable, then $D_n(s, M) < 0$ for every
$n \in \mathbb{N}$. -/
theorem derridaRetauxDiscr_derridaRetauxLaw_neg_of_lt_zero (a : ℕ) (ha : 0 < a)
    {μ₀ ν : Measure ℕ} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] {s M : ℝ}
    (hM : 1 ≤ M) (hνM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M) (hs : 1 + (M - 1) / (a : ℝ) ≤ s)
    (hμ₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ₀)
    (hD0 : derridaRetauxDiscr a μ₀ s M < 0) (n : ℕ) :
    derridaRetauxDiscr a (derridaRetauxLaw a μ₀ ν n) s M < 0 := by
  have hdiv_nn : 0 ≤ (M - 1) / (a : ℝ) :=
    div_nonneg (sub_nonneg.mpr hM) (Nat.cast_pos.mpr ha).le
  have hs1 : 1 ≤ s := by linarith
  induction n with
  | zero =>
    rw [derridaRetauxLaw_zero]
    exact hD0
  | succ n ih =>
    exact (derridaRetauxDiscr_derridaRetauxLaw_succ_le a ha hM hνM hs hμ₀ n).trans_lt
      (mul_neg_of_pos_of_neg (prefactor_derridaRetauxLaw_pos a hs1 hM hνM hμ₀ n) ih)

end DiscriminantRecurrence

/-! ### 3. Comonotone covariance specialization and first-moment bound -/

section ComonotoneAndMeanBound

/-- Comonotone covariance lower bound along `Papers.arxiv_2502_02535.derridaRetauxLaw`: for
probability
laws $\mu_0, \nu$ on $\mathbb{N}$ with $m \le M$ $\nu$-almost everywhere, $s \ge 1$, and
$k \mapsto k s^k$ $\mu_0$-integrable, every step $n \in \mathbb{N}$ satisfies
$\mathbb{E}[X_n]\,\mathbb{E}[s^{X_n}] \le \mathbb{E}[X_n s^{X_n}]$. -/
theorem offspringMean_derridaRetauxLaw_mul_pgf_le_pgfFirstMoment (a : ℕ) {μ₀ ν : Measure ℕ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] {s M : ℝ} (hs : 1 ≤ s)
    (hM : ∀ᵐ m : ℕ ∂ν, (m : ℝ) ≤ M)
    (hμ₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ₀) (n : ℕ) :
    offspringMean (derridaRetauxLaw a μ₀ ν n) *
        TauCeti.Probability.pgf id (derridaRetauxLaw a μ₀ ν n) s ≤
      pgfFirstMoment s (derridaRetauxLaw a μ₀ ν n) := by
  have hmul := integrable_mul_pow_derridaRetauxLaw_of_ae_le a hs hM hμ₀ n
  have hpow := integrable_pow_of_integrable_mul_pow hs hmul
  have hfin : HasFiniteOffspringMean (derridaRetauxLaw a μ₀ ν n) :=
    (hasFiniteOffspringMean_iff _).mpr
      ⟨inferInstance, integrable_natCast_of_integrable_mul_pow hs hmul⟩
  exact offspringMean_mul_pgf_le_pgfFirstMoment (hμ := hfin) hs hpow hmul

/-- For a probability measure $\mu$ on $\mathbb{N}$, $s \ge 1$, and $M > 1$ with
$k \mapsto k s^k$ $\mu$-integrable, nonpositivity $D_\mu(s, M) \le 0$ implies the first-moment
bound `offspringMean μ ≤ (a : ℝ) / (M - 1)`. -/
theorem offspringMean_le_of_derridaRetauxDiscr_nonpos {a : ℕ} {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {s M : ℝ} (hs : 1 ≤ s) (hM : 1 < M)
    (hmul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ)
    (hD : derridaRetauxDiscr a μ s M ≤ 0) :
    offspringMean μ ≤ (a : ℝ) / (M - 1) := by
  have hpow := integrable_pow_of_integrable_mul_pow hs hmul
  have hfin : HasFiniteOffspringMean μ :=
    (hasFiniteOffspringMean_iff μ).mpr
      ⟨inferInstance, integrable_natCast_of_integrable_mul_pow hs hmul⟩
  have hcov := offspringMean_mul_pgf_le_pgfFirstMoment (hμ := hfin) hs hpow hmul
  have hv_pos : 0 < TauCeti.Probability.pgf id μ s :=
    zero_lt_one.trans_le (one_le_pgf_of_one_le hs hpow)
  have hM_sub : 0 < M - 1 := sub_pos.mpr hM
  rw [derridaRetauxDiscr_def] at hD
  have hmul_le :
      ((M - 1) * offspringMean μ) * TauCeti.Probability.pgf id μ s ≤
        (a : ℝ) * TauCeti.Probability.pgf id μ s := by
    calc
      ((M - 1) * offspringMean μ) * TauCeti.Probability.pgf id μ s
          = (M - 1) * (offspringMean μ * TauCeti.Probability.pgf id μ s) := by ring
      _ ≤ (M - 1) * pgfFirstMoment s μ := mul_le_mul_of_nonneg_left hcov hM_sub.le
      _ ≤ (a : ℝ) * TauCeti.Probability.pgf id μ s := by linarith
  have hmean_mul : (M - 1) * offspringMean μ ≤ (a : ℝ) :=
    le_of_mul_le_mul_right hmul_le hv_pos
  exact (le_div_iff₀ hM_sub).mpr (by linarith)

end ComonotoneAndMeanBound

/-! ### 4. Subcritical free energy vanishing and intended-domain realizations -/

section SubcriticalRegime

/-- Subcritical vanishing of the Derrida–Retaux free energy under nonpositive initial discriminant:
for $a > 0$, probability laws $\mu_0, \nu$ on $\mathbb{N}$ with $\nu(\{0\}) = 0$,
$\nu_{\mathbb{R}}((1, \infty)) > 0$, $k \le M$ $\nu$-almost everywhere, integrability of
$k \mapsto k (1 + (M - 1) / a)^k$ under $\mu_0$, and
$D_0(1 + (M - 1) / a, M) \le 0$, one has `derridaRetauxFreeEnergy a μ₀ ν = 0`. -/
theorem derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_nonpos (a : ℕ) (ha : 0 < a)
    (μ₀ ν : Measure ℕ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1)) {M : ℝ}
    (hM : ∀ᵐ k : ℕ ∂ν, (k : ℝ) ≤ M)
    (hμ₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * (1 + (M - 1) / (a : ℝ)) ^ k) μ₀)
    (hD0 : derridaRetauxDiscr a μ₀ (1 + (M - 1) / (a : ℝ)) M ≤ 0) :
    derridaRetauxFreeEnergy a μ₀ ν = 0 := by
  have hM1 : 1 < M := one_lt_bound_of_singleton_zero_eq_zero_of_ae_le hν1 hM
  have hmν : 1 < offspringMean ν :=
    one_lt_offspringMean_of_singleton_zero_eq_zero (hν := hasFiniteOffspringMean_of_ae_le hM)
      hν0 hν1
  let s₀ : ℝ := 1 + (M - 1) / (a : ℝ)
  have hs0_gt1 : 1 < s₀ := lt_add_of_pos_right 1 (div_pos (sub_pos.mpr hM1) (Nat.cast_pos.mpr ha))
  refine derridaRetauxFreeEnergy_eq_zero_of_bddAbove a μ₀ ν hmν
    ⟨(a : ℝ) / (M - 1), Set.forall_mem_range.mpr fun n ↦ ?_⟩
  exact offspringMean_le_of_derridaRetauxDiscr_nonpos hs0_gt1.le hM1
    (integrable_mul_pow_derridaRetauxLaw_of_ae_le a hs0_gt1.le hM hμ₀ n)
    (derridaRetauxDiscr_derridaRetauxLaw_nonpos_of_le_zero a ha hM1.le hM le_rfl hμ₀ hD0 n)

/-- Subcriticality criterion for the Derrida–Retaux model with an almost-surely bounded random
number of terms: for $a > 0$, probability laws $\mu_0, \nu$ on $\mathbb{N}$ with $\nu(\{0\}) = 0$,
$\nu_{\mathbb{R}}((1, \infty)) > 0$, $k \le M$ $\nu$-almost everywhere, integrability of
$k \mapsto k (1 + (M - 1) / a)^k$ under $\mu_0$, and
$D_0(1 + (M - 1) / a, M) < 0$, one has `derridaRetauxFreeEnergy a μ₀ ν = 0`. -/
theorem derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_neg (a : ℕ) (ha : 0 < a)
    (μ₀ ν : Measure ℕ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1)) {M : ℝ}
    (hM : ∀ᵐ k : ℕ ∂ν, (k : ℝ) ≤ M)
    (hμ₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * (1 + (M - 1) / (a : ℝ)) ^ k) μ₀)
    (hD0 : derridaRetauxDiscr a μ₀ (1 + (M - 1) / (a : ℝ)) M < 0) :
    derridaRetauxFreeEnergy a μ₀ ν = 0 :=
  derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_nonpos a ha μ₀ ν hν0 hν1 hM hμ₀ hD0.le

/-- Subcriticality criterion for the Derrida–Retaux model when the summand count is almost surely
constant ($\nu(\{m_0\}) = 1$ with $m_0 > 1$): if $a > 0$, $k \mapsto k (1 + (m_0 - 1) / a)^k$ is
$\mu_0$-integrable, and $D_0(1 + (m_0 - 1) / a, m_0) < 0$, then
`derridaRetauxFreeEnergy a μ₀ ν = 0`. -/
theorem derridaRetauxFreeEnergy_eq_zero_of_singleton_eq_one_of_derridaRetauxDiscr_neg
    (a m₀ : ℕ) (ha : 0 < a) (hm0 : 1 < m₀) (μ₀ ν : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] (hν : ν {m₀} = 1)
    (hμ₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * (1 + ((m₀ : ℝ) - 1) / (a : ℝ)) ^ k) μ₀)
    (hD0 : derridaRetauxDiscr a μ₀ (1 + ((m₀ : ℝ) - 1) / (a : ℝ)) (m₀ : ℝ) < 0) :
    derridaRetauxFreeEnergy a μ₀ ν = 0 := by
  have hcompl : ν ({m₀} : Set ℕ)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton m₀)).mpr hν
  have h0_ne : (0 : ℕ) ≠ m₀ := (Nat.zero_lt_of_lt hm0).ne
  have hν0 : ν {0} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr h0_ne) hcompl
  have hν1 : 0 < ν.real (Set.Ioi 1) := by
    have h1 : (1 : ℝ) = ν.real {m₀} := by simp [Measure.real, hν]
    have hle : ν.real {m₀} ≤ ν.real (Set.Ioi 1) :=
      measureReal_mono (Set.singleton_subset_iff.mpr hm0)
    linarith
  have hM : ∀ᵐ k : ℕ ∂ν, (k : ℝ) ≤ (m₀ : ℝ) := by
    filter_upwards [mem_ae_iff.mpr hcompl] with k hk
    rw [Set.mem_singleton_iff.mp hk]
  exact derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_neg a ha μ₀ ν hν0 hν1 hM hμ₀ hD0

/-- Deterministic-count specialization to `Measure.dirac m₀` ($m_0 > 1$): if $a > 0$,
$k \mapsto k (1 + (m_0 - 1) / a)^k$ is $\mu_0$-integrable, and
$D_0(1 + (m_0 - 1) / a, m_0) < 0$, then
`derridaRetauxFreeEnergy a μ₀ (Measure.dirac m₀) = 0`. -/
theorem derridaRetauxFreeEnergy_eq_zero_of_dirac_of_derridaRetauxDiscr_neg
    (a m₀ : ℕ) (ha : 0 < a) (hm0 : 1 < m₀) (μ₀ : Measure ℕ) [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * (1 + ((m₀ : ℝ) - 1) / (a : ℝ)) ^ k) μ₀)
    (hD0 : derridaRetauxDiscr a μ₀ (1 + ((m₀ : ℝ) - 1) / (a : ℝ)) (m₀ : ℝ) < 0) :
    derridaRetauxFreeEnergy a μ₀ (Measure.dirac m₀) = 0 :=
  derridaRetauxFreeEnergy_eq_zero_of_singleton_eq_one_of_derridaRetauxDiscr_neg
    a m₀ ha hm0 μ₀ (Measure.dirac m₀) (Measure.dirac_apply_of_mem (Set.mem_singleton m₀)) hμ₀ hD0

private lemma integral_binaryOffspringMeasure_apply {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂binaryOffspringMeasure p₀ p₁ p₂ = p₀ * f 0 + p₁ * f 1 + p₂ * f 2 := by
  have hi0 : Integrable f (ENNReal.ofReal p₀ • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable f (ENNReal.ofReal p₁ • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal p₂ • Measure.dirac 2) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [binaryOffspringMeasure_def, integral_add_measure (hi0.add_measure hi1) hi2,
    integral_add_measure hi0 hi1]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp₁,
    ENNReal.toReal_ofReal hp₂]

private lemma ae_le_two_binaryOffspringMeasure (p₀ p₁ p₂ : ℝ) :
    ∀ᵐ k : ℕ ∂binaryOffspringMeasure p₀ p₁ p₂, (k : ℝ) ≤ 2 := by
  rw [ae_iff]
  have hsub : {k : ℕ | ¬ (k : ℝ) ≤ 2} ⊆ ({0, 1, 2} : Set ℕ)ᶜ := fun k hk hmem ↦ by
    rcases hmem with rfl | rfl | rfl <;> norm_num at hk
  refine measure_mono_null hsub ?_
  rw [binaryOffspringMeasure_apply]
  simp

/-- On the non-constant bounded count law $\nu = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ at
$v = \frac{5}{4} > 1$, $\mathbb{E}[N]\,\mathbb{E}[v^N] < \mathbb{E}[N v^N] \le 2\,\mathbb{E}[v^N]$
holds strictly (witnessing that $\mathbb{E}[N v^N] \le \mathbb{E}[N]\,\mathbb{E}[v^N]$ fails for
non-constant $N$ and $v > 1$). -/
theorem offspringMean_mul_pgf_lt_pgfFirstMoment_binaryOffspringMeasure :
    offspringMean (binaryOffspringMeasure 0 (1 / 2) (1 / 2)) *
        TauCeti.Probability.pgf id (binaryOffspringMeasure 0 (1 / 2) (1 / 2)) (5 / 4) <
      pgfFirstMoment (5 / 4) (binaryOffspringMeasure 0 (1 / 2) (1 / 2)) ∧
      pgfFirstMoment (5 / 4) (binaryOffspringMeasure 0 (1 / 2) (1 / 2)) ≤
        2 * TauCeti.Probability.pgf id (binaryOffspringMeasure 0 (1 / 2) (1 / 2)) (5 / 4) := by
  have hp0 : (0 : ℝ) ≤ 0 := le_rfl
  have hp1 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [offspringMean_binaryOffspringMeasure hp0 hp1 hp1,
    pgf_binaryOffspringMeasure hp0 hp1 hp1 (5 / 4), pgfFirstMoment_def,
    integral_binaryOffspringMeasure_apply hp0 hp1 hp1]
  norm_num

/-- Non-constant intended-domain realization of the subcritical theorem: for tax $a = 1$,
initial law $\mu_0 = \frac{3}{4}\delta_0 + \frac{1}{4}\delta_1$, and random count law
$\nu = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$, all hypotheses of
`Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_neg` hold with $M =
2$ and
`derridaRetauxFreeEnergy 1 μ₀ ν = 0`. -/
theorem derridaRetauxFreeEnergy_binaryOffspringMeasure_eq_zero :
    derridaRetauxFreeEnergy 1 (binaryOffspringMeasure (3 / 4) (1 / 4) 0)
      (binaryOffspringMeasure 0 (1 / 2) (1 / 2)) = 0 := by
  let μ₀ := binaryOffspringMeasure (3 / 4) (1 / 4) 0
  let ν := binaryOffspringMeasure 0 (1 / 2) (1 / 2)
  have hprobμ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hprobν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hν0 : ν {0} = 0 := by
    dsimp [ν]
    rw [binaryOffspringMeasure_apply]
    simp
  have hν1 : 0 < ν.real (Set.Ioi 1) := by
    have h2 : ν {2} ≤ ν (Set.Ioi 1) :=
      measure_mono (Set.singleton_subset_iff.mpr (by decide : (1 : ℕ) < 2))
    have hν2 : ν {2} = ENNReal.ofReal (1 / 2) := by
      dsimp [ν]
      rw [binaryOffspringMeasure_apply]
      simp
    have hpos : 0 < ν (Set.Ioi 1) :=
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).trans_le (hν2 ▸ h2)
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top ν _)
  have hM : ∀ᵐ k : ℕ ∂ν, (k : ℝ) ≤ 2 := ae_le_two_binaryOffspringMeasure 0 (1 / 2) (1 / 2)
  have hμ₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * (1 + (2 - 1) / ((1 : ℕ) : ℝ)) ^ k) μ₀ :=
    integrable_mul_pow_of_ae_le (by norm_num)
      (ae_le_two_binaryOffspringMeasure (3 / 4) (1 / 4) 0)
  have hD0 : derridaRetauxDiscr 1 μ₀ (1 + (2 - 1) / ((1 : ℕ) : ℝ)) 2 < 0 := by
    rw [derridaRetauxDiscr_def, pgfFirstMoment_def,
      integral_binaryOffspringMeasure_apply (by norm_num) (by norm_num) le_rfl,
      pgf_binaryOffspringMeasure (by norm_num) (by norm_num) le_rfl]
    norm_num
  exact @derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_neg 1 Nat.one_pos μ₀ ν hprobμ hprobν
    hν0 hν1 2 hM hμ₀ hD0

end SubcriticalRegime

end Papers.arxiv_2502_02535
