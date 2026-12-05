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

public import PaperLib.Probability.BranchingProcess.Semigroup
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Probability Generating Function Moments, Derivatives, and Compound Composition

This module develops the $s \ge 0$ and $s \ge 1$ integrability, continuity, differentiability,
compound-composition, and $L^1$ comonotone covariance infrastructure for probability generating
functions `TauCeti.Probability.pgf` on `Measure ℕ`, supporting the Derrida–Retaux criticality
formalization (`arXiv:2502.02535v1`):

1. **First-moment generating weight and integrability transfers**:
   `Papers.arxiv_2502_02535.pgfFirstMoment` ($s F_\mu'(s) = \int_{\mathbb{N}} k
   s^k\,\mathrm{d}\mu(k)$),
   values at $0$ and $1$, nonnegativity for $s \ge 0$, downward monotonicity of power and weighted
   power integrability, and strict-domination integrability $k s^k$ from $s_0^k$ for
   $0 \le s < s_0$.
2. **Positivity, strict monotonicity, continuity, and calculus derivatives of `pgf`**:
   lower bound $1 \le G_\mu(s)$ for $s \ge 1$, strict monotonicity when $\mu(\{0\}) < 1$,
   continuity of $G_\mu$ and `pgfFirstMoment` on $[0, s_0]$, left differentiability
   `HasDerivWithinAt` / `derivWithin` on $(-\infty, s_0]$ at $s_0 > 0$, and two-sided
   differentiability `HasDerivAt` / `deriv` on $(0, s_0)$.
3. **Convolution powers, `compoundRandomSumMeasure`, and reverse integrability**:
   propagation of power and weighted first-moment identities across `Measure.convolutionPower` and
   `ProbabilityTheory.compoundRandomSumMeasure` (including the chain rule for `pgfFirstMoment`),
   together with reverse `ENNReal` integrability extraction from `compoundRandomSumMeasure` to
   $\mu$ and $\nu$.
4. **$L^1$ Chebyshev comonotone covariance inequality**:
   $m(\mu)\,G_\mu(s) \le \mathrm{pgfFirstMoment}\,s\,\mu$ for finite-mean probability laws $\mu$
   at $s \ge 1$ under pure $L^1$ integrability of $s^k$ and $k s^k$.

## Main declarations

- `Papers.arxiv_2502_02535.pgfFirstMoment`, `Papers.arxiv_2502_02535.pgfFirstMoment_def`,
  `Papers.arxiv_2502_02535.pgfFirstMoment_zero`, `Papers.arxiv_2502_02535.pgfFirstMoment_one`,
  `Papers.arxiv_2502_02535.pgfFirstMoment_nonneg`: first-moment generating weight $s F_\mu'(s)$.
- `Papers.arxiv_2502_02535.integrable_pow_of_integrable_mul_pow`,
  `Papers.arxiv_2502_02535.integrable_natCast_of_integrable_mul_pow`,
  `Papers.arxiv_2502_02535.integrable_pow_of_le`,
  `Papers.arxiv_2502_02535.integrable_mul_pow_of_le`,
  `Papers.arxiv_2502_02535.integrable_mul_pow_of_lt_of_integrable_pow`: integrability transfers.
- `Papers.arxiv_2502_02535.one_le_pgf_of_one_le`,
  `Papers.arxiv_2502_02535.strictMonoOn_pgf_of_singleton_zero_lt_one`,
  `Papers.arxiv_2502_02535.continuousOn_pgf_Icc_of_integrable`,
  `Papers.arxiv_2502_02535.continuousOn_pgfFirstMoment_Icc`,
  `Papers.arxiv_2502_02535.hasDerivWithinAt_pgf_of_integrable`,
  `Papers.arxiv_2502_02535.derivWithin_pgf_Iic_of_integrable`,
  `Papers.arxiv_2502_02535.hasDerivAt_pgf_of_integrable_of_lt`,
  `Papers.arxiv_2502_02535.deriv_pgf_of_integrable_of_lt`: monotonicity, continuity, and
  derivatives.
- `Papers.arxiv_2502_02535.integrable_pow_convolutionPower`,
  `Papers.arxiv_2502_02535.pgf_convolutionPower_of_integrable`,
  `Papers.arxiv_2502_02535.integrable_mul_pow_convolutionPower`,
  `Papers.arxiv_2502_02535.pgfFirstMoment_convolutionPower`: convolution-power PGF and
  first-moment laws.
- `Papers.arxiv_2502_02535.integrable_pow_compoundRandomSumMeasure`,
  `Papers.arxiv_2502_02535.pgf_compoundRandomSumMeasure_of_integrable`,
  `Papers.arxiv_2502_02535.integrable_mul_pow_compoundRandomSumMeasure`,
  `Papers.arxiv_2502_02535.pgfFirstMoment_compoundRandomSumMeasure`,
  `Papers.arxiv_2502_02535.lintegral_pow_compoundRandomSumMeasure_ge`,
  `Papers.arxiv_2502_02535.integrable_pow_of_integrable_pow_compoundRandomSumMeasure`,
  `Papers.arxiv_2502_02535.integrable_pow_pgf_of_integrable_pow_compoundRandomSumMeasure`:
  compound random-sum PGF/moment chain rules and reverse integrability.
- `Papers.arxiv_2502_02535.offspringMean_mul_pgf_le_pgfFirstMoment`: $L^1$ comonotone covariance
  bound.

## Source correspondence

- `main.tex` (`arXiv:2502.02535v1`):
  - Section 2 and Section 3.1 (`\eqref{3}`, `\eqref{4}`):
    `Papers.arxiv_2502_02535.pgfFirstMoment`,
    derivatives of `pgf`, and compound random-sum composition for $G(F_n(s))$ and
    $s (G \circ F_n)'(s)$.
  - Section 3.2 and Section 3.3:
    `Papers.arxiv_2502_02535.offspringMean_mul_pgf_le_pgfFirstMoment` ($v G'(v) \ge \mathbb{E}[N]
    G(v)$
    and $\mathbb{E}[X_n s^{X_n}] \ge \mathbb{E}[X_n] \mathbb{E}[s^{X_n}]$ for $s \ge 1$).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2502_02535

open ProbabilityTheory

/-! ### 1. First-moment generating weight and integrability transfers -/

section FirstMomentAndIntegrability

/-- The first-moment generating weight $s F_\mu'(s) = \int_{\mathbb{N}} k s^k\,\mathrm{d}\mu(k)$
associated with a measure $\mu$ on $\mathbb{N}$ at $s \in \mathbb{R}$. -/
def pgfFirstMoment (s : ℝ) (μ : Measure ℕ) : ℝ :=
  ∫ k : ℕ, (k : ℝ) * s ^ k ∂μ

/-- Definitional unfolding of `Papers.arxiv_2502_02535.pgfFirstMoment`. -/
theorem pgfFirstMoment_def (s : ℝ) (μ : Measure ℕ) :
    pgfFirstMoment s μ = ∫ k : ℕ, (k : ℝ) * s ^ k ∂μ := rfl

/-- At $s = 0$, `Papers.arxiv_2502_02535.pgfFirstMoment` vanishes for every measure on
$\mathbb{N}$. -/
@[simp, grind =]
theorem pgfFirstMoment_zero (μ : Measure ℕ) : pgfFirstMoment 0 μ = 0 := by
  rw [pgfFirstMoment_def]
  have h0 : ∀ k : ℕ, (k : ℝ) * (0 : ℝ) ^ k = 0 := fun k ↦ by cases k <;> simp
  simp [h0]

/-- At $s = 1$, `Papers.arxiv_2502_02535.pgfFirstMoment` equals `ProbabilityTheory.offspringMean`.
-/
@[simp, grind =]
theorem pgfFirstMoment_one (μ : Measure ℕ) : pgfFirstMoment 1 μ = offspringMean μ := by
  rw [pgfFirstMoment_def, offspringMean_def]
  simp

/-- For $s \ge 0$, `Papers.arxiv_2502_02535.pgfFirstMoment` is nonnegative for every measure on
$\mathbb{N}$. -/
theorem pgfFirstMoment_nonneg {μ : Measure ℕ} {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ pgfFirstMoment s μ := by
  rw [pgfFirstMoment_def]
  exact integral_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hs k)

/-- For a finite measure $\mu$ on $\mathbb{N}$ and $s \ge 1$, integrability of $k \mapsto k s^k$
implies integrability of $k \mapsto s^k$. -/
theorem integrable_pow_of_integrable_mul_pow {μ : Measure ℕ} [IsFiniteMeasure μ] {s : ℝ}
    (hs : 1 ≤ s) (h : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ) :
    Integrable (fun k : ℕ ↦ s ^ k) μ := by
  refine ((integrable_const (1 : ℝ)).add h).mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  rw [Real.norm_of_nonneg (pow_nonneg hs0 k)]
  cases k with
  | zero => simp
  | succ n =>
    have hle : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    calc
      s ^ (n + 1) = 1 * s ^ (n + 1) := (one_mul _).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) * s ^ (n + 1) := mul_le_mul_of_nonneg_right hle (pow_nonneg hs0 _)
      _ ≤ 1 + ((n + 1 : ℕ) : ℝ) * s ^ (n + 1) := le_add_of_nonneg_left zero_le_one

/-- For any measure $\mu$ on $\mathbb{N}$ and $s \ge 1$, integrability of $k \mapsto k s^k$
implies integrability of $k \mapsto k$. -/
theorem integrable_natCast_of_integrable_mul_pow {μ : Measure ℕ} {s : ℝ} (hs : 1 ≤ s)
    (h : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
  refine h.mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
  calc
    (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
    _ ≤ (k : ℝ) * s ^ k := mul_le_mul_of_nonneg_left (one_le_pow₀ hs) (Nat.cast_nonneg k)

/-- Downward monotonicity of power integrability on $\mathbb{N}$: if $0 \le s \le s_0$ and
$k \mapsto s_0^k$ is $\mu$-integrable, then $k \mapsto s^k$ is $\mu$-integrable. -/
theorem integrable_pow_of_le {μ : Measure ℕ} {s s₀ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s₀)
    (h : Integrable (fun k : ℕ ↦ s₀ ^ k) μ) :
    Integrable (fun k : ℕ ↦ s ^ k) μ := by
  refine h.mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg hs0 k)]
  exact pow_le_pow_left₀ hs0 hs k

/-- Downward monotonicity of weighted power integrability on $\mathbb{N}$: if $0 \le s \le s_0$ and
$k \mapsto k s_0^k$ is $\mu$-integrable, then $k \mapsto k s^k$ is $\mu$-integrable. -/
theorem integrable_mul_pow_of_le {μ : Measure ℕ} {s s₀ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s₀)
    (h : Integrable (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ := by
  refine h.mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hs0 k))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs k) (Nat.cast_nonneg k)

/-- Strict-domination integrability of weighted powers: if $0 \le s < s_0$ and
$k \mapsto s_0^k$ is $\mu$-integrable, then $k \mapsto k s^k$ is $\mu$-integrable. -/
theorem integrable_mul_pow_of_lt_of_integrable_pow {μ : Measure ℕ} {s s₀ : ℝ}
    (hs0 : 0 ≤ s) (hs : s < s₀) (h : Integrable (fun k : ℕ ↦ s₀ ^ k) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · have hzero : (fun k : ℕ ↦ (k : ℝ) * (0 : ℝ) ^ k) = 0 := by
      funext k
      cases k <;> simp
    rw [hzero]
    exact integrable_zero _ _ _
  · have hs0_pos : 0 < s₀ := hs_pos.trans hs
    let r : ℝ := s / s₀
    have hr_pos : 0 < r := div_pos hs_pos hs0_pos
    have hr_lt : r < 1 := (div_lt_one hs0_pos).mpr hs
    let δ : ℝ := r⁻¹ - 1
    have hδ_pos : 0 < δ := sub_pos.mpr ((one_lt_inv₀ hr_pos).mpr hr_lt)
    refine (h.const_mul δ⁻¹).mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hs_pos.le k))]
    have hbern : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k :=
      one_add_mul_le_pow (by linarith) k
    have h1d : 1 + δ = r⁻¹ := by simp [δ]
    rw [h1d, inv_pow] at hbern
    have hkr : (k : ℝ) * r ^ k ≤ δ⁻¹ := by
      have hkd : (k : ℝ) * δ ≤ (r ^ k)⁻¹ := by linarith
      have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
      have h1 : (k : ℝ) * r ^ k * δ ≤ 1 := by
        calc
          (k : ℝ) * r ^ k * δ = ((k : ℝ) * δ) * r ^ k := by ring
          _ ≤ (r ^ k)⁻¹ * r ^ k := mul_le_mul_of_nonneg_right hkd hrk_pos.le
          _ = 1 := inv_mul_cancel₀ hrk_pos.ne'
      have hdiv : (k : ℝ) * r ^ k ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
      simpa only [one_div] using hdiv
    calc
      (k : ℝ) * s ^ k = ((k : ℝ) * r ^ k) * s₀ ^ k := by
        simp [r, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_pos hs0_pos k).ne']
      _ ≤ δ⁻¹ * s₀ ^ k := mul_le_mul_of_nonneg_right hkr (pow_nonneg hs0_pos.le k)

end FirstMomentAndIntegrability

/-! ### 2. Positivity, strict monotonicity, continuity, and calculus derivatives of `pgf` -/

section ContinuityAndCalculus

/-- For a probability measure $\mu$ on $\mathbb{N}$ and $s \ge 1$ with $k \mapsto s^k$
integrable, one has $1 \le G_\mu(s)$. -/
theorem one_le_pgf_of_one_le {μ : Measure ℕ} [IsProbabilityMeasure μ] {s : ℝ} (hs : 1 ≤ s)
    (h : Integrable (fun k : ℕ ↦ s ^ k) μ) :
    1 ≤ TauCeti.Probability.pgf id μ s := by
  rw [TauCeti.Probability.pgf_def]
  have h1 : (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂μ := by simp
  rw [h1]
  exact integral_mono (integrable_const (1 : ℝ)) h fun k ↦ one_le_pow₀ hs

/-- For a probability measure $\mu$ on $\mathbb{N}$ not concentrated at $0$ ($\mu(\{0\}) < 1$),
$G_\mu$ is strictly increasing on nonnegative arguments where $s_2^k$ is integrable. -/
theorem strictMonoOn_pgf_of_singleton_zero_lt_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h0 : μ {0} < 1) {s₁ s₂ : ℝ} (hs1 : 0 ≤ s₁) (hlt : s₁ < s₂)
    (h2 : Integrable (fun k : ℕ ↦ s₂ ^ k) μ) :
    TauCeti.Probability.pgf id μ s₁ < TauCeti.Probability.pgf id μ s₂ := by
  have h1 : Integrable (fun k : ℕ ↦ s₁ ^ k) μ := integrable_pow_of_le hs1 hlt.le h2
  have hex : ∃ k : ℕ, 1 ≤ k ∧ μ {k} ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hcompl : ({0} : Set ℕ)ᶜ = ⋃ k : {k : ℕ // 1 ≤ k}, {k.1} := by
      ext k
      simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion, Subtype.exists]
      exact ⟨fun hk ↦ ⟨k, Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk), rfl⟩,
        fun ⟨a, ha, hka⟩ ↦ by omega⟩
    have hnull : μ ({0} : Set ℕ)ᶜ = 0 := by
      rw [hcompl]
      exact measure_iUnion_null fun k ↦ hnone k.1 k.2
    have hsum : μ Set.univ = μ {0} + μ ({0} : Set ℕ)ᶜ := by
      rw [← measure_union disjoint_compl_right (measurableSet_singleton 0).compl,
        union_compl_self]
    rw [measure_univ, hnull, add_zero] at hsum
    exact h0.ne hsum.symm
  obtain ⟨k₀, hk₀, hμk₀⟩ := hex
  have hk₀_pos : 0 < k₀ := hk₀
  have hμk₀_pos : 0 < μ.real {k₀} := ENNReal.toReal_pos hμk₀ (measure_ne_top μ {k₀})
  have hdiff_pow : s₁ ^ k₀ < s₂ ^ k₀ := pow_lt_pow_left₀ hlt hs1 hk₀_pos.ne'
  have hset : 0 < ∫ k in ({k₀} : Set ℕ), (s₂ ^ k - s₁ ^ k) ∂μ := by
    rw [integral_singleton, smul_eq_mul]
    exact mul_pos hμk₀_pos (sub_pos.mpr hdiff_pow)
  have hint_le : ∫ k in ({k₀} : Set ℕ), (s₂ ^ k - s₁ ^ k) ∂μ ≤
      ∫ k : ℕ, (s₂ ^ k - s₁ ^ k) ∂μ :=
    setIntegral_le_integral (h2.sub h1)
      (Eventually.of_forall fun k ↦ sub_nonneg.mpr (pow_le_pow_left₀ hs1 hlt.le k))
  rw [integral_sub h2 h1] at hint_le
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  simp only [id_eq]
  linarith

/-- Continuity of $s \mapsto G_\mu(s)$ on $[0, s_0]$ whenever $k \mapsto s_0^k$ is
$\mu$-integrable. -/
theorem continuousOn_pgf_Icc_of_integrable {μ : Measure ℕ} {s₀ : ℝ} (hs0 : 0 ≤ s₀)
    (h : Integrable (fun k : ℕ ↦ s₀ ^ k) μ) :
    ContinuousOn (TauCeti.Probability.pgf id μ) (Set.Icc 0 s₀) := by
  rcases eq_or_lt_of_le hs0 with rfl | _
  · rw [Icc_self]
    exact continuousOn_singleton _ _
  · have hcont : ContinuousOn (fun s : ℝ ↦ ∫ k : ℕ, s ^ k ∂μ) (Set.Icc 0 s₀) := by
      refine continuousOn_of_dominated (X := ℝ) (s := Set.Icc 0 s₀)
        (bound := fun k : ℕ ↦ s₀ ^ k)
        (fun _ _ ↦ by fun_prop) (fun s hs ↦ Eventually.of_forall fun k ↦ ?_) h
        (Eventually.of_forall fun k ↦ (continuous_pow k).continuousOn)
      rw [Real.norm_of_nonneg (pow_nonneg hs.1 k)]
      exact pow_le_pow_left₀ hs.1 hs.2 k
    have hfn : TauCeti.Probability.pgf id μ = fun s : ℝ ↦ ∫ k : ℕ, s ^ k ∂μ :=
      funext fun s ↦ by rw [TauCeti.Probability.pgf_def]; rfl
    rwa [hfn]

/-- Continuity of $s \mapsto \mathrm{pgfFirstMoment}\,s\,\mu$ on $[0, s_0]$ whenever
$k \mapsto k s_0^k$ is $\mu$-integrable. -/
theorem continuousOn_pgfFirstMoment_Icc {μ : Measure ℕ} {s₀ : ℝ} (hs0 : 0 ≤ s₀)
    (h : Integrable (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k) μ) :
    ContinuousOn (fun s ↦ pgfFirstMoment s μ) (Set.Icc 0 s₀) := by
  rcases eq_or_lt_of_le hs0 with rfl | _
  · rw [Icc_self]
    exact continuousOn_singleton _ _
  · have hcont : ContinuousOn (fun s : ℝ ↦ ∫ k : ℕ, (k : ℝ) * s ^ k ∂μ) (Set.Icc 0 s₀) := by
      refine continuousOn_of_dominated (X := ℝ) (s := Set.Icc 0 s₀)
        (bound := fun k : ℕ ↦ (k : ℝ) * s₀ ^ k)
        (fun _ _ ↦ by fun_prop) (fun s hs ↦ Eventually.of_forall fun k ↦ ?_) h
        (Eventually.of_forall fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn)
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hs.1 k))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 k) (Nat.cast_nonneg k)
    have hfn : (fun s : ℝ ↦ pgfFirstMoment s μ) = fun s : ℝ ↦ ∫ k : ℕ, (k : ℝ) * s ^ k ∂μ :=
      funext fun s ↦ pgfFirstMoment_def s μ
    rwa [hfn]

/-- Left differentiability of $G_\mu$ within $(-\infty, s_0]$ at $s_0 > 0$: if $k \mapsto s_0^k$
and $k \mapsto k s_0^k$ are $\mu$-integrable, then $G_\mu$ has left derivative
`pgfFirstMoment s₀ μ / s₀` at $s_0$. -/
theorem hasDerivWithinAt_pgf_of_integrable {μ : Measure ℕ} {s₀ : ℝ} (hs0 : 0 < s₀)
    (hpow : Integrable (fun k : ℕ ↦ s₀ ^ k) μ)
    (hmul : Integrable (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k) μ) :
    HasDerivWithinAt (TauCeti.Probability.pgf id μ) (pgfFirstMoment s₀ μ / s₀)
      (Set.Iic s₀) s₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right]
  have hmem : Set.Ioo 0 s₀ ∈ 𝓝[<] s₀ := Ioo_mem_nhdsLT hs0
  have hslope_eq :
      (fun s : ℝ ↦ ∫ k : ℕ, slope (fun t : ℝ ↦ t ^ k) s₀ s ∂μ) =ᶠ[𝓝[<] s₀]
        slope (TauCeti.Probability.pgf id μ) s₀ := by
    filter_upwards [hmem] with s hs
    have hs_int : Integrable (fun k : ℕ ↦ s ^ k) μ :=
      integrable_pow_of_le hs.1.le hs.2.le hpow
    rw [slope_def_field, TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
    simp only [id_eq]
    rw [← integral_sub hs_int hpow, ← integral_div]
    congr 1
    funext k
    rw [slope_def_field]
  have hbound : ∀ᶠ s in 𝓝[<] s₀, ∀ᵐ k : ℕ ∂μ,
      ‖slope (fun t : ℝ ↦ t ^ k) s₀ s‖ ≤ (k : ℝ) * s₀ ^ k / s₀ := by
    filter_upwards [hmem] with s hs
    refine Eventually.of_forall fun k ↦ ?_
    cases k with
    | zero =>
      simp [slope_def_field]
    | succ n =>
      obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (n + 1))
        (fun t ↦ ((n + 1 : ℕ) : ℝ) * t ^ n) hs.2 (continuous_pow (n + 1)).continuousOn
        fun t _ ↦ by simpa using hasDerivAt_pow (n + 1) t
      have hsl : slope (fun t : ℝ ↦ t ^ (n + 1)) s₀ s = ((n + 1 : ℕ) : ℝ) * c ^ n := by
        rw [slope_def_field]
        have hsub : (s ^ (n + 1) - s₀ ^ (n + 1)) / (s - s₀) =
            (s₀ ^ (n + 1) - s ^ (n + 1)) / (s₀ - s) := by
          have hne : s₀ - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
          field_simp [hne, sub_ne_zero.mpr hs.2.ne]
          ring
        rw [hsub, ← hcmvt]
      have hc0 : 0 ≤ c := (hs.1.trans hc.1).le
      rw [hsl, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hc0 n)),
        pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hs0.ne']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hc.2.le n) (Nat.cast_nonneg _)
  have hlim : ∀ᵐ k : ℕ ∂μ, Tendsto (fun s : ℝ ↦ slope (fun t : ℝ ↦ t ^ k) s₀ s)
      (𝓝[<] s₀) (𝓝 ((k : ℝ) * s₀ ^ k / s₀)) := by
    refine Eventually.of_forall fun k ↦ ?_
    have hd : HasDerivWithinAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * s₀ ^ k / s₀) (Set.Iic s₀) s₀ := by
      have hpowd := (hasDerivAt_pow k s₀).hasDerivWithinAt (s := Set.Iic s₀)
      convert hpowd using 1
      cases k with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_sub_one, pow_succ]
        rw [← mul_assoc, mul_div_cancel_right₀ _ hs0.ne']
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right] at hd
    exact hd
  have h_dct := tendsto_integral_filter_of_dominated_convergence
    (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k / s₀)
    (Eventually.of_forall fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    hbound (hmul.div_const s₀) hlim
  have hint_eq : ∫ k : ℕ, ((k : ℝ) * s₀ ^ k / s₀) ∂μ = pgfFirstMoment s₀ μ / s₀ := by
    rw [integral_div, pgfFirstMoment_def]
  rw [hint_eq] at h_dct
  exact h_dct.congr' hslope_eq

/-- Value of the left derivative `derivWithin` of $G_\mu$ on $(-\infty, s_0]$ at $s_0 > 0$
whenever $k \mapsto s_0^k$ and $k \mapsto k s_0^k$ are $\mu$-integrable. -/
theorem derivWithin_pgf_Iic_of_integrable {μ : Measure ℕ} {s₀ : ℝ} (hs0 : 0 < s₀)
    (hpow : Integrable (fun k : ℕ ↦ s₀ ^ k) μ)
    (hmul : Integrable (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k) μ) :
    derivWithin (TauCeti.Probability.pgf id μ) (Set.Iic s₀) s₀ = pgfFirstMoment s₀ μ / s₀ :=
  (hasDerivWithinAt_pgf_of_integrable hs0 hpow hmul).derivWithin (uniqueDiffWithinAt_Iic s₀)

/-- Two-sided differentiability of $G_\mu$ at $s \in (0, s_0)$ whenever $k \mapsto s_0^k$ is
$\mu$-integrable, with derivative `pgfFirstMoment s μ / s`. -/
theorem hasDerivAt_pgf_of_integrable_of_lt {μ : Measure ℕ} {s s₀ : ℝ} (hs : 0 < s)
    (hlt : s < s₀) (hpow : Integrable (fun k : ℕ ↦ s₀ ^ k) μ) :
    HasDerivAt (TauCeti.Probability.pgf id μ) (pgfFirstMoment s μ / s) s := by
  let s₁ : ℝ := (s + s₀) / 2
  have hs_lt_s1 : s < s₁ := by dsimp [s₁]; linarith
  have hs1_lt_s0 : s₁ < s₀ := by dsimp [s₁]; linarith
  have hs1_pos : 0 < s₁ := hs.trans hs_lt_s1
  have hu : Set.Ioo (s / 2) s₁ ∈ 𝓝 s := Ioo_mem_nhds (half_lt_self hs) hs_lt_s1
  have hbound_int : Integrable (fun k : ℕ ↦ (k : ℝ) * s₁ ^ k / s₁) μ :=
    (integrable_mul_pow_of_lt_of_integrable_pow hs1_pos.le hs1_lt_s0 hpow).div_const s₁
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun x k ↦ x ^ k) (F' := fun x k ↦ (k : ℝ) * x ^ (k - 1))
    (bound := fun k ↦ (k : ℝ) * s₁ ^ k / s₁) hu
    (Eventually.of_forall fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    (integrable_pow_of_le hs.le hlt.le hpow)
    (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun k x hx ↦ by
      have hx0 : 0 ≤ x := (half_pos hs).le.trans hx.1.le
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx0 (k - 1)))]
      cases k with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_sub_one, pow_succ]
        rw [← mul_assoc, mul_div_cancel_right₀ _ hs1_pos.ne']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx.2.le n) (Nat.cast_nonneg _))
    hbound_int
    (Eventually.of_forall fun k x _ ↦ hasDerivAt_pow k x)
  have hfun : (fun x : ℝ ↦ ∫ k : ℕ, x ^ k ∂μ) = TauCeti.Probability.pgf id μ := by
    funext x
    simp [TauCeti.Probability.pgf_def]
  have hderiv_eq : ∫ k : ℕ, (k : ℝ) * s ^ (k - 1) ∂μ = pgfFirstMoment s μ / s := by
    have hpt : (fun k : ℕ ↦ (k : ℝ) * s ^ (k - 1)) = fun k : ℕ ↦ (k : ℝ) * s ^ k / s := by
      funext k
      cases k with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_sub_one, pow_succ]
        rw [← mul_assoc, mul_div_cancel_right₀ _ hs.ne']
    rw [hpt, integral_div, pgfFirstMoment_def]
  simpa only [hfun, hderiv_eq] using hdiff.2

/-- Value of `deriv` of $G_\mu$ at $s \in (0, s_0)$ whenever $k \mapsto s_0^k$ is
$\mu$-integrable. -/
theorem deriv_pgf_of_integrable_of_lt {μ : Measure ℕ} {s s₀ : ℝ} (hs : 0 < s) (hlt : s < s₀)
    (hpow : Integrable (fun k : ℕ ↦ s₀ ^ k) μ) :
    deriv (TauCeti.Probability.pgf id μ) s = pgfFirstMoment s μ / s :=
  (hasDerivAt_pgf_of_integrable_of_lt hs hlt hpow).deriv

end ContinuityAndCalculus

/-! ### 3. Convolution powers, compound random sums, and reverse integrability -/

section ConvolutionAndCompound

/-- Integrability of $k \mapsto s^k$ passes to all additive convolution powers $\mu^{\ast m}$. -/
theorem integrable_pow_convolutionPower {μ : Measure ℕ} {s : ℝ}
    (h : Integrable (fun k : ℕ ↦ s ^ k) μ) (m : ℕ) :
    Integrable (fun k : ℕ ↦ s ^ k) (μ.convolutionPower m) := by
  induction m with
  | zero =>
    rw [Measure.convolutionPower_zero]
    exact integrable_dirac (by simp)
  | succ m ih =>
    rw [Measure.convolutionPower_succ, Measure.conv,
      integrable_map_measure .of_discrete .of_discrete]
    convert ih.mul_prod h using 1
    ext z
    simp [pow_add]

/-- Generating function of an $m$-fold additive convolution power when $k \mapsto s^k$ is
$\mu$-integrable: $G_{\mu^{\ast m}}(s) = (G_\mu(s))^m$. -/
theorem pgf_convolutionPower_of_integrable {μ : Measure ℕ} {s : ℝ}
    (h : Integrable (fun k : ℕ ↦ s ^ k) μ) (m : ℕ) :
    TauCeti.Probability.pgf id (μ.convolutionPower m) s = (TauCeti.Probability.pgf id μ s) ^ m := by
  induction m with
  | zero => simp [TauCeti.Probability.pgf_def]
  | succ m ih =>
    rw [Measure.convolutionPower_succ,
      Measure.pgf_conv _ _ s (integrable_pow_convolutionPower h m) h, ih, pow_succ]

private lemma integrable_mul_pow_conv {μ ν : Measure ℕ} {s : ℝ}
    (hpowμ : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hmulμ : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ)
    (hpowν : Integrable (fun k : ℕ ↦ s ^ k) ν)
    (hmulν : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) ν) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) (μ ∗ ν) := by
  rw [Measure.conv, integrable_map_measure .of_discrete .of_discrete]
  have hprod : (fun z : ℕ × ℕ ↦ ((z.1 + z.2 : ℕ) : ℝ) * s ^ (z.1 + z.2)) =
      fun z : ℕ × ℕ ↦ ((z.1 : ℝ) * s ^ z.1) * s ^ z.2 + s ^ z.1 * ((z.2 : ℝ) * s ^ z.2) := by
    funext z
    push_cast
    rw [pow_add]
    ring
  change Integrable (fun z : ℕ × ℕ ↦ ((z.1 + z.2 : ℕ) : ℝ) * s ^ (z.1 + z.2)) (μ.prod ν)
  rw [hprod]
  exact (hmulμ.mul_prod hpowν).add (hpowμ.mul_prod hmulν)

private lemma pgfFirstMoment_conv {μ ν : Measure ℕ} {s : ℝ}
    (hpowμ : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hmulμ : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ)
    (hpowν : Integrable (fun k : ℕ ↦ s ^ k) ν)
    (hmulν : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) ν) :
    pgfFirstMoment s (μ ∗ ν) =
      pgfFirstMoment s μ * TauCeti.Probability.pgf id ν s +
        TauCeti.Probability.pgf id μ s * pgfFirstMoment s ν := by
  have hint := integrable_mul_pow_conv hpowμ hmulμ hpowν hmulν
  rw [pgfFirstMoment_def, integral_conv hint, ← integral_prod (fun z : ℕ × ℕ ↦
    ((z.1 + z.2 : ℕ) : ℝ) * s ^ (z.1 + z.2)) (by
      have hprod : (fun z : ℕ × ℕ ↦ ((z.1 + z.2 : ℕ) : ℝ) * s ^ (z.1 + z.2)) =
          fun z : ℕ × ℕ ↦ ((z.1 : ℝ) * s ^ z.1) * s ^ z.2 +
            s ^ z.1 * ((z.2 : ℝ) * s ^ z.2) := by
        funext z; push_cast; rw [pow_add]; ring
      rw [hprod]
      exact (hmulμ.mul_prod hpowν).add (hpowμ.mul_prod hmulν))]
  have hprod : (fun z : ℕ × ℕ ↦ ((z.1 + z.2 : ℕ) : ℝ) * s ^ (z.1 + z.2)) =
      fun z : ℕ × ℕ ↦ ((z.1 : ℝ) * s ^ z.1) * s ^ z.2 + s ^ z.1 * ((z.2 : ℝ) * s ^ z.2) := by
    funext z
    push_cast
    rw [pow_add]
    ring
  rw [hprod, integral_add (hmulμ.mul_prod hpowν) (hpowμ.mul_prod hmulν),
    integral_prod_mul (fun k : ℕ ↦ (k : ℝ) * s ^ k) (fun k : ℕ ↦ s ^ k),
    integral_prod_mul (fun k : ℕ ↦ s ^ k) (fun k : ℕ ↦ (k : ℝ) * s ^ k),
    ← pgfFirstMoment_def, ← pgfFirstMoment_def,
    TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  simp only [id_eq]

/-- Integrability of $k \mapsto k s^k$ passes to all additive convolution powers $\mu^{\ast m}$
when $k \mapsto s^k$ and $k \mapsto k s^k$ are $\mu$-integrable. -/
theorem integrable_mul_pow_convolutionPower {μ : Measure ℕ} {s : ℝ}
    (hpow : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hmul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) (μ.convolutionPower m) := by
  induction m with
  | zero =>
    rw [Measure.convolutionPower_zero]
    exact integrable_dirac (by simp)
  | succ m ih =>
    rw [Measure.convolutionPower_succ]
    exact integrable_mul_pow_conv (integrable_pow_convolutionPower hpow m) ih hpow hmul

/-- First-moment generating weight of an $m$-fold additive convolution power:
$\mathrm{pgfFirstMoment}\,s\,(\mu^{\ast m}) =
m\,(G_\mu(s))^{m - 1}\,\mathrm{pgfFirstMoment}\,s\,\mu$. -/
theorem pgfFirstMoment_convolutionPower {μ : Measure ℕ} {s : ℝ}
    (hpow : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hmul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ) (m : ℕ) :
    pgfFirstMoment s (μ.convolutionPower m) =
      (m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ (m - 1) * pgfFirstMoment s μ := by
  induction m with
  | zero =>
    rw [Measure.convolutionPower_zero, pgfFirstMoment_def]
    simp
  | succ m ih =>
    rw [Measure.convolutionPower_succ,
      pgfFirstMoment_conv (integrable_pow_convolutionPower hpow m)
        (integrable_mul_pow_convolutionPower hpow hmul m) hpow hmul,
      ih, pgf_convolutionPower_of_integrable hpow m]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

/-- For $s \ge 0$, integrability of $k \mapsto s^k$ under $\mu$ and $m \mapsto (G_\mu(s))^m$
under $\nu$ implies integrability of $k \mapsto s^k$ under `compoundRandomSumMeasure ν μ`. -/
theorem integrable_pow_compoundRandomSumMeasure {ν μ : Measure ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hμ : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hν : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m) ν) :
    Integrable (fun k : ℕ ↦ s ^ k) (compoundRandomSumMeasure ν μ) := by
  rw [compoundRandomSumMeasure_def,
    Measure.integrable_bind_iff (measurable_of_countable _) (by fun_prop)]
  refine ⟨Eventually.of_forall fun m ↦ integrable_pow_convolutionPower hμ m, ?_⟩
  have hnorm : (fun m : ℕ ↦ ∫ k : ℕ, ‖s ^ k‖ ∂μ.convolutionPower m) =
      fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m := by
    funext m
    have hcongr : (fun k : ℕ ↦ ‖s ^ k‖) = fun k : ℕ ↦ s ^ k :=
      funext fun k ↦ Real.norm_of_nonneg (pow_nonneg hs k)
    rw [hcongr]
    simpa only [TauCeti.Probability.pgf_def, id_eq] using pgf_convolutionPower_of_integrable hμ m
  rwa [hnorm]

/-- Generating-function composition for `compoundRandomSumMeasure` at $s \ge 0$ under
integrability: $G_{\mathcal{C}(\nu, \mu)}(s) = G_\nu(G_\mu(s))$. -/
theorem pgf_compoundRandomSumMeasure_of_integrable {ν μ : Measure ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hμ : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hν : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m) ν) :
    TauCeti.Probability.pgf id (compoundRandomSumMeasure ν μ) s =
      TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) := by
  have hint := integrable_pow_compoundRandomSumMeasure hs hμ hν
  rw [TauCeti.Probability.pgf_def id (compoundRandomSumMeasure ν μ) s]
  simp only [id_eq]
  rw [compoundRandomSumMeasure_def,
    Measure.integral_bind (measurable_of_countable _).aemeasurable hint]
  have hterm : (fun m : ℕ ↦ ∫ k : ℕ, s ^ k ∂μ.convolutionPower m) =
      fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m := funext fun m ↦ by
    simpa only [TauCeti.Probability.pgf_def, id_eq] using pgf_convolutionPower_of_integrable hμ m
  rw [hterm, TauCeti.Probability.pgf_def id ν]
  simp only [id_eq]

/-- For $s \ge 1$ and a probability measure $\mu$ on $\mathbb{N}$, integrability of
$k \mapsto s^k$ and $k \mapsto k s^k$ under $\mu$ together with integrability of
$m \mapsto m (G_\mu(s))^m$ under $\nu$ implies integrability of $k \mapsto k s^k$ under
`compoundRandomSumMeasure ν μ`. -/
theorem integrable_mul_pow_compoundRandomSumMeasure {ν μ : Measure ℕ} [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 1 ≤ s) (hμ_pow : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hμ_mul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ)
    (hν_mul : Integrable (fun m : ℕ ↦ (m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ m) ν) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) (compoundRandomSumMeasure ν μ) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hv_pos : 0 < TauCeti.Probability.pgf id μ s :=
    zero_lt_one.trans_le (one_le_pgf_of_one_le hs hμ_pow)
  rw [compoundRandomSumMeasure_def,
    Measure.integrable_bind_iff (measurable_of_countable _) (by fun_prop)]
  refine ⟨Eventually.of_forall fun m ↦ integrable_mul_pow_convolutionPower hμ_pow hμ_mul m, ?_⟩
  have hnorm : (fun m : ℕ ↦ ∫ k : ℕ, ‖(k : ℝ) * s ^ k‖ ∂μ.convolutionPower m) =
      fun m : ℕ ↦ ((m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ m) *
        (pgfFirstMoment s μ / TauCeti.Probability.pgf id μ s) := by
    funext m
    have hcongr : (fun k : ℕ ↦ ‖(k : ℝ) * s ^ k‖) = fun k : ℕ ↦ (k : ℝ) * s ^ k :=
      funext fun k ↦ Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hs0 k))
    rw [hcongr, ← pgfFirstMoment_def, pgfFirstMoment_convolutionPower hμ_pow hμ_mul m]
    cases m with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, pow_succ]
      field_simp [hv_pos.ne']
  rw [hnorm]
  exact hν_mul.mul_const _

/-- Chain-rule identity for `pgfFirstMoment` under `compoundRandomSumMeasure` for $s \ge 1$ and
a probability measure $\mu$ on $\mathbb{N}$:
$\mathrm{pgfFirstMoment}\,s\,\mathcal{C}(\nu, \mu) =
(\mathrm{pgfFirstMoment}\,(G_\mu(s))\,\nu / G_\mu(s)) \cdot \mathrm{pgfFirstMoment}\,s\,\mu$. -/
theorem pgfFirstMoment_compoundRandomSumMeasure {ν μ : Measure ℕ} [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 1 ≤ s) (hμ_pow : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hμ_mul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ)
    (hν_mul : Integrable (fun m : ℕ ↦ (m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ m) ν) :
    pgfFirstMoment s (compoundRandomSumMeasure ν μ) =
      (pgfFirstMoment (TauCeti.Probability.pgf id μ s) ν / TauCeti.Probability.pgf id μ s) *
        pgfFirstMoment s μ := by
  have hv_pos : 0 < TauCeti.Probability.pgf id μ s :=
    zero_lt_one.trans_le (one_le_pgf_of_one_le hs hμ_pow)
  have hint := integrable_mul_pow_compoundRandomSumMeasure hs hμ_pow hμ_mul hν_mul
  rw [pgfFirstMoment_def, compoundRandomSumMeasure_def,
    Measure.integral_bind (measurable_of_countable _).aemeasurable hint]
  have hterm : (fun m : ℕ ↦ ∫ k : ℕ, (k : ℝ) * s ^ k ∂μ.convolutionPower m) =
      fun m : ℕ ↦ ((m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ m) *
        (pgfFirstMoment s μ / TauCeti.Probability.pgf id μ s) := by
    funext m
    rw [← pgfFirstMoment_def, pgfFirstMoment_convolutionPower hμ_pow hμ_mul m]
    cases m with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, pow_succ]
      field_simp [hv_pos.ne']
  rw [hterm, integral_mul_const, ← pgfFirstMoment_def]
  ring

/-- For probability measures $\nu, \mu$ on $\mathbb{N}$ with $\nu(\{0\}) = 0$ and $s \ge 1$, the
lower Lebesgue integral of $s^k$ under `compoundRandomSumMeasure ν μ` dominates that under
$\mu$. -/
theorem lintegral_pow_compoundRandomSumMeasure_ge {ν μ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hν0 : ν {0} = 0)
    {s : ℝ} (hs : 1 ≤ s) :
    ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂μ ≤
      ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂(compoundRandomSumMeasure ν μ) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hconv_ge : ∀ n : ℕ, ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂μ ≤
      ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂(μ.convolutionPower (n + 1)) := fun n ↦ by
    rw [Measure.lintegral_convolutionPower_succ μ n _ (measurable_of_countable _)]
    calc
      ∫⁻ y : ℕ, ENNReal.ofReal (s ^ y) ∂μ
          = (∫⁻ y : ℕ, ENNReal.ofReal (s ^ y) ∂μ) * μ.convolutionPower n Set.univ := by
            rw [measure_univ, mul_one]
      _ = ∫⁻ _ : ℕ, (∫⁻ y : ℕ, ENNReal.ofReal (s ^ y) ∂μ) ∂(μ.convolutionPower n) := by
            rw [lintegral_const]
      _ ≤ ∫⁻ x : ℕ, ∫⁻ y : ℕ, ENNReal.ofReal (s ^ (x + y)) ∂μ ∂(μ.convolutionPower n) := by
            refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
            rw [pow_add]
            exact le_mul_of_one_le_left (pow_nonneg hs0 y) (one_le_pow₀ hs)
  rw [compoundRandomSumMeasure_def,
    Measure.lintegral_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
  have hae : ∀ᵐ m : ℕ ∂ν, ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂μ ≤
      ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂(μ.convolutionPower m) := by
    filter_upwards [compl_mem_ae_iff.mpr hν0] with m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    exact hconv_ge n
  calc
    ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂μ
        = (∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂μ) * ν Set.univ := by rw [measure_univ, mul_one]
    _ = ∫⁻ _ : ℕ, (∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂μ) ∂ν := by rw [lintegral_const]
    _ ≤ ∫⁻ m : ℕ, ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂(μ.convolutionPower m) ∂ν :=
        lintegral_mono_ae hae

/-- For probability measures $\nu, \mu$ on $\mathbb{N}$ with $\nu(\{0\}) = 0$ and $s \ge 1$,
integrability of $k \mapsto s^k$ under `compoundRandomSumMeasure ν μ` implies integrability of
$k \mapsto s^k$ under $\mu$. -/
theorem integrable_pow_of_integrable_pow_compoundRandomSumMeasure {ν μ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hν0 : ν {0} = 0) {s : ℝ} (hs : 1 ≤ s)
    (h : Integrable (fun k : ℕ ↦ s ^ k) (compoundRandomSumMeasure ν μ)) :
    Integrable (fun k : ℕ ↦ s ^ k) μ := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have heq : ∀ k : ℕ, ‖s ^ k‖ₑ = ENNReal.ofReal (s ^ k) := fun k ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg hs0 k)]
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [heq]
  have hle := lintegral_pow_compoundRandomSumMeasure_ge (ν := ν) (μ := μ) hν0 hs
  have hlt : ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂(compoundRandomSumMeasure ν μ) < ⊤ := by
    simpa only [heq] using hasFiniteIntegral_iff_eNorm.mp h.hasFiniteIntegral
  exact hle.trans_lt hlt

/-- For $s \ge 1$, if $k \mapsto s^k$ is integrable under $\mu$ and under
`compoundRandomSumMeasure ν μ`, then $m \mapsto (G_\mu(s))^m$ is $\nu$-integrable. -/
theorem integrable_pow_pgf_of_integrable_pow_compoundRandomSumMeasure {ν μ : Measure ℕ}
    {s : ℝ} (hs : 1 ≤ s) (hμ : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hcomp : Integrable (fun k : ℕ ↦ s ^ k) (compoundRandomSumMeasure ν μ)) :
    Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m) ν := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  rw [compoundRandomSumMeasure_def,
    Measure.integrable_bind_iff (measurable_of_countable _) (by fun_prop)] at hcomp
  have hnorm : (fun m : ℕ ↦ ∫ k : ℕ, ‖s ^ k‖ ∂μ.convolutionPower m) =
      fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m := by
    funext m
    have hcongr : (fun k : ℕ ↦ ‖s ^ k‖) = fun k : ℕ ↦ s ^ k :=
      funext fun k ↦ Real.norm_of_nonneg (pow_nonneg hs0 k)
    rw [hcongr]
    simpa only [TauCeti.Probability.pgf_def, id_eq] using pgf_convolutionPower_of_integrable hμ m
  rw [hnorm] at hcomp
  exact hcomp.2

end ConvolutionAndCompound

/-! ### 4. $L^1$ Chebyshev comonotone covariance inequality -/

section ComonotoneCovariance

/-- $L^1$ Chebyshev comonotone covariance inequality on $\mathbb{N}$: for a finite-mean
probability measure $\mu$ on $\mathbb{N}$ and $s \ge 1$ with $k \mapsto s^k$ and
$k \mapsto k s^k$ integrable, $m(\mu)\,G_\mu(s) \le \mathrm{pgfFirstMoment}\,s\,\mu$. -/
theorem offspringMean_mul_pgf_le_pgfFirstMoment {μ : Measure ℕ} [hμ : HasFiniteOffspringMean μ]
    {s : ℝ} (hs : 1 ≤ s) (hpow : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hmul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ) :
    offspringMean μ * TauCeti.Probability.pgf id μ s ≤ pgfFirstMoment s μ := by
  have hnat : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := hμ.integrable_natCast
  have h1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * s ^ p.1) (μ.prod μ) :=
    hmul.comp_fst μ
  have h2 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * s ^ p.2) (μ.prod μ) :=
    hnat.mul_prod hpow
  have h3 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * s ^ p.1) (μ.prod μ) := by
    simpa only [mul_comm] using hpow.mul_prod hnat
  have h4 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * s ^ p.2) (μ.prod μ) :=
    hmul.comp_snd μ
  have hnonneg :
      0 ≤ ∫ p : ℕ × ℕ, ((p.1 : ℝ) - (p.2 : ℝ)) * (s ^ p.1 - s ^ p.2) ∂(μ.prod μ) := by
    refine integral_nonneg fun p ↦ ?_
    rcases le_total p.1 p.2 with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Nat.cast_le.mpr hle))
        (sub_nonpos.mpr (pow_le_pow_right₀ hs hle))
    · exact mul_nonneg
        (sub_nonneg.mpr (Nat.cast_le.mpr hle))
        (sub_nonneg.mpr (pow_le_pow_right₀ hs hle))
  have hexpand : (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) - (p.2 : ℝ)) * (s ^ p.1 - s ^ p.2)) =
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) * s ^ p.1 - (p.1 : ℝ) * s ^ p.2) -
        ((p.2 : ℝ) * s ^ p.1 - (p.2 : ℝ) * s ^ p.2) := by
    funext p
    ring
  rw [hexpand,
    integral_sub (f := fun p : ℕ × ℕ ↦ (p.1 : ℝ) * s ^ p.1 - (p.1 : ℝ) * s ^ p.2)
      (g := fun p : ℕ × ℕ ↦ (p.2 : ℝ) * s ^ p.1 - (p.2 : ℝ) * s ^ p.2)
      (h1.sub h2) (h3.sub h4),
    integral_sub h1 h2, integral_sub h3 h4] at hnonneg
  have hi1 : ∫ p : ℕ × ℕ, (p.1 : ℝ) * s ^ p.1 ∂(μ.prod μ) = pgfFirstMoment s μ := by
    rw [integral_fun_fst (fun k : ℕ ↦ (k : ℝ) * s ^ k), probReal_univ, one_smul,
      ← pgfFirstMoment_def]
  have hi2 : ∫ p : ℕ × ℕ, (p.1 : ℝ) * s ^ p.2 ∂(μ.prod μ) =
      offspringMean μ * TauCeti.Probability.pgf id μ s := by
    rw [integral_prod_mul (fun k : ℕ ↦ (k : ℝ)) (fun k : ℕ ↦ s ^ k),
      ← offspringMean_def, TauCeti.Probability.pgf_def]
    simp only [id_eq]
  have hi3 : ∫ p : ℕ × ℕ, (p.2 : ℝ) * s ^ p.1 ∂(μ.prod μ) =
      TauCeti.Probability.pgf id μ s * offspringMean μ := by
    have hcomm : (fun p : ℕ × ℕ ↦ (p.2 : ℝ) * s ^ p.1) =
        fun p : ℕ × ℕ ↦ s ^ p.1 * (p.2 : ℝ) := funext fun p ↦ mul_comm _ _
    rw [hcomm, integral_prod_mul (fun k : ℕ ↦ s ^ k) (fun k : ℕ ↦ (k : ℝ)),
      TauCeti.Probability.pgf_def, ← offspringMean_def]
    simp only [id_eq]
  have hi4 : ∫ p : ℕ × ℕ, (p.2 : ℝ) * s ^ p.2 ∂(μ.prod μ) = pgfFirstMoment s μ := by
    rw [integral_fun_snd (fun k : ℕ ↦ (k : ℝ) * s ^ k), probReal_univ, one_smul,
      ← pgfFirstMoment_def]
  rw [hi1, hi2, hi3, hi4] at hnonneg
  linarith

end ComonotoneCovariance

end Papers.arxiv_2502_02535
