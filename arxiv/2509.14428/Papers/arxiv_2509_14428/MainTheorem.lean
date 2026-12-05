module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haolin Zou, Heyuan Yao, Victor H. de la Peña,
   "A Scalable Formula for the Moments of a Family of Self-Normalized Statistics",
   arXiv:2509.14428 (v1), https://arxiv.org/abs/2509.14428v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Order.Fin.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Tilted

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Tilted

/-!
# Moments of Self-Normalized Statistics via Exponential Tilting

This file formalizes the general expectation representation for self-normalized ratio statistics
of non-negative observations from Haolin Zou, Heyuan Yao, and Victor H. de la Peña,
*A Scalable Formula for the Moments of a Family of Self-Normalized Statistics*
(`arXiv:2509.14428v1`), in Lean with standard axioms.

Given independent non-negative random variables $X_1, \dots, X_n$ with marginal laws
$\mu_1, \dots, \mu_n$, sample sum $S_n = \sum_{i=1}^n X_i$, a measurable numerator statistic
$T : \mathbb{R}^n \to \mathbb{R}$ vanishing at zero, a positive normalization power $\alpha > 0$,
and a boundary value $r \in \mathbb{R}$ assigned on the all-zero event $\mathbf{X} = \mathbf{0}$,
the self-normalized statistic
$$V(\mathbf{X}) = \begin{cases} T(\mathbf{X}) / S_n^\alpha, & \mathbf{X} \neq \mathbf{0}, \\
  r, & \mathbf{X} = \mathbf{0} \end{cases}$$
has expectation expressed as a one-dimensional Gamma-weighted integral over $(0, \infty)$ of the
product of Laplace transforms $L_i(\lambda) = \int e^{-\lambda x}\,d\mu_i(x)$ multiplied by the
expectation of $T$ under the product of exponentially tilted laws $\mu_i^{(\lambda)}$, plus the
all-zero boundary contribution $r \prod_{i=1}^n \mathbb{P}(X_i = 0)$.

## Main declarations

* `Papers.arxiv_2509_14428.sampleSum` and `Papers.arxiv_2509_14428.sampleMean` (abbreviating
  `ProbabilityTheory.sampleMean`): the sample sum $S_n = \sum_{i=1}^n x_i$ and sample mean
  $\bar{x}_n = n^{-1} S_n$.
* `Papers.arxiv_2509_14428.selfNormStat`: the self-normalized ratio statistic $V(\mathbf{x})$
  taking value $r$ at $\mathbf{x} = \mathbf{0}$ and $T(\mathbf{x}) / S_n^\alpha$ otherwise, together
  with positive-power closure (`selfNormStat_pow`, `selfNormStat_rpow`).
* `Papers.arxiv_2509_14428.theilNumerator` and `Papers.arxiv_2509_14428.sampleTheilIndex`:
  the sample Theil $T$ index, its non-negativity, and scale invariance.
* `Papers.arxiv_2509_14428.inv_rpow_eq_inv_gamma_mul_integral_Ioi` and
  `Papers.arxiv_2509_14428.selfNormStat_indicator_pos_eq_integral`: the Gamma integral identity
  $x^{-\alpha} = \Gamma(\alpha)^{-1} \int_0^\infty \lambda^{\alpha-1} e^{-\lambda x}\,d\lambda$ and
  the resulting integral representation of $V(\mathbf{x}) \mathbf{1}_{\{S_n > 0\}}$.
* `Papers.arxiv_2509_14428.laplaceTransform`, `Papers.arxiv_2509_14428.expTilt`, and
  `Papers.arxiv_2509_14428.jointExpTilt`: the Laplace transform $L(\lambda)$, univariate
  exponential tilting $\mu^{(\lambda)}$, finite polynomial moments for $\lambda > 0$, density
  tilting with respect to Lebesgue measure, and product exponential tilting.
* `Papers.arxiv_2509_14428.expectation_selfNormStat` and
  `Papers.arxiv_2509_14428.expectation_selfNormStat_iid`: the main expectation representation for
  independent non-identically distributed observations and its i.i.d. specialization.
* `Papers.arxiv_2509_14428.uStatistic` (abbreviating `ProbabilityTheory.empiricalUStat`),
  `Papers.arxiv_2509_14428.expectation_selfNormStat_uStatistic_iid`,
  `Papers.arxiv_2509_14428.poissonMeasure_tilted_neg_mul`,
  `Papers.arxiv_2509_14428.poissonMeasure_tilted_neg_mul_ne_printed`, and
  `Papers.arxiv_2509_14428.poissonMeasure_tilted_neg_mul_ne_printed_one`: order-$k$ U-statistic
  reduction under product measures, exponential tilting of Poisson laws, and formal disproofs of
  the printed $\mathrm{Poisson}(\mu e^\lambda)$ sign error.
* `Papers.arxiv_2509_14428.expectation_selfNormStat_noniid_atom_zero_witness` and
  `Papers.arxiv_2509_14428.expectation_selfNormStat_uStatistic_iid_witness`: unconditional
  non-degenerate witnesses with strictly positive atoms at zero and nonzero boundary contributions.

## Source correspondence

* `\label{equ: Gamma Function}` (Section 1.2): `gamma_eq_integral_Ioi`.
* `\label{equ: important identity}` and `\label{eq:Gamma Density Rewrite}` (Sections 1.1 and 2.1):
  `inv_rpow_eq_inv_gamma_mul_integral_Ioi` and `selfNormStat_indicator_pos_eq_integral`.
* `\label{eq:Self-normalized Statistics}` (Section 2.1): `selfNormStat`.
* Remark 2 (Section 2.1, positive powers of $V$): `selfNormStat_pow`, `selfNormStat_rpow`.
* Example 3 (Section 2.1, Theil index): `theilNumerator`, `sampleTheilIndex`,
  `theilNumerator_nonneg`, `sampleTheilIndex_const_mul`.
* `\label{equ: Laplace Transform}` (Section 2.1, Definition 1): `laplaceTransform`.
* `\label{eq:Titled}` (Section 2.1, Definition 2, and continuous density note): `expTilt`,
  `expTilt_withDensity_ofReal`, `jointExpTilt`, `prod_laplaceTransform_mul_integral_jointExpTilt`.
* `\label{thm: generalized Brown}` (Section 2.1, Theorem 1): `expectation_selfNormStat`,
  `integrableOn_selfNormStat_tiltKernel`, `expectation_selfNormStat_noniid_atom_zero_witness`.
* `\label{col:generalized Brown_iid}` (Section 2.1, Corollary 1): `expectation_selfNormStat_iid`,
  `integrableOn_selfNormStat_tiltKernel_iid`.
* Remark 3 (Section 2.1, U-statistics and Poisson tilting): `uStatistic`, `integral_uStatistic_pi`,
  `expectation_selfNormStat_uStatistic_iid`, `expectation_selfNormStat_uStatistic_iid_witness`,
  `poissonMeasure_tilted_neg_mul`, `poissonMeasure_tilted_neg_mul_ne_printed`,
  `poissonMeasure_tilted_neg_mul_ne_printed_one`.

## Formalization Notes

* In Section 2.1, Remark 3 (`DraftMar27.tex`, line 388), after writing the tilted Poisson mass as
  proportional to $(\mu e^{-\lambda})^x / x!$, the final inline expression prints
  $\mathrm{Poisson}(\mu e^\lambda)$, omitting the minus sign in the exponent; the tilted rate is
  $\mu e^{-\lambda}$, formalized in `poissonMeasure_tilted_neg_mul`, and the printed formula is
  disproved for every $\mu > 0$ and $\lambda \neq 0$ in `poissonMeasure_tilted_neg_mul_ne_printed`
  (and concretely at $\mu = 1, \lambda = 1$ in `poissonMeasure_tilted_neg_mul_ne_printed_one`).
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2509_14428

/-! ### Sample sum and sample mean -/

/-- The sample sum $S_n(\mathbf{x}) = \sum_{i=1}^n x_i$ of an $n$-tuple of real observations. -/
def sampleSum {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i

/-- Definitional unfolding equation for `sampleSum`. -/
theorem sampleSum_def {n : ℕ} (x : Fin n → ℝ) : sampleSum x = ∑ i, x i := by rfl

/-- The sample sum of the zero tuple is zero. -/
@[simp, grind =]
theorem sampleSum_zero {n : ℕ} : sampleSum (0 : Fin n → ℝ) = 0 := by simp [sampleSum]

/-- Scaling every coordinate by $c$ scales `sampleSum` by $c$. -/
theorem sampleSum_const_mul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    sampleSum (fun i ↦ c * x i) = c * sampleSum x := by
  simp [sampleSum, Finset.mul_sum]

/-- If every coordinate of $\mathbf{x}$ is non-negative, then `sampleSum x` is non-negative. -/
theorem sampleSum_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ sampleSum x :=
  Finset.sum_nonneg fun i _ ↦ hx i

/-- For a tuple with non-negative coordinates, `sampleSum x = 0` holds if and only if `x = 0`. -/
theorem sampleSum_eq_zero_iff_of_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sampleSum x = 0 ↔ x = 0 := by
  rw [sampleSum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hx i]
  simp [funext_iff]

/-- For a tuple with non-negative coordinates, `0 < sampleSum x` holds if and only if `x ≠ 0`. -/
theorem sampleSum_pos_iff_of_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 < sampleSum x ↔ x ≠ 0 := by
  rw [← not_iff_not, not_lt, not_ne_iff]
  exact ⟨fun h ↦ (sampleSum_eq_zero_iff_of_nonneg hx).mp (le_antisymm h (sampleSum_nonneg hx)),
    fun h ↦ (h ▸ sampleSum_zero).le⟩

/-- The sample sum is measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_sampleSum {n : ℕ} : Measurable (sampleSum (n := n)) := by
  unfold sampleSum
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i

/-- The sample mean $\bar{x}_n = n^{-1} \sum_{i=1}^n x_i$ of an $n$-tuple of real observations,
abbreviating `ProbabilityTheory.sampleMean`. -/
noncomputable abbrev sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean x

/-- Definitional unfolding equation for `sampleMean`. -/
theorem sampleMean_def {n : ℕ} (x : Fin n → ℝ) : sampleMean x = (n : ℝ)⁻¹ * sampleSum x := by
  rw [sampleMean, ProbabilityTheory.sampleMean_apply, Fintype.card_fin, div_eq_inv_mul,
    sampleSum_def]

/-- The sample mean of the zero tuple is zero. -/
theorem sampleMean_zero {n : ℕ} : sampleMean (0 : Fin n → ℝ) = 0 := by
  rw [sampleMean_def, sampleSum_zero, mul_zero]

/-- Scaling every coordinate by $c$ scales `sampleMean` by $c$. -/
theorem sampleMean_const_mul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    sampleMean (fun i ↦ c * x i) = c * sampleMean x :=
  ProbabilityTheory.sampleMean_const_mul c x

/-- Multiplying the sample mean by $n \neq 0$ recovers the sample sum. -/
theorem mul_sampleMean_eq_sampleSum {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ) :
    (n : ℝ) * sampleMean x = sampleSum x := by
  rw [sampleMean_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

/-- The sample mean is measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_sampleMean {n : ℕ} : Measurable (sampleMean (n := n)) := by
  have h : (sampleMean (n := n)) = fun x ↦ (n : ℝ)⁻¹ * sampleSum x :=
    funext fun x ↦ sampleMean_def x
  rw [h]
  exact measurable_const.mul measurable_sampleSum

/-! ### Self-normalized statistics, power closure, and the sample Theil index -/

/-- The self-normalized ratio statistic $V(\mathbf{x})$ taking value $r$ when $\mathbf{x} = 0$ and
$T(\mathbf{x}) / S_n(\mathbf{x})^\alpha$ when $\mathbf{x} \neq 0$. -/
noncomputable def selfNormStat {n : ℕ} (T : (Fin n → ℝ) → ℝ) (α r : ℝ) (x : Fin n → ℝ) : ℝ :=
  if x = 0 then r else T x / sampleSum x ^ α

/-- Definitional unfolding equation for `selfNormStat`. -/
theorem selfNormStat_def {n : ℕ} (T : (Fin n → ℝ) → ℝ) (α r : ℝ) (x : Fin n → ℝ) :
    selfNormStat T α r x = if x = 0 then r else T x / sampleSum x ^ α := by rfl

/-- Evaluating `selfNormStat` at the zero tuple returns the boundary constant $r$. -/
@[simp, grind =]
theorem selfNormStat_zero {n : ℕ} (T : (Fin n → ℝ) → ℝ) (α r : ℝ) : selfNormStat T α r 0 = r := by
  simp [selfNormStat]

/-- Away from the zero tuple, `selfNormStat` equals $T(\mathbf{x}) / S_n(\mathbf{x})^\alpha$. -/
theorem selfNormStat_of_ne_zero {n : ℕ} (T : (Fin n → ℝ) → ℝ) (α r : ℝ) {x : Fin n → ℝ}
    (hx : x ≠ 0) : selfNormStat T α r x = T x / sampleSum x ^ α := by
  simp [selfNormStat, hx]

/-- When all coordinates are non-negative and the sample sum is strictly positive,
`selfNormStat` equals $T(\mathbf{x}) / S_n(\mathbf{x})^\alpha$. -/
theorem selfNormStat_of_sampleSum_pos {n : ℕ} (T : (Fin n → ℝ) → ℝ) (α r : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hpos : 0 < sampleSum x) :
    selfNormStat T α r x = T x / sampleSum x ^ α :=
  selfNormStat_of_ne_zero T α r ((sampleSum_pos_iff_of_nonneg hx).mp hpos)

/-- If the numerator statistic $T$ is measurable, then `selfNormStat T α r` is measurable. -/
@[fun_prop]
theorem measurable_selfNormStat {n : ℕ} {T : (Fin n → ℝ) → ℝ} (hT : Measurable T) (α r : ℝ) :
    Measurable (selfNormStat T α r) := by
  classical
  exact Measurable.ite (measurableSet_singleton (0 : Fin n → ℝ)) measurable_const
    (hT.div (measurable_sampleSum.pow_const α))

/-- Almost-everywhere boundedness on a probability space implies integrability of `selfNormStat`. -/
theorem integrable_selfNormStat_of_ae_bdd {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {n : ℕ} {X : Fin n → Ω → ℝ} {T : (Fin n → ℝ) → ℝ} {α r C : ℝ}
    (hX : ∀ i, AEMeasurable (X i) ℙ) (hT : Measurable T)
    (hBdd : ∀ᵐ ω ∂ℙ, |selfNormStat T α r (fun i ↦ X i ω)| ≤ C) :
    Integrable (fun ω ↦ selfNormStat T α r (fun i ↦ X i ω)) ℙ := by
  refine Integrable.of_bound
    ((measurable_selfNormStat hT α r).aestronglyMeasurable.comp_aemeasurable
      (AEMeasurable.of_eval hX)) C ?_
  filter_upwards [hBdd] with ω hω
  rwa [Real.norm_eq_abs]

/-- Raising a self-normalized statistic to a natural power $k \ge 1$ yields a self-normalized
statistic with numerator $T^k$, exponent $\alpha k$, and boundary value $r^k$. -/
theorem selfNormStat_pow {n : ℕ} (T : (Fin n → ℝ) → ℝ) (α r : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (selfNormStat T α r x) ^ k = selfNormStat (fun y ↦ T y ^ k) (α * (k : ℝ)) (r ^ k) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  by_cases hx0 : x = 0
  · subst hx0; simp
  · rw [selfNormStat_of_ne_zero _ _ _ hx0, selfNormStat_of_ne_zero _ _ _ hx0, div_pow,
      ← Real.rpow_natCast (sampleSum x ^ α) (m + 1), ← Real.rpow_mul (sampleSum_nonneg hx)]

/-- Raising a non-negative self-normalized statistic to a real power $k$ yields a self-normalized
statistic with numerator $T^k$, exponent $\alpha k$, and boundary value $r^k$. -/
theorem selfNormStat_rpow {n : ℕ} (T : (Fin n → ℝ) → ℝ) (α r k : ℝ)
    {x : Fin n → ℝ} (hTx : 0 ≤ T x) (hx : ∀ i, 0 ≤ x i) :
    (selfNormStat T α r x) ^ k = selfNormStat (fun y ↦ T y ^ k) (α * k) (r ^ k) x := by
  by_cases hx0 : x = 0
  · subst hx0; simp only [selfNormStat_zero]
  · have hS : 0 ≤ sampleSum x := sampleSum_nonneg hx
    rw [selfNormStat_of_ne_zero _ _ _ hx0, selfNormStat_of_ne_zero _ _ _ hx0,
      Real.div_rpow hTx (Real.rpow_nonneg hS α), ← Real.rpow_mul hS]

/-- The numerator $\sum_{i=1}^n x_i \log(x_i / \bar{x}_n)$ of the sample Theil index. -/
noncomputable def theilNumerator {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * Real.log (x i / sampleMean x)

/-- Definitional unfolding equation for `theilNumerator`. -/
theorem theilNumerator_def {n : ℕ} (x : Fin n → ℝ) :
    theilNumerator x = ∑ i, x i * Real.log (x i / sampleMean x) := by rfl

/-- The Theil numerator vanishes at the zero tuple. -/
@[simp, grind =]
theorem theilNumerator_zero {n : ℕ} : theilNumerator (0 : Fin n → ℝ) = 0 := by
  simp [theilNumerator]

/-- The sample Theil $T$ index, realized as `selfNormStat theilNumerator 1 r`. -/
noncomputable def sampleTheilIndex {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : ℝ :=
  selfNormStat theilNumerator 1 r x

/-- Definitional unfolding equation for `sampleTheilIndex`. -/
theorem sampleTheilIndex_def {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    sampleTheilIndex r x = selfNormStat theilNumerator 1 r x := by rfl

/-- At the zero tuple, `sampleTheilIndex r 0 = r`. -/
@[simp, grind =]
theorem sampleTheilIndex_zero {n : ℕ} (r : ℝ) : sampleTheilIndex (n := n) r 0 = r := by
  simp [sampleTheilIndex]

/-- Away from the zero tuple, `sampleTheilIndex r x = theilNumerator x / sampleSum x`. -/
theorem sampleTheilIndex_of_ne_zero {n : ℕ} (r : ℝ) {x : Fin n → ℝ} (hx : x ≠ 0) :
    sampleTheilIndex r x = theilNumerator x / sampleSum x := by
  rw [sampleTheilIndex, selfNormStat_of_ne_zero _ _ _ hx, Real.rpow_one]

/-- The Theil numerator is measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_theilNumerator {n : ℕ} : Measurable (theilNumerator (n := n)) := by
  unfold theilNumerator
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).mul
    (Real.measurable_log.comp ((measurable_pi_apply i).div measurable_sampleMean))

/-- The sample Theil index is measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_sampleTheilIndex {n : ℕ} (r : ℝ) :
    Measurable (sampleTheilIndex (n := n) r) := by
  unfold sampleTheilIndex
  exact measurable_selfNormStat measurable_theilNumerator 1 r

/-- For non-negative observations, the Theil numerator is non-negative by the Gibbs inequality
$u \log(u / m) \ge u - m$. -/
theorem theilNumerator_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ theilNumerator x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [theilNumerator]
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hS : 0 < sampleSum x := (sampleSum_pos_iff_of_nonneg hx).mpr hx0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hm_pos : 0 < sampleMean x := by rw [sampleMean_def]; positivity
  have hterm : ∀ i : Fin n, x i - sampleMean x ≤ x i * Real.log (x i / sampleMean x) := fun i ↦ by
    rcases (hx i).eq_or_lt with hxi | hxi
    · rw [← hxi]; simp only [zero_sub, zero_mul, neg_nonpos]; exact hm_pos.le
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hxi)
      have hinv : Real.log (sampleMean x / x i) = -Real.log (x i / sampleMean x) := by
        rw [← inv_div, Real.log_inv]
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hxi.le
      have hdiv : x i * (sampleMean x / x i - 1) = sampleMean x - x i := by field_simp [hxi.ne']
      linarith
  calc
    0 = ∑ i : Fin n, (x i - sampleMean x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sampleMean_eq_sampleSum hn, ← sampleSum_def, sub_self]
    _ ≤ ∑ i : Fin n, x i * Real.log (x i / sampleMean x) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = theilNumerator x := (theilNumerator_def x).symm

/-- The sample Theil index is invariant under positive scalar multiplication of the sample. -/
theorem sampleTheilIndex_const_mul {n : ℕ} {c : ℝ} (hc : 0 < c) (r : ℝ) (x : Fin n → ℝ) :
    sampleTheilIndex r (fun i ↦ c * x i) = sampleTheilIndex r x := by
  by_cases hx0 : x = 0
  · subst hx0
    have hc0 : (fun i : Fin n ↦ c * (0 : Fin n → ℝ) i) = 0 := by ext; simp
    rw [hc0, sampleTheilIndex_zero]
  · have hcx0 : (fun i : Fin n ↦ c * x i) ≠ 0 := fun h ↦
      hx0 (funext fun i ↦ (mul_eq_zero.mp (congrFun h i)).resolve_left hc.ne')
    rw [sampleTheilIndex_of_ne_zero r hcx0, sampleTheilIndex_of_ne_zero r hx0, sampleSum_const_mul]
    have hnum : theilNumerator (fun i ↦ c * x i) = c * theilNumerator x := by
      rw [theilNumerator, theilNumerator, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sampleMean_const_mul, mul_div_mul_left _ _ hc.ne', mul_assoc]
    rw [hnum, mul_div_mul_left _ _ hc.ne']

/-! ### Gamma function and Gamma density rewrite -/

/-- Euler's integral representation $\Gamma(\alpha) = \int_0^\infty t^{\alpha - 1} e^{-t}\,dt$ for
$\alpha > 0$. -/
theorem gamma_eq_integral_Ioi {α : ℝ} (hα : 0 < α) :
    Real.Gamma α = ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-t) := by
  rw [Real.Gamma_eq_integral hα]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Integrability of $\lambda \mapsto \lambda^{\alpha - 1} e^{-\lambda x}$ on $(0, \infty)$ for
$\alpha > 0$ and $x > 0$. -/
private theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    IntegrableOn (fun lam : ℝ ↦ lam ^ (α - 1) * Real.exp (-lam * x)) (Set.Ioi (0 : ℝ)) := by
  have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (α - 1)) (Set.Ioi (0 * x)) := by
    simpa using Real.GammaIntegral_convergent hα
  have h1 := (integrableOn_Ioi_comp_mul_right_iff
    (fun t : ℝ ↦ Real.exp (-t) * t ^ (α - 1)) 0 hx).mpr h0
  refine IntegrableOn.congr_fun (Integrable.const_mul h1 (x ^ (α - 1))⁻¹) (fun lam hlam ↦ ?_)
    measurableSet_Ioi
  rw [Real.mul_rpow (mem_Ioi.mp hlam).le hx.le]
  have hne : x ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hexp : Real.exp (-(lam * x)) = Real.exp (-lam * x) := by ring_nf
  rw [hexp]
  field_simp [hne]

/-- The Gamma density identity
$1 / x^\alpha = \Gamma(\alpha)^{-1} \int_0^\infty \lambda^{\alpha-1} e^{-\lambda x}\,d\lambda$
for $\alpha > 0$ and $x > 0$. -/
theorem inv_rpow_eq_inv_gamma_mul_integral_Ioi {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    1 / x ^ α =
      (Real.Gamma α)⁻¹ * ∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) * Real.exp (-lam * x) := by
  have hcomm : (∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) * Real.exp (-lam * x)) =
      ∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) * Real.exp (-(x * lam)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by congr 2; ring
  have hGamma : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [hcomm, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hx, Real.div_rpow zero_le_one hx.le,
    Real.one_rpow]
  field_simp [hGamma]

/-- Compact integral representation of $V(\mathbf{x}) \mathbf{1}_{\{S_n(\mathbf{x}) > 0\}}$ on the
non-negative orthant when $T(\mathbf{0}) = 0$ and $\alpha > 0$. -/
theorem selfNormStat_indicator_pos_eq_integral {n : ℕ} {T : (Fin n → ℝ) → ℝ} {α : ℝ} (r : ℝ)
    (hα : 0 < α) (hT0 : T 0 = 0) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (if 0 < sampleSum x then selfNormStat T α r x else 0) =
      (Real.Gamma α)⁻¹ *
        ∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) * T x * Real.exp (-lam * sampleSum x) := by
  split_ifs with hpos
  · rw [selfNormStat_of_sampleSum_pos T α r hx hpos, div_eq_mul_one_div,
      inv_rpow_eq_inv_gamma_mul_integral_Ioi hα hpos]
    have hfactor : (∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) * T x * Real.exp (-lam * sampleSum x)) =
        T x * ∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) * Real.exp (-lam * sampleSum x) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hfactor]; ring
  · obtain rfl : x = 0 := (sampleSum_eq_zero_iff_of_nonneg hx).mp
      (le_antisymm (not_lt.mp hpos) (sampleSum_nonneg hx))
    simp [hT0]

/-! ### Laplace transform and exponentially tilted measures -/

/-- The Laplace transform $L_\mu(\lambda) = \int_{\mathbb{R}} e^{-\lambda x}\,d\mu(x)$ of a real
measure $\mu$. -/
noncomputable def laplaceTransform (μ : Measure ℝ) (lam : ℝ) : ℝ := ∫ x, Real.exp (-lam * x) ∂μ

/-- Definitional unfolding equation for `laplaceTransform`. -/
theorem laplaceTransform_def (μ : Measure ℝ) (lam : ℝ) :
    laplaceTransform μ lam = ∫ x, Real.exp (-lam * x) ∂μ := by rfl

/-- `laplaceTransform μ lam` coincides with the moment-generating function of `id` at `-lam`. -/
theorem laplaceTransform_eq_mgf (μ : Measure ℝ) (lam : ℝ) :
    laplaceTransform μ lam = ProbabilityTheory.mgf id μ (-lam) := by
  simp [laplaceTransform, ProbabilityTheory.mgf]

/-- If $X$ has law $\mu$ under $\mathbb{P}$, then $\mathbb{E}[e^{-\lambda X}] = L_\mu(\lambda)$. -/
theorem laplaceTransform_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hX : ProbabilityTheory.HasLaw X μ ℙ) (lam : ℝ) :
    (∫ ω, Real.exp (-lam * X ω) ∂ℙ) = laplaceTransform μ lam := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-lam * x)) μ :=
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
  simpa [laplaceTransform, Function.comp_def] using hX.integral_comp hm

/-- On a probability measure supported on $[0, \infty)$, $x \mapsto e^{-\lambda x}$ is integrable
for every $\lambda \ge 0$. -/
theorem integrable_exp_neg_mul_of_ae_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun x : ℝ ↦ Real.exp (-lam * x)) μ := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [hμ] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith

/-- For a probability measure supported on $[0, \infty)$ and $\lambda \ge 0$, the Laplace transform
is strictly positive. -/
theorem laplaceTransform_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {lam : ℝ} (hlam : 0 ≤ lam) : 0 < laplaceTransform μ lam :=
  integral_exp_pos (integrable_exp_neg_mul_of_ae_nonneg hμ hlam)

/-- For a probability measure supported on $[0, \infty)$ and $\lambda \ge 0$, the Laplace transform
is at most $1$. -/
theorem laplaceTransform_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {lam : ℝ} (hlam : 0 ≤ lam) : laplaceTransform μ lam ≤ 1 := by
  calc
    laplaceTransform μ lam = ∫ x, Real.exp (-lam * x) ∂μ := laplaceTransform_def μ lam
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := by
      refine integral_mono_ae (integrable_exp_neg_mul_of_ae_nonneg hμ hlam) (integrable_const 1) ?_
      filter_upwards [hμ] with x hx
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    _ = 1 := by simp

/-- At $\lambda = 0$, the Laplace transform of a probability measure equals $1$. -/
@[simp, grind =]
theorem laplaceTransform_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    laplaceTransform μ 0 = 1 := by simp [laplaceTransform]

/-- For an s-finite measure $\mu$, $\lambda \mapsto L_\mu(\lambda)$ is measurable. -/
@[fun_prop]
theorem measurable_laplaceTransform (μ : Measure ℝ) [SFinite μ] :
    Measurable (laplaceTransform μ) := by
  unfold laplaceTransform
  have hmeas : StronglyMeasurable fun p : ℝ × ℝ ↦ Real.exp (-p.1 * p.2) :=
    (Continuous.measurable (by fun_prop)).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right' (ν := μ) hmeas).measurable

/-- The exponentially tilted measure $\mu^{(\lambda)}$ with Radon-Nikodym density
$e^{-\lambda x} / L_\mu(\lambda)$ with respect to $\mu$. -/
noncomputable def expTilt (μ : Measure ℝ) (lam : ℝ) : Measure ℝ := μ.tilted (fun x ↦ -lam * x)

/-- Definitional unfolding equation for `expTilt`. -/
theorem expTilt_def (μ : Measure ℝ) (lam : ℝ) : expTilt μ lam = μ.tilted (fun x ↦ -lam * x) := by
  rfl

/-- Tilting a probability measure at $\lambda = 0$ leaves it unchanged. -/
@[simp, grind =]
theorem expTilt_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] : expTilt μ 0 = μ := by simp [expTilt]

/-- Evaluation of `expTilt μ lam` on a measurable set as a Lebesgue integral against $\mu$. -/
theorem expTilt_apply (μ : Measure ℝ) (lam : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    expTilt μ lam s =
      ∫⁻ x in s, ENNReal.ofReal (Real.exp (-lam * x) / laplaceTransform μ lam) ∂μ := by
  rw [expTilt, tilted_apply' _ _ hs, laplaceTransform]

/-- Bochner integral under `expTilt μ lam` rewritten as a weighted integral under $\mu$. -/
theorem integral_expTilt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (lam : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂expTilt μ lam =
      ∫ x, (Real.exp (-lam * x) / laplaceTransform μ lam) • g x ∂μ := by
  rw [expTilt, integral_tilted, laplaceTransform]

/-- When $\mu$ is a probability measure supported on $[0, \infty)$ and $\lambda \ge 0$,
`expTilt μ lam` is a probability measure. -/
theorem isProbabilityMeasure_expTilt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {lam : ℝ} (hlam : 0 ≤ lam) : IsProbabilityMeasure (expTilt μ lam) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_mul_of_ae_nonneg hμ hlam)

/-- Non-negativity $\mu$-almost everywhere transfers to `expTilt μ lam`. -/
theorem ae_nonneg_expTilt {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (lam : ℝ) :
    ∀ᵐ x ∂expTilt μ lam, 0 ≤ x := (tilted_absolutelyContinuous μ _).ae_le hμ

/-- Strict positivity $\mu$-almost everywhere transfers to `expTilt μ lam`. -/
theorem ae_pos_expTilt {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 < x) (lam : ℝ) :
    ∀ᵐ x ∂expTilt μ lam, 0 < x := (tilted_absolutelyContinuous μ _).ae_le hμ

/-- Pointwise bound $x^k e^{-\lambda x} \le k! / \lambda^k$ for $x \ge 0$ and $\lambda > 0$. -/
private theorem pow_mul_exp_neg_mul_le {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-lam * x) ≤ (k ! : ℝ) / lam ^ k := by
  have hfac := Real.pow_div_factorial_le_exp (lam * x) (by positivity) k
  have hkpos : (0 : ℝ) < k ! := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow : x ^ k * lam ^ k ≤ (k ! : ℝ) * Real.exp (lam * x) := by
    have h1 := (div_le_iff₀ hkpos).mp hfac
    rwa [mul_pow, mul_comm (lam ^ k), mul_comm (Real.exp (lam * x))] at h1
  refine (le_div_iff₀ (pow_pos hlam k)).mpr ?_
  have h2 := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-lam * x)).le
  have h3 : (k ! : ℝ) * Real.exp (lam * x) * Real.exp (-lam * x) = k ! := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have h4 : x ^ k * lam ^ k * Real.exp (-lam * x) = x ^ k * Real.exp (-lam * x) * lam ^ k := by ring
  linarith

/-- For $\lambda > 0$ and $\mu$ a probability measure supported on $[0, \infty)$, every polynomial
moment $x \mapsto x^k$ is integrable under `expTilt μ lam`. -/
theorem integrable_pow_expTilt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (expTilt μ lam) := by
  rw [expTilt, integrable_tilted_iff (integrable_exp_neg_mul_of_ae_nonneg hμ hlam.le)]
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
    ((k ! : ℝ) / lam ^ k) ?_
  filter_upwards [hμ] with x hx
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact pow_mul_exp_neg_mul_le hlam hx k

/-- For $\lambda > 0$ and $\mu$ a probability measure supported on $[0, \infty)$, the identity is
integrable under `expTilt μ lam`. -/
theorem integrable_id_expTilt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {lam : ℝ} (hlam : 0 < lam) : Integrable id (expTilt μ lam) :=
  (integrable_pow_expTilt hμ hlam 1).congr (ae_of_all _ fun x ↦ pow_one x)

/-- For $\lambda > 0$ and $\mu$ a probability measure supported on $[0, \infty)$, the identity
belongs to $L^2(\mu^{(\lambda)})$. -/
theorem memLp_two_id_expTilt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {lam : ℝ} (hlam : 0 < lam) : MemLp id 2 (expTilt μ lam) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_pow_expTilt hμ hlam 2)

/-- When $\mu$ has Lebesgue density $f \ge 0$, `expTilt μ lam` has Lebesgue density
$x \mapsto f(x) e^{-\lambda x} / L_\mu(\lambda)$ (reducing to the zero measure on both sides when
$x \mapsto e^{-\lambda x}$ is not $\mu$-integrable). -/
theorem expTilt_withDensity_ofReal {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (lam : ℝ) :
    expTilt (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) lam =
      volume.withDensity fun x ↦
        ENNReal.ofReal
          (f x * Real.exp (-lam * x) /
            laplaceTransform (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) lam) := by
  rw [expTilt, TauCeti.tilted_withDensity hf_meas.ennreal_ofReal.aemeasurable (by fun_prop),
    ← laplaceTransform_def]
  congr with x
  rw [← ENNReal.ofReal_mul (hf_nonneg x), mul_div_assoc]

/-! ### Joint exponential tilting on finite products -/

/-- The joint exponentially tilted product measure $\prod_{i=1}^n \mu_i^{(\lambda)}$ on
$\mathbb{R}^n$. -/
noncomputable def jointExpTilt {n : ℕ} (μ : Fin n → Measure ℝ) (lam : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ expTilt (μ i) lam

/-- Definitional unfolding equation for `jointExpTilt`. -/
theorem jointExpTilt_def {n : ℕ} (μ : Fin n → Measure ℝ) (lam : ℝ) :
    jointExpTilt μ lam = Measure.pi fun i ↦ expTilt (μ i) lam := by rfl

/-- For an identical marginal $\mu$, `jointExpTilt` is the $n$-fold product of `expTilt μ lam`. -/
theorem jointExpTilt_const {n : ℕ} (μ : Measure ℝ) (lam : ℝ) :
    jointExpTilt (fun _ : Fin n ↦ μ) lam = Measure.pi fun _ : Fin n ↦ expTilt μ lam := by rfl

/-- When each $\mu_i$ is a probability measure supported on $[0, \infty)$ and $\lambda \ge 0$,
`jointExpTilt μ lam` is a probability measure. -/
theorem isProbabilityMeasure_jointExpTilt {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ x) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (jointExpTilt μ lam) := by
  let _ : ∀ i, IsProbabilityMeasure (expTilt (μ i) lam) :=
    fun i ↦ isProbabilityMeasure_expTilt (hμ i) hlam
  rw [jointExpTilt]; infer_instance

/-- Radon-Nikodym identification of `jointExpTilt μ lam` with respect to `Measure.pi μ`. -/
private theorem jointExpTilt_eq_withDensity {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ x) {lam : ℝ} (hlam : 0 ≤ lam) :
    jointExpTilt μ lam =
      (Measure.pi μ).withDensity fun x ↦
        ENNReal.ofReal (Real.exp (-lam * sampleSum x) / ∏ i, laplaceTransform (μ i) lam) := by
  have hLpos : ∀ i, 0 < laplaceTransform (μ i) lam := fun i ↦ laplaceTransform_pos (hμ i) hlam
  let g : Fin n → ℝ → ℝ≥0∞ := fun i y ↦
    ENNReal.ofReal (Real.exp (-lam * y) / laplaceTransform (μ i) lam)
  have hg_meas : ∀ i, Measurable (g i) := fun _ ↦
    ((Continuous.measurable (by fun_prop)).div_const _).ennreal_ofReal
  let _ : ∀ i, IsProbabilityMeasure ((μ i).withDensity (g i)) := fun i ↦ by
    change IsProbabilityMeasure (expTilt (μ i) lam)
    exact isProbabilityMeasure_expTilt (hμ i) hlam
  change Measure.pi (fun i ↦ (μ i).withDensity (g i)) = _
  rw [TauCeti.pi_withDensity μ hg_meas]
  congr with x
  dsimp only [g]
  rw [sampleSum, Finset.mul_sum, Real.exp_sum, ← Finset.prod_div_distrib,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ div_nonneg (Real.exp_pos _).le (hLpos i).le]

/-- Product-tilting change-of-measure identity: multiplying the expectation under
`jointExpTilt μ lam` by $\prod_i L_{\mu_i}(\lambda)$ equals integrating
$T(\mathbf{x}) e^{-\lambda S_n}$ under `Measure.pi μ`. -/
theorem prod_laplaceTransform_mul_integral_jointExpTilt {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ x) {lam : ℝ} (hlam : 0 ≤ lam)
    (T : (Fin n → ℝ) → ℝ) :
    (∏ i, laplaceTransform (μ i) lam) * (∫ x, T x ∂jointExpTilt μ lam) =
      ∫ x, T x * Real.exp (-lam * sampleSum x) ∂Measure.pi μ := by
  have hprod_pos : 0 < ∏ i, laplaceTransform (μ i) lam :=
    Finset.prod_pos fun i _ ↦ laplaceTransform_pos (hμ i) hlam
  set P := ∏ i, laplaceTransform (μ i) lam
  have hmeas_w : Measurable fun x : Fin n → ℝ ↦ Real.exp (-lam * sampleSum x) / P :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_sampleSum)).div_const P
  rw [jointExpTilt_eq_withDensity hμ hlam]
  have hnn : (fun x : Fin n → ℝ ↦ ENNReal.ofReal (Real.exp (-lam * sampleSum x) / P)) =
      fun x ↦ ((Real.toNNReal (Real.exp (-lam * sampleSum x) / P) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hnn, integral_withDensity_eq_integral_smul hmeas_w.real_toNNReal]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (Real.exp_pos _).le hprod_pos.le),
    smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by field_simp [hprod_pos.ne'])

/-! ### Main expectation theorem and i.i.d. specialization -/

/-- Pushforward law of an independent sample $X_1, \dots, X_n$ with marginals $\mu_1, \dots, \mu_n$
is the product measure `Measure.pi μ`. -/
private theorem hasLaw_pi_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Fin n → Measure ℝ}
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (μ i) ℙ) :
    ProbabilityTheory.HasLaw (fun ω i ↦ X i ω) (Measure.pi μ) ℙ where
  aemeasurable := AEMeasurable.of_eval fun i ↦ (hLaw i).aemeasurable
  map_eq := by
    rw [hIndep.map_fun_eq_pi_map fun i ↦ (hLaw i).aemeasurable]
    congr 1
    funext i
    exact (hLaw i).map_eq

/-- Marginal non-negativity transferred from random variables $X_i \ge 0$ a.e. to their laws
$\mu_i$. -/
private theorem ae_nonneg_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hLaw : ProbabilityTheory.HasLaw X μ ℙ)
    (hNonneg : ∀ᵐ ω ∂ℙ, 0 ≤ X ω) :
    ∀ᵐ x ∂μ, 0 ≤ x :=
  (hLaw.ae_iff (p := fun x : ℝ ↦ 0 ≤ x)
    (measurableSet_setOfPred.mp (measurableSet_Ici (a := (0 : ℝ))))).mp hNonneg

/-- Joint integrability on $(0, \infty) \times \mathbb{R}^n$ of the Gamma-Laplace integrand
$(\lambda, \mathbf{x}) \mapsto \lambda^{\alpha - 1} T(\mathbf{x}) e^{-\lambda S_n(\mathbf{x})}$. -/
private theorem integrable_gammaTiltProd
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Fin n → Measure ℝ}
    {T : (Fin n → ℝ) → ℝ} {α : ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (μ i) ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω)
    (hT_meas : Measurable T) (hT_zero : T 0 = 0) (hα : 0 < α)
    (hInt : Integrable (fun ω ↦ selfNormStat T α r (fun i ↦ X i ω)) ℙ) :
    Integrable (fun p : ℝ × (Fin n → ℝ) ↦ p.1 ^ (α - 1) * T p.2 * Real.exp (-p.1 * sampleSum p.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (Measure.pi μ)) := by
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hLaw i).isProbabilityMeasure_iff.mp ‹_›
  have hLawPi := hasLaw_pi_of_iIndepFun hIndep hLaw
  have hpi_nn : ∀ᵐ x ∂Measure.pi μ, ∀ i, 0 ≤ x i := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      (ae_nonneg_of_hasLaw (hLaw i) (hNonneg i))
  have hInt_pi : Integrable (selfNormStat T α r) (Measure.pi μ) := by
    rwa [← hLawPi.map_eq, integrable_map_measure
      (measurable_selfNormStat hT_meas α r).aestronglyMeasurable hLawPi.aemeasurable]
  have hInt_pos :
      Integrable (fun x : Fin n → ℝ ↦ if 0 < sampleSum x then |T x| / sampleSum x ^ α else 0)
        (Measure.pi μ) := by
    refine hInt_pi.norm.mono' ((Measurable.ite (measurableSet_lt measurable_const
      measurable_sampleSum) ((continuous_abs.measurable.comp hT_meas).div
        (measurable_sampleSum.pow_const α)) measurable_const).aestronglyMeasurable) ?_
    filter_upwards [hpi_nn] with x hx
    split_ifs with hpos
    · rw [selfNormStat_of_sampleSum_pos T α r hx hpos, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos α), abs_div, abs_abs,
        abs_of_pos (Real.rpow_pos_of_pos hpos α)]
    · simp
  have hF_meas : Measurable fun p : ℝ × (Fin n → ℝ) ↦
      p.1 ^ (α - 1) * T p.2 * Real.exp (-p.1 * sampleSum p.2) :=
    ((measurable_fst.pow_const (α - 1)).mul (hT_meas.comp measurable_snd)).mul
      (Real.measurable_exp.comp (measurable_fst.neg.mul (measurable_sampleSum.comp measurable_snd)))
  rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
  refine ⟨?_, (hInt_pos.const_mul (Real.Gamma α)).congr ?_⟩
  · filter_upwards [hpi_nn] with x hx
    change IntegrableOn (fun lam : ℝ ↦ lam ^ (α - 1) * T x * Real.exp (-lam * sampleSum x))
      (Set.Ioi (0 : ℝ))
    rcases (sampleSum_nonneg hx).eq_or_lt with hS0 | hSpos
    · obtain rfl : x = 0 := (sampleSum_eq_zero_iff_of_nonneg hx).mp hS0.symm
      simp [hT_zero]
    · exact IntegrableOn.congr_fun
        (Integrable.const_mul (integrableOn_rpow_mul_exp_neg_mul_Ioi hα hSpos) (T x))
        (fun _ _ ↦ by ring) measurableSet_Ioi
  · filter_upwards [hpi_nn] with x hx
    have hnorm_eq : (∫ lam in Set.Ioi (0 : ℝ),
          ‖lam ^ (α - 1) * T x * Real.exp (-lam * sampleSum x)‖) =
        ∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) * |T x| * Real.exp (-lam * sampleSum x) :=
      setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hlam) _), abs_of_pos (Real.exp_pos _)]
    rw [hnorm_eq]
    split_ifs with hpos
    · have hId := inv_rpow_eq_inv_gamma_mul_integral_Ioi hα hpos
      have hGamma : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
      have hpull : (∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) * |T x| * Real.exp (-lam * sampleSum x))
          = |T x| * ∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) * Real.exp (-lam * sampleSum x) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
      set I := ∫ lam in Set.Ioi (0 : ℝ), lam ^ (α - 1) * Real.exp (-lam * sampleSum x)
      have hId' : I = Real.Gamma α * (1 / sampleSum x ^ α) := by
        rw [hId, ← mul_assoc, mul_inv_cancel₀ hGamma, one_mul]
      rw [hpull, hId']
      ring
    · obtain rfl : x = 0 := (sampleSum_eq_zero_iff_of_nonneg hx).mp
        (le_antisymm (not_lt.mp hpos) (sampleSum_nonneg hx))
      simp [hT_zero]

/-- Integrability on $(0, \infty)$ of the Gamma-tilted kernel appearing in the expectation formula
for `selfNormStat`. -/
theorem integrableOn_selfNormStat_tiltKernel
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Fin n → Measure ℝ}
    {T : (Fin n → ℝ) → ℝ} {α : ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (μ i) ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω)
    (hT_meas : Measurable T) (hT_zero : T 0 = 0) (hα : 0 < α)
    (hInt : Integrable (fun ω ↦ selfNormStat T α r (fun i ↦ X i ω)) ℙ) :
    IntegrableOn
      (fun lam : ℝ ↦ lam ^ (α - 1) * (∏ i, laplaceTransform (μ i) lam) *
        (∫ x, T x ∂jointExpTilt μ lam))
      (Set.Ioi (0 : ℝ)) := by
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hLaw i).isProbabilityMeasure_iff.mp ‹_›
  have hμ_nn : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ x := fun i ↦ ae_nonneg_of_hasLaw (hLaw i) (hNonneg i)
  refine (integrable_gammaTiltProd r hIndep hLaw hNonneg hT_meas hT_zero hα
    hInt).integral_prod_left.congr ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with lam hlam
  rw [mul_assoc, prod_laplaceTransform_mul_integral_jointExpTilt hμ_nn (mem_Ioi.mp hlam).le T,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- **Main expectation theorem for self-normalized statistics.** For independent non-negative
observations $X_1, \dots, X_n$ with marginal laws $\mu_1, \dots, \mu_n$, measurable numerator $T$
satisfying $T(\mathbf{0}) = 0$, exponent $\alpha > 0$, and boundary value $r$ at $\mathbf{0}$,
$$\mathbb{E}[V(\mathbf{X})] = \frac{1}{\Gamma(\alpha)} \int_0^\infty \lambda^{\alpha - 1}
  \left(\prod_{i=1}^n L_{\mu_i}(\lambda)\right) \mathbb{E}_{\mu^{(\lambda)}}[T(\mathbf{X})]\,
  d\lambda + r \prod_{i=1}^n \mathbb{P}(X_i = 0).$$ -/
theorem expectation_selfNormStat
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Fin n → Measure ℝ}
    {T : (Fin n → ℝ) → ℝ} {α : ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (μ i) ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω)
    (hT_meas : Measurable T)
    (hT_zero : T 0 = 0)
    (hα : 0 < α)
    (hInt : Integrable (fun ω ↦ selfNormStat T α r (fun i ↦ X i ω)) ℙ) :
    ∫ ω, selfNormStat T α r (fun i ↦ X i ω) ∂ℙ =
      (Real.Gamma α)⁻¹ *
        (∫ lam in Set.Ioi (0 : ℝ),
          lam ^ (α - 1) * (∏ i, laplaceTransform (μ i) lam) *
            (∫ x, T x ∂jointExpTilt μ lam)) +
        r * ∏ i, ℙ.real {ω | X i ω = 0} := by
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hLaw i).isProbabilityMeasure_iff.mp ‹_›
  have hμ_nn : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ x := fun i ↦ ae_nonneg_of_hasLaw (hLaw i) (hNonneg i)
  have hLawPi := hasLaw_pi_of_iIndepFun hIndep hLaw
  have hpi_nn : ∀ᵐ x ∂Measure.pi μ, ∀ i, 0 ≤ x i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hμ_nn i)
  have hInt_pi : Integrable (selfNormStat T α r) (Measure.pi μ) := by
    rwa [← hLawPi.map_eq, integrable_map_measure
      (measurable_selfNormStat hT_meas α r).aestronglyMeasurable hLawPi.aemeasurable]
  have hexp_map :
      ∫ ω, selfNormStat T α r (fun i ↦ X i ω) ∂ℙ = ∫ x, selfNormStat T α r x ∂Measure.pi μ := by
    simpa [Function.comp_def] using
      hLawPi.integral_comp (measurable_selfNormStat hT_meas α r).aestronglyMeasurable
  have hind_eq : (fun x : Fin n → ℝ ↦ if x = 0 then r else 0) =
      ({0} : Set (Fin n → ℝ)).indicator fun _ ↦ r := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  have hInt_zero : Integrable (fun x : Fin n → ℝ ↦ if x = 0 then r else 0) (Measure.pi μ) := by
    rw [hind_eq]
    exact (integrable_const r).indicator (measurableSet_singleton (0 : Fin n → ℝ))
  have hInt_pos :
      Integrable (fun x : Fin n → ℝ ↦ if 0 < sampleSum x then selfNormStat T α r x else 0)
        (Measure.pi μ) := by
    refine (hInt_pi.sub hInt_zero).congr ?_
    filter_upwards [hpi_nn] with x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · simp [(sampleSum_pos_iff_of_nonneg hx).mpr hx0, hx0]
  have hsplit : ∫ x, selfNormStat T α r x ∂Measure.pi μ =
      (∫ x, (if 0 < sampleSum x then selfNormStat T α r x else 0) ∂Measure.pi μ) +
        ∫ x, (if x = 0 then r else 0) ∂Measure.pi μ := by
    rw [← integral_add hInt_pos hInt_zero]
    refine integral_congr_ae ?_
    filter_upwards [hpi_nn] with x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · simp [(sampleSum_pos_iff_of_nonneg hx).mpr hx0, hx0]
  have hzero_term : (∫ x : Fin n → ℝ, (if x = 0 then r else 0) ∂Measure.pi μ) =
      r * ∏ i, ℙ.real {ω | X i ω = 0} := by
    have hbox : ({0} : Set (Fin n → ℝ)) = Set.univ.pi fun _ ↦ ({0} : Set ℝ) := by
      ext x; simp [funext_iff]
    rw [hind_eq, integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul,
      mul_comm, measureReal_def, hbox, Measure.pi_pi, ENNReal.toReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa [measureReal_def] using
      ((hLaw i).measureReal_eq (p := fun y : ℝ ↦ y = 0) (measurableSet_singleton 0)).symm
  have hF := integrable_gammaTiltProd r hIndep hLaw hNonneg hT_meas hT_zero hα hInt
  have hpos_term :
      (∫ x, (if 0 < sampleSum x then selfNormStat T α r x else 0) ∂Measure.pi μ) =
        (Real.Gamma α)⁻¹ * ∫ lam in Set.Ioi (0 : ℝ),
          lam ^ (α - 1) * (∏ i, laplaceTransform (μ i) lam) * (∫ x, T x ∂jointExpTilt μ lam) := by
    have h1 : (∫ x, (if 0 < sampleSum x then selfNormStat T α r x else 0) ∂Measure.pi μ) =
        (Real.Gamma α)⁻¹ * ∫ x, (∫ lam in Set.Ioi (0 : ℝ),
          lam ^ (α - 1) * T x * Real.exp (-lam * sampleSum x)) ∂Measure.pi μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hpi_nn] with x hx
      exact selfNormStat_indicator_pos_eq_integral r hα hT_zero hx
    rw [h1, ← integral_prod_symm _ hF, integral_prod _ hF]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
    rw [mul_assoc, prod_laplaceTransform_mul_integral_jointExpTilt hμ_nn (mem_Ioi.mp hlam).le T,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hexp_map, hsplit, hpos_term, hzero_term]

/-- Integrability on $(0, \infty)$ of the i.i.d. Gamma-tilted kernel. -/
theorem integrableOn_selfNormStat_tiltKernel_iid
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Measure ℝ}
    {T : (Fin n → ℝ) → ℝ} {α : ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω)
    (hT_meas : Measurable T) (hT_zero : T 0 = 0) (hα : 0 < α)
    (hInt : Integrable (fun ω ↦ selfNormStat T α r (fun i ↦ X i ω)) ℙ) :
    IntegrableOn
      (fun lam : ℝ ↦ lam ^ (α - 1) * laplaceTransform μ lam ^ n *
        (∫ x, T x ∂Measure.pi (fun _ : Fin n ↦ expTilt μ lam)))
      (Set.Ioi (0 : ℝ)) := by
  simpa [jointExpTilt_const] using
    integrableOn_selfNormStat_tiltKernel (μ := fun _ : Fin n ↦ μ) r hIndep hLaw hNonneg hT_meas
      hT_zero hα hInt

/-- **i.i.d. specialization of the self-normalized expectation formula.** When $X_1, \dots, X_n$
are independent and identically distributed with common non-negative law $\mu$ ($n > 0$),
$$\mathbb{E}[V(\mathbf{X})] = \frac{1}{\Gamma(\alpha)} \int_0^\infty \lambda^{\alpha - 1}
  L_\mu(\lambda)^n \mathbb{E}_{\mu^{(\lambda)}}[T(\mathbf{X})]\,d\lambda +
  r\,\mathbb{P}(X_1 = 0)^n.$$ -/
theorem expectation_selfNormStat_iid
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {μ : Measure ℝ}
    {T : (Fin n → ℝ) → ℝ} {α : ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω)
    (hT_meas : Measurable T)
    (hT_zero : T 0 = 0)
    (hα : 0 < α)
    (hInt : Integrable (fun ω ↦ selfNormStat T α r (fun i ↦ X i ω)) ℙ) :
    ∫ ω, selfNormStat T α r (fun i ↦ X i ω) ∂ℙ =
      (Real.Gamma α)⁻¹ *
        (∫ lam in Set.Ioi (0 : ℝ),
          lam ^ (α - 1) * laplaceTransform μ lam ^ n *
            (∫ x, T x ∂Measure.pi (fun _ : Fin n ↦ expTilt μ lam))) +
        r * ℙ.real {ω | X ⟨0, hn⟩ ω = 0} ^ n := by
  rw [expectation_selfNormStat (μ := fun _ : Fin n ↦ μ) r hIndep hLaw hNonneg hT_meas hT_zero
    hα hInt]
  have hprob : ∀ i : Fin n, ℙ.real {ω | X i ω = 0} = ℙ.real {ω | X ⟨0, hn⟩ ω = 0} := fun i ↦ by
    rw [(hLaw i).measureReal_eq (p := fun y : ℝ ↦ y = 0) (measurableSet_singleton 0),
      (hLaw ⟨0, hn⟩).measureReal_eq (p := fun y : ℝ ↦ y = 0) (measurableSet_singleton 0)]
  simp [jointExpTilt_const, hprob]

/-! ### U-statistic reduction and Poisson exponential tilting -/

/-- The order-$k$ U-statistic
$\binom{n}{k}^{-1} \sum_{1 \le i_1 < \dots < i_k \le n} h(x_{i_1}, \dots, x_{i_k})$
indexed by order embeddings $e : \mathrm{Fin}\,k \hookrightarrow_o \mathrm{Fin}\,n$, abbreviating
`ProbabilityTheory.empiricalUStat`. -/
noncomputable abbrev uStatistic {n k : ℕ} (h : (Fin k → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.empiricalUStat k h x

/-- Definitional unfolding equation for `uStatistic`. -/
theorem uStatistic_def {n k : ℕ} (h : (Fin k → ℝ) → ℝ) (x : Fin n → ℝ) :
    uStatistic h x = (Nat.choose n k : ℝ)⁻¹ * ∑ e : Fin k ↪o Fin n, h (x ∘ e) :=
  ProbabilityTheory.empiricalUStat_def k h x

/-- If the kernel $h : \mathbb{R}^k \to \mathbb{R}$ is measurable, then `uStatistic h` is
measurable. -/
@[fun_prop]
theorem measurable_uStatistic {n k : ℕ} {h : (Fin k → ℝ) → ℝ} (hh : Measurable h) :
    Measurable (uStatistic (n := n) h) :=
  ProbabilityTheory.measurable_empiricalUStat hh fun i ↦ measurable_pi_apply i

/-- Evaluating `uStatistic` on a constant tuple `fun _ ↦ c` yields `h (fun _ ↦ c)` when `k ≤ n`. -/
theorem uStatistic_const {n k : ℕ} (hkn : k ≤ n) (h : (Fin k → ℝ) → ℝ) (c : ℝ) :
    uStatistic (n := n) h (fun _ ↦ c) = h (fun _ ↦ c) := by
  have hcomp : ∀ e : Fin k ↪o Fin n, ((fun _ : Fin n ↦ c) ∘ e) = fun _ ↦ c := fun _ ↦ rfl
  have hchoose_ne : (Nat.choose n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  simp [uStatistic_def, hcomp, ProbabilityTheory.card_orderEmbedding_fin, ← mul_assoc,
    inv_mul_cancel₀ hchoose_ne]

/-- Evaluating `uStatistic h` at the zero tuple vanishes whenever $h(\mathbf{0}) = 0$. -/
theorem uStatistic_zero_of_zero {n k : ℕ} {h : (Fin k → ℝ) → ℝ} (hh0 : h 0 = 0) :
    uStatistic (n := n) h 0 = 0 := by
  have hcomp : ∀ e : Fin k ↪o Fin n, ((0 : Fin n → ℝ) ∘ e) = 0 := fun _ ↦ rfl
  simp [uStatistic_def, hcomp, hh0]

/-- Expectation of an order-$k$ U-statistic ($k \le n$) under an i.i.d. product probability measure
equals the expectation of its kernel $h$ on $k$ coordinates. -/
theorem integral_uStatistic_pi {n k : ℕ} (hkn : k ≤ n) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {h : (Fin k → ℝ) → ℝ} (hh : Integrable h (Measure.pi fun _ : Fin k ↦ ν)) :
    ∫ x, uStatistic h x ∂Measure.pi (fun _ : Fin n ↦ ν) =
      ∫ y, h y ∂Measure.pi (fun _ : Fin k ↦ ν) := by
  have hLaw : ∀ e : Fin k ↪o Fin n,
      ProbabilityTheory.HasLaw (fun x : Fin n → ℝ ↦ x ∘ e)
        (Measure.pi fun _ : Fin k ↦ ν) (Measure.pi fun _ : Fin n ↦ ν) :=
    fun e ↦ (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ ν) e.toEmbedding).hasLaw
  have hint_term : ∀ e : Fin k ↪o Fin n,
      Integrable (fun x : Fin n → ℝ ↦ h (x ∘ e)) (Measure.pi fun _ : Fin n ↦ ν) :=
    fun e ↦ (hLaw e).integrable_comp hh
  have hterm_eq : ∀ e : Fin k ↪o Fin n,
      (∫ x, h (x ∘ e) ∂Measure.pi (fun _ : Fin n ↦ ν)) =
        ∫ y, h y ∂Measure.pi (fun _ : Fin k ↦ ν) :=
    fun e ↦ (hLaw e).integral_comp hh.aestronglyMeasurable
  simp_rw [uStatistic_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun e _ ↦ hint_term e]
  simp only [hterm_eq, Finset.sum_const, Finset.card_univ,
    ProbabilityTheory.card_orderEmbedding_fin,
    nsmul_eq_mul]
  have hchoose_ne : (Nat.choose n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hchoose_ne, one_mul]

/-- **Scalable expectation formula for self-normalized U-statistics (i.i.d. case).** When $T$ is an
order-$k$ U-statistic with measurable kernel $h : \mathbb{R}^k \to \mathbb{R}$ ($1 \le k \le n$)
vanishing at $\mathbf{0}$ and integrable under $\mu^{(\lambda)\otimes k}$ for every $\lambda > 0$,
the $n$-dimensional tilted expectation in `expectation_selfNormStat_iid` reduces to the
$k$-dimensional expectation $\mathbb{E}_{\mu^{(\lambda)\otimes k}}[h(X_1, \dots, X_k)]$. -/
theorem expectation_selfNormStat_uStatistic_iid
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {X : Fin n → Ω → ℝ} {μ : Measure ℝ}
    {h : (Fin k → ℝ) → ℝ} {α : ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ ℙ)
    (hNonneg : ∀ i, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω)
    (hh_meas : Measurable h)
    (hh_zero : h 0 = 0)
    (hh_int : ∀ lam : ℝ, 0 < lam → Integrable h (Measure.pi fun _ : Fin k ↦ expTilt μ lam))
    (hα : 0 < α)
    (hInt : Integrable (fun ω ↦ selfNormStat (uStatistic h) α r (fun i ↦ X i ω)) ℙ) :
    ∫ ω, selfNormStat (uStatistic h) α r (fun i ↦ X i ω) ∂ℙ =
      (Real.Gamma α)⁻¹ *
        (∫ lam in Set.Ioi (0 : ℝ),
          lam ^ (α - 1) * laplaceTransform μ lam ^ n *
            (∫ y, h y ∂Measure.pi (fun _ : Fin k ↦ expTilt μ lam))) +
        r * ℙ.real {ω | X ⟨0, lt_of_lt_of_le hk hkn⟩ ω = 0} ^ n := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hμ_prob : IsProbabilityMeasure μ := (hLaw ⟨0, hn⟩).isProbabilityMeasure_iff.mp inferInstance
  have hμ_nonneg : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_hasLaw (hLaw ⟨0, hn⟩) (hNonneg ⟨0, hn⟩)
  rw [expectation_selfNormStat_iid hn r hIndep hLaw hNonneg (measurable_uStatistic hh_meas)
    (uStatistic_zero_of_zero hh_zero) hα hInt]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := mem_Ioi.mp hlam
  let _ : IsProbabilityMeasure (expTilt μ lam) := isProbabilityMeasure_expTilt hμ_nonneg hlam_pos.le
  rw [integral_uStatistic_pi hkn (hh_int lam hlam_pos)]

/-- **Exponential tilting of a Poisson law on $\mathbb{N}$.** Tilting the rate-$\mu$ Poisson
measure by $x \mapsto -\lambda x$ yields the Poisson measure with rate $\mu e^{-\lambda}$. -/
theorem poissonMeasure_tilted_neg_mul (μ : ℝ≥0) (lam : ℝ) :
    (ProbabilityTheory.poissonMeasure μ).tilted (fun x : ℕ ↦ -lam * (x : ℝ)) =
      ProbabilityTheory.poissonMeasure (μ * (Real.exp (-lam)).toNNReal) :=
  TauCeti.Probability.poissonMeasure_tilted_mul μ (-lam)

/-- **Exponential tilting of a real-valued Poisson law.** Pushing `poissonMeasure μ` forward to
$\mathbb{R}$ and applying `expTilt` at $\lambda$ yields the real pushforward of
`poissonMeasure (μ * (Real.exp (-lam)).toNNReal)`. -/
theorem expTilt_map_poissonMeasure (μ : ℝ≥0) (lam : ℝ) :
    expTilt ((ProbabilityTheory.poissonMeasure μ).map (Nat.cast : ℕ → ℝ)) lam =
      (ProbabilityTheory.poissonMeasure (μ * (Real.exp (-lam)).toNNReal)).map
        (Nat.cast : ℕ → ℝ) := by
  rw [expTilt, ← Measure.map_tilted (ProbabilityTheory.poissonMeasure μ)
    (by fun_prop) (by fun_prop)]
  congr 1
  exact poissonMeasure_tilted_neg_mul μ lam

/-- Disproof of the printed positive-exponent tilted Poisson rate: for every $\mu > 0$ and
$\lambda \neq 0$, tilting $\mathrm{Poisson}(\mu)$ by $x \mapsto -\lambda x$ does not equal
$\mathrm{Poisson}(\mu e^\lambda)$. -/
theorem poissonMeasure_tilted_neg_mul_ne_printed {μ : ℝ≥0} (hμ : 0 < μ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    (ProbabilityTheory.poissonMeasure μ).tilted (fun x : ℕ ↦ -lam * (x : ℝ)) ≠
      ProbabilityTheory.poissonMeasure (μ * (Real.exp lam).toNNReal) := by
  rw [poissonMeasure_tilted_neg_mul]
  intro h
  have h0 : (ProbabilityTheory.poissonMeasure (μ * (Real.exp (-lam)).toNNReal)).real {0} =
      (ProbabilityTheory.poissonMeasure (μ * (Real.exp lam).toNNReal)).real {0} :=
    congrArg (fun m : Measure ℕ ↦ m.real {0}) h
  simp only [ProbabilityTheory.poissonMeasure_real_singleton, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, div_one, NNReal.coe_mul,
    Real.coe_toNNReal _ (Real.exp_pos _).le] at h0
  have h1 : (μ : ℝ) * Real.exp (-lam) = (μ : ℝ) * Real.exp lam := by
    have h2 := Real.exp_injective h0
    linarith
  have h3 : Real.exp (-lam) = Real.exp lam :=
    mul_left_cancel₀ (NNReal.coe_ne_zero.mpr hμ.ne') h1
  have h4 : -lam = lam := Real.exp_injective h3
  exact hlam (by linarith)

/-- Concrete disproof of the printed positive-exponent tilted Poisson rate at $\mu = 1$ and
$\lambda = 1$. -/
theorem poissonMeasure_tilted_neg_mul_ne_printed_one :
    (ProbabilityTheory.poissonMeasure 1).tilted (fun x : ℕ ↦ -(1 : ℝ) * (x : ℝ)) ≠
      ProbabilityTheory.poissonMeasure (1 * (Real.exp 1).toNNReal) :=
  poissonMeasure_tilted_neg_mul_ne_printed (μ := 1) zero_lt_one (lam := 1) one_ne_zero

/-! ### Non-degenerate witnesses with positive atom at zero -/

private theorem isProbabilityMeasure_twoPoint {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsProbabilityMeasure (a • Measure.dirac (0 : ℝ) + b • Measure.dirac (1 : ℝ)) :=
  ⟨by simp [hab]⟩

private theorem ae_nonneg_twoPoint (a b : ℝ≥0∞) :
    ∀ᵐ x ∂(a • Measure.dirac (0 : ℝ) + b • Measure.dirac (1 : ℝ)), 0 ≤ x := by
  rw [ae_iff]
  simp

private theorem pi_fin_two_twoPoint {a₀ b₀ a₁ b₁ : ℝ≥0∞} (h₀ : a₀ + b₀ = 1) (h₁ : a₁ + b₁ = 1) :
    Measure.pi
        ![a₀ • Measure.dirac (0 : ℝ) + b₀ • Measure.dirac (1 : ℝ),
          a₁ • Measure.dirac (0 : ℝ) + b₁ • Measure.dirac (1 : ℝ)] =
      (a₀ * a₁) • Measure.dirac (![0, 0] : Fin 2 → ℝ) + (a₀ * b₁) • Measure.dirac ![0, 1] +
      (b₀ * a₁) • Measure.dirac ![1, 0] + (b₀ * b₁) • Measure.dirac ![1, 1] := by
  let μ : Fin 2 → Measure ℝ :=
    ![a₀ • Measure.dirac (0 : ℝ) + b₀ • Measure.dirac (1 : ℝ),
      a₁ • Measure.dirac (0 : ℝ) + b₁ • Measure.dirac (1 : ℝ)]
  have hP₀ : IsProbabilityMeasure (μ 0) := isProbabilityMeasure_twoPoint h₀
  have hP₁ : IsProbabilityMeasure (μ 1) := isProbabilityMeasure_twoPoint h₁
  let _ : ∀ i : Fin 2, IsProbabilityMeasure (μ i) := fun i ↦ by
    fin_cases i
    · exact hP₀
    · exact hP₁
  change Measure.pi μ = _
  refine Measure.pi_eq (μ := μ) fun s hs ↦ ?_
  have hs_pi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hdir : ∀ u v : ℝ,
      Measure.dirac (![u, v] : Fin 2 → ℝ) (Set.univ.pi s) =
        Measure.dirac u (s 0) * Measure.dirac v (s 1) := fun u v ↦ by
    rw [Measure.dirac_apply' _ hs_pi, Measure.dirac_apply' _ (hs 0), Measure.dirac_apply' _ (hs 1)]
    by_cases hu : u ∈ s 0 <;> by_cases hv : v ∈ s 1
    · have hmem : (![u, v] : Fin 2 → ℝ) ∈ Set.univ.pi s := fun i _ ↦ by
        fin_cases i <;> assumption
      simp [hmem, hu, hv]
    · have hmem : (![u, v] : Fin 2 → ℝ) ∉ Set.univ.pi s := fun h ↦ hv (h 1 trivial)
      simp [hmem, hu, hv]
    · have hmem : (![u, v] : Fin 2 → ℝ) ∉ Set.univ.pi s := fun h ↦ hu (h 0 trivial)
      simp [hmem, hu, hv]
    · have hmem : (![u, v] : Fin 2 → ℝ) ∉ Set.univ.pi s := fun h ↦ hu (h 0 trivial)
      simp [hmem, hu, hv]
  simp only [add_apply, smul_apply, smul_eq_mul, hdir, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, μ]
  ring

private theorem integrable_fourPoint {w₀₀ w₀₁ w₁₀ w₁₁ : ℝ≥0∞}
    (h₀₀ : w₀₀ ≠ ⊤) (h₀₁ : w₀₁ ≠ ⊤) (h₁₀ : w₁₀ ≠ ⊤) (h₁₁ : w₁₁ ≠ ⊤)
    (f : (Fin 2 → ℝ) → ℝ) :
    Integrable f
      (w₀₀ • Measure.dirac (![0, 0] : Fin 2 → ℝ) + w₀₁ • Measure.dirac ![0, 1] +
       w₁₀ • Measure.dirac ![1, 0] + w₁₁ • Measure.dirac ![1, 1]) := by
  have hd : ∀ x : Fin 2 → ℝ, Integrable f (Measure.dirac x) := fun x ↦
    integrable_dirac (by simp)
  exact (((hd ![0, 0]).smul_measure h₀₀).add_measure ((hd ![0, 1]).smul_measure h₀₁)).add_measure
    ((hd ![1, 0]).smul_measure h₁₀) |>.add_measure ((hd ![1, 1]).smul_measure h₁₁)

private theorem integral_fourPoint {w₀₀ w₀₁ w₁₀ w₁₁ : ℝ≥0∞}
    (h₀₀ : w₀₀ ≠ ⊤) (h₀₁ : w₀₁ ≠ ⊤) (h₁₀ : w₁₀ ≠ ⊤) (h₁₁ : w₁₁ ≠ ⊤)
    {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(w₀₀ • Measure.dirac (![0, 0] : Fin 2 → ℝ) + w₀₁ • Measure.dirac ![0, 1] +
        w₁₀ • Measure.dirac ![1, 0] + w₁₁ • Measure.dirac ![1, 1]) =
      w₀₀.toReal * f ![0, 0] + w₀₁.toReal * f ![0, 1] +
      w₁₀.toReal * f ![1, 0] + w₁₁.toReal * f ![1, 1] := by
  have hd : ∀ x : Fin 2 → ℝ, Integrable f (Measure.dirac x) := fun x ↦
    integrable_dirac (by simp)
  have h00 := (hd ![0, 0]).smul_measure h₀₀
  have h01 := (hd ![0, 1]).smul_measure h₀₁
  have h10 := (hd ![1, 0]).smul_measure h₁₀
  have h11 := (hd ![1, 1]).smul_measure h₁₁
  rw [integral_add_measure ((h00.add_measure h01).add_measure h10) h11,
    integral_add_measure (h00.add_measure h01) h10,
    integral_add_measure h00 h01,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable, integral_dirac' _ _ hf.stronglyMeasurable,
    integral_dirac' _ _ hf.stronglyMeasurable, integral_dirac' _ _ hf.stronglyMeasurable]
  simp only [smul_eq_mul]

/-- Unconditional non-i.i.d. witness with strictly positive atoms at zero and nonzero boundary
value $r = 7$ instantiating `expectation_selfNormStat` on two distinct Bernoulli laws
$\mu_0 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ and
$\mu_1 = \frac{1}{3}\delta_0 + \frac{2}{3}\delta_1$ with $T(\mathbf{x}) = x_0$ and $\alpha = 1$. -/
theorem expectation_selfNormStat_noniid_atom_zero_witness :
    let μ₀ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let μ₁ : Measure ℝ := (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac 1
    let μ : Fin 2 → Measure ℝ := ![μ₀, μ₁]
    let ℙ : Measure (Fin 2 → ℝ) := Measure.pi μ
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    let T : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
    μ₀ ≠ μ₁ ∧
      (7 : ℝ) * (∏ i, ℙ.real {ω | X i ω = 0}) = 7 / 6 ∧
      (∫ ω, selfNormStat T 1 7 (fun i ↦ X i ω) ∂ℙ) = 3 / 2 ∧
      (∫ ω, selfNormStat T 1 7 (fun i ↦ X i ω) ∂ℙ) =
        (Real.Gamma 1)⁻¹ *
          (∫ lam in Set.Ioi (0 : ℝ),
            lam ^ ((1 : ℝ) - 1) * (∏ i, laplaceTransform (μ i) lam) *
              (∫ x, T x ∂jointExpTilt μ lam)) +
          (7 : ℝ) * ∏ i, ℙ.real {ω | X i ω = 0} := by
  intro μ₀ μ₁ μ ℙ X T
  have h0_sum : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
    rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have h1_sum : (1 / 3 : ℝ≥0∞) + (2 / 3 : ℝ≥0∞) = 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hP₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_twoPoint h0_sum
  have hP₁ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_twoPoint h1_sum
  let _ : ∀ i : Fin 2, IsProbabilityMeasure (μ i) := fun i ↦ by
    fin_cases i
    · exact hP₀
    · exact hP₁
  have hμ₀_ne_μ₁ : μ₀ ≠ μ₁ := by
    intro h
    have h0 := congrArg (fun m : Measure ℝ ↦ m.real {0}) h
    have hm0 : μ₀.real {0} = 1 / 2 := by
      simp [μ₀, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
    have hm1 : μ₁.real {0} = 1 / 3 := by
      simp [μ₁, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
    linarith
  have hIndep : ProbabilityTheory.iIndepFun X ℙ :=
    ProbabilityTheory.iIndepFun_pi fun i ↦ measurable_id.aemeasurable
  have hLaw : ∀ i : Fin 2, ProbabilityTheory.HasLaw (X i) (μ i) ℙ := fun i ↦
    (measurePreserving_eval μ i).hasLaw
  have hNonneg : ∀ i : Fin 2, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω := fun i ↦ by
    have hμi : ∀ᵐ x ∂μ i, 0 ≤ x := by
      fin_cases i
      · exact ae_nonneg_twoPoint (1 / 2) (1 / 2)
      · exact ae_nonneg_twoPoint (1 / 3) (2 / 3)
    exact (measurePreserving_eval μ i).quasiMeasurePreserving.ae hμi
  have hT_meas : Measurable T := measurable_pi_apply 0
  have hT_zero : T 0 = 0 := rfl
  have hpi_eq : ℙ =
      ((1 / 2 : ℝ≥0∞) * (1 / 3)) • Measure.dirac (![0, 0] : Fin 2 → ℝ) +
      ((1 / 2 : ℝ≥0∞) * (2 / 3)) • Measure.dirac ![0, 1] +
      ((1 / 2 : ℝ≥0∞) * (1 / 3)) • Measure.dirac ![1, 0] +
      ((1 / 2 : ℝ≥0∞) * (2 / 3)) • Measure.dirac ![1, 1] :=
    pi_fin_two_twoPoint h0_sum h1_sum
  have h_fin1 : (1 / 2 : ℝ≥0∞) * (1 / 3) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
      (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
  have h_fin2 : (1 / 2 : ℝ≥0∞) * (2 / 3) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hf_meas : Measurable (selfNormStat T 1 7) := measurable_selfNormStat hT_meas 1 7
  have hInt : Integrable (fun ω ↦ selfNormStat T 1 7 (fun i ↦ X i ω)) ℙ := by
    change Integrable (selfNormStat T 1 7) ℙ
    rw [hpi_eq]
    exact integrable_fourPoint h_fin1 h_fin2 h_fin1 h_fin2 (selfNormStat T 1 7)
  have hbdry : (7 : ℝ) * (∏ i, ℙ.real {ω | X i ω = 0}) = 7 / 6 := by
    have hp0 : ℙ.real {ω | X 0 ω = 0} = 1 / 2 := by
      rw [(hLaw 0).measureReal_eq (p := fun y : ℝ ↦ y = 0) (measurableSet_singleton 0)]
      simp [μ, μ₀, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
    have hp1 : ℙ.real {ω | X 1 ω = 0} = 1 / 3 := by
      rw [(hLaw 1).measureReal_eq (p := fun y : ℝ ↦ y = 0) (measurableSet_singleton 0)]
      simp [μ, μ₁, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
    rw [Fin.prod_univ_two, hp0, hp1]
    norm_num
  have hval : (∫ ω, selfNormStat T 1 7 (fun i ↦ X i ω) ∂ℙ) = 3 / 2 := by
    change ∫ x, selfNormStat T 1 7 x ∂ℙ = 3 / 2
    rw [hpi_eq, integral_fourPoint h_fin1 h_fin2 h_fin1 h_fin2 hf_meas]
    have h00 : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    have h01 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have := congrFun h 1; simp at this
    have h10 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp at this
    have h11 : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp at this
    rw [h00, selfNormStat_zero, selfNormStat_of_ne_zero _ _ _ h01,
      selfNormStat_of_ne_zero _ _ _ h10, selfNormStat_of_ne_zero _ _ _ h11]
    simp only [T, sampleSum_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.rpow_one, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    norm_num
  exact ⟨hμ₀_ne_μ₁, hbdry, hval,
    expectation_selfNormStat 7 hIndep hLaw hNonneg hT_meas hT_zero zero_lt_one hInt⟩

/-- Unconditional non-degenerate witness with strictly positive atom at zero and $r = 3$
instantiating `expectation_selfNormStat_uStatistic_iid` on
$(\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1)^{\otimes 2}$ with order-$1$ kernel $h(y) = y_0$ and
$\alpha = 1$. -/
theorem expectation_selfNormStat_uStatistic_iid_witness :
    let μ₀ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let ℙ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ μ₀)
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    let h : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0
    (3 : ℝ) * ℙ.real {ω | X ⟨0, by decide⟩ ω = 0} ^ 2 = 3 / 4 ∧
      (∫ ω, selfNormStat (uStatistic h) 1 3 (fun i ↦ X i ω) ∂ℙ) = 9 / 8 ∧
      (∫ ω, selfNormStat (uStatistic h) 1 3 (fun i ↦ X i ω) ∂ℙ) =
        (Real.Gamma 1)⁻¹ *
          (∫ lam in Set.Ioi (0 : ℝ),
            lam ^ ((1 : ℝ) - 1) * laplaceTransform μ₀ lam ^ 2 *
              (∫ y, h y ∂Measure.pi (fun _ : Fin 1 ↦ expTilt μ₀ lam))) +
          (3 : ℝ) * ℙ.real {ω | X ⟨0, by decide⟩ ω = 0} ^ 2 := by
  intro μ₀ ℙ X h
  have h0_sum : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
    rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_twoPoint h0_sum
  have hIndep : ProbabilityTheory.iIndepFun X ℙ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hLaw : ∀ i : Fin 2, ProbabilityTheory.HasLaw (X i) μ₀ ℙ := fun i ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) i).hasLaw
  have hμ₀_nn : ∀ᵐ x ∂μ₀, 0 ≤ x := ae_nonneg_twoPoint (1 / 2) (1 / 2)
  have hNonneg : ∀ i : Fin 2, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω := fun i ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) i).quasiMeasurePreserving.ae hμ₀_nn
  have hh_meas : Measurable h := measurable_pi_apply 0
  have hh_zero : h 0 = 0 := rfl
  have hh_int : ∀ lam : ℝ, 0 < lam →
      Integrable h (Measure.pi fun _ : Fin 1 ↦ expTilt μ₀ lam) := fun lam hlam ↦ by
    let _ : IsProbabilityMeasure (expTilt μ₀ lam) := isProbabilityMeasure_expTilt hμ₀_nn hlam.le
    exact ((measurePreserving_eval (fun _ : Fin 1 ↦ expTilt μ₀ lam) 0).hasLaw).integrable_comp
      (integrable_id_expTilt hμ₀_nn hlam)
  have hfun_eq : (fun _ : Fin 2 ↦ μ₀) = ![μ₀, μ₀] := by ext i; fin_cases i <;> rfl
  have hpi_eq : ℙ =
      ((1 / 2 : ℝ≥0∞) * (1 / 2)) • Measure.dirac (![0, 0] : Fin 2 → ℝ) +
      ((1 / 2 : ℝ≥0∞) * (1 / 2)) • Measure.dirac ![0, 1] +
      ((1 / 2 : ℝ≥0∞) * (1 / 2)) • Measure.dirac ![1, 0] +
      ((1 / 2 : ℝ≥0∞) * (1 / 2)) • Measure.dirac ![1, 1] := by
    change Measure.pi (fun _ : Fin 2 ↦ μ₀) = _
    rw [hfun_eq]
    exact pi_fin_two_twoPoint h0_sum h0_sum
  have h_fin : (1 / 2 : ℝ≥0∞) * (1 / 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
      (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
  have hf_meas : Measurable (selfNormStat (uStatistic (n := 2) h) 1 3) :=
    measurable_selfNormStat (measurable_uStatistic (n := 2) hh_meas) 1 3
  have hInt : Integrable (fun ω ↦ selfNormStat (uStatistic h) 1 3 (fun i ↦ X i ω)) ℙ := by
    change Integrable (selfNormStat (uStatistic (n := 2) h) 1 3) ℙ
    rw [hpi_eq]
    exact integrable_fourPoint h_fin h_fin h_fin h_fin (selfNormStat (uStatistic (n := 2) h) 1 3)
  have hbdry : (3 : ℝ) * ℙ.real {ω | X ⟨0, by decide⟩ ω = 0} ^ 2 = 3 / 4 := by
    have hp0 : ℙ.real {ω | X ⟨0, by decide⟩ ω = 0} = 1 / 2 := by
      rw [(hLaw ⟨0, by decide⟩).measureReal_eq
        (p := fun y : ℝ ↦ y = 0) (measurableSet_singleton 0)]
      simp [μ₀, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
    rw [hp0]
    norm_num
  have huStat_eval : ∀ x : Fin 2 → ℝ, uStatistic h x = (x 0 + x 1) / 2 := fun x ↦ by
    rw [uStatistic_def]
    let eFun : Fin 2 → (Fin 1 ↪o Fin 2) := fun j ↦
      ⟨⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩, fun {a b} ↦ by
        rw [Subsingleton.elim a b]; simp⟩
    have heFun_apply : ∀ j : Fin 2, (eFun j) 0 = j := fun _ ↦ rfl
    have hsum_eq : (∑ e : Fin 1 ↪o Fin 2, h (x ∘ e)) = ∑ j : Fin 2, h (x ∘ eFun j) := by
      refine (Fintype.sum_bijective eFun ⟨fun j₁ j₂ hj ↦ ?_, fun e ↦ ⟨e 0, ?_⟩⟩
        (fun j ↦ h (x ∘ eFun j)) (fun e ↦ h (x ∘ e)) fun _ ↦ rfl).symm
      · exact congrArg (fun f : Fin 1 ↪o Fin 2 ↦ f 0) hj
      · ext i; fin_cases i; rfl
    rw [hsum_eq, Fin.sum_univ_two]
    simp only [h, Function.comp_apply, heFun_apply, Nat.choose_one_right, Nat.cast_ofNat]
    ring
  have hval : (∫ ω, selfNormStat (uStatistic h) 1 3 (fun i ↦ X i ω) ∂ℙ) = 9 / 8 := by
    change ∫ x, selfNormStat (uStatistic h) 1 3 x ∂ℙ = 9 / 8
    rw [hpi_eq, integral_fourPoint h_fin h_fin h_fin h_fin hf_meas]
    have h00 : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    have h01 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h' ↦ by
      have := congrFun h' 1; simp at this
    have h10 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h' ↦ by
      have := congrFun h' 0; simp at this
    have h11 : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h' ↦ by
      have := congrFun h' 0; simp at this
    rw [h00, selfNormStat_zero, selfNormStat_of_ne_zero _ _ _ h01,
      selfNormStat_of_ne_zero _ _ _ h10, selfNormStat_of_ne_zero _ _ _ h11,
      huStat_eval, huStat_eval, huStat_eval]
    simp only [sampleSum_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.rpow_one, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    norm_num
  refine ⟨hbdry, hval, ?_⟩
  exact expectation_selfNormStat_uStatistic_iid (k := 1) (n := 2) (by decide) (by decide) 3
    hIndep hLaw hNonneg hh_meas hh_zero hh_int zero_lt_one hInt

end Papers.arxiv_2509_14428
