module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, J. T. Alcalá, C.
   Sangüesa, "Random positive linear operators and their applications to nonparametric
   statistics", arXiv:2508.13931 (v1), https://arxiv.org/abs/2508.13931, DOI:
   https://doi.org/10.1007/s11749-025-00984-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13931.BernsteinKantorovich

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic

/-!
# Confidence Intervals for $F^{(k)}$ (`arXiv:2508.13931v1`, Section 6 & Appendix Lemma A.2)

Section 6 and Appendix Lemma A.2 of José A. Adell,
J. T. Alcalá, and C. Sangüesa, *"Random positive linear operators and their applications to
nonparametric statistics"*, `arXiv:2508.13931v1` (*Test* 34, 981–1011, 2025), formalized under
standard Lean axioms inside `namespace Papers.arxiv_2508_13931`:

* **Appendix Lemma A.2** (`\label{leprzx}`, equations `\label{dfzder}`): step kernel $G(x)$
  (`derivStepKernel`), centered kernel
  $Z(x) = G(x) - \Delta_{1 / m}^k F(x)$ (`derivCenteredKernel`), uniform bound $|G(x)| \le d_k$,
  centered bounds $|Z(x)| \le d_1$ at $k = 1$ and $|Z(x)| \le 2 d_k$ for $k \ge 1$, exact
  second-moment identity via `squaredBinomUniformMeasure`, and an explicit smooth-CDF
  counterexample (`exists_smooth_cdf_counterexample_lemma_A2`) refuting $|Z(x)| \le d_k$ at $k = 2$.
* **Uncentered Bennett concentration bridge**: proving
  $\mathbb{E}[\exp(\pm \beta (G - \mathbb{E}[G]))] \le \exp((\Phi(\beta d) / d^2) \mathbb{E}[G^2])$
  directly from $|G| \le d$ (`0 < d`), recovering Theorems 6.1–6.2 and Corollary 6.3 with exact
  source constants for all $k \ge 1$.
* **Main theorems**: tail bound
  `measureReal_empiricalBernsteinDeriv_sub_ge_le`, minimal admissible degree
  `derivIntervalMinDegree`, confidence-interval guarantee
  `measureReal_empiricalBernsteinDeriv_confidence_interval`, density specialization at $k = 1$, and
  Hölder / locally-constant degree sufficient conditions.

## Main declarations

* `Papers.arxiv_2508_13931.derivStepKernel`, `Papers.arxiv_2508_13931.derivCenteredKernel`
* `Papers.arxiv_2508_13931.integral_sq_derivStepKernel_eq`,
  `Papers.arxiv_2508_13931.exists_smooth_cdf_counterexample_lemma_A2`
* `Papers.arxiv_2508_13931.integral_exp_mul_sub_integral_le_exp_bennettPhi`,
  `Papers.arxiv_2508_13931.measureReal_abs_sum_weighted_centered_ge_le`
* `Papers.arxiv_2508_13931.measureReal_empiricalBernsteinDeriv_sub_ge_le`
* `Papers.arxiv_2508_13931.derivIntervalMinDegree`,
  `Papers.arxiv_2508_13931.measureReal_empiricalBernsteinDeriv_confidence_interval`
* `Papers.arxiv_2508_13931.measureReal_empiricalBernsteinDeriv_one_confidence_interval`

## Source correspondence

* `randlindArxiv.tex`:
  `\label{secoid}`, `\label{leprz4}`.

## Formalization Notes

* In Appendix Lemma A.2, equation `\label{leprz1b}` claims $|Z(x)| \le d_k$ for
  all $k \ge 1$, overlooking the deterministic shift $-\Delta_{1 / m}^k F(x)$ in `\label{dfzder}`;
  at $k = 2$ ($d_2 = 1$), `exists_smooth_cdf_counterexample_lemma_A2` exhibits a smooth strictly
  increasing distribution $F(t) = 1 - (1 - t)^8$ on $[0, 1]$ with positive probability that
  $|Z(1 / 8)| > 1$. Using $|G(x)| \le d_k$ in the uncentered Bennett bound yields the exact MGF and
  concentration bounds needed for Section 6 with all constants unchanged.
* In `\label{thcodf}` (line 516), the prose writes $m > 1$ for the minimal degree where $L_{m, k}$
  and $B_{m, k}$ require $m > k$ (matching line 476); `derivIntervalMinDegree` minimizes over
  $m > k$, which equals $m > 1$ at $k = 1$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2508_13931

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ ∧
      Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    obtain ⟨heq, hs_int⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hadd, Finset.sum_insert hi, integral_add hi_int hs_int, heq]
    exact ⟨rfl, hi_int.add hs_int⟩

/-! ### Step and Centered Kernels of Appendix Lemma A.2 -/

/-- Alternating binomial step kernel
$G(x, y) = \sum_{j = 0}^{k - 1} \binom{k - 1}{j} (-1)^{k - 1 - j}
\mathbf{1}_{(x + j / m, x + (j + 1) / m]}(y)$. -/
noncomputable def derivStepKernel (k m : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ (k - 1 - j) *
    (Set.Ioc (x + (j : ℝ) / m) (x + ((j : ℝ) + 1) / m)).indicator (1 : ℝ → ℝ) y

/-- Explicit unfolding of `derivStepKernel`. -/
lemma derivStepKernel_def (k m : ℕ) (x y : ℝ) :
    derivStepKernel k m x y =
      ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ (k - 1 - j) *
        (Set.Ioc (x + (j : ℝ) / m) (x + ((j : ℝ) + 1) / m)).indicator (1 : ℝ → ℝ) y := by rfl

/-- Centered single-observation derivative kernel
$Z(x, y) = G(x, y) - \Delta_{1 / m}^k F(x)$ with $F = \mathrm{cdf}\, Q$. -/
noncomputable def derivCenteredKernel (Q : Measure ℝ) (k m : ℕ) (x y : ℝ) : ℝ :=
  derivStepKernel k m x y - (fwdDiff (1 / (m : ℝ)))^[k] (cdf Q) x

/-- Explicit unfolding of `derivCenteredKernel`. -/
lemma derivCenteredKernel_def (Q : Measure ℝ) (k m : ℕ) (x y : ℝ) :
    derivCenteredKernel Q k m x y =
      derivStepKernel k m x y - (fwdDiff (1 / (m : ℝ)))^[k] (cdf Q) x := by rfl

/-- Borel measurability of $y \mapsto G(x, y)$. -/
theorem measurable_derivStepKernel (k m : ℕ) (x : ℝ) : Measurable (derivStepKernel k m x) := by
  unfold derivStepKernel
  exact Finset.measurable_sum _ fun _ _ ↦
    measurable_const.mul (measurable_const.indicator measurableSet_Ioc)

/-- Borel measurability of $y \mapsto Z(x, y)$. -/
theorem measurable_derivCenteredKernel (Q : Measure ℝ) (k m : ℕ) (x : ℝ) :
    Measurable (derivCenteredKernel Q k m x) :=
  (measurable_derivStepKernel k m x).sub measurable_const

private lemma pairwise_disjoint_step_Ioc (m : ℕ) (x : ℝ) :
    Pairwise fun i j : ℕ ↦
      Disjoint (Set.Ioc (x + (i : ℝ) / m) (x + ((i : ℝ) + 1) / m))
        (Set.Ioc (x + (j : ℝ) / m) (x + ((j : ℝ) + 1) / m)) := by
  intro i j hij
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
    have hdiv : ((i : ℝ) + 1) / m ≤ (j : ℝ) / m :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hm_pos.le
    linarith [hyi.2, hyj.1]

/-- Uniform bound $|G(x, y)| \le d_k$ (`centralBinomMax k`) for all $k, m \in \mathbb{N}$ and
$x, y \in \mathbb{R}$. -/
theorem abs_derivStepKernel_le (k m : ℕ) (x y : ℝ) :
    |derivStepKernel k m x y| ≤ centralBinomMax k := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [derivStepKernel_def, centralBinomMax_def]
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  rw [derivStepKernel_def]
  by_cases hex : ∃ j ∈ Finset.range k,
      y ∈ Set.Ioc (x + (j : ℝ) / m) (x + ((j : ℝ) + 1) / m)
  · rcases hex with ⟨j₀, hj₀, hy₀⟩
    rw [Finset.sum_eq_single j₀]
    · simp only [Set.indicator_of_mem hy₀, Pi.one_apply, mul_one, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact_mod_cast choose_le_centralBinomMax hk j₀
    · intro j _ hne
      have hnot := Set.disjoint_left.mp (pairwise_disjoint_step_Ioc m x hne.symm) hy₀
      simp [Set.indicator_of_notMem hnot]
    · intro hnot; exact absurd hj₀ hnot
  · push Not at hex
    rw [Finset.sum_eq_zero fun j hj ↦ by simp [Set.indicator_of_notMem (hex j hj)], abs_zero]
    exact Nat.cast_nonneg _

/-- Exact pointwise square expansion
$G(x, y)^2 = \sum_{j = 0}^{k - 1} \binom{k - 1}{j}^2
\mathbf{1}_{(x + j / m, x + (j + 1) / m]}(y)$. -/
theorem sq_derivStepKernel (k m : ℕ) (x y : ℝ) :
    derivStepKernel k m x y ^ 2 =
      ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) ^ 2 *
        (Set.Ioc (x + (j : ℝ) / m) (x + ((j : ℝ) + 1) / m)).indicator (1 : ℝ → ℝ) y := by
  classical
  rw [derivStepKernel_def]
  by_cases hex : ∃ j ∈ Finset.range k,
      y ∈ Set.Ioc (x + (j : ℝ) / m) (x + ((j : ℝ) + 1) / m)
  · rcases hex with ⟨j₀, hj₀, hy₀⟩
    have hnot : ∀ j, j ≠ j₀ → y ∉ Set.Ioc (x + (j : ℝ) / m) (x + ((j : ℝ) + 1) / m) :=
      fun j hne ↦ Set.disjoint_left.mp (pairwise_disjoint_step_Ioc m x hne.symm) hy₀
    have hlhs : (∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ (k - 1 - j) *
        (Set.Ioc (x + (j : ℝ) / m) (x + ((j : ℝ) + 1) / m)).indicator (1 : ℝ → ℝ) y) =
        ((k - 1).choose j₀ : ℝ) * (-1 : ℝ) ^ (k - 1 - j₀) := by
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [Set.indicator_of_notMem (hnot j hne)])
        (fun h ↦ absurd hj₀ h)]
      simp [Set.indicator_of_mem hy₀]
    have hrhs : (∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) ^ 2 *
        (Set.Ioc (x + (j : ℝ) / m) (x + ((j : ℝ) + 1) / m)).indicator (1 : ℝ → ℝ) y) =
        ((k - 1).choose j₀ : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [Set.indicator_of_notMem (hnot j hne)])
        (fun h ↦ absurd hj₀ h)]
      simp [Set.indicator_of_mem hy₀]
    rw [hlhs, hrhs, mul_pow, ← pow_mul, mul_comm (k - 1 - j₀) 2, pow_mul, neg_one_sq, one_pow,
      mul_one]
  · push Not at hex
    rw [Finset.sum_eq_zero fun j hj ↦ by simp [Set.indicator_of_notMem (hex j hj)],
      Finset.sum_eq_zero fun j hj ↦ by simp [Set.indicator_of_notMem (hex j hj)], sq, mul_zero]

private lemma fwdDiff_apply_real (h : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fwdDiff h f u = f (u + h) - f u := by
  have h1 := unitInterval.fwdDiff_iter_eq_sum_shift_real 1 f h u
  simp only [Function.iterate_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.sub_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
    zero_mul, add_zero, Nat.sub_self, pow_zero, Nat.choose_self, one_mul] at h1
  linarith

private lemma fwdDiff_iter_eq_sum_increments {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ) (h x : ℝ) :
    (fwdDiff h)^[k] f x =
      ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ (k - 1 - j) *
        (f (x + ((j : ℝ) + 1) * h) - f (x + (j : ℝ) * h)) := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [hk_eq, Function.iterate_succ_apply,
    unitInterval.fwdDiff_iter_eq_sum_shift_real (k - 1) (fwdDiff h f) h x, Nat.sub_add_cancel hk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fwdDiff_apply_real, show x + (j : ℝ) * h + h = x + ((j : ℝ) + 1) * h by ring]
  ring

private lemma measureReal_Ioc_eq_cdf_sub (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {a b : ℝ} (hab : a ≤ b) :
    Q.real (Set.Ioc a b) = cdf Q b - cdf Q a := by
  rw [cdf_eq_real, cdf_eq_real]
  have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
  have hadd := measureReal_union (μ := Q) hdisj measurableSet_Ioc
  rw [hunion] at hadd
  linarith

private lemma integrable_derivStepKernel (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (k m : ℕ) (x : ℝ) : Integrable (derivStepKernel k m x) Q :=
  Integrable.of_bound (measurable_derivStepKernel k m x).aestronglyMeasurable (centralBinomMax k)
    (Filter.Eventually.of_forall fun y ↦ by
      simpa [Real.norm_eq_abs] using abs_derivStepKernel_le k m x y)

private lemma integrable_sq_derivStepKernel (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (k m : ℕ) (x : ℝ) : Integrable (fun y ↦ derivStepKernel k m x y ^ 2) Q :=
  Integrable.of_bound ((measurable_derivStepKernel k m x).pow_const 2).aestronglyMeasurable
    ((centralBinomMax k : ℝ) ^ 2) (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_derivStepKernel_le k m x y) 2)

/-- Expectation $\int G(x, y)\, dQ(y) = \Delta_{1 / m}^k F(x)$ for any probability measure $Q$ and
order $k \ge 1$. -/
theorem integral_derivStepKernel (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (x : ℝ) :
    ∫ y, derivStepKernel k m x y ∂Q = (fwdDiff (1 / (m : ℝ)))^[k] (cdf Q) x := by
  rw [fwdDiff_iter_eq_sum_increments hk (cdf Q) (1 / (m : ℝ)) x]
  simp_rw [derivStepKernel_def]
  rw [(integral_finset_sum_fun Q (Finset.range k)
    (fun j y ↦ ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ (k - 1 - j) *
      (Set.Ioc (x + (j : ℝ) / m) (x + ((j : ℝ) + 1) / m)).indicator (1 : ℝ → ℝ) y)
    fun j _ ↦ ((integrable_indicator_iff measurableSet_Ioc).mpr integrableOn_const).const_mul _).1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_indicator_one measurableSet_Ioc]
  have hab : x + (j : ℝ) / m ≤ x + ((j : ℝ) + 1) / m := by
    linarith [div_le_div_of_nonneg_right (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)
      (Nat.cast_nonneg (α := ℝ) m)]
  rw [measureReal_Ioc_eq_cdf_sub Q hab,
    show x + ((j : ℝ) + 1) * (1 / (m : ℝ)) = x + ((j : ℝ) + 1) / m by ring,
    show x + (j : ℝ) * (1 / (m : ℝ)) = x + (j : ℝ) / m by ring]

/-- Centering identity $\int Z(x, y)\, dQ(y) = 0$ for any probability measure $Q$ and $k \ge 1$
(`randlindArxiv.tex`, line 972). -/
theorem integral_derivCenteredKernel (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (x : ℝ) :
    ∫ y, derivCenteredKernel Q k m x y ∂Q = 0 := by
  simp_rw [derivCenteredKernel_def]
  rw [integral_sub (integrable_derivStepKernel Q k m x) (integrable_const _),
    integral_derivStepKernel Q hk m x, integral_const, probReal_univ, one_smul, sub_self]

/-- At order $k = 1$, $|Z(x, y)| \le d_1 = 1$ holds pointwise for every measure $Q$ on
$\mathbb{R}$, $m \in \mathbb{N}$, and $x, y \in \mathbb{R}$. -/
theorem abs_derivCenteredKernel_one_le (Q : Measure ℝ) (m : ℕ) (x y : ℝ) :
    |derivCenteredKernel Q 1 m x y| ≤ centralBinomMax 1 := by
  rw [derivCenteredKernel_def, centralBinomMax_one, Nat.cast_one, Function.iterate_one,
    fwdDiff_apply_real]
  have hstep_nn : 0 ≤ derivStepKernel 1 m x y := by
    simp only [derivStepKernel_def, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
      Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_mul]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hstep_le : derivStepKernel 1 m x y ≤ 1 :=
    (le_abs_self _).trans (by simpa using abs_derivStepKernel_le 1 m x y)
  have hmono : cdf Q x ≤ cdf Q (x + 1 / (m : ℝ)) :=
    (cdf Q).mono (by linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) m)])
  rw [abs_le]
  exact ⟨by linarith [cdf_nonneg Q x, cdf_le_one Q (x + 1 / (m : ℝ))],
    by linarith [cdf_nonneg Q x, cdf_le_one Q (x + 1 / (m : ℝ))]⟩

/-- For every $k \ge 1$, $|Z(x, y)| \le 2 d_k$ holds pointwise for all $m \in \mathbb{N}$ and
$x, y \in \mathbb{R}$. -/
theorem abs_derivCenteredKernel_le_two_mul (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (x y : ℝ) :
    |derivCenteredKernel Q k m x y| ≤ 2 * (centralBinomMax k : ℝ) := by
  rw [derivCenteredKernel_def]
  have hfwd : |(fwdDiff (1 / (m : ℝ)))^[k] (cdf Q) x| ≤ centralBinomMax k := by
    rw [← integral_derivStepKernel Q hk m x]
    calc
      |∫ y', derivStepKernel k m x y' ∂Q|
        ≤ ∫ y', |derivStepKernel k m x y'| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ _, (centralBinomMax k : ℝ) ∂Q :=
          integral_mono (integrable_derivStepKernel Q k m x).abs (integrable_const _)
            fun y' ↦ abs_derivStepKernel_le k m x y'
      _ = centralBinomMax k := by rw [integral_const, probReal_univ, one_smul]
  have htri : |derivStepKernel k m x y - (fwdDiff (1 / (m : ℝ)))^[k] (cdf Q) x| ≤
      |derivStepKernel k m x y| + |(fwdDiff (1 / (m : ℝ)))^[k] (cdf Q) x| := by
    simpa [sub_eq_add_neg] using
      abs_add_le (derivStepKernel k m x y) (-(fwdDiff (1 / (m : ℝ)))^[k] (cdf Q) x)
  linarith [abs_derivStepKernel_le k m x y]

/-- Exact variance decomposition
$\mathbb{E}[Z(x)^2] = \mathbb{E}[G(x)^2] - (\Delta_{1 / m}^k F(x))^2$. -/
theorem integral_sq_derivCenteredKernel (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (x : ℝ) :
    ∫ y, derivCenteredKernel Q k m x y ^ 2 ∂Q =
      ∫ y, derivStepKernel k m x y ^ 2 ∂Q - ((fwdDiff (1 / (m : ℝ)))^[k] (cdf Q) x) ^ 2 := by
  set c : ℝ := (fwdDiff (1 / (m : ℝ)))^[k] (cdf Q) x
  have hintG := integrable_derivStepKernel Q k m x
  have hintG2 := integrable_sq_derivStepKernel Q k m x
  have hexp : ∀ y, derivCenteredKernel Q k m x y ^ 2 =
      (derivStepKernel k m x y ^ 2 - 2 * c * derivStepKernel k m x y) + c ^ 2 := fun y ↦ by
    rw [derivCenteredKernel_def]; ring
  simp_rw [hexp]
  rw [integral_add (f := fun y ↦ derivStepKernel k m x y ^ 2 - 2 * c * derivStepKernel k m x y)
      (g := fun _ ↦ c ^ 2) (hintG2.sub (hintG.const_mul _)) (integrable_const _),
    integral_sub (f := fun y ↦ derivStepKernel k m x y ^ 2)
      (g := fun y ↦ 2 * c * derivStepKernel k m x y) hintG2 (hintG.const_mul _),
    integral_const_mul, integral_derivStepKernel Q hk m x, integral_const, probReal_univ, one_smul]
  ring

/-- Second-moment upper bound $\mathbb{E}[Z(x)^2] \le \mathbb{E}[G(x)^2]$. -/
theorem integral_sq_derivCenteredKernel_le (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (x : ℝ) :
    ∫ y, derivCenteredKernel Q k m x y ^ 2 ∂Q ≤ ∫ y, derivStepKernel k m x y ^ 2 ∂Q := by
  rw [integral_sq_derivCenteredKernel Q hk m x]
  linarith [sq_nonneg ((fwdDiff (1 / (m : ℝ)))^[k] (cdf Q) x)]

/-- **Appendix Lemma A.2, equation `\label{leprz2}`**: for $k < m$,
$0 \le x \le 1 - k / m$, and $F = \mathrm{cdf}\, Q \in C^1([0, 1])$ with $\rho = F^{(1)}$,
$\mathbb{E}[G(x)^2] = \frac{\binom{2(k - 1)}{k - 1}}{m}
\widetilde{\mathbb{E}}[\rho(x + (\widetilde{R}_{k - 1} + \widetilde{V}) / m)]$. -/
theorem integral_sq_derivStepKernel_eq (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {k m : ℕ} (hm : k < m) {x : ℝ} (hx0 : 0 ≤ x)
    (hxk : x ≤ 1 - (k : ℝ) / m) (hF1 : ContDiffOn ℝ (1 : ℕ) (cdf Q) unitInterval) :
    ∫ y, derivStepKernel k m x y ^ 2 ∂Q =
      (((2 * (k - 1)).choose (k - 1) : ℝ) / m) *
        ∫ t, iteratedDerivUnitInterval 1 (cdf Q) hF1
          (Set.projIcc 0 1 zero_le_one (x + t / m)) ∂(squaredBinomUniformMeasure k) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  set ρ : C(unitInterval, ℝ) := iteratedDerivUnitInterval 1 (cdf Q) hF1
  let g : ℝ → ℝ := fun t ↦ ρ (Set.projIcc 0 1 zero_le_one (x + t / m))
  have hg_cont : Continuous g := ρ.continuous.comp (continuous_projIcc.comp (by fun_prop))
  rw [integral_squaredBinomUniformMeasure k hg_cont]
  have hch_ne : (((2 * (k - 1)).choose (k - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k - 1 ≤ 2 * (k - 1))).ne'
  have hcancel : (((2 * (k - 1)).choose (k - 1) : ℝ) / m) *
      ((((2 * (k - 1)).choose (k - 1) : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range k, (((k - 1).choose j ^ 2 : ℕ) : ℝ) *
          ∫ v, g ((j : ℝ) + v) ∂(TauCeti.Probability.uniformMeasure 0 1)) =
      (1 / (m : ℝ)) * ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) ^ 2 *
        ∫ v, g ((j : ℝ) + v) ∂(TauCeti.Probability.uniformMeasure 0 1) := by
    push_cast; field_simp
  rw [hcancel, Finset.mul_sum]
  simp_rw [sq_derivStepKernel]
  rw [(integral_finset_sum_fun Q (Finset.range k)
    (fun j y ↦ ((k - 1).choose j : ℝ) ^ 2 *
      (Set.Ioc (x + (j : ℝ) / m) (x + ((j : ℝ) + 1) / m)).indicator (1 : ℝ → ℝ) y)
    fun j _ ↦ ((integrable_indicator_iff measurableSet_Ioc).mpr integrableOn_const).const_mul _).1]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [integral_const_mul, integral_indicator_one measurableSet_Ioc]
  have hab : x + (j : ℝ) / m ≤ x + ((j : ℝ) + 1) / m := by
    linarith [div_le_div_of_nonneg_right (by linarith : (j : ℝ) ≤ (j : ℝ) + 1) hm_pos.le]
  rw [measureReal_Ioc_eq_cdf_sub Q hab]
  have hxj0 : 0 ≤ x + (j : ℝ) / m := add_nonneg hx0 (div_nonneg (Nat.cast_nonneg _) hm_pos.le)
  have hxj1 : (x + (j : ℝ) / m) + ((1 : ℕ) : ℝ) * (1 / (m : ℝ)) ≤ 1 := by
    have hdiv : ((j : ℝ) + 1) / m ≤ (k : ℝ) / m :=
      div_le_div_of_nonneg_right (by exact_mod_cast hj) hm_pos.le
    have heq : (x + (j : ℝ) / m) + ((1 : ℕ) : ℝ) * (1 / (m : ℝ)) = x + ((j : ℝ) + 1) / m := by
      push_cast; ring
    linarith
  have hfwd := unitInterval.fwdDiff_iter_eq_integral_irwinHall hF1
    (by positivity : 0 ≤ 1 / (m : ℝ)) hxj0 hxj1
  rw [Function.iterate_one, fwdDiff_apply_real, pow_one,
    TauCeti.Probability.irwinHallMeasure_one,
    show x + (j : ℝ) / m + 1 / (m : ℝ) = x + ((j : ℝ) + 1) / m by ring] at hfwd
  rw [hfwd]
  have hae : ∀ᵐ v ∂(TauCeti.Probability.uniformMeasure 0 1), v ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [TauCeti.Probability.irwinHallMeasure_one] using
      TauCeti.Probability.ae_mem_Icc_irwinHallMeasure 1
  have hint_congr :
      ∫ v, iteratedDerivWithin 1 (cdf Q) unitInterval (x + (j : ℝ) / m + 1 / (m : ℝ) * v)
        ∂(TauCeti.Probability.uniformMeasure 0 1) =
      ∫ v, g ((j : ℝ) + v) ∂(TauCeti.Probability.uniformMeasure 0 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with v hv
    have hj_le : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hv_le : ((j : ℝ) + v) / m ≤ (k : ℝ) / m :=
      div_le_div_of_nonneg_right (by linarith [hv.2]) hm_pos.le
    have hmem : x + ((j : ℝ) + v) / m ∈ unitInterval :=
      ⟨add_nonneg hx0 (div_nonneg (by linarith [hv.1]) hm_pos.le), by linarith⟩
    dsimp [g, ρ]
    rw [Set.projIcc_of_mem zero_le_one hmem, iteratedDerivUnitInterval_apply]
    congr 1; ring
  rw [hint_congr]; ring

/-- **Smooth-CDF counterexample to equation `\label{leprz1b}` of Appendix Lemma A.2 at $k = 2$**:
there exists a Borel probability measure $Q$ concentrated on $[0, 1]$ whose distribution function
$F(t) = 1 - (1 - t)^8$ on $[0, 1]$ belongs to $C^2([0, 1])$ with strictly positive density
$F^{(1)}(t) = 8(1 - t)^7 > 0$ on $(0, 1)$, yet at $k = 2$, $m = 4$, and
$x = 1 / 8 \in (0, 1 - 2 / 4)$, $Q(|Z(1 / 8)| > d_2) > 0$. -/
theorem exists_smooth_cdf_counterexample_lemma_A2 :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q unitInterval = 1 ∧
      ContDiffOn ℝ (2 : ℕ) (cdf Q) unitInterval ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < iteratedDerivWithin 1 (cdf Q) unitInterval t) ∧
      0 < Q.real {y : ℝ | (centralBinomMax 2 : ℝ) < |derivCenteredKernel Q 2 4 (1 / 8) y|} := by
  let dens : ℝ → ℝ := fun t ↦ 8 * (1 - t) ^ 7
  let μ0 : Measure ℝ := volume.restrict unitInterval
  let Q : Measure ℝ := μ0.withDensity (fun t ↦ ENNReal.ofReal (dens t))
  have hanti : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 8) (dens t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 8) (8 * (1 - t) ^ 7 * (0 - 1)) t := h1.pow 8
    convert h2.neg using 1; dsimp [dens]; ring
  have hint_ab : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal (dens t) ∂volume =
        ENNReal.ofReal ((1 - a) ^ 8 - (1 - b) ^ 8) := by
    intro a b _ hab hb1
    have hnn : ∀ t ∈ Set.Icc a b, 0 ≤ dens t := fun t ht ↦
      mul_nonneg (by norm_num) (pow_nonneg (by linarith [ht.2]) 7)
    have hcont : Continuous dens := by dsimp [dens]; fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc hnn), MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hanti t)
        (hcont.intervalIntegrable a b)]
    congr 1; ring
  have hQ_unit : Q unitInterval = 1 := by
    dsimp [Q, μ0]
    rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_self, hint_ab le_rfl zero_le_one le_rfl]
    norm_num
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    dsimp [Q, μ0]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      hint_ab le_rfl zero_le_one le_rfl]
    norm_num
  have hcdf_Icc : ∀ t ∈ unitInterval, cdf Q t = 1 - (1 - t) ^ 8 := fun t ht ↦ by
    rw [cdf_eq_real, Measure.real]
    dsimp [Q, μ0]
    have hinter : Set.Iic t ∩ unitInterval = Set.Icc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans ht.2⟩⟩
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      hinter, hint_ab le_rfl ht.1 ht.2, ENNReal.toReal_ofReal]
    · ring
    · linarith [pow_le_one₀ (n := 8) (by linarith [ht.2] : 0 ≤ 1 - t) (by linarith [ht.1])]
  have hpoly_cd : ContDiff ℝ (2 : ℕ) (fun t : ℝ ↦ 1 - (1 - t) ^ 8) := by fun_prop
  have hcd2 : ContDiffOn ℝ (2 : ℕ) (cdf Q) unitInterval := hpoly_cd.contDiffOn.congr hcdf_Icc
  have hpos_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < iteratedDerivWithin 1 (cdf Q) unitInterval t := fun t ht ↦ by
    have ht_mem : t ∈ unitInterval := Set.Ioo_subset_Icc_self ht
    rw [iteratedDerivWithin_one, derivWithin_congr hcdf_Icc (hcdf_Icc t ht_mem)]
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - (1 - s) ^ 8) (dens t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hanti t).neg using 1
      · ext s; simp
      · ring
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht_mem)]
    dsimp [dens]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    positivity
  refine ⟨Q, hQ_prob, hQ_unit, hcd2, hpos_deriv, ?_⟩
  have h18 : (1 / 8 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have h38 : (3 / 8 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have h58 : (5 / 8 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have hfwd_neg : (fwdDiff (1 / (4 : ℕ) : ℝ))^[2] (cdf Q) (1 / 8) < 0 := by
    rw [unitInterval.fwdDiff_iter_eq_sum_shift_real]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [show (1 / 8 : ℝ) + ((0 : ℕ) : ℝ) * (1 / (4 : ℕ) : ℝ) = 1 / 8 by norm_num,
      show (1 / 8 : ℝ) + ((1 : ℕ) : ℝ) * (1 / (4 : ℕ) : ℝ) = 3 / 8 by norm_num,
      show (1 / 8 : ℝ) + ((2 : ℕ) : ℝ) * (1 / (4 : ℕ) : ℝ) = 5 / 8 by norm_num,
      hcdf_Icc _ h18, hcdf_Icc _ h38, hcdf_Icc _ h58]
    norm_num
  have hsub : Set.Ioc (3 / 8 : ℝ) (5 / 8) ⊆
      {y : ℝ | (centralBinomMax 2 : ℝ) < |derivCenteredKernel Q 2 4 (1 / 8) y|} := fun y hy ↦ by
    simp only [Set.mem_ofPred_eq, centralBinomMax_two, Nat.cast_one, derivCenteredKernel_def]
    have hy_not0 : y ∉ Set.Ioc ((1 / 8 : ℝ) + ((0 : ℕ) : ℝ) / (4 : ℕ))
        ((1 / 8 : ℝ) + (((0 : ℕ) : ℝ) + 1) / (4 : ℕ)) := fun hmem ↦ by
      simp only [Nat.cast_zero, Nat.cast_ofNat] at hmem; linarith [hy.1, hmem.2]
    have hy_mem1 : y ∈ Set.Ioc ((1 / 8 : ℝ) + ((1 : ℕ) : ℝ) / (4 : ℕ))
        ((1 / 8 : ℝ) + (((1 : ℕ) : ℝ) + 1) / (4 : ℕ)) := by
      simp only [Nat.cast_one, Nat.cast_ofNat]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hG1 : derivStepKernel 2 4 (1 / 8) y = 1 := by
      rw [derivStepKernel_def]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Set.indicator_of_notMem hy_not0, Set.indicator_of_mem hy_mem1]
      norm_num
    rw [hG1]
    exact (by linarith : (1 : ℝ) < 1 - (fwdDiff (1 / (4 : ℕ) : ℝ))^[2] (cdf Q) (1 / 8)).trans_le
      (le_abs_self _)
  have hIoc_pos : 0 < Q.real (Set.Ioc (3 / 8) (5 / 8)) := by
    rw [measureReal_Ioc_eq_cdf_sub Q (by norm_num : (3 / 8 : ℝ) ≤ 5 / 8),
      hcdf_Icc _ h58, hcdf_Icc _ h38]
    norm_num
  exact hIoc_pos.trans_le (measureReal_mono hsub)

/-! ### Uncentered Bennett MGF & Concentration Bridge -/

/-- **Uncentered Bennett upper-MGF bound**: if $|G| \le d$ almost everywhere under a probability
measure $P$ (`0 < d`) and $\beta \ge 0$, then with $\mu = \int G\, dP$,
$\int \exp(\beta (G - \mu))\, dP \le \exp\bigl((\Phi(\beta d) / d^2) \int G^2\, dP\bigr)$. -/
theorem integral_exp_mul_sub_integral_le_exp_bennettPhi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → ℝ} (hG_meas : AEMeasurable G P)
    {d : ℝ} (hd : 0 < d) (hG_le : ∀ᵐ ω ∂P, |G ω| ≤ d) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ ω, Real.exp (β * (G ω - ∫ ω', G ω' ∂P)) ∂P ≤
      Real.exp ((bennettPhi (β * d) / d ^ 2) * ∫ ω, G ω ^ 2 ∂P) := by
  set μ : ℝ := ∫ ω', G ω' ∂P
  have hintG : Integrable G P := Integrable.of_bound hG_meas.aestronglyMeasurable d
    (by filter_upwards [hG_le] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have hintG2 : Integrable (fun ω ↦ G ω ^ 2) P :=
    Integrable.of_bound (hG_meas.pow_const 2).aestronglyMeasurable (d ^ 2)
      (by filter_upwards [hG_le] with ω hω
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hint_exp : Integrable (fun ω ↦ Real.exp (β * G ω)) P :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp_aemeasurable
      (hG_meas.const_mul β)).aestronglyMeasurable (Real.exp (β * d))
      (by filter_upwards [hG_le] with ω hω
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hβ))
  have hae_bound : ∀ᵐ ω ∂P,
      Real.exp (β * G ω) ≤ (1 + β * G ω) + (bennettPhi (β * d) / d ^ 2) * G ω ^ 2 := by
    filter_upwards [hG_le] with ω hω
    exact exp_mul_le_one_add_mul_add_bennettPhi hd hβ ((le_abs_self _).trans hω)
  have h1 : ∫ ω, Real.exp (β * G ω) ∂P ≤
      1 + β * μ + (bennettPhi (β * d) / d ^ 2) * ∫ ω, G ω ^ 2 ∂P := by
    have hint12 : Integrable (fun ω ↦ 1 + β * G ω) P := (integrable_const 1).add (hintG.const_mul β)
    have hint3 : Integrable (fun ω ↦ (bennettPhi (β * d) / d ^ 2) * G ω ^ 2) P := hintG2.const_mul _
    have hint_rhs : Integrable (fun ω ↦ (1 + β * G ω) + (bennettPhi (β * d) / d ^ 2) * G ω ^ 2) P :=
      hint12.add hint3
    refine (integral_mono_ae hint_exp hint_rhs hae_bound).trans_eq ?_
    rw [integral_add hint12 hint3,
      integral_add (f := fun _ ↦ 1) (g := fun ω ↦ β * G ω)
        (integrable_const 1) (hintG.const_mul β),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  have h2 : 1 + β * μ + (bennettPhi (β * d) / d ^ 2) * ∫ ω, G ω ^ 2 ∂P ≤
      Real.exp (β * μ + (bennettPhi (β * d) / d ^ 2) * ∫ ω, G ω ^ 2 ∂P) := by
    linarith [Real.add_one_le_exp (β * μ + (bennettPhi (β * d) / d ^ 2) * ∫ ω, G ω ^ 2 ∂P)]
  have hfac : (fun ω ↦ Real.exp (β * (G ω - μ))) =
      fun ω ↦ Real.exp (-β * μ) * Real.exp (β * G ω) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  rw [hfac, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

/-- **Uncentered Bennett lower-MGF bound**: under $|G| \le d$ a.e. (`0 < d`) and $\beta \ge 0$,
$\int \exp(-\beta (G - \mu))\, dP \le \exp\bigl((\Phi(\beta d) / d^2) \int G^2\, dP\bigr)$. -/
theorem integral_exp_neg_mul_sub_integral_le_exp_bennettPhi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → ℝ} (hG_meas : AEMeasurable G P)
    {d : ℝ} (hd : 0 < d) (hG_le : ∀ᵐ ω ∂P, |G ω| ≤ d) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ ω, Real.exp (-β * (G ω - ∫ ω', G ω' ∂P)) ∂P ≤
      Real.exp ((bennettPhi (β * d) / d ^ 2) * ∫ ω, G ω ^ 2 ∂P) := by
  have hneg_le : ∀ᵐ ω ∂P, |-G ω| ≤ d := by simpa [abs_neg] using hG_le
  have h := integral_exp_mul_sub_integral_le_exp_bennettPhi hG_meas.neg hd hneg_le hβ
  have heq : (fun ω ↦ Real.exp (β * (-G ω - ∫ ω', -G ω' ∂P))) =
      fun ω ↦ Real.exp (-β * (G ω - ∫ ω', G ω' ∂P)) := by
    ext ω; rw [integral_neg]; congr 1; ring
  simpa [heq, neg_sq] using h

private lemma measureReal_sum_weighted_centered_ge_le_aux {Ω κ ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    [Fintype κ] [Nonempty κ] [Fintype ι]
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q)
    {w : ι → ℝ} (hw_nn : ∀ l, 0 ≤ w l) (hw_sum : ∑ l : ι, w l = 1)
    {g : ι → ℝ → ℝ} (hg_meas : ∀ l, Measurable (g l))
    {d : ℝ} (hd : 0 < d) (hg_le : ∀ l y, |g l y| ≤ d)
    {c : ℝ} (hc_pos : 0 < c) (hc : d⁻¹ ^ 2 * ∑ l : ι, w l * ∫ y, g l y ^ 2 ∂Q ≤ c)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | (Fintype.card κ : ℝ) * c * d * ε ≤
        ∑ r : κ, ∑ l : ι, w l * (g l (X r ω) - ∫ y, g l y ∂Q)} ≤
      Real.exp (-(Fintype.card κ : ℝ) * c * bennettRate ε) := by
  let G : ℝ → ℝ := fun y ↦ ∑ l : ι, w l * g l y
  have hG_meas : Measurable G := Finset.measurable_sum _ fun l _ ↦ measurable_const.mul (hg_meas l)
  have hG_abs : ∀ y, |G y| ≤ d := fun y ↦ by
    calc
      |∑ l : ι, w l * g l y| ≤ ∑ l : ι, |w l * g l y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : ι, w l * |g l y| :=
          Finset.sum_congr rfl fun l _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nn l)]
      _ ≤ ∑ l : ι, w l * d :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hg_le l y) (hw_nn l)
      _ = d := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hint_gl : ∀ l, Integrable (g l) Q := fun l ↦
    Integrable.of_bound (hg_meas l).aestronglyMeasurable d
      (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hg_le l y)
  have hint_gl2 : ∀ l, Integrable (fun y ↦ g l y ^ 2) Q := fun l ↦
    Integrable.of_bound ((hg_meas l).pow_const 2).aestronglyMeasurable (d ^ 2)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_le l y) 2)
  have hG_mean : ∫ y, G y ∂Q = ∑ l : ι, w l * ∫ y, g l y ∂Q := by
    dsimp [G]
    rw [(integral_finset_sum_fun Q _ _ fun l _ ↦ (hint_gl l).const_mul _).1]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  have hG_sq_le : ∀ y, G y ^ 2 ≤ ∑ l : ι, w l * g l y ^ 2 := fun y ↦ by
    simpa [G, smul_eq_mul] using
      (Even.convexOn_pow (𝕜 := ℝ) ⟨1, rfl⟩).map_sum_le (t := Finset.univ) (w := w)
        (p := fun l ↦ g l y) (fun l _ ↦ hw_nn l) hw_sum (fun _ _ ↦ Set.mem_univ _)
  have hint_G2 : Integrable (fun y ↦ G y ^ 2) Q :=
    Integrable.of_bound (hG_meas.pow_const 2).aestronglyMeasurable (d ^ 2)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hG_abs y) 2)
  have hvar_le : (1 / d ^ 2) * ∫ y, G y ^ 2 ∂Q ≤ c := by
    obtain ⟨hsum_eq, hint_sum⟩ :=
      integral_finset_sum_fun Q Finset.univ (fun l y ↦ w l * g l y ^ 2)
        fun l _ ↦ (hint_gl2 l).const_mul _
    have hle_int : ∫ y, G y ^ 2 ∂Q ≤ ∑ l : ι, w l * ∫ y, g l y ^ 2 ∂Q :=
      (integral_mono hint_G2 hint_sum hG_sq_le).trans_eq
        (hsum_eq.trans (Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _))
    calc
      (1 / d ^ 2) * ∫ y, G y ^ 2 ∂Q
        ≤ (1 / d ^ 2) * ∑ l : ι, w l * ∫ y, g l y ^ 2 ∂Q :=
          mul_le_mul_of_nonneg_left hle_int (by positivity)
      _ = d⁻¹ ^ 2 * ∑ l : ι, w l * ∫ y, g l y ^ 2 ∂Q := by rw [one_div, inv_pow]
      _ ≤ c := hc
  let V : κ → Ω → ℝ := fun r ω ↦ G (X r ω) - ∫ y, G y ∂Q
  have hV_eq : ∀ r ω, V r ω = ∑ l : ι, w l * (g l (X r ω) - ∫ y, g l y ∂Q) := fun r ω ↦ by
    dsimp [V, G]; rw [hG_mean, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ (mul_sub (w l) _ _).symm
  have hV_meas : ∀ r, Measurable (V r) := fun r ↦ (hG_meas.comp (h_meas r)).sub measurable_const
  have hV_indep : iIndepFun V P :=
    h_indep.comp (fun _ y ↦ G y - ∫ y', G y' ∂Q) fun _ ↦ hG_meas.sub measurable_const
  have hV_bdd : ∀ r ω, V r ω ≤ 2 * d := fun r ω ↦ by
    have hmu : |∫ y, G y ∂Q| ≤ d := by
      refine abs_integral_le_integral_abs.trans ((integral_mono
        (Integrable.of_bound hG_meas.aestronglyMeasurable d
          (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hG_abs y)).abs
        (integrable_const d) hG_abs).trans_eq ?_)
      rw [integral_const, probReal_univ, one_smul]
    linarith [(le_abs_self _).trans (hG_abs (X r ω)), (neg_le_abs _).trans hmu]
  set β : ℝ := Real.log (1 + ε) / d
  have hβ : 0 ≤ β := div_nonneg (Real.log_nonneg (by linarith)) hd.le
  have hβd : β * d = Real.log (1 + ε) := div_mul_cancel₀ _ hd.ne'
  have hmgf : mgf (fun ω ↦ ∑ r : κ, V r ω) P β ≤
      Real.exp ((Fintype.card κ : ℝ) * c * bennettPhi (Real.log (1 + ε))) := by
    rw [hV_indep.mgf_sum_of_aemeasurable fun r _ ↦ (hV_meas r).aemeasurable]
    have hr : ∀ r : κ, mgf (V r) P β ≤ Real.exp (c * bennettPhi (Real.log (1 + ε))) := fun r ↦ by
      rw [mgf]
      have hmap : ∫ ω, Real.exp (β * V r ω) ∂P =
          ∫ y, Real.exp (β * (G y - ∫ y', G y' ∂Q)) ∂Q := by
        have hm := integral_map (μ := P) (φ := X r) (h_meas r).aemeasurable
          (f := fun y ↦ Real.exp (β * (G y - ∫ y', G y' ∂Q))) (by fun_prop)
        rw [h_law r] at hm
        exact hm.symm
      rw [hmap]
      refine (integral_exp_mul_sub_integral_le_exp_bennettPhi hG_meas.aemeasurable hd
        (Filter.Eventually.of_forall hG_abs) hβ).trans ?_
      rw [hβd, Real.exp_le_exp,
        show bennettPhi (Real.log (1 + ε)) / d ^ 2 * ∫ y, G y ^ 2 ∂Q =
          ((1 / d ^ 2) * ∫ y, G y ^ 2 ∂Q) * bennettPhi (Real.log (1 + ε)) by ring]
      exact mul_le_mul_of_nonneg_right hvar_le (bennettPhi_nonneg _)
    calc
      ∏ r : κ, mgf (V r) P β ≤ ∏ _ : κ, Real.exp (c * bennettPhi (Real.log (1 + ε))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun r _ ↦ hr r
      _ = Real.exp ((Fintype.card κ : ℝ) * c * bennettPhi (Real.log (1 + ε))) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nsmul, nsmul_eq_mul, mul_assoc]
  set t : ℝ := (Fintype.card κ : ℝ) * c * d * ε
  have hS_meas : Measurable (fun ω ↦ ∑ r : κ, V r ω) :=
    Finset.measurable_sum _ fun r _ ↦ hV_meas r
  have hint_pos : Integrable (fun ω ↦ Real.exp (β * ∑ r : κ, V r ω)) P := by
    refine Integrable.of_bound (Real.continuous_exp.measurable.comp
      (hS_meas.const_mul β)).aestronglyMeasurable
      (Real.exp (β * ((Fintype.card κ : ℝ) * (2 * d))))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβ)
    simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hV_bdd r ω
  simp_rw [← hV_eq]
  refine (measure_ge_le_exp_mul_mgf t hβ hint_pos).trans
    ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  have hbt : β * t = (Fintype.card κ : ℝ) * c * (Real.log (1 + ε) * ε) := by
    dsimp [β, t]; field_simp [hd.ne']
  have hdual := mul_sub_bennettPhi_log_one_add (u := ε) (by linarith)
  rw [neg_mul, hbt, ← hdual]; ring

/-- **Weighted uncentered Bennett concentration inequality**:
for i.i.d. observations $X_r \sim Q$ ($r \in \kappa$), probability weights $w_l \ge 0$ with
$\sum_l w_l = 1$, measurable kernels $|g_l(y)| \le d$ (`0 < d`), $c \ge d^{-2} \sum_l w_l
\mathbb{E}_Q[g_l^2]$, and $\varepsilon > 0$,
$P\bigl(|\sum_r \sum_l w_l (g_l(X_r) - \mathbb{E}_Q[g_l])| \ge n c d \varepsilon\bigr) \le
2 \exp(-n c \tau(\varepsilon))$. -/
theorem measureReal_abs_sum_weighted_centered_ge_le {Ω κ ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    [Fintype κ] [Nonempty κ] [Fintype ι]
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q)
    {w : ι → ℝ} (hw_nn : ∀ l, 0 ≤ w l) (hw_sum : ∑ l : ι, w l = 1)
    {g : ι → ℝ → ℝ} (hg_meas : ∀ l, Measurable (g l))
    {d : ℝ} (hd : 0 < d) (hg_le : ∀ l y, |g l y| ≤ d)
    {c : ℝ} (hc : d⁻¹ ^ 2 * ∑ l : ι, w l * ∫ y, g l y ^ 2 ∂Q ≤ c)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | (Fintype.card κ : ℝ) * c * d * ε ≤
        |∑ r : κ, ∑ l : ι, w l * (g l (X r ω) - ∫ y, g l y ∂Q)|} ≤
      2 * Real.exp (-(Fintype.card κ : ℝ) * c * bennettRate ε) := by
  have hc_nn : 0 ≤ c := (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hw_nn l) (integral_nonneg fun _ ↦ sq_nonneg _))).trans
    hc
  rcases eq_or_lt_of_le hc_nn with rfl | hc_pos
  · simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  have hup := measureReal_sum_weighted_centered_ge_le_aux h_indep h_meas h_law hw_nn hw_sum hg_meas
    hd hg_le hc_pos hc hε
  have hlow := measureReal_sum_weighted_centered_ge_le_aux h_indep h_meas h_law hw_nn hw_sum
    (g := fun l y ↦ -g l y) (fun l ↦ (hg_meas l).neg) hd
    (fun l y ↦ by simpa [abs_neg] using hg_le l y) hc_pos (by simpa [neg_sq] using hc) hε
  have hlow_eq : {ω | (Fintype.card κ : ℝ) * c * d * ε ≤
      -∑ r : κ, ∑ l : ι, w l * (g l (X r ω) - ∫ y, g l y ∂Q)} =
      {ω | (Fintype.card κ : ℝ) * c * d * ε ≤
        ∑ r : κ, ∑ l : ι, w l * (-g l (X r ω) - ∫ y, -g l y ∂Q)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, integral_neg]
    have hsum_eq : -∑ r : κ, ∑ l : ι, w l * (g l (X r ω) - ∫ y, g l y ∂Q) =
        ∑ r : κ, ∑ l : ι, w l * (-g l (X r ω) - -∫ y, g l y ∂Q) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum_eq]
  rw [← hlow_eq] at hlow
  exact TauCeti.measureReal_le_abs_le_add.trans ((add_le_add hup hlow).trans_eq (by ring))

private lemma cubic_le_bennettRate_aux {ε : ℝ} (hε : 0 ≤ ε) :
    ε ^ 2 / 2 - ε ^ 3 / 6 ≤ bennettRate ε := by
  refine le_trans ?_ (bernstein_rate_le_bennettRate hε)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ε]

private lemma sq_div_three_le_bennettRate_aux {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ^ 2 / 3 ≤ bennettRate ε := by
  refine le_trans ?_ (cubic_le_bennettRate_aux hε0)
  nlinarith [sq_nonneg ε]

/-! ### Section 6, Theorem 6.1: Tail Bound for $B_m^{(k)}(Y_n; x)$ -/

section Theorem61

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]

/-- Bias-variance decomposition of the $k$-th derivative Bernstein estimator:
$B_m^{(k)}(Y_n; x) - F^{(k)}(x) = B_m^{(k)}(Y_n - F; x) + \frac{(m)_k}{m^k} B_{m, k}(F^{(k)}; x) -
F^{(k)}(x)$ for $F = \mathrm{cdf}\, Q \in C^k([0, 1])$ and $m > k$. -/
theorem empiricalBernsteinDeriv_sub_iteratedDeriv_eq (Q : Measure ℝ) {m k : ℕ} (hm : k < m)
    (hFk : ContDiffOn ℝ k (cdf Q) unitInterval) (sample : κ → ℝ) (x : unitInterval) :
    empiricalBernsteinDeriv m k sample x - iteratedDerivUnitInterval k (cdf Q) hFk x =
      unitInterval.bernsteinDerivMap m k
        (fun t ↦ empiricalCdfOfFintype sample t - cdf Q t) x +
      (((m.descFactorial k : ℝ) / (m : ℝ) ^ k) *
        unitInterval.bernsteinKantorovichMap m k hm
          (iteratedDerivUnitInterval k (cdf Q) hFk) x -
        iteratedDerivUnitInterval k (cdf Q) hFk x) := by
  rw [empiricalBernsteinDeriv_def]
  have hsub := DFunLike.congr_fun
    (unitInterval.bernsteinDerivMap_sub m k (empiricalCdfOfFintype sample) (cdf Q)) x
  have hbk := DFunLike.congr_fun (bernsteinDerivMap_eq_descFactorial_div_pow_smul hm hFk) x
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul] at hsub hbk
  change unitInterval.bernsteinDerivMap m k (empiricalCdfOfFintype sample) x - _ =
    unitInterval.bernsteinDerivMap m k (↑(empiricalCdfOfFintype sample) - ↑(cdf Q)) x + _
  linarith

private lemma indicator_Iic_sub_eq_indicator_Ioc {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    (Set.Iic b).indicator (1 : ℝ → ℝ) y - (Set.Iic a).indicator (1 : ℝ → ℝ) y =
      (Set.Ioc a b).indicator (1 : ℝ → ℝ) y := by
  by_cases hya : y ≤ a
  · have hyb : y ∈ Set.Iic b := Set.mem_Iic.mpr (hya.trans hab)
    have hnot : y ∉ Set.Ioc a b := fun h ↦ not_lt_of_ge hya h.1
    simp [Set.indicator_of_mem (Set.mem_Iic.mpr hya), Set.indicator_of_mem hyb,
      Set.indicator_of_notMem hnot]
  · push Not at hya
    by_cases hyb : y ≤ b
    · simp [Set.indicator_of_mem (Set.mem_Iic.mpr hyb),
        Set.indicator_of_notMem (show y ∉ Set.Iic a from not_le.mpr hya),
        Set.indicator_of_mem (show y ∈ Set.Ioc a b from ⟨hya, hyb⟩)]
    · simp [Set.indicator_of_notMem (show y ∉ Set.Iic b from hyb),
        Set.indicator_of_notMem (show y ∉ Set.Iic a from not_le.mpr hya),
        Set.indicator_of_notMem (show y ∉ Set.Ioc a b from fun h ↦ hyb h.2)]

/-- Centered kernel representation of the stochastic term:
$B_m^{(k)}(Y_n - F; x) = \frac{(m)_k}{n} \sum_{r \in \kappa} \sum_{l = 0}^{m - k}
p_{m - k, l}(x) Z(l / m, X_r)$ for $1 \le k \le m$. -/
theorem bernsteinDerivMap_empiricalCdf_sub_cdf_eq (Q : Measure ℝ) {m k : ℕ} (hk : 1 ≤ k)
    (sample : κ → ℝ) (x : unitInterval) :
    unitInterval.bernsteinDerivMap m k
      (fun t ↦ empiricalCdfOfFintype sample t - cdf Q t) x =
      ((m.descFactorial k : ℝ) / (Fintype.card κ : ℝ)) *
        ∑ r : κ, ∑ l : Fin (m - k + 1),
          bernstein (m - k) l x * derivCenteredKernel Q k m ((l : ℝ) / m) (sample r) := by
  have hn_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [unitInterval.bernsteinDerivMap_apply, unitInterval.iteratedDeriv_bernsteinPoly]
  have hfwd_sample : ∀ u : ℝ,
      (fwdDiff (1 / (m : ℝ)))^[k] (empiricalCdfOfFintype sample) u =
        (Fintype.card κ : ℝ)⁻¹ * ∑ r : κ, derivStepKernel k m u (sample r) := fun u ↦ by
    rw [fwdDiff_iter_eq_sum_increments hk _ (1 / (m : ℝ)) u]
    simp_rw [empiricalCdfOfFintype_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    have hstep : ∀ j ∈ Finset.range k,
        ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ (k - 1 - j) *
          ((Fintype.card κ : ℝ)⁻¹ *
            ∑ r : κ, ((Set.Iic (u + ((j : ℝ) + 1) * (1 / (m : ℝ)))).indicator (1 : ℝ → ℝ)
                (sample r) -
              (Set.Iic (u + (j : ℝ) * (1 / (m : ℝ)))).indicator (1 : ℝ → ℝ) (sample r))) =
        (Fintype.card κ : ℝ)⁻¹ * ∑ r : κ,
          ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ (k - 1 - j) *
            (Set.Ioc (u + (j : ℝ) / m) (u + ((j : ℝ) + 1) / m)).indicator (1 : ℝ → ℝ)
              (sample r) := fun j _ ↦ by
      have hab : u + (j : ℝ) / m ≤ u + ((j : ℝ) + 1) / m := by
        linarith [div_le_div_of_nonneg_right (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)
          (Nat.cast_nonneg m)]
      rw [show u + ((j : ℝ) + 1) * (1 / (m : ℝ)) = u + ((j : ℝ) + 1) / m by ring,
        show u + (j : ℝ) * (1 / (m : ℝ)) = u + (j : ℝ) / m by ring]
      simp_rw [indicator_Iic_sub_eq_indicator_Ioc hab]
      rw [Finset.mul_sum (s := Finset.univ), Finset.mul_sum (s := Finset.univ),
        Finset.mul_sum (s := Finset.univ)]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [derivStepKernel_def]
  have hfwd_diff : ∀ u : ℝ,
      (fwdDiff (1 / (m : ℝ)))^[k] (fun t ↦ empiricalCdfOfFintype sample t - cdf Q t) u =
        (Fintype.card κ : ℝ)⁻¹ * ∑ r : κ, derivCenteredKernel Q k m u (sample r) := fun u ↦ by
    rw [fwdDiff_iter_eq_sum_increments hk _ (1 / (m : ℝ)) u]
    have hlin : (∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ (k - 1 - j) *
        ((empiricalCdfOfFintype sample (u + ((j : ℝ) + 1) * (1 / (m : ℝ))) -
            cdf Q (u + ((j : ℝ) + 1) * (1 / (m : ℝ)))) -
          (empiricalCdfOfFintype sample (u + (j : ℝ) * (1 / (m : ℝ))) -
            cdf Q (u + (j : ℝ) * (1 / (m : ℝ)))))) =
        (fwdDiff (1 / (m : ℝ)))^[k] (empiricalCdfOfFintype sample) u -
          (fwdDiff (1 / (m : ℝ)))^[k] (cdf Q) u := by
      rw [fwdDiff_iter_eq_sum_increments hk (empiricalCdfOfFintype sample) (1 / (m : ℝ)) u,
        fwdDiff_iter_eq_sum_increments hk (cdf Q) (1 / (m : ℝ)) u, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, hfwd_sample u]
    simp_rw [derivCenteredKernel_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hfwd_diff]
  have hbern : ∀ l : Fin (m - k + 1),
      ((Fintype.card κ : ℝ)⁻¹ * ∑ r : κ, derivCenteredKernel Q k m ((l : ℝ) / m) (sample r)) *
        ((m - k).choose l : ℝ) * (x : ℝ) ^ (l : ℕ) * (1 - (x : ℝ)) ^ (m - k - l) =
      (Fintype.card κ : ℝ)⁻¹ * ∑ r : κ,
        bernstein (m - k) l x * derivCenteredKernel Q k m ((l : ℝ) / m) (sample r) := fun l ↦ by
    rw [bernstein_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl fun l _ ↦ hbern l, ← Finset.mul_sum, Finset.sum_comm]
  ring

private lemma derivVarianceOperator_cdf_nonneg (Q : Measure ℝ) {m k : ℕ} (hk : 1 ≤ k) (hm : k < m)
    (hF1 : ContDiffOn ℝ (1 : ℕ) (cdf Q) unitInterval) (x : unitInterval) :
    0 ≤ derivVarianceOperator m k hk hm (iteratedDerivUnitInterval 1 (cdf Q) hF1) x := by
  have hnn : 0 ≤ iteratedDerivUnitInterval 1 (cdf Q) hF1 :=
    ContinuousMap.le_def.mpr fun t ↦ by
      rw [ContinuousMap.zero_apply, iteratedDerivUnitInterval_apply, iteratedDerivWithin_one]
      exact ((cdf Q).mono.monotoneOn unitInterval).derivWithin_nonneg
  exact (derivVarianceOperator m k hk hm).map_nonneg hnn x

/-- **Theorem 6.1** (`\label{thder}`, equation `\label{thdere}`): for $1 \le k < m$,
$F = \mathrm{cdf}\, Q \in C^k([0, 1])$ with $\rho = F^{(1)}$, i.i.d. observations
$X_r \sim Q$ ($r \in \kappa$), $x \in [0, 1]$, and $\delta > 0$,
$P\bigl(|B_m^{(k)}(Y_n; x) - F^{(k)}(x)| \ge \delta L_{m, k}(\rho; x) +
|\frac{(m)_k}{m^k} B_{m, k}(F^{(k)}; x) - F^{(k)}(x)|\bigr) \le
2 \exp\bigl(-\frac{n}{(m)_k d_k r_k(m)} L_{m, k}(\rho; x) \tau(r_k(m) \delta)\bigr)$. -/
theorem measureReal_empiricalBernsteinDeriv_sub_ge_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {m k : ℕ} (hk : 1 ≤ k) (hm : k < m)
    (hFk : ContDiffOn ℝ k (cdf Q) unitInterval)
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q) (x : unitInterval) {δ : ℝ} (hδ : 0 < δ) :
    let hF1 : ContDiffOn ℝ (1 : ℕ) (cdf Q) unitInterval := hFk.of_le (by exact_mod_cast hk)
    let ρ : C(unitInterval, ℝ) := iteratedDerivUnitInterval 1 (cdf Q) hF1
    let Fk : C(unitInterval, ℝ) := iteratedDerivUnitInterval k (cdf Q) hFk
    P.real {ω | δ * derivVarianceOperator m k hk hm ρ x +
        |((m.descFactorial k : ℝ) / (m : ℝ) ^ k) *
            unitInterval.bernsteinKantorovichMap m k hm Fk x - Fk x| ≤
      |empiricalBernsteinDeriv m k (fun r ↦ X r ω) x - Fk x|} ≤
      2 * Real.exp (-(Fintype.card κ : ℝ) /
        ((m.descFactorial k : ℝ) * (centralBinomMax k : ℝ) * derivRateRatio k m) *
          derivVarianceOperator m k hk hm ρ x * bennettRate (derivRateRatio k m * δ)) := by
  intro hF1 ρ Fk
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hd_pos : (0 : ℝ) < centralBinomMax k := Nat.cast_pos.mpr (centralBinomMax_pos k)
  have hdesc_pos : (0 : ℝ) < m.descFactorial k :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm.le)
  have hch_pos : (0 : ℝ) < (2 * (k - 1)).choose (k - 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hr_pos : 0 < derivRateRatio k m := derivRateRatio_pos hm0 hm.le
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  set c : ℝ := 1 / ((m.descFactorial k : ℝ) * (centralBinomMax k : ℝ) * derivRateRatio k m) *
    derivVarianceOperator m k hk hm ρ x
  have hc_eq : ((centralBinomMax k : ℝ))⁻¹ ^ 2 *
      ∑ l : Fin (m - k + 1), bernstein (m - k) l x *
        ∫ y, derivStepKernel k m ((l : ℝ) / m) y ^ 2 ∂Q = c := by
    have hl_term : ∀ l : Fin (m - k + 1),
        ∫ y, derivStepKernel k m ((l : ℝ) / m) y ^ 2 ∂Q =
          (((2 * (k - 1)).choose (k - 1) : ℝ) / m) *
            ∫ t, ρ (Set.projIcc 0 1 zero_le_one (((l : ℝ) + t) / m))
              ∂(squaredBinomUniformMeasure k) := fun l ↦ by
      have hl_le : (l : ℕ) ≤ m - k := Nat.lt_succ_iff.mp l.isLt
      have hx0 : 0 ≤ (l : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm_pos.le
      have hxk : (l : ℝ) / m ≤ 1 - (k : ℝ) / m := by
        have hl_r : (l : ℝ) + k ≤ m := by exact_mod_cast (by omega : (l : ℕ) + k ≤ m)
        rwa [le_sub_iff_add_le, ← add_div, div_le_one hm_pos]
      rw [integral_sq_derivStepKernel_eq Q hm hx0 hxk hF1]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp [ρ]; congr 2; ring
    simp_rw [hl_term, ← mul_assoc, mul_comm (bernstein (m - k) _ x)
      (((2 * (k - 1)).choose (k - 1) : ℝ) / m), mul_assoc, ← Finset.mul_sum,
      ← derivVarianceOperator_apply m k hk hm ρ x]
    dsimp [c]; rw [derivRateRatio_def]; field_simp
  have hsub_event :
      {ω | δ * derivVarianceOperator m k hk hm ρ x +
          |((m.descFactorial k : ℝ) / (m : ℝ) ^ k) *
              unitInterval.bernsteinKantorovichMap m k hm Fk x - Fk x| ≤
        |empiricalBernsteinDeriv m k (fun r ↦ X r ω) x - Fk x|} ⊆
      {ω | (Fintype.card κ : ℝ) * c * (centralBinomMax k : ℝ) * (derivRateRatio k m * δ) ≤
        |∑ r : κ, ∑ l : Fin (m - k + 1), bernstein (m - k) l x *
          (derivStepKernel k m ((l : ℝ) / m) (X r ω) -
            ∫ y, derivStepKernel k m ((l : ℝ) / m) y ∂Q)|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hdec := empiricalBernsteinDeriv_sub_iteratedDeriv_eq Q hm hFk (fun r ↦ X r ω) x
    change empiricalBernsteinDeriv m k (fun r ↦ X r ω) x - Fk x =
      unitInterval.bernsteinDerivMap m k
        (fun t ↦ empiricalCdfOfFintype (fun r ↦ X r ω) t - cdf Q t) x +
      (((m.descFactorial k : ℝ) / (m : ℝ) ^ k) *
        unitInterval.bernsteinKantorovichMap m k hm Fk x - Fk x) at hdec
    have htri := abs_add_le
      (unitInterval.bernsteinDerivMap m k
        (fun t ↦ empiricalCdfOfFintype (fun r ↦ X r ω) t - cdf Q t) x)
      (((m.descFactorial k : ℝ) / (m : ℝ) ^ k) *
        unitInterval.bernsteinKantorovichMap m k hm Fk x - Fk x)
    rw [← hdec] at htri
    have hstoch : δ * derivVarianceOperator m k hk hm ρ x ≤
        |unitInterval.bernsteinDerivMap m k
          (fun t ↦ empiricalCdfOfFintype (fun r ↦ X r ω) t - cdf Q t) x| := by linarith
    rw [bernsteinDerivMap_empiricalCdf_sub_cdf_eq Q hk (fun r ↦ X r ω) x, abs_mul,
      abs_of_pos (div_pos hdesc_pos hn_pos)] at hstoch
    simp_rw [integral_derivStepKernel Q hk m, ← derivCenteredKernel_def]
    have hthresh : (Fintype.card κ : ℝ) * c * (centralBinomMax k : ℝ) *
        (derivRateRatio k m * δ) =
        ((Fintype.card κ : ℝ) / (m.descFactorial k : ℝ)) *
          (δ * derivVarianceOperator m k hk hm ρ x) := by dsimp [c]; field_simp
    rw [hthresh, div_mul_eq_mul_div, div_le_iff₀ hdesc_pos]
    exact (mul_le_mul_of_nonneg_left hstoch hn_pos.le).trans_eq (by field_simp)
  have hconc := measureReal_abs_sum_weighted_centered_ge_le h_indep h_meas h_law
    (w := fun l : Fin (m - k + 1) ↦ bernstein (m - k) l x)
    (fun _ ↦ bernstein_nonneg) (bernstein.probability (m - k) x)
    (g := fun l : Fin (m - k + 1) ↦ derivStepKernel k m ((l : ℝ) / m))
    (fun l ↦ measurable_derivStepKernel k m ((l : ℝ) / m))
    hd_pos (fun l y ↦ abs_derivStepKernel_le k m ((l : ℝ) / m) y)
    hc_eq.le (mul_pos hr_pos hδ)
  refine (measureReal_mono hsub_event).trans (hconc.trans_eq ?_)
  congr 2; dsimp [c]; ring

end Theorem61

/-! ### Section 6, Theorem 6.2: Explicit Confidence Intervals for $F^{(k)}$ -/

private lemma le_descFactorial_of_pos {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    m ≤ m.descFactorial k := by
  induction k with
  | zero => omega
  | succ k' ih =>
    rcases eq_or_ne k' 0 with rfl | hk'
    · simp
    · rw [Nat.descFactorial_succ]
      exact (ih (Nat.pos_of_ne_zero hk') (by omega)).trans
        (Nat.le_mul_of_pos_left _ (by omega : 0 < m - k'))

/-- For $1 \le k < m$, the derivative confidence-interval scale satisfies $1 \le s_k(m)$. -/
theorem one_le_derivIntervalScale {k m : ℕ} (hk : 1 ≤ k) (hm : k < m) :
    1 ≤ derivIntervalScale k m := by
  rw [derivIntervalScale_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1 : 1 ≤ (m.descFactorial k : ℝ) / Real.sqrt m := by
    rw [one_le_div (Real.sqrt_pos.mpr hm_pos)]
    calc
      Real.sqrt m ≤ Real.sqrt m * Real.sqrt m :=
        le_mul_of_one_le_right (Real.sqrt_nonneg _)
          (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ m)))
      _ = m := Real.mul_self_sqrt hm_pos.le
      _ ≤ m.descFactorial k := by exact_mod_cast le_descFactorial_of_pos hk hm.le
  have h2 : 1 ≤ Real.sqrt ((2 * (k - 1)).choose (k - 1) : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ 2 * (k - 1)))
  nlinarith

/-- Unconditional existence of an integer degree $m > k$ satisfying both approximation conditions
`\label{thcon1}` and `\label{thcon2}` of Theorem 6.2 whenever $\rho(x) > 0$,
$\alpha \in (0, 2 e^{1 / 3})$, and $n \ge 1$. -/
theorem exists_derivIntervalDegree {k : ℕ} (hk : 1 ≤ k) (ρ Fk : C(unitInterval, ℝ))
    (x : unitInterval) (hρ : 0 < ρ x) {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, ∃ hm : k < m,
      |derivVarianceOperator m k hk hm ρ x - ρ x| ≤ ρ x / intervalQuantile α ^ 2 ∧
      |((m.descFactorial k : ℝ) / (m : ℝ) ^ k) *
          unitInterval.bernsteinKantorovichMap m k hm Fk x - Fk x| ≤
        intervalQuantile α * Real.sqrt (ρ x / n) * derivIntervalScale k m := by
  have hl_pos : 0 < intervalQuantile α := intervalQuantile_pos hα0 hα
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hε1 : 0 < ρ x / intervalQuantile α ^ 2 := div_pos hρ (sq_pos_of_pos hl_pos)
  have hε2 : 0 < intervalQuantile α * Real.sqrt (ρ x / n) :=
    mul_pos hl_pos (Real.sqrt_pos.mpr (div_pos hρ hn_pos))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (tendsto_norm_derivVarianceOperator_sub_zero hk ρ))
    (ρ x / intervalQuantile α ^ 2) hε1
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp
    (tendsto_norm_descFactorial_div_pow_smul_bernsteinKantorovichMap_sub_zero k Fk))
    (intervalQuantile α * Real.sqrt (ρ x / n)) hε2
  let j := max N₁ N₂
  refine ⟨j + k + 1, by omega, ?_, ?_⟩
  · have hb := hN₁ j (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_norm] at hb
    exact ((derivVarianceOperator (j + k + 1) k hk (by omega) ρ - ρ).norm_coe_le_norm x).trans
      hb.le
  · have hb := hN₂ j (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_norm] at hb
    have hpt : |(((j + k + 1).descFactorial k : ℝ) / ((j + k + 1 : ℕ) : ℝ) ^ k) *
        unitInterval.bernsteinKantorovichMap (j + k + 1) k (by omega) Fk x - Fk x| ≤
        ‖(((j + k + 1).descFactorial k : ℝ) / ((j + k + 1 : ℕ) : ℝ) ^ k) •
          unitInterval.bernsteinKantorovichMap (j + k + 1) k (by omega) Fk - Fk‖ := by
      simpa [Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul] using
        ((((j + k + 1).descFactorial k : ℝ) / ((j + k + 1 : ℕ) : ℝ) ^ k) •
          unitInterval.bernsteinKantorovichMap (j + k + 1) k (by omega) Fk - Fk).norm_coe_le_norm x
    exact hpt.trans (hb.le.trans
      (le_mul_of_one_le_right hε2.le (one_le_derivIntervalScale hk (by omega))))

/-- Minimal integer degree $m > k$ satisfying conditions `\label{thcon1}` and `\label{thcon2}` of
Theorem 6.2. -/
noncomputable def derivIntervalMinDegree (k : ℕ) (hk : 1 ≤ k) (ρ Fk : C(unitInterval, ℝ))
    (x : unitInterval) (hρ : 0 < ρ x) (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_derivIntervalDegree hk ρ Fk x hρ hα0 hα hn)

/-- Explicit unfolding of `derivIntervalMinDegree`. -/
lemma derivIntervalMinDegree_def (k : ℕ) (hk : 1 ≤ k) (ρ Fk : C(unitInterval, ℝ))
    (x : unitInterval) (hρ : 0 < ρ x) (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) :
    derivIntervalMinDegree k hk ρ Fk x hρ α hα0 hα n hn =
      @Nat.find _ (Classical.decPred _) (exists_derivIntervalDegree hk ρ Fk x hρ hα0 hα hn) :=
  by rfl

/-- Strict lower bound $k < \mathrm{derivIntervalMinDegree}$. -/
theorem derivIntervalMinDegree_gt (k : ℕ) (hk : 1 ≤ k) (ρ Fk : C(unitInterval, ℝ))
    (x : unitInterval) (hρ : 0 < ρ x) (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) :
    k < derivIntervalMinDegree k hk ρ Fk x hρ α hα0 hα n hn := by
  rw [derivIntervalMinDegree_def]
  exact (@Nat.find_spec _ (Classical.decPred _)
    (exists_derivIntervalDegree hk ρ Fk x hρ hα0 hα hn)).1

/-- Defining approximation bounds `\label{thcon1}` and `\label{thcon2}` at
`m = derivIntervalMinDegree`. -/
theorem derivIntervalMinDegree_spec (k : ℕ) (hk : 1 ≤ k) (ρ Fk : C(unitInterval, ℝ))
    (x : unitInterval) (hρ : 0 < ρ x) (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) :
    let m := derivIntervalMinDegree k hk ρ Fk x hρ α hα0 hα n hn
    let hm := derivIntervalMinDegree_gt k hk ρ Fk x hρ α hα0 hα n hn
    |derivVarianceOperator m k hk hm ρ x - ρ x| ≤ ρ x / intervalQuantile α ^ 2 ∧
    |((m.descFactorial k : ℝ) / (m : ℝ) ^ k) *
        unitInterval.bernsteinKantorovichMap m k hm Fk x - Fk x| ≤
      intervalQuantile α * Real.sqrt (ρ x / n) * derivIntervalScale k m := by
  dsimp only [derivIntervalMinDegree]
  exact (@Nat.find_spec _ (Classical.decPred _)
    (exists_derivIntervalDegree hk ρ Fk x hρ hα0 hα hn)).2

/-- Minimality of `derivIntervalMinDegree` among all degrees $m > k$ satisfying `\label{thcon1}`
and `\label{thcon2}`. -/
theorem derivIntervalMinDegree_le {k m : ℕ} (hk : 1 ≤ k) (hm : k < m) (ρ Fk : C(unitInterval, ℝ))
    (x : unitInterval) (hρ : 0 < ρ x) {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    {n : ℕ} (hn : 1 ≤ n)
    (h1 : |derivVarianceOperator m k hk hm ρ x - ρ x| ≤ ρ x / intervalQuantile α ^ 2)
    (h2 : |((m.descFactorial k : ℝ) / (m : ℝ) ^ k) *
        unitInterval.bernsteinKantorovichMap m k hm Fk x - Fk x| ≤
      intervalQuantile α * Real.sqrt (ρ x / n) * derivIntervalScale k m) :
    derivIntervalMinDegree k hk ρ Fk x hρ α hα0 hα n hn ≤ m := by
  rw [derivIntervalMinDegree_def]
  exact @Nat.find_min' _ (Classical.decPred _)
    (exists_derivIntervalDegree hk ρ Fk x hρ hα0 hα hn) m ⟨hm, h1, h2⟩

section ConfidenceIntervals

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure ℝ} [IsProbabilityMeasure Q] [Fintype κ] [Nonempty κ]

/-- **Theorem 6.2** (`\label{thcodf}`, equation `\label{thbou2}`) for any degree $m > k$ satisfying
sample-size ratio `\label{thebou1}` and approximation bounds `\label{thcon1}`–`\label{thcon2}`:
$P\bigl(|B_m^{(k)}(Y_n; x) - F^{(k)}(x)| \ge (2 l_\alpha + 1 / l_\alpha) \sqrt{\rho(x) / n}\,
s_k(m)\bigr) \le \alpha$. -/
theorem measureReal_empiricalBernsteinDeriv_confidence_interval_of_degree
    {m k : ℕ} (hk : 1 ≤ k) (hm : k < m) (hFk : ContDiffOn ℝ k (cdf Q) unitInterval)
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q) (x : unitInterval)
    (hρ : 0 < iteratedDerivUnitInterval 1 (cdf Q)
      (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)) x)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (h_sample : (m : ℝ) / (Fintype.card κ : ℝ) ≤
      iteratedDerivUnitInterval 1 (cdf Q)
        (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)) x /
          (intervalQuantile α ^ 2 * (centralBinomMax k : ℝ) ^ 2) *
            ((2 * (k - 1)).choose (k - 1) : ℝ))
    (h_var : |derivVarianceOperator m k hk hm
        (iteratedDerivUnitInterval 1 (cdf Q)
          (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k))) x -
      iteratedDerivUnitInterval 1 (cdf Q)
        (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)) x| ≤
      iteratedDerivUnitInterval 1 (cdf Q)
        (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)) x /
          intervalQuantile α ^ 2)
    (h_bias : |((m.descFactorial k : ℝ) / (m : ℝ) ^ k) *
        unitInterval.bernsteinKantorovichMap m k hm (iteratedDerivUnitInterval k (cdf Q) hFk) x -
      iteratedDerivUnitInterval k (cdf Q) hFk x| ≤
      intervalQuantile α *
        Real.sqrt (iteratedDerivUnitInterval 1 (cdf Q)
          (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)) x /
            (Fintype.card κ : ℝ)) * derivIntervalScale k m) :
    P.real {ω | (2 * intervalQuantile α + 1 / intervalQuantile α) *
        Real.sqrt (iteratedDerivUnitInterval 1 (cdf Q)
          (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)) x /
            (Fintype.card κ : ℝ)) * derivIntervalScale k m ≤
      |empiricalBernsteinDeriv m k (fun r ↦ X r ω) x -
        iteratedDerivUnitInterval k (cdf Q) hFk x|} ≤ α := by
  let hF1 : ContDiffOn ℝ (1 : ℕ) (cdf Q) unitInterval := hFk.of_le (by exact_mod_cast hk)
  set ρ : C(unitInterval, ℝ) := iteratedDerivUnitInterval 1 (cdf Q) hF1
  set Fk : C(unitInterval, ℝ) := iteratedDerivUnitInterval k (cdf Q) hFk
  set n : ℝ := (Fintype.card κ : ℝ)
  set lα : ℝ := intervalQuantile α
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hl_pos : 0 < lα := intervalQuantile_pos hα0 hα
  have hd_pos : (0 : ℝ) < centralBinomMax k := Nat.cast_pos.mpr (centralBinomMax_pos k)
  have hdesc_pos : (0 : ℝ) < m.descFactorial k :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm.le)
  have hch_pos : (0 : ℝ) < (2 * (k - 1)).choose (k - 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hs_pos : 0 < derivIntervalScale k m := derivIntervalScale_pos hm0 hm.le
  have hr_pos : 0 < derivRateRatio k m := derivRateRatio_pos hm0 hm.le
  set δ : ℝ := lα / Real.sqrt (n * ρ x) * derivIntervalScale k m
  have hδ_pos : 0 < δ := by positivity
  have hδ_rho : δ * ρ x = lα * Real.sqrt (ρ x / n) * derivIntervalScale k m := by
    dsimp [δ]; rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hρ.le]
    have hsr : Real.sqrt (ρ x) * Real.sqrt (ρ x) = ρ x := Real.mul_self_sqrt hρ.le
    have hsr_ne : Real.sqrt (ρ x) ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
    have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp; nlinarith [hsr]
  have hwidth : δ * derivVarianceOperator m k hk hm ρ x +
      |((m.descFactorial k : ℝ) / (m : ℝ) ^ k) *
          unitInterval.bernsteinKantorovichMap m k hm Fk x - Fk x| ≤
      (2 * lα + 1 / lα) * Real.sqrt (ρ x / n) * derivIntervalScale k m := by
    have hL_upper : derivVarianceOperator m k hk hm ρ x ≤ ρ x + ρ x / lα ^ 2 := by
      linarith [le_abs_self (derivVarianceOperator m k hk hm ρ x - ρ x), h_var]
    have hmul : δ * derivVarianceOperator m k hk hm ρ x ≤ δ * ρ x + δ * (ρ x / lα ^ 2) := by
      nlinarith
    have hδ_div : δ * (ρ x / lα ^ 2) = (1 / lα) * Real.sqrt (ρ x / n) * derivIntervalScale k m := by
      rw [show δ * (ρ x / lα ^ 2) = (δ * ρ x) / lα ^ 2 by ring, hδ_rho]; field_simp
    linarith [h_bias]
  have hrδ_sq : (derivRateRatio k m * δ) ^ 2 =
      lα ^ 2 * (centralBinomMax k : ℝ) ^ 2 * (m : ℝ) /
        (n * ρ x * ((2 * (k - 1)).choose (k - 1) : ℝ)) := by
    dsimp [δ]; rw [derivRateRatio_def, derivIntervalScale_def]
    field_simp
    rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hch_pos.le, Real.sq_sqrt (by positivity : 0 ≤ n * ρ x)]
    ring
  have hrδ_le_one : derivRateRatio k m * δ ≤ 1 := by
    have hsq_le : (derivRateRatio k m * δ) ^ 2 ≤ 1 := by
      rw [hrδ_sq, div_le_one (by positivity)]
      rw [div_le_iff₀ hn_pos] at h_sample
      have hpos : 0 < lα ^ 2 * (centralBinomMax k : ℝ) ^ 2 := by positivity
      have h_sample' : (m : ℝ) * (lα ^ 2 * (centralBinomMax k : ℝ) ^ 2) ≤
          ρ x * ((2 * (k - 1)).choose (k - 1) : ℝ) * n :=
        (mul_le_mul_of_nonneg_right h_sample hpos.le).trans_eq (by field_simp)
      linarith
    nlinarith [mul_pos hr_pos hδ_pos]
  have htau : (derivRateRatio k m * δ) ^ 2 / 3 ≤ bennettRate (derivRateRatio k m * δ) :=
    sq_div_three_le_bennettRate_aux (by positivity) hrδ_le_one
  have hL_nn : 0 ≤ derivVarianceOperator m k hk hm ρ x :=
    derivVarianceOperator_cdf_nonneg Q hk hm hF1 x
  have hexp_le :
      -n / ((m.descFactorial k : ℝ) * (centralBinomMax k : ℝ) * derivRateRatio k m) *
        derivVarianceOperator m k hk hm ρ x * bennettRate (derivRateRatio k m * δ) ≤
      1 / 3 - lα ^ 2 / 3 := by
    set K : ℝ := n / ((m.descFactorial k : ℝ) * (centralBinomMax k : ℝ) * derivRateRatio k m) *
      derivVarianceOperator m k hk hm ρ x
    have hK_nn : 0 ≤ K := by positivity
    have h1 : -(K * ((derivRateRatio k m * δ) ^ 2 / 3)) ≥
        -n / ((m.descFactorial k : ℝ) * (centralBinomMax k : ℝ) * derivRateRatio k m) *
          derivVarianceOperator m k hk hm ρ x * bennettRate (derivRateRatio k m * δ) := by
      have hm1 := mul_le_mul_of_nonneg_left htau hK_nn
      have hneg : -n / ((m.descFactorial k : ℝ) * (centralBinomMax k : ℝ) * derivRateRatio k m) *
          derivVarianceOperator m k hk hm ρ x * bennettRate (derivRateRatio k m * δ) =
          -(K * bennettRate (derivRateRatio k m * δ)) := by dsimp [K]; ring
      linarith
    have halg : K * ((derivRateRatio k m * δ) ^ 2 / 3) =
        (lα ^ 2 / (3 * ρ x)) * derivVarianceOperator m k hk hm ρ x := by
      dsimp [K]; rw [hrδ_sq, derivRateRatio_def]; field_simp
    have hL_lower : ρ x - ρ x / lα ^ 2 ≤ derivVarianceOperator m k hk hm ρ x := by
      linarith [neg_le_abs (derivVarianceOperator m k hk hm ρ x - ρ x), h_var]
    have h2 : (lα ^ 2 / (3 * ρ x)) * (ρ x - ρ x / lα ^ 2) ≤
        (lα ^ 2 / (3 * ρ x)) * derivVarianceOperator m k hk hm ρ x :=
      mul_le_mul_of_nonneg_left hL_lower (by positivity)
    have h3 : (lα ^ 2 / (3 * ρ x)) * (ρ x - ρ x / lα ^ 2) = lα ^ 2 / 3 - 1 / 3 := by field_simp
    rw [halg] at h1; linarith
  refine (measureReal_mono (fun _ hω ↦ hwidth.trans hω)).trans
    ((measureReal_empiricalBernsteinDeriv_sub_ge_le hk hm hFk h_indep h_meas h_law x hδ_pos).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)).trans_eq
        (two_mul_exp_intervalQuantile_eq hα0 hα.le)))

/-- **Theorem 6.2** at the minimal admissible degree
`m = derivIntervalMinDegree`. -/
theorem measureReal_empiricalBernsteinDeriv_confidence_interval
    {k : ℕ} (hk : 1 ≤ k) (hFk : ContDiffOn ℝ k (cdf Q) unitInterval)
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q) (x : unitInterval)
    (hρ : 0 < iteratedDerivUnitInterval 1 (cdf Q)
      (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)) x)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (h_sample :
      (derivIntervalMinDegree k hk
        (iteratedDerivUnitInterval 1 (cdf Q)
          (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)))
        (iteratedDerivUnitInterval k (cdf Q) hFk) x hρ α hα0 hα
        (Fintype.card κ) Fintype.card_pos : ℝ) / (Fintype.card κ : ℝ) ≤
      iteratedDerivUnitInterval 1 (cdf Q)
        (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)) x /
          (intervalQuantile α ^ 2 * (centralBinomMax k : ℝ) ^ 2) *
            ((2 * (k - 1)).choose (k - 1) : ℝ)) :
    let m := derivIntervalMinDegree k hk
      (iteratedDerivUnitInterval 1 (cdf Q)
        (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)))
      (iteratedDerivUnitInterval k (cdf Q) hFk) x hρ α hα0 hα
      (Fintype.card κ) Fintype.card_pos
    P.real {ω | (2 * intervalQuantile α + 1 / intervalQuantile α) *
        Real.sqrt (iteratedDerivUnitInterval 1 (cdf Q)
          (hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)) x /
            (Fintype.card κ : ℝ)) * derivIntervalScale k m ≤
      |empiricalBernsteinDeriv m k (fun r ↦ X r ω) x -
        iteratedDerivUnitInterval k (cdf Q) hFk x|} ≤ α := by
  intro m
  let hF1 : ContDiffOn ℝ (1 : ℕ) (cdf Q) unitInterval :=
    hFk.of_le (by exact_mod_cast hk : ((1 : ℕ) : WithTop ℕ∞) ≤ k)
  have hm := derivIntervalMinDegree_gt k hk (iteratedDerivUnitInterval 1 (cdf Q) hF1)
    (iteratedDerivUnitInterval k (cdf Q) hFk) x hρ α hα0 hα (Fintype.card κ) Fintype.card_pos
  obtain ⟨h_var, h_bias⟩ := derivIntervalMinDegree_spec k hk
    (iteratedDerivUnitInterval 1 (cdf Q) hF1) (iteratedDerivUnitInterval k (cdf Q) hFk)
    x hρ α hα0 hα (Fintype.card κ) Fintype.card_pos
  exact measureReal_empiricalBernsteinDeriv_confidence_interval_of_degree hk hm hFk
    h_indep h_meas h_law x hρ hα0 hα h_sample h_var h_bias

/-! ### Corollary 6.3: Density Confidence Intervals & Rate Conditions -/

private lemma descFactorial_one_div_pow_one {m : ℕ} (hm : 1 < m) :
    (m.descFactorial 1 : ℝ) / (m : ℝ) ^ 1 = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hm_ne]

/-- **Corollary 6.3** (`\label{cocodf}`, equations `\label{c1bou2}` and `\label{c1con2}`) for any
degree $m > 1$ satisfying $m / n \le \rho(x) / l_\alpha^2$ and
$|B_{m, 1}(\rho; x) - \rho(x)| \le \min(\rho(x) / l_\alpha^2, l_\alpha \sqrt{m \rho(x) / n})$:
$P\bigl(|B_m^{(1)}(Y_n; x) - \rho(x)| \ge (2 l_\alpha + 1 / l_\alpha) \sqrt{m \rho(x) / n}\bigr)
\le \alpha$. -/
theorem measureReal_empiricalBernsteinDeriv_one_confidence_interval_of_degree
    {m : ℕ} (hm : 1 < m) (hF1 : ContDiffOn ℝ (1 : ℕ) (cdf Q) unitInterval)
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q)
    (x : unitInterval) (hρ : 0 < iteratedDerivUnitInterval 1 (cdf Q) hF1 x)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (h_sample : (m : ℝ) / (Fintype.card κ : ℝ) ≤
      iteratedDerivUnitInterval 1 (cdf Q) hF1 x / intervalQuantile α ^ 2)
    (h_approx : |unitInterval.bernsteinKantorovichMap m 1 hm
        (iteratedDerivUnitInterval 1 (cdf Q) hF1) x -
      iteratedDerivUnitInterval 1 (cdf Q) hF1 x| ≤
      min (iteratedDerivUnitInterval 1 (cdf Q) hF1 x / intervalQuantile α ^ 2)
        (intervalQuantile α *
          Real.sqrt ((m : ℝ) * iteratedDerivUnitInterval 1 (cdf Q) hF1 x /
            (Fintype.card κ : ℝ)))) :
    P.real {ω | (2 * intervalQuantile α + 1 / intervalQuantile α) *
        Real.sqrt ((m : ℝ) * iteratedDerivUnitInterval 1 (cdf Q) hF1 x /
          (Fintype.card κ : ℝ)) ≤
      |empiricalBernsteinDeriv m 1 (fun r ↦ X r ω) x -
        iteratedDerivUnitInterval 1 (cdf Q) hF1 x|} ≤ α := by
  have hsqrt_eq : Real.sqrt ((m : ℝ) * iteratedDerivUnitInterval 1 (cdf Q) hF1 x /
      (Fintype.card κ : ℝ)) =
      Real.sqrt (iteratedDerivUnitInterval 1 (cdf Q) hF1 x / (Fintype.card κ : ℝ)) *
        derivIntervalScale 1 m := by
    rw [derivIntervalScale_one, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg m), mul_comm]
  have h_sample' : (m : ℝ) / (Fintype.card κ : ℝ) ≤
      iteratedDerivUnitInterval 1 (cdf Q) (hF1.of_le le_rfl) x /
        (intervalQuantile α ^ 2 * (centralBinomMax 1 : ℝ) ^ 2) *
          ((2 * (1 - 1)).choose (1 - 1) : ℝ) := by
    simpa [centralBinomMax_one] using h_sample
  have h_var : |derivVarianceOperator m 1 le_rfl hm
      (iteratedDerivUnitInterval 1 (cdf Q) (hF1.of_le le_rfl)) x -
      iteratedDerivUnitInterval 1 (cdf Q) (hF1.of_le le_rfl) x| ≤
      iteratedDerivUnitInterval 1 (cdf Q) (hF1.of_le le_rfl) x / intervalQuantile α ^ 2 := by
    rw [derivVarianceOperator_one]; exact (le_min_iff.mp h_approx).1
  have h_bias : |((m.descFactorial 1 : ℝ) / (m : ℝ) ^ 1) *
      unitInterval.bernsteinKantorovichMap m 1 hm
        (iteratedDerivUnitInterval 1 (cdf Q) hF1) x -
      iteratedDerivUnitInterval 1 (cdf Q) hF1 x| ≤
      intervalQuantile α *
        Real.sqrt (iteratedDerivUnitInterval 1 (cdf Q) (hF1.of_le le_rfl) x /
          (Fintype.card κ : ℝ)) * derivIntervalScale 1 m := by
    rw [descFactorial_one_div_pow_one hm, one_mul, mul_assoc]
    exact (le_min_iff.mp h_approx).2.trans_eq (by rw [hsqrt_eq])
  have hthm := measureReal_empiricalBernsteinDeriv_confidence_interval_of_degree le_rfl hm hF1
    h_indep h_meas h_law x hρ hα0 hα h_sample' h_var h_bias
  refine (measureReal_mono (fun ω hω ↦ ?_)).trans hthm
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rwa [mul_assoc, ← hsqrt_eq]

/-- **Corollary 6.3** specialized to the minimal admissible
degree `m = derivIntervalMinDegree 1`. -/
theorem measureReal_empiricalBernsteinDeriv_one_confidence_interval
    (hF1 : ContDiffOn ℝ (1 : ℕ) (cdf Q) unitInterval)
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q)
    (x : unitInterval) (hρ : 0 < iteratedDerivUnitInterval 1 (cdf Q) hF1 x)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (h_sample :
      (derivIntervalMinDegree 1 le_rfl (iteratedDerivUnitInterval 1 (cdf Q) hF1)
        (iteratedDerivUnitInterval 1 (cdf Q) hF1) x hρ α hα0 hα
        (Fintype.card κ) Fintype.card_pos : ℝ) / (Fintype.card κ : ℝ) ≤
      iteratedDerivUnitInterval 1 (cdf Q) hF1 x / intervalQuantile α ^ 2) :
    let m := derivIntervalMinDegree 1 le_rfl (iteratedDerivUnitInterval 1 (cdf Q) hF1)
      (iteratedDerivUnitInterval 1 (cdf Q) hF1) x hρ α hα0 hα
      (Fintype.card κ) Fintype.card_pos
    P.real {ω | (2 * intervalQuantile α + 1 / intervalQuantile α) *
        Real.sqrt ((m : ℝ) * iteratedDerivUnitInterval 1 (cdf Q) hF1 x /
          (Fintype.card κ : ℝ)) ≤
      |empiricalBernsteinDeriv m 1 (fun r ↦ X r ω) x -
        iteratedDerivUnitInterval 1 (cdf Q) hF1 x|} ≤ α := by
  intro m
  have hm := derivIntervalMinDegree_gt 1 le_rfl (iteratedDerivUnitInterval 1 (cdf Q) hF1)
    (iteratedDerivUnitInterval 1 (cdf Q) hF1) x hρ α hα0 hα (Fintype.card κ) Fintype.card_pos
  obtain ⟨h_var, h_bias⟩ := derivIntervalMinDegree_spec 1 le_rfl
    (iteratedDerivUnitInterval 1 (cdf Q) hF1) (iteratedDerivUnitInterval 1 (cdf Q) hF1)
    x hρ α hα0 hα (Fintype.card κ) Fintype.card_pos
  rw [derivVarianceOperator_one] at h_var
  rw [descFactorial_one_div_pow_one hm, one_mul, derivIntervalScale_one, mul_assoc,
    ← Real.sqrt_mul (by positivity : 0 ≤ iteratedDerivUnitInterval 1 (cdf Q) hF1 x /
      (Fintype.card κ : ℝ)),
    show iteratedDerivUnitInterval 1 (cdf Q) hF1 x / (Fintype.card κ : ℝ) * m =
      (m : ℝ) * iteratedDerivUnitInterval 1 (cdf Q) hF1 x / (Fintype.card κ : ℝ) by ring] at h_bias
  exact measureReal_empiricalBernsteinDeriv_one_confidence_interval_of_degree hm hF1
    h_indep h_meas h_law x hρ hα0 hα h_sample (le_min h_var h_bias)

end ConfidenceIntervals

/-- Post-Corollary-6.3 Hölder rate sufficient condition (`randlindArxiv.tex`, lines 542–546):
if $|B_{m, 1}(\rho; x) - \rho(x)| \le C / m^{\beta / 2}$ and
$C / m^{\beta / 2} \le \min(\rho(x) / l_\alpha^2, l_\alpha \sqrt{m \rho(x) / n})$, then $m$
satisfies `\label{c1con2}` and bounds `derivIntervalMinDegree 1` above. -/
theorem derivIntervalMinDegree_one_le_of_holder_bound {m n : ℕ} (hm : 1 < m) (hn : 1 ≤ n)
    (ρ : C(unitInterval, ℝ)) (x : unitInterval) (hρ : 0 < ρ x)
    {α C β : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (h_rate : |unitInterval.bernsteinKantorovichMap m 1 hm ρ x - ρ x| ≤
      C / (m : ℝ) ^ (β / 2))
    (h_suff : C / (m : ℝ) ^ (β / 2) ≤
      min (ρ x / intervalQuantile α ^ 2)
        (intervalQuantile α * Real.sqrt ((m : ℝ) * ρ x / n))) :
    derivIntervalMinDegree 1 le_rfl ρ ρ x hρ α hα0 hα n hn ≤ m := by
  have hmin := h_rate.trans h_suff
  have hsqrt_eq : Real.sqrt ((m : ℝ) * ρ x / n) =
      Real.sqrt (ρ x / n) * derivIntervalScale 1 m := by
    rw [derivIntervalScale_one, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg m), mul_comm]
  refine derivIntervalMinDegree_le le_rfl hm ρ ρ x hρ hα0 hα hn ?_ ?_
  · rw [derivVarianceOperator_one]; exact (le_min_iff.mp hmin).1
  · rw [descFactorial_one_div_pow_one hm, one_mul, mul_assoc, ← hsqrt_eq]
    exact (le_min_iff.mp hmin).2

/-- Post-Corollary-6.3 exponential localization bound for locally constant densities
(`randlindArxiv.tex`, lines 550–554): if $\rho = c$ on $(a, b) \subseteq [0, 1]$ and
$m a / (m - 1) < x < (m b - 1) / (m - 1)$, then
$|B_{m, 1}(\rho; x) - \rho(x)| \le \|\rho - c\| \bigl(\exp(-(m - 1) r(x, m a / (m - 1))) +
\exp(-(m - 1) r(x, (m b - 1) / (m - 1)))\bigr)$. -/
theorem abs_bernsteinKantorovichMap_one_sub_le_exp_bernoulliKL {m : ℕ} (hm : 1 < m)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (c : ℝ)
    (ρ : C(unitInterval, ℝ)) (hρ_const : ∀ t : unitInterval, (t : ℝ) ∈ Set.Ioo a b → ρ t = c)
    {x : unitInterval} (hxa : (m : ℝ) * a / (m - 1 : ℕ) < (x : ℝ))
    (hxb : (x : ℝ) < ((m : ℝ) * b - 1) / (m - 1 : ℕ)) :
    |unitInterval.bernsteinKantorovichMap m 1 hm ρ x - ρ x| ≤
      ‖ρ - ContinuousMap.const unitInterval c‖ *
        (Real.exp (-((m - 1 : ℕ) : ℝ) * unitInterval.bernoulliKL x ((m : ℝ) * a / (m - 1 : ℕ))) +
          Real.exp (-((m - 1 : ℕ) : ℝ) *
            unitInterval.bernoulliKL x (((m : ℝ) * b - 1) / (m - 1 : ℕ)))) := by
  rw [← derivVarianceOperator_one m hm]
  have hxb' : (x : ℝ) < ((m : ℝ) * b - ((1 : ℕ) : ℝ)) / (m - 1 : ℕ) := by simpa using hxb
  simpa using abs_derivVarianceOperator_sub_le_exp le_rfl hm ha hb c ρ hρ_const hxa hxb'

/-- Post-Corollary-6.3 locally-constant sufficient degree condition (`randlindArxiv.tex`,
lines 550–554): when $\rho = c$ on $(a, b)$ with $\rho(x) > 0$ and the exponential localization
bound at $m > 1$ lies below $\min(c / l_\alpha^2, l_\alpha \sqrt{m c / n})$,
`derivIntervalMinDegree 1` is bounded above by $m$. -/
theorem derivIntervalMinDegree_one_le_of_locally_constant {m n : ℕ} (hm : 1 < m) (hn : 1 ≤ n)
    {a b c : ℝ} (ha : 0 < a) (hb : b < 1)
    (ρ : C(unitInterval, ℝ)) (hρ_const : ∀ t : unitInterval, (t : ℝ) ∈ Set.Ioo a b → ρ t = c)
    {x : unitInterval} (hxa : (m : ℝ) * a / (m - 1 : ℕ) < (x : ℝ))
    (hxb : (x : ℝ) < ((m : ℝ) * b - 1) / (m - 1 : ℕ)) (hρ : 0 < ρ x)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (h_exp_le :
      ‖ρ - ContinuousMap.const unitInterval c‖ *
        (Real.exp (-((m - 1 : ℕ) : ℝ) * unitInterval.bernoulliKL x ((m : ℝ) * a / (m - 1 : ℕ))) +
          Real.exp (-((m - 1 : ℕ) : ℝ) *
            unitInterval.bernoulliKL x (((m : ℝ) * b - 1) / (m - 1 : ℕ)))) ≤
      min (c / intervalQuantile α ^ 2) (intervalQuantile α * Real.sqrt ((m : ℝ) * c / n))) :
    derivIntervalMinDegree 1 le_rfl ρ ρ x hρ α hα0 hα n hn ≤ m := by
  have hx_mem : (x : ℝ) ∈ Set.Ioo a b := by
    have hm1_pos : (0 : ℝ) < (m - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hm.le
    have ha_le : a ≤ (m : ℝ) * a / (m - 1 : ℕ) := by
      rw [le_div_iff₀ hm1_pos, hm_sub]; nlinarith
    have hb_ge : ((m : ℝ) * b - 1) / (m - 1 : ℕ) ≤ b := by
      rw [div_le_iff₀ hm1_pos, hm_sub]; nlinarith
    exact ⟨ha_le.trans_lt hxa, hxb.trans_le hb_ge⟩
  have hρx : ρ x = c := hρ_const x hx_mem
  have hloc := (abs_bernsteinKantorovichMap_one_sub_le_exp_bernoulliKL hm ha hb c ρ hρ_const
    hxa hxb).trans h_exp_le
  have hsqrt_eq : Real.sqrt ((m : ℝ) * ρ x / n) =
      Real.sqrt (ρ x / n) * derivIntervalScale 1 m := by
    rw [derivIntervalScale_one, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg m), mul_comm]
  refine derivIntervalMinDegree_le le_rfl hm ρ ρ x hρ hα0 hα hn ?_ ?_
  · rw [derivVarianceOperator_one]
    exact (le_min_iff.mp hloc).1.trans_eq (by rw [hρx])
  · rw [descFactorial_one_div_pow_one hm, one_mul, mul_assoc, ← hsqrt_eq]
    exact (le_min_iff.mp hloc).2.trans_eq (by rw [hρx])

end Papers.arxiv_2508_13931
