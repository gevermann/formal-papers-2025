module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Mackenzie, "Sparse Random Matrices
   for Dimensionality Reduction", arXiv:2512.23756, https://arxiv.org/abs/2512.23756. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.JohnsonLindenstrauss
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2512_23756.StandardJL
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2512_23756.Preliminaries
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Moments.SubGaussian

/-!
# Achlioptas Discrete and Sparse Johnson–Lindenstrauss Transforms

This module formalizes Section 2.2 (`sec:achlioptas`) of Pierre Mackenzie,
*Sparse Random Matrices for Dimensionality Reduction* (`arXiv:2512.23756`), covering
Achlioptas's two discrete entry distributions (`eq:binarycoins` and `eq:sparsebinarycoins`),
the even-moment Gaussian comparison (`eq:even_moment_comparison`), the exponential-square and
fourth-moment bounds (`lemma:binary_coins_moment_bounds`), and the Sparse JL theorem
(`thm:jl_binary_coins`).

## Main definitions

* `Papers.arxiv_2512_23756.binaryCoinsMeasure`: Rademacher `±1` distribution (`eq:binarycoins`,
  `main.tex:206-212`), recalling `TauCeti.Probability.rademacherMeasure`.
* `Papers.arxiv_2512_23756.sparseBinaryCoinsMeasure`: Achlioptas sparse distribution taking
  `±√3` with probability `1/6` each and `0` with probability `2/3` (`eq:sparsebinarycoins`,
  `main.tex:216-223`).
* `Papers.arxiv_2512_23756.IsAchlioptasLaw`: predicate selecting either `binaryCoinsMeasure`
  or `sparseBinaryCoinsMeasure`.

## Main results

* `Papers.arxiv_2512_23756.binary_coins_even_moment_le_gaussian`: even-moment Gaussian
  comparison (`eq:even_moment_comparison`, `main.tex:328-330`).
* `Papers.arxiv_2512_23756.binary_coins_exp_sq_le` and
  `Papers.arxiv_2512_23756.binary_coins_fourth_moment_le`: row moment bounds
  (`lemma:binary_coins_moment_bounds`, `main.tex:235-245`).
* `Papers.arxiv_2512_23756.sparse_jl_distributional_tail`: distributional tail bound
  `2 exp (-k ε² / 12)` (`main.tex:317`).
* `Papers.arxiv_2512_23756.sparse_jl_of_le` and `Papers.arxiv_2512_23756.sparse_jl`:
  Sparse JL theorem (`thm:jl_binary_coins`, `main.tex:229-231`).
* `Papers.arxiv_2512_23756.sparse_jl_signProjection_bridge`: direct bridge to
  `Cslib.Probability.one_sub_rpow_le_dens_forall_norm_signProjection_sq_mem_Icc` for the
  `±1` distribution.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Nat

namespace Papers.arxiv_2512_23756

/-! ### Achlioptas discrete and sparse entry distributions -/

/-- The **binary coins (`±1`) distribution** (`eq:binarycoins`, `main.tex:206-212`),
recalled directly from `TauCeti.Probability.rademacherMeasure`. -/
abbrev binaryCoinsMeasure : Measure ℝ :=
  TauCeti.Probability.rademacherMeasure

/-- The **sparse binary coins distribution** (`eq:sparsebinarycoins`, `main.tex:216-223`):
`+√3` with probability `1/6`, `0` with probability `2/3`, and `-√3` with probability `1/6`. -/
def sparseBinaryCoinsMeasure : Measure ℝ :=
  (1 / 6 : ℝ≥0) • Measure.dirac (Real.sqrt 3) +
  (2 / 3 : ℝ≥0) • Measure.dirac 0 +
  (1 / 6 : ℝ≥0) • Measure.dirac (-Real.sqrt 3)

/-- Predicate asserting that a real probability law is one of Achlioptas's two distributions
(`eq:binarycoins` or `eq:sparsebinarycoins`). -/
def IsAchlioptasLaw (μ : Measure ℝ) : Prop :=
  μ = binaryCoinsMeasure ∨ μ = sparseBinaryCoinsMeasure

/-- `binaryCoinsMeasure` satisfies `IsAchlioptasLaw`. -/
theorem isAchlioptasLaw_binaryCoinsMeasure : IsAchlioptasLaw binaryCoinsMeasure :=
  Or.inl rfl

/-- `sparseBinaryCoinsMeasure` satisfies `IsAchlioptasLaw`. -/
theorem isAchlioptasLaw_sparseBinaryCoinsMeasure : IsAchlioptasLaw sparseBinaryCoinsMeasure :=
  Or.inr rfl

/-- `sparseBinaryCoinsMeasure` is a probability measure. -/
theorem isProbabilityMeasure_sparseBinaryCoinsMeasure :
    IsProbabilityMeasure sparseBinaryCoinsMeasure := by
  refine ⟨?_⟩
  simp only [sparseBinaryCoinsMeasure, add_apply, smul_apply, Measure.dirac_apply,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, ENNReal.smul_def, smul_eq_mul, mul_one]
  have h : (1 / 6 : ℝ≥0) + 2 / 3 + 1 / 6 = 1 := by norm_num
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, h, ENNReal.coe_one]

/-- Every real function is integrable against `sparseBinaryCoinsMeasure`. -/
theorem integrable_sparseBinaryCoinsMeasure (f : ℝ → ℝ) :
    Integrable f sparseBinaryCoinsMeasure := by
  unfold sparseBinaryCoinsMeasure
  have h1 : Integrable f ((1 / 6 : ℝ≥0) • Measure.dirac (Real.sqrt 3)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable f ((2 / 3 : ℝ≥0) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have h3 : Integrable f ((1 / 6 : ℝ≥0) • Measure.dirac (-Real.sqrt 3)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  exact (h1.add_measure h2).add_measure h3

/-- Expectation formula under `sparseBinaryCoinsMeasure`. -/
theorem integral_sparseBinaryCoinsMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂sparseBinaryCoinsMeasure =
      (1 / 6 : ℝ) * f (Real.sqrt 3) + (2 / 3 : ℝ) * f 0 + (1 / 6 : ℝ) * f (-Real.sqrt 3) := by
  unfold sparseBinaryCoinsMeasure
  have h1 : Integrable f ((1 / 6 : ℝ≥0) • Measure.dirac (Real.sqrt 3)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable f ((2 / 3 : ℝ≥0) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have h3 : Integrable f ((1 / 6 : ℝ≥0) • Measure.dirac (-Real.sqrt 3)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, smul_eq_mul]
  push_cast
  ring

/-- `sparseBinaryCoinsMeasure` has mean `0` (`main.tex:227`). -/
theorem integral_id_sparseBinaryCoinsMeasure :
    ∫ x, x ∂sparseBinaryCoinsMeasure = 0 := by
  rw [integral_sparseBinaryCoinsMeasure]
  ring

/-- `sparseBinaryCoinsMeasure` has second moment (variance) `1` (`main.tex:227`). -/
theorem integral_sq_sparseBinaryCoinsMeasure :
    ∫ x, x ^ 2 ∂sparseBinaryCoinsMeasure = 1 := by
  rw [integral_sparseBinaryCoinsMeasure]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Odd moments of `sparseBinaryCoinsMeasure` vanish. -/
theorem integral_pow_odd_sparseBinaryCoinsMeasure (m : ℕ) :
    ∫ x, x ^ (2 * m + 1) ∂sparseBinaryCoinsMeasure = 0 := by
  rw [integral_sparseBinaryCoinsMeasure, zero_pow (Nat.succ_ne_zero _),
    Odd.neg_pow ⟨m, rfl⟩]
  ring

/-- Even moments of `sparseBinaryCoinsMeasure`: `E[X^(2m)] = 3^(m - 1)` for `m ≥ 1`. -/
theorem integral_pow_two_mul_sparseBinaryCoinsMeasure {m : ℕ} (hm : 1 ≤ m) :
    ∫ x, x ^ (2 * m) ∂sparseBinaryCoinsMeasure = (3 : ℝ) ^ (m - 1) := by
  rw [integral_sparseBinaryCoinsMeasure, zero_pow (by omega), Even.neg_pow ⟨m, by ring⟩]
  have hsq : Real.sqrt 3 ^ (2 * m) = (3 : ℝ) ^ m := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Combinatorial inequality `3^n * 2^(n+1) * (n+1)! ≤ (2*(n+1))!` for all `n : ℕ`. -/
private theorem three_pow_mul_two_pow_mul_factorial_le (n : ℕ) :
    3 ^ n * (2 ^ (n + 1) * (n + 1)!) ≤ (2 * (n + 1))! := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    have h1 : 3 ^ (k + 1) * (2 ^ (k + 2) * (k + 2)!) =
        3 * 2 * (k + 2) * (3 ^ k * (2 ^ (k + 1) * (k + 1)!)) := by
      rw [pow_succ, pow_succ, Nat.factorial_succ]
      ring
    have h2 : (2 * (k + 2))! = (2 * k + 4) * (2 * k + 3) * (2 * (k + 1))! := by
      have hsucc : 2 * (k + 2) = (2 * k + 3) + 1 := by omega
      have hsucc2 : 2 * k + 3 = (2 * (k + 1)) + 1 := by omega
      rw [hsucc, Nat.factorial_succ, hsucc2, Nat.factorial_succ]
      ring
    have h3 : 3 * 2 * (k + 2) ≤ (2 * k + 4) * (2 * k + 3) := by nlinarith
    rw [h1, h2]
    exact Nat.mul_le_mul h3 ih

/-- `sparseBinaryCoinsMeasure` is `1`-sub-Gaussian: `E[exp (t X)] ≤ exp (t² / 2)`. -/
theorem hasSubgaussianMGF_id_sparseBinaryCoinsMeasure :
    HasSubgaussianMGF id 1 sparseBinaryCoinsMeasure := by
  refine ⟨fun t ↦ integrable_sparseBinaryCoinsMeasure _, fun t ↦ ?_⟩
  rw [mgf, integral_sparseBinaryCoinsMeasure, NNReal.coe_one, one_mul]
  have hmgf : (1 / 6 : ℝ) * Real.exp (t * Real.sqrt 3) + (2 / 3 : ℝ) * Real.exp (t * 0) +
      (1 / 6 : ℝ) * Real.exp (t * -Real.sqrt 3) =
      2 / 3 + (1 / 3 : ℝ) * Real.cosh (Real.sqrt 3 * t) := by
    rw [mul_zero, Real.exp_zero, Real.cosh_eq]
    have h1 : t * Real.sqrt 3 = Real.sqrt 3 * t := mul_comm _ _
    have h2 : t * -Real.sqrt 3 = -(Real.sqrt 3 * t) := by ring
    rw [h1, h2]; ring
  simp only [id_eq]
  rw [hmgf, Real.cosh_eq_tsum, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hcosh_sum : Summable (fun n : ℕ ↦ (Real.sqrt 3 * t) ^ (2 * n) / ((2 * n)! : ℝ)) :=
    (Real.hasSum_cosh (Real.sqrt 3 * t)).summable
  have hexp_sum : Summable (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • (t ^ 2 / 2) ^ n) :=
    NormedSpace.expSeries_summable' (t ^ 2 / 2)
  rw [hcosh_sum.tsum_eq_zero_add, hexp_sum.tsum_eq_zero_add]
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, inv_one, one_smul]
  rw [mul_add, mul_one, ← add_assoc, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, ← tsum_mul_left]
  refine add_le_add_right ?_ 1
  refine (hcosh_sum.comp_injective Nat.succ_injective |>.mul_left (1 / 3 : ℝ)).tsum_le_tsum
    (fun n ↦ ?_) (hexp_sum.comp_injective Nat.succ_injective)
  simp only [smul_eq_mul, inv_mul_eq_div, div_pow, pow_mul, div_div]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnum : (1 / 3 : ℝ) * (((Real.sqrt 3 * t) ^ 2) ^ (n + 1) / ((2 * (n + 1))! : ℝ)) =
      (3 : ℝ) ^ n * (t ^ 2) ^ (n + 1) / ((2 * (n + 1))! : ℝ) := by
    rw [mul_pow, hsq, mul_pow, pow_succ]
    ring
  rw [hnum, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcomb : ((3 ^ n * (2 ^ (n + 1) * (n + 1)!) : ℕ) : ℝ) ≤ ((2 * (n + 1))! : ℝ) := by
    exact_mod_cast three_pow_mul_two_pow_mul_factorial_le n
  push_cast at hcomb
  have ht_nonneg : 0 ≤ (t ^ 2) ^ (n + 1) := by positivity
  calc (3 : ℝ) ^ n * (t ^ 2) ^ (n + 1) * (2 ^ (n + 1) * (n + 1)!)
      = (3 ^ n * (2 ^ (n + 1) * (n + 1)!)) * (t ^ 2) ^ (n + 1) := by ring
    _ ≤ ((2 * (n + 1))! : ℝ) * (t ^ 2) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hcomb ht_nonneg
    _ = (t ^ 2) ^ (n + 1) * ((2 * (n + 1))! : ℝ) := mul_comm _ _

/-- Both Achlioptas distributions are probability measures. -/
theorem isProbabilityMeasure_of_isAchlioptasLaw {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ) :
    IsProbabilityMeasure μ := by
  rcases hμ with rfl | rfl
  · infer_instance
  · exact isProbabilityMeasure_sparseBinaryCoinsMeasure

/-- Both Achlioptas distributions are `1`-sub-Gaussian. -/
theorem hasSubgaussianMGF_of_isAchlioptasLaw {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ) :
    HasSubgaussianMGF id 1 μ := by
  rcases hμ with rfl | rfl
  · exact hasSubgaussianMGF_id_rademacherMeasure
  · exact hasSubgaussianMGF_id_sparseBinaryCoinsMeasure

/-- Every real power is integrable under either Achlioptas distribution. -/
private theorem integrable_pow_of_isAchlioptasLaw {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) μ := by
  rcases hμ with rfl | rfl
  · exact TauCeti.Probability.integrable_pow_rademacherMeasure n
  · exact integrable_sparseBinaryCoinsMeasure _

/-- Odd moments vanish under either Achlioptas distribution. -/
private theorem integral_pow_odd_of_isAchlioptasLaw {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ)
    (m : ℕ) : ∫ x : ℝ, x ^ (2 * m + 1) ∂μ = 0 := by
  rcases hμ with rfl | rfl
  · rw [TauCeti.Probability.integral_pow_rademacherMeasure]
    simp [Nat.not_even_bit1]
  · exact integral_pow_odd_sparseBinaryCoinsMeasure m

/-- Second moment equals `1` under either Achlioptas distribution. -/
private theorem integral_sq_of_isAchlioptasLaw {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ) :
    ∫ x : ℝ, x ^ 2 ∂μ = 1 := by
  rcases hμ with rfl | rfl
  · rw [TauCeti.Probability.integral_pow_rademacherMeasure]
    simp
  · exact integral_sq_sparseBinaryCoinsMeasure

/-- `3 ^ (m - 1) ≤ (2 * m - 1)‼` for all `m ≥ 1`. -/
private theorem three_pow_sub_one_le_doubleFactorial {m : ℕ} (hm : 1 ≤ m) :
    3 ^ (m - 1) ≤ (2 * m - 1)‼ := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num [Nat.doubleFactorial]
    | succ j =>
      have h1 : 2 * (j + 2) - 1 = (2 * (j + 1) - 1) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two]
      have h3 : 3 ≤ (2 * (j + 1) - 1) + 2 := by omega
      have hpow : 3 ^ (j + 2 - 1) = 3 * 3 ^ (j + 1 - 1) := by
        rw [show j + 2 - 1 = (j + 1 - 1) + 1 by omega, pow_succ']
      rw [hpow]
      exact Nat.mul_le_mul h3 (ih (by omega))

/-- Every even moment of an Achlioptas distribution is bounded by the corresponding standard
Gaussian moment `(2m - 1)‼`. -/
private theorem integral_pow_two_mul_le_gaussian_of_isAchlioptasLaw {μ : Measure ℝ}
    (hμ : IsAchlioptasLaw μ) (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) ∂μ ≤ ∫ x : ℝ, x ^ (2 * m) ∂gaussianReal 0 1 := by
  have hg : ∫ x : ℝ, x ^ (2 * m) ∂gaussianReal 0 1 = ((2 * m - 1 : ℕ)‼ : ℝ) := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
    simpa only [sub_zero, NNReal.coe_one, one_pow, one_mul] using h
  rw [hg]
  rcases hμ with rfl | rfl
  · rw [TauCeti.Probability.integral_pow_rademacherMeasure]
    simp only [even_two, Even.mul_right, ↓reduceIte]
    have hpos : 1 ≤ (2 * m - 1)‼ := Nat.doubleFactorial_pos _
    exact_mod_cast hpos
  · cases m with
    | zero =>
      have : IsProbabilityMeasure sparseBinaryCoinsMeasure :=
        isProbabilityMeasure_sparseBinaryCoinsMeasure
      simp [Nat.doubleFactorial]
    | succ k =>
      rw [integral_pow_two_mul_sparseBinaryCoinsMeasure (Nat.succ_pos k)]
      exact_mod_cast three_pow_sub_one_le_doubleFactorial (Nat.succ_pos k)

/-! ### Row moment bounds (`lemma:binary_coins_moment_bounds`) -/

/-- Helper: a linear combination of independent `1`-sub-Gaussian variables weighted by a unit
vector is `1`-sub-Gaussian. -/
private theorem hasSubgaussianMGF_row_dot {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {row : Fin d → Ω → ℝ} {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ)
    (hindep : iIndepFun row P) (hlaw : ∀ i, HasLaw (row i) μ P)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    HasSubgaussianMGF (fun ω ↦ ∑ i : Fin d, row i ω * v i) 1 P := by
  have hsub (i : Fin d) : HasSubgaussianMGF (row i) 1 P := by
    rw [← HasSubgaussianMGF.id_map_iff (hlaw i).aemeasurable, (hlaw i).map_eq]
    exact hasSubgaussianMGF_of_isAchlioptasLaw hμ
  have hmul_sub (i : Fin d) :
      HasSubgaussianMGF (fun ω ↦ v i * row i ω) (NNReal.mk (v i ^ 2) (sq_nonneg _)) P := by
    convert (hsub i).const_mul (v i) using 1
    exact (mul_one _).symm
  have hmul_indep : iIndepFun (fun i ω ↦ v i * row i ω) P :=
    hindep.comp (fun i x ↦ v i * x) fun i ↦ measurable_const_mul (v i)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hmul_indep (s := Finset.univ)
    (c := fun i ↦ NNReal.mk (v i ^ 2) (sq_nonneg _)) fun i _ ↦ hmul_sub i
  have hsum_eq : (fun ω ↦ ∑ i : Fin d, row i ω * v i) = fun ω ↦ ∑ i : Fin d, v i * row i ω := by
    funext ω; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hv_sq : ∑ i : Fin d, NNReal.mk (v i ^ 2) (sq_nonneg _) = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mk, NNReal.coe_one]
    have := EuclideanSpace.real_norm_sq_eq v
    rw [hv, one_pow] at this
    exact this.symm
  rw [hsum_eq, ← hv_sq]
  exact hsum

/-- **Exponential-square moment bound** (`lemma:binary_coins_moment_bounds`,
`eq:binarycoins_moment_bounds`, `main.tex:238-241`): for a row `R_j` with i.i.d. entries from
either Achlioptas distribution, any `h ∈ [0, 1/2)`, and any unit vector `v`,
`E[exp (h (R_j v)²)] ≤ 1 / √(1 - 2h)`. -/
theorem binary_coins_exp_sq_le {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {row : Fin d → Ω → ℝ} {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ)
    (hindep : iIndepFun row P) (hlaw : ∀ i, HasLaw (row i) μ P)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1 / 2) :
    Integrable (fun ω ↦ Real.exp (h * (∑ i : Fin d, row i ω * v i) ^ 2)) P ∧
      ∫ ω, Real.exp (h * (∑ i : Fin d, row i ω * v i) ^ 2) ∂P ≤
        1 / Real.sqrt (1 - 2 * h) := by
  have hsub := hasSubgaussianMGF_row_dot hμ hindep hlaw hv
  have h2h : 2 * ((1 : ℝ≥0) : ℝ) * h < 1 := by simp; linarith
  refine ⟨hsub.integrable_exp_mul_sq h2h, ?_⟩
  have hle := hsub.integral_exp_mul_sq_le hh0 h2h
  have hrhs : (1 - 2 * ((1 : ℝ≥0) : ℝ) * h) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (1 - 2 * h) := by
    have hpos : 0 < 1 - 2 * h := by linarith
    simp only [NNReal.coe_one, mul_one]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow, one_div]
  rwa [hrhs] at hle

/-- Product of compositions of independent random variables is integrable if each factor is. -/
private theorem iIndepFun_integrable_prod_comp {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {f : ι → ℝ → ℝ}
    (hX : iIndepFun X P) (mX : ∀ i, AEMeasurable (X i) P)
    (hf : ∀ i, Integrable (f i) (P.map (X i))) :
    Integrable (fun ω ↦ ∏ i : ι, f i (X i ω)) P := by
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ P.map (X i)) :=
    hX.map_fun_eq_pi_map mX
  have hprob (i : ι) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (mX i)).mpr inferInstance
  have hprod : Integrable (fun x : ι → ℝ ↦ ∏ i : ι, f i (x i)) (P.map (fun ω i ↦ X i ω)) := by
    rw [hpi]
    exact MeasureTheory.Integrable.fintype_prod hf
  exact (integrable_map_measure hprod.aestronglyMeasurable (AEMeasurable.of_eval mX)).mp hprod

/-- Expansion of the integral of a power of a linear combination of independent random variables
into a finite sum over coordinate tuples. -/
private theorem integral_sum_mul_pow_eq {d n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin d → Ω → ℝ} {μ : Measure ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (v : Fin d → ℝ) :
    Integrable (fun ω ↦ (∑ i : Fin d, X i ω * v i) ^ n) P ∧
      ∫ ω, (∑ i : Fin d, X i ω * v i) ^ n ∂P =
        ∑ c : Fin n → Fin d, (∏ t : Fin n, v (c t)) *
          ∏ i : Fin d, ∫ x : ℝ, x ^ (Finset.univ.filter fun t : Fin n ↦ c t = i).card ∂μ := by
  classical
  have hgroup (c : Fin n → Fin d) (ω : Ω) :
      ∏ t : Fin n, (X (c t) ω * v (c t)) =
        (∏ t : Fin n, v (c t)) *
          ∏ i : Fin d, X i ω ^ (Finset.univ.filter fun t : Fin n ↦ c t = i).card := by
    rw [Finset.prod_mul_distrib, mul_comm]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (g := c) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2], Finset.prod_const]
  have hterm_int (c : Fin n → Fin d) :
      Integrable (fun ω ↦ ∏ t : Fin n, (X (c t) ω * v (c t))) P := by
    simp_rw [hgroup c]
    refine Integrable.const_mul ?_ _
    exact iIndepFun_integrable_prod_comp hindep
      (f := fun i x ↦ x ^ (Finset.univ.filter fun t : Fin n ↦ c t = i).card)
      (fun i ↦ (hlaw i).aemeasurable)
      (fun i ↦ by rw [(hlaw i).map_eq]; exact hint _)
  have hexpand (ω : Ω) :
      (∑ i : Fin d, X i ω * v i) ^ n =
        ∑ c : Fin n → Fin d, ∏ t : Fin n, (X (c t) ω * v (c t)) := by
    rw [Finset.sum_pow']
    have hpi : Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset (Fin d))) = Finset.univ := by
      ext c; simp
    rw [hpi]
  simp_rw [hexpand]
  refine ⟨integrable_finsetSum _ fun c _ ↦ hterm_int c, ?_⟩
  rw [integral_finsetSum _ fun c _ ↦ hterm_int c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [hgroup c]
  rw [integral_const_mul]
  congr 1
  rw [hindep.integral_fun_prod_comp
    (f := fun i x ↦ x ^ (Finset.univ.filter fun t : Fin n ↦ c t = i).card)
    (fun i ↦ (hlaw i).aemeasurable) (fun i ↦ by fun_prop)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← (hlaw i).map_eq, integral_map (hlaw i).aemeasurable (by fun_prop)]

/-- **Even-moment Gaussian comparison** (`eq:even_moment_comparison`, `main.tex:328-330`):
for a row `R_j` with i.i.d. entries from either Achlioptas distribution, any unit vector `v`,
and every `m : ℕ`, `E[(R_j v)^(2m)] ≤ E[G^(2m)] = (2m - 1)‼` where `G ~ N(0, 1)`. -/
theorem binary_coins_even_moment_le_gaussian {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {row : Fin d → Ω → ℝ} {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ)
    (hindep : iIndepFun row P) (hlaw : ∀ i, HasLaw (row i) μ P)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (m : ℕ) :
    ∫ ω, (∑ i : Fin d, row i ω * v i) ^ (2 * m) ∂P ≤
      ∫ x, x ^ (2 * m) ∂gaussianReal 0 1 := by
  classical
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_of_isAchlioptasLaw hμ
  have h1 := (integral_sum_mul_pow_eq (n := 2 * m) hindep hlaw
    (integrable_pow_of_isAchlioptasLaw hμ) (fun i ↦ v i)).2
  let P_g : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hPg_prob : IsProbabilityMeasure P_g := inferInstance
  have hg_indep : iIndepFun (fun (i : Fin d) (g : Fin d → ℝ) ↦ g i) P_g :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hg_law (i : Fin d) : HasLaw (fun g : Fin d → ℝ ↦ g i) (gaussianReal 0 1) P_g :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hg_int (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 k
  have h2 := (integral_sum_mul_pow_eq (n := 2 * m) hg_indep hg_law hg_int (fun i ↦ v i)).2
  -- Show `∑ i, g i * v i` has law `N(0, 1)` under `P_g`.
  have hv_sq : ∑ i : Fin d, NNReal.mk (v i ^ 2) (sq_nonneg (v i)) = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mk, NNReal.coe_one]
    have := EuclideanSpace.real_norm_sq_eq v
    rw [hv, one_pow] at this
    exact this.symm
  have hdot_law : HasLaw (fun g : Fin d → ℝ ↦ ∑ i : Fin d, g i * v i) (gaussianReal 0 1) P_g := by
    have hdot : HasLaw (fun g : Fin d → ℝ ↦ ∑ i : Fin d, v i * g i) (gaussianReal 0 1) P_g := by
      have hmul_law (i : Fin d) :
          HasLaw (fun g : Fin d → ℝ ↦ v i * g i)
            (gaussianReal 0 (NNReal.mk (v i ^ 2) (sq_nonneg (v i)))) P_g := by
        refine ⟨(hg_law i).aemeasurable.const_mul (v i), ?_⟩
        have hcomp : (fun g : Fin d → ℝ ↦ v i * g i) = (v i * ·) ∘ (fun g ↦ g i) := rfl
        rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
          (hg_law i).aemeasurable, (hg_law i).map_eq, gaussianReal_map_const_mul, mul_zero, mul_one]
      have hmul_indep : iIndepFun (fun (i : Fin d) (g : Fin d → ℝ) ↦ v i * g i) P_g :=
        hg_indep.comp (fun i x ↦ v i * x) fun i ↦ measurable_const_mul (v i)
      suffices ∀ s : Finset (Fin d),
          HasLaw (fun g : Fin d → ℝ ↦ ∑ i ∈ s, v i * g i)
            (gaussianReal 0 (∑ i ∈ s, NNReal.mk (v i ^ 2) (sq_nonneg (v i)))) P_g by
        simpa only [hv_sq] using this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, gaussianReal_zero_var]
        exact ⟨aemeasurable_const, Measure.map_const _ _ |>.trans (by simp)⟩
      | @insert j s hj ih =>
        have hsum_eq : (fun g : Fin d → ℝ ↦ ∑ l ∈ insert j s, v l * g l) =
            (fun g ↦ v j * g j) + (fun g ↦ ∑ l ∈ s, v l * g l) := by
          funext g; simp [Finset.sum_insert hj]
        have hind_step : IndepFun (fun g : Fin d → ℝ ↦ v j * g j)
            (fun g ↦ ∑ l ∈ s, v l * g l) P_g := by
          have h := hmul_indep.indepFun_finsetSum_of_notMem₀
            (fun l ↦ (hmul_law l).aemeasurable) hj
          have hfun : (∑ l ∈ s, fun g : Fin d → ℝ ↦ v l * g l) =
              fun g ↦ ∑ l ∈ s, v l * g l := by funext g; simp
          rw [hfun] at h
          exact h.symm
        refine ⟨(hmul_law j).aemeasurable.add ih.aemeasurable |> fun h ↦ by rwa [← hsum_eq] at h,
          ?_⟩
        rw [hsum_eq, gaussianReal_add_gaussianReal_of_indepFun hind_step (hmul_law j) ih,
          zero_add, Finset.sum_insert hj]
    have heq : (fun g : Fin d → ℝ ↦ ∑ i : Fin d, g i * v i) =
        fun g ↦ ∑ i : Fin d, v i * g i := by
      funext g; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rwa [heq]
  have hg_total : ∫ g, (∑ i : Fin d, g i * v i) ^ (2 * m) ∂P_g =
      ∫ x, x ^ (2 * m) ∂gaussianReal 0 1 := by
    rw [← hdot_law.map_eq, integral_map hdot_law.aemeasurable (by fun_prop)]
  rw [h1, ← hg_total, h2]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  by_cases heven : ∀ i : Fin d, Even (Finset.univ.filter fun t : Fin (2 * m) ↦ c t = i).card
  · have hv_nonneg : 0 ≤ ∏ t : Fin (2 * m), v (c t) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := c) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_nonneg fun i _ ↦ ?_
      rw [Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2], Finset.prod_const]
      rcases heven i with ⟨r, hr⟩
      rw [hr, show r + r = 2 * r by ring, pow_mul]
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hv_nonneg
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · rcases heven i with ⟨r, hr⟩
      rw [hr, show r + r = 2 * r by ring]
      exact integral_nonneg fun x ↦ by rw [pow_mul]; positivity
    · rcases heven i with ⟨r, hr⟩
      rw [hr, show r + r = 2 * r by ring]
      exact integral_pow_two_mul_le_gaussian_of_isAchlioptasLaw hμ r
  · push Not at heven
    obtain ⟨i₀, hi₀⟩ := heven
    obtain ⟨r, hr⟩ := hi₀
    have hzero1 : ∏ i : Fin d,
        ∫ x : ℝ, x ^ (Finset.univ.filter fun t : Fin (2 * m) ↦ c t = i).card ∂μ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        rw [hr]; exact integral_pow_odd_of_isAchlioptasLaw hμ r)
    have hzero2 : ∏ i : Fin d,
        ∫ x : ℝ, x ^ (Finset.univ.filter fun t : Fin (2 * m) ↦ c t = i).card ∂gaussianReal 0 1 =
          0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        rw [hr]
        have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 r
        simpa [centralMoment, integral_id_gaussianReal] using h)
    rw [hzero1, hzero2, mul_zero]

/-- **Fourth-moment bound** (`lemma:binary_coins_moment_bounds`,
`eq:binarycoins_fourth_moment`, `main.tex:242-244`): for a row `R_j` with i.i.d. entries from
either Achlioptas distribution and any unit vector `v`, `E[(R_j v)^4] ≤ 3`. -/
theorem binary_coins_fourth_moment_le {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {row : Fin d → Ω → ℝ} {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ)
    (hindep : iIndepFun row P) (hlaw : ∀ i, HasLaw (row i) μ P)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ∫ ω, (∑ i : Fin d, row i ω * v i) ^ 4 ∂P ≤ 3 := by
  have h := binary_coins_even_moment_le_gaussian hμ hindep hlaw hv 2
  have hg4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  simpa only [hg4] using h

/-- **Second-moment identity** (`main.tex:252`): for a row `R_j` with i.i.d. entries from either
Achlioptas distribution and any unit vector `v`, `E[(R_j v)^2] = 1`. -/
theorem binary_coins_second_moment_eq {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {row : Fin d → Ω → ℝ} {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ)
    (hindep : iIndepFun row P) (hlaw : ∀ i, HasLaw (row i) μ P)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ∫ ω, (∑ i : Fin d, row i ω * v i) ^ 2 ∂P = 1 := by
  classical
  have h := (integral_sum_mul_pow_eq (n := 2) hindep hlaw
    (integrable_pow_of_isAchlioptasLaw hμ) (fun i ↦ v i)).2
  rw [h]
  -- Only constant tuples `c 0 = c 1` contribute; off-diagonal tuples have factor `E[X] = 0`.
  have hpair : ∑ c : Fin 2 → Fin d, (∏ t : Fin 2, v (c t)) *
      ∏ i : Fin d, ∫ x : ℝ, x ^ (Finset.univ.filter fun t : Fin 2 ↦ c t = i).card ∂μ =
      ∑ a : Fin d, ∑ b : Fin d, (v a * v b) *
        ∏ i : Fin d, ∫ x : ℝ, x ^ (Finset.univ.filter fun t : Fin 2 ↦
          (![a, b] t) = i).card ∂μ := by
    let e : (Fin d × Fin d) ≃ (Fin 2 → Fin d) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun c ↦ (c 0, c 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun c ↦ by ext t; fin_cases t <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp [e, Fin.prod_univ_two]
  rw [hpair]
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_of_isAchlioptasLaw hμ
  have h1 : ∀ a b : Fin d, (v a * v b) *
      ∏ i : Fin d, ∫ x : ℝ, x ^ (Finset.univ.filter fun t : Fin 2 ↦ (![a, b] t) = i).card ∂μ =
      if a = b then v a ^ 2 else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      have hprod : ∏ i : Fin d,
          ∫ x : ℝ, x ^ (Finset.univ.filter fun t : Fin 2 ↦ (![a, a] t) = i).card ∂μ = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        by_cases hia : i = a
        · subst hia
          have hcard : (Finset.univ.filter fun t : Fin 2 ↦ (![i, i] t) = i).card = 2 := by
            have hset : (Finset.univ.filter fun t : Fin 2 ↦ (![i, i] t) = i) = Finset.univ := by
              ext t; fin_cases t <;> simp
            rw [hset]; simp
          rw [hcard, integral_sq_of_isAchlioptasLaw hμ]
        · have hcard : (Finset.univ.filter fun t : Fin 2 ↦ (![a, a] t) = i).card = 0 := by
            have hset : (Finset.univ.filter fun t : Fin 2 ↦ (![a, a] t) = i) = ∅ := by
              ext t; fin_cases t <;> simp [Ne.symm hia]
            rw [hset]; simp
          rw [hcard]; simp
      rw [hprod, mul_one, sq]
    · simp only [hab, ↓reduceIte]
      have hcard_a : (Finset.univ.filter fun t : Fin 2 ↦ (![a, b] t) = a).card = 1 := by
        have hset : (Finset.univ.filter fun t : Fin 2 ↦ (![a, b] t) = a) = {0} := by
          ext t; fin_cases t <;> simp [Ne.symm hab]
        rw [hset]; simp
      have hprod0 : ∏ i : Fin d,
          ∫ x : ℝ, x ^ (Finset.univ.filter fun t : Fin 2 ↦ (![a, b] t) = i).card ∂μ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by
          rw [hcard_a]; simpa using integral_pow_odd_of_isAchlioptasLaw hμ 0)
      rw [hprod0, mul_zero]
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have := EuclideanSpace.real_norm_sq_eq v
  rw [hv, one_pow] at this
  exact this.symm

/-! ### Sparse JL distributional tail bound and main theorem (`thm:jl_binary_coins`) -/

/-- Elementary Taylor bound: `exp (-u) ≤ 1 - u + u^2 / 2` for `u ≥ 0` (`main.tex:294-297`). -/
private theorem exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (-1 + x + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      have h := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      convert h using 1; ring
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id' x).fun_neg.exp
    have h := (h1.fun_add h2).fun_sub h3
    convert h using 1; ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuousOn_const.sub continuousOn_id).add
        (continuousOn_id.pow 2 |>.div_const 2)).sub continuousOn_id.neg.rexp
    · intro x _; exact (hf_deriv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hf_deriv x).deriv]
      linarith [Real.add_one_le_exp (-x)]
  have hge : f 0 ≤ f u := hmono le_rfl hu hu
  simp only [f, sub_zero, zero_pow two_ne_zero, zero_div, add_zero, neg_zero, Real.exp_zero,
    sub_self] at hge
  linarith

/-- Elementary log bound: `log (1 + ε) - ε ≤ -ε^2 / 6` for `ε ∈ (0, 1)` (`main.tex:281`). -/
private theorem log_one_add_sub_le_neg_sq_div_six {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.log (1 + ε) - ε ≤ -(ε ^ 2 / 6) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x + x ^ 2 / 6
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt f ((1 + x)⁻¹ - 1 + x / 3) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have hlog : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id' x).const_add 1).log h1x
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 6) (x / 3) x := by
      have h := (hasDerivAt_pow 2 x).div_const (6 : ℝ)
      convert h using 1; ring
    have htot := (hlog.fun_sub (hasDerivAt_id' x)).fun_add hsq
    simpa [one_div] using htot
  have hanti : AntitoneOn f (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · refine ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_id)
        (continuousOn_id.pow 2 |>.div_const 6)
      exact (continuousOn_const.add continuousOn_id).log fun x hx ↦ by
        dsimp; linarith [hx.1]
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2⟩).deriv]
      have hpos : 0 < 1 + x := by linarith [hx.1]
      have hident : (1 + x)⁻¹ - 1 + x / 3 = x * (x - 2) / (3 * (1 + x)) := by
        field_simp [hpos.ne']; ring
      rw [hident]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hx.1.le (by linarith [hx.2])) (by positivity)
  have hle : f ε ≤ f 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨hε0.le, hε1.le⟩ hε0.le
  simp only [f, add_zero, Real.log_one, sub_zero, zero_pow two_ne_zero, zero_div] at hle
  linarith

/-- **Distributional Sparse JL tail bound** (`main.tex:253-318`): for a `k × d` matrix `R` with
i.i.d. entries from either Achlioptas distribution (`k > 0`), `ε ∈ (0, 1)`, and any unit vector
`v ∈ ℝ^d`, setting `y = (1 / √k) R v`,
`P(‖y‖² ∉ (1 - ε, 1 + ε)) ≤ 2 exp (-k ε² / 12)`. -/
theorem sparse_jl_distributional_tail {k d : ℕ} (hk : 0 < k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Matrix (Fin k) (Fin d) ℝ} {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ)
    (hindep : iIndepFun (fun (p : Fin k × Fin d) (ω : Ω) ↦ R ω p.1 p.2) P)
    (hlaw : ∀ i j, HasLaw (fun ω ↦ R ω i j) μ P)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    P.real {ω | ‖Matrix.toEuclideanLin ((Real.sqrt k)⁻¹ • R ω) v‖ ^ 2 ∉
        Set.Ioo (1 - ε) (1 + ε)} ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 2 / 12) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let Q : Fin k → Ω → ℝ := fun j ω ↦ ∑ i : Fin d, R ω j i * v i
  let S : Ω → ℝ := fun ω ↦ ∑ j : Fin k, Q j ω ^ 2
  have hrows : iIndepFun (fun (j : Fin k) (ω : Ω) (i : Fin d) ↦ R ω j i) P :=
    iIndepFun_rows_of_iIndepFun_entries hindep fun i j ↦ (hlaw i j).aemeasurable
  have hQ_meas_fn : Measurable (fun row : Fin d → ℝ ↦ ∑ i : Fin d, row i * v i) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul measurable_const
  have hQ_indep : iIndepFun Q P :=
    hrows.comp (fun _ row ↦ ∑ i : Fin d, row i * v i) fun _ ↦ hQ_meas_fn
  have hQ_aemeas (j : Fin k) : AEMeasurable (Q j) P := by
    refine Finset.aemeasurable_fun_sum _ fun i _ ↦ (hlaw j i).aemeasurable.mul aemeasurable_const
  have hrow_indep (j : Fin k) : iIndepFun (fun i ω ↦ R ω j i) P :=
    hindep.precomp (g := fun i : Fin d ↦ (j, i)) fun _ _ h ↦ (Prod.mk.inj h).2
  -- Relating `‖(1/√k) R v‖²` to `S / k`.
  have hnorm_eq (ω : Ω) :
      (k : ℝ) * ‖Matrix.toEuclideanLin ((Real.sqrt k)⁻¹ • R ω) v‖ ^ 2 = S ω := by
    rw [map_smul, LinearMap.smul_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt hk_pos.le, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Q, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  -- Upper tail: `P(S ≥ (1 + ε)k) ≤ exp (-k ε² / 12)`.
  have hupper : P.real {ω | (1 + ε) * k ≤ S ω} ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 12) := by
    let h : ℝ := ε / (2 * (1 + ε))
    have hh0 : 0 ≤ h := by positivity
    have hh_pos : 0 < h := by positivity
    have hh1 : h < 1 / 2 := by dsimp [h]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hfactor (j : Fin k) :
        Integrable (fun ω ↦ Real.exp (h * Q j ω ^ 2)) P ∧
          ∫ ω, Real.exp (h * Q j ω ^ 2) ∂P ≤ 1 / Real.sqrt (1 - 2 * h) :=
      binary_coins_exp_sq_le hμ (hrow_indep j) (fun i ↦ hlaw j i) hv hh0 hh1
    have hexp_prod (ω : Ω) : Real.exp (h * S ω) = ∏ j : Fin k, Real.exp (h * Q j ω ^ 2) := by
      dsimp [S]; rw [Finset.mul_sum, Real.exp_sum]
    have hS_int : Integrable (fun ω ↦ Real.exp (h * S ω)) P := by
      simp_rw [hexp_prod]
      exact iIndepFun_integrable_prod_comp hQ_indep (f := fun _ x ↦ Real.exp (h * x ^ 2))
        hQ_aemeas (fun j ↦ (integrable_map_measure (by fun_prop) (hQ_aemeas j)).mpr (hfactor j).1)
    have hS_exp : ∫ ω, Real.exp (h * S ω) ∂P ≤ (1 / Real.sqrt (1 - 2 * h)) ^ k := by
      simp_rw [hexp_prod]
      rw [hQ_indep.integral_fun_prod_comp (f := fun _ x ↦ Real.exp (h * x ^ 2))
        hQ_aemeas (fun _ ↦ by fun_prop)]
      calc ∏ j : Fin k, ∫ ω, Real.exp (h * Q j ω ^ 2) ∂P
          ≤ ∏ _j : Fin k, (1 / Real.sqrt (1 - 2 * h)) :=
            Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
              (fun j _ ↦ (hfactor j).2)
        _ = (1 / Real.sqrt (1 - 2 * h)) ^ k := by simp
    have hmk : P.real {ω | (1 + ε) * k ≤ S ω} ≤
        (1 / Real.sqrt (1 - 2 * h)) ^ k * Real.exp (-h * ((1 + ε) * k)) := by
      have hset : {ω | (1 + ε) * k ≤ S ω} =
          {ω | Real.exp (h * ((1 + ε) * k)) ≤ Real.exp (h * S ω)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Real.exp_le_exp, mul_le_mul_iff_right₀ hh_pos]
      rw [hset]
      have hm := markov_inequality (P := P) (X := fun ω ↦ Real.exp (h * S ω))
        (.of_forall fun _ ↦ (Real.exp_pos _).le) hS_int
        (a := Real.exp (h * ((1 + ε) * k))) (Real.exp_pos _)
      rw [div_eq_mul_inv, ← Real.exp_neg, show -(h * ((1 + ε) * k)) = -h * ((1 + ε) * k) by ring]
        at hm
      exact hm.trans (mul_le_mul_of_nonneg_right hS_exp (Real.exp_pos _).le)
    have h12h : 1 - 2 * h = (1 + ε)⁻¹ := by
      dsimp [h]; field_simp [show (1 + ε) ≠ 0 by positivity]; ring
    have hrhs_eq : (1 / Real.sqrt (1 - 2 * h)) ^ k * Real.exp (-h * ((1 + ε) * k)) =
        Real.exp ((k : ℝ) / 2 * (Real.log (1 + ε) - ε)) := by
      have hsqrt_eq : 1 / Real.sqrt (1 - 2 * h) = Real.exp (Real.log (1 + ε) / 2) := by
        rw [h12h, Real.sqrt_inv, one_div, inv_inv, Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos (by positivity)]
        congr 1; ring
      have hhe : -h * ((1 + ε) * k) = -((k : ℝ) / 2 * ε) := by
        dsimp [h]; field_simp [show (1 + ε) ≠ 0 by positivity]
      rw [hsqrt_eq, ← Real.exp_nat_mul, hhe, ← Real.exp_add]
      congr 1; ring
    calc P.real {ω | (1 + ε) * k ≤ S ω}
        ≤ Real.exp ((k : ℝ) / 2 * (Real.log (1 + ε) - ε)) := hmk.trans_eq hrhs_eq
      _ ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 12) := by
          apply Real.exp_le_exp.mpr
          have hlog := log_one_add_sub_le_neg_sq_div_six hε0 hε1
          have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
          linarith
  -- Lower tail: `P(S ≤ (1 - ε)k) ≤ exp (-k ε² / 6)`.
  have hlower : P.real {ω | S ω ≤ (1 - ε) * k} ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 6) := by
    let h : ℝ := ε / 3
    have hh_pos : 0 < h := by positivity
    have hfactor (j : Fin k) :
        Integrable (fun ω ↦ Real.exp (-h * Q j ω ^ 2)) P ∧
          ∫ ω, Real.exp (-h * Q j ω ^ 2) ∂P ≤ Real.exp (-h + 3 * h ^ 2 / 2) := by
      have hint_exp : Integrable (fun ω ↦ Real.exp (-h * Q j ω ^ 2)) P := by
        refine Integrable.of_bound
          (Real.measurable_exp.comp_aemeasurable
            ((hQ_aemeas j).pow_const 2 |>.const_mul (-h))).aestronglyMeasurable 1
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        nlinarith [sq_nonneg (Q j ω)]
      have hint2 : Integrable (fun ω ↦ Q j ω ^ 2) P :=
        (integral_sum_mul_pow_eq (n := 2) (hrow_indep j) (fun i ↦ hlaw j i)
          (integrable_pow_of_isAchlioptasLaw hμ) (fun i ↦ v i)).1
      have hint4 : Integrable (fun ω ↦ Q j ω ^ 4) P :=
        (integral_sum_mul_pow_eq (n := 4) (hrow_indep j) (fun i ↦ hlaw j i)
          (integrable_pow_of_isAchlioptasLaw hμ) (fun i ↦ v i)).1
      have hdom_int : Integrable (fun ω ↦ 1 - h * Q j ω ^ 2 + h ^ 2 / 2 * Q j ω ^ 4) P :=
        ((integrable_const 1).sub (hint2.const_mul h)).add (hint4.const_mul (h ^ 2 / 2))
      have hpt (ω : Ω) :
          Real.exp (-h * Q j ω ^ 2) ≤ 1 - h * Q j ω ^ 2 + h ^ 2 / 2 * Q j ω ^ 4 := by
        have ht := exp_neg_le_one_sub_add_sq_div_two (u := h * Q j ω ^ 2) (by positivity)
        have hsq : (h * Q j ω ^ 2) ^ 2 / 2 = h ^ 2 / 2 * Q j ω ^ 4 := by ring
        rw [← neg_mul] at ht
        linarith [ht, hsq]
      have hm2 : ∫ ω, Q j ω ^ 2 ∂P = 1 :=
        binary_coins_second_moment_eq hμ (hrow_indep j) (fun i ↦ hlaw j i) hv
      have hm4 : ∫ ω, Q j ω ^ 4 ∂P ≤ 3 :=
        binary_coins_fourth_moment_le hμ (hrow_indep j) (fun i ↦ hlaw j i) hv
      have hsub_int : Integrable (fun ω ↦ 1 - h * Q j ω ^ 2) P :=
        (integrable_const 1).sub (hint2.const_mul h)
      refine ⟨hint_exp, ?_⟩
      calc ∫ ω, Real.exp (-h * Q j ω ^ 2) ∂P
          ≤ ∫ ω, (1 - h * Q j ω ^ 2 + h ^ 2 / 2 * Q j ω ^ 4) ∂P :=
            integral_mono hint_exp hdom_int hpt
        _ = 1 - h * (∫ ω, Q j ω ^ 2 ∂P) + h ^ 2 / 2 * (∫ ω, Q j ω ^ 4 ∂P) := by
            rw [integral_add hsub_int (hint4.const_mul (h ^ 2 / 2)),
              integral_sub (integrable_const 1) (hint2.const_mul h),
              integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
        _ ≤ 1 - h + 3 * h ^ 2 / 2 := by rw [hm2]; nlinarith [sq_nonneg h]
        _ ≤ Real.exp (-h + 3 * h ^ 2 / 2) := by
            linarith [Real.add_one_le_exp (-h + 3 * h ^ 2 / 2)]
    have hexp_prod (ω : Ω) : Real.exp (-h * S ω) = ∏ j : Fin k, Real.exp (-h * Q j ω ^ 2) := by
      dsimp [S]; rw [Finset.mul_sum, Real.exp_sum]
    have hS_int : Integrable (fun ω ↦ Real.exp (-h * S ω)) P := by
      simp_rw [hexp_prod]
      exact iIndepFun_integrable_prod_comp hQ_indep (f := fun _ x ↦ Real.exp (-h * x ^ 2))
        hQ_aemeas fun j ↦ (integrable_map_measure (by fun_prop) (hQ_aemeas j)).mpr (hfactor j).1
    have hS_exp : ∫ ω, Real.exp (-h * S ω) ∂P ≤ Real.exp (-h + 3 * h ^ 2 / 2) ^ k := by
      simp_rw [hexp_prod]
      rw [hQ_indep.integral_fun_prod_comp (f := fun _ x ↦ Real.exp (-h * x ^ 2))
        hQ_aemeas (fun _ ↦ by fun_prop)]
      calc ∏ j : Fin k, ∫ ω, Real.exp (-h * Q j ω ^ 2) ∂P
          ≤ ∏ _j : Fin k, Real.exp (-h + 3 * h ^ 2 / 2) :=
            Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
              (fun j _ ↦ (hfactor j).2)
        _ = Real.exp (-h + 3 * h ^ 2 / 2) ^ k := by simp
    have hset : {ω | S ω ≤ (1 - ε) * k} =
        {ω | Real.exp (-h * ((1 - ε) * k)) ≤ Real.exp (-h * S ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
      constructor <;> intro hle <;> nlinarith
    rw [hset]
    have hm := markov_inequality (P := P) (X := fun ω ↦ Real.exp (-h * S ω))
      (.of_forall fun _ ↦ (Real.exp_pos _).le) hS_int
      (a := Real.exp (-h * ((1 - ε) * k))) (Real.exp_pos _)
    rw [div_eq_mul_inv, ← Real.exp_neg, show -(-h * ((1 - ε) * k)) = h * ((1 - ε) * k) by ring]
      at hm
    calc P.real {ω | Real.exp (-h * ((1 - ε) * k)) ≤ Real.exp (-h * S ω)}
        ≤ Real.exp (-h + 3 * h ^ 2 / 2) ^ k * Real.exp (h * ((1 - ε) * k)) :=
          hm.trans (mul_le_mul_of_nonneg_right hS_exp (Real.exp_pos _).le)
      _ = Real.exp (-(k : ℝ) * ε ^ 2 / 6) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; dsimp [h]; ring
  -- Combine both tails.
  have hsub : {ω | ‖Matrix.toEuclideanLin ((Real.sqrt k)⁻¹ • R ω) v‖ ^ 2 ∉
        Set.Ioo (1 - ε) (1 + ε)} ⊆
      {ω | S ω ≤ (1 - ε) * k} ∪ {ω | (1 + ε) * k ≤ S ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt, Set.mem_union] at hω ⊢
    rcases hω with hle | hge
    · left
      rw [← hnorm_eq ω, mul_comm (1 - ε)]
      exact mul_le_mul_of_nonneg_left hle hk_pos.le
    · right
      rw [← hnorm_eq ω, mul_comm (1 + ε)]
      exact mul_le_mul_of_nonneg_left hge hk_pos.le
  have h6_le_12 : Real.exp (-(k : ℝ) * ε ^ 2 / 6) ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 12) := by
    apply Real.exp_le_exp.mpr
    have hkε : 0 ≤ (k : ℝ) * ε ^ 2 := by positivity
    linarith
  calc P.real {ω | ‖Matrix.toEuclideanLin ((Real.sqrt k)⁻¹ • R ω) v‖ ^ 2 ∉
          Set.Ioo (1 - ε) (1 + ε)}
      ≤ P.real ({ω | S ω ≤ (1 - ε) * k} ∪ {ω | (1 + ε) * k ≤ S ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | S ω ≤ (1 - ε) * k} + P.real {ω | (1 + ε) * k ≤ S ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 12) := by linarith

/-- **Sparse JL Theorem (explicit threshold)** (`thm:jl_binary_coins`, `main.tex:229-231`):
for any `n` vectors `x_1, ..., x_n ∈ ℝ^d`, `ε ∈ (0, 1)`, and `k ≥ 48 * log n / ε^2`, a random
`k × d` matrix `R` with i.i.d. entries from either Achlioptas distribution satisfies the JL
guarantee (`eq:jl_guarantees`) for `y_i = (1 / √k) R x_i` with probability at least `1 - 1 / n`. -/
theorem sparse_jl_of_le {n d k : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : 48 * Real.log n / ε ^ 2 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Matrix (Fin k) (Fin d) ℝ} {μ : Measure ℝ} (hμ : IsAchlioptasLaw μ)
    (hindep : iIndepFun (fun (p : Fin k × Fin d) (ω : Ω) ↦ R ω p.1 p.2) P)
    (hlaw : ∀ i j, HasLaw (fun ω ↦ R ω i j) μ P) :
    1 - 1 / (n : ℝ) ≤
      P.real {ω | SatisfiesJLGuarantee x ((Real.sqrt k)⁻¹ • R ω) ε} := by
  by_cases hn0 : n = 0
  · subst hn0
    have huniv : {ω | SatisfiesJLGuarantee x ((Real.sqrt k)⁻¹ • R ω) ε} = Set.univ := by
      ext ω; simp [satisfiesJLGuarantee_empty]
    rw [huniv, probReal_univ]; norm_num
  by_cases hn1 : n = 1
  · subst hn1; simp only [Nat.cast_one, div_one, sub_self, measureReal_nonneg]
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (Real.log_pos one_lt_two) hlog_ge
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hk_eq
    have : 0 < 48 * Real.log n / ε ^ 2 := by positivity
    simp only [Nat.cast_zero] at hk
    linarith
  have hR_meas : AEMeasurable (fun ω ↦ (Real.sqrt k)⁻¹ • R ω) P := by
    have h1 : AEMeasurable (fun ω (i : Fin k) (j : Fin d) ↦ (Real.sqrt k)⁻¹ * R ω i j) P :=
      AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
        (hlaw i j).aemeasurable.const_mul _
    exact (Matrix.ofMeasurableEquiv (Fin k) (Fin d) ℝ).measurable.comp_aemeasurable h1
  have hδ : (2 : ℝ) * Real.exp (-(k : ℝ) * ε ^ 2 / 12) ≤ 1 / (n : ℝ) ^ 3 := by
    have harg : -(k : ℝ) * ε ^ 2 / 12 ≤ -4 * Real.log n := by
      rw [div_le_iff₀ (by positivity)] at hk
      linarith
    have hexp : Real.exp (-4 * Real.log n) = ((n : ℝ) ^ 4)⁻¹ := by
      rw [show -4 * Real.log n = -(4 * Real.log n) by ring, Real.exp_neg,
        show (4 : ℝ) * Real.log n = ((4 : ℕ) : ℝ) * Real.log n by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    calc 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 12)
        ≤ 2 * Real.exp (-4 * Real.log n) := by gcongr
      _ = 2 / (n : ℝ) ^ 4 := by rw [hexp, div_eq_mul_inv]
      _ ≤ (n : ℝ) / (n : ℝ) ^ 4 := by gcongr; exact_mod_cast hn2
      _ = 1 / (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']
  have htail (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
      P.real {ω | ‖Matrix.toEuclideanLin ((Real.sqrt k)⁻¹ • R ω) v‖ ^ 2 ∉
          Set.Icc (1 - ε) (1 + ε)} ≤ 1 / (n : ℝ) ^ 3 := by
    refine (measureReal_mono ?_).trans
      ((sparse_jl_distributional_tail hk_pos hμ hindep hlaw hv hε0 hε1).trans hδ)
    intro ω hω
    exact fun hIoo ↦ hω (Set.Ioo_subset_Icc_self hIoo)
  have hunion := probReal_satisfiesJLGuarantee_ge_of_unit_tail hR_meas x (by positivity) htail
  have hcoeff : ((n : ℝ) * (n + 1) / 2) * (1 / (n : ℝ) ^ 3) ≤ 1 / (n : ℝ) := by
    have h1 : (n : ℝ) + 1 ≤ 2 * n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have h2 : (n : ℝ) * (n + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith [sq_nonneg (n : ℝ)]
  linarith

/-- **Sparse JL Theorem** (`thm:jl_binary_coins`, `main.tex:229-231`): there is a universal
constant `C > 0` such that for any `n ≥ 2` vectors `x_1, ..., x_n ∈ ℝ^d` and `ε ∈ (0, 1)`, there
exists `k ≤ C * log n / ε^2` such that for either Achlioptas distribution, setting
`y_i = (1 / √k) R x_i` satisfies the JL guarantee (`eq:jl_guarantees`) with probability at least
`1 - 1 / n`. -/
theorem sparse_jl :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n d : ℕ}, 2 ≤ n → ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ},
        0 < ε → ε < 1 →
        ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ C * Real.log n / ε ^ 2 ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {R : Ω → Matrix (Fin k) (Fin d) ℝ} {μ : Measure ℝ},
            IsAchlioptasLaw μ →
            iIndepFun (fun (p : Fin k × Fin d) (ω : Ω) ↦ R ω p.1 p.2) P →
            (∀ i j, HasLaw (fun ω ↦ R ω i j) μ P) →
            1 - 1 / (n : ℝ) ≤
              P.real {ω | SatisfiesJLGuarantee x ((Real.sqrt k)⁻¹ • R ω) ε} := by
  refine ⟨50, by norm_num, ?_⟩
  intro n d hn2 x ε hε0 hε1
  let thresh : ℝ := 48 * Real.log n / ε ^ 2
  have hlog_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (Real.log_pos one_lt_two) hlog_ge
  have hεsq : ε ^ 2 < 1 := by nlinarith
  have hthresh_pos : 0 < thresh := by dsimp [thresh]; positivity
  let k : ℕ := Nat.ceil thresh
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    have : thresh ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith
  have hk_ge : thresh ≤ (k : ℝ) := Nat.le_ceil thresh
  have hk_le : (k : ℝ) ≤ 50 * Real.log n / ε ^ 2 := by
    have hlt : (k : ℝ) < thresh + 1 := Nat.ceil_lt_add_one hthresh_pos.le
    have h1_le : 1 ≤ 2 * Real.log n / ε ^ 2 := by
      rw [one_le_div (by positivity)]
      nlinarith
    have hadd : 48 * Real.log n / ε ^ 2 + 2 * Real.log n / ε ^ 2 =
        50 * Real.log n / ε ^ 2 := by ring
    dsimp [thresh] at hlt
    linarith
  exact ⟨k, hk_pos, hk_le, fun hμ hindep hlaw ↦
    sparse_jl_of_le x hε0 hε1 hk_ge hμ hindep hlaw⟩

/-- Direct bridge to `CslibFrontier.Probability.JohnsonLindenstrauss` for the finite uniform
`±1` sign-matrix model (`eq:binarycoins`): pairwise squared distances are preserved with
probability at least `1 - n^(-β)` once `k ≥ (4 + 2β) / (ε² / 2 - ε³ / 3) * log n`. -/
theorem sparse_jl_signProjection_bridge {d n k : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : (4 + 2 * β) / (ε ^ 2 / 2 - ε ^ 3 / 3) * Real.log n ≤ k) :
    1 - (n : ℝ) ^ (-β) ≤
      (Finset.dens ({b | ∀ i j, ‖Cslib.Probability.signProjection b (x i - x j)‖ ^ 2 ∈
          Set.Icc ((1 - ε) * ‖x i - x j‖ ^ 2) ((1 + ε) * ‖x i - x j‖ ^ 2)} :
        Finset (Fin k → Fin d → Bool)) : ℝ) :=
  Cslib.Probability.one_sub_rpow_le_dens_forall_norm_signProjection_sq_mem_Icc x hε0
    (by linarith) hk

end Papers.arxiv_2512_23756
