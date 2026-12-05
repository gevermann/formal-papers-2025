module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François-Xavier Briol, Alexandra Gessner,
   Toni Karvonen, Maren Mahsereci, "A Dictionary of Closed-Form Kernel Mean Embeddings",
   arXiv:2504.18830 (v1), https://arxiv.org/abs/2504.18830v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MaternHalfInteger
public import Papers.arxiv_2504_18830.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matérn Kernels and Closed-Form Uniform Mean Embeddings

General Matérn kernels $K^\nu(x, y)$ via `Real.maternProfile`, closed-form half-integer Matérn
kernels $K^{n + 1/2}(x, y)$ ($n \in \mathbb{N}$), explicit specializations for
$\nu \in \{1/2, 3/2, 5/2, 7/2\}$, and their closed-form kernel mean embeddings $K_P$ and double
kernel integrals $K_{PP}$ against one-dimensional uniform measures
`TauCeti.Probability.uniformMeasure` on compact intervals $[a, b]$.

## Main declarations

* `Papers.arxiv_2504_18830.maternKernel`: general Matérn kernel $K^\nu(x, y)$ of order $\nu$
  and length-scale $\ell$ on a seminormed additive commutative group.
* `Papers.arxiv_2504_18830.maternKernel_of_ne`,
  `Papers.arxiv_2504_18830.maternKernel_nat_add_half`,
  `Papers.arxiv_2504_18830.maternKernel_real_nat_add_half`: modified Bessel formula for
  $x \ne y$ and closed-form reduction at half-integer orders $\nu = n + 1/2$.
* `Papers.arxiv_2504_18830.maternHalfIntKernel`: half-integer Matérn kernel $K^{n + 1/2}(x, y)$
  on $\mathbb{R}$.
* `Papers.arxiv_2504_18830.matern12Kernel`, `Papers.arxiv_2504_18830.matern32Kernel`,
  `Papers.arxiv_2504_18830.matern52Kernel`, `Papers.arxiv_2504_18830.matern72Kernel`:
  explicit Matérn kernels of orders $1/2$, $3/2$, $5/2$, and $7/2$.
* `Papers.arxiv_2504_18830.maternHalfIntKernel_mean_uniform`,
  `Papers.arxiv_2504_18830.maternHalfIntKernel_double_uniform`: general half-integer Matérn
  mean embedding and double integral on a compact interval $[a, b]$.
* `Papers.arxiv_2504_18830.matern12Kernel_mean_uniform`,
  `Papers.arxiv_2504_18830.matern32Kernel_mean_uniform`,
  `Papers.arxiv_2504_18830.matern52Kernel_mean_uniform`,
  `Papers.arxiv_2504_18830.matern72Kernel_mean_uniform`,
  `Papers.arxiv_2504_18830.matern12Kernel_double_uniform`,
  `Papers.arxiv_2504_18830.matern32Kernel_double_uniform`,
  `Papers.arxiv_2504_18830.matern52Kernel_double_uniform`,
  `Papers.arxiv_2504_18830.matern72Kernel_double_uniform`: closed-form uniform embeddings and
  double integrals for $\nu \in \{1/2, 3/2, 5/2, 7/2\}$.

## Source correspondence

* Equation `(16)` (`eq:matern-kernel`, `main.tex:293-296`): `maternKernel`, `maternKernel_symm`,
  `maternKernel_of_ne`.
* Equation `(17)` (`main.tex:302`): `maternKernel_nat_add_half`, `maternKernel_real_nat_add_half`,
  `maternHalfIntKernel`.
* Equations `(18)`–`(19)` (`main.tex:306-311`): `matern12Kernel`, `matern32Kernel`,
  `matern52Kernel`, `matern72Kernel`, `maternHalfIntKernel_zero_eq`,
  `maternHalfIntKernel_one_eq`, `maternHalfIntKernel_two_eq`, `maternHalfIntKernel_three_eq`.
* Equations `(20)`–`(21)` (`eq:matern-ginsbourger`, `main.tex:315-321`): `maternScale`,
  `maternGinsbourgerCoeff`, `maternGinsbourgerPolyExp`, `maternHalfIntKernel_mean_uniform`.
* Equation `(22)` (`eq:Kpp_matern_general_uniform`, `main.tex:324-328`):
  `maternLowerIncompleteGammaNat`, `maternHalfIntKernel_double_uniform`.
* Equations `(23)`–`(26)` (`eq:Kp_matern12_uniform`–`eq:Kp_matern72_uniform`, `main.tex:331-353`):
  `matern12Kernel_mean_uniform`, `matern32Kernel_mean_uniform`, `matern52Kernel_mean_uniform`,
  `matern72Kernel_mean_uniform`.
* Equations `(27)`–`(28)` (`eq:Kpp_matern12-52_uniform`, `eq:Kpp_matern32-72_uniform`,
  `main.tex:363-368`): `matern12Kernel_double_uniform`, `matern32Kernel_double_uniform`,
  `matern52Kernel_double_uniform`, `matern72Kernel_double_uniform`.

## Formalization Notes

None.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Real BigOperators

namespace Papers.arxiv_2504_18830

public section

section KernelDefinitions

/-- General Matérn kernel $K^\nu(x, y)$ of smoothness $\nu$ and length-scale $\ell$ on a
seminormed additive commutative group. -/
noncomputable def maternKernel {E : Type*} [SeminormedAddCommGroup E] (ν ℓ : ℝ) (x y : E) : ℝ :=
  Real.maternProfile ν (‖x - y‖ / ℓ)

theorem maternKernel_def {E : Type*} [SeminormedAddCommGroup E] (ν ℓ : ℝ) (x y : E) :
    maternKernel ν ℓ x y = Real.maternProfile ν (‖x - y‖ / ℓ) := by rfl

/-- Diagonal value $K^\nu(x, x) = 1$ of the general Matérn kernel. -/
@[simp]
theorem maternKernel_self {E : Type*} [SeminormedAddCommGroup E] (ν ℓ : ℝ) (x : E) :
    maternKernel ν ℓ x x = 1 := by
  simp [maternKernel_def]

/-- Symmetry $K^\nu(x, y) = K^\nu(y, x)$ of the general Matérn kernel. -/
theorem maternKernel_symm {E : Type*} [SeminormedAddCommGroup E] (ν ℓ : ℝ) (x y : E) :
    maternKernel ν ℓ x y = maternKernel ν ℓ y x := by
  simp only [maternKernel_def, norm_sub_rev]

/-- Explicit modified Bessel representation of `maternKernel` for positive length-scale $\ell > 0$
and distinct points $x \ne y$. -/
theorem maternKernel_of_ne {E : Type*} [NormedAddCommGroup E] (ν : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {x y : E} (hxy : x ≠ y) :
    maternKernel ν ℓ x y =
      let τ := ‖x - y‖ / ℓ
      2 ^ (1 - ν) / Real.Gamma ν * (√(2 * ν) * τ) ^ ν * Real.besselK ν (√(2 * ν) * τ) := by
  have hnorm : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hτ_ne : ‖x - y‖ / ℓ ≠ 0 := div_ne_zero hnorm hℓ.ne'
  have hτ_nonneg : 0 ≤ ‖x - y‖ / ℓ := div_nonneg (norm_nonneg _) hℓ.le
  rw [maternKernel_def, Real.maternProfile_of_ne_zero ν hτ_ne, abs_of_nonneg hτ_nonneg]

/-- Half-integer finite-sum reduction of `maternKernel` at order $\nu = n + 1/2$ for $\ell > 0$. -/
theorem maternKernel_nat_add_half {E : Type*} [SeminormedAddCommGroup E] (n : ℕ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x y : E) :
    maternKernel ((n : ℝ) + 1 / 2) ℓ x y =
      let τ := ‖x - y‖ / ℓ
      Real.exp (-√(2 * (n : ℝ) + 1) * τ) *
        ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (((n + k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
            (2 * √(2 * (n : ℝ) + 1) * τ) ^ (n - k) := by
  have hτ_nonneg : 0 ≤ ‖x - y‖ / ℓ := div_nonneg (norm_nonneg _) hℓ.le
  rw [maternKernel_def, Real.maternProfile_nat_add_half n (‖x - y‖ / ℓ), abs_of_nonneg hτ_nonneg]

/-- Half-integer Matérn kernel $K^{n + 1/2}(x, y)$ on $\mathbb{R}$ with length-scale $\ell$. -/
noncomputable def maternHalfIntKernel (n : ℕ) (ℓ x y : ℝ) : ℝ :=
  let τ := |x - y| / ℓ
  Real.exp (-√(2 * (n : ℝ) + 1) * τ) *
    ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
    ∑ k ∈ Finset.range (n + 1),
      (((n + k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
        (2 * √(2 * (n : ℝ) + 1) * τ) ^ (n - k)

theorem maternHalfIntKernel_def (n : ℕ) (ℓ x y : ℝ) :
    maternHalfIntKernel n ℓ x y =
      let τ := |x - y| / ℓ
      Real.exp (-√(2 * (n : ℝ) + 1) * τ) *
        ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (((n + k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
            (2 * √(2 * (n : ℝ) + 1) * τ) ^ (n - k) := by rfl

/-- Agreement between `maternKernel` on $\mathbb{R}$ at half-integer order $n + 1/2$ and
`maternHalfIntKernel n` for $\ell > 0$. -/
theorem maternKernel_real_nat_add_half (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (x y : ℝ) :
    maternKernel ((n : ℝ) + 1 / 2) ℓ x y = maternHalfIntKernel n ℓ x y := by
  rw [maternKernel_nat_add_half n hℓ x y, maternHalfIntKernel_def, Real.norm_eq_abs]

/-- Symmetry $K^{n + 1/2}(x, y) = K^{n + 1/2}(y, x)$ of the half-integer Matérn kernel. -/
theorem maternHalfIntKernel_symm (n : ℕ) (ℓ x y : ℝ) :
    maternHalfIntKernel n ℓ x y = maternHalfIntKernel n ℓ y x := by
  simp only [maternHalfIntKernel_def, abs_sub_comm]

/-- Matérn kernel $K^{1/2}(x, y) = \exp(-|x - y| / \ell)$ of order $1/2$. -/
noncomputable def matern12Kernel (ℓ x y : ℝ) : ℝ :=
  let τ := |x - y| / ℓ
  Real.exp (-τ)

theorem matern12Kernel_def (ℓ x y : ℝ) :
    matern12Kernel ℓ x y = Real.exp (-(|x - y| / ℓ)) := by rfl

/-- Matérn kernel $K^{3/2}(x, y) = (1 + \sqrt{3}\tau)\exp(-\sqrt{3}\tau)$ of order $3/2$. -/
noncomputable def matern32Kernel (ℓ x y : ℝ) : ℝ :=
  let τ := |x - y| / ℓ
  (1 + √3 * τ) * Real.exp (-√3 * τ)

theorem matern32Kernel_def (ℓ x y : ℝ) :
    matern32Kernel ℓ x y = (1 + √3 * (|x - y| / ℓ)) * Real.exp (-√3 * (|x - y| / ℓ)) := by rfl

/-- Matérn kernel $K^{5/2}(x, y) = (1 + \sqrt{5}\tau + \frac{5}{3}\tau^2)\exp(-\sqrt{5}\tau)$ of
order $5/2$. -/
noncomputable def matern52Kernel (ℓ x y : ℝ) : ℝ :=
  let τ := |x - y| / ℓ
  (1 + √5 * τ + 5 / 3 * τ ^ 2) * Real.exp (-√5 * τ)

theorem matern52Kernel_def (ℓ x y : ℝ) :
    matern52Kernel ℓ x y =
      (1 + √5 * (|x - y| / ℓ) + 5 / 3 * (|x - y| / ℓ) ^ 2) *
        Real.exp (-√5 * (|x - y| / ℓ)) := by rfl

/-- Matérn kernel
$K^{7/2}(x, y) = (1 + \sqrt{7}\tau + \frac{14}{5}\tau^2 + \frac{7^{3/2}}{15}\tau^3)
\exp(-\sqrt{7}\tau)$ of order $7/2$. -/
noncomputable def matern72Kernel (ℓ x y : ℝ) : ℝ :=
  let τ := |x - y| / ℓ
  (1 + √7 * τ + 14 / 5 * τ ^ 2 + (7 : ℝ) ^ ((3 : ℝ) / 2) / 15 * τ ^ 3) *
    Real.exp (-√7 * τ)

theorem matern72Kernel_def (ℓ x y : ℝ) :
    matern72Kernel ℓ x y =
      (1 + √7 * (|x - y| / ℓ) + 14 / 5 * (|x - y| / ℓ) ^ 2 +
          (7 : ℝ) ^ ((3 : ℝ) / 2) / 15 * (|x - y| / ℓ) ^ 3) *
        Real.exp (-√7 * (|x - y| / ℓ)) := by rfl

/-- Specialization of `maternHalfIntKernel` at $n = 0$ to `matern12Kernel`. -/
theorem maternHalfIntKernel_zero_eq (ℓ x y : ℝ) :
    maternHalfIntKernel 0 ℓ x y = matern12Kernel ℓ x y := by
  simp [maternHalfIntKernel_def, matern12Kernel_def]

/-- Specialization of `maternHalfIntKernel` at $n = 1$ to `matern32Kernel`. -/
theorem maternHalfIntKernel_one_eq (ℓ x y : ℝ) :
    maternHalfIntKernel 1 ℓ x y = matern32Kernel ℓ x y := by
  simp only [maternHalfIntKernel_def, matern32Kernel_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]
  ring

/-- Specialization of `maternHalfIntKernel` at $n = 2$ to `matern52Kernel`. -/
theorem maternHalfIntKernel_two_eq (ℓ x y : ℝ) :
    maternHalfIntKernel 2 ℓ x y = matern52Kernel ℓ x y := by
  simp only [maternHalfIntKernel_def, matern52Kernel_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, mul_pow, hsq]
  ring

/-- Specialization of `maternHalfIntKernel` at $n = 3$ to `matern72Kernel`. -/
theorem maternHalfIntKernel_three_eq (ℓ x y : ℝ) :
    maternHalfIntKernel 3 ℓ x y = matern72Kernel ℓ x y := by
  simp only [maternHalfIntKernel_def, matern72Kernel_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]
  have hsq : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hrpow : (7 : ℝ) ^ ((3 : ℝ) / 2) = 7 * √7 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow, mul_pow, mul_pow, mul_pow, mul_pow]
  have hcube : √7 ^ 3 = 7 * √7 := by
    calc
      √7 ^ 3 = √7 ^ 2 * √7 := by ring
      _ = 7 * √7 := by rw [hsq]
  rw [hsq, hcube]
  ring

end KernelDefinitions

section UniformEmbeddings

/-- Scaled length-scale $\alpha_n = \ell / \sqrt{2n + 1}$ for half-integer Matérn kernels. -/
noncomputable def maternScale (n : ℕ) (ℓ : ℝ) : ℝ :=
  ℓ / √(2 * (n : ℝ) + 1)

theorem maternScale_def (n : ℕ) (ℓ : ℝ) :
    maternScale n ℓ = ℓ / √(2 * (n : ℝ) + 1) := by rfl

private lemma maternScale_pos (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < maternScale n ℓ := by
  rw [maternScale_def]
  exact div_pos hℓ (Real.sqrt_pos.mpr (by positivity))

/-- Ginsbourger polynomial coefficient
$c_{n,m} = \frac{1}{m!} \sum_{i=0}^{n-m} \frac{(n+i)!}{i!} 2^{n-i}$. -/
noncomputable def maternGinsbourgerCoeff (n m : ℕ) : ℝ :=
  ((m.factorial : ℝ))⁻¹ *
    ∑ i ∈ Finset.range (n - m + 1),
      (((n + i).factorial : ℝ) / (i.factorial : ℝ)) * (2 : ℝ) ^ (n - i)

theorem maternGinsbourgerCoeff_def (n m : ℕ) :
    maternGinsbourgerCoeff n m =
      ((m.factorial : ℝ))⁻¹ *
        ∑ i ∈ Finset.range (n - m + 1),
          (((n + i).factorial : ℝ) / (i.factorial : ℝ)) * (2 : ℝ) ^ (n - i) := by rfl

/-- Ginsbourger exponential-polynomial factor $Q_n(z) = e^{-z} \sum_{m=0}^n c_{n,m} z^m$. -/
noncomputable def maternGinsbourgerPolyExp (n : ℕ) (z : ℝ) : ℝ :=
  Real.exp (-z) * ∑ m ∈ Finset.range (n + 1), maternGinsbourgerCoeff n m * z ^ m

theorem maternGinsbourgerPolyExp_def (n : ℕ) (z : ℝ) :
    maternGinsbourgerPolyExp n z =
      Real.exp (-z) * ∑ m ∈ Finset.range (n + 1), maternGinsbourgerCoeff n m * z ^ m := by rfl

/-- Lower incomplete gamma value at integer order $m + 1$:
$\gamma_{m+1}(z) = m! \bigl[1 - e^{-z} \sum_{i=0}^m \frac{z^i}{i!}\bigr]$. -/
noncomputable def maternLowerIncompleteGammaNat (m : ℕ) (z : ℝ) : ℝ :=
  (m.factorial : ℝ) *
    (1 - Real.exp (-z) * ∑ i ∈ Finset.range (m + 1), ((i.factorial : ℝ))⁻¹ * z ^ i)

theorem maternLowerIncompleteGammaNat_def (m : ℕ) (z : ℝ) :
    maternLowerIncompleteGammaNat m z =
      (m.factorial : ℝ) *
        (1 - Real.exp (-z) * ∑ i ∈ Finset.range (m + 1), ((i.factorial : ℝ))⁻¹ * z ^ i) := by rfl

private lemma hasDerivAt_taylorExpPoly (m : ℕ) (t : ℝ) :
    HasDerivAt
      (fun u ↦ -(m.factorial : ℝ) * Real.exp (-u) *
        ∑ i ∈ Finset.range (m + 1), ((i.factorial : ℝ))⁻¹ * u ^ i)
      (t ^ m * Real.exp (-t)) t := by
  induction m with
  | zero =>
    have heq :
        (fun u : ℝ ↦ -((0 : ℕ).factorial : ℝ) * Real.exp (-u) *
          ∑ i ∈ Finset.range (0 + 1), ((i.factorial : ℝ))⁻¹ * u ^ i) =
        fun u : ℝ ↦ -Real.exp (-u) := by
      ext u
      simp
    rw [heq]
    have h1 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (-(Real.exp (-t) * (-1))) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
    refine h1.congr_deriv ?_
    ring
  | succ m ih =>
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
    have heq :
        (fun u ↦ -((m + 1).factorial : ℝ) * Real.exp (-u) *
          ∑ i ∈ Finset.range (m + 2), ((i.factorial : ℝ))⁻¹ * u ^ i) =
        fun u ↦ (m + 1 : ℝ) *
          (-(m.factorial : ℝ) * Real.exp (-u) *
            ∑ i ∈ Finset.range (m + 1), ((i.factorial : ℝ))⁻¹ * u ^ i) -
          Real.exp (-u) * u ^ (m + 1) := by
      ext u
      rw [Finset.sum_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    rw [heq]
    have hpow : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) * u ^ (m + 1))
        ((Real.exp (-t) * (-1)) * t ^ (m + 1) + Real.exp (-t) * ((m + 1 : ℝ) * t ^ m)) t := by
      have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ (m + 1)) ((m + 1 : ℝ) * t ^ m) t := by
        simpa [Nat.add_sub_cancel] using hasDerivAt_pow (m + 1) t
      exact he.fun_mul hp
    refine ((ih.const_mul (m + 1 : ℝ)).sub hpow).congr_deriv ?_
    ring

private lemma integral_pow_mul_exp_neg (m : ℕ) (z : ℝ) :
    ∫ t in (0 : ℝ)..z, t ^ m * Real.exp (-t) = maternLowerIncompleteGammaNat m z := by
  have hcont : Continuous (fun t : ℝ ↦ t ^ m * Real.exp (-t)) :=
    (continuous_pow m).mul (Real.continuous_exp.comp continuous_neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_taylorExpPoly m t) (hcont.intervalIntegrable 0 z)]
  have hsum0 : ∑ i ∈ Finset.range (m + 1), ((i.factorial : ℝ))⁻¹ * (0 : ℝ) ^ i = 1 := by
    rw [Finset.sum_range_succ']
    simp
  rw [maternLowerIncompleteGammaNat_def, neg_zero, Real.exp_zero, hsum0]
  ring

private lemma sum_ginsbourger_kernel_integral (n : ℕ) (z : ℝ) :
    (∑ k ∈ Finset.range (n + 1),
      (((n + k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
        (2 : ℝ) ^ (n - k) * ∫ u in (0 : ℝ)..z, u ^ (n - k) * Real.exp (-u)) =
      maternGinsbourgerCoeff n 0 - maternGinsbourgerPolyExp n z := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (((n + k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
        (2 : ℝ) ^ (n - k) * ∫ u in (0 : ℝ)..z, u ^ (n - k) * Real.exp (-u) =
      (((n + k).factorial : ℝ) / (k.factorial : ℝ)) * (2 : ℝ) ^ (n - k) -
        Real.exp (-z) * ∑ m ∈ Finset.range (n - k + 1),
          (((n + k).factorial : ℝ) / (k.factorial : ℝ)) * (2 : ℝ) ^ (n - k) *
            (((m.factorial : ℝ))⁻¹ * z ^ m) := by
    intro k _
    rw [integral_pow_mul_exp_neg, maternLowerIncompleteGammaNat_def]
    have hfac : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hdiv : (((n + k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
        (2 : ℝ) ^ (n - k) * ((n - k).factorial : ℝ) =
        (((n + k).factorial : ℝ) / (k.factorial : ℝ)) * (2 : ℝ) ^ (n - k) := by
      field_simp
    calc
      (((n + k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
          (2 : ℝ) ^ (n - k) * (((n - k).factorial : ℝ) *
            (1 - Real.exp (-z) * ∑ i ∈ Finset.range (n - k + 1),
              ((i.factorial : ℝ))⁻¹ * z ^ i)) =
          ((((n + k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
            (2 : ℝ) ^ (n - k) * ((n - k).factorial : ℝ)) *
            (1 - Real.exp (-z) * ∑ i ∈ Finset.range (n - k + 1),
              ((i.factorial : ℝ))⁻¹ * z ^ i) := by ring
      _ = (((n + k).factorial : ℝ) / (k.factorial : ℝ)) * (2 : ℝ) ^ (n - k) *
            (1 - Real.exp (-z) * ∑ i ∈ Finset.range (n - k + 1),
              ((i.factorial : ℝ))⁻¹ * z ^ i) := by rw [hdiv]
      _ = (((n + k).factorial : ℝ) / (k.factorial : ℝ)) * (2 : ℝ) ^ (n - k) -
            Real.exp (-z) * ∑ m ∈ Finset.range (n - k + 1),
              (((n + k).factorial : ℝ) / (k.factorial : ℝ)) * (2 : ℝ) ^ (n - k) *
                (((m.factorial : ℝ))⁻¹ * z ^ m) := by
            rw [mul_sub, mul_one, Finset.mul_sum]
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hc0 : (∑ k ∈ Finset.range (n + 1),
      (((n + k).factorial : ℝ) / (k.factorial : ℝ)) * (2 : ℝ) ^ (n - k)) =
      maternGinsbourgerCoeff n 0 := by
    simp [maternGinsbourgerCoeff_def]
  rw [hc0, maternGinsbourgerPolyExp_def]
  congr 2
  let f : ℕ → ℕ → ℝ := fun k m ↦
    (((n + k).factorial : ℝ) / (k.factorial : ℝ)) * (2 : ℝ) ^ (n - k) *
      (((m.factorial : ℝ))⁻¹ * z ^ m)
  have h1 : (∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - k + 1), f k m) =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        if k + m ≤ n then f k m else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext m
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have h2 : (∑ m ∈ Finset.range (n + 1), maternGinsbourgerCoeff n m * z ^ m) =
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        if k + m ≤ n then f k m else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [maternGinsbourgerCoeff_def, mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun k _ ↦ ?_)
    · ext k
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    · dsimp [f]
      ring
  rw [h1, h2, Finset.sum_comm]

private lemma integral_maternHalfIntKernel_interval (n : ℕ) {ℓ a b x : ℝ}
    (hℓ : 0 < ℓ) (hx : x ∈ Set.Icc a b) :
    ∫ y in a..b, maternHalfIntKernel n ℓ x y =
      maternScale n ℓ * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
        (2 * maternGinsbourgerCoeff n 0 -
          maternGinsbourgerPolyExp n ((x - a) / maternScale n ℓ) -
          maternGinsbourgerPolyExp n ((b - x) / maternScale n ℓ)) := by
  let α := maternScale n ℓ
  have hα : 0 < α := maternScale_pos n hℓ
  have hsqrt_pos : 0 < √(2 * (n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  let c : ℝ := (n.factorial : ℝ) / ((2 * n).factorial : ℝ)
  let g : ℝ → ℝ := fun u ↦
    Real.exp (-u) * ∑ k ∈ Finset.range (n + 1),
      (((n + k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
        (2 : ℝ) ^ (n - k) * u ^ (n - k)
  have hcont_g : Continuous g := by
    dsimp only [g]
    fun_prop
  have hkernel : ∀ y : ℝ, maternHalfIntKernel n ℓ x y = c * g (|x - y| / α) := by
    intro y
    rw [maternHalfIntKernel_def]
    have hτ : √(2 * (n : ℝ) + 1) * (|x - y| / ℓ) = |x - y| / α := by
      dsimp [α]
      rw [maternScale_def]
      field_simp
    have hτ1 : -√(2 * (n : ℝ) + 1) * (|x - y| / ℓ) = -(|x - y| / α) := by
      rw [← hτ]; ring
    have hτ2 : 2 * √(2 * (n : ℝ) + 1) * (|x - y| / ℓ) = 2 * (|x - y| / α) := by
      rw [← hτ]; ring
    dsimp [c, g]
    rw [hτ1, mul_assoc, mul_left_comm (Real.exp (-(|x - y| / α))) c]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hτ2, mul_pow]
    ring
  have hcont_K : Continuous (fun y ↦ maternHalfIntKernel n ℓ x y) := by
    have heq : (fun y ↦ maternHalfIntKernel n ℓ x y) = fun y ↦ c * g (|x - y| / α) :=
      funext hkernel
    rw [heq]
    exact continuous_const.mul
      (hcont_g.comp ((continuous_abs.comp (continuous_const.sub continuous_id)).div_const α))
  have hsplit : ∫ y in a..b, maternHalfIntKernel n ℓ x y =
      (∫ y in a..x, maternHalfIntKernel n ℓ x y) + (∫ y in x..b, maternHalfIntKernel n ℓ x y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_K.intervalIntegrable a x) (hcont_K.intervalIntegrable x b)).symm
  have hint_g : ∀ z : ℝ,
      ∫ u in (0 : ℝ)..z, g u = maternGinsbourgerCoeff n 0 - maternGinsbourgerPolyExp n z := by
    intro z
    dsimp [g]
    have hcomm : (∫ u in (0 : ℝ)..z,
        Real.exp (-u) * ∑ k ∈ Finset.range (n + 1),
          (((n + k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
            (2 : ℝ) ^ (n - k) * u ^ (n - k)) =
        ∫ u in (0 : ℝ)..z, ∑ k ∈ Finset.range (n + 1),
          (((n + k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
            (2 : ℝ) ^ (n - k) * (u ^ (n - k) * Real.exp (-u)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcomm, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      exact sum_ginsbourger_kernel_integral n z
    · intro k _
      exact (continuous_const.mul
        ((continuous_pow (n - k)).mul
          (Real.continuous_exp.comp continuous_neg))).intervalIntegrable 0 z
  have hleft : ∫ y in a..x, maternHalfIntKernel n ℓ x y =
      c * α * (maternGinsbourgerCoeff n 0 - maternGinsbourgerPolyExp n ((x - a) / α)) := by
    have hcongr : ∫ y in a..x, maternHalfIntKernel n ℓ x y =
        c * ∫ y in a..x, g ((x - y) * α⁻¹) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx.1] at hy
      rw [hkernel y, abs_of_nonneg (sub_nonneg.mpr hy.2), div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u ↦ g (u * α⁻¹)) x, sub_self,
      intervalIntegral.integral_comp_mul_right g (inv_ne_zero hα.ne'), zero_mul, inv_inv,
      ← div_eq_mul_inv, hint_g]
    simp only [smul_eq_mul]
    ring
  have hright : ∫ y in x..b, maternHalfIntKernel n ℓ x y =
      c * α * (maternGinsbourgerCoeff n 0 - maternGinsbourgerPolyExp n ((b - x) / α)) := by
    have hcongr : ∫ y in x..b, maternHalfIntKernel n ℓ x y =
        c * ∫ y in x..b, g ((y - x) * α⁻¹) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx.2] at hy
      rw [hkernel y, abs_of_nonpos (sub_nonpos.mpr hy.1), neg_sub, div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u ↦ g (u * α⁻¹)) x, sub_self,
      intervalIntegral.integral_comp_mul_right g (inv_ne_zero hα.ne'), zero_mul, inv_inv,
      ← div_eq_mul_inv, hint_g]
    simp only [smul_eq_mul]
    ring
  rw [hsplit, hleft, hright]
  dsimp [c, α]
  ring

/-- Closed-form kernel mean embedding of the half-integer Matérn kernel $K^{n + 1/2}$ against
the uniform measure on $[a, b]$ for $x \in [a, b]$. -/
theorem maternHalfIntKernel_mean_uniform (n : ℕ) {ℓ a b x : ℝ}
    (hℓ : 0 < ℓ) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    kernelMeanEmbedding (maternHalfIntKernel n ℓ) (TauCeti.Probability.uniformMeasure a b) x =
      (maternScale n ℓ / (b - a)) * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
        (2 * maternGinsbourgerCoeff n 0 -
          maternGinsbourgerPolyExp n ((x - a) / maternScale n ℓ) -
          maternGinsbourgerPolyExp n ((b - x) / maternScale n ℓ)) := by
  rw [kernelMeanEmbedding_def, TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul,
    integral_maternHalfIntKernel_interval n hℓ hx]
  ring

/-- Closed-form double kernel integral of the half-integer Matérn kernel $K^{n + 1/2}$ against
the uniform measure on $[a, b]$. -/
theorem maternHalfIntKernel_double_uniform (n : ℕ) {ℓ a b : ℝ}
    (hℓ : 0 < ℓ) (hab : a < b) :
    kernelDoubleIntegral (maternHalfIntKernel n ℓ)
        (TauCeti.Probability.uniformMeasure a b) (TauCeti.Probability.uniformMeasure a b) =
      (2 * maternScale n ℓ ^ 2 / (b - a) ^ 2) *
        ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
        (((b - a) / maternScale n ℓ) * maternGinsbourgerCoeff n 0 -
          ∑ m ∈ Finset.range (n + 1),
            maternGinsbourgerCoeff n m *
              maternLowerIncompleteGammaNat m ((b - a) / maternScale n ℓ)) := by
  let α := maternScale n ℓ
  have hα : 0 < α := maternScale_pos n hℓ
  have hr : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [kernelDoubleIntegral_def, TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul]
  have hcongr : ∫ x in a..b,
      kernelMeanEmbedding (maternHalfIntKernel n ℓ) (TauCeti.Probability.uniformMeasure a b) x =
      ∫ x in a..b,
        (α / (b - a)) * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
          (2 * maternGinsbourgerCoeff n 0 -
            maternGinsbourgerPolyExp n ((x - a) * α⁻¹) -
            maternGinsbourgerPolyExp n ((b - x) * α⁻¹)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hx
    rw [maternHalfIntKernel_mean_uniform n hℓ hab hx]
    simp only [α, div_eq_mul_inv]
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hcontQ : Continuous (maternGinsbourgerPolyExp n) := by
    have heq : maternGinsbourgerPolyExp n =
        fun z ↦ Real.exp (-z) * ∑ m ∈ Finset.range (n + 1), maternGinsbourgerCoeff n m * z ^ m :=
      funext (maternGinsbourgerPolyExp_def n)
    rw [heq]
    fun_prop
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ 2 * maternGinsbourgerCoeff n 0) volume a b :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x ↦ maternGinsbourgerPolyExp n ((x - a) * α⁻¹)) volume a b :=
    (hcontQ.comp ((continuous_id.sub continuous_const).mul continuous_const)).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun x ↦ maternGinsbourgerPolyExp n ((b - x) * α⁻¹)) volume a b :=
    (hcontQ.comp ((continuous_const.sub continuous_id).mul continuous_const)).intervalIntegrable a b
  rw [intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_comp_sub_right (fun u ↦ maternGinsbourgerPolyExp n (u * α⁻¹)) a,
    sub_self,
    intervalIntegral.integral_comp_mul_right (maternGinsbourgerPolyExp n) (inv_ne_zero hα.ne'),
    zero_mul, inv_inv,
    intervalIntegral.integral_comp_sub_left (fun u ↦ maternGinsbourgerPolyExp n (u * α⁻¹)) b,
    sub_self,
    intervalIntegral.integral_comp_mul_right (maternGinsbourgerPolyExp n) (inv_ne_zero hα.ne'),
    zero_mul, inv_inv]
  have hintQ : ∫ t in (0 : ℝ)..((b - a) * α⁻¹), maternGinsbourgerPolyExp n t =
      ∑ m ∈ Finset.range (n + 1),
        maternGinsbourgerCoeff n m * maternLowerIncompleteGammaNat m ((b - a) / α) := by
    rw [show (fun t ↦ maternGinsbourgerPolyExp n t) =
        fun t ↦ Real.exp (-t) * ∑ m ∈ Finset.range (n + 1), maternGinsbourgerCoeff n m * t ^ m from
      funext (maternGinsbourgerPolyExp_def n)]
    have hcomm : (∫ t in (0 : ℝ)..((b - a) * α⁻¹),
        Real.exp (-t) * ∑ m ∈ Finset.range (n + 1), maternGinsbourgerCoeff n m * t ^ m) =
        ∫ t in (0 : ℝ)..((b - a) * α⁻¹), ∑ m ∈ Finset.range (n + 1),
          maternGinsbourgerCoeff n m * (t ^ m * Real.exp (-t)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcomm, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow_mul_exp_neg, div_eq_mul_inv]
    · intro m _
      exact (continuous_const.mul
        ((continuous_pow m).mul
          (Real.continuous_exp.comp continuous_neg))).intervalIntegrable 0 ((b - a) * α⁻¹)
  rw [hintQ]
  simp only [smul_eq_mul]
  dsimp [α]
  have hα_ne : maternScale n ℓ ≠ 0 := hα.ne'
  field_simp
  ring

/-- Closed-form kernel mean embedding of `matern12Kernel` against
`TauCeti.Probability.uniformMeasure a b`. -/
theorem matern12Kernel_mean_uniform {ℓ a b x : ℝ}
    (hℓ : 0 < ℓ) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    kernelMeanEmbedding (matern12Kernel ℓ) (TauCeti.Probability.uniformMeasure a b) x =
      let d₀ (u v : ℝ) := (u - v) / maternScale 0 ℓ
      let ρ₀ := (b - a) / maternScale 0 ℓ
      (1 / ρ₀) * (2 - Real.exp (d₀ a x) - Real.exp (d₀ x b)) := by
  have hk : matern12Kernel ℓ = maternHalfIntKernel 0 ℓ :=
    funext fun u ↦ funext fun v ↦ (maternHalfIntKernel_zero_eq ℓ u v).symm
  rw [hk, maternHalfIntKernel_mean_uniform 0 hℓ hab hx]
  simp only [maternGinsbourgerPolyExp_def, maternGinsbourgerCoeff_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]
  have hneg1 : -((x - a) / maternScale 0 ℓ) = (a - x) / maternScale 0 ℓ := by ring
  have hneg2 : -((b - x) / maternScale 0 ℓ) = (x - b) / maternScale 0 ℓ := by ring
  rw [hneg1, hneg2]
  exact Or.inl (by ring)

/-- Closed-form kernel mean embedding of `matern32Kernel` against
`TauCeti.Probability.uniformMeasure a b`. -/
theorem matern32Kernel_mean_uniform {ℓ a b x : ℝ}
    (hℓ : 0 < ℓ) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    kernelMeanEmbedding (matern32Kernel ℓ) (TauCeti.Probability.uniformMeasure a b) x =
      let d₁ (u v : ℝ) := (u - v) / maternScale 1 ℓ
      let ρ₁ := (b - a) / maternScale 1 ℓ
      (1 / ρ₁) *
        (4 - Real.exp (d₁ x b) * (2 - d₁ x b) - Real.exp (d₁ a x) * (2 - d₁ a x)) := by
  have hk : matern32Kernel ℓ = maternHalfIntKernel 1 ℓ :=
    funext fun u ↦ funext fun v ↦ (maternHalfIntKernel_one_eq ℓ u v).symm
  rw [hk, maternHalfIntKernel_mean_uniform 1 hℓ hab hx]
  simp only [maternGinsbourgerPolyExp_def, maternGinsbourgerCoeff_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]
  have hneg1 : -((x - a) / maternScale 1 ℓ) = (a - x) / maternScale 1 ℓ := by ring
  have hneg2 : -((b - x) / maternScale 1 ℓ) = (x - b) / maternScale 1 ℓ := by ring
  rw [hneg1, hneg2]
  ring

/-- Closed-form kernel mean embedding of `matern52Kernel` against
`TauCeti.Probability.uniformMeasure a b`. -/
theorem matern52Kernel_mean_uniform {ℓ a b x : ℝ}
    (hℓ : 0 < ℓ) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    kernelMeanEmbedding (matern52Kernel ℓ) (TauCeti.Probability.uniformMeasure a b) x =
      let d₂ (u v : ℝ) := (u - v) / maternScale 2 ℓ
      let ρ₂ := (b - a) / maternScale 2 ℓ
      (1 / (3 * ρ₂)) *
        (16 - Real.exp (d₂ x b) * (8 - 5 * d₂ x b + d₂ x b ^ 2) -
          Real.exp (d₂ a x) * (8 - 5 * d₂ a x + d₂ a x ^ 2)) := by
  have hk : matern52Kernel ℓ = maternHalfIntKernel 2 ℓ :=
    funext fun u ↦ funext fun v ↦ (maternHalfIntKernel_two_eq ℓ u v).symm
  rw [hk, maternHalfIntKernel_mean_uniform 2 hℓ hab hx]
  simp only [maternGinsbourgerPolyExp_def, maternGinsbourgerCoeff_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]
  have hneg1 : -((x - a) / maternScale 2 ℓ) = (a - x) / maternScale 2 ℓ := by ring
  have hneg2 : -((b - x) / maternScale 2 ℓ) = (x - b) / maternScale 2 ℓ := by ring
  rw [hneg1, hneg2]
  ring

/-- Closed-form kernel mean embedding of `matern72Kernel` against
`TauCeti.Probability.uniformMeasure a b`. -/
theorem matern72Kernel_mean_uniform {ℓ a b x : ℝ}
    (hℓ : 0 < ℓ) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    kernelMeanEmbedding (matern72Kernel ℓ) (TauCeti.Probability.uniformMeasure a b) x =
      let d₃ (u v : ℝ) := (u - v) / maternScale 3 ℓ
      let ρ₃ := (b - a) / maternScale 3 ℓ
      (1 / (15 * ρ₃)) *
        (96 - Real.exp (d₃ x b) * (48 - 33 * d₃ x b + 9 * d₃ x b ^ 2 - d₃ x b ^ 3) -
          Real.exp (d₃ a x) * (48 - 33 * d₃ a x + 9 * d₃ a x ^ 2 - d₃ a x ^ 3)) := by
  have hk : matern72Kernel ℓ = maternHalfIntKernel 3 ℓ :=
    funext fun u ↦ funext fun v ↦ (maternHalfIntKernel_three_eq ℓ u v).symm
  rw [hk, maternHalfIntKernel_mean_uniform 3 hℓ hab hx]
  simp only [maternGinsbourgerPolyExp_def, maternGinsbourgerCoeff_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]
  have hneg1 : -((x - a) / maternScale 3 ℓ) = (a - x) / maternScale 3 ℓ := by ring
  have hneg2 : -((b - x) / maternScale 3 ℓ) = (x - b) / maternScale 3 ℓ := by ring
  rw [hneg1, hneg2]
  ring

/-- Closed-form double integral of `matern12Kernel` against
`TauCeti.Probability.uniformMeasure a b`. -/
theorem matern12Kernel_double_uniform {ℓ a b : ℝ} (hℓ : 0 < ℓ) (hab : a < b) :
    kernelDoubleIntegral (matern12Kernel ℓ)
        (TauCeti.Probability.uniformMeasure a b) (TauCeti.Probability.uniformMeasure a b) =
      let ρ₀ := (b - a) / maternScale 0 ℓ
      (2 / ρ₀ ^ 2) * (ρ₀ - 1 + Real.exp (-ρ₀)) := by
  have hk : matern12Kernel ℓ = maternHalfIntKernel 0 ℓ :=
    funext fun u ↦ funext fun v ↦ (maternHalfIntKernel_zero_eq ℓ u v).symm
  rw [hk, maternHalfIntKernel_double_uniform 0 hℓ hab]
  simp only [maternLowerIncompleteGammaNat_def, maternGinsbourgerCoeff_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]
  rw [div_pow, div_div_eq_mul_div]
  ring

/-- Closed-form double integral of `matern32Kernel` against
`TauCeti.Probability.uniformMeasure a b`. -/
theorem matern32Kernel_double_uniform {ℓ a b : ℝ} (hℓ : 0 < ℓ) (hab : a < b) :
    kernelDoubleIntegral (matern32Kernel ℓ)
        (TauCeti.Probability.uniformMeasure a b) (TauCeti.Probability.uniformMeasure a b) =
      let ρ₁ := (b - a) / maternScale 1 ℓ
      (2 / ρ₁ ^ 2) * (2 * ρ₁ - 3 + Real.exp (-ρ₁) * (ρ₁ + 3)) := by
  have hk : matern32Kernel ℓ = maternHalfIntKernel 1 ℓ :=
    funext fun u ↦ funext fun v ↦ (maternHalfIntKernel_one_eq ℓ u v).symm
  rw [hk, maternHalfIntKernel_double_uniform 1 hℓ hab]
  simp only [maternLowerIncompleteGammaNat_def, maternGinsbourgerCoeff_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]
  rw [div_pow, div_div_eq_mul_div]
  ring

/-- Closed-form double integral of `matern52Kernel` against
`TauCeti.Probability.uniformMeasure a b`. -/
theorem matern52Kernel_double_uniform {ℓ a b : ℝ} (hℓ : 0 < ℓ) (hab : a < b) :
    kernelDoubleIntegral (matern52Kernel ℓ)
        (TauCeti.Probability.uniformMeasure a b) (TauCeti.Probability.uniformMeasure a b) =
      let ρ₂ := (b - a) / maternScale 2 ℓ
      (2 / (3 * ρ₂ ^ 2)) * (8 * ρ₂ - 15 + Real.exp (-ρ₂) * (ρ₂ ^ 2 + 7 * ρ₂ + 15)) := by
  have hk : matern52Kernel ℓ = maternHalfIntKernel 2 ℓ :=
    funext fun u ↦ funext fun v ↦ (maternHalfIntKernel_two_eq ℓ u v).symm
  rw [hk, maternHalfIntKernel_double_uniform 2 hℓ hab]
  simp only [maternLowerIncompleteGammaNat_def, maternGinsbourgerCoeff_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]
  rw [div_pow, div_eq_mul_inv (2 : ℝ) (3 * ((b - a) ^ 2 / maternScale 2 ℓ ^ 2)), mul_inv, inv_div]
  ring

/-- Closed-form double integral of `matern72Kernel` against
`TauCeti.Probability.uniformMeasure a b`. -/
theorem matern72Kernel_double_uniform {ℓ a b : ℝ} (hℓ : 0 < ℓ) (hab : a < b) :
    kernelDoubleIntegral (matern72Kernel ℓ)
        (TauCeti.Probability.uniformMeasure a b) (TauCeti.Probability.uniformMeasure a b) =
      let ρ₃ := (b - a) / maternScale 3 ℓ
      (2 / (15 * ρ₃ ^ 2)) *
        (3 * (16 * ρ₃ - 35) + Real.exp (-ρ₃) * (ρ₃ ^ 3 + 12 * ρ₃ ^ 2 + 57 * ρ₃ + 105)) := by
  have hk : matern72Kernel ℓ = maternHalfIntKernel 3 ℓ :=
    funext fun u ↦ funext fun v ↦ (maternHalfIntKernel_three_eq ℓ u v).symm
  rw [hk, maternHalfIntKernel_double_uniform 3 hℓ hab]
  simp only [maternLowerIncompleteGammaNat_def, maternGinsbourgerCoeff_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.factorial]
  rw [div_pow, div_eq_mul_inv (2 : ℝ) (15 * ((b - a) ^ 2 / maternScale 3 ℓ ^ 2)), mul_inv, inv_div]
  ring

end UniformEmbeddings

end

end Papers.arxiv_2504_18830
