module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Kyselov, "Error Analysis of
   Truncation Legendre Method for Solving Numerical Differentiation", arXiv:2506.11529,
   https://arxiv.org/abs/2506.11529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.Approximation.HpProjector
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Core Definitions for Truncation Legendre Numerical Differentiation

Defines the $L^2([-1, 1])$-orthonormal Legendre polynomials $\varphi_k$, Fourier–Legendre
coefficients, the $\ell_p$ sequence perturbation model, weighted Wiener spaces and balls
$W_s^\mu$, and the truncated Legendre differentiation operator $\mathcal{D}_N^{(r)}$ on
$[-1, 1]$.

## Main declarations

* `Papers.arxiv_2506_11529.intervalMeasure`: Lebesgue measure restricted to $[-1, 1]$.
* `Papers.arxiv_2506_11529.orthonormalLegendre`: $k$-th orthonormal Legendre polynomial
  $\varphi_k(t) = \sqrt{k + 1/2}\, P_k(t)$ on $[-1, 1]$.
* `Papers.arxiv_2506_11529.fourierLegendreCoeff`: Fourier–Legendre inner product
  $\langle f, \varphi_k \rangle = \int_{-1}^1 f(t) \varphi_k(t)\, dt$.
* `Papers.arxiv_2506_11529.MemWeightedWiener`, `Papers.arxiv_2506_11529.weightedWienerNorm`,
  `Papers.arxiv_2506_11529.MemWeightedWienerBall`: weighted Wiener space $W_s^\mu$ and its
  unit ball.
* `Papers.arxiv_2506_11529.truncationLegendreDeriv`,
  `Papers.arxiv_2506_11529.truncationLegendreDerivExact`: truncation numerical differentiation
  operator $\mathcal{D}_N^{(r)}$.
* `Papers.arxiv_2506_11529.PerturbationBound`: $\ell_p$ perturbation condition
  $\Vert \overline{\xi} \Vert_{\ell_p} \le \delta$.

## Source correspondence

* `Legandre_Kyselov_fin.tex`: Section 1 (lines 108–189, equations
  `\label{perturbation2}`) and Section 2 (lines 191–195, equation `\label{ModVer}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Polynomial Real Topology ENNReal

namespace Papers.arxiv_2506_11529

/-- Lebesgue measure restricted to the compact interval $[-1, 1]$. -/
abbrev intervalMeasure : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)

/-- The `intervalMeasure` of `Set.univ` is finite (`2`), making it a finite measure. -/
theorem isFiniteMeasure_intervalMeasure : IsFiniteMeasure intervalMeasure := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Two functions agreeing `volume`-a.e. on `(-1, 1)` agree `intervalMeasure`-a.e. -/
theorem ae_intervalMeasure_of_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] g) :
    f =ᵐ[intervalMeasure] g := by
  have hcongr : intervalMeasure = volume.restrict (Set.Ioo (-1 : ℝ) 1) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  rwa [hcongr]

/-- The $k$-th $L^2([-1, 1])$-orthonormal Legendre polynomial
$\varphi_k(t) = \sqrt{k + 1/2}\, P_k(t)$. -/
@[expose] def orthonormalLegendre (k : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt ((k : ℝ) + 1 / 2)) * Polynomial.legendre k

/-- Definitional unfolding of `orthonormalLegendre`. -/
lemma orthonormalLegendre_def (k : ℕ) :
    orthonormalLegendre k = Polynomial.C (Real.sqrt ((k : ℝ) + 1 / 2)) * Polynomial.legendre k :=
  rfl

/-- Pointwise evaluation of `orthonormalLegendre k`. -/
@[simp, grind =]
theorem orthonormalLegendre_eval (k : ℕ) (t : ℝ) :
    (orthonormalLegendre k).eval t =
      Real.sqrt ((k : ℝ) + 1 / 2) * (Polynomial.legendre k).eval t := by
  simp [orthonormalLegendre_def]

/-- The $0$-th orthonormal Legendre polynomial is the constant $\sqrt{1/2}$. -/
@[simp, grind =]
theorem orthonormalLegendre_zero :
    orthonormalLegendre 0 = Polynomial.C (Real.sqrt (1 / 2 : ℝ)) := by
  simp [orthonormalLegendre_def]

/-- Boundary evaluation $\varphi_k(1) = \sqrt{k + 1/2}$. -/
theorem orthonormalLegendre_eval_one (k : ℕ) :
    (orthonormalLegendre k).eval 1 = Real.sqrt ((k : ℝ) + 1 / 2) := by
  rw [orthonormalLegendre_eval, Polynomial.legendre_eval_one, mul_one]

/-- Every `orthonormalLegendre k` is nonzero. -/
@[simp]
theorem orthonormalLegendre_ne_zero (k : ℕ) : orthonormalLegendre k ≠ 0 := by
  rw [orthonormalLegendre_def]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    (Polynomial.legendre_ne_zero k)

/-- The natural degree of `orthonormalLegendre k` equals `k`. -/
@[simp]
theorem natDegree_orthonormalLegendre (k : ℕ) : (orthonormalLegendre k).natDegree = k := by
  rw [orthonormalLegendre_def,
    Polynomial.natDegree_C_mul (Real.sqrt_pos.mpr (by positivity)).ne',
    Polynomial.natDegree_legendre]

/-- Pointwise uniform bound $\lvert \varphi_k(t) \rvert \le \sqrt{k + 1/2}$ for $t \in [-1, 1]$. -/
theorem abs_orthonormalLegendre_eval_le (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(orthonormalLegendre k).eval t| ≤ Real.sqrt ((k : ℝ) + 1 / 2) := by
  rw [orthonormalLegendre_eval, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Polynomial.abs_legendre_eval_le_one k ht)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

/-- Restriction of `orthonormalLegendre k` to `Set.Icc (-1) 1` as a `ContinuousMap`. -/
@[expose] def orthonormalLegendreContinuousMap (k : ℕ) : C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun x := (orthonormalLegendre k).eval x.1
  continuous_toFun := (orthonormalLegendre k).continuous.comp continuous_subtype_val

/-- Pointwise evaluation of `orthonormalLegendreContinuousMap k`. -/
@[simp, grind =]
theorem orthonormalLegendreContinuousMap_apply (k : ℕ) (x : Set.Icc (-1 : ℝ) 1) :
    orthonormalLegendreContinuousMap k x = (orthonormalLegendre k).eval x.1 := rfl

/-- The supremum norm on $[-1, 1]$ of $\varphi_k$ equals $\sqrt{k + 1/2}$. -/
theorem norm_orthonormalLegendreContinuousMap (k : ℕ) :
    ‖orthonormalLegendreContinuousMap k‖ = Real.sqrt ((k : ℝ) + 1 / 2) := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
    intro x
    rw [Real.norm_eq_abs, orthonormalLegendreContinuousMap_apply]
    exact abs_orthonormalLegendre_eval_le k x.2
  · have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hle := ContinuousMap.norm_coe_le_norm (orthonormalLegendreContinuousMap k) ⟨1, h1⟩
    rw [orthonormalLegendreContinuousMap_apply, Real.norm_eq_abs,
      orthonormalLegendre_eval_one, abs_of_nonneg (Real.sqrt_nonneg _)] at hle
    exact hle

/-- $L^2([-1, 1])$-orthonormality of `orthonormalLegendre`:
$\int_{-1}^1 \varphi_m(t) \varphi_k(t)\, dt = \delta_{mk}$. -/
theorem integral_orthonormalLegendre_mul (m k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (orthonormalLegendre m).eval t * (orthonormalLegendre k).eval t =
      if m = k then 1 else 0 := by
  rw [show (fun t : ℝ ↦ (orthonormalLegendre m).eval t * (orthonormalLegendre k).eval t) =
      fun t ↦ (Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((k : ℝ) + 1 / 2)) *
        ((Polynomial.legendre m).eval t * (Polynomial.legendre k).eval t) by
      ext t; simp only [orthonormalLegendre_eval]; ring,
    intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
  split_ifs with hmk
  · subst hmk
    have hpos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
    rw [Real.mul_self_sqrt hpos.le]
    have hne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  · simp

/-- The $k$-th Fourier–Legendre coefficient
$\langle f, \varphi_k \rangle = \int_{-1}^1 f(t)\varphi_k(t)\,dt$. -/
@[expose] def fourierLegendreCoeff (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, f t * (orthonormalLegendre k).eval t

/-- Definitional unfolding of `fourierLegendreCoeff`. -/
lemma fourierLegendreCoeff_def (f : ℝ → ℝ) (k : ℕ) :
    fourierLegendreCoeff f k = ∫ t in (-1 : ℝ)..1, f t * (orthonormalLegendre k).eval t := rfl

/-- Relation between `fourierLegendreCoeff` and `Approximation.legendreCoeffIcc`. -/
theorem fourierLegendreCoeff_eq_inv_sqrt_mul_legendreCoeffIcc (f : ℝ → ℝ) (k : ℕ) :
    fourierLegendreCoeff f k =
      (Real.sqrt ((k : ℝ) + 1 / 2))⁻¹ * Approximation.legendreCoeffIcc f k := by
  rw [fourierLegendreCoeff_def, Approximation.legendreCoeffIcc_def]
  have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hsq : Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((k : ℝ) + 1 / 2) = (k : ℝ) + 1 / 2 :=
    Real.mul_self_sqrt hpos.le
  rw [show (fun t : ℝ ↦ f t * (orthonormalLegendre k).eval t) =
      fun t ↦ Real.sqrt ((k : ℝ) + 1 / 2) * (f t * (Polynomial.legendre k).eval t) by
      ext t; rw [orthonormalLegendre_eval]; ring,
    intervalIntegral.integral_const_mul]
  have hne : Real.sqrt ((k : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h2 : (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by ring
  rw [h2, ← mul_assoc]
  congr 1
  rw [eq_inv_mul_iff_mul_eq₀ hne]
  exact hsq

/-- The Fourier–Legendre coefficients of the zero function vanish. -/
@[simp]
theorem fourierLegendreCoeff_zero (k : ℕ) : fourierLegendreCoeff (fun _ ↦ 0) k = 0 := by
  simp [fourierLegendreCoeff_def]

/-- Orthonormality in terms of `fourierLegendreCoeff`:
$\langle \varphi_n, \varphi_k \rangle = \delta_{nk}$. -/
theorem fourierLegendreCoeff_orthonormalLegendre (n k : ℕ) :
    fourierLegendreCoeff (fun t ↦ (orthonormalLegendre n).eval t) k = if n = k then 1 else 0 := by
  rw [fourierLegendreCoeff_def, integral_orthonormalLegendre_mul]

/-- Linearity of `fourierLegendreCoeff` under addition. -/
theorem fourierLegendreCoeff_add {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1) (k : ℕ) :
    fourierLegendreCoeff (fun t ↦ f t + g t) k =
      fourierLegendreCoeff f k + fourierLegendreCoeff g k := by
  rw [fourierLegendreCoeff_def, fourierLegendreCoeff_def, fourierLegendreCoeff_def,
    show (fun t : ℝ ↦ (f t + g t) * (orthonormalLegendre k).eval t) =
      fun t ↦ f t * (orthonormalLegendre k).eval t + g t * (orthonormalLegendre k).eval t by
      ext t; ring]
  exact intervalIntegral.integral_add
    (hf.mul_continuousOn (orthonormalLegendre k).continuous.continuousOn)
    (hg.mul_continuousOn (orthonormalLegendre k).continuous.continuousOn)

/-- Linearity of `fourierLegendreCoeff` under subtraction. -/
theorem fourierLegendreCoeff_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1) (k : ℕ) :
    fourierLegendreCoeff (fun t ↦ f t - g t) k =
      fourierLegendreCoeff f k - fourierLegendreCoeff g k := by
  rw [fourierLegendreCoeff_def, fourierLegendreCoeff_def, fourierLegendreCoeff_def,
    show (fun t : ℝ ↦ (f t - g t) * (orthonormalLegendre k).eval t) =
      fun t ↦ f t * (orthonormalLegendre k).eval t - g t * (orthonormalLegendre k).eval t by
      ext t; ring]
  exact intervalIntegral.integral_sub
    (hf.mul_continuousOn (orthonormalLegendre k).continuous.continuousOn)
    (hg.mul_continuousOn (orthonormalLegendre k).continuous.continuousOn)

/-- Linearity of `fourierLegendreCoeff` under scalar multiplication. -/
theorem fourierLegendreCoeff_smul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    fourierLegendreCoeff (fun t ↦ c * f t) k = c * fourierLegendreCoeff f k := by
  rw [fourierLegendreCoeff_def, fourierLegendreCoeff_def,
    show (fun t : ℝ ↦ (c * f t) * (orthonormalLegendre k).eval t) =
      fun t ↦ c * (f t * (orthonormalLegendre k).eval t) by ext t; ring,
    intervalIntegral.integral_const_mul]

/-- Two functions agreeing `intervalMeasure`-a.e. have identical Fourier–Legendre coefficients. -/
theorem fourierLegendreCoeff_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[intervalMeasure] g) (k : ℕ) :
    fourierLegendreCoeff f k = fourierLegendreCoeff g k := by
  rw [fourierLegendreCoeff_def, fourierLegendreCoeff_def,
    intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hIoo : f =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] g :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self h
  refine integral_congr_ae ?_
  filter_upwards [hIoo] with t ht
  rw [ht]

/-- Integrability of `f` on `[-1, 1]` from `MemLp f 2 intervalMeasure`. -/
theorem intervalIntegrable_of_memLp_two {f : ℝ → ℝ} (hf : MemLp f 2 intervalMeasure) :
    IntervalIntegrable f volume (-1) 1 := by
  have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
  have h1 : MemLp f 1 intervalMeasure := hf.mono_exponent (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
    ← integrableOn_Icc_iff_integrableOn_Ioc]
  exact memLp_one_iff_integrable.mp h1

/-- Integrability of `f ^ 2` on `[-1, 1]` from `MemLp f 2 intervalMeasure`. -/
theorem intervalIntegrable_sq_of_memLp_two {f : ℝ → ℝ} (hf : MemLp f 2 intervalMeasure) :
    IntervalIntegrable (fun t ↦ (f t) ^ 2) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
    ← integrableOn_Icc_iff_integrableOn_Ioc]
  have h2 := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] at h2
  exact h2

private lemma memLp_two_poly (q : ℝ[X]) : MemLp (fun t ↦ q.eval t) 2 intervalMeasure := by
  have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn q.continuous.continuousOn
  exact (memLp_top_of_bound (by fun_prop) C
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent (by norm_num)

private lemma eval_sum_orthonormal (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    (∑ k ∈ Finset.range n,
      Polynomial.C (fourierLegendreCoeff f k) * orthonormalLegendre k).eval t =
    ∑ k ∈ Finset.range n, fourierLegendreCoeff f k * (orthonormalLegendre k).eval t := by
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
    map_sum (Polynomial.evalRingHom t)
      (fun k ↦ Polynomial.C (fourierLegendreCoeff f k) * orthonormalLegendre k)
      (Finset.range n)

private lemma eval_legendreProjIcc_eq_sum (p : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    (Approximation.legendreProjIcc p f).eval t =
      ∑ k ∈ Finset.range (p + 1),
        fourierLegendreCoeff f k * (orthonormalLegendre k).eval t := by
  rw [← eval_sum_orthonormal]
  congr 1
  rw [Approximation.legendreProjIcc_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierLegendreCoeff_eq_inv_sqrt_mul_legendreCoeffIcc, orthonormalLegendre_def,
    ← mul_assoc, ← Polynomial.C_mul]
  congr 1
  have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hne : Real.sqrt ((k : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private lemma legendreProjIcc_sub_eval (p : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1) (t : ℝ) :
    (Approximation.legendreProjIcc p (fun x ↦ f x - g x)).eval t =
      (Approximation.legendreProjIcc p f).eval t - (Approximation.legendreProjIcc p g).eval t := by
  rw [eval_legendreProjIcc_eq_sum, eval_legendreProjIcc_eq_sum, eval_legendreProjIcc_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierLegendreCoeff_sub hf hg, sub_mul]

/-- Finite Pythagorean identity for orthonormal Legendre partial sums on `[-1, 1]`. -/
theorem integral_sub_partialSum_sq_add_sum_sq {f : ℝ → ℝ} (hf : MemLp f 2 intervalMeasure) (N : ℕ) :
    (∫ t in (-1 : ℝ)..1,
      (f t - ∑ k ∈ Finset.range N, fourierLegendreCoeff f k * (orthonormalLegendre k).eval t) ^ 2) +
      ∑ k ∈ Finset.range N, (fourierLegendreCoeff f k) ^ 2 = ∫ t in (-1 : ℝ)..1, (f t) ^ 2 := by
  rcases N with _ | p
  · simp
  · have hpy := Approximation.integral_sub_legendreProjIcc_sq_add_sum_sq
      (intervalIntegrable_of_memLp_two hf) (intervalIntegrable_sq_of_memLp_two hf) p
    have hsum :
        ∑ k ∈ Finset.range (p + 1),
          (2 / (2 * (k : ℝ) + 1)) * (Approximation.legendreCoeffIcc f k) ^ 2 =
        ∑ k ∈ Finset.range (p + 1), (fourierLegendreCoeff f k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fourierLegendreCoeff_eq_inv_sqrt_mul_legendreCoeffIcc, mul_pow, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 / 2)]
      have hne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    simpa only [eval_legendreProjIcc_eq_sum, hsum] using hpy

/-- Bessel's inequality for Fourier–Legendre coefficients on `[-1, 1]`. -/
theorem sum_fourierLegendreCoeff_sq_le_integral_sq {f : ℝ → ℝ}
    (hf : MemLp f 2 intervalMeasure) (N : ℕ) :
    ∑ k ∈ Finset.range N, (fourierLegendreCoeff f k) ^ 2 ≤ ∫ t in (-1 : ℝ)..1, (f t) ^ 2 := by
  have hpy := integral_sub_partialSum_sq_add_sum_sq hf N
  have hnn : 0 ≤ ∫ t in (-1 : ℝ)..1,
      (f t - ∑ k ∈ Finset.range N, fourierLegendreCoeff f k * (orthonormalLegendre k).eval t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  linarith

/-- Summability of squared Fourier–Legendre coefficients for $f \in L^2([-1, 1])$. -/
theorem summable_fourierLegendreCoeff_sq {f : ℝ → ℝ} (hf : MemLp f 2 intervalMeasure) :
    Summable (fun k : ℕ ↦ (fourierLegendreCoeff f k) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (sum_fourierLegendreCoeff_sq_le_integral_sq hf)

/-- Parseval's identity for Fourier–Legendre coefficients on `[-1, 1]`:
$\sum_{k=0}^\infty \lvert\langle f, \varphi_k \rangle\rvert^2 = \int_{-1}^1 f(t)^2\, dt$
for $f \in L^2([-1, 1])$. -/
theorem tsum_fourierLegendreCoeff_sq_eq_integral_sq {f : ℝ → ℝ} (hf : MemLp f 2 intervalMeasure) :
    ∑' k : ℕ, (fourierLegendreCoeff f k) ^ 2 = ∫ t in (-1 : ℝ)..1, (f t) ^ 2 := by
  rw [← (summable_fourierLegendreCoeff_sq hf).hasSum.tendsto_sum_nat.limUnder_eq]
  suffices hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (fourierLegendreCoeff f k) ^ 2) atTop
      (nhds (∫ t in (-1 : ℝ)..1, (f t) ^ 2)) from hlim.limUnder_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hdense := MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le
    (μ := intervalMeasure) h2ne hf (ε := ENNReal.ofReal (Real.sqrt (ε / 8)))
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  obtain ⟨g, _, hgsq_lt, hgcont, hgmem⟩ := hdense
  have hrem_tendsto := Approximation.tendsto_integral_sub_legendreProjIcc_sq hgcont.continuousOn
  rw [Metric.tendsto_atTop] at hrem_tendsto
  obtain ⟨P, hP⟩ := hrem_tendsto (ε / 4) (by positivity)
  refine ⟨P + 1, fun N hN ↦ ?_⟩
  rcases N with _ | p
  · omega
  have hpP : P ≤ p := by omega
  have hpy :
      (∫ t in (-1 : ℝ)..1, (f t - (Approximation.legendreProjIcc p f).eval t) ^ 2) +
        ∑ k ∈ Finset.range (p + 1), (fourierLegendreCoeff f k) ^ 2 =
      ∫ t in (-1 : ℝ)..1, (f t) ^ 2 := by
    simpa only [eval_legendreProjIcc_eq_sum] using integral_sub_partialSum_sq_add_sum_sq hf (p + 1)
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hle_total : ∑ k ∈ Finset.range (p + 1), (fourierLegendreCoeff f k) ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, (f t) ^ 2 := sum_fourierLegendreCoeff_sq_le_integral_sq hf (p + 1)
  have hsub_mem : MemLp (fun t ↦ f t - g t) 2 intervalMeasure := hf.sub hgmem
  have hfg_int : ∫ t in (-1 : ℝ)..1, (f t - g t) ^ 2 ≤ ε / 8 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    have h2_int := hsub_mem.integrable_norm_rpow (by norm_num) (by norm_num)
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] at h2_int
    have hofReal : ENNReal.ofReal (∫ t in Set.Icc (-1 : ℝ) 1, (f t - g t) ^ 2) =
        ∫⁻ t in Set.Icc (-1 : ℝ) 1, ‖f t - g t‖ₑ ^ (2 : ℝ) := by
      rw [ofReal_integral_eq_lintegral_ofReal h2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun t ↦ ?_
      rw [← ofReal_norm, Real.norm_eq_abs, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
        ENNReal.rpow_two]
    have help := MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := intervalMeasure)
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) h2ne hsub_mem.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat, one_div] at help
    rw [← hofReal,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
      ← one_div, ← Real.sqrt_eq_rpow] at help
    have hle_r : Real.sqrt (∫ t in Set.Icc (-1 : ℝ) 1, (f t - g t) ^ 2) ≤ Real.sqrt (ε / 8) := by
      rw [← ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _), ← help]
      exact hgsq_lt
    calc ∫ t in Set.Icc (-1 : ℝ) 1, (f t - g t) ^ 2
        = Real.sqrt (∫ t in Set.Icc (-1 : ℝ) 1, (f t - g t) ^ 2) ^ 2 :=
          (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
      _ ≤ Real.sqrt (ε / 8) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_r 2
      _ = ε / 8 := Real.sq_sqrt (by positivity)
  have hsub_proj : ∫ t in (-1 : ℝ)..1,
      ((f t - g t) - (Approximation.legendreProjIcc p (fun x ↦ f x - g x)).eval t) ^ 2 ≤
      ε / 8 :=
    (Approximation.integral_sub_legendreProjIcc_sq_le
      (intervalIntegrable_of_memLp_two hsub_mem)
      (intervalIntegrable_sq_of_memLp_two hsub_mem) p).trans hfg_int
  have hg_rem :
      ∫ t in (-1 : ℝ)..1, (g t - (Approximation.legendreProjIcc p g).eval t) ^ 2 < ε / 4 := by
    have hp := hP p hpP
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num)
      fun _ _ ↦ sq_nonneg _)] at hp
    exact hp
  have htri : ∫ t in (-1 : ℝ)..1, (f t - (Approximation.legendreProjIcc p f).eval t) ^ 2 ≤
      (∫ t in (-1 : ℝ)..1,
          2 * ((f t - g t) - (Approximation.legendreProjIcc p (fun x ↦ f x - g x)).eval t) ^ 2) +
        (∫ t in (-1 : ℝ)..1, 2 * (g t - (Approximation.legendreProjIcc p g).eval t) ^ 2) := by
    have h1 : IntervalIntegrable
        (fun t ↦ ((f t - g t) - (Approximation.legendreProjIcc p (fun x ↦ f x - g x)).eval t) ^ 2)
        volume (-1) 1 :=
      intervalIntegrable_sq_of_memLp_two
        (hsub_mem.sub (memLp_two_poly (Approximation.legendreProjIcc p (fun x ↦ f x - g x))))
    have h2 : IntervalIntegrable (fun t ↦ (g t - (Approximation.legendreProjIcc p g).eval t) ^ 2)
        volume (-1) 1 :=
      ((hgcont.continuousOn.sub (Approximation.legendreProjIcc p g).continuous.continuousOn).pow
        2).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_add (h1.const_mul 2) (h2.const_mul 2)]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_sq_of_memLp_two
        (hf.sub (memLp_two_poly (Approximation.legendreProjIcc p f))))
      ((h1.const_mul 2).add (h2.const_mul 2)) fun t _ ↦ ?_
    have hsplit_t : f t - (Approximation.legendreProjIcc p f).eval t =
        ((f t - g t) - (Approximation.legendreProjIcc p (fun x ↦ f x - g x)).eval t) +
          (g t - (Approximation.legendreProjIcc p g).eval t) := by
      rw [legendreProjIcc_sub_eval p (intervalIntegrable_of_memLp_two hf)
        (intervalIntegrable_of_memLp_two hgmem)]
      ring
    rw [hsplit_t]
    have h0 : 0 ≤ (((f t - g t) - (Approximation.legendreProjIcc p (fun x ↦ f x - g x)).eval t) -
        (g t - (Approximation.legendreProjIcc p g).eval t)) ^ 2 := sq_nonneg _
    linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at htri
  constructor <;> linarith

/-- Real-valued $L^q([-1, 1])$ seminorm $\Vert f \Vert_q$ via
`ENNReal.toReal (eLpNorm f q intervalMeasure)`. -/
@[expose] def eLpNormReal (f : ℝ → ℝ) (q : ℝ≥0∞) : ℝ :=
  ENNReal.toReal (eLpNorm f q intervalMeasure)

/-- Definitional unfolding of `eLpNormReal`. -/
lemma eLpNormReal_def (f : ℝ → ℝ) (q : ℝ≥0∞) :
    eLpNormReal f q = ENNReal.toReal (eLpNorm f q intervalMeasure) := rfl

/-- Nonnegativity of `eLpNormReal`. -/
theorem eLpNormReal_nonneg (f : ℝ → ℝ) (q : ℝ≥0∞) : 0 ≤ eLpNormReal f q :=
  ENNReal.toReal_nonneg

/-- Clean exponent $1/p$ for $p \in [1, \infty]$ (`ℝ≥0∞`), mapping `⊤` to `0` and finite `p` to
`1 / p.toReal`. -/
@[expose] def invExp (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 0 else 1 / p.toReal

/-- Definitional unfolding of `invExp`. -/
lemma invExp_def (p : ℝ≥0∞) : invExp p = if p = ⊤ then 0 else 1 / p.toReal := rfl

/-- At $p = \infty$, $1/p = 0$. -/
@[simp, grind =]
theorem invExp_top : invExp ⊤ = 0 := rfl

/-- For finite $p < \infty$, `invExp p = 1 / p.toReal`. -/
@[simp]
theorem invExp_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) : invExp p = 1 / p.toReal :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Nonnegativity of `invExp p`. -/
theorem invExp_nonneg (p : ℝ≥0∞) : 0 ≤ invExp p := by
  by_cases hp : p = ⊤
  · simp [hp]
  · simp only [invExp_of_ne_top hp]; positivity

/-- Upper bound `invExp p ≤ 1` whenever `1 ≤ p`. -/
theorem invExp_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) : invExp p ≤ 1 := by
  by_cases htop : p = ⊤
  · simp [htop]
  · rw [invExp_of_ne_top htop, div_le_one (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' htop)]
    have h1 : (1 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono htop hp
    exact h1

/-- Weight $(\max\{1, k\})^{s\mu}$ in the weighted Wiener space $W_s^\mu$. -/
@[expose] def wienerWeight (s μ : ℝ) (k : ℕ) : ℝ :=
  (max (1 : ℝ) (k : ℝ)) ^ (s * μ)

/-- Definitional unfolding of `wienerWeight`. -/
lemma wienerWeight_def (s μ : ℝ) (k : ℕ) :
    wienerWeight s μ k = (max (1 : ℝ) (k : ℝ)) ^ (s * μ) := rfl

/-- Positivity of `wienerWeight s μ k`. -/
theorem wienerWeight_pos (s μ : ℝ) (k : ℕ) : 0 < wienerWeight s μ k := by
  rw [wienerWeight_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) _

/-- Membership in the weighted Wiener space $W_s^\mu$ ($1 \le s < \infty$, $\mu > 0$):
$f \in L^2([-1, 1])$ and
$\sum_{k=0}^\infty (\max\{1, k\})^{s\mu} \lvert\langle f, \varphi_k \rangle\rvert^s < \infty$. -/
def MemWeightedWiener (s μ : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 intervalMeasure ∧
    Summable (fun k : ℕ ↦ wienerWeight s μ k * |fourierLegendreCoeff f k| ^ s)

/-- Unfolding lemma for `MemWeightedWiener`. -/
@[simp, grind =]
theorem memWeightedWiener_iff (s μ : ℝ) (f : ℝ → ℝ) :
    MemWeightedWiener s μ f ↔
      MemLp f 2 intervalMeasure ∧
        Summable (fun k : ℕ ↦ wienerWeight s μ k * |fourierLegendreCoeff f k| ^ s) := Iff.rfl

/-- The weighted Wiener norm $\Vert f \Vert_{s,\mu}$. -/
@[expose] def weightedWienerNorm (s μ : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑' k : ℕ, wienerWeight s μ k * |fourierLegendreCoeff f k| ^ s) ^ (1 / s)

/-- Definitional unfolding of `weightedWienerNorm`. -/
lemma weightedWienerNorm_def (s μ : ℝ) (f : ℝ → ℝ) :
    weightedWienerNorm s μ f =
      (∑' k : ℕ, wienerWeight s μ k * |fourierLegendreCoeff f k| ^ s) ^ (1 / s) := rfl

/-- Nonnegativity of `weightedWienerNorm`. -/
theorem weightedWienerNorm_nonneg (s μ : ℝ) (f : ℝ → ℝ) : 0 ≤ weightedWienerNorm s μ f := by
  rw [weightedWienerNorm_def]
  exact Real.rpow_nonneg (tsum_nonneg fun k ↦ mul_nonneg (wienerWeight_pos s μ k).le
    (Real.rpow_nonneg (abs_nonneg _) _)) _

/-- Membership in the weighted Wiener function class (unit ball)
$\{f \in W_s^\mu : \Vert f \Vert_{s,\mu} \le 1\}$. -/
def MemWeightedWienerBall (s μ : ℝ) (f : ℝ → ℝ) : Prop :=
  MemWeightedWiener s μ f ∧ weightedWienerNorm s μ f ≤ 1

/-- Unfolding lemma for `MemWeightedWienerBall`. -/
@[simp, grind =]
theorem memWeightedWienerBall_iff (s μ : ℝ) (f : ℝ → ℝ) :
    MemWeightedWienerBall s μ f ↔ MemWeightedWiener s μ f ∧ weightedWienerNorm s μ f ≤ 1 :=
  Iff.rfl

/-- Coefficient decay bound for $f \in W_s^\mu$:
$\lvert\langle f, \varphi_k \rangle\rvert \le \Vert f \Vert_{s,\mu} (\max\{1, k\})^{-\mu}$. -/
theorem abs_fourierLegendreCoeff_le_weightedWienerNorm {s μ : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) (k : ℕ) :
    |fourierLegendreCoeff f k| ≤ weightedWienerNorm s μ f * (max (1 : ℝ) (k : ℝ)) ^ (-μ) := by
  have hterm : wienerWeight s μ k * |fourierLegendreCoeff f k| ^ s ≤
      ∑' j : ℕ, wienerWeight s μ j * |fourierLegendreCoeff f j| ^ s :=
    hf.2.le_tsum k fun j _ ↦ mul_nonneg (wienerWeight_pos s μ j).le
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hw_pos : 0 < wienerWeight s μ k := wienerWeight_pos s μ k
  have habs_pow : |fourierLegendreCoeff f k| ^ s ≤
      (∑' j : ℕ, wienerWeight s μ j * |fourierLegendreCoeff f j| ^ s) * (wienerWeight s μ k)⁻¹ := by
    rw [le_mul_inv_iff₀ hw_pos, mul_comm]
    exact hterm
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) habs_pow
    (by positivity : 0 ≤ 1 / s)
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hs.ne', Real.rpow_one,
    Real.mul_rpow (tsum_nonneg fun j ↦ mul_nonneg (wienerWeight_pos s μ j).le
      (Real.rpow_nonneg (abs_nonneg _) _)) (inv_nonneg.mpr hw_pos.le),
    ← weightedWienerNorm_def] at hrpow
  refine hrpow.trans_eq ?_
  congr 1
  rw [wienerWeight_def, ← Real.rpow_neg (le_trans zero_le_one (le_max_left 1 _)),
    ← Real.rpow_mul (le_trans zero_le_one (le_max_left 1 _))]
  congr 1
  field_simp [hs.ne']

/-- The Fourier–Legendre $r$-th derivative series
$\sum_{k=0}^\infty \langle f, \varphi_k \rangle \varphi_k^{(r)}(t)$ (terms with $k < r$ vanish). -/
@[expose] def legendreSeriesDeriv (r : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, fourierLegendreCoeff f k * ((Polynomial.derivative^[r] (orthonormalLegendre k)).eval t)

/-- Definitional unfolding of `legendreSeriesDeriv`. -/
lemma legendreSeriesDeriv_def (r : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    legendreSeriesDeriv r f t =
      ∑' k : ℕ,
        fourierLegendreCoeff f k * ((Polynomial.derivative^[r] (orthonormalLegendre k)).eval t) :=
  rfl

/-- Two-sided asymptotic equivalence $A \asymp B$ with constants $0 < c_1 \le c_2$:
$c_1 B \le A \le c_2 B$. -/
def AsymptoticEquiv (A B c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧ c₁ * B ≤ A ∧ A ≤ c₂ * B

/-- Unfolding lemma for `AsymptoticEquiv`. -/
@[simp, grind =]
theorem asymptoticEquiv_iff (A B c₁ c₂ : ℝ) :
    AsymptoticEquiv A B c₁ c₂ ↔ 0 < c₁ ∧ c₁ ≤ c₂ ∧ c₁ * B ≤ A ∧ A ≤ c₂ * B := Iff.rfl

/-- The truncated Legendre differentiation operator
$\mathcal{D}_N^{(r)} c(t) = \sum_{k=r}^N c_k \varphi_k^{(r)}(t)$
as a polynomial in $\mathbb{R}[X]$. -/
@[expose] def truncationLegendreDeriv (r N : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.Icc r N,
    Polynomial.C (c k) * (Polynomial.derivative^[r] (orthonormalLegendre k))

/-- Definitional unfolding of `truncationLegendreDeriv`. -/
lemma truncationLegendreDeriv_def (r N : ℕ) (c : ℕ → ℝ) :
    truncationLegendreDeriv r N c =
      ∑ k ∈ Finset.Icc r N,
        Polynomial.C (c k) * (Polynomial.derivative^[r] (orthonormalLegendre k)) :=
  rfl

/-- Pointwise evaluation of `truncationLegendreDeriv r N c`. -/
@[simp, grind =]
theorem truncationLegendreDeriv_eval (r N : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (truncationLegendreDeriv r N c).eval t =
      ∑ k ∈ Finset.Icc r N, c k * ((Polynomial.derivative^[r] (orthonormalLegendre k)).eval t) := by
  rw [truncationLegendreDeriv_def]
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
    map_sum (Polynomial.evalRingHom t)
      (fun k ↦ Polynomial.C (c k) * (Polynomial.derivative^[r] (orthonormalLegendre k)))
      (Finset.Icc r N)

/-- The exact truncated Legendre differentiation polynomial $\mathcal{D}_N^{(r)} f$. -/
@[expose] def truncationLegendreDerivExact (r N : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  truncationLegendreDeriv r N (fourierLegendreCoeff f)

/-- Definitional unfolding of `truncationLegendreDerivExact`. -/
lemma truncationLegendreDerivExact_def (r N : ℕ) (f : ℝ → ℝ) :
    truncationLegendreDerivExact r N f = truncationLegendreDeriv r N (fourierLegendreCoeff f) := rfl

/-- Linearity of `truncationLegendreDeriv` in the coefficient sequence difference. -/
theorem truncationLegendreDerivExact_sub (r N : ℕ) (f : ℝ → ℝ) (c : ℕ → ℝ) :
    truncationLegendreDerivExact r N f - truncationLegendreDeriv r N c =
      truncationLegendreDeriv r N (fun k ↦ fourierLegendreCoeff f k - c k) := by
  rw [truncationLegendreDerivExact_def, truncationLegendreDeriv_def, truncationLegendreDeriv_def,
    truncationLegendreDeriv_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.C_sub, sub_mul]

/-- The degree of `truncationLegendreDeriv r N c` is at most `N`. -/
theorem natDegree_truncationLegendreDeriv_le (r N : ℕ) (c : ℕ → ℝ) :
    (truncationLegendreDeriv r N c).natDegree ≤ N := by
  rw [truncationLegendreDeriv_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le N, fun k hk ↦ ?_⟩
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  calc (Polynomial.C (c k) * (Polynomial.derivative^[r] (orthonormalLegendre k))).natDegree
      ≤ (Polynomial.derivative^[r] (orthonormalLegendre k)).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ (orthonormalLegendre k).natDegree - r := Polynomial.natDegree_iterate_derivative _ _
    _ = k - r := by rw [natDegree_orthonormalLegendre]
    _ ≤ N := by omega

/-- Perturbation bound condition: for $1 \le p \le \infty$ and
$0 < \delta < 1$, the error sequence $\xi_k = \langle f, \varphi_k \rangle - c_k$ belongs to
$\ell_p$ with $\Vert \overline{\xi} \Vert_{\ell_p} \le \delta$. -/
def PerturbationBound (p : ℝ≥0∞) (δ : ℝ) (f : ℝ → ℝ) (fDeltaCoeff : ℕ → ℝ) : Prop :=
  ∃ hξ : Memℓp (fun k : ℕ ↦ fourierLegendreCoeff f k - fDeltaCoeff k) p,
    ‖(⟨fun k : ℕ ↦ fourierLegendreCoeff f k - fDeltaCoeff k, hξ⟩ : lp (fun _ : ℕ ↦ ℝ) p)‖ ≤ δ

/-- Unfolding lemma for `PerturbationBound`. -/
@[simp, grind =]
theorem perturbationBound_iff (p : ℝ≥0∞) (δ : ℝ) (f : ℝ → ℝ) (fDeltaCoeff : ℕ → ℝ) :
    PerturbationBound p δ f fDeltaCoeff ↔
      ∃ hξ : Memℓp (fun k : ℕ ↦ fourierLegendreCoeff f k - fDeltaCoeff k) p,
        ‖(⟨fun k : ℕ ↦ fourierLegendreCoeff f k - fDeltaCoeff k, hξ⟩ : lp (fun _ : ℕ ↦ ℝ) p)‖ ≤ δ :=
  Iff.rfl

/-- Termwise bound $\lvert \xi_k \rvert \le \delta$ for all $k$ under `PerturbationBound`. -/
theorem abs_coeff_sub_le_of_perturbationBound {p : ℝ≥0∞} (hp0 : p ≠ 0) {δ : ℝ} {f : ℝ → ℝ}
    {fDeltaCoeff : ℕ → ℝ} (hpert : PerturbationBound p δ f fDeltaCoeff) (k : ℕ) :
    |fourierLegendreCoeff f k - fDeltaCoeff k| ≤ δ := by
  obtain ⟨hξ, hnorm⟩ := hpert
  let x : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun k ↦ fourierLegendreCoeff f k - fDeltaCoeff k, hξ⟩
  have hk : ‖x k‖ ≤ ‖x‖ := lp.norm_apply_le_norm hp0 x k
  rw [Real.norm_eq_abs] at hk
  exact hk.trans hnorm

/-- Finite $\ell_p$-sum bound for finite $1 \le p < \infty$ under `PerturbationBound`. -/
theorem rpow_sum_abs_coeff_sub_le_of_perturbationBound {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {δ : ℝ} {f : ℝ → ℝ} {fDeltaCoeff : ℕ → ℝ}
    (hpert : PerturbationBound p δ f fDeltaCoeff) (s : Finset ℕ) :
    (∑ k ∈ s, |fourierLegendreCoeff f k - fDeltaCoeff k| ^ p.toReal) ^ (1 / p.toReal) ≤ δ := by
  obtain ⟨hξ, hnorm⟩ := hpert
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hptop
  have hp_ne : p.toReal ≠ 0 := hp_pos.ne'
  let x : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun k ↦ fourierLegendreCoeff f k - fDeltaCoeff k, hξ⟩
  have hnorm_eq : ‖x‖ =
      (∑' k : ℕ, |fourierLegendreCoeff f k - fDeltaCoeff k| ^ p.toReal) ^ (1 / p.toReal) := by
    rw [lp.norm_eq_tsum_rpow hp_pos]
    simp [x, Real.norm_eq_abs]
  have hsum_le : ∑ k ∈ s, |fourierLegendreCoeff f k - fDeltaCoeff k| ^ p.toReal ≤
      ∑' k : ℕ, |fourierLegendreCoeff f k - fDeltaCoeff k| ^ p.toReal := by
    have hsumm : Summable (fun k : ℕ ↦ |fourierLegendreCoeff f k - fDeltaCoeff k| ^ p.toReal) := by
      simpa [Real.norm_eq_abs] using hξ.summable hp_pos
    exact hsumm.sum_le_tsum s fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc (∑ k ∈ s, |fourierLegendreCoeff f k - fDeltaCoeff k| ^ p.toReal) ^ (1 / p.toReal)
      ≤ (∑' k : ℕ, |fourierLegendreCoeff f k - fDeltaCoeff k| ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsum_le (by positivity)
    _ = ‖x‖ := hnorm_eq.symm
    _ ≤ δ := hnorm

end Papers.arxiv_2506_11529
