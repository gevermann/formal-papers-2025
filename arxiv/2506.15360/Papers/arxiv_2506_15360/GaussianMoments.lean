module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Xiangyu Chang, "Stochastic
   Diagonal Estimation Based on Matrix Quadratic Form Oracles", arXiv:2506.15360,
   https://arxiv.org/abs/2506.15360v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance

/-!
# Gaussian Moments, Variance Decomposition, and Hoeffding's Inequality

Foundational probability lemmas from Appendix A of Ye and Chang (`arXiv:2506.15360`):
- Standard Gaussian random vectors `IsStdGaussianVec` on `Fin d → ℝ` via independent standard
  normal coordinates `ProbabilityTheory.gaussianReal 0 1`.
- Variance identity `\label{lem:var}`: $\mathbb{E}[(a - \mathbb{E}[a])^2] = \mathbb{E}[a^2] -
  (\mathbb{E}[a])^2$.
- Standard normal moments `\label{eq:Eu}` and `\label{eq:zero}`: $\mathbb{E}[u^{2k}] = (2k-1)!!$
  (in particular $1, 3, 15, 105$ for $2k = 2, 4, 6, 8$) and $\mathbb{E}[u^{2k+1}] = 0$.
- Factorization of expectations of coordinate monomials $\prod_i u_i^{e_i}$ under
  `IsStdGaussianVec`.
- One-sided Hoeffding inequality `\label{lem:hoeffding}` for sums of independent bounded random
  variables.

## Main declarations
- `Papers.arxiv_2506_15360.IsStdGaussianVec`
- `Papers.arxiv_2506_15360.integral_sub_integral_sq`
- `Papers.arxiv_2506_15360.integral_pow_two_mul_gaussianReal`
- `Papers.arxiv_2506_15360.integral_pow_two_mul_add_one_gaussianReal`
- `Papers.arxiv_2506_15360.integral_pow_two_gaussianReal`
- `Papers.arxiv_2506_15360.integral_pow_four_gaussianReal`
- `Papers.arxiv_2506_15360.integral_pow_six_gaussianReal`
- `Papers.arxiv_2506_15360.integral_pow_eight_gaussianReal`
- `Papers.arxiv_2506_15360.IsStdGaussianVec.integral_prod_pow`
- `Papers.arxiv_2506_15360.hoeffding_sum_le`
-/

public section

namespace Papers.arxiv_2506_15360

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

/-- A random vector `u : Ω → Fin d → ℝ` has the standard $d$-dimensional Gaussian distribution
$\mathcal{N}(0, I_d)$ under `P` if its coordinates are mutually independent and each coordinate
follows `ProbabilityTheory.gaussianReal 0 1`. -/
def IsStdGaussianVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (u : Ω → Fin d → ℝ) (P : Measure Ω) : Prop :=
  iIndepFun (fun i ω ↦ u ω i) P ∧
    ∀ i : Fin d, HasLaw (fun ω ↦ u ω i) (gaussianReal 0 1) P

theorem isStdGaussianVec_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (u : Ω → Fin d → ℝ) (P : Measure Ω) :
    IsStdGaussianVec u P ↔
      iIndepFun (fun i ω ↦ u ω i) P ∧
        ∀ i : Fin d, HasLaw (fun ω ↦ u ω i) (gaussianReal 0 1) P :=
  Iff.rfl

theorem IsStdGaussianVec.iIndepFun {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {u : Ω → Fin d → ℝ} {P : Measure Ω} (hu : IsStdGaussianVec u P) :
    iIndepFun (fun i ω ↦ u ω i) P :=
  hu.1

theorem IsStdGaussianVec.hasLaw_coord {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {u : Ω → Fin d → ℝ} {P : Measure Ω} (hu : IsStdGaussianVec u P) (i : Fin d) :
    HasLaw (fun ω ↦ u ω i) (gaussianReal 0 1) P :=
  hu.2 i

theorem IsStdGaussianVec.aemeasurable_coord {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {u : Ω → Fin d → ℝ} {P : Measure Ω} (hu : IsStdGaussianVec u P) (i : Fin d) :
    AEMeasurable (fun ω ↦ u ω i) P :=
  (hu.2 i).aemeasurable

/-- Variance decomposition: for a square-integrable real random variable $a$
on a probability space, $\mathbb{E}[(a - \mathbb{E}[a])^2] = \mathbb{E}[a^2] - (\mathbb{E}[a])^2$.
-/
theorem integral_sub_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : Ω → ℝ} (ha : MemLp a 2 P) :
    ∫ ω, (a ω - ∫ ω', a ω' ∂P) ^ 2 ∂P = (∫ ω, a ω ^ 2 ∂P) - (∫ ω, a ω ∂P) ^ 2 := by
  set m : ℝ := ∫ ω', a ω' ∂P
  have ha1 : Integrable a P := ha.integrable one_le_two
  have ha2 : Integrable (fun ω ↦ a ω ^ 2) P := ha.integrable_sq
  have h1 : Integrable (fun ω ↦ a ω ^ 2 - 2 * m * a ω) P := ha2.sub (ha1.const_mul (2 * m))
  have h2 : Integrable (fun _ : Ω ↦ m ^ 2) P := integrable_const (m ^ 2)
  have hexp : (fun ω ↦ (a ω - m) ^ 2) = fun ω ↦ a ω ^ 2 - 2 * m * a ω + m ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add h1 h2, integral_sub ha2 (ha1.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  change (∫ ω, a ω ^ 2 ∂P) - 2 * m * m + m ^ 2 = (∫ ω, a ω ^ 2 ∂P) - m ^ 2
  ring

/-- Integrability of any polynomial power `x ^ n` against the standard Gaussian measure
`gaussianReal 0 1`. -/
theorem integrable_pow_gaussianReal (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) := by
  have hmem : MemLp id (n : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal n
  have hnorm : Integrable (fun x : ℝ ↦ ‖x‖ ^ n) (gaussianReal 0 1) := by
    simpa using hmem.integrable_norm_pow'
  refine hnorm.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [norm_pow]

/-- All odd moments of the standard normal distribution $\mathcal{N}(0, 1)$ vanish:
$\mathbb{E}[u^{2k+1}] = 0$. -/
theorem integral_pow_two_mul_add_one_gaussianReal (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) ∂(gaussianReal 0 1) = 0 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg : ∫ x : ℝ, (-x) ^ (2 * k + 1) ∂(gaussianReal 0 1) =
      ∫ x : ℝ, x ^ (2 * k + 1) ∂(gaussianReal 0 1) := by
    conv_rhs => rw [← hmap]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hodd : ∫ x : ℝ, (-x) ^ (2 * k + 1) ∂(gaussianReal 0 1) =
      -(∫ x : ℝ, x ^ (2 * k + 1) ∂(gaussianReal 0 1)) := by
    simp [Odd.neg_pow (⟨k, rfl⟩ : Odd (2 * k + 1)), integral_neg]
  linarith

/-- General even moment formula for the standard normal distribution $\mathcal{N}(0, 1)$:
$\mathbb{E}[u^{2k}] = (2k - 1)!!$. -/
theorem integral_pow_two_mul_gaussianReal (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂(gaussianReal 0 1) = ((2 * k - 1 : ℕ)‼ : ℝ) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heven : ∀ x : ℝ, gaussianPDFReal 0 1 (-x) • (-x) ^ (2 * k) =
      gaussianPDFReal 0 1 x • x ^ (2 * k) := by
    intro x
    simp [gaussianPDFReal_def, Even.neg_pow (even_two_mul k)]
  have hint : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x • x ^ (2 * k)) volume := by
    have hs : (-1 : ℝ) < (2 * k : ℝ) := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hbase := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) hs
    have heq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • x ^ (2 * k)) =
        fun x : ℝ ↦ (√(2 * π))⁻¹ * (x ^ (2 * k : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
      ext x
      have hcast : (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, rpow_natCast]
      simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
      have hexp : Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by congr 1; ring
      rw [hexp]
      ring
    rw [heq]
    exact hbase.const_mul _
  rw [← integral_add_compl (s := Set.Ioi 0) measurableSet_Ioi hint, Set.compl_Ioi]
  have hic : ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 x • x ^ (2 * k) =
      ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x • x ^ (2 * k) := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ)
      (fun x : ℝ ↦ gaussianPDFReal 0 1 x • x ^ (2 * k))
    rw [neg_zero] at hneg
    rw [← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ heven x
  rw [hic, ← two_mul]
  have hgamma : ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x • x ^ (2 * k) =
      (√(2 * π))⁻¹ * (2 ^ ((k : ℝ) - 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2)) := by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hg := Gamma_eq_integral hpos
    rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two] at hg
    have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
    have hinv2 : (0 : ℝ) < (√2)⁻¹ := inv_pos.mpr hsqrt2
    have hsub := integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ (2 * x ^ ((2 : ℝ) - 1)) •
        (Real.exp (-(x ^ (2 : ℝ))) * (x ^ (2 : ℝ)) ^ ((k : ℝ) + 1 / 2 - 1)))
      0 hinv2
    rw [mul_zero] at hsub
    have hsub' : ∫ x in Set.Ioi (0 : ℝ), (2 * x ^ ((2 : ℝ) - 1)) •
        (Real.exp (-(x ^ (2 : ℝ))) * (x ^ (2 : ℝ)) ^ ((k : ℝ) + 1 / 2 - 1)) =
        (√2)⁻¹ • ∫ x in Set.Ioi (0 : ℝ),
          (2 * ((√2)⁻¹ * x) ^ ((2 : ℝ) - 1)) •
            (Real.exp (-(((√2)⁻¹ * x) ^ (2 : ℝ))) *
              (((√2)⁻¹ * x) ^ (2 : ℝ)) ^ ((k : ℝ) + 1 / 2 - 1)) := by
      rw [hsub, smul_smul, mul_inv_cancel₀ hinv2.ne', one_smul]
    rw [hsub', ← integral_smul] at hg
    have hcongr : ∫ x in Set.Ioi (0 : ℝ),
        (√2)⁻¹ • ((2 * ((√2)⁻¹ * x) ^ ((2 : ℝ) - 1)) •
          (Real.exp (-(((√2)⁻¹ * x) ^ (2 : ℝ))) *
            (((√2)⁻¹ * x) ^ (2 : ℝ)) ^ ((k : ℝ) + 1 / 2 - 1))) =
        ∫ x in Set.Ioi (0 : ℝ),
          ((2 : ℝ) ^ ((k : ℝ) - 1 / 2))⁻¹ * (x ^ (2 * k) * Real.exp (-x ^ 2 / 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      have hsq2 : ((√2)⁻¹ * x) ^ (2 : ℝ) = (2 : ℝ)⁻¹ * x ^ (2 : ℝ) := by
        rw [mul_rpow hinv2.le hx0.le]
        congr 1
        norm_num
      have hp1 : (x ^ (2 : ℝ)) ^ ((k : ℝ) + 1 / 2 - 1) = x ^ (2 * k - 1 : ℝ) := by
        rw [← rpow_mul hx0.le]
        congr 1
        ring
      have hp2 : x * x ^ (2 * k - 1 : ℝ) = x ^ (2 * k) := by
        conv_lhs => arg 1; rw [← rpow_one x]
        rw [← rpow_add hx0, ← rpow_natCast]
        congr 1
        push_cast
        ring
      have h2exp : (√2)⁻¹ * (2 * ((√2)⁻¹ * ((2 : ℝ)⁻¹) ^ ((k : ℝ) + 1 / 2 - 1))) =
          ((2 : ℝ) ^ ((k : ℝ) - 1 / 2))⁻¹ := by
        have hsqrt_mul : (√2)⁻¹ * (2 * (√2)⁻¹) = 1 := by
          have : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
          field_simp [hsqrt2.ne']
          linarith
        calc (√2)⁻¹ * (2 * ((√2)⁻¹ * ((2 : ℝ)⁻¹) ^ ((k : ℝ) + 1 / 2 - 1)))
            = ((√2)⁻¹ * (2 * (√2)⁻¹)) * ((2 : ℝ)⁻¹) ^ ((k : ℝ) + 1 / 2 - 1) := by ring
          _ = ((2 : ℝ)⁻¹) ^ ((k : ℝ) + 1 / 2 - 1) := by rw [hsqrt_mul, one_mul]
          _ = ((2 : ℝ) ^ ((k : ℝ) - 1 / 2))⁻¹ := by
                rw [inv_rpow zero_le_two]
                congr 2
                ring
      rw [hsq2, mul_rpow (by norm_num) (rpow_nonneg hx0.le _), hp1]
      have hrexp : Real.exp (-((2 : ℝ)⁻¹ * x ^ (2 : ℝ))) = Real.exp (-x ^ 2 / 2) := by
        congr 1
        norm_cast
        ring
      rw [hrexp]
      simp only [smul_eq_mul]
      have hx1 : ((√2)⁻¹ * x) ^ ((2 : ℝ) - 1) = (√2)⁻¹ * x := by norm_num
      rw [hx1]
      calc (√2)⁻¹ * (2 * ((√2)⁻¹ * x) *
              (Real.exp (-x ^ 2 / 2) * (((2 : ℝ)⁻¹) ^ ((k : ℝ) + 1 / 2 - 1) *
                x ^ (2 * (k : ℝ) - 1))))
          = ((√2)⁻¹ * (2 * ((√2)⁻¹ * ((2 : ℝ)⁻¹) ^ ((k : ℝ) + 1 / 2 - 1)))) *
              ((x * x ^ (2 * (k : ℝ) - 1)) * Real.exp (-x ^ 2 / 2)) := by ring
        _ = ((2 : ℝ) ^ ((k : ℝ) - 1 / 2))⁻¹ * (x ^ (2 * k) * Real.exp (-x ^ 2 / 2)) := by
              rw [h2exp, hp2]
    rw [hcongr, integral_const_mul] at hg
    have hpref : ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x • x ^ (2 * k) =
        (√(2 * π))⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-x ^ 2 / 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp [gaussianPDFReal_def, smul_eq_mul]
      ring
    rw [hpref]
    congr 1
    have h2ne : (2 : ℝ) ^ ((k : ℝ) - 1 / 2) ≠ 0 := (rpow_pos_of_pos zero_lt_two _).ne'
    calc ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-x ^ 2 / 2)
        = (2 : ℝ) ^ ((k : ℝ) - 1 / 2) *
            (((2 : ℝ) ^ ((k : ℝ) - 1 / 2))⁻¹ *
              ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-x ^ 2 / 2)) := by
            field_simp [h2ne]
      _ = (2 : ℝ) ^ ((k : ℝ) - 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by rw [hg]
  rw [hgamma, Real.Gamma_nat_add_half k, Real.sqrt_mul zero_le_two]
  have h2pow : (2 : ℝ) ^ ((k : ℝ) - 1 / 2) / (2 : ℝ) ^ k = (√2)⁻¹ := by
    rw [← rpow_natCast (2 : ℝ) k, ← rpow_sub zero_lt_two, Real.sqrt_eq_rpow,
      ← rpow_neg zero_le_two]
    congr 1
    ring
  have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
  have h2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  calc 2 * ((√2 * √π)⁻¹ * ((2 : ℝ) ^ ((k : ℝ) - 1 / 2) *
          (((2 * k - 1 : ℕ)‼ : ℝ) * √π / (2 : ℝ) ^ k)))
      = 2 * ((√2)⁻¹ * ((2 : ℝ) ^ ((k : ℝ) - 1 / 2) / (2 : ℝ) ^ k)) *
          (√π * (√π)⁻¹) * ((2 * k - 1 : ℕ)‼ : ℝ) := by ring
    _ = 2 * ((√2)⁻¹ * (√2)⁻¹) * 1 * ((2 * k - 1 : ℕ)‼ : ℝ) := by
          rw [h2pow, mul_inv_cancel₀ hpi]
    _ = ((2 * k - 1 : ℕ)‼ : ℝ) := by
          have : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
          field_simp
          linarith

/-- Second, fourth, sixth, and eighth moments of the standard normal distribution:
$\mathbb{E}[u^2] = 1$, $\mathbb{E}[u^4] = 3$, $\mathbb{E}[u^6] = 15$,
and $\mathbb{E}[u^8] = 105$. -/
theorem integral_pow_two_gaussianReal :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa using integral_pow_two_mul_gaussianReal 1

theorem integral_pow_four_gaussianReal :
    ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  simpa using integral_pow_two_mul_gaussianReal 2

theorem integral_pow_six_gaussianReal :
    ∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1) = 15 := by
  simpa using integral_pow_two_mul_gaussianReal 3

theorem integral_pow_eight_gaussianReal :
    ∫ x : ℝ, x ^ 8 ∂(gaussianReal 0 1) = 105 := by
  simpa using integral_pow_two_mul_gaussianReal 4

/-- Coordinate-wise moment of a standard Gaussian random vector: $\mathbb{E}[u_i^m] =
\mathbb{E}_{Z \sim \mathcal{N}(0,1)}[Z^m]$. -/
theorem IsStdGaussianVec.integral_coord_pow {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {u : Ω → Fin d → ℝ} {P : Measure Ω} (hu : IsStdGaussianVec u P) (i : Fin d) (m : ℕ) :
    ∫ ω, u ω i ^ m ∂P = ∫ x : ℝ, x ^ m ∂(gaussianReal 0 1) := by
  have hlaw := hu.hasLaw_coord i
  rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]

/-- Expectation of any coordinate monomial $\prod_{i} u_i^{e_i}$ under `IsStdGaussianVec`
factorizes into the product of the one-dimensional standard Gaussian moments. -/
theorem IsStdGaussianVec.integral_prod_pow {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {u : Ω → Fin d → ℝ} {P : Measure Ω} (hu : IsStdGaussianVec u P) (e : Fin d → ℕ) :
    ∫ ω, ∏ i : Fin d, u ω i ^ e i ∂P =
      ∏ i : Fin d, ∫ x : ℝ, x ^ e i ∂(gaussianReal 0 1) := by
  have hprod := hu.iIndepFun.integral_fun_prod_comp (f := fun i x ↦ x ^ e i)
    (fun i ↦ hu.aemeasurable_coord i) (fun _ ↦ by fun_prop)
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact hu.integral_coord_pow i (e i)

/-- Integrability of any coordinate monomial $\prod_i u_i^{e_i}$ under `IsStdGaussianVec`. -/
theorem IsStdGaussianVec.integrable_prod_pow {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {u : Ω → Fin d → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hu : IsStdGaussianVec u P) (e : Fin d → ℕ) :
    Integrable (fun ω ↦ ∏ i : Fin d, u ω i ^ e i) P := by
  have hind : ProbabilityTheory.iIndepFun (fun i ω ↦ u ω i ^ e i) P :=
    hu.iIndepFun.comp (fun i x ↦ x ^ e i) (fun _ ↦ by fun_prop)
  have hint_coord : ∀ i : Fin d, Integrable (fun ω ↦ u ω i ^ e i) P := by
    intro i
    have hlaw := hu.hasLaw_coord i
    have hint1 : Integrable (fun x : ℝ ↦ x ^ e i) (P.map (fun ω ↦ u ω i)) := by
      rw [hlaw.map_eq]
      exact integrable_pow_gaussianReal (e i)
    exact (integrable_map_measure hint1.aestronglyMeasurable hlaw.aemeasurable).mp hint1
  suffices h : ∀ s : Finset (Fin d), Integrable (fun ω ↦ ∏ i ∈ s, u ω i ^ e i) P from h Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hae : ∀ i, AEMeasurable (fun ω ↦ u ω i ^ e i)
        (ProbabilityTheory.Kernel.const Unit P ∘ₘ Measure.dirac ()) := by
      simpa using fun i ↦ (hint_coord i).aemeasurable
    have hpair : (∏ i ∈ s, fun ω ↦ u ω i ^ e i) ⟂ᵢ[P] (fun ω ↦ u ω a ^ e a) :=
      ProbabilityTheory.Kernel.iIndepFun.indepFun_finsetProd_of_notMem₀ hind hae ha
    have ih' : Integrable (∏ i ∈ s, fun ω ↦ u ω i ^ e i) P := by
      convert ih using 1
      ext ω
      simp
    have hmul : Integrable ((∏ i ∈ s, fun ω ↦ u ω i ^ e i) * (fun ω ↦ u ω a ^ e a)) P :=
      hpair.integrable_mul ih' (hint_coord a)
    convert hmul using 1
    ext ω
    simp [Finset.prod_insert ha, mul_comm]

/-- One-sided Hoeffding inequality: for independent bounded random
variables $X_1, \dots, X_n$ with $a_i \le X_i \le b_i$ almost surely, $S_n = \sum_i X_i$, and
$t > 0$, $P(S_n - \mathbb{E}[S_n] \le -t) \le \exp(-2t^2 / \sum_i (b_i - a_i)^2)$. -/
theorem hoeffding_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun X P)
    {a b : ι → ℝ} (s : Finset ι)
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (hbnd : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂P ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  by_cases hsum0 : ∑ i ∈ s, (b i - a i) ^ 2 = 0
  · have hae_zero : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω - ∫ ω', X i ω' ∂P = 0 := by
      intro i hi
      have hba : (b i - a i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i hi
      have hab : a i = b i := by linarith [sq_eq_zero_iff.mp hba]
      have hXeq : X i =ᵐ[P] fun _ ↦ a i := by
        filter_upwards [hbnd i hi] with ω hω
        rw [hab] at hω
        linarith [hω.1, hω.2]
      rw [integral_congr_ae hXeq, integral_const, probReal_univ, one_smul]
      filter_upwards [hXeq] with ω hω
      rw [hω, sub_self]
    have hset0 : P {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂P ≤ -t} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, X i ω - ∫ ω', X i ω' ∂P = 0 :=
        (ae_ball_iff s.countable_toSet).mpr hae_zero
      filter_upwards [hall] with ω hω hmem
      have hdiff0 : ∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂P = 0 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun i hi ↦ hω i hi
      linarith
    rw [measureReal_def, hset0, ENNReal.toReal_zero]
    exact Real.exp_nonneg _
  · set Y : ι → Ω → ℝ := fun i ω ↦ -(X i ω - ∫ ω', X i ω' ∂P)
    set c : ι → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
    have hindY : ProbabilityTheory.iIndepFun Y P :=
      hind.comp (fun i x ↦ -(x - ∫ ω', X i ω' ∂P)) (fun _ ↦ by fun_prop)
    have hsubG : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) P := by
      intro i hi
      exact (hasSubgaussianMGF_of_mem_Icc (hmeas i hi) (hbnd i hi)).neg
    have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindY hsubG ht.le
    have hset : {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂P ≤ -t} =
        {ω | t ≤ ∑ i ∈ s, Y i ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Y, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      constructor <;> intro h <;> linarith
    rw [hset]
    refine htail.trans_eq ?_
    congr 1
    have hc_sum : ((∑ i ∈ s, c i : ℝ≥0) : ℝ) = (∑ i ∈ s, (b i - a i) ^ 2) / 4 := by
      push_cast [c]
      have hterm : ∀ i ∈ s, (‖b i - a i‖ / 2) ^ 2 = (b i - a i) ^ 2 / 4 := by
        intro i _
        rw [Real.norm_eq_abs, div_pow, sq_abs]
        norm_num
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    rw [hc_sum]
    field_simp [hsum0]
    ring

end Papers.arxiv_2506_15360

end
