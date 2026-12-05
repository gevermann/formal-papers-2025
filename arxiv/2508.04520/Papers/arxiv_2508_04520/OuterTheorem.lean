module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import Papers.arxiv_2508_04520.OuterBounds
public import PaperLib.Analysis.SpecialFunctions.GaussianMoment

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Outer-Region Asymptotic Expansion and Error Bounds (Lemma 4 and Theorem 1)

Formalizes the steepest-descent expansion `\label{Eq:I2juer1}` of `outerI2`, the remainder term
`outerErrorTerm` (`\varepsilon_p`), the combined error `outerZeta` (`\zeta_p`), Lemma 4
(`\label{Le:epsilon}`, `norm_outerZeta_le`), Theorem 1 (`\label{Th:C1}`,
`\label{Eq:Jacobiu1}`, `jacobiPoly_eval_cosh_asymptotic`), reality `outerZeta_im_eq_zero`, and the
concrete non-vacuity witness `outerTheorem1_nonvacuous` under standard Lean axioms.

## Source correspondence
* `Jacobi-polynomials-leading-term.tex` (`arXiv:2508.04520v1`):
  Theorem 1 (`\label{Th:C1}`, `\label{Eq:Jacobiu1}`, lines 220–248), `\label{Eq:epsilon}`
  (line 506), `\label{Eq:I2juer1}` (line 533), and Lemma 4 (`\label{Le:epsilon}`,
  `\label{Eq:tcp}`, lines 795–876).

## Formalization notes
* In `\label{Eq:epsilon}` (line 506), the summand `- 2 * √n * I_{j,δ} * A_j(e^γ)` omits the
  denominator `Γ(j + 1 / 2)` arising from `A_j(e^γ)` in `\label{Eq:Aj1}` (line 501);
  `outerErrorTerm` includes `/ Real.Gamma ((j : ℝ) + 1 / 2)` so `\label{Eq:I2juer1}` holds
  identically.
* Lemma 4 (`\label{Le:epsilon}`, lines 833–855) invokes `\label{Eq:erforIde}` (which assumes
  `n ≥ max j (1 / (2 * δ))`) for all `n ≥ 1`; `norm_outerZeta_le` proves the full `n ≥ 1` bound
  unconditionally by using `Real.gaussianTailMoment_le_zero` when `n < p` or `n < 1 / (2 * δ)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Definitions: `outerErrorTerm`, `outerZeta`, `outerC`, `outerCHat` -/

/-- Truncated steepest-descent remainder `\varepsilon_p(n, \alpha, \beta)` (`\label{Eq:epsilon}`),
including the `/ Real.Gamma ((j : ℝ) + 1 / 2)` factor needed for `\label{Eq:I2juer1}`. -/
def outerErrorTerm (n : ℕ) (α β γ : ℝ) (p : ℕ) : ℂ :=
  -((Real.sqrt ((n : ℝ) * (Real.exp (2 * γ) - 1)) /
      (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
        (Real.exp γ + 1) ^ β) : ℝ) : ℂ) *
    (∫ u in (-outerDelta γ)..(outerDelta γ),
      Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
        outerRemainderKernel α β γ p u) -
  2 * (Real.sqrt (n : ℝ) : ℂ) * ∑ j ∈ Finset.range p,
    (Real.gaussianTailMoment (n : ℝ) j (outerDelta γ) : ℂ) *
      (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) /
        (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ)

theorem outerErrorTerm_def (n : ℕ) (α β γ : ℝ) (p : ℕ) :
    outerErrorTerm n α β γ p =
      -((Real.sqrt ((n : ℝ) * (Real.exp (2 * γ) - 1)) /
          (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
            (Real.exp γ + 1) ^ β) : ℝ) : ℂ) *
        (∫ u in (-outerDelta γ)..(outerDelta γ),
          Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
            outerRemainderKernel α β γ p u) -
      2 * (Real.sqrt (n : ℝ) : ℂ) * ∑ j ∈ Finset.range p,
        (Real.gaussianTailMoment (n : ℝ) j (outerDelta γ) : ℂ) *
          (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) /
            (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) := by rfl

/-- Total outer-region asymptotic error `\zeta_p(n, \alpha, \beta)` (`\label{Le:epsilon}`). -/
def outerZeta (n : ℕ) (α β γ : ℝ) (p : ℕ) : ℂ :=
  outerErrorTerm n α β γ p +
    (outerIScale n α β γ : ℂ) * (outerI1 n α β γ + outerI3 n α β γ)

theorem outerZeta_def (n : ℕ) (α β γ : ℝ) (p : ℕ) :
    outerZeta n α β γ p =
      outerErrorTerm n α β γ p +
        (outerIScale n α β γ : ℂ) * (outerI1 n α β γ + outerI3 n α β γ) := by rfl

private def outerCTilde (_α β γ : ℝ) (p : ℕ) : ℝ :=
  Real.exp (2 * γ) / ((4 : ℝ) ^ p * outerDelta γ ^ (2 * p + 1)) *
    (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1)))

private theorem outerCTilde_nonneg {α β γ : ℝ} (hβ : -1 < β) (hγ : 0 < γ) (p : ℕ) :
    0 ≤ outerCTilde α β γ p := by
  have hc1 : 0 < Real.cosh γ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hγ.ne')
  have hc2 : 0 < Real.cosh γ + 2 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have hd : 0 < outerDelta γ := outerDelta_pos hγ
  unfold outerCTilde
  exact mul_nonneg
    (div_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (pow_nonneg hd.le _)))
    (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc2.le _)) (mul_nonneg hβ1.le hc1.le))

/-- Explicit error constant `c_p` from `\label{Eq:tcp}`. -/
def outerC (_α β γ : ℝ) (p : ℕ) : ℝ :=
  (1 + (1 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * outerDelta γ + 2 * (p : ℝ) + 2) *
      (((p : ℝ) + 1) / (outerDelta γ ^ 2 * Real.exp 1)) ^ (p + 1)) *
    (Real.exp (2 * γ) / ((4 : ℝ) ^ p * outerDelta γ ^ (2 * p + 1)) *
      (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1))))

theorem outerC_def (α β γ : ℝ) (p : ℕ) :
    outerC α β γ p =
      (1 + (1 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * outerDelta γ + 2 * (p : ℝ) + 2) *
          (((p : ℝ) + 1) / (outerDelta γ ^ 2 * Real.exp 1)) ^ (p + 1)) *
        (Real.exp (2 * γ) / ((4 : ℝ) ^ p * outerDelta γ ^ (2 * p + 1)) *
          (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1)))) := by rfl

private theorem outerC_nonneg {α β γ : ℝ} (hβ : -1 < β) (hγ : 0 < γ) {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ outerC α β γ p := by
  have hd : 0 < outerDelta γ := outerDelta_pos hγ
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_sub : 0 ≤ (p : ℝ) - 1 := by linarith
  have h1 : 0 ≤ 1 + (1 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * outerDelta γ + 2 * (p : ℝ) + 2) *
      (((p : ℝ) + 1) / (outerDelta γ ^ 2 * Real.exp 1)) ^ (p + 1) := by positivity
  rw [outerC_def]
  exact mul_nonneg h1 (by simpa [outerCTilde] using outerCTilde_nonneg (α := α) hβ hγ p)

/-- Asymptotically sharp error constant `\hat{c}_p` from Theorem 1 (`\label{Th:C1}`). -/
def outerCHat (n : ℕ) (α β γ : ℝ) (p : ℕ) : ℝ :=
  |asymptoticCoeffReal α β p (Real.exp γ)| +
    |outerC α β γ (p + 1) * Real.Gamma ((p : ℝ) + 3 / 2) / (n : ℝ)|

theorem outerCHat_def (n : ℕ) (α β γ : ℝ) (p : ℕ) :
    outerCHat n α β γ p =
      |asymptoticCoeffReal α β p (Real.exp γ)| +
        |outerC α β γ (p + 1) * Real.Gamma ((p : ℝ) + 3 / 2) / (n : ℝ)| := by rfl

/-! ### Expansion of `I_2` (`\label{Eq:I2juer1}`) -/

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (p : ℕ) (F : ℕ → M) :
    ∑ k ∈ Finset.range (2 * p), F k = ∑ j ∈ Finset.range p, (F (2 * j) + F (2 * j + 1)) := by
  induction p with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- Scaled steepest-descent expansion of `outerI2` (`\label{Eq:I2juer1}`). -/
theorem outerIScale_mul_outerI2_eq_expansion {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) (p : ℕ) :
    (outerIScale n α β γ : ℂ) * outerI2 n α β γ =
      (∑ j ∈ Finset.range p,
        (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) / (n : ℂ) ^ j) +
        outerErrorTerm n α β γ p := by
  have hα : -1 < α := hβ.trans_le hβα
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2g : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  let δ := outerDelta γ
  have hd_pos := outerDelta_pos hγ
  have hd_le : -δ ≤ δ := by linarith
  let K : ℕ → ℂ := fun k ↦ outerKeyholeIntegral γ
    (fun z ↦ outerAmplitude α β γ z / (outerW γ z) ^ (k + 1))
  let P_err : ℝ := Real.sqrt ((n : ℝ) * (Real.exp (2 * γ) - 1)) /
    (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β)
  have hpi3 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos,
      Real.rpow_one]
  have hphase_exp : Complex.exp (-(n : ℂ) * outerPhase γ (Real.exp γ)) =
      (Real.exp (-(n : ℝ) * (outerPhase γ (Real.exp γ)).re) : ℂ) := by
    have harg : ((-(n : ℝ) * (outerPhase γ (Real.exp γ)).re : ℝ) : ℂ) =
        -(n : ℂ) * outerPhase γ (Real.exp γ) := by
      rw [outerPhase_exp hγ, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_re]
      push_cast; ring
    rw [← harg]
    exact (Complex.ofReal_exp _).symm
  have hpref : (outerIScale n α β γ : ℂ) *
      (Complex.exp (-(n : ℂ) * outerPhase γ (Real.exp γ)) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)) *
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ = -(P_err : ℂ) := by
    rw [outerIScale_def, hphase_exp]
    have hsqrt_split : Real.sqrt ((n : ℝ) * Real.pi * (Real.exp (2 * γ) - 1)) =
        Real.sqrt Real.pi * Real.sqrt ((n : ℝ) * (Real.exp (2 * γ) - 1)) := by
      rw [show (n : ℝ) * Real.pi * (Real.exp (2 * γ) - 1) =
        Real.pi * ((n : ℝ) * (Real.exp (2 * γ) - 1)) by ring, Real.sqrt_mul Real.pi_pos.le]
    have hpi_sq_c : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
      exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    set S : ℝ := Real.sqrt ((n : ℝ) * (Real.exp (2 * γ) - 1))
    dsimp only [P_err]
    rw [hsqrt_split, hpi3, show Real.sqrt ((n : ℝ) * (Real.exp (2 * γ) - 1)) = S from rfl]
    push_cast
    have hpow2 : (2 : ℂ) ^ (n + 1) = 2 * (2 : ℂ) ^ n := by rw [pow_succ']
    have hexp_ne : (Real.exp (-(n : ℝ) * (outerPhase γ (Real.exp γ)).re) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos _).ne'
    have hden_ne : (Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β : ℝ) ≠ 0 := by
      positivity
    rw [hpow2]
    field_simp [pow_ne_zero n (two_ne_zero' ℂ), (by exact_mod_cast Real.pi_ne_zero : (Real.pi : ℂ) ≠
      0),
      (by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne' : (Real.sqrt Real.pi : ℂ) ≠ 0),
      Complex.I_ne_zero, hexp_ne, (by exact_mod_cast hden_ne :
        ((Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β : ℝ) : ℂ) ≠ 0)]
    rw [Complex.I_sq, hpi_sq_c]
    ring
  have hcongr_u : (∫ u in (-δ)..δ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
        (outerAmplitude α β γ (outerSteepestZ γ u) / deriv (outerW γ) (outerSteepestZ γ u))) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ u in (-δ)..δ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
        ((∑ k ∈ Finset.range (2 * p), (u : ℂ) ^ k * K k) +
          (u : ℂ) ^ (2 * p) * outerRemainderKernel α β γ p u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hd_le] at hu
    rw [outerAmplitude_div_deriv_outerW_eq_keyhole α β hγ hα hα0 hβ hβ0 hu,
      outerKeyholeIntegral_div_sub_eq_sum α β hγ hα hα0 hβ hβ0 p hu]
    ring
  let fk : ℕ → ℝ → ℂ := fun k u ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * ((u : ℂ) ^ k * K k)
  let frem : ℝ → ℂ := fun u ↦
    Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * ((u : ℂ) ^ (2 * p) * outerRemainderKernel α β γ p u)
  have hfk_int : ∀ k ∈ Finset.range (2 * p), IntervalIntegrable (fk k) volume (-δ) δ := by
    intro k _
    have hc : Continuous (fk k) := by dsimp only [fk]; fun_prop
    exact hc.intervalIntegrable _ _
  have hfrem_cont : ContinuousOn frem (Set.uIcc (-δ) δ) := by
    rw [Set.uIcc_of_le hd_le]
    have hrem := continuousOn_outerRemainderKernel α β hγ hα hα0 hβ hβ0 p
    have hce : ContinuousOn (fun u : ℝ ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p))
        (Set.Icc (-δ) δ) := (by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p)).continuousOn
    exact (hce.mul hrem).congr fun u _ ↦ by dsimp only [frem, Pi.mul_apply]; ring
  have hfrem_int : IntervalIntegrable frem volume (-δ) δ := hfrem_cont.intervalIntegrable
  have hsum_int : IntervalIntegrable (fun u ↦ ∑ k ∈ Finset.range (2 * p),
      fk k u) volume (-δ) δ := by
    rw [show (fun u ↦ ∑ k ∈ Finset.range (2 * p), fk k u) = ∑ k ∈ Finset.range (2 * p), fk k by
      funext u; simp only [Finset.sum_apply] ]
    exact IntervalIntegrable.sum (Finset.range (2 * p)) hfk_int
  have hsplit_u : (∫ u in (-δ)..δ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
        ((∑ k ∈ Finset.range (2 * p), (u : ℂ) ^ k * K k) +
          (u : ℂ) ^ (2 * p) * outerRemainderKernel α β γ p u)) =
      (∑ k ∈ Finset.range (2 * p),
        (∫ u in (-δ)..δ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k) * K k) +
      ∫ u in (-δ)..δ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
        outerRemainderKernel α β γ p u := by
    have hpt : (fun u : ℝ ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
        ((∑ k ∈ Finset.range (2 * p), (u : ℂ) ^ k * K k) +
          (u : ℂ) ^ (2 * p) * outerRemainderKernel α β γ p u)) =
        fun u ↦ (∑ k ∈ Finset.range (2 * p), fk k u) + frem u := by
      funext u; dsimp only [fk, frem]; rw [mul_add, Finset.mul_sum]
    rw [hpt, intervalIntegral.integral_add hsum_int hfrem_int,
      intervalIntegral.integral_finsetSum hfk_int]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      (intervalIntegral.integral_congr fun u _ ↦ by dsimp only [frem]; ring)
    rw [show (fun u : ℝ ↦ fk k u) = fun u : ℝ ↦
      (Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k) * K k by
      funext u; dsimp only [fk]; ring, intervalIntegral.integral_mul_const]
  have hpair : -(P_err : ℂ) * (∑ k ∈ Finset.range (2 * p),
        (∫ u in (-δ)..δ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k) * K k) =
      (∑ j ∈ Finset.range p, (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) / (n : ℂ) ^ j) -
        2 * (Real.sqrt (n : ℝ) : ℂ) * ∑ j ∈ Finset.range p,
          (Real.gaussianTailMoment (n : ℝ) j δ : ℂ) *
            (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) / (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) := by
    rw [sum_range_two_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hodd := Real.integral_neg_to_self_cexp_neg_mul_sq_mul_pow_odd (n : ℝ) j δ
    have heven := Real.integral_neg_to_self_cexp_neg_mul_sq_mul_pow_even hn_pos j hd_pos.le
    simp only [Complex.ofReal_natCast] at hodd heven
    rw [hodd, zero_mul, add_zero, heven]
    have hcoeff := asymptoticCoeffReal_exp_eq_keyhole α β hγ hα hα0 hβ hβ0 j
    have hG_pos : 0 < Real.Gamma ((j : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hG_ne : (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) ≠ 0 := by exact_mod_cast hG_pos.ne'
    have hK_eq : -(P_err : ℂ) * K (2 * j) =
        (Real.sqrt (n : ℝ) : ℂ) / (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) *
          (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) := by
      have hP : -(P_err : ℂ) = (Real.sqrt (n : ℝ) : ℂ) / (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) *
          (-(((Real.Gamma ((j : ℝ) + 1 / 2) * Real.sqrt (Real.exp (2 * γ) - 1) /
            (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
              (Real.exp γ + 1) ^ β) : ℝ) : ℂ))) := by
        have hPr : -P_err = Real.sqrt (n : ℝ) / Real.Gamma ((j : ℝ) + 1 / 2) *
            -(Real.Gamma ((j : ℝ) + 1 / 2) * Real.sqrt (Real.exp (2 * γ) - 1) /
              (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
                (Real.exp γ + 1) ^ β)) := by
          dsimp only [P_err]
          rw [Real.sqrt_mul hn_pos.le, mul_neg, div_mul_div_comm,
            mul_left_comm (Real.sqrt (n : ℝ)) (Real.Gamma ((j : ℝ) + 1 / 2)),
            mul_div_mul_left _ _ hG_pos.ne']
        exact_mod_cast hPr
      rw [hP, mul_assoc]
      exact congrArg _ (by simpa [K] using hcoeff)
    have hn_pow : (((n : ℝ) ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) =
        (n : ℂ) ^ j * (Real.sqrt (n : ℝ) : ℂ) := by
      rw [Real.rpow_add hn_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      push_cast; rfl
    rw [mul_left_comm (-(P_err : ℂ)) _ (K (2 * j)), mul_comm _ (-(P_err : ℂ) * K (2 * j)),
      hK_eq, hn_pow, mul_sub]
    have hsqrt_ne : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hn_pos).ne'
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have hfirst : (Real.sqrt (n : ℝ) : ℂ) / (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) *
          (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) *
          ((Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) / ((n : ℂ) ^ j * (Real.sqrt (n : ℝ) : ℂ))) =
        (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) / (n : ℂ) ^ j := by
      calc (Real.sqrt (n : ℝ) : ℂ) / (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) *
            (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) *
            ((Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) / ((n : ℂ) ^ j * (Real.sqrt (n : ℝ) : ℂ)))
          = (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) / (n : ℂ) ^ j *
              ((Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) / (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ)) *
              ((Real.sqrt (n : ℝ) : ℂ) / (Real.sqrt (n : ℝ) : ℂ)) := by ring
        _ = (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) / (n : ℂ) ^ j := by
            rw [div_self hG_ne, div_self hsqrt_ne, mul_one, mul_one]
    rw [hfirst]
    dsimp only [δ]
    ring
  rw [outerI2_eq_integral_outerSteepestZ n α β hγ, hcongr_u, ← mul_assoc, ← mul_assoc, hpref,
    hsplit_u, mul_add, hpair, outerErrorTerm_def]
  change _ = _ + (-(P_err : ℂ) * _ - _)
  ring

/-- Direct formula for `outerI2 n α β γ` matching `\label{Eq:I2juer1}`. -/
theorem outerI2_eq_expansion {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) (p : ℕ) :
    outerI2 n α β γ =
      ((Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β *
          Real.exp ((n : ℝ) * γ) /
            Real.sqrt ((n : ℝ) * Real.pi * (Real.exp (2 * γ) - 1)) : ℝ) : ℂ) *
        ((∑ j ∈ Finset.range p,
          (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) / (n : ℂ) ^ j) +
          outerErrorTerm n α β γ p) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2g : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  have hsc_pos : 0 < outerIScale n α β γ := by
    rw [outerIScale_eq n α β hγ]; positivity
  have hinv : (outerIScale n α β γ)⁻¹ =
      Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β * Real.exp ((n : ℝ) * γ) /
        Real.sqrt ((n : ℝ) * Real.pi * (Real.exp (2 * γ) - 1)) := by
    rw [outerIScale_eq n α β hγ, inv_div]
  have h := outerIScale_mul_outerI2_eq_expansion hn hβ hβα hα0 hγ p
  have hsc_ne : (outerIScale n α β γ : ℂ) ≠ 0 := by exact_mod_cast hsc_pos.ne'
  have h1 := congrArg ((outerIScale n α β γ : ℂ)⁻¹ * ·) h
  rw [← mul_assoc, inv_mul_cancel₀ hsc_ne, one_mul, ← Complex.ofReal_inv, hinv] at h1
  exact h1

/-! ### Lemma 4 (`\label{Le:epsilon}`) -/

private theorem outerPref_mul_exp_neg_two_mul_le {α β γ : ℝ} (hβ : -1 < β) (hβα : β ≤ α)
    (hα0 : α ≤ 0) (hγ : 0 < γ) :
    Real.exp (-2 * γ) * (Real.sqrt (Real.exp (2 * γ) - 1) /
      (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
        (Real.exp γ + 1) ^ β)) ≤
      1 / (2 * Real.pi ^ (3 / 2 : ℝ)) := by
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  have hsqrt : Real.sqrt (Real.exp (2 * γ) - 1) / Real.exp γ ≤ 1 := by
    rw [div_le_one (Real.exp_pos γ)]
    have hexp2 : Real.exp (2 * γ) = Real.exp γ * Real.exp γ := by rw [← Real.exp_add, two_mul]
    exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_mul_self (Real.exp_pos γ).le)
  have ha_pow : (Real.exp γ - 1) ^ (-α) ≤ Real.exp γ := by
    rcases le_or_gt (Real.exp γ - 1) 1 with hle | hgt
    · exact (Real.rpow_le_one he1.le hle (by linarith)).trans
        (Real.one_lt_exp_iff.mpr hγ).le
    · exact (Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : -α ≤ 1)).trans_eq
        (Real.rpow_one _) |>.trans (by linarith)
  have hb_pow : (Real.exp γ + 1) ^ (-β) ≤ 2 * Real.exp γ := by
    have h1 : (Real.exp γ + 1) ^ (-β) ≤ (Real.exp γ + 1) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.one_lt_exp_iff.mpr hγ]) (by linarith)
    rw [Real.rpow_one] at h1; linarith [Real.one_lt_exp_iff.mpr hγ]
  have heq : Real.exp (-2 * γ) * (Real.sqrt (Real.exp (2 * γ) - 1) /
      (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
        (Real.exp γ + 1) ^ β)) =
      (Real.exp (-2 * γ) * ((Real.sqrt (Real.exp (2 * γ) - 1) / Real.exp γ) *
        (Real.exp γ - 1) ^ (-α) * (Real.exp γ + 1) ^ (-β))) /
        (4 * Real.pi ^ (3 / 2 : ℝ)) := by
    rw [Real.rpow_neg he1.le, Real.rpow_neg he2.le]
    field_simp [(Real.exp_pos γ).ne', (Real.rpow_pos_of_pos he1 α).ne',
      (Real.rpow_pos_of_pos he2 β).ne', (Real.rpow_pos_of_pos Real.pi_pos (3 / 2 : ℝ)).ne']
  rw [heq]
  calc (Real.exp (-2 * γ) * ((Real.sqrt (Real.exp (2 * γ) - 1) / Real.exp γ) *
          (Real.exp γ - 1) ^ (-α) * (Real.exp γ + 1) ^ (-β))) / (4 * Real.pi ^ (3 / 2 : ℝ))
      ≤ (Real.exp (-2 * γ) * (1 * Real.exp γ * (2 * Real.exp γ))) /
          (4 * Real.pi ^ (3 / 2 : ℝ)) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul hsqrt ha_pow (by positivity) zero_le_one) hb_pow
          (by positivity) (by positivity)) (Real.exp_pos _).le) (by positivity)
    _ = 1 / (2 * Real.pi ^ (3 / 2 : ℝ)) := by
        have h1 : Real.exp (-2 * γ) * Real.exp γ * Real.exp γ = 1 := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, show -2 * γ + (γ + γ) = 0 by ring,
            Real.exp_zero]
        linear_combination h1 / (2 * Real.pi ^ (3 / 2 : ℝ))

private theorem gamma_half_ge_of_one_le {p : ℕ} (hp : 1 ≤ p) :
    Real.sqrt Real.pi / 2 ≤ Real.Gamma ((p : ℝ) + 1 / 2) := by
  induction p, hp using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one]
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring_nf; rfl
  | succ k hk ih =>
    have hrec : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2) =
        ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by
      rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 / 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [hrec]
    exact ih.trans (le_mul_of_one_le_left
      (Real.Gamma_pos_of_pos (by positivity)).le hk1)

private theorem gamma_half_le_two_mul {j p : ℕ} (hj : j < p) (hp : 1 ≤ p) :
    Real.Gamma ((j : ℝ) + 1 / 2) ≤ 2 * Real.Gamma ((p : ℝ) + 1 / 2) := by
  have hle_of_one : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      Real.Gamma ((a : ℝ) + 1 / 2) ≤ Real.Gamma ((b : ℝ) + 1 / 2) := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hrec : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2) =
          ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by
        rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
          Real.Gamma_add_one (by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 / 2 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (ha.trans hk)
        linarith
      rw [hrec]
      exact ih.trans (le_mul_of_one_le_left
        (Real.Gamma_pos_of_pos (by positivity)).le hk1)
  cases j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
    linarith [gamma_half_ge_of_one_le hp]
  | succ k =>
    have hmono := hle_of_one (k + 1) p (Nat.succ_pos k) hj.le
    linarith [Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (p : ℝ) + 1 / 2)]

private theorem outerCTilde_mono {α β γ : ℝ} (hβ : -1 < β) (hγ : 0 < γ)
    {j p : ℕ} (hjp : j ≤ p) :
    outerCTilde α β γ j ≤ outerCTilde α β γ p := by
  have hd_pos := outerDelta_pos hγ
  have h4d2 : 4 * outerDelta γ ^ 2 ≤ 1 := four_mul_outerDelta_sq_le_one hγ
  have hc2 : 0 < Real.cosh γ + 2 := by linarith [Real.one_lt_cosh.mpr hγ.ne']
  have hc1 : 0 < Real.cosh γ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hγ.ne')
  have hβ1 : 0 < β + 1 := by linarith
  have hfac_nn : 0 ≤ Real.exp (2 * γ) *
      (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1))) := by positivity
  have hpow : 1 / ((4 : ℝ) ^ j * outerDelta γ ^ (2 * j + 1)) ≤
      1 / ((4 : ℝ) ^ p * outerDelta γ ^ (2 * p + 1)) := by
    have h1 : (4 : ℝ) ^ p * outerDelta γ ^ (2 * p + 1) =
        ((4 : ℝ) ^ j * outerDelta γ ^ (2 * j + 1)) * (4 * outerDelta γ ^ 2) ^ (p - j) := by
      rw [mul_pow, ← pow_mul, ← mul_assoc, mul_assoc ((4 : ℝ) ^ j),
        mul_comm (outerDelta γ ^ (2 * j + 1)) ((4 : ℝ) ^ (p - j)), ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le hjp, mul_assoc, ← pow_add,
        show 2 * j + 1 + 2 * (p - j) = 2 * p + 1 by omega]
    rw [h1]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h4d2))
  dsimp only [outerCTilde]
  calc Real.exp (2 * γ) / ((4 : ℝ) ^ j * outerDelta γ ^ (2 * j + 1)) *
        (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1)))
      = Real.exp (2 * γ) * (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1))) *
          (1 / ((4 : ℝ) ^ j * outerDelta γ ^ (2 * j + 1))) := by ring
    _ ≤ Real.exp (2 * γ) * (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1))) *
          (1 / ((4 : ℝ) ^ p * outerDelta γ ^ (2 * p + 1))) :=
        mul_le_mul_of_nonneg_left hpow hfac_nn
    _ = Real.exp (2 * γ) / ((4 : ℝ) ^ p * outerDelta γ ^ (2 * p + 1)) *
          (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1))) := by ring

private theorem norm_outerErrorTerm_rem_le {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) (p : ℕ) :
    (Real.sqrt ((n : ℝ) * (Real.exp (2 * γ) - 1)) /
        (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
          (Real.exp γ + 1) ^ β)) *
      ‖∫ u in (-outerDelta γ)..(outerDelta γ),
        Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
          outerRemainderKernel α β γ p u‖ ≤
      1 / (2 * Real.pi ^ (3 / 2 : ℝ)) * outerCTilde α β γ p *
        Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2g : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  let δ := outerDelta γ
  have hd_pos := outerDelta_pos hγ
  have hrem_int : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-2 * γ) * outerCTilde α β γ p *
        (Real.exp (-(n : ℝ) * u ^ 2) * u ^ (2 * p))) volume (-δ) δ :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
      (continuous_pow (2 * p))).intervalIntegrable (-δ) δ |>.const_mul _
  have hnorm_le : ‖∫ u in (-δ)..δ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
        outerRemainderKernel α β γ p u‖ ≤
      ∫ u in (-δ)..δ, Real.exp (-2 * γ) * outerCTilde α β γ p *
        (Real.exp (-(n : ℝ) * u ^ 2) * u ^ (2 * p)) :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith : -δ ≤ δ)
      (by
        filter_upwards with u hu
        have hrem_bnd := norm_outerRemainderKernel_le hγ hβ hβα hα0 p ⟨hu.1.le, hu.2⟩
        have hrem_eq : 10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1)) *
            (1 / ((4 : ℝ) ^ p * δ ^ (2 * p + 1))) = Real.exp (-2 * γ) * outerCTilde α β γ p := by
          have he_prod : Real.exp (-2 * γ) * Real.exp (2 * γ) = 1 := by
            rw [← Real.exp_add, show -2 * γ + 2 * γ = 0 by ring, Real.exp_zero]
          dsimp only [outerCTilde, δ]
          rw [show Real.exp (2 * γ) / ((4 : ℝ) ^ p * outerDelta γ ^ (2 * p + 1)) *
              (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1))) =
            Real.exp (2 * γ) * (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1)) *
              (1 / ((4 : ℝ) ^ p * outerDelta γ ^ (2 * p + 1)))) by ring,
            ← mul_assoc, he_prod, one_mul]
        have hu2p : |u| ^ (2 * p) = u ^ (2 * p) := by rw [pow_mul, sq_abs, ← pow_mul]
        rw [norm_mul, norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          show (-(n : ℂ) * (u : ℂ) ^ 2).re = -(n : ℝ) * u ^ 2 by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
              ← Complex.ofReal_mul, Complex.ofReal_re],
          hu2p]
        calc Real.exp (-(n : ℝ) * u ^ 2) * u ^ (2 * p) * ‖outerRemainderKernel α β γ p u‖
            ≤ Real.exp (-(n : ℝ) * u ^ 2) * u ^ (2 * p) *
                (Real.exp (-2 * γ) * outerCTilde α β γ p) :=
              mul_le_mul_of_nonneg_left (hrem_bnd.trans_eq hrem_eq)
                (mul_nonneg (Real.exp_pos _).le (by rw [pow_mul]; positivity))
          _ = Real.exp (-2 * γ) * outerCTilde α β γ p *
                (Real.exp (-(n : ℝ) * u ^ 2) * u ^ (2 * p)) := by ring)
      hrem_int
  rw [intervalIntegral.integral_const_mul,
    Real.integral_neg_to_self_exp_neg_mul_sq_mul_pow_even hn_pos p hd_pos.le] at hnorm_le
  have hint_le : Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ ((p : ℝ) + 1 / 2) -
      2 * Real.gaussianTailMoment (n : ℝ) p δ ≤
      Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ ((p : ℝ) + 1 / 2) := by
    linarith [Real.gaussianTailMoment_nonneg (n : ℝ) p δ]
  have hct_nn : 0 ≤ outerCTilde α β γ p := outerCTilde_nonneg hβ hγ p
  have hpref_bnd := outerPref_mul_exp_neg_two_mul_le hβ hβα hα0 hγ
  have hn_pow : (n : ℝ) ^ ((p : ℝ) + 1 / 2) = (n : ℝ) ^ p * Real.sqrt (n : ℝ) := by
    rw [Real.rpow_add hn_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  calc (Real.sqrt ((n : ℝ) * (Real.exp (2 * γ) - 1)) /
          (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
            (Real.exp γ + 1) ^ β)) *
        ‖∫ u in (-δ)..δ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * p) *
          outerRemainderKernel α β γ p u‖
      ≤ (Real.sqrt ((n : ℝ) * (Real.exp (2 * γ) - 1)) /
          (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
            (Real.exp γ + 1) ^ β)) *
          (Real.exp (-2 * γ) * outerCTilde α β γ p *
            (Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ ((p : ℝ) + 1 / 2))) :=
        mul_le_mul_of_nonneg_left
          (hnorm_le.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))) (by positivity)
    _ = (Real.exp (-2 * γ) * (Real.sqrt (Real.exp (2 * γ) - 1) /
          (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
            (Real.exp γ + 1) ^ β))) *
          (outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p) := by
        rw [Real.sqrt_mul hn_pos.le, hn_pow]
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne', pow_ne_zero p hn_pos.ne']
    _ ≤ (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) *
          (outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_right hpref_bnd
          (div_nonneg (mul_nonneg hct_nn (Real.Gamma_pos_of_pos (by positivity)).le)
            (pow_nonneg hn_pos.le p))
    _ = _ := by ring

private theorem norm_outerErrorTerm_tailSum_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {α β γ : ℝ} (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) :
    ‖2 * (Real.sqrt (n : ℝ) : ℂ) * ∑ j ∈ Finset.range p,
        (Real.gaussianTailMoment (n : ℝ) j (outerDelta γ) : ℂ) *
          (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) /
            (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ)‖ ≤
      (1 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * outerDelta γ + 2 * (p : ℝ)) *
        (((p : ℝ) + 1) / (outerDelta γ ^ 2 * Real.exp 1)) ^ (p + 1) *
        outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let δ := outerDelta γ
  have hd_pos := outerDelta_pos hγ
  have hd_le_half : δ ≤ 1 / 2 := outerDelta_le_half γ
  have hd_lt1 : δ < 1 := hd_le_half.trans_lt (by norm_num)
  have hc1 : 0 < Real.cosh γ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hγ.ne')
  have hct_nn : 0 ≤ outerCTilde α β γ p := outerCTilde_nonneg hβ hγ p
  have hG_pos : (0 : ℝ) < Real.Gamma ((p : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpref_bnd := outerPref_mul_exp_neg_two_mul_le hβ hβα hα0 hγ
  have hterm_le (j : ℕ) (hj : j < p) :
      2 * Real.sqrt (n : ℝ) *
        (Real.gaussianTailMoment (n : ℝ) j δ *
          |asymptoticCoeffReal α β j (Real.exp γ)| / Real.Gamma ((j : ℝ) + 1 / 2)) ≤
      (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) * outerCTilde α β γ p *
        Real.sqrt (n : ℝ) * Real.gaussianTailMoment (n : ℝ) j δ := by
    have hAj := abs_asymptoticCoeffReal_exp_le hγ hβ hβα hα0 j
    have hGj_pos : (0 : ℝ) < Real.Gamma ((j : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h42 : (2 * δ) ^ (2 * j + 1) = 2 * ((4 : ℝ) ^ j * δ ^ (2 * j + 1)) := by
      rw [mul_pow, pow_succ', show (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j by rw [pow_mul]; norm_num]
      ring
    have hAj_div : |asymptoticCoeffReal α β j (Real.exp γ)| / Real.Gamma ((j : ℝ) + 1 / 2) ≤
        (1 / 2) * (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) * outerCTilde α β γ j := by
      rw [div_le_iff₀ hGj_pos]
      have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
      have he2p : 0 < Real.exp γ + 1 := by positivity
      have hctj_nn : 0 ≤ outerCTilde α β γ j := outerCTilde_nonneg hβ hγ j
      calc |asymptoticCoeffReal α β j (Real.exp γ)|
          ≤ Real.Gamma ((j : ℝ) + 1 / 2) * Real.sqrt (Real.exp (2 * γ) - 1) /
              (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
                (Real.exp γ + 1) ^ β) *
              (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1))) *
              (1 / (2 * outerDelta γ) ^ (2 * j + 1)) := hAj
        _ = (Real.exp (-2 * γ) * (Real.sqrt (Real.exp (2 * γ) - 1) /
              (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
                (Real.exp γ + 1) ^ β))) *
              ((1 / 2) * outerCTilde α β γ j * Real.Gamma ((j : ℝ) + 1 / 2)) := by
            dsimp only [outerCTilde, δ] at *; rw [h42]
            field_simp [hGj_pos.ne', (Real.exp_pos γ).ne', (Real.rpow_pos_of_pos he1 α).ne',
              (Real.rpow_pos_of_pos he2p β).ne', (by linarith : β + 1 ≠ 0), hc1.ne',
              (Real.rpow_pos_of_pos Real.pi_pos (3 / 2 : ℝ)).ne', hd_pos.ne']
            rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) *
              ((1 / 2) * outerCTilde α β γ j * Real.Gamma ((j : ℝ) + 1 / 2)) :=
            mul_le_mul_of_nonneg_right hpref_bnd (by positivity)
        _ = (1 / 2) * (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) * outerCTilde α β γ j *
              Real.Gamma ((j : ℝ) + 1 / 2) := by ring
    have hAj_p := hAj_div.trans (mul_le_mul_of_nonneg_left (outerCTilde_mono hβ hγ hj.le)
      (by positivity))
    calc 2 * Real.sqrt (n : ℝ) *
          (Real.gaussianTailMoment (n : ℝ) j δ *
            |asymptoticCoeffReal α β j (Real.exp γ)| / Real.Gamma ((j : ℝ) + 1 / 2))
        = (2 * Real.sqrt (n : ℝ) * Real.gaussianTailMoment (n : ℝ) j δ) *
            (|asymptoticCoeffReal α β j (Real.exp γ)| / Real.Gamma ((j : ℝ) + 1 / 2)) := by ring
      _ ≤ (2 * Real.sqrt (n : ℝ) * Real.gaussianTailMoment (n : ℝ) j δ) *
            ((1 / 2) * (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) * outerCTilde α β γ p) :=
          mul_le_mul_of_nonneg_left hAj_p
            (mul_nonneg (by positivity) (Real.gaussianTailMoment_nonneg (n : ℝ) j δ))
      _ = (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) * outerCTilde α β γ p *
            Real.sqrt (n : ℝ) * Real.gaussianTailMoment (n : ℝ) j δ := by ring
  have hnorm_sum : ‖2 * (Real.sqrt (n : ℝ) : ℂ) * ∑ j ∈ Finset.range p,
        (Real.gaussianTailMoment (n : ℝ) j δ : ℂ) *
          (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) /
            (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ)‖ ≤
      (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) * outerCTilde α β γ p * Real.sqrt (n : ℝ) *
        ∑ j ∈ Finset.range p, Real.gaussianTailMoment (n : ℝ) j δ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.gaussianTailMoment_nonneg _ _ _), Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
    exact (hterm_le j hj).trans_eq (by ring)
  refine hnorm_sum.trans ?_
  have hpow_max : (n : ℝ) ^ (p + 1) * Real.exp (-(n : ℝ) * δ ^ 2) ≤
      (((p : ℝ) + 1) / (δ ^ 2 * Real.exp 1)) ^ (p + 1) := by
    have h := Real.pow_mul_exp_neg_mul_le (p + 1) (a := δ ^ 2) (t := (n : ℝ)) (by positivity)
      hn_pos.le
    simpa [Nat.cast_add, Nat.cast_one, neg_mul, mul_comm (δ ^ 2) (n : ℝ)] using h
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left hn_pos.le]; nlinarith
  have hpi_le_gamma : 1 / (2 * Real.pi ^ (3 / 2 : ℝ)) ≤ (1 / 2) * Real.Gamma ((p : ℝ) + 1 / 2) := by
    have h1 : 1 / (2 * Real.pi ^ (3 / 2 : ℝ)) ≤ Real.sqrt Real.pi / 4 := by
      have hpi3 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos,
          Real.rpow_one]
      rw [hpi3, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hpisq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      nlinarith [Real.pi_gt_three, hpisq]
    linarith [gamma_half_ge_of_one_le hp]
  by_cases hcond : (p : ℝ) ≤ (n : ℝ) ∧ 1 / (2 * δ) ≤ (n : ℝ)
  · have hsum_tail : ∑ j ∈ Finset.range p, Real.gaussianTailMoment (n : ℝ) j δ ≤
        ((p : ℝ) * ((p : ℝ) - 1) * δ / 2 + (p : ℝ)) * Real.exp (-(n : ℝ) * δ ^ 2) := by
      calc ∑ j ∈ Finset.range p, Real.gaussianTailMoment (n : ℝ) j δ
          ≤ ∑ j ∈ Finset.range p, (((j : ℝ) * δ + 1) * Real.exp (-(n : ℝ) * δ ^ 2)) := by
            refine Finset.sum_le_sum fun j hj ↦ Real.gaussianTailMoment_le_of_le hd_pos hd_lt1
              (le_trans (by exact_mod_cast (Finset.mem_range.mp hj).le) hcond.1) hcond.2
        _ = (∑ j ∈ Finset.range p, ((j : ℝ) * δ + 1)) * Real.exp (-(n : ℝ) * δ ^ 2) := by
            rw [← Finset.sum_mul]
        _ = ((p : ℝ) * ((p : ℝ) - 1) * δ / 2 + (p : ℝ)) * Real.exp (-(n : ℝ) * δ ^ 2) := by
            congr 1
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
              ← Finset.sum_mul]
            have hsum_nat : (∑ j ∈ Finset.range p, (j : ℝ)) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
              have h2 : 2 * ∑ j ∈ Finset.range p, j = p * (p - 1) := by
                simpa [mul_comm] using Finset.sum_range_id_mul_two p
              have h2r : (2 : ℝ) * ∑ j ∈ Finset.range p, (j : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
                have h2' : ((2 * ∑ j ∈ Finset.range p, j : ℕ) : ℝ) =
                    ((p * (p - 1) : ℕ) : ℝ) := by exact_mod_cast h2
                push_cast [Nat.cast_sub hp] at h2'
                exact h2'
              linarith
            rw [hsum_nat]; ring
    have hcoeff_nn : 0 ≤ (p : ℝ) * ((p : ℝ) - 1) * δ / 2 + (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp1_sub : 0 ≤ (p : ℝ) - 1 := by linarith
      positivity
    calc (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) * outerCTilde α β γ p * Real.sqrt (n : ℝ) *
          ∑ j ∈ Finset.range p, Real.gaussianTailMoment (n : ℝ) j δ
        ≤ ((1 / 2) * Real.Gamma ((p : ℝ) + 1 / 2)) * outerCTilde α β γ p * (n : ℝ) *
            (((p : ℝ) * ((p : ℝ) - 1) * δ / 2 + (p : ℝ)) * Real.exp (-(n : ℝ) * δ ^ 2)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hpi_le_gamma hct_nn) hsqrt_le
            (Real.sqrt_nonneg _) (by positivity)) hsum_tail
            (Finset.sum_nonneg fun j _ ↦ Real.gaussianTailMoment_nonneg _ _ _) (by positivity)
      _ = (1 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * δ + 2 * (p : ℝ)) *
            ((n : ℝ) ^ (p + 1) * Real.exp (-(n : ℝ) * δ ^ 2)) *
            outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
          rw [pow_succ (n : ℝ) p]; field_simp [pow_ne_zero p hn_pos.ne']; ring
      _ ≤ (1 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * δ + 2 * (p : ℝ)) *
            (((p : ℝ) + 1) / (δ ^ 2 * Real.exp 1)) ^ (p + 1) *
            outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_max (mul_nonneg (by norm_num) (by linarith))) hct_nn)
            hG_pos.le) (pow_nonneg hn_pos.le p)
  · have hde_lt : δ * Real.exp 1 < 4 := by nlinarith [Real.exp_one_lt_three]
    have hd2e_lt : δ ^ 2 * Real.exp 1 < 1 := by
      have hd2 : δ ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [Real.exp_one_lt_three]
    have hn_lt_base : (n : ℝ) < ((p : ℝ) + 1) / (δ ^ 2 * Real.exp 1) := by
      rcases not_and_or.mp hcond with hnp | hnδ
      · have h1 : (n : ℝ) < (p : ℝ) + 1 := by linarith [not_le.mp hnp]
        exact h1.trans ((lt_div_iff₀ (by positivity)).mpr
          (by nlinarith [show (0 : ℝ) < (p : ℝ) + 1 by positivity]))
      · have h1 : (n : ℝ) < 1 / (2 * δ) := not_le.mp hnδ
        have h2 : 1 / (2 * δ) ≤ 2 / (δ ^ 2 * Real.exp 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.exp_pos 1]
        have h3 : 2 / (δ ^ 2 * Real.exp 1) ≤ ((p : ℝ) + 1) / (δ ^ 2 * Real.exp 1) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          linarith
        exact h1.trans_le (h2.trans h3)
    have hbase_ge1 : 1 ≤ ((p : ℝ) + 1) / (δ ^ 2 * Real.exp 1) :=
      (hn_ge1.trans hn_lt_base.le)
    have hnp_le : (n : ℝ) ^ p ≤ (((p : ℝ) + 1) / (δ ^ 2 * Real.exp 1)) ^ (p + 1) :=
      (pow_le_pow_left₀ hn_pos.le hn_lt_base.le p).trans
        (pow_le_pow_right₀ hbase_ge1 (Nat.le_succ p))
    have hsum_tail : (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) * outerCTilde α β γ p * Real.sqrt (n : ℝ) *
          ∑ j ∈ Finset.range p, Real.gaussianTailMoment (n : ℝ) j δ ≤
        (p : ℝ) / (2 * Real.pi ^ (3 / 2 : ℝ)) * (n : ℝ) ^ p * outerCTilde α β γ p *
          Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
      have hterm_j (j : ℕ) (hj : j < p) :
          Real.sqrt (n : ℝ) * Real.gaussianTailMoment (n : ℝ) j δ ≤
            Real.Gamma ((p : ℝ) + 1 / 2) := by
        have hz := Real.gaussianTailMoment_le_zero hn_pos j hd_pos.le
        have hpow_j : (n : ℝ) ^ ((j : ℝ) + 1 / 2) = (n : ℝ) ^ j * Real.sqrt (n : ℝ) := by
          rw [Real.rpow_add hn_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        have hnj_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ j := one_le_pow₀ hn_ge1
        calc Real.sqrt (n : ℝ) * Real.gaussianTailMoment (n : ℝ) j δ
            ≤ Real.sqrt (n : ℝ) *
                (Real.Gamma ((j : ℝ) + 1 / 2) / (2 * ((n : ℝ) ^ j * Real.sqrt (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left (hz.trans_eq (by rw [hpow_j])) (Real.sqrt_nonneg _)
          _ = (Real.Gamma ((j : ℝ) + 1 / 2) / 2) / (n : ℝ) ^ j := by
              field_simp [(Real.sqrt_pos.mpr hn_pos).ne', pow_ne_zero j hn_pos.ne']
          _ ≤ Real.Gamma ((j : ℝ) + 1 / 2) / 2 := div_le_self (by positivity) hnj_ge1
          _ ≤ Real.Gamma ((p : ℝ) + 1 / 2) := by linarith [gamma_half_le_two_mul hj hp]
      have hsum_j : Real.sqrt (n : ℝ) * ∑ j ∈ Finset.range p,
            Real.gaussianTailMoment (n : ℝ) j δ ≤ (p : ℝ) * Real.Gamma ((p : ℝ) + 1 / 2) := by
        rw [Finset.mul_sum]
        calc ∑ j ∈ Finset.range p, Real.sqrt (n : ℝ) * Real.gaussianTailMoment (n : ℝ) j δ
            ≤ ∑ _j ∈ Finset.range p, Real.Gamma ((p : ℝ) + 1 / 2) :=
              Finset.sum_le_sum fun j hj ↦ hterm_j j (Finset.mem_range.mp hj)
          _ = (p : ℝ) * Real.Gamma ((p : ℝ) + 1 / 2) := by simp
      calc (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) * outerCTilde α β γ p * Real.sqrt (n : ℝ) *
            ∑ j ∈ Finset.range p, Real.gaussianTailMoment (n : ℝ) j δ
          = (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) * outerCTilde α β γ p *
              (Real.sqrt (n : ℝ) * ∑ j ∈ Finset.range p, Real.gaussianTailMoment (n : ℝ) j δ) := by
            ring
        _ ≤ (1 / (2 * Real.pi ^ (3 / 2 : ℝ))) * outerCTilde α β γ p *
              ((p : ℝ) * Real.Gamma ((p : ℝ) + 1 / 2)) :=
            mul_le_mul_of_nonneg_left hsum_j (by positivity)
        _ = (p : ℝ) / (2 * Real.pi ^ (3 / 2 : ℝ)) * (n : ℝ) ^ p * outerCTilde α β γ p *
              Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
            field_simp [pow_ne_zero p hn_pos.ne']
    have hp_coeff : (p : ℝ) / (2 * Real.pi ^ (3 / 2 : ℝ)) ≤
        (1 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * δ + 2 * (p : ℝ)) := by
      have hpi_gt : (1 : ℝ) < Real.pi ^ (3 / 2 : ℝ) :=
        Real.one_lt_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
      have h2p : (p : ℝ) / (2 * Real.pi ^ (3 / 2 : ℝ)) ≤ (p : ℝ) / 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg p) zero_lt_two (by linarith)
      have hnn : 0 ≤ (p : ℝ) * ((p : ℝ) - 1) * δ := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have hp1_sub : 0 ≤ (p : ℝ) - 1 := by linarith
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hp1_sub) hd_pos.le
      linarith
    refine hsum_tail.trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hn_pos.le p))
    have hcoeff_nn : 0 ≤ (1 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * δ + 2 * (p : ℝ)) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp1_sub : 0 ≤ (p : ℝ) - 1 := by linarith
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hp_coeff hnp_le (by positivity) hcoeff_nn) hct_nn) hG_pos.le

private theorem outerCTilde_ge_81 {α β γ : ℝ} (hβ : -1 < β) (hβ0 : β ≤ 0) (hγ : 0 < γ)
    (p : ℕ) :
    10 * 81 * 2 * Real.exp (2 * γ) ≤ outerCTilde α β γ p := by
  let δ := outerDelta γ
  have hd_pos := outerDelta_pos hγ
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hc1 : 0 < Real.cosh γ - 1 := sub_pos.mpr hc
  have hc2 : 0 < Real.cosh γ + 2 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have h4d2 : (4 : ℝ) ^ p * δ ^ (2 * p + 1) ≤ δ := by
    have h1 : (4 : ℝ) ^ p * δ ^ (2 * p + 1) = (4 * δ ^ 2) ^ p * δ := by
      rw [mul_pow, ← pow_mul, pow_succ]; ring
    rw [h1]
    exact mul_le_of_le_one_left hd_pos.le
      (pow_le_one₀ (by positivity) (four_mul_outerDelta_sq_le_one hγ))
  have hinv_d : 2 ≤ 1 / ((4 : ℝ) ^ p * δ ^ (2 * p + 1)) := by
    have hd_half : δ ≤ 1 / 2 := outerDelta_le_half γ
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hc_pow : 81 ≤ (Real.cosh γ + 2) ^ 4 := by
    have h2 : 9 ≤ (Real.cosh γ + 2) ^ 2 := by nlinarith
    nlinarith
  have hc_div : 81 ≤ (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have hbeta : β + 1 ≤ 1 := by linarith
    have hnum : (Real.cosh γ + 2) ^ 4 * (Real.cosh γ - 1) ≤ (Real.cosh γ + 2) ^ 5 := by
      nlinarith [show 0 ≤ (Real.cosh γ + 2) ^ 4 by positivity]
    nlinarith [mul_le_mul_of_nonneg_right hbeta hc1.le]
  have hten : 10 * 81 ≤ 10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hc_div (by norm_num)
  dsimp only [outerCTilde]
  calc 10 * 81 * 2 * Real.exp (2 * γ)
      = Real.exp (2 * γ) * 2 * (10 * 81) := by ring
    _ ≤ Real.exp (2 * γ) * (1 / ((4 : ℝ) ^ p * δ ^ (2 * p + 1))) *
          (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv_d (Real.exp_pos _).le) hten
          (by norm_num) (by positivity)
    _ = Real.exp (2 * γ) / ((4 : ℝ) ^ p * outerDelta γ ^ (2 * p + 1)) *
          (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1))) := by ring

private theorem outerCTilde_ge_243 {α β γ : ℝ} (hβ : -1 < β) (hβα : β ≤ α) (hγ : 0 < γ)
    (p : ℕ) :
    10 * 243 * 2 * Real.exp (2 * γ) / ((α + 1) * (Real.cosh γ - 1)) ≤ outerCTilde α β γ p := by
  let δ := outerDelta γ
  have hd_pos := outerDelta_pos hγ
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hc1 : 0 < Real.cosh γ - 1 := sub_pos.mpr hc
  have hc2 : 0 < Real.cosh γ + 2 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have h4d2 : (4 : ℝ) ^ p * δ ^ (2 * p + 1) ≤ δ := by
    have h1 : (4 : ℝ) ^ p * δ ^ (2 * p + 1) = (4 * δ ^ 2) ^ p * δ := by
      rw [mul_pow, ← pow_mul, pow_succ]; ring
    rw [h1]
    exact mul_le_of_le_one_left hd_pos.le
      (pow_le_one₀ (by positivity) (four_mul_outerDelta_sq_le_one hγ))
  have hinv_d : 2 ≤ 1 / ((4 : ℝ) ^ p * δ ^ (2 * p + 1)) := by
    have hd_half : δ ≤ 1 / 2 := outerDelta_le_half γ
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hc5 : 243 ≤ (Real.cosh γ + 2) ^ 5 := by
    have h2 : 9 ≤ (Real.cosh γ + 2) ^ 2 := by nlinarith
    have h4 : 81 ≤ (Real.cosh γ + 2) ^ 4 := by nlinarith
    nlinarith
  have hden : (β + 1) * (Real.cosh γ - 1) ≤ (α + 1) * (Real.cosh γ - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hc1.le
  dsimp only [outerCTilde]
  calc 10 * 243 * 2 * Real.exp (2 * γ) / ((α + 1) * (Real.cosh γ - 1))
      = Real.exp (2 * γ) * 2 * (10 * 243 / ((α + 1) * (Real.cosh γ - 1))) := by ring
    _ ≤ Real.exp (2 * γ) * (1 / ((4 : ℝ) ^ p * δ ^ (2 * p + 1))) *
          (10 * (Real.cosh γ + 2) ^ 5 / ((β + 1) * (Real.cosh γ - 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv_d (Real.exp_pos _).le)
          (div_le_div₀ (by positivity) (by linarith) (by positivity) hden)
          (by positivity) (by positivity)
    _ = _ := by ring

private theorem norm_outerIScale_tail_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {α β γ : ℝ} (hβ : -1 < β) (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) :
    ‖(outerIScale n α β γ : ℂ) * (outerI1 n α β γ + outerI3 n α β γ)‖ ≤
      (1 / 2 : ℝ) * (((p : ℝ) + 1) / (outerDelta γ ^ 2 * Real.exp 1)) ^ (p + 1) *
        outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hα : -1 < α := hβ.trans_le hβα
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hα1 : 0 < α + 1 := by linarith
  have hc1 : 0 < Real.cosh γ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hγ.ne')
  let δ := outerDelta γ
  have hd_pos := outerDelta_pos hγ
  have hsc_nn := outerIScale_nonneg n α β hγ
  have hI1 := norm_outerIScale_mul_outerI1_le_exp hn hβ hβα hα0 hγ
  have hI3 := norm_outerIScale_mul_outerI3_le_exp hn hβ hβα hα0 hγ
  have hd2_le_2g : δ ^ 2 ≤ 2 * γ := by linarith [four_mul_outerDelta_sq_le_two_mul hγ]
  have hexp_le : Real.exp (-2 * (n : ℝ) * γ + 2 * γ) ≤ Real.exp (-(n : ℝ) * δ ^ 2 + 2 * γ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have htri : ‖(outerIScale n α β γ : ℂ) * (outerI1 n α β γ + outerI3 n α β γ)‖ ≤
      2 * (Real.sqrt (Real.pi * (n : ℝ)) + 1 / ((α + 1) * (Real.cosh γ - 1)) * Real.sqrt (n : ℝ)) *
        Real.exp (2 * γ) * Real.exp (-(n : ℝ) * δ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_nn]
    calc outerIScale n α β γ * ‖outerI1 n α β γ + outerI3 n α β γ‖
        ≤ outerIScale n α β γ * ‖outerI1 n α β γ‖ + outerIScale n α β γ * ‖outerI3 n α β γ‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hsc_nn
      _ ≤ 2 * (Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * δ ^ 2 + 2 * γ) +
            Real.sqrt (n : ℝ) * Real.exp (-2 * (n : ℝ) * γ + 2 * γ) /
              ((α + 1) * (Real.cosh γ - 1))) := by linarith
      _ ≤ 2 * (Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * δ ^ 2 + 2 * γ) +
            Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * δ ^ 2 + 2 * γ) /
              ((α + 1) * (Real.cosh γ - 1))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)) (by positivity))) zero_le_two
      _ = 2 * (Real.sqrt (Real.pi * (n : ℝ)) + 1 / ((α + 1) * (Real.cosh γ - 1)) *
            Real.sqrt (n : ℝ)) * Real.exp (2 * γ) * Real.exp (-(n : ℝ) * δ ^ 2) := by
          rw [Real.exp_add]; ring
  have hct_lb1 := outerCTilde_ge_81 (α := α) hβ hβ0 hγ p
  have hct_lb2 := outerCTilde_ge_243 hβ hβα hγ p
  have hsqrt_pi : Real.sqrt Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
  have hcoeff_comb : 2 * (Real.sqrt Real.pi + 1 / ((α + 1) * (Real.cosh γ - 1))) *
        Real.exp (2 * γ) ≤ (1 / 4 : ℝ) * outerCTilde α β γ p := by
    have h1 : 2 * Real.sqrt Real.pi * Real.exp (2 * γ) ≤ (1 / 8 : ℝ) * outerCTilde α β γ p := by
      nlinarith [Real.exp_pos (2 * γ)]
    have h2 : 2 * (1 / ((α + 1) * (Real.cosh γ - 1))) * Real.exp (2 * γ) ≤
        (1 / 8 : ℝ) * outerCTilde α β γ p := by
      calc 2 * (1 / ((α + 1) * (Real.cosh γ - 1))) * Real.exp (2 * γ)
          = (1 / 8 : ℝ) * (16 * Real.exp (2 * γ) / ((α + 1) * (Real.cosh γ - 1))) := by ring
        _ ≤ (1 / 8 : ℝ) *
              (10 * 243 * 2 * Real.exp (2 * γ) / ((α + 1) * (Real.cosh γ - 1))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by nlinarith [Real.exp_pos (2 * γ)]) (by positivity))
              (by norm_num)
        _ ≤ (1 / 8 : ℝ) * outerCTilde α β γ p :=
            mul_le_mul_of_nonneg_left hct_lb2 (by norm_num)
    linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left hn_pos.le]; nlinarith [hn_ge1]
  have hpow_max : (n : ℝ) ^ (p + 1) * Real.exp (-(n : ℝ) * δ ^ 2) ≤
      (((p : ℝ) + 1) / (δ ^ 2 * Real.exp 1)) ^ (p + 1) := by
    have h := Real.pow_mul_exp_neg_mul_le (p + 1) (a := δ ^ 2) (t := (n : ℝ)) (by positivity)
      hn_pos.le
    simpa [Nat.cast_add, Nat.cast_one, neg_mul, mul_comm (δ ^ 2) (n : ℝ)] using h
  have hG_ge : 1 / 2 ≤ Real.Gamma ((p : ℝ) + 1 / 2) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    linarith [gamma_half_ge_of_one_le hp]
  have hct_nn' : 0 ≤ outerCTilde α β γ p := outerCTilde_nonneg hβ hγ p
  have hpre : 2 * (Real.sqrt (Real.pi * (n : ℝ)) + 1 / ((α + 1) * (Real.cosh γ - 1)) *
        Real.sqrt (n : ℝ)) * Real.exp (2 * γ) ≤
      (1 / 2 : ℝ) * outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) * (n : ℝ) := by
    rw [Real.sqrt_mul Real.pi_pos.le]
    calc 2 * (Real.sqrt Real.pi * Real.sqrt (n : ℝ) + 1 / ((α + 1) * (Real.cosh γ - 1)) *
          Real.sqrt (n : ℝ)) * Real.exp (2 * γ)
        = (2 * (Real.sqrt Real.pi + 1 / ((α + 1) * (Real.cosh γ - 1))) * Real.exp (2 * γ)) *
            Real.sqrt (n : ℝ) := by ring
      _ ≤ ((1 / 4 : ℝ) * outerCTilde α β γ p) * (n : ℝ) :=
          mul_le_mul hcoeff_comb hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = ((1 / 2 : ℝ) * outerCTilde α β γ p * (1 / 2 : ℝ)) * (n : ℝ) := by ring
      _ ≤ ((1 / 2 : ℝ) * outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hG_ge (by positivity)) hn_pos.le
  have hnp_ne : (n : ℝ) ^ p ≠ 0 := pow_ne_zero p hn_pos.ne'
  calc ‖(outerIScale n α β γ : ℂ) * (outerI1 n α β γ + outerI3 n α β γ)‖
      ≤ 2 * (Real.sqrt (Real.pi * (n : ℝ)) + 1 / ((α + 1) * (Real.cosh γ - 1)) *
          Real.sqrt (n : ℝ)) * Real.exp (2 * γ) * Real.exp (-(n : ℝ) * δ ^ 2) := htri
    _ ≤ ((1 / 2 : ℝ) * outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) * (n : ℝ)) *
          Real.exp (-(n : ℝ) * δ ^ 2) :=
        mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
    _ = (1 / 2 : ℝ) * ((n : ℝ) ^ (p + 1) * Real.exp (-(n : ℝ) * δ ^ 2)) *
          outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
        rw [pow_succ (n : ℝ) p,
          show (1 / 2 : ℝ) * ((n : ℝ) ^ p * (n : ℝ) * Real.exp (-(n : ℝ) * δ ^ 2)) *
              outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p =
            (1 / 2 : ℝ) * outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) * (n : ℝ) *
              Real.exp (-(n : ℝ) * δ ^ 2) * ((n : ℝ) ^ p / (n : ℝ) ^ p) by ring,
          div_self hnp_ne, mul_one]
    _ ≤ (1 / 2 : ℝ) * (((p : ℝ) + 1) / (δ ^ 2 * Real.exp 1)) ^ (p + 1) *
          outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_max (by norm_num)) hct_nn')
          (Real.Gamma_pos_of_pos (by positivity)).le) (pow_nonneg hn_pos.le p)

/-- **Lemma 4** (`\label{Le:epsilon}`): for all integers `1 ≤ p` and `1 ≤ n`, `-1 < β ≤ α ≤ 0`,
and `0 < γ`, `‖outerZeta n α β γ p‖ ≤
  outerC α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p`. -/
theorem norm_outerZeta_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) :
    ‖outerZeta n α β γ p‖ ≤ outerC α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hG_pos : (0 : ℝ) < Real.Gamma ((p : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2g : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  have hct_nn : 0 ≤ outerCTilde α β γ p := outerCTilde_nonneg hβ hγ p
  have hrem := norm_outerErrorTerm_rem_le hn hβ hβα hα0 hγ p
  have hsum := norm_outerErrorTerm_tailSum_le hn hp hβ hβα hα0 hγ
  have htail := norm_outerIScale_tail_le hn hp hβ hβα hα0 hγ
  have hpi_le_one : 1 / (2 * Real.pi ^ (3 / 2 : ℝ)) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 2 * Real.pi ^ (3 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ Real.pi ^ (3 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
      linarith
    exact div_le_one_of_le₀ h1 (by positivity)
  have htri : ‖outerZeta n α β γ p‖ ≤
      1 / (2 * Real.pi ^ (3 / 2 : ℝ)) * outerCTilde α β γ p *
        Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p +
      (1 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * outerDelta γ + 2 * (p : ℝ)) *
        (((p : ℝ) + 1) / (outerDelta γ ^ 2 * Real.exp 1)) ^ (p + 1) *
        outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p +
      (1 / 2 : ℝ) * (((p : ℝ) + 1) / (outerDelta γ ^ 2 * Real.exp 1)) ^ (p + 1) *
        outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
    rw [outerZeta_def]
    refine (norm_add_le _ _).trans (add_le_add ((?_: ‖outerErrorTerm n α β γ p‖ ≤ _)) htail)
    rw [outerErrorTerm_def]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hsum)
    have hpref_nn : 0 ≤ Real.sqrt ((n : ℝ) * (Real.exp (2 * γ) - 1)) /
        (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp γ * (Real.exp γ - 1) ^ α *
          (Real.exp γ + 1) ^ β) := by positivity
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpref_nn]
    exact hrem
  refine htri.trans ?_
  have h1 : 1 / (2 * Real.pi ^ (3 / 2 : ℝ)) * outerCTilde α β γ p *
      Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p ≤
      outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hct_nn hpi_le_one) hG_pos.le) (pow_nonneg hn_pos.le p)
  calc 1 / (2 * Real.pi ^ (3 / 2 : ℝ)) * outerCTilde α β γ p *
        Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p +
      (1 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * outerDelta γ + 2 * (p : ℝ)) *
        (((p : ℝ) + 1) / (outerDelta γ ^ 2 * Real.exp 1)) ^ (p + 1) *
        outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p +
      (1 / 2 : ℝ) * (((p : ℝ) + 1) / (outerDelta γ ^ 2 * Real.exp 1)) ^ (p + 1) *
        outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p
      ≤ outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p +
          (1 / 4 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1) * outerDelta γ + 2 * (p : ℝ)) *
            (((p : ℝ) + 1) / (outerDelta γ ^ 2 * Real.exp 1)) ^ (p + 1) *
            outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p +
          (1 / 2 : ℝ) * (((p : ℝ) + 1) / (outerDelta γ ^ 2 * Real.exp 1)) ^ (p + 1) *
            outerCTilde α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by linarith
    _ = outerC α β γ p * Real.Gamma ((p : ℝ) + 1 / 2) / (n : ℝ) ^ p := by
        rw [outerC_def]; change _ = (_ * outerCTilde α β γ p) * _ / _; ring

/-! ### Reality, Theorem 1 (`\label{Th:C1}`, `\label{Eq:Jacobiu1}`), and Witness -/

/-- Reality `(outerZeta n α β γ p).im = 0` for `1 ≤ n`, `-1 < β ≤ α ≤ 0`, and `0 < γ`. -/
theorem outerZeta_im_eq_zero {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β) (hβα : β ≤ α)
    (hα0 : α ≤ 0) (hγ : 0 < γ) (p : ℕ) :
    (outerZeta n α β γ p).im = 0 := by
  have hexp := outerIScale_mul_outerI2_eq_expansion hn hβ hβα hα0 hγ p
  have him_lhs : ((outerIScale n α β γ : ℂ) * outerI2 n α β γ).im = 0 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      outerI2_im_eq_zero n α β hγ, mul_zero]
  have him_sum : (∑ j ∈ Finset.range p,
      (asymptoticCoeffReal α β j (Real.exp γ) : ℂ) / (n : ℂ) ^ j).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show (n : ℂ) ^ j = (((n : ℝ) ^ j : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_div,
      Complex.ofReal_im]
  have him_err : (outerErrorTerm n α β γ p).im = 0 := by
    have h := congrArg Complex.im hexp
    rw [him_lhs, Complex.add_im, him_sum, zero_add] at h
    exact h.symm
  rw [outerZeta_def, Complex.add_im, him_err, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, outerI1_add_outerI3_im n α β hγ, mul_zero]

/-- One-step shift identity `outerZeta n α β γ p = A_p(e^γ) / n^p + outerZeta n α β γ (p + 1)`. -/
theorem outerZeta_eq_first_term_add_succ {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) (p : ℕ) :
    outerZeta n α β γ p =
      (asymptoticCoeffReal α β p (Real.exp γ) : ℂ) / (n : ℂ) ^ p +
        outerZeta n α β γ (p + 1) := by
  have h1 := outerIScale_mul_outerI2_eq_expansion hn hβ hβα hα0 hγ p
  have h2 := outerIScale_mul_outerI2_eq_expansion hn hβ hβα hα0 hγ (p + 1)
  rw [Finset.sum_range_succ, add_assoc] at h2
  have herr : outerErrorTerm n α β γ p =
      (asymptoticCoeffReal α β p (Real.exp γ) : ℂ) / (n : ℂ) ^ p +
        outerErrorTerm n α β γ (p + 1) := by
    linear_combination h1.symm + h2
  rw [outerZeta_def, outerZeta_def, herr]; ring

/-- Sharpened norm bound `‖outerZeta n α β γ p‖ ≤ outerCHat n α β γ p / (n : ℝ) ^ p`. -/
theorem norm_outerZeta_le_outerCHat {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) (p : ℕ) :
    ‖outerZeta n α β γ p‖ ≤ outerCHat n α β γ p / (n : ℝ) ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsplit := outerZeta_eq_first_term_add_succ hn hβ hβα hα0 hγ p
  have hsucc : ‖outerZeta n α β γ (p + 1)‖ ≤
      outerC α β γ (p + 1) * Real.Gamma (((p + 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ) ^ (p + 1) :=
    norm_outerZeta_le hn (Nat.succ_pos p) hβ hβα hα0 hγ
  have h1 : ‖(asymptoticCoeffReal α β p (Real.exp γ) : ℂ) / (n : ℂ) ^ p‖ =
      |asymptoticCoeffReal α β p (Real.exp γ)| / (n : ℝ) ^ p := by
    rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
  have h2 : outerC α β γ (p + 1) * Real.Gamma (((p + 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ) ^ (p + 1) =
      |outerC α β γ (p + 1) * Real.Gamma ((p : ℝ) + 3 / 2) / (n : ℝ)| / (n : ℝ) ^ p := by
    have hC_nn : 0 ≤ outerC α β γ (p + 1) := outerC_nonneg hβ hγ (Nat.succ_pos p)
    have hG_nn : 0 ≤ Real.Gamma ((p : ℝ) + 3 / 2) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    rw [Nat.cast_add, Nat.cast_one, show (p : ℝ) + 1 + 1 / 2 = (p : ℝ) + 3 / 2 by ring,
      abs_of_nonneg (div_nonneg (mul_nonneg hC_nn hG_nn) hn_pos.le), pow_succ']
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [h1]
  calc |asymptoticCoeffReal α β p (Real.exp γ)| / (n : ℝ) ^ p +
        ‖outerZeta n α β γ (p + 1)‖
      ≤ |asymptoticCoeffReal α β p (Real.exp γ)| / (n : ℝ) ^ p +
          |outerC α β γ (p + 1) * Real.Gamma ((p : ℝ) + 3 / 2) / (n : ℝ)| / (n : ℝ) ^ p :=
        add_le_add le_rfl (hsucc.trans_eq h2)
    _ = outerCHat n α β γ p / (n : ℝ) ^ p := by rw [outerCHat_def, add_div]

/-- **Theorem 1** (`\label{Th:C1}`, `\label{Eq:Jacobiu1}`): for all `1 ≤ n`, `-1 < β ≤ α ≤ 0`,
`0 < γ`, and `p : ℕ`, the real Jacobi polynomial `P_n^{(α, β)}(cosh γ)` admits the exact
asymptotic expansion with error term `(outerZeta n α β γ p).re` satisfying
`|(outerZeta n α β γ p).re| ≤ outerCHat n α β γ p / (n : ℝ) ^ p`. -/
theorem jacobiPoly_eval_cosh_asymptotic {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) (p : ℕ) :
    (Polynomial.jacobiPoly ℝ α β n).eval (Real.cosh γ) =
      (2 : ℝ) ^ (α + β) * Real.exp (γ * ((n : ℝ) + α + β + 1)) /
        ((Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β *
          Real.sqrt ((n : ℝ) * Real.pi * (Real.exp (2 * γ) - 1))) *
        ((∑ j ∈ Finset.range p, asymptoticCoeffReal α β j (Real.exp γ) / (n : ℝ) ^ j) +
          (outerZeta n α β γ p).re) ∧
      |(outerZeta n α β γ p).re| ≤ outerCHat n α β γ p / (n : ℝ) ^ p := by
  have hα : -1 < α := hβ.trans_le hβα
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hc_sub : 0 < Real.cosh γ - 1 := sub_pos.mpr hc
  have hc_add : 0 < Real.cosh γ + 1 := by linarith
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  have h2g : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hsc_pos : 0 < outerIScale n α β γ := by rw [outerIScale_eq n α β hγ]; positivity
  have hzeta_im := outerZeta_im_eq_zero hn hβ hβα hα0 hγ p
  have hzeta_real : (((outerZeta n α β γ p).re : ℝ) : ℂ) = outerZeta n α β γ p :=
    Complex.ext rfl (by simpa using hzeta_im.symm)
  have h_sum_real : (outerI1 n α β γ + outerI2 n α β γ + outerI3 n α β γ) =
      ((outerIScale n α β γ : ℂ)⁻¹) *
        (((∑ j ∈ Finset.range p, asymptoticCoeffReal α β j (Real.exp γ) / (n : ℝ) ^ j) +
          (outerZeta n α β γ p).re : ℝ) : ℂ) := by
    have hI2 := outerIScale_mul_outerI2_eq_expansion hn hβ hβα hα0 hγ p
    have hsc_ne : (outerIScale n α β γ : ℂ) ≠ 0 := by exact_mod_cast hsc_pos.ne'
    have hprod : (outerIScale n α β γ : ℂ) *
        (outerI1 n α β γ + outerI2 n α β γ + outerI3 n α β γ) =
        (((∑ j ∈ Finset.range p, asymptoticCoeffReal α β j (Real.exp γ) / (n : ℝ) ^ j) +
          (outerZeta n α β γ p).re : ℝ) : ℂ) := by
      rw [show outerI1 n α β γ + outerI2 n α β γ + outerI3 n α β γ =
          outerI2 n α β γ + (outerI1 n α β γ + outerI3 n α β γ) by ring,
        mul_add, hI2, add_assoc, ← outerZeta_def, ← hzeta_real]
      push_cast; rfl
    calc outerI1 n α β γ + outerI2 n α β γ + outerI3 n α β γ
        = (outerIScale n α β γ : ℂ)⁻¹ * ((outerIScale n α β γ : ℂ) *
            (outerI1 n α β γ + outerI2 n α β γ + outerI3 n α β γ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsc_ne, one_mul]
      _ = _ := by rw [hprod]
  have hcosh_sub_eq : Real.cosh γ - 1 = (Real.exp γ - 1) ^ 2 / (2 * Real.exp γ) := by
    rw [Real.cosh_eq]; field_simp [(Real.exp_pos γ).ne']
    have h1 : Real.exp γ * Real.exp (-γ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_sub, mul_add, h1]; ring
  have hcosh_add_eq : Real.cosh γ + 1 = (Real.exp γ + 1) ^ 2 / (2 * Real.exp γ) := by
    rw [Real.cosh_eq]; field_simp [(Real.exp_pos γ).ne']
    have h1 : Real.exp γ * Real.exp (-γ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination h1
  have hpow_sub : (Real.cosh γ - 1) ^ (-α) =
      (2 : ℝ) ^ α * Real.exp (α * γ) * (Real.exp γ - 1) ^ (-2 * α) := by
    rw [hcosh_sub_eq, Real.div_rpow (sq_nonneg _) (by positivity),
      Real.mul_rpow zero_le_two (Real.exp_pos γ).le, div_eq_mul_inv, mul_inv,
      Real.rpow_neg zero_le_two, inv_inv,
      Real.rpow_neg (Real.exp_pos γ).le, inv_inv,
      ← Real.exp_mul, show γ * α = α * γ by ring,
      ← Real.rpow_natCast (Real.exp γ - 1) 2, ← Real.rpow_mul he1.le,
      show (2 : ℕ) * (-α) = -2 * α by push_cast; ring]
    ring
  have hpow_add : (Real.cosh γ + 1) ^ (-β) =
      (2 : ℝ) ^ β * Real.exp (β * γ) * (Real.exp γ + 1) ^ (-2 * β) := by
    rw [hcosh_add_eq, Real.div_rpow (sq_nonneg _) (by positivity),
      Real.mul_rpow zero_le_two (Real.exp_pos γ).le, div_eq_mul_inv, mul_inv,
      Real.rpow_neg zero_le_two, inv_inv,
      Real.rpow_neg (Real.exp_pos γ).le, inv_inv,
      ← Real.exp_mul, show γ * β = β * γ by ring,
      ← Real.rpow_natCast (Real.exp γ + 1) 2, ← Real.rpow_mul he2.le,
      show (2 : ℕ) * (-β) = -2 * β by push_cast; ring]
    ring
  have hpref_real : (Real.cosh γ - 1) ^ (-α) * (Real.cosh γ + 1) ^ (-β) *
      (outerIScale n α β γ)⁻¹ =
      (2 : ℝ) ^ (α + β) * Real.exp (γ * ((n : ℝ) + α + β + 1)) /
        ((Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β *
          Real.sqrt ((n : ℝ) * Real.pi * (Real.exp (2 * γ) - 1))) := by
    rw [hpow_sub, hpow_add, outerIScale_eq n α β hγ, inv_div,
      Real.rpow_add two_pos α β,
      show γ * ((n : ℝ) + α + β + 1) = α * γ + β * γ + (n : ℝ) * γ + γ by ring,
      Real.exp_add, Real.exp_add, Real.exp_add,
      show -2 * α = -α + -α by ring, show -2 * β = -β + -β by ring,
      Real.rpow_add he1, Real.rpow_add he2, Real.rpow_neg he1.le, Real.rpow_neg he2.le]
    have hsqrt_ne : Real.sqrt ((n : ℝ) * Real.pi * (Real.exp (2 * γ) - 1)) ≠ 0 := by positivity
    field_simp [(Real.rpow_pos_of_pos he1 α).ne', (Real.rpow_pos_of_pos he2 β).ne',
      hsqrt_ne]
  refine ⟨?_, ?_⟩
  · have hsch := jacobiPoly_eval_cosh_eq_outerI_sum n hα hβ hγ
    rw [h_sum_real] at hsch
    have hpow1 : ((Real.cosh γ - 1 : ℝ) : ℂ) ^ (-(α : ℂ)) =
        (((Real.cosh γ - 1) ^ (-α) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hc_sub.le]
    have hpow2 : ((Real.cosh γ + 1 : ℝ) : ℂ) ^ (-(β : ℂ)) =
        (((Real.cosh γ + 1) ^ (-β) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hc_add.le]
    have hrhs : ((Real.cosh γ - 1 : ℝ) : ℂ) ^ (-(α : ℂ)) *
        ((Real.cosh γ + 1 : ℝ) : ℂ) ^ (-(β : ℂ)) *
        ((outerIScale n α β γ : ℂ)⁻¹ *
          (((∑ j ∈ Finset.range p, asymptoticCoeffReal α β j (Real.exp γ) / (n : ℝ) ^ j) +
            (outerZeta n α β γ p).re : ℝ) : ℂ)) =
        ((((Real.cosh γ - 1) ^ (-α) * (Real.cosh γ + 1) ^ (-β)) *
          ((outerIScale n α β γ)⁻¹ *
            ((∑ j ∈ Finset.range p, asymptoticCoeffReal α β j (Real.exp γ) / (n : ℝ) ^ j) +
              (outerZeta n α β γ p).re)) : ℝ) : ℂ) := by
      rw [hpow1, hpow2, ← Complex.ofReal_inv]
      simp only [Complex.ofReal_mul]
    have hreal := Complex.ofReal_inj.mp (hsch.trans hrhs)
    rw [hreal, ← mul_assoc, hpref_real]
  · have hnorm_re : |(outerZeta n α β γ p).re| = ‖outerZeta n α β γ p‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]; exact congrArg norm hzeta_real
    rw [hnorm_re]
    exact norm_outerZeta_le_outerCHat hn hβ hβα hα0 hγ p

/-- Unconditional non-vacuity witness for Theorem 1 (`jacobiPoly_eval_cosh_asymptotic`) at
`α = -1 / 2`, `β = -1 / 2`, `γ = 1`, `n = 1`, `p = 1`. -/
theorem outerTheorem1_nonvacuous :
    ∃ (n p : ℕ) (α β γ : ℝ), 1 ≤ n ∧ 1 ≤ p ∧ -1 < β ∧ β ≤ α ∧ α ≤ 0 ∧ 0 < γ ∧
      (Polynomial.jacobiPoly ℝ α β n).eval (Real.cosh γ) =
        (2 : ℝ) ^ (α + β) * Real.exp (γ * ((n : ℝ) + α + β + 1)) /
          ((Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β *
            Real.sqrt ((n : ℝ) * Real.pi * (Real.exp (2 * γ) - 1))) *
          ((∑ j ∈ Finset.range p, asymptoticCoeffReal α β j (Real.exp γ) / (n : ℝ) ^ j) +
            (outerZeta n α β γ p).re) ∧
      |(outerZeta n α β γ p).re| ≤ outerCHat n α β γ p / (n : ℝ) ^ p :=
  ⟨1, 1, -1 / 2, -1 / 2, 1, le_rfl, le_rfl, by norm_num, le_rfl, by norm_num, one_pos,
    jacobiPoly_eval_cosh_asymptotic le_rfl (by norm_num) le_rfl (by norm_num) one_pos 1⟩

end Papers.arxiv_2508_04520
end
