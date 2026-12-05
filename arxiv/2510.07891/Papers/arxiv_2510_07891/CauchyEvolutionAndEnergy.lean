module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Bermudez, "Metric Signature as an
   Auxiliary Order Parameter: A Causal Viability Criterion", arXiv:2510.07891 (v1),
   https://arxiv.org/abs/2510.07891v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2510_07891.PdeSymbolAndCauchy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cauchy Evolution, Hadamard Blowup, Null Non-Uniqueness, and Hyperbolic Energy

Formalizes Section 3 (lines 311–326) of Miguel Bermudez, *Metric Signature as an Auxiliary Order
Parameter: A Causal Viability Criterion* (`arXiv:2510.07891v1`), under standard Lean axioms:
constant-coefficient operators (`waveOp`, `waveOpReal`), Hadamard exponential Cauchy blowup on
`(0, 4)`, `(4, 0)`, and `(2, 2)`, null-hyperplane non-uniqueness
(`characteristic_null_nonuniqueness`), and hyperbolic energy conservation and Cauchy uniqueness
on `(1, 3)` and `(3, 1)`. Errata: none.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07891

open Filter MeasureTheory Set Topology
open scoped ContDiff Finset Matrix

/-! ### 1. Constant-Coefficient Wave Operators and Plane Waves -/

section WaveOperators

variable {d : ℕ}

/-- Complex constant-coefficient second-order differential operator associated with `H`. -/
def waveOp (H : Matrix (Fin d) (Fin d) ℝ) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, (H i j : ℂ) * fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single j 1)

/-- Unfolding formula for `waveOp`. -/
theorem waveOp_def (H : Matrix (Fin d) (Fin d) ℝ) : waveOp H = fun u x ↦ ∑ i : Fin d,
    ∑ j : Fin d, (H i j : ℂ) * fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Evaluation formula for `waveOp`. -/
@[simp] theorem waveOp_apply (H : Matrix (Fin d) (Fin d) ℝ) (u : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : waveOp H u x = ∑ i : Fin d, ∑ j : Fin d,
      (H i j : ℂ) * fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Real constant-coefficient second-order differential operator associated with `H`. -/
def waveOpReal (H : Matrix (Fin d) (Fin d) ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, H i j * fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single j 1)

/-- Unfolding formula for `waveOpReal`. -/
theorem waveOpReal_def (H : Matrix (Fin d) (Fin d) ℝ) : waveOpReal H = fun u x ↦ ∑ i : Fin d,
    ∑ j : Fin d, H i j * fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Evaluation formula for `waveOpReal`. -/
@[simp] theorem waveOpReal_apply (H : Matrix (Fin d) (Fin d) ℝ) (u : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : waveOpReal H u x = ∑ i : Fin d, ∑ j : Fin d,
      H i j * fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Negating `H` negates `waveOp`. -/
theorem waveOp_neg (H : Matrix (Fin d) (Fin d) ℝ) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    waveOp (-H) u x = -waveOp H u x := by
  simp only [waveOp_apply, Matrix.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]

/-- Negating `H` negates `waveOpReal`. -/
theorem waveOpReal_neg (H : Matrix (Fin d) (Fin d) ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    waveOpReal (-H) u x = -waveOpReal H u x := by
  simp only [waveOpReal_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Scalar multiplication pulls out of `waveOp`. -/
theorem waveOp_const_mul (H : Matrix (Fin d) (Fin d) ℝ) (a : ℂ) (u : (Fin d → ℝ) → ℂ)
    {x : Fin d → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    waveOp H (fun y ↦ a * u y) x = a * waveOp H u x := by
  have hfeq : fderiv ℝ (fun y ↦ a * u y) =ᶠ[𝓝 x] a • fderiv ℝ u := (hu.eventually (by simp)).mono
    fun y hy ↦ ((hy.differentiableAt (by norm_num)).hasFDerivAt.const_smul a).fderiv
  rw [waveOp_apply, hfeq.fderiv_eq, ((hu.hasFDerivAt_fderiv le_rfl).const_smul a).fderiv]
  simp only [waveOp_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `waveOpReal` under subtraction of `C^2` functions. -/
theorem waveOpReal_sub (H : Matrix (Fin d) (Fin d) ℝ) {u₁ u₂ : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x) :
    waveOpReal H (u₁ - u₂) x = waveOpReal H u₁ x - waveOpReal H u₂ x := by
  have hfeq : fderiv ℝ (u₁ - u₂) =ᶠ[𝓝 x] fderiv ℝ u₁ - fderiv ℝ u₂ :=
    (hu₁.eventually (by simp)).mp ((hu₂.eventually (by simp)).mono fun y hy₂ hy₁ ↦
      fderiv_sub (hy₁.differentiableAt (by norm_num)) (hy₂.differentiableAt (by norm_num)))
  rw [waveOpReal_apply, hfeq.fderiv_eq, fderiv_sub (hu₁.hasFDerivAt_fderiv le_rfl).differentiableAt
    (hu₂.hasFDerivAt_fderiv le_rfl).differentiableAt]
  simp only [waveOpReal_apply, sub_apply, mul_sub, Finset.sum_sub_distrib]

private def complexDotCLM (c : Fin d → ℂ) : (Fin d → ℝ) →L[ℝ] ℂ :=
  ∑ k : Fin d, ContinuousLinearMap.smulRight (ContinuousLinearMap.proj k) (c k)

private lemma complexDotCLM_apply (c : Fin d → ℂ) (x : Fin d → ℝ) :
    complexDotCLM c x = ∑ k : Fin d, c k * (x k : ℂ) := by
  simp [complexDotCLM, Complex.real_smul, mul_comm]

private lemma complexDotCLM_single (c : Fin d → ℂ) (i : Fin d) :
    complexDotCLM c (Pi.single i (1 : ℝ)) = c i := by
  rw [complexDotCLM_apply]; simp [Pi.single_apply, apply_ite]

/-- Plane-wave exponential evaluation of `waveOp`. -/
theorem waveOp_planeWave_exp (H : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℂ) (x : Fin d → ℝ) :
    waveOp H (fun y ↦ Complex.exp (∑ k : Fin d, c k * (y k : ℂ))) x =
      (∑ i : Fin d, ∑ j : Fin d, (H i j : ℂ) * c i * c j) *
        Complex.exp (∑ k : Fin d, c k * (x k : ℂ)) := by
  have hfd : fderiv ℝ (fun z ↦ Complex.exp (complexDotCLM c z)) =
      fun y ↦ Complex.exp (complexDotCLM c y) • complexDotCLM c :=
    funext fun _ ↦ (complexDotCLM c).hasFDerivAt.cexp.fderiv
  rw [show (fun y : Fin d → ℝ ↦ Complex.exp (∑ k : Fin d, c k * (y k : ℂ))) =
      fun y ↦ Complex.exp (complexDotCLM c y) from funext fun y ↦ by rw [complexDotCLM_apply],
    waveOp_apply, hfd, ((complexDotCLM c).hasFDerivAt.cexp.smul_const (complexDotCLM c)).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, complexDotCLM_single]
  rw [complexDotCLM_apply]; simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private def realDotCLM (c : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin d, c k • ContinuousLinearMap.proj k

private lemma realDotCLM_apply (c x : Fin d → ℝ) : realDotCLM c x = c ⬝ᵥ x := by
  simp [realDotCLM, dotProduct]

private lemma realDotCLM_single (c : Fin d → ℝ) (i : Fin d) :
    realDotCLM c (Pi.single i (1 : ℝ)) = c i := by
  rw [realDotCLM_apply, dotProduct]; simp [Pi.single_apply]

/-- Plane-wave evaluation of `waveOpReal` on `φ (c ⬝ᵥ x)` for any `C^2` scalar profile `φ`. -/
theorem waveOpReal_comp_dotProduct (H : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (x : Fin d → ℝ) :
    waveOpReal H (fun y ↦ φ (c ⬝ᵥ y)) x = principalSymbol H c * iteratedDeriv 2 φ (c ⬝ᵥ x) := by
  let L := realDotCLM c
  have hcomp (v w : Fin d → ℝ) :
      fderiv ℝ (fderiv ℝ (φ ∘ L)) x v w = (L v * L w) * iteratedDeriv 2 φ (L x) := by
    rw [TauCeti.fderiv_fderiv_scalar_comp_apply hφ.contDiffAt L.contDiff.contDiffAt v w,
      show fderiv ℝ (fderiv ℝ L) x = 0 from by
        rw [show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.hasFDerivAt.fderiv,
          fderiv_const_apply]]
    simp [L.hasFDerivAt.fderiv]
  rw [show (fun y ↦ φ (c ⬝ᵥ y)) = φ ∘ L from funext fun y ↦ by simp [L, realDotCLM_apply],
    waveOpReal_apply]
  simp only [hcomp, L, realDotCLM_single]
  rw [realDotCLM_apply, principalSymbol_eq_metricBilin, metricBilin_eq_sum]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Real exponential plane-wave formula for `waveOpReal`. -/
theorem waveOpReal_exp (H : Matrix (Fin d) (Fin d) ℝ) (c x : Fin d → ℝ) :
    waveOpReal H (fun y ↦ Real.exp (c ⬝ᵥ y)) x = principalSymbol H c * Real.exp (c ⬝ᵥ x) := by
  rw [waveOpReal_comp_dotProduct H c Real.contDiff_exp x, iteratedDeriv_succ, iteratedDeriv_one]
  simp

/-- Real cosine plane-wave formula for `waveOpReal`. -/
theorem waveOpReal_cos (H : Matrix (Fin d) (Fin d) ℝ) (c x : Fin d → ℝ) :
    waveOpReal H (fun y ↦ Real.cos (c ⬝ᵥ y)) x = -principalSymbol H c * Real.cos (c ⬝ᵥ x) := by
  rw [waveOpReal_comp_dotProduct H c Real.contDiff_cos x, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv Real.cos = -Real.sin from funext fun _ ↦ Real.deriv_cos, deriv.neg,
    Real.deriv_sin]; ring

end WaveOperators

/-! ### 2. Hadamard Exponential Blowup (`(0, 4)`, `(4, 0)`, and `(2, 2)`) -/

section HadamardBlowup

variable {d : ℕ}

/-- Hadamard exponential mode with growth factor `r`, wavenumber `k`, and transverse `ξ`. -/
def hadamardMode (n ξ : Fin d → ℝ) (r : ℝ) (k : ℕ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (((k : ℂ) * (r : ℂ) * ((n ⬝ᵥ x : ℝ) : ℂ)) +
    Complex.I * (k : ℂ) * ((ξ ⬝ᵥ x : ℝ) : ℂ)) / ((k : ℂ) ^ 2)

/-- Unfolding formula for `hadamardMode`. -/
theorem hadamardMode_def (n ξ : Fin d → ℝ) (r : ℝ) (k : ℕ) : hadamardMode n ξ r k = fun x ↦
    Complex.exp (((k : ℂ) * (r : ℂ) * ((n ⬝ᵥ x : ℝ) : ℂ)) +
      Complex.I * (k : ℂ) * ((ξ ⬝ᵥ x : ℝ) : ℂ)) / ((k : ℂ) ^ 2) := by rfl

/-- Evaluation formula for `hadamardMode`. -/
@[simp] theorem hadamardMode_apply (n ξ : Fin d → ℝ) (r : ℝ) (k : ℕ) (x : Fin d → ℝ) :
    hadamardMode n ξ r k x = Complex.exp (((k : ℂ) * (r : ℂ) * ((n ⬝ᵥ x : ℝ) : ℂ)) +
      Complex.I * (k : ℂ) * ((ξ ⬝ᵥ x : ℝ) : ℂ)) / ((k : ℂ) ^ 2) := by rfl

private lemma hadamard_mode_vec (n ξ : Fin d → ℝ) (r : ℝ) (k : ℕ) (x : Fin d → ℝ) :
    ((k : ℂ) * (r : ℂ) * ((n ⬝ᵥ x : ℝ) : ℂ)) + Complex.I * (k : ℂ) * ((ξ ⬝ᵥ x : ℝ) : ℂ) =
      ∑ i : Fin d, ((k : ℂ) * (r : ℂ) * (n i : ℂ) + Complex.I * (k : ℂ) * (ξ i : ℂ)) *
        (x i : ℂ) := by
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, add_mul,
    Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Hadamard exponential Cauchy blowup.** Whenever `n` is non-characteristic for symmetric `H`
and `ξ` is `H`-orthogonal to `n` with `0 < principalSymbol H n * principalSymbol H ξ`,
`hadamardMode` solves `waveOp H = 0`, has Cauchy data `→ 0` on `{n ⬝ᵥ x = 0}`, and blows up on
`{0 < n ⬝ᵥ x}`. -/
theorem hadamard_exponential_blowup {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    {n ξ : Fin d → ℝ} (hn : principalSymbol H n ≠ 0) (horth : n ⬝ᵥ (H *ᵥ ξ) = 0)
    (hsame : 0 < principalSymbol H n * principalSymbol H ξ) :
    let r := Real.sqrt (principalSymbol H ξ / principalSymbol H n); let u := hadamardMode n ξ r
    0 < r ∧ (∀ k : ℕ, ContDiff ℝ ∞ (u k)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ x : Fin d → ℝ, waveOp H (u k) x = 0) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ x : Fin d → ℝ, n ⬝ᵥ x = 0 → ‖u k x‖ = 1 / (k : ℝ) ^ 2) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : Fin d → ℝ, n ⬝ᵥ x = 0 →
      ‖fderiv ℝ (u k) x n‖ ≤ C / (k : ℝ)) ∧
    (∀ x : Fin d → ℝ, n ⬝ᵥ x = 0 → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ ‖fderiv ℝ (u (k + 1)) x n‖) atTop (𝓝 0)) ∧
    (∀ x : Fin d → ℝ, 0 < n ⬝ᵥ x → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop atTop) := by
  intro r u
  have hdiv_pos : 0 < principalSymbol H ξ / principalSymbol H n :=
    (div_pos hsame (sq_pos_of_ne_zero hn)).trans_eq (by field_simp [hn])
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdiv_pos
  have hr_sq : r ^ 2 = principalSymbol H ξ / principalSymbol H n := Real.sq_sqrt hdiv_pos.le
  let c : ℕ → Fin d → ℂ := fun k i ↦
    (k : ℂ) * (r : ℂ) * (n i : ℂ) + Complex.I * (k : ℂ) * (ξ i : ℂ)
  have hufun (k : ℕ) : u k = fun x ↦ ((k : ℂ) ^ 2)⁻¹ * Complex.exp (complexDotCLM (c k) x) :=
    funext fun x ↦ by dsimp only [u]; rw [hadamardMode_apply, complexDotCLM_apply,
      ← hadamard_mode_vec n ξ r k x, div_eq_mul_inv, mul_comm]
  have hwave (k : ℕ) (_hk : 1 ≤ k) (x : Fin d → ℝ) : waveOp H (u k) x = 0 := by
    rw [hufun k, waveOp_const_mul H _ _ (ContDiff.cexp (complexDotCLM (c k)).contDiff).contDiffAt,
      show (fun y ↦ Complex.exp (complexDotCLM (c k) y)) = fun y ↦ Complex.exp
        (∑ i, c k i * (y i : ℂ)) from funext fun y ↦ by rw [complexDotCLM_apply],
      waveOp_planeWave_exp]
    have h0 : metricBilin H n ξ = 0 := by rw [metricBilin_apply, horth]
    have h1 : metricBilin H ξ n = 0 := by rw [metricBilin_comm hH, h0]
    have hrC : r ^ 2 * principalSymbol H n = principalSymbol H ξ := by rw [hr_sq]; field_simp [hn]
    have hq : ∑ i : Fin d, ∑ j : Fin d, (H i j : ℂ) * c k i * c k j =
        (k : ℂ) ^ 2 * (((r : ℂ) ^ 2 * (principalSymbol H n : ℂ) - (principalSymbol H ξ : ℂ)) +
          Complex.I * (r : ℂ) * ((metricBilin H n ξ : ℂ) + (metricBilin H ξ n : ℂ))) := by
      simp only [principalSymbol_eq_metricBilin, metricBilin_eq_sum, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.mul_sum, mul_add, mul_sub, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        linear_combination (H i j : ℂ) * (k : ℂ) ^ 2 * (ξ i : ℂ) * (ξ j : ℂ) * Complex.I_sq
    rw [hq, h0, h1, Complex.ofReal_zero, add_zero, mul_zero, add_zero,
      sub_eq_zero.mpr (by exact_mod_cast hrC), mul_zero, zero_mul, mul_zero]
  have hnorm (k : ℕ) (x : Fin d → ℝ) :
      ‖u k x‖ = Real.exp ((k : ℝ) * r * (n ⬝ᵥ x)) / (k : ℝ) ^ 2 := by
    simp only [u, hadamardMode_apply, norm_div, Complex.norm_exp, norm_pow, Complex.norm_natCast]
    congr 1; simp [Complex.add_re, Complex.mul_re]
  have hval_zero (k : ℕ) (_hk : 1 ≤ k) (x : Fin d → ℝ) (hx : n ⬝ᵥ x = 0) :
      ‖u k x‖ = 1 / (k : ℝ) ^ 2 := by rw [hnorm, hx, mul_zero, Real.exp_zero]
  let C : ℝ := ‖((r * (n ⬝ᵥ n) : ℝ) : ℂ) + Complex.I * ((ξ ⬝ᵥ n : ℝ) : ℂ)‖
  have hderiv_bound (k : ℕ) (hk : 1 ≤ k) (x : Fin d → ℝ) (hx : n ⬝ᵥ x = 0) :
      ‖fderiv ℝ (u k) x n‖ ≤ C / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hfd_n : fderiv ℝ (u k) x n = ((k : ℂ) ^ 2)⁻¹ *
        (Complex.exp (complexDotCLM (c k) x) * complexDotCLM (c k) n) := by
      rw [show u k = ((k : ℂ) ^ 2)⁻¹ • fun y ↦ Complex.exp (complexDotCLM (c k) y) from hufun k,
        ((complexDotCLM (c k)).hasFDerivAt.cexp.const_smul (((k : ℂ) ^ 2)⁻¹)).fderiv]; rfl
    have hexp1 : ‖Complex.exp (complexDotCLM (c k) x)‖ = 1 := by
      rw [Complex.norm_exp, complexDotCLM_apply, ← hadamard_mode_vec n ξ r k x]
      simp [hx, Complex.mul_re]
    have hLn : complexDotCLM (c k) n =
        (k : ℂ) * (((r * (n ⬝ᵥ n) : ℝ) : ℂ) + Complex.I * ((ξ ⬝ᵥ n : ℝ) : ℂ)) := by
      rw [complexDotCLM_apply, ← hadamard_mode_vec n ξ r k n]; push_cast; ring
    rw [hfd_n, norm_mul, norm_mul, hexp1, one_mul, hLn, norm_mul, norm_inv, norm_pow,
      Complex.norm_natCast]; exact le_of_eq (by dsimp only [C]; field_simp [hk_pos.ne'])
  have htend_zero (x : Fin d → ℝ) (hx : n ⬝ᵥ x = 0) :
      Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ ‖fderiv ℝ (u (k + 1)) x n‖) atTop (𝓝 0) := by
    have htinv : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine ⟨by simpa [hval_zero _ (Nat.succ_pos _) x hx, inv_pow, one_div] using htinv.pow 2,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using htinv.const_mul C) (fun _ ↦ norm_nonneg _) (fun k ↦ by
          simpa [div_eq_mul_inv, mul_comm] using hderiv_bound (k + 1) (Nat.succ_pos k) x hx)⟩
  have hblowup (x : Fin d → ℝ) (hx : 0 < n ⬝ᵥ x) :
      Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop atTop := by
    let a := r * (n ⬝ᵥ x); have ha : 0 < a := mul_pos hr_pos hx
    refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) ((tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop (by positivity : 0 < a ^ 3 / 6))
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    have hexp_ge := Real.pow_div_factorial_le_exp (a * (k + 1 : ℝ)) (by positivity) 3
    norm_num [Nat.factorial] at hexp_ge
    rw [hnorm, show ((k + 1 : ℕ) : ℝ) * r * (n ⬝ᵥ x) = a * (k + 1 : ℝ) by push_cast; ring,
      show (a ^ 3 / 6) * ((k : ℝ) + 1) = ((a * (k + 1 : ℝ)) ^ 3 / 6) / ((k + 1 : ℕ) : ℝ) ^ 2
        by push_cast; field_simp [hk_pos.ne']]
    exact div_le_div_of_nonneg_right hexp_ge (sq_nonneg _)
  exact ⟨hr_pos, fun k ↦ by rw [hufun k]; exact contDiff_const.mul (ContDiff.cexp
    (complexDotCLM (c k)).contDiff), hwave, hval_zero, ⟨C, norm_nonneg _, hderiv_bound⟩,
    htend_zero, hblowup⟩

private lemma hadamard_blowup_four_diag (p : ℕ) (hp : p = 0 ∨ p = 4) (n : Fin 4 → ℝ)
    (hn : principalSymbol (signatureRep 4 p) n ≠ 0) :
    ∃ u : ℕ → (Fin 4 → ℝ) → ℂ, (∀ k : ℕ, ContDiff ℝ ∞ (u k)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ x : Fin 4 → ℝ, waveOp (signatureRep 4 p) (u k) x = 0) ∧
      (∀ x : Fin 4 → ℝ, n ⬝ᵥ x = 0 → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ ‖fderiv ℝ (u (k + 1)) x n‖) atTop (𝓝 0)) ∧
      (∀ x : Fin 4 → ℝ, 0 < n ⬝ᵥ x → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop atTop) := by
  have hne : n ≠ 0 := fun h ↦ hn (by rw [h, principalSymbol_zero])
  let ξ : Fin 4 → ℝ := if n 0 ≠ 0 ∨ n 1 ≠ 0 then ![-n 1, n 0, 0, 0] else ![0, 0, -n 3, n 2]
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    dsimp only [ξ] at h0; split_ifs at h0 with h01
    · exact h01.elim (fun h ↦ h (by simpa using congrFun h0 1))
        (fun h ↦ h (by simpa using congrFun h0 0))
    · push Not at h01; exact hne (funext fun i ↦ by fin_cases i <;>
        [exact h01.1; exact h01.2; simpa using congrFun h0 3; simpa using congrFun h0 2])
  have horth : n ⬝ᵥ (signatureRep 4 p *ᵥ ξ) = 0 := by
    have hdot : n ⬝ᵥ ξ = 0 := by
      dsimp only [ξ]; split_ifs <;> simp [dotProduct, Fin.sum_univ_four] <;> ring
    rw [← metricBilin_apply, metricBilin_signatureRep, Fin.sum_univ_four]
    rw [dotProduct, Fin.sum_univ_four] at hdot; rcases hp with rfl | rfl <;> simp [hdot]; linarith
  have hsame : 0 < principalSymbol (signatureRep 4 p) n *
      principalSymbol (signatureRep 4 p) ξ := by
    rcases hp with rfl | rfl <;> [have he := isEllipticSymbol_signatureRep_four_zero;
      have he := isEllipticSymbol_signatureRep_four_four] <;>
    · rcases (isEllipticSymbol_iff _).mp he with h | h
      exacts [mul_pos (h n hne) (h ξ hξ_ne), mul_pos_of_neg_of_neg (h n hne) (h ξ hξ_ne)]
  obtain ⟨_, hsm, hwv, _, _, ht0, hbl⟩ :=
    hadamard_exponential_blowup (signatureRep_isSymm 4 p) hn horth hsame
  exact ⟨_, hsm, hwv, ht0, hbl⟩

/-- Hadamard exponential blowup on `(0, 4)` Euclidean space `signatureRep 4 0`. -/
theorem hadamard_blowup_four_zero (n : Fin 4 → ℝ) (hn : principalSymbol (signatureRep 4 0) n ≠ 0) :
    ∃ u : ℕ → (Fin 4 → ℝ) → ℂ, (∀ k : ℕ, ContDiff ℝ ∞ (u k)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ x : Fin 4 → ℝ, waveOp (signatureRep 4 0) (u k) x = 0) ∧
      (∀ x : Fin 4 → ℝ, n ⬝ᵥ x = 0 → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ ‖fderiv ℝ (u (k + 1)) x n‖) atTop (𝓝 0)) ∧
      (∀ x : Fin 4 → ℝ, 0 < n ⬝ᵥ x → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop atTop) :=
  hadamard_blowup_four_diag 0 (Or.inl rfl) n hn

/-- Hadamard exponential blowup on `(4, 0)` Euclidean space `signatureRep 4 4`. -/
theorem hadamard_blowup_four_four (n : Fin 4 → ℝ) (hn : principalSymbol (signatureRep 4 4) n ≠ 0) :
    ∃ u : ℕ → (Fin 4 → ℝ) → ℂ, (∀ k : ℕ, ContDiff ℝ ∞ (u k)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ x : Fin 4 → ℝ, waveOp (signatureRep 4 4) (u k) x = 0) ∧
      (∀ x : Fin 4 → ℝ, n ⬝ᵥ x = 0 → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ ‖fderiv ℝ (u (k + 1)) x n‖) atTop (𝓝 0)) ∧
      (∀ x : Fin 4 → ℝ, 0 < n ⬝ᵥ x → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop atTop) :=
  hadamard_blowup_four_diag 4 (Or.inr rfl) n hn

/-- Hadamard exponential blowup on `(2, 2)` split-signature space `signatureRep 4 2`. -/
theorem hadamard_blowup_four_two (n : Fin 4 → ℝ) (hn : principalSymbol (signatureRep 4 2) n ≠ 0) :
    ∃ u : ℕ → (Fin 4 → ℝ) → ℂ, (∀ k : ℕ, ContDiff ℝ ∞ (u k)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ x : Fin 4 → ℝ, waveOp (signatureRep 4 2) (u k) x = 0) ∧
      (∀ x : Fin 4 → ℝ, n ⬝ᵥ x = 0 → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ ‖fderiv ℝ (u (k + 1)) x n‖) atTop (𝓝 0)) ∧
      (∀ x : Fin 4 → ℝ, 0 < n ⬝ᵥ x → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop atTop) := by
  obtain ⟨_, _, _, hp_orth, hp_pos, _, hn_orth, hn_neg⟩ :=
    ultrahyperbolic_no_definite_hyperplane_four_two n
  have ⟨ξ, horth, hsame⟩ : ∃ ξ : Fin 4 → ℝ, n ⬝ᵥ (signatureRep 4 2 *ᵥ ξ) = 0 ∧
      0 < principalSymbol (signatureRep 4 2) n * principalSymbol (signatureRep 4 2) ξ :=
    (lt_or_gt_of_ne hn).elim (fun h ↦ ⟨_, hn_orth, mul_pos_of_neg_of_neg h hn_neg⟩)
      (fun h ↦ ⟨_, hp_orth, mul_pos h hp_pos⟩)
  obtain ⟨_, hsm, hwv, _, _, ht0, hbl⟩ :=
    hadamard_exponential_blowup (signatureRep_isSymm 4 2) hn horth hsame
  exact ⟨_, hsm, hwv, ht0, hbl⟩

end HadamardBlowup

/-! ### 3. Characteristic Null-Hyperplane Non-Uniqueness -/

section NullNonuniqueness

/-- **Characteristic null-hyperplane non-uniqueness.** Along any nonzero characteristic normal `n`
(`principalSymbol H n = 0`), `u x := Real.smoothTransition (n ⬝ᵥ x)` is a smooth nonzero solution
of `waveOpReal H u = 0` vanishing identically on `{x | n ⬝ᵥ x ≤ 0}`. -/
theorem characteristic_null_nonuniqueness {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    {n : Fin d → ℝ} (hn_ne : n ≠ 0) (hnull : principalSymbol H n = 0) :
    ∃ u : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ (∀ x : Fin d → ℝ, waveOpReal H u x = 0) ∧
      (∀ x : Fin d → ℝ, n ⬝ᵥ x ≤ 0 → u x = 0) ∧ (∃ x : Fin d → ℝ, u x ≠ 0) := by
  let u : (Fin d → ℝ) → ℝ := fun x ↦ Real.smoothTransition (n ⬝ᵥ x)
  have hsmooth : ContDiff ℝ ∞ u := by
    rw [show u = Real.smoothTransition ∘ realDotCLM n from funext fun _ ↦ by
      simp [u, realDotCLM_apply]]
    exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).comp
      (realDotCLM n).contDiff
  have hnonzero : ∃ x : Fin d → ℝ, u x ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn_ne
    have hnn : 0 < n ⬝ᵥ n := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (n j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    exact ⟨(1 / (n ⬝ᵥ n)) • n, by simp [u, dotProduct_smul, hnn.ne', Real.smoothTransition.one]⟩
  exact ⟨u, hsmooth, fun x ↦ by rw [waveOpReal_comp_dotProduct H n
    (Real.smoothTransition.contDiff (n := 2)) x, hnull, zero_mul],
    fun _ hx ↦ Real.smoothTransition.zero_of_nonpos hx, hnonzero⟩

end NullNonuniqueness

/-! ### 4. Hyperbolic Energy Conservation and Cauchy Uniqueness (`(1, 3)` and `(3, 1)`) -/

section HyperbolicEnergy

/-- Spatial cube `[-R, R]^3` in `Fin 3 → ℝ`. -/
def spaceBox (R : ℝ) : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R

/-- Unfolding formula for `spaceBox`. -/
theorem spaceBox_def (R : ℝ) : spaceBox R = Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-R) R := by rfl

/-- Membership characterization for `spaceBox`. -/
@[simp] theorem mem_spaceBox (R : ℝ) (x : Fin 3 → ℝ) :
    x ∈ spaceBox R ↔ ∀ i : Fin 3, -R ≤ x i ∧ x i ≤ R := by
  rw [spaceBox_def]; simp only [Set.mem_univ_pi, Set.mem_Icc]

private lemma isCompact_spaceBox (R : ℝ) : IsCompact (spaceBox R) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Pointwise hyperbolic energy density `(∂_t u)^2 + ∑ j, (∂_j u)^2`. -/
def hypEnergyDensity (u : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (deriv (fun s ↦ u s x) t) ^ 2 + ∑ j : Fin 3, (fderiv ℝ (u t) x (Pi.single j 1)) ^ 2

/-- Unfolding formula for `hypEnergyDensity`. -/
theorem hypEnergyDensity_def (u : ℝ → (Fin 3 → ℝ) → ℝ) : hypEnergyDensity u = fun t x ↦
    (deriv (fun s ↦ u s x) t) ^ 2 + ∑ j : Fin 3, (fderiv ℝ (u t) x (Pi.single j 1)) ^ 2 := by rfl

/-- Evaluation formula for `hypEnergyDensity`. -/
@[simp] theorem hypEnergyDensity_apply (u : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    hypEnergyDensity u t x = (deriv (fun s ↦ u s x) t) ^ 2 +
      ∑ j : Fin 3, (fderiv ℝ (u t) x (Pi.single j 1)) ^ 2 := by rfl

/-- `hypEnergyDensity` is everywhere nonnegative. -/
theorem hypEnergyDensity_nonneg (u : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    0 ≤ hypEnergyDensity u t x := by rw [hypEnergyDensity_apply]; positivity

/-- Hyperbolic spatial-box energy `(1/2) ∫_{[-R,R]^3} ((∂_t u)^2 + |∇u|^2) dx`. -/
def hypEnergy (R : ℝ) (u : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in spaceBox R, hypEnergyDensity u t x

/-- Unfolding formula for `hypEnergy`. -/
theorem hypEnergy_def (R : ℝ) (u : ℝ → (Fin 3 → ℝ) → ℝ) :
    hypEnergy R u = fun t ↦ (1 / 2 : ℝ) * ∫ x in spaceBox R, hypEnergyDensity u t x := by rfl

/-- Evaluation formula for `hypEnergy`. -/
@[simp] theorem hypEnergy_apply (R : ℝ) (u : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) :
    hypEnergy R u t = (1 / 2 : ℝ) * ∫ x in spaceBox R, hypEnergyDensity u t x := by rfl

/-- `hypEnergy` is everywhere nonnegative. -/
theorem hypEnergy_nonneg (R : ℝ) (u : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) : 0 ≤ hypEnergy R u t :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ hypEnergyDensity_nonneg _ _ _)

private lemma cont_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (v : E) : Continuous fun p ↦ fderiv ℝ F p v :=
  (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma cont_fderiv2_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (v w : E) :
    Continuous fun p ↦ fderiv ℝ (fderiv ℝ F) p v w :=
  continuousOn_univ.mp <| ((hF.contDiffOn.fderiv_of_isOpen isOpen_univ
    (by norm_num)).continuousOn_fderiv_of_isOpen isOpen_univ le_rfl).clm_apply
      continuousOn_const |>.clm_apply continuousOn_const

private lemma iteratedDeriv_two_timeSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {t : ℝ} {x : E} (hF : ContDiffAt ℝ 2 F (t, x)) :
    iteratedDeriv 2 (fun s ↦ F (s, x)) t = fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (1, 0) := by
  have hγ1 (s : ℝ) : deriv (fun r : ℝ ↦ (r, x)) s = (1, 0) := by
    simpa using (hasFDerivAt_prodMk_left s x).hasDerivAt.deriv
  have hγ2 : iteratedDeriv 2 (fun r : ℝ ↦ (r, x)) t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hγ1, deriv_const]
  simpa [Function.comp_def, hγ1 t, hγ2] using
    TauCeti.iteratedDeriv_two_comp hF (contDiff_id.prodMk contDiff_const).contDiffAt

private lemma continuous_hypEnergyDensity_at {u : ℝ → (Fin 3 → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) :
    Continuous fun x : Fin 3 → ℝ ↦ hypEnergyDensity u t x := by
  have hc : Continuous fun x : Fin 3 → ℝ ↦ (t, x) := continuous_const.prodMk continuous_id
  have h2 (j : Fin 3) := ((cont_fderiv_apply hu (0, Pi.single j 1)).comp hc).pow 2
  refine ((((cont_fderiv_apply hu (1, 0)).comp hc).pow 2).add
    (((h2 0).add (h2 1)).add (h2 2))).congr fun x ↦ ?_
  have hd := (hu.contDiffAt (x := (t, x))).differentiableAt (by norm_num)
  have hdx (j : Fin 3) : fderiv ℝ (u t) x (Pi.single j 1) =
      fderiv ℝ (Function.uncurry u) (t, x) (0, Pi.single j 1) := by
    change fderiv ℝ (fun y ↦ Function.uncurry u (t, y)) x (Pi.single j 1) = _
    rw [fderiv_timeSlice hd, spatialFDeriv_apply]
  simp only [hypEnergyDensity_apply, Fin.sum_univ_three, Function.comp_apply, Pi.add_apply,
    Pi.pow_apply, (TauCeti.hasDerivAt_parameterCurve_uncurry hd).deriv, hdx]

private def coordEquiv {n : ℕ} (k : Fin (n + 1)) : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ k.insertNth (α := fun _ ↦ ℝ) p.1 p.2
      invFun := fun z ↦ (z k, k.removeNth z)
      left_inv := fun _ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun z ↦ by dsimp only; rw [Fin.insertNth_removeNth, Function.update_eq_self]
      map_add' := fun p q ↦ Fin.insertNth_add (α := fun _ ↦ ℝ) k p.1 q.1 p.2 q.2
      map_smul' := fun c p ↦ funext fun i ↦ by
        by_cases h : i = k <;> [subst h; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h] <;> simp }

private lemma coordEquiv_zero (t : ℝ) (x : Fin 3 → ℝ) :
    coordEquiv 0 (t, x) = Fin.cons t x := by ext i; fin_cases i <;> rfl

private lemma coordEquiv_three (t : ℝ) (x : Fin 3 → ℝ) :
    coordEquiv 3 (t, x) = Fin.snoc x t := by ext i; fin_cases i <;> rfl

private lemma coordEquiv_inl {n : ℕ} (k : Fin (n + 1)) :
    coordEquiv k (1, 0) = Pi.single k (1 : ℝ) := by
  ext i; by_cases h : i = k <;> [subst h; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h] <;>
    simp [coordEquiv, Fin.succAbove_ne]

private lemma coordEquiv_inr {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    coordEquiv k (0, Pi.single j 1) = Pi.single (k.succAbove j) (1 : ℝ) := by
  ext i; by_cases h : i = k
  · rw [h]; simp [coordEquiv, (Fin.succAbove_ne k j).symm]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq h
    simp [coordEquiv, Pi.single_apply, (Fin.succAbove_right_injective (p := k)).eq_iff]

private lemma integral_spaceBox_fderiv_single_eq_zero {R : ℝ} (hR : 0 < R)
    {G : (Fin 3 → ℝ) → ℝ} (hGdiff : ∀ x : Fin 3 → ℝ, DifferentiableAt ℝ G x)
    (j : Fin 3) (hGcont : Continuous fun x ↦ fderiv ℝ G x (Pi.single j 1))
    (hbdy : ∀ x : Fin 3 → ℝ, |x j| = R → G x = 0) :
    ∫ x in spaceBox R, fderiv ℝ G x (Pi.single j 1) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j
  let box2 : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  let f : (Fin 3 → ℝ) → ℝ := fun x ↦ fderiv ℝ G x (Pi.single j 1)
  have hcins : Continuous fun q : (Fin 2 → ℝ) × ℝ ↦ j.insertNth (α := fun _ ↦ ℝ) q.2 q.1 :=
    (coordEquiv j).continuous.comp (continuous_snd.prodMk continuous_fst)
  have hpre : e.symm ⁻¹' spaceBox R = Set.Icc (-R) R ×ˢ box2 := by
    ext ⟨s, y⟩; simp only [e, box2, spaceBox_def, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Set.mem_univ_pi,
      Fin.forall_iff_succAbove j, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hline (y : Fin 2 → ℝ) : ∫ s in (-R)..R, f (j.insertNth (α := fun _ ↦ ℝ) s y) = 0 := by
    have hd (s : ℝ) : HasDerivAt (fun r ↦ G (j.insertNth (α := fun _ ↦ ℝ) r y))
        (f (j.insertNth (α := fun _ ↦ ℝ) s y)) s := by
      have hγ : HasDerivAt (fun r : ℝ ↦ (r, y)) (1, 0) s := by
        simpa using (hasFDerivAt_prodMk_left s y).hasDerivAt
      simpa [f, Function.comp_def, coordEquiv, coordEquiv_inl j] using
        (hGdiff _).hasFDerivAt.comp_hasDerivAt s
          ((coordEquiv j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hγ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((hGcont.comp (hcins.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
        (-R) R), hbdy _ (by simp [abs_of_pos hR]),
      hbdy _ (by simp [abs_neg, abs_of_pos hR]), sub_self]
  rw [← (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) j).symm.setIntegral_preimage_emb
    e.symm.measurableEmbedding f (spaceBox R), hpre]
  change ∫ p in Set.Icc (-R) R ×ˢ box2, f (j.insertNth (α := fun _ ↦ ℝ) p.1 p.2) = 0
  rw [Measure.volume_eq_prod (α := ℝ) (β := Fin 2 → ℝ),
    ← setIntegral_prod_swap (Set.Icc (-R) R) box2 _]
  change ∫ q in box2 ×ˢ Set.Icc (-R) R, f (j.insertNth (α := fun _ ↦ ℝ) q.2 q.1) = 0
  rw [Measure.volume_eq_prod (α := Fin 2 → ℝ) (β := ℝ), setIntegral_prod
    (fun q : (Fin 2 → ℝ) × ℝ ↦ f (j.insertNth (α := fun _ ↦ ℝ) q.2 q.1))
    ((hGcont.comp hcins).continuousOn.integrableOn_compact
      ((show IsCompact box2 from isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc))]
  simp_rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R), hline, integral_zero]

private lemma hasDerivAt_hypEnergy_of_contDiff {R : ℝ} {u : ℝ → (Fin 3 → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t₀ : ℝ) :
    HasDerivAt (hypEnergy R u)
      ((1 / 2 : ℝ) * ∫ x in spaceBox R,
        2 * (fderiv ℝ (Function.uncurry u) (t₀, x) (1, 0) *
            fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t₀, x) (1, 0) (1, 0) +
          ∑ j : Fin 3, fderiv ℝ (Function.uncurry u) (t₀, x) (0, Pi.single j 1) *
            fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t₀, x) (0, Pi.single j 1) (1, 0))) t₀ := by
  let F := Function.uncurry u
  let dtF t x := fderiv ℝ F (t, x) (1, 0)
  let dttF t x := fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (1, 0)
  let dxF (j : Fin 3) t x := fderiv ℝ F (t, x) (0, Pi.single j 1)
  let dtxF (j : Fin 3) t x := fderiv ℝ (fderiv ℝ F) (t, x) (0, Pi.single j 1) (1, 0)
  let dtDens t x := 2 * (dtF t x * dttF t x + ∑ j : Fin 3, dxF j t x * dtxF j t x)
  have hdt_eq t x : deriv (fun s ↦ u s x) t = dtF t x :=
    (TauCeti.hasDerivAt_parameterCurve_uncurry (hu.contDiffAt.differentiableAt (by norm_num))).deriv
  have hdx_eq t x (j : Fin 3) : fderiv ℝ (u t) x (Pi.single j 1) = dxF j t x := by
    rw [show u t = fun y ↦ F (t, y) from rfl,
      fderiv_timeSlice (hu.contDiffAt.differentiableAt (by norm_num)), spatialFDeriv_apply]
  have hdens_deriv t x : HasDerivAt (fun s ↦ hypEnergyDensity u s x) (dtDens t x) t := by
    have hF := hu.contDiffAt (x := (t, x))
    have hp := (hasFDerivAt_prodMk_left t x).hasDerivAt
    have hdt_d : HasDerivAt (fun s ↦ deriv (fun r ↦ u r x) s) (dttF t x) t := by
      rw [show (fun s ↦ deriv (fun r ↦ u r x) s) = fun s ↦ dtF s x from funext (hdt_eq · x)]
      exact (hF.hasFDerivAt_fderiv_apply le_rfl (1, 0)).comp_hasDerivAt t (by simpa using hp)
    have hdx_d (j : Fin 3) :
        HasDerivAt (fun s ↦ fderiv ℝ (u s) x (Pi.single j 1)) (dtxF j t x) t := by
      rw [show (fun s ↦ fderiv ℝ (u s) x (Pi.single j 1)) = fun s ↦ dxF j s x from
        funext fun s ↦ hdx_eq s x j]
      have hsym := (hF.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq
        (1, 0) (0, Pi.single j 1)
      refine ((hF.hasFDerivAt_fderiv_apply le_rfl (0, Pi.single j 1)).comp_hasDerivAt t
        (by simpa using hp)).congr_deriv ?_
      simp only [ContinuousLinearMap.flip_apply, hsym, dtxF]; rfl
    refine ((hdt_d.pow 2).fun_add (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hdx_d j).pow 2)).congr_deriv ?_
    simp only [dtDens, hdt_eq t x, hdx_eq t x, Nat.cast_ofNat, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hcont_dtDens : Continuous (Function.uncurry dtDens) := by
    have ht (j : Fin 3) := (cont_fderiv_apply hu (0, Pi.single j 1)).mul
      (cont_fderiv2_apply hu (0, Pi.single j 1) (1, 0))
    dsimp only [Function.uncurry, dtDens]; simp_rw [Fin.sum_univ_three]
    exact (((cont_fderiv_apply hu (1, 0)).mul (cont_fderiv2_apply hu (1, 0) (1, 0))).add
      (((ht 0).add (ht 1)).add (ht 2))).const_mul 2
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
    (isCompact_spaceBox R)).exists_bound_of_continuousOn hcont_dtDens.continuousOn
  have hm : MeasurableSet (spaceBox R) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (spaceBox R)) (F := hypEnergyDensity u) (F' := dtDens)
    (bound := fun _ ↦ C)
    (Icc_mem_nhds (a := t₀ - 1) (b := t₀ + 1) (x := t₀) (by linarith) (by linarith))
    (.of_forall fun t ↦ (continuous_hypEnergyDensity_at hu t).continuousOn.aestronglyMeasurable hm)
    ((continuous_hypEnergyDensity_at hu _).continuousOn.integrableOn_compact
      (isCompact_spaceBox R))
    ((hcont_dtDens.comp (continuous_const.prodMk continuous_id)).continuousOn.aestronglyMeasurable
      hm)
    (by rw [ae_restrict_iff' hm]; exact .of_forall fun x hx t ht ↦ hC (t, x) ⟨ht, hx⟩)
    (integrableOn_const (isCompact_spaceBox R).measure_lt_top.ne)
    (.of_forall fun x t _ ↦ hdens_deriv t x)).2
  simpa only [hypEnergy_def] using hint_deriv.const_mul (1 / 2 : ℝ)

private lemma continuous_hypEnergy {R : ℝ} {u : ℝ → (Fin 3 → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) : Continuous (hypEnergy R u) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_hypEnergy_of_contDiff hu t).continuousAt

/-- Along any `C²` solution of the 3D wave equation on `[-T, T]` spatially supported in
`[-R, R]^3`, the hyperbolic energy `hypEnergy R u` has derivative `0` on `(-T, T)`. -/
theorem hasDerivAt_hypEnergy_eq_zero {R T : ℝ} (hR : 0 < R)
    {u : ℝ → (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsupp : ∀ t ∈ Set.Icc (-T) T, ∀ x : Fin 3 → ℝ, (∃ j : Fin 3, R ≤ |x j|) → u t x = 0)
    (hwave : ∀ t ∈ Set.Icc (-T) T, ∀ x : Fin 3 → ℝ, iteratedDeriv 2 (fun s ↦ u s x) t =
      ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (u t)) x (Pi.single j 1) (Pi.single j 1))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (-T) T) : HasDerivAt (hypEnergy R u) 0 t₀ := by
  let F := Function.uncurry u
  let dtF t x := fderiv ℝ F (t, x) (1, 0)
  let dttF t x := fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (1, 0)
  let dxF (j : Fin 3) t x := fderiv ℝ F (t, x) (0, Pi.single j 1)
  let dtxF (j : Fin 3) t x := fderiv ℝ (fderiv ℝ F) (t, x) (0, Pi.single j 1) (1, 0)
  let dxxF (j : Fin 3) t x := fderiv ℝ (fderiv ℝ F) (t, x) (0, Pi.single j 1) (0, Pi.single j 1)
  let dtDens t x := 2 * (dtF t x * dttF t x + ∑ j : Fin 3, dxF j t x * dtxF j t x)
  have hint_deriv := hasDerivAt_hypEnergy_of_contDiff (R := R) hu t₀
  let G (j : Fin 3) (x : Fin 3 → ℝ) := ((fun y ↦ fderiv ℝ F y (1, 0)) ∘ Prod.mk t₀) x *
    ((fun y ↦ fderiv ℝ F y (0, Pi.single j 1)) ∘ Prod.mk t₀) x
  have hG_deriv (j : Fin 3) (x : Fin 3 → ℝ) :=
    have hF := hu.contDiffAt (x := (t₀, x))
    ((hF.hasFDerivAt_fderiv_apply le_rfl (1, 0)).comp x (hasFDerivAt_prodMk_right t₀ x)).fun_mul
      ((hF.hasFDerivAt_fderiv_apply le_rfl (0, Pi.single j 1)).comp x
        (hasFDerivAt_prodMk_right t₀ x))
  have hGj_eq (j : Fin 3) (x : Fin 3 → ℝ) :
      fderiv ℝ (G j) x (Pi.single j 1) = dxF j t₀ x * dtxF j t₀ x + dtF t₀ x * dxxF j t₀ x := by
    rw [(hG_deriv j x).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.inr_apply, smul_eq_mul]
    change dtF t₀ x * dxxF j t₀ x + dxF j t₀ x * dtxF j t₀ x = _; ring
  have hGj_cont (j : Fin 3) : Continuous fun x ↦ fderiv ℝ (G j) x (Pi.single j 1) := by
    simp_rw [hGj_eq j]; let hc : Continuous fun x : Fin 3 → ℝ ↦ (t₀, x) :=
      continuous_const.prodMk continuous_id
    exact (((cont_fderiv_apply hu (0, Pi.single j 1)).comp hc).mul
        ((cont_fderiv2_apply hu (0, Pi.single j 1) (1, 0)).comp hc)).add
      (((cont_fderiv_apply hu (1, 0)).comp hc).mul
        ((cont_fderiv2_apply hu (0, Pi.single j 1) (0, Pi.single j 1)).comp hc))
  have hdiv_id (x : Fin 3 → ℝ) :
      dtDens t₀ x = 2 * ∑ j : Fin 3, fderiv ℝ (G j) x (Pi.single j 1) := by
    have hw : dttF t₀ x = ∑ j : Fin 3, dxxF j t₀ x := by
      dsimp only [dttF, dxxF]; rw [← iteratedDeriv_two_timeSlice (F := F) hu.contDiffAt]
      exact (hwave t₀ (Ioo_subset_Icc_self ht₀) x).trans (Finset.sum_congr rfl fun j _ ↦
        TauCeti.fderiv_fderiv_slice_right_apply hu.contDiffAt _ _)
    simp only [dtDens, hGj_eq, hw, Finset.mul_sum, Finset.sum_add_distrib]; ring
  have hint_Gj (j : Fin 3) : ∫ x in spaceBox R, fderiv ℝ (G j) x (Pi.single j 1) = 0 :=
    integral_spaceBox_fderiv_single_eq_zero hR (fun x ↦ (hG_deriv j x).differentiableAt)
      j (hGj_cont j) fun x hx ↦ by
      have hdt_eq : deriv (fun s ↦ u s x) t₀ = dtF t₀ x :=
        (TauCeti.hasDerivAt_parameterCurve_uncurry
          (hu.contDiffAt.differentiableAt (by norm_num))).deriv
      have hloc : (fun s ↦ u s x) =ᶠ[𝓝 t₀] fun _ ↦ 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) fun s hs ↦
          hsupp s (Ioo_subset_Icc_self hs) x ⟨j, hx.symm.le⟩
      have hdt0 : dtF t₀ x = 0 := by rw [← hdt_eq, hloc.deriv_eq, deriv_const]
      change dtF t₀ x * dxF j t₀ x = 0
      rw [hdt0, zero_mul]
  have hint_zero : ∫ x in spaceBox R, dtDens t₀ x = 0 := by
    have hi (j : Fin 3) : Integrable (fun x ↦ fderiv ℝ (G j) x (Pi.single j 1))
        (volume.restrict (spaceBox R)) :=
      (hGj_cont j).continuousOn.integrableOn_compact (isCompact_spaceBox R)
    simp_rw [hdiv_id, integral_const_mul, Fin.sum_univ_three]
    rw [integral_add ((hi 0).fun_add (hi 1)) (hi 2), integral_add (hi 0) (hi 1),
      hint_Gj 0, hint_Gj 1, hint_Gj 2]; ring
  change HasDerivAt (hypEnergy R u) ((1 / 2 : ℝ) * ∫ x in spaceBox R, dtDens t₀ x) t₀ at hint_deriv
  rwa [hint_zero, mul_zero] at hint_deriv

/-- Finite-slab conservation of hyperbolic energy `hypEnergy R u t = hypEnergy R u 0` on
`[-T, T]`. -/
theorem hypEnergy_eq_const {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {u : ℝ → (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsupp : ∀ t ∈ Set.Icc (-T) T, ∀ x : Fin 3 → ℝ, (∃ j : Fin 3, R ≤ |x j|) → u t x = 0)
    (hwave : ∀ t ∈ Set.Icc (-T) T, ∀ x : Fin 3 → ℝ, iteratedDeriv 2 (fun s ↦ u s x) t =
      ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (u t)) x (Pi.single j 1) (Pi.single j 1))
    {t : ℝ} (ht : t ∈ Set.Icc (-T) T) : hypEnergy R u t = hypEnergy R u 0 := by
  have hc : Continuous (hypEnergy R u) := continuous_hypEnergy (R := R) hu
  have hd {s : ℝ} (hs : s ∈ Set.Ioo (-T) T) :=
    hasDerivAt_hypEnergy_eq_zero hR hu hsupp hwave hs
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · obtain ⟨_, _, hc0⟩ := exists_hasDerivAt_eq_slope (hypEnergy R u) (fun _ ↦ 0) ht0
      hc.continuousOn fun s hs ↦ hd ⟨lt_of_le_of_lt ht.1 hs.1, lt_trans hs.2 hT⟩
    have := (div_eq_zero_iff.mp hc0.symm).resolve_right (by linarith)
    linarith
  · rfl
  · obtain ⟨_, _, hc0⟩ := exists_hasDerivAt_eq_slope (hypEnergy R u) (fun _ ↦ 0) ht0
      hc.continuousOn fun s hs ↦ hd ⟨lt_trans (neg_lt_zero.mpr hT) hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have := (div_eq_zero_iff.mp hc0.symm).resolve_right (by linarith)
    linarith

/-- Finite-slab Cauchy uniqueness for the 3D wave equation with spatial support in `[-R, R]^3` on
`[-T, T]`. -/
theorem cauchy_uniqueness_wave {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {u : ℝ → (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsupp : ∀ t ∈ Set.Icc (-T) T, ∀ x : Fin 3 → ℝ, (∃ j : Fin 3, R ≤ |x j|) → u t x = 0)
    (hwave : ∀ t ∈ Set.Icc (-T) T, ∀ x : Fin 3 → ℝ, iteratedDeriv 2 (fun s ↦ u s x) t =
      ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (u t)) x (Pi.single j 1) (Pi.single j 1))
    (hinit0 : ∀ x : Fin 3 → ℝ, u 0 x = 0) (hinit1 : ∀ x : Fin 3 → ℝ, deriv (fun s ↦ u s x) 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (-T) T) (x : Fin 3 → ℝ) : u t x = 0 := by
  by_cases hbx : ∃ j : Fin 3, R ≤ |x j|
  · exact hsupp t ht x hbx
  · push Not at hbx
    have hE0 : hypEnergy R u 0 = 0 := by
      have hfd0 (y : Fin 3 → ℝ) : fderiv ℝ (u 0) y = 0 := by
        rw [show u 0 = fun _ ↦ 0 from funext hinit0, fderiv_const_apply]
      simp [hypEnergy_apply, hypEnergyDensity_apply, hinit1, hfd0]
    have hdens_zero {s : ℝ} (hs : s ∈ Set.Icc (-T) T) : hypEnergyDensity u s x = 0 := by
      have hint0 : ∫ z in spaceBox R, hypEnergyDensity u s z = 0 := by
        linarith [(hypEnergy_eq_const hR hT hu hsupp hwave hs).trans hE0, hypEnergy_apply R u s]
      have hcont := continuous_hypEnergyDensity_at hu s
      have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun z ↦ hypEnergyDensity_nonneg u s z)
        (hcont.continuousOn.integrableOn_compact (isCompact_spaceBox R))).mp hint0
      have hsub : (Set.pi Set.univ fun _ : Fin 3 ↦ Ioo (-R) R) ⊆ spaceBox R := fun z hz j _ ↦
        ⟨(hz j trivial).1.le, (hz j trivial).2.le⟩
      exact (Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hae)
        (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo) hcont.continuousOn
        continuousOn_const) fun j _ ↦ abs_lt.mp (hbx j)
    have hdt0 {s : ℝ} (hs : s ∈ Set.Icc (-T) T) : deriv (fun r ↦ u r x) s = 0 := by
      have h0s := hdens_zero hs; rw [hypEnergyDensity_apply] at h0s
      have hsum_nn : 0 ≤ ∑ j : Fin 3, (fderiv ℝ (u s) x (Pi.single j 1)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (deriv (fun r ↦ u r x) s)])
    have hderiv {s : ℝ} (hs : s ∈ Set.Icc (-T) T) : HasDerivAt (fun r ↦ u r x) 0 s := by
      have hd := TauCeti.hasDerivAt_parameterCurve_uncurry
        ((hu.contDiffAt (x := (s, x))).differentiableAt (by norm_num))
      rw [← hdt0 hs, hd.deriv]
      exact hd
    have hcu : Continuous fun r ↦ u r x :=
      hu.continuous.comp (continuous_id.prodMk continuous_const)
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · obtain ⟨_, _, hc0⟩ := exists_hasDerivAt_eq_slope (fun r ↦ u r x) (fun _ ↦ 0) ht0
        hcu.continuousOn fun s hs ↦ hderiv ⟨le_trans ht.1 hs.1.le, le_trans hs.2.le hT.le⟩
      have := (div_eq_zero_iff.mp hc0.symm).resolve_right (by linarith)
      linarith [hinit0 x]
    · exact hinit0 x
    · obtain ⟨_, _, hc0⟩ := exists_hasDerivAt_eq_slope (fun r ↦ u r x) (fun _ ↦ 0) ht0
        hcu.continuousOn fun s hs ↦
          hderiv ⟨le_trans (neg_nonpos.mpr hT.le) hs.1.le, le_trans hs.2.le ht.2⟩
      have := (div_eq_zero_iff.mp hc0.symm).resolve_right (by linarith)
      linarith [hinit0 x]

private lemma sndFDeriv_coordEquiv (k : Fin 4) {U : (Fin 4 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hU : ContDiffAt ℝ 2 U (coordEquiv k (t, x))) :
    iteratedDeriv 2 (fun s ↦ U (coordEquiv k (s, x))) t =
        fderiv ℝ (fderiv ℝ U) (coordEquiv k (t, x)) (Pi.single k 1) (Pi.single k 1) ∧
      ∀ j : Fin 3, fderiv ℝ (fderiv ℝ (fun y ↦ U (coordEquiv k (t, y)))) x
          (Pi.single j 1) (Pi.single j 1) =
        fderiv ℝ (fderiv ℝ U) (coordEquiv k (t, x))
          (Pi.single (k.succAbove j) 1) (Pi.single (k.succAbove j) 1) := by
  have hF := hU.comp (t, x) (coordEquiv k).contDiff.contDiffAt
  have h2 (v w : ℝ × (Fin 3 → ℝ)) : fderiv ℝ (fderiv ℝ (U ∘ coordEquiv k)) (t, x) v w =
      fderiv ℝ (fderiv ℝ U) (coordEquiv k (t, x)) (coordEquiv k v) (coordEquiv k w) := by
    have he : fderiv ℝ (⇑(coordEquiv k)) = fun _ ↦ (coordEquiv k).toContinuousLinearMap :=
      funext fun _ ↦ (coordEquiv k).toContinuousLinearMap.hasFDerivAt.fderiv
    rw [TauCeti.fderiv_fderiv_comp_apply hU (coordEquiv k).contDiff.contDiffAt, he,
      fderiv_const_apply]; simp
  exact ⟨by rw [show (fun s ↦ U (coordEquiv k (s, x))) = fun s ↦ (U ∘ coordEquiv k) (s, x)
      from rfl, iteratedDeriv_two_timeSlice (F := U ∘ coordEquiv k) hF, h2, coordEquiv_inl],
    fun j ↦ by rw [show (fun y ↦ U (coordEquiv k (t, y))) = fun y ↦ (U ∘ coordEquiv k) (t, y)
      from rfl, TauCeti.fderiv_fderiv_slice_right_apply hF, h2, coordEquiv_inr]⟩

private lemma waveOpReal_lorentz_diag (k : Fin 4) (H : Matrix (Fin 4) (Fin 4) ℝ)
    (hk : H k k = -1) (hsp : ∀ j : Fin 3, H (k.succAbove j) (k.succAbove j) = 1)
    (hoff : ∀ a b : Fin 4, a ≠ b → H a b = 0) {U : (Fin 4 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hU : ContDiffAt ℝ 2 U (coordEquiv k (t, x))) :
    waveOpReal H U (coordEquiv k (t, x)) =
      -iteratedDeriv 2 (fun s ↦ U (coordEquiv k (s, x))) t +
        ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (fun y ↦ U (coordEquiv k (t, y)))) x
          (Pi.single j 1) (Pi.single j 1) := by
  obtain ⟨hdt2, hdx2⟩ := sndFDeriv_coordEquiv k hU; rw [hdt2]; simp_rw [hdx2, waveOpReal_apply]
  have hdiag (i : Fin 4) : (∑ j : Fin 4, H i j * fderiv ℝ (fderiv ℝ U) (coordEquiv k (t, x))
      (Pi.single i 1) (Pi.single j 1)) =
      H i i * fderiv ℝ (fderiv ℝ U) (coordEquiv k (t, x)) (Pi.single i 1) (Pi.single i 1) :=
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [hoff i j hj.symm, zero_mul]) (by simp)
  simp_rw [hdiag, Fin.sum_univ_succAbove _ k, hk, hsp, neg_one_mul, one_mul]

/-- Evaluation of `waveOpReal (signatureRep 4 1)` in `(t, x) = (y 0, Fin.tail y)` coordinates. -/
theorem waveOpReal_signatureRep_four_one_eq {U : (Fin 4 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hU : ContDiffAt ℝ 2 U (Fin.cons t x)) :
    let u : ℝ → (Fin 3 → ℝ) → ℝ := fun s y ↦ U (Fin.cons s y)
    waveOpReal (signatureRep 4 1) U (Fin.cons t x) =
      -iteratedDeriv 2 (fun s ↦ u s x) t +
        ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (u t)) x (Pi.single j 1) (Pi.single j 1) := by
  simpa only [coordEquiv_zero] using waveOpReal_lorentz_diag 0 (signatureRep 4 1) (by simp)
    (fun j ↦ by fin_cases j <;> simp) (fun a b hab ↦ by simp [hab])
    (by simpa [coordEquiv_zero] using hU)

/-- Evaluation of `waveOpReal (signatureRep 4 3)` in `(x, t) = (Fin.init y, y 3)` coordinates. -/
theorem waveOpReal_signatureRep_four_three_eq {U : (Fin 4 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hU : ContDiffAt ℝ 2 U (Fin.snoc x t)) :
    let u : ℝ → (Fin 3 → ℝ) → ℝ := fun s y ↦ U (Fin.snoc y s)
    waveOpReal (signatureRep 4 3) U (Fin.snoc x t) =
      iteratedDeriv 2 (fun s ↦ u s x) t -
        ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (u t)) x (Pi.single j 1) (Pi.single j 1) := by
  have h := waveOpReal_lorentz_diag 3 (-signatureRep 4 3) (by simp)
    (fun j ↦ by fin_cases j <;> simp [Fin.succAbove]) (fun a b hab ↦ by simp [hab])
    (by simpa [coordEquiv_three] using hU)
  rw [coordEquiv_three, waveOpReal_neg] at h; simp only [coordEquiv_three] at h; linarith

private lemma cauchy_uniqueness_lorentz {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (k : Fin 4)
    (H : Matrix (Fin 4) (Fin 4) ℝ) (hk : H k k = -1)
    (hsp : ∀ j : Fin 3, H (k.succAbove j) (k.succAbove j) = 1)
    (hoff : ∀ a b : Fin 4, a ≠ b → H a b = 0) {U₁ U₂ : (Fin 4 → ℝ) → ℝ}
    (hU₁ : ContDiff ℝ 2 U₁) (hU₂ : ContDiff ℝ 2 U₂)
    (hsupp₁ : ∀ y : Fin 4 → ℝ, y k ∈ Set.Icc (-T) T →
      (∃ j : Fin 3, R ≤ |y (k.succAbove j)|) → U₁ y = 0)
    (hsupp₂ : ∀ y : Fin 4 → ℝ, y k ∈ Set.Icc (-T) T →
      (∃ j : Fin 3, R ≤ |y (k.succAbove j)|) → U₂ y = 0)
    (hwave₁ : ∀ y : Fin 4 → ℝ, y k ∈ Set.Icc (-T) T → waveOpReal H U₁ y = 0)
    (hwave₂ : ∀ y : Fin 4 → ℝ, y k ∈ Set.Icc (-T) T → waveOpReal H U₂ y = 0)
    (hinit0 : ∀ x : Fin 3 → ℝ, U₁ (coordEquiv k (0, x)) = U₂ (coordEquiv k (0, x)))
    (hinit1 : ∀ x : Fin 3 → ℝ, fderiv ℝ U₁ (coordEquiv k (0, x)) (Pi.single k 1) =
      fderiv ℝ U₂ (coordEquiv k (0, x)) (Pi.single k 1))
    {y : Fin 4 → ℝ} (hy : y k ∈ Set.Icc (-T) T) : U₁ y = U₂ y := by
  let U := U₁ - U₂
  let u : ℝ → (Fin 3 → ℝ) → ℝ := fun r x ↦ U (coordEquiv k (r, x))
  have hu : ContDiff ℝ 2 (Function.uncurry u) := (hU₁.sub hU₂).comp (coordEquiv k).contDiff
  have hck (s : ℝ) (x : Fin 3 → ℝ) : (coordEquiv k (s, x)) k = s := by simp [coordEquiv]
  have hsupp (s : ℝ) (hs : s ∈ Set.Icc (-T) T) (x : Fin 3 → ℝ) :
      (∃ j : Fin 3, R ≤ |x j|) → u s x = 0 := fun ⟨j, hj⟩ ↦
    sub_eq_zero.mpr ((hsupp₁ _ (by rwa [hck]) ⟨j, by simpa [coordEquiv] using hj⟩).trans
      (hsupp₂ _ (by rwa [hck]) ⟨j, by simpa [coordEquiv] using hj⟩).symm)
  have hwave (s : ℝ) (hs : s ∈ Set.Icc (-T) T) (x : Fin 3 → ℝ) :
      iteratedDeriv 2 (fun r ↦ u r x) s =
        ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (u s)) x (Pi.single j 1) (Pi.single j 1) := by
    have hw := waveOpReal_sub H (hU₁.contDiffAt (x := coordEquiv k (s, x))) hU₂.contDiffAt
    have hweq := waveOpReal_lorentz_diag k H hk hsp hoff
      ((hU₁.sub hU₂).contDiffAt (x := coordEquiv k (s, x)))
    rw [hwave₁ _ (by rwa [hck]), hwave₂ _ (by rwa [hck]), sub_self] at hw
    change waveOpReal H U (coordEquiv k (s, x)) = -iteratedDeriv 2 (fun r ↦ u r x) s +
      ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (u s)) x (Pi.single j 1) (Pi.single j 1) at hweq; linarith
  have h1u (x : Fin 3 → ℝ) : deriv (fun r ↦ u r x) 0 = 0 := by
    have hγ : HasDerivAt (fun r ↦ coordEquiv k (r, x)) (coordEquiv k (1, 0)) 0 :=
      (coordEquiv k).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
        (by simpa using (hasFDerivAt_prodMk_left (0 : ℝ) x).hasDerivAt)
    rw [coordEquiv_inl] at hγ
    have hu0 := ((hU₁.sub hU₂).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hγ
    rw [show (fun r ↦ u r x) = ((fun y ↦ U₁ y - U₂ y) ∘ fun r ↦ coordEquiv k (r, x)) from rfl,
      hu0.deriv, show fderiv ℝ (fun y ↦ U₁ y - U₂ y) = fderiv ℝ (U₁ - U₂) from rfl,
      fderiv_sub (hU₁.differentiable (by norm_num) _) (hU₂.differentiable (by norm_num) _),
      sub_apply, hinit1 x, sub_self]
  have hinv : coordEquiv k (y k, k.removeNth y) = y := (coordEquiv k).right_inv y
  simpa [u, U, hinv] using sub_eq_zero.mp (cauchy_uniqueness_wave hR hT hu hsupp hwave
    (fun x ↦ sub_eq_zero.mpr (hinit0 x)) h1u hy (k.removeNth y))

/-- Finite-slab Cauchy uniqueness for the `(1, 3)` Lorentzian wave equation
`signatureRep 4 1` on `|y 0| ≤ T`. -/
theorem cauchy_uniqueness_four_one {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {U₁ U₂ : (Fin 4 → ℝ) → ℝ} (hU₁ : ContDiff ℝ 2 U₁) (hU₂ : ContDiff ℝ 2 U₂)
    (hsupp₁ : ∀ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T → (∃ j : Fin 3, R ≤ |y j.succ|) → U₁ y = 0)
    (hsupp₂ : ∀ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T → (∃ j : Fin 3, R ≤ |y j.succ|) → U₂ y = 0)
    (hwave₁ : ∀ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T → waveOpReal (signatureRep 4 1) U₁ y = 0)
    (hwave₂ : ∀ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T → waveOpReal (signatureRep 4 1) U₂ y = 0)
    (hinit0 : ∀ x : Fin 3 → ℝ, U₁ (Fin.cons 0 x) = U₂ (Fin.cons 0 x))
    (hinit1 : ∀ x : Fin 3 → ℝ,
      fderiv ℝ U₁ (Fin.cons 0 x) (Pi.single 0 1) = fderiv ℝ U₂ (Fin.cons 0 x) (Pi.single 0 1))
    (y : Fin 4 → ℝ) (hy : y 0 ∈ Set.Icc (-T) T) : U₁ y = U₂ y :=
  cauchy_uniqueness_lorentz hR hT 0 (signatureRep 4 1) (by simp)
    (fun j ↦ by fin_cases j <;> simp) (fun a b hab ↦ by simp [hab]) hU₁ hU₂ hsupp₁ hsupp₂
    hwave₁ hwave₂ (by simpa [coordEquiv_zero] using hinit0)
    (by simpa [coordEquiv_zero] using hinit1) hy

/-- Finite-slab Cauchy uniqueness for the `(3, 1)` Lorentzian wave equation
`signatureRep 4 3` on `|y 3| ≤ T`. -/
theorem cauchy_uniqueness_four_three {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {U₁ U₂ : (Fin 4 → ℝ) → ℝ} (hU₁ : ContDiff ℝ 2 U₁) (hU₂ : ContDiff ℝ 2 U₂)
    (hsupp₁ : ∀ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T →
      (∃ j : Fin 3, R ≤ |y j.castSucc|) → U₁ y = 0)
    (hsupp₂ : ∀ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T →
      (∃ j : Fin 3, R ≤ |y j.castSucc|) → U₂ y = 0)
    (hwave₁ : ∀ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T → waveOpReal (signatureRep 4 3) U₁ y = 0)
    (hwave₂ : ∀ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T → waveOpReal (signatureRep 4 3) U₂ y = 0)
    (hinit0 : ∀ x : Fin 3 → ℝ, U₁ (Fin.snoc x 0) = U₂ (Fin.snoc x 0))
    (hinit1 : ∀ x : Fin 3 → ℝ,
      fderiv ℝ U₁ (Fin.snoc x 0) (Pi.single 3 1) = fderiv ℝ U₂ (Fin.snoc x 0) (Pi.single 3 1))
    (y : Fin 4 → ℝ) (hy : y 3 ∈ Set.Icc (-T) T) : U₁ y = U₂ y := by
  have hcast (j : Fin 3) : (3 : Fin 4).succAbove j = j.castSucc := by fin_cases j <;> rfl
  exact cauchy_uniqueness_lorentz hR hT 3 (-signatureRep 4 3) (by simp)
    (fun j ↦ by fin_cases j <;> simp [Fin.succAbove]) (fun a b hab ↦ by simp [hab]) hU₁ hU₂
    (fun y hy' ⟨j, hj⟩ ↦ hsupp₁ y hy' ⟨j, by simpa [hcast] using hj⟩)
    (fun y hy' ⟨j, hj⟩ ↦ hsupp₂ y hy' ⟨j, by simpa [hcast] using hj⟩)
    (fun y hy' ↦ by rw [waveOpReal_neg, hwave₁ y hy', neg_zero])
    (fun y hy' ↦ by rw [waveOpReal_neg, hwave₂ y hy', neg_zero])
    (by simpa [coordEquiv_three] using hinit0) (by simpa [coordEquiv_three] using hinit1) hy

private lemma sphericalWave_radial_ode {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) {r : ℝ}
    (hr : r ≠ 0) :
    deriv (deriv (fun s ↦ (ψ (s - t) - ψ (s + t)) / s)) r +
        2 * deriv (fun s ↦ (ψ (s - t) - ψ (s + t)) / s) r / r =
      (deriv (deriv ψ) (r - t) - deriv (deriv ψ) (r + t)) / r := by
  let g (s : ℝ) : ℝ := ψ (s - t) - ψ (s + t)
  let g' (s : ℝ) : ℝ := deriv ψ (s - t) - deriv ψ (s + t)
  let g'' (s : ℝ) : ℝ := deriv (deriv ψ) (s - t) - deriv (deriv ψ) (s + t)
  have hψ1 (a : ℝ) : DifferentiableAt ℝ ψ a := hψ.differentiable (by simp) a
  have hψ2 (a : ℝ) : DifferentiableAt ℝ (deriv ψ) a :=
    (hψ.of_le (by simp)).differentiable_deriv_two a
  have hg1 (s : ℝ) : HasDerivAt g (g' s) s := by
    have ha := (hψ1 (s - t)).hasDerivAt.comp s ((hasDerivAt_id s).sub_const t)
    have hb := (hψ1 (s + t)).hasDerivAt.comp s ((hasDerivAt_id s).add_const t)
    simpa [g, g'] using ha.fun_sub hb
  have hg2 (s : ℝ) : HasDerivAt g' (g'' s) s := by
    have ha := (hψ2 (s - t)).hasDerivAt.comp s ((hasDerivAt_id s).sub_const t)
    have hb := (hψ2 (s + t)).hasDerivAt.comp s ((hasDerivAt_id s).add_const t)
    simpa [g', g''] using ha.fun_sub hb
  have hF1 {s : ℝ} (hs : s ≠ 0) :
      HasDerivAt (fun y ↦ g y / y) ((g' s * s - g s) / s ^ 2) s := by
    simpa using (hg1 s).fun_div (hasDerivAt_id s) hs
  have hev : deriv (fun y ↦ g y / y) =ᶠ[𝓝 r] fun y ↦ (g' y * y - g y) / y ^ 2 :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hr) fun y hy ↦ (hF1 hy).deriv
  have hN : HasDerivAt (fun y ↦ g' y * y - g y) (g'' r * r) r := by
    have hmul := (hg2 r).fun_mul (hasDerivAt_id r)
    exact (hmul.fun_sub (hg1 r)).congr_deriv (by simp)
  have hF2 : HasDerivAt (fun y ↦ (g' y * y - g y) / y ^ 2)
      ((g'' r * r * r ^ 2 - (g' r * r - g r) * (2 * r)) / (r ^ 2) ^ 2) r := by
    simpa using hN.fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)
  rw [hev.deriv_eq, hF2.deriv, (hF1 hr).deriv]
  change ((g'' r * r * r ^ 2 - (g' r * r - g r) * (2 * r)) / (r ^ 2) ^ 2) +
      2 * ((g' r * r - g r) / r ^ 2) / r = g'' r / r
  field_simp; ring

private lemma sphericalWave_time_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (r t : ℝ) :
    iteratedDeriv 2 (fun s ↦ (ψ (r - s) - ψ (r + s)) / r) t =
      (deriv (deriv ψ) (r - t) - deriv (deriv ψ) (r + t)) / r := by
  have hψ1 (a : ℝ) : DifferentiableAt ℝ ψ a := hψ.differentiable (by simp) a
  have hψ2 (a : ℝ) : DifferentiableAt ℝ (deriv ψ) a :=
    (hψ.of_le (by simp)).differentiable_deriv_two a
  let f1 (s : ℝ) : ℝ := (-deriv ψ (r - s) - deriv ψ (r + s)) / r
  have h1 (s : ℝ) : HasDerivAt (fun y ↦ (ψ (r - y) - ψ (r + y)) / r) (f1 s) s := by
    have ha := (hψ1 (r - s)).hasDerivAt.comp s ((hasDerivAt_const s r).fun_sub (hasDerivAt_id s))
    have hb := (hψ1 (r + s)).hasDerivAt.comp s ((hasDerivAt_const s r).fun_add (hasDerivAt_id s))
    exact ((ha.fun_sub hb).div_const r).congr_deriv (by dsimp [f1]; ring)
  have h2 : HasDerivAt f1 ((deriv (deriv ψ) (r - t) - deriv (deriv ψ) (r + t)) / r) t := by
    have ha := (hψ2 (r - t)).hasDerivAt.comp t ((hasDerivAt_const t r).fun_sub (hasDerivAt_id t))
    have hb := (hψ2 (r + t)).hasDerivAt.comp t ((hasDerivAt_const t r).fun_add (hasDerivAt_id t))
    exact ((ha.fun_neg.fun_sub hb).div_const r).congr_deriv (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun y ↦ (ψ (r - y) - ψ (r + y)) / r) = f1 from funext fun s ↦ (h1 s).deriv]
  exact h2.deriv

private lemma sum_fderiv2_eq_laplacian {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    ∑ j : Fin 3, fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single j 1) =
      Laplacian.laplacian (f ∘ EuclideanSpace.equiv (Fin 3) ℝ)
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm x) := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let y := e.symm x
  have hfe : ContDiffAt ℝ 2 (f ∘ e) y := hf.comp y e.contDiff.contDiffAt
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (f ∘ e)) y :=
    (hfe.hasFDerivAt_fderiv le_rfl).differentiableAt
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : fderiv ℝ (fun z ↦ fderiv ℝ (f ∘ e) z (b j)) y (b j) =
      fderiv ℝ (fderiv ℝ (f ∘ e)) y (b j) (b j) := by
    rw [(hfe.hasFDerivAt_fderiv_apply le_rfl (b j)).fderiv]; rfl
  have he : fderiv ℝ (⇑e) = fun _ ↦ (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)) :=
    funext fun _ ↦ e.toContinuousLinearMap.hasFDerivAt.fderiv
  have h2 : fderiv ℝ (fderiv ℝ (f ∘ e)) y (b j) (b j) =
      fderiv ℝ (fderiv ℝ f) (e y) (e (b j)) (e (b j)) := by
    rw [TauCeti.fderiv_fderiv_comp_apply (by simpa [y] using hf) e.contDiff.contDiffAt, he,
      fderiv_const_apply]
    simp [y]
  have heb : e (b j) = Pi.single j (1 : ℝ) := by
    ext i
    change ((EuclideanSpace.basisFun (Fin 3) ℝ j).ofLp i) = (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply, eq_comm]
  rw [h1, h2, heb]; simp [y]

private lemma sphericalWave_contDiff {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : ∀ r ∉ Set.Ioo (1 : ℝ) 2, ψ r = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχ_supp : ∀ t ∉ Set.Ioo (-1 / 3 : ℝ) (1 / 3), χ t = 0) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      χ p.1 * ((ψ (‖p.2‖ - p.1) - ψ (‖p.2‖ + p.1)) / ‖p.2‖)) := by
  let uE : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦
    χ p.1 * ((ψ (‖p.2‖ - p.1) - ψ (‖p.2‖ + p.1)) / ‖p.2‖)
  change ContDiff ℝ ∞ uE
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, z⟩
  by_cases ht : (1 / 3 : ℝ) < |t|
  · have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin 3) | (1 / 3 : ℝ) < |p.1|} :=
      isOpen_Ioi.preimage (continuous_abs.comp continuous_fst)
    have hev : uE =ᶠ[𝓝 (t, z)] 0 := Filter.eventually_of_mem (hopen.mem_nhds ht) fun p hp ↦ by
      have hp_abs : (1 / 3 : ℝ) < |p.1| := hp
      have hp' : p.1 ∉ Set.Ioo (-1 / 3 : ℝ) (1 / 3) := fun ⟨hlo, hhi⟩ ↦ by
        rcases abs_cases p.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      simp [uE, hχ_supp p.1 hp']
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at ht
    by_cases hz : z = 0
    · have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin 3) | |p.1| < 1 / 2 ∧ ‖p.2‖ < 1 / 2} :=
        (isOpen_Iio.preimage (continuous_abs.comp continuous_fst)).inter
          (isOpen_Iio.preimage (continuous_norm.comp continuous_snd))
      have hmem : (t, z) ∈ {p : ℝ × EuclideanSpace ℝ (Fin 3) | |p.1| < 1 / 2 ∧ ‖p.2‖ < 1 / 2} :=
        ⟨by linarith, by simp [hz]⟩
      have hev : uE =ᶠ[𝓝 (t, z)] 0 :=
        Filter.eventually_of_mem (hopen.mem_nhds hmem) fun p hp ↦ by
          have h1 : ‖p.2‖ - p.1 ∉ Set.Ioo (1 : ℝ) 2 := fun h ↦ by
            linarith [h.1, neg_le_abs p.1, hp.1, hp.2]
          have h2 : ‖p.2‖ + p.1 ∉ Set.Ioo (1 : ℝ) 2 := fun h ↦ by
            linarith [h.1, le_abs_self p.1, hp.1, hp.2]
          simp [uE, hψ_supp _ h1, hψ_supp _ h2]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hn : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ ‖p.2‖) (t, z) :=
        (contDiffAt_norm ℝ hz).comp (t, z) contDiffAt_snd
      exact (hχ.contDiffAt.comp _ contDiffAt_fst).mul
        (((hψ.contDiffAt.comp _ (hn.sub contDiffAt_fst)).sub
          (hψ.contDiffAt.comp _ (hn.add contDiffAt_fst))).div hn (norm_ne_zero_iff.mpr hz))

private def sphericalWaveBase (ψ χ : ℝ → ℝ) (s : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  χ s * ((ψ (‖(EuclideanSpace.equiv (Fin 3) ℝ).symm y‖ - s) -
    ψ (‖(EuclideanSpace.equiv (Fin 3) ℝ).symm y‖ + s)) /
      ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm y‖)

private lemma sphericalWaveBase_apply (ψ χ : ℝ → ℝ) (s : ℝ) (y : Fin 3 → ℝ) :
    sphericalWaveBase ψ χ s y =
      χ s * ((ψ (‖(EuclideanSpace.equiv (Fin 3) ℝ).symm y‖ - s) -
        ψ (‖(EuclideanSpace.equiv (Fin 3) ℝ).symm y‖ + s)) /
          ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm y‖) := rfl

private lemma sphericalWaveBase_contDiff {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : ∀ r ∉ Set.Ioo (1 : ℝ) 2, ψ r = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχ_supp : ∀ t ∉ Set.Ioo (-1 / 3 : ℝ) (1 / 3), χ t = 0) :
    ContDiff ℝ ∞ (Function.uncurry (sphericalWaveBase ψ χ)) :=
  (sphericalWave_contDiff hψ hψ_supp hχ hχ_supp).comp
    (contDiff_fst.prodMk ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp contDiff_snd))

private lemma sphericalWaveBase_waveEq {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : ∀ r ∉ Set.Ioo (1 : ℝ) 2, ψ r = 0)
    (hχ_one : ∀ t ∈ Set.Icc (-7 / 24 : ℝ) (7 / 24), χ t = 1)
    (hsm : ContDiff ℝ ∞ (Function.uncurry (sphericalWaveBase ψ χ)))
    {t : ℝ} (ht : t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) (x : Fin 3 → ℝ) :
    iteratedDeriv 2 (fun s ↦ sphericalWaveBase ψ χ s x) t =
      ∑ j : Fin 3,
        fderiv ℝ (fderiv ℝ (sphericalWaveBase ψ χ t)) x (Pi.single j 1) (Pi.single j 1) := by
  let u₀ := sphericalWaveBase ψ χ
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let z := e.symm x
  by_cases hz : ‖z‖ < 1 / 2
  · have hst : (fun s ↦ u₀ s x) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      have hopen : IsOpen {s : ℝ | |s| < 1 / 2} := isOpen_Iio.preimage continuous_abs
      have hmem : t ∈ {s : ℝ | |s| < 1 / 2} := by
        rw [Set.mem_ofPred_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun s hs ↦ ?_
      have hs' : |s| < 1 / 2 := hs
      have h1 : ‖z‖ - s ∉ Set.Ioo (1 : ℝ) 2 := fun h ↦ by
        linarith [h.1, neg_le_abs s, hs']
      have h2 : ‖z‖ + s ∉ Set.Ioo (1 : ℝ) 2 := fun h ↦ by
        linarith [h.1, le_abs_self s, hs']
      change χ s * ((ψ (‖z‖ - s) - ψ (‖z‖ + s)) / ‖z‖) = 0
      rw [hψ_supp _ h1, hψ_supp _ h2]; ring
    have hsx : u₀ t =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have hopen : IsOpen {y : Fin 3 → ℝ | ‖e.symm y‖ < 1 / 2} :=
        isOpen_Iio.preimage (continuous_norm.comp e.symm.continuous)
      refine Filter.eventually_of_mem (hopen.mem_nhds hz) fun y hy ↦ ?_
      have hy' : ‖e.symm y‖ < 1 / 2 := hy
      have h1 : ‖e.symm y‖ - t ∉ Set.Ioo (1 : ℝ) 2 := fun h ↦ by linarith [h.1, ht.1, hy']
      have h2 : ‖e.symm y‖ + t ∉ Set.Ioo (1 : ℝ) 2 := fun h ↦ by linarith [h.1, ht.2, hy']
      change χ t * ((ψ (‖e.symm y‖ - t) - ψ (‖e.symm y‖ + t)) / ‖e.symm y‖) = 0
      rw [hψ_supp _ h1, hψ_supp _ h2]; ring
    have hfd0 : fderiv ℝ (u₀ t) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      hsx.fderiv.trans (Filter.Eventually.of_forall fun _ ↦ fderiv_const_apply 0)
    rw [hst.iteratedDeriv_eq 2, show iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) t = 0 by simp,
      hfd0.fderiv_eq, fderiv_const_apply]
    simp
  · push Not at hz
    have hzne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; norm_num at hz
    have hrne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hzne
    have hχt : χ t = 1 := hχ_one t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hopenT : IsOpen (Set.Ioo (-7 / 24 : ℝ) (7 / 24)) := isOpen_Ioo
    have hmemT : t ∈ Set.Ioo (-7 / 24 : ℝ) (7 / 24) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hevT : (fun s ↦ u₀ s x) =ᶠ[𝓝 t] fun s ↦ (ψ (‖z‖ - s) - ψ (‖z‖ + s)) / ‖z‖ :=
      Filter.eventually_of_mem (hopenT.mem_nhds hmemT) fun s hs ↦ by
        change χ s * ((ψ (‖z‖ - s) - ψ (‖z‖ + s)) / ‖z‖) = _
        rw [hχ_one s (Ioo_subset_Icc_self hs), one_mul]
    rw [hevT.iteratedDeriv_eq 2, sphericalWave_time_deriv hψ ‖z‖ t]
    have hux : ContDiffAt ℝ 2 (u₀ t) x :=
      ((hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffAt
    rw [sum_fderiv2_eq_laplacian hux]
    have hcomp : u₀ t ∘ e = fun y : EuclideanSpace ℝ (Fin 3) ↦
        (ψ (‖y‖ - t) - ψ (‖y‖ + t)) / ‖y‖ := by
      ext y
      change χ t * ((ψ (‖e.symm (e y)‖ - t) - ψ (‖e.symm (e y)‖ + t)) / ‖e.symm (e y)‖) = _
      rw [hχt, one_mul, e.symm_apply_apply]
    let F : ℝ → ℝ := fun r ↦ (ψ (r - t) - ψ (r + t)) / r
    have hF : ContDiffAt ℝ 2 F ‖z‖ :=
      (((hψ.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)).sub
        (hψ.contDiffAt.comp _ (contDiffAt_id.add contDiffAt_const))).div
          contDiffAt_id hrne).of_le (by simp)
    rw [hcomp, ContDiffAt.laplacian_comp_norm hF hzne, finrank_euclideanSpace_fin]
    norm_num
    exact (sphericalWave_radial_ode hψ t hrne).symm

private def sphericalWaveScaled (ψ χ : ℝ → ℝ) (c : ℝ) (s : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  sphericalWaveBase ψ χ (c * s) (c • y)

private lemma sphericalWaveScaled_apply (ψ χ : ℝ → ℝ) (c : ℝ) (s : ℝ) (y : Fin 3 → ℝ) :
    sphericalWaveScaled ψ χ c s y = sphericalWaveBase ψ χ (c * s) (c • y) := rfl

private lemma sphericalWaveScaled_contDiff {ψ χ : ℝ → ℝ} (c : ℝ)
    (hsm0 : ContDiff ℝ ∞ (Function.uncurry (sphericalWaveBase ψ χ))) :
    ContDiff ℝ ∞ (Function.uncurry (sphericalWaveScaled ψ χ c)) := by
  let L : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ × (Fin 3 → ℝ) :=
    (c • ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).prod
      (c • ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  have heq : Function.uncurry (sphericalWaveScaled ψ χ c) =
      Function.uncurry (sphericalWaveBase ψ χ) ∘ L := by
    ext ⟨s, y⟩
    simp [L, sphericalWaveScaled_apply, smul_eq_mul]
  rw [heq]
  exact hsm0.comp L.contDiff

private lemma sphericalWaveScaled_support {ψ χ : ℝ → ℝ}
    (hψ_supp : ∀ r ∉ Set.Ioo (1 : ℝ) 2, ψ r = 0) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ Set.Icc (-(R / 12)) (R / 12)) {x : Fin 3 → ℝ}
    (hx : ∃ j : Fin 3, R ≤ |x j|) :
    sphericalWaveScaled ψ χ (3 / R) t x = 0 := by
  let c : ℝ := 3 / R; let T : ℝ := R / 12; let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hc : 0 < c := by positivity
  obtain ⟨j, hj⟩ := hx
  have hct : |c * t| ≤ 1 / 4 := abs_le.mpr
    ⟨by rw [show -(1 / 4 : ℝ) = c * (-T) by dsimp [c, T]; field_simp; norm_num]
        exact mul_le_mul_of_nonneg_left ht.1 hc.le,
     by rw [show (1 / 4 : ℝ) = c * T by dsimp [c, T]; field_simp; norm_num]
        exact mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  have hcomp : 3 ≤ |(c • x) j| := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    calc (3 : ℝ) = c * R := by dsimp [c]; field_simp
      _ ≤ c * |x j| := mul_le_mul_of_nonneg_left hj hc.le
  have hnorm : 3 ≤ ‖e.symm (c • x)‖ := hcomp.trans (by
    have hle := PiLp.norm_apply_le (e.symm (c • x)) j
    rw [Real.norm_eq_abs] at hle
    change |e (e.symm (c • x)) j| ≤ ‖e.symm (c • x)‖ at hle
    rwa [e.apply_symm_apply] at hle)
  have h1 : ‖e.symm (c • x)‖ - c * t ∉ Set.Ioo (1 : ℝ) 2 := fun h ↦ by
    linarith [h.2, le_abs_self (c * t), hct]
  have h2 : ‖e.symm (c • x)‖ + c * t ∉ Set.Ioo (1 : ℝ) 2 := fun h ↦ by
    linarith [h.2, neg_le_abs (c * t), hct]
  rw [sphericalWaveScaled_apply, sphericalWaveBase_apply]
  change χ (c * t) * ((ψ (‖e.symm (c • x)‖ - c * t) -
    ψ (‖e.symm (c • x)‖ + c * t)) / ‖e.symm (c • x)‖) = 0
  rw [hψ_supp _ h1, hψ_supp _ h2]; ring

private lemma sphericalWaveScaled_waveEq {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : ∀ r ∉ Set.Ioo (1 : ℝ) 2, ψ r = 0)
    (hχ_one : ∀ t ∈ Set.Icc (-7 / 24 : ℝ) (7 / 24), χ t = 1)
    (hsm0 : ContDiff ℝ ∞ (Function.uncurry (sphericalWaveBase ψ χ)))
    {R t : ℝ} (hR : 0 < R) (ht : t ∈ Set.Icc (-(R / 12)) (R / 12)) (x : Fin 3 → ℝ) :
    iteratedDeriv 2 (fun s ↦ sphericalWaveScaled ψ χ (3 / R) s x) t =
      ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (sphericalWaveScaled ψ χ (3 / R) t)) x
        (Pi.single j 1) (Pi.single j 1) := by
  let c : ℝ := 3 / R; let T : ℝ := R / 12; let u₀ := sphericalWaveBase ψ χ
  have hc : 0 < c := by positivity
  have hct : c * t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) :=
    ⟨by rw [show (-1 / 4 : ℝ) = c * (-T) by dsimp [c, T]; field_simp; norm_num]
        exact mul_le_mul_of_nonneg_left ht.1 hc.le,
     by rw [show (1 / 4 : ℝ) = c * T by dsimp [c, T]; field_simp; norm_num]
        exact mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  have hweq := sphericalWaveBase_waveEq hψ hψ_supp hχ_one hsm0 hct (c • x)
  have ht_diff : ContDiff ℝ ∞ fun r ↦ u₀ r (c • x) :=
    hsm0.comp (contDiff_id.prodMk contDiff_const)
  have ht2 : iteratedDeriv 2 (fun s ↦ sphericalWaveScaled ψ χ c s x) t =
      c ^ 2 * iteratedDeriv 2 (fun r ↦ u₀ r (c • x)) (c * t) := by
    have h1 (s : ℝ) : HasDerivAt (fun y ↦ u₀ (c * y) (c • x))
        (c * deriv (fun r ↦ u₀ r (c • x)) (c * s)) s := by
      have hd := (ht_diff.differentiable (by simp) (c * s)).hasDerivAt.comp s
        ((hasDerivAt_id s).const_mul c)
      exact hd.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ c * deriv (fun r ↦ u₀ r (c • x)) (c * y))
        (c ^ 2 * deriv (deriv fun r ↦ u₀ r (c • x)) (c * t)) t := by
      have hd := (((ht_diff.of_le (by simp)).differentiable_deriv_two
        (c * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul c)).const_mul c
      exact hd.congr_deriv (by simp; ring)
    rw [show (fun s ↦ sphericalWaveScaled ψ χ c s x) = fun s ↦ u₀ (c * s) (c • x) from rfl,
      iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun s ↦ u₀ (c * s) (c • x)) =
        fun s ↦ c * deriv (fun r ↦ u₀ r (c • x)) (c * s) from funext fun s ↦ (h1 s).deriv,
      h2.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  let S : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  have hS_eq : (HSMul.hSMul c : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = ⇑S :=
    funext fun y ↦ by simp [S]
  have hsp2 (j : Fin 3) :
      fderiv ℝ (fderiv ℝ (sphericalWaveScaled ψ χ c t)) x (Pi.single j 1) (Pi.single j 1) =
        c ^ 2 * fderiv ℝ (fderiv ℝ (u₀ (c * t))) (c • x) (Pi.single j 1) (Pi.single j 1) := by
    have hfu0 : ContDiffAt ℝ 2 (u₀ (c * t)) (c • x) :=
      ((hsm0.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffAt
    have he : fderiv ℝ (⇑S) = fun _ ↦ S := funext fun _ ↦ S.hasFDerivAt.fderiv
    have hcomp :=
      TauCeti.fderiv_fderiv_comp_apply hfu0 S.contDiff.contDiffAt (Pi.single j 1) (Pi.single j 1)
    rw [hS_eq, he, fderiv_const_apply] at hcomp
    simp only [zero_apply, map_zero, add_zero] at hcomp
    have hfn : sphericalWaveScaled ψ χ c t = u₀ (c * t) ∘ ⇑S := by
      ext y; simp [sphericalWaveScaled_apply, u₀, S]
    rw [hfn, hcomp, ← hS_eq]
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  dsimp only [u₀] at hsp2
  change iteratedDeriv 2 (fun s ↦ sphericalWaveScaled ψ χ c s x) t =
    ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (sphericalWaveScaled ψ χ c t)) x
      (Pi.single j 1) (Pi.single j 1)
  rw [ht2, hweq]; simp_rw [hsp2, ← Finset.mul_sum]

private lemma sphericalWaveScaled_nonzero {ψ χ : ℝ → ℝ}
    (hψ_one : ψ (3 / 2) = 1) (hψ_supp2 : ψ 2 = 0) (hχ_one : χ (1 / 4) = 1)
    {R : ℝ} (hR : 0 < R) :
    sphericalWaveScaled ψ χ (3 / R) (R / 12) ![7 * R / 12, 0, 0] ≠ 0 := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let c : ℝ := 3 / R; let T : ℝ := R / 12; let x₀ : Fin 3 → ℝ := ![7 * R / 12, 0, 0]
  have hx₀ : c • x₀ = ![7 / 4, 0, 0] := by
    ext j; fin_cases j <;> simp [x₀, c, smul_eq_mul]; field_simp; norm_num
  have hnorm_x₀ : ‖e.symm (c • x₀)‖ = 7 / 4 := by
    have hof (i : Fin 3) : (e.symm ![7 / 4, 0, 0]).ofLp i = ![7 / 4, 0, 0] i :=
      congrFun (e.apply_symm_apply ![7 / 4, 0, 0]) i
    have hsq : ‖e.symm (c • x₀)‖ ^ 2 = (7 / 4 : ℝ) ^ 2 := by
      rw [hx₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp_rw [hof, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (e.symm (c • x₀))]
  have hct : c * T = 1 / 4 := by dsimp [c, T]; field_simp; norm_num
  rw [sphericalWaveScaled_apply, sphericalWaveBase_apply]
  change χ (c * T) * ((ψ (‖e.symm (c • x₀)‖ - c * T) -
    ψ (‖e.symm (c • x₀)‖ + c * T)) / ‖e.symm (c • x₀)‖) ≠ 0
  rw [hct, hnorm_x₀, hχ_one, show (7 / 4 : ℝ) - 1 / 4 = 3 / 2 by norm_num,
    show (7 / 4 : ℝ) + 1 / 4 = 2 by norm_num, hψ_one, hψ_supp2]
  norm_num

/-- Non-vacuity check: for every `R > 0`, there exist `T > 0` (explicitly `T = R / 12`) and
genuine nonzero `C^2` (in fact `C^∞`) radial spherical wave solutions of `waveOpReal` on the
slab `[-T, T]` satisfying the `[-R, R]^3` spatial support condition for both `(1, 3)` and
`(3, 1)` signatures. -/
theorem cauchy_uniqueness_lorentzian_nonvacuous {R : ℝ} (hR : 0 < R) :
    ∃ T : ℝ, 0 < T ∧
      (∃ U : (Fin 4 → ℝ) → ℝ,
        ContDiff ℝ 2 U ∧
        (∀ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T → (∃ j : Fin 3, R ≤ |y j.succ|) → U y = 0) ∧
        (∀ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T → waveOpReal (signatureRep 4 1) U y = 0) ∧
        (∃ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T ∧ U y ≠ 0)) ∧
      (∃ U : (Fin 4 → ℝ) → ℝ,
        ContDiff ℝ 2 U ∧
        (∀ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T → (∃ j : Fin 3, R ≤ |y j.castSucc|) → U y = 0) ∧
        (∀ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T → waveOpReal (signatureRep 4 3) U y = 0) ∧
        (∃ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T ∧ U y ≠ 0)) := by
  obtain ⟨ψ, hψ, _, _, hψ_supp, hψ_one, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := (1 : ℝ)) (b := 2) (δ := 1 / 4) (by norm_num)
  obtain ⟨χ, hχ, _, _, hχ_supp, hχ_one, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := (-1 / 3 : ℝ)) (b := 1 / 3) (δ := 1 / 24) (by norm_num)
  have hχ_icc : ∀ t ∈ Set.Icc (-7 / 24 : ℝ) (7 / 24), χ t = 1 :=
    fun t ht ↦ hχ_one t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsm0 := sphericalWaveBase_contDiff hψ hψ_supp hχ hχ_supp
  let T : ℝ := R / 12
  have hT : 0 < T := by positivity
  let u := sphericalWaveScaled ψ χ (3 / R)
  have hsmU : ContDiff ℝ ∞ (Function.uncurry u) := sphericalWaveScaled_contDiff (3 / R) hsm0
  have hnz_u : u T ![7 * R / 12, 0, 0] ≠ 0 :=
    sphericalWaveScaled_nonzero (hψ_one (3 / 2) ⟨by norm_num, by norm_num⟩)
      (hψ_supp 2 (by simp)) (hχ_one (1 / 4) ⟨by norm_num, by norm_num⟩) hR
  have hTmem : T ∈ Set.Icc (-T) T := ⟨by linarith, le_rfl⟩
  let L₁ : (Fin 4 → ℝ) →L[ℝ] ℝ × (Fin 3 → ℝ) :=
    (ContinuousLinearMap.proj 0).prod
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj j.succ)
  let L₃ : (Fin 4 → ℝ) →L[ℝ] ℝ × (Fin 3 → ℝ) :=
    (ContinuousLinearMap.proj 3).prod
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj j.castSucc)
  let U₁ : (Fin 4 → ℝ) → ℝ := Function.uncurry u ∘ L₁
  let U₃ : (Fin 4 → ℝ) → ℝ := Function.uncurry u ∘ L₃
  have hU₁_eq (s : ℝ) (y : Fin 3 → ℝ) : Function.uncurry u (L₁ (Fin.cons s y)) = u s y := by
    simp [L₁]
  have hU₃_eq (s : ℝ) (y : Fin 3 → ℝ) : Function.uncurry u (L₃ (Fin.snoc y s)) = u s y := by
    have h3 : Fin.snoc (α := fun _ ↦ ℝ) y s 3 = s := by
      rw [show (3 : Fin 4) = Fin.last 3 from rfl]
      exact Fin.snoc_last (α := fun _ : Fin 4 ↦ ℝ) s y
    simp [L₃, h3]
  refine ⟨T, hT, ⟨U₁, (hsmU.comp L₁.contDiff).of_le (by simp), ?_, ?_, ?_⟩,
    ⟨U₃, (hsmU.comp L₃.contDiff).of_le (by simp), ?_, ?_, ?_⟩⟩
  · intro y hy ⟨j, hj⟩
    change u (y 0) (fun k ↦ y k.succ) = 0
    exact sphericalWaveScaled_support hψ_supp hR hy ⟨j, hj⟩
  · intro y hy
    rw [← Fin.cons_self_tail y, waveOpReal_signatureRep_four_one_eq
      ((hsmU.comp L₁.contDiff).of_le (by simp)).contDiffAt]
    simp_rw [Function.comp_apply, hU₁_eq]
    rw [sphericalWaveScaled_waveEq hψ hψ_supp hχ_icc hsm0 hR hy (Fin.tail y), neg_add_cancel]
  · refine ⟨Fin.cons T ![7 * R / 12, 0, 0], ?_, ?_⟩
    · simpa using hTmem
    · dsimp only [U₁]; rwa [Function.comp_apply, hU₁_eq]
  · intro y hy ⟨j, hj⟩
    change u (y 3) (fun k ↦ y k.castSucc) = 0
    exact sphericalWaveScaled_support hψ_supp hR hy ⟨j, hj⟩
  · intro y hy
    have hy_snoc : Fin.snoc (Fin.init y) (y 3) = y := Fin.snoc_init_self y
    rw [← hy_snoc, waveOpReal_signatureRep_four_three_eq
      ((hsmU.comp L₃.contDiff).of_le (by simp)).contDiffAt]
    simp_rw [Function.comp_apply, hU₃_eq]
    rw [sphericalWaveScaled_waveEq hψ hψ_supp hχ_icc hsm0 hR hy (Fin.init y), sub_self]
  · refine ⟨Fin.snoc ![7 * R / 12, 0, 0] T, ?_, ?_⟩
    · simpa [show (3 : Fin 4) = Fin.last 3 from rfl] using hTmem
    · dsimp only [U₃]; rwa [Function.comp_apply, hU₃_eq]

end HyperbolicEnergy

end Papers.arxiv_2510_07891

end
