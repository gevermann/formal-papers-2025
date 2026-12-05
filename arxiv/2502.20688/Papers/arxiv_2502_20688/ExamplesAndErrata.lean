module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Everardo Rivera-Oliva, "Solving the Riccati
   Equation", arXiv:2502.20688 (v1), https://arxiv.org/abs/2502.20688. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20688.VolterraSeries
public import Papers.arxiv_2502_20688.RiccatiTransformation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Illustrative Riccati Examples and Verified Source Discrepancy Counterexamples

Formalizes the two illustrative Riccati ODE examples of Section 4 in
Everardo Rivera-Oliva, "Solving the Riccati Equation" (`arXiv:2502.20688v1`, lines 322–388),
together with concrete non-vacuity witnesses and verified mathematical counterexamples for the
source discrepancies under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* Example 1 (`(a1)`–`(a8)`): `y' = -λ exp(x²/2) + x y + exp(-x²/2) y²` reduced to
  `p = 0, q = -λ`, `β(x) = 1` (repairing `(a4)`), `α(x) = exp(√λ x)`, `alphaVolterraSeries =
  cosh(√λ x)`, particular solution `y_p`, quadrature term `y_q`, and general solution `y`.
* Example 2 (`(a9)`–`(387)`): `y' = -(2/x²) exp(sin x) + cos(x) y + exp(-sin x) y²` on
  `{x | x ≠ 0}` reduced to `p = 0, q = -2/x²`, `β(x) = 1` (repairing `(a11)`), `α(x) = x²`,
  particular solution `y_p`, quadrature identification on `(0, ∞)` (basepoint `1`, constant
  `C - 1/3`) and `(-∞, 0)` (basepoint `-1`, constant `C + 1/3`), and general solution `y`.
* Non-vacuity and errata counterexamples: concrete witnesses for Examples 1–2, refutation of
  `β = 0` in `(a4)` and `(a11)`, counterexamples to both negative-sign readings of the `(extra1)`
  denominator, the `1 / 12` strict underestimation from omitting `h(t₄)` in `(2.1.21)`, and the
  mismatch between `alphaVolterraSeries` and a literal scalar exponential in `(2.1.29)`–`(extra)`.

## Main declarations

* Example 1: `Papers.arxiv_2502_20688.ex1Q₀` (`ex1Q₀_def`),
  `Papers.arxiv_2502_20688.ex1Q₁` (`ex1Q₁_def`), `Papers.arxiv_2502_20688.ex1Q₂` (`ex1Q₂_def`),
  `Papers.arxiv_2502_20688.ex1Yp`, `Papers.arxiv_2502_20688.ex1Yq`,
  `Papers.arxiv_2502_20688.ex1Sol`, `Papers.arxiv_2502_20688.ex1_toSecondOrder`,
  `Papers.arxiv_2502_20688.ex1_beta_eq_one`,
  `Papers.arxiv_2502_20688.ex1_alphaVolterraSeries_eq`,
  `Papers.arxiv_2502_20688.ex1_alpha_sol`,
  `Papers.arxiv_2502_20688.ex1_isRecursiveIntegratingPairOn`,
  `Papers.arxiv_2502_20688.ex1_particular_eq`, `Papers.arxiv_2502_20688.isRiccatiSol_ex1Yp`,
  `Papers.arxiv_2502_20688.ex1_quadrature_eq`, `Papers.arxiv_2502_20688.isRiccatiSolOn_ex1Sol`.
* Example 2: `Papers.arxiv_2502_20688.ex2Q₀` (`ex2Q₀_def`),
  `Papers.arxiv_2502_20688.ex2Q₁` (`ex2Q₁_def`), `Papers.arxiv_2502_20688.ex2Q₂` (`ex2Q₂_def`),
  `Papers.arxiv_2502_20688.ex2Yp`, `Papers.arxiv_2502_20688.ex2Yq`,
  `Papers.arxiv_2502_20688.ex2Sol`, `Papers.arxiv_2502_20688.ex2_toSecondOrder`,
  `Papers.arxiv_2502_20688.ex2_beta_eq_one`, `Papers.arxiv_2502_20688.ex2_alpha_sol`,
  `Papers.arxiv_2502_20688.ex2_particular_eq`, `Papers.arxiv_2502_20688.isRiccatiSolOn_ex2Yp`,
  `Papers.arxiv_2502_20688.ex2_quadrature_eq`,
  `Papers.arxiv_2502_20688.ex2_quadrature_eq_neg`,
  `Papers.arxiv_2502_20688.isRiccatiSolOn_ex2Sol`.
* Witnesses & errata: `Papers.arxiv_2502_20688.exists_ex1_and_ex2_nonempty_solution_witness`,
  `Papers.arxiv_2502_20688.erratum_a4_and_a11_beta_ne_zero`,
  `Papers.arxiv_2502_20688.erratum_extra1_neg_sign_counterexample`,
  `Papers.arxiv_2502_20688.erratum_2_1_21_missing_h_t4`,
  `Papers.arxiv_2502_20688.erratum_extra_univariate_exp_ne_alpha`.

## Source correspondence

* `main.tex` (`arXiv:2502.20688v1`):
  Eqs. `(a1)`–`(a8)`, `(a9)`–`(387)`, `(2.1.21)`, `(2.1.29)`–`(extra)`, and `(extra1)`.

## Formalization Notes

* Eqs. `(a4)` and `(a11)` claim `β(x) = 0`, whereas `p(x) = 0` yields `β(x) = 1 ≠ 0` under both
  `betaFactor` and `(Riccati 5)`; formalized in `erratum_a4_and_a11_beta_ne_zero`.
* Eq. `(extra1)` prints a minus sign in the exponential denominator; both resulting readings fail
  `y'' - y = 0`, while the repaired formula yields `sinh`; formalized in
  `erratum_extra1_neg_sign_counterexample`.
* Eq. `(2.1.21)` omits `h(t₄)`, strictly underestimating `α(1)` by at least `1 / 12` for
  `h ≡ 2`; formalized in `erratum_2_1_21_missing_h_t4`.
* Eqs. `(2.1.29)`–`(extra)` use univariate notation `H(t_n) = (t_{n-1} - t_n) h(t_n)`; a literal
  scalar exponential evaluates to `exp(1/2) ≠ cosh(1)` for `h ≡ 1` at `x = 1`; formalized in
  `erratum_extra_univariate_exp_ne_alpha`.
-/

public section

namespace Papers.arxiv_2502_20688

open Filter MeasureTheory Set Topology
open scoped intervalIntegral

/-! ### 1. Local Calculus Helpers -/

section LocalHelpers

private lemma iteratedDeriv_two_eq_of_eventually {y y' : ℝ → ℝ} {y'' x : ℝ}
    (hd1 : ∀ᶠ t in 𝓝 x, HasDerivAt y (y' t) t) (hd2 : HasDerivAt y' y'' x) :
    iteratedDeriv 2 y x = y'' := by
  have hdev : deriv y =ᶠ[𝓝 x] y' := hd1.mono fun _ h ↦ h.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hdev.deriv_eq, hd2.deriv]

private lemma secondOrderLinearSol_of_deriv_eq (f₂ f₁ f₀ : ℝ → ℝ) {y y' y'' : ℝ → ℝ}
    (hy_C2 : ContDiff ℝ 2 y) (hd1 : ∀ x : ℝ, HasDerivAt y (y' x) x)
    (hd2 : ∀ x : ℝ, HasDerivAt y' (y'' x) x)
    (hode : ∀ x : ℝ, f₂ x * y'' x + f₁ x * y' x + f₀ x * y x = 0) :
    ODE.IsSecondOrderLinearSol f₂ f₁ f₀ 0 y := by
  refine ⟨hy_C2, fun x ↦ ?_⟩
  have hd2x := iteratedDeriv_two_eq_of_eventually (Eventually.of_forall hd1) (hd2 x)
  simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, (hd1 x).deriv, hd2x]
  exact hode x

private lemma isSecondOrderLinearSolOn_univ_of_global {f₂ f₁ f₀ f y : ℝ → ℝ}
    (h : ODE.IsSecondOrderLinearSol f₂ f₁ f₀ f y) :
    ODE.IsSecondOrderLinearSolOn f₂ f₁ f₀ f Set.univ y :=
  ⟨fun _ _ ↦ h.1.contDiffAt, fun x _ ↦ h.2 x⟩

private lemma contDiff_cosh_linear (c : ℝ) : ContDiff ℝ 2 (fun x : ℝ ↦ Real.cosh (c * x)) := by
  have heq : (fun x : ℝ ↦ Real.cosh (c * x)) =
      fun x ↦ (Real.exp (c * x) + Real.exp (-(c * x))) / 2 := funext fun x ↦ Real.cosh_eq _
  rw [heq]
  exact (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)).div_const 2).of_le le_top

private lemma contDiff_sinh : ContDiff ℝ 2 Real.sinh := by
  have heq : Real.sinh = fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / 2 :=
    funext fun x ↦ Real.sinh_eq x
  rw [heq]
  exact ((Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2).of_le le_top

private lemma hasDerivAt_cosh_linear (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh (c * t)) (c * Real.sinh (c * x)) x :=
  ((Real.hasDerivAt_cosh (c * x)).comp x ((hasDerivAt_id' x).const_mul c)).congr_deriv (by ring)

private lemma hasDerivAt_sinh_linear (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (c * t)) (c * Real.cosh (c * x)) x :=
  ((Real.hasDerivAt_sinh (c * x)).comp x ((hasDerivAt_id' x).const_mul c)).congr_deriv (by ring)

private lemma hasDerivAt_sq_fun (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
  ((hasDerivAt_id' x).pow 2).congr_deriv (by ring)

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]

private lemma hasDerivAt_intervalPrimitive {g : ℝ → ℝ} (hg : Continuous g) (a x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in a..u, g t) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a x)
    (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt

end LocalHelpers

/-! ### 2. Example 1: `y' = -λ exp(x²/2) + x y + exp(-x²/2) y²` -/

section Example1

/-- Coefficient `q₀(x) = -λ exp(x² / 2)` for Example 1. -/
noncomputable def ex1Q₀ (lam x : ℝ) : ℝ := -lam * Real.exp (x ^ 2 / 2)

/-- Explicit defining formula for `ex1Q₀`. -/
theorem ex1Q₀_def (lam : ℝ) :
    ex1Q₀ lam = fun x ↦ -lam * Real.exp (x ^ 2 / 2) := by
  rfl

/-- Pointwise evaluation of `ex1Q₀`. -/
@[simp, grind =]
theorem ex1Q₀_apply (lam x : ℝ) : ex1Q₀ lam x = -lam * Real.exp (x ^ 2 / 2) := by rfl

/-- Coefficient `q₁(x) = x` for Example 1. -/
def ex1Q₁ (x : ℝ) : ℝ := x

/-- Explicit defining formula for `ex1Q₁`. -/
theorem ex1Q₁_def :
    ex1Q₁ = fun x ↦ x := by
  rfl

/-- Pointwise evaluation of `ex1Q₁`. -/
@[simp, grind =]
theorem ex1Q₁_apply (x : ℝ) : ex1Q₁ x = x := by rfl

/-- Coefficient `q₂(x) = exp(-x² / 2)` for Example 1. -/
noncomputable def ex1Q₂ (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2)

/-- Explicit defining formula for `ex1Q₂`. -/
theorem ex1Q₂_def :
    ex1Q₂ = fun x ↦ Real.exp (-x ^ 2 / 2) := by
  rfl

/-- Pointwise evaluation of `ex1Q₂`. -/
@[simp, grind =]
theorem ex1Q₂_apply (x : ℝ) : ex1Q₂ x = Real.exp (-x ^ 2 / 2) := by rfl

/-- Particular solution `y_p(x) = -√λ exp(x² / 2)` for Example 1. -/
noncomputable def ex1Yp (lam x : ℝ) : ℝ := -Real.sqrt lam * Real.exp (x ^ 2 / 2)

/-- Explicit defining formula for `ex1Yp`. -/
theorem ex1Yp_def (lam : ℝ) : ex1Yp lam = fun x ↦ -Real.sqrt lam * Real.exp (x ^ 2 / 2) := by rfl

/-- Pointwise evaluation of `ex1Yp`. -/
@[simp, grind =]
theorem ex1Yp_apply (lam x : ℝ) : ex1Yp lam x = -Real.sqrt lam * Real.exp (x ^ 2 / 2) := by rfl

/-- Quadrature term `y_q(x) = -exp(x² / 2 - 2 √λ x) / (C - (2 √λ)⁻¹ exp(-2 √λ x))` for
Example 1. -/
noncomputable def ex1Yq (lam C x : ℝ) : ℝ :=
  -Real.exp (x ^ 2 / 2 - 2 * Real.sqrt lam * x) /
    (C - (1 / (2 * Real.sqrt lam)) * Real.exp (-2 * Real.sqrt lam * x))

/-- Explicit defining formula for `ex1Yq`. -/
theorem ex1Yq_def (lam C : ℝ) :
    ex1Yq lam C = fun x ↦
      -Real.exp (x ^ 2 / 2 - 2 * Real.sqrt lam * x) /
        (C - (1 / (2 * Real.sqrt lam)) * Real.exp (-2 * Real.sqrt lam * x)) := by rfl

/-- Pointwise evaluation of `ex1Yq`. -/
@[simp, grind =]
theorem ex1Yq_apply (lam C x : ℝ) :
    ex1Yq lam C x =
      -Real.exp (x ^ 2 / 2 - 2 * Real.sqrt lam * x) /
        (C - (1 / (2 * Real.sqrt lam)) * Real.exp (-2 * Real.sqrt lam * x)) := by rfl

/-- General solution `y(x) = y_p(x) + y_q(x)` for Example 1. -/
noncomputable def ex1Sol (lam C x : ℝ) : ℝ := ex1Yp lam x + ex1Yq lam C x

/-- Explicit defining formula for `ex1Sol`. -/
theorem ex1Sol_def (lam C : ℝ) : ex1Sol lam C = fun x ↦ ex1Yp lam x + ex1Yq lam C x := by rfl

/-- Pointwise evaluation of `ex1Sol`. -/
@[simp, grind =]
theorem ex1Sol_apply (lam C x : ℝ) : ex1Sol lam C x = ex1Yp lam x + ex1Yq lam C x := by rfl

private lemma hasDerivAt_ex1Q₂ (x : ℝ) : HasDerivAt ex1Q₂ (-x * ex1Q₂ x) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-x) x :=
    (((hasDerivAt_sq_fun x).fun_neg).div_const 2).congr_deriv (by ring)
  have heq : ex1Q₂ = fun t ↦ Real.exp (-(t ^ 2) / 2) := by
    ext t; simp only [ex1Q₂_apply, neg_div]
  rw [heq]
  exact hpow.exp.congr_deriv (by dsimp only; rw [neg_div]; ring)

/-- Reduction of Example 1 to the second-order linear ODE coefficients `p(x) = 0` and
`q(x) = -λ`. -/
theorem ex1_toSecondOrder (lam x : ℝ) :
    riccatiToSecondOrderP ex1Q₁ ex1Q₂ x = 0 ∧
      riccatiToSecondOrderQ (ex1Q₀ lam) ex1Q₂ x = -lam := by
  constructor
  · rw [riccatiToSecondOrderP_apply, (hasDerivAt_ex1Q₂ x).deriv, ex1Q₁_apply]
    field_simp [Real.exp_ne_zero _]
    ring
  · rw [riccatiToSecondOrderQ_apply, ex1Q₀_apply, ex1Q₂_apply]
    have hexp : Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show -x ^ 2 / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero]
    linear_combination -lam * hexp

/-- Repaired integrating factor `β(x) = 1` for Example 1 via both `betaFactor` and the explicit
square-root formula. -/
theorem ex1_beta_eq_one (x : ℝ) :
    betaFactor (riccatiToSecondOrderP ex1Q₁ ex1Q₂) 0 x = 1 ∧
      Real.exp (-(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, ex1Q₁ t) / Real.sqrt (ex1Q₂ x) = 1 := by
  constructor
  · have hp : ∀ t : ℝ, riccatiToSecondOrderP ex1Q₁ ex1Q₂ t / 2 = 0 := fun t ↦ by
      rw [(ex1_toSecondOrder 0 t).1, zero_div]
    rw [betaFactor_apply]
    simp_rw [hp, intervalIntegral.integral_zero, Real.exp_zero]
  · have hint : (∫ t in (0 : ℝ)..x, ex1Q₁ t) = x ^ 2 / 2 := by
      rw [ex1Q₁_def, integral_id]; ring
    have hsqrt : Real.sqrt (ex1Q₂ x) = Real.exp (-x ^ 2 / 4) := by
      have hexp : ex1Q₂ x = (Real.exp (-x ^ 2 / 4)) ^ 2 := by
        rw [ex1Q₂_apply, sq (Real.exp (-x ^ 2 / 4)), ← Real.exp_add]
        congr 1; ring
      rw [hexp, Real.sqrt_sq (Real.exp_pos _).le]
    rw [hint, hsqrt, show -(1 / 2 : ℝ) * (x ^ 2 / 2) = -x ^ 2 / 4 from by ring]
    exact div_self (Real.exp_ne_zero _)

/-- Identification of `alphaVolterraSeries (fun _ ↦ λ) x` with `cosh(√λ x)` for `0 ≤ λ`. -/
theorem ex1_alphaVolterraSeries_eq {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    alphaVolterraSeries (fun _ ↦ lam) x = Real.cosh (Real.sqrt lam * x) := by
  set u : ℝ → ℝ := fun t ↦ Real.cosh (Real.sqrt lam * t)
  have hu_sol : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun _ ↦ -lam) 0 Set.univ u := by
    refine isSecondOrderLinearSolOn_univ_of_global
      (secondOrderLinearSol_of_deriv_eq (fun _ ↦ 1) 0 (fun _ ↦ -lam)
        (contDiff_cosh_linear (Real.sqrt lam))
        (hasDerivAt_cosh_linear (Real.sqrt lam))
        (fun t ↦ (hasDerivAt_sinh_linear (Real.sqrt lam) t).const_mul (Real.sqrt lam))
        fun t ↦ ?_)
    have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
    have h1 : 1 * (Real.sqrt lam * (Real.sqrt lam * Real.cosh (Real.sqrt lam * t))) +
        (0 : ℝ → ℝ) t * (Real.sqrt lam * Real.sinh (Real.sqrt lam * t)) + (-lam) * u t =
        (Real.sqrt lam * Real.sqrt lam - lam) * u t := by simp only [Pi.zero_apply, u]; ring
    rw [h1, hsq, sub_self, zero_mul]
  have hdu0 : deriv u 0 = 0 := by rw [(hasDerivAt_cosh_linear (Real.sqrt lam) 0).deriv]; simp
  exact (eq_alphaVolterraSeries_of_isSecondOrderLinearSolOn isOpen_univ convex_univ
    (Set.mem_univ 0) continuousOn_const hu_sol (by simp [u]) hdu0 (Set.mem_univ x)).symm

/-- Verification of the normal-form ODE `α'' = λ α`, the integrating-factor pair property for
`α(x) = exp(√λ x)` and `β = 1`, and `alphaVolterraSeries (fun _ ↦ λ) x = cosh(√λ x)` for
`0 ≤ λ`. -/
theorem ex1_alpha_sol {lam : ℝ} (hlam : 0 ≤ lam) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) 0 (fun _ ↦ -lam) 0
        (fun x ↦ Real.exp (Real.sqrt lam * x)) ∧
      IsRecursiveIntegratingPairOn 0 (fun _ ↦ -lam)
        (fun x ↦ Real.exp (Real.sqrt lam * x)) (fun _ ↦ 1) Set.univ ∧
      ∀ x : ℝ, alphaVolterraSeries (fun _ ↦ lam) x = Real.cosh (Real.sqrt lam * x) := by
  set α : ℝ → ℝ := fun x ↦ Real.exp (Real.sqrt lam * x)
  have hα_C2 : ContDiff ℝ 2 α :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hd1 : ∀ x : ℝ, HasDerivAt α (Real.sqrt lam * α x) x := fun x ↦
    (((hasDerivAt_id' x).const_mul (Real.sqrt lam)).exp).congr_deriv (by simp only [α]; ring)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.sqrt lam * α t) (lam * α x) x := fun x ↦ by
    refine ((hd1 x).const_mul (Real.sqrt lam)).congr_deriv ?_
    calc
      Real.sqrt lam * (Real.sqrt lam * α x) = (Real.sqrt lam * Real.sqrt lam) * α x := by ring
      _ = lam * α x := by rw [Real.mul_self_sqrt hlam]
  have hsol := secondOrderLinearSol_of_deriv_eq (fun _ ↦ 1) 0 (fun _ ↦ -lam) hα_C2 hd1 hd2
    fun x ↦ by simp only [Pi.zero_apply]; ring
  refine ⟨hsol, isRecursiveIntegratingPairOn_iff.mpr
    ⟨fun _ _ ↦ ⟨hα_C2.contDiffAt, contDiff_const.contDiffAt⟩,
      fun _ _ ↦ by simp, fun x _ ↦ ?_⟩, ex1_alphaVolterraSeries_eq hlam⟩
  have hα2 := iteratedDeriv_two_eq_of_eventually (Eventually.of_forall hd1) (hd2 x)
  have hβ2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; simp
  rw [hα2, hβ2]; ring

/-- The pair `(exp(√λ x), 1)` is a recursive integrating-factor pair for Example 1 on `ℝ`. -/
theorem ex1_isRecursiveIntegratingPairOn {lam : ℝ} (hlam : 0 ≤ lam) :
    IsRecursiveIntegratingPairOn (riccatiToSecondOrderP ex1Q₁ ex1Q₂)
      (riccatiToSecondOrderQ (ex1Q₀ lam) ex1Q₂)
      (fun x ↦ Real.exp (Real.sqrt lam * x)) (fun _ ↦ 1) Set.univ := by
  rw [show riccatiToSecondOrderP ex1Q₁ ex1Q₂ = 0 from funext fun x ↦ (ex1_toSecondOrder lam x).1,
    show riccatiToSecondOrderQ (ex1Q₀ lam) ex1Q₂ = fun _ ↦ -lam from
      funext fun x ↦ (ex1_toSecondOrder lam x).2]
  exact (ex1_alpha_sol hlam).2.1

/-- Identification of `riccatiParticularSol (exp(√λ ·)) 1 ex1Q₂` with `ex1Yp` and cancellation
`q₀ + q₂ y_p² = 0` for `0 ≤ λ`. -/
theorem ex1_particular_eq {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    riccatiParticularSol (fun t ↦ Real.exp (Real.sqrt lam * t)) (fun _ ↦ 1) ex1Q₂ x =
        ex1Yp lam x ∧
      ex1Q₀ lam x + ex1Q₂ x * ex1Yp lam x ^ 2 = 0 := by
  constructor
  · have hdα : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.sqrt lam * t))
        (Real.sqrt lam * Real.exp (Real.sqrt lam * x)) x :=
      (((hasDerivAt_id' x).const_mul (Real.sqrt lam)).exp).congr_deriv (by ring)
    rw [riccatiParticularSol_apply, hdα.deriv, deriv_const, zero_div, zero_sub, ex1Yp_apply]
    have hα0 : Real.exp (Real.sqrt lam * x) ≠ 0 := Real.exp_ne_zero _
    have hq₂0 : ex1Q₂ x ≠ 0 := Real.exp_ne_zero _
    have hexp_inv : (ex1Q₂ x)⁻¹ = Real.exp (x ^ 2 / 2) := by
      rw [ex1Q₂_apply, ← Real.exp_neg, neg_div, neg_neg]
    field_simp [hα0, hq₂0]
    rw [← hexp_inv]
    field_simp [hq₂0]
  · rw [ex1Q₀_apply, ex1Q₂_apply, ex1Yp_apply]
    have hexp : Real.exp (-x ^ 2 / 2) * (Real.exp (x ^ 2 / 2)) ^ 2 = Real.exp (x ^ 2 / 2) := by
      rw [sq (Real.exp (x ^ 2 / 2)), ← mul_assoc, ← Real.exp_add,
        show -x ^ 2 / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero, one_mul]
    have hmul : Real.exp (-x ^ 2 / 2) * (-Real.sqrt lam * Real.exp (x ^ 2 / 2)) ^ 2 =
        Real.sqrt lam ^ 2 * Real.exp (x ^ 2 / 2) := by
      calc
        Real.exp (-x ^ 2 / 2) * (-Real.sqrt lam * Real.exp (x ^ 2 / 2)) ^ 2
            = Real.sqrt lam ^ 2 * (Real.exp (-x ^ 2 / 2) * (Real.exp (x ^ 2 / 2)) ^ 2) := by
              ring
        _ = Real.sqrt lam ^ 2 * Real.exp (x ^ 2 / 2) := by rw [hexp]
    rw [hmul, Real.sq_sqrt hlam]
    ring

/-- `ex1Yp` is a global Riccati solution of Example 1 on `ℝ` for all `0 ≤ λ`. -/
theorem isRiccatiSol_ex1Yp {lam : ℝ} (hlam : 0 ≤ lam) :
    ODE.IsRiccatiSol (ex1Q₀ lam) ex1Q₁ ex1Q₂ (ex1Yp lam) := by
  have hq₂_C1 : ∀ x ∈ (Set.univ : Set ℝ), ContDiffAt ℝ 1 ex1Q₂ x := fun _ _ ↦
    (Real.contDiff_exp.comp (contDiff_id.pow 2 |>.neg.div_const 2)).of_le le_top |>.contDiffAt
  have hsol := isRiccatiSolOn_riccatiParticularSol isOpen_univ hq₂_C1
    (fun _ _ ↦ Real.exp_ne_zero _) (ex1_isRecursiveIntegratingPairOn hlam)
    (fun _ _ ↦ Real.exp_ne_zero _) (fun _ _ ↦ one_ne_zero)
  exact ODE.isRiccatiSolOn_univ.mp (hsol.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun x _ ↦ (ex1_particular_eq hlam x).1)

/-- Identification of `ex1Yq` with `riccatiQuadratureSol (exp(√λ ·)) ex1Q₂ 0 (C - (2 √λ)⁻¹)`
for `0 < λ`. -/
theorem ex1_quadrature_eq {lam : ℝ} (hlam : 0 < lam) (C x : ℝ) :
    ex1Yq lam C x =
      riccatiQuadratureSol (fun t ↦ Real.exp (Real.sqrt lam * t)) ex1Q₂ 0
        (C - 1 / (2 * Real.sqrt lam)) x := by
  set k : ℝ := Real.sqrt lam
  have hk : k ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hF : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(1 / (2 * k)) * Real.exp (-2 * k * s))
      (((Real.exp (k * t)) ^ 2)⁻¹) t := fun t ↦ by
    refine ((((hasDerivAt_id' t).const_mul (-2 * k)).exp).const_mul
      (-(1 / (2 * k)))).congr_deriv ?_
    have hexp : Real.exp (-2 * k * t) = ((Real.exp (k * t)) ^ 2)⁻¹ := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    rw [← hexp]; field_simp [hk]
  have hcont : Continuous (fun t : ℝ ↦ ((Real.exp (k * t)) ^ 2)⁻¹) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).pow 2).inv₀
      fun _ ↦ pow_ne_zero 2 (Real.exp_ne_zero _)
  have hint : (∫ t in (0 : ℝ)..x, ((Real.exp (k * t)) ^ 2)⁻¹) =
      1 / (2 * k) - (1 / (2 * k)) * Real.exp (-2 * k * x) := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
      (hcont.intervalIntegrable 0 x)
    simp only [mul_zero, Real.exp_zero, mul_one] at heq
    linarith
  have hnum : -(1 / (ex1Q₂ x * (Real.exp (k * x)) ^ 2)) =
      -Real.exp (x ^ 2 / 2 - 2 * k * x) := by
    rw [ex1Q₂_apply, sq (Real.exp (k * x)), ← Real.exp_add, ← Real.exp_add, one_div,
      ← Real.exp_neg]
    congr 2; ring
  rw [riccatiQuadratureSol_apply, ex1Yq_apply, hint, hnum]
  congr 1; ring

/-- `ex1Sol lam C` solves the Example 1 Riccati ODE on its full non-singular domain for `0 < λ`. -/
theorem isRiccatiSolOn_ex1Sol {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    ODE.IsRiccatiSolOn (ex1Q₀ lam) ex1Q₁ ex1Q₂ (ex1Sol lam C)
      {x : ℝ | C - (1 / (2 * Real.sqrt lam)) * Real.exp (-2 * Real.sqrt lam * x) ≠ 0} := by
  set k : ℝ := Real.sqrt lam
  have hk : k ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  set S : Set ℝ := {x : ℝ | C - (1 / (2 * k)) * Real.exp (-2 * k * x) ≠ 0}
  set z : ℝ → ℝ := fun t ↦
    -C * Real.exp (-t ^ 2 / 2 + 2 * k * t) + (1 / (2 * k)) * Real.exp (-t ^ 2 / 2)
  have hz_eq : ∀ t : ℝ, z t =
      -(C - (1 / (2 * k)) * Real.exp (-2 * k * t)) * Real.exp (-t ^ 2 / 2 + 2 * k * t) := by
    intro t
    have hexp : Real.exp (-2 * k * t) * Real.exp (-t ^ 2 / 2 + 2 * k * t) =
        Real.exp (-t ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination -(1 / (2 * k)) * hexp
  have hz0 : ∀ t ∈ S, z t ≠ 0 := fun t ht ↦ by
    rw [hz_eq t]; exact mul_ne_zero (neg_ne_zero.mpr ht) (Real.exp_ne_zero _)
  have hz_deriv : ∀ t ∈ S,
      HasDerivWithinAt z (-(ex1Q₁ t + 2 * ex1Q₂ t * ex1Yp lam t) * z t - ex1Q₂ t) S t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2 + 2 * k * s) (-t + 2 * k) t :=
      ((((hasDerivAt_sq_fun t).fun_neg).div_const 2).add
        ((hasDerivAt_id' t).const_mul (2 * k))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2) (-t) t :=
      (((hasDerivAt_sq_fun t).fun_neg).div_const 2).congr_deriv (by ring)
    have hz_fun : z = fun s ↦
        -C * Real.exp (-(s ^ 2) / 2 + 2 * k * s) + (1 / (2 * k)) * Real.exp (-(s ^ 2) / 2) := by
      ext s; simp only [z, neg_div]
    have hz_d : HasDerivAt z
        (-C * ((-t + 2 * k) * Real.exp (-t ^ 2 / 2 + 2 * k * t)) +
          (1 / (2 * k)) * (-t * Real.exp (-t ^ 2 / 2))) t := by
      rw [hz_fun]
      exact ((h1.exp.const_mul (-C)).add (h2.exp.const_mul (1 / (2 * k)))).congr_deriv
        (by simp only [neg_div]; ring)
    refine hz_d.hasDerivWithinAt.congr_deriv ?_
    have hexp_id : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show -t ^ 2 / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero]
    simp only [ex1Q₁_apply, ex1Q₂_apply, ex1Yp_apply, z]
    have hmid : 2 * Real.exp (-t ^ 2 / 2) * (-Real.sqrt lam * Real.exp (t ^ 2 / 2)) = -2 * k := by
      linear_combination -2 * k * hexp_id
    rw [hmid]
    field_simp [hk]; ring
  have hadd := ODE.isRiccatiSolOn_add_inv_of_linear
    ((isRiccatiSol_ex1Yp hlam.le).isRiccatiSolOn S) hz0 hz_deriv
  refine hadd.1.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun t _ ↦ ?_
  dsimp only
  rw [ex1Sol_apply, ex1Yp_apply, ex1Yq_apply, hz_eq t, mul_inv_rev, ← Real.exp_neg, inv_neg]
  rw [show -(-t ^ 2 / 2 + 2 * k * t) = t ^ 2 / 2 - 2 * k * t from by ring]
  simp only [k]
  ring

end Example1

/-! ### 3. Example 2: `y' = -(2/x²) exp(sin x) + cos(x) y + exp(-sin x) y²` -/

section Example2

/-- Coefficient `q₀(x) = -(2 / x²) exp(sin x)` for Example 2. -/
noncomputable def ex2Q₀ (x : ℝ) : ℝ := -(2 / x ^ 2) * Real.exp (Real.sin x)

/-- Explicit defining formula for `ex2Q₀`. -/
theorem ex2Q₀_def :
    ex2Q₀ = fun x ↦ -(2 / x ^ 2) * Real.exp (Real.sin x) := by
  rfl

/-- Pointwise evaluation of `ex2Q₀`. -/
@[simp, grind =]
theorem ex2Q₀_apply (x : ℝ) : ex2Q₀ x = -(2 / x ^ 2) * Real.exp (Real.sin x) := by rfl

/-- Coefficient `q₁(x) = cos x` for Example 2. -/
noncomputable def ex2Q₁ (x : ℝ) : ℝ := Real.cos x

/-- Explicit defining formula for `ex2Q₁`. -/
theorem ex2Q₁_def :
    ex2Q₁ = Real.cos := by
  rfl

/-- Pointwise evaluation of `ex2Q₁`. -/
@[simp, grind =]
theorem ex2Q₁_apply (x : ℝ) : ex2Q₁ x = Real.cos x := by rfl

/-- Coefficient `q₂(x) = exp(-sin x)` for Example 2. -/
noncomputable def ex2Q₂ (x : ℝ) : ℝ := Real.exp (-Real.sin x)

/-- Explicit defining formula for `ex2Q₂`. -/
theorem ex2Q₂_def :
    ex2Q₂ = fun x ↦ Real.exp (-Real.sin x) := by
  rfl

/-- Pointwise evaluation of `ex2Q₂`. -/
@[simp, grind =]
theorem ex2Q₂_apply (x : ℝ) : ex2Q₂ x = Real.exp (-Real.sin x) := by rfl

/-- Particular solution `y_p(x) = -(2 / x) exp(sin x)` for Example 2. -/
noncomputable def ex2Yp (x : ℝ) : ℝ := -(2 / x) * Real.exp (Real.sin x)

/-- Explicit defining formula for `ex2Yp`. -/
theorem ex2Yp_def : ex2Yp = fun x ↦ -(2 / x) * Real.exp (Real.sin x) := by rfl

/-- Pointwise evaluation of `ex2Yp`. -/
@[simp, grind =]
theorem ex2Yp_apply (x : ℝ) : ex2Yp x = -(2 / x) * Real.exp (Real.sin x) := by rfl

/-- Quadrature term `y_q(x) = -exp(sin x) / (C x⁴ - x / 3)` for Example 2. -/
noncomputable def ex2Yq (C x : ℝ) : ℝ := -Real.exp (Real.sin x) / (C * x ^ 4 - x / 3)

/-- Explicit defining formula for `ex2Yq`. -/
theorem ex2Yq_def (C : ℝ) :
    ex2Yq C = fun x ↦ -Real.exp (Real.sin x) / (C * x ^ 4 - x / 3) := by rfl

/-- Pointwise evaluation of `ex2Yq`. -/
@[simp, grind =]
theorem ex2Yq_apply (C x : ℝ) :
    ex2Yq C x = -Real.exp (Real.sin x) / (C * x ^ 4 - x / 3) := by rfl

/-- General solution `y(x) = y_p(x) + y_q(x)` for Example 2. -/
noncomputable def ex2Sol (C x : ℝ) : ℝ := ex2Yp x + ex2Yq C x

/-- Explicit defining formula for `ex2Sol`. -/
theorem ex2Sol_def (C : ℝ) : ex2Sol C = fun x ↦ ex2Yp x + ex2Yq C x := by rfl

/-- Pointwise evaluation of `ex2Sol`. -/
@[simp, grind =]
theorem ex2Sol_apply (C x : ℝ) : ex2Sol C x = ex2Yp x + ex2Yq C x := by rfl

private lemma hasDerivAt_ex2Q₂ (x : ℝ) : HasDerivAt ex2Q₂ (-Real.cos x * ex2Q₂ x) x :=
  ((Real.hasDerivAt_sin x).fun_neg.exp).congr_deriv (by simp only [ex2Q₂_apply]; ring)

private lemma ex2_toSecondOrder_p (x : ℝ) : riccatiToSecondOrderP ex2Q₁ ex2Q₂ x = 0 := by
  rw [riccatiToSecondOrderP_apply, (hasDerivAt_ex2Q₂ x).deriv, ex2Q₁_apply]
  field_simp [Real.exp_ne_zero _]
  ring

/-- Reduction of Example 2 to the second-order linear ODE coefficients `p(x) = 0` and
`q(x) = -2 / x²` on `{x | x ≠ 0}`. -/
theorem ex2_toSecondOrder {x : ℝ} (hx : x ≠ 0) :
    riccatiToSecondOrderP ex2Q₁ ex2Q₂ x = 0 ∧
      riccatiToSecondOrderQ ex2Q₀ ex2Q₂ x = -2 / x ^ 2 := by
  refine ⟨ex2_toSecondOrder_p x, ?_⟩
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [riccatiToSecondOrderQ_apply, ex2Q₀_apply, ex2Q₂_apply]
  have hexp : Real.exp (-Real.sin x) * Real.exp (Real.sin x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp [hx2]
  rw [hexp]

/-- Repaired integrating factor `β(x) = 1` for Example 2 via both `betaFactor` and the explicit
square-root formula. -/
theorem ex2_beta_eq_one (x : ℝ) :
    betaFactor (riccatiToSecondOrderP ex2Q₁ ex2Q₂) 1 x = 1 ∧
      Real.exp (-(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, ex2Q₁ t) / Real.sqrt (ex2Q₂ x) = 1 := by
  constructor
  · have hp : ∀ t : ℝ, riccatiToSecondOrderP ex2Q₁ ex2Q₂ t / 2 = 0 := fun t ↦ by
      rw [ex2_toSecondOrder_p t, zero_div]
    rw [betaFactor_apply]
    simp_rw [hp, intervalIntegral.integral_zero, Real.exp_zero]
  · have hint : (∫ t in (0 : ℝ)..x, ex2Q₁ t) = Real.sin x := by
      rw [ex2Q₁_def, integral_cos]; simp
    have hsqrt : Real.sqrt (ex2Q₂ x) = Real.exp (-Real.sin x / 2) := by
      have hexp : ex2Q₂ x = (Real.exp (-Real.sin x / 2)) ^ 2 := by
        rw [ex2Q₂_apply, sq, ← Real.exp_add]; congr 1; ring
      rw [hexp, Real.sqrt_sq (Real.exp_pos _).le]
    rw [hint, hsqrt, show -(1 / 2 : ℝ) * Real.sin x = -Real.sin x / 2 from by ring]
    exact div_self (Real.exp_ne_zero _)

/-- Verification of the normal-form ODE `α'' = (2 / x²) α` and the integrating-factor pair
property for `α(x) = x²` and `β = 1` on `{x | x ≠ 0}`. -/
theorem ex2_alpha_sol :
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun x ↦ -(2 / x ^ 2)) 0 {x : ℝ | x ≠ 0}
        (fun x ↦ x ^ 2) ∧
      IsRecursiveIntegratingPairOn
        (riccatiToSecondOrderP ex2Q₁ ex2Q₂) (riccatiToSecondOrderQ ex2Q₀ ex2Q₂)
        (fun x ↦ x ^ 2) (fun _ ↦ 1) {x : ℝ | x ≠ 0} := by
  set α : ℝ → ℝ := fun x ↦ x ^ 2
  have hα_C2 : ContDiff ℝ 2 α := (contDiff_id.pow 2).of_le le_top
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := fun x ↦
    ((hasDerivAt_id' x).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hα2 : ∀ x : ℝ, iteratedDeriv 2 α x = 2 := fun x ↦
    iteratedDeriv_two_eq_of_eventually (Eventually.of_forall hasDerivAt_sq_fun) (hd2 x)
  have hβ2 : ∀ x : ℝ, iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; simp
  refine ⟨⟨fun _ _ ↦ hα_C2.contDiffAt, fun x (hx : x ≠ 0) ↦ ?_⟩,
    isRecursiveIntegratingPairOn_iff.mpr ⟨fun _ _ ↦ ⟨hα_C2.contDiffAt, contDiff_const.contDiffAt⟩,
      fun x _ ↦ by rw [ex2_toSecondOrder_p x]; simp, fun x (hx : x ≠ 0) ↦ ?_⟩⟩
  · simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul, zero_mul, add_zero, hα2 x]
    field_simp [hx]; ring
  · rw [hα2 x, hβ2 x, (ex2_toSecondOrder hx).2]
    field_simp [hx]; ring

/-- Identification of `riccatiParticularSol (fun t ↦ t ^ 2) 1 ex2Q₂` with `ex2Yp` away from `0`. -/
theorem ex2_particular_eq {x : ℝ} (hx : x ≠ 0) :
    riccatiParticularSol (fun t ↦ t ^ 2) (fun _ ↦ 1) ex2Q₂ x = ex2Yp x := by
  rw [riccatiParticularSol_apply, (hasDerivAt_sq_fun x).deriv, deriv_const, zero_div, zero_sub,
    ex2Yp_apply]
  have hq₂0 : ex2Q₂ x ≠ 0 := Real.exp_ne_zero _
  have hexp_inv : (ex2Q₂ x)⁻¹ = Real.exp (Real.sin x) := by
    rw [ex2Q₂_apply, ← Real.exp_neg, neg_neg]
  rw [show 2 * x / (ex2Q₂ x * x ^ 2) = (2 / x) * (ex2Q₂ x)⁻¹ by
    field_simp [hx, hq₂0], hexp_inv]
  ring

/-- `ex2Yp` solves the Example 2 Riccati ODE on `{x | x ≠ 0}`. -/
theorem isRiccatiSolOn_ex2Yp :
    ODE.IsRiccatiSolOn ex2Q₀ ex2Q₁ ex2Q₂ ex2Yp {x : ℝ | x ≠ 0} := by
  have hq₂_C1 : ∀ x ∈ ({x : ℝ | x ≠ 0} : Set ℝ), ContDiffAt ℝ 1 ex2Q₂ x := fun _ _ ↦
    (Real.contDiff_exp.comp Real.contDiff_sin.neg).of_le le_top |>.contDiffAt
  have hsol := isRiccatiSolOn_riccatiParticularSol isOpen_ne hq₂_C1
    (fun _ _ ↦ Real.exp_ne_zero _) ex2_alpha_sol.2
    (fun _ (hx : _ ≠ 0) ↦ pow_ne_zero 2 hx) (fun _ _ ↦ one_ne_zero)
  exact hsol.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun _ hx ↦ ex2_particular_eq hx

private lemma integral_inv_sq_sq_of_nonzero {x₀ x : ℝ} (hsub : uIcc x₀ x ⊆ {t : ℝ | t ≠ 0}) :
    (∫ t in x₀..x, ((t ^ 2) ^ 2)⁻¹) = 1 / (3 * x₀ ^ 3) - 1 / (3 * x ^ 3) := by
  have hF : ∀ t ∈ uIcc x₀ x, HasDerivAt (fun s : ℝ ↦ -(3 * s ^ 3)⁻¹) (((t ^ 2) ^ 2)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := hsub ht
    have hpow : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 3) (9 * t ^ 2) t :=
      (((hasDerivAt_id' t).pow 3).const_mul (3 : ℝ)).congr_deriv (by ring)
    refine (hpow.inv (mul_ne_zero (by norm_num) (pow_ne_zero 3 ht0))).fun_neg.congr_deriv ?_
    field_simp [ht0]; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ ((t ^ 2) ^ 2)⁻¹) (uIcc x₀ x) :=
    ((continuousOn_pow 2).pow 2).inv₀ fun _ ht ↦ pow_ne_zero 2 (pow_ne_zero 2 (hsub ht))
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable
  rw [heq]; ring

private lemma ex2Yq_eq_of_integral {C x c : ℝ} (hx0 : x ≠ 0)
    (hint : (∫ t in (c : ℝ)..x, ((t ^ 2) ^ 2)⁻¹) = 1 / (3 * c ^ 3) - 1 / (3 * x ^ 3)) :
    ex2Yq C x = riccatiQuadratureSol (fun t ↦ t ^ 2) ex2Q₂ c (C - 1 / (3 * c ^ 3)) x := by
  rw [riccatiQuadratureSol_apply, ex2Yq_apply, hint, ex2Q₂_apply]
  have hnum : -(1 / (Real.exp (-Real.sin x) * (x ^ 2) ^ 2)) = -Real.exp (Real.sin x) / x ^ 4 := by
    rw [one_div, mul_inv_rev, ← Real.exp_neg, neg_neg]; ring
  rw [hnum]
  have hden_mul : x ^ 4 * (C - 1 / (3 * c ^ 3) + (1 / (3 * c ^ 3) - 1 / (3 * x ^ 3))) =
      C * x ^ 4 - x / 3 := by
    field_simp [hx0]; ring
  by_cases hden : C * x ^ 4 - x / 3 = 0
  · have hden' : C - 1 / (3 * c ^ 3) + (1 / (3 * c ^ 3) - 1 / (3 * x ^ 3)) = 0 := by
      rw [hden] at hden_mul
      exact (mul_eq_zero.mp hden_mul).resolve_left (pow_ne_zero 4 hx0)
    rw [hden, hden', div_zero, div_zero]
  · have hden' : C - 1 / (3 * c ^ 3) + (1 / (3 * c ^ 3) - 1 / (3 * x ^ 3)) ≠ 0 := fun hz ↦
      hden (by rw [← hden_mul, hz, mul_zero])
    field_simp [hx0, hden, hden']; ring

/-- On `(0, ∞)`, `ex2Yq C` agrees with `riccatiQuadratureSol (fun t ↦ t ^ 2) ex2Q₂ 1 (C - 1 / 3)`.
Because `t⁻⁴` is non-integrable at `t = 0`, the `(0, ∞)` component uses basepoint `1` (`C - 1/3`),
while `(-∞, 0)` uses basepoint `-1` (`C + 1/3`) in `ex2_quadrature_eq_neg`. -/
theorem ex2_quadrature_eq (C : ℝ) {x : ℝ} (hx : 0 < x) :
    ex2Yq C x = riccatiQuadratureSol (fun t ↦ t ^ 2) ex2Q₂ 1 (C - 1 / 3) x := by
  have hsub : uIcc (1 : ℝ) x ⊆ {t : ℝ | t ≠ 0} := fun t ht ↦ by
    have hmin : 0 < min 1 x := lt_min zero_lt_one hx
    rcases le_total 1 x with h1x | hx1
    · rw [uIcc_of_le h1x] at ht; exact (hmin.trans_le ((min_le_left 1 x).trans ht.1)).ne'
    · rw [uIcc_of_ge hx1] at ht; exact (hmin.trans_le ((min_le_right 1 x).trans ht.1)).ne'
  simpa only [one_pow, mul_one] using
    ex2Yq_eq_of_integral (C := C) hx.ne' (integral_inv_sq_sq_of_nonzero hsub)

/-- On `(-∞, 0)`, `ex2Yq C` agrees with
`riccatiQuadratureSol (fun t ↦ t ^ 2) ex2Q₂ (-1) (C + 1 / 3)`. -/
theorem ex2_quadrature_eq_neg (C : ℝ) {x : ℝ} (hx : x < 0) :
    ex2Yq C x = riccatiQuadratureSol (fun t ↦ t ^ 2) ex2Q₂ (-1) (C + 1 / 3) x := by
  have hsub : uIcc (-1 : ℝ) x ⊆ {t : ℝ | t ≠ 0} := fun t ht ↦ by
    have hmax : max (-1 : ℝ) x < 0 := max_lt (by norm_num) hx
    rcases le_total (-1) x with h1x | hx1
    · rw [uIcc_of_le h1x] at ht; exact ((ht.2.trans (le_max_right (-1) x)).trans_lt hmax).ne
    · rw [uIcc_of_ge hx1] at ht; exact ((ht.2.trans (le_max_left (-1) x)).trans_lt hmax).ne
  have heq := ex2Yq_eq_of_integral (C := C) hx.ne (integral_inv_sq_sq_of_nonzero hsub)
  norm_num at heq ⊢
  linarith [heq]

/-- `ex2Sol C` solves the Example 2 Riccati ODE on its full non-singular domain
`{x | x ≠ 0 ∧ C x⁴ - x / 3 ≠ 0}`. -/
theorem isRiccatiSolOn_ex2Sol (C : ℝ) :
    ODE.IsRiccatiSolOn ex2Q₀ ex2Q₁ ex2Q₂ (ex2Sol C)
      {x : ℝ | x ≠ 0 ∧ C * x ^ 4 - x / 3 ≠ 0} := by
  set S : Set ℝ := {x : ℝ | x ≠ 0 ∧ C * x ^ 4 - x / 3 ≠ 0}
  set z : ℝ → ℝ := fun t ↦ -(C * t ^ 4 - t / 3) * Real.exp (-Real.sin t)
  have hz0 : ∀ t ∈ S, z t ≠ 0 := fun _ ht ↦
    mul_ne_zero (neg_ne_zero.mpr ht.2) (Real.exp_ne_zero _)
  have hz_deriv : ∀ t ∈ S,
      HasDerivWithinAt z (-(ex2Q₁ t + 2 * ex2Q₂ t * ex2Yp t) * z t - ex2Q₂ t) S t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1
    have hp : HasDerivAt (fun s : ℝ ↦ -(C * s ^ 4 - s / 3)) (-(4 * C * t ^ 3 - 1 / 3)) t :=
      ((((hasDerivAt_id' t).pow 4).const_mul C).sub
        ((hasDerivAt_id' t).div_const 3)).fun_neg.congr_deriv (by ring)
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.sin s))
        (-Real.cos t * Real.exp (-Real.sin t)) t :=
      ((Real.hasDerivAt_sin t).fun_neg.exp).congr_deriv (by ring)
    refine (hp.fun_mul he).hasDerivWithinAt.congr_deriv ?_
    have hexp_id : Real.exp (-Real.sin t) * Real.exp (Real.sin t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [ex2Q₁_apply, ex2Q₂_apply, ex2Yp_apply, z]
    have hmid : Real.exp (-Real.sin t) * (-(2 / t) * Real.exp (Real.sin t)) = -(2 / t) := by
      linear_combination -(2 / t) * hexp_id
    rw [mul_assoc (2 : ℝ), hmid]
    field_simp [ht0]; ring
  have hadd := ODE.isRiccatiSolOn_add_inv_of_linear
    (isRiccatiSolOn_ex2Yp.mono fun _ (ht : _ ∈ S) ↦ ht.1) hz0 hz_deriv
  refine hadd.1.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun t _ ↦ ?_
  dsimp only
  rw [ex2Sol_apply, ex2Yp_apply, ex2Yq_apply]
  simp only [z]
  rw [mul_inv_rev, ← Real.exp_neg, neg_neg, inv_neg, neg_div, div_eq_mul_inv]
  ring

end Example2

/-! ### 4. Joint Non-Vacuity Witnesses and Verified Errata Counterexamples -/

section NonVacuityAndErrata

/-- Concrete non-degenerate joint witnesses for Examples 1 and 2 (`λ = 1, C = 1` at `x = 0` for
Example 1; `C = 1` on `Ioi 1` and at `x = 2` for Example 2). -/
theorem exists_ex1_and_ex2_nonempty_solution_witness :
    let S₁ : Set ℝ :=
      {x : ℝ | (1 : ℝ) - (1 / (2 * Real.sqrt 1)) * Real.exp (-2 * Real.sqrt 1 * x) ≠ 0}
    let S₂ : Set ℝ := {x : ℝ | x ≠ 0 ∧ (1 : ℝ) * x ^ 4 - x / 3 ≠ 0}
    (0 : ℝ) ∈ S₁ ∧
      ODE.IsRiccatiSolOn (ex1Q₀ 1) ex1Q₁ ex1Q₂ (ex1Sol 1 1) S₁ ∧
      ex1Sol 1 1 0 ≠ ex1Yp 1 0 ∧
      Set.Ioi (1 : ℝ) ⊆ S₂ ∧
      (2 : ℝ) ∈ Set.Ioi (1 : ℝ) ∧
      ODE.IsRiccatiSolOn ex2Q₀ ex2Q₁ ex2Q₂ (ex2Sol 1) (Set.Ioi 1) ∧
      ODE.IsRiccatiSolOn ex2Q₀ ex2Q₁ ex2Q₂ (ex2Sol 1) S₂ ∧
      ex2Sol 1 2 ≠ ex2Yp 2 := by
  intro S₁ S₂
  have h0_mem : (0 : ℝ) ∈ S₁ := by simp [S₁]; norm_num
  have h1_ne : ex1Sol 1 1 0 ≠ ex1Yp 1 0 := by simp [ex1Sol_apply, ex1Yq_apply]; norm_num
  have hsub : Set.Ioi (1 : ℝ) ⊆ S₂ := by
    intro x (hx : 1 < x)
    refine ⟨by linarith, ?_⟩
    have h2 : x < x * x := by nlinarith
    have h3 : x ^ 2 < x ^ 3 := by nlinarith
    have h4 : x ^ 3 < x ^ 4 := by nlinarith
    linarith
  have hsol2 := isRiccatiSolOn_ex2Sol 1
  have h2_ne : ex2Sol 1 2 ≠ ex2Yp 2 := by
    rw [ex2Sol_apply, ne_eq, add_eq_left, ex2Yq_apply, div_eq_zero_iff]
    rintro (hnum | hden)
    · exact (neg_ne_zero.mpr (Real.exp_ne_zero _)) hnum
    · norm_num at hden
  exact ⟨h0_mem, isRiccatiSolOn_ex1Sol zero_lt_one 1, h1_ne, hsub, by norm_num,
    hsol2.mono hsub, hsol2, h2_ne⟩

/-- Refutation of the `β(x) = 0` claims for Examples 1 and 2: both `betaFactor` and the explicit
square-root formula equal `1 ≠ 0` everywhere. -/
theorem erratum_a4_and_a11_beta_ne_zero (x : ℝ) :
    betaFactor (riccatiToSecondOrderP ex1Q₁ ex1Q₂) 0 x = 1 ∧
      betaFactor (riccatiToSecondOrderP ex1Q₁ ex1Q₂) 0 x ≠ 0 ∧
      Real.exp (-(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, ex1Q₁ t) / Real.sqrt (ex1Q₂ x) = 1 ∧
      Real.exp (-(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, ex1Q₁ t) / Real.sqrt (ex1Q₂ x) ≠ 0 ∧
      betaFactor (riccatiToSecondOrderP ex2Q₁ ex2Q₂) 1 x = 1 ∧
      betaFactor (riccatiToSecondOrderP ex2Q₁ ex2Q₂) 1 x ≠ 0 ∧
      Real.exp (-(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, ex2Q₁ t) / Real.sqrt (ex2Q₂ x) = 1 ∧
      Real.exp (-(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, ex2Q₁ t) / Real.sqrt (ex2Q₂ x) ≠ 0 := by
  obtain ⟨h1a, h1b⟩ := ex1_beta_eq_one x
  obtain ⟨h2a, h2b⟩ := ex2_beta_eq_one x
  exact ⟨h1a, h1a.symm ▸ one_ne_zero, h1b, h1b.symm ▸ one_ne_zero,
    h2a, h2a.symm ▸ one_ne_zero, h2b, h2b.symm ▸ one_ne_zero⟩

private lemma alphaVolterraSeries_const_neg_one (x : ℝ) :
    alphaVolterraSeries (fun _ ↦ (-1 : ℝ)) x = Real.cos x := by
  have hsol : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun _ ↦ -(-1 : ℝ)) 0
      Set.univ Real.cos :=
    isSecondOrderLinearSolOn_univ_of_global (secondOrderLinearSol_of_deriv_eq (fun _ ↦ 1) 0
      (fun _ ↦ -(-1 : ℝ)) (Real.contDiff_cos.of_le le_top) Real.hasDerivAt_cos
      (fun t ↦ (Real.hasDerivAt_sin t).fun_neg) fun t ↦ by simp only [Pi.zero_apply]; ring)
  have hd0 : deriv Real.cos 0 = 0 := by
    rw [(Real.hasDerivAt_cos 0).deriv, Real.sin_zero, neg_zero]
  exact (eq_alphaVolterraSeries_of_isSecondOrderLinearSolOn isOpen_univ convex_univ
    (Set.mem_univ 0) continuousOn_const hsol Real.cos_zero hd0 (Set.mem_univ x)).symm

/-- Counterexample to both negative-sign readings of the denominator in the explicit general
solution formula on `p = 0, q = -1, f = 0, C₁ = 1, C₂ = 0`, showing both fail `y'' - y = 0`
while the repaired formula yields `sinh`, solving `y'' - y = 0` globally on `ℝ`. -/
theorem erratum_extra1_neg_sign_counterexample :
    let y₁ : ℝ → ℝ := fun x ↦ Real.cosh x * Real.tan x
    let y₂ : ℝ → ℝ := fun x ↦ Real.cosh x * ∫ t in (0 : ℝ)..x, Real.cosh t ^ 2
    (∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      Real.cosh x * ∫ t in (0 : ℝ)..x,
        ((alphaVolterraSeries (fun _ ↦ (-1 : ℝ)) t) ^ 2)⁻¹ = y₁ x) ∧
      ODE.secondOrderLinearOp (fun _ ↦ 1) 0 (fun _ ↦ -1) y₁ (Real.pi / 4) ≠ 0 ∧
      ¬ ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun _ ↦ -1) 0
        (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) y₁ ∧
      (∀ x : ℝ,
        Real.cosh x * ∫ t in (0 : ℝ)..x,
          (((alphaVolterraSeries (fun _ ↦ (1 : ℝ)) t)⁻¹) ^ 2)⁻¹ = y₂ x) ∧
      ODE.secondOrderLinearOp (fun _ ↦ 1) 0 (fun _ ↦ -1) y₂ 1 ≠ 0 ∧
      ¬ ODE.IsSecondOrderLinearSol (fun _ ↦ 1) 0 (fun _ ↦ -1) 0 y₂ ∧
      secondOrderGeneralSol Real.cosh (fun _ ↦ 1) 0 0 1 0 = Real.sinh ∧
      ODE.IsSecondOrderLinearSol (fun _ ↦ 1) 0 (fun _ ↦ -1) 0 Real.sinh := by
  intro y₁ y₂
  set J₁ : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hy₁_int : ∀ x ∈ J₁,
      Real.cosh x * ∫ t in (0 : ℝ)..x,
        ((alphaVolterraSeries (fun _ ↦ (-1 : ℝ)) t) ^ 2)⁻¹ = y₁ x := by
    intro x hx
    have h0_mem : (0 : ℝ) ∈ J₁ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsub := (convex_Ioo _ _).ordConnected.uIcc_subset h0_mem hx
    have hcos_ne : ∀ t ∈ uIcc (0 : ℝ) x, Real.cos t ≠ 0 :=
      fun t ht ↦ (Real.cos_pos_of_mem_Ioo (hsub ht)).ne'
    have hcont : ContinuousOn (fun t : ℝ ↦ (Real.cos t ^ 2)⁻¹) (uIcc 0 x) :=
      (Real.continuous_cos.continuousOn.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (hcos_ne t ht)
    simp_rw [alphaVolterraSeries_const_neg_one]
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (Real.hasDerivAt_tan (hcos_ne t ht)).congr_deriv (by rw [one_div]))
      hcont.intervalIntegrable
    rw [show (∫ t in (0 : ℝ)..x, (Real.cos t ^ 2)⁻¹) = Real.tan x by
      simpa only [Real.tan_zero, sub_zero] using heq]
  have hpi4_mem : Real.pi / 4 ∈ J₁ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hy₁_op : ODE.secondOrderLinearOp (fun _ ↦ 1) 0 (fun _ ↦ -1) y₁ (Real.pi / 4) ≠ 0 := by
    set y₁' : ℝ → ℝ := fun t ↦ Real.sinh t * Real.tan t + Real.cosh t * (Real.cos t ^ 2)⁻¹
    have hd1_ev : ∀ᶠ t in 𝓝 (Real.pi / 4), HasDerivAt y₁ (y₁' t) t := by
      filter_upwards [isOpen_Ioo.mem_nhds hpi4_mem] with t ht
      exact (Real.hasDerivAt_cosh t).fun_mul
        ((Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ht).ne').congr_deriv (by rw [one_div]))
    have hcos_pi4 : Real.cos (Real.pi / 4) ≠ 0 := (Real.cos_pos_of_mem_Ioo hpi4_mem).ne'
    have htan_pi4 := (Real.hasDerivAt_tan hcos_pi4).congr_deriv (by rw [one_div])
    have hinv_cos : HasDerivAt (fun t : ℝ ↦ (Real.cos t ^ 2)⁻¹)
        (-(2 * Real.cos (Real.pi / 4) * (-Real.sin (Real.pi / 4))) /
          (Real.cos (Real.pi / 4) ^ 2) ^ 2) (Real.pi / 4) :=
      ((Real.hasDerivAt_cos (Real.pi / 4)).pow 2 |>.congr_deriv (by ring)).inv
        (pow_ne_zero 2 hcos_pi4)
    have hd2 := ((Real.hasDerivAt_sinh (Real.pi / 4)).fun_mul htan_pi4).add
      ((Real.hasDerivAt_cosh (Real.pi / 4)).fun_mul hinv_cos)
    have h2 := iteratedDeriv_two_eq_of_eventually hd1_ev hd2
    have htan_eq : Real.tan (Real.pi / 4) = 1 := Real.tan_pi_div_four
    have hsin_eq : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
      rw [Real.tan_eq_sin_div_cos] at htan_eq; exact (div_eq_one_iff_eq hcos_pi4).mp htan_eq
    have hop_eq : ODE.secondOrderLinearOp (fun _ ↦ 1) 0 (fun _ ↦ -1) y₁ (Real.pi / 4) =
        2 * (Real.sinh (Real.pi / 4) + Real.cosh (Real.pi / 4)) / Real.cos (Real.pi / 4) ^ 2 := by
      simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul, h2, y₁, htan_eq, hsin_eq]
      field_simp [hcos_pi4]; ring
    rw [hop_eq]
    have hnum_pos : 0 < 2 * (Real.sinh (Real.pi / 4) + Real.cosh (Real.pi / 4)) := by
      linarith [sinh_pos_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi / 4),
        Real.cosh_pos (Real.pi / 4)]
    exact (div_pos hnum_pos (sq_pos_of_ne_zero hcos_pi4)).ne'
  have hy₁_not : ¬ ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun _ ↦ -1) 0 J₁ y₁ :=
    fun h ↦ hy₁_op (by simpa only [Pi.zero_apply] using h.2 (Real.pi / 4) hpi4_mem)
  have hy₂_int : ∀ x : ℝ,
      Real.cosh x * ∫ t in (0 : ℝ)..x,
        (((alphaVolterraSeries (fun _ ↦ (1 : ℝ)) t)⁻¹) ^ 2)⁻¹ = y₂ x := fun x ↦ by
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hα : alphaVolterraSeries (fun _ ↦ (1 : ℝ)) t = Real.cosh t := by
      simpa only [Real.sqrt_one, one_mul] using ex1_alphaVolterraSeries_eq zero_le_one t
    rw [hα, inv_pow, inv_inv]
  have hy₂_op : ODE.secondOrderLinearOp (fun _ ↦ 1) 0 (fun _ ↦ -1) y₂ 1 ≠ 0 := by
    set G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, Real.cosh t ^ 2
    have hG_d : ∀ x : ℝ, HasDerivAt G (Real.cosh x ^ 2) x :=
      hasDerivAt_intervalPrimitive (Real.continuous_cosh.pow 2) 0
    set y₂' : ℝ → ℝ := fun x ↦ Real.sinh x * G x + Real.cosh x * Real.cosh x ^ 2
    have hd1 : ∀ x : ℝ, HasDerivAt y₂ (y₂' x) x := fun x ↦
      (Real.hasDerivAt_cosh x).fun_mul (hG_d x)
    have hch2 : HasDerivAt (fun t : ℝ ↦ Real.cosh t ^ 2) (2 * Real.cosh 1 * Real.sinh 1) 1 :=
      ((Real.hasDerivAt_cosh 1).pow 2).congr_deriv (by ring)
    have hd2 := ((Real.hasDerivAt_sinh 1).fun_mul (hG_d 1)).add
      ((Real.hasDerivAt_cosh 1).fun_mul hch2)
    have h2 := iteratedDeriv_two_eq_of_eventually (Eventually.of_forall hd1) hd2
    have hop_eq : ODE.secondOrderLinearOp (fun _ ↦ 1) 0 (fun _ ↦ -1) y₂ 1 =
        4 * Real.sinh 1 * Real.cosh 1 ^ 2 := by
      simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul, h2, y₂, G]; ring
    rw [hop_eq]
    exact (mul_pos (mul_pos (by norm_num) (sinh_pos_of_pos zero_lt_one))
      (sq_pos_of_ne_zero (Real.cosh_pos 1).ne')).ne'
  have hy₂_not : ¬ ODE.IsSecondOrderLinearSol (fun _ ↦ 1) 0 (fun _ ↦ -1) 0 y₂ :=
    fun h ↦ hy₂_op (by simpa only [Pi.zero_apply] using h.2 1)
  have hrep_eq : secondOrderGeneralSol Real.cosh (fun _ ↦ 1) 0 0 1 0 = Real.sinh := by
    ext x
    simp only [secondOrderGeneralSol_apply, zero_mul, one_mul, div_one, Pi.zero_apply,
      mul_zero, intervalIntegral.integral_zero, zero_add, add_zero]
    have htanh_d : ∀ t : ℝ, HasDerivAt Real.tanh ((Real.cosh t ^ 2)⁻¹) t := fun t ↦ by
      rw [show Real.tanh = fun s ↦ Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
      refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
        (Real.cosh_pos t).ne').congr_deriv ?_
      have hsq : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
        simpa only [sq] using Real.cosh_sq_sub_sinh_sq t
      rw [hsq, one_div]
    have hcont : Continuous (fun t : ℝ ↦ (Real.cosh t ^ 2)⁻¹) :=
      (Real.continuous_cosh.pow 2).inv₀ fun t ↦ pow_ne_zero 2 (Real.cosh_pos t).ne'
    have hint : (∫ t in (0 : ℝ)..x, (Real.cosh t ^ 2)⁻¹) = Real.tanh x := by
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ htanh_d t)
        (hcont.intervalIntegrable 0 x)
      simpa only [Real.tanh_zero, sub_zero] using heq
    rw [hint, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos x).ne']
  have hsinh_sol := secondOrderLinearSol_of_deriv_eq (fun _ ↦ 1) 0 (fun _ ↦ -1) contDiff_sinh
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh fun _ ↦ by simp only [Pi.zero_apply]; ring
  exact ⟨hy₁_int, hy₁_op, hy₁_not, hy₂_int, hy₂_op, hy₂_not, hrep_eq, hsinh_sol⟩

/-- Counterexample showing that omitting `h(t₄)` in the one-step recursion formula strictly
underestimates `α(1)` by at least `1 / 12` for `h ≡ 2` and `α(x) = cosh(√2 x)`. -/
theorem erratum_2_1_21_missing_h_t4 :
    let h : ℝ → ℝ := fun _ ↦ 2
    let α : ℝ → ℝ := fun x ↦ Real.cosh (Real.sqrt 2 * x)
    let printed : ℝ :=
      1 + (∫ t₁ in (0 : ℝ)..1, ∫ t₂ in (0 : ℝ)..t₁, h t₂) +
        ∫ t₁ in (0 : ℝ)..1, ∫ t₂ in (0 : ℝ)..t₁,
          ∫ t₃ in (0 : ℝ)..t₂, ∫ t₄ in (0 : ℝ)..t₃, h t₂ * α t₄
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) 0 (fun x ↦ -h x) 0 α ∧
      (∀ x : ℝ, α x = 1 + ∫ t₁ in (0 : ℝ)..x, ∫ t₂ in (0 : ℝ)..t₁, h t₂ * α t₂) ∧
      printed + 1 / 12 ≤ α 1 ∧
      printed < α 1 := by
  intro h α printed
  have hsol : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) 0 (fun x ↦ -h x) 0 α := by
    refine secondOrderLinearSol_of_deriv_eq (fun _ ↦ 1) 0 (fun x ↦ -h x)
      (contDiff_cosh_linear (Real.sqrt 2)) (hasDerivAt_cosh_linear (Real.sqrt 2))
      (fun t ↦ (hasDerivAt_sinh_linear (Real.sqrt 2) t).const_mul (Real.sqrt 2)) fun t ↦ ?_
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : 1 * (Real.sqrt 2 * (Real.sqrt 2 * Real.cosh (Real.sqrt 2 * t))) +
        0 * (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t)) + (-h t) * α t =
        (Real.sqrt 2 * Real.sqrt 2 - 2) * α t := by simp only [h, α]; ring
    simp only [Pi.zero_apply] at *
    change 1 * (Real.sqrt 2 * (Real.sqrt 2 * Real.cosh (Real.sqrt 2 * t))) +
        0 * (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t)) + (-h t) * α t = 0
    rw [h1, hsq, sub_self, zero_mul]
  have hα_cont : Continuous α := Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  have heq : ∀ x : ℝ, α x = 1 + ∫ t₁ in (0 : ℝ)..x, ∫ t₂ in (0 : ℝ)..t₁, h t₂ * α t₂ := by
    intro x
    have hdu0 : deriv α 0 = 0 := by rw [(hasDerivAt_cosh_linear (Real.sqrt 2) 0).deriv]; simp
    exact ((isSecondOrderLinearSolOn_normalForm_ivp_iff_integralEq isOpen_univ convex_univ
      (Set.mem_univ 0) continuousOn_const).mp
        ⟨isSecondOrderLinearSolOn_univ_of_global hsol, by simp [α], hdu0⟩).2 x (Set.mem_univ x)
  have hrep := alpha_integralEq_one_step (h := h) convex_univ (Set.mem_univ 0) continuousOn_const
    hα_cont.continuousOn (fun x _ ↦ heq x) (Set.mem_univ 1)
  set I₄ : ℝ → ℝ := fun t₃ ↦ ∫ t₄ in (0 : ℝ)..t₃, α t₄
  set I₃ : ℝ → ℝ := fun t₂ ↦ ∫ t₃ in (0 : ℝ)..t₂, I₄ t₃
  set I₂ : ℝ → ℝ := fun t₁ ↦ ∫ t₂ in (0 : ℝ)..t₁, I₃ t₂
  set I₁ : ℝ := ∫ t₁ in (0 : ℝ)..1, I₂ t₁
  have hI₄_cont : Continuous I₄ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hα_cont.intervalIntegrable a b) 0
  have hI₃_cont : Continuous I₃ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hI₄_cont.intervalIntegrable a b) 0
  have hI₂_cont : Continuous I₂ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hI₃_cont.intervalIntegrable a b) 0
  have hI₄_ge : ∀ t₃ : ℝ, 0 ≤ t₃ → t₃ ≤ I₄ t₃ := fun t₃ ht₃ ↦ by
    have hle := intervalIntegral.integral_mono_on (μ := volume) ht₃
      (continuous_const.intervalIntegrable 0 t₃)
      (hα_cont.intervalIntegrable 0 t₃) fun t₄ _ ↦ Real.one_le_cosh (Real.sqrt 2 * t₄)
    have hc : (∫ _ in (0 : ℝ)..t₃, (1 : ℝ)) = t₃ := by simp
    linarith
  have hI₃_ge : ∀ t₂ : ℝ, 0 ≤ t₂ → t₂ ^ 2 / 2 ≤ I₃ t₂ := fun t₂ ht₂ ↦ by
    have hle := intervalIntegral.integral_mono_on (μ := volume) ht₂
      (continuous_id.intervalIntegrable 0 t₂)
      (hI₄_cont.intervalIntegrable 0 t₂) fun t₃ ht₃ ↦ hI₄_ge t₃ ht₃.1
    simp only [id_eq] at hle
    rw [integral_id, zero_pow two_ne_zero, sub_zero] at hle
    exact hle
  have hI₂_ge : ∀ t₁ : ℝ, 0 ≤ t₁ → t₁ ^ 3 / 6 ≤ I₂ t₁ := fun t₁ ht₁ ↦ by
    have hle := intervalIntegral.integral_mono_on (μ := volume) ht₁
      ((continuous_pow 2).div_const 2 |>.intervalIntegrable 0 t₁)
      (hI₃_cont.intervalIntegrable 0 t₁) fun t₂ ht₂ ↦ hI₃_ge t₂ ht₂.1
    have hcalc : (∫ t₂ in (0 : ℝ)..t₁, t₂ ^ 2 / 2) = t₁ ^ 3 / 6 := by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (by decide), sub_zero]; ring
    rw [hcalc] at hle
    exact hle
  have hI₁_ge : 1 / 24 ≤ I₁ := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((continuous_pow 3).div_const 6 |>.intervalIntegrable 0 1)
      (hI₂_cont.intervalIntegrable 0 1) fun t₁ ht₁ ↦ hI₂_ge t₁ ht₁.1
    have hcalc : (∫ t₁ in (0 : ℝ)..1, t₁ ^ 3 / 6) = 1 / 24 := by
      rw [intervalIntegral.integral_div, integral_pow]; norm_num
    rw [hcalc] at hle
    exact hle
  have htail_rep :
      (∫ t₁ in (0 : ℝ)..1, ∫ t₂ in (0 : ℝ)..t₁,
        ∫ t₃ in (0 : ℝ)..t₂, ∫ t₄ in (0 : ℝ)..t₃, (2 : ℝ) * 2 * α t₄) = 4 * I₁ := by
    have h1 : ∀ t₃ : ℝ, (∫ t₄ in (0 : ℝ)..t₃, (2 : ℝ) * 2 * α t₄) = 4 * I₄ t₃ := fun t₃ ↦ by
      rw [show (fun t₄ ↦ (2 : ℝ) * 2 * α t₄) = fun t₄ ↦ 4 * α t₄ from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul]
    simp_rw [h1, intervalIntegral.integral_const_mul]; rfl
  have htail_prt :
      (∫ t₁ in (0 : ℝ)..1, ∫ t₂ in (0 : ℝ)..t₁,
        ∫ t₃ in (0 : ℝ)..t₂, ∫ t₄ in (0 : ℝ)..t₃, (2 : ℝ) * α t₄) = 2 * I₁ := by
    have h1 : ∀ t₃ : ℝ, (∫ t₄ in (0 : ℝ)..t₃, (2 : ℝ) * α t₄) = 2 * I₄ t₃ := fun t₃ ↦
      intervalIntegral.integral_const_mul _ _
    simp_rw [h1, intervalIntegral.integral_const_mul]; rfl
  have hdiff : α 1 - printed = 2 * I₁ := by
    dsimp only [printed, h] at hrep ⊢
    rw [hrep, htail_rep, htail_prt]
    ring
  refine ⟨hsol, heq, by linarith, by linarith⟩

/-- Counterexample showing that for `h ≡ 1`, `alphaVolterraSeries h 1 = cosh 1` strictly differs
from the literal scalar exponential `exp(∫₀¹ (1 - t) h(t) dt) = exp(1 / 2)`. -/
theorem erratum_extra_univariate_exp_ne_alpha :
    let h : ℝ → ℝ := fun _ ↦ 1
    alphaVolterraSeries h 1 = Real.cosh 1 ∧
      Real.exp (∫ t in (0 : ℝ)..1, (1 - t) * h t) = Real.exp (1 / 2) ∧
      alphaVolterraSeries h 1 < Real.exp (∫ t in (0 : ℝ)..1, (1 - t) * h t) ∧
      alphaVolterraSeries h 1 ≠ Real.exp (∫ t in (0 : ℝ)..1, (1 - t) * h t) := by
  intro h
  have hα : alphaVolterraSeries h 1 = Real.cosh 1 := by
    simpa only [Real.sqrt_one, mul_one] using ex1_alphaVolterraSeries_eq zero_le_one 1
  have hint : (∫ t in (0 : ℝ)..1, (1 - t) * h t) = 1 / 2 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) ((1 - t) * h t) t :=
      fun t _ ↦ ((hasDerivAt_id' t).sub ((hasDerivAt_sq_fun t).div_const 2)).congr_deriv
        (by dsimp only [h]; ring)
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) * h t) :=
      (continuous_const.sub continuous_id).mul continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    norm_num
  have hlt : Real.cosh 1 < Real.exp (1 / 2) := by
    have hlo : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hhi : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he0 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have hsq_cosh : Real.cosh 1 ^ 2 = (Real.exp 1 ^ 2 + 1) ^ 2 / (4 * Real.exp 1 ^ 2) := by
      rw [Real.cosh_eq, Real.exp_neg]; field_simp [he0]; ring
    have hsq_exp : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hsq1 : Real.exp 1 ^ 2 < 2.72 ^ 2 := by nlinarith [Real.exp_pos 1]
    have hsq2 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by nlinarith [Real.exp_pos 1]
    have hnum_lt : (Real.exp 1 ^ 2 + 1) ^ 2 < 4 * Real.exp 1 ^ 3 := by
      have h1 : (Real.exp 1 ^ 2 + 1) ^ 2 < (2.72 ^ 2 + 1) ^ 2 := by nlinarith [Real.exp_pos 1]
      have h2 : (2.72 ^ 2 + 1 : ℝ) ^ 2 < 4 * 2.7 ^ 3 := by norm_num
      linarith
    have hsq_lt : Real.cosh 1 ^ 2 < Real.exp (1 / 2) ^ 2 := by
      rw [hsq_cosh, hsq_exp, div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hsq_lt
  rw [hα, hint]
  exact ⟨rfl, rfl, hlt, hlt.ne⟩

end NonVacuityAndErrata

end Papers.arxiv_2502_20688
