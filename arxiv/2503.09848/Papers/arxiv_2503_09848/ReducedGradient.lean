module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, "A
   second-order numerical scheme for optimal control of non-linear Fokker-Planck equations and
   applications in social dynamics", arXiv:2503.09848, https://arxiv.org/abs/2503.09848.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2503_09848.ContinuumSystem

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduced-Gradient Barzilai--Borwein Algorithm and Error/Diagnostic Metrics

Formalization of the Section 3 reduced-gradient optimization scheme (`\eqref{eq:gradient}`),
Remark 2, Algorithm 1, and the Section 4 normalized error and mass/positivity
diagnostic metrics (`\eqref{eq:err}`, `f_{min}`, `E_{int}`) from Giacomo Albi and Elisa Calzola,
*A second-order numerical scheme for optimal control of non-linear Fokker--Planck equations and
applications in social dynamics* (`arXiv:2503.09848v2`), proved under standard Lean axioms.

## Main declarations

1. **Barzilai--Borwein step size (`\eqref{eq:gradient}`, Algorithm 1)**:
   `barzilaiBorweinStep`, `barzilaiBorweinStep_nonneg`, `barzilaiBorweinStep_zero_left`,
   `barzilaiBorweinStep_zero_right`, `barzilaiBorweinStep_smul_right`,
   `barzilaiBorweinStep_cauchy_schwarz_le`, `barzilaiBorweinStep_minimizes_secant`, and
   `barzilaiBorweinStep_unique_minimizer`.
2. **Reduced-gradient forward-backward iteration (Algorithm 1)**:
   `ReducedGradientState`, `reducedGradientInit`, `reducedGradientStep`,
   `IsReducedGradientStopped`, `reducedGradientRunBounded`, `reducedGradientRun`,
   `reducedGradientStep_iter_succ`, `reducedGradientRun_terminates`,
   `reducedGradient_stationary_of_fixed_control`, `IsDiscreteOptimalityPoint`,
   `reducedGradient_first_order_stationarity`, and `reducedGradientStep_fixed_of_stationary`.
3. **Normalized $L^2$/$L^\infty$ errors (`\eqref{eq:err}`) & grid diagnostics**:
   `discreteL2Norm`, `discreteLInfNorm`, `normalizedL2Error`, `normalizedLInfError`,
   `gridMinDensity`, `discreteMass`, `massConservationError`, `normalizedL2Error_nonneg`,
   `normalizedLInfError_nonneg`, `normalizedL2Error_self`, `normalizedLInfError_self`,
   `normalizedL2Error_le_sqrt_card_mul_linf`, `gridMinDensity_nonneg_of_nonneg`, and
   `massConservationError_eq_zero_of_conserved`.

## Source correspondence

- `opinion_control_arxiv_v2.tex`:
  - Section 3 intro (`\eqref{eq:gradient}`, lines 288–295) & Remark 2 (lines 306–308):
    `barzilaiBorweinStep`, `reducedGradientStep`, `reducedGradient_stationary_of_fixed_control`,
    `reducedGradient_first_order_stationarity`.
  - Algorithm 1 (`\label{alg:cap}`, lines 488–510): `ReducedGradientState`,
    `reducedGradientInit`, `reducedGradientStep`, `IsReducedGradientStopped`,
    `reducedGradientRunBounded`, `reducedGradientRun`, `reducedGradientRun_terminates`.
  - Section 4 error metrics (`\eqref{eq:err}`, line 516) & mass/positivity diagnostics (line 705):
    `discreteL2Norm`, `discreteLInfNorm`, `normalizedL2Error`, `normalizedLInfError`,
    `gridMinDensity`, `discreteMass`, `massConservationError`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09848

open scoped InnerProductSpace

/-! ### 1. Barzilai--Borwein Step Size (`\eqref{eq:gradient}`, Algorithm 1) -/

section BarzilaiBorwein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Safeguarded Barzilai--Borwein step size `λ = |⟪s, y⟫_ℝ| / ‖y‖²` (returning `0` when
`‖y‖ = 0`) for control increment `s = u^{(N-1)} - u^{(N-2)}` and reduced-gradient difference
`y = D_u L^{(N)} - D_u L^{(N-1)}`. -/
@[expose] def barzilaiBorweinStep (s y : E) : ℝ :=
  if ‖y‖ = 0 then 0 else |⟪s, y⟫_ℝ| / ‖y‖ ^ 2

/-- Definitional expansion of `barzilaiBorweinStep`. -/
theorem barzilaiBorweinStep_def (s y : E) :
    barzilaiBorweinStep s y = if ‖y‖ = 0 then 0 else |⟪s, y⟫_ℝ| / ‖y‖ ^ 2 := rfl

/-- Explicit quotient formula when `‖y‖ ≠ 0`. -/
theorem barzilaiBorweinStep_of_norm_ne_zero {s y : E} (hy : ‖y‖ ≠ 0) :
    barzilaiBorweinStep s y = |⟪s, y⟫_ℝ| / ‖y‖ ^ 2 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hy

/-- Explicit quotient formula when `y ≠ 0`. -/
theorem barzilaiBorweinStep_of_ne_zero {s y : E} (hy : y ≠ 0) :
    barzilaiBorweinStep s y = |⟪s, y⟫_ℝ| / ‖y‖ ^ 2 :=
  barzilaiBorweinStep_of_norm_ne_zero (norm_ne_zero_iff.mpr hy)

/-- Nonnegativity of the Barzilai--Borwein step size. -/
theorem barzilaiBorweinStep_nonneg (s y : E) : 0 ≤ barzilaiBorweinStep s y := by
  rw [barzilaiBorweinStep_def]
  split_ifs
  · exact le_rfl
  · positivity

@[simp]
theorem barzilaiBorweinStep_zero_left (y : E) : barzilaiBorweinStep (0 : E) y = 0 := by
  simp [barzilaiBorweinStep_def]

@[simp]
theorem barzilaiBorweinStep_zero_right (s : E) : barzilaiBorweinStep s (0 : E) = 0 := by
  simp [barzilaiBorweinStep_def]

@[simp]
theorem barzilaiBorweinStep_neg_left (s y : E) :
    barzilaiBorweinStep (-s) y = barzilaiBorweinStep s y := by
  rw [barzilaiBorweinStep_def, inner_neg_left, abs_neg, barzilaiBorweinStep_def]

@[simp]
theorem barzilaiBorweinStep_neg_right (s y : E) :
    barzilaiBorweinStep s (-y) = barzilaiBorweinStep s y := by
  rw [barzilaiBorweinStep_def, inner_neg_right, norm_neg, abs_neg, barzilaiBorweinStep_def]

/-- Scale covariance of the Barzilai--Borwein step size under nonzero rescaling of `y`:
`barzilaiBorweinStep s (c • y) = |c|⁻¹ * barzilaiBorweinStep s y` for `c ≠ 0`. -/
theorem barzilaiBorweinStep_smul_right (s y : E) {c : ℝ} (hc : c ≠ 0) :
    barzilaiBorweinStep s (c • y) = |c|⁻¹ * barzilaiBorweinStep s y := by
  by_cases hy : y = 0
  · subst hy
    simp
  · have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hcyn : ‖c • y‖ ≠ 0 := norm_ne_zero_iff.mpr (smul_ne_zero hc hy)
    rw [barzilaiBorweinStep_of_norm_ne_zero hcyn, barzilaiBorweinStep_of_norm_ne_zero hyn,
      inner_smul_right, abs_mul, norm_smul, Real.norm_eq_abs]
    have habs_c : |c| ≠ 0 := abs_ne_zero.mpr hc
    field_simp

/-- Cauchy--Schwarz upper bound `barzilaiBorweinStep s y ≤ ‖s‖ / ‖y‖` for `y ≠ 0`. -/
theorem barzilaiBorweinStep_cauchy_schwarz_le (s : E) {y : E} (hy : y ≠ 0) :
    barzilaiBorweinStep s y ≤ ‖s‖ / ‖y‖ := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [barzilaiBorweinStep_of_ne_zero hy, sq, div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ?_ hy_pos.le
  exact (div_le_iff₀ hy_pos).mpr (abs_real_inner_le_norm s y)

/-- Exact least-squares secant optimality of the Barzilai--Borwein step size: when `0 ≤ ⟪s, y⟫_ℝ`
and `y ≠ 0`, `λ* = barzilaiBorweinStep s y` minimizes `λ ↦ ‖s - λ • y‖²` over all `λ ∈ ℝ`. -/
theorem barzilaiBorweinStep_minimizes_secant {s y : E} (hsy : 0 ≤ ⟪s, y⟫_ℝ) (hy : y ≠ 0)
    (lam : ℝ) :
    ‖s - barzilaiBorweinStep s y • y‖ ^ 2 ≤ ‖s - lam • y‖ ^ 2 := by
  set lamStar : ℝ := barzilaiBorweinStep s y
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hlamStar : lamStar = ⟪s, y⟫_ℝ / ‖y‖ ^ 2 := by
    simp only [lamStar, barzilaiBorweinStep_of_ne_zero hy, abs_of_nonneg hsy]
  have hinner_eq : lamStar * ‖y‖ ^ 2 = ⟪s, y⟫_ℝ := by
    rw [hlamStar, div_mul_cancel₀ _ (pow_ne_zero 2 hyn)]
  have hexpand : ∀ t : ℝ, ‖s - t • y‖ ^ 2 = ‖s‖ ^ 2 - 2 * t * ⟪s, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2 := by
    intro t
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hexpand lamStar, hexpand lam]
  have hdiff :
      (‖s‖ ^ 2 - 2 * lam * ⟪s, y⟫_ℝ + lam ^ 2 * ‖y‖ ^ 2) -
        (‖s‖ ^ 2 - 2 * lamStar * ⟪s, y⟫_ℝ + lamStar ^ 2 * ‖y‖ ^ 2) =
      (lam - lamStar) ^ 2 * ‖y‖ ^ 2 := by
    rw [← hinner_eq]
    ring
  have hnonneg : 0 ≤ (lam - lamStar) ^ 2 * ‖y‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the least-squares secant minimizer `λ* = barzilaiBorweinStep s y` when
`0 ≤ ⟪s, y⟫_ℝ` and `y ≠ 0`. -/
theorem barzilaiBorweinStep_unique_minimizer {s y : E} (hsy : 0 ≤ ⟪s, y⟫_ℝ) (hy : y ≠ 0)
    {lam : ℝ} (hmin : ∀ mu : ℝ, ‖s - lam • y‖ ^ 2 ≤ ‖s - mu • y‖ ^ 2) :
    lam = barzilaiBorweinStep s y := by
  set lamStar : ℝ := barzilaiBorweinStep s y
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hlamStar : lamStar = ⟪s, y⟫_ℝ / ‖y‖ ^ 2 := by
    simp only [lamStar, barzilaiBorweinStep_of_ne_zero hy, abs_of_nonneg hsy]
  have hinner_eq : lamStar * ‖y‖ ^ 2 = ⟪s, y⟫_ℝ := by
    rw [hlamStar, div_mul_cancel₀ _ (pow_ne_zero 2 hyn)]
  have hexpand : ∀ t : ℝ, ‖s - t • y‖ ^ 2 = ‖s‖ ^ 2 - 2 * t * ⟪s, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2 := by
    intro t
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hle : ‖s - lam • y‖ ^ 2 ≤ ‖s - lamStar • y‖ ^ 2 := hmin lamStar
  rw [hexpand lam, hexpand lamStar] at hle
  have hsq_le : (lam - lamStar) ^ 2 * ‖y‖ ^ 2 ≤ 0 := by
    have hdiff :
        (‖s‖ ^ 2 - 2 * lam * ⟪s, y⟫_ℝ + lam ^ 2 * ‖y‖ ^ 2) -
          (‖s‖ ^ 2 - 2 * lamStar * ⟪s, y⟫_ℝ + lamStar ^ 2 * ‖y‖ ^ 2) =
        (lam - lamStar) ^ 2 * ‖y‖ ^ 2 := by
      rw [← hinner_eq]
      ring
    linarith
  have hsq_zero : (lam - lamStar) ^ 2 = 0 := by
    nlinarith [sq_pos_of_ne_zero hyn, sq_nonneg (lam - lamStar)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

end BarzilaiBorwein

/-! ### 2. Reduced-Gradient Forward-Backward Iteration (Algorithm 1) -/

section ReducedGradientAlgorithm

/-- Relative cost stopping tolerance `10⁻⁵` in Algorithm 1 (`\label{alg:cap}`, line 498). -/
@[expose] def reducedGradientTol : ℝ := (1 : ℝ) / 100000

/-- Numerical equivalence `reducedGradientTol = 1e-5`. -/
theorem reducedGradientTol_eq : reducedGradientTol = 1e-5 := by
  norm_num [reducedGradientTol]

/-- Maximum iteration cap `500` in Algorithm 1 (`\label{alg:cap}`, line 498). -/
@[expose] def reducedGradientMaxIter : ℕ := 500

/-- Iteration state of Algorithm 1 (`\label{alg:cap}`, lines 492–508), storing current and
previous density, adjoint, and control iterates `(fCurr, fPrev, psiCurr, psiPrev, uCurr, uPrev)`,
the current step size `λ`, the objective cost difference `err_cost`, and the iteration counter
`N`. -/
@[ext]
structure ReducedGradientState (F Ψ U : Type*) where
  /-- Current forward density iterate `f^{(N-1)}`. -/
  fCurr : F
  /-- Previous forward density iterate `f^{(N-2)}`. -/
  fPrev : F
  /-- Current backward adjoint iterate `ψ^{(N-1)}`. -/
  psiCurr : Ψ
  /-- Previous backward adjoint iterate `ψ^{(N-2)}`. -/
  psiPrev : Ψ
  /-- Current control iterate `u^{(N-1)}`. -/
  uCurr : U
  /-- Previous control iterate `u^{(N-2)}`. -/
  uPrev : U
  /-- Current gradient-descent step size `λ^{(N-1)}`. -/
  stepSize : ℝ
  /-- Absolute cost variation `|J(u^{(N-1)}; f₀) - J(u^{(N-2)}; f₀)|`. -/
  errCost : ℝ
  /-- Current outer iteration index `N` (initialized to `1`). -/
  iter : ℕ

/-- Initial state of Algorithm 1 (`\label{alg:cap}`, lines 492–497):
`f^{(0)} = f₀`, `ψ^{(0)} = 0`, `u^{(0)} = 0`, `λ^{(0)} = λ̄`, `err_cost = 1`, and `N = 1`. -/
@[expose] def reducedGradientInit {F Ψ U : Type*} [Zero Ψ] [Zero U] (f₀ : F) (lambdaInit : ℝ) :
    ReducedGradientState F Ψ U where
  fCurr := f₀
  fPrev := f₀
  psiCurr := 0
  psiPrev := 0
  uCurr := 0
  uPrev := 0
  stepSize := lambdaInit
  errCost := 1
  iter := 1

/-- Definitional expansion of `reducedGradientInit`. -/
theorem reducedGradientInit_def {F Ψ U : Type*} [Zero Ψ] [Zero U] (f₀ : F) (lambdaInit : ℝ) :
    reducedGradientInit (Ψ := Ψ) (U := U) f₀ lambdaInit =
      { fCurr := f₀, fPrev := f₀, psiCurr := 0, psiPrev := 0,
        uCurr := 0, uPrev := 0, stepSize := lambdaInit, errCost := 1, iter := 1 } := rfl

/-- Single outer iteration of Algorithm 1 (`\label{alg:cap}`, lines 499–507):
1. Solve backward semi-Lagrangian problem `ψ^{(N)} = SL_scheme(f^{(N-1)}, ψ^{(N-1)}, u^{(N-1)})`.
2. Solve forward Chang--Cooper problem `f^{(N)} = ChangCooper_scheme(ψ^{(N)}, u^{(N-1)})`.
3. For `N > 1`, update `λ^{(N)}` via the Barzilai--Borwein step size using
   `s = u^{(N-1)} - u^{(N-2)}` and
   `DL = D_u L(f^{(N)}, u^{(N-1)}, ψ^{(N)}) - D_u L(f^{(N-1)}, u^{(N-2)}, ψ^{(N-1)})`.
4. Update `u^{(N)} = u^{(N-1)} - λ^{(N)} D_u L(f^{(N)}, u^{(N-1)}, ψ^{(N)})`,
   `err_cost = |J(u^{(N)}; f₀) - J(u^{(N-1)}; f₀)|`, and `N ↦ N + 1`. -/
@[expose] def reducedGradientStep {F Ψ U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (st : ReducedGradientState F Ψ U) : ReducedGradientState F Ψ U :=
  let psiNext := slSolve st.fCurr st.psiCurr st.uCurr
  let fNext := ccSolve psiNext st.uCurr
  let gradCurr := gradL fNext st.uCurr psiNext
  let gradPrev := gradL st.fCurr st.uPrev st.psiCurr
  let lambdaNext :=
    if 1 < st.iter then barzilaiBorweinStep (st.uCurr - st.uPrev) (gradCurr - gradPrev)
    else st.stepSize
  let uNext := st.uCurr - lambdaNext • gradCurr
  let errNext := |costJ uNext - costJ st.uCurr|
  { fCurr := fNext
    fPrev := st.fCurr
    psiCurr := psiNext
    psiPrev := st.psiCurr
    uCurr := uNext
    uPrev := st.uCurr
    stepSize := lambdaNext
    errCost := errNext
    iter := st.iter + 1 }

/-- Definitional expansion of `reducedGradientStep`. -/
theorem reducedGradientStep_def {F Ψ U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (st : ReducedGradientState F Ψ U) :
    reducedGradientStep slSolve ccSolve gradL costJ st =
      let psiNext := slSolve st.fCurr st.psiCurr st.uCurr
      let fNext := ccSolve psiNext st.uCurr
      let gradCurr := gradL fNext st.uCurr psiNext
      let gradPrev := gradL st.fCurr st.uPrev st.psiCurr
      let lambdaNext :=
        if 1 < st.iter then barzilaiBorweinStep (st.uCurr - st.uPrev) (gradCurr - gradPrev)
        else st.stepSize
      let uNext := st.uCurr - lambdaNext • gradCurr
      let errNext := |costJ uNext - costJ st.uCurr|
      { fCurr := fNext, fPrev := st.fCurr, psiCurr := psiNext, psiPrev := st.psiCurr,
        uCurr := uNext, uPrev := st.uCurr, stepSize := lambdaNext, errCost := errNext,
        iter := st.iter + 1 } := rfl

@[simp]
theorem reducedGradientStep_iter_succ {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (st : ReducedGradientState F Ψ U) :
    (reducedGradientStep slSolve ccSolve gradL costJ st).iter = st.iter + 1 := rfl

@[simp]
theorem reducedGradientStep_psiCurr {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (st : ReducedGradientState F Ψ U) :
    (reducedGradientStep slSolve ccSolve gradL costJ st).psiCurr =
      slSolve st.fCurr st.psiCurr st.uCurr := rfl

@[simp]
theorem reducedGradientStep_fCurr {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (st : ReducedGradientState F Ψ U) :
    (reducedGradientStep slSolve ccSolve gradL costJ st).fCurr =
      ccSolve (slSolve st.fCurr st.psiCurr st.uCurr) st.uCurr := rfl

@[simp]
theorem reducedGradientStep_stepSize {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (st : ReducedGradientState F Ψ U) :
    (reducedGradientStep slSolve ccSolve gradL costJ st).stepSize =
      if 1 < st.iter then
        barzilaiBorweinStep (st.uCurr - st.uPrev)
          (gradL (ccSolve (slSolve st.fCurr st.psiCurr st.uCurr) st.uCurr) st.uCurr
            (slSolve st.fCurr st.psiCurr st.uCurr) -
            gradL st.fCurr st.uPrev st.psiCurr)
      else st.stepSize := rfl

@[simp]
theorem reducedGradientStep_uCurr {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (st : ReducedGradientState F Ψ U) :
    (reducedGradientStep slSolve ccSolve gradL costJ st).uCurr =
      st.uCurr -
        (reducedGradientStep slSolve ccSolve gradL costJ st).stepSize •
          gradL (ccSolve (slSolve st.fCurr st.psiCurr st.uCurr) st.uCurr) st.uCurr
            (slSolve st.fCurr st.psiCurr st.uCurr) := rfl

@[simp]
theorem reducedGradientStep_errCost {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (st : ReducedGradientState F Ψ U) :
    (reducedGradientStep slSolve ccSolve gradL costJ st).errCost =
      |costJ (reducedGradientStep slSolve ccSolve gradL costJ st).uCurr - costJ st.uCurr| := rfl

/-- On the first iteration (`N = 1`), Algorithm 1 retains the initial step size `λ̄`. -/
theorem reducedGradientStep_stepSize_of_iter_eq_one {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) {st : ReducedGradientState F Ψ U} (hiter : st.iter = 1) :
    (reducedGradientStep slSolve ccSolve gradL costJ st).stepSize = st.stepSize := by
  simp [hiter]

/-- Stopping predicate of Algorithm 1 (`\label{alg:cap}`, line 498): the `while` loop guard
`err_cost > 10⁻⁵ ∧ N < 500` fails, i.e., `err_cost ≤ 10⁻⁵ ∨ 500 ≤ N`. -/
def IsReducedGradientStopped {F Ψ U : Type*} (st : ReducedGradientState F Ψ U) : Prop :=
  st.errCost ≤ reducedGradientTol ∨ reducedGradientMaxIter ≤ st.iter

/-- Definitional equivalence for `IsReducedGradientStopped`. -/
theorem isReducedGradientStopped_iff {F Ψ U : Type*} (st : ReducedGradientState F Ψ U) :
    IsReducedGradientStopped st ↔
      st.errCost ≤ reducedGradientTol ∨ reducedGradientMaxIter ≤ st.iter := Iff.rfl

/-- Fuel-bounded execution of the `while` loop in Algorithm 1 (`\label{alg:cap}`, lines 498–508)
for up to `k` iterations. -/
@[expose] def reducedGradientRunBounded {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) : ℕ → ReducedGradientState F Ψ U → ReducedGradientState F Ψ U
  | 0, st => st
  | k + 1, st =>
    if reducedGradientTol < st.errCost ∧ st.iter < reducedGradientMaxIter then
      reducedGradientRunBounded slSolve ccSolve gradL costJ k
        (reducedGradientStep slSolve ccSolve gradL costJ st)
    else
      st

/-- Complete execution of Algorithm 1 (`\label{alg:cap}`, lines 498–508) with iteration budget
`reducedGradientMaxIter - st.iter` (at most `500` steps). -/
@[expose] def reducedGradientRun {F Ψ U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (st : ReducedGradientState F Ψ U) : ReducedGradientState F Ψ U :=
  reducedGradientRunBounded slSolve ccSolve gradL costJ (reducedGradientMaxIter - st.iter) st

/-- Definitional expansion of `reducedGradientRun`. -/
theorem reducedGradientRun_def {F Ψ U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (st : ReducedGradientState F Ψ U) :
    reducedGradientRun slSolve ccSolve gradL costJ st =
      reducedGradientRunBounded slSolve ccSolve gradL costJ
        (reducedGradientMaxIter - st.iter) st := rfl

/-- Once `IsReducedGradientStopped st` holds, `reducedGradientRunBounded` leaves `st` unchanged. -/
theorem reducedGradientRunBounded_eq_of_isStopped {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (k : ℕ) {st : ReducedGradientState F Ψ U}
    (hstop : IsReducedGradientStopped st) :
    reducedGradientRunBounded slSolve ccSolve gradL costJ k st = st := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [reducedGradientRunBounded]
    have hnot : ¬ (reducedGradientTol < st.errCost ∧ st.iter < reducedGradientMaxIter) := by
      rcases hstop with herr | hiter
      · exact fun h ↦ not_lt.mpr herr h.1
      · exact fun h ↦ not_lt.mpr hiter h.2
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- `reducedGradientRunBounded` reaches `IsReducedGradientStopped` whenever the fuel `k` is at
least `reducedGradientMaxIter - st.iter`. -/
theorem reducedGradientRunBounded_isStopped {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (k : ℕ) :
    ∀ {st : ReducedGradientState F Ψ U}, reducedGradientMaxIter - st.iter ≤ k →
      IsReducedGradientStopped (reducedGradientRunBounded slSolve ccSolve gradL costJ k st) := by
  induction k with
  | zero =>
    intro st hk
    simp only [reducedGradientRunBounded]
    exact Or.inr (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hk))
  | succ k ih =>
    intro st hk
    simp only [reducedGradientRunBounded]
    split_ifs with hguard
    · refine ih ?_
      rw [reducedGradientStep_iter_succ]
      omega
    · rw [not_and_or, not_lt, not_lt] at hguard
      exact hguard

/-- The iteration counter of `reducedGradientRunBounded` never exceeds `reducedGradientMaxIter`
when initialized with `st.iter ≤ reducedGradientMaxIter`. -/
theorem reducedGradientRunBounded_iter_le {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (k : ℕ) :
    ∀ {st : ReducedGradientState F Ψ U}, st.iter ≤ reducedGradientMaxIter →
      (reducedGradientRunBounded slSolve ccSolve gradL costJ k st).iter ≤
        reducedGradientMaxIter := by
  induction k with
  | zero =>
    intro st hle
    exact hle
  | succ k ih =>
    intro st hle
    simp only [reducedGradientRunBounded]
    split_ifs with hguard
    · refine ih ?_
      rw [reducedGradientStep_iter_succ]
      omega
    · exact hle

/-- **Termination of Algorithm 1**: from any initial state `st`,
`reducedGradientRun` terminates in a state satisfying `IsReducedGradientStopped`, and when
`st.iter ≤ 500`, the terminal iteration count satisfies `iter ≤ 500`. -/
theorem reducedGradientRun_terminates {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) (st : ReducedGradientState F Ψ U) :
    IsReducedGradientStopped (reducedGradientRun slSolve ccSolve gradL costJ st) ∧
      (st.iter ≤ reducedGradientMaxIter →
        (reducedGradientRun slSolve ccSolve gradL costJ st).iter ≤ reducedGradientMaxIter) :=
  ⟨reducedGradientRunBounded_isStopped slSolve ccSolve gradL costJ _ le_rfl,
    fun hle ↦ reducedGradientRunBounded_iter_le slSolve ccSolve gradL costJ _ hle⟩

/-- **Stationarity at a fixed control iterate**: if one gradient-descent step leaves the control
unchanged (`u^{(N)} = u^{(N-1)}`) with strictly positive step size `λ^{(N)} > 0`, then the
reduced gradient `D_u L(f^{(N)}, u^{(N-1)}, ψ^{(N)})` vanishes. -/
theorem reducedGradient_stationary_of_fixed_control {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) {st : ReducedGradientState F Ψ U}
    (hfix : (reducedGradientStep slSolve ccSolve gradL costJ st).uCurr = st.uCurr)
    (hlam : 0 < (reducedGradientStep slSolve ccSolve gradL costJ st).stepSize) :
    gradL (ccSolve (slSolve st.fCurr st.psiCurr st.uCurr) st.uCurr) st.uCurr
      (slSolve st.fCurr st.psiCurr st.uCurr) = 0 := by
  rw [reducedGradientStep_uCurr] at hfix
  have hsmul :
      (reducedGradientStep slSolve ccSolve gradL costJ st).stepSize •
        gradL (ccSolve (slSolve st.fCurr st.psiCurr st.uCurr) st.uCurr) st.uCurr
          (slSolve st.fCurr st.psiCurr st.uCurr) = 0 :=
    sub_eq_self.mp hfix
  exact (smul_eq_zero.mp hsmul).resolve_left hlam.ne'

/-- First-order discrete optimality condition corresponding to `\eqref{eq:frechetder}`:
`(f, u, ψ)` simultaneously solves the backward adjoint equation (`D_f L = 0`), the control
optimality equation (`D_u L = 0`), and the forward Fokker--Planck equation (`D_ψ L = 0`). -/
def IsDiscreteOptimalityPoint {F Ψ U : Type*} [Zero U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (f : F) (u : U) (psi : Ψ) : Prop :=
  slSolve f psi u = psi ∧ gradL f u psi = 0 ∧ ccSolve psi u = f

/-- Definitional expansion of `IsDiscreteOptimalityPoint`. -/
theorem isDiscreteOptimalityPoint_iff {F Ψ U : Type*} [Zero U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (f : F) (u : U) (psi : Ψ) :
    IsDiscreteOptimalityPoint slSolve ccSolve gradL f u psi ↔
      slSolve f psi u = psi ∧ gradL f u psi = 0 ∧ ccSolve psi u = f := Iff.rfl

/-- **First-order stationarity of coupled forward-backward fixed points (Remark 2)**:
whenever `(f, ψ)` solves the coupled backward-forward system (`SL_scheme(f, ψ, u) = ψ` and
`ChangCooper_scheme(ψ, u) = f`) and the reduced gradient `D_u L(f, u, ψ)` vanishes, `(f, u, ψ)` is
a stationary point of the discrete optimality system (`\eqref{eq:frechetder}`). -/
theorem reducedGradient_first_order_stationarity {F Ψ U : Type*} [Zero U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    {f : F} {u : U} {psi : Ψ}
    (hsl : slSolve f psi u = psi) (hcc : ccSolve psi u = f) (hgrad : gradL f u psi = 0) :
    IsDiscreteOptimalityPoint slSolve ccSolve gradL f u psi :=
  ⟨hsl, hgrad, hcc⟩

/-- Link between vanishing reduced gradient `D_u L = 0` and the continuum optimality condition
`IsOptimalityCondition γ u gradPsi v t` (`\eqref{eq:optimcond}`). -/
theorem isOptimalityCondition_of_gradL_eq_zero {d : ℕ} {F Ψ : Type*} {γ : ℝ}
    {f : F} {psi : Ψ} {u gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hgrad :
      (fun (_ : F) (u' : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)) (_ : Ψ)
        (v : Fin d → ℝ) (t : ℝ) ↦ γ • u' v t + gradPsi v t) f u psi = 0)
    (v : Fin d → ℝ) (t : ℝ) :
    IsOptimalityCondition γ u gradPsi v t :=
  (isOptimalityCondition_iff γ u gradPsi v t).mpr (congrFun (congrFun hgrad v) t)

/-- At a discrete stationary point `(st.fCurr, st.uCurr, st.psiCurr)`, one step of
`reducedGradientStep` preserves `(fCurr, psiCurr, uCurr)`, sets `errCost = 0`, and satisfies
`IsReducedGradientStopped`. -/
theorem reducedGradientStep_fixed_of_stationary {F Ψ U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    (slSolve : F → Ψ → U → Ψ) (ccSolve : Ψ → U → F) (gradL : F → U → Ψ → U)
    (costJ : U → ℝ) {st : ReducedGradientState F Ψ U}
    (hstat : IsDiscreteOptimalityPoint slSolve ccSolve gradL st.fCurr st.uCurr st.psiCurr) :
    (reducedGradientStep slSolve ccSolve gradL costJ st).fCurr = st.fCurr ∧
      (reducedGradientStep slSolve ccSolve gradL costJ st).psiCurr = st.psiCurr ∧
      (reducedGradientStep slSolve ccSolve gradL costJ st).uCurr = st.uCurr ∧
      (reducedGradientStep slSolve ccSolve gradL costJ st).errCost = 0 ∧
      IsReducedGradientStopped (reducedGradientStep slSolve ccSolve gradL costJ st) := by
  rcases hstat with ⟨hsl, hgrad, hcc⟩
  have hpsi : (reducedGradientStep slSolve ccSolve gradL costJ st).psiCurr = st.psiCurr := by
    simp [hsl]
  have hf : (reducedGradientStep slSolve ccSolve gradL costJ st).fCurr = st.fCurr := by
    simp [hsl, hcc]
  have hu : (reducedGradientStep slSolve ccSolve gradL costJ st).uCurr = st.uCurr := by
    simp [hsl, hcc, hgrad]
  have herr : (reducedGradientStep slSolve ccSolve gradL costJ st).errCost = 0 := by
    rw [reducedGradientStep_errCost, hu, sub_self, abs_zero]
  refine ⟨hf, hpsi, hu, herr, Or.inl ?_⟩
  rw [herr]
  norm_num [reducedGradientTol]

end ReducedGradientAlgorithm

/-! ### 3. Normalized $L^2$/$L^\infty$ Errors (`\eqref{eq:err}`) & Grid Diagnostics -/

section ErrorAndDiagnosticMetrics

/-- Discrete Euclidean $L^2$ grid norm `‖h‖₂ = √(∑_i h_i²)` on a finite index set `ι`. -/
@[expose] def discreteL2Norm {ι : Type*} [Fintype ι] (h : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (h i) ^ 2)

/-- Definitional expansion of `discreteL2Norm`. -/
theorem discreteL2Norm_def {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    discreteL2Norm h = Real.sqrt (∑ i : ι, (h i) ^ 2) := rfl

/-- Nonnegativity of `discreteL2Norm`. -/
theorem discreteL2Norm_nonneg {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    0 ≤ discreteL2Norm h :=
  Real.sqrt_nonneg _

@[simp]
theorem discreteL2Norm_zero {ι : Type*} [Fintype ι] :
    discreteL2Norm (0 : ι → ℝ) = 0 := by
  simp [discreteL2Norm_def]

theorem discreteL2Norm_sub_self {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    discreteL2Norm (h - h) = 0 := by
  simp

/-- `discreteL2Norm h = 0` if and only if `h = 0`. -/
theorem discreteL2Norm_eq_zero_iff {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    discreteL2Norm h = 0 ↔ h = 0 := by
  rw [discreteL2Norm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro hz
    ext i
    exact sq_eq_zero_iff.mp (hz i (Finset.mem_univ i))
  · rintro rfl i _
    simp

/-- Discrete supremum $L^\infty$ grid norm `‖h‖_∞ = max_i |h_i|` on a finite index set `ι`
(returning `0` when `ι` is empty). -/
@[expose] def discreteLInfNorm {ι : Type*} [Fintype ι] (h : ι → ℝ) : ℝ :=
  if hne : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' hne (fun i ↦ |h i|) else 0

/-- Definitional expansion of `discreteLInfNorm`. -/
theorem discreteLInfNorm_def {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    discreteLInfNorm h =
      if hne : (Finset.univ : Finset ι).Nonempty then
        Finset.univ.sup' hne (fun i ↦ |h i|)
      else 0 := rfl

/-- Explicit `Finset.sup'` form of `discreteLInfNorm` when `ι` is nonempty. -/
theorem discreteLInfNorm_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → ℝ) :
    discreteLInfNorm h = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |h i|) := by
  rw [discreteLInfNorm_def]
  split_ifs with hne
  · rfl
  · exact absurd Finset.univ_nonempty hne

/-- Pointwise bound `|h i| ≤ discreteLInfNorm h` for every grid index `i`. -/
theorem abs_apply_le_discreteLInfNorm {ι : Type*} [Fintype ι] (h : ι → ℝ) (i : ι) :
    |h i| ≤ discreteLInfNorm h := by
  have hne : Nonempty ι := ⟨i⟩
  rw [discreteLInfNorm_eq_sup']
  exact Finset.le_sup' (fun j ↦ |h j|) (Finset.mem_univ i)

/-- Nonnegativity of `discreteLInfNorm`. -/
theorem discreteLInfNorm_nonneg {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    0 ≤ discreteLInfNorm h := by
  rw [discreteLInfNorm_def]
  split_ifs with hne
  · rcases hne with ⟨i, hi⟩
    exact le_trans (abs_nonneg (h i)) (Finset.le_sup' (fun j ↦ |h j|) hi)
  · exact le_rfl

@[simp]
theorem discreteLInfNorm_zero {ι : Type*} [Fintype ι] :
    discreteLInfNorm (0 : ι → ℝ) = 0 := by
  refine le_antisymm ?_ (discreteLInfNorm_nonneg _)
  rw [discreteLInfNorm_def]
  split_ifs with hne
  · exact Finset.sup'_le _ _ fun _ _ ↦ by simp
  · exact le_rfl

theorem discreteLInfNorm_sub_self {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    discreteLInfNorm (h - h) = 0 := by
  simp

/-- `discreteLInfNorm h = 0` if and only if `h = 0`. -/
theorem discreteLInfNorm_eq_zero_iff {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    discreteLInfNorm h = 0 ↔ h = 0 := by
  constructor
  · intro hz
    ext i
    have hle : |h i| ≤ 0 := hz ▸ abs_apply_le_discreteLInfNorm h i
    exact abs_nonpos_iff.mp hle
  · rintro rfl
    exact discreteLInfNorm_zero

/-- Ordering between discrete $L^\infty$ and $L^2$ grid norms: `‖h‖_∞ ≤ ‖h‖₂`. -/
theorem discreteLInfNorm_le_discreteL2Norm {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    discreteLInfNorm h ≤ discreteL2Norm h := by
  rw [discreteLInfNorm_def]
  split_ifs with hne
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [discreteL2Norm_def, ← Real.sqrt_sq (abs_nonneg (h i)), sq_abs]
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (h j)) (Finset.mem_univ i)
  · exact discreteL2Norm_nonneg h

/-- Norm equivalence upper bound `‖w‖₂ ≤ √|ι| * ‖w‖_∞` on finite grids. -/
theorem discreteL2Norm_le_sqrt_card_mul_discreteLInfNorm {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    discreteL2Norm w ≤ Real.sqrt (Fintype.card ι) * discreteLInfNorm w := by
  rw [discreteL2Norm_def, ← Real.sqrt_sq (discreteLInfNorm_nonneg w),
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), (w i) ^ 2 ≤ discreteLInfNorm w ^ 2 := by
    intro i _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_discreteLInfNorm w i) 2
  calc
    ∑ i : ι, (w i) ^ 2 ≤ ∑ _ : ι, discreteLInfNorm w ^ 2 := Finset.sum_le_sum hterm
    _ = (Fintype.card ι : ℝ) * discreteLInfNorm w ^ 2 := by simp

/-- Normalized $L^2$ error `E₂(h, ĥ) = ‖h - ĥ‖₂ / ‖ĥ‖₂` (`\eqref{eq:err}`, line 516). -/
@[expose] def normalizedL2Error {ι : Type*} [Fintype ι] (h hRef : ι → ℝ) : ℝ :=
  discreteL2Norm (h - hRef) / discreteL2Norm hRef

/-- Definitional expansion of `normalizedL2Error`. -/
theorem normalizedL2Error_def {ι : Type*} [Fintype ι] (h hRef : ι → ℝ) :
    normalizedL2Error h hRef = discreteL2Norm (h - hRef) / discreteL2Norm hRef := rfl

/-- Normalized $L^\infty$ error `E_∞(h, ĥ) = ‖h - ĥ‖_∞ / ‖ĥ‖_∞` (`\eqref{eq:err}`, line 516). -/
@[expose] def normalizedLInfError {ι : Type*} [Fintype ι] (h hRef : ι → ℝ) : ℝ :=
  discreteLInfNorm (h - hRef) / discreteLInfNorm hRef

/-- Definitional expansion of `normalizedLInfError`. -/
theorem normalizedLInfError_def {ι : Type*} [Fintype ι] (h hRef : ι → ℝ) :
    normalizedLInfError h hRef = discreteLInfNorm (h - hRef) / discreteLInfNorm hRef := rfl

/-- Nonnegativity of `normalizedL2Error`. -/
theorem normalizedL2Error_nonneg {ι : Type*} [Fintype ι] (h hRef : ι → ℝ) :
    0 ≤ normalizedL2Error h hRef :=
  div_nonneg (discreteL2Norm_nonneg _) (discreteL2Norm_nonneg _)

/-- Nonnegativity of `normalizedLInfError`. -/
theorem normalizedLInfError_nonneg {ι : Type*} [Fintype ι] (h hRef : ι → ℝ) :
    0 ≤ normalizedLInfError h hRef :=
  div_nonneg (discreteLInfNorm_nonneg _) (discreteLInfNorm_nonneg _)

@[simp]
theorem normalizedL2Error_self {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    normalizedL2Error h h = 0 := by
  simp [normalizedL2Error_def]

@[simp]
theorem normalizedLInfError_self {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    normalizedLInfError h h = 0 := by
  simp [normalizedLInfError_def]

/-- Finite-grid equivalence bound `E₂(h, ĥ) ≤ √|ι| * E_∞(h, ĥ)` between the normalized $L^2$
and $L^\infty$ errors (`\eqref{eq:err}`). -/
theorem normalizedL2Error_le_sqrt_card_mul_linf {ι : Type*} [Fintype ι] (h hRef : ι → ℝ) :
    normalizedL2Error h hRef ≤ Real.sqrt (Fintype.card ι) * normalizedLInfError h hRef := by
  by_cases href : hRef = 0
  · subst href
    simp [normalizedL2Error_def, normalizedLInfError_def]
  · have hlinf_pos : 0 < discreteLInfNorm hRef :=
      lt_of_le_of_ne (discreteLInfNorm_nonneg hRef)
        (Ne.symm ((discreteLInfNorm_eq_zero_iff hRef).not.mpr href))
    have hlinf_le_l2 : discreteLInfNorm hRef ≤ discreteL2Norm hRef :=
      discreteLInfNorm_le_discreteL2Norm hRef
    have hnum : discreteL2Norm (h - hRef) ≤
        Real.sqrt (Fintype.card ι) * discreteLInfNorm (h - hRef) :=
      discreteL2Norm_le_sqrt_card_mul_discreteLInfNorm (h - hRef)
    have hnum_nonneg : 0 ≤ Real.sqrt (Fintype.card ι) * discreteLInfNorm (h - hRef) :=
      mul_nonneg (Real.sqrt_nonneg _) (discreteLInfNorm_nonneg (h - hRef))
    calc
      normalizedL2Error h hRef
          = discreteL2Norm (h - hRef) / discreteL2Norm hRef := rfl
      _ ≤ (Real.sqrt (Fintype.card ι) * discreteLInfNorm (h - hRef)) / discreteL2Norm hRef :=
        div_le_div_of_nonneg_right hnum (discreteL2Norm_nonneg hRef)
      _ ≤ (Real.sqrt (Fintype.card ι) * discreteLInfNorm (h - hRef)) / discreteLInfNorm hRef :=
        div_le_div_of_nonneg_left hnum_nonneg hlinf_pos hlinf_le_l2
      _ = Real.sqrt (Fintype.card ι) * normalizedLInfError h hRef := by
        rw [normalizedLInfError_def, mul_div_assoc]

/-- Minimum discrete density diagnostic `f_{min} = min_{n, i} f^n_i` (line 705). -/
@[expose] def gridMinDensity {τ ι : Type*} [Fintype τ] [Fintype ι] [Nonempty τ] [Nonempty ι]
    (f : τ → ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : τ × ι ↦ f p.1 p.2)

/-- Definitional expansion of `gridMinDensity`. -/
theorem gridMinDensity_def {τ ι : Type*} [Fintype τ] [Fintype ι] [Nonempty τ] [Nonempty ι]
    (f : τ → ι → ℝ) :
    gridMinDensity f = Finset.univ.inf' Finset.univ_nonempty (fun p : τ × ι ↦ f p.1 p.2) := rfl

/-- Every space-time entry `f n i` is bounded below by `gridMinDensity f`. -/
theorem gridMinDensity_le {τ ι : Type*} [Fintype τ] [Fintype ι] [Nonempty τ] [Nonempty ι]
    (f : τ → ι → ℝ) (n : τ) (i : ι) :
    gridMinDensity f ≤ f n i :=
  Finset.inf'_le (fun p : τ × ι ↦ f p.1 p.2) (Finset.mem_univ (n, i))

/-- Lower-bound characterization `c ≤ gridMinDensity f ↔ ∀ n i, c ≤ f n i`. -/
theorem le_gridMinDensity_iff {τ ι : Type*} [Fintype τ] [Fintype ι] [Nonempty τ] [Nonempty ι]
    (f : τ → ι → ℝ) (c : ℝ) :
    c ≤ gridMinDensity f ↔ ∀ n i, c ≤ f n i := by
  rw [gridMinDensity_def, Finset.le_inf'_iff]
  exact ⟨fun h n i ↦ h (n, i) (Finset.mem_univ (n, i)), fun h p _ ↦ h p.1 p.2⟩

/-- Nonnegativity of `gridMinDensity` when every space-time density value is nonnegative. -/
theorem gridMinDensity_nonneg_of_nonneg {τ ι : Type*} [Fintype τ] [Fintype ι]
    [Nonempty τ] [Nonempty ι] {f : τ → ι → ℝ} (hf : ∀ n i, 0 ≤ f n i) :
    0 ≤ gridMinDensity f :=
  (le_gridMinDensity_iff f 0).mpr hf

/-- Discrete total mass `Δv ∑_i g_i` on a grid with cell measure `dv`. -/
@[expose] def discreteMass {ι : Type*} [Fintype ι] (dv : ℝ) (g : ι → ℝ) : ℝ :=
  dv * ∑ i : ι, g i

/-- Definitional expansion of `discreteMass`. -/
theorem discreteMass_def {ι : Type*} [Fintype ι] (dv : ℝ) (g : ι → ℝ) :
    discreteMass dv g = dv * ∑ i : ι, g i := rfl

/-- Maximum discrete mass conservation error `E_{int} = max_n |Δv ∑_i f^n_i - 1|` (line 705). -/
@[expose] def massConservationError {τ ι : Type*} [Fintype τ] [Fintype ι] (dv : ℝ)
    (f : τ → ι → ℝ) : ℝ :=
  if hne : (Finset.univ : Finset τ).Nonempty then
    Finset.univ.sup' hne (fun n : τ ↦ |discreteMass dv (f n) - 1|)
  else 0

/-- Definitional expansion of `massConservationError`. -/
theorem massConservationError_def {τ ι : Type*} [Fintype τ] [Fintype ι] (dv : ℝ)
    (f : τ → ι → ℝ) :
    massConservationError dv f =
      if hne : (Finset.univ : Finset τ).Nonempty then
        Finset.univ.sup' hne (fun n : τ ↦ |discreteMass dv (f n) - 1|)
      else 0 := rfl

/-- Nonnegativity of `massConservationError`. -/
theorem massConservationError_nonneg {τ ι : Type*} [Fintype τ] [Fintype ι] (dv : ℝ)
    (f : τ → ι → ℝ) :
    0 ≤ massConservationError dv f := by
  rw [massConservationError_def]
  split_ifs with hne
  · rcases hne with ⟨n, hn⟩
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun m : τ ↦ |discreteMass dv (f m) - 1|) hn)
  · exact le_rfl

/-- At each time step `n`, `|Δv ∑_i f^n_i - 1| ≤ E_{int}`. -/
theorem abs_discreteMass_sub_one_le_massConservationError {τ ι : Type*} [Fintype τ] [Fintype ι]
    (dv : ℝ) (f : τ → ι → ℝ) (n : τ) :
    |discreteMass dv (f n) - 1| ≤ massConservationError dv f := by
  rw [massConservationError_def]
  split_ifs with hne
  · exact Finset.le_sup' (fun m : τ ↦ |discreteMass dv (f m) - 1|) (Finset.mem_univ n)
  · exact absurd ⟨n, Finset.mem_univ n⟩ hne

/-- Vanishing of the mass conservation diagnostic `E_{int} = 0` whenever discrete mass
`Δv ∑_i f^n_i = 1` is preserved at every time step `n`. -/
theorem massConservationError_eq_zero_of_conserved {τ ι : Type*} [Fintype τ] [Fintype ι]
    {dv : ℝ} {f : τ → ι → ℝ} (hcons : ∀ n : τ, discreteMass dv (f n) = 1) :
    massConservationError dv f = 0 := by
  refine le_antisymm ?_ (massConservationError_nonneg dv f)
  rw [massConservationError_def]
  split_ifs with hne
  · refine Finset.sup'_le _ _ fun n _ ↦ ?_
    simp [hcons n]
  · exact le_rfl

/-- Characterization `E_{int} = 0 ↔ ∀ n, Δv ∑_i f^n_i = 1`. -/
theorem massConservationError_eq_zero_iff {τ ι : Type*} [Fintype τ] [Fintype ι]
    (dv : ℝ) (f : τ → ι → ℝ) :
    massConservationError dv f = 0 ↔ ∀ n : τ, discreteMass dv (f n) = 1 := by
  constructor
  · intro hz n
    have hle : |discreteMass dv (f n) - 1| ≤ 0 :=
      hz ▸ abs_discreteMass_sub_one_le_massConservationError dv f n
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · exact massConservationError_eq_zero_of_conserved

end ErrorAndDiagnosticMetrics

end Papers.arxiv_2503_09848

end
