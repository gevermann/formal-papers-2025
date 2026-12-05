module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irene Gómez-Bueno, Manuel Jesús Castro
   Díaz, Carlos Parés, "High-order well-balanced methods for systems of balance laws: a
   control-based approach", arXiv:2505.02047, https://arxiv.org/abs/2505.02047, DOI:
   https://doi.org/10.1016/j.amc.2020.125820. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2505_02047.BurgersProblems
public import Papers.arxiv_2505_02047.ShallowWater
public import Papers.arxiv_2505_02047.EulerGravity

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Compiled-Source Discrepancies and Formal Counterexamples

Formal disproofs on genuine canonical carriers for the four mathematical formula discrepancies in
the compiled LaTeX source (`lines 1–3573`, strictly before `\end{document}`, excluding `%`-comments
and `\begin{comment}` blocks) of `2019_wbcontrol.tex`
(`arXiv:2505.02047`), Irene Gómez-Bueno, Manuel Jesús Castro Díaz, and Carlos Parés,
*High-order well-balanced methods for systems of balance laws: a control-based approach*.

Each discrepancy is paired with:
1. A formalization of the printed expression from `2019_wbcontrol.tex`.
2. An explicit counterexample on genuine canonical carriers satisfying all standing and local
   assumptions of the paper.
3. A direct pointer to the repaired theorem proved in `BurgersProblems.lean`, `ShallowWater.lean`,
   or `EulerGravity.lean`.

## Main declarations

- **Section 5.1, `\eqref{expresionpaso1}` (`line 1229`)**:
  `Papers.arxiv_2505_02047.burgers1Step1Printed`,
  `Papers.arxiv_2505_02047.burgers1Step1Printed_gaussLegendreOne_quadAvg`,
  `Papers.arxiv_2505_02047.burgers1Step1Printed_gaussLegendreOne_ne`,
  `Papers.arxiv_2505_02047.burgers1Step1Printed_counterexample`
  (repaired in `burgers1Step1Quad` and `burgers1Step1Quad_quadAvg`).
- **Section 5.3, `\eqref{step1cB}` (`line 1911`)**:
  `Papers.arxiv_2505_02047.coupledBurgersStep1Printed`,
  `Papers.arxiv_2505_02047.coupledBurgersStep1Printed_sub_exact`,
  `Papers.arxiv_2505_02047.coupledBurgersStep1Printed_cellAverageInt_ne`,
  `Papers.arxiv_2505_02047.coupledBurgersStep1Printed_counterexample`
  (repaired in `coupledBurgersStep1Exact` and `coupledBurgersStep1Exact_cellAverageInt`).
- **Section 5.4 eigenvalues (`line 2089`)**:
  `Papers.arxiv_2505_02047.swEigenvaluePrintedSub`,
  `Papers.arxiv_2505_02047.swEigenvaluePrintedAdd`,
  `Papers.arxiv_2505_02047.not_hasEigenvalue_swEigenvaluePrinted_of_ne_one`,
  `Papers.arxiv_2505_02047.swEigenvaluePrinted_counterexample`
  (repaired in `hasEigenvector_fderiv_swFlux_sub`, `hasEigenvector_fderiv_swFlux_add`, and
  `hasEigenvalue_fderiv_swFlux_iff`).
- **Section 5.5, `\eqref{nablaGeuler}` (`lines 2767–2774`)**:
  `Papers.arxiv_2505_02047.eulerReducedJacobianPrinted`,
  `Papers.arxiv_2505_02047.eulerReducedJacobianPrinted_counterexample_at_test51`
  (repaired in `eulerReducedJacobian` and `hasFDerivAt_eulerReducedField`).

## Source correspondence

- `2019_wbcontrol.tex` (`arXiv:2505.02047`):
  - Section 5.1, `\label{expresionpaso1}` (`line 1229`).
  - Section 5.3, `\label{step1cB}` (`lines 1894–1913`, specifically `line 1911`).
  - Section 5.4 (`line 2089`, with `c = \sqrt{gh}` at `line 2086`).
  - Section 5.5, `\label{nablaGeuler}` (`lines 2767–2774`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open NumericalAnalysis NumericalAnalysis.FiniteVolume
open scoped ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2505_02047

/-! ### 1. Section 5.1, `\eqref{expresionpaso1}` (`line 1229`): Missing Quadrature Weights -/

section Erratum1Burgers1

/-- Literal Step-1 quadrature formula omitting the quadrature weights $\alpha_l^i$ in the
denominator:
$$u_i^*(x) = \frac{u_i}{\sum_{l=0}^M e^{x_l^i}} e^x.$$ -/
noncomputable def burgers1Step1Printed {M : ℕ} (dx : ℝ) (Q : Quadrature.UnitRule (M + 1))
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 1)) (i : ℤ) (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  burgers1Stationary
    (Ubar i 0 / ∑ l : Fin (M + 1), Real.exp (cellLeftEdge dx i + dx * Q.nodes l)) x

theorem burgers1Step1Printed_def {M : ℕ} (dx : ℝ) (Q : Quadrature.UnitRule (M + 1))
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 1)) (i : ℤ) (x : ℝ) :
    burgers1Step1Printed dx Q Ubar i x =
      burgers1Stationary
        (Ubar i 0 / ∑ l : Fin (M + 1), Real.exp (cellLeftEdge dx i + dx * Q.nodes l)) x := rfl

@[simp, grind =]
theorem burgers1Step1Printed_apply {M : ℕ} (dx : ℝ) (Q : Quadrature.UnitRule (M + 1))
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 1)) (i : ℤ) (x : ℝ) (k : Fin 1) :
    burgers1Step1Printed dx Q Ubar i x k =
      (Ubar i 0 / ∑ l : Fin (M + 1), Real.exp (cellLeftEdge dx i + dx * Q.nodes l)) *
        Real.exp x := rfl

/-- Under the 2-point Gauss–Legendre rule `Quadrature.gaussLegendreUnitRule 1` (weights `1 / 2` and
`1 / 2`), the quadrature cell average of `burgers1Step1Printed` equals `(1 / 2 : ℝ) • Ubar i`
rather than `Ubar i`. -/
theorem burgers1Step1Printed_gaussLegendreOne_quadAvg (dx : ℝ)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 1)) (i : ℤ) :
    ∑ l : Fin 2, (Quadrature.gaussLegendreUnitRule 1).weights l •
        burgers1Step1Printed dx (Quadrature.gaussLegendreUnitRule 1) Ubar i
          (cellLeftEdge dx i + dx * (Quadrature.gaussLegendreUnitRule 1).nodes l) =
      (1 / 2 : ℝ) • Ubar i := by
  let Q := Quadrature.gaussLegendreUnitRule 1
  have hpos : 0 < ∑ l : Fin 2, Real.exp (cellLeftEdge dx i + dx * Q.nodes l) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  ext k; obtain rfl : k = 0 := Subsingleton.elim k 0
  change (EuclideanSpace.proj (𝕜 := ℝ) 0) (∑ l : Fin 2, Q.weights l •
      burgers1Step1Printed dx Q Ubar i (cellLeftEdge dx i + dx * Q.nodes l)) =
    (1 / 2 : ℝ) * Ubar i 0
  rw [map_sum]
  simp only [map_smul, EuclideanSpace.coe_proj, smul_eq_mul, burgers1Step1Printed_apply, Q,
    Nat.reduceAdd, Fin.sum_univ_two, Quadrature.gaussLegendreUnitRule_one_weights_zero,
    Quadrature.gaussLegendreUnitRule_one_weights_one]
  simp only [Nat.reduceAdd, Fin.sum_univ_two] at hpos
  field_simp [hpos.ne']

/-- For any nonzero cell value `Ubar i 0 ≠ 0`, any step size `dx : ℝ`, and any cell `i : ℤ`,
`burgers1Step1Printed` fails the Step-1 quadrature average condition under the 2-point
Gauss–Legendre rule `Quadrature.gaussLegendreUnitRule 1`. -/
theorem burgers1Step1Printed_gaussLegendreOne_ne (dx : ℝ)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 1)) (i : ℤ) (hU : Ubar i 0 ≠ 0) :
    ∑ l : Fin 2, (Quadrature.gaussLegendreUnitRule 1).weights l •
        burgers1Step1Printed dx (Quadrature.gaussLegendreUnitRule 1) Ubar i
          (cellLeftEdge dx i + dx * (Quadrature.gaussLegendreUnitRule 1).nodes l) ≠ Ubar i := by
  rw [burgers1Step1Printed_gaussLegendreOne_quadAvg]
  intro heq
  have hcoord := congrArg (fun V : EuclideanSpace ℝ (Fin 1) ↦ V 0) heq
  simp only [PiLp.smul_apply, smul_eq_mul] at hcoord
  apply hU; linarith

/-- Explicit counterexample to `burgers1Step1Printed` on the non-resonant domain
`{U : EuclideanSpace ℝ (Fin 1) | U 0 ≠ 0}` with `dx = 1`, `i = 0`, `Ubar _ = ![1]`, and the
2-point Gauss–Legendre quadrature rule, contrasted with `burgers1Step1Quad_quadAvg`. -/
theorem burgers1Step1Printed_counterexample :
    let Q := Quadrature.gaussLegendreUnitRule 1
    let Ubar : ℤ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    Ubar 0 ∈ {U : EuclideanSpace ℝ (Fin 1) | U 0 ≠ 0} ∧
      ∑ l : Fin 2, Q.weights l •
          burgers1Step1Printed 1 Q Ubar 0 (cellLeftEdge 1 0 + 1 * Q.nodes l) ≠ Ubar 0 ∧
      ∑ l : Fin 2, Q.weights l •
          burgers1Step1Quad 1 Q Ubar 0 (cellLeftEdge 1 0 + 1 * Q.nodes l) = Ubar 0 := by
  refine ⟨by simp, burgers1Step1Printed_gaussLegendreOne_ne 1 _ 0 (by simp), ?_⟩
  exact (burgers1Step1Quad_quadAvg 1 (Quadrature.gaussLegendreUnitRule 1)
    (fun _ ↦ WithLp.toLp 2 ![1]) 0
    (burgers1Step1Quad_denom_pos_gaussLegendre 1 1 0).ne').1

end Erratum1Burgers1

/-! ### 2. Section 5.3, `\eqref{step1cB}` (`line 1911`): Swapped Component Indices in $b_i$ -/

section Erratum2CoupledBurgers

/-- Literal printed formula for the coupled Burgers Step-1 stationary profile whose `b_i` expression
prints `5 * u_i^1 - 4 * u_i^2` instead of `5 * u_i^2 - 4 * u_i^1`. -/
noncomputable def coupledBurgersStep1Printed (dx : ℝ)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let xL := cellLeftEdge dx i; let xR := cellRightEdge dx i
  let u1 := Ubar i 0; let u2 := Ubar i 1
  let denom := Real.exp (5 * xL / 2) *
    (Real.exp (5 * dx) + 1 - 2 * Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * dx))
  let dSin := Real.exp (5 * dx / 2) * Real.sin (Real.sqrt 3 / 2 * xR) -
    Real.sin (Real.sqrt 3 / 2 * xL)
  let dCos := Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * xR) -
    Real.cos (Real.sqrt 3 / 2 * xL)
  let a := dx / 3 * (Real.sqrt 3 * (4 * u1 - 5 * u2) * dSin + 3 * (2 * u1 + u2) * dCos) / denom
  let b := dx / 3 * (3 * (2 * u1 + u2) * dSin + Real.sqrt 3 * (5 * u1 - 4 * u2) * dCos) / denom
  coupledBurgersStationary a b x

theorem coupledBurgersStep1Printed_def (dx : ℝ)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) (x : ℝ) :
    coupledBurgersStep1Printed dx Ubar i x =
      let xL := cellLeftEdge dx i; let xR := cellRightEdge dx i
      let denom := Real.exp (5 * xL / 2) *
        (Real.exp (5 * dx) + 1 - 2 * Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * dx))
      let dSin := Real.exp (5 * dx / 2) * Real.sin (Real.sqrt 3 / 2 * xR) -
        Real.sin (Real.sqrt 3 / 2 * xL)
      let dCos := Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * xR) -
        Real.cos (Real.sqrt 3 / 2 * xL)
      coupledBurgersStationary
        (dx / 3 * (Real.sqrt 3 * (4 * Ubar i 0 - 5 * Ubar i 1) * dSin +
          3 * (2 * Ubar i 0 + Ubar i 1) * dCos) / denom)
        (dx / 3 * (3 * (2 * Ubar i 0 + Ubar i 1) * dSin +
          Real.sqrt 3 * (5 * Ubar i 0 - 4 * Ubar i 1) * dCos) / denom) x := rfl

/-- Exact discrepancy between `coupledBurgersStep1Printed` and the repaired solution
`coupledBurgersStep1Exact`: their difference is `coupledBurgersStationary 0 δb` with
`δb = 3 * √3 * dx * (u₁ - u₂) * dCos / denom`. -/
theorem coupledBurgersStep1Printed_sub_exact (dx : ℝ)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) (x : ℝ) :
    coupledBurgersStep1Printed dx Ubar i x - coupledBurgersStep1Exact dx Ubar i x =
      let xL := cellLeftEdge dx i; let xR := cellRightEdge dx i
      let denom := Real.exp (5 * xL / 2) *
        (Real.exp (5 * dx) + 1 - 2 * Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * dx))
      let dCos := Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * xR) -
        Real.cos (Real.sqrt 3 / 2 * xL)
      coupledBurgersStationary 0
        (3 * Real.sqrt 3 * dx * (Ubar i 0 - Ubar i 1) * dCos / denom) x := by
  rw [coupledBurgersStep1Printed_def, coupledBurgersStep1Exact_def]
  dsimp only
  refine PiLp.ext fun k ↦ ?_; revert k; rw [Fin.forall_fin_two]; constructor
  · simp only [PiLp.sub_apply, coupledBurgersStationary_apply_zero, zero_mul, zero_add]; ring
  · simp only [PiLp.sub_apply, coupledBurgersStationary_apply_one, zero_div, zero_add, mul_zero]
    ring

private lemma coupledBurgersStationary_eq_zero_of_cellAverageInt_eq_zero {dx : ℝ} (hdx : 0 < dx)
    (a b : ℝ) (i : ℤ) (havg : cellAverageInt dx (coupledBurgersStationary a b) i = 0) :
    a = 0 ∧ b = 0 := by
  let xL := cellLeftEdge dx i; let xR := cellRightEdge dx i
  let p := Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * xR) -
    Real.cos (Real.sqrt 3 / 2 * xL)
  let q := Real.exp (5 * dx / 2) * Real.sin (Real.sqrt 3 / 2 * xR) -
    Real.sin (Real.sqrt 3 / 2 * xL)
  have hcont : Continuous (coupledBurgersStationary a b) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_coupledBurgersStationary a b x).continuousAt
  have hftc : ∫ x in xL..xR, coupledBurgersMatrix.toEuclideanLin (coupledBurgersStationary a b x) =
      coupledBurgersStationary a b xR - coupledBurgersStationary a b xL :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_coupledBurgersStationary a b x)
      ((coupledBurgersMatrix.toEuclideanLin.toContinuousLinearMap.continuous.comp
        hcont).intervalIntegrable xL xR)
  have hint0 : ∫ x in xL..xR, coupledBurgersStationary a b x = 0 := by
    have hsm : dx • cellAverageInt dx (coupledBurgersStationary a b) i =
        ∫ x in xL..xR, coupledBurgersStationary a b x := dx_smul_cellAverageInt hdx.ne' _ i
    rw [havg, smul_zero] at hsm; exact hsm.symm
  have hcomm :
      coupledBurgersMatrix.toEuclideanLin (∫ x in xL..xR, coupledBurgersStationary a b x) =
        ∫ x in xL..xR, coupledBurgersMatrix.toEuclideanLin (coupledBurgersStationary a b x) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      ((coupledBurgersMatrix.toEuclideanLin.toContinuousLinearMap).intervalIntegral_comp_comm
        (hcont.intervalIntegrable xL xR)).symm
  have hdiff0 : coupledBurgersStationary a b xR - coupledBurgersStationary a b xL = 0 := by
    rw [← hftc, ← hcomm, hint0, map_zero]
  have hxR_eq : xR = xL + dx := by linarith [cellRightEdge_sub_cellLeftEdge dx i]
  have hexpR : Real.exp (5 * xR / 2) = Real.exp (5 * xL / 2) * Real.exp (5 * dx / 2) := by
    rw [hxR_eq, ← Real.exp_add]; congr 1; ring
  have hexpL_pos : 0 < Real.exp (5 * xL / 2) := Real.exp_pos _
  have hc0 : Real.exp (5 * xL / 2) * (a * p + b * q) = 0 := by
    have h0 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 0) hdiff0
    simp only [PiLp.sub_apply, coupledBurgersStationary_apply_zero, PiLp.zero_apply, hexpR] at h0
    linarith
  have hc1 : Real.exp (5 * xL / 2) *
      ((a / 2 + Real.sqrt 3 / 2 * b) * p + (-(Real.sqrt 3 / 2) * a + b / 2) * q) = 0 := by
    have h1 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 1) hdiff0
    simp only [PiLp.sub_apply, coupledBurgersStationary_apply_one, PiLp.zero_apply, hexpR] at h1
    linarith
  have hapbq : a * p + b * q = 0 := (mul_eq_zero.mp hc0).resolve_left hexpL_pos.ne'
  have hc1' : (a / 2 + Real.sqrt 3 / 2 * b) * p + (-(Real.sqrt 3 / 2) * a + b / 2) * q = 0 :=
    (mul_eq_zero.mp hc1).resolve_left hexpL_pos.ne'
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcross : b * p - a * q = 0 := by
    have hmul : Real.sqrt 3 / 2 * (b * p - a * q) = 0 := by
      linear_combination hc1' - (1 / 2) * hapbq
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hD_pos : 0 < p ^ 2 + q ^ 2 := by
    have hcos_diff : Real.cos (Real.sqrt 3 / 2 * dx) =
        Real.cos (Real.sqrt 3 / 2 * xR) * Real.cos (Real.sqrt 3 / 2 * xL) +
          Real.sin (Real.sqrt 3 / 2 * xR) * Real.sin (Real.sqrt 3 / 2 * xL) := by
      rw [show Real.sqrt 3 / 2 * dx = Real.sqrt 3 / 2 * xR - Real.sqrt 3 / 2 * xL by
        rw [hxR_eq]; ring, Real.cos_sub]
    have hexp_sq : Real.exp (5 * dx) = Real.exp (5 * dx / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hpq : p ^ 2 + q ^ 2 =
        Real.exp (5 * dx) + 1 - 2 * Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * dx) := by
      dsimp only [p, q]; rw [hexp_sq, hcos_diff]
      linear_combination Real.exp (5 * dx / 2) ^ 2 *
        (Real.sin_sq_add_cos_sq (Real.sqrt 3 / 2 * xR)) +
        (Real.sin_sq_add_cos_sq (Real.sqrt 3 / 2 * xL))
    rw [hpq]; exact coupledBurgersStep1Denom_pos hdx
  have hprod0 : (a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2) = 0 := by
    linear_combination (a * p + b * q) * hapbq + (b * p - a * q) * hcross
  have hab0 : a ^ 2 + b ^ 2 = 0 := (mul_eq_zero.mp hprod0).resolve_right hD_pos.ne'
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])⟩

/-- Whenever `dx > 0`, `Ubar i 0 ≠ Ubar i 1`, and the cosine difference `dCos` is nonzero, the
printed Step-1 profile `coupledBurgersStep1Printed` fails to recover cell average `Ubar i`. -/
theorem coupledBurgersStep1Printed_cellAverageInt_ne {dx : ℝ} (hdx : 0 < dx)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) (hu : Ubar i 0 ≠ Ubar i 1)
    (hdCos : Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * cellRightEdge dx i) -
      Real.cos (Real.sqrt 3 / 2 * cellLeftEdge dx i) ≠ 0) :
    cellAverageInt dx (coupledBurgersStep1Printed dx Ubar i) i ≠ Ubar i := by
  intro heq
  let xL := cellLeftEdge dx i; let xR := cellRightEdge dx i
  let D := Real.exp (5 * dx) + 1 - 2 * Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * dx)
  let denom := Real.exp (5 * xL / 2) * D
  let dCos := Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * xR) -
    Real.cos (Real.sqrt 3 / 2 * xL)
  let δb := 3 * Real.sqrt 3 * dx * (Ubar i 0 - Ubar i 1) * dCos / denom
  have hsub_fun : (fun x ↦ coupledBurgersStationary 0 δb x) =
      fun x ↦ coupledBurgersStep1Printed dx Ubar i x - coupledBurgersStep1Exact dx Ubar i x :=
    funext fun x ↦ (coupledBurgersStep1Printed_sub_exact dx Ubar i x).symm
  have hcont_p : Continuous (coupledBurgersStep1Printed dx Ubar i) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_coupledBurgersStationary _ _ x).continuousAt
  have hcont_e : Continuous (coupledBurgersStep1Exact dx Ubar i) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_coupledBurgersStationary _ _ x).continuousAt
  have havg_zero : cellAverageInt dx (coupledBurgersStationary 0 δb) i = 0 := by
    rw [show coupledBurgersStationary 0 δb =
          fun x ↦ coupledBurgersStep1Printed dx Ubar i x - coupledBurgersStep1Exact dx Ubar i x from
        hsub_fun,
      cellAverageInt_def,
      show ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
          (coupledBurgersStep1Printed dx Ubar i x - coupledBurgersStep1Exact dx Ubar i x) =
        (∫ x in cellLeftEdge dx i..cellRightEdge dx i, coupledBurgersStep1Printed dx Ubar i x) -
          ∫ x in cellLeftEdge dx i..cellRightEdge dx i, coupledBurgersStep1Exact dx Ubar i x from
        intervalIntegral.integral_sub (hcont_p.intervalIntegrable _ _)
          (hcont_e.intervalIntegrable _ _),
      smul_sub]
    change cellAverageInt dx (coupledBurgersStep1Printed dx Ubar i) i -
      cellAverageInt dx (coupledBurgersStep1Exact dx Ubar i) i = 0
    rw [heq, coupledBurgersStep1Exact_cellAverageInt hdx, sub_self]
  have hδb0 : δb = 0 := (coupledBurgersStationary_eq_zero_of_cellAverageInt_eq_zero hdx 0 δb i
    havg_zero).2
  have hdenom_ne : denom ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (coupledBurgersStep1Denom_pos hdx).ne'
  have hnum0 : 3 * Real.sqrt 3 * dx * (Ubar i 0 - Ubar i 1) * dCos = 0 := by
    have hmul := congrArg (· * denom) hδb0
    dsimp only [δb] at hmul; rw [div_mul_cancel₀ _ hdenom_ne, zero_mul] at hmul; exact hmul
  have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdiff_ne : Ubar i 0 - Ubar i 1 ≠ 0 := sub_ne_zero.mpr hu
  have hprod_ne : 3 * Real.sqrt 3 * dx * (Ubar i 0 - Ubar i 1) * dCos ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsq3_ne) hdx.ne') hdiff_ne)
      hdCos
  exact hprod_ne hnum0

/-- Explicit counterexample to `coupledBurgersStep1Printed` on the non-resonant domain
`{U : EuclideanSpace ℝ (Fin 2) | U 0 ≠ 0 ∧ U 1 ≠ 0}` with `dx = 1`, `i = 0`, and
`Ubar _ = (2, 1)`, contrasted with `coupledBurgersStep1Exact_cellAverageInt`. -/
theorem coupledBurgersStep1Printed_counterexample :
    let Ubar : ℤ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 1]
    Ubar 0 ∈ {U : EuclideanSpace ℝ (Fin 2) | U 0 ≠ 0 ∧ U 1 ≠ 0} ∧
      cellAverageInt 1 (coupledBurgersStep1Printed 1 Ubar 0) 0 ≠ Ubar 0 ∧
      cellAverageInt 1 (coupledBurgersStep1Exact 1 Ubar 0) 0 = Ubar 0 := by
  have hdCos_pos :
      0 < Real.exp (5 * 1 / 2) * Real.cos (Real.sqrt 3 / 2 * cellRightEdge 1 0) -
        Real.cos (Real.sqrt 3 / 2 * cellLeftEdge 1 0) := by
    have hsq3_lt : Real.sqrt 3 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have harg_mem : Real.sqrt 3 / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.sqrt_nonneg 3, Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hcos_pos : 0 < Real.cos (Real.sqrt 3 / 4) := Real.cos_pos_of_mem_Ioo harg_mem
    have hexp_gt : 1 < Real.exp (5 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    have hL : cellLeftEdge 1 0 = -(1 / 2 : ℝ) := by rw [cellLeftEdge_def]; ring
    have hR : cellRightEdge 1 0 = 1 / 2 := by rw [cellRightEdge_def]; ring
    rw [hL, hR]
    have h1 : Real.sqrt 3 / 2 * (1 / 2 : ℝ) = Real.sqrt 3 / 4 := by ring
    have h2 : Real.sqrt 3 / 2 * -(1 / 2 : ℝ) = -(Real.sqrt 3 / 4) := by ring
    rw [h1, h2, Real.cos_neg]
    nlinarith
  refine ⟨by norm_num, ?_, coupledBurgersStep1Exact_cellAverageInt one_pos _ 0⟩
  exact coupledBurgersStep1Printed_cellAverageInt_ne one_pos _ 0 (by norm_num) hdCos_pos.ne'

end Erratum2CoupledBurgers

/-! ### 3. Section 5.4 (`line 2089`): Shallow Water Eigenvalues $u \pm \sqrt{c}$ vs. $u \pm c$ -/

section Erratum3ShallowWaterEigenvalues

/-- First printed eigenvalue formula $r_1 = u - \sqrt{c}$ at `line 2089` of
`2019_wbcontrol.tex` (where $c = \sqrt{gh}$ is defined at `line 2086`). -/
noncomputable def swEigenvaluePrintedSub (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  swVelocity U - Real.sqrt (swSoundSpeed g U)

theorem swEigenvaluePrintedSub_def (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swEigenvaluePrintedSub g U = swVelocity U - Real.sqrt (swSoundSpeed g U) := rfl

@[simp, grind =]
theorem swEigenvaluePrintedSub_apply (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swEigenvaluePrintedSub g U = swVelocity U - Real.sqrt (swSoundSpeed g U) := rfl

/-- Second printed eigenvalue formula $r_2 = u + \sqrt{c}$ at `line 2089` of
`2019_wbcontrol.tex` (where $c = \sqrt{gh}$ is defined at `line 2086`). -/
noncomputable def swEigenvaluePrintedAdd (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  swVelocity U + Real.sqrt (swSoundSpeed g U)

theorem swEigenvaluePrintedAdd_def (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swEigenvaluePrintedAdd g U = swVelocity U + Real.sqrt (swSoundSpeed g U) := rfl

@[simp, grind =]
theorem swEigenvaluePrintedAdd_apply (g : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    swEigenvaluePrintedAdd g U = swVelocity U + Real.sqrt (swSoundSpeed g U) := rfl

/-- For `0 < g` and `U ∈ swPosDomain`, whenever `g * U 0 ≠ 1` (equivalently `c ≠ 1`), neither
printed formula `u - √c` nor `u + √c` (`line 2089`) is an eigenvalue of `fderiv ℝ (swFlux g) U`. -/
theorem not_hasEigenvalue_swEigenvaluePrinted_of_ne_one {g : ℝ} (hg : 0 < g)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ∈ swPosDomain) (hne : g * U 0 ≠ 1) :
    ¬ Module.End.HasEigenvalue (fderiv ℝ (swFlux g) U).toLinearMap
        (swEigenvaluePrintedSub g U) ∧
      ¬ Module.End.HasEigenvalue (fderiv ℝ (swFlux g) U).toLinearMap
        (swEigenvaluePrintedAdd g U) := by
  have hc_pos : 0 < swSoundSpeed g U := swSoundSpeed_pos hg hU
  have hrc_pos : 0 < Real.sqrt (swSoundSpeed g U) := Real.sqrt_pos.mpr hc_pos
  have hc_ne_one : swSoundSpeed g U ≠ 1 := by
    intro h1
    have hsq := swSoundSpeed_sq (mul_pos hg hU).le
    rw [h1, one_pow] at hsq
    exact hne hsq.symm
  have hsqrt_ne : Real.sqrt (swSoundSpeed g U) ≠ swSoundSpeed g U := by
    intro heq
    have hsq : (Real.sqrt (swSoundSpeed g U)) ^ 2 = (swSoundSpeed g U) ^ 2 := by rw [heq]
    rw [Real.sq_sqrt hc_pos.le] at hsq
    have hfac : swSoundSpeed g U * (swSoundSpeed g U - 1) = 0 := by linarith
    exact hc_ne_one (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc_pos.ne'))
  rw [hasEigenvalue_fderiv_swFlux_iff hg hU, hasEigenvalue_fderiv_swFlux_iff hg hU,
    swEigenvaluePrintedSub_apply, swEigenvaluePrintedAdd_apply]
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact hsqrt_ne (by linarith)
    · linarith
  · rintro (h | h)
    · linarith
    · exact hsqrt_ne (by linarith)

/-- Explicit counterexamples to `line 2089` on genuine non-resonant shallow-water states:
both at `(g = 1, h = 4, q = 0)` (`∈ swSubcriticalDomain 1`) and at the paper's Test 4.1 datum
`(g = 9.81, U = test41Init)` (`∈ swSubcriticalDomain 9.81`), neither `u - √c` nor `u + √c` is an
eigenvalue of `fderiv ℝ (swFlux g) U`, whereas `u - c` and `u + c` are
(`hasEigenvalue_fderiv_swFlux_iff`). -/
theorem swEigenvaluePrinted_counterexample :
    let U : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
    U ∈ swSubcriticalDomain 1 ∧
      ¬ Module.End.HasEigenvalue (fderiv ℝ (swFlux 1) U).toLinearMap
          (swEigenvaluePrintedSub 1 U) ∧
      ¬ Module.End.HasEigenvalue (fderiv ℝ (swFlux 1) U).toLinearMap
          (swEigenvaluePrintedAdd 1 U) ∧
      Module.End.HasEigenvalue (fderiv ℝ (swFlux 1) U).toLinearMap
        (swVelocity U - swSoundSpeed 1 U) ∧
      Module.End.HasEigenvalue (fderiv ℝ (swFlux 1) U).toLinearMap
        (swVelocity U + swSoundSpeed 1 U) ∧
      ¬ Module.End.HasEigenvalue (fderiv ℝ (swFlux 9.81) test41Init).toLinearMap
          (swEigenvaluePrintedSub 9.81 test41Init) ∧
      ¬ Module.End.HasEigenvalue (fderiv ℝ (swFlux 9.81) test41Init).toLinearMap
          (swEigenvaluePrintedAdd 9.81 test41Init) := by
  let U : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  have hU_sub : U ∈ swSubcriticalDomain 1 := by
    refine ⟨by norm_num [U], ?_⟩
    rw [swFroude_lt_one_iff one_pos (by norm_num [U])]
    simp [U, swVelocity_apply]
  have hU_pos : U ∈ swPosDomain :=
    swOpenDomain_subset_swPosDomain 1 (swSubcriticalDomain_subset_swOpenDomain 1 hU_sub)
  have hfail1 := not_hasEigenvalue_swEigenvaluePrinted_of_ne_one one_pos hU_pos (by norm_num [U])
  have hok_sub : Module.End.HasEigenvalue (fderiv ℝ (swFlux 1) U).toLinearMap
      (swVelocity U - swSoundSpeed 1 U) :=
    (hasEigenvalue_fderiv_swFlux_iff one_pos hU_pos _).mpr (Or.inl rfl)
  have hok_add : Module.End.HasEigenvalue (fderiv ℝ (swFlux 1) U).toLinearMap
      (swVelocity U + swSoundSpeed 1 U) :=
    (hasEigenvalue_fderiv_swFlux_iff one_pos hU_pos _).mpr (Or.inr rfl)
  have ht41_pos : test41Init ∈ swPosDomain :=
    swOpenDomain_subset_swPosDomain 9.81
      (swSubcriticalDomain_subset_swOpenDomain 9.81 test41Init_mem_swSubcriticalDomain)
  have hfail2 := not_hasEigenvalue_swEigenvaluePrinted_of_ne_one (by norm_num : (0 : ℝ) < 9.81)
    ht41_pos (by simp [test41Init_apply_zero]; norm_num)
  exact ⟨hU_sub, hfail1.1, hfail1.2, hok_sub, hok_add, hfail2.1, hfail2.2⟩

end Erratum3ShallowWaterEigenvalues

/-! ### 4. Section 5.5, `\eqref{nablaGeuler}` (`lines 2767–2774`): Reduced Euler Jacobian -/

section Erratum4EulerReducedJacobian

/-- Literal reduced Euler ODE Jacobian matrix printed in the source (`lines 2767–2774`), differing
from `eulerReducedJacobian` in entries `(0, 1)`, `(1, 0)`, and `(1, 1)`. -/
noncomputable def eulerReducedJacobianPrinted (γ q : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (Uhat : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ρ := Uhat 0
  let E := Uhat 1
  let u := q / ρ
  let c2 := γ * (γ - 1) * (E - q ^ 2 / (2 * ρ)) / ρ
  let d := c2 - u ^ 2
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then
        -((d + (γ - 1) * (γ * E / ρ) - (γ * (γ - 1) + 2) * u ^ 2) / d ^ 2) * H' x
      else
        γ / d ^ 2 * H' x
    else
      if j = 0 then
        -((1 / (γ - 1)) * (1 + (γ - 3) * u ^ 2 / (2 * d) +
          u ^ 2 * (γ - 3) / d ^ 2 *
            ((γ * (γ - 1) + 2) * u ^ 2 / (2 * (γ - 1)) - γ * E / (2 * ρ)))) * H' x
      else
        -(γ * (γ - 3) * u ^ 2 / d ^ 2) * H' x

theorem eulerReducedJacobianPrinted_def (γ q : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerReducedJacobianPrinted γ q H' x Uhat =
      let u := q / Uhat 0
      let d := γ * (γ - 1) * (Uhat 1 - q ^ 2 / (2 * Uhat 0)) / Uhat 0 - u ^ 2
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then
            -((d + (γ - 1) * (γ * Uhat 1 / Uhat 0) - (γ * (γ - 1) + 2) * u ^ 2) / d ^ 2) * H' x
          else γ / d ^ 2 * H' x
        else
          if j = 0 then
            -((1 / (γ - 1)) * (1 + (γ - 3) * u ^ 2 / (2 * d) +
              u ^ 2 * (γ - 3) / d ^ 2 * ((γ * (γ - 1) + 2) * u ^ 2 / (2 * (γ - 1)) -
                γ * Uhat 1 / (2 * Uhat 0)))) * H' x
          else -(γ * (γ - 3) * u ^ 2 / d ^ 2) * H' x := rfl

/-- Explicit counterexample to `eulerReducedJacobianPrinted` at the supersonic configuration
`γ = 3 / 2`, `H' = 1`, `U(-1) = (1, 10, 52)` (`test51Init ∈ eulerOpenDomain (3 / 2)`): entries
`(0, 1)`, `(1, 0)`, and `(1, 1)` of `eulerReducedJacobianPrinted` disagree with
`eulerReducedJacobian`, and the corresponding linear map disagrees with
`fderiv ℝ (eulerReducedField (3 / 2) 10 (fun _ ↦ 1) x) (eulerDropMom test51Init)`. -/
theorem eulerReducedJacobianPrinted_counterexample_at_test51 (x : ℝ) :
    let Uhat := eulerDropMom test51Init
    let P := eulerReducedJacobianPrinted (3 / 2) 10 (fun _ ↦ 1) x Uhat
    let J := eulerReducedJacobian (3 / 2) 10 (fun _ ↦ 1) x Uhat
    test51Init ∈ eulerOpenDomain (3 / 2) ∧
      P 0 1 ≠ J 0 1 ∧ P 1 0 ≠ J 1 0 ∧ P 1 1 ≠ J 1 1 ∧
      fderiv ℝ (eulerReducedField (3 / 2) 10 (fun _ ↦ 1) x) Uhat ≠
        (Matrix.toEuclideanLin P).toContinuousLinearMap := by
  dsimp only
  have h01 : eulerReducedJacobianPrinted (3 / 2) 10 (fun _ ↦ 1) x (eulerDropMom test51Init) 0 1 ≠
      eulerReducedJacobian (3 / 2) 10 (fun _ ↦ 1) x (eulerDropMom test51Init) 0 1 := by
    rw [eulerReducedJacobianPrinted_def, eulerReducedJacobian_def]
    simp only [Matrix.of_apply, ↓reduceIte, test51Init_zero,
      test51Init_two, eulerDropMom_apply_zero, eulerDropMom_apply_one]
    norm_num
  have h10 : eulerReducedJacobianPrinted (3 / 2) 10 (fun _ ↦ 1) x (eulerDropMom test51Init) 1 0 ≠
      eulerReducedJacobian (3 / 2) 10 (fun _ ↦ 1) x (eulerDropMom test51Init) 1 0 := by
    rw [eulerReducedJacobianPrinted_def, eulerReducedJacobian_def]
    simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte, test51Init_zero, test51Init_two,
      eulerDropMom_apply_zero, eulerDropMom_apply_one]
    norm_num
  have h11 : eulerReducedJacobianPrinted (3 / 2) 10 (fun _ ↦ 1) x (eulerDropMom test51Init) 1 1 ≠
      eulerReducedJacobian (3 / 2) 10 (fun _ ↦ 1) x (eulerDropMom test51Init) 1 1 := by
    rw [eulerReducedJacobianPrinted_def, eulerReducedJacobian_def]
    simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte, test51Init_zero, test51Init_two,
      eulerDropMom_apply_zero, eulerDropMom_apply_one]
    norm_num
  refine ⟨test51Init_mem_eulerOpenDomain, h01, h10, h11, ?_⟩
  intro heq
  have hf := (test51ReducedInit_hasFDerivAt x).fderiv
  rw [heq] at hf
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hcoord := congrArg
    (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ T v 0) hf
  change (eulerReducedJacobianPrinted (3 / 2) 10 (fun _ ↦ 1) x (eulerDropMom test51Init) *ᵥ
      v.ofLp) 0 =
    (eulerReducedJacobian (3 / 2) 10 (fun _ ↦ 1) x (eulerDropMom test51Init) *ᵥ
      v.ofLp) 0 at hcoord
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_add, mul_one] at hcoord
  exact h01 hcoord

end Erratum4EulerReducedJacobian

end Papers.arxiv_2505_02047
