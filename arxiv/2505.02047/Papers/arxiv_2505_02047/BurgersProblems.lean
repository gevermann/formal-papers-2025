module
/- Source paper attribution (adapted work):
   Adapted from Irene Gómez-Bueno et al. (https://arxiv.org/abs/2505.02047); copyright (c) 2025
   the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2505_02047/README.md. -/
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2505_02047.BalanceLaw
public import Papers.arxiv_2505_02047.ControlAdjoint

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Burgers Balance-Law Benchmarks: Quadratic, Sine, and Coupled Systems

Formalization of Sections 5.1–5.3 (`lines 1200–1347`, `1572–1643`, and `1831–1963` strictly
before `\end{document}` of `2019_wbcontrol.tex`) of I. Gómez-Bueno,
M. J. Castro Díaz, and C. Parés, *High-order well-balanced methods for systems of balance laws: a
control-based approach* (`arXiv:2505.02047`):

## Main declarations

- `Papers.arxiv_2505_02047`: `burgersFlux`, `burgers1Source`, `burgers1H'`,
  `fderiv_burgersFlux`, `burgersFlux_isNonResonantHyperbolicOn`, `burgers1BalanceODEField_eq`,
  `burgers1Stationary`, `burgers1Stationary_isBalanceStationary`,
  `burgers1Test11_isBalanceStationary`, `burgers1Step1Quad`, `burgers1Step1Quad_denom_pos`,
  `burgers1Step1Quad_denom_pos_gaussLegendre`, `burgers1Step1Quad_quadAvg`,
  `burgers1Step1Quad_evalInterval`, `burgers1Step1Quad_isBalanceStationary`,
  `controlFlow_burgers1`, `controlFunctional_burgers1`, `adjointVar_burgers1`,
  `newtonControlIterate_burgers1_one`.
- `Papers.arxiv_2505_02047`: `burgers2Source`, `burgers2ODEField`,
  `burgers2BalanceODEField_eq`, `hasDerivAt_sinc_of_ne_zero`, `sinc_eq_integral_cos`,
  `lipschitz_sinc`, `hasDerivAt_sinc_zero`, `deriv_sinc_eq_integral`, `contDiff_one_sinc`,
  `continuous_burgers2ODEField`, `contDiff_burgers2ODEField`, `hasFDerivAt_burgers2ODEField`,
  `fderiv_burgers2ODEField`, `fderiv_burgers2ODEField_of_ne_zero`,
  `continuousOn_fderiv_burgers2ODEField`, `norm_burgers2ODEField_sub_le`,
  `hasDerivAt_controlFlow_burgers2`, `hasFDerivAt_controlFunctional_burgers2`,
  `scalar_sinc_ode_bounds`, `burgers2Test21`, `burgers2Test21_init`, `hasDerivAt_burgers2Test21`,
  `burgers2Test21_bounds`, `burgers2Test21_isBalanceStationaryOn`.
- `Papers.arxiv_2505_02047`: `coupledBurgersFlux`, `coupledBurgersSource`,
  `coupledBurgersMatrix`, `coupledBurgersMatrix_det`, `hasFDerivAt_coupledBurgersFlux`,
  `fderiv_coupledBurgersFlux`, `coupledBurgersFlux_isNonResonantHyperbolicOn`,
  `coupledBurgersBalanceODEField_eq`, `coupledBurgersStationary`,
  `hasDerivAt_coupledBurgersStationary`, `coupledBurgersStationary_isBalanceStationary_univ`,
  `coupledBurgersStationary_isBalanceStationaryOn`, `coupledBurgersStationary_isBalanceStationary`,
  `coupledBurgersTest31`, `coupledBurgersTest31_pos_on_Icc`,
  `coupledBurgersTest31_isBalanceStationaryOn`, `coupledBurgersStep1Exact`,
  `coupledBurgersStep1Denom_pos`, `coupledBurgersStep1Exact_cellAverageInt`,
  `coupledBurgersStep1Exact_isBalanceStationary`, `newtonControlIterate_linear_one`,
  `adjointMatrix_coupledBurgers_det_ne_zero`, `newtonControlIterate_coupledBurgers_one`.

## Source correspondence

- `2019_wbcontrol.tex`:
  - Section 5.1 (`lines 1200–1347`), `\label{burgers}`, `\label{ODEBurgers1}`,
    `\label{expresionpaso1}`, Test 1.1.
  - Section 5.2 (`lines 1572–1643`), `\label{burgers2}`, `\label{ODEBurgers2}`, Test 2.1.
  - Section 5.3 (`lines 1831–1963`), `\label{burgers_system}`, `\label{state_equation_test5}`,
    `\label{test5_estac}`, `\label{step1cB}`, `\label{test5_ic}`, Test 3.1.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open NumericalAnalysis NumericalAnalysis.FiniteVolume
open scoped ContDiff Matrix InnerProductSpace

namespace Papers.arxiv_2505_02047

/-! ### Euclidean Coordinate Calculus Helpers -/

section Helpers

private lemma hasFDerivAt_euclidean_iff_coord {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EuclideanSpace ℝ (Fin N)}
    {L : E →L[ℝ] EuclideanSpace ℝ (Fin N)} {U : E} :
    HasFDerivAt f L U ↔
      ∀ i : Fin N, HasFDerivAt (fun V ↦ f V i) (EuclideanSpace.proj (𝕜 := ℝ) i ∘L L) U := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  simp_rw [hasFDerivWithinAt_univ]

private lemma hasDerivAt_euclidean_iff_coord {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {g' : EuclideanSpace ℝ (Fin N)} {x : ℝ} :
    HasDerivAt g g' x ↔ ∀ k : Fin N, HasDerivAt (fun y ↦ g y k) (g' k) x := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_euclidean_iff_coord]
  refine forall_congr' fun k ↦ ?_
  have hlin :
      PiLp.proj 2 (fun _ : Fin N ↦ ℝ) k ∘L ContinuousLinearMap.toSpanSingleton ℝ g' =
        ContinuousLinearMap.toSpanSingleton ℝ (g' k) := by
    ext; simp
  rw [hlin, ← hasDerivAt_iff_hasFDerivAt]

private lemma fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> [left; right] <;> rfl

end Helpers

/-! ### 1. Problem 1: Scalar Burgers Equation with Quadratic Source (`lines 1200–1347`) -/

section Problem1

/-- Physical flux $f(u) = u^2 / 2$ of the scalar Burgers equation. -/
noncomputable def burgersFlux (U : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ U 0 ^ 2 / 2)

theorem burgersFlux_def (U : EuclideanSpace ℝ (Fin 1)) :
    burgersFlux U = WithLp.toLp 2 (fun _ ↦ U 0 ^ 2 / 2) := rfl

@[simp, grind =]
theorem burgersFlux_apply (U : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    burgersFlux U i = U 0 ^ 2 / 2 := rfl

/-- Quadratic source term $S(u) = u^2$ for the scalar quadratic Burgers balance law. -/
noncomputable def burgers1Source (U : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ U 0 ^ 2)

theorem burgers1Source_def (U : EuclideanSpace ℝ (Fin 1)) :
    burgers1Source U = WithLp.toLp 2 (fun _ ↦ U 0 ^ 2) := rfl

@[simp, grind =]
theorem burgers1Source_apply (U : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    burgers1Source U i = U 0 ^ 2 := rfl

/-- Constant topography slope $H'(x) = 1$ for $H(x) = x$. -/
def burgers1H' : ℝ → ℝ := fun _ ↦ (1 : ℝ)

theorem burgers1H'_def : burgers1H' = fun _ ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem burgers1H'_apply (x : ℝ) : burgers1H' x = 1 := rfl

/-- Fréchet derivative of `burgersFlux` at `U`: `fderiv ℝ burgersFlux U = U 0 • id`. -/
theorem hasFDerivAt_burgersFlux (U : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt burgersFlux
      (U 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) U := by
  rw [hasFDerivAt_euclidean_iff_coord]
  intro i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hproj : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 1) ↦ V 0)
      (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0) U :=
    PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 U 0
  have hsq : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 1) ↦ V 0 ^ 2 / 2)
      (EuclideanSpace.proj (𝕜 := ℝ) 0 ∘L
        (U 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) U := by
    simp only [div_eq_inv_mul]
    convert (hproj.pow 2).const_mul (2 : ℝ)⁻¹ using 1
    ext V
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, EuclideanSpace.coe_proj, PiLp.smul_apply,
      PiLp.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  simpa only [burgersFlux_apply] using hsq

/-- Exact Fréchet derivative formula `fderiv ℝ burgersFlux U = U 0 • id`. -/
@[simp]
theorem fderiv_burgersFlux (U : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ burgersFlux U = U 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (hasFDerivAt_burgersFlux U).fderiv

/-- `burgersFlux` is non-resonant strictly hyperbolic on `{U | U 0 ≠ 0}`. -/
theorem burgersFlux_isNonResonantHyperbolicOn :
    IsNonResonantHyperbolicOn burgersFlux {U : EuclideanSpace ℝ (Fin 1) | U 0 ≠ 0} := by
  intro U hU
  refine ⟨fun _ ↦ U 0, fun _ ↦ EuclideanSpace.single 0 1, ?_, fun _ ↦ hU, fun _ ↦ ?_⟩
  · intro i j _
    exact Subsingleton.elim i j
  · refine ⟨?_, ?_⟩
    · intro h0
      have hc : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0 := by simp [h0]
      simp at hc
    · rw [fderiv_burgersFlux]
      simp

/-- Equivalence between `balanceODEField burgersFlux burgers1Source burgers1H'` and the linear
ODE field `G(x, u) = u` away from the sonic singularity `U 0 = 0`. -/
theorem burgers1BalanceODEField_eq {x : ℝ} {U : EuclideanSpace ℝ (Fin 1)} (hU : U 0 ≠ 0) :
    balanceODEField burgersFlux burgers1Source burgers1H' x U = U := by
  rw [balanceODEField_apply, fderiv_burgersFlux]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    U 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have hinv : L.inverse = (U 0)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_ <;>
    · ext v i
      fin_cases i
      simp [L, hU]
  change L.inverse (burgers1H' x • burgers1Source U) = U
  rw [hinv]
  ext i
  fin_cases i
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
    smul_eq_mul, burgers1H'_apply, one_smul, burgers1Source_apply]
  change (U 0)⁻¹ * U 0 ^ 2 = U 0
  field_simp [hU]

/-- Explicit family of stationary solutions $u(x) = C e^x$ to `u'(x) = u(x)`. -/
noncomputable def burgers1Stationary (C x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ C * Real.exp x)

theorem burgers1Stationary_def (C x : ℝ) :
    burgers1Stationary C x = WithLp.toLp 2 (fun _ ↦ C * Real.exp x) := rfl

@[simp, grind =]
theorem burgers1Stationary_apply (C x : ℝ) (i : Fin 1) :
    burgers1Stationary C x i = C * Real.exp x := rfl

/-- `burgers1Stationary C` solves $u'(x) = u(x)$ everywhere on `ℝ`. -/
theorem hasDerivAt_burgers1Stationary (C x : ℝ) :
    HasDerivAt (burgers1Stationary C) (burgers1Stationary C x) x := by
  rw [hasDerivAt_euclidean_iff_coord]
  intro k
  simpa using (Real.hasDerivAt_exp x).const_mul C

/-- For `C ≠ 0`, `burgers1Stationary C` is a global stationary balance-law solution on the
non-resonant domain `{U | U 0 ≠ 0}`. -/
theorem burgers1Stationary_isBalanceStationary {C : ℝ} (hC : C ≠ 0) :
    IsBalanceStationary burgersFlux burgers1Source burgers1H'
      {U : EuclideanSpace ℝ (Fin 1) | U 0 ≠ 0} (burgers1Stationary C) := by
  refine ⟨fun x ↦ mul_ne_zero hC (Real.exp_pos x).ne', fun x ↦ ?_⟩
  rw [hasDerivAt_euclidean_iff_coord]
  intro k
  fin_cases k
  have hd : HasDerivAt (fun y ↦ C * Real.exp y) (C * Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_mul C
  have hsq : HasDerivAt (fun y ↦ (C * Real.exp y) ^ 2 / 2)
      ((2 * (C * Real.exp x) * (C * Real.exp x)) / 2) x :=
    ((hd.pow 2).div_const 2).congr_deriv (by ring)
  refine hsq.congr_deriv ?_
  simp only [PiLp.smul_apply, smul_eq_mul, burgers1H'_apply, one_mul, burgers1Source_apply,
    burgers1Stationary_apply]
  ring

/-- Stationary solution `u₀(x) = e^x` (`C = 1`) with boundary value `u(-1) = e⁻¹`. -/
theorem burgers1Test11_isBalanceStationary :
    IsBalanceStationary burgersFlux burgers1Source burgers1H'
      {U : EuclideanSpace ℝ (Fin 1) | U 0 ≠ 0} (burgers1Stationary 1) ∧
    burgers1Stationary 1 (-1) 0 = Real.exp (-1) :=
  ⟨burgers1Stationary_isBalanceStationary one_ne_zero, by simp⟩

/-- Repaired Step-1 quadrature stationary profile with the quadrature weights `Q.weights l`
included in the denominator:
$$u_i^*(x) = \frac{u_i}{\sum_{l=0}^M \alpha_l e^{x_{i-1/2} + \Delta x \xi_l}} e^x.$$ -/
noncomputable def burgers1Step1Quad {M : ℕ} (dx : ℝ) (Q : Quadrature.UnitRule (M + 1))
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 1)) (i : ℤ) (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  burgers1Stationary
    (Ubar i 0 / ∑ l : Fin (M + 1), Q.weights l * Real.exp (cellLeftEdge dx i + dx * Q.nodes l)) x

theorem burgers1Step1Quad_def {M : ℕ} (dx : ℝ) (Q : Quadrature.UnitRule (M + 1))
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 1)) (i : ℤ) (x : ℝ) :
    burgers1Step1Quad dx Q Ubar i x =
      burgers1Stationary
        (Ubar i 0 /
          ∑ l : Fin (M + 1), Q.weights l * Real.exp (cellLeftEdge dx i + dx * Q.nodes l)) x :=
  rfl

@[simp, grind =]
theorem burgers1Step1Quad_apply {M : ℕ} (dx : ℝ) (Q : Quadrature.UnitRule (M + 1))
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 1)) (i : ℤ) (x : ℝ) (k : Fin 1) :
    burgers1Step1Quad dx Q Ubar i x k =
      (Ubar i 0 /
        ∑ l : Fin (M + 1), Q.weights l * Real.exp (cellLeftEdge dx i + dx * Q.nodes l)) *
        Real.exp x := rfl

/-- Positivity of the Step-1 quadrature denominator whenever `Q` has strictly positive weights. -/
theorem burgers1Step1Quad_denom_pos {M : ℕ} (dx : ℝ) {Q : Quadrature.UnitRule (M + 1)}
    (hQ : Q.IsPositive) (i : ℤ) :
    0 < ∑ l : Fin (M + 1), Q.weights l * Real.exp (cellLeftEdge dx i + dx * Q.nodes l) :=
  Finset.sum_pos (fun l _ ↦ mul_pos (hQ l) (Real.exp_pos _)) Finset.univ_nonempty

/-- Strict positivity of the Step-1 quadrature denominator for every `(M + 1)`-point
Gauss–Legendre unit quadrature rule (in particular `Quadrature.gaussLegendreUnitRule 1`). -/
theorem burgers1Step1Quad_denom_pos_gaussLegendre (M : ℕ) (dx : ℝ) (i : ℤ) :
    0 < ∑ l : Fin (M + 1),
      (Quadrature.gaussLegendreUnitRule M).weights l *
        Real.exp (cellLeftEdge dx i + dx * (Quadrature.gaussLegendreUnitRule M).nodes l) :=
  burgers1Step1Quad_denom_pos dx (Quadrature.isPositive_gaussLegendreUnitRule M) i

/-- Exact Step-1 quadrature average identity (`line 1225`): whenever the weighted exponential sum
is nonzero, `burgers1Step1Quad dx Q Ubar i` reproduces the prescribed cell average `Ubar i`. -/
theorem burgers1Step1Quad_quadAvg {M : ℕ} (dx : ℝ) (Q : Quadrature.UnitRule (M + 1))
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 1)) (i : ℤ)
    (hdenom : ∑ l : Fin (M + 1),
      Q.weights l * Real.exp (cellLeftEdge dx i + dx * Q.nodes l) ≠ 0) :
    ∑ l : Fin (M + 1), Q.weights l •
        burgers1Step1Quad dx Q Ubar i (cellLeftEdge dx i + dx * Q.nodes l) = Ubar i ∧
    discreteControlFunctional Q
        (fun l ↦ burgers1Step1Quad dx Q Ubar i (cellLeftEdge dx i + dx * Q.nodes l)) = Ubar i := by
  have hsum :
      ∑ l : Fin (M + 1), Q.weights l •
          burgers1Step1Quad dx Q Ubar i (cellLeftEdge dx i + dx * Q.nodes l) = Ubar i := by
    ext k; obtain rfl : k = 0 := Subsingleton.elim k 0
    change (EuclideanSpace.proj (𝕜 := ℝ) 0)
        (∑ l : Fin (M + 1), Q.weights l •
          burgers1Step1Quad dx Q Ubar i (cellLeftEdge dx i + dx * Q.nodes l)) = Ubar i 0
    rw [map_sum]
    simp only [map_smul, EuclideanSpace.coe_proj, smul_eq_mul, burgers1Step1Quad_apply]
    have hpull :
        ∑ l : Fin (M + 1), Q.weights l * ((Ubar i 0 / ∑ m : Fin (M + 1),
          Q.weights m * Real.exp (cellLeftEdge dx i + dx * Q.nodes m)) *
            Real.exp (cellLeftEdge dx i + dx * Q.nodes l)) =
          (Ubar i 0 / ∑ m : Fin (M + 1),
            Q.weights m * Real.exp (cellLeftEdge dx i + dx * Q.nodes m)) *
          ∑ l : Fin (M + 1), Q.weights l * Real.exp (cellLeftEdge dx i + dx * Q.nodes l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, div_mul_cancel₀ _ hdenom]
  exact ⟨hsum, by rw [discreteControlFunctional_apply]; exact hsum⟩

/-- On `[x_{i-1/2}, x_{i+1/2}]` with `dx ≠ 0`, `Q.evalInterval` matches `dx • Ubar i`. -/
theorem burgers1Step1Quad_evalInterval {M : ℕ} {dx : ℝ} (hdx : dx ≠ 0)
    (Q : Quadrature.UnitRule (M + 1)) (Ubar : ℤ → EuclideanSpace ℝ (Fin 1)) (i : ℤ)
    (hdenom : ∑ l : Fin (M + 1),
      Q.weights l * Real.exp (cellLeftEdge dx i + dx * Q.nodes l) ≠ 0) :
    dx⁻¹ • Q.evalInterval (cellLeftEdge dx i) dx (burgers1Step1Quad dx Q Ubar i) = Ubar i := by
  rw [Q.evalInterval_apply, smul_smul, inv_mul_cancel₀ hdx, one_smul]
  exact (burgers1Step1Quad_quadAvg dx Q Ubar i hdenom).1

/-- For nonzero cell value `Ubar i 0 ≠ 0` and nonzero denominator, `burgers1Step1Quad` is a
global non-resonant stationary solution for Problem 1. -/
theorem burgers1Step1Quad_isBalanceStationary {M : ℕ} (dx : ℝ) (Q : Quadrature.UnitRule (M + 1))
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 1)) (i : ℤ) (hU : Ubar i 0 ≠ 0)
    (hdenom : ∑ l : Fin (M + 1),
      Q.weights l * Real.exp (cellLeftEdge dx i + dx * Q.nodes l) ≠ 0) :
    IsBalanceStationary burgersFlux burgers1Source burgers1H'
      {U : EuclideanSpace ℝ (Fin 1) | U 0 ≠ 0} (burgers1Step1Quad dx Q Ubar i) :=
  burgers1Stationary_isBalanceStationary (div_ne_zero hU hdenom)

/-- Exact flow `controlFlow (fun _ u ↦ u) dx U₀ x = exp x • U₀` for `dx ≥ 0` and `x ∈ [0, dx]`. -/
theorem controlFlow_burgers1 {dx : ℝ} (hdx : 0 ≤ dx) (U₀ : EuclideanSpace ℝ (Fin 1))
    {x : ℝ} (hx : x ∈ Set.Icc 0 dx) :
    controlFlow (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) dx U₀ x = Real.exp x • U₀ :=
  (eqOn_controlFlow_of_hasDerivAt (G := fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u)
    (dx := dx) (K := 1) hdx continuous_snd.continuousOn (fun _ _ x y ↦ by simp)
    (U₀ := U₀) (γ := fun τ ↦ Real.exp τ • U₀) (Continuous.continuousOn (by fun_prop))
    (by simp) (fun τ _ ↦ (Real.hasDerivAt_exp τ).smul_const U₀) hx).symm

/-- Exact control functional `controlFunctional (fun _ u ↦ u) dx U₀ = ((exp dx - 1) / dx) • U₀`
for arbitrary `dx > 0`. -/
theorem controlFunctional_burgers1 {dx : ℝ} (hdx : 0 < dx) (U₀ : EuclideanSpace ℝ (Fin 1)) :
    controlFunctional (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) dx U₀ =
      ((Real.exp dx - 1) / dx) • U₀ := by
  rw [controlFunctional_apply]
  have hcongr : ∫ x in (0 : ℝ)..dx,
      controlFlow (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) dx U₀ x =
      ∫ x in (0 : ℝ)..dx, Real.exp x • U₀ :=
    intervalIntegral.integral_congr fun x hx ↦
      controlFlow_burgers1 hdx.le U₀ (by rwa [← Set.uIcc_of_le hdx.le])
  rw [hcongr, intervalIntegral.integral_smul_const, integral_exp, Real.exp_zero, smul_smul,
    div_eq_inv_mul]

/-- Exact backward adjoint variable `adjointVar` for `G _ u = u` and arbitrary `dx ≥ 0`. -/
theorem adjointVar_burgers1 {dx : ℝ} (hdx : 0 ≤ dx) (U₀ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    adjointVar (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) dx U₀ hdx 0 x =
      (Real.exp (dx - x) - 1) • EuclideanSpace.single 0 (1 : ℝ) := by
  let G : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ u ↦ u
  have hflow_cont : ContinuousOn (controlFlow G dx U₀) (Set.Icc 0 dx) :=
    continuousOn_controlFlow (K := 1) hdx continuous_snd.continuousOn (fun _ _ _ _ ↦ by simp [G]) U₀
  have hfderiv_cont :
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ (G p.1) p.2)
        (Set.Icc 0 dx ×ˢ Set.univ) := by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ (G p.1) p.2) =
        fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by ext p v i; simp [G]
    rw [hfun]; exact continuousOn_const
  have hM := continuous_adjointLinearOp hdx hfderiv_cont hflow_cont
  have hM_eq : ∀ τ : ℝ, adjointLinearOp G dx U₀ hdx τ =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun τ ↦ by
    rw [adjointLinearOp_apply, TauCeti.extendIcc_apply]
    have hf : fderiv ℝ (G (Set.projIcc 0 dx hdx τ))
        (controlFlow G dx U₀ (Set.projIcc 0 dx hdx τ)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      change fderiv ℝ (fun u ↦ u) _ = _; exact fderiv_fun_id
    rw [hf, ContinuousLinearMap.adjoint_id]
  let lam : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun τ ↦ (Real.exp (dx - τ) - 1) • EuclideanSpace.single 0 (1 : ℝ)
  refine (eq_adjointVar_of_hasDerivAt hdx hM 0 (lam := lam) (by simp [lam]) (fun τ ↦ ?_) x).symm
  have hlin : HasDerivAt (fun s : ℝ ↦ dx - s) (-1) τ := by
    simpa only [zero_sub] using (hasDerivAt_const τ dx).fun_sub (hasDerivAt_id' τ)
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (dx - s) - 1) (-Real.exp (dx - τ)) τ := by
    simpa only [mul_neg_one] using (hlin.exp).sub_const (1 : ℝ)
  refine (hd1.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).congr_deriv ?_
  rw [hM_eq τ]
  simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.id_apply, lam, sub_smul, one_smul,
    neg_sub]
  rw [neg_smul]; abel

/-- Exact one-step Newton convergence (`line 1232`) for `G _ u = u` and **arbitrary** `dx > 0`. -/
theorem newtonControlIterate_burgers1_one {dx : ℝ} (hdx : 0 < dx)
    (W : EuclideanSpace ℝ (Fin 1)) :
    newtonControlIterate (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) dx hdx.le W 1 =
      (dx / (Real.exp dx - 1)) • W ∧
    controlFunctional (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) dx
      (newtonControlIterate (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) dx hdx.le W 1) = W := by
  let G : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ u ↦ u
  have hne : Real.exp dx - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hdx).ne'
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (Matrix.toEuclideanLin (adjointMatrix G dx W hdx.le 0)ᵀ).toContinuousLinearMap
  have hL_eq : L = (Real.exp dx - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext v i; obtain rfl : i = 0 := Subsingleton.elim i 0
    change ((adjointMatrix G dx W hdx.le 0)ᵀ *ᵥ v.ofLp) 0 = (Real.exp dx - 1) * v.ofLp 0
    simp [adjointMatrix_apply, adjointVar_burgers1 hdx.le, Matrix.mulVec, dotProduct, G]
  have hinv_eq : L.inverse = (Real.exp dx - 1)⁻¹ •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_ <;> (rw [hL_eq]; ext v i; simp [hne])
  have hstep : newtonControlIterate G dx hdx.le W 1 = (dx / (Real.exp dx - 1)) • W := by
    rw [newtonControlIterate_succ, newtonControlIterate_zero, newtonControlStep_def]
    change W - L.inverse (dx • (controlFunctional G dx W - W)) = (dx / (Real.exp dx - 1)) • W
    rw [controlFunctional_burgers1 hdx, hinv_eq]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_sub, smul_smul]
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hdx.ne', hne]; ring
  refine ⟨hstep, ?_⟩
  rw [hstep, controlFunctional_burgers1 hdx, smul_smul,
    show (Real.exp dx - 1) / dx * (dx / (Real.exp dx - 1)) = 1 by field_simp [hdx.ne', hne],
    one_smul]

end Problem1

/-! ### 2. Problem 2: Scalar Burgers Equation with Sine Source (`lines 1572–1643`) -/

section Problem2

/-- Sine source term $S(u) = \sin(u)$ for the sine-source Burgers balance law. -/
noncomputable def burgers2Source (U : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ Real.sin (U 0))

theorem burgers2Source_def (U : EuclideanSpace ℝ (Fin 1)) :
    burgers2Source U = WithLp.toLp 2 (fun _ ↦ Real.sin (U 0)) := rfl

@[simp, grind =]
theorem burgers2Source_apply (U : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    burgers2Source U i = Real.sin (U 0) := rfl

/-- Smooth global extension of the sine-source Burgers stationary ODE field
$G(x, u) = \mathrm{sinc}(u)$ (matching $\sin(u) / u$ for $u \neq 0$). -/
noncomputable def burgers2ODEField (_ : ℝ) (U : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ Real.sinc (U 0))

theorem burgers2ODEField_def (x : ℝ) (U : EuclideanSpace ℝ (Fin 1)) :
    burgers2ODEField x U = WithLp.toLp 2 (fun _ ↦ Real.sinc (U 0)) := rfl

@[simp, grind =]
theorem burgers2ODEField_apply (x : ℝ) (U : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    burgers2ODEField x U i = Real.sinc (U 0) := rfl

/-- Away from `U 0 = 0`, `balanceODEField burgersFlux burgers2Source (fun _ ↦ 1)` equals
`burgers2ODEField`. -/
theorem burgers2BalanceODEField_eq {x : ℝ} {U : EuclideanSpace ℝ (Fin 1)} (hU : U 0 ≠ 0) :
    balanceODEField burgersFlux burgers2Source (fun _ ↦ 1) x U = burgers2ODEField x U := by
  rw [balanceODEField_apply, fderiv_burgersFlux]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    U 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have hinv : L.inverse = (U 0)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_ <;>
    · ext v i
      fin_cases i
      simp [L, hU]
  change L.inverse ((1 : ℝ) • burgers2Source U) = burgers2ODEField x U
  rw [hinv]
  ext i
  fin_cases i
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
    smul_eq_mul, one_smul, burgers2Source_apply, burgers2ODEField_apply]
  change (U 0)⁻¹ * Real.sin (U 0) = Real.sinc (U 0)
  rw [Real.sinc_of_ne_zero hU, div_eq_inv_mul]

/-- Derivative of `Real.sinc` away from `0`: `HasDerivAt Real.sinc ((u * cos u - sin u) / u ^ 2) u`
(`line 1588`). -/
theorem hasDerivAt_sinc_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt Real.sinc ((u * Real.cos u - Real.sin u) / u ^ 2) u := by
  have heq : Real.sinc =ᶠ[𝓝 u] fun t ↦ Real.sin t / t := by
    filter_upwards [eventually_ne_nhds hu] with t ht
    exact Real.sinc_of_ne_zero ht
  have hd : HasDerivAt (fun t ↦ Real.sin t / t) ((u * Real.cos u - Real.sin u) / u ^ 2) u := by
    convert (Real.hasDerivAt_sin u).div (hasDerivAt_id' u) hu using 1
    ring
  exact hd.congr_of_eventuallyEq heq

/-- Integral representation `Real.sinc u = ∫ t in (0 : ℝ)..1, Real.cos (t * u)`. -/
theorem sinc_eq_integral_cos (u : ℝ) :
    Real.sinc u = ∫ t in (0 : ℝ)..1, Real.cos (t * u) := by
  by_cases hu : u = 0
  · subst hu
    simp
  · rw [Real.sinc_of_ne_zero hu]
    let F : ℝ → ℝ := fun t ↦ Real.sin (t * u) / u
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (t * u)) t := fun t _ ↦ by
      convert (((hasDerivAt_id' t).mul_const u).sin).div_const u using 1; field_simp [hu]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [F]

/-- Global `(1 / 2)`-Lipschitz continuity of `Real.sinc`:
`|Real.sinc u - Real.sinc v| ≤ (1 / 2) * |u - v|`. -/
theorem lipschitz_sinc (u v : ℝ) :
    |Real.sinc u - Real.sinc v| ≤ (1 / 2 : ℝ) * |u - v| := by
  rw [sinc_eq_integral_cos u, sinc_eq_integral_cos v, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hle : ‖∫ t in (0 : ℝ)..1, (Real.cos (t * u) - Real.cos (t * v))‖ ≤
      ∫ t in (0 : ℝ)..1, t * |u - v| := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    refine Eventually.of_forall fun t ht ↦ ?_
    have hcos := Real.lipschitzWith_cos.dist_le_mul (t * u) (t * v)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hcos
    exact hcos.trans_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg ht.1.le])
  have hint_t : ∫ t in (0 : ℝ)..1, t * |u - v| = (1 / 2 : ℝ) * |u - v| := by
    rw [intervalIntegral.integral_mul_const, integral_id]; norm_num
  simpa only [Real.norm_eq_abs, hint_t] using hle

/-- Derivative of `Real.sinc` at `0` vanishes (`HasDerivAt Real.sinc 0 0`). -/
theorem hasDerivAt_sinc_zero : HasDerivAt Real.sinc 0 0 := by
  have hcos_bound : ∀ y : ℝ, |Real.cos y - 1| ≤ y ^ 2 := fun y ↦ by
    have hftc : Real.cos y - 1 = ∫ s in (0 : ℝ)..y, (-Real.sin s) := by
      simp [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ Real.hasDerivAt_cos s)
        (Continuous.intervalIntegrable (by fun_prop) 0 y)]
    rw [hftc, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
      (f := fun s ↦ -Real.sin s) (C := |y|) fun s hs ↦ by
        have hs' := Real.lipschitzWith_sin.dist_le_mul s 0
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, Real.sin_zero, sub_zero] at hs'
        rw [Real.norm_eq_abs, abs_neg]
        rcases le_total 0 y with hy | hy
        · rw [Set.uIoc_of_le hy] at hs
          exact hs'.trans (by rw [abs_of_nonneg hs.1.le, abs_of_nonneg hy]; exact hs.2)
        · rw [Set.uIoc_of_ge hy] at hs
          exact hs'.trans (by rw [abs_of_nonpos hs.2, abs_of_nonpos hy]; linarith [hs.1])
    simpa [sub_zero, ← sq] using hle
  have hsinc_bound : ∀ h : ℝ, |Real.sinc h - 1| ≤ h ^ 2 := fun h ↦ by
    rw [sinc_eq_integral_cos h]
    nth_rw 2 [show (1 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) by simp]
    rw [← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const]
    have hle : ‖∫ t in (0 : ℝ)..1, (Real.cos (t * h) - 1)‖ ≤ ∫ _ in (0 : ℝ)..1, h ^ 2 := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ intervalIntegrable_const
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [Real.norm_eq_abs, ← one_mul (h ^ 2)]
      refine (hcos_bound (t * h)).trans ?_
      rw [mul_pow, one_mul]; exact mul_le_of_le_one_left (sq_nonneg h) (pow_le_one₀ ht.1.le ht.2)
    simpa using hle
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))))
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  simp only [slope_def_field, sub_zero, Real.sinc_zero, Real.norm_eq_abs, abs_div]
  rw [div_le_iff₀ (abs_pos.mpr hh), ← sq, sq_abs]
  exact hsinc_bound h

/-- Exact integral representation of `deriv Real.sinc` valid at every `u : ℝ`. -/
theorem deriv_sinc_eq_integral (u : ℝ) :
    deriv Real.sinc u = ∫ t in (0 : ℝ)..1, -t * Real.sin (t * u) := by
  by_cases hu : u = 0
  · subst hu; simp [hasDerivAt_sinc_zero.deriv]
  · rw [(hasDerivAt_sinc_of_ne_zero hu).deriv]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun t : ℝ ↦ t) (u' := fun _ ↦ (1 : ℝ))
      (v := fun t : ℝ ↦ Real.cos (t * u) / u) (v' := fun t : ℝ ↦ -Real.sin (t * u))
      (fun t _ ↦ hasDerivAt_id t)
      (fun t _ ↦ by
        convert (((hasDerivAt_id' t).mul_const u).cos).div_const u using 1; field_simp [hu])
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hcos_int : ∫ t in (0 : ℝ)..1, 1 * (Real.cos (t * u) / u) = Real.sin u / u ^ 2 := by
      simp_rw [one_mul, div_eq_mul_inv, intervalIntegral.integral_mul_const,
        ← sinc_eq_integral_cos u, Real.sinc_of_ne_zero hu]; ring
    simp only [mul_neg, neg_mul] at hibp ⊢
    rw [hibp, hcos_int]; simp only [one_mul, mul_div_assoc', zero_mul]; field_simp [hu]; ring

/-- `Real.sinc` is continuously differentiable (`ContDiff ℝ 1 Real.sinc`) on `ℝ`. -/
theorem contDiff_one_sinc : ContDiff ℝ 1 Real.sinc := by
  have hdiff : Differentiable ℝ Real.sinc := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; exact hasDerivAt_sinc_zero.differentiableAt
    · exact (hasDerivAt_sinc_of_ne_zero hu).differentiableAt
  have hcont_deriv : Continuous (deriv Real.sinc) := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun u v ↦ ?_)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, deriv_sinc_eq_integral u, deriv_sinc_eq_integral v,
      ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hle : ‖∫ t in (0 : ℝ)..1, (-t * Real.sin (t * u) - -t * Real.sin (t * v))‖ ≤
        ∫ _ in (0 : ℝ)..1, |u - v| := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ intervalIntegrable_const
      refine Eventually.of_forall fun t ht ↦ ?_
      have hsin := Real.lipschitzWith_sin.dist_le_mul (t * u) (t * v)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hsin
      rw [Real.norm_eq_abs, show -t * Real.sin (t * u) - -t * Real.sin (t * v) =
        (-t) * (Real.sin (t * u) - Real.sin (t * v)) by ring, abs_mul, abs_neg,
        abs_of_nonneg ht.1.le]
      calc t * |Real.sin (t * u) - Real.sin (t * v)|
          ≤ 1 * |t * u - t * v| := mul_le_mul ht.2 hsin (abs_nonneg _) zero_le_one
        _ = t * |u - v| := by rw [one_mul, ← mul_sub, abs_mul, abs_of_nonneg ht.1.le]
        _ ≤ 1 * |u - v| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        _ = |u - v| := one_mul _
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      one_mul, Real.dist_eq] using hle
  exact contDiff_one_iff_deriv.mpr ⟨hdiff, hcont_deriv⟩

/-- Joint continuity of `Function.uncurry burgers2ODEField` on `ℝ × EuclideanSpace ℝ (Fin 1)`. -/
theorem continuous_burgers2ODEField : Continuous (Function.uncurry burgers2ODEField) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ ?_)
  exact Real.continuous_sinc.comp ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd)

/-- `burgers2ODEField τ` is `C¹` on `EuclideanSpace ℝ (Fin 1)` for every `τ : ℝ`. -/
theorem contDiff_burgers2ODEField (τ : ℝ) : ContDiff ℝ 1 (burgers2ODEField τ) := by
  have h1 : ContDiff ℝ 1 (fun U : EuclideanSpace ℝ (Fin 1) ↦ Real.sinc (U 0)) :=
    contDiff_one_sinc.comp (EuclideanSpace.proj (𝕜 := ℝ) 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have h2 : burgers2ODEField τ =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm ∘ fun U _ ↦ Real.sinc (U 0) :=
    rfl
  rw [h2]
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap).contDiff.comp (contDiff_pi.mpr fun _ ↦ h1)

/-- Fréchet derivative of `burgers2ODEField τ` at `U`. -/
theorem hasFDerivAt_burgers2ODEField (τ : ℝ) (U : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (burgers2ODEField τ)
      ((deriv Real.sinc (U 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) U := by
  have hdiff : DifferentiableAt ℝ Real.sinc (U 0) :=
    (contDiff_one_sinc.differentiable one_ne_zero) (U 0)
  have hcomp := (hdiff.hasDerivAt).comp_hasFDerivAt U
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  rw [hasFDerivAt_euclidean_iff_coord]; intro i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact hcomp.congr_fderiv (by ext V; simp)

/-- Exact Fréchet derivative formula `fderiv ℝ (burgers2ODEField τ) U`. -/
@[simp]
theorem fderiv_burgers2ODEField (τ : ℝ) (U : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (burgers2ODEField τ) U =
      (deriv Real.sinc (U 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (hasFDerivAt_burgers2ODEField τ U).fderiv

/-- Away from `U 0 = 0`, `fderiv ℝ (burgers2ODEField τ) U` matches `\partial_U G(x, U)` at
`line 1588`. -/
theorem fderiv_burgers2ODEField_of_ne_zero (τ : ℝ) {U : EuclideanSpace ℝ (Fin 1)} (hU : U 0 ≠ 0) :
    fderiv ℝ (burgers2ODEField τ) U =
      ((U 0 * Real.cos (U 0) - Real.sin (U 0)) / U 0 ^ 2) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [fderiv_burgers2ODEField, (hasDerivAt_sinc_of_ne_zero hU).deriv]

/-- Joint continuity of `(p.1, p.2) ↦ fderiv ℝ (burgers2ODEField p.1) p.2` on `[0, dx] × univ`. -/
theorem continuousOn_fderiv_burgers2ODEField (dx : ℝ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ (burgers2ODEField p.1) p.2)
      (Set.Icc 0 dx ×ˢ Set.univ) := by
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ (burgers2ODEField p.1) p.2) =
      fun p ↦ (deriv Real.sinc (p.2 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext p v i; rw [fderiv_burgers2ODEField]
  rw [hfun]
  exact (((contDiff_one_sinc.continuous_deriv (by simp)).comp
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd)).smul
    continuous_const).continuousOn

/-- Global `(1 / 2)`-Lipschitz estimate for `burgers2ODEField τ`. -/
theorem norm_burgers2ODEField_sub_le (τ : ℝ) (U V : EuclideanSpace ℝ (Fin 1)) :
    ‖burgers2ODEField τ U - burgers2ODEField τ V‖ ≤ (1 / 2 : ℝ) * ‖U - V‖ := by
  have h1 : ‖burgers2ODEField τ U - burgers2ODEField τ V‖ =
      |Real.sinc (U 0) - Real.sinc (V 0)| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have h2 : |U 0 - V 0| = ‖U - V‖ := by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [h1, ← h2]; exact lipschitz_sinc (U 0) (V 0)

/-- `controlFlow burgers2ODEField dx U₀` solves the stationary Problem 2 ODE on `(0, dx)`. -/
theorem hasDerivAt_controlFlow_burgers2 {dx : ℝ} (hdx : 0 ≤ dx)
    (U₀ : EuclideanSpace ℝ (Fin 1)) {x : ℝ} (hx : x ∈ Set.Ioo 0 dx) :
    HasDerivAt (controlFlow burgers2ODEField dx U₀)
      (burgers2ODEField x (controlFlow burgers2ODEField dx U₀ x)) x :=
  hasDerivAt_controlFlow hdx continuous_burgers2ODEField.continuousOn
    (fun τ _ U V ↦ norm_burgers2ODEField_sub_le τ U V) U₀ hx

/-- Direct instantiation of the main control-gradient theorem `hasFDerivAt_controlFunctional` for
`burgers2ODEField` and arbitrary `dx > 0`. -/
theorem hasFDerivAt_controlFunctional_burgers2 {dx : ℝ} (hdx : 0 < dx)
    (U₀ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (controlFunctional burgers2ODEField dx)
      (dx⁻¹ • (Matrix.toEuclideanLin
        (adjointMatrix burgers2ODEField dx U₀ hdx.le 0)ᵀ).toContinuousLinearMap) U₀ :=
  hasFDerivAt_controlFunctional hdx continuous_burgers2ODEField.continuousOn
    (fun τ _ ↦ contDiff_burgers2ODEField τ) (continuousOn_fderiv_burgers2ODEField dx)
    (fun τ _ U V ↦ norm_burgers2ODEField_sub_le τ U V) U₀

private lemma three_lt_pi : (3 : ℝ) < Real.pi := by
  have h := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
  rw [Real.sin_pi_div_six] at h; linarith

/-- Scalar trapping theorem for Test 2.1 (`line 1597`): any trajectory `u` on `[ -1, ∞ )` starting
at `u (-1) = 2` and solving `u' = Real.sinc u` stays in `[2, π)` for all `x ≥ -1`. -/
theorem scalar_sinc_ode_bounds {u : ℝ → ℝ} (hu_init : u (-1) = 2)
    (hu_deriv : ∀ x : ℝ, -1 ≤ x → HasDerivAt u (Real.sinc (u x)) x)
    {x : ℝ} (hx : -1 ≤ x) :
    2 ≤ u x ∧ u x < Real.pi := by
  have hu_cont : ContinuousOn u (Set.Ici (-1)) := fun t ht ↦
    (hu_deriv t ht).continuousAt.continuousWithinAt
  have hlt_pi : ∀ t : ℝ, -1 ≤ t → u t < Real.pi := by
    intro t ht; by_contra hge; push Not at hge
    obtain ⟨t₀, ht₀, hut₀⟩ := intermediate_value_Icc ht (hu_cont.mono (fun _ hs ↦ hs.1))
      ⟨by linarith [three_lt_pi], hge⟩
    have hsinc_pi : Real.sinc Real.pi = 0 := by
      rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
    have hsinc_cont : ContinuousOn (uncurry fun _ y ↦ Real.sinc y) (Set.Icc (-1) t₀ ×ˢ Set.univ) :=
      (Real.continuous_sinc.comp continuous_snd).continuousOn
    have hconst : EqOn (fun _ : ℝ ↦ Real.pi)
        (ODE.nonautFlow (fun _ y ↦ Real.sinc y) (-1) t₀ t₀ Real.pi) (Set.Icc (-1) t₀) :=
      ODE.eq_nonautFlow_of_hasDerivAt ⟨ht₀.1, le_rfl⟩ hsinc_cont
        (fun _ _ a b ↦ by simpa [Real.dist_eq] using lipschitz_sinc a b)
        continuousOn_const rfl fun s _ ↦ by simpa [hsinc_pi] using hasDerivAt_const s Real.pi
    have hu_eq : EqOn u
        (ODE.nonautFlow (fun _ y ↦ Real.sinc y) (-1) t₀ t₀ Real.pi) (Set.Icc (-1) t₀) :=
      ODE.eq_nonautFlow_of_hasDerivAt ⟨ht₀.1, le_rfl⟩ hsinc_cont
        (fun _ _ a b ↦ by simpa [Real.dist_eq] using lipschitz_sinc a b)
        (hu_cont.mono (fun _ hs ↦ hs.1)) hut₀ fun s hs ↦ hu_deriv s hs.1.le
    have hneg1 : u (-1) = Real.pi :=
      (hu_eq ⟨le_rfl, ht₀.1⟩).trans (hconst ⟨le_rfl, ht₀.1⟩).symm
    linarith [three_lt_pi]
  refine ⟨?_, hlt_pi x hx⟩
  by_contra hlt2; push Not at hlt2
  have hmono_pos : ∀ {b : ℝ}, -1 ≤ b → (∀ t ∈ Set.Icc (-1) b, 0 < u t) →
      MonotoneOn u (Set.Icc (-1) b) := fun {b} _ hpos ↦
    monotoneOn_of_deriv_nonneg (convex_Icc (-1) b) (hu_cont.mono (fun _ hs ↦ hs.1))
      (fun t ht ↦ (hu_deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have hmem := Set.Ioo_subset_Icc_self ht
        rw [(hu_deriv t hmem.1).deriv]
        exact (Real.sinc_pos (by rw [abs_of_pos (hpos t hmem)]; exact hlt_pi t hmem.1)).le
  by_cases hgt1 : ∀ t ∈ Set.Icc (-1) x, 1 < u t
  · have hle := hmono_pos hx (fun t ht ↦ lt_trans zero_lt_one (hgt1 t ht))
      (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
    linarith
  · push Not at hgt1
    let S : Set ℝ := Set.Icc (-1) x ∩ u ⁻¹' Set.Iic 1
    obtain ⟨t', ht', hut'⟩ := hgt1
    have hu_icc : ContinuousOn u (Set.Icc (-1) x) := hu_cont.mono (fun _ hs ↦ hs.1)
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hu_icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) Set.inter_subset_left
    have ht₀_mem : sInf S ∈ S := hS_compact.sInf_mem ⟨t', ht', hut'⟩
    set t₀ : ℝ := sInf S
    have hgt1_on : ∀ t ∈ Set.Icc (-1) t₀, 0 < u t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · obtain ⟨s, hs, hus⟩ := intermediate_value_Icc' ht₀_mem.1.1
          (hu_cont.mono (fun _ h ↦ h.1)) ⟨ht₀_mem.2, by linarith⟩
        by_contra hle0; push Not at hle0
        have hs_eq : s = t₀ := le_antisymm hs.2
          (csInf_le hS_compact.bddBelow ⟨⟨hs.1, hs.2.trans ht₀_mem.1.2⟩, by simp [hus]⟩)
        rw [hs_eq] at hus; linarith
      · have hut : 1 < u t := by
          by_contra hle; push Not at hle
          have hge := csInf_le hS_compact.bddBelow ⟨⟨ht.1, ht.2.trans ht₀_mem.1.2⟩, hle⟩
          linarith
        linarith
    have hle := hmono_pos ht₀_mem.1.1 hgt1_on
      (Set.left_mem_Icc.mpr ht₀_mem.1.1) (Set.right_mem_Icc.mpr ht₀_mem.1.1) ht₀_mem.1.1
    have ht₀_le1 : u t₀ ≤ 1 := ht₀_mem.2
    linarith

/-- Test 2.1 stationary trajectory (`line 1597`) starting from `u(-1) = 2` for
`burgers2ODEField`. -/
noncomputable def burgers2Test21 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  ODE.nonautFlowGlobal burgers2ODEField (-1) (WithLp.toLp 2 (fun _ ↦ 2)) x

/-- Initial condition `burgers2Test21 (-1) = 2` (`line 1597`). -/
@[simp]
theorem burgers2Test21_init :
    burgers2Test21 (-1) = WithLp.toLp 2 (fun _ ↦ 2) :=
  ODE.nonautFlowGlobal_init burgers2ODEField (-1) (WithLp.toLp 2 (fun _ ↦ 2))

/-- `burgers2Test21` solves `U'(x) = burgers2ODEField x (U x)` everywhere on `ℝ`. -/
theorem hasDerivAt_burgers2Test21 (x : ℝ) :
    HasDerivAt burgers2Test21 (burgers2ODEField x (burgers2Test21 x)) x :=
  ODE.hasDerivAt_nonautFlowGlobal continuous_burgers2ODEField
    (fun τ U V ↦ norm_burgers2ODEField_sub_le τ U V)
    (-1) (WithLp.toLp 2 (fun _ ↦ 2)) x

/-- Trapping bounds for Test 2.1: for all `x ≥ -1`, `2 ≤ burgers2Test21 x 0 < π` (and in
particular `burgers2Test21 x 0 ∈ (0, π)` and `burgers2Test21 x 0 ≠ 0`). -/
theorem burgers2Test21_bounds {x : ℝ} (hx : -1 ≤ x) :
    2 ≤ burgers2Test21 x 0 ∧ burgers2Test21 x 0 < Real.pi := by
  refine scalar_sinc_ode_bounds (u := fun t ↦ burgers2Test21 t 0) ?_ ?_ hx
  · simp
  · intro t _
    have hd := (hasDerivAt_euclidean_iff_coord.mp (hasDerivAt_burgers2Test21 t)) 0
    simpa [burgers2ODEField_apply] using hd

/-- For all `x ≥ -1`, `burgers2Test21` satisfies the non-resonant stationary balance law
`IsBalanceStationaryOn` on `{U | U 0 ≠ 0}` (and in particular on `[-1, 1]`). -/
theorem burgers2Test21_isBalanceStationaryOn :
    IsBalanceStationaryOn burgersFlux burgers2Source (fun _ ↦ 1)
      {U : EuclideanSpace ℝ (Fin 1) | U 0 ≠ 0} (Set.Ici (-1)) burgers2Test21 := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hb := burgers2Test21_bounds hx
    exact (lt_of_lt_of_le (by norm_num) hb.1).ne'
  · have hb := burgers2Test21_bounds hx
    have hne : burgers2Test21 x 0 ≠ 0 := (lt_of_lt_of_le (by norm_num) hb.1).ne'
    have hderiv : HasDerivAt burgers2Test21
        (balanceODEField burgersFlux burgers2Source (fun _ ↦ 1) x (burgers2Test21 x)) x := by
      rw [burgers2BalanceODEField_eq hne]
      exact hasDerivAt_burgers2Test21 x
    have hf_inv := isInvertible_fderiv_of_nonResonant burgersFlux_isNonResonantHyperbolicOn hne
    have hf_diff := differentiableAt_of_nonResonant burgersFlux_isNonResonantHyperbolicOn hne
    exact (hasDerivAt_comp_balanceODEField hf_diff hf_inv hderiv).hasDerivWithinAt

end Problem2

/-! ### 3. Problem 3: Coupled 2-Component Burgers System (`lines 1831–1963`) -/

section Problem3

/-- Physical flux $f(u_1, u_2) = (u_1^2 / 2, u_2^2 / 2)$ for the coupled Burgers system. -/
noncomputable def coupledBurgersFlux (U : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ U i ^ 2 / 2)

theorem coupledBurgersFlux_def (U : EuclideanSpace ℝ (Fin 2)) :
    coupledBurgersFlux U = WithLp.toLp 2 (fun i : Fin 2 ↦ U i ^ 2 / 2) := rfl

@[simp, grind =]
theorem coupledBurgersFlux_apply (U : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    coupledBurgersFlux U i = U i ^ 2 / 2 := rfl

/-- Nonlinear source term $S(u_1, u_2) = (2 u_1^2 + u_1 u_2, -u_1 u_2 + 3 u_2^2)$ for the coupled
Burgers system. -/
noncomputable def coupledBurgersSource (U : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then 2 * U 0 ^ 2 + U 0 * U 1 else -U 0 * U 1 + 3 * U 1 ^ 2)

theorem coupledBurgersSource_def (U : EuclideanSpace ℝ (Fin 2)) :
    coupledBurgersSource U = WithLp.toLp 2 (fun i : Fin 2 ↦
      if i = 0 then 2 * U 0 ^ 2 + U 0 * U 1 else -U 0 * U 1 + 3 * U 1 ^ 2) := rfl

@[simp]
theorem coupledBurgersSource_apply_zero (U : EuclideanSpace ℝ (Fin 2)) :
    coupledBurgersSource U 0 = 2 * U 0 ^ 2 + U 0 * U 1 := rfl

@[simp]
theorem coupledBurgersSource_apply_one (U : EuclideanSpace ℝ (Fin 2)) :
    coupledBurgersSource U 1 = -U 0 * U 1 + 3 * U 1 ^ 2 := rfl

/-- Linear system matrix $A = \begin{pmatrix} 2 & 1 \\ -1 & 3 \end{pmatrix}$ of the coupled
Burgers stationary ODE. -/
def coupledBurgersMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => 3

theorem coupledBurgersMatrix_def :
    coupledBurgersMatrix = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => 3 := rfl

/-- Determinant of `coupledBurgersMatrix` equals `7`. -/
@[simp]
theorem coupledBurgersMatrix_det : coupledBurgersMatrix.det = 7 := by
  rw [coupledBurgersMatrix_def, Matrix.det_fin_two]; norm_num

@[simp]
theorem toEuclideanLin_coupledBurgersMatrix_zero (U : EuclideanSpace ℝ (Fin 2)) :
    coupledBurgersMatrix.toEuclideanLin U 0 = 2 * U 0 + U 1 := by
  change (coupledBurgersMatrix *ᵥ U.ofLp) 0 = 2 * U 0 + U 1
  simp [coupledBurgersMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem toEuclideanLin_coupledBurgersMatrix_one (U : EuclideanSpace ℝ (Fin 2)) :
    coupledBurgersMatrix.toEuclideanLin U 1 = -U 0 + 3 * U 1 := by
  change (coupledBurgersMatrix *ᵥ U.ofLp) 1 = -U 0 + 3 * U 1
  simp [coupledBurgersMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Fréchet derivative of `coupledBurgersFlux` at `U`: the diagonal matrix `diag (U 0, U 1)`. -/
theorem hasFDerivAt_coupledBurgersFlux (U : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt coupledBurgersFlux
      (Matrix.toEuclideanLin (Matrix.diagonal U)).toContinuousLinearMap U := by
  rw [hasFDerivAt_euclidean_iff_coord]
  intro i
  have hproj : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ V i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hsq : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ V i ^ 2 / 2)
      ((2 : ℝ)⁻¹ • (2 • U i ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i) U := by
    simp only [div_eq_inv_mul]; exact ((hproj.pow 2).const_mul (2 : ℝ)⁻¹)
  refine hsq.congr_fderiv ?_
  ext V
  simp only [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, ContinuousLinearMap.comp_apply,
    EuclideanSpace.coe_proj, LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
  change (2 : ℝ)⁻¹ * (2 * U i ^ 1 * V i) = (Matrix.diagonal U.ofLp *ᵥ V.ofLp) i
  simp [Matrix.mulVec_diagonal]; ring

/-- Exact Fréchet derivative formula
`fderiv ℝ coupledBurgersFlux U = (Matrix.diagonal U).toEuclideanLin.toContinuousLinearMap`. -/
@[simp]
theorem fderiv_coupledBurgersFlux (U : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ coupledBurgersFlux U =
      (Matrix.toEuclideanLin (Matrix.diagonal U)).toContinuousLinearMap :=
  (hasFDerivAt_coupledBurgersFlux U).fderiv

/-- `coupledBurgersFlux` is non-resonant strictly hyperbolic on the open region
`{U : EuclideanSpace ℝ (Fin 2) | U 0 ≠ 0 ∧ U 1 ≠ 0 ∧ U 0 ≠ U 1}`. -/
theorem coupledBurgersFlux_isNonResonantHyperbolicOn :
    IsNonResonantHyperbolicOn coupledBurgersFlux
      {U : EuclideanSpace ℝ (Fin 2) | U 0 ≠ 0 ∧ U 1 ≠ 0 ∧ U 0 ≠ U 1} := by
  intro U ⟨h0, h1, h01⟩
  let μ : Fin 2 → ℝ := fun i ↦ U i
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  refine ⟨μ, v, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [μ]
  · intro i; fin_cases i <;> simp [μ, h0, h1]
  · intro i
    have hvne : v i ≠ 0 := fun hz ↦ by
      have hc : v i i = 0 := by simp [hz]
      simp [v] at hc
    refine ⟨hvne, ?_⟩
    rw [fderiv_coupledBurgersFlux]
    ext k
    change (Matrix.diagonal U.ofLp *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) k =
      (U i • EuclideanSpace.single i (1 : ℝ)) k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mulVec_diagonal]

/-- Away from the coordinate axes (`U 0 ≠ 0 ∧ U 1 ≠ 0`), `balanceODEField coupledBurgersFlux
coupledBurgersSource (fun _ ↦ 1) x U` equals the linear ODE field
`coupledBurgersMatrix.toEuclideanLin U`. -/
theorem coupledBurgersBalanceODEField_eq {x : ℝ} {U : EuclideanSpace ℝ (Fin 2)}
    (h0 : U 0 ≠ 0) (h1 : U 1 ≠ 0) :
    balanceODEField coupledBurgersFlux coupledBurgersSource (fun _ ↦ 1) x U =
      coupledBurgersMatrix.toEuclideanLin U := by
  rw [balanceODEField_apply, fderiv_coupledBurgersFlux]
  let L := (Matrix.toEuclideanLin (Matrix.diagonal U)).toContinuousLinearMap
  let Linv :=
    (Matrix.toEuclideanLin (Matrix.diagonal fun i : Fin 2 ↦ (U i)⁻¹)).toContinuousLinearMap
  have hinv : L.inverse = Linv := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_ <;>
    · ext v k; change (Matrix.diagonal _ *ᵥ (Matrix.diagonal _ *ᵥ v.ofLp)) k = v.ofLp k
      rcases fin_two_cases k with rfl | rfl <;> simp [Matrix.mulVec_diagonal, h0, h1]
  change L.inverse ((1 : ℝ) • coupledBurgersSource U) = coupledBurgersMatrix.toEuclideanLin U
  rw [hinv, one_smul]; ext k
  change (Matrix.diagonal (fun i : Fin 2 ↦ (U i)⁻¹) *ᵥ (coupledBurgersSource U).ofLp) k =
    coupledBurgersMatrix.toEuclideanLin U k
  rcases fin_two_cases k with rfl | rfl
  · simp only [Matrix.mulVec_diagonal, coupledBurgersSource_apply_zero,
      toEuclideanLin_coupledBurgersMatrix_zero]; field_simp [h0]
  · simp only [Matrix.mulVec_diagonal, coupledBurgersSource_apply_one,
      toEuclideanLin_coupledBurgersMatrix_one]; field_simp [h1]

/-- General two-parameter family of stationary solutions to the coupled Burgers system. -/
noncomputable def coupledBurgersStationary (c1 c2 x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then
      c1 * Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x) +
        c2 * Real.exp (5 * x / 2) * Real.sin (Real.sqrt 3 / 2 * x)
    else
      (c1 / 2 + Real.sqrt 3 / 2 * c2) * Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x) +
        (-(Real.sqrt 3 / 2) * c1 + c2 / 2) * Real.exp (5 * x / 2) *
          Real.sin (Real.sqrt 3 / 2 * x))

theorem coupledBurgersStationary_def (c1 c2 x : ℝ) :
    coupledBurgersStationary c1 c2 x = WithLp.toLp 2 (fun i : Fin 2 ↦
      if i = 0 then
        c1 * Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x) +
          c2 * Real.exp (5 * x / 2) * Real.sin (Real.sqrt 3 / 2 * x)
      else
        (c1 / 2 + Real.sqrt 3 / 2 * c2) * Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x) +
          (-(Real.sqrt 3 / 2) * c1 + c2 / 2) * Real.exp (5 * x / 2) *
            Real.sin (Real.sqrt 3 / 2 * x)) := rfl

@[simp]
theorem coupledBurgersStationary_apply_zero (c1 c2 x : ℝ) :
    coupledBurgersStationary c1 c2 x 0 =
      c1 * Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x) +
        c2 * Real.exp (5 * x / 2) * Real.sin (Real.sqrt 3 / 2 * x) := rfl

@[simp]
theorem coupledBurgersStationary_apply_one (c1 c2 x : ℝ) :
    coupledBurgersStationary c1 c2 x 1 =
      (c1 / 2 + Real.sqrt 3 / 2 * c2) * Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x) +
        (-(Real.sqrt 3 / 2) * c1 + c2 / 2) * Real.exp (5 * x / 2) *
          Real.sin (Real.sqrt 3 / 2 * x) := rfl

private lemma hasDerivAt_exp_cos_coupled (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (5 * t / 2) * Real.cos (Real.sqrt 3 / 2 * t))
      (5 / 2 * (Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x)) -
        Real.sqrt 3 / 2 * (Real.exp (5 * x / 2) * Real.sin (Real.sqrt 3 / 2 * x))) x := by
  have he := (Real.hasDerivAt_exp (5 * x / 2)).comp x
    (by simpa using ((hasDerivAt_id x).const_mul (5 : ℝ)).div_const 2)
  have hc := (Real.hasDerivAt_cos (Real.sqrt 3 / 2 * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul (Real.sqrt 3 / 2))
  refine (he.mul hc).congr_deriv ?_
  dsimp only [Function.comp_def]; ring

private lemma hasDerivAt_exp_sin_coupled (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (5 * t / 2) * Real.sin (Real.sqrt 3 / 2 * t))
      (5 / 2 * (Real.exp (5 * x / 2) * Real.sin (Real.sqrt 3 / 2 * x)) +
        Real.sqrt 3 / 2 * (Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x))) x := by
  have he := (Real.hasDerivAt_exp (5 * x / 2)).comp x
    (by simpa using ((hasDerivAt_id x).const_mul (5 : ℝ)).div_const 2)
  have hs := (Real.hasDerivAt_sin (Real.sqrt 3 / 2 * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul (Real.sqrt 3 / 2))
  refine (he.mul hs).congr_deriv ?_
  dsimp only [Function.comp_def]; ring

/-- `coupledBurgersStationary c1 c2` solves the linear stationary ODE
`U'(x) = coupledBurgersMatrix.toEuclideanLin (U x)` everywhere on `ℝ`. -/
theorem hasDerivAt_coupledBurgersStationary (c1 c2 x : ℝ) :
    HasDerivAt (coupledBurgersStationary c1 c2)
      (coupledBurgersMatrix.toEuclideanLin (coupledBurgersStationary c1 c2 x)) x := by
  rw [hasDerivAt_euclidean_iff_coord, Fin.forall_fin_two]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · have h0 := ((hasDerivAt_exp_cos_coupled x).const_mul c1).add
      ((hasDerivAt_exp_sin_coupled x).const_mul c2)
    have hfn : (fun t ↦ coupledBurgersStationary c1 c2 t 0) =
        fun t ↦ c1 * (Real.exp (5 * t / 2) * Real.cos (Real.sqrt 3 / 2 * t)) +
          c2 * (Real.exp (5 * t / 2) * Real.sin (Real.sqrt 3 / 2 * t)) := by
      ext t; simp only [coupledBurgersStationary_apply_zero]; ring
    rw [hfn]; refine h0.congr_deriv ?_
    simp only [toEuclideanLin_coupledBurgersMatrix_zero, coupledBurgersStationary_apply_zero,
      coupledBurgersStationary_apply_one]; ring
  · have h1 := ((hasDerivAt_exp_cos_coupled x).const_mul (c1 / 2 + Real.sqrt 3 / 2 * c2)).add
      ((hasDerivAt_exp_sin_coupled x).const_mul (-(Real.sqrt 3 / 2) * c1 + c2 / 2))
    have hfn : (fun t ↦ coupledBurgersStationary c1 c2 t 1) =
        fun t ↦ (c1 / 2 + Real.sqrt 3 / 2 * c2) *
            (Real.exp (5 * t / 2) * Real.cos (Real.sqrt 3 / 2 * t)) +
          (-(Real.sqrt 3 / 2) * c1 + c2 / 2) *
            (Real.exp (5 * t / 2) * Real.sin (Real.sqrt 3 / 2 * t)) := by
      ext t; simp only [coupledBurgersStationary_apply_one]; ring
    rw [hfn]; refine h1.congr_deriv ?_
    simp only [toEuclideanLin_coupledBurgersMatrix_one, coupledBurgersStationary_apply_zero,
      coupledBurgersStationary_apply_one]
    ring_nf; rw [hsq3]; ring

/-- Global conservative stationarity of `coupledBurgersStationary c1 c2` on `Set.univ`. -/
theorem coupledBurgersStationary_isBalanceStationary_univ (c1 c2 : ℝ) :
    IsBalanceStationary coupledBurgersFlux coupledBurgersSource (fun _ ↦ 1) Set.univ
      (coupledBurgersStationary c1 c2) := by
  refine ⟨fun _ ↦ Set.mem_univ _, fun x ↦ ?_⟩
  rw [hasDerivAt_euclidean_iff_coord, Fin.forall_fin_two]
  have hd := hasDerivAt_euclidean_iff_coord.mp (hasDerivAt_coupledBurgersStationary c1 c2 x)
  constructor
  · have h0 := ((hd 0).pow 2).div_const 2
    refine h0.congr_deriv ?_
    simp only [Nat.cast_ofNat, toEuclideanLin_coupledBurgersMatrix_zero,
      PiLp.smul_apply, smul_eq_mul, one_mul, coupledBurgersSource_apply_zero]
    ring
  · have h1 := ((hd 1).pow 2).div_const 2
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat, toEuclideanLin_coupledBurgersMatrix_one,
      PiLp.smul_apply, smul_eq_mul, one_mul, coupledBurgersSource_apply_one]
    ring

/-- Non-resonant stationary balance-law property of `coupledBurgersStationary` on any spatial set
`s` where both components remain nonzero. -/
theorem coupledBurgersStationary_isBalanceStationaryOn (c1 c2 : ℝ) {s : Set ℝ}
    (hne : ∀ x ∈ s, coupledBurgersStationary c1 c2 x 0 ≠ 0 ∧
      coupledBurgersStationary c1 c2 x 1 ≠ 0) :
    IsBalanceStationaryOn coupledBurgersFlux coupledBurgersSource (fun _ ↦ 1)
      {U : EuclideanSpace ℝ (Fin 2) | U 0 ≠ 0 ∧ U 1 ≠ 0} s (coupledBurgersStationary c1 c2) :=
  ⟨hne, fun x _ ↦
    ((coupledBurgersStationary_isBalanceStationary_univ c1 c2).2 x).hasDerivWithinAt⟩

/-- Global non-resonant stationary balance-law property of `coupledBurgersStationary` whenever
both components remain nonzero everywhere. -/
theorem coupledBurgersStationary_isBalanceStationary (c1 c2 : ℝ)
    (hne : ∀ x, coupledBurgersStationary c1 c2 x 0 ≠ 0 ∧
      coupledBurgersStationary c1 c2 x 1 ≠ 0) :
    IsBalanceStationary coupledBurgersFlux coupledBurgersSource (fun _ ↦ 1)
      {U : EuclideanSpace ℝ (Fin 2) | U 0 ≠ 0 ∧ U 1 ≠ 0} (coupledBurgersStationary c1 c2) :=
  ⟨hne, (coupledBurgersStationary_isBalanceStationary_univ c1 c2).2⟩

/-- Coupled Burgers initial stationary profile with parameters `c1 = 1` and `c2 = √3 / 3`. -/
noncomputable def coupledBurgersTest31 (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  coupledBurgersStationary 1 (Real.sqrt 3 / 3) x

/-- Explicit first coordinate of `coupledBurgersTest31`. -/
@[simp]
theorem coupledBurgersTest31_apply_zero (x : ℝ) :
    coupledBurgersTest31 x 0 =
      Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x) +
        Real.sqrt 3 / 3 * Real.exp (5 * x / 2) * Real.sin (Real.sqrt 3 / 2 * x) := by
  simp [coupledBurgersTest31]

/-- Explicit second coordinate of `coupledBurgersTest31`. -/
@[simp]
theorem coupledBurgersTest31_apply_one (x : ℝ) :
    coupledBurgersTest31 x 1 =
      Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x) -
        Real.sqrt 3 / 3 * Real.exp (5 * x / 2) * Real.sin (Real.sqrt 3 / 2 * x) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [coupledBurgersTest31, coupledBurgersStationary_apply_one]
  ring_nf
  rw [hsq3]
  ring

/-- `coupledBurgersTest31` is strictly positive in both components on `[-1, 1]`. -/
theorem coupledBurgersTest31_pos_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < coupledBurgersTest31 x 0 ∧ 0 < coupledBurgersTest31 x 1 := by
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_lt2 : Real.sqrt 3 < 2 := by nlinarith [hsq3_pos]
  have habs_theta : |Real.sqrt 3 / 2 * x| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have habs_x : |x| ≤ 1 := abs_le.mpr hx
    calc Real.sqrt 3 / 2 * |x| ≤ Real.sqrt 3 / 2 * 1 := by gcongr
      _ < 1 := by linarith
  have hpi_bound : 1 + Real.pi / 6 < Real.pi / 2 := by linarith [three_lt_pi]
  have hcos_sub_pos : 0 < Real.cos (Real.sqrt 3 / 2 * x - Real.pi / 6) :=
    Real.cos_pos_of_mem_Ioo (by have := abs_lt.mp habs_theta; constructor <;> linarith)
  have hcos_add_pos : 0 < Real.cos (Real.sqrt 3 / 2 * x + Real.pi / 6) :=
    Real.cos_pos_of_mem_Ioo (by have := abs_lt.mp habs_theta; constructor <;> linarith)
  have h0_eq : coupledBurgersTest31 x 0 =
      2 / Real.sqrt 3 * Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x - Real.pi / 6) := by
    rw [coupledBurgersTest31_apply_zero, Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    field_simp [hsq3_pos.ne']; ring_nf; rw [hsq3_sq]; ring
  have h1_eq : coupledBurgersTest31 x 1 =
      2 / Real.sqrt 3 * Real.exp (5 * x / 2) * Real.cos (Real.sqrt 3 / 2 * x + Real.pi / 6) := by
    rw [coupledBurgersTest31_apply_one, Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    field_simp [hsq3_pos.ne']; ring_nf; rw [hsq3_sq]; ring
  rw [h0_eq, h1_eq]
  exact ⟨mul_pos (mul_pos (div_pos two_pos hsq3_pos) (Real.exp_pos _)) hcos_sub_pos,
    mul_pos (mul_pos (div_pos two_pos hsq3_pos) (Real.exp_pos _)) hcos_add_pos⟩

/-- `coupledBurgersTest31` satisfies `IsBalanceStationaryOn` in `{U | U 0 ≠ 0 ∧ U 1 ≠ 0}` on
`[-1, 1]`. -/
theorem coupledBurgersTest31_isBalanceStationaryOn :
    IsBalanceStationaryOn coupledBurgersFlux coupledBurgersSource (fun _ ↦ 1)
      {U : EuclideanSpace ℝ (Fin 2) | U 0 ≠ 0 ∧ U 1 ≠ 0}
      (Set.Icc (-1 : ℝ) 1) coupledBurgersTest31 :=
  coupledBurgersStationary_isBalanceStationaryOn 1 (Real.sqrt 3 / 3) fun _ hx ↦
    ⟨(coupledBurgersTest31_pos_on_Icc hx).1.ne', (coupledBurgersTest31_pos_on_Icc hx).2.ne'⟩

/-- Repaired Step-1 exact stationary profile using the corrected coefficient `5 * u₂ - 4 * u₁` in
`b_i` instead of `5 * u₁ - 4 * u₂`. -/
noncomputable def coupledBurgersStep1Exact (dx : ℝ)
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
  let b := dx / 3 * (3 * (2 * u1 + u2) * dSin + Real.sqrt 3 * (5 * u2 - 4 * u1) * dCos) / denom
  coupledBurgersStationary a b x

theorem coupledBurgersStep1Exact_def (dx : ℝ)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) (x : ℝ) :
    coupledBurgersStep1Exact dx Ubar i x =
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
          Real.sqrt 3 * (5 * Ubar i 1 - 4 * Ubar i 0) * dCos) / denom) x := rfl

/-- Strict positivity of the Step-1 denominator factor
`exp (5 * dx) + 1 - 2 * exp (5 * dx / 2) * cos (√3 / 2 * dx)` for every `dx > 0`. -/
theorem coupledBurgersStep1Denom_pos {dx : ℝ} (hdx : 0 < dx) :
    0 < Real.exp (5 * dx) + 1 - 2 * Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * dx) := by
  have hcos : Real.cos (Real.sqrt 3 / 2 * dx) ≤ 1 := Real.cos_le_one _
  have hexp_sq : Real.exp (5 * dx) = Real.exp (5 * dx / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hgt1 : 1 < Real.exp (5 * dx / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  nlinarith [sq_pos_of_pos (sub_pos.mpr hgt1), Real.exp_pos (5 * dx / 2)]

/-- Exact cell-average recovery for the repaired Step-1 formula `coupledBurgersStep1Exact` on
every cell `i` and every `dx > 0`. -/
theorem coupledBurgersStep1Exact_cellAverageInt {dx : ℝ} (hdx : 0 < dx)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) :
    cellAverageInt dx (coupledBurgersStep1Exact dx Ubar i) i = Ubar i := by
  let xL := cellLeftEdge dx i; let xR := cellRightEdge dx i
  let D := Real.exp (5 * dx) + 1 - 2 * Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * dx)
  have hD_ne : D ≠ 0 := (coupledBurgersStep1Denom_pos hdx).ne'
  have hexpL_ne : Real.exp (5 * xL / 2) ≠ 0 := (Real.exp_pos _).ne'
  let p := Real.exp (5 * dx / 2) * Real.cos (Real.sqrt 3 / 2 * xR) -
    Real.cos (Real.sqrt 3 / 2 * xL)
  let q := Real.exp (5 * dx / 2) * Real.sin (Real.sqrt 3 / 2 * xR) -
    Real.sin (Real.sqrt 3 / 2 * xL)
  let a := dx / 3 * (Real.sqrt 3 * (4 * Ubar i 0 - 5 * Ubar i 1) * q +
    3 * (2 * Ubar i 0 + Ubar i 1) * p) / (Real.exp (5 * xL / 2) * D)
  let b := dx / 3 * (3 * (2 * Ubar i 0 + Ubar i 1) * q +
    Real.sqrt 3 * (5 * Ubar i 1 - 4 * Ubar i 0) * p) / (Real.exp (5 * xL / 2) * D)
  have hU_eq : coupledBurgersStep1Exact dx Ubar i = coupledBurgersStationary a b := by
    ext x k; rfl
  have hderiv : ∀ x ∈ Set.uIcc xL xR, HasDerivAt (coupledBurgersStationary a b)
      (coupledBurgersMatrix.toEuclideanLin (coupledBurgersStationary a b x)) x := fun x _ ↦
    hasDerivAt_coupledBurgersStationary a b x
  have hcont : Continuous (coupledBurgersStationary a b) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_coupledBurgersStationary a b x).continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((coupledBurgersMatrix.toEuclideanLin.toContinuousLinearMap.continuous.comp
      hcont).intervalIntegrable xL xR)
  have hcomm :
      coupledBurgersMatrix.toEuclideanLin (∫ x in xL..xR, coupledBurgersStationary a b x) =
        ∫ x in xL..xR, coupledBurgersMatrix.toEuclideanLin (coupledBurgersStationary a b x) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      ((coupledBurgersMatrix.toEuclideanLin.toContinuousLinearMap).intervalIntegral_comp_comm
        (hcont.intervalIntegrable xL xR)).symm
  have hxR_eq : xR = xL + dx := by linarith [cellRightEdge_sub_cellLeftEdge dx i]
  have hexpR : Real.exp (5 * xR / 2) = Real.exp (5 * xL / 2) * Real.exp (5 * dx / 2) := by
    rw [hxR_eq, ← Real.exp_add]; congr 1; ring
  have hpq : p ^ 2 + q ^ 2 = D := by
    have hcos_diff : Real.cos (Real.sqrt 3 / 2 * dx) =
        Real.cos (Real.sqrt 3 / 2 * xR) * Real.cos (Real.sqrt 3 / 2 * xL) +
          Real.sin (Real.sqrt 3 / 2 * xR) * Real.sin (Real.sqrt 3 / 2 * xL) := by
      rw [show Real.sqrt 3 / 2 * dx = Real.sqrt 3 / 2 * xR - Real.sqrt 3 / 2 * xL by
        rw [hxR_eq]; ring, Real.cos_sub]
    have hexp_sq : Real.exp (5 * dx) = Real.exp (5 * dx / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    dsimp only [p, q, D]; rw [hexp_sq, hcos_diff]
    linear_combination Real.exp (5 * dx / 2) ^ 2 *
      (Real.sin_sq_add_cos_sq (Real.sqrt 3 / 2 * xR)) +
      (Real.sin_sq_add_cos_sq (Real.sqrt 3 / 2 * xL))
  have hDp : D = p ^ 2 + q ^ 2 := hpq.symm
  have hpq_ne : p ^ 2 + q ^ 2 ≠ 0 := by rw [← hDp]; exact hD_ne
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff_eq : coupledBurgersStationary a b xR - coupledBurgersStationary a b xL =
      dx • coupledBurgersMatrix.toEuclideanLin (Ubar i) := by
    rw [PiLp.ext_iff, Fin.forall_fin_two]; constructor
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        coupledBurgersStationary_apply_zero, toEuclideanLin_coupledBurgersMatrix_zero, hexpR]
      have hLHS :
          (a * (Real.exp (5 * xL / 2) * Real.exp (5 * dx / 2)) * Real.cos (Real.sqrt 3 / 2 * xR) +
            b * (Real.exp (5 * xL / 2) * Real.exp (5 * dx / 2)) *
              Real.sin (Real.sqrt 3 / 2 * xR)) -
          (a * Real.exp (5 * xL / 2) * Real.cos (Real.sqrt 3 / 2 * xL) +
            b * Real.exp (5 * xL / 2) * Real.sin (Real.sqrt 3 / 2 * xL)) =
          Real.exp (5 * xL / 2) * (a * p + b * q) := by dsimp only [p, q]; ring
      rw [hLHS]; dsimp only [a, b]; rw [hDp]; field_simp [hexpL_ne, hpq_ne]; ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        coupledBurgersStationary_apply_one, toEuclideanLin_coupledBurgersMatrix_one, hexpR]
      have hLHS :
          ((a / 2 + Real.sqrt 3 / 2 * b) * (Real.exp (5 * xL / 2) * Real.exp (5 * dx / 2)) *
              Real.cos (Real.sqrt 3 / 2 * xR) +
            (-(Real.sqrt 3 / 2) * a + b / 2) * (Real.exp (5 * xL / 2) * Real.exp (5 * dx / 2)) *
              Real.sin (Real.sqrt 3 / 2 * xR)) -
          ((a / 2 + Real.sqrt 3 / 2 * b) * Real.exp (5 * xL / 2) *
              Real.cos (Real.sqrt 3 / 2 * xL) +
            (-(Real.sqrt 3 / 2) * a + b / 2) * Real.exp (5 * xL / 2) *
              Real.sin (Real.sqrt 3 / 2 * xL)) =
          Real.exp (5 * xL / 2) *
            ((a / 2 + Real.sqrt 3 / 2 * b) * p + (-(Real.sqrt 3 / 2) * a + b / 2) * q) := by
        dsimp only [p, q]; ring
      rw [hLHS]; dsimp only [a, b]; rw [hDp]
      field_simp [hexpL_ne, hpq_ne]; ring_nf; rw [hsq3]; ring
  have hM_eq : coupledBurgersMatrix.toEuclideanLin (∫ x in xL..xR, coupledBurgersStationary a b x) =
      coupledBurgersMatrix.toEuclideanLin (dx • Ubar i) := by
    rw [hcomm, hftc, hdiff_eq, map_smul]
  have hM_inj : Function.Injective coupledBurgersMatrix.toEuclideanLin := by
    intro v1 v2 hv
    have hv' := sub_eq_zero.mpr hv; rw [← map_sub] at hv'
    have hmul : coupledBurgersMatrix *ᵥ (v1 - v2).ofLp = 0 := congrArg WithLp.ofLp hv'
    by_contra hne
    have hdet0 : coupledBurgersMatrix.det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨(v1 - v2).ofLp, by
        intro hz; apply hne; ext k
        have hk := congrFun hz k
        simp only [PiLp.sub_apply, Pi.zero_apply] at hk
        exact sub_eq_zero.mp hk, hmul⟩
    rw [coupledBurgersMatrix_det] at hdet0; norm_num at hdet0
  have hint_eq : ∫ x in xL..xR, coupledBurgersStationary a b x = dx • Ubar i := hM_inj hM_eq
  rw [hU_eq, cellAverageInt_def]
  change dx⁻¹ • ∫ x in xL..xR, coupledBurgersStationary a b x = Ubar i
  rw [hint_eq, smul_smul, inv_mul_cancel₀ hdx.ne', one_smul]

/-- For every `dx`, `Ubar`, and `i`, `coupledBurgersStep1Exact dx Ubar i` is a global stationary
balance-law solution on `Set.univ`. -/
theorem coupledBurgersStep1Exact_isBalanceStationary (dx : ℝ)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) :
    IsBalanceStationary coupledBurgersFlux coupledBurgersSource (fun _ ↦ 1) Set.univ
      (coupledBurgersStep1Exact dx Ubar i) :=
  coupledBurgersStationary_isBalanceStationary_univ _ _

private lemma linearField_regularity {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (dx : ℝ) :
    let G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun _ U ↦ M.toEuclideanLin U
    ContinuousOn (uncurry G) (Set.Icc 0 dx ×ˢ Set.univ) ∧
    (∀ τ ∈ Set.Icc 0 dx, ContDiff ℝ 1 (G τ)) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Set.Icc 0 dx ×ˢ Set.univ) ∧
    (∀ τ ∈ Set.Icc 0 dx, ∀ x y,
      ‖G τ x - G τ y‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖x - y‖) := by
  let L := M.toEuclideanLin.toContinuousLinearMap
  refine ⟨(L.continuous.comp continuous_snd).continuousOn, fun _ _ ↦ L.contDiff, ?_,
    fun _ _ x y ↦ by
      change ‖L x - L y‖ ≤ ‖L‖ * ‖x - y‖
      rw [← map_sub]; exact L.le_opNorm (x - y)⟩
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      fderiv ℝ ((fun _ U ↦ M.toEuclideanLin U) p.1) p.2) = fun _ ↦ L := by
    ext p v i; change (fderiv ℝ L p.2 v) i = (L v) i; rw [L.fderiv]
  rw [hfun]; exact continuousOn_const

private noncomputable def linearControlFunctionalCLM {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {dx : ℝ} (hdx : 0 < dx) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  let G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun _ U ↦ M.toEuclideanLin U
  have hreg := linearField_regularity M dx
  have hF_add : ∀ U₀ V₀ : EuclideanSpace ℝ (Fin N),
      controlFunctional G dx (U₀ + V₀) = controlFunctional G dx U₀ + controlFunctional G dx V₀ := by
    intro U₀ V₀
    have hflow : ∀ x ∈ Set.Icc 0 dx,
        controlFlow G dx (U₀ + V₀) x = controlFlow G dx U₀ x + controlFlow G dx V₀ x := fun x hx ↦
      (eqOn_controlFlow_of_hasDerivAt hdx.le hreg.1 hreg.2.2.2
        ((continuousOn_controlFlow hdx.le hreg.1 hreg.2.2.2 U₀).add
          (continuousOn_controlFlow hdx.le hreg.1 hreg.2.2.2 V₀))
        (by dsimp; rw [controlFlow_zero _ hdx.le, controlFlow_zero _ hdx.le]) (fun τ hτ ↦
          ((hasDerivAt_controlFlow hdx.le hreg.1 hreg.2.2.2 U₀ hτ).add
            (hasDerivAt_controlFlow hdx.le hreg.1 hreg.2.2.2 V₀ hτ)).congr_deriv
              (by simp [map_add])) hx).symm
    rw [controlFunctional_apply, controlFunctional_apply, controlFunctional_apply, ← smul_add]
    congr 1
    rw [intervalIntegral.integral_congr fun x hx ↦ hflow x (by rwa [← Set.uIcc_of_le hdx.le]),
      intervalIntegral.integral_add
        ((continuousOn_controlFlow hdx.le hreg.1 hreg.2.2.2 U₀).intervalIntegrable_of_Icc hdx.le)
        ((continuousOn_controlFlow hdx.le hreg.1 hreg.2.2.2 V₀).intervalIntegrable_of_Icc hdx.le)]
  have hF_smul : ∀ (c : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)),
      controlFunctional G dx (c • U₀) = c • controlFunctional G dx U₀ := by
    intro c U₀
    have hflow : ∀ x ∈ Set.Icc 0 dx,
        controlFlow G dx (c • U₀) x = c • controlFlow G dx U₀ x := fun x hx ↦
      (eqOn_controlFlow_of_hasDerivAt hdx.le hreg.1 hreg.2.2.2
        ((continuousOn_controlFlow hdx.le hreg.1 hreg.2.2.2 U₀).const_smul c)
        (by dsimp; rw [controlFlow_zero _ hdx.le]) (fun τ hτ ↦
          ((hasDerivAt_controlFlow hdx.le hreg.1 hreg.2.2.2 U₀ hτ).const_smul c).congr_deriv
            (by simp [map_smul])) hx).symm
    rw [controlFunctional_apply, controlFunctional_apply, smul_comm]
    congr 1
    rw [intervalIntegral.integral_congr fun x hx ↦ hflow x (by rwa [← Set.uIcc_of_le hdx.le]),
      intervalIntegral.integral_smul]
  ({ toFun := controlFunctional G dx, map_add' := hF_add, map_smul' := hF_smul } :
      EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).toContinuousLinearMap

private lemma linearControlFunctionalCLM_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {dx : ℝ} (hdx : 0 < dx) (U₀ : EuclideanSpace ℝ (Fin N)) :
    linearControlFunctionalCLM M hdx U₀ =
      controlFunctional (fun _ U ↦ M.toEuclideanLin U) dx U₀ := rfl

private lemma linearControlFunctionalCLM_eq_adjoint {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {dx : ℝ} (hdx : 0 < dx) (W : EuclideanSpace ℝ (Fin N)) :
    linearControlFunctionalCLM M hdx = dx⁻¹ • (Matrix.toEuclideanLin
      (adjointMatrix (fun _ U ↦ M.toEuclideanLin U) dx W hdx.le 0)ᵀ).toContinuousLinearMap := by
  have hreg := linearField_regularity M dx
  exact (linearControlFunctionalCLM M hdx).hasFDerivAt.unique
    (hasFDerivAt_controlFunctional hdx hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 W)

/-- **General linear autonomous 1-step Newton convergence** (`lines 1232, 1931`): for any
matrix `M : Matrix (Fin N) (Fin N) ℝ`, `dx > 0`, and target `W`, if
`(adjointMatrix (fun _ U ↦ M.toEuclideanLin U) dx W hdx.le 0).det ≠ 0`, then Newton's method
converges in a single iteration:
`controlFunctional (fun _ U ↦ M.toEuclideanLin U) dx (newtonControlIterate ... W 1) = W`. -/
theorem newtonControlIterate_linear_one {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {dx : ℝ} (hdx : 0 < dx) (W : EuclideanSpace ℝ (Fin N))
    (hdet : (adjointMatrix (fun _ U ↦ M.toEuclideanLin U) dx W hdx.le 0).det ≠ 0) :
    controlFunctional (fun _ U ↦ M.toEuclideanLin U) dx
      (newtonControlIterate (fun _ U ↦ M.toEuclideanLin U) dx hdx.le W 1) = W := by
  let G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun _ U ↦ M.toEuclideanLin U
  have hF_eq := linearControlFunctionalCLM_eq_adjoint M hdx W
  have hlin_sys := newtonControlStep_linearSystem G dx hdx.le W W hdet
  have hU1_eq : newtonControlIterate G dx hdx.le W 1 = newtonControlStep G dx hdx.le W W := by
    rw [newtonControlIterate_succ, newtonControlIterate_zero]
  have hLambda_eq : ∀ V : EuclideanSpace ℝ (Fin N),
      Matrix.toEuclideanLin (adjointMatrix G dx W hdx.le 0)ᵀ V =
        dx • controlFunctional G dx V := fun V ↦ by
    have hV := congrArg (fun T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ T V)
      hF_eq
    change controlFunctional G dx V =
      dx⁻¹ • Matrix.toEuclideanLin (adjointMatrix G dx W hdx.le 0)ᵀ V at hV
    rw [hV, smul_smul, mul_inv_cancel₀ hdx.ne', one_smul]
  rw [hLambda_eq (W - newtonControlStep G dx hdx.le W W)] at hlin_sys
  have hcancel := smul_right_injective (EuclideanSpace ℝ (Fin N)) hdx.ne' hlin_sys
  have hsub : controlFunctional G dx (W - newtonControlStep G dx hdx.le W W) =
      controlFunctional G dx W - controlFunctional G dx (newtonControlStep G dx hdx.le W W) := by
    rw [← linearControlFunctionalCLM_apply M hdx, ← linearControlFunctionalCLM_apply M hdx,
      ← linearControlFunctionalCLM_apply M hdx, map_sub]
  rw [hsub] at hcancel
  rw [hU1_eq]
  exact sub_right_inj.mp hcancel

/-- Non-singularity of the adjoint matrix at `x = 0` for `coupledBurgersMatrix` for **every**
`dx > 0` and every `W : EuclideanSpace ℝ (Fin 2)`. -/
theorem adjointMatrix_coupledBurgers_det_ne_zero {dx : ℝ} (hdx : 0 < dx)
    (W : EuclideanSpace ℝ (Fin 2)) :
    (adjointMatrix (fun _ U ↦ coupledBurgersMatrix.toEuclideanLin U) dx W hdx.le 0).det ≠ 0 := by
  let G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ U ↦ coupledBurgersMatrix.toEuclideanLin U
  have hreg := linearField_regularity coupledBurgersMatrix dx
  have hF_eq := linearControlFunctionalCLM_eq_adjoint coupledBurgersMatrix hdx W
  intro hdet0
  have hdetT0 : (adjointMatrix G dx W hdx.le 0)ᵀ.det = 0 := by
    simpa [Matrix.det_transpose] using hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0
  let V : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
  have hV_ne : V ≠ 0 := fun hz ↦ hv_ne (funext fun k ↦ congrFun (congrArg WithLp.ofLp hz) k)
  have hLambdaV : Matrix.toEuclideanLin (adjointMatrix G dx W hdx.le 0)ᵀ V = 0 := by
    ext k; exact congrFun hv_mul k
  have hFV : linearControlFunctionalCLM coupledBurgersMatrix hdx V = 0 := by
    have hV := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ T V)
      hF_eq
    simpa [hLambdaV, G] using hV
  have hint0 : ∫ x in (0 : ℝ)..dx, controlFlow G dx V x = 0 := by
    rw [linearControlFunctionalCLM_apply, controlFunctional_apply] at hFV
    exact (smul_eq_zero.mp hFV).resolve_left (inv_ne_zero hdx.ne')
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := controlFlow G dx V
  have hγ_cont : ContinuousOn γ (Set.Icc 0 dx) :=
    continuousOn_controlFlow hdx.le hreg.1 hreg.2.2.2 V
  let L := coupledBurgersMatrix.toEuclideanLin.toContinuousLinearMap
  have hL_int : L (∫ x in (0 : ℝ)..dx, γ x) = ∫ x in (0 : ℝ)..dx, L (γ x) :=
    (L.intervalIntegral_comp_comm (hγ_cont.intervalIntegrable_of_Icc hdx.le)).symm
  have hftc : ∫ x in (0 : ℝ)..dx, L (γ x) = γ dx - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hdx.le hγ_cont
      (fun x hx ↦ hasDerivAt_controlFlow hdx.le hreg.1 hreg.2.2.2 V hx)
      ((L.continuous.comp_continuousOn hγ_cont).intervalIntegrable_of_Icc hdx.le)
  rw [hint0, map_zero] at hL_int
  have hγ_end : γ dx = γ 0 := sub_eq_zero.mp (hL_int.trans hftc).symm
  let φ : ℝ → ℝ := fun x ↦ ⟪γ x, γ x⟫_ℝ
  have hφ_deriv : ∀ x ∈ Set.Ioo 0 dx,
      HasDerivAt φ (2 * (2 * γ x 0 ^ 2 + 3 * γ x 1 ^ 2)) x := fun x hx ↦ by
    have hnorm := (hasDerivAt_controlFlow hdx.le hreg.1 hreg.2.2.2 V hx).inner ℝ
      (hasDerivAt_controlFlow hdx.le hreg.1 hreg.2.2.2 V hx)
    refine hnorm.congr_deriv ?_
    change ⟪γ x, coupledBurgersMatrix.toEuclideanLin (γ x)⟫_ℝ +
        ⟪coupledBurgersMatrix.toEuclideanLin (γ x), γ x⟫_ℝ =
      2 * (2 * γ x 0 ^ 2 + 3 * γ x 1 ^ 2)
    rw [real_inner_comm (coupledBurgersMatrix.toEuclideanLin (γ x)) (γ x),
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin_coupledBurgersMatrix_zero,
      toEuclideanLin_coupledBurgersMatrix_one]
    ring
  have hφ_nonneg_deriv : ContinuousOn (fun x ↦ 2 * (2 * γ x 0 ^ 2 + 3 * γ x 1 ^ 2))
      (Set.Icc 0 dx) := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
    have hc0 : ContinuousOn (fun x ↦ γ x 0) (Set.Icc 0 dx) :=
      p0.continuous.comp_continuousOn hγ_cont
    have hc1 : ContinuousOn (fun x ↦ γ x 1) (Set.Icc 0 dx) :=
      p1.continuous.comp_continuousOn hγ_cont
    fun_prop
  have hφ_int : ∫ x in (0 : ℝ)..dx, 2 * (2 * γ x 0 ^ 2 + 3 * γ x 1 ^ 2) = φ dx - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hdx.le (hγ_cont.inner hγ_cont) hφ_deriv
      (hφ_nonneg_deriv.intervalIntegrable_of_Icc hdx.le)
  have hφ_zero : ∫ x in (0 : ℝ)..dx, 2 * (2 * γ x 0 ^ 2 + 3 * γ x 1 ^ 2) = 0 := by
    rw [hφ_int, show φ dx = φ 0 by simp [φ, hγ_end], sub_self]
  have h0_le : 2 * (2 * V 0 ^ 2 + 3 * V 1 ^ 2) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hdx
      continuousOn_const hφ_nonneg_deriv (fun _ _ ↦ by positivity)
      ⟨0, ⟨le_rfl, hdx.le⟩, by simpa [γ, controlFlow_zero G hdx.le V] using hpos⟩
    simp only [intervalIntegral.integral_zero] at hlt
    linarith
  have hV0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1)]
  have hV1 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1)]
  apply hV_ne; ext k; fin_cases k <;> simp [hV0, hV1]

/-- Exact 1-step Newton convergence (`line 1931`) for `coupledBurgersMatrix` for **every** `dx > 0`
and every `W : EuclideanSpace ℝ (Fin 2)`. -/
theorem newtonControlIterate_coupledBurgers_one {dx : ℝ} (hdx : 0 < dx)
    (W : EuclideanSpace ℝ (Fin 2)) :
    controlFunctional (fun _ U ↦ coupledBurgersMatrix.toEuclideanLin U) dx
      (newtonControlIterate (fun _ U ↦ coupledBurgersMatrix.toEuclideanLin U) dx hdx.le W 1) =
      W :=
  newtonControlIterate_linear_one coupledBurgersMatrix hdx W
    (adjointMatrix_coupledBurgers_det_ne_zero hdx W)

end Problem3

end Papers.arxiv_2505_02047
