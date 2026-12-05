module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhua Hu, Daniel Appelö, and Yingda Cheng,
   "Arbitrary High Order Low-rank Completely Positive and Trace Preserving (CPTP) Schemes for
   Lindblad Equations with Time-dependent Hamiltonian", arXiv:2511.12012 (v1),
   https://arxiv.org/abs/2511.12012. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2511_12012.LindbladDuhamel
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.Quadrature.RadauUnitRule

/-!
# Nested Picard Iterative (NPI) CPTP Schemes, Gaussian Quadratures, and Flow Approximations

This module formalizes Section 2.1, Section 2.2, and Section 2.3 of Hu, Appelö, and Cheng
(`arXiv:2511.12012v1`):

1. **General Nested Picard Iterative (NPI) schemes (`Section 2.1`)**: we define uniform time-mesh
   points `uniformGridPoint`, the multi-stage NPI update `npiStageUpdate` parameterized by a
   canonical unit-interval quadrature rule `Quadrature.UnitRule Nq`, its bridge to
   `Quadrature.UnitRule.evalInterval` (`npiStageUpdate_eq_add_evalInterval`,
   `npiStageUpdate_of_fun_eq_add_evalInterval`), and the composite single-step linear superoperator
   `npiStepSuperop`. We prove that for every $\Delta t \ge 0$, every quadrature rule with
   nonnegative weights, and **arbitrary** approximate flow operators (independent of how the
   homogeneous ODE $V'(t) = J(t) V(t)$ is discretized), the NPI step map is in Kraus form
   (`npiStageUpdate_eq_sum_kraus`), is completely positive (`isCompletelyPositive_npiStepSuperop`),
   and becomes completely positive and trace-preserving on nonzero positive semidefinite inputs
   after nonlinear trace renormalization (`isDensityMatrix_traceRenormalize_npiStepSuperop`).
2. **Gaussian quadrature rules and explicit NPI schemes of orders 1–4 (`Section 2.2`)**: we
   identify the five quadrature rules used in the paper with canonical `PaperLib` rules —
   left-endpoint (`leftEndpointQuad := Quadrature.gaussRadauUnitRule 0`), trapezoidal
   (`trapezoidalQuad := Quadrature.gaussLobattoUnitRule 1`), midpoint
   (`midpointQuad := Quadrature.gaussLegendreUnitRule 0`), 2-point Gauss–Radau
   (`gaussRadau3Quad := Quadrature.gaussRadauUnitRule 1`), and 2-point Gauss–Legendre
   (`gaussLegendre4Quad := Quadrature.gaussLegendreUnitRule 1`) — record their explicit nodes,
   weights, positivity (`IsPositive`), unit-interval membership (`IsInUnitInterval`), and polynomial
   exactness (`IsExactOfDegree` of degrees $0, 1, 1, 2, 3$ respectively), define the nested NPI step
   superoperators `npiOrder1Superop`, `npiOrder2TrapSuperop`, `npiOrder2MidSuperop`,
   `npiOrder3RadauSuperop`, and `npiOrder4GaussSuperop`, prove their explicit expanded formulas, and
   establish complete positivity for each scheme.
3. **Explicit and implicit approximate flow operators (`Section 2.3`)**: we formalize Forward Euler
   (`flowForwardEuler`), Explicit Midpoint (`flowExplicitMidpoint`), Kutta's 3rd-order method
   (`flowKuttaRK3`), Classical 4th-order Runge–Kutta (`flowClassicalRK4`), Backward Euler
   (`flowBackwardEuler`), Implicit Midpoint (`flowImplicitMidpoint`), and the 4th-order
   Puzynin–Magnus–Padé implicit scheme (`flowMagnusPade4`), prove the two-stage Magnus linear
   system characterization (`flowMagnusPade4_solves_stages`), and derive all autonomous constant-$J$
   polynomial and rational specializations.

## Main declarations

- `uniformGridPoint`, `npiStageUpdate`, `npiStageUpdate_eq_add_real_smul`,
  `npiStageUpdate_eq_add_evalInterval`, `npiStageUpdate_of_fun_eq_add_evalInterval`,
  `posSemidef_npiStageUpdate`, `npiStageUpdate_eq_sum_kraus`, `npiStepSuperop`,
  `isCompletelyPositive_npiStepSuperop`, `isDensityMatrix_traceRenormalize_npiStepSuperop`
- `leftEndpointQuad`, `trapezoidalQuad`, `midpointQuad`, `gaussRadau3Quad`, `gaussLegendre4Quad`,
  `isPositive_leftEndpointQuad`, `isInUnitInterval_leftEndpointQuad`,
  `isExactOfDegree_leftEndpointQuad`, `isPositive_trapezoidalQuad`,
  `isInUnitInterval_trapezoidalQuad`, `isExactOfDegree_trapezoidalQuad`,
  `isPositive_midpointQuad`, `isInUnitInterval_midpointQuad`, `isExactOfDegree_midpointQuad`,
  `isPositive_gaussRadau3Quad`, `isInUnitInterval_gaussRadau3Quad`,
  `isExactOfDegree_gaussRadau3Quad`, `isPositive_gaussLegendre4Quad`,
  `isInUnitInterval_gaussLegendre4Quad`, `isExactOfDegree_gaussLegendre4Quad`
- `npiOrder1Superop`, `npiOrder2TrapSuperop`, `npiOrder2MidSuperop`, `npiOrder3RadauSuperop`,
  `npiOrder4GaussSuperop`, `isCompletelyPositive_npiOrder1Superop`,
  `isCompletelyPositive_npiOrder2TrapSuperop`, `isCompletelyPositive_npiOrder2MidSuperop`,
  `isCompletelyPositive_npiOrder3RadauSuperop`, `isCompletelyPositive_npiOrder4GaussSuperop`
- `flowForwardEuler`, `flowExplicitMidpoint`, `flowKuttaRK3`, `flowClassicalRK4`,
  `flowBackwardEuler`, `flowImplicitMidpoint`, `magnusPadeCoeff`, `magnusGenerator`,
  `flowMagnusPade4`, `flowMagnusPade4_solves_stages`,
  `flowForwardEuler_const`, `flowExplicitMidpoint_const`, `flowKuttaRK3_const`,
  `flowClassicalRK4_const`, `flowBackwardEuler_const`, `flowImplicitMidpoint_const`,
  `flowMagnusPade4_const`

## Source correspondence

Cites `KrausKing_NestedPicardIteration.tex`:
- Section 2.1 (`\label{sec: NPI}`, `\label{eq:NPI_general}`, lines 104–127): `uniformGridPoint`,
  `npiStageUpdate`, `npiStageUpdate_eq_add_evalInterval`, `posSemidef_npiStageUpdate`,
  `npiStageUpdate_eq_sum_kraus`, `npiStepSuperop`, `isCompletelyPositive_npiStepSuperop`,
  `isDensityMatrix_traceRenormalize_npiStepSuperop`.
- Section 2.2 (`\label{eq:firstordernnpi}`, `\label{eq:npi2}`, `\label{eq:npi3}`, lines 128–166):
  `leftEndpointQuad`, `trapezoidalQuad`, `midpointQuad`, `gaussRadau3Quad`, `gaussLegendre4Quad`,
  `isExactOfDegree_leftEndpointQuad`, `isExactOfDegree_trapezoidalQuad`,
  `isExactOfDegree_midpointQuad`, `isExactOfDegree_gaussRadau3Quad`,
  `isExactOfDegree_gaussLegendre4Quad`, `npiOrder1Superop`, `npiOrder2TrapSuperop`,
  `npiOrder2MidSuperop`, `npiOrder3RadauSuperop`, `npiOrder4GaussSuperop`, and their complete
  positivity theorems.
- Section 2.3 (`\label{sec:flow}`, `\label{eq:fourthorderimf}`, lines 167–209):
  `flowForwardEuler`, `flowExplicitMidpoint`, `flowKuttaRK3`, `flowClassicalRK4`,
  `flowBackwardEuler`, `flowImplicitMidpoint`, `magnusPadeCoeff`, `magnusGenerator`,
  `flowMagnusPade4`, `flowMagnusPade4_solves_stages`, and autonomous specializations.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_12012

/-! ### Section 2.1: Uniform Grids, Positive-Weight Quadratures, and General NPI Step Maps -/

section GeneralNPI

/-- Uniform time-mesh point $t^n = t_0 + n \Delta t$. -/
def uniformGridPoint (t₀ dt : ℝ) (n : ℕ) : ℝ :=
  t₀ + (n : ℝ) * dt

theorem uniformGridPoint_def (t₀ dt : ℝ) (n : ℕ) :
    uniformGridPoint t₀ dt n = t₀ + (n : ℝ) * dt := rfl

@[simp]
theorem uniformGridPoint_zero (t₀ dt : ℝ) :
    uniformGridPoint t₀ dt 0 = t₀ := by
  simp [uniformGridPoint_def]

@[simp]
theorem uniformGridPoint_succ (t₀ dt : ℝ) (n : ℕ) :
    uniformGridPoint t₀ dt (n + 1) = uniformGridPoint t₀ dt n + dt := by
  simp only [uniformGridPoint_def, Nat.cast_add, Nat.cast_one]
  ring

/-- General multi-stage Nested Picard Iterative (NPI) update
$\rho^{n+1, k+1} = U_{\mathrm{hom}} \rho U_{\mathrm{hom}}^* + \Delta t \sum_{j=1}^{N_q} \omega_j
U_{\mathrm{quad}, j} (\mathcal{L}_L \rho_{\mathrm{stage}, j}) U_{\mathrm{quad}, j}^*$. -/
def npiStageUpdate {n ι : Type*} [Fintype n] [Fintype ι] {Nq : ℕ}
    (dt : ℝ) (Q : Quadrature.UnitRule Nq) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    (ρStage : Fin Nq → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  Uhom * ρ * Uhomᴴ +
    (dt : ℂ) • ∑ j : Fin Nq, (Q.weights j : ℂ) •
      (Uquad j * krausJumpMap L (ρStage j) * (Uquad j)ᴴ)

theorem npiStageUpdate_def {n ι : Type*} [Fintype n] [Fintype ι] {Nq : ℕ}
    (dt : ℝ) (Q : Quadrature.UnitRule Nq) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    (ρStage : Fin Nq → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    npiStageUpdate dt Q L Uhom Uquad ρStage ρ =
      Uhom * ρ * Uhomᴴ +
        (dt : ℂ) • ∑ j : Fin Nq, (Q.weights j : ℂ) •
          (Uquad j * krausJumpMap L (ρStage j) * (Uquad j)ᴴ) := rfl

private theorem real_smul_eq_complex_smul {n : Type*} (r : ℝ) (M : Matrix n n ℂ) :
    r • M = (r : ℂ) • M := by
  ext a b
  simp [Complex.real_smul]

/-- Real-scalar form of `npiStageUpdate`, aligning the quadrature sum with `ℝ`-module scalar
multiplication used by `Quadrature.UnitRule.eval` and `Quadrature.UnitRule.evalInterval`. -/
theorem npiStageUpdate_eq_add_real_smul {n ι : Type*} [Fintype n] [Fintype ι] {Nq : ℕ}
    (dt : ℝ) (Q : Quadrature.UnitRule Nq) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    (ρStage : Fin Nq → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    npiStageUpdate dt Q L Uhom Uquad ρStage ρ =
      Uhom * ρ * Uhomᴴ +
        dt • ∑ j : Fin Nq, Q.weights j •
          (Uquad j * krausJumpMap L (ρStage j) * (Uquad j)ᴴ) := by
  simp only [npiStageUpdate_def, real_smul_eq_complex_smul]

/-- Bridge relating `npiStageUpdate` to `Quadrature.UnitRule.evalInterval` on `[t₀, t₀ + dt]`
for any matrix-valued integrand `g` agreeing with the stage jump terms at the quadrature nodes
`t₀ + dt * Q.nodes j`. -/
theorem npiStageUpdate_eq_add_evalInterval {n ι : Type*} [Fintype n] [Fintype ι] {Nq : ℕ}
    (t₀ dt : ℝ) (Q : Quadrature.UnitRule Nq) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    (ρStage : Fin Nq → Matrix n n ℂ) (ρ : Matrix n n ℂ)
    {g : ℝ → Matrix n n ℂ}
    (hg : ∀ j : Fin Nq,
      g (t₀ + dt * Q.nodes j) = Uquad j * krausJumpMap L (ρStage j) * (Uquad j)ᴴ) :
    npiStageUpdate dt Q L Uhom Uquad ρStage ρ =
      Uhom * ρ * Uhomᴴ + Q.evalInterval t₀ dt g := by
  rw [npiStageUpdate_eq_add_real_smul, Quadrature.UnitRule.evalInterval_apply]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hg j]

/-- Direct `Quadrature.UnitRule.evalInterval` specialization of `npiStageUpdate` when the stage
flow operators and intermediate densities are sampled from functions on `[t₀, t₀ + dt]`. -/
theorem npiStageUpdate_of_fun_eq_add_evalInterval {n ι : Type*} [Fintype n] [Fintype ι] {Nq : ℕ}
    (t₀ dt : ℝ) (Q : Quadrature.UnitRule Nq) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (UquadFun ρFun : ℝ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    npiStageUpdate dt Q L Uhom
        (fun j ↦ UquadFun (t₀ + dt * Q.nodes j))
        (fun j ↦ ρFun (t₀ + dt * Q.nodes j)) ρ =
      Uhom * ρ * Uhomᴴ +
        Q.evalInterval t₀ dt (fun s ↦ UquadFun s * krausJumpMap L (ρFun s) * (UquadFun s)ᴴ) :=
  npiStageUpdate_eq_add_evalInterval t₀ dt Q L Uhom _ _ ρ fun _ ↦ rfl

/-- **Kraus-sum decomposition of the NPI update**: for $\Delta t \ge 0$ and nonnegative weights
$\omega_j \ge 0$, the NPI update splits explicitly into positive-weight Kraus conjugates with
effective jump operators $\sqrt{\Delta t \, \omega_j}\, U_{\mathrm{quad}, j} L_\alpha$. -/
theorem npiStageUpdate_eq_sum_kraus {n ι : Type*} [Fintype n] [Fintype ι] {Nq : ℕ}
    {dt : ℝ} (hdt : 0 ≤ dt) (Q : Quadrature.UnitRule Nq)
    (hQ : ∀ j : Fin Nq, 0 ≤ Q.weights j) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    (ρStage : Fin Nq → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    npiStageUpdate dt Q L Uhom Uquad ρStage ρ =
      Uhom * ρ * Uhomᴴ +
        ∑ j : Fin Nq, ∑ α : ι,
          (Real.sqrt (dt * Q.weights j) • (Uquad j * L α)) * ρStage j *
            (Real.sqrt (dt * Q.weights j) • (Uquad j * L α))ᴴ := by
  rw [npiStageUpdate_def, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : 0 ≤ dt * Q.weights j := mul_nonneg hdt (hQ j)
  have hsq : ((Real.sqrt (dt * Q.weights j) : ℝ) : ℂ) *
      star ((Real.sqrt (dt * Q.weights j) : ℝ) : ℂ) = ((dt * Q.weights j : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hw]
  rw [krausJumpMap_apply, Finset.mul_sum, Finset.sum_mul, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [real_smul_eq_complex_smul, conjTranspose_smul, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc, ← mul_smul, mul_comm (star ((Real.sqrt (dt * Q.weights j) : ℝ) : ℂ)), hsq,
    Complex.ofReal_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The NPI stage update preserves positive semidefiniteness for any $\Delta t \ge 0$ and any
quadrature rule with nonnegative weights, independently of how the flow operators
$U_{\mathrm{hom}}$ and $U_{\mathrm{quad}, j}$ are chosen. -/
theorem posSemidef_npiStageUpdate {n ι : Type*} [Fintype n] [Fintype ι] {Nq : ℕ}
    {dt : ℝ} (hdt : 0 ≤ dt) (Q : Quadrature.UnitRule Nq)
    (hQ : ∀ j : Fin Nq, 0 ≤ Q.weights j) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    {ρStage : Fin Nq → Matrix n n ℂ} (hStage : ∀ j, (ρStage j).PosSemidef)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (npiStageUpdate dt Q L Uhom Uquad ρStage ρ).PosSemidef := by
  rw [npiStageUpdate_eq_sum_kraus hdt Q hQ]
  refine (hρ.mul_mul_conjTranspose_same Uhom).add ?_
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun j _ ↦ ?_
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun α _ ↦ (hStage j).mul_mul_conjTranspose_same _

/-- Composite single-step NPI linear superoperator $\rho^n \mapsto \rho^{n+1, k+1}$ obtained when
each intermediate stage $\rho^{n+c_j, k}$ is produced by a linear superoperator $\Psi_j(\rho^n)$. -/
def npiStepSuperop {n ι : Type*} [Fintype n] [Fintype ι] {Nq : ℕ}
    (dt : ℝ) (Q : Quadrature.UnitRule Nq) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    (Ψ : Fin Nq → Module.End ℂ (Matrix n n ℂ)) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := npiStageUpdate dt Q L Uhom Uquad (fun j ↦ Ψ j ρ) ρ
  map_add' ρ₁ ρ₂ := by
    simp only [npiStageUpdate_def, map_add, Matrix.mul_add, Matrix.add_mul, smul_add,
      Finset.sum_add_distrib]
    abel
  map_smul' c ρ := by
    simp only [npiStageUpdate_def, map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
      smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm (Q.weights j : ℂ) c, smul_comm (dt : ℂ) c]

theorem npiStepSuperop_apply {n ι : Type*} [Fintype n] [Fintype ι] {Nq : ℕ}
    (dt : ℝ) (Q : Quadrature.UnitRule Nq) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    (Ψ : Fin Nq → Module.End ℂ (Matrix n n ℂ)) (ρ : Matrix n n ℂ) :
    npiStepSuperop dt Q L Uhom Uquad Ψ ρ =
      npiStageUpdate dt Q L Uhom Uquad (fun j ↦ Ψ j ρ) ρ := rfl

private def singleConjLinearMap {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := A * ρ * Aᴴ
  map_add' ρ₁ ρ₂ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp [Matrix.mul_smul, Matrix.smul_mul]

private theorem isCompletelyPositive_singleConjLinearMap {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) :
    IsCompletelyPositive (singleConjLinearMap A) :=
  isCompletelyPositive_of_eq_sum_mul_conjTranspose (fun _ : Unit ↦ A) fun ρ ↦ by
    simp [singleConjLinearMap]

/-- **Complete Positivity of Nested Picard Iterative (NPI) Schemes**: for any $\Delta t \ge 0$, any
quadrature rule with nonnegative weights, any completely positive stage maps $\Psi_j$, and
**arbitrary** approximate flow operators $U_{\mathrm{hom}}, U_{\mathrm{quad}, j}$ (independent of
the ODE flow solver), the composite NPI step superoperator is completely positive. -/
theorem isCompletelyPositive_npiStepSuperop {n ι : Type*} [Fintype n] [Fintype ι] {Nq : ℕ}
    {dt : ℝ} (hdt : 0 ≤ dt) (Q : Quadrature.UnitRule Nq)
    (hQ : ∀ j : Fin Nq, 0 ≤ Q.weights j) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    {Ψ : Fin Nq → Module.End ℂ (Matrix n n ℂ)}
    (hΨ : ∀ j : Fin Nq, IsCompletelyPositive (Ψ j)) :
    IsCompletelyPositive (npiStepSuperop dt Q L Uhom Uquad Ψ) := by
  have heq : npiStepSuperop dt Q L Uhom Uquad Ψ =
      singleConjLinearMap Uhom +
        ∑ j : Fin Nq, (dt * Q.weights j) •
          ((singleConjLinearMap (Uquad j) ∘ₗ krausJumpMap L) ∘ₗ Ψ j) := by
    ext ρ a b
    rw [npiStepSuperop_apply]
    simp only [npiStageUpdate_def, singleConjLinearMap, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_comp, Function.comp_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Finset.smul_sum, real_smul_eq_complex_smul, Complex.ofReal_mul,
      smul_smul]
  rw [heq]
  refine (isCompletelyPositive_singleConjLinearMap Uhom).add ?_
  refine Finset.sum_induction _ IsCompletelyPositive (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    isCompletelyPositive_zero fun j _ ↦ ?_
  exact (((isCompletelyPositive_singleConjLinearMap (Uquad j)).comp
    (isCompletelyPositive_krausJumpMap L)).comp (hΨ j)).smul
      (mul_nonneg hdt (hQ j))

/-- **CPTP property under nonlinear trace renormalization**: applying `traceRenormalize` after
any nonzero completely positive NPI step produces a valid quantum density matrix. -/
theorem isDensityMatrix_traceRenormalize_npiStepSuperop {n ι : Type*} [Fintype n] [Fintype ι]
    {Nq : ℕ} {dt : ℝ} (hdt : 0 ≤ dt) (Q : Quadrature.UnitRule Nq)
    (hQ : ∀ j : Fin Nq, 0 ≤ Q.weights j) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    {Ψ : Fin Nq → Module.End ℂ (Matrix n n ℂ)}
    (hΨ : ∀ j : Fin Nq, IsCompletelyPositive (Ψ j))
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hne : npiStepSuperop dt Q L Uhom Uquad Ψ ρ ≠ 0) :
    (traceRenormalize (npiStepSuperop dt Q L Uhom Uquad Ψ ρ)).IsDensityMatrix :=
  isDensityMatrix_traceRenormalize
    ((isCompletelyPositive_npiStepSuperop hdt Q hQ L Uhom Uquad hΨ).posSemidef hρ) hne

end GeneralNPI

/-! ### Section 2.2: Gaussian Quadrature Rules and Explicit NPI Schemes of Orders 1–4 -/

section GaussianNPISchemes

/-- 1-point left-endpoint quadrature rule on $[0, 1]$ ($c_1 = 0$, $\omega_1 = 1$), defined as the
1-point left Gauss–Radau rule `Quadrature.gaussRadauUnitRule 0`. -/
def leftEndpointQuad : Quadrature.UnitRule 1 :=
  Quadrature.gaussRadauUnitRule 0

theorem leftEndpointQuad_def :
    leftEndpointQuad = Quadrature.gaussRadauUnitRule 0 := rfl

theorem leftEndpointQuad_eq :
    leftEndpointQuad = ⟨![(0 : ℝ)], ![(1 : ℝ)]⟩ :=
  Quadrature.gaussRadauUnitRule_zero

@[simp]
theorem leftEndpointQuad_nodes (j : Fin 1) : leftEndpointQuad.nodes j = 0 := by
  fin_cases j
  exact Quadrature.gaussRadauUnitRule_zero_nodes_zero

@[simp]
theorem leftEndpointQuad_weights (j : Fin 1) : leftEndpointQuad.weights j = 1 := by
  fin_cases j
  exact Quadrature.gaussRadauUnitRule_zero_weights_zero

/-- Positivity of the 1-point left-endpoint quadrature weights. -/
theorem isPositive_leftEndpointQuad : leftEndpointQuad.IsPositive :=
  Quadrature.isPositive_gaussRadauUnitRule 0

/-- Unit-interval membership of the 1-point left-endpoint quadrature node. -/
theorem isInUnitInterval_leftEndpointQuad : leftEndpointQuad.IsInUnitInterval :=
  Quadrature.isInUnitInterval_gaussRadauUnitRule 0

/-- Left-endpoint quadrature integrates polynomials of degree $\le 0$ on $[0, 1]$ exactly. -/
theorem isExactOfDegree_leftEndpointQuad : leftEndpointQuad.IsExactOfDegree 0 :=
  Quadrature.isExactOfDegree_gaussRadauUnitRule 0

/-- 2-point trapezoidal quadrature rule on $[0, 1]$ ($c = (0, 1)$, $\omega = (1/2, 1/2)$), defined
as the 2-point Gauss–Lobatto rule `Quadrature.gaussLobattoUnitRule 1`. -/
def trapezoidalQuad : Quadrature.UnitRule 2 :=
  Quadrature.gaussLobattoUnitRule 1

theorem trapezoidalQuad_def :
    trapezoidalQuad = Quadrature.gaussLobattoUnitRule 1 := rfl

theorem trapezoidalQuad_eq :
    trapezoidalQuad = ⟨![(0 : ℝ), 1], ![(1 / 2 : ℝ), 1 / 2]⟩ := by
  rw [trapezoidalQuad_def, Quadrature.gaussLobattoUnitRule_one_eq_closedNewtonCotesRule_one,
    Quadrature.closedNewtonCotesRule_one]

@[simp]
theorem trapezoidalQuad_nodes_zero : trapezoidalQuad.nodes 0 = 0 := by
  rw [trapezoidalQuad_eq]
  rfl

@[simp]
theorem trapezoidalQuad_nodes_one : trapezoidalQuad.nodes 1 = 1 := by
  rw [trapezoidalQuad_eq]
  rfl

@[simp]
theorem trapezoidalQuad_weights (j : Fin 2) : trapezoidalQuad.weights j = 1 / 2 := by
  rw [trapezoidalQuad_eq]
  fin_cases j <;> rfl

/-- Positivity of the 2-point trapezoidal quadrature weights. -/
theorem isPositive_trapezoidalQuad : trapezoidalQuad.IsPositive :=
  Quadrature.isPositive_gaussLobattoUnitRule le_rfl

/-- Unit-interval membership of the 2-point trapezoidal quadrature nodes. -/
theorem isInUnitInterval_trapezoidalQuad : trapezoidalQuad.IsInUnitInterval :=
  Quadrature.isInUnitInterval_gaussLobattoUnitRule 1

/-- Trapezoidal quadrature integrates polynomials of degree $\le 1$ on $[0, 1]$ exactly. -/
theorem isExactOfDegree_trapezoidalQuad : trapezoidalQuad.IsExactOfDegree 1 :=
  Quadrature.isExactOfDegree_gaussLobattoUnitRule le_rfl

/-- 1-point midpoint quadrature rule on $[0, 1]$ ($c_1 = 1/2$, $\omega_1 = 1$), defined as the
1-point Gauss–Legendre rule `Quadrature.gaussLegendreUnitRule 0`. -/
def midpointQuad : Quadrature.UnitRule 1 :=
  Quadrature.gaussLegendreUnitRule 0

theorem midpointQuad_def :
    midpointQuad = Quadrature.gaussLegendreUnitRule 0 := rfl

@[simp]
theorem midpointQuad_nodes (j : Fin 1) : midpointQuad.nodes j = 1 / 2 := by
  fin_cases j
  simpa [midpointQuad_def, Quadrature.gaussLegendreUnitRule_nodes] using
    Quadrature.gaussLegendreUnitNodes_zero_zero

@[simp]
theorem midpointQuad_weights (j : Fin 1) : midpointQuad.weights j = 1 := by
  fin_cases j
  exact Quadrature.gaussLegendreUnitRule_zero_weights_zero

/-- Positivity of the 1-point midpoint quadrature weight. -/
theorem isPositive_midpointQuad : midpointQuad.IsPositive :=
  Quadrature.isPositive_gaussLegendreUnitRule 0

/-- Unit-interval membership of the 1-point midpoint quadrature node. -/
theorem isInUnitInterval_midpointQuad : midpointQuad.IsInUnitInterval :=
  Quadrature.isInUnitInterval_gaussLegendreUnitRule 0

/-- Midpoint quadrature integrates polynomials of degree $\le 1$ on $[0, 1]$ exactly. -/
theorem isExactOfDegree_midpointQuad : midpointQuad.IsExactOfDegree 1 :=
  Quadrature.isExactOfDegree_gaussLegendreUnitRule 0

/-- 3rd-order 2-point Gauss–Radau quadrature rule on $[0, 1]$ ($c = (0, 2/3)$,
$\omega = (1/4, 3/4)$), defined as `Quadrature.gaussRadauUnitRule 1`. -/
def gaussRadau3Quad : Quadrature.UnitRule 2 :=
  Quadrature.gaussRadauUnitRule 1

theorem gaussRadau3Quad_def :
    gaussRadau3Quad = Quadrature.gaussRadauUnitRule 1 := rfl

theorem gaussRadau3Quad_eq :
    gaussRadau3Quad = ⟨![(0 : ℝ), 2 / 3], ![(1 / 4 : ℝ), 3 / 4]⟩ :=
  Quadrature.gaussRadauUnitRule_one

@[simp]
theorem gaussRadau3Quad_nodes_zero : gaussRadau3Quad.nodes 0 = 0 :=
  Quadrature.gaussRadauUnitRule_one_nodes_zero

@[simp]
theorem gaussRadau3Quad_nodes_one : gaussRadau3Quad.nodes 1 = 2 / 3 :=
  Quadrature.gaussRadauUnitRule_one_nodes_one

@[simp]
theorem gaussRadau3Quad_weights_zero : gaussRadau3Quad.weights 0 = 1 / 4 :=
  Quadrature.gaussRadauUnitRule_one_weights_zero

@[simp]
theorem gaussRadau3Quad_weights_one : gaussRadau3Quad.weights 1 = 3 / 4 :=
  Quadrature.gaussRadauUnitRule_one_weights_one

/-- Positivity of the 2-point Gauss–Radau quadrature weights. -/
theorem isPositive_gaussRadau3Quad : gaussRadau3Quad.IsPositive :=
  Quadrature.isPositive_gaussRadauUnitRule 1

/-- Unit-interval membership of the 2-point Gauss–Radau quadrature nodes. -/
theorem isInUnitInterval_gaussRadau3Quad : gaussRadau3Quad.IsInUnitInterval :=
  Quadrature.isInUnitInterval_gaussRadauUnitRule 1

/-- 2-point Gauss–Radau quadrature integrates polynomials of degree $\le 2$ on $[0, 1]$
exactly. -/
theorem isExactOfDegree_gaussRadau3Quad : gaussRadau3Quad.IsExactOfDegree 2 :=
  Quadrature.isExactOfDegree_gaussRadauUnitRule 1

/-- 4th-order 2-point Gauss–Legendre quadrature rule on $[0, 1]$ with nodes
$c_{1,2} = \frac{3 \mp \sqrt{3}}{6}$ and weights $\omega_{1,2} = \frac{1}{2}$, defined as
`Quadrature.gaussLegendreUnitRule 1`. -/
def gaussLegendre4Quad : Quadrature.UnitRule 2 :=
  Quadrature.gaussLegendreUnitRule 1

theorem gaussLegendre4Quad_def :
    gaussLegendre4Quad = Quadrature.gaussLegendreUnitRule 1 := rfl

@[simp]
theorem gaussLegendre4Quad_nodes_zero :
    gaussLegendre4Quad.nodes 0 = (3 - Real.sqrt 3) / 6 := by
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [gaussLegendre4Quad_def, Quadrature.gaussLegendreUnitRule_nodes,
    Quadrature.gaussLegendreUnitNodes_one_zero]
  field_simp [hsqrt]
  nlinarith

@[simp]
theorem gaussLegendre4Quad_nodes_one :
    gaussLegendre4Quad.nodes 1 = (3 + Real.sqrt 3) / 6 := by
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [gaussLegendre4Quad_def, Quadrature.gaussLegendreUnitRule_nodes,
    Quadrature.gaussLegendreUnitNodes_one_one]
  field_simp [hsqrt]
  nlinarith

@[simp]
theorem gaussLegendre4Quad_weights (j : Fin 2) :
    gaussLegendre4Quad.weights j = 1 / 2 := by
  fin_cases j
  · exact Quadrature.gaussLegendreUnitRule_one_weights_zero
  · exact Quadrature.gaussLegendreUnitRule_one_weights_one

/-- Positivity of the 2-point Gauss–Legendre quadrature weights. -/
theorem isPositive_gaussLegendre4Quad : gaussLegendre4Quad.IsPositive :=
  Quadrature.isPositive_gaussLegendreUnitRule 1

/-- Unit-interval membership of the 2-point Gauss–Legendre quadrature nodes. -/
theorem isInUnitInterval_gaussLegendre4Quad : gaussLegendre4Quad.IsInUnitInterval :=
  Quadrature.isInUnitInterval_gaussLegendreUnitRule 1

/-- 2-point Gauss–Legendre quadrature integrates polynomials of degree $\le 3$ on $[0, 1]$
exactly. -/
theorem isExactOfDegree_gaussLegendre4Quad : gaussLegendre4Quad.IsExactOfDegree 3 :=
  Quadrature.isExactOfDegree_gaussLegendreUnitRule 1

/-- First-order NPI step superoperator:
$\rho^{n+1, 1} = U^{(1)} \rho^n (U^{(1)})^* + \Delta t U^{(1)} (\mathcal{L}_L \rho^n) (U^{(1)})^*$.
-/
def npiOrder1Superop {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U1 : Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) :=
  npiStepSuperop dt leftEndpointQuad L U1 ![U1] ![LinearMap.id]

theorem npiOrder1Superop_def {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U1 : Matrix n n ℂ) :
    npiOrder1Superop dt L U1 =
      npiStepSuperop dt leftEndpointQuad L U1 ![U1] ![LinearMap.id] := rfl

theorem npiOrder1Superop_apply {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U1 ρ : Matrix n n ℂ) :
    npiOrder1Superop dt L U1 ρ =
      U1 * ρ * U1ᴴ + (dt : ℂ) • (U1 * krausJumpMap L ρ * U1ᴴ) := by
  rw [npiOrder1Superop, npiStepSuperop_apply, npiStageUpdate_def]
  simp [leftEndpointQuad_weights]

/-- Complete positivity of the 1st-order NPI step for any $\Delta t \ge 0$ and any $U^{(1)}$. -/
theorem isCompletelyPositive_npiOrder1Superop {n ι : Type*} [Fintype n] [Fintype ι]
    {dt : ℝ} (hdt : 0 ≤ dt) (L : ι → Matrix n n ℂ) (U1 : Matrix n n ℂ) :
    IsCompletelyPositive (npiOrder1Superop dt L U1) :=
  isCompletelyPositive_npiStepSuperop hdt leftEndpointQuad
    (fun j ↦ (isPositive_leftEndpointQuad j).le) L U1 ![U1] fun j ↦ by
      fin_cases j; exact isCompletelyPositive_id

/-- Second-order trapezoidal NPI step superoperator using 1st-order predictor `npiOrder1Superop`. -/
def npiOrder2TrapSuperop {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U2 U1_step U1_end : Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) :=
  npiStepSuperop dt trapezoidalQuad L U2 ![U1_step, U1_end]
    ![LinearMap.id, npiOrder1Superop dt L U1_step]

theorem npiOrder2TrapSuperop_def {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U2 U1_step U1_end : Matrix n n ℂ) :
    npiOrder2TrapSuperop dt L U2 U1_step U1_end =
      npiStepSuperop dt trapezoidalQuad L U2 ![U1_step, U1_end]
        ![LinearMap.id, npiOrder1Superop dt L U1_step] := rfl

theorem npiOrder2TrapSuperop_apply {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U2 U1_step U1_end ρ : Matrix n n ℂ) :
    npiOrder2TrapSuperop dt L U2 U1_step U1_end ρ =
      U2 * ρ * U2ᴴ +
        ((dt / 2 : ℝ) : ℂ) •
          (U1_end * krausJumpMap L (npiOrder1Superop dt L U1_step ρ) * U1_endᴴ +
            U1_step * krausJumpMap L ρ * U1_stepᴴ) := by
  rw [npiOrder2TrapSuperop, npiStepSuperop_apply, npiStageUpdate_def]
  simp only [Fin.sum_univ_two, trapezoidalQuad_weights, Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.id_coe, id_eq, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, smul_add,
    smul_smul]
  module

theorem npiOrder2TrapSuperop_apply_of_end_one {n ι : Type*} [Fintype n] [Fintype ι]
    [DecidableEq n] (dt : ℝ) (L : ι → Matrix n n ℂ) (U2 U1_step ρ : Matrix n n ℂ) :
    npiOrder2TrapSuperop dt L U2 U1_step (1 : Matrix n n ℂ) ρ =
      U2 * ρ * U2ᴴ +
        ((dt / 2 : ℝ) : ℂ) •
          (krausJumpMap L (npiOrder1Superop dt L U1_step ρ) +
            U1_step * krausJumpMap L ρ * U1_stepᴴ) := by
  rw [npiOrder2TrapSuperop_apply, one_mul, conjTranspose_one, mul_one]

/-- Complete positivity of the 2nd-order trapezoidal NPI step for any $\Delta t \ge 0$. -/
theorem isCompletelyPositive_npiOrder2TrapSuperop {n ι : Type*} [Fintype n] [Fintype ι]
    {dt : ℝ} (hdt : 0 ≤ dt) (L : ι → Matrix n n ℂ) (U2 U1_step U1_end : Matrix n n ℂ) :
    IsCompletelyPositive (npiOrder2TrapSuperop dt L U2 U1_step U1_end) :=
  isCompletelyPositive_npiStepSuperop hdt trapezoidalQuad
    (fun j ↦ (isPositive_trapezoidalQuad j).le) L U2 ![U1_step, U1_end] fun j ↦ by
      fin_cases j
      · exact isCompletelyPositive_id
      · exact isCompletelyPositive_npiOrder1Superop hdt L U1_step

/-- Second-order midpoint NPI step superoperator using half-step 1st-order predictor
$\rho^{n+1/2, 1}$. -/
def npiOrder2MidSuperop {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U2 U1_half U1_step : Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) :=
  npiStepSuperop dt midpointQuad L U2 ![U1_step] ![npiOrder1Superop (dt / 2) L U1_half]

theorem npiOrder2MidSuperop_def {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U2 U1_half U1_step : Matrix n n ℂ) :
    npiOrder2MidSuperop dt L U2 U1_half U1_step =
      npiStepSuperop dt midpointQuad L U2 ![U1_step] ![npiOrder1Superop (dt / 2) L U1_half] := rfl

theorem npiOrder2MidSuperop_apply {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U2 U1_half U1_step ρ : Matrix n n ℂ) :
    npiOrder2MidSuperop dt L U2 U1_half U1_step ρ =
      U2 * ρ * U2ᴴ +
        (dt : ℂ) •
          (U1_step * krausJumpMap L (npiOrder1Superop (dt / 2) L U1_half ρ) * U1_stepᴴ) := by
  rw [npiOrder2MidSuperop, npiStepSuperop_apply, npiStageUpdate_def]
  simp [midpointQuad_weights]

/-- Complete positivity of the 2nd-order midpoint NPI step for any $\Delta t \ge 0$. -/
theorem isCompletelyPositive_npiOrder2MidSuperop {n ι : Type*} [Fintype n] [Fintype ι]
    {dt : ℝ} (hdt : 0 ≤ dt) (L : ι → Matrix n n ℂ) (U2 U1_half U1_step : Matrix n n ℂ) :
    IsCompletelyPositive (npiOrder2MidSuperop dt L U2 U1_half U1_step) :=
  isCompletelyPositive_npiStepSuperop hdt midpointQuad
    (fun j ↦ (isPositive_midpointQuad j).le) L U2 ![U1_step] fun j ↦ by
      fin_cases j
      exact isCompletelyPositive_npiOrder1Superop (mul_nonneg hdt (by norm_num)) L U1_half

/-- Third-order Gauss–Radau NPI step superoperator using 2nd-order predictor `Ψ2_twoThirds` at
$t^n + \frac{2}{3}\Delta t$. -/
def npiOrder3RadauSuperop {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U3 U2_step U2_twoThirds : Matrix n n ℂ)
    (Ψ2_twoThirds : Module.End ℂ (Matrix n n ℂ)) :
    Module.End ℂ (Matrix n n ℂ) :=
  npiStepSuperop dt gaussRadau3Quad L U3 ![U2_step, U2_twoThirds] ![LinearMap.id, Ψ2_twoThirds]

theorem npiOrder3RadauSuperop_def {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U3 U2_step U2_twoThirds : Matrix n n ℂ)
    (Ψ2_twoThirds : Module.End ℂ (Matrix n n ℂ)) :
    npiOrder3RadauSuperop dt L U3 U2_step U2_twoThirds Ψ2_twoThirds =
      npiStepSuperop dt gaussRadau3Quad L U3 ![U2_step, U2_twoThirds]
        ![LinearMap.id, Ψ2_twoThirds] := rfl

theorem npiOrder3RadauSuperop_apply {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U3 U2_step U2_twoThirds : Matrix n n ℂ)
    (Ψ2_twoThirds : Module.End ℂ (Matrix n n ℂ)) (ρ : Matrix n n ℂ) :
    npiOrder3RadauSuperop dt L U3 U2_step U2_twoThirds Ψ2_twoThirds ρ =
      U3 * ρ * U3ᴴ +
        ((dt / 4 : ℝ) : ℂ) •
          ((3 : ℂ) • (U2_twoThirds * krausJumpMap L (Ψ2_twoThirds ρ) * U2_twoThirdsᴴ) +
            U2_step * krausJumpMap L ρ * U2_stepᴴ) := by
  rw [npiOrder3RadauSuperop, npiStepSuperop_apply, npiStageUpdate_def]
  simp only [Fin.sum_univ_two, gaussRadau3Quad_weights_zero, gaussRadau3Quad_weights_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.id_coe, id_eq, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, smul_add, smul_smul]
  module

/-- Complete positivity of the 3rd-order Gauss–Radau NPI step whenever `Ψ2_twoThirds` is
completely positive and $\Delta t \ge 0$. -/
theorem isCompletelyPositive_npiOrder3RadauSuperop {n ι : Type*} [Fintype n] [Fintype ι]
    {dt : ℝ} (hdt : 0 ≤ dt) (L : ι → Matrix n n ℂ) (U3 U2_step U2_twoThirds : Matrix n n ℂ)
    {Ψ2_twoThirds : Module.End ℂ (Matrix n n ℂ)} (hΨ2 : IsCompletelyPositive Ψ2_twoThirds) :
    IsCompletelyPositive (npiOrder3RadauSuperop dt L U3 U2_step U2_twoThirds Ψ2_twoThirds) :=
  isCompletelyPositive_npiStepSuperop hdt gaussRadau3Quad
    (fun j ↦ (isPositive_gaussRadau3Quad j).le) L U3 ![U2_step, U2_twoThirds] fun j ↦ by
      fin_cases j
      · exact isCompletelyPositive_id
      · exact hΨ2

/-- Fourth-order 2-point Gauss–Legendre NPI step superoperator using 3rd-order predictors
`Ψ3_c1, Ψ3_c2` at $t^n + c_{1,2}\Delta t$ with $c_{1,2} = \frac{3 \mp \sqrt{3}}{6}$. -/
def npiOrder4GaussSuperop {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U4 U3_c1 U3_c2 : Matrix n n ℂ)
    (Ψ3_c1 Ψ3_c2 : Module.End ℂ (Matrix n n ℂ)) :
    Module.End ℂ (Matrix n n ℂ) :=
  npiStepSuperop dt gaussLegendre4Quad L U4 ![U3_c1, U3_c2] ![Ψ3_c1, Ψ3_c2]

theorem npiOrder4GaussSuperop_def {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U4 U3_c1 U3_c2 : Matrix n n ℂ)
    (Ψ3_c1 Ψ3_c2 : Module.End ℂ (Matrix n n ℂ)) :
    npiOrder4GaussSuperop dt L U4 U3_c1 U3_c2 Ψ3_c1 Ψ3_c2 =
      npiStepSuperop dt gaussLegendre4Quad L U4 ![U3_c1, U3_c2] ![Ψ3_c1, Ψ3_c2] := rfl

theorem npiOrder4GaussSuperop_apply {n ι : Type*} [Fintype n] [Fintype ι]
    (dt : ℝ) (L : ι → Matrix n n ℂ) (U4 U3_c1 U3_c2 : Matrix n n ℂ)
    (Ψ3_c1 Ψ3_c2 : Module.End ℂ (Matrix n n ℂ)) (ρ : Matrix n n ℂ) :
    npiOrder4GaussSuperop dt L U4 U3_c1 U3_c2 Ψ3_c1 Ψ3_c2 ρ =
      U4 * ρ * U4ᴴ +
        ((dt / 2 : ℝ) : ℂ) •
          (U3_c1 * krausJumpMap L (Ψ3_c1 ρ) * U3_c1ᴴ +
            U3_c2 * krausJumpMap L (Ψ3_c2 ρ) * U3_c2ᴴ) := by
  rw [npiOrder4GaussSuperop, npiStepSuperop_apply, npiStageUpdate_def]
  simp only [Fin.sum_univ_two, gaussLegendre4Quad_weights, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    smul_add, smul_smul]
  module

/-- Complete positivity of the 4th-order Gauss–Legendre NPI step whenever `Ψ3_c1, Ψ3_c2` are
completely positive and $\Delta t \ge 0$. -/
theorem isCompletelyPositive_npiOrder4GaussSuperop {n ι : Type*} [Fintype n] [Fintype ι]
    {dt : ℝ} (hdt : 0 ≤ dt) (L : ι → Matrix n n ℂ) (U4 U3_c1 U3_c2 : Matrix n n ℂ)
    {Ψ3_c1 Ψ3_c2 : Module.End ℂ (Matrix n n ℂ)}
    (hΨ3_c1 : IsCompletelyPositive Ψ3_c1) (hΨ3_c2 : IsCompletelyPositive Ψ3_c2) :
    IsCompletelyPositive (npiOrder4GaussSuperop dt L U4 U3_c1 U3_c2 Ψ3_c1 Ψ3_c2) :=
  isCompletelyPositive_npiStepSuperop hdt gaussLegendre4Quad
    (fun j ↦ (isPositive_gaussLegendre4Quad j).le) L U4 ![U3_c1, U3_c2] fun j ↦ by
      fin_cases j
      · exact hΨ3_c1
      · exact hΨ3_c2

end GaussianNPISchemes

/-! ### Section 2.3: Explicit and Implicit Approximate Flow Operators -/

section FlowOperators

/-- First-order Forward Euler approximate flow operator
$U^{(1),\mathrm{ex}}(t_n + \Delta t, t_n) = I + \Delta t J(t_n)$. -/
def flowForwardEuler {n : Type*} [DecidableEq n]
    (J : ℝ → Matrix n n ℂ) (tn dt : ℝ) : Matrix n n ℂ :=
  1 + (dt : ℂ) • J tn

/-- Second-order Explicit Midpoint (2-stage RK2) approximate flow operator for
$V'(t) = J(t) V(t)$. -/
def flowExplicitMidpoint {n : Type*} [Fintype n] [DecidableEq n]
    (J : ℝ → Matrix n n ℂ) (tn dt : ℝ) : Matrix n n ℂ :=
  1 + (dt : ℂ) • (J (tn + dt / 2) * (1 + ((dt / 2 : ℝ) : ℂ) • J tn))

/-- Third-order Kutta Runge–Kutta (RK3) approximate flow operator for $V'(t) = J(t) V(t)$. -/
def flowKuttaRK3 {n : Type*} [Fintype n] [DecidableEq n]
    (J : ℝ → Matrix n n ℂ) (tn dt : ℝ) : Matrix n n ℂ :=
  let k₁ := J tn
  let k₂ := J (tn + dt / 2) * (1 + ((dt / 2 : ℝ) : ℂ) • k₁)
  let k₃ := J (tn + dt) * (1 - (dt : ℂ) • k₁ + ((2 * dt : ℝ) : ℂ) • k₂)
  1 + ((dt / 6 : ℝ) : ℂ) • (k₁ + (4 : ℂ) • k₂ + k₃)

/-- Classical fourth-order Runge–Kutta (RK4) approximate flow operator for $V'(t) = J(t) V(t)$. -/
def flowClassicalRK4 {n : Type*} [Fintype n] [DecidableEq n]
    (J : ℝ → Matrix n n ℂ) (tn dt : ℝ) : Matrix n n ℂ :=
  let k₁ := J tn
  let k₂ := J (tn + dt / 2) * (1 + ((dt / 2 : ℝ) : ℂ) • k₁)
  let k₃ := J (tn + dt / 2) * (1 + ((dt / 2 : ℝ) : ℂ) • k₂)
  let k₄ := J (tn + dt) * (1 + (dt : ℂ) • k₃)
  1 + ((dt / 6 : ℝ) : ℂ) • (k₁ + (2 : ℂ) • k₂ + (2 : ℂ) • k₃ + k₄)

/-- First-order Backward Euler approximate flow operator
$U^{(1),\mathrm{im}}(t_n + \Delta t, t_n) = (I - \Delta t J(t_n + \Delta t))^{-1}$. -/
def flowBackwardEuler {n : Type*} [Fintype n] [DecidableEq n]
    (J : ℝ → Matrix n n ℂ) (tn dt : ℝ) : Matrix n n ℂ :=
  (1 - (dt : ℂ) • J (tn + dt))⁻¹

/-- Second-order Implicit Midpoint approximate flow operator
$U^{(2),\mathrm{im}}(t_n + \Delta t, t_n) =
(I - \frac{\Delta t}{2} J(t_n + \frac{\Delta t}{2}))^{-1}
(I + \frac{\Delta t}{2} J(t_n + \frac{\Delta t}{2}))$. -/
def flowImplicitMidpoint {n : Type*} [Fintype n] [DecidableEq n]
    (J : ℝ → Matrix n n ℂ) (tn dt : ℝ) : Matrix n n ℂ :=
  (1 - ((dt / 2 : ℝ) : ℂ) • J (tn + dt / 2))⁻¹ *
    (1 + ((dt / 2 : ℝ) : ℂ) • J (tn + dt / 2))

/-- Complex parameter $d = \frac{1}{\sqrt{3}} - \mathrm{i}$ in the fourth-order Magnus–Padé
implicit flow operator. -/
def magnusPadeCoeff : ℂ :=
  1 / (Real.sqrt 3 : ℂ) - Complex.I

theorem magnusPadeCoeff_def :
    magnusPadeCoeff = 1 / (Real.sqrt 3 : ℂ) - Complex.I := rfl

/-- Fourth-order Magnus generator $F_n$ at midpoint $t_{n+1/2} = t_n + \Delta t / 2$:
$F_n = \mathrm{i} J(t_{n+1/2}) + \frac{(\Delta t)^2}{24}\mathrm{i} J''(t_{n+1/2}) +
\frac{(\Delta t)^2}{12}\mathrm{i}(J'(t_{n+1/2}) J(t_{n+1/2}) -
J(t_{n+1/2}) J'(t_{n+1/2}))$. -/
def magnusGenerator {n : Type*} [Fintype n]
    (J J' J'' : ℝ → Matrix n n ℂ) (tn dt : ℝ) : Matrix n n ℂ :=
  let tm := tn + dt / 2
  Complex.I • J tm +
    (((dt ^ 2 / 24 : ℝ) : ℂ) * Complex.I) • J'' tm +
    (((dt ^ 2 / 12 : ℝ) : ℂ) * Complex.I) • (J' tm * J tm - J tm * J' tm)

/-- Fourth-order Puzynin–Magnus–Padé implicit flow operator $U^{(4),\mathrm{im}}$ solving the
two-stage implicit system in Section 2.3. -/
def flowMagnusPade4 {n : Type*} [Fintype n] [DecidableEq n]
    (J J' J'' : ℝ → Matrix n n ℂ) (tn dt : ℝ) : Matrix n n ℂ :=
  let Fn := magnusGenerator J J' J'' tn dt
  let c1 : ℂ := (1 / 4 : ℂ) * magnusPadeCoeff * (dt : ℂ)
  let c2 : ℂ := (1 / 4 : ℂ) * star magnusPadeCoeff * (dt : ℂ)
  (1 + c2 • Fn)⁻¹ * (1 + c1 • Fn) * (1 - c1 • Fn)⁻¹ * (1 - c2 • Fn)

/-- **Two-stage implicit Magnus linear system**: when both stage matrices
$I - \frac{1}{4} d \Delta t F_n$ and $I + \frac{1}{4} \bar{d} \Delta t F_n$ are invertible,
$V^{n+1/2} = (I - \frac{1}{4} d \Delta t F_n)^{-1}(I - \frac{1}{4} \bar{d} \Delta t F_n) V^n$ and
$V^{n+1} = U^{(4),\mathrm{im}} V^n$ solve the coupled implicit equations in Section 2.3. -/
theorem flowMagnusPade4_solves_stages {n m : Type*} [Fintype n] [DecidableEq n]
    (J J' J'' : ℝ → Matrix n n ℂ) (tn dt : ℝ)
    (h1 : IsUnit (1 - ((1 / 4 : ℂ) * magnusPadeCoeff * (dt : ℂ)) •
      magnusGenerator J J' J'' tn dt))
    (h2 : IsUnit (1 + ((1 / 4 : ℂ) * star magnusPadeCoeff * (dt : ℂ)) •
      magnusGenerator J J' J'' tn dt))
    (Vn : Matrix n m ℂ) :
    let Fn := magnusGenerator J J' J'' tn dt
    let c1 : ℂ := (1 / 4 : ℂ) * magnusPadeCoeff * (dt : ℂ)
    let c2 : ℂ := (1 / 4 : ℂ) * star magnusPadeCoeff * (dt : ℂ)
    let Vhalf := (1 - c1 • Fn)⁻¹ * (1 - c2 • Fn) * Vn
    let Vnp1 := flowMagnusPade4 J J' J'' tn dt * Vn
    (1 - c1 • Fn) * Vhalf = (1 - c2 • Fn) * Vn ∧
      (1 + c2 • Fn) * Vnp1 = (1 + c1 • Fn) * Vhalf := by
  dsimp only [flowMagnusPade4]
  set Fn := magnusGenerator J J' J'' tn dt
  set c1 : ℂ := (1 / 4 : ℂ) * magnusPadeCoeff * (dt : ℂ)
  set c2 : ℂ := (1 / 4 : ℂ) * star magnusPadeCoeff * (dt : ℂ)
  refine ⟨?_, ?_⟩
  · calc (1 - c1 • Fn) * ((1 - c1 • Fn)⁻¹ * (1 - c2 • Fn) * Vn)
        = ((1 - c1 • Fn) * (1 - c1 • Fn)⁻¹) * ((1 - c2 • Fn) * Vn) := by
          simp only [Matrix.mul_assoc]
      _ = (1 - c2 • Fn) * Vn := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1), Matrix.one_mul]
  · calc (1 + c2 • Fn) * (((1 + c2 • Fn)⁻¹ * (1 + c1 • Fn) * (1 - c1 • Fn)⁻¹ *
            (1 - c2 • Fn)) * Vn)
        = ((1 + c2 • Fn) * (1 + c2 • Fn)⁻¹) *
            ((1 + c1 • Fn) * ((1 - c1 • Fn)⁻¹ * (1 - c2 • Fn) * Vn)) := by
          simp only [Matrix.mul_assoc]
      _ = (1 + c1 • Fn) * ((1 - c1 • Fn)⁻¹ * (1 - c2 • Fn) * Vn) := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h2), Matrix.one_mul]

/-! #### Autonomous (Time-Independent) Flow Operator Specializations -/

theorem flowForwardEuler_const {n : Type*} [DecidableEq n]
    (J₀ : Matrix n n ℂ) (tn dt : ℝ) :
    flowForwardEuler (fun _ ↦ J₀) tn dt = 1 + (dt : ℂ) • J₀ := rfl

theorem flowExplicitMidpoint_const {n : Type*} [Fintype n] [DecidableEq n]
    (J₀ : Matrix n n ℂ) (tn dt : ℝ) :
    flowExplicitMidpoint (fun _ ↦ J₀) tn dt =
      1 + (dt : ℂ) • J₀ + (((dt ^ 2 / 2 : ℝ) : ℂ)) • (J₀ * J₀) := by
  dsimp only [flowExplicitMidpoint]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
  noncomm_ring
  module

theorem flowKuttaRK3_const {n : Type*} [Fintype n] [DecidableEq n]
    (J₀ : Matrix n n ℂ) (tn dt : ℝ) :
    flowKuttaRK3 (fun _ ↦ J₀) tn dt =
      1 + (dt : ℂ) • J₀ + (((dt ^ 2 / 2 : ℝ) : ℂ)) • (J₀ * J₀) +
        (((dt ^ 3 / 6 : ℝ) : ℂ)) • (J₀ * J₀ * J₀) := by
  dsimp only [flowKuttaRK3]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  noncomm_ring
  module

theorem flowClassicalRK4_const {n : Type*} [Fintype n] [DecidableEq n]
    (J₀ : Matrix n n ℂ) (tn dt : ℝ) :
    flowClassicalRK4 (fun _ ↦ J₀) tn dt =
      1 + (dt : ℂ) • J₀ + (((dt ^ 2 / 2 : ℝ) : ℂ)) • (J₀ * J₀) +
        (((dt ^ 3 / 6 : ℝ) : ℂ)) • (J₀ * J₀ * J₀) +
        (((dt ^ 4 / 24 : ℝ) : ℂ)) • (J₀ * J₀ * J₀ * J₀) := by
  dsimp only [flowClassicalRK4]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
  noncomm_ring
  module

theorem flowBackwardEuler_const {n : Type*} [Fintype n] [DecidableEq n]
    (J₀ : Matrix n n ℂ) (tn dt : ℝ) :
    flowBackwardEuler (fun _ ↦ J₀) tn dt = (1 - (dt : ℂ) • J₀)⁻¹ := rfl

theorem flowImplicitMidpoint_const {n : Type*} [Fintype n] [DecidableEq n]
    (J₀ : Matrix n n ℂ) (tn dt : ℝ) :
    flowImplicitMidpoint (fun _ ↦ J₀) tn dt =
      (1 - ((dt / 2 : ℝ) : ℂ) • J₀)⁻¹ * (1 + ((dt / 2 : ℝ) : ℂ) • J₀) := rfl

theorem flowMagnusPade4_const {n : Type*} [Fintype n] [DecidableEq n]
    (J₀ : Matrix n n ℂ) (tn dt : ℝ) :
    flowMagnusPade4 (fun _ ↦ J₀) 0 0 tn dt =
      (1 + (Complex.I * ((dt / 4 : ℝ) : ℂ) * star magnusPadeCoeff) • J₀)⁻¹ *
        (1 + (Complex.I * ((dt / 4 : ℝ) : ℂ) * magnusPadeCoeff) • J₀) *
        (1 - (Complex.I * ((dt / 4 : ℝ) : ℂ) * magnusPadeCoeff) • J₀)⁻¹ *
        (1 - (Complex.I * ((dt / 4 : ℝ) : ℂ) * star magnusPadeCoeff) • J₀) := by
  have hFn : magnusGenerator (fun _ ↦ J₀) (0 : ℝ → Matrix n n ℂ) 0 tn dt =
      Complex.I • J₀ := by
    simp [magnusGenerator]
  dsimp only [flowMagnusPade4]
  rw [hFn]
  simp only [smul_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  have h1 : (1 : ℂ) / 4 * star magnusPadeCoeff * (dt : ℂ) * Complex.I =
      Complex.I * ((dt : ℂ) / 4) * star magnusPadeCoeff := by ring
  have h2 : (1 : ℂ) / 4 * magnusPadeCoeff * (dt : ℂ) * Complex.I =
      Complex.I * ((dt : ℂ) / 4) * magnusPadeCoeff := by ring
  rw [h1, h2]

end FlowOperators

end Papers.arxiv_2511_12012
