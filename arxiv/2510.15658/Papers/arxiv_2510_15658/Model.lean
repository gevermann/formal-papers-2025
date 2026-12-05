module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfried Segnou, Riccardo Muolo, Marie
   Dorchain, Hiroya Nakao, Timoteo Carletti, "Synchronization of nonlinearly coupled
   Stuart-Landau oscillators on networks", arXiv:2510.15658 (v1),
   https://arxiv.org/abs/2510.15658, DOI: https://doi.org/10.1098/rspa.2025.0907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic

/-!
# Nonlinearly Coupled Stuart–Landau Oscillators and Linearized Eigenmode Reduction

This module formalizes the network model of nonlinearly coupled identical Stuart–Landau
oscillators, the isolated limit-cycle solution in the supercritical regime, the row-sum condition
for synchronous manifold invariance, the first-order polar perturbation linearization, and the
eigenmode reduction to a one-parameter family of `2 × 2` complex linear systems.

## Main declarations

* `Papers.«arxiv-2510.15658».adjLaplacian`: network Laplacian matrix `Δ = A - D` with column-sum
  degree matrix `D_{kk} = ∑ j, A_{jk}`, together with `sum_col_adjLaplacian`,
  `sum_row_adjLaplacian_iff`, `sum_row_adjLaplacian_of_transpose`, and the directed 2-node
  counterexample `directedTwoNodeAdj`.
* `Papers.«arxiv-2510.15658».IsSupercriticalSL`, `lcAmplitude`, `lcFrequency`, `limitCycle`:
  supercritical parameter regime (`0 < σ.re`, `0 < β.re`) and the isolated limit-cycle trajectory
  `W_LC(t) = √(σ_Re / β_Re) exp(i ω t)` solving `dW/dt = σ W - β |W|^2 W`
  (`hasDerivAt_limitCycle`).
* `Papers.«arxiv-2510.15658».IsCoupledSLSolution`, `synchronous_isCoupledSLSolution_iff`:
  coupled power-law network dynamics and characterization of synchronous manifold invariance
  `W_j(t) = W_LC(t)` by row-sum balance `∀ j, ∑ k, Δ j k = 0`.
* `Papers.«arxiv-2510.15658».couplingCoeff1`, `couplingCoeff2`, `linearizedRhoRHS`,
  `linearizedThetaRHS`, `hasDerivAt_polarized_rhs`: first-order polar perturbation system around
  `W_LC(t)`.
* `Papers.«arxiv-2510.15658».modeJacobian`, `modeJacobian_decoupling`,
  `modeJacobian_zero_eigenvalue`, `modeJacobian_periodic`: eigenmode projection onto
  `2 × 2` mode Jacobians `J_α(t)`, marginal stability at `Λ = 0`, and periodicity in `t`.

## Source correspondence

- Source preprint: `CarlettiEtAl.tex` (`arXiv:2510.15658v1`).
- `\label{sec:model}`, `\eqref{eq:SLmodelGraph}`, `\eqref{eq:SLmodelGraph2}`:
  `adjLaplacian`, `IsSupercriticalSL`, `lcAmplitude`, `lcFrequency`, `limitCycle`,
  `hasDerivAt_limitCycle`, `IsCoupledSLSolution`, `synchronous_isCoupledSLSolution_iff`.
- `\label{sec:linstabanal}`, `\eqref{eq:perturb}`, `\eqref{eq:SLLinearmodelGraph2}`,
  `\eqref{eq:T1T2}`, `\eqref{eq:projeigenb}`, `\eqref{eq:SLLinearmodelGraphTimDep}`:
  `couplingCoeff1`, `couplingCoeff2`, `linearizedRhoRHS`, `linearizedThetaRHS`,
  `hasDerivAt_polarized_rhs`, `modeJacobian`, `modeJacobian_decoupling`,
  `modeJacobian_zero_eigenvalue`, `modeJacobian_periodic`.
-/

@[expose] public section

open Complex Matrix BigOperators
open scoped Topology

namespace Papers.arxiv_2510_15658

/-! ### Network Laplacian Matrix -/

section Laplacian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Network Laplacian matrix `Δ = A - D` with diagonal degree entries `D_{kk} = ∑ j, A_{jk}`. -/
def adjLaplacian (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun j k ↦ A j k - if j = k then ∑ i, A i k else 0

/-- Definitional unfolding of `adjLaplacian`. -/
theorem adjLaplacian_def (A : Matrix n n ℝ) :
    adjLaplacian A = Matrix.of fun j k ↦ A j k - if j = k then ∑ i, A i k else 0 := rfl

/-- Entrywise evaluation of `adjLaplacian`. -/
@[simp, grind =]
theorem adjLaplacian_apply (A : Matrix n n ℝ) (j k : n) :
    adjLaplacian A j k = A j k - if j = k then ∑ i, A i k else 0 := rfl

/-- Every column of `adjLaplacian A` sums to zero: `∑ j, Δ_{jk} = 0`. -/
theorem sum_col_adjLaplacian (A : Matrix n n ℝ) (k : n) :
    ∑ j, adjLaplacian A j k = 0 := by
  simp [adjLaplacian_apply, Finset.sum_sub_distrib]

/-- The rows of `adjLaplacian A` sum to zero if and only if every node has equal in-degree and
out-degree (`∑ k, A_{jk} = ∑ i, A_{ij}`). -/
theorem sum_row_adjLaplacian_iff (A : Matrix n n ℝ) :
    (∀ j, ∑ k, adjLaplacian A j k = 0) ↔ ∀ j, ∑ k, A j k = ∑ i, A i j := by
  refine forall_congr' fun j ↦ ?_
  simp [adjLaplacian_apply, Finset.sum_sub_distrib, sub_eq_zero]

/-- Any symmetric adjacency matrix `Aᵀ = A` has zero row sums in `adjLaplacian A`. -/
theorem sum_row_adjLaplacian_of_transpose {A : Matrix n n ℝ} (hA : Aᵀ = A) (j : n) :
    ∑ k, adjLaplacian A j k = 0 := by
  simp only [adjLaplacian_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, sub_eq_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa using congrFun (congrFun hA k) j

end Laplacian

/-- Adjacency matrix of a 2-node directed network with a single edge from node `1` to node `0`. -/
def directedTwoNodeAdj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j k ↦ if j = 0 ∧ k = 1 then 1 else 0

/-- Column sums of `adjLaplacian directedTwoNodeAdj` vanish. -/
theorem sum_col_adjLaplacian_directedTwoNodeAdj (k : Fin 2) :
    ∑ j, adjLaplacian directedTwoNodeAdj j k = 0 :=
  sum_col_adjLaplacian directedTwoNodeAdj k

/-- Row `0` of `adjLaplacian directedTwoNodeAdj` sums to `1 ≠ 0`, failing row-sum balance. -/
theorem sum_row_adjLaplacian_directedTwoNodeAdj_zero :
    ∑ k, adjLaplacian directedTwoNodeAdj 0 k = 1 := by
  simp [adjLaplacian_apply, directedTwoNodeAdj]

/-! ### Supercritical Stuart–Landau Limit Cycle -/

section LimitCycle

/-- Supercritical regime for the Stuart–Landau oscillator: `0 < σ.re` and `0 < β.re`. -/
def IsSupercriticalSL (σ β : ℂ) : Prop :=
  0 < σ.re ∧ 0 < β.re

/-- Definitional unfolding of `IsSupercriticalSL`. -/
theorem isSupercriticalSL_def (σ β : ℂ) :
    IsSupercriticalSL σ β = (0 < σ.re ∧ 0 < β.re) := rfl

/-- Equational characterization of `IsSupercriticalSL`. -/
@[simp, grind =]
theorem isSupercriticalSL_iff {σ β : ℂ} :
    IsSupercriticalSL σ β ↔ 0 < σ.re ∧ 0 < β.re := Iff.rfl

/-- Limit-cycle amplitude `|W_LC| = √(σ_Re / β_Re)`. -/
noncomputable def lcAmplitude (σ β : ℂ) : ℝ :=
  Real.sqrt (σ.re / β.re)

/-- Definitional unfolding of `lcAmplitude`. -/
theorem lcAmplitude_def (σ β : ℂ) :
    lcAmplitude σ β = Real.sqrt (σ.re / β.re) := rfl

/-- In the supercritical regime, `lcAmplitude σ β` is strictly positive. -/
theorem lcAmplitude_pos {σ β : ℂ} (h : IsSupercriticalSL σ β) :
    0 < lcAmplitude σ β :=
  Real.sqrt_pos.mpr (div_pos h.1 h.2)

/-- Square of the limit-cycle amplitude in the supercritical regime: `|W_LC|^2 = σ_Re / β_Re`. -/
theorem lcAmplitude_sq {σ β : ℂ} (h : IsSupercriticalSL σ β) :
    lcAmplitude σ β ^ 2 = σ.re / β.re :=
  Real.sq_sqrt (div_nonneg h.1.le h.2.le)

/-- Limit-cycle angular frequency `ω = σ_Im - β_Im * (σ_Re / β_Re)`. -/
noncomputable def lcFrequency (σ β : ℂ) : ℝ :=
  σ.im - β.im * (σ.re / β.re)

/-- Definitional unfolding of `lcFrequency`. -/
theorem lcFrequency_def (σ β : ℂ) :
    lcFrequency σ β = σ.im - β.im * (σ.re / β.re) := rfl

/-- Isolated limit-cycle trajectory `W_LC(t) = |W_LC| exp(i ω t)`. -/
noncomputable def limitCycle (σ β : ℂ) (t : ℝ) : ℂ :=
  (lcAmplitude σ β : ℂ) * Complex.exp (Complex.I * ((lcFrequency σ β * t : ℝ) : ℂ))

/-- Definitional unfolding of `limitCycle`. -/
theorem limitCycle_def (σ β : ℂ) (t : ℝ) :
    limitCycle σ β t =
      (lcAmplitude σ β : ℂ) * Complex.exp (Complex.I * ((lcFrequency σ β * t : ℝ) : ℂ)) := rfl

/-- In the supercritical regime, the norm of `limitCycle σ β t` equals `lcAmplitude σ β`. -/
theorem norm_limitCycle {σ β : ℂ} (h : IsSupercriticalSL σ β) (t : ℝ) :
    ‖limitCycle σ β t‖ = lcAmplitude σ β := by
  rw [limitCycle_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (lcAmplitude_pos h).le,
    show Complex.I * ((lcFrequency σ β * t : ℝ) : ℂ) =
      ((lcFrequency σ β * t : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- In the supercritical regime, `Complex.normSq (limitCycle σ β t) = σ_Re / β_Re`. -/
theorem normSq_limitCycle {σ β : ℂ} (h : IsSupercriticalSL σ β) (t : ℝ) :
    Complex.normSq (limitCycle σ β t) = σ.re / β.re := by
  rw [Complex.normSq_eq_norm_sq, norm_limitCycle h t, lcAmplitude_sq h]

/-- In the supercritical regime, `limitCycle σ β t ≠ 0` for all `t : ℝ`. -/
theorem limitCycle_ne_zero {σ β : ℂ} (h : IsSupercriticalSL σ β) (t : ℝ) :
    limitCycle σ β t ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_limitCycle h t]
  exact (lcAmplitude_pos h).ne'

/-- Key parameter identity along the limit cycle: `σ - β * (σ_Re / β_Re) = i ω`. -/
theorem sub_mul_div_eq_I_mul_lcFrequency {σ β : ℂ} (hβ : β.re ≠ 0) :
    σ - β * ((σ.re / β.re : ℝ) : ℂ) = Complex.I * (lcFrequency σ β : ℂ) := by
  apply Complex.ext
  · simp [lcFrequency_def, mul_div_cancel₀ _ hβ]
  · simp [lcFrequency_def, sub_eq_add_neg, add_comm]

/-- In the supercritical regime, `limitCycle σ β` solves the isolated Stuart–Landau ODE
`dW/dt = σ W - β |W|^2 W` for every `t : ℝ`. -/
theorem hasDerivAt_limitCycle {σ β : ℂ} (h : IsSupercriticalSL σ β) (t : ℝ) :
    HasDerivAt (limitCycle σ β)
      (σ * limitCycle σ β t -
        β * (Complex.normSq (limitCycle σ β t) : ℂ) * limitCycle σ β t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((lcFrequency σ β * s : ℝ) : ℂ))
      (Complex.I * (lcFrequency σ β : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((lcFrequency σ β * s : ℝ) : ℂ))
        ((lcFrequency σ β : ℂ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (lcFrequency σ β)).ofReal_comp
    simpa [mul_comm] using h1.const_mul Complex.I
  have hexp := (Complex.hasDerivAt_exp _).comp t hlin
  have hmul := hexp.const_mul (lcAmplitude σ β : ℂ)
  have hderiv_eq : (lcAmplitude σ β : ℂ) *
      (Complex.exp (Complex.I * ((lcFrequency σ β * t : ℝ) : ℂ)) *
        (Complex.I * (lcFrequency σ β : ℂ))) =
      σ * limitCycle σ β t -
        β * (Complex.normSq (limitCycle σ β t) : ℂ) * limitCycle σ β t := by
    rw [normSq_limitCycle h t]
    calc (lcAmplitude σ β : ℂ) *
          (Complex.exp (Complex.I * ((lcFrequency σ β * t : ℝ) : ℂ)) *
            (Complex.I * (lcFrequency σ β : ℂ)))
        = (Complex.I * (lcFrequency σ β : ℂ)) * limitCycle σ β t := by
          rw [limitCycle_def]; ring
      _ = (σ - β * ((σ.re / β.re : ℝ) : ℂ)) * limitCycle σ β t := by
          rw [sub_mul_div_eq_I_mul_lcFrequency h.2.ne']
      _ = σ * limitCycle σ β t - β * ((σ.re / β.re : ℝ) : ℂ) * limitCycle σ β t := by
          ring
  rw [hderiv_eq] at hmul
  exact hmul

end LimitCycle

/-! ### Coupled Stuart–Landau Network System & Synchronous Manifold -/

section CoupledSystem

variable {n : Type*} [Fintype n]

/-- Predicate that `W : n → ℝ → ℂ` solves the nonlinearly coupled Stuart–Landau network system
`dW_j/dt = σ W_j - β |W_j|^2 W_j + μ ∑ k, Δ_{jk} W_k^a \bar{W}_k^b` for real exponents `a, b`. -/
def IsCoupledSLSolution (Δ : Matrix n n ℝ) (σ β μ : ℂ) (a b : ℝ) (W : n → ℝ → ℂ) : Prop :=
  ∀ j t, HasDerivAt (W j)
    (σ * W j t - β * (Complex.normSq (W j t) : ℂ) * W j t +
      μ * ∑ k, (Δ j k : ℂ) * (W k t ^ (a : ℂ) * star (W k t) ^ (b : ℂ))) t

/-- Definitional unfolding of `IsCoupledSLSolution`. -/
theorem isCoupledSLSolution_def (Δ : Matrix n n ℝ) (σ β μ : ℂ) (a b : ℝ) (W : n → ℝ → ℂ) :
    IsCoupledSLSolution Δ σ β μ a b W =
      ∀ j t, HasDerivAt (W j)
        (σ * W j t - β * (Complex.normSq (W j t) : ℂ) * W j t +
          μ * ∑ k, (Δ j k : ℂ) * (W k t ^ (a : ℂ) * star (W k t) ^ (b : ℂ))) t := rfl

/-- In the supercritical regime with `μ ≠ 0`, the synchronous trajectory `W_j(t) = W_LC(t)` solves
the coupled network ODE if and only if every row of `Δ` sums to zero (`∀ j, ∑ k, Δ_{jk} = 0`). -/
theorem synchronous_isCoupledSLSolution_iff (Δ : Matrix n n ℝ) {σ β μ : ℂ}
    (h : IsSupercriticalSL σ β) (hμ : μ ≠ 0) (a b : ℝ) :
    IsCoupledSLSolution Δ σ β μ a b (fun _ t ↦ limitCycle σ β t) ↔
      ∀ j, ∑ k, Δ j k = 0 := by
  have hpow_ne : ∀ t : ℝ,
      limitCycle σ β t ^ (a : ℂ) * star (limitCycle σ β t) ^ (b : ℂ) ≠ 0 := by
    intro t
    refine mul_ne_zero ?_ ?_
    · rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h0 ↦ limitCycle_ne_zero h t h0.1
    · rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h0 ↦ (star_ne_zero.mpr (limitCycle_ne_zero h t)) h0.1
  constructor
  · intro hsol j
    have hd1 := hsol j 0
    have hd2 := hasDerivAt_limitCycle h 0
    have heq := hd1.unique hd2
    have hterm : μ * ∑ k, (Δ j k : ℂ) *
        (limitCycle σ β 0 ^ (a : ℂ) * star (limitCycle σ β 0) ^ (b : ℂ)) = 0 := by
      linear_combination heq
    rw [← Finset.sum_mul] at hterm
    rcases mul_eq_zero.mp hterm with rfl | hsum
    · exact absurd rfl hμ
    · rcases mul_eq_zero.mp hsum with hΔ | hp
      · exact Complex.ofReal_eq_zero.mp (by simpa using hΔ)
      · exact absurd hp (hpow_ne 0)
  · intro hrow j t
    have hsum0 : (∑ k, (Δ j k : ℂ) *
        (limitCycle σ β t ^ (a : ℂ) * star (limitCycle σ β t) ^ (b : ℂ))) = 0 := by
      rw [← Finset.sum_mul]
      have hΔ : (∑ k, (Δ j k : ℂ)) = 0 := by
        exact_mod_cast hrow j
      rw [hΔ, zero_mul]
    rw [hsum0, mul_zero, add_zero]
    exact hasDerivAt_limitCycle h t

/-- For any symmetric adjacency matrix `Aᵀ = A`, the synchronous trajectory `W_j(t) = W_LC(t)`
solves the coupled network ODE with `Δ = adjLaplacian A`. -/
theorem synchronous_isCoupledSLSolution_of_symmetric [DecidableEq n] {A : Matrix n n ℝ}
    (hA : Aᵀ = A) {σ β μ : ℂ} (h : IsSupercriticalSL σ β) (a b : ℝ) :
    IsCoupledSLSolution (adjLaplacian A) σ β μ a b (fun _ t ↦ limitCycle σ β t) := by
  by_cases hμ : μ = 0
  · intro j t
    rw [hμ, zero_mul, add_zero]
    exact hasDerivAt_limitCycle h t
  · rw [synchronous_isCoupledSLSolution_iff (adjLaplacian A) h hμ a b]
    exact sum_row_adjLaplacian_of_transpose hA

end CoupledSystem

/-! ### Polar Perturbation Linearization -/

section Linearization

/-- First time-periodic coupling coefficient
`T₁(t) = μ_Re cos[(a - b - 1) ω t] - μ_Im sin[(a - b - 1) ω t]`. -/
noncomputable def couplingCoeff1 (μ : ℂ) (a b ω t : ℝ) : ℝ :=
  μ.re * Real.cos ((a - b - 1) * ω * t) - μ.im * Real.sin ((a - b - 1) * ω * t)

/-- Definitional unfolding of `couplingCoeff1`. -/
theorem couplingCoeff1_def (μ : ℂ) (a b ω t : ℝ) :
    couplingCoeff1 μ a b ω t =
      μ.re * Real.cos ((a - b - 1) * ω * t) - μ.im * Real.sin ((a - b - 1) * ω * t) := rfl

/-- Second time-periodic coupling coefficient
`T₂(t) = μ_Im cos[(a - b - 1) ω t] + μ_Re sin[(a - b - 1) ω t]`. -/
noncomputable def couplingCoeff2 (μ : ℂ) (a b ω t : ℝ) : ℝ :=
  μ.im * Real.cos ((a - b - 1) * ω * t) + μ.re * Real.sin ((a - b - 1) * ω * t)

/-- Definitional unfolding of `couplingCoeff2`. -/
theorem couplingCoeff2_def (μ : ℂ) (a b ω t : ℝ) :
    couplingCoeff2 μ a b ω t =
      μ.im * Real.cos ((a - b - 1) * ω * t) + μ.re * Real.sin ((a - b - 1) * ω * t) := rfl

/-- Complex Euler identity `T₁(t) + i T₂(t) = μ exp(i (a - b - 1) ω t)`. -/
theorem couplingCoeff1_add_I_mul_couplingCoeff2 (μ : ℂ) (a b ω t : ℝ) :
    (couplingCoeff1 μ a b ω t : ℂ) + Complex.I * (couplingCoeff2 μ a b ω t : ℂ) =
      μ * Complex.exp (Complex.I * ((a - b - 1) * ω * t : ℝ)) := by
  have hexp : Complex.exp (Complex.I * ((a - b - 1) * ω * t : ℝ)) =
      (Real.cos ((a - b - 1) * ω * t) : ℂ) +
        Complex.I * (Real.sin ((a - b - 1) * ω * t) : ℂ) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
    simp [mul_comm]
  rw [hexp]
  apply Complex.ext
  · simp only [couplingCoeff1_def, couplingCoeff2_def, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  · simp only [couplingCoeff1_def, couplingCoeff2_def, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring

/-- Right-hand side of the linearized amplitude perturbation equation for `dρ_j/dt`. -/
noncomputable def linearizedRhoRHS {n : Type*} [Fintype n] (Δ : Matrix n n ℝ) (σ β μ : ℂ)
    (a b t : ℝ) (ρ θ : n → ℝ) (j : n) : ℝ :=
  -2 * σ.re * ρ j +
    lcAmplitude σ β ^ (a + b - 1) * ∑ k, Δ j k *
      ((a + b) * couplingCoeff1 μ a b (lcFrequency σ β) t * ρ k -
        (a - b) * couplingCoeff2 μ a b (lcFrequency σ β) t * θ k)

/-- Right-hand side of the linearized phase perturbation equation for `dθ_j/dt`. -/
noncomputable def linearizedThetaRHS {n : Type*} [Fintype n] (Δ : Matrix n n ℝ) (σ β μ : ℂ)
    (a b t : ℝ) (ρ θ : n → ℝ) (j : n) : ℝ :=
  -2 * β.im * (σ.re / β.re) * ρ j +
    lcAmplitude σ β ^ (a + b - 1) * ∑ k, Δ j k *
      ((a + b) * couplingCoeff2 μ a b (lcFrequency σ β) t * ρ k +
        (a - b) * couplingCoeff1 μ a b (lcFrequency σ β) t * θ k)

/-- Polar-modulated complex RHS along `W_k(t) = W_LC(t) (1 + r_k) exp(i φ_k)` after dividing out
`W_LC(t) exp(i φ_j)` and subtracting the limit-cycle frequency `i ω (1 + r_j)`, whose Fréchet
derivative at `(r, φ) = (0, 0)` yields the linearized `(ρ_j, θ_j)` system. -/
noncomputable def polarizedNetworkRHS {n : Type*} [Fintype n] (Δ : Matrix n n ℝ) (σ β μ : ℂ)
    (a b t : ℝ) (j : n) (p : (n → ℝ) × (n → ℝ)) : ℂ :=
  (σ * ((1 + p.1 j : ℝ) : ℂ) -
      β * (((lcAmplitude σ β * (1 + p.1 j)) ^ 2 * (1 + p.1 j) : ℝ) : ℂ) -
      Complex.I * (lcFrequency σ β : ℂ) * ((1 + p.1 j : ℝ) : ℂ)) +
    (lcAmplitude σ β ^ (a + b - 1) : ℝ) *
      (μ * Complex.exp (Complex.I * ((a - b - 1) * lcFrequency σ β * t : ℝ))) *
      Complex.exp (-Complex.I * (p.2 j : ℂ)) *
      ∑ k, (Δ j k : ℂ) *
        ((((1 + p.1 k) ^ (a + b) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((a - b) * p.2 k : ℝ) : ℂ)))

/-- Linearized differential operator `(v_ρ, v_θ) ↦ linearizedRhoRHS + i linearizedThetaRHS`. -/
noncomputable def linearizedPerturbLinearMap {n : Type*} [Fintype n] (Δ : Matrix n n ℝ)
    (σ β μ : ℂ) (a b t : ℝ) (j : n) : ((n → ℝ) × (n → ℝ)) →ₗ[ℝ] ℂ where
  toFun v :=
    (linearizedRhoRHS Δ σ β μ a b t v.1 v.2 j : ℂ) +
      Complex.I * (linearizedThetaRHS Δ σ β μ a b t v.1 v.2 j : ℂ)
  map_add' u v := by
    apply Complex.ext
    · simp only [linearizedRhoRHS, linearizedThetaRHS, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, one_mul, sub_self, add_zero]
      calc (-2 * σ.re * (u.1 j + v.1 j) +
              lcAmplitude σ β ^ (a + b - 1) *
                ∑ k, Δ j k *
                  ((a + b) * couplingCoeff1 μ a b (lcFrequency σ β) t * (u.1 k + v.1 k) -
                    (a - b) * couplingCoeff2 μ a b (lcFrequency σ β) t * (u.2 k + v.2 k)))
          = (-2 * σ.re * u.1 j + -2 * σ.re * v.1 j) +
              lcAmplitude σ β ^ (a + b - 1) *
                ∑ k, (Δ j k *
                    ((a + b) * couplingCoeff1 μ a b (lcFrequency σ β) t * u.1 k -
                      (a - b) * couplingCoeff2 μ a b (lcFrequency σ β) t * u.2 k) +
                  Δ j k *
                    ((a + b) * couplingCoeff1 μ a b (lcFrequency σ β) t * v.1 k -
                      (a - b) * couplingCoeff2 μ a b (lcFrequency σ β) t * v.2 k)) := by
            congr 1
            · ring
            · congr 1
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_add_distrib, mul_add]
            ring
    · simp only [linearizedRhoRHS, linearizedThetaRHS, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_add]
      calc (-2 * β.im * (σ.re / β.re) * (u.1 j + v.1 j) +
              lcAmplitude σ β ^ (a + b - 1) *
                ∑ k, Δ j k *
                  ((a + b) * couplingCoeff2 μ a b (lcFrequency σ β) t * (u.1 k + v.1 k) +
                    (a - b) * couplingCoeff1 μ a b (lcFrequency σ β) t * (u.2 k + v.2 k)))
          = (-2 * β.im * (σ.re / β.re) * u.1 j + -2 * β.im * (σ.re / β.re) * v.1 j) +
              lcAmplitude σ β ^ (a + b - 1) *
                ∑ k, (Δ j k *
                    ((a + b) * couplingCoeff2 μ a b (lcFrequency σ β) t * u.1 k +
                      (a - b) * couplingCoeff1 μ a b (lcFrequency σ β) t * u.2 k) +
                  Δ j k *
                    ((a + b) * couplingCoeff2 μ a b (lcFrequency σ β) t * v.1 k +
                      (a - b) * couplingCoeff1 μ a b (lcFrequency σ β) t * v.2 k)) := by
            congr 1
            · ring
            · congr 1
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_add_distrib, mul_add]
            ring
  map_smul' c v := by
    apply Complex.ext
    · simp only [linearizedRhoRHS, linearizedThetaRHS, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, one_mul, sub_self, add_zero]
      calc (-2 * σ.re * (c * v.1 j) +
              lcAmplitude σ β ^ (a + b - 1) *
                ∑ k, Δ j k *
                  ((a + b) * couplingCoeff1 μ a b (lcFrequency σ β) t * (c * v.1 k) -
                    (a - b) * couplingCoeff2 μ a b (lcFrequency σ β) t * (c * v.2 k)))
          = c * (-2 * σ.re * v.1 j) +
              lcAmplitude σ β ^ (a + b - 1) *
                ∑ k, c * (Δ j k *
                  ((a + b) * couplingCoeff1 μ a b (lcFrequency σ β) t * v.1 k -
                    (a - b) * couplingCoeff2 μ a b (lcFrequency σ β) t * v.2 k)) := by
            congr 1
            · ring
            · congr 1
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = _ := by
            rw [← Finset.mul_sum]
            ring
    · simp only [linearizedRhoRHS, linearizedThetaRHS, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_add]
      calc (-2 * β.im * (σ.re / β.re) * (c * v.1 j) +
              lcAmplitude σ β ^ (a + b - 1) *
                ∑ k, Δ j k *
                  ((a + b) * couplingCoeff2 μ a b (lcFrequency σ β) t * (c * v.1 k) +
                    (a - b) * couplingCoeff1 μ a b (lcFrequency σ β) t * (c * v.2 k)))
          = c * (-2 * β.im * (σ.re / β.re) * v.1 j) +
              lcAmplitude σ β ^ (a + b - 1) *
                ∑ k, c * (Δ j k *
                  ((a + b) * couplingCoeff2 μ a b (lcFrequency σ β) t * v.1 k +
                    (a - b) * couplingCoeff1 μ a b (lcFrequency σ β) t * v.2 k)) := by
            congr 1
            · ring
            · congr 1
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = _ := by
            rw [← Finset.mul_sum]
            ring

/-- First-order Fréchet derivative of `polarizedNetworkRHS` at `(0, 0)` equals
`linearizedRhoRHS + i linearizedThetaRHS` when row sums of `Δ` vanish. -/
theorem hasFDerivAt_polarizedNetworkRHS {n : Type*} [Fintype n] (Δ : Matrix n n ℝ)
    {σ β μ : ℂ} (h : IsSupercriticalSL σ β) (hrow : ∀ j, ∑ k, Δ j k = 0)
    (a b t : ℝ) (j : n) :
    HasFDerivAt (polarizedNetworkRHS Δ σ β μ a b t j)
      (ContinuousLinearMap.mk (linearizedPerturbLinearMap Δ σ β μ a b t j)
        (LinearMap.continuous_of_finiteDimensional
          (linearizedPerturbLinearMap Δ σ β μ a b t j)))
      (0, 0) := by
  let L₁ : ((n → ℝ) × (n → ℝ)) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj j |>.comp (ContinuousLinearMap.fst ℝ (n → ℝ) (n → ℝ))
  have hL₁ : ∀ v : (n → ℝ) × (n → ℝ), L₁ v = v.1 j := fun _ ↦ rfl
  have h1 : HasFDerivAt (fun p : (n → ℝ) × (n → ℝ) ↦ 1 + p.1 j) L₁ (0, 0) :=
    ((hasFDerivAt_const (1 : ℝ) (0, 0)).add L₁.hasFDerivAt).congr_fderiv (zero_add L₁)
  have hr_j : HasFDerivAt (fun p : (n → ℝ) × (n → ℝ) ↦ ((1 + p.1 j : ℝ) : ℂ))
      (Complex.ofRealCLM.comp L₁) (0, 0) :=
    Complex.ofRealCLM.hasFDerivAt.comp (0, 0) h1
  -- Local cubic term derivative at `p.1 j = 0`:
  have hcub_real : HasFDerivAt
      (fun p : (n → ℝ) × (n → ℝ) ↦
        (lcAmplitude σ β * (1 + p.1 j)) ^ 2 * (1 + p.1 j))
      ((3 * lcAmplitude σ β ^ 2 : ℝ) • L₁) (0, 0) := by
    have h2 : HasFDerivAt (fun p : (n → ℝ) × (n → ℝ) ↦ (1 + p.1 j) ^ 2)
        ((2 : ℝ) • L₁) (0, 0) := by
      simpa [hL₁] using h1.pow 2
    have h3 : HasFDerivAt (fun p : (n → ℝ) × (n → ℝ) ↦ (1 + p.1 j) ^ 3)
        ((3 : ℝ) • L₁) (0, 0) := by
      simpa [hL₁] using h1.pow 3
    have h4 : HasFDerivAt
        (fun p : (n → ℝ) × (n → ℝ) ↦ lcAmplitude σ β ^ 2 * (1 + p.1 j) ^ 3)
        ((3 * lcAmplitude σ β ^ 2 : ℝ) • L₁) (0, 0) := by
      simpa [smul_smul, mul_comm] using h3.const_mul (lcAmplitude σ β ^ 2)
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
    ring
  have hlocal : HasFDerivAt
      (fun p : (n → ℝ) × (n → ℝ) ↦
        σ * ((1 + p.1 j : ℝ) : ℂ) -
          β * (((lcAmplitude σ β * (1 + p.1 j)) ^ 2 * (1 + p.1 j) : ℝ) : ℂ) -
          Complex.I * (lcFrequency σ β : ℂ) * ((1 + p.1 j : ℝ) : ℂ))
      ((σ - β * ((3 * lcAmplitude σ β ^ 2 : ℝ) : ℂ) -
          Complex.I * (lcFrequency σ β : ℂ)) •
        (Complex.ofRealCLM.comp L₁)) (0, 0) := by
    have hc := Complex.ofRealCLM.hasFDerivAt.comp (0, 0) hcub_real
    have hsub := ((hr_j.const_mul σ).sub (hc.const_mul β)).sub
      (hr_j.const_mul (Complex.I * (lcFrequency σ β : ℂ)))
    refine hsub.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul]
    push_cast
    ring
  -- Coupling term derivative at `(0, 0)`:
  let E : ℂ := ((lcAmplitude σ β ^ (a + b - 1) : ℝ) : ℂ) *
    (μ * Complex.exp (Complex.I * ((a - b - 1) * lcFrequency σ β * t : ℝ)))
  have hphi_j : HasFDerivAt (fun p : (n → ℝ) × (n → ℝ) ↦
      Complex.exp (-Complex.I * (p.2 j : ℂ)))
      ((-Complex.I) • (Complex.ofRealCLM.comp
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (n → ℝ) (n → ℝ)))))
      (0, 0) := by
    let L₂ : ((n → ℝ) × (n → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (n → ℝ) (n → ℝ))
    have h2 : HasFDerivAt (fun p : (n → ℝ) × (n → ℝ) ↦ -Complex.I * (p.2 j : ℂ))
        ((-Complex.I) • (Complex.ofRealCLM.comp L₂)) (0, 0) :=
      (Complex.ofRealCLM.hasFDerivAt.comp (0, 0) L₂.hasFDerivAt).const_mul (-Complex.I)
    have hexp := (Complex.hasDerivAt_exp _).comp_hasFDerivAt (0, 0) h2
    refine hexp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [L₂]
  have hk_term : ∀ k : n, HasFDerivAt
      (fun p : (n → ℝ) × (n → ℝ) ↦
        (((1 + p.1 k) ^ (a + b) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((a - b) * p.2 k : ℝ) : ℂ)))
      (((a + b : ℝ) : ℂ) • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (n → ℝ) (n → ℝ)))) +
        (Complex.I * ((a - b : ℝ) : ℂ)) • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (n → ℝ) (n → ℝ)))))
      (0, 0) := by
    intro k
    let L₁k : ((n → ℝ) × (n → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (n → ℝ) (n → ℝ))
    let L₂k : ((n → ℝ) × (n → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (n → ℝ) (n → ℝ))
    have hrk : HasFDerivAt (fun p : (n → ℝ) × (n → ℝ) ↦ (1 + p.1 k) ^ (a + b))
        ((a + b) • L₁k) (0, 0) := by
      have hbase : HasFDerivAt (fun p : (n → ℝ) × (n → ℝ) ↦ 1 + p.1 k) L₁k (0, 0) :=
        ((hasFDerivAt_const (1 : ℝ) (0, 0)).add L₁k.hasFDerivAt).congr_fderiv (zero_add L₁k)
      have hne : (1 + (0 : n → ℝ) k) ≠ 0 := by simp
      have hrp := (Real.hasDerivAt_rpow_const (p := a + b) (Or.inl hne)).comp_hasFDerivAt
        (0, 0) hbase
      refine hrp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [L₁k]
    have hrkC := Complex.ofRealCLM.hasFDerivAt.comp (0, 0) hrk
    have hthk : HasFDerivAt
        (fun p : (n → ℝ) × (n → ℝ) ↦ Complex.exp (Complex.I * (((a - b) * p.2 k : ℝ) : ℂ)))
        ((Complex.I * ((a - b : ℝ) : ℂ)) • (Complex.ofRealCLM.comp L₂k)) (0, 0) := by
      have hlin : HasFDerivAt (fun p : (n → ℝ) × (n → ℝ) ↦ (a - b) * p.2 k)
          ((a - b) • L₂k) (0, 0) := L₂k.hasFDerivAt.const_mul (a - b)
      have hlinC := (Complex.ofRealCLM.hasFDerivAt.comp (0, 0) hlin).const_mul Complex.I
      have hexp := (Complex.hasDerivAt_exp _).comp_hasFDerivAt (0, 0) hlinC
      refine hexp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [L₂k, mul_assoc]
    have hprod := hrkC.mul hthk
    refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, Pi.zero_apply, add_zero, Real.one_rpow, Complex.ofReal_one,
      mul_zero, Complex.ofReal_zero, Complex.exp_zero, smul_eq_mul, one_mul, L₁k, L₂k]
    push_cast
    ring
  have hsum : HasFDerivAt
      (fun p : (n → ℝ) × (n → ℝ) ↦ ∑ k, (Δ j k : ℂ) *
        ((((1 + p.1 k) ^ (a + b) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((a - b) * p.2 k : ℝ) : ℂ))))
      (∑ k, (Δ j k : ℂ) •
        (((a + b : ℝ) : ℂ) • (Complex.ofRealCLM.comp
            ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (n → ℝ) (n → ℝ)))) +
          (Complex.I * ((a - b : ℝ) : ℂ)) • (Complex.ofRealCLM.comp
            ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (n → ℝ) (n → ℝ))))))
      (0, 0) :=
    (HasFDerivAt.sum fun k _ ↦ (hk_term k).const_mul (Δ j k : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦
        (Finset.sum_apply p Finset.univ fun k (q : (n → ℝ) × (n → ℝ)) ↦
          (Δ j k : ℂ) * ((((1 + q.1 k) ^ (a + b) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((a - b) * q.2 k : ℝ) : ℂ)))).symm)
  have hsum_zero_val : (∑ k, (Δ j k : ℂ) *
      ((((1 + (0 : n → ℝ) k) ^ (a + b) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((a - b) * (0 : n → ℝ) k : ℝ) : ℂ)))) = 0 := by
    simp only [Pi.zero_apply, add_zero, Real.one_rpow, Complex.ofReal_one, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero, mul_one]
    exact_mod_cast hrow j
  have hcoupling : HasFDerivAt
      (fun p : (n → ℝ) × (n → ℝ) ↦ E * Complex.exp (-Complex.I * (p.2 j : ℂ)) *
        ∑ k, (Δ j k : ℂ) *
          ((((1 + p.1 k) ^ (a + b) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((a - b) * p.2 k : ℝ) : ℂ))))
      (E • (∑ k, (Δ j k : ℂ) •
        (((a + b : ℝ) : ℂ) • (Complex.ofRealCLM.comp
            ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (n → ℝ) (n → ℝ)))) +
          (Complex.I * ((a - b : ℝ) : ℂ)) • (Complex.ofRealCLM.comp
            ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (n → ℝ) (n → ℝ)))))) +
        (0 : ℂ) • ((-Complex.I) • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (n → ℝ) (n → ℝ))))))
      (0, 0) := by
    have hm := (hphi_j.const_mul E).mul hsum
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [Pi.zero_apply, add_zero, Real.one_rpow, Complex.ofReal_one, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero, mul_one]
    have h0 : (∑ k, (Δ j k : ℂ)) = 0 := by exact_mod_cast hrow j
    simp [h0, mul_assoc]
  refine (hlocal.add hcoupling).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  dsimp [linearizedPerturbLinearMap]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply, hL₁, zero_smul, add_zero, smul_eq_mul]
  have hloc_coeff :
      (σ - β * ((3 * lcAmplitude σ β ^ 2 : ℝ) : ℂ) - Complex.I * (lcFrequency σ β : ℂ)) *
        (v.1 j : ℂ) =
      ((-2 * σ.re * v.1 j : ℝ) : ℂ) +
        Complex.I * ((-2 * β.im * (σ.re / β.re) * v.1 j : ℝ) : ℂ) := by
    rw [lcAmplitude_sq h]
    apply Complex.ext
    · simp [lcFrequency_def]; field_simp [h.2.ne']; ring
    · simp [lcFrequency_def]; ring
  have hE_eq : E = ((lcAmplitude σ β ^ (a + b - 1) : ℝ) : ℂ) *
      ((couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) +
        Complex.I * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ)) := by
    dsimp [E]
    rw [couplingCoeff1_add_I_mul_couplingCoeff2]
  rw [hloc_coeff, hE_eq]
  dsimp [linearizedRhoRHS, linearizedThetaRHS]
  apply Complex.ext
  · simp only [neg_mul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_div, mul_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.add_re,
      Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, zero_mul, add_zero, Complex.I_re,
      Complex.div_ofReal_re, Complex.div_ofReal_im, zero_div, Complex.I_im, sub_self, neg_zero,
      Complex.add_im, one_mul, zero_add, Complex.re_sum, Complex.sub_re, Complex.sub_im,
      Complex.im_sum, Complex.ofReal_sum, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Finset.sum_const_zero, Complex.neg_im, add_right_inj]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [neg_mul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_div, mul_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.add_im,
      Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, neg_zero,
      Complex.I_re, Complex.div_ofReal_re, Complex.div_ofReal_im, zero_div, Complex.I_im,
      one_mul, zero_add, Complex.add_re, sub_self, Complex.im_sum, Complex.sub_re, Complex.sub_im,
      Complex.re_sum, Complex.ofReal_sum, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Finset.sum_const_zero, Complex.neg_re, add_right_inj]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

end Linearization

/-! ### Eigenmode Projection onto `2 × 2` Mode Jacobians -/

section EigenmodeReduction

/-- Uncoupled `2 × 2` Jacobian `J₀` of an isolated Stuart–Landau oscillator along its limit cycle.
-/
noncomputable def modeJacobian0 (σ β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => (-2 * σ.re : ℝ)
    | 0, 1 => 0
    | 1, 0 => (-2 * β.im * (σ.re / β.re) : ℝ)
    | 1, 1 => 0

/-- Definitional unfolding of `modeJacobian0`. -/
theorem modeJacobian0_def (σ β : ℂ) :
    modeJacobian0 σ β = Matrix.of fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => (-2 * σ.re : ℝ)
      | 0, 1 => 0
      | 1, 0 => (-2 * β.im * (σ.re / β.re) : ℝ)
      | 1, 1 => 0 := rfl

/-- Entrywise evaluation of `modeJacobian0`. -/
@[simp, grind =]
theorem modeJacobian0_apply (σ β : ℂ) (i j : Fin 2) :
    modeJacobian0 σ β i j =
      match i, j with
      | 0, 0 => (-2 * σ.re : ℝ)
      | 0, 1 => 0
      | 1, 0 => (-2 * β.im * (σ.re / β.re) : ℝ)
      | 1, 1 => 0 := rfl

/-- Trace of `modeJacobian0`: `tr J₀ = -2 σ_Re`. -/
theorem trace_modeJacobian0 (σ β : ℂ) :
    Matrix.trace (modeJacobian0 σ β) = (-2 * σ.re : ℝ) := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Determinant of `modeJacobian0`: `det J₀ = 0`. -/
theorem det_modeJacobian0 (σ β : ℂ) :
    Matrix.det (modeJacobian0 σ β) = 0 := by
  simp [Matrix.det_fin_two]

/-- Time-dependent `2 × 2` complex mode Jacobian `J_α(t)` associated with Laplacian eigenvalue
`Λ` (`\eqref{eq:SLLinearmodelGraphTimDep}`). -/
noncomputable def modeJacobian (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := ((lcAmplitude σ β ^ (a + b - 1) : ℝ) : ℂ) * Λ
  let T₁ : ℂ := (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ)
  let T₂ : ℂ := (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ)
  modeJacobian0 σ β + c • Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => ((a + b : ℝ) : ℂ) * T₁
    | 0, 1 => -((a - b : ℝ) : ℂ) * T₂
    | 1, 0 => ((a + b : ℝ) : ℂ) * T₂
    | 1, 1 => ((a - b : ℝ) : ℂ) * T₁

/-- Definitional unfolding of `modeJacobian`. -/
theorem modeJacobian_def (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ) (t : ℝ) :
    modeJacobian σ β μ a b Λ t =
      let c : ℂ := ((lcAmplitude σ β ^ (a + b - 1) : ℝ) : ℂ) * Λ
      let T₁ : ℂ := (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ)
      let T₂ : ℂ := (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ)
      modeJacobian0 σ β + c • Matrix.of fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => ((a + b : ℝ) : ℂ) * T₁
        | 0, 1 => -((a - b : ℝ) : ℂ) * T₂
        | 1, 0 => ((a + b : ℝ) : ℂ) * T₂
        | 1, 1 => ((a - b : ℝ) : ℂ) * T₁ := rfl

/-- Entrywise evaluation of `modeJacobian`. -/
@[simp, grind =]
theorem modeJacobian_apply (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ) (t : ℝ) (i j : Fin 2) :
    modeJacobian σ β μ a b Λ t i j =
      modeJacobian0 σ β i j +
        ((lcAmplitude σ β ^ (a + b - 1) : ℝ) : ℂ) * Λ *
          match i, j with
          | 0, 0 => ((a + b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ)
          | 0, 1 => -((a - b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ)
          | 1, 0 => ((a + b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ)
          | 1, 1 => ((a - b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) := by
  simp [modeJacobian_def, mul_assoc]

/-- For the zero Laplacian eigenvalue `Λ = 0`, `modeJacobian` reduces to the constant isolated
Jacobian `modeJacobian0 σ β`. -/
theorem modeJacobian_zero_eigenvalue (σ β μ : ℂ) (a b t : ℝ) :
    modeJacobian σ β μ a b 0 t = modeJacobian0 σ β := by
  ext i j
  simp [modeJacobian_apply]

/-- When `(a - b - 1) * lcFrequency σ β ≠ 0`, `modeJacobian` is `T`-periodic with period
`T = 2 * π / ((a - b - 1) * lcFrequency σ β)`. -/
theorem modeJacobian_periodic (σ β μ : ℂ) (a b : ℝ) (Λ : ℂ)
    (hΩ : (a - b - 1) * lcFrequency σ β ≠ 0) :
    Function.Periodic (modeJacobian σ β μ a b Λ)
      (2 * Real.pi / ((a - b - 1) * lcFrequency σ β)) := by
  intro t
  have harg : (a - b - 1) * lcFrequency σ β *
      (t + 2 * Real.pi / ((a - b - 1) * lcFrequency σ β)) =
      (a - b - 1) * lcFrequency σ β * t + 2 * Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ hΩ]
  have hT₁ : couplingCoeff1 μ a b (lcFrequency σ β)
      (t + 2 * Real.pi / ((a - b - 1) * lcFrequency σ β)) =
      couplingCoeff1 μ a b (lcFrequency σ β) t := by
    simp [couplingCoeff1_def, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hT₂ : couplingCoeff2 μ a b (lcFrequency σ β)
      (t + 2 * Real.pi / ((a - b - 1) * lcFrequency σ β)) =
      couplingCoeff2 μ a b (lcFrequency σ β) t := by
    simp [couplingCoeff2_def, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [modeJacobian_apply, hT₁, hT₂]

/-- **Eigenmode decoupling theorem**: if `{Ψ^{(α)}}` is a family of eigenvectors of `Δ` with
eigenvalues `Λ^{(α)}` and each mode `(ρ̂_α, θ̂_α)` solves `d/dt [ρ̂_α, θ̂_α] = J_α(t) [ρ̂_α, θ̂_α]`,
then the superpositions `ρ_j(t) = ∑ α, ρ̂_α(t) Ψ_j^{(α)}` and `θ_j(t) = ∑ α, θ̂_α(t) Ψ_j^{(α)}`
solve the coupled linearized system `\eqref{eq:SLLinearmodelGraph2}`. -/
theorem modeJacobian_decoupling {n ι : Type*} [Fintype n] [Fintype ι]
    (Δ : Matrix n n ℝ) (σ β μ : ℂ) (a b : ℝ)
    (Ψ : ι → n → ℂ) (Λ : ι → ℂ)
    (heig : ∀ α j, ∑ k, (Δ j k : ℂ) * Ψ α k = Λ α * Ψ α j)
    (ρHat θHat : ι → ℝ → ℂ) (t : ℝ)
    (hmode : ∀ α, HasDerivAt (fun s ↦ ![ρHat α s, θHat α s])
      (modeJacobian σ β μ a b (Λ α) t *ᵥ ![ρHat α t, θHat α t]) t) :
    ∀ j,
      HasDerivAt (fun s ↦ ∑ α, ρHat α s * Ψ α j)
        ((-2 * σ.re : ℝ) * (∑ α, ρHat α t * Ψ α j) +
          ((lcAmplitude σ β ^ (a + b - 1) : ℝ) : ℂ) * ∑ k, (Δ j k : ℂ) *
            (((a + b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
                (∑ α, ρHat α t * Ψ α k) -
              ((a - b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
                (∑ α, θHat α t * Ψ α k))) t ∧
      HasDerivAt (fun s ↦ ∑ α, θHat α s * Ψ α j)
        ((-2 * β.im * (σ.re / β.re) : ℝ) * (∑ α, ρHat α t * Ψ α j) +
          ((lcAmplitude σ β ^ (a + b - 1) : ℝ) : ℂ) * ∑ k, (Δ j k : ℂ) *
            (((a + b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
                (∑ α, ρHat α t * Ψ α k) +
              ((a - b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
                (∑ α, θHat α t * Ψ α k))) t := by
  intro j
  have hcomp : ∀ α,
      HasDerivAt (ρHat α) ((modeJacobian σ β μ a b (Λ α) t *ᵥ ![ρHat α t, θHat α t]) 0) t ∧
      HasDerivAt (θHat α) ((modeJacobian σ β μ a b (Λ α) t *ᵥ ![ρHat α t, θHat α t]) 1) t := by
    intro α
    have hm := hmode α
    let p0 : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (0 : Fin 2)
    let p1 : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (1 : Fin 2)
    exact ⟨(p0.hasFDerivAt.comp_hasDerivAt t hm).congr_deriv (by simp [p0]),
      (p1.hasFDerivAt.comp_hasDerivAt t hm).congr_deriv (by simp [p1])⟩
  refine ⟨?_, ?_⟩
  · have hd :=
      (HasDerivAt.sum (u := Finset.univ) fun α _ ↦
        (hcomp α).1.mul_const (Ψ α j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦
        (Finset.sum_apply s Finset.univ fun α s ↦ ρHat α s * Ψ α j).symm)
    refine hd.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, modeJacobian_apply, modeJacobian0_apply]
    have hsw1 : ∑ k, (Δ j k : ℂ) *
        (((a + b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
            (∑ α, ρHat α t * Ψ α k) -
          ((a - b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
            (∑ α, θHat α t * Ψ α k)) =
        ∑ α, Λ α *
          (((a + b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) * ρHat α t -
            ((a - b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) * θHat α t) *
          Ψ α j := by
      calc ∑ k, (Δ j k : ℂ) *
              (((a + b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
                  (∑ α, ρHat α t * Ψ α k) -
                ((a - b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
                  (∑ α, θHat α t * Ψ α k))
          = ∑ k, ∑ α, (Δ j k : ℂ) *
              (((a + b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
                  (ρHat α t * Ψ α k) -
                ((a - b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
                  (θHat α t * Ψ α k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        _ = ∑ α, ∑ k, (Δ j k : ℂ) *
              (((a + b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
                  (ρHat α t * Ψ α k) -
                ((a - b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
                  (θHat α t * Ψ α k)) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have he := heig α j
            calc ∑ k, (Δ j k : ℂ) *
                    (((a + b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
                        (ρHat α t * Ψ α k) -
                      ((a - b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
                        (θHat α t * Ψ α k))
                = (((a + b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) * ρHat α t -
                    ((a - b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) * θHat α t) *
                    ∑ k, (Δ j k : ℂ) * Ψ α k := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ by ring
              _ = _ := by rw [he]; ring
    rw [hsw1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  · have hd :=
      (HasDerivAt.sum (u := Finset.univ) fun α _ ↦
        (hcomp α).2.mul_const (Ψ α j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦
        (Finset.sum_apply s Finset.univ fun α s ↦ θHat α s * Ψ α j).symm)
    refine hd.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, modeJacobian_apply, modeJacobian0_apply]
    have hsw2 : ∑ k, (Δ j k : ℂ) *
        (((a + b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
            (∑ α, ρHat α t * Ψ α k) +
          ((a - b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
            (∑ α, θHat α t * Ψ α k)) =
        ∑ α, Λ α *
          (((a + b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) * ρHat α t +
            ((a - b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) * θHat α t) *
          Ψ α j := by
      calc ∑ k, (Δ j k : ℂ) *
              (((a + b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
                  (∑ α, ρHat α t * Ψ α k) +
                ((a - b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
                  (∑ α, θHat α t * Ψ α k))
          = ∑ k, ∑ α, (Δ j k : ℂ) *
              (((a + b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
                  (ρHat α t * Ψ α k) +
                ((a - b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
                  (θHat α t * Ψ α k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ α, ∑ k, (Δ j k : ℂ) *
              (((a + b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
                  (ρHat α t * Ψ α k) +
                ((a - b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
                  (θHat α t * Ψ α k)) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have he := heig α j
            calc ∑ k, (Δ j k : ℂ) *
                    (((a + b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) *
                        (ρHat α t * Ψ α k) +
                      ((a - b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) *
                        (θHat α t * Ψ α k))
                = (((a + b : ℝ) : ℂ) * (couplingCoeff2 μ a b (lcFrequency σ β) t : ℂ) * ρHat α t +
                    ((a - b : ℝ) : ℂ) * (couplingCoeff1 μ a b (lcFrequency σ β) t : ℂ) * θHat α t) *
                    ∑ k, (Δ j k : ℂ) * Ψ α k := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ by ring
              _ = _ := by rw [he]; ring
    rw [hsw2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ by ring

end EigenmodeReduction

end Papers.arxiv_2510_15658
