module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00268.KBMAveraging
public import Papers.arxiv_2504_00268.UniformInverse

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Second-Order Reduced Nonlinearity, Cubic Expansion, and Rescaling Bridge

Formalizes the reduced second-order nonlinearity $G(Y)$ in `\eqref{zdotdot}`, bidirectional ODE
equivalence between the planar polynomial system `\eqref{ODE1}` and the reduced second-order ODE
(`secondOrder_ode_of_planar_sol`, `planar_sol_of_secondOrder_ode`), the explicit matrix operators
$\mathcal{S}_k(A, B), \mathcal{T}(A, B)$ and quadratic/cubic coefficients $\mathcal{G}_2,
\mathcal{G}_3$ in `\eqref{G3}`, the exact remainder decomposition (`reducedRemainder_decomp`),
and the amplitude-time rescaling bridge `\eqref{varsigma1}`–`\eqref{varsigma2}` (`rescaled_ode_iff`,
`rescaledRemainder_polar_bounds`) for `arXiv:2504.00268`.

All proofs use standard Lean axioms only.

## Main declarations

* `Papers.«arxiv-2504.00268».reducedNonlinearity`: reduced second-order nonlinearity $G(Y)$ in
  `\eqref{zdotdot}`.
* `Papers.«arxiv-2504.00268».secondOrder_ode_of_planar_sol`,
  `Papers.«arxiv-2504.00268».planar_sol_of_secondOrder_ode`: forward reduction from `\eqref{ODE1}`
  to `\eqref{zdotdot}` and converse lifting of solutions (preserving periodicity and
  non-constancy).
* `Papers.«arxiv-2504.00268».derivOpS`, `Papers.«arxiv-2504.00268».quadCrossOpT`,
  `Papers.«arxiv-2504.00268».reducedQuadCoeff`, `Papers.«arxiv-2504.00268».reducedCubicCoeff`,
  `Papers.«arxiv-2504.00268».reducedRemainder`: explicit quadratic and cubic expansion operators
  and coefficients `\eqref{G3}` with exact identities `derivOpS_dot_monomialVec`,
  `quadCrossOpT_dot_monomialVec`, and `reducedRemainder_decomp`.
* `Papers.«arxiv-2504.00268».rescaledRemainder`, `Papers.«arxiv-2504.00268».rescaled_ode_iff`,
  `Papers.«arxiv-2504.00268».rescaledRemainder_polar_bounds`: amplitude-time rescaling
  `\eqref{varsigma1}`–`\eqref{varsigma2}` and polar $C^1$ remainder estimates.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Section 1 (`\label{zdotdot}`), Section 2 (`\label{varsigma1}`, `\label{varsigma10}`,
    `\label{G3}`, `\label{varsigma2}`): `reducedNonlinearity`, `secondOrder_ode_of_planar_sol`,
    `planar_sol_of_secondOrder_ode`, `derivOpS`, `quadCrossOpT`, `reducedQuadCoeff`,
    `reducedCubicCoeff`, `reducedRemainder`, `rescaledRemainder`, `rescaled_ode_iff`,
    `rescaledRemainder_polar_bounds`.
-/

public section

open Asymptotics Filter Function Matrix Metric Real Set Topology

namespace Papers.arxiv_2504_00268

/-! ### 1. Second-Order Reduced Nonlinearity $G(Y)$ and ODE Equivalence -/

/-- Reduced second-order nonlinearity $G(Y)$ from `\eqref{zdotdot}`:
$G(Y) = \Pi_2(\Gamma J (\mathcal{H}^{-1}(Y) - \Gamma^{-1} Y) +
\Gamma \Psi(\mathcal{H}^{-1}(Y)) + \nabla \mathcal{G}(\mathcal{H}^{-1}(Y)) \cdot
\mathcal{F}(\mathcal{H}^{-1}(Y)))$. -/
noncomputable def reducedNonlinearity (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (Y : Fin 2 → ℝ) : ℝ :=
  let X := Hinv Y
  let K := X - Γ⁻¹.mulVec Y
  ((Γ * J).mulVec K) 1 +
    (Γ.mulVec (polyNonlinearity n φ X)) 1 +
    (fderiv ℝ (polyNonlinearPart m Θ) X (polyVectorField J n φ X)) 1

theorem reducedNonlinearity_def (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    reducedNonlinearity J Γ n m φ Θ Hinv = fun Y ↦
      let X := Hinv Y
      let K := X - Γ⁻¹.mulVec Y
      ((Γ * J).mulVec K) 1 +
        (Γ.mulVec (polyNonlinearity n φ X)) 1 +
        (fderiv ℝ (polyNonlinearPart m Θ) X (polyVectorField J n φ X)) 1 := by
  rfl

@[simp] theorem reducedNonlinearity_apply (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (Y : Fin 2 → ℝ) :
    reducedNonlinearity J Γ n m φ Θ Hinv Y =
      ((Γ * J).mulVec (Hinv Y - Γ⁻¹.mulVec Y)) 1 +
        (Γ.mulVec (polyNonlinearity n φ (Hinv Y))) 1 +
        (fderiv ℝ (polyNonlinearPart m Θ) (Hinv Y) (polyVectorField J n φ (Hinv Y))) 1 := by
  rfl

private lemma fin_two_vec_eta (Y : Fin 2 → ℝ) : ![Y 0, Y 1] = Y := by
  ext i; fin_cases i <;> rfl

private lemma hasDerivAt_fin_two {f₀ f₁ : ℝ → ℝ} {a₀ a₁ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s]) ![a₀, a₁] t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s (i : Fin 2) ↦ ![f₀ s, f₁ s] i)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (![a₀, a₁] i)) t := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa using h₀.hasFDerivAt
    · simpa using h₁.hasFDerivAt
  refine hpi.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro s
  ext i; fin_cases i <;> simp

private lemma fderiv_polyCoordMap_polyVectorField_coords
    {J Γ : Matrix (Fin 2) (Fin 2) ℝ} {n m : ℕ}
    {φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {X Y : Fin 2 → ℝ}
    (hconc : IsConcordant J Γ) (hΓ : Γ.det ≠ 0)
    (hcond : SatisfiesSecondOrderCond (polyVectorField J n φ) (polyCoordMap Γ m Θ))
    (hHY : polyCoordMap Γ m Θ X = Y) (hinvY : Hinv Y = X) :
    (fderiv ℝ (polyCoordMap Γ m Θ) X (polyVectorField J n φ X)) 0 = Y 1 ∧
    (fderiv ℝ (polyCoordMap Γ m Θ) X (polyVectorField J n φ X)) 1 =
      J.trace * Y 1 - J.det * Y 0 + reducedNonlinearity J Γ n m φ Θ Hinv Y := by
  constructor
  · let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    have hcomp : fderiv ℝ (fun p ↦ polyCoordMap Γ m Θ p 0) X =
        p0.comp (fderiv ℝ (polyCoordMap Γ m Θ) X) :=
      (p0.hasFDerivAt.comp X
        ((contDiff_polyCoordMap Γ m Θ).differentiable (by simp) X).hasFDerivAt).fderiv
    have heval : (fderiv ℝ (polyCoordMap Γ m Θ) X (polyVectorField J n φ X)) 0 =
        fderiv ℝ (fun p ↦ polyCoordMap Γ m Θ p 0) X (polyVectorField J n φ X) := by
      rw [hcomp]; rfl
    rw [heval, (satisfiesSecondOrderCond_iff _ _).mp hcond X, hHY]
  · rw [fderiv_polyCoordMap_apply, polyVectorField_apply, mulVec_add, mulVec_mulVec]
    have hsplit : (Γ * J).mulVec X =
        (Γ * J * Γ⁻¹).mulVec Y + (Γ * J).mulVec (X - Γ⁻¹.mulVec Y) := by
      rw [mulVec_sub, mulVec_mulVec]; abel
    rw [hsplit, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      concordant_conj_mulVec_one hconc hΓ Y, reducedNonlinearity_apply, hinvY,
      polyVectorField_apply]
    ring

/-- Forward ODE reduction (`\eqref{zdotdot}`): if `X` solves the planar polynomial ODE
$\dot{X} = \mathcal{F}(X)$ and `Hinv` is a left inverse of $\mathcal{H}$ along the transformed
orbit $Y(t) = \mathcal{H}(X(t))$, then $(z(t), z'(t)) = (Y_0(t), Y_1(t))$ solves the reduced
second-order ODE $\ddot{z} = \tau \dot{z} - \delta z + G(z, \dot{z})$. -/
theorem secondOrder_ode_of_planar_sol
    {J Γ : Matrix (Fin 2) (Fin 2) ℝ} {n m : ℕ}
    {φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {X : ℝ → Fin 2 → ℝ}
    (hconc : IsConcordant J Γ) (hΓ : Γ.det ≠ 0)
    (hcond : SatisfiesSecondOrderCond (polyVectorField J n φ) (polyCoordMap Γ m Θ))
    (hX : ∀ t, HasDerivAt X (polyVectorField J n φ (X t)) t)
    (hinv : ∀ t, Hinv (polyCoordMap Γ m Θ (X t)) = X t) :
    let Y := fun t ↦ polyCoordMap Γ m Θ (X t)
    let z := fun t ↦ Y t 0
    let z' := fun t ↦ Y t 1
    (∀ t, HasDerivAt z (z' t) t) ∧
    (∀ t, HasDerivAt z' (J.trace * z' t - J.det * z t +
      reducedNonlinearity J Γ n m φ Θ Hinv ![z t, z' t]) t) := by
  intro Y z z'
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · exact hasDerivAt_comp_zero_of_secondOrderCond (hX t)
      ((contDiff_polyCoordMap Γ m Θ).differentiable (by simp) (X t)) hcond
  · let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hY_deriv : HasDerivAt Y
        (fderiv ℝ (polyCoordMap Γ m Θ) (X t) (polyVectorField J n φ (X t))) t :=
      (((contDiff_polyCoordMap Γ m Θ).differentiable (by simp) (X t)).hasFDerivAt).comp_hasDerivAt
        t (hX t)
    have hz'_deriv : HasDerivAt z'
        ((fderiv ℝ (polyCoordMap Γ m Θ) (X t) (polyVectorField J n φ (X t))) 1) t :=
      p1.hasFDerivAt.comp_hasDerivAt t hY_deriv
    have hcoord := (fderiv_polyCoordMap_polyVectorField_coords hconc hΓ hcond rfl (hinv t)).2
    have heta : ![z t, z' t] = Y t := fin_two_vec_eta (Y t)
    rw [heta]
    exact hz'_deriv.congr_deriv hcoord

/-- Converse ODE lifting (`\eqref{zdotdot}` → `\eqref{ODE1}`): any solution `(z, z')` of the
reduced second-order ODE staying in an open domain `U` where `Hinv` is a differentiable right
inverse of $\mathcal{H}$ lifts via $X(t) = \mathcal{H}^{-1}(z(t), z'(t))$ to a genuine solution
of the planar polynomial system $\dot{X} = \mathcal{F}(X)$ with $\mathcal{H}(X(t)) =
(z(t), z'(t))$, preserving periodicity and non-constancy. -/
theorem planar_sol_of_secondOrder_ode
    {J Γ : Matrix (Fin 2) (Fin 2) ℝ} {n m : ℕ}
    {φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {U : Set (Fin 2 → ℝ)}
    {z z' : ℝ → ℝ}
    (hconc : IsConcordant J Γ) (hΓ : Γ.det ≠ 0)
    (hcond : SatisfiesSecondOrderCond (polyVectorField J n φ) (polyCoordMap Γ m Θ))
    (hU : IsOpen U) (hHinv_diff : DifferentiableOn ℝ Hinv U)
    (hHinv_inv : ∀ Y ∈ U, polyCoordMap Γ m Θ (Hinv Y) = Y)
    (hz : ∀ t, HasDerivAt z (z' t) t)
    (hmem : ∀ t, ![z t, z' t] ∈ U)
    (hz' : ∀ t, HasDerivAt z' (J.trace * z' t - J.det * z t +
      reducedNonlinearity J Γ n m φ Θ Hinv ![z t, z' t]) t) :
    let X := fun t ↦ Hinv ![z t, z' t]
    (∀ t, HasDerivAt X (polyVectorField J n φ (X t)) t) ∧
    (∀ t, polyCoordMap Γ m Θ (X t) = ![z t, z' t]) ∧
    (∀ T, Periodic z T → Periodic z' T → Periodic X T) ∧
    ((∃ t₁ t₂, z t₁ ≠ z t₂) → ∃ t₁ t₂, X t₁ ≠ X t₂) := by
  intro X
  have hHX : ∀ t, polyCoordMap Γ m Θ (X t) = ![z t, z' t] := fun t ↦ hHinv_inv _ (hmem t)
  refine ⟨fun t ↦ ?_, hHX, ?_, ?_⟩
  · set Y : ℝ → Fin 2 → ℝ := fun s ↦ ![z s, z' s]
    set Y' : Fin 2 → ℝ := ![z' t, J.trace * z' t - J.det * z t +
      reducedNonlinearity J Γ n m φ Θ Hinv (Y t)]
    have hY_deriv : HasDerivAt Y Y' t := hasDerivAt_fin_two (hz t) (hz' t)
    have hHinv_at : DifferentiableAt ℝ Hinv (Y t) :=
      hHinv_diff.differentiableAt (hU.mem_nhds (hmem t))
    have hX_deriv : HasDerivAt X (fderiv ℝ Hinv (Y t) Y') t :=
      hHinv_at.hasFDerivAt.comp_hasDerivAt t hY_deriv
    have hcomp_right :
        (fderiv ℝ (polyCoordMap Γ m Θ) (X t)).comp (fderiv ℝ Hinv (Y t)) =
          ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
      have hc : HasFDerivAt (fun Z ↦ polyCoordMap Γ m Θ (Hinv Z))
          ((fderiv ℝ (polyCoordMap Γ m Θ) (X t)).comp (fderiv ℝ Hinv (Y t))) (Y t) :=
        ((contDiff_polyCoordMap Γ m Θ).differentiable (by simp) (X t)).hasFDerivAt.comp (Y t)
          hHinv_at.hasFDerivAt
      have hev : (fun Z ↦ polyCoordMap Γ m Θ (Hinv Z)) =ᶠ[𝓝 (Y t)] id :=
        Filter.eventually_of_mem (hU.mem_nhds (hmem t)) fun Z hZ ↦ hHinv_inv Z hZ
      exact (hc.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (Y t))
    have hcomp_left :
        (fderiv ℝ Hinv (Y t)).toLinearMap * (fderiv ℝ (polyCoordMap Γ m Θ) (X t)).toLinearMap =
          1 := by
      refine mul_eq_one_comm.mp ?_
      apply LinearMap.ext
      intro v
      exact congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L v) hcomp_right
    have hDF_eq : fderiv ℝ (polyCoordMap Γ m Θ) (X t) (polyVectorField J n φ (X t)) = Y' := by
      have hc := fderiv_polyCoordMap_polyVectorField_coords hconc hΓ hcond (hHX t) rfl
      ext i; fin_cases i
      · simpa [Y, Y'] using hc.1
      · simpa [Y, Y'] using hc.2
    refine hX_deriv.congr_deriv ?_
    rw [← hDF_eq]
    exact LinearMap.congr_fun hcomp_left (polyVectorField J n φ (X t))
  · intro T hzT hz'T t
    change Hinv ![z (t + T), z' (t + T)] = Hinv ![z t, z' t]
    rw [hzT t, hz'T t]
  · rintro ⟨t₁, t₂, hne⟩
    refine ⟨t₁, t₂, fun heq ↦ hne ?_⟩
    have h1 := congrArg (fun p ↦ polyCoordMap Γ m Θ p 0) heq
    rw [hHX t₁, hHX t₂] at h1
    simpa using h1

/-! ### 2. Explicit Quadratic & Cubic Expansion Operators and Coefficients (`\eqref{G3}`) -/

/-- Linear differential operator $\mathcal{S}_{k+1}(A, B) \in \mathbb{R}^{k+2}$ (`\eqref{G3}`,
indexed by `k = 1` for $\mathcal{S}_2$ and `k = 2` for $\mathcal{S}_3$):
$\mathcal{S}_{k+1}(A, B) = (A_{00} \widehat{S}_{k,1}^T + A_{01} \widecheck{S}_{k,1}^T)
R_{k+1}^T \Pi_2 B + (A_{10} \widehat{S}_{k,1}^T + A_{11} \widecheck{S}_{k,1}^T)
L_{k+1}^T \Pi_2 B$. -/
def derivOpS (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin (k + 2)) ℝ) : Fin (k + 2) → ℝ :=
  ((A 0 0 • (shiftUp k 1)ᵀ + A 0 1 • (shiftDown k 1)ᵀ) * (diffMatU (k + 1))ᵀ +
    (A 1 0 • (shiftUp k 1)ᵀ + A 1 1 • (shiftDown k 1)ᵀ) * (diffMatV (k + 1))ᵀ).mulVec (B 1)

theorem derivOpS_def (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin (k + 2)) ℝ) :
    derivOpS k A B =
      ((A 0 0 • (shiftUp k 1)ᵀ + A 0 1 • (shiftDown k 1)ᵀ) * (diffMatU (k + 1))ᵀ +
        (A 1 0 • (shiftUp k 1)ᵀ + A 1 1 • (shiftDown k 1)ᵀ) * (diffMatV (k + 1))ᵀ).mulVec
        (B 1) := by
  rfl

@[simp] theorem derivOpS_apply (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin (k + 2)) ℝ) (r : Fin (k + 2)) :
    derivOpS k A B r =
      (((A 0 0 • (shiftUp k 1)ᵀ + A 0 1 • (shiftDown k 1)ᵀ) * (diffMatU (k + 1))ᵀ +
        (A 1 0 • (shiftUp k 1)ᵀ + A 1 1 • (shiftDown k 1)ᵀ) * (diffMatV (k + 1))ᵀ).mulVec
          (B 1)) r := by
  rfl

/-- Quadratic cross-derivative operator $\mathcal{T}(A, B) \in \mathbb{R}^4$ (`\eqref{G3}`):
$\mathcal{T}(A, B) = (2 A_{10} \widehat{S}_{2,1}^T + A_{11} \widecheck{S}_{2,1}^T) \Pi_1 B +
(A_{11} \widehat{S}_{2,1}^T + 2 A_{12} \widecheck{S}_{2,1}^T) \Pi_2 B$. -/
def quadCrossOpT (A B : Matrix (Fin 2) (Fin 3) ℝ) : Fin 4 → ℝ :=
  ((2 * A 1 0) • (shiftUp 2 1)ᵀ + A 1 1 • (shiftDown 2 1)ᵀ).mulVec (B 0) +
    (A 1 1 • (shiftUp 2 1)ᵀ + (2 * A 1 2) • (shiftDown 2 1)ᵀ).mulVec (B 1)

theorem quadCrossOpT_def (A B : Matrix (Fin 2) (Fin 3) ℝ) :
    quadCrossOpT A B =
      ((2 * A 1 0) • (shiftUp 2 1)ᵀ + A 1 1 • (shiftDown 2 1)ᵀ).mulVec (B 0) +
        (A 1 1 • (shiftUp 2 1)ᵀ + (2 * A 1 2) • (shiftDown 2 1)ᵀ).mulVec (B 1) := by
  rfl

@[simp] theorem quadCrossOpT_apply (A B : Matrix (Fin 2) (Fin 3) ℝ) (r : Fin 4) :
    quadCrossOpT A B r =
      (((2 * A 1 0) • (shiftUp 2 1)ᵀ + A 1 1 • (shiftDown 2 1)ᵀ).mulVec (B 0)) r +
        ((A 1 1 • (shiftUp 2 1)ᵀ + (2 * A 1 2) • (shiftDown 2 1)ᵀ).mulVec (B 1)) r := by
  rfl

private lemma shiftRow_mulVec_monomialVec_loc (k : ℕ) (a b : ℝ) (X : Fin 2 → ℝ) :
    (a • shiftUp k 1 + b • shiftDown k 1).mulVec (monomialVec (k + 1) (X 0) (X 1)) =
      (a * X 0 + b * X 1) • monomialVec k (X 0) (X 1) := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, ← pow_smul_monomialVec_left k 1 (X 0) (X 1),
    ← pow_smul_monomialVec_right k 1 (X 0) (X 1), pow_one, pow_one, add_smul, smul_smul, smul_smul]

private lemma fderiv_mulVec_monomialVec_apply {p : ℕ} (k : ℕ)
    (M : Matrix (Fin p) (Fin (k + 2)) ℝ) (X w : Fin 2 → ℝ) :
    fderiv ℝ (fun Z : Fin 2 → ℝ ↦ M.mulVec (monomialVec (k + 1) (Z 0) (Z 1))) X w =
      M.mulVec (w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
        w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1))) := by
  have hc : HasFDerivAt (fun Z : Fin 2 → ℝ ↦ M.mulVec (monomialVec (k + 1) (Z 0) (Z 1)))
      ((mulVecCLM M).comp
        (fderiv ℝ (fun p : Fin 2 → ℝ ↦ monomialVec (k + 1) (p 0) (p 1)) X)) X := by
    simpa only [Function.comp_def, mulVecCLM_apply] using
      (mulVecCLM M).hasFDerivAt.comp X
        ((contDiff_monomialVec (k + 1)).differentiable (by simp) X).hasFDerivAt
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, mulVecCLM_apply, fderiv_monomialVec_apply]

/-- Exact algebraic identity for $\mathcal{S}_{k+1}(J, \Theta_{k+1})$:
$\mathcal{S}_{k+1}(J, \Theta_{k+1}) \cdot \Lambda_{k+1}(X) =
\Pi_2(D(\Theta_{k+1} \Lambda_{k+1})(X)[J X])$. -/
theorem derivOpS_dot_monomialVec (k : ℕ) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (Θ_d : Matrix (Fin 2) (Fin (k + 2)) ℝ) (X : Fin 2 → ℝ) :
    derivOpS k J Θ_d ⬝ᵥ monomialVec (k + 1) (X 0) (X 1) =
      (fderiv ℝ (fun Z : Fin 2 → ℝ ↦ Θ_d.mulVec (monomialVec (k + 1) (Z 0) (Z 1))) X
        (J.mulVec X)) 1 := by
  let M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
    diffMatU (k + 1) * (J 0 0 • shiftUp k 1 + J 0 1 • shiftDown k 1) +
      diffMatV (k + 1) * (J 1 0 • shiftUp k 1 + J 1 1 • shiftDown k 1)
  have hMt : Mᵀ =
      (J 0 0 • (shiftUp k 1)ᵀ + J 0 1 • (shiftDown k 1)ᵀ) * (diffMatU (k + 1))ᵀ +
        (J 1 0 • (shiftUp k 1)ᵀ + J 1 1 • (shiftDown k 1)ᵀ) * (diffMatV (k + 1))ᵀ := by
    simp only [M, transpose_add, transpose_mul, transpose_smul]
  rw [derivOpS_def, ← hMt, ← Matrix.vecMul_transpose, transpose_transpose,
    ← Matrix.dotProduct_mulVec, fderiv_mulVec_monomialVec_apply]
  have hJX0 : (J.mulVec X) 0 = J 0 0 * X 0 + J 0 1 * X 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hJX1 : (J.mulVec X) 1 = J 1 0 * X 0 + J 1 1 * X 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hMact : M.mulVec (monomialVec (k + 1) (X 0) (X 1)) =
      (J.mulVec X) 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
        (J.mulVec X) 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1)) := by
    dsimp only [M]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, shiftRow_mulVec_monomialVec_loc,
      shiftRow_mulVec_monomialVec_loc, ← hJX0, ← hJX1, mulVec_smul, mulVec_smul]
  rw [hMact]; rfl

/-- Exact algebraic identity for $\mathcal{T}(\Theta_2, \varphi_2)$:
$\mathcal{T}(\Theta_2, \varphi_2) \cdot \Lambda_3(X) =
\Pi_2(D(\Theta_2 \Lambda_2)(X)[\varphi_2 \Lambda_2(X)])$. -/
theorem quadCrossOpT_dot_monomialVec (Θ₂ φ₂ : Matrix (Fin 2) (Fin 3) ℝ) (X : Fin 2 → ℝ) :
    quadCrossOpT Θ₂ φ₂ ⬝ᵥ monomialVec 3 (X 0) (X 1) =
      (fderiv ℝ (fun Z : Fin 2 → ℝ ↦ Θ₂.mulVec (monomialVec 2 (Z 0) (Z 1))) X
        (φ₂.mulVec (monomialVec 2 (X 0) (X 1)))) 1 := by
  let A₀ : Matrix (Fin 3) (Fin 4) ℝ := (2 * Θ₂ 1 0) • shiftUp 2 1 + Θ₂ 1 1 • shiftDown 2 1
  let A₁ : Matrix (Fin 3) (Fin 4) ℝ := Θ₂ 1 1 • shiftUp 2 1 + (2 * Θ₂ 1 2) • shiftDown 2 1
  have hA₀t : A₀ᵀ = (2 * Θ₂ 1 0) • (shiftUp 2 1)ᵀ + Θ₂ 1 1 • (shiftDown 2 1)ᵀ := by
    simp only [A₀, transpose_add, transpose_smul]
  have hA₁t : A₁ᵀ = Θ₂ 1 1 • (shiftUp 2 1)ᵀ + (2 * Θ₂ 1 2) • (shiftDown 2 1)ᵀ := by
    simp only [A₁, transpose_add, transpose_smul]
  rw [quadCrossOpT_def, ← hA₀t, ← hA₁t, add_dotProduct, ← Matrix.vecMul_transpose,
    ← Matrix.vecMul_transpose, transpose_transpose, transpose_transpose,
    ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, fderiv_mulVec_monomialVec_apply]
  have h0 : A₀.mulVec (monomialVec 3 (X 0) (X 1)) =
      (2 * Θ₂ 1 0 * X 0 + Θ₂ 1 1 * X 1) • monomialVec 2 (X 0) (X 1) :=
    shiftRow_mulVec_monomialVec_loc 2 (2 * Θ₂ 1 0) (Θ₂ 1 1) X
  have h1 : A₁.mulVec (monomialVec 3 (X 0) (X 1)) =
      (Θ₂ 1 1 * X 0 + 2 * Θ₂ 1 2 * X 1) • monomialVec 2 (X 0) (X 1) :=
    shiftRow_mulVec_monomialVec_loc 2 (Θ₂ 1 1) (2 * Θ₂ 1 2) X
  rw [h0, h1, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change (2 * Θ₂ 1 0 * X 0 + Θ₂ 1 1 * X 1) * (φ₂ 0 ⬝ᵥ monomialVec 2 (X 0) (X 1)) +
      (Θ₂ 1 1 * X 0 + 2 * Θ₂ 1 2 * X 1) * (φ₂ 1 ⬝ᵥ monomialVec 2 (X 0) (X 1)) =
    Θ₂ 1 ⬝ᵥ ((φ₂ 0 ⬝ᵥ monomialVec 2 (X 0) (X 1)) • (diffMatU 2).mulVec (monomialVec 1 (X 0) (X 1)) +
      (φ₂ 1 ⬝ᵥ monomialVec 2 (X 0) (X 1)) • (diffMatV 2).mulVec (monomialVec 1 (X 0) (X 1)))
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hu : Θ₂ 1 ⬝ᵥ (diffMatU 2).mulVec (monomialVec 1 (X 0) (X 1)) =
      2 * Θ₂ 1 0 * X 0 + Θ₂ 1 1 * X 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, diffMatU_apply,
      monomialVec_apply]
    ring
  have hv : Θ₂ 1 ⬝ᵥ (diffMatV 2).mulVec (monomialVec 1 (X 0) (X 1)) =
      Θ₂ 1 1 * X 0 + 2 * Θ₂ 1 2 * X 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, diffMatV_apply,
      monomialVec_apply]
    ring
  rw [hu, hv]; ring

/-- Quadratic expansion coefficient $\mathcal{G}_2 \in \mathbb{R}^3$ of $G(Y)$ (`\eqref{G3}`). -/
noncomputable def reducedQuadCoeff (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) : Fin 3 → ℝ :=
  let φ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ n then φ 2 else 0
  let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
  let Ξ₂ := invCoeff2 Γ Θ₂
  ((Γ * J * Ξ₂ + Γ * φ₂ * linMonomialMat 2 Γ⁻¹) 1) +
    (linMonomialMat 2 Γ⁻¹)ᵀ.mulVec (derivOpS 1 J Θ₂)

theorem reducedQuadCoeff_def (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    reducedQuadCoeff J Γ n m φ Θ =
      let φ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ n then φ 2 else 0
      let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
      let Ξ₂ := invCoeff2 Γ Θ₂
      ((Γ * J * Ξ₂ + Γ * φ₂ * linMonomialMat 2 Γ⁻¹) 1) +
        (linMonomialMat 2 Γ⁻¹)ᵀ.mulVec (derivOpS 1 J Θ₂) := by
  rfl

@[simp] theorem reducedQuadCoeff_apply (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (r : Fin 3) :
    reducedQuadCoeff J Γ n m φ Θ r =
      let φ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ n then φ 2 else 0
      let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
      ((Γ * J * invCoeff2 Γ Θ₂ + Γ * φ₂ * linMonomialMat 2 Γ⁻¹) 1 r) +
        ((linMonomialMat 2 Γ⁻¹)ᵀ.mulVec (derivOpS 1 J Θ₂)) r := by
  rfl

/-- Cubic expansion coefficient $\mathcal{G}_3 \in \mathbb{R}^4$ of $G(Y)$ (`\eqref{G3}`). -/
noncomputable def reducedCubicCoeff (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) : Fin 4 → ℝ :=
  let φ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ n then φ 2 else 0
  let φ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ n then φ 3 else 0
  let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
  let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
  let Ξ₂ := invCoeff2 Γ Θ₂
  let Ξ₃ := invCoeff3 Γ Θ₂ Θ₃
  ((Γ * J * Ξ₃ + Γ * φ₂ * quadCrossMat Γ⁻¹ Ξ₂ + Γ * φ₃ * linMonomialMat 3 Γ⁻¹) 1) +
    (quadCrossMat Γ⁻¹ Ξ₂)ᵀ.mulVec (derivOpS 1 J Θ₂) +
    (linMonomialMat 3 Γ⁻¹)ᵀ.mulVec (derivOpS 2 J Θ₃ + quadCrossOpT Θ₂ φ₂)

theorem reducedCubicCoeff_def (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    reducedCubicCoeff J Γ n m φ Θ =
      let φ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ n then φ 2 else 0
      let φ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ n then φ 3 else 0
      let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
      let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
      let Ξ₂ := invCoeff2 Γ Θ₂
      let Ξ₃ := invCoeff3 Γ Θ₂ Θ₃
      ((Γ * J * Ξ₃ + Γ * φ₂ * quadCrossMat Γ⁻¹ Ξ₂ + Γ * φ₃ * linMonomialMat 3 Γ⁻¹) 1) +
        (quadCrossMat Γ⁻¹ Ξ₂)ᵀ.mulVec (derivOpS 1 J Θ₂) +
        (linMonomialMat 3 Γ⁻¹)ᵀ.mulVec (derivOpS 2 J Θ₃ + quadCrossOpT Θ₂ φ₂) := by
  rfl

@[simp] theorem reducedCubicCoeff_apply (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (r : Fin 4) :
    reducedCubicCoeff J Γ n m φ Θ r =
      let φ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ n then φ 2 else 0
      let φ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ n then φ 3 else 0
      let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
      let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
      ((Γ * J * invCoeff3 Γ Θ₂ Θ₃ + Γ * φ₂ * quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂) +
          Γ * φ₃ * linMonomialMat 3 Γ⁻¹) 1 r) +
        ((quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂))ᵀ.mulVec (derivOpS 1 J Θ₂)) r +
        ((linMonomialMat 3 Γ⁻¹)ᵀ.mulVec (derivOpS 2 J Θ₃ + quadCrossOpT Θ₂ φ₂)) r := by
  rfl

/-- Quartic remainder of the reduced second-order nonlinearity $G(Y)$ after subtracting its
quadratic and cubic homogeneous parts (`\eqref{varsigma10}`). -/
noncomputable def reducedRemainder (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (Y : Fin 2 → ℝ) : ℝ :=
  reducedNonlinearity J Γ n m φ Θ Hinv Y -
    reducedQuadCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 2 (Y 0) (Y 1) -
    reducedCubicCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 3 (Y 0) (Y 1)

theorem reducedRemainder_def (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    reducedRemainder J Γ n m φ Θ Hinv = fun Y ↦
      reducedNonlinearity J Γ n m φ Θ Hinv Y -
        reducedQuadCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 2 (Y 0) (Y 1) -
        reducedCubicCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 3 (Y 0) (Y 1) := by
  rfl

@[simp] theorem reducedRemainder_apply (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (Y : Fin 2 → ℝ) :
    reducedRemainder J Γ n m φ Θ Hinv Y =
      reducedNonlinearity J Γ n m φ Θ Hinv Y -
        reducedQuadCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 2 (Y 0) (Y 1) -
        reducedCubicCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 3 (Y 0) (Y 1) := by
  rfl

/-- Homogeneous degree-`(k+1)` directional derivative helper:
`homDeriv k M X w = D(Z ↦ M *ᵥ Λ_{k+1}(Z))(X)[w]`. -/
def homDeriv (k : ℕ) (M : Matrix (Fin 2) (Fin (k + 2)) ℝ) (X w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  M.mulVec (w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
    w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1)))

theorem homDeriv_def (k : ℕ) (M : Matrix (Fin 2) (Fin (k + 2)) ℝ) :
    homDeriv k M = fun X w ↦
      M.mulVec (w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
        w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1))) := by
  rfl

@[simp] theorem homDeriv_apply (k : ℕ) (M : Matrix (Fin 2) (Fin (k + 2)) ℝ)
    (X w : Fin 2 → ℝ) :
    homDeriv k M X w =
      M.mulVec (w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
        w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1))) := by
  rfl

private lemma homDeriv_add_dir (k : ℕ) (M : Matrix (Fin 2) (Fin (k + 2)) ℝ)
    (X w₁ w₂ : Fin 2 → ℝ) :
    homDeriv k M X (w₁ + w₂) = homDeriv k M X w₁ + homDeriv k M X w₂ := by
  simp only [homDeriv_apply, Pi.add_apply, add_smul, ← mulVec_add]
  congr 1; abel

private lemma polyNonlinearity_split_ge3 (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    let φ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ n then φ 2 else 0
    polyNonlinearity n φ X =
      φ₂.mulVec (monomialVec 2 (X 0) (X 1)) +
        ∑ k ∈ Finset.Icc 3 n, (φ k).mulVec (monomialVec k (X 0) (X 1)) := by
  intro φ₂
  rw [polyNonlinearity_apply]
  by_cases hn2 : 2 ≤ n
  · have hIcc : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [φ₂, hn2, ↓reduceIte]
  · have h2n : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
    have h3n : Finset.Icc 3 n = ∅ := Finset.Icc_eq_empty (by omega)
    simp [φ₂, hn2, h2n, h3n]

private lemma polyNonlinearity_split_ge4 (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    let φ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ n then φ 2 else 0
    let φ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ n then φ 3 else 0
    polyNonlinearity n φ X =
      φ₂.mulVec (monomialVec 2 (X 0) (X 1)) +
        φ₃.mulVec (monomialVec 3 (X 0) (X 1)) +
        ∑ k ∈ Finset.Icc 4 n, (φ k).mulVec (monomialVec k (X 0) (X 1)) := by
  intro φ₂ φ₃
  rw [polyNonlinearity_split_ge3 n φ X]
  by_cases hn3 : 3 ≤ n
  · have hIcc : Finset.Icc 3 n = insert 3 (Finset.Icc 4 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_assoc]
    simp only [φ₂, φ₃, hn3, ↓reduceIte]
  · have h3n : Finset.Icc 3 n = ∅ := Finset.Icc_eq_empty (by omega)
    have h4n : Finset.Icc 4 n = ∅ := Finset.Icc_eq_empty (by omega)
    simp [φ₂, φ₃, hn3, h3n, h4n]

private lemma fderiv_polyNonlinearPart_split_ge3 (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X w : Fin 2 → ℝ) :
    let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
    let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
    fderiv ℝ (polyNonlinearPart m Θ) X w =
      homDeriv 1 Θ₂ X w + homDeriv 2 Θ₃ X w +
        ∑ k ∈ Finset.Ico 3 m, homDeriv k (Θ (k + 1)) X w := by
  intro Θ₂ Θ₃
  rw [fderiv_polyNonlinearPart_apply]
  change ∑ k ∈ Finset.Ico 1 m, homDeriv k (Θ (k + 1)) X w = _
  by_cases hm2 : 2 ≤ m
  · by_cases hm3 : 3 ≤ m
    · have hIco : Finset.Ico 1 m = insert 1 (insert 2 (Finset.Ico 3 m)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
      simp only [Θ₂, Θ₃, hm2, hm3, ↓reduceIte]
    · have hm_eq : m = 2 := by omega
      subst hm_eq
      have hIco : Finset.Ico 1 2 = {1} := by decide
      simp [Θ₂, Θ₃, hIco, homDeriv_apply]
  · have h1m : Finset.Ico 1 m = ∅ := Finset.Ico_eq_empty (by omega)
    have h3m : Finset.Ico 3 m = ∅ := Finset.Ico_eq_empty (by omega)
    have hm3 : ¬ 3 ≤ m := by omega
    simp [Θ₂, Θ₃, hm2, hm3, h1m, h3m, homDeriv_apply]

/-- Exact algebraic decomposition of `reducedRemainder J Γ n m φ Θ Hinv Y` into pure degree-$\ge 4$
residual pieces around the cubic approximate inverse $Q(Y)$. -/
theorem reducedRemainder_decomp (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (Y : Fin 2 → ℝ) :
    let φ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ n then φ 2 else 0
    let φ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ n then φ 3 else 0
    let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
    let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
    let Ξ₂ := invCoeff2 Γ Θ₂
    let Ξ₃ := invCoeff3 Γ Θ₂ Θ₃
    let X := Hinv Y
    let Q := Γ⁻¹.mulVec Y + Ξ₂.mulVec (monomialVec 2 (Y 0) (Y 1)) +
      Ξ₃.mulVec (monomialVec 3 (Y 0) (Y 1))
    let R₂ := monomialVec 2 (X 0) (X 1) -
      ((linMonomialMat 2 Γ⁻¹).mulVec (monomialVec 2 (Y 0) (Y 1)) +
        (quadCrossMat Γ⁻¹ Ξ₂).mulVec (monomialVec 3 (Y 0) (Y 1)))
    let R₃ := monomialVec 3 (X 0) (X 1) -
      (linMonomialMat 3 Γ⁻¹).mulVec (monomialVec 3 (Y 0) (Y 1))
    reducedRemainder J Γ n m φ Θ Hinv Y =
      ((Γ * J).mulVec (X - Q)) 1 +
      ((Γ * φ₂).mulVec R₂) 1 +
      ((Γ * φ₃).mulVec R₃) 1 +
      (Γ.mulVec (∑ k ∈ Finset.Icc 4 n, (φ k).mulVec (monomialVec k (X 0) (X 1)))) 1 +
      derivOpS 1 J Θ₂ ⬝ᵥ R₂ +
      (derivOpS 2 J Θ₃ + quadCrossOpT Θ₂ φ₂) ⬝ᵥ R₃ +
      (homDeriv 1 Θ₂ X
        (∑ k ∈ Finset.Icc 3 n, (φ k).mulVec (monomialVec k (X 0) (X 1)))) 1 +
      (homDeriv 2 Θ₃ X (polyNonlinearity n φ X)) 1 +
      ∑ k ∈ Finset.Ico 3 m, (homDeriv k (Θ (k + 1)) X (polyVectorField J n φ X)) 1 := by
  intro φ₂ φ₃ Θ₂ Θ₃ Ξ₂ Ξ₃ X Q R₂ R₃
  have hT1 : ((Γ * J).mulVec (X - Γ⁻¹.mulVec Y)) 1 =
      ((Γ * J * Ξ₂) 1) ⬝ᵥ monomialVec 2 (Y 0) (Y 1) +
      ((Γ * J * Ξ₃) 1) ⬝ᵥ monomialVec 3 (Y 0) (Y 1) +
      ((Γ * J).mulVec (X - Q)) 1 := by
    have hK : X - Γ⁻¹.mulVec Y =
        Ξ₂.mulVec (monomialVec 2 (Y 0) (Y 1)) +
        Ξ₃.mulVec (monomialVec 3 (Y 0) (Y 1)) + (X - Q) := by
      dsimp only [Q]; abel
    rw [hK, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec]; rfl
  have hΛ₂_split : monomialVec 2 (X 0) (X 1) =
      (linMonomialMat 2 Γ⁻¹).mulVec (monomialVec 2 (Y 0) (Y 1)) +
      (quadCrossMat Γ⁻¹ Ξ₂).mulVec (monomialVec 3 (Y 0) (Y 1)) + R₂ := by
    dsimp only [R₂]; abel
  have hΛ₃_split : monomialVec 3 (X 0) (X 1) =
      (linMonomialMat 3 Γ⁻¹).mulVec (monomialVec 3 (Y 0) (Y 1)) + R₃ := by
    dsimp only [R₃]; abel
  have hT2 : (Γ.mulVec (polyNonlinearity n φ X)) 1 =
      ((Γ * φ₂ * linMonomialMat 2 Γ⁻¹) 1) ⬝ᵥ monomialVec 2 (Y 0) (Y 1) +
      ((Γ * φ₂ * quadCrossMat Γ⁻¹ Ξ₂) 1) ⬝ᵥ monomialVec 3 (Y 0) (Y 1) +
      ((Γ * φ₃ * linMonomialMat 3 Γ⁻¹) 1) ⬝ᵥ monomialVec 3 (Y 0) (Y 1) +
      ((Γ * φ₂).mulVec R₂) 1 + ((Γ * φ₃).mulVec R₃) 1 +
      (Γ.mulVec (∑ k ∈ Finset.Icc 4 n, (φ k).mulVec (monomialVec k (X 0) (X 1)))) 1 := by
    rw [polyNonlinearity_split_ge4 n φ X, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
      hΛ₂_split, hΛ₃_split, mulVec_add, mulVec_add, mulVec_add,
      mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
    simp only [Pi.add_apply]
    change (((Γ * φ₂ * linMonomialMat 2 Γ⁻¹) 1) ⬝ᵥ monomialVec 2 (Y 0) (Y 1) +
        ((Γ * φ₂ * quadCrossMat Γ⁻¹ Ξ₂) 1) ⬝ᵥ monomialVec 3 (Y 0) (Y 1) +
        ((Γ * φ₂).mulVec R₂) 1) +
      (((Γ * φ₃ * linMonomialMat 3 Γ⁻¹) 1) ⬝ᵥ monomialVec 3 (Y 0) (Y 1) +
        ((Γ * φ₃).mulVec R₃) 1) +
      (Γ.mulVec (∑ k ∈ Finset.Icc 4 n, (φ k).mulVec (monomialVec k (X 0) (X 1)))) 1 = _
    ring
  have hdot_mul {p q : ℕ} (v : Fin p → ℝ) (A : Matrix (Fin p) (Fin q) ℝ) (u : Fin q → ℝ) :
      v ⬝ᵥ A.mulVec u = Aᵀ.mulVec v ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hD1_J : (homDeriv 1 Θ₂ X (J.mulVec X)) 1 =
      (linMonomialMat 2 Γ⁻¹)ᵀ.mulVec (derivOpS 1 J Θ₂) ⬝ᵥ monomialVec 2 (Y 0) (Y 1) +
      (quadCrossMat Γ⁻¹ Ξ₂)ᵀ.mulVec (derivOpS 1 J Θ₂) ⬝ᵥ monomialVec 3 (Y 0) (Y 1) +
      derivOpS 1 J Θ₂ ⬝ᵥ R₂ := by
    have h1 := derivOpS_dot_monomialVec 1 J Θ₂ X
    rw [fderiv_mulVec_monomialVec_apply] at h1
    rw [homDeriv_apply, ← h1, hΛ₂_split, dotProduct_add, dotProduct_add, hdot_mul, hdot_mul]
  have hD1_φ₂ : (homDeriv 1 Θ₂ X (φ₂.mulVec (monomialVec 2 (X 0) (X 1)))) 1 =
      (linMonomialMat 3 Γ⁻¹)ᵀ.mulVec (quadCrossOpT Θ₂ φ₂) ⬝ᵥ monomialVec 3 (Y 0) (Y 1) +
      quadCrossOpT Θ₂ φ₂ ⬝ᵥ R₃ := by
    have h1 := quadCrossOpT_dot_monomialVec Θ₂ φ₂ X
    rw [fderiv_mulVec_monomialVec_apply] at h1
    rw [homDeriv_apply, ← h1, hΛ₃_split, dotProduct_add, hdot_mul]
  have hD2_J : (homDeriv 2 Θ₃ X (J.mulVec X)) 1 =
      (linMonomialMat 3 Γ⁻¹)ᵀ.mulVec (derivOpS 2 J Θ₃) ⬝ᵥ monomialVec 3 (Y 0) (Y 1) +
      derivOpS 2 J Θ₃ ⬝ᵥ R₃ := by
    have h1 := derivOpS_dot_monomialVec 2 J Θ₃ X
    rw [fderiv_mulVec_monomialVec_apply] at h1
    rw [homDeriv_apply, ← h1, hΛ₃_split, dotProduct_add, hdot_mul]
  have hT3 : (fderiv ℝ (polyNonlinearPart m Θ) X (polyVectorField J n φ X)) 1 =
      (linMonomialMat 2 Γ⁻¹)ᵀ.mulVec (derivOpS 1 J Θ₂) ⬝ᵥ monomialVec 2 (Y 0) (Y 1) +
      (quadCrossMat Γ⁻¹ Ξ₂)ᵀ.mulVec (derivOpS 1 J Θ₂) ⬝ᵥ monomialVec 3 (Y 0) (Y 1) +
      (linMonomialMat 3 Γ⁻¹)ᵀ.mulVec (derivOpS 2 J Θ₃ + quadCrossOpT Θ₂ φ₂) ⬝ᵥ
        monomialVec 3 (Y 0) (Y 1) +
      derivOpS 1 J Θ₂ ⬝ᵥ R₂ +
      (derivOpS 2 J Θ₃ + quadCrossOpT Θ₂ φ₂) ⬝ᵥ R₃ +
      (homDeriv 1 Θ₂ X
        (∑ k ∈ Finset.Icc 3 n, (φ k).mulVec (monomialVec k (X 0) (X 1)))) 1 +
      (homDeriv 2 Θ₃ X (polyNonlinearity n φ X)) 1 +
      ∑ k ∈ Finset.Ico 3 m, (homDeriv k (Θ (k + 1)) X (polyVectorField J n φ X)) 1 := by
    rw [fderiv_polyNonlinearPart_split_ge3 m Θ X (polyVectorField J n φ X)]
    have hF1 : homDeriv 1 Θ₂ X (polyVectorField J n φ X) =
        homDeriv 1 Θ₂ X (J.mulVec X) +
        homDeriv 1 Θ₂ X (φ₂.mulVec (monomialVec 2 (X 0) (X 1))) +
        homDeriv 1 Θ₂ X (∑ k ∈ Finset.Icc 3 n, (φ k).mulVec (monomialVec k (X 0) (X 1))) := by
      rw [polyVectorField_apply, polyNonlinearity_split_ge3 n φ X,
        homDeriv_add_dir, homDeriv_add_dir, add_assoc]
    have hF2 : homDeriv 2 Θ₃ X (polyVectorField J n φ X) =
        homDeriv 2 Θ₃ X (J.mulVec X) + homDeriv 2 Θ₃ X (polyNonlinearity n φ X) := by
      rw [polyVectorField_apply, homDeriv_add_dir]
    rw [hF1, hF2]
    simp only [Pi.add_apply, Finset.sum_apply, hD1_J, hD1_φ₂, hD2_J, mulVec_add, add_dotProduct]
    ring
  rw [reducedRemainder_apply, reducedNonlinearity_apply, hT1, hT2, hT3,
    reducedQuadCoeff_def, reducedCubicCoeff_def]
  simp only [add_dotProduct]
  have hrow_add {q : ℕ} (A B : Matrix (Fin 2) (Fin q) ℝ) (v : Fin q → ℝ) :
      ((A + B) 1) ⬝ᵥ v = A 1 ⬝ᵥ v + B 1 ⬝ᵥ v := by
    rw [← add_dotProduct]; rfl
  simp only [hrow_add]
  ring

/-! ### 3. Rescaling Bridge (`\eqref{varsigma1}`–`\eqref{varsigma2}`) -/

/-- Rescaled remainder $E(u, v) = \frac{1}{\varepsilon \delta}
R_G(\varepsilon u, \varepsilon \sqrt{\delta} v)$ with $\varepsilon = \sqrt{|\mathrm{tr}\, J|}$
and $\delta = \det J$ (`\eqref{varsigma1}`–`\eqref{varsigma2}`). -/
noncomputable def rescaledRemainder (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u v : ℝ) : ℝ :=
  let ε := Real.sqrt |J.trace|
  let δ := J.det
  (1 / (ε * δ)) * reducedRemainder J Γ n m φ Θ Hinv ![ε * u, ε * Real.sqrt δ * v]

theorem rescaledRemainder_def (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    rescaledRemainder J Γ n m φ Θ Hinv = fun u v ↦
      let ε := Real.sqrt |J.trace|
      let δ := J.det
      (1 / (ε * δ)) * reducedRemainder J Γ n m φ Θ Hinv ![ε * u, ε * Real.sqrt δ * v] := by
  rfl

@[simp] theorem rescaledRemainder_apply (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u v : ℝ) :
    rescaledRemainder J Γ n m φ Θ Hinv u v =
      (1 / (Real.sqrt |J.trace| * J.det)) *
        reducedRemainder J Γ n m φ Θ Hinv
          ![Real.sqrt |J.trace| * u, Real.sqrt |J.trace| * Real.sqrt J.det * v] := by
  rfl

private lemma rescaled_rhs_eq {J Γ : Matrix (Fin 2) (Fin 2) ℝ}
    {n m : ℕ} {φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hτ : J.trace ≠ 0) (hδ : 0 < J.det) (u v : ℝ) :
    let ε := Real.sqrt |J.trace|
    let δ := J.det;
    -u + oscillatorPert (reducedQuadCoeff J Γ n m φ Θ) (reducedCubicCoeff J Γ n m φ Θ)
        (rescaledRemainder J Γ n m φ Θ Hinv) J.trace J.det u v =
      (1 / (ε * δ)) * (J.trace * (ε * Real.sqrt δ * v) - δ * (ε * u) +
        reducedNonlinearity J Γ n m φ Θ Hinv ![ε * u, ε * Real.sqrt δ * v]) := by
  intro ε δ
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (abs_pos.mpr hτ)
  have hε_sq : ε ^ 2 = |J.trace| := Real.sq_sqrt (abs_nonneg _)
  have hsδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsδ_sq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hτ_sign : J.trace = Real.sign J.trace * ε ^ 2 := by
    rw [hε_sq]
    rcases lt_or_gt_of_ne hτ with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have hm2 : monomialVec 2 (ε * u) (ε * Real.sqrt δ * v) =
      ε ^ 2 • monomialVec 2 u (Real.sqrt δ * v) := by
    rw [show ε * Real.sqrt δ * v = ε * (Real.sqrt δ * v) by ring]
    exact monomialVec_smul 2 ε u (Real.sqrt δ * v)
  have hm3 : monomialVec 3 (ε * u) (ε * Real.sqrt δ * v) =
      ε ^ 3 • monomialVec 3 u (Real.sqrt δ * v) := by
    rw [show ε * Real.sqrt δ * v = ε * (Real.sqrt δ * v) by ring]
    exact monomialVec_smul 3 ε u (Real.sqrt δ * v)
  have hG : reducedNonlinearity J Γ n m φ Θ Hinv ![ε * u, ε * Real.sqrt δ * v] =
      ε ^ 2 * (reducedQuadCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 2 u (Real.sqrt δ * v)) +
      ε ^ 3 * (reducedCubicCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 3 u (Real.sqrt δ * v)) +
      reducedRemainder J Γ n m φ Θ Hinv ![ε * u, ε * Real.sqrt δ * v] := by
    rw [reducedRemainder_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hm2, hm3, dotProduct_smul, smul_eq_mul]
    ring
  rw [oscillatorPert_apply, rescaledRemainder_apply, hG]
  set q2 := reducedQuadCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 2 u (Real.sqrt δ * v)
  set q3 := reducedCubicCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 3 u (Real.sqrt δ * v)
  set rem := reducedRemainder J Γ n m φ Θ Hinv ![ε * u, ε * Real.sqrt δ * v]
  set sτ := Real.sign J.trace
  set sδ := Real.sqrt δ
  change -u + ((ε / δ) * q2 + ε ^ 2 * ((sτ / sδ) * v + (1 / δ) * q3) + (1 / (ε * δ)) * rem) =
    (1 / (ε * δ)) * (J.trace * (ε * sδ * v) - δ * (ε * u) + (ε ^ 2 * q2 + ε ^ 3 * q3 + rem))
  rw [hτ_sign]
  have hε0 : ε ≠ 0 := hε_pos.ne'
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hsδ0 : sδ ≠ 0 := hsδ_pos.ne'
  field_simp [hε0, hδ0, hsδ0]
  rw [← hsδ_sq]
  ring

/-- Equivalence between the rescaled oscillator ODE `\eqref{varsigma2}` and the reduced
second-order ODE `\eqref{zdotdot}` under the amplitude-time rescaling
$z(t) = \varepsilon \varsigma(\sqrt{\delta} t)$, $\varepsilon = \sqrt{|\mathrm{tr}\, J|}$,
$\delta = \det J$ (`\eqref{varsigma1}`–`\eqref{varsigma2}`). -/
theorem rescaled_ode_iff {J Γ : Matrix (Fin 2) (Fin 2) ℝ}
    {n m : ℕ} {φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hτ : J.trace ≠ 0) (hδ : 0 < J.det) (ς ς' : ℝ → ℝ) :
    let ε := Real.sqrt |J.trace|
    let δ := J.det
    let z := fun t ↦ ε * ς (Real.sqrt δ * t)
    let z' := fun t ↦ ε * Real.sqrt δ * ς' (Real.sqrt δ * t)
    (∀ s, HasDerivAt ς (ς' s) s ∧
      HasDerivAt ς' (-ς s + oscillatorPert (reducedQuadCoeff J Γ n m φ Θ)
        (reducedCubicCoeff J Γ n m φ Θ) (rescaledRemainder J Γ n m φ Θ Hinv)
        J.trace J.det (ς s) (ς' s)) s) ↔
    (∀ t, HasDerivAt z (z' t) t ∧
      HasDerivAt z' (J.trace * z' t - J.det * z t +
        reducedNonlinearity J Γ n m φ Θ Hinv ![z t, z' t]) t) := by
  intro ε δ z z'
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (abs_pos.mpr hτ)
  have hsδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsδ_sq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  constructor
  · intro hς t
    obtain ⟨h1, h2⟩ := hς (Real.sqrt δ * t)
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.sqrt δ * x) (Real.sqrt δ) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt δ)
    refine ⟨?_, ?_⟩
    · refine ((h1.comp t hlin).const_mul ε).congr_deriv ?_
      dsimp only [z']; ring
    · refine ((h2.comp t hlin).const_mul (ε * Real.sqrt δ)).congr_deriv ?_
      rw [rescaled_rhs_eq hτ hδ (ς (Real.sqrt δ * t)) (ς' (Real.sqrt δ * t))]
      dsimp only [z, z']
      field_simp [hε_pos.ne', hδ.ne']
      rw [hsδ_sq]
      dsimp only [ε, δ]; ring
  · intro hz s
    have hς_eq : ς = fun x ↦ (1 / ε) * z (x / Real.sqrt δ) := by
      ext x; dsimp only [z]
      rw [mul_div_cancel₀ _ hsδ_pos.ne']; field_simp [hε_pos.ne']
    have hς'_eq : ς' = fun x ↦ (1 / (ε * Real.sqrt δ)) * z' (x / Real.sqrt δ) := by
      ext x; dsimp only [z']
      rw [mul_div_cancel₀ _ hsδ_pos.ne']; field_simp [hε_pos.ne', hsδ_pos.ne']
    obtain ⟨h1, h2⟩ := hz (s / Real.sqrt δ)
    have hlin : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt δ) (1 / Real.sqrt δ) s := by
      simpa using (hasDerivAt_id s).div_const (Real.sqrt δ)
    refine ⟨?_, ?_⟩
    · have hd1 : HasDerivAt (fun x ↦ (1 / ε) * z (x / Real.sqrt δ)) (ς' s) s := by
        refine ((h1.comp s hlin).const_mul (1 / ε)).congr_deriv ?_
        dsimp only [z']; rw [mul_div_cancel₀ _ hsδ_pos.ne']
        field_simp [hε_pos.ne', hsδ_pos.ne']
      rwa [← hς_eq] at hd1
    · have hd2 : HasDerivAt (fun x ↦ (1 / (ε * Real.sqrt δ)) * z' (x / Real.sqrt δ))
          (-ς s + oscillatorPert (reducedQuadCoeff J Γ n m φ Θ) (reducedCubicCoeff J Γ n m φ Θ)
            (rescaledRemainder J Γ n m φ Θ Hinv) J.trace J.det (ς s) (ς' s)) s := by
        refine ((h2.comp s hlin).const_mul (1 / (ε * Real.sqrt δ))).congr_deriv ?_
        rw [rescaled_rhs_eq hτ hδ (ς s) (ς' s)]
        dsimp only [z, z']
        rw [mul_div_cancel₀ _ hsδ_pos.ne']
        have hmul : (1 / (ε * Real.sqrt δ)) *
            ((J.trace * (ε * Real.sqrt δ * ς' s) - J.det * (ε * ς s) +
              reducedNonlinearity J Γ n m φ Θ Hinv ![ε * ς s, ε * Real.sqrt δ * ς' s]) *
              (1 / Real.sqrt δ)) =
            (1 / (ε * Real.sqrt δ ^ 2)) *
              (J.trace * (ε * Real.sqrt δ * ς' s) - J.det * (ε * ς s) +
                reducedNonlinearity J Γ n m φ Θ Hinv ![ε * ς s, ε * Real.sqrt δ * ς' s]) := by
          field_simp [hε_pos.ne', hsδ_pos.ne']
        rw [hmul, hsδ_sq]
      rwa [← hς'_eq] at hd2

/-- Quantitative polar $C^1$ bounds and joint continuity for `rescaledRemainder` on the annulus
`[l/2, 2u]` derived from uniform quartic value and cubic derivative bounds on `reducedRemainder`
over `Metric.ball 0 r_inv`. -/
theorem rescaledRemainder_polar_bounds
    {J Γ : Matrix (Fin 2) (Fin 2) ℝ}
    {n m : ℕ} {φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {r_inv C_G4 C_G3 l u δ_min δ_max : ℝ}
    (hl : 0 < l) (hlu : l < u) (hδ_min : 0 < δ_min) (hδ : J.det ∈ Icc δ_min δ_max)
    (hτ : J.trace ≠ 0) (hCG4 : 0 ≤ C_G4) (hCG3 : 0 ≤ C_G3)
    (hdiff : DifferentiableOn ℝ (reducedRemainder J Γ n m φ Θ Hinv) (Metric.ball 0 r_inv))
    (hval : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
      |reducedRemainder J Γ n m φ Θ Hinv Y| ≤ C_G4 * ‖Y‖ ^ 4)
    (hderiv : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
      ‖fderiv ℝ (reducedRemainder J Γ n m φ Θ Hinv) Y‖ ≤ C_G3 * ‖Y‖ ^ 3)
    (hsmall : Real.sqrt |J.trace| * (2 * u) * max 1 (Real.sqrt δ_max) < r_inv) :
    let ε := Real.sqrt |J.trace|
    let M_δ := max 1 (Real.sqrt δ_max)
    let C_E := C_G4 * ((2 * u) * M_δ) ^ 4 / δ_min
    let C_E' := C_G3 * (2 * u) ^ 3 * M_δ ^ 4 / δ_min
    let E := rescaledRemainder J Γ n m φ Θ Hinv
    (∀ θ, ∀ s ∈ Icc (l / 2) (2 * u), |E (s * cos θ) (-s * sin θ)| ≤ C_E * ε ^ 3) ∧
    (∃ dE : ℝ → ℝ → ℝ,
      (∀ θ, ∀ s ∈ Icc (l / 2) (2 * u),
        HasDerivAt (fun ρ ↦ E (ρ * cos θ) (-ρ * sin θ)) (dE θ s) s) ∧
      (∀ θ, ∀ s ∈ Icc (l / 2) (2 * u), |dE θ s| ≤ C_E' * ε ^ 3)) ∧
    (∀ s ∈ Icc (l / 2) (2 * u), Continuous fun θ ↦ E (s * cos θ) (-s * sin θ)) ∧
    (∀ θ, ∀ s ∈ Icc (l / 2) (2 * u),
      ContinuousAt (fun p : ℝ × ℝ ↦ E (p.2 * cos p.1) (-p.2 * sin p.1)) (θ, s)) := by
  intro ε M_δ C_E C_E' E
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (abs_pos.mpr hτ)
  have hδ_pos : 0 < J.det := hδ_min.trans_le hδ.1
  have hsδ_le : Real.sqrt J.det ≤ M_δ := (Real.sqrt_le_sqrt hδ.2).trans (le_max_right 1 _)
  have hMδ_ge : 1 ≤ M_δ := le_max_left 1 (Real.sqrt δ_max)
  have hMδ_pos : 0 < M_δ := lt_of_lt_of_le zero_lt_one hMδ_ge
  have hu_pos : 0 < u := hl.trans hlu
  let γ : ℝ → ℝ → Fin 2 → ℝ := fun θ ρ ↦
    ![ε * (ρ * cos θ), ε * Real.sqrt J.det * (-ρ * sin θ)]
  have hγ_norm : ∀ θ, ∀ s ∈ Icc (l / 2) (2 * u), ‖γ θ s‖ ≤ ε * (2 * u) * M_δ := by
    intro θ s hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · change |ε * (s * cos θ)| ≤ ε * (2 * u) * M_δ
      rw [abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_nonneg hs0]
      calc ε * (s * |cos θ|) ≤ ε * ((2 * u) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hs.2 (abs_cos_le_one θ) (abs_nonneg _) (by positivity)) hε_pos.le
        _ = ε * (2 * u) * 1 := by ring
        _ ≤ ε * (2 * u) * M_δ := mul_le_mul_of_nonneg_left hMδ_ge (by positivity)
    · change |ε * Real.sqrt J.det * (-s * sin θ)| ≤ ε * (2 * u) * M_δ
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hε_pos,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hs0]
      calc ε * Real.sqrt J.det * (s * |sin θ|)
          ≤ ε * M_δ * ((2 * u) * 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsδ_le hε_pos.le)
              (mul_le_mul hs.2 (abs_sin_le_one θ) (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = ε * (2 * u) * M_δ := by ring
  have hγ_mem : ∀ θ, ∀ s ∈ Icc (l / 2) (2 * u), γ θ s ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv :=
    fun θ s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hγ_norm θ s hs).trans_lt hsmall
  have hE_eq : ∀ θ ρ, E (ρ * cos θ) (-ρ * sin θ) =
      (1 / (ε * J.det)) * reducedRemainder J Γ n m φ Θ Hinv (γ θ ρ) := fun _ _ ↦ rfl
  let v : ℝ → Fin 2 → ℝ := fun θ ↦ ![ε * cos θ, -(ε * Real.sqrt J.det * sin θ)]
  have hv_norm : ∀ θ, ‖v θ‖ ≤ ε * M_δ := fun θ ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · change |ε * cos θ| ≤ ε * M_δ
      rw [abs_mul, abs_of_pos hε_pos]
      calc ε * |cos θ| ≤ ε * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one θ) hε_pos.le
        _ ≤ ε * M_δ := mul_le_mul_of_nonneg_left hMδ_ge hε_pos.le
    · change |-(ε * Real.sqrt J.det * sin θ)| ≤ ε * M_δ
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc ε * Real.sqrt J.det * |sin θ| ≤ ε * M_δ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsδ_le hε_pos.le) (abs_sin_le_one θ)
              (abs_nonneg _) (by positivity)
        _ = ε * M_δ := mul_one _
  have hγ_deriv : ∀ θ s, HasDerivAt (γ θ) (v θ) s := fun θ s ↦ by
    refine hasDerivAt_fin_two ?_ ?_
    · simpa [mul_assoc] using ((hasDerivAt_id s).mul_const (cos θ)).const_mul ε
    · exact (((hasDerivAt_id s).neg.mul_const (sin θ)).const_mul
        (ε * Real.sqrt J.det)).congr_deriv (by ring)
  have hcont_joint : ∀ θ, ∀ s ∈ Icc (l / 2) (2 * u),
      ContinuousAt (fun p : ℝ × ℝ ↦ E (p.2 * cos p.1) (-p.2 * sin p.1)) (θ, s) := by
    intro θ s hs
    have hR_at : ContinuousAt (reducedRemainder J Γ n m φ Θ Hinv) (γ θ s) :=
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hγ_mem θ s hs))).continuousAt
    have hγ_cont : Continuous (fun p : ℝ × ℝ ↦ γ p.1 p.2) := by
      rw [continuous_pi_iff]
      intro i; fin_cases i <;> dsimp only [γ] <;> fun_prop
    have hγ_at : ContinuousAt (fun p : ℝ × ℝ ↦ γ p.1 p.2) (θ, s) := hγ_cont.continuousAt
    have hcomp : ContinuousAt (fun p : ℝ × ℝ ↦
        reducedRemainder J Γ n m φ Θ Hinv (γ p.1 p.2)) (θ, s) :=
      ContinuousAt.comp (g := reducedRemainder J Γ n m φ Θ Hinv)
        (f := fun p : ℝ × ℝ ↦ γ p.1 p.2) hR_at hγ_at
    exact continuousAt_const.mul hcomp
  refine ⟨?_, ?_, ?_, hcont_joint⟩
  · intro θ s hs
    rw [hE_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (ε * J.det))]
    have hR := (hval _ (hγ_mem θ s hs)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hγ_norm θ s hs) 4) hCG4)
    have hinv_le : 1 / (ε * J.det) ≤ 1 / (ε * δ_min) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hδ.1 hε_pos.le)
    calc (1 / (ε * J.det)) * |reducedRemainder J Γ n m φ Θ Hinv (γ θ s)|
        ≤ (1 / (ε * δ_min)) * (C_G4 * (ε * (2 * u) * M_δ) ^ 4) :=
          mul_le_mul hinv_le hR (abs_nonneg _) (by positivity)
      _ = C_E * ε ^ 3 := by dsimp only [C_E]; field_simp [hε_pos.ne', hδ_min.ne']
  · refine ⟨fun θ s ↦ (1 / (ε * J.det)) *
        fderiv ℝ (reducedRemainder J Γ n m φ Θ Hinv) (γ θ s) (v θ), ?_, ?_⟩
    · intro θ s hs
      have hfd := (hdiff.differentiableAt
        (Metric.isOpen_ball.mem_nhds (hγ_mem θ s hs))).hasFDerivAt
      have hcomp : HasDerivAt (fun ρ ↦ reducedRemainder J Γ n m φ Θ Hinv (γ θ ρ))
          (fderiv ℝ (reducedRemainder J Γ n m φ Θ Hinv) (γ θ s) (v θ)) s :=
        hfd.comp_hasDerivAt s (hγ_deriv θ s)
      exact hcomp.const_mul (1 / (ε * J.det))
    · intro θ s hs
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (ε * J.det))]
      have hfd_le : |fderiv ℝ (reducedRemainder J Γ n m φ Θ Hinv) (γ θ s) (v θ)| ≤
          C_G3 * (ε * (2 * u) * M_δ) ^ 3 * (ε * M_δ) := by
        calc |fderiv ℝ (reducedRemainder J Γ n m φ Θ Hinv) (γ θ s) (v θ)|
            ≤ ‖fderiv ℝ (reducedRemainder J Γ n m φ Θ Hinv) (γ θ s)‖ * ‖v θ‖ := by
              simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
                (fderiv ℝ (reducedRemainder J Γ n m φ Θ Hinv) (γ θ s)) (v θ)
          _ ≤ (C_G3 * ‖γ θ s‖ ^ 3) * (ε * M_δ) :=
              mul_le_mul (hderiv _ (hγ_mem θ s hs)) (hv_norm θ) (norm_nonneg _) (by positivity)
          _ ≤ (C_G3 * (ε * (2 * u) * M_δ) ^ 3) * (ε * M_δ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hγ_norm θ s hs) 3) hCG3) (by positivity)
      have hinv_le : 1 / (ε * J.det) ≤ 1 / (ε * δ_min) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hδ.1 hε_pos.le)
      calc (1 / (ε * J.det)) * |fderiv ℝ (reducedRemainder J Γ n m φ Θ Hinv) (γ θ s) (v θ)|
          ≤ (1 / (ε * δ_min)) * (C_G3 * (ε * (2 * u) * M_δ) ^ 3 * (ε * M_δ)) :=
            mul_le_mul hinv_le hfd_le (abs_nonneg _) (by positivity)
        _ = C_E' * ε ^ 3 := by dsimp only [C_E']; field_simp [hε_pos.ne', hδ_min.ne']
  · intro s hs
    rw [continuous_iff_continuousAt]
    intro θ
    exact (hcont_joint θ s hs).comp (f := fun θ' : ℝ ↦ (θ', s))
      (Continuous.continuousAt (continuous_id.prodMk continuous_const))

end Papers.arxiv_2504_00268
