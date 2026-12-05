module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignace Bossuyt, Giovanni Samaey, Stefan
   Vandewalle, 'Convergence of the micro-macro Parareal Method for a Linear Scale-Separated
   Ornstein-Uhlenbeck SDE: extended version', arXiv:2501.19210,
   https://arxiv.org/abs/2501.19210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.HurwitzISS
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Linear Multiscale ODE Singular Perturbation Bounds and Classical Coupling Operators

This module formalizes the singular perturbation theory and classical micro-macro coupling
operators for linear scale-separated ordinary differential equations under standard Lean axioms,
covering the linear multiscale test system and reduced model from Bossuyt, Vandewalle, and Samaey
(`arXiv:2501.19210`).

1. **Canonical Euclidean Micro-Macro State Space and Classical Coupling Operators**:
   `MicroState d := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))` carries the Euclidean product norm
   `‖(x, y)‖ = √(|x|² + ‖y‖²)`. We define `restrictClassical`, `fastProjClassical`,
   `matchingClassical`, `equilibriumLift`, and `initLift`, together with continuous linear map
   bundles and the continuity bound `‖matchingClassical X u‖ ≤ ‖X‖ + ‖fastProjClassical u‖`.
2. **Spectral Margin and Matrix Exponential Decay**:
   `HasSpectralMargin A μMin` encodes `0 < μMin` and `μMin ≤ z.re` for every complex root `z` of
   `A.charpoly`. We prove Hurwitz stability of `-A` and `-A + c • 1` (`c < μMin`), invertibility
   of `A`, and the half-margin operator-norm decay and inverse bound
   `‖Matrix.toEuclideanCLM (NormedSpace.exp ((-t) • A))‖ ≤ C * Real.exp (-(μMin / 2) * t)` and
   `‖Matrix.toEuclideanCLM A⁻¹‖ ≤ C / μMin`.
3. **Multiscale Linear ODE, Reduced Model, and Unified Singular Perturbation Engine**:
   We define `multiscaleCLM`, `multiscaleSol`, `reducedLambda`, `reducedSol`, and the logarithmic
   boundary-layer time `boundaryLayerTime μMin ε = (2 * ε / μMin) * Real.log (1 / ε)`. We prove
   the parameterized-`A(ε)` singular perturbation theorem `exists_uniform_multiscale_bounds` via
   exponential input-to-state stability and variation of constants on the quasi-steady residual
   `z(t) = y(t) - x(t) • A(ε)⁻¹ q`, and specialize it to constant `A` in
   `lemma_properties_multiscale_system` and `lemma_properties_multiscale_system_of_hasDerivAt`.

## Main declarations

* `Papers.«arxiv-2501.19210».MicroState`, `Papers.«arxiv-2501.19210».mkMicroState`,
  `Papers.«arxiv-2501.19210».restrictClassical`, `Papers.«arxiv-2501.19210».fastProjClassical`,
  `Papers.«arxiv-2501.19210».matchingClassical`, `Papers.«arxiv-2501.19210».equilibriumLift`,
  `Papers.«arxiv-2501.19210».initLift`, `Papers.«arxiv-2501.19210».norm_matchingClassical_le`.
* `Papers.«arxiv-2501.19210».HasSpectralMargin`,
  `Papers.«arxiv-2501.19210».HasSpectralMargin.smul_one`,
  `Papers.«arxiv-2501.19210».HasSpectralMargin.neg_add_smul_isHurwitzStable`,
  `Papers.«arxiv-2501.19210».HasSpectralMargin.exists_exp_neg_decay`.
* `Papers.«arxiv-2501.19210».multiscaleCLM`, `Papers.«arxiv-2501.19210».multiscaleSol`,
  `Papers.«arxiv-2501.19210».eq_multiscaleSol_of_hasDerivAt`,
  `Papers.«arxiv-2501.19210».reducedLambda`, `Papers.«arxiv-2501.19210».reducedSol`,
  `Papers.«arxiv-2501.19210».boundaryLayerTime`,
  `Papers.«arxiv-2501.19210».exists_boundaryLayerTime_lt`.
* `Papers.«arxiv-2501.19210».exists_uniform_multiscale_bounds`,
  `Papers.«arxiv-2501.19210».lemma_properties_multiscale_system`,
  `Papers.«arxiv-2501.19210».lemma_properties_multiscale_system_of_hasDerivAt`.

## Source correspondence

* `the_rest.tex`, lines 5–33 (equations `\label{test_system_Samaey_2013}` and
  `\label{definition_lambda}`): `MicroState`, `HasSpectralMargin`, `multiscaleCLM`,
  `multiscaleSol`, `reducedLambda`, `reducedSol`.
* `the_rest.tex`, lines 35–59 (`\label{lemma_properties_multiscale_system_2013}`, equations
  `\label{my_2013_eq_2_8}`, `\label{my_2013_eq_2_13}`, `\label{my_2013_eq_2_14}`):
  `boundaryLayerTime`, `exists_uniform_multiscale_bounds`, `lemma_properties_multiscale_system`,
  `lemma_properties_multiscale_system_of_hasDerivAt`.
* `the_rest.tex`, lines 62–98 (`\label{definition_classical_coupling_operators}`,
  `\label{continuity_property_matching}`) and line 124 (initial-condition lifting):
  `restrictClassical`, `fastProjClassical`, `matchingClassical`, `equilibriumLift`, `initLift`,
  `norm_matchingClassical_le`, `norm_matchingClassical_mkMicroState_le`.
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Polynomial Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2501_19210

/-! ### Part 1: Canonical Euclidean Micro-Macro State Space and Classical Coupling Operators -/

section CouplingOperators

/-- Canonical Euclidean micro-state space `ℝ × ℝ^d` endowed with the `ℓ²` product norm
`‖(x, y)‖ = √(|x|² + ‖y‖²)` for a scalar slow variable and a `d`-dimensional fast variable. -/
abbrev MicroState (d : ℕ) : Type :=
  WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))

/-- Constructs a micro state `(x, y)` in `MicroState d` from slow component `x : ℝ` and fast
component `y : EuclideanSpace ℝ (Fin d)`. -/
def mkMicroState {d : ℕ} (x : ℝ) (y : EuclideanSpace ℝ (Fin d)) : MicroState d :=
  WithLp.toLp 2 (x, y)

/-- Definitional unfolding of `mkMicroState`. -/
theorem mkMicroState_def {d : ℕ} (x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    mkMicroState x y = WithLp.toLp 2 (x, y) := rfl

/-- Classical restriction operator extracting the slow scalar component `x` from `u = (x, y)`. -/
def restrictClassical {d : ℕ} (u : MicroState d) : ℝ :=
  (WithLp.ofLp u).1

/-- Definitional unfolding of `restrictClassical`. -/
theorem restrictClassical_def {d : ℕ} (u : MicroState d) :
    restrictClassical u = (WithLp.ofLp u).1 := rfl

/-- Classical restriction operator bundled as a continuous linear map `MicroState d →L[ℝ] ℝ`. -/
def restrictClassicalCLM (d : ℕ) : MicroState d →L[ℝ] ℝ :=
  WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `restrictClassicalCLM`. -/
theorem restrictClassicalCLM_def (d : ℕ) :
    restrictClassicalCLM d = WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d)) := rfl

/-- Evaluation of `restrictClassicalCLM` agrees with `restrictClassical`. -/
@[simp, grind =] theorem restrictClassicalCLM_apply {d : ℕ} (u : MicroState d) :
    restrictClassicalCLM d u = restrictClassical u := rfl

/-- Evaluation of the underlying linear map of `restrictClassicalCLM`. -/
@[simp, grind =] theorem restrictClassicalCLM_toLinearMap_apply {d : ℕ} (u : MicroState d) :
    (restrictClassicalCLM d).toLinearMap u = restrictClassical u := rfl

/-- Fast-component projection extracting `y : EuclideanSpace ℝ (Fin d)` from `u = (x, y)`. -/
def fastProjClassical {d : ℕ} (u : MicroState d) : EuclideanSpace ℝ (Fin d) := (WithLp.ofLp u).2

/-- Definitional unfolding of `fastProjClassical`. -/
theorem fastProjClassical_def {d : ℕ} (u : MicroState d) :
    fastProjClassical u = (WithLp.ofLp u).2 := rfl

/-- Fast-component projection bundled as a continuous linear map
`MicroState d →L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
def fastProjClassicalCLM (d : ℕ) : MicroState d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `fastProjClassicalCLM`. -/
theorem fastProjClassicalCLM_def (d : ℕ) :
    fastProjClassicalCLM d = WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d)) := rfl

/-- Evaluation of `fastProjClassicalCLM` agrees with `fastProjClassical`. -/
@[simp, grind =] theorem fastProjClassicalCLM_apply {d : ℕ} (u : MicroState d) :
    fastProjClassicalCLM d u = fastProjClassical u := rfl

/-- Evaluation of the underlying linear map of `fastProjClassicalCLM`. -/
@[simp, grind =] theorem fastProjClassicalCLM_toLinearMap_apply {d : ℕ} (u : MicroState d) :
    (fastProjClassicalCLM d).toLinearMap u = fastProjClassical u := rfl

/-- Classical matching operator replacing the slow component of `u` by `X` while retaining
`fastProjClassical u`. -/
def matchingClassical {d : ℕ} (X : ℝ) (u : MicroState d) : MicroState d :=
  mkMicroState X (fastProjClassical u)

/-- Definitional unfolding of `matchingClassical`. -/
theorem matchingClassical_def {d : ℕ} (X : ℝ) (u : MicroState d) :
    matchingClassical X u = mkMicroState X (fastProjClassical u) := rfl

/-- Jointly linear bundle of `matchingClassical` on `ℝ × MicroState d` as a continuous linear map.
-/
def matchingClassicalCLM (d : ℕ) : (ℝ × MicroState d) →L[ℝ] MicroState d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.fst ℝ ℝ (MicroState d)).prod
      (fastProjClassicalCLM d ∘L ContinuousLinearMap.snd ℝ ℝ (MicroState d)))

/-- Evaluation of `matchingClassicalCLM` on a macro-micro pair `(X, u)`. -/
@[simp, grind =] theorem matchingClassicalCLM_apply {d : ℕ} (p : ℝ × MicroState d) :
    matchingClassicalCLM d p = matchingClassical p.1 p.2 := rfl

/-- Conditional-equilibrium lifting operator sending a macro state `X` to `(X, X • A⁻¹ q)`. -/
noncomputable def equilibriumLift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (X : ℝ) : MicroState d :=
  mkMicroState X (X • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q)

/-- Definitional unfolding of `equilibriumLift`. -/
theorem equilibriumLift_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (X : ℝ) :
    equilibriumLift A q X = mkMicroState X (X • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q) := rfl

/-- Conditional-equilibrium lifting operator bundled as a continuous linear map
`ℝ →L[ℝ] MicroState d`. -/
noncomputable def equilibriumLiftCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : ℝ →L[ℝ] MicroState d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.id ℝ ℝ).prod
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q)))

/-- Evaluation of `equilibriumLiftCLM` agrees with `equilibriumLift`. -/
@[simp, grind =] theorem equilibriumLiftCLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (X : ℝ) :
    equilibriumLiftCLM A q X = equilibriumLift A q X := by
  simp [equilibriumLiftCLM, equilibriumLift, mkMicroState]

/-- Initial-condition lifting operator sending `X` to `(X, y₀)` with fixed fast state `y₀`. -/
def initLift {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) (X : ℝ) : MicroState d := mkMicroState X y₀

/-- Definitional unfolding of `initLift`. -/
theorem initLift_def {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) (X : ℝ) :
    initLift y₀ X = mkMicroState X y₀ := rfl

/-- Slow component of `mkMicroState x y`. -/
@[simp, grind =] theorem restrictClassical_mkMicroState {d : ℕ} (x : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : restrictClassical (mkMicroState x y) = x := rfl

/-- Fast component of `mkMicroState x y`. -/
@[simp, grind =] theorem fastProjClassical_mkMicroState {d : ℕ} (x : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : fastProjClassical (mkMicroState x y) = y := rfl

/-- Reassembling the slow and fast components of `u` recovers `u`. -/
@[simp, grind =] theorem mkMicroState_eta {d : ℕ} (u : MicroState d) :
    mkMicroState (restrictClassical u) (fastProjClassical u) = u := rfl

/-- Extensionality for `MicroState d` via slow and fast projections. -/
theorem microState_ext {d : ℕ} {u v : MicroState d}
    (hx : restrictClassical u = restrictClassical v)
    (hy : fastProjClassical u = fastProjClassical v) : u = v := by
  rw [← mkMicroState_eta u, ← mkMicroState_eta v, hx, hy]

/-- `mkMicroState` preserves zero. -/
@[simp, grind =] theorem mkMicroState_zero {d : ℕ} :
    mkMicroState (0 : ℝ) (0 : EuclideanSpace ℝ (Fin d)) = 0 := rfl

/-- `mkMicroState` distributes over componentwise addition. -/
@[simp, grind =] theorem mkMicroState_add {d : ℕ} (x₁ x₂ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    mkMicroState (x₁ + x₂) (y₁ + y₂) = mkMicroState x₁ y₁ + mkMicroState x₂ y₂ := rfl

/-- `mkMicroState` distributes over componentwise subtraction. -/
@[simp, grind =] theorem mkMicroState_sub {d : ℕ} (x₁ x₂ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    mkMicroState (x₁ - x₂) (y₁ - y₂) = mkMicroState x₁ y₁ - mkMicroState x₂ y₂ := rfl

/-- `mkMicroState` commutes with negation. -/
@[simp, grind =] theorem mkMicroState_neg {d : ℕ} (x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    mkMicroState (-x) (-y) = -mkMicroState x y := rfl

/-- `mkMicroState` commutes with scalar multiplication. -/
@[simp, grind =] theorem mkMicroState_smul {d : ℕ} (c x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    mkMicroState (c * x) (c • y) = c • mkMicroState x y := rfl

/-- `restrictClassical` maps `0` to `0`. -/
@[simp, grind =] theorem restrictClassical_zero {d : ℕ} :
    restrictClassical (0 : MicroState d) = 0 := rfl

/-- `restrictClassical` preserves addition. -/
@[simp, grind =] theorem restrictClassical_add {d : ℕ} (u v : MicroState d) :
    restrictClassical (u + v) = restrictClassical u + restrictClassical v := rfl

/-- `restrictClassical` preserves subtraction. -/
@[simp, grind =] theorem restrictClassical_sub {d : ℕ} (u v : MicroState d) :
    restrictClassical (u - v) = restrictClassical u - restrictClassical v := rfl

/-- `restrictClassical` commutes with negation. -/
@[simp, grind =] theorem restrictClassical_neg {d : ℕ} (u : MicroState d) :
    restrictClassical (-u) = -restrictClassical u := rfl

/-- `restrictClassical` commutes with scalar multiplication. -/
@[simp, grind =] theorem restrictClassical_smul {d : ℕ} (c : ℝ) (u : MicroState d) :
    restrictClassical (c • u) = c * restrictClassical u := rfl

/-- `fastProjClassical` maps `0` to `0`. -/
@[simp, grind =] theorem fastProjClassical_zero {d : ℕ} :
    fastProjClassical (0 : MicroState d) = 0 := rfl

/-- `fastProjClassical` preserves addition. -/
@[simp, grind =] theorem fastProjClassical_add {d : ℕ} (u v : MicroState d) :
    fastProjClassical (u + v) = fastProjClassical u + fastProjClassical v := rfl

/-- `fastProjClassical` preserves subtraction. -/
@[simp, grind =] theorem fastProjClassical_sub {d : ℕ} (u v : MicroState d) :
    fastProjClassical (u - v) = fastProjClassical u - fastProjClassical v := rfl

/-- `fastProjClassical` commutes with negation. -/
@[simp, grind =] theorem fastProjClassical_neg {d : ℕ} (u : MicroState d) :
    fastProjClassical (-u) = -fastProjClassical u := rfl

/-- `fastProjClassical` commutes with scalar multiplication. -/
@[simp, grind =] theorem fastProjClassical_smul {d : ℕ} (c : ℝ) (u : MicroState d) :
    fastProjClassical (c • u) = c • fastProjClassical u := rfl

/-- Restricting `matchingClassical X u` yields `X`. -/
@[simp, grind =] theorem restrictClassical_matchingClassical {d : ℕ} (X : ℝ) (u : MicroState d) :
    restrictClassical (matchingClassical X u) = X := rfl

/-- Projecting `matchingClassical X u` onto the fast subspace yields `fastProjClassical u`. -/
@[simp, grind =] theorem fastProjClassical_matchingClassical {d : ℕ} (X : ℝ) (u : MicroState d) :
    fastProjClassical (matchingClassical X u) = fastProjClassical u := rfl

/-- Matching a micro state `u` with its own restriction leaves `u` unchanged. -/
@[simp, grind =] theorem matchingClassical_restrictClassical_self {d : ℕ} (u : MicroState d) :
    matchingClassical (restrictClassical u) u = u := rfl

/-- Evaluation of `matchingClassical` on `mkMicroState x y`. -/
@[simp, grind =] theorem matchingClassical_mkMicroState {d : ℕ} (X x : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    matchingClassical X (mkMicroState x y) = mkMicroState X y := rfl

/-- `matchingClassical` maps `(0, 0)` to `0`. -/
@[simp, grind =] theorem matchingClassical_zero {d : ℕ} :
    matchingClassical (0 : ℝ) (0 : MicroState d) = 0 := rfl

/-- Joint additivity of `matchingClassical` in `(X, u)`. -/
@[simp, grind =] theorem matchingClassical_add {d : ℕ} (X₁ X₂ : ℝ) (u₁ u₂ : MicroState d) :
    matchingClassical (X₁ + X₂) (u₁ + u₂) =
      matchingClassical X₁ u₁ + matchingClassical X₂ u₂ := rfl

/-- Joint subtraction preservation of `matchingClassical` in `(X, u)`. -/
@[simp, grind =] theorem matchingClassical_sub {d : ℕ} (X₁ X₂ : ℝ) (u₁ u₂ : MicroState d) :
    matchingClassical (X₁ - X₂) (u₁ - u₂) =
      matchingClassical X₁ u₁ - matchingClassical X₂ u₂ := rfl

/-- Joint negation preservation of `matchingClassical` in `(X, u)`. -/
@[simp, grind =] theorem matchingClassical_neg {d : ℕ} (X : ℝ) (u : MicroState d) :
    matchingClassical (-X) (-u) = -matchingClassical X u := rfl

/-- Joint scalar homogeneity of `matchingClassical` in `(X, u)`. -/
@[simp, grind =] theorem matchingClassical_smul {d : ℕ} (c X : ℝ) (u : MicroState d) :
    matchingClassical (c * X) (c • u) = c • matchingClassical X u := rfl

/-- Restricting `equilibriumLift A q X` recovers `X`. -/
@[simp, grind =] theorem restrictClassical_equilibriumLift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (X : ℝ) :
    restrictClassical (equilibriumLift A q X) = X := rfl

/-- Fast component of `equilibriumLift A q X`. -/
@[simp, grind =] theorem fastProjClassical_equilibriumLift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (X : ℝ) :
    fastProjClassical (equilibriumLift A q X) = X • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q := rfl

/-- `equilibriumLift` maps `0` to `0`. -/
@[simp, grind =] theorem equilibriumLift_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : equilibriumLift A q 0 = 0 := by simp [equilibriumLift]

/-- `equilibriumLift` is additive in `X`. -/
theorem equilibriumLift_add {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (X₁ X₂ : ℝ) :
    equilibriumLift A q (X₁ + X₂) = equilibriumLift A q X₁ + equilibriumLift A q X₂ := by
  simp [equilibriumLift, add_smul]

/-- `equilibriumLift` preserves subtraction in `X`. -/
theorem equilibriumLift_sub {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (X₁ X₂ : ℝ) :
    equilibriumLift A q (X₁ - X₂) = equilibriumLift A q X₁ - equilibriumLift A q X₂ := by
  simp [equilibriumLift, sub_smul]

/-- Restricting `initLift y₀ X` recovers `X`. -/
@[simp, grind =] theorem restrictClassical_initLift {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d))
    (X : ℝ) : restrictClassical (initLift y₀ X) = X := rfl

/-- Fast component of `initLift y₀ X` equals `y₀`. -/
@[simp, grind =] theorem fastProjClassical_initLift {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d))
    (X : ℝ) : fastProjClassical (initLift y₀ X) = y₀ := rfl

/-- Difference of two initial-condition lifts cancels the fixed fast vector `y₀`. -/
@[simp, grind =] theorem initLift_sub_initLift {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d))
    (X₁ X₂ : ℝ) : initLift y₀ X₁ - initLift y₀ X₂ = mkMicroState (X₁ - X₂) 0 := by
  rw [initLift_def, initLift_def, ← mkMicroState_sub, sub_self]

/-- Squared Euclidean norm of `mkMicroState x y`. -/
@[simp, grind =] theorem norm_mkMicroState_sq {d : ℕ} (x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖mkMicroState x y‖ ^ 2 = |x| ^ 2 + ‖y‖ ^ 2 := by
  simpa [mkMicroState, Real.norm_eq_abs] using
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, y))

/-- Squared Euclidean norm of `u` in terms of its slow and fast projections. -/
theorem norm_microState_sq {d : ℕ} (u : MicroState d) :
    ‖u‖ ^ 2 = |restrictClassical u| ^ 2 + ‖fastProjClassical u‖ ^ 2 := by
  simpa using norm_mkMicroState_sq (restrictClassical u) (fastProjClassical u)

/-- Norm of `mkMicroState x 0` equals `|x|`. -/
@[simp, grind =] theorem norm_mkMicroState_zero_right {d : ℕ} (x : ℝ) :
    ‖mkMicroState x (0 : EuclideanSpace ℝ (Fin d))‖ = |x| := by
  simp [mkMicroState, Real.norm_eq_abs]

/-- Norm of `mkMicroState 0 y` equals `‖y‖`. -/
@[simp, grind =] theorem norm_mkMicroState_zero_left {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ‖mkMicroState (0 : ℝ) y‖ = ‖y‖ := by simp [mkMicroState]

/-- The slow restriction is 1-Lipschitz (`|restrictClassical u| ≤ ‖u‖`). -/
theorem abs_restrictClassical_le_norm {d : ℕ} (u : MicroState d) :
    |restrictClassical u| ≤ ‖u‖ := by
  rw [← Real.norm_eq_abs]; exact WithLp.norm_fst_le ℝ u

/-- The fast projection is 1-Lipschitz (`‖fastProjClassical u‖ ≤ ‖u‖`). -/
theorem norm_fastProjClassical_le_norm {d : ℕ} (u : MicroState d) :
    ‖fastProjClassical u‖ ≤ ‖u‖ := WithLp.norm_snd_le ℝ u

/-- Triangle-inequality upper bound on `‖mkMicroState x y‖` by `|x| + ‖y‖`. -/
theorem norm_mkMicroState_le {d : ℕ} (x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖mkMicroState x y‖ ≤ |x| + ‖y‖ := by
  have hsplit : mkMicroState x y = mkMicroState x 0 + mkMicroState 0 y := by
    rw [← mkMicroState_add, add_zero, zero_add]
  rw [hsplit]
  exact (norm_add_le _ _).trans_eq
    (by rw [norm_mkMicroState_zero_right, norm_mkMicroState_zero_left])

/-- Triangle-inequality upper bound `‖u‖ ≤ |restrictClassical u| + ‖fastProjClassical u‖`. -/
theorem le_abs_add_norm_fastProjClassical {d : ℕ} (u : MicroState d) :
    ‖u‖ ≤ |restrictClassical u| + ‖fastProjClassical u‖ := by
  simpa using norm_mkMicroState_le (restrictClassical u) (fastProjClassical u)

/-- **Continuity bound for the classical matching operator**:
`‖matchingClassical X u‖ ≤ ‖X‖ + ‖fastProjClassical u‖`. -/
theorem norm_matchingClassical_le {d : ℕ} (X : ℝ) (u : MicroState d) :
    ‖matchingClassical X u‖ ≤ ‖X‖ + ‖fastProjClassical u‖ := by
  simpa [matchingClassical, Real.norm_eq_abs] using norm_mkMicroState_le X (fastProjClassical u)

/-- Explicit pair form of the continuity bound for `matchingClassical`:
`‖matchingClassical X (mkMicroState x y)‖ ≤ |X| + ‖y‖`. -/
theorem norm_matchingClassical_mkMicroState_le {d : ℕ} (X x : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖matchingClassical X (mkMicroState x y)‖ ≤ |X| + ‖y‖ := by
  simpa [Real.norm_eq_abs] using norm_matchingClassical_le X (mkMicroState x y)

end CouplingOperators

/-! ### Part 2: Spectral Margin and Matrix Exponential Decay -/

section SpectralMargin

/-- A matrix `A : Matrix (Fin d) (Fin d) ℝ` has **spectral margin** `μMin` if `0 < μMin` and every
complex root `z` of `A.charpoly` satisfies `μMin ≤ z.re`. -/
def HasSpectralMargin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (μMin : ℝ) : Prop :=
  0 < μMin ∧ ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → μMin ≤ z.re

/-- Definitional unfolding of `HasSpectralMargin`. -/
theorem hasSpectralMargin_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (μMin : ℝ) :
    HasSpectralMargin A μMin =
      (0 < μMin ∧ ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → μMin ≤ z.re) := rfl

/-- Characterization of `HasSpectralMargin`. -/
@[simp, grind =] theorem hasSpectralMargin_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {μMin : ℝ} :
    HasSpectralMargin A μMin ↔
      0 < μMin ∧ ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → μMin ≤ z.re := Iff.rfl

/-- Positivity of the spectral margin parameter `μMin`. -/
theorem HasSpectralMargin.pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {μMin : ℝ}
    (hA : HasSpectralMargin A μMin) : 0 < μMin := hA.1

/-- Monotonicity of `HasSpectralMargin` under lowering the positive margin bound. -/
theorem HasSpectralMargin.mono {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {μ₁ μ₂ : ℝ}
    (hA : HasSpectralMargin A μ₂) (hμ₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂) :
    HasSpectralMargin A μ₁ :=
  ⟨hμ₁, fun z hz ↦ hle.trans (hA.2 z hz)⟩

private lemma HasSpectralMargin.re_ge_of_eigenvector {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {μMin : ℝ} (hA : HasSpectralMargin A μMin) {w : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (hmv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = w • v) : μMin ≤ w.re := by
  have haeval : aeval w A.charpoly = 0 := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec]
    have h1 : (Matrix.scalar (Fin d) w) *ᵥ v = w • v := by simp [Matrix.scalar_apply]
    rw [h1, hmv, sub_self]
  exact hA.2 w haeval

/-- **Shifted Hurwitz stability**: if `A` has spectral margin `μMin` and `c < μMin`, then
`-A + c • 1` is Hurwitz stable. -/
theorem HasSpectralMargin.neg_add_smul_isHurwitzStable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {μMin c : ℝ} (hA : HasSpectralMargin A μMin) (hc : c < μMin) :
    (-A + c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  have hmap : (-A + c • (1 : Matrix (Fin d) (Fin d) ℝ)).map (algebraMap ℝ ℂ) =
      -A.map (algebraMap ℝ ℂ) + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext r s; by_cases hrs : r = s <;> simp [hrs]
  rw [hmap, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
  have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = ((c : ℂ) - z) • v := by
    rw [sub_smul]; ext i
    have hi := congrFun hmv i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  have hre : μMin ≤ ((c : ℂ) - z).re := hA.re_ge_of_eigenvector hv hAv
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith

/-- If `A` has spectral margin `μMin`, then `-A` is Hurwitz stable. -/
theorem HasSpectralMargin.neg_isHurwitzStable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {μMin : ℝ} (hA : HasSpectralMargin A μMin) : (-A).IsHurwitzStable := by
  simpa using hA.neg_add_smul_isHurwitzStable hA.pos

/-- Every matrix with a positive spectral margin has nonzero determinant. -/
theorem HasSpectralMargin.det_ne_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {μMin : ℝ}
    (hA : HasSpectralMargin A μMin) : A.det ≠ 0 := by
  intro hdet
  apply hA.neg_isHurwitzStable.det_ne_zero
  rw [Matrix.det_neg, hdet, mul_zero]

/-- Every matrix with a positive spectral margin is invertible (`IsUnit A`). -/
theorem HasSpectralMargin.isUnit {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {μMin : ℝ}
    (hA : HasSpectralMargin A μMin) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA.det_ne_zero)

/-- **Matrix exponential half-margin decay and inverse norm bound**: if `HasSpectralMargin A μMin`,
there exists `C > 0` such that for all `t ≥ 0`,
`‖Matrix.toEuclideanCLM (NormedSpace.exp ((-t) • A))‖ ≤ C * Real.exp (-(μMin / 2) * t)` and
`‖Matrix.toEuclideanCLM A⁻¹‖ ≤ C / μMin`. -/
theorem HasSpectralMargin.exists_exp_neg_decay {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {μMin : ℝ} (hA : HasSpectralMargin A μMin) :
    ∃ C : ℝ, 0 < C ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-t) • A))‖ ≤
          C * Real.exp (-(μMin / 2) * t)) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ ≤ C / μMin := by
  open scoped Matrix.Norms.L2Operator in
  let H : Matrix (Fin d) (Fin d) ℝ := -A + (μMin / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hH : H.IsHurwitzStable := hA.neg_add_smul_isHurwitzStable (half_lt_self hA.pos)
  obtain ⟨K, α, hK, hα, hKbound⟩ := hH.exists_l2_opNorm_exp_smul_le
  let C : ℝ := max K (μMin * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ + 1)
  refine ⟨C, lt_of_lt_of_le hK (le_max_left _ _), fun t ht ↦ ?_, ?_⟩
  · have hsplit : (-t) • A =
        t • H + (-(μMin / 2) * t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      dsimp [H]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
    have hcomm : Commute (t • H) ((-(μMin / 2) * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      ((Commute.one_right H).smul_left t).smul_right (-(μMin / 2) * t)
    have hexp1 : NormedSpace.exp ((-(μMin / 2) * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        Real.exp (-(μMin / 2) * t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      have hdiag : (-(μMin / 2) * t) • (1 : Matrix (Fin d) (Fin d) ℝ) =
          Matrix.diagonal fun _ : Fin d ↦ -(μMin / 2) * t := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.exp_diagonal]
      ext i j; by_cases hij : i = j <;> simp [hij, Real.exp_eq_exp_ℝ]
    have hexp : NormedSpace.exp ((-t) • A) =
        Real.exp (-(μMin / 2) * t) • NormedSpace.exp (t • H) := by
      rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp1, Matrix.mul_smul, Matrix.mul_one]
    rw [← Matrix.cstar_norm_def, hexp, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      Real.exp (-(μMin / 2) * t) * ‖NormedSpace.exp (t • H)‖
        ≤ Real.exp (-(μMin / 2) * t) * (K * Real.exp (-α * t)) :=
          mul_le_mul_of_nonneg_left (hKbound t ht) (Real.exp_nonneg _)
      _ ≤ Real.exp (-(μMin / 2) * t) * (K * 1) := by
          gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ ≤ Real.exp (-(μMin / 2) * t) * C := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_nonneg _)
      _ = C * Real.exp (-(μMin / 2) * t) := mul_comm _ _
  · refine (le_div_iff₀' hA.pos).mpr ?_
    have h1 : μMin * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ + 1 ≤ C := le_max_right _ _
    linarith

/-- Any positive scalar multiple `μ • 1` (`0 < μ`) of the `d × d` identity matrix satisfies
`HasSpectralMargin (μ • 1) μ`, witnessing non-vacuity of `HasSpectralMargin` for arbitrary `d`. -/
theorem HasSpectralMargin.smul_one {d : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    HasSpectralMargin (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) μ := by
  refine ⟨hμ, fun z hz ↦ ?_⟩
  have hdiag : μ • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ : Fin d ↦ μ := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.charpoly_diagonal] at hz
  simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hz
  obtain ⟨_, hsub⟩ := hz
  have hz_eq : z = (μ : ℂ) := sub_eq_zero.mp hsub
  simp [hz_eq]

end SpectralMargin

/-! ### Part 3: Multiscale Linear ODE, Reduced Model, and Unified Singular Perturbation Engine -/

section MultiscaleSystem

/-- Continuous linear generator on `MicroState d` of the linear scale-separated ODE
`x' = a * x + ⟪p, y⟫_ℝ`, `y' = ε⁻¹ • (x • q - A y)`. -/
noncomputable def multiscaleCLM {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : MicroState d →L[ℝ] MicroState d :=
  let slowMap : MicroState d →L[ℝ] ℝ :=
    a • restrictClassicalCLM d + (innerSL ℝ p).comp (fastProjClassicalCLM d)
  let fastMap : MicroState d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ε⁻¹ • ((ContinuousLinearMap.smulRight (restrictClassicalCLM d) q) -
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp (fastProjClassicalCLM d))
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap ∘L
    (slowMap.prod fastMap)

/-- Slow component of `multiscaleCLM a p q A ε u`. -/
@[simp, grind =] theorem restrictClassical_multiscaleCLM {d : ℕ} (a : ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (u : MicroState d) :
    restrictClassical (multiscaleCLM a p q A ε u) =
      a * restrictClassical u + inner ℝ p (fastProjClassical u) := by
  simp [multiscaleCLM, restrictClassical]

/-- Fast component of `multiscaleCLM a p q A ε u`. -/
@[simp, grind =] theorem fastProjClassical_multiscaleCLM {d : ℕ} (a : ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (u : MicroState d) :
    fastProjClassical (multiscaleCLM a p q A ε u) =
      ε⁻¹ • (restrictClassical u • q - Matrix.toEuclideanCLM (𝕜 := ℝ) A (fastProjClassical u)) := by
  simp [multiscaleCLM, fastProjClassical]

/-- Explicit component formula for `multiscaleCLM` on `mkMicroState x y`. -/
theorem multiscaleCLM_mkMicroState {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    multiscaleCLM a p q A ε (mkMicroState x y) =
      mkMicroState (a * x + inner ℝ p y)
        (ε⁻¹ • (x • q - Matrix.toEuclideanCLM (𝕜 := ℝ) A y)) := by
  apply microState_ext <;> simp

/-- Exact solution operator `t ↦ exp (t • multiscaleCLM a p q A ε) u₀` of the homogeneous linear
multiscale ODE. -/
noncomputable def multiscaleSol {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (u₀ : MicroState d) (t : ℝ) : MicroState d :=
  NormedSpace.exp (t • multiscaleCLM a p q A ε) u₀

/-- Definitional unfolding of `multiscaleSol`. -/
theorem multiscaleSol_def {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (u₀ : MicroState d) (t : ℝ) :
    multiscaleSol a p q A ε u₀ t = NormedSpace.exp (t • multiscaleCLM a p q A ε) u₀ := rfl

/-- At `t = 0`, `multiscaleSol` evaluates to `u₀`. -/
@[simp, grind =] theorem multiscaleSol_zero {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (u₀ : MicroState d) :
    multiscaleSol a p q A ε u₀ 0 = u₀ := by simp [multiscaleSol]

/-- Semigroup flow property of `multiscaleSol`. -/
theorem multiscaleSol_add {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (u₀ : MicroState d) (t s : ℝ) :
    multiscaleSol a p q A ε u₀ (t + s) =
      multiscaleSol a p q A ε (multiscaleSol a p q A ε u₀ t) s := by
  rw [multiscaleSol, multiscaleSol, multiscaleSol, add_comm t s,
    ContinuousLinearMap.exp_add_smul_apply]

/-- Linearity of `multiscaleSol` in the initial micro state `u₀` (addition). -/
theorem multiscaleSol_add_init {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (u₁ u₂ : MicroState d) (t : ℝ) :
    multiscaleSol a p q A ε (u₁ + u₂) t =
      multiscaleSol a p q A ε u₁ t + multiscaleSol a p q A ε u₂ t :=
  map_add (NormedSpace.exp (t • multiscaleCLM a p q A ε)) u₁ u₂

/-- Linearity of `multiscaleSol` in the initial micro state `u₀` (subtraction). -/
theorem multiscaleSol_sub_init {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (u₁ u₂ : MicroState d) (t : ℝ) :
    multiscaleSol a p q A ε (u₁ - u₂) t =
      multiscaleSol a p q A ε u₁ t - multiscaleSol a p q A ε u₂ t :=
  map_sub (NormedSpace.exp (t • multiscaleCLM a p q A ε)) u₁ u₂

/-- `multiscaleSol` from zero initial state is identically zero. -/
@[simp, grind =] theorem multiscaleSol_zero_init {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε t : ℝ) :
    multiscaleSol a p q A ε 0 t = 0 :=
  map_zero (NormedSpace.exp (t • multiscaleCLM a p q A ε))

/-- Time derivative of `multiscaleSol`. -/
theorem hasDerivAt_multiscaleSol {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (u₀ : MicroState d) (t : ℝ) :
    HasDerivAt (multiscaleSol a p q A ε u₀)
      (multiscaleCLM a p q A ε (multiscaleSol a p q A ε u₀ t)) t := by
  have h := (hasDerivAt_exp_smul_const' (multiscaleCLM a p q A ε) t).clm_apply
    (hasDerivAt_const t u₀)
  exact h.congr_deriv (by simp [multiscaleSol, mul_apply_eq_comp])

/-- Slow-component derivative of `multiscaleSol`. -/
theorem hasDerivAt_restrictClassical_multiscaleSol {d : ℕ} (a : ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (u₀ : MicroState d) (t : ℝ) :
    HasDerivAt (fun s ↦ restrictClassical (multiscaleSol a p q A ε u₀ s))
      (a * restrictClassical (multiscaleSol a p q A ε u₀ t) +
        inner ℝ p (fastProjClassical (multiscaleSol a p q A ε u₀ t))) t :=
  ((restrictClassicalCLM d).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_multiscaleSol a p q A ε u₀ t)).congr_deriv (by simp)

/-- Fast-component derivative of `multiscaleSol`. -/
theorem hasDerivAt_fastProjClassical_multiscaleSol {d : ℕ} (a : ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (u₀ : MicroState d) (t : ℝ) :
    HasDerivAt (fun s ↦ fastProjClassical (multiscaleSol a p q A ε u₀ s))
      (ε⁻¹ • (restrictClassical (multiscaleSol a p q A ε u₀ t) • q -
        Matrix.toEuclideanCLM (𝕜 := ℝ) A
          (fastProjClassical (multiscaleSol a p q A ε u₀ t)))) t :=
  ((fastProjClassicalCLM d).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_multiscaleSol a p q A ε u₀ t)).congr_deriv (by simp)

/-- **Uniqueness for the multiscale linear ODE**: any pair of curves `x : ℝ → ℝ` and
`y : ℝ → EuclideanSpace ℝ (Fin d)` satisfying the slow-fast system on `ℝ` with initial values
`x 0 = x₀` and `y 0 = y₀` coincides with `multiscaleSol a p q A ε (mkMicroState x₀ y₀)`. -/
theorem eq_multiscaleSol_of_hasDerivAt {d : ℕ} {a ε x₀ : ℝ}
    {p q : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin d) (Fin d) ℝ}
    {y₀ : EuclideanSpace ℝ (Fin d)} {x : ℝ → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx₀ : x 0 = x₀) (hy₀ : y 0 = y₀)
    (hx : ∀ t, HasDerivAt x (a * x t + inner ℝ p (y t)) t)
    (hy : ∀ t, HasDerivAt y (ε⁻¹ • (x t • q - Matrix.toEuclideanCLM (𝕜 := ℝ) A (y t))) t) :
    (fun t ↦ mkMicroState (x t) (y t)) = multiscaleSol a p q A ε (mkMicroState x₀ y₀) := by
  let L := multiscaleCLM a p q A ε
  obtain ⟨u, _, huniq⟩ := L.existsUnique_hasDerivAt_add (f := fun _ ↦ 0) continuous_const
    (mkMicroState x₀ y₀) 0
  have hxy : (fun t ↦ mkMicroState (x t) (y t)) = u := by
    refine huniq (fun t ↦ mkMicroState (x t) (y t)) ⟨by simp [hx₀, hy₀], fun t ↦ ?_⟩
    let E := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
    let inlL : ℝ →L[ℝ] MicroState d := E.comp (ContinuousLinearMap.inl ℝ ℝ _)
    let inrL : EuclideanSpace ℝ (Fin d) →L[ℝ] MicroState d :=
      E.comp (ContinuousLinearMap.inr ℝ ℝ _)
    have hinl : ∀ r, inlL r = mkMicroState r 0 := fun r ↦ rfl
    have hinr : ∀ v, inrL v = mkMicroState 0 v := fun v ↦ rfl
    have hsum : (fun s ↦ mkMicroState (x s) (y s)) = fun s ↦ inlL (x s) + inrL (y s) := by
      funext s; rw [hinl, hinr, ← mkMicroState_add, add_zero, zero_add]
    rw [hsum]
    refine ((inlL.hasFDerivAt.comp_hasDerivAt t (hx t)).add
      (inrL.hasFDerivAt.comp_hasDerivAt t (hy t))).congr_deriv ?_
    change inlL (a * x t + inner ℝ p (y t)) +
        inrL (ε⁻¹ • (x t • q - Matrix.toEuclideanCLM (𝕜 := ℝ) A (y t))) =
      L (inlL (x t) + inrL (y t)) + 0
    rw [add_zero, hinl, hinr, hinl, hinr, ← mkMicroState_add, ← mkMicroState_add,
      add_zero, zero_add, add_zero, zero_add]
    exact (multiscaleCLM_mkMicroState a p q A ε (x t) (y t)).symm
  have hsol : multiscaleSol a p q A ε (mkMicroState x₀ y₀) = u := by
    refine huniq (multiscaleSol a p q A ε (mkMicroState x₀ y₀)) ⟨by simp, fun t ↦ ?_⟩
    simpa [L] using hasDerivAt_multiscaleSol a p q A ε (mkMicroState x₀ y₀) t
  exact hxy.trans hsol.symm

/-- Effective scalar decay/growth rate `Λ = a + ⟪p, A⁻¹ q⟫_ℝ` of the reduced slow model. -/
noncomputable def reducedLambda {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  a + inner ℝ p (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q)

/-- Definitional unfolding of `reducedLambda`. -/
theorem reducedLambda_def {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    reducedLambda a p q A = a + inner ℝ p (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q) := rfl

/-- Exact solution `t ↦ exp (Λ * t) * x₀` of the scalar reduced slow ODE `X' = Λ * X`. -/
noncomputable def reducedSol (Λ x₀ t : ℝ) : ℝ := Real.exp (Λ * t) * x₀

/-- Definitional unfolding of `reducedSol`. -/
theorem reducedSol_def (Λ x₀ t : ℝ) : reducedSol Λ x₀ t = Real.exp (Λ * t) * x₀ := rfl

/-- At `t = 0`, `reducedSol Λ x₀ 0 = x₀`. -/
@[simp, grind =] theorem reducedSol_zero (Λ x₀ : ℝ) : reducedSol Λ x₀ 0 = x₀ := by simp [reducedSol]

/-- Semigroup flow property of `reducedSol`. -/
theorem reducedSol_add (Λ x₀ t s : ℝ) :
    reducedSol Λ x₀ (t + s) = reducedSol Λ (reducedSol Λ x₀ t) s := by
  simp only [reducedSol]; rw [mul_add, Real.exp_add]; ring

/-- Linearity of `reducedSol` in `x₀` (addition). -/
theorem reducedSol_add_init (Λ x₁ x₂ t : ℝ) :
    reducedSol Λ (x₁ + x₂) t = reducedSol Λ x₁ t + reducedSol Λ x₂ t := by
  simp [reducedSol, mul_add]

/-- Linearity of `reducedSol` in `x₀` (subtraction). -/
theorem reducedSol_sub_init (Λ x₁ x₂ t : ℝ) :
    reducedSol Λ (x₁ - x₂) t = reducedSol Λ x₁ t - reducedSol Λ x₂ t := by
  simp [reducedSol, mul_sub]

/-- `reducedSol` from `x₀ = 0` is identically zero. -/
@[simp, grind =] theorem reducedSol_zero_init (Λ t : ℝ) : reducedSol Λ 0 t = 0 := by
  simp [reducedSol]

/-- Time derivative of `reducedSol Λ x₀`. -/
theorem hasDerivAt_reducedSol (Λ x₀ t : ℝ) :
    HasDerivAt (reducedSol Λ x₀) (Λ * reducedSol Λ x₀ t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Λ * s) Λ t := by simpa using (hasDerivAt_id t).const_mul Λ
  exact (hlin.exp.mul_const x₀).congr_deriv (by simp [reducedSol]; ring)

/-- **Uniqueness for the scalar reduced ODE**: any differentiable curve `X : ℝ → ℝ` with
`X 0 = x₀` and `X'(t) = Λ * X(t)` for all `t` equals `reducedSol Λ x₀`. -/
theorem eq_reducedSol_of_hasDerivAt {Λ x₀ : ℝ} {X : ℝ → ℝ}
    (hX₀ : X 0 = x₀) (hX : ∀ t, HasDerivAt X (Λ * X t) t) : X = reducedSol Λ x₀ := by
  funext t
  let g : ℝ → ℝ := fun s ↦ Real.exp (-Λ * s) * X s
  have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ -Λ * r) (-Λ) s := by
      simpa using (hasDerivAt_id s).const_mul (-Λ)
    exact (hl.exp.mul (hX s)).congr_deriv (by ring)
  have ht : Real.exp (-Λ * t) * X t = x₀ := by
    simpa [g, hX₀] using is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  calc
    X t = Real.exp (Λ * t) * (Real.exp (-Λ * t) * X t) := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ = reducedSol Λ x₀ t := by rw [ht, reducedSol]

/-- Logarithmic boundary-layer time `t^{\mathrm{BL}}_ε = (2 * ε / μMin) * Real.log (1 / ε)`. -/
noncomputable def boundaryLayerTime (μMin ε : ℝ) : ℝ := (2 * ε / μMin) * Real.log (1 / ε)

/-- Definitional unfolding of `boundaryLayerTime`. -/
theorem boundaryLayerTime_def (μMin ε : ℝ) :
    boundaryLayerTime μMin ε = (2 * ε / μMin) * Real.log (1 / ε) := rfl

/-- Positivity of `boundaryLayerTime μMin ε` for `0 < μMin` and `ε ∈ (0, 1)`. -/
theorem boundaryLayerTime_pos {μMin ε : ℝ} (hμ : 0 < μMin) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    0 < boundaryLayerTime μMin ε :=
  mul_pos (div_pos (by linarith) hμ) (Real.log_pos ((one_lt_div hε₀).mpr hε₁))

/-- At times `t ≥ boundaryLayerTime μMin ε` (`0 < μMin`, `0 < ε`), the fast exponential factor
`Real.exp (-(μMin / 2) * (t / ε))` is bounded by `ε`. -/
theorem exp_neg_half_div_le_of_boundaryLayerTime_le {μMin ε t : ℝ}
    (hμ : 0 < μMin) (hε : 0 < ε) (ht : boundaryLayerTime μMin ε ≤ t) :
    Real.exp (-(μMin / 2) * (t / ε)) ≤ ε := by
  have hlog : Real.log (1 / ε) ≤ (μMin / 2) * (t / ε) := by
    have h2 := mul_le_mul_of_nonneg_left ht (div_pos hμ (by linarith) : 0 < μMin / (2 * ε)).le
    have hlhs : (μMin / (2 * ε)) * boundaryLayerTime μMin ε = Real.log (1 / ε) := by
      rw [boundaryLayerTime]; field_simp [hμ.ne', hε.ne']
    have hrhs : (μMin / (2 * ε)) * t = (μMin / 2) * (t / ε) := by ring
    rwa [hlhs, hrhs] at h2
  have hexp_le : -(μMin / 2) * (t / ε) ≤ Real.log ε := by
    have hinv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    linarith
  exact (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log hε)

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.log_rpow hsqrt_pos, Real.rpow_two, Real.sq_sqrt hx.le]
  linarith [Real.log_le_sub_one_of_pos hsqrt_pos]

/-- For any `0 < μMin` and `0 < T`, there exists a threshold `ε₁ ∈ (0, 1)` such that
`0 < boundaryLayerTime μMin ε < T` for every `ε ∈ (0, ε₁)`. -/
theorem exists_boundaryLayerTime_lt {μMin T : ℝ} (hμ : 0 < μMin) (hT : 0 < T) :
    ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 ε₁,
      0 < boundaryLayerTime μMin ε ∧ boundaryLayerTime μMin ε < T := by
  let δ : ℝ := μMin * T / 5
  have hδ : 0 < δ := by positivity
  let ε₁ : ℝ := min (1 / 2) (δ ^ 2)
  refine ⟨ε₁, ⟨lt_min (by norm_num) (sq_pos_of_pos hδ),
    (min_le_left _ _).trans_lt (by norm_num)⟩, fun ε hε ↦ ?_⟩
  have hε₀ : 0 < ε := hε.1
  have hε_lt_one : ε < 1 := hε.2.trans ((min_le_left _ _).trans_lt (by norm_num))
  refine ⟨boundaryLayerTime_pos hμ hε₀ hε_lt_one, ?_⟩
  have hsqrt_lt : Real.sqrt ε < δ := by
    rw [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_lt_sqrt hε₀.le (hε.2.trans_le (min_le_right _ _))
  have hlog_bound : Real.log (1 / ε) ≤ 2 / Real.sqrt ε := by
    have h1 := log_le_two_mul_sqrt (one_div_pos.mpr hε₀)
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_div_assoc', mul_one] at h1
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε₀
  have hdiv_sqrt : ε / Real.sqrt ε = Real.sqrt ε :=
    (div_eq_iff hsqrt_pos.ne').mpr (Real.mul_self_sqrt hε₀.le).symm
  have hprod : ε * Real.log (1 / ε) ≤ 2 * Real.sqrt ε := by
    calc
      ε * Real.log (1 / ε) ≤ ε * (2 / Real.sqrt ε) :=
        mul_le_mul_of_nonneg_left hlog_bound hε₀.le
      _ = 2 * (ε / Real.sqrt ε) := by ring
      _ = 2 * Real.sqrt ε := by rw [hdiv_sqrt]
  calc
    boundaryLayerTime μMin ε = (2 / μMin) * (ε * Real.log (1 / ε)) := by
      rw [boundaryLayerTime]; ring
    _ ≤ (2 / μMin) * (2 * Real.sqrt ε) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ < (2 / μMin) * (2 * δ) := mul_lt_mul_of_pos_left (by linarith) (div_pos zero_lt_two hμ)
    _ = (4 / 5) * T := by dsimp [δ]; field_simp [hμ.ne']; ring
    _ < T := by linarith

/-! ### Unified Parameterized-`A(ε)` Singular Perturbation Engine -/

private lemma integral_exp_neg_mul_le {β t : ℝ} (hβ : 0 < β) :
    (∫ s in (0 : ℝ)..t, Real.exp (-β * s)) ≤ 1 / β := by
  let G : ℝ → ℝ := fun s ↦ -(1 / β) * Real.exp (-β * s)
  have hGd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt G (Real.exp (-β * s)) s := fun s _ ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ -β * r) (-β) s := by
      simpa using (hasDerivAt_id s).const_mul (-β)
    exact (hl.exp.const_mul (-(1 / β))).congr_deriv (by field_simp [hβ.ne'])
  have hGc : Continuous (fun s : ℝ ↦ Real.exp (-β * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd (hGc.intervalIntegrable 0 t)]
  dsimp [G]; rw [mul_zero, Real.exp_zero, mul_one]
  have hpos : 0 ≤ (1 / β) * Real.exp (-β * t) := by positivity
  linarith

private lemma scalar_variation_of_constants {Λ t : ℝ} {x g : ℝ → ℝ}
    (hg_cont : Continuous g) (hx : ∀ s, HasDerivAt x (Λ * x s + g s) s) :
    x t = Real.exp (Λ * t) * x 0 + ∫ s in (0 : ℝ)..t, Real.exp (Λ * (t - s)) * g s := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (Λ * (t - s)) * x s
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt F (Real.exp (Λ * (t - s)) * g s) s :=
    fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ Λ * (t - r)) (-Λ) s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul Λ
      exact (hlin.exp.mul (hx s)).congr_deriv (by ring)
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (Λ * (t - s)) * g s) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul hg_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
  dsimp [F] at hftc
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero] at hftc
  linarith

private lemma exp_toEuclideanCLM_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℝ) M) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp M) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := .restrictScalars ℚ ℝ _
  exact (NormedSpace.map_exp (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
    Matrix.continuous_toEuclideanCLM M).symm

/-- Pure real-algebra closing step for the coupled slow-fast integral inequalities: once the
pointwise bounds on `|x(t) - X(t)|` and `‖z(t)‖` are established, absorbing `ε * K_couple ≤ 1/2`
yields all four singular perturbation bounds. -/
private lemma coupled_scalar_estimates
    {T C_A μMin P_norm Q_max E_max K_g K_couple C_base C₁ C₂ C₃ C₄ C ε
      x₀_abs y₀_norm z₀_norm M_x M_z : ℝ}
    (hT : 0 < T) (hCA : 0 < C_A) (hμ : 0 < μMin)
    (hP_nn : 0 ≤ P_norm) (hQ_nn : 0 ≤ Q_max) (hE_pos : 0 < E_max) (hKg_pos : 0 < K_g)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hx₀_nn : 0 ≤ x₀_abs) (hy₀_nn : 0 ≤ y₀_norm) (hz₀_nn : 0 ≤ z₀_norm)
    (hMx_nn : 0 ≤ M_x) (hMz_nn : 0 ≤ M_z)
    (hz0_le_Mz : z₀_norm ≤ M_z)
    (hz0_tri : z₀_norm ≤ y₀_norm + Q_max * x₀_abs)
    (hKc_def : K_couple =
      (2 * C_A / μMin) * K_g + E_max * P_norm * (2 * C_A / μMin) * (1 + K_g * T) + 1)
    (hCb_def : C_base = 2 * (E_max + C_A) * (1 + Q_max))
    (hC1_def : C₁ = E_max * P_norm * (2 * C_A / μMin) * (1 + K_g * T * C_base))
    (hC2_def : C₂ = E_max + E_max * P_norm * (2 * C_A / μMin) * (1 + Q_max + K_g * T * C_base))
    (hC3_def : C₃ = C_A * (1 + Q_max) + (2 * C_A / μMin) * K_g * C_base)
    (hC4_def : C₄ = Q_max * C₂ + C₃)
    (hC1_le : C₁ ≤ C) (hC2_le : C₂ ≤ C) (hC3_le : C₃ ≤ C) (hC4_le : C₄ ≤ C)
    (hε_small : ε * K_couple ≤ 1 / 2)
    (hMz_raw : M_z ≤ C_A * z₀_norm + (2 * C_A / μMin) * K_g * ε * (M_x + M_z))
    (hMx_raw : M_x ≤ E_max * x₀_abs +
      E_max * P_norm * (2 * C_A / μMin) * ε * (z₀_norm + K_g * T * (M_x + M_z))) :
    (E_max * P_norm * (2 * C_A / μMin) * ε * (z₀_norm + K_g * T * (M_x + M_z)) ≤
      C * ε * (x₀_abs + z₀_norm)) ∧
    (E_max * x₀_abs +
      E_max * P_norm * (2 * C_A / μMin) * ε * (z₀_norm + K_g * T * (M_x + M_z)) ≤
      C₂ * (x₀_abs + ε * y₀_norm)) ∧
    (C₂ * (x₀_abs + ε * y₀_norm) ≤ C * (x₀_abs + ε * y₀_norm)) ∧
    ((C₂ * (x₀_abs + ε * y₀_norm)) * Q_max +
      (C_A * ε * z₀_norm + (2 * C_A / μMin) * K_g * ε * (M_x + M_z)) ≤
      C * (x₀_abs + ε * y₀_norm)) ∧
    (C_A * ε * z₀_norm + (2 * C_A / μMin) * K_g * ε * (M_x + M_z) ≤
      C * ε * (x₀_abs + y₀_norm)) := by
  have h2CA_pos : 0 < 2 * C_A / μMin := div_pos (by linarith) hμ
  have hMsum_nn : 0 ≤ M_x + M_z := add_nonneg hMx_nn hMz_nn
  have hCb_pos : 0 < C_base := by rw [hCb_def]; exact mul_pos (by linarith) (by linarith)
  have hC3_pos : 0 < C₃ := by
    rw [hC3_def]
    exact add_pos (mul_pos hCA (by linarith)) (mul_pos (mul_pos h2CA_pos hKg_pos) hCb_pos)
  have hMx_step : M_x ≤ E_max * x₀_abs +
      E_max * P_norm * (2 * C_A / μMin) * ε * ((M_x + M_z) + K_g * T * (M_x + M_z)) := by
    have hz0_sum : z₀_norm ≤ M_x + M_z := by linarith
    refine hMx_raw.trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_left (add_le_add_left hz0_sum _)
      (mul_nonneg (mul_nonneg (mul_nonneg hE_pos.le hP_nn) h2CA_pos.le) hε_pos.le)
  have hsum_half : M_x + M_z ≤ 2 * (E_max + C_A) * (x₀_abs + z₀_norm) := by
    have hlead : E_max * x₀_abs + C_A * z₀_norm ≤ (E_max + C_A) * (x₀_abs + z₀_norm) := by
      have h1 : E_max * x₀_abs ≤ E_max * (x₀_abs + z₀_norm) :=
        mul_le_mul_of_nonneg_left (by linarith) hE_pos.le
      have h2 : C_A * z₀_norm ≤ C_A * (x₀_abs + z₀_norm) :=
        mul_le_mul_of_nonneg_left (by linarith) hCA.le
      linarith
    have htail :
        E_max * P_norm * (2 * C_A / μMin) * ε * ((M_x + M_z) + K_g * T * (M_x + M_z)) +
          (2 * C_A / μMin) * K_g * ε * (M_x + M_z) ≤
        (ε * K_couple) * (M_x + M_z) := by
      have heq :
          E_max * P_norm * (2 * C_A / μMin) * ε * ((M_x + M_z) + K_g * T * (M_x + M_z)) +
            (2 * C_A / μMin) * K_g * ε * (M_x + M_z) =
          ε * ((2 * C_A / μMin) * K_g +
            E_max * P_norm * (2 * C_A / μMin) * (1 + K_g * T)) * (M_x + M_z) := by ring
      rw [heq, hKc_def]
      have hextra : 0 ≤ ε * 1 * (M_x + M_z) :=
        mul_nonneg (mul_nonneg hε_pos.le zero_le_one) hMsum_nn
      linarith
    have h1 : (ε * K_couple) * (M_x + M_z) ≤ (1 / 2) * (M_x + M_z) :=
      mul_le_mul_of_nonneg_right hε_small hMsum_nn
    linarith [hMx_step, hMz_raw, hlead, htail]
  have hsum_xy0 : M_x + M_z ≤ C_base * (x₀_abs + y₀_norm) := by
    have h1 : x₀_abs + z₀_norm ≤ (1 + Q_max) * (x₀_abs + y₀_norm) := by
      have hQ0 : 0 ≤ Q_max * y₀_norm := mul_nonneg hQ_nn hy₀_nn
      linarith
    exact (hsum_half.trans (mul_le_mul_of_nonneg_left h1 (by linarith))).trans_eq
      (by rw [hCb_def]; ring)
  have hsum_z0 : M_x + M_z ≤ C_base * (x₀_abs + z₀_norm) := by
    have h1 : 2 * (E_max + C_A) ≤ C_base := by
      rw [hCb_def]
      have hpos : 0 ≤ 2 * (E_max + C_A) * Q_max := mul_nonneg (by linarith) hQ_nn
      linarith
    exact hsum_half.trans (mul_le_mul_of_nonneg_right h1 (add_nonneg hx₀_nn hz₀_nn))
  have heps_x0 : ε * x₀_abs ≤ x₀_abs := by
    simpa using mul_le_mul_of_nonneg_right hε_le_one hx₀_nn
  have heps_z0 : ε * z₀_norm ≤ (1 + Q_max) * (x₀_abs + ε * y₀_norm) := by
    have h2 : Q_max * (ε * x₀_abs) ≤ Q_max * x₀_abs := mul_le_mul_of_nonneg_left heps_x0 hQ_nn
    have h3 : ε * z₀_norm ≤ ε * y₀_norm + Q_max * (ε * x₀_abs) := by
      simpa [mul_add, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left hz0_tri hε_pos.le
    have h4 : 0 ≤ Q_max * (ε * y₀_norm) := mul_nonneg hQ_nn (mul_nonneg hε_pos.le hy₀_nn)
    linarith
  have heps_sum : ε * (M_x + M_z) ≤ C_base * (x₀_abs + ε * y₀_norm) :=
    (mul_le_mul_of_nonneg_left hsum_xy0 hε_pos.le).trans
      ((by ring : ε * (C_base * (x₀_abs + y₀_norm)) =
          C_base * (ε * x₀_abs + ε * y₀_norm)).le.trans
        (mul_le_mul_of_nonneg_left (add_le_add_left heps_x0 _) hCb_pos.le))
  have hw_nn : 0 ≤ x₀_abs + ε * y₀_norm := add_nonneg hx₀_nn (mul_nonneg hε_pos.le hy₀_nn)
  have hw1_nn : 0 ≤ x₀_abs + y₀_norm := add_nonneg hx₀_nn hy₀_nn
  have hb_C2 : E_max * x₀_abs +
      E_max * P_norm * (2 * C_A / μMin) * ε * (z₀_norm + K_g * T * (M_x + M_z)) ≤
      C₂ * (x₀_abs + ε * y₀_norm) := by
    have hrew : E_max * P_norm * (2 * C_A / μMin) * ε * (z₀_norm + K_g * T * (M_x + M_z)) =
        E_max * P_norm * (2 * C_A / μMin) * (ε * z₀_norm + K_g * T * (ε * (M_x + M_z))) := by
      ring
    have hx_le : x₀_abs ≤ x₀_abs + ε * y₀_norm :=
      le_add_of_nonneg_right (mul_nonneg hε_pos.le hy₀_nn)
    rw [hrew]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left hx_le hE_pos.le)
      (mul_le_mul_of_nonneg_left
        (add_le_add heps_z0 (mul_le_mul_of_nonneg_left heps_sum (mul_nonneg hKg_pos.le hT.le)))
        (mul_nonneg (mul_nonneg hE_pos.le hP_nn) h2CA_pos.le))).trans_eq ?_
    rw [hC2_def]; ring
  have hb_C3 : C_A * ε * z₀_norm + (2 * C_A / μMin) * K_g * ε * (M_x + M_z) ≤
      C₃ * ε * (x₀_abs + y₀_norm) := by
    have hz0_le : z₀_norm ≤ (1 + Q_max) * (x₀_abs + y₀_norm) := by
      have hQ0 : 0 ≤ Q_max * y₀_norm := mul_nonneg hQ_nn hy₀_nn
      linarith
    refine (add_le_add
      (mul_le_mul_of_nonneg_left hz0_le (mul_nonneg hCA.le hε_pos.le))
      (mul_le_mul_of_nonneg_left hsum_xy0
        (mul_nonneg (mul_nonneg h2CA_pos.le hKg_pos.le) hε_pos.le))).trans_eq ?_
    rw [hC3_def]; ring
  refine ⟨?_, hb_C2, mul_le_mul_of_nonneg_right hC2_le hw_nn, ?_,
    hb_C3.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3_le hε_pos.le) hw1_nn)⟩
  · have hinner : z₀_norm + K_g * T * (M_x + M_z) ≤
        (1 + K_g * T * C_base) * (x₀_abs + z₀_norm) := by
      have h1 : K_g * T * (M_x + M_z) ≤ K_g * T * (C_base * (x₀_abs + z₀_norm)) :=
        mul_le_mul_of_nonneg_left hsum_z0 (mul_nonneg hKg_pos.le hT.le)
      linarith
    calc
      E_max * P_norm * (2 * C_A / μMin) * ε * (z₀_norm + K_g * T * (M_x + M_z))
        ≤ E_max * P_norm * (2 * C_A / μMin) * ε *
            ((1 + K_g * T * C_base) * (x₀_abs + z₀_norm)) :=
          mul_le_mul_of_nonneg_left hinner
            (mul_nonneg (mul_nonneg (mul_nonneg hE_pos.le hP_nn) h2CA_pos.le) hε_pos.le)
      _ = C₁ * ε * (x₀_abs + z₀_norm) := by rw [hC1_def]; ring
      _ ≤ C * ε * (x₀_abs + z₀_norm) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC1_le hε_pos.le) (add_nonneg hx₀_nn hz₀_nn)
  · have hb_C3_xy : C_A * ε * z₀_norm + (2 * C_A / μMin) * K_g * ε * (M_x + M_z) ≤
        C₃ * (x₀_abs + ε * y₀_norm) :=
      hb_C3.trans ((by ring : C₃ * ε * (x₀_abs + y₀_norm) =
          C₃ * (ε * x₀_abs + ε * y₀_norm)).le.trans
        (mul_le_mul_of_nonneg_left (add_le_add_left heps_x0 _) hC3_pos.le))
    calc
      (C₂ * (x₀_abs + ε * y₀_norm)) * Q_max +
          (C_A * ε * z₀_norm + (2 * C_A / μMin) * K_g * ε * (M_x + M_z))
        ≤ (C₂ * (x₀_abs + ε * y₀_norm)) * Q_max + C₃ * (x₀_abs + ε * y₀_norm) :=
          add_le_add_right hb_C3_xy _
      _ = C₄ * (x₀_abs + ε * y₀_norm) := by rw [hC4_def]; ring
      _ ≤ C * (x₀_abs + ε * y₀_norm) := mul_le_mul_of_nonneg_right hC4_le hw_nn

/-- **Unified Parameterized-`A(ε)` Singular Perturbation Bounds.**
Suppose a family `A : ℝ → Matrix (Fin d) (Fin d) ℝ` of fast-subspace matrices satisfies, uniformly
for all `ε ∈ (0, 1)`, invertibility `IsUnit (A ε)`, exponential decay
`‖Matrix.toEuclideanCLM (exp ((-s) • A ε))‖ ≤ C_A * exp (-(μMin / 2) * s)` for `s ≥ 0`, and
inverse bound `‖Matrix.toEuclideanCLM (A ε)⁻¹‖ ≤ C_A / μMin` (`0 < μMin`, `0 < T`, `0 < C_A`).
Then there exist `ε₀ ∈ (0, 1)` and `C > 0` independent of `ε` and `u₀` such that for every
`ε ∈ (0, ε₀)` and every initial micro state `u₀ = (x₀, y₀)`:
1. `boundaryLayerTime μMin ε < T`,
2. `|x(t) - X(t)| ≤ C * ε * (|x₀| + ‖y₀ - x₀ • (A ε)⁻¹ q‖)` on `[0, T]`,
3. `|x(t)| ≤ C * (|x₀| + ε * ‖y₀‖)` on `[0, T]`,
4. `‖y(t)‖ ≤ C * (|x₀| + ε * ‖y₀‖)` on `[boundaryLayerTime μMin ε, T]`,
5. `‖y(t) - x(t) • (A ε)⁻¹ q‖ ≤ C * ε * (|x₀| + ‖y₀‖)` on `[boundaryLayerTime μMin ε, T]`. -/
theorem exists_uniform_multiscale_bounds {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ) {μMin T C_A : ℝ}
    (hμ : 0 < μMin) (hT : 0 < T) (hCA : 0 < C_A)
    (hUnit : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsUnit (A ε))
    (hExp : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-s) • A ε))‖ ≤
        C_A * Real.exp (-(μMin / 2) * s))
    (hInv : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A ε)⁻¹‖ ≤ C_A / μMin) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        boundaryLayerTime μMin ε < T ∧
        ∀ u₀ : MicroState d,
          let x₀ := restrictClassical u₀
          let y₀ := fastProjClassical u₀
          let u := multiscaleSol a p q (A ε) ε u₀
          let X := reducedSol (reducedLambda a p q (A ε)) x₀
          let qss := Matrix.toEuclideanCLM (𝕜 := ℝ) (A ε)⁻¹ q
          (∀ t ∈ Set.Icc 0 T, |restrictClassical (u t) - X t| ≤
            C * ε * (|x₀| + ‖y₀ - x₀ • qss‖)) ∧
          (∀ t ∈ Set.Icc 0 T, |restrictClassical (u t)| ≤ C * (|x₀| + ε * ‖y₀‖)) ∧
          (∀ t ∈ Set.Icc (boundaryLayerTime μMin ε) T,
            ‖fastProjClassical (u t)‖ ≤ C * (|x₀| + ε * ‖y₀‖)) ∧
          (∀ t ∈ Set.Icc (boundaryLayerTime μMin ε) T,
            ‖fastProjClassical (u t) - restrictClassical (u t) • qss‖ ≤
              C * ε * (|x₀| + ‖y₀‖)) := by
  obtain ⟨ε₁, hε₁_mem, hε₁_bl⟩ := exists_boundaryLayerTime_lt hμ hT
  have h2CA_pos : 0 < 2 * C_A / μMin := div_pos (by linarith) hμ
  obtain ⟨Q_max, hQ_def⟩ : ∃ x : ℝ, x = (C_A / μMin) * ‖q‖ := ⟨_, rfl⟩
  have hQ_nonneg : 0 ≤ Q_max := by
    rw [hQ_def]; exact mul_nonneg (div_nonneg hCA.le hμ.le) (norm_nonneg q)
  obtain ⟨L_max, hL_def⟩ : ∃ x : ℝ, x = |a| + ‖p‖ * Q_max := ⟨_, rfl⟩
  have hL_nn : 0 ≤ L_max := by
    rw [hL_def]; exact add_nonneg (abs_nonneg a) (mul_nonneg (norm_nonneg p) hQ_nonneg)
  obtain ⟨E_max, hE_def⟩ : ∃ x : ℝ, x = Real.exp (L_max * T) := ⟨_, rfl⟩
  have hE_pos : 0 < E_max := hE_def ▸ Real.exp_pos _
  obtain ⟨K_g, hKg_def⟩ : ∃ x : ℝ, x = (L_max + ‖p‖ + 1) * (Q_max + 1) := ⟨_, rfl⟩
  have hKg_pos : 0 < K_g := by
    rw [hKg_def]; exact mul_pos (by linarith [norm_nonneg p]) (by linarith)
  obtain ⟨K_couple, hKc_def⟩ : ∃ x : ℝ,
      x = (2 * C_A / μMin) * K_g + E_max * ‖p‖ * (2 * C_A / μMin) * (1 + K_g * T) + 1 := ⟨_, rfl⟩
  have hKc_pos : 0 < K_couple := by
    rw [hKc_def]
    have h1 : 0 ≤ (2 * C_A / μMin) * K_g := mul_nonneg h2CA_pos.le hKg_pos.le
    have h2 : 0 ≤ E_max * ‖p‖ * (2 * C_A / μMin) * (1 + K_g * T) :=
      mul_nonneg (mul_nonneg (mul_nonneg hE_pos.le (norm_nonneg p)) h2CA_pos.le)
        (by linarith [mul_nonneg hKg_pos.le hT.le])
    linarith
  let ε₀ : ℝ := min ε₁ (1 / (2 * K_couple))
  have hε₀_mem : ε₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₁_mem.1 (div_pos one_pos (by linarith)), (min_le_left _ _).trans_lt hε₁_mem.2⟩
  obtain ⟨C_base, hCb_def⟩ : ∃ x : ℝ, x = 2 * (E_max + C_A) * (1 + Q_max) := ⟨_, rfl⟩
  have hCb_pos : 0 < C_base := by rw [hCb_def]; exact mul_pos (by linarith) (by linarith)
  obtain ⟨C₁, hC1_def⟩ : ∃ x : ℝ,
      x = E_max * ‖p‖ * (2 * C_A / μMin) * (1 + K_g * T * C_base) := ⟨_, rfl⟩
  obtain ⟨C₂, hC2_def⟩ : ∃ x : ℝ,
      x = E_max + E_max * ‖p‖ * (2 * C_A / μMin) * (1 + Q_max + K_g * T * C_base) := ⟨_, rfl⟩
  have hC2_pos : 0 < C₂ := by
    rw [hC2_def]
    have h2 : 0 ≤ E_max * ‖p‖ * (2 * C_A / μMin) * (1 + Q_max + K_g * T * C_base) :=
      mul_nonneg (mul_nonneg (mul_nonneg hE_pos.le (norm_nonneg p)) h2CA_pos.le)
        (by linarith [mul_nonneg (mul_nonneg hKg_pos.le hT.le) hCb_pos.le])
    linarith
  obtain ⟨C₃, hC3_def⟩ : ∃ x : ℝ,
      x = C_A * (1 + Q_max) + (2 * C_A / μMin) * K_g * C_base := ⟨_, rfl⟩
  obtain ⟨C₄, hC4_def⟩ : ∃ x : ℝ, x = Q_max * C₂ + C₃ := ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = max (max C₁ C₂) (max C₃ C₄) + 1 := ⟨_, rfl⟩
  have hC1_le : C₁ ≤ C := by
    rw [hC_def]; linarith [le_max_left C₁ C₂, le_max_left (max C₁ C₂) (max C₃ C₄)]
  have hC2_le : C₂ ≤ C := by
    rw [hC_def]; linarith [le_max_right C₁ C₂, le_max_left (max C₁ C₂) (max C₃ C₄)]
  have hC3_le : C₃ ≤ C := by
    rw [hC_def]; linarith [le_max_left C₃ C₄, le_max_right (max C₁ C₂) (max C₃ C₄)]
  have hC4_le : C₄ ≤ C := by
    rw [hC_def]; linarith [le_max_right C₃ C₄, le_max_right (max C₁ C₂) (max C₃ C₄)]
  refine ⟨ε₀, hε₀_mem, C, lt_of_lt_of_le hC2_pos hC2_le, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_ε₁ : ε < ε₁ := hε.2.trans_le (min_le_left _ _)
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, hε_lt_ε₁.trans hε₁_mem.2⟩
  have hε_small : ε * K_couple ≤ 1 / 2 := by
    have hlt : ε < 1 / (2 * K_couple) := hε.2.trans_le (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_right hlt.le hKc_pos.le
    have hrhs : (1 / (2 * K_couple)) * K_couple = 1 / 2 := by field_simp [hKc_pos.ne']
    rwa [hrhs] at hmul
  obtain ⟨hBL_pos, hBL_lt⟩ := hε₁_bl ε ⟨hε_pos, hε_lt_ε₁⟩
  refine ⟨hBL_lt, fun u₀ ↦ ?_⟩
  intro x₀ y₀ u X qss
  have hA_det : (A ε).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (A ε)).mp (hUnit ε hε_mem))
  have hAqss : Matrix.toEuclideanCLM (𝕜 := ℝ) (A ε) qss = q :=
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hA_det q
  have hqss_norm : ‖qss‖ ≤ Q_max := by
    rw [hQ_def]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hInv ε hε_mem) (norm_nonneg _))
  let Λ : ℝ := reducedLambda a p q (A ε)
  have hΛ_bound : |Λ| ≤ L_max := by
    rw [hL_def]
    exact (abs_add_le a (inner ℝ p qss)).trans
      (add_le_add_right ((abs_real_inner_le_norm p qss).trans
        (mul_le_mul_of_nonneg_left hqss_norm (norm_nonneg p))) _)
  have hexp_Λ_le : ∀ r : ℝ, 0 ≤ r → r ≤ T → Real.exp (Λ * r) ≤ E_max := fun r hr₀ hrT ↦ by
    rw [hE_def]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self Λ) hr₀).trans
      (mul_le_mul hΛ_bound hrT hr₀ hL_nn))
  let x : ℝ → ℝ := fun t ↦ restrictClassical (u t)
  let y : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ fastProjClassical (u t)
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ y t - x t • qss
  let g_x : ℝ → ℝ := fun t ↦ inner ℝ p (z t)
  let g_z : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ -(Λ * x t + inner ℝ p (z t)) • qss
  have hx_zero : x 0 = x₀ := by simp [x, u, x₀]
  have hy_zero : y 0 = y₀ := by simp [y, u, y₀]
  have hz_zero : z 0 = y₀ - x₀ • qss := by simp [z, hx_zero, hy_zero]
  have hx_deriv : ∀ t, HasDerivAt x (Λ * x t + g_x t) t := fun t ↦ by
    refine (hasDerivAt_restrictClassical_multiscaleSol a p q (A ε) ε u₀ t).congr_deriv ?_
    change a * x t + inner ℝ p (y t) =
      (a + inner ℝ p qss) * x t + inner ℝ p (y t - x t • qss)
    rw [inner_sub_right, inner_smul_right]; ring
  let B_ε : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    -(ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (A ε))
  have hz_deriv : ∀ t, HasDerivAt z (B_ε (z t) + g_z t) t := fun t ↦ by
    refine ((hasDerivAt_fastProjClassical_multiscaleSol a p q (A ε) ε u₀ t).sub
      ((hx_deriv t).smul_const qss)).congr_deriv ?_
    have hB : B_ε (z t) = ε⁻¹ • (x t • q - Matrix.toEuclideanCLM (𝕜 := ℝ) (A ε) (y t)) := by
      change (-(ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (A ε))) (y t - x t • qss) = _
      rw [neg_apply, smul_apply, map_sub, map_smul, hAqss, ← smul_neg, neg_sub]
    rw [hB]
    change ε⁻¹ • (x t • q - Matrix.toEuclideanCLM (𝕜 := ℝ) (A ε) (y t)) -
        (Λ * x t + g_x t) • qss =
      ε⁻¹ • (x t • q - Matrix.toEuclideanCLM (𝕜 := ℝ) (A ε) (y t)) +
        (-(Λ * x t + g_x t) • qss)
    rw [neg_smul]; abel
  have hx_cont : Continuous x :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hz_cont : Continuous z :=
    continuous_iff_continuousAt.mpr fun t ↦ (hz_deriv t).continuousAt
  have hgx_cont : Continuous g_x := (innerSL ℝ p).continuous.comp hz_cont
  have hgz_cont : Continuous g_z :=
    (((continuous_const.mul hx_cont).add hgx_cont).neg).smul continuous_const
  have hz_cara : ODE.IsLinearCaratheodorySolFrom B_ε g_z 0 z :=
    ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t _ ↦ hz_deriv t)
      (fun T₁ _ ↦ hgz_cont.intervalIntegrable 0 T₁)
  obtain ⟨β_ε, hβ_def⟩ : ∃ b : ℝ, b = μMin / (2 * ε) := ⟨_, rfl⟩
  have hβ_pos : 0 < β_ε := by rw [hβ_def]; exact div_pos hμ (by linarith)
  have hexp_B_norm : ∀ r : ℝ, 0 ≤ r →
      ‖NormedSpace.exp (r • B_ε)‖ ≤ C_A * Real.exp (-β_ε * r) := fun r hr ↦ by
    have hrB : r • B_ε = Matrix.toEuclideanCLM (𝕜 := ℝ) ((-(r / ε)) • A ε) := by
      change r • (-(ε⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (A ε))) = _
      rw [smul_neg, smul_smul, ← map_smul, ← map_neg]
      congr 1; rw [← neg_smul, div_eq_mul_inv]
    have harg : -β_ε * r = -(μMin / 2) * (r / ε) := by rw [hβ_def]; ring
    rw [hrB, exp_toEuclideanCLM_eq, harg]
    exact hExp ε hε_mem (r / ε) (div_nonneg hr hε_pos.le)
  have hxX_eq : ∀ t : ℝ,
      x t - X t = ∫ s in (0 : ℝ)..t, Real.exp (Λ * (t - s)) * inner ℝ p (z s) := fun t ↦ by
    have h1 : x t = Real.exp (Λ * t) * x₀ +
        ∫ s in (0 : ℝ)..t, Real.exp (Λ * (t - s)) * inner ℝ p (z s) := by
      simpa [hx_zero, g_x] using scalar_variation_of_constants hgx_cont hx_deriv (t := t)
    have hX_val : X t = Real.exp (Λ * t) * x₀ := rfl
    linarith
  have hIcc_ne : (Set.Icc (0 : ℝ) T).Nonempty := Set.nonempty_Icc.mpr hT.le
  obtain ⟨t_x, htx_mem, htx_max⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne hx_cont.norm.continuousOn
  obtain ⟨t_z, htz_mem, htz_max⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne hz_cont.norm.continuousOn
  obtain ⟨M_x, hMx_def⟩ : ∃ m : ℝ, m = |x t_x| := ⟨_, rfl⟩
  obtain ⟨M_z, hMz_def⟩ : ∃ m : ℝ, m = ‖z t_z‖ := ⟨_, rfl⟩
  have hMx_nn : 0 ≤ M_x := hMx_def ▸ abs_nonneg _
  have hMz_nn : 0 ≤ M_z := hMz_def ▸ norm_nonneg _
  have hMsum_nn : 0 ≤ M_x + M_z := add_nonneg hMx_nn hMz_nn
  have hx_le_Mx : ∀ s ∈ Set.Icc (0 : ℝ) T, |x s| ≤ M_x := fun s hs ↦ by
    rw [hMx_def]; simpa [Real.norm_eq_abs] using isMaxOn_iff.mp htx_max s hs
  have hz_le_Mz : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖z s‖ ≤ M_z := fun s hs ↦ by
    rw [hMz_def]; exact isMaxOn_iff.mp htz_max s hs
  have hgz_le : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖g_z s‖ ≤ K_g * (M_x + M_z) := fun s hs ↦ by
    change ‖-(Λ * x s + inner ℝ p (z s)) • qss‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have ha1 : |Λ * x s + inner ℝ p (z s)| ≤ L_max * M_x + ‖p‖ * M_z := by
      calc
        |Λ * x s + inner ℝ p (z s)| ≤ |Λ| * |x s| + |inner ℝ p (z s)| := by
          rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ L_max * M_x + ‖p‖ * M_z :=
          add_le_add (mul_le_mul hΛ_bound (hx_le_Mx s hs) (abs_nonneg _) hL_nn)
            ((abs_real_inner_le_norm p (z s)).trans
              (mul_le_mul_of_nonneg_left (hz_le_Mz s hs) (norm_nonneg p)))
    have hb1 : L_max * M_x ≤ L_max * (M_x + M_z) :=
      mul_le_mul_of_nonneg_left (by linarith) hL_nn
    have hb2 : ‖p‖ * M_z ≤ ‖p‖ * (M_x + M_z) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg p)
    have h1 : |Λ * x s + inner ℝ p (z s)| ≤ (L_max + ‖p‖ + 1) * (M_x + M_z) := by linarith
    exact (mul_le_mul h1 (by linarith : ‖qss‖ ≤ Q_max + 1)
      (norm_nonneg _) (mul_nonneg (by linarith [norm_nonneg p]) hMsum_nn)).trans_eq
      (by rw [hKg_def]; ring)
  have hz_pointwise : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖z t‖ ≤ C_A * Real.exp (-β_ε * t) * ‖z 0‖ +
        (2 * C_A / μMin) * K_g * ε * (M_x + M_z) := fun t ht ↦ by
    have hae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), ‖g_z s‖ ≤ K_g * (M_x + M_z) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hgz_le s ⟨hs.1, hs.2.trans ht.2⟩
    have hiss := ODE.norm_le_iss_of_exp_decay hCA.le hβ_pos hexp_B_norm hz_cara ht.1
      (mul_nonneg hKg_pos.le hMsum_nn) hae
    refine hiss.trans_eq ?_
    rw [sub_zero, hβ_def]; field_simp [hμ.ne', hε_pos.ne']
  have hint_norm_z : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫ s in (0 : ℝ)..t, ‖z s‖) ≤
        (2 * C_A / μMin) * ε * (‖z 0‖ + K_g * T * (M_x + M_z)) := fun t ht ↦ by
    let D_const : ℝ := (2 * C_A / μMin) * K_g * ε * (M_x + M_z)
    have hD_nn : 0 ≤ D_const :=
      mul_nonneg (mul_nonneg (mul_nonneg h2CA_pos.le hKg_pos.le) hε_pos.le) hMsum_nn
    let dom : ℝ → ℝ := fun s ↦ C_A * Real.exp (-β_ε * s) * ‖z 0‖ + D_const
    have hdom_le : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖z s‖ ≤ dom s := fun s hs ↦
      hz_pointwise s ⟨hs.1, hs.2.trans ht.2⟩
    have hc1 : Continuous (fun s ↦ C_A * Real.exp (-β_ε * s) * ‖z 0‖) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        continuous_const
    have hint_mono := intervalIntegral.integral_mono_on (μ := volume) ht.1
      (hz_cont.norm.intervalIntegrable 0 t)
      ((hc1.add continuous_const).intervalIntegrable 0 t) hdom_le
    have hint_split : (∫ s in (0 : ℝ)..t, dom s) =
        C_A * (∫ s in (0 : ℝ)..t, Real.exp (-β_ε * s)) * ‖z 0‖ + t * D_const := by
      change (∫ s in (0 : ℝ)..t, (C_A * Real.exp (-β_ε * s) * ‖z 0‖ + D_const)) = _
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 t) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    calc
      (∫ s in (0 : ℝ)..t, ‖z s‖) ≤ ∫ s in (0 : ℝ)..t, dom s := hint_mono
      _ = C_A * (∫ s in (0 : ℝ)..t, Real.exp (-β_ε * s)) * ‖z 0‖ + t * D_const := hint_split
      _ ≤ C_A * (1 / β_ε) * ‖z 0‖ + T * D_const :=
          add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hβ_pos) hCA.le) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right ht.2 hD_nn)
      _ = (2 * C_A / μMin) * ε * (‖z 0‖ + K_g * T * (M_x + M_z)) := by
          change C_A * (1 / β_ε) * ‖z 0‖ + T * ((2 * C_A / μMin) * K_g * ε * (M_x + M_z)) = _
          rw [hβ_def]; field_simp [hμ.ne', hε_pos.ne']
  have hxX_pointwise : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |x t - X t| ≤
        E_max * ‖p‖ * (2 * C_A / μMin) * ε * (‖z 0‖ + K_g * T * (M_x + M_z)) := fun t ht ↦ by
    rw [hxX_eq t, ← Real.norm_eq_abs]
    have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        ‖Real.exp (Λ * (t - s)) * inner ℝ p (z s)‖ ≤ E_max * ‖p‖ * ‖z s‖ := fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (hexp_Λ_le (t - s) (sub_nonneg.mpr hs.2) (by linarith [hs.1, ht.2]))
        (abs_real_inner_le_norm p (z s)) (abs_nonneg _) hE_pos.le).trans_eq (by ring)
    calc
      ‖∫ s in (0 : ℝ)..t, Real.exp (Λ * (t - s)) * inner ℝ p (z s)‖
        ≤ ∫ s in (0 : ℝ)..t, E_max * ‖p‖ * ‖z s‖ :=
          intervalIntegral.norm_integral_le_of_norm_le ht.1
            (Filter.Eventually.of_forall hpt)
            ((hz_cont.norm.const_mul (E_max * ‖p‖)).intervalIntegrable 0 t)
      _ = (E_max * ‖p‖) * ∫ s in (0 : ℝ)..t, ‖z s‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (E_max * ‖p‖) * ((2 * C_A / μMin) * ε * (‖z 0‖ + K_g * T * (M_x + M_z))) :=
          mul_le_mul_of_nonneg_left (hint_norm_z t ht) (mul_nonneg hE_pos.le (norm_nonneg p))
      _ = E_max * ‖p‖ * (2 * C_A / μMin) * ε * (‖z 0‖ + K_g * T * (M_x + M_z)) := by ring
  have hMz_raw : M_z ≤ C_A * ‖z 0‖ + (2 * C_A / μMin) * K_g * ε * (M_x + M_z) := by
    have hexp1 : Real.exp (-β_ε * t_z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [htz_mem.1, hβ_pos])
    have h1 : C_A * Real.exp (-β_ε * t_z) * ‖z 0‖ ≤ C_A * ‖z 0‖ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hCA.le)
        (norm_nonneg _)).trans_eq (by ring)
    have hpt := (hz_pointwise t_z htz_mem).trans (add_le_add_left h1 _)
    rwa [← hMz_def] at hpt
  have hMx_raw : M_x ≤ E_max * |x₀| +
      E_max * ‖p‖ * (2 * C_A / μMin) * ε * (‖z 0‖ + K_g * T * (M_x + M_z)) := by
    have hX_le : |X t_x| ≤ E_max * |x₀| := by
      change |Real.exp (Λ * t_x) * x₀| ≤ E_max * |x₀|
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hexp_Λ_le t_x htx_mem.1 htx_mem.2) (abs_nonneg _)
    have htri : |x t_x| ≤ |X t_x| + |x t_x - X t_x| := by
      have h := abs_add_le (X t_x) (x t_x - X t_x); rwa [add_sub_cancel] at h
    have hpt := htri.trans (add_le_add hX_le (hxX_pointwise t_x htx_mem))
    rwa [← hMx_def] at hpt
  have hz0_tri : ‖z 0‖ ≤ ‖y₀‖ + Q_max * |x₀| := by
    rw [hz_zero]
    have h1 : ‖x₀ • qss‖ ≤ Q_max * |x₀| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right hqss_norm (abs_nonneg x₀)
    exact (norm_sub_le y₀ (x₀ • qss)).trans (add_le_add_right h1 _)
  obtain ⟨hc_diff, hc_xC2, hc_C2C, hc_y, hc_z⟩ :=
    coupled_scalar_estimates hT hCA hμ (norm_nonneg p) hQ_nonneg hE_pos hKg_pos
      hε_pos hε_mem.2.le (abs_nonneg x₀) (norm_nonneg y₀) (norm_nonneg (z 0))
      hMx_nn hMz_nn (hz_le_Mz 0 ⟨le_rfl, hT.le⟩) hz0_tri
      hKc_def hCb_def hC1_def hC2_def hC3_def hC4_def
      hC1_le hC2_le hC3_le hC4_le hε_small hMz_raw hMx_raw
  have hx_C2 : ∀ t ∈ Set.Icc (0 : ℝ) T, |x t| ≤ C₂ * (|x₀| + ε * ‖y₀‖) := fun t ht ↦ by
    have hX_le : |X t| ≤ E_max * |x₀| := by
      change |Real.exp (Λ * t) * x₀| ≤ E_max * |x₀|
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hexp_Λ_le t ht.1 ht.2) (abs_nonneg _)
    have htri : |x t| ≤ |X t| + |x t - X t| := by
      have h := abs_add_le (X t) (x t - X t); rwa [add_sub_cancel] at h
    exact (htri.trans (add_le_add hX_le (hxX_pointwise t ht))).trans hc_xC2
  have hz_BL_raw : ∀ t ∈ Set.Icc (boundaryLayerTime μMin ε) T,
      ‖z t‖ ≤ C_A * ε * ‖z 0‖ + (2 * C_A / μMin) * K_g * ε * (M_x + M_z) := fun t ht ↦ by
    have hexp_bl : Real.exp (-β_ε * t) ≤ ε := by
      have harg : -β_ε * t = -(μMin / 2) * (t / ε) := by rw [hβ_def]; ring
      rw [harg]; exact exp_neg_half_div_le_of_boundaryLayerTime_le hμ hε_pos ht.1
    exact (hz_pointwise t ⟨hBL_pos.le.trans ht.1, ht.2⟩).trans
      (add_le_add_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_bl hCA.le) (norm_nonneg _)) _)
  refine ⟨fun t ht ↦ ?_,
    fun t ht ↦ (hx_C2 t ht).trans hc_C2C,
    fun t ht ↦ ?_,
    fun t ht ↦ (hz_BL_raw t ht).trans hc_z⟩
  · exact ((hxX_pointwise t ht).trans hc_diff).trans_eq (by rw [hz_zero])
  · have hy_split : y t = x t • qss + z t := by change y t = x t • qss + (y t - x t • qss); abel
    have hxqss : ‖x t • qss‖ ≤ (C₂ * (|x₀| + ε * ‖y₀‖)) * Q_max := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hx_C2 t ⟨hBL_pos.le.trans ht.1, ht.2⟩) hqss_norm
        (norm_nonneg _) (mul_nonneg hC2_pos.le
          (add_nonneg (abs_nonneg x₀) (mul_nonneg hε_pos.le (norm_nonneg y₀))))
    change ‖y t‖ ≤ C * (|x₀| + ε * ‖y₀‖)
    rw [hy_split]
    exact (norm_add_le _ _).trans ((add_le_add hxqss (hz_BL_raw t ht)).trans hc_y)

/-! ### Specialization to Constant `A` with Spectral Margin (Supremum and Trajectory Forms) -/

/-- **Uniform singular perturbation bounds for the linear multiscale ODE system and its reduced
model.** Given `hA : HasSpectralMargin A μMin` and horizon `0 < T`, there exist `ε₀ ∈ (0, 1)` and
`C > 0` independent of `ε` and `u₀` such that for all `ε ∈ (0, ε₀)`:
* `0 < boundaryLayerTime μMin ε < T`,
* each image set over `[0, T]` and `[boundaryLayerTime μMin ε, T]` is nonempty and bounded above,
* `sup_{t ∈ [0, T]} |x(t) - X(t)| ≤ C * ε * (|x₀| + ‖y₀ - x₀ • A⁻¹ q‖)`,
* `sup_{t ∈ [0, T]} |x(t)| ≤ C * (|x₀| + ε * ‖y₀‖)`,
* `sup_{t ∈ [boundaryLayerTime μMin ε, T]} ‖y(t)‖ ≤ C * (|x₀| + ε * ‖y₀‖)`,
* `sup_{t ∈ [boundaryLayerTime μMin ε, T]} ‖y(t) - x(t) • A⁻¹ q‖ ≤ C * ε * (|x₀| + ‖y₀‖)`. -/
theorem lemma_properties_multiscale_system {d : ℕ} (a : ℝ) (p q : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) {μMin T : ℝ} (hA : HasSpectralMargin A μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        0 < boundaryLayerTime μMin ε ∧ boundaryLayerTime μMin ε < T ∧
        ∀ u₀ : MicroState d,
          let x₀ := restrictClassical u₀
          let y₀ := fastProjClassical u₀
          let u := multiscaleSol a p q A ε u₀
          let X := reducedSol (reducedLambda a p q A) x₀
          let qss := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q
          let sDiff := (fun t ↦ |restrictClassical (u t) - X t|) '' Set.Icc 0 T
          let sSlow := (fun t ↦ |restrictClassical (u t)|) '' Set.Icc 0 T
          let sFast := (fun t ↦ ‖fastProjClassical (u t)‖) ''
            Set.Icc (boundaryLayerTime μMin ε) T
          let sRes := (fun t ↦ ‖fastProjClassical (u t) - restrictClassical (u t) • qss‖) ''
            Set.Icc (boundaryLayerTime μMin ε) T
          sDiff.Nonempty ∧ BddAbove sDiff ∧
          sSlow.Nonempty ∧ BddAbove sSlow ∧
          sFast.Nonempty ∧ BddAbove sFast ∧
          sRes.Nonempty ∧ BddAbove sRes ∧
          sSup sDiff ≤ C * ε * (|x₀| + ‖y₀ - x₀ • qss‖) ∧
          sSup sSlow ≤ C * (|x₀| + ε * ‖y₀‖) ∧
          sSup sFast ≤ C * (|x₀| + ε * ‖y₀‖) ∧
          sSup sRes ≤ C * ε * (|x₀| + ‖y₀‖) := by
  obtain ⟨C_A, hCA_pos, hExp, hInv⟩ := hA.exists_exp_neg_decay
  obtain ⟨ε₀, hε₀_mem, C, hC_pos, hBounds⟩ := exists_uniform_multiscale_bounds a p q
    (fun _ ↦ A) hA.pos hT hCA_pos
    (fun _ _ ↦ hA.isUnit) (fun _ _ s hs ↦ hExp s hs) (fun _ _ ↦ hInv)
  refine ⟨ε₀, hε₀_mem, C, hC_pos, fun ε hε ↦ ?_⟩
  have hBL_pos : 0 < boundaryLayerTime μMin ε :=
    boundaryLayerTime_pos hA.pos hε.1 (hε.2.trans hε₀_mem.2)
  obtain ⟨hBL_lt, hu_bounds⟩ := hBounds ε hε
  refine ⟨hBL_pos, hBL_lt, fun u₀ ↦ ?_⟩
  intro x₀ y₀ u X qss sDiff sSlow sFast sRes
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hu_bounds u₀
  have hne1 : sDiff.Nonempty := (Set.nonempty_Icc.mpr hT.le).image _
  have hne2 : sSlow.Nonempty := (Set.nonempty_Icc.mpr hT.le).image _
  have hne3 : sFast.Nonempty := (Set.nonempty_Icc.mpr hBL_lt.le).image _
  have hne4 : sRes.Nonempty := (Set.nonempty_Icc.mpr hBL_lt.le).image _
  refine ⟨hne1, ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hb1 t ht⟩,
    hne2, ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hb2 t ht⟩,
    hne3, ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hb3 t ht⟩,
    hne4, ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hb4 t ht⟩,
    csSup_le hne1 (by rintro _ ⟨t, ht, rfl⟩; exact hb1 t ht),
    csSup_le hne2 (by rintro _ ⟨t, ht, rfl⟩; exact hb2 t ht),
    csSup_le hne3 (by rintro _ ⟨t, ht, rfl⟩; exact hb3 t ht),
    csSup_le hne4 (by rintro _ ⟨t, ht, rfl⟩; exact hb4 t ht)⟩

/-- **ODE-trajectory singular perturbation corollary.** Under `HasSpectralMargin A μMin` and
`0 < T`, there exist `ε₀ ∈ (0, 1)` and `C > 0` such that for every `ε ∈ (0, ε₀)` and every triple
of differentiable trajectories `x : ℝ → ℝ`, `y : ℝ → EuclideanSpace ℝ (Fin d)`, `X : ℝ → ℝ`
solving the multiscale ODE and reduced ODE with initial data `(x₀, y₀)` and `x₀`, the uniform
supremum bounds hold over `[0, T]` and `[boundaryLayerTime μMin ε, T]`. -/
theorem lemma_properties_multiscale_system_of_hasDerivAt {d : ℕ} (a : ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) {μMin T : ℝ}
    (hA : HasSpectralMargin A μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        0 < boundaryLayerTime μMin ε ∧ boundaryLayerTime μMin ε < T ∧
        ∀ (x₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d))
          (x : ℝ → ℝ) (y : ℝ → EuclideanSpace ℝ (Fin d)) (X : ℝ → ℝ),
          x 0 = x₀ → y 0 = y₀ → X 0 = x₀ →
          (∀ t, HasDerivAt x (a * x t + inner ℝ p (y t)) t) →
          (∀ t, HasDerivAt y (ε⁻¹ • (x t • q - Matrix.toEuclideanCLM (𝕜 := ℝ) A (y t))) t) →
          (∀ t, HasDerivAt X (reducedLambda a p q A * X t) t) →
          let qss := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ q
          sSup ((fun t ↦ |x t - X t|) '' Set.Icc 0 T) ≤
            C * ε * (|x₀| + ‖y₀ - x₀ • qss‖) ∧
          sSup ((fun t ↦ |x t|) '' Set.Icc 0 T) ≤ C * (|x₀| + ε * ‖y₀‖) ∧
          sSup ((fun t ↦ ‖y t‖) '' Set.Icc (boundaryLayerTime μMin ε) T) ≤
            C * (|x₀| + ε * ‖y₀‖) ∧
          sSup ((fun t ↦ ‖y t - x t • qss‖) '' Set.Icc (boundaryLayerTime μMin ε) T) ≤
            C * ε * (|x₀| + ‖y₀‖) := by
  obtain ⟨ε₀, hε₀_mem, C, hC_pos, hSys⟩ := lemma_properties_multiscale_system a p q A hA hT
  refine ⟨ε₀, hε₀_mem, C, hC_pos, fun ε hε ↦ ?_⟩
  obtain ⟨hBL_pos, hBL_lt, hu⟩ := hSys ε hε
  refine ⟨hBL_pos, hBL_lt, fun x₀ y₀ x y X hx₀ hy₀ hX₀ hx hy hX ↦ ?_⟩
  have hxy_eq := eq_multiscaleSol_of_hasDerivAt hx₀ hy₀ hx hy
  have hX_eq := eq_reducedSol_of_hasDerivAt hX₀ hX
  have hx_fun : x = fun t ↦ restrictClassical
      (multiscaleSol a p q A ε (mkMicroState x₀ y₀) t) := by
    funext t
    exact (restrictClassical_mkMicroState (x t) (y t)).symm.trans
      (congrArg restrictClassical (congrFun hxy_eq t))
  have hy_fun : y = fun t ↦ fastProjClassical
      (multiscaleSol a p q A ε (mkMicroState x₀ y₀) t) := by
    funext t
    exact (fastProjClassical_mkMicroState (x t) (y t)).symm.trans
      (congrArg fastProjClassical (congrFun hxy_eq t))
  obtain ⟨_, _, _, _, _, _, _, _, hs1, hs2, hs3, hs4⟩ := hu (mkMicroState x₀ y₀)
  rw [hx_fun, hy_fun, hX_eq]
  simpa using ⟨hs1, hs2, hs3, hs4⟩

end MultiscaleSystem

end Papers.arxiv_2501_19210
