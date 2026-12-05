module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Buerger, Mark Cannon, "Safe
   adaptive NMPC using ellipsoidal tubes", arXiv:2501.14670, https://arxiv.org/abs/2501.14670.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2501_14670.RecursiveFeasibility
public import Papers.arxiv_2501_14670.TerminalDesign
public import Papers.arxiv_2501_14670.TubeMembership

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic-Nonlinearity Benchmark Plant and Joint Non-Vacuity

This module formalizes the quadratic-nonlinearity plant family and numerical benchmark model of
Johannes Buerger and Mark Cannon, *Safe adaptive NMPC using ellipsoidal tubes*
(`arXiv:2501.14670`):
1. The nominal linear drift `f₀(x, u) = A x + B u` (`quadraticPlantF0`), the coordinatewise
   quadratic basis functions `f_i(x, u) = e_{r_i} [x]_{c_i}²` (`quadraticPlantFiGen` and
   `quadraticPlantFi`), and the full parametric dynamics (`quadraticPlantDynamics`).
2. Origin equilibrium (`quadraticPlantF0_zero`, `quadraticPlantFiGen_zero`,
   `quadraticPlantDynamics_zero`), the exact `ℓ∞` local Lipschitz bound
   `‖f_i(x, u) - f_i(y, u')‖ ≤ 2 M ‖x - y‖` on `{x | ∀ j, |x j| ≤ M}`
   (`quadraticPlantFiGen_sub_norm_le`), the Fréchet Jacobian (`quadraticPlant_hasFDerivAt`), and
   the exact quadratic first-order Taylor error identity (`quadraticPlant_firstOrderError_exact`).
3. A concrete two-state, one-input, one-parameter quadratic nonlinear benchmark instantiation
   (`quadraticPlantHorizon2Plan`, `quadraticPlant_subproblemFeasible_horizon2`,
   `quadraticPlant_joint_nonvacuity`) witnessing joint satisfiability of positive definiteness,
   the `5 × 5` terminal cost LMI across LDI vertices, contraction rate bounds, feasibility
   condition `σ² / (1 - λ̂) < ρ̂²`, terminal set inhabitation, terminal horizon admissibility,
   and full `N = 2` online SOCP feasibility `SubproblemFeasible` along a nominal rollout.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_14670

open scoped BigOperators Matrix

/-! ### 1. Quadratic-Nonlinearity Plant Basis and Dynamics -/

/-- Nominal linear plant dynamics `f₀(x, u) = A x + B u`. -/
@[expose] def quadraticPlantF0 {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (x : nx → ℝ) (u : nu → ℝ) : nx → ℝ :=
  A *ᵥ x + B *ᵥ u

/-- Definitional unfolding of `quadraticPlantF0`. -/
theorem quadraticPlantF0_def {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (x : nx → ℝ) (u : nu → ℝ) :
    quadraticPlantF0 A B x u = A *ᵥ x + B *ᵥ u :=
  rfl

/-- Coordinatewise evaluation of `quadraticPlantF0`. -/
@[simp]
theorem quadraticPlantF0_apply {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (x : nx → ℝ) (u : nu → ℝ) (j : nx) :
    quadraticPlantF0 A B x u j = (A *ᵥ x) j + (B *ᵥ u) j :=
  rfl

/-- Generalized quadratic nonlinearity basis function `f_i(x, u) = e_{rowIdx i} [x]_{colIdx i}²`. -/
@[expose] def quadraticPlantFiGen {nx nu np : Type*} [DecidableEq nx]
    (rowIdx colIdx : np → nx) (i : np) (x : nx → ℝ) (_u : nu → ℝ) : nx → ℝ :=
  Pi.single (rowIdx i) ((x (colIdx i)) ^ 2)

/-- Definitional unfolding of `quadraticPlantFiGen`. -/
theorem quadraticPlantFiGen_def {nx nu np : Type*} [DecidableEq nx]
    (rowIdx colIdx : np → nx) (i : np) (x : nx → ℝ) (u : nu → ℝ) :
    quadraticPlantFiGen rowIdx colIdx i x u = Pi.single (rowIdx i) ((x (colIdx i)) ^ 2) :=
  rfl

/-- Coordinatewise evaluation of `quadraticPlantFiGen`. -/
@[simp]
theorem quadraticPlantFiGen_apply {nx nu np : Type*} [DecidableEq nx]
    (rowIdx colIdx : np → nx) (i : np) (x : nx → ℝ) (u : nu → ℝ) (j : nx) :
    quadraticPlantFiGen rowIdx colIdx i x u j =
      (Pi.single (rowIdx i) ((x (colIdx i)) ^ 2) : nx → ℝ) j :=
  rfl

/-- Diagonal-row quadratic nonlinearity basis function `f_i(x, u) = e_i [x]_{idx i}²`. -/
@[expose] def quadraticPlantFi {nx nu : Type*} [DecidableEq nx]
    (idx : nx → nx) (i : nx) (x : nx → ℝ) (u : nu → ℝ) : nx → ℝ :=
  quadraticPlantFiGen id idx i x u

/-- Definitional unfolding of `quadraticPlantFi`. -/
theorem quadraticPlantFi_def {nx nu : Type*} [DecidableEq nx]
    (idx : nx → nx) (i : nx) (x : nx → ℝ) (u : nu → ℝ) :
    quadraticPlantFi idx i x u = Pi.single i ((x (idx i)) ^ 2) :=
  rfl

/-- Coordinatewise evaluation of `quadraticPlantFi`. -/
@[simp]
theorem quadraticPlantFi_apply {nx nu : Type*} [DecidableEq nx]
    (idx : nx → nx) (i : nx) (x : nx → ℝ) (u : nu → ℝ) (j : nx) :
    quadraticPlantFi idx i x u j = (Pi.single i ((x (idx i)) ^ 2) : nx → ℝ) j :=
  rfl

/-- Affine-in-parameter nonlinear dynamics with linear drift `A x + B u` and quadratic basis
functions `e_{rowIdx i} [x]_{colIdx i}²`. -/
@[expose] def quadraticPlantDynamics {nx nu np : Type*} [Fintype nx] [Fintype nu] [Fintype np]
    [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (rowIdx colIdx : np → nx) (x : nx → ℝ) (u : nu → ℝ) (θ : np → ℝ) : nx → ℝ :=
  affineParamDynamics (quadraticPlantF0 A B) (quadraticPlantFiGen rowIdx colIdx) x u θ

/-- Definitional unfolding of `quadraticPlantDynamics`. -/
theorem quadraticPlantDynamics_def {nx nu np : Type*} [Fintype nx] [Fintype nu] [Fintype np]
    [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (rowIdx colIdx : np → nx) (x : nx → ℝ) (u : nu → ℝ) (θ : np → ℝ) :
    quadraticPlantDynamics A B rowIdx colIdx x u θ =
      affineParamDynamics (quadraticPlantF0 A B) (quadraticPlantFiGen rowIdx colIdx) x u θ :=
  rfl

/-- Coordinatewise evaluation of `quadraticPlantDynamics`. -/
@[simp]
theorem quadraticPlantDynamics_apply {nx nu np : Type*} [Fintype nx] [Fintype nu] [Fintype np]
    [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (rowIdx colIdx : np → nx) (x : nx → ℝ) (u : nu → ℝ) (θ : np → ℝ) (j : nx) :
    quadraticPlantDynamics A B rowIdx colIdx x u θ j =
      (A *ᵥ x) j + (B *ᵥ u) j +
        ∑ i, θ i * (Pi.single (rowIdx i) ((x (colIdx i)) ^ 2) : nx → ℝ) j := by
  simp [quadraticPlantDynamics_def, affineParamDynamics_apply]

/-- Single-entry matrix with value `v` at `(r, c)` and zero elsewhere. -/
@[expose] def singleEntryMatrix {m n : Type*} [DecidableEq m] [DecidableEq n]
    (r : m) (c : n) (v : ℝ) : Matrix m n ℝ :=
  Matrix.single r c v

/-- Definitional unfolding of `singleEntryMatrix`. -/
theorem singleEntryMatrix_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (r : m) (c : n) (v : ℝ) :
    singleEntryMatrix r c v = Matrix.single r c v :=
  rfl

/-- Entrywise evaluation of `singleEntryMatrix`. -/
@[simp]
theorem singleEntryMatrix_apply {m n : Type*} [DecidableEq m] [DecidableEq n]
    (r : m) (c : n) (v : ℝ) (i : m) (j : n) :
    singleEntryMatrix r c v i j = if i = r ∧ j = c then v else 0 := by
  simp [singleEntryMatrix_def, Matrix.single_apply, eq_comm]

/-- Action of `singleEntryMatrix r c v` on a column vector `s`. -/
@[simp]
theorem singleEntryMatrix_mulVec {m n : Type*} [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m) (c : n) (v : ℝ) (s : n → ℝ) :
    singleEntryMatrix r c v *ᵥ s = Pi.single r (v * s c) := by
  ext k
  by_cases hk : k = r <;> simp [hk, Matrix.mulVec, dotProduct]

/-! ### 2. Origin Equilibrium, Lipschitz Bound, Jacobian, and Exact Taylor Remainder -/

/-- The nominal linear drift vanishes at the origin `(0, 0)`. -/
@[simp]
theorem quadraticPlantF0_zero {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) :
    quadraticPlantF0 A B 0 0 = 0 := by
  simp [quadraticPlantF0_def]

/-- Each quadratic basis function vanishes at the origin `(0, 0)`. -/
@[simp]
theorem quadraticPlantFiGen_zero {nx nu np : Type*} [DecidableEq nx]
    (rowIdx colIdx : np → nx) (i : np) :
    quadraticPlantFiGen rowIdx colIdx i 0 (0 : nu → ℝ) = 0 := by
  simp [quadraticPlantFiGen_def]

/-- The full quadratic-nonlinearity plant vanishes at `(0, 0)` for every parameter `θ`. -/
@[simp]
theorem quadraticPlantDynamics_zero {nx nu np : Type*} [Fintype nx] [Fintype nu] [Fintype np]
    [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (rowIdx colIdx : np → nx) (θ : np → ℝ) :
    quadraticPlantDynamics A B rowIdx colIdx 0 0 θ = 0 := by
  simp [quadraticPlantDynamics_def, affineParamDynamics_def]

/-- Exact `ℓ∞` local Lipschitz bound on `{x : nx → ℝ | ∀ j, |x j| ≤ M}`:
`‖f_i(x, u) - f_i(y, u')‖ ≤ 2 M ‖x - y‖`. -/
theorem quadraticPlantFiGen_sub_norm_le {nx nu np : Type*} [Fintype nx] [DecidableEq nx]
    (rowIdx colIdx : np → nx) (i : np) {M : ℝ} {x y : nx → ℝ}
    (hx : ∀ j, |x j| ≤ M) (hy : ∀ j, |y j| ≤ M) (u u' : nu → ℝ) :
    ‖quadraticPlantFiGen rowIdx colIdx i x u - quadraticPlantFiGen rowIdx colIdx i y u'‖ ≤
      2 * M * ‖x - y‖ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hx (colIdx i))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  simp only [Pi.sub_apply, quadraticPlantFiGen_apply, Real.norm_eq_abs]
  by_cases hj : j = rowIdx i
  · subst hj
    simp only [Pi.single_eq_same]
    have hfac : (x (colIdx i)) ^ 2 - (y (colIdx i)) ^ 2 =
        (x (colIdx i) + y (colIdx i)) * (x (colIdx i) - y (colIdx i)) := by ring
    have habs : |x (colIdx i) + y (colIdx i)| ≤ 2 * M := by
      calc |x (colIdx i) + y (colIdx i)| ≤ |x (colIdx i)| + |y (colIdx i)| := abs_add_le _ _
        _ ≤ M + M := add_le_add (hx (colIdx i)) (hy (colIdx i))
        _ = 2 * M := by ring
    have hdiff : |x (colIdx i) - y (colIdx i)| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) (colIdx i)
    rw [hfac, abs_mul]
    exact mul_le_mul habs hdiff (abs_nonneg _) (by positivity)
  · simp only [Pi.single_eq_of_ne hj, sub_self, abs_zero]
    positivity

/-- Fréchet derivative of the prestabilized quadratic-nonlinearity plant with respect to `(x, v)`
at `(x0, v0)`. -/
theorem quadraticPlant_hasFDerivAt {nx nu np : Type*} [Fintype nx] [Fintype nu] [Fintype np]
    [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (rowIdx colIdx : np → nx) (K : Matrix nu nx ℝ)
    (x0 : nx → ℝ) (v0 : nu → ℝ) (θ : np → ℝ) :
    HasFDerivAt
      (fun p : (nx → ℝ) × (nu → ℝ) ↦
        prestabilizedDynamics (quadraticPlantDynamics A B rowIdx colIdx) K p.1 p.2 θ)
      (blockMulVecCLM
        (A + B * K + ∑ i, θ i • singleEntryMatrix (rowIdx i) (colIdx i) (2 * x0 (colIdx i))) B)
      (x0, v0) := by
  change HasFDerivAt
    (fun p : (nx → ℝ) × (nu → ℝ) ↦ fun j : nx ↦
      prestabilizedDynamics (quadraticPlantDynamics A B rowIdx colIdx) K p.1 p.2 θ j)
    (ContinuousLinearMap.pi fun j : nx ↦
      (ContinuousLinearMap.proj j).comp
        (blockMulVecCLM
          (A + B * K + ∑ i, θ i • singleEntryMatrix (rowIdx i) (colIdx i) (2 * x0 (colIdx i))) B))
    (x0, v0)
  rw [hasFDerivAt_pi]
  intro j
  let linCLM : (nx → ℝ) × (nu → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (blockMulVecCLM (A + B * K) B)
  let nonlinCLM : np → (nx → ℝ) × (nu → ℝ) →L[ℝ] ℝ := fun i ↦
    if j = rowIdx i then
      (θ i * (2 * x0 (colIdx i))) •
        ((ContinuousLinearMap.proj (colIdx i)).comp (ContinuousLinearMap.fst ℝ (nx → ℝ) (nu → ℝ)))
    else 0
  have hlin : HasFDerivAt
      (fun p : (nx → ℝ) × (nu → ℝ) ↦ (A *ᵥ p.1) j + (B *ᵥ (K *ᵥ p.1 + p.2)) j)
      linCLM (x0, v0) := by
    have heq : (fun p : (nx → ℝ) × (nu → ℝ) ↦ (A *ᵥ p.1) j + (B *ᵥ (K *ᵥ p.1 + p.2)) j) =
        linCLM := by
      ext ⟨dx, du⟩
      simp only [linCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.proj_apply, blockMulVecCLM_apply, Matrix.add_mulVec,
        Matrix.mulVec_add, ← Matrix.mulVec_mulVec, Pi.add_apply]
      ring
    rw [heq]
    exact linCLM.hasFDerivAt
  have hnonlin_raw : HasFDerivAt
      (∑ i : np, fun p : (nx → ℝ) × (nu → ℝ) ↦
        θ i * (Pi.single (rowIdx i) ((p.1 (colIdx i)) ^ 2) : nx → ℝ) j)
      (∑ i : np, nonlinCLM i) (x0, v0) := by
    refine HasFDerivAt.sum fun i _ ↦ ?_
    dsimp only [nonlinCLM]
    by_cases hj : j = rowIdx i
    · simp only [hj, Pi.single_eq_same, ↓reduceIte]
      let coordCLM : (nx → ℝ) × (nu → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (colIdx i)).comp (ContinuousLinearMap.fst ℝ (nx → ℝ) (nu → ℝ))
      have hcoord : HasFDerivAt (fun p : (nx → ℝ) × (nu → ℝ) ↦ p.1 (colIdx i))
          coordCLM (x0, v0) := coordCLM.hasFDerivAt
      have hpow : HasFDerivAt (fun p : (nx → ℝ) × (nu → ℝ) ↦ (p.1 (colIdx i)) ^ 2)
          ((2 * x0 (colIdx i)) • coordCLM) (x0, v0) := by
        simpa [Nat.cast_ofNat] using hcoord.pow 2
      simpa [mul_assoc, mul_smul] using hpow.const_mul (θ i)
    · simp only [Pi.single_eq_of_ne hj, mul_zero, hj, ↓reduceIte]
      exact hasFDerivAt_const (0 : ℝ) (x0, v0)
  have hnonlin : HasFDerivAt
      (fun p : (nx → ℝ) × (nu → ℝ) ↦
        ∑ i, θ i * (Pi.single (rowIdx i) ((p.1 (colIdx i)) ^ 2) : nx → ℝ) j)
      (∑ i, nonlinCLM i) (x0, v0) := by
    convert hnonlin_raw using 1
    ext p
    simp
  have hsum := hlin.add hnonlin
  convert hsum using 1
  · ext p
    simp [prestabilizedDynamics_def, quadraticPlantDynamics_apply, add_assoc]
  · refine ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ ?_
    have hsum_mv :
        ((∑ i, θ i • singleEntryMatrix (rowIdx i) (colIdx i) (2 * x0 (colIdx i))) *ᵥ dx) j =
          ∑ i, ((θ i • singleEntryMatrix (rowIdx i) (colIdx i) (2 * x0 (colIdx i))) *ᵥ dx) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      blockMulVecCLM_apply, Matrix.add_mulVec, hsum_mv, Pi.add_apply, add_apply, sum_apply,
      linCLM, nonlinCLM]
    rw [add_right_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, singleEntryMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = rowIdx i
    · subst hj
      simp [Pi.single_eq_same, ContinuousLinearMap.fst]
      ring
    · simp [hj]

/-- General first-order Taylor linearization error formula for the quadratic-nonlinearity plant
when linearized at `(x0, v0, θ0)`. -/
theorem quadraticPlant_firstOrderError_general {nx nu np : Type*} [Fintype nx] [Fintype nu]
    [Fintype np] [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (rowIdx colIdx : np → nx) (K : Matrix nu nx ℝ)
    (x0 : nx → ℝ) (v0 : nu → ℝ) (θ0 θ : np → ℝ) (s : nx → ℝ) (v : nu → ℝ) :
    firstOrderError (quadraticPlantDynamics A B rowIdx colIdx) K
      (A + B * K + ∑ i, θ0 i • singleEntryMatrix (rowIdx i) (colIdx i) (2 * x0 (colIdx i)))
      B x0 v0 θ s v =
      (∑ i, (θ i - θ0 i) • Pi.single (rowIdx i) (2 * x0 (colIdx i) * s (colIdx i))) +
        ∑ i, θ i • Pi.single (rowIdx i) ((s (colIdx i)) ^ 2) := by
  ext j
  simp only [firstOrderError_def, prestabilizedDynamics_def, quadraticPlantDynamics_apply,
    Matrix.mulVec_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.sub_apply, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum_mv :
      ((∑ i, θ0 i • singleEntryMatrix (rowIdx i) (colIdx i) (2 * x0 (colIdx i))) *ᵥ s) j =
        ∑ i, θ0 i * (Pi.single (rowIdx i) (2 * x0 (colIdx i) * s (colIdx i)) : nx → ℝ) j := by
    have h1 :
        ((∑ i, θ0 i • singleEntryMatrix (rowIdx i) (colIdx i) (2 * x0 (colIdx i))) *ᵥ s) j =
          ∑ i, ((θ0 i • singleEntryMatrix (rowIdx i) (colIdx i) (2 * x0 (colIdx i))) *ᵥ s) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, singleEntryMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [hsum_mv]
  have hnonlin :
      (∑ i, θ i * (Pi.single (rowIdx i) ((x0 (colIdx i) + s (colIdx i)) ^ 2) : nx → ℝ) j) -
        (∑ i, θ i * (Pi.single (rowIdx i) ((x0 (colIdx i)) ^ 2) : nx → ℝ) j) -
        (∑ i, θ0 i * (Pi.single (rowIdx i) (2 * x0 (colIdx i) * s (colIdx i)) : nx → ℝ) j) =
      (∑ i, (θ i - θ0 i) * (Pi.single (rowIdx i) (2 * x0 (colIdx i) * s (colIdx i)) : nx → ℝ) j) +
        ∑ i, θ i * (Pi.single (rowIdx i) ((s (colIdx i)) ^ 2) : nx → ℝ) j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hj : j = rowIdx i
    · subst hj
      simp only [Pi.single_eq_same]
      ring
    · simp [Pi.single_eq_of_ne hj]
  linarith

/-- Exact first-order Taylor linearization error identity for the quadratic-nonlinearity plant:
`δ¹ = ∑ i, θ_i e_{r_i} [s]_{c_i}²`. -/
theorem quadraticPlant_firstOrderError_exact {nx nu np : Type*} [Fintype nx] [Fintype nu]
    [Fintype np] [DecidableEq nx] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (rowIdx colIdx : np → nx) (K : Matrix nu nx ℝ)
    (x0 : nx → ℝ) (v0 : nu → ℝ) (θ : np → ℝ) (s : nx → ℝ) (v : nu → ℝ) :
    firstOrderError (quadraticPlantDynamics A B rowIdx colIdx) K
      (A + B * K + ∑ i, θ i • singleEntryMatrix (rowIdx i) (colIdx i) (2 * x0 (colIdx i)))
      B x0 v0 θ s v =
      ∑ i, θ i • Pi.single (rowIdx i) ((s (colIdx i)) ^ 2) := by
  have h := quadraticPlant_firstOrderError_general A B rowIdx colIdx K x0 v0 θ θ s v
  simpa using h

/-! ### 3. Concrete Non-Degenerate Two-Dimensional Joint Inhabitation Witness -/

private theorem posDef_fromBlocks_diag_local {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hB.isHermitian) fun z hz ↦ ?_
  rw [← Sum.elim_comp_inl_inr z] at hz ⊢; set x := z ∘ Sum.inl; set y := z ∘ Sum.inr
  have hval : Sum.elim x y ⬝ᵥ (Matrix.fromBlocks A 0 0 B) *ᵥ Sum.elim x y =
      x ⬝ᵥ A *ᵥ x + y ⬝ᵥ B *ᵥ y := by simp [Matrix.fromBlocks_mulVec]
  simp only [star_trivial] at hval ⊢; rw [hval]
  rcases ne_or_eq x 0 with hx | hx
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hx)
      (hB.posSemidef.dotProduct_mulVec_nonneg y)
  · refine add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg x)
      (hB.dotProduct_mulVec_pos fun hy0 ↦ hz ?_)
    rw [hx]; ext (i | j); · rfl
    · exact congrFun hy0 j

private theorem bench_terminalCostLMI_posDef_vertex {a : ℝ}
    (ha : a = 1 / 8 ∨ a = 3 / 8) :
    (terminalCostLMI (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 1) (Fin 2) ℝ)
      ((1 / 10 : ℝ) ^ 2) (a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (Matrix.of ![![(1 : ℝ)], ![0]]) ![(1 / 20 : ℝ), 0]
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹
      (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).PosSemidef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : Matrix (Fin 1) (Fin 2) ℝ := 0
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hS : S.PosDef := Matrix.PosDef.one
  have hQ : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hR : R.PosDef := Matrix.PosDef.one
  let A_blk : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
    Matrix.fromBlocks S 0 0 (Matrix.of fun _ _ ↦ (1 / 10 : ℝ) ^ 2)
  let B_off : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Fin 1)) (Fin 2 ⊕ Unit) ℝ :=
    Matrix.fromBlocks ((a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * S +
      (Matrix.of ![![(1 : ℝ)], ![0]]) * Y)
      (Matrix.replicateCol Unit ![(1 / 20 : ℝ), 0])
      (Matrix.of (Sum.elim S Y)) (0 : Matrix (Fin 2 ⊕ Fin 1) Unit ℝ)
  let D_blk : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 2 ⊕ Fin 1)) ℝ :=
    Matrix.fromBlocks S 0 0 (Matrix.fromBlocks Q⁻¹ 0 0 R⁻¹)
  have hD : D_blk.PosDef :=
    posDef_fromBlocks_diag_local hS (posDef_fromBlocks_diag_local hQ.inv hR.inv)
  have hsymm : (Matrix.fromBlocks A_blk B_offᵀ (B_offᵀ)ᵀ D_blk).IsSymm := by
    have hA_symm : A_blk.IsSymm :=
      Matrix.IsHermitian.fromBlocks hS.isHermitian (by simp) (by ext; rfl)
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
      hA_symm, ← Matrix.conjTranspose_eq_transpose_of_trivial D_blk, hD.isHermitian]
  change (Matrix.fromBlocks A_blk B_offᵀ (B_offᵀ)ᵀ D_blk).PosSemidef
  rw [posSemidef_fromBlocks_iff_schur₂₂ A_blk B_offᵀ hD hsymm]
  have hS_herm : (A_blk - B_offᵀ * D_blk⁻¹ * (B_offᵀ)ᵀ).IsHermitian := by
    simpa using (Matrix.IsHermitian.fromBlocks₂₂ A_blk B_offᵀ hD.isHermitian).mp hsymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hS_herm fun z ↦ ?_
  simp only [star_trivial]; let x : Fin 2 → ℝ := z ∘ Sum.inl; let c : ℝ := z (Sum.inr ())
  have hQinv : Q⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [Q])
  have hDinv : D_blk⁻¹ = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      (Matrix.fromBlocks ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [D_blk]; rw [Matrix.fromBlocks_multiply]
    simp only [hQinv, show R⁻¹ = 1 from inv_one, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, S]
    have hsm : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsm, Matrix.fromBlocks_one, Matrix.fromBlocks_one]
  have hBz : B_off *ᵥ z = Sum.elim (a • x + c • ![(1 / 20 : ℝ), 0]) (Sum.elim x 0) := by
    rw [← Sum.elim_comp_inl_inr z]; dsimp only [B_off]; rw [Matrix.fromBlocks_mulVec]
    ext (i | (i | j))
    · fin_cases i <;>
        simp [S, Y, x, c, Matrix.mulVec, dotProduct, Matrix.vecHead, Matrix.vecTail]; ring
    · fin_cases i <;> simp [Matrix.of_apply, Sum.elim, S, Y, x, Matrix.mulVec, dotProduct]
    · fin_cases j; simp [Matrix.of_apply, Sum.elim, S, Y, Matrix.mulVec, dotProduct]
  have hA_quad : z ⬝ᵥ A_blk *ᵥ z = (x 0) ^ 2 + (x 1) ^ 2 + (1 / 100 : ℝ) * c ^ 2 := by
    rw [← Sum.elim_comp_inl_inr z]; dsimp only [A_blk]; rw [Matrix.fromBlocks_mulVec]
    simp [S, x, c, dotProduct, Fin.sum_univ_two, Matrix.mulVec]; ring
  have hB_quad : z ⬝ᵥ (B_offᵀ * D_blk⁻¹ * (B_offᵀ)ᵀ) *ᵥ z =
      (a * x 0 + (1 / 20 : ℝ) * c) ^ 2 + (a * x 1) ^ 2 +
        (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) := by
    rw [Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hBz, hDinv,
      Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
    simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]; ring
  rw [Matrix.sub_mulVec, dotProduct_sub, hA_quad, hB_quad]
  rcases ha with rfl | rfl
  · nlinarith [sq_nonneg (x 0 - (2 / 155 : ℝ) * c), sq_nonneg c, sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0 - (6 / 115 : ℝ) * c), sq_nonneg c, sq_nonneg (x 1)]

private theorem bench_terminalContractionRate_eq :
    terminalContractionRate (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (augStateCost ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 2) ℝ)) = 1 / 2 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Qhat : Matrix (Fin 2) (Fin 2) ℝ :=
    augStateCost ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 2) ℝ)
  have hV : V.PosDef := Matrix.PosDef.one
  have hsub_eq : V - Qhat = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Qhat, augStateCost_def] <;> norm_num
  have hquad_eq : ∀ y : Fin 2 → ℝ,
      quadNormSq (V - Qhat) ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) =
        (1 / 2 : ℝ) * quadNormSq V y := by
    intro y; rw [hsub_eq, Matrix.one_mulVec]
    simp [V, quadNormSq_def, dotProduct, Fin.sum_univ_two, Matrix.mulVec]; ring
  refine le_antisymm ?_ ?_
  · rw [terminalContractionRate_def]
    exact quadOpNormSq_le_of_forall hV (V - Qhat) (1 : Matrix (Fin 2) (Fin 2) ℝ) (by norm_num)
      fun y ↦ (hquad_eq y).le
  · let y0 : Fin 2 → ℝ := ![1, 0]
    have hy0 : y0 ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [y0] at h0
    have hmem : (1 / 2 : ℝ) ∈ {c : ℝ | ∃ y : Fin 2 → ℝ, y ≠ 0 ∧
        c = quadNormSq (V - Qhat) ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) / quadNormSq V y} := by
      refine ⟨y0, hy0, ?_⟩
      have hVy0 : quadNormSq V y0 = 1 := by
        simp [V, y0, quadNormSq_def, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
      rw [hquad_eq y0, hVy0, mul_one, div_one]
    rw [terminalContractionRate_def, quadOpNormSq_def]
    exact le_csSup
      (quadOpNormSq_bddAbove hV (by rw [hsub_eq]; exact hV.posSemidef.smul (by norm_num)) 1) hmem

private theorem bench_inTerminalSet :
    inTerminalSet (1 / 2) (1 / 10) (1 / 4) (1 / 10) (1 / 2) 1 1 (1 / 4) 0 0 := by
  rw [inTerminalSet_def]
  refine ⟨le_rfl, le_rfl, by norm_num, ![0, (9 / 80 : ℝ)], rfl, ?_, ?_⟩
  · intro m; fin_cases m
    have hsqrt : Real.sqrt ((1 / 2 : ℝ) * 0 ^ 2 + (1 / 10 : ℝ) ^ 2) = 1 / 10 := by
      rw [show (1 / 2 : ℝ) * 0 ^ 2 + (1 / 10 : ℝ) ^ 2 = (1 / 10 : ℝ) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    simp only [Fin.zero_eta, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Fin.castSucc_zero, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, hsqrt]; norm_num
  · intro m; fin_cases m
    have hs_le : (1 / 2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) / 2) ≤ 1 := by
      rw [show (((0 + 1 : ℕ) : ℝ) / 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_one.mpr (by norm_num)
    simp only [Fin.zero_eta, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith

private theorem bench_termHorizonCond :
    termHorizonCond (1 / 2) (1 / 10) (1 / 4) (1 / 10) (1 / 2) 1 1 (1 / 4) := by
  rw [termHorizonCond_def]
  intro r βN βSeq hr hβN hβN_ub h0 hlow hhigh
  have hr_ub : r ≤ 3 / 4 := by linarith
  have hs_eq : (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (1 / 2 : ℝ) := (Real.sqrt_eq_rpow _).symm
  have hs_lo : (707 / 1000 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hs_hi : Real.sqrt (1 / 2 : ℝ) ≤ 708 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hβ1_lo : 0 ≤ βSeq 1 := by
    have hl := hlow 0
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.val_zero, CharP.cast_eq_zero,
      zero_div, Real.rpow_zero, one_mul] at hl
    have h2 : 0 ≤ r * (1 / 4 : ℝ) + (1 / 10 : ℝ) * (1 / 2) * (1 / 4) := by positivity
    linarith [Real.sqrt_nonneg ((1 / 2 : ℝ) * (βSeq 0) ^ 2 + (1 / 10 : ℝ) ^ 2)]
  have hβ1_hi : βSeq 1 ≤ 1 - (707 / 1000 : ℝ) * (r + 1 / 4) := by
    have hh := hhigh 0
    simp only [Fin.succ_zero_eq_one, Fin.val_zero, zero_add, Nat.cast_one] at hh
    rw [hs_eq] at hh; nlinarith
  have hstep2 : (1 / 2 : ℝ) ^ (((1 + 1 : ℕ) : ℝ) / 2) = 1 / 2 := by
    rw [show (((1 + 1 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
  change Real.sqrt ((1 / 2 : ℝ) * (βSeq 1) ^ 2 + (1 / 10 : ℝ) ^ 2) +
    (1 / 2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) * (r * (1 / 4) + (1 / 10) * (1 / 2) * (1 / 4)) +
    (1 / 2 : ℝ) ^ (((1 + 1 : ℕ) : ℝ) / 2) * (r + 1 / 4) ≤ 1
  rw [Nat.cast_one, hs_eq, hstep2]
  have hlin_ub : Real.sqrt (1 / 2 : ℝ) * (r * (1 / 4 : ℝ) + (1 / 10 : ℝ) * (1 / 2) * (1 / 4)) ≤
      (708 / 1000 : ℝ) * (r * (1 / 4 : ℝ) + 1 / 80) := by
    have hpos : 0 ≤ r * (1 / 4 : ℝ) + 1 / 80 := by positivity
    nlinarith
  have hrt_of : ∀ {b c : ℝ}, βSeq 1 ≤ b → 0 ≤ c →
      (1 / 2 : ℝ) * b ^ 2 + (1 / 10 : ℝ) ^ 2 ≤ c ^ 2 →
      Real.sqrt ((1 / 2 : ℝ) * (βSeq 1) ^ 2 + (1 / 10 : ℝ) ^ 2) ≤ c := fun hb hc hsq ↦
    Real.sqrt_le_iff.mpr ⟨hc, by nlinarith⟩
  rcases le_total r (1 / 4) with hr1 | hr1
  · have hrt := hrt_of (b := 3293 / 4000) (c := 3 / 5) (by linarith) (by norm_num) (by norm_num)
    linarith
  · rcases le_total r (1 / 2) with hr2 | hr2
    · have hrt := hrt_of (b := 1293 / 2000) (c := 1 / 2) (by linarith) (by norm_num) (by norm_num)
      linarith
    · have hrt := hrt_of (b := 1879 / 4000) (c := 7 / 20) (by linarith) (by norm_num) (by norm_num)
      linarith

/-- Concrete horizon-`N = 2`, terminal-horizon-`Nhat = 1` ellipsoidal tube plan with active
control perturbations `v = ![![-1 / 20], ![-1 / 80]]` and tube centers
`z = ![![0, 0], ![-1 / 20, 0], ![-1 / 40, 0]]` on the two-dimensional quadratic benchmark. -/
@[expose] noncomputable def quadraticPlantHorizon2Plan : TubePlan (Fin 2) (Fin 1) 2 1 where
  v := ![![(-1 / 20 : ℝ)], ![(-1 / 80 : ℝ)]]
  z := ![![(0 : ℝ), 0], ![(-1 / 20 : ℝ), 0], ![(-1 / 40 : ℝ), 0]]
  β := ![(0 : ℝ), 1 / 5, 1 / 4]
  l := ![(10 : ℝ), 10, 10]
  βTerm := ![(1 / 4 : ℝ), 1 / 2]

/-- Definitional unfolding of `quadraticPlantHorizon2Plan`. -/
theorem quadraticPlantHorizon2Plan_def :
    quadraticPlantHorizon2Plan =
      { v := ![![(-1 / 20 : ℝ)], ![(-1 / 80 : ℝ)]]
        z := ![![(0 : ℝ), 0], ![(-1 / 20 : ℝ), 0], ![(-1 / 40 : ℝ), 0]]
        β := ![(0 : ℝ), 1 / 5, 1 / 4]
        l := ![(10 : ℝ), 10, 10]
        βTerm := ![(1 / 4 : ℝ), 1 / 2] } := rfl

private theorem quadNorm_one_first {a : ℝ} (ha : 0 ≤ a) :
    quadNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ![a, 0] = a := by
  rw [quadNorm_def, quadNormSq_def]
  have hsq : (![a, 0] ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![a, 0]) = a ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hsq, Real.sqrt_sq ha]

private theorem quadNorm_one_neg_first {a : ℝ} (ha : 0 ≤ a) :
    quadNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-a, 0] = a := by
  rw [quadNorm_def, quadNormSq_def]
  have hsq : (![-a, 0] ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![-a, 0]) = a ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hsq, Real.sqrt_sq ha]

private theorem sqrt_add_quadNorm_one_le {b r1 r2 : ℝ} {e : Fin 2 → ℝ}
    (hr1 : 0 ≤ r1) (hsq1 : (1 / 2 : ℝ) * b ^ 2 + (1 / 10 : ℝ) ^ 2 ≤ r1 ^ 2)
    (hr2 : 0 ≤ r2 - r1)
    (he : quadNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) e ≤ (r2 - r1) ^ 2) :
    Real.sqrt ((1 / 2 : ℝ) * b ^ 2 + (1 / 10 : ℝ) ^ 2) +
      quadNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) e ≤ r2 := by
  have h1 : Real.sqrt ((1 / 2 : ℝ) * b ^ 2 + (1 / 10 : ℝ) ^ 2) ≤ r1 :=
    Real.sqrt_le_iff.mpr ⟨hr1, hsq1⟩
  have h2 : quadNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) e ≤ r2 - r1 := by
    rw [quadNorm_def]; exact Real.sqrt_le_iff.mpr ⟨hr2, he⟩
  linarith

private theorem bench_nominal_rollout_horizon2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let Bhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
    let K : Matrix (Fin 1) (Fin 2) ℝ := 0
    let x0 : Fin 4 → Fin 2 → ℝ :=
      ![![(1 / 5 : ℝ), 0], ![(1 / 20 : ℝ), 0], ![(1 / 80 : ℝ), 0], ![(1 / 320 : ℝ), 0]]
    let v0 : Fin 3 → Fin 1 → ℝ := 0
    ∀ k : Fin 3, x0 k.succ =
      prestabilizedDynamics (quadraticPlantDynamics A Bhat (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0))
        K (x0 k.castSucc) (v0 k) 0 := by
  dsimp only
  intro k
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [prestabilizedDynamics_def, quadraticPlantDynamics_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;>
    norm_num

/-- Concrete horizon-`N = 2`, terminal-horizon-`Nhat = 1` feasibility of Problem `(18)`
(`SubproblemFeasible`) at nonzero plant state `xp = ![1 / 5, 0]` along the nominal rollout of
`quadraticPlantDynamics`. -/
theorem quadraticPlant_subproblemFeasible_horizon2 :
    SubproblemFeasible
      ![(1 / 5 : ℝ), 0]
      ![![(1 / 5 : ℝ), 0], ![(1 / 20 : ℝ), 0], ![(1 / 80 : ℝ), 0], ![(1 / 320 : ℝ), 0]]
      (0 : Fin 3 → Fin 1 → ℝ)
      (fun _ : Fin 3 ↦ (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ : Fin 3 ↦ Matrix.of ![![(1 : ℝ)], ![0]])
      (fun (_ : Fin 3) (j : Fin 2) ↦
        if j = 0 then (-1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        else (1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (0 : Fin 3 → Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (fun (k : Fin 3) (q : Fin 2) ↦
        zeroOrderError
          (quadraticPlantDynamics ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
            (Matrix.of ![![(1 : ℝ)], ![0]]) (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0))
          (0 : Matrix (Fin 1) (Fin 2) ℝ)
          (![![(1 / 5 : ℝ), 0], ![(1 / 20 : ℝ), 0], ![(1 / 80 : ℝ), 0], ![(1 / 320 : ℝ), 0]]
            k.castSucc)
          0 0 (if q = 0 then ![(-1 / 20 : ℝ)] else ![(1 / 20 : ℝ)]))
      (fun _ : Fin 3 ↦ (1 / 2 : ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ![(2 : ℝ), 2]
      (Matrix.of ![![(1 : ℝ)], ![-1]]) ![(2 : ℝ), 2]
      (Matrix.of ![![(1 : ℝ)], ![-1]]) ![(2 : ℝ), 2]
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ![(2 : ℝ), 2]
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 2) ℝ)
      (1 / 10) (1 / 2) (1 / 4) (1 / 10) (1 / 2) 1
      quadraticPlantHorizon2Plan := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : Matrix (Fin 1) (Fin 2) ℝ := 0
  have hQ_pd : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hVQ : (V - augStateCost Q R K).PosSemidef := by
    have heq : V - augStateCost Q R K = Q := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [V, Q, R, K, augStateCost_def] <;> norm_num
    rw [heq]; exact hQ_pd.posSemidef
  have hinv_le : Real.sqrt (invQuadNormSq V (Q + Kᵀ * R * K)) ≤ 1 := by
    rw [← augStateCost_def]
    exact Real.sqrt_le_one.mpr (invQuadNormSq_le_one_of_sub_posSemidef Matrix.PosDef.one hVQ)
  have hx2_norm : quadNorm V ![(1 / 80 : ℝ), 0] = 1 / 80 := quadNorm_one_first (by norm_num)
  have hz2_norm : quadNorm V ![(-1 / 40 : ℝ), 0] = 1 / 40 := by
    rw [show (-1 / 40 : ℝ) = -(1 / 40) by ring]
    exact quadNorm_one_neg_first (by norm_num)
  have h1_row : ∀ i : Fin 2,
      quadNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ ((1 : Matrix (Fin 2) (Fin 2) ℝ) i) = 1 := by
    intro i; rw [inv_one, quadNorm_def, quadNormSq_def]
    match i with
    | 0 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrow0 : ∀ i : Fin 2,
      ((Matrix.of ![![(1 : ℝ)], ![-1]] * (0 : Matrix (Fin 1) (Fin 2) ℝ)) i) = 0 := by
    intro i; ext j; simp
  rw [SubproblemFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; ext i
    (fin_cases k <;> fin_cases i <;>
      simp [quadraticPlantHorizon2Plan_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]); norm_num
  · intro k; fin_cases k <;> simp [quadraticPlantHorizon2Plan_def]
  · intro k j q
    fin_cases k
    · refine sqrt_add_quadNorm_one_le (r1 := 1 / 10) (by norm_num)
        (by simp [quadraticPlantHorizon2Plan_def])
        (by simp [quadraticPlantHorizon2Plan_def]; norm_num) ?_
      fin_cases j <;> fin_cases q <;>
        simp [quadraticPlantHorizon2Plan_def, quadNormSq_def, zeroOrderError_def,
          prestabilizedDynamics_def, quadraticPlantDynamics_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> norm_num
    · refine sqrt_add_quadNorm_one_le (r1 := 1 / 5) (by norm_num)
        (by simp [quadraticPlantHorizon2Plan_def]; norm_num)
        (by simp [quadraticPlantHorizon2Plan_def]; norm_num) ?_
      fin_cases j <;> fin_cases q <;>
        simp [quadraticPlantHorizon2Plan_def, quadNormSq_def, zeroOrderError_def,
          prestabilizedDynamics_def, quadraticPlantDynamics_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> norm_num
  · intro k; rw [stageCostUpperBound_def]; fin_cases k
    · have h1 : quadNormSq Q (![(1 / 5 : ℝ), 0] + ![(0 : ℝ), 0]) +
          quadNormSq R ((0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ (![(1 / 5 : ℝ), 0] + ![(0 : ℝ), 0]) +
            ![(-1 / 20 : ℝ)]) ≤ 1 := by
        simp [Q, R, quadNormSq_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
      have hrt := Real.sqrt_le_one.mpr h1
      simp only [Fin.zero_eta, Fin.castSucc_zero, Pi.zero_apply, quadraticPlantHorizon2Plan_def,
        Matrix.cons_val_zero, zero_mul, add_zero]
      dsimp only [V, Q, R, K] at hrt ⊢; linarith
    · have h1 : quadNormSq Q (![(1 / 20 : ℝ), 0] + ![(-1 / 20 : ℝ), 0]) +
          quadNormSq R ((0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ
            (![(1 / 20 : ℝ), 0] + ![(-1 / 20 : ℝ), 0]) + 0 + ![(-1 / 80 : ℝ)]) ≤ 1 := by
        simp [Q, R, quadNormSq_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
      have hrt := Real.sqrt_le_one.mpr h1
      simp only [Fin.mk_one, Fin.castSucc_one, Pi.zero_apply, quadraticPlantHorizon2Plan_def,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp only [V, Q, R, K] at hinv_le hrt ⊢; nlinarith
  · intro k i; rw [h1_row i, Matrix.one_mulVec]; fin_cases k <;> fin_cases i <;>
      simp [quadraticPlantHorizon2Plan_def] <;> norm_num
  · intro k i; rw [inv_one, hrow0 i, quadNorm_zero]; fin_cases k <;> fin_cases i <;>
      simp [quadraticPlantHorizon2Plan_def, Matrix.mulVec, dotProduct] <;> norm_num
  · intro k i; fin_cases k <;> fin_cases i <;>
      simp [quadraticPlantHorizon2Plan_def, Matrix.mulVec, dotProduct] <;> norm_num
  · intro k i; rw [h1_row i, Matrix.one_mulVec]; fin_cases k <;> fin_cases i <;>
      simp [quadraticPlantHorizon2Plan_def] <;> norm_num
  · simp [quadraticPlantHorizon2Plan_def, quadNorm_zero]
  · simp [quadraticPlantHorizon2Plan_def, Fin.last]
  · intro m; fin_cases m
    have hrt : Real.sqrt ((1 / 2 : ℝ) * (1 / 4) ^ 2 + (1 / 10 : ℝ) ^ 2) ≤ 1 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hx : (![![(1 / 5 : ℝ), 0], ![(1 / 20 : ℝ), 0], ![(1 / 80 : ℝ), 0], ![(1 / 320 : ℝ), 0]]
        (Fin.last 2).castSucc) = ![(1 / 80 : ℝ), 0] := rfl
    have hz : quadraticPlantHorizon2Plan.z (Fin.last 2) = ![(-1 / 40 : ℝ), 0] := rfl
    rw [hx, hz, hx2_norm, hz2_norm]
    simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, Nat.cast_zero, zero_div,
      Real.rpow_zero, one_mul, quadraticPlantHorizon2Plan_def, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  · intro m; fin_cases m
    have hs_le : (1 / 2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) / 2) ≤ 1 := by
      rw [show (((0 + 1 : ℕ) : ℝ) / 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_one.mpr (by norm_num)
    have hx : (![![(1 / 5 : ℝ), 0], ![(1 / 20 : ℝ), 0], ![(1 / 80 : ℝ), 0], ![(1 / 320 : ℝ), 0]]
        (Fin.last 2).castSucc) = ![(1 / 80 : ℝ), 0] := rfl
    have hz : quadraticPlantHorizon2Plan.z (Fin.last 2) = ![(-1 / 40 : ℝ), 0] := rfl
    rw [hx, hz, hx2_norm, hz2_norm]
    simp only [Fin.zero_eta, Fin.succ_zero_eq_one, quadraticPlantHorizon2Plan_def,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith
  · have hx : (![![(1 / 5 : ℝ), 0], ![(1 / 20 : ℝ), 0], ![(1 / 80 : ℝ), 0], ![(1 / 320 : ℝ), 0]]
        (Fin.last 2).castSucc) = ![(1 / 80 : ℝ), 0] := rfl
    have hz : quadraticPlantHorizon2Plan.z (Fin.last 2) = ![(-1 / 40 : ℝ), 0] := rfl
    have hb : quadraticPlantHorizon2Plan.β (Fin.last 2) = 1 / 4 := rfl
    rw [hx, hz, hb, hx2_norm, hz2_norm]; norm_num
  · simp [quadraticPlantHorizon2Plan_def, Fin.last]
  · have hx : (![![(1 / 5 : ℝ), 0], ![(1 / 20 : ℝ), 0], ![(1 / 80 : ℝ), 0], ![(1 / 320 : ℝ), 0]]
        (Fin.last 2).castSucc) = ![(1 / 80 : ℝ), 0] := rfl
    have hz : quadraticPlantHorizon2Plan.z (Fin.last 2) = ![(-1 / 40 : ℝ), 0] := rfl
    have hl : quadraticPlantHorizon2Plan.l (Fin.last 2) = 10 := rfl
    rw [hx, hz, hl, hx2_norm, hz2_norm]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [termCostSeqSq_def, Fin.sum_univ_two]
    have hs_le : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hp_le : (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 3 / 4 := by
      rwa [← Real.sqrt_eq_rpow]
    have hp_nn : 0 ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    have hg_le : termGamma (1 / 2) ≤ 2 := by
      rw [termGamma_def]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hden : 1 / 4 ≤ 1 - Real.sqrt (1 / 2 : ℝ) := by linarith
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hden
      linarith
    have hg_nn : 0 ≤ termGamma (1 / 2) := by rw [termGamma_def]; exact Real.sqrt_nonneg _
    simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, Nat.cast_zero, zero_div, Real.rpow_zero,
      one_mul, Fin.val_one, lt_self_iff_false, Nat.cast_one, quadraticPlantHorizon2Plan_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hprod : termGamma (1 / 2) * ((1 / 2 : ℝ) ^ ((1 : ℝ) / 2) * (1 / 80 + 1 / 40) + 1 / 2) ≤
        2 := by nlinarith
    have hprod_nn : 0 ≤
        termGamma (1 / 2) * ((1 / 2 : ℝ) ^ ((1 : ℝ) / 2) * (1 / 80 + 1 / 40) + 1 / 2) :=
      mul_nonneg hg_nn (by positivity)
    nlinarith [pow_le_pow_left₀ hprod_nn hprod 2]

/-- Concrete non-degenerate two-state, one-input, one-parameter quadratic nonlinear benchmark
instantiation witnessing joint satisfiability of all terminal controller LMI, contraction rate,
feasibility, terminal set, terminal horizon, nominal rollout, and `N = 2` `SubproblemFeasible`
hypotheses. -/
theorem quadraticPlant_joint_nonvacuity :
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : Matrix (Fin 1) (Fin 2) ℝ := 0
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let Bhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
    let Ahat_0 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 8 : ℝ) • 1
    let Ahat_1 : Matrix (Fin 2) (Fin 2) ℝ := (3 / 8 : ℝ) • 1
    let w : Fin 2 → ℝ := ![(1 / 20 : ℝ), 0]
    let σ : ℝ := 1 / 10
    let rhoHat : ℝ := 1
    let Nhat : ℕ := 1
    let xp : Fin 2 → ℝ := ![(1 / 5 : ℝ), 0]
    let x0 : Fin 4 → Fin 2 → ℝ :=
      ![![(1 / 5 : ℝ), 0], ![(1 / 20 : ℝ), 0], ![(1 / 80 : ℝ), 0], ![(1 / 320 : ℝ), 0]]
    let v0 : Fin 3 → Fin 1 → ℝ := 0
    V.PosDef ∧ Q.PosDef ∧ R.PosDef ∧ (V - augStateCost Q R K).PosSemidef ∧
      (terminalCostLMI S 0 (σ ^ 2) Ahat_0 Bhat w Q⁻¹ R⁻¹).PosSemidef ∧
      (terminalCostLMI S 0 (σ ^ 2) Ahat_1 Bhat w Q⁻¹ R⁻¹).PosSemidef ∧
      0 < terminalContractionRate V (augStateCost Q R K) ∧
      terminalContractionRate V (augStateCost Q R K) < 1 ∧
      σ ^ 2 / (1 - terminalContractionRate V (augStateCost Q R K)) < rhoHat ^ 2 ∧
      inTerminalSet (1 / 2) (1 / 10) (1 / 4) (1 / 10) (1 / 2) rhoHat Nhat (1 / 4) 0 0 ∧
      termHorizonCond (1 / 2) (1 / 10) (1 / 4) (1 / 10) (1 / 2) rhoHat Nhat (1 / 4) ∧
      (∀ k : Fin 3, x0 k.succ =
        prestabilizedDynamics
          (quadraticPlantDynamics A Bhat (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0))
          K (x0 k.castSucc) (v0 k) 0) ∧
      SubproblemFeasible xp x0 v0 (fun _ ↦ A) (fun _ ↦ Bhat)
        (fun _ j ↦ if j = (0 : Fin 2) then (-1 / 16 : ℝ) • 1 else (1 / 16 : ℝ) • 1) 0
        (fun k q ↦ zeroOrderError
          (quadraticPlantDynamics A Bhat (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0))
          K (x0 k.castSucc) 0 0 (if q = (0 : Fin 2) then ![(-1 / 20 : ℝ)] else ![(1 / 20 : ℝ)]))
        (fun _ ↦ 1 / 2) 1 ![(2 : ℝ), 2] (Matrix.of ![![(1 : ℝ)], ![-1]]) ![(2 : ℝ), 2]
        (Matrix.of ![![(1 : ℝ)], ![-1]]) ![(2 : ℝ), 2] 1 ![(2 : ℝ), 2]
        V Q R K σ (1 / 2) (1 / 4) (1 / 10) (1 / 2) rhoHat quadraticPlantHorizon2Plan := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  dsimp only
  have hQ : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hVQ : ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      augStateCost ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 2) ℝ)).PosSemidef := by
    have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        augStateCost ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 2) ℝ) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [augStateCost_def] <;> norm_num
    rw [heq]; exact hQ.posSemidef
  refine ⟨Matrix.PosDef.one, hQ, Matrix.PosDef.one, hVQ,
    bench_terminalCostLMI_posDef_vertex (Or.inl rfl),
    bench_terminalCostLMI_posDef_vertex (Or.inr rfl), ?_, ?_, ?_,
    bench_inTerminalSet, bench_termHorizonCond,
    bench_nominal_rollout_horizon2, quadraticPlant_subproblemFeasible_horizon2⟩
  all_goals (rw [bench_terminalContractionRate_eq]; norm_num)

end Papers.arxiv_2501_14670

end
