module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam M Tahir, "Efficient Stabilization of
   Hybrid Coulomb Spacecraft Formations using Control Lyapunov Functions", arXiv:2502.10564,
   https://arxiv.org/abs/2502.10564. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Coulomb Spacecraft Formation Euclidean Carriers and Newton--Coulomb Dynamics

Foundational Euclidean state/input carriers, matrix reshaping and vectorization operators,
Newton--Coulomb multi-spacecraft dynamics, relative coordinates, thrust over-actuation via the
Moore--Penrose right inverse, and relative error state-space equations under standard Lean axioms
for Adam M. Tahir, *Efficient Stabilization of Hybrid Coulomb Spacecraft Formations using Control
Lyapunov Functions* (`arXiv:2502.10564v1`).

## Main declarations

- **Euclidean carriers and matrix operators**: `SpaceVec`, `ChargeVec`, `ThrustIdx`, `ThrustVec`,
  `RelIdx`, `RelVec`, `StateIdx`, `StateVec`, `ChargePairIdx`, `ChargePairVec`,
  `dotProduct_ofLp_self`, `hermitianPart`, `colStack`, `stateStack`, `statePos`, `stateVel`,
  `vecMat`, `outerProd`, `reshapeRow`, `reshapeSymm`, and `mulVec_vecMat_outerProd_eq_quad`.
- **Newton--Coulomb dynamics and relative coordinates**: `coulombConstNominal`, `coulombKernel`,
  `spacecraftAccel`, `spacecraftAccel_neg_charge`, `exists_sign_nonneg_lead_charge`,
  `sum_mass_smul_spacecraftAccel_zero_thrust`, `relativeCoords`, `relPosFromLead`, `relSeparation`,
  `coulombForceMat`, `tildeGC`, `tildeGT`, `relativeAccel_eq_tildeGC_add_tildeGT`.
- **Thrust over-actuation and state-space dynamics**: `tildeGTPseudoInv`,
  `tildeGT_mul_tildeGTPseudoInv`, `norm_tildeGTPseudoInv_mulVec_le`,
  `exists_thrust_of_desired_accel`, `stateMatA`, `stateMatB`, `driftField`, `stateGC`, `stateGT`,
  `hcsfRhs`, `hasDerivAt_errorState`.

## Source correspondence

- Section I.A (Notation) and Section II.D: Euclidean vector/matrix conventions,
  $\mathrm{He}(M)$, $\mathrm{Col}$, $\mathrm{vec}$, $\lfloor a \rceil$, and Lemma 2
  (`mulVec_vecMat_outerProd_eq_quad`).
- Section II.A--II.B: Newton--Coulomb
  equations, relative coordinates, thrust/Coulomb input matrices, Lemma 1
  (`exists_thrust_of_desired_accel`), and relative error state-space dynamics.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_10564

open scoped BigOperators Kronecker Matrix

/-! ## 1. Euclidean Vector Carriers and Matrix Reshaping Operators -/

/-- Ambient Euclidean position, velocity, or force vector in $\mathbb{R}^d$. -/
abbrev SpaceVec (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Vector of spacecraft charges in $\mathbb{R}^{\mathcal{N}}$. -/
abbrev ChargeVec (N : ℕ) := EuclideanSpace ℝ (Fin N)
/-- Index type `Fin N × Fin d` for stacked per-spacecraft vectors in $\mathbb{R}^{d\mathcal{N}}$. -/
abbrev ThrustIdx (N d : ℕ) := Fin N × Fin d
/-- Stacked thrust vector $T = \mathrm{Col}(T_1, \dots, T_{\mathcal{N}}) \in
\mathbb{R}^{d\mathcal{N}}$. -/
abbrev ThrustVec (N d : ℕ) := EuclideanSpace ℝ (ThrustIdx N d)
/-- Index type `Fin (N - 1) × Fin d` for relative coordinates in
$\mathbb{R}^{d(\mathcal{N}-1)}$. -/
abbrev RelIdx (N d : ℕ) := Fin (N - 1) × Fin d
/-- Stacked relative coordinate or acceleration vector in $\mathbb{R}^{d(\mathcal{N}-1)}$. -/
abbrev RelVec (N d : ℕ) := EuclideanSpace ℝ (RelIdx N d)
/-- Disjoint sum index type for stacked relative position error $\xi$ and relative velocity $\nu$
in $\mathbb{R}^{2d(\mathcal{N}-1)}$. -/
abbrev StateIdx (N d : ℕ) := RelIdx N d ⊕ RelIdx N d
/-- Error state vector $\Xi = \mathrm{Col}(\xi, \nu) \in \mathbb{R}^{2d(\mathcal{N}-1)}$. -/
abbrev StateVec (N d : ℕ) := EuclideanSpace ℝ (StateIdx N d)
/-- Column-major index `(j, i)` for $\mathrm{vec}(q q^\top) \in \mathbb{R}^{\mathcal{N}^2}$. -/
abbrev ChargePairIdx (N : ℕ) := Fin N × Fin N
/-- Vectorized charge outer-product carrier in $\mathbb{R}^{\mathcal{N}^2}$. -/
abbrev ChargePairVec (N : ℕ) := EuclideanSpace ℝ (ChargePairIdx N)

/-- Dot product of a real `EuclideanSpace` vector with itself equals its squared norm. -/
theorem dotProduct_ofLp_self {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

/-- Symmetric part $\mathrm{He}(M) = \frac{1}{2}(M + M^\top)$ of a real square matrix. -/
noncomputable def hermitianPart {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)
/-- Definitional expansion of `hermitianPart`. -/
theorem hermitianPart_def {n : Type*} (M : Matrix n n ℝ) :
    hermitianPart M = (1 / 2 : ℝ) • (M + Mᵀ) := rfl
/-- Entrywise formula for `hermitianPart`. -/
@[simp, grind =] theorem hermitianPart_apply {n : Type*} (M : Matrix n n ℝ)
    (i j : n) : hermitianPart M i j = (M i j + M j i) / 2 := by simp [hermitianPart_def]; ring
/-- `hermitianPart M` is symmetric for every square matrix `M`. -/
theorem isSymm_hermitianPart {n : Type*} (M : Matrix n n ℝ) :
    (hermitianPart M).IsSymm := by ext i j; simp [hermitianPart_apply, add_comm]
/-- `hermitianPart` fixes symmetric matrices. -/
theorem hermitianPart_eq_self_of_isSymm {n : Type*} {M : Matrix n n ℝ}
    (hM : M.IsSymm) : hermitianPart M = M := by
  ext i j; have hij : M j i = M i j := hM.apply i j; simp [hermitianPart_apply, hij]
/-- Quadratic forms $x^\top \mathrm{He}(M) x$ and $x^\top M x$ coincide for all $x$. -/
theorem dotProduct_hermitianPart_mulVec {n : Type*} [Fintype n] (x : n → ℝ) (M : Matrix n n ℝ) :
    dotProduct x (hermitianPart M *ᵥ x) = dotProduct x (M *ᵥ x) := by
  have htr : dotProduct x (Mᵀ *ᵥ x) = dotProduct x (M *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  simp [hermitianPart_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    htr]; ring
/-- Trace of $\mathrm{He}(M)$ equals the trace of $M$. -/
@[simp] theorem trace_hermitianPart {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    (hermitianPart M).trace = M.trace := by simp [Matrix.trace]

/-- Column-stacking operator $\mathrm{Col}(v_1, \dots, v_m) \in \mathbb{R}^{md}$. -/
def colStack {m d : ℕ} (v : Fin m → SpaceVec d) : EuclideanSpace ℝ (Fin m × Fin d) :=
  WithLp.toLp 2 fun p ↦ v p.1 p.2
/-- Definitional expansion of `colStack`. -/
theorem colStack_def {m d : ℕ} (v : Fin m → SpaceVec d) :
    colStack v = WithLp.toLp 2 fun p ↦ v p.1 p.2 := rfl
/-- Coordinate access on `colStack`. -/
@[simp, grind =] theorem colStack_apply {m d : ℕ} (v : Fin m → SpaceVec d) (p : Fin m × Fin d) :
    colStack v p = v p.1 p.2 := rfl
/-- Stacking the zero family produces the zero Euclidean vector. -/
@[simp] theorem colStack_zero {m d : ℕ} : colStack (0 : Fin m → SpaceVec d) = 0 := by ext p; simp
/-- `colStack` preserves addition. -/
theorem colStack_add {m d : ℕ} (u v : Fin m → SpaceVec d) :
    colStack (u + v) = colStack u + colStack v := by ext p; simp
/-- `colStack` preserves subtraction. -/
theorem colStack_sub {m d : ℕ} (u v : Fin m → SpaceVec d) :
    colStack (u - v) = colStack u - colStack v := by ext p; simp
/-- `colStack` preserves scalar multiplication. -/
theorem colStack_smul {m d : ℕ} (c : ℝ) (v : Fin m → SpaceVec d) :
    colStack (c • v) = c • colStack v := by ext p; simp
/-- Squared norm of `colStack v` equals the sum of squared norms of its component vectors. -/
theorem norm_sq_colStack {m d : ℕ} (v : Fin m → SpaceVec d) :
    ‖colStack v‖ ^ 2 = ∑ i : Fin m, ‖v i‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
/-- Time derivative of a stacked vector family `colStack (v ·)`. -/
theorem hasDerivAt_colStack {m d : ℕ} {v : ℝ → Fin m → SpaceVec d} {v' : Fin m → SpaceVec d}
    {t : ℝ} (hv : ∀ i : Fin m, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    HasDerivAt (fun s ↦ colStack (v s)) (colStack v') t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s ↦ (colStack (v s)).ofLp)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (colStack v').ofLp) t := by
    refine hasFDerivAt_pi'' fun p ↦ ?_
    have hp := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin d ↦ ℝ) 2
      (v t p.1) p.2).comp_hasDerivAt t (hv p.1)
    exact hasDerivAt_iff_hasFDerivAt.mp hp
  have hcomp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin m × Fin d ↦ ℝ) 2
    (colStack (v t)).ofLp).comp t hpi
  refine hcomp.congr_fderiv ?_
  ext h
  simp

/-- Stacking operator $\Xi = \mathrm{Col}(\xi, \nu) \in \mathbb{R}^{2d(\mathcal{N}-1)}$. -/
def stateStack {N d : ℕ} (ξ ν : RelVec N d) : StateVec N d :=
  WithLp.toLp 2 (Sum.elim ξ.ofLp ν.ofLp)
/-- Relative position error component $\xi$ of an error state $\Xi$. -/
def statePos {N d : ℕ} (Ξ : StateVec N d) : RelVec N d := WithLp.toLp 2 fun r ↦ Ξ (Sum.inl r)
/-- Relative velocity component $\nu$ of an error state $\Xi$. -/
def stateVel {N d : ℕ} (Ξ : StateVec N d) : RelVec N d := WithLp.toLp 2 fun r ↦ Ξ (Sum.inr r)
/-- Definitional expansion of `stateStack`. -/
theorem stateStack_def {N d : ℕ} (ξ ν : RelVec N d) :
    stateStack ξ ν = WithLp.toLp 2 (Sum.elim ξ.ofLp ν.ofLp) := rfl
/-- Definitional expansion of `statePos`. -/
theorem statePos_def {N d : ℕ} (Ξ : StateVec N d) :
    statePos Ξ = WithLp.toLp 2 fun r ↦ Ξ (Sum.inl r) := rfl
/-- Definitional expansion of `stateVel`. -/
theorem stateVel_def {N d : ℕ} (Ξ : StateVec N d) :
    stateVel Ξ = WithLp.toLp 2 fun r ↦ Ξ (Sum.inr r) := rfl
/-- Left-block coordinate evaluation of `stateStack`. -/
@[simp, grind =] theorem stateStack_inl {N d : ℕ} (ξ ν : RelVec N d) (r : RelIdx N d) :
    stateStack ξ ν (Sum.inl r) = ξ r := rfl
/-- Right-block coordinate evaluation of `stateStack`. -/
@[simp, grind =] theorem stateStack_inr {N d : ℕ} (ξ ν : RelVec N d) (r : RelIdx N d) :
    stateStack ξ ν (Sum.inr r) = ν r := rfl
/-- Coordinate evaluation of `statePos`. -/
@[simp, grind =] theorem statePos_apply {N d : ℕ} (Ξ : StateVec N d) (r : RelIdx N d) :
    statePos Ξ r = Ξ (Sum.inl r) := rfl
/-- Coordinate evaluation of `stateVel`. -/
@[simp, grind =] theorem stateVel_apply {N d : ℕ} (Ξ : StateVec N d) (r : RelIdx N d) :
    stateVel Ξ r = Ξ (Sum.inr r) := rfl
/-- Extracting `statePos` from `stateStack ξ ν` returns `ξ`. -/
@[simp] theorem statePos_stateStack {N d : ℕ} (ξ ν : RelVec N d) :
    statePos (stateStack ξ ν) = ξ := by ext r; simp
/-- Extracting `stateVel` from `stateStack ξ ν` returns `ν`. -/
@[simp] theorem stateVel_stateStack {N d : ℕ} (ξ ν : RelVec N d) :
    stateVel (stateStack ξ ν) = ν := by ext r; simp
/-- Any state vector `Ξ` reconstructs from `statePos Ξ` and `stateVel Ξ`. -/
@[simp] theorem stateStack_statePos_stateVel {N d : ℕ} (Ξ : StateVec N d) :
    stateStack (statePos Ξ) (stateVel Ξ) = Ξ := by ext (r | r) <;> simp
/-- Stacking zero position and velocity produces the zero state vector. -/
@[simp] theorem stateStack_zero {N d : ℕ} : stateStack (0 : RelVec N d) 0 = 0 := by
  ext (r | r) <;> simp
/-- `stateStack` preserves componentwise addition. -/
theorem stateStack_add {N d : ℕ} (ξ₁ ν₁ ξ₂ ν₂ : RelVec N d) :
    stateStack (ξ₁ + ξ₂) (ν₁ + ν₂) = stateStack ξ₁ ν₁ + stateStack ξ₂ ν₂ := by
  ext (r | r) <;> simp
/-- `stateStack` preserves componentwise subtraction. -/
theorem stateStack_sub {N d : ℕ} (ξ₁ ν₁ ξ₂ ν₂ : RelVec N d) :
    stateStack (ξ₁ - ξ₂) (ν₁ - ν₂) = stateStack ξ₁ ν₁ - stateStack ξ₂ ν₂ := by
  ext (r | r) <;> simp
/-- `stateStack` commutes with scalar multiplication. -/
theorem stateStack_smul {N d : ℕ} (c : ℝ) (ξ ν : RelVec N d) :
    stateStack (c • ξ) (c • ν) = c • stateStack ξ ν := by ext (r | r) <;> simp
/-- `stateStack ξ ν = 0` holds if and only if both `ξ = 0` and `ν = 0`. -/
@[simp, grind =] theorem stateStack_eq_zero_iff {N d : ℕ} {ξ ν : RelVec N d} :
    stateStack ξ ν = 0 ↔ ξ = 0 ∧ ν = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hξ, hν⟩ ↦ by simp [hξ, hν]⟩
  exact ⟨by rw [← statePos_stateStack ξ ν, h]; ext r; simp,
    by rw [← stateVel_stateStack ξ ν, h]; ext r; simp⟩
/-- Squared norm of `stateStack ξ ν` equals `‖ξ‖ ^ 2 + ‖ν‖ ^ 2`. -/
theorem norm_sq_stateStack {N d : ℕ} (ξ ν : RelVec N d) :
    ‖stateStack ξ ν‖ ^ 2 = ‖ξ‖ ^ 2 + ‖ν‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
/-- Time derivative of a stacked state trajectory `stateStack (ξ ·) (ν ·)`. -/
theorem hasDerivAt_stateStack {N d : ℕ} {ξ ν : ℝ → RelVec N d} {ξ' ν' : RelVec N d} {t : ℝ}
    (hξ : HasDerivAt ξ ξ' t) (hν : HasDerivAt ν ν' t) :
    HasDerivAt (fun s ↦ stateStack (ξ s) (ν s)) (stateStack ξ' ν') t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s ↦ (stateStack (ξ s) (ν s)).ofLp)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (stateStack ξ' ν').ofLp) t := by
    refine hasFDerivAt_pi'' fun p ↦ hasDerivAt_iff_hasFDerivAt.mp ?_
    rcases p with r | r
    · exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : RelIdx N d ↦ ℝ) 2
        (ξ t) r).comp_hasDerivAt t hξ
    · exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : RelIdx N d ↦ ℝ) 2
        (ν t) r).comp_hasDerivAt t hν
  have hcomp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : StateIdx N d ↦ ℝ) 2
    (stateStack (ξ t) (ν t)).ofLp).comp t hpi
  refine hcomp.congr_fderiv ?_
  ext h
  simp

/-- Column-major vectorization operator $\mathrm{vec}(M) \in \mathbb{R}^{nm}$. -/
def vecMat {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 fun p ↦ M p.2 p.1
/-- Definitional expansion of `vecMat`. -/
theorem vecMat_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    vecMat M = WithLp.toLp 2 fun p ↦ M p.2 p.1 := rfl
/-- Entry `(j, i)` of `vecMat M` is the `(i, j)` matrix entry of `M`. -/
@[simp, grind =] theorem vecMat_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (p : Fin m × Fin n) :
    vecMat M p = M p.2 p.1 := rfl

/-- Rank-one outer product matrix $x x^\top \in \mathbb{R}^{n \times n}$. -/
def outerProd {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x i * x j
/-- Definitional expansion of `outerProd`. -/
theorem outerProd_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    outerProd x = Matrix.of fun i j ↦ x i * x j := rfl
/-- Entry `(i, j)` of `outerProd x` is `x i * x j`. -/
@[simp, grind =] theorem outerProd_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    outerProd x i j = x i * x j := rfl
/-- Sign-reversal symmetry $(-x)(-x)^\top = x x^\top$ of the outer product. -/
@[simp] theorem outerProd_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    outerProd (-x) = outerProd x := by ext i j; simp
/-- Outer product of the zero vector is the zero matrix. -/
@[simp] theorem outerProd_zero {n : ℕ} : outerProd (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i j; simp
/-- `outerProd x` is symmetric for every `x`. -/
theorem isSymm_outerProd {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (outerProd x).IsSymm := by ext i j; simp [mul_comm]

/-- Reshaping of a $1 \times n^2$ row vector into an $n \times n$ matrix row by row. -/
def reshapeRow {n : ℕ} (a : Matrix Unit (Fin n × Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ a () (i, j)
/-- Symmetric reshaping operator $\lfloor a \rceil = \mathrm{He}(\mathrm{reshapeRow}(a))$. -/
noncomputable def reshapeSymm {n : ℕ} (a : Matrix Unit (Fin n × Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := hermitianPart (reshapeRow a)
/-- Definitional expansion of `reshapeSymm`. -/
theorem reshapeSymm_def {n : ℕ} (a : Matrix Unit (Fin n × Fin n) ℝ) :
    reshapeSymm a = hermitianPart (reshapeRow a) := rfl
/-- Entrywise formula for $\lfloor a \rceil$. -/
@[simp, grind =] theorem reshapeSymm_apply {n : ℕ} (a : Matrix Unit (Fin n × Fin n) ℝ)
    (i j : Fin n) : reshapeSymm a i j = (a () (i, j) + a () (j, i)) / 2 := by
  simp [reshapeSymm_def, reshapeRow]
/-- Diagonal entries of $\lfloor a \rceil$ are `a () (i, i)`. -/
theorem reshapeSymm_diag {n : ℕ} (a : Matrix Unit (Fin n × Fin n) ℝ) (i : Fin n) :
    reshapeSymm a i i = a () (i, i) := by simp
/-- $\lfloor a \rceil$ is symmetric. -/
theorem isSymm_reshapeSymm {n : ℕ} (a : Matrix Unit (Fin n × Fin n) ℝ) :
    (reshapeSymm a).IsSymm := isSymm_hermitianPart (reshapeRow a)
/-- Symmetric reshape of the zero row vector is the zero matrix. -/
@[simp] theorem reshapeSymm_zero {n : ℕ} :
    reshapeSymm (0 : Matrix Unit (Fin n × Fin n) ℝ) = 0 := by ext i j; simp
/-- `reshapeSymm` distributes over addition. -/
theorem reshapeSymm_add {n : ℕ} (a b : Matrix Unit (Fin n × Fin n) ℝ) :
    reshapeSymm (a + b) = reshapeSymm a + reshapeSymm b := by ext i j; simp; ring
/-- `reshapeSymm` commutes with scalar multiplication. -/
theorem reshapeSymm_smul {n : ℕ} (c : ℝ) (a : Matrix Unit (Fin n × Fin n) ℝ) :
    reshapeSymm (c • a) = c • reshapeSymm a := by ext i j; simp; ring
/-- Quadratic reshaping identity $a\,\mathrm{vec}(x x^\top) = x^\top \lfloor a \rceil x$. -/
theorem mulVec_vecMat_outerProd_eq_quad {n : ℕ} (a : Matrix Unit (Fin n × Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (a *ᵥ (vecMat (outerProd x)).ofLp) () = dotProduct x.ofLp (reshapeSymm a *ᵥ x.ofLp) := by
  rw [reshapeSymm_def, dotProduct_hermitianPart_mulVec]
  suffices h : ∑ i : Fin n, ∑ j : Fin n, a () (i, j) * (x j * x i) =
      ∑ i : Fin n, x i * ∑ j : Fin n, a () (i, j) * x j by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, reshapeRow] using h
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ## 2. HCSF Newton--Coulomb Dynamics, Relative Coordinates, and Over-Actuation -/

/-- Nominal Coulomb constant $\kappa_c = 8.99 \times 10^9\ \mathrm{N\,m^2/C^2}$. -/
def coulombConstNominal : ℝ := 8.99e9

/-- Inverse-square directional kernel $r / \|r\|^3$ appearing in Coulomb's law. -/
noncomputable def coulombKernel {d : ℕ} (r : SpaceVec d) : SpaceVec d := (‖r‖ ^ 3)⁻¹ • r
/-- Coordinate formula for `coulombKernel`. -/
@[simp, grind =] theorem coulombKernel_apply {d : ℕ} (r : SpaceVec d) (c : Fin d) :
    coulombKernel r c = (‖r‖ ^ 3)⁻¹ * r c := rfl
/-- `coulombKernel` vanishes at the origin by totalization of `0⁻¹`. -/
@[simp] theorem coulombKernel_zero {d : ℕ} : coulombKernel (0 : SpaceVec d) = 0 := by
  simp [coulombKernel]
/-- Odd symmetry $K(-r) = -K(r)$ of the Coulomb kernel. -/
@[simp] theorem coulombKernel_neg {d : ℕ} (r : SpaceVec d) :
    coulombKernel (-r) = -coulombKernel r := by simp [coulombKernel]
/-- Inverse-square magnitude $\|K(r)\| = \|r\|^{-2}$ for any nonzero separation $r \ne 0$. -/
theorem norm_coulombKernel_of_ne_zero {d : ℕ} {r : SpaceVec d} (hr : r ≠ 0) :
    ‖coulombKernel r‖ = (‖r‖ ^ 2)⁻¹ := by
  have hnr : 0 < ‖r‖ := norm_pos_iff.mpr hr
  rw [coulombKernel, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [hnr.ne']

/-- Inertial acceleration $\ddot{x}_i$ of spacecraft $i$ under Coulomb forces and thrust $T_i$. -/
noncomputable def spacecraftAccel {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ)
    (x : Fin N → SpaceVec d) (q : ChargeVec N) (T : Fin N → SpaceVec d) (i : Fin N) :
    SpaceVec d :=
  ∑ j ∈ Finset.univ.erase i, ((κ_c / m i) * (q i * q j)) • coulombKernel (x i - x j) +
    (m i)⁻¹ • T i
/-- Definitional expansion of `spacecraftAccel`. -/
theorem spacecraftAccel_def {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ) (x : Fin N → SpaceVec d)
    (q : ChargeVec N) (T : Fin N → SpaceVec d) (i : Fin N) :
    spacecraftAccel m κ_c x q T i =
      ∑ j ∈ Finset.univ.erase i, ((κ_c / m i) * (q i * q j)) • coulombKernel (x i - x j) +
        (m i)⁻¹ • T i := rfl
/-- Simultaneous sign reversal $q \mapsto -q$ leaves all spacecraft accelerations unchanged. -/
@[simp] theorem spacecraftAccel_neg_charge {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ)
    (x : Fin N → SpaceVec d) (q : ChargeVec N) (T : Fin N → SpaceVec d) (i : Fin N) :
    spacecraftAccel m κ_c x (-q) T i = spacecraftAccel m κ_c x q T i := by
  simp [spacecraftAccel_def]
/-- Global sign choice $s \in \{1, -1\}$ making the lead charge $q_1 \ge 0$ without altering any
spacecraft acceleration. -/
theorem exists_sign_nonneg_lead_charge {N d : ℕ} (hN : 0 < N) (m : Fin N → ℝ) (κ_c : ℝ)
    (x : Fin N → SpaceVec d) (q : ChargeVec N) (T : Fin N → SpaceVec d) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ (s • q) ⟨0, hN⟩ ∧
      ∀ i : Fin N, spacecraftAccel m κ_c x (s • q) T i = spacecraftAccel m κ_c x q T i := by
  by_cases hq : 0 ≤ q ⟨0, hN⟩
  · exact ⟨1, Or.inl rfl, by simpa using hq, fun i ↦ by simp⟩
  · refine ⟨-1, Or.inr rfl, ?_, fun i ↦ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]; linarith
    · simp

/-- Action-reaction conservation: under zero thrust, $\sum_i m_i \ddot{x}_i = 0$. -/
theorem sum_mass_smul_spacecraftAccel_zero_thrust {N d : ℕ} {m : Fin N → ℝ}
    (hm : ∀ i, m i ≠ 0) (κ_c : ℝ) (x : Fin N → SpaceVec d) (q : ChargeVec N) :
    ∑ i : Fin N, m i • spacecraftAccel m κ_c x q 0 i = 0 := by
  have hterm : ∀ i : Fin N, m i • spacecraftAccel m κ_c x q 0 i =
      ∑ j : Fin N, (κ_c * (q i * q j)) • coulombKernel (x i - x j) := by
    intro i; have hmi := hm i
    rw [spacecraftAccel_def, Pi.zero_apply, smul_zero, add_zero, Finset.smul_sum,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (κ_c * (q i * q j)) • coulombKernel (x i - x j))
        (Finset.mem_univ i)]
    simp only [sub_self, coulombKernel_zero, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]; congr 1; field_simp [hmi]
  simp_rw [hterm]
  let S := ∑ i : Fin N, ∑ j : Fin N, (κ_c * (q i * q j)) • coulombKernel (x i - x j)
  change S = 0
  have hanti : S = -S := calc
    S = ∑ j : Fin N, ∑ i : Fin N, (κ_c * (q i * q j)) • coulombKernel (x i - x j) :=
      Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j : Fin N, -((κ_c * (q i * q j)) • coulombKernel (x i - x j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hneg : x j - x i = -(x i - x j) := by abel
      rw [hneg, coulombKernel_neg, smul_neg]; congr 2; ring
    _ = -S := by simp [S, Finset.sum_neg_distrib]
  ext c
  have hc : S c = -S c := by simpa [PiLp.neg_apply] using congrArg (fun v : SpaceVec d ↦ v c) hanti
  simp only [PiLp.zero_apply]; linarith

/-- Stacked relative coordinates $\tilde{\xi} = \mathrm{Col}(x_2 - x_1, \dots, x_{\mathcal{N}} -
x_1) \in \mathbb{R}^{d(\mathcal{N}-1)}$. -/
def relativeCoords {N d : ℕ} (x : Fin N → SpaceVec d) : RelVec N d :=
  colStack fun i : Fin (N - 1) ↦ x ⟨i.1 + 1, by have := i.isLt; omega⟩ -
    x ⟨0, by have := i.isLt; omega⟩
/-- Definitional expansion of `relativeCoords`. -/
theorem relativeCoords_def {N d : ℕ} (x : Fin N → SpaceVec d) :
    relativeCoords x = colStack fun i : Fin (N - 1) ↦
      x ⟨i.1 + 1, by have := i.isLt; omega⟩ - x ⟨0, by have := i.isLt; omega⟩ := rfl
/-- Coordinate evaluation of `relativeCoords`. -/
@[simp, grind =] theorem relativeCoords_apply {N d : ℕ} (x : Fin N → SpaceVec d) (p : RelIdx N d) :
    relativeCoords x p =
      x ⟨p.1.1 + 1, by have := p.1.isLt; omega⟩ p.2 -
        x ⟨0, by have := p.1.isLt; omega⟩ p.2 := rfl
/-- Time derivative of relative coordinates along differentiable trajectories. -/
theorem hasDerivAt_relativeCoords {N d : ℕ} {x v : ℝ → Fin N → SpaceVec d} {t : ℝ}
    (hx : ∀ i : Fin N, HasDerivAt (fun s ↦ x s i) (v t i) t) :
    HasDerivAt (fun s ↦ relativeCoords (x s)) (relativeCoords (v t)) t :=
  hasDerivAt_colStack fun i ↦
    (hx ⟨i.1 + 1, by have := i.isLt; omega⟩).sub (hx ⟨0, by have := i.isLt; omega⟩)

/-- Position $x_i - x_1$ of spacecraft $i$ relative to the lead spacecraft. -/
def relPosFromLead {N d : ℕ} (ξ_tilde : RelVec N d) (i : Fin N) : SpaceVec d :=
  if _h : i.1 = 0 then 0 else WithLp.toLp 2 fun c ↦ ξ_tilde (⟨i.1 - 1, by omega⟩, c)
/-- Lead spacecraft `⟨0, hN⟩` has zero offset from itself. -/
@[simp, grind =] theorem relPosFromLead_zero {N d : ℕ} (hN : 0 < N) (ξ_tilde : RelVec N d) :
    relPosFromLead ξ_tilde ⟨0, hN⟩ = 0 := by simp [relPosFromLead]
/-- Lead spacecraft `0 : Fin (N + 1)` has zero offset from itself. -/
@[simp] theorem relPosFromLead_zero_fin {N d : ℕ} (ξ_tilde : RelVec (N + 1) d) :
    relPosFromLead ξ_tilde 0 = 0 := by simp [relPosFromLead]
/-- Follower spacecraft `i.1 + 1` recovers slice `i` of `ξ_tilde`. -/
@[simp, grind =] theorem relPosFromLead_succ {N d : ℕ} (ξ_tilde : RelVec N d) (i : Fin (N - 1)) :
    relPosFromLead ξ_tilde ⟨i.1 + 1, by have := i.isLt; omega⟩ =
      WithLp.toLp 2 fun c ↦ ξ_tilde (i, c) := by simp [relPosFromLead]
/-- `relPosFromLead` recovers `x i - x 0` from `relativeCoords x`. -/
@[simp, grind =] theorem relPosFromLead_relativeCoords {N d : ℕ} (x : Fin N → SpaceVec d)
    (i : Fin N) :
    relPosFromLead (relativeCoords x) i =
      x i - x ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, hN⟩ := Fin.ext hi; subst hi0; simp [relPosFromLead]
  · have hiN : i.1 < N := i.isLt
    have h1 : 0 < i.1 := Nat.pos_of_ne_zero hi
    let r : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
    have hidx : (⟨r.1 + 1, by have := r.isLt; omega⟩ : Fin N) = i := Fin.ext (by simp [r]; omega)
    have h0 : (⟨0, by have := r.isLt; omega⟩ : Fin N) = ⟨0, hN⟩ := rfl
    ext c
    have hlhs : relPosFromLead (relativeCoords x) i c = relativeCoords x (r, c) := by
      simp [relPosFromLead, hi, r]
    rw [hlhs, relativeCoords_apply, hidx, h0, PiLp.sub_apply]

/-- Pairwise separation vector $x_i - x_j$ reconstructed from $\tilde{\xi}$. -/
def relSeparation {N d : ℕ} (ξ_tilde : RelVec N d) (i j : Fin N) : SpaceVec d :=
  relPosFromLead ξ_tilde i - relPosFromLead ξ_tilde j
/-- Definitional expansion of `relSeparation`. -/
theorem relSeparation_def {N d : ℕ} (ξ_tilde : RelVec N d) (i j : Fin N) :
    relSeparation ξ_tilde i j = relPosFromLead ξ_tilde i - relPosFromLead ξ_tilde j := rfl
/-- Self-separation is zero. -/
@[simp] theorem relSeparation_self {N d : ℕ} (ξ_tilde : RelVec N d) (i : Fin N) :
    relSeparation ξ_tilde i i = 0 := by simp [relSeparation_def]
/-- Skew-symmetry of pairwise relative separations. -/
theorem relSeparation_anticomm {N d : ℕ} (ξ_tilde : RelVec N d) (i j : Fin N) :
    relSeparation ξ_tilde j i = -relSeparation ξ_tilde i j := by
  simp [relSeparation_def, neg_sub]
/-- `relSeparation` recovers exact inertial differences `x i - x j` from `relativeCoords x`. -/
@[simp, grind =] theorem relSeparation_relativeCoords {N d : ℕ} (x : Fin N → SpaceVec d)
    (i j : Fin N) : relSeparation (relativeCoords x) i j = x i - x j := by
  rw [relSeparation_def, relPosFromLead_relativeCoords, relPosFromLead_relativeCoords]; abel

/-- Relative thrust input matrix $\tilde{g}_T \in \mathbb{R}^{d(\mathcal{N}-1) \times
d\mathcal{N}}$. -/
noncomputable def tildeGT {N d : ℕ} (m : Fin N → ℝ) : Matrix (RelIdx N d) (ThrustIdx N d) ℝ :=
  Matrix.of fun r p ↦ if r.2 = p.2 then
    if p.1.1 = r.1.1 + 1 then (m p.1)⁻¹ else if p.1.1 = 0 then -(m p.1)⁻¹ else 0 else 0
/-- Definitional expansion of `tildeGT`. -/
theorem tildeGT_def {N d : ℕ} (m : Fin N → ℝ) : tildeGT (d := d) m = Matrix.of fun r p ↦
    if r.2 = p.2 then
      if p.1.1 = r.1.1 + 1 then (m p.1)⁻¹ else if p.1.1 = 0 then -(m p.1)⁻¹ else 0 else 0 := rfl
/-- Entrywise formula for `tildeGT`. -/
@[simp, grind =] theorem tildeGT_apply {N d : ℕ} (m : Fin N → ℝ) (r : RelIdx N d)
    (p : ThrustIdx N d) : tildeGT m r p = if r.2 = p.2 then
      if p.1.1 = r.1.1 + 1 then (m p.1)⁻¹ else if p.1.1 = 0 then -(m p.1)⁻¹ else 0 else 0 := rfl
/-- Action of `tildeGT m` on `colStack T` computes relative accelerations. -/
@[simp, grind =] theorem tildeGT_mulVec_colStack {N d : ℕ} (m : Fin N → ℝ)
    (T : Fin N → SpaceVec d) : WithLp.toLp 2 (tildeGT m *ᵥ (colStack T).ofLp) =
      colStack fun i : Fin (N - 1) ↦
        (m ⟨i.1 + 1, by have := i.isLt; omega⟩)⁻¹ • T ⟨i.1 + 1, by have := i.isLt; omega⟩ -
          (m ⟨0, by have := i.isLt; omega⟩)⁻¹ • T ⟨0, by have := i.isLt; omega⟩ := by
  ext ⟨i, c⟩
  simp only [colStack_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change (tildeGT m *ᵥ (colStack T).ofLp) (i, c) = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ k : Fin N, ∑ c' : Fin d, tildeGT m (i, c) (k, c') * T k c' =
      (if k.1 = i.1 + 1 then (m k)⁻¹ else if k.1 = 0 then -(m k)⁻¹ else 0) * T k c := by
    intro k; rw [Finset.sum_eq_single c]
    · simp only [tildeGT_apply, ↓reduceIte]
    · intro c' _ hc'; simp [tildeGT_apply, Ne.symm hc']
    · intro hc; exact False.elim (hc (Finset.mem_univ c))
  have hinner' : ∑ k : Fin N, ∑ c' : Fin d, tildeGT m (i, c) (k, c') * (colStack T).ofLp (k, c') =
      ∑ k : Fin N, (if k.1 = i.1 + 1 then (m k)⁻¹ else if k.1 = 0 then -(m k)⁻¹ else 0) * T k c :=
    Finset.sum_congr rfl fun k _ ↦ hinner k
  rw [hinner']
  let i0 : Fin N := ⟨0, by have := i.isLt; omega⟩
  let i1 : Fin N := ⟨i.1 + 1, by have := i.isLt; omega⟩
  have hne01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1),
    ← Finset.add_sum_erase (Finset.univ.erase i1) _
      (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ i0⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i1).erase i0,
      (if k.1 = i.1 + 1 then (m k)⁻¹ else if k.1 = 0 then -(m k)⁻¹ else 0) * T k c = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
    have hk1 : k.1 ≠ i.1 + 1 := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
    rw [ite_eq_right (fun h ↦ False.elim (hk1 h)), ite_eq_right (fun h ↦ False.elim (hk0 h)),
      zero_mul]
  rw [hrest, add_zero]
  have h1eq : i1.1 = i.1 + 1 := rfl
  have h0ne : i0.1 ≠ i.1 + 1 := by simp [i0]
  have h0eq : i0.1 = 0 := rfl
  rw [ite_eq_left h1eq, ite_eq_right (fun h ↦ False.elim (h0ne h)), ite_eq_left h0eq]
  ring

/-- Lead/follower equivalence on thrust indices for `0 < N`. -/
def thrustBlockEquiv {N d : ℕ} (hN : 0 < N) : (Unit × Fin d) ⊕ RelIdx N d ≃ ThrustIdx N d where
  toFun
    | Sum.inl (_, c) => (⟨0, hN⟩, c)
    | Sum.inr (i, c) => (⟨i.1 + 1, by have := i.isLt; omega⟩, c)
  invFun p := if _hp : p.1.1 = 0 then Sum.inl ((), p.2)
    else Sum.inr (⟨p.1.1 - 1, by omega⟩, p.2)
  left_inv
    | Sum.inl ((), c) => by simp
    | Sum.inr (i, c) => by simp
  right_inv p := by
    rcases p with ⟨k, c⟩; by_cases hk : k.1 = 0
    · have hk0 : k = ⟨0, hN⟩ := Fin.ext hk; subst hk0; simp
    · simp only [hk, dite_false]
      apply Prod.ext
      · exact Fin.ext (by simp; omega)
      · rfl

/-- Kronecker-block decomposition $\tilde{g}_T = [-m_1^{-1} \mathbf{1}_{\mathcal{N}-1} \otimes I_d,
\ m_{2:\mathcal{N}}^{-1} \otimes I_d]$. -/
theorem tildeGT_submatrix_thrustBlockEquiv {N d : ℕ} (hN : 0 < N) (m : Fin N → ℝ) :
    (tildeGT (d := d) m).submatrix id (thrustBlockEquiv hN) =
      Matrix.fromCols
        ((Matrix.of fun (_ : Fin (N - 1)) (_ : Unit) ↦ -(m ⟨0, hN⟩)⁻¹) ⊗ₖ (1 : Matrix (Fin d)
          (Fin d) ℝ))
        ((Matrix.diagonal fun i : Fin (N - 1) ↦ (m ⟨i.1 + 1, by omega⟩)⁻¹) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  ext ⟨i, c⟩ (⟨⟨⟩, c'⟩ | ⟨j, c'⟩)
  · by_cases hcc : c = c'
    · subst hcc; simp [thrustBlockEquiv, tildeGT_apply]
    · simp [thrustBlockEquiv, tildeGT_apply, hcc]
  · by_cases hcc : c = c'
    · subst hcc; by_cases hij : j = i
      · subst hij; simp [thrustBlockEquiv, tildeGT_apply]
      · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h.symm)
        have hval : j.1 + 1 ≠ i.1 + 1 := fun h ↦ hij' (by omega)
        simp only [Matrix.submatrix_apply, id_eq, thrustBlockEquiv, Equiv.coe_fn_mk,
          tildeGT_apply, ↓reduceIte, Matrix.fromCols_apply_inr, Matrix.kroneckerMap_apply,
          Matrix.diagonal_apply, Matrix.one_apply_eq, mul_one]
        rw [ite_eq_right (fun h ↦ False.elim (hval h)),
          ite_eq_right (fun h ↦ False.elim (Nat.succ_ne_zero _ h)),
          ite_eq_right (fun h ↦ hij h.symm)]
    · simp [thrustBlockEquiv, tildeGT_apply, hcc]

/-- Stacked per-spacecraft Coulomb force matrix $F_C(\tilde{\xi})$. -/
noncomputable def coulombForceMat {N d : ℕ} (κ_c : ℝ) (ξ_tilde : RelVec N d) :
    Matrix (ThrustIdx N d) (ChargePairIdx N) ℝ :=
  Matrix.of fun p pair ↦ if p.1 = pair.2 ∧ pair.2 ≠ pair.1 then
    κ_c * coulombKernel (relSeparation ξ_tilde pair.2 pair.1) p.2 else 0
/-- Entrywise formula for `coulombForceMat`. -/
@[simp, grind =] theorem coulombForceMat_apply {N d : ℕ} (κ_c : ℝ) (ξ_tilde : RelVec N d)
    (p : ThrustIdx N d) (pair : ChargePairIdx N) :
    coulombForceMat κ_c ξ_tilde p pair = if p.1 = pair.2 ∧ pair.2 ≠ pair.1 then
      κ_c * coulombKernel (relSeparation ξ_tilde pair.2 pair.1) p.2 else 0 := rfl
/-- Action of `coulombForceMat` on $\mathrm{vec}(q q^\top)$ yields stacked Coulomb forces. -/
theorem coulombForceMat_mulVec_vecMat_outerProd {N d : ℕ} (κ_c : ℝ) (ξ_tilde : RelVec N d)
    (q : ChargeVec N) :
    WithLp.toLp 2 (coulombForceMat κ_c ξ_tilde *ᵥ (vecMat (outerProd q)).ofLp) =
      colStack fun i : Fin N ↦ ∑ j ∈ Finset.univ.erase i,
        (κ_c * (q i * q j)) • coulombKernel (relSeparation ξ_tilde i j) := by
  ext ⟨i, c⟩; simp only [colStack_apply]
  change (coulombForceMat κ_c ξ_tilde *ᵥ (vecMat (outerProd q)).ofLp) (i, c) = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin N, ∑ a : Fin N, coulombForceMat κ_c ξ_tilde (i, c) (j, a) *
      (q a * q j) =
      if i ≠ j then (κ_c * (q i * q j)) * coulombKernel (relSeparation ξ_tilde i j) c else 0 := by
    intro j; rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp only [coulombForceMat_apply, hij, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; ring
    · intro a _ ha; simp [Ne.symm ha]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hinner' : ∑ j : Fin N, ∑ a : Fin N,
      coulombForceMat κ_c ξ_tilde (i, c) (j, a) * (vecMat (outerProd q)).ofLp (j, a) =
      ∑ j : Fin N, if i ≠ j then
        (κ_c * (q i * q j)) * coulombKernel (relSeparation ξ_tilde i j) c else 0 :=
    Finset.sum_congr rfl fun j _ ↦ hinner j
  rw [hinner']
  have hsum : (∑ j ∈ Finset.univ.erase i, (κ_c * (q i * q j)) •
      coulombKernel (relSeparation ξ_tilde i j)) c = ∑ j ∈ Finset.univ.erase i,
      (κ_c * (q i * q j)) * coulombKernel (relSeparation ξ_tilde i j) c := by
    simp [coulombKernel_apply]
  rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
  simp [hij]

/-- Relative Coulomb actuation matrix $\tilde{g}_C(\tilde{\xi}) = \tilde{g}_T F_C(\tilde{\xi})$. -/
noncomputable def tildeGC {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ) (ξ_tilde : RelVec N d) :
    Matrix (RelIdx N d) (ChargePairIdx N) ℝ := tildeGT m * coulombForceMat κ_c ξ_tilde
/-- Definitional factorization $\tilde{g}_C(\tilde{\xi}) = \tilde{g}_T F_C(\tilde{\xi})$. -/
theorem tildeGC_def {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ) (ξ_tilde : RelVec N d) :
    tildeGC m κ_c ξ_tilde = tildeGT m * coulombForceMat κ_c ξ_tilde := rfl
/-- Explicit entrywise formula for $\tilde{g}_C(\tilde{\xi})$. -/
@[simp, grind =] theorem tildeGC_apply {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ) (ξ_tilde : RelVec N d)
    (r : RelIdx N d) (pair : ChargePairIdx N) :
    tildeGC m κ_c ξ_tilde r pair =
      if pair.2 = pair.1 then 0
      else if pair.2.1 = r.1.1 + 1 then
        (κ_c / m pair.2) * coulombKernel (relSeparation ξ_tilde pair.2 pair.1) r.2
      else if pair.2.1 = 0 then
        -(κ_c / m pair.2) * coulombKernel (relSeparation ξ_tilde pair.2 pair.1) r.2
      else 0 := by
  rcases r with ⟨i, c⟩; rcases pair with ⟨b, a⟩
  simp only [tildeGC_def, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab; simp
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single c]
      · simp only [tildeGT_apply, coulombForceMat_apply, hab, ne_eq, not_false_eq_true, and_self,
          ↓reduceIte]
        split_ifs <;> ring
      · intro c' _ hc'; simp [tildeGT_apply, Ne.symm hc']
      · intro hc; exact False.elim (hc (Finset.mem_univ c))
    · intro k _ hk; refine Finset.sum_eq_zero fun c' _ ↦ by simp [coulombForceMat_apply, hk]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
/-- Diagonal charge-pair columns `(r, r)` of `tildeGC` vanish identically. -/
theorem tildeGC_diag_col {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ) (ξ_tilde : RelVec N d)
    (p : RelIdx N d) (r : Fin N) : tildeGC m κ_c ξ_tilde p (r, r) = 0 := by simp [tildeGC_apply]

/-- Entrywise formula for the symmetric quadratic matrix of `w` paired against `tildeGC`. -/
theorem reshapeSymm_dotProduct_tildeGC_apply {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_tilde w : RelVec N d) (i j : Fin N) :
    reshapeSymm (Matrix.of fun _ pair ↦ dotProduct w.ofLp fun r ↦ tildeGC m κ_c ξ_tilde r pair)
      i j = (κ_c / 2) * ∑ c : Fin d,
        ((w.ofLp ᵥ* tildeGT m) (i, c) - (w.ofLp ᵥ* tildeGT m) (j, c)) *
          coulombKernel (relSeparation ξ_tilde i j) c := by
  have hrow : ∀ a b : Fin N, dotProduct w.ofLp (fun r ↦ tildeGC m κ_c ξ_tilde r (b, a)) =
      if a ≠ b then κ_c * ∑ c : Fin d, (w.ofLp ᵥ* tildeGT m) (a, c) *
        coulombKernel (relSeparation ξ_tilde a b) c else 0 := by
    intro a b
    change (w.ofLp ᵥ* (tildeGT m * coulombForceMat κ_c ξ_tilde)) (b, a) = _
    rw [← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [coulombForceMat_apply, ↓reduceIte, hab, ne_eq, not_false_eq_true, and_true]; ring
    · intro k _ hk; refine Finset.sum_eq_zero fun c _ ↦ by simp [coulombForceMat_apply, hk]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  rw [reshapeSymm_apply]; simp only [Matrix.of_apply, hrow]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hji, hij, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [relSeparation_anticomm ξ_tilde i j, coulombKernel_neg]
    simp only [PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
    have hdiff : (-(κ_c * ∑ c : Fin d, (w.ofLp ᵥ* tildeGT m) (j, c) *
        coulombKernel (relSeparation ξ_tilde i j) c) +
        κ_c * ∑ c : Fin d, (w.ofLp ᵥ* tildeGT m) (i, c) *
          coulombKernel (relSeparation ξ_tilde i j) c) / 2 =
        (κ_c / 2) * ((∑ c : Fin d, (w.ofLp ᵥ* tildeGT m) (i, c) *
          coulombKernel (relSeparation ξ_tilde i j) c) -
          ∑ c : Fin d, (w.ofLp ᵥ* tildeGT m) (j, c) *
            coulombKernel (relSeparation ξ_tilde i j) c) := by ring
    rw [hdiff, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Quadratic pairing formula for `dotProduct w.ofLp (tildeGC m κ_c ξ_tilde *ᵥ vec(q qᵀ))`. -/
theorem dotProduct_tildeGC_mulVec_outerProd {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ)
    (ξ_tilde w : RelVec N d) (q : ChargeVec N) :
    dotProduct w.ofLp (tildeGC m κ_c ξ_tilde *ᵥ (vecMat (outerProd q)).ofLp) =
      dotProduct q.ofLp (reshapeSymm (Matrix.of fun _ pair ↦
        dotProduct w.ofLp fun r ↦ tildeGC m κ_c ξ_tilde r pair) *ᵥ q.ofLp) := by
  let a : Matrix Unit (ChargePairIdx N) ℝ :=
    Matrix.of fun _ pair ↦ dotProduct w.ofLp fun r ↦ tildeGC m κ_c ξ_tilde r pair
  have ha : dotProduct w.ofLp (tildeGC m κ_c ξ_tilde *ᵥ (vecMat (outerProd q)).ofLp) =
      (a *ᵥ (vecMat (outerProd q)).ofLp) () := by
    simp only [a, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ha, mulVec_vecMat_outerProd_eq_quad]

/-- Relative Newton--Coulomb acceleration equation $\ddot{\tilde{\xi}} = \tilde{g}_C(\tilde{\xi})
\mathrm{vec}(q q^\top) + \tilde{g}_T T$. -/
theorem relativeAccel_eq_tildeGC_add_tildeGT {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ)
    (x : Fin N → SpaceVec d) (q : ChargeVec N) (T : Fin N → SpaceVec d) :
    colStack (fun i : Fin (N - 1) ↦
        spacecraftAccel m κ_c x q T ⟨i.1 + 1, by have := i.isLt; omega⟩ -
          spacecraftAccel m κ_c x q T ⟨0, by have := i.isLt; omega⟩) =
      WithLp.toLp 2 (tildeGC m κ_c (relativeCoords x) *ᵥ (vecMat (outerProd q)).ofLp +
        tildeGT m *ᵥ (colStack T).ofLp) := by
  let F : Fin N → SpaceVec d := fun i ↦
    ∑ j ∈ Finset.univ.erase i, (κ_c * (q i * q j)) •
      coulombKernel (relSeparation (relativeCoords x) i j)
  have hFC : tildeGC m κ_c (relativeCoords x) *ᵥ (vecMat (outerProd q)).ofLp =
      tildeGT m *ᵥ (colStack F).ofLp := by
    rw [tildeGC_def, ← Matrix.mulVec_mulVec]
    exact congrArg (tildeGT m *ᵥ ·) (congrArg WithLp.ofLp
      (coulombForceMat_mulVec_vecMat_outerProd κ_c (relativeCoords x) q))
  have hRHS : WithLp.toLp 2 (tildeGC m κ_c (relativeCoords x) *ᵥ (vecMat (outerProd q)).ofLp +
      tildeGT m *ᵥ (colStack T).ofLp) = WithLp.toLp 2 (tildeGT m *ᵥ (colStack (F + T)).ofLp) := by
    rw [hFC, ← Matrix.mulVec_add]
    have hadd : (colStack F).ofLp + (colStack T).ofLp = (colStack (F + T)).ofLp := by
      ext p; simp
    rw [hadd]
  rw [hRHS, tildeGT_mulVec_colStack]
  refine congrArg colStack (funext fun i ↦ ?_)
  have hacc : ∀ k : Fin N, spacecraftAccel m κ_c x q T k = (m k)⁻¹ • (F k + T k) := by
    intro k; rw [spacecraftAccel_def, smul_add, Finset.smul_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [relSeparation_relativeCoords, smul_smul]; congr 1; ring
  rw [hacc, hacc]; simp [smul_add]

/-- Moore--Penrose right inverse $\tilde{g}_T^\dagger$ of the relative thrust matrix. -/
noncomputable def tildeGTPseudoInv {N d : ℕ} (m : Fin N → ℝ) :
    Matrix (ThrustIdx N d) (RelIdx N d) ℝ :=
  let M₂ : ℝ := ∑ k : Fin N, (m k) ^ 2
  Matrix.of fun p r ↦ if p.2 = r.2 then (if p.1.1 = r.1.1 + 1 then m p.1 else 0) -
    m p.1 * M₂⁻¹ * (m ⟨r.1.1 + 1, by have := r.1.isLt; omega⟩) ^ 2 else 0
/-- Definitional expansion of `tildeGTPseudoInv`. -/
theorem tildeGTPseudoInv_def {N d : ℕ} (m : Fin N → ℝ) :
    tildeGTPseudoInv (d := d) m = let M₂ : ℝ := ∑ k : Fin N, (m k) ^ 2
      Matrix.of fun p r ↦ if p.2 = r.2 then (if p.1.1 = r.1.1 + 1 then m p.1 else 0) -
        m p.1 * M₂⁻¹ * (m ⟨r.1.1 + 1, by have := r.1.isLt; omega⟩) ^ 2 else 0 := rfl
/-- Entrywise formula for `tildeGTPseudoInv`. -/
@[simp, grind =] theorem tildeGTPseudoInv_apply {N d : ℕ} (m : Fin N → ℝ) (p : ThrustIdx N d)
    (r : RelIdx N d) : tildeGTPseudoInv m p r = if p.2 = r.2 then
      (if p.1.1 = r.1.1 + 1 then m p.1 else 0) - m p.1 * (∑ k : Fin N, (m k) ^ 2)⁻¹ *
        (m ⟨r.1.1 + 1, by have := r.1.isLt; omega⟩) ^ 2 else 0 := rfl

/-- Explicit per-spacecraft thrust formula for $\tilde{g}_T^\dagger w$. -/
theorem tildeGTPseudoInv_mulVec_apply {N d : ℕ} (m : Fin N → ℝ) (w : RelVec N d)
    (k : Fin N) (c : Fin d) :
    (tildeGTPseudoInv m *ᵥ w.ofLp) (k, c) =
      (if _hk : 0 < k.1 then m k * w (⟨k.1 - 1, by omega⟩, c) else 0) -
        m k * (∑ a : Fin N, (m a) ^ 2)⁻¹ *
          ∑ j : Fin (N - 1), (m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 * w (j, c) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin (N - 1),
      ∑ c' : Fin d, tildeGTPseudoInv m (k, c) (j, c') * w (j, c') =
        ((if k.1 = j.1 + 1 then m k else 0) - m k * (∑ a : Fin N, (m a) ^ 2)⁻¹ *
          (m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2) * w (j, c) := by
    intro j; rw [Finset.sum_eq_single c]
    · simp only [tildeGTPseudoInv_apply, ↓reduceIte]
    · intro c' _ hc'; simp [tildeGTPseudoInv_apply, Ne.symm hc']
    · intro hc; exact False.elim (hc (Finset.mem_univ c))
  simp_rw [hinner, sub_mul, Finset.sum_sub_distrib]; congr 1
  · by_cases hk : 0 < k.1
    · let j0 : Fin (N - 1) := ⟨k.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j0]
      · have hj0 : k.1 = j0.1 + 1 := by simp [j0]; omega
        rw [dite_eq_left hk, ite_eq_left hj0]
      · intro j _ hj; simp [show k.1 ≠ j.1 + 1 from fun h ↦ hj (Fin.ext (by simp [j0]; omega))]
      · intro hj0; exact False.elim (hj0 (Finset.mem_univ j0))
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hval : k.1 ≠ j.1 + 1 := by omega
      simp [hval]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma fin_sum_succ_add_zero {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    (∑ j : Fin (N - 1), f ⟨j.1 + 1, by have := j.isLt; omega⟩) + f ⟨0, hN⟩ = ∑ k : Fin N, f k := by
  cases N with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_succ, add_comm]
    rfl

/-- Right-invertibility $\tilde{g}_T \tilde{g}_T^\dagger = I_{d(\mathcal{N}-1)}$ for positive
spacecraft masses. -/
theorem tildeGT_mul_tildeGTPseudoInv {N d : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    tildeGT (d := d) m * tildeGTPseudoInv (d := d) m = 1 := by
  ext ⟨i, c⟩ ⟨j, c'⟩
  have hN : 0 < N := by have := i.isLt; omega
  let M₂ : ℝ := ∑ k : Fin N, (m k) ^ 2
  have hM₂ : 0 < M₂ := Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hm k))
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hcc : c = c'
  · subst hcc
    have hinner : ∀ k : Fin N,
        ∑ c'' : Fin d, tildeGT m (i, c) (k, c'') * tildeGTPseudoInv m (k, c'') (j, c) =
          (if k.1 = i.1 + 1 then (m k)⁻¹ else if k.1 = 0 then -(m k)⁻¹ else 0) *
            ((if k.1 = j.1 + 1 then m k else 0) -
              m k * M₂⁻¹ * (m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2) := by
      intro k; rw [Finset.sum_eq_single c]
      · simp [tildeGT_apply, tildeGTPseudoInv_apply, M₂]
      · intro c'' _ hc''; simp [tildeGT_apply, Ne.symm hc'']
      · intro hc; exact False.elim (hc (Finset.mem_univ c))
    simp_rw [hinner]
    let i0 : Fin N := ⟨0, hN⟩; let i1 : Fin N := ⟨i.1 + 1, by have := i.isLt; omega⟩
    have hne01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1),
      ← Finset.add_sum_erase (Finset.univ.erase i1) _
        (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ i0⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i1).erase i0,
        (if k.1 = i.1 + 1 then (m k)⁻¹ else if k.1 = 0 then -(m k)⁻¹ else 0) *
          ((if k.1 = j.1 + 1 then m k else 0) -
            m k * M₂⁻¹ * (m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hk1 : k.1 ≠ i.1 + 1 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
      simp [hk0, hk1]
    rw [hrest, add_zero]
    have hm0 : m i0 ≠ 0 := (hm i0).ne'; have hm1 : m i1 ≠ 0 := (hm i1).ne'
    have h0ne1 : i0.1 ≠ i.1 + 1 := by simp [i0]
    have h0eq0 : i0.1 = 0 := by simp [i0]
    have h1eq1 : i1.1 = i.1 + 1 := by simp [i1]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, h1eq1, ↓reduceIte, h0eq0]
      rw [ite_eq_right (fun h ↦ False.elim (h0ne1 h))]
      change (m i1)⁻¹ * (m i1 - m i1 * M₂⁻¹ * m i1 ^ 2) +
        -(m i0)⁻¹ * (0 - m i0 * M₂⁻¹ * m i1 ^ 2) = 1
      field_simp [hm0, hm1, hM₂.ne']; ring
    · have hpair : (i, c) ≠ (j, c) := fun h ↦ hij (Prod.mk.inj h).1
      have hval : i1.1 ≠ j.1 + 1 := fun h ↦ hij (Fin.ext (by simp [i1] at h; omega))
      have h0nej : i0.1 ≠ j.1 + 1 := by simp [i0]
      simp only [Matrix.one_apply_ne hpair, h1eq1, ↓reduceIte, h0eq0]
      rw [ite_eq_right (fun h ↦ False.elim (hval h)),
        ite_eq_right (fun h ↦ False.elim (h0ne1 h)),
        ite_eq_right (fun h ↦ False.elim (h0nej h))]
      change (m i1)⁻¹ * (0 - m i1 * M₂⁻¹ * m ⟨j.1 + 1, by have := j.isLt; omega⟩ ^ 2) +
        -(m i0)⁻¹ * (0 - m i0 * M₂⁻¹ * m ⟨j.1 + 1, by have := j.isLt; omega⟩ ^ 2) = 0
      field_simp [hm0, hm1, hM₂.ne']; ring
  · rw [Matrix.one_apply_ne (fun h ↦ hcc (Prod.mk.inj h).2)]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c'' _ ↦ ?_
    by_cases h1 : c = c''
    · subst h1; simp [tildeGTPseudoInv_apply, hcc]
    · simp [tildeGT_apply, h1]

/-- Action of $\tilde{g}_T$ on $\tilde{g}_T^\dagger w$ reproduces $w$ for positive masses. -/
theorem tildeGT_mulVec_tildeGTPseudoInv {N d : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (w : RelVec N d) : tildeGT m *ᵥ (tildeGTPseudoInv m *ᵥ w.ofLp) = w.ofLp := by
  rw [Matrix.mulVec_mulVec, tildeGT_mul_tildeGTPseudoInv hm, Matrix.one_mulVec]

private lemma exists_transpose_mulVec_tildeGTPseudoInv {N d : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (w : RelVec N d) : ∃ y : RelIdx N d → ℝ, (tildeGT m)ᵀ *ᵥ y = tildeGTPseudoInv m *ᵥ w.ofLp := by
  by_cases hN1 : 1 < N
  · have hN : 0 < N := by omega
    let M₂ : ℝ := ∑ k : Fin N, (m k) ^ 2
    have hM₂ : 0 < M₂ := Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hm k))
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let S : Fin d → ℝ := fun c ↦
      M₂⁻¹ * ∑ j : Fin (N - 1), (m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 * w (j, c)
    refine ⟨fun r ↦ (m ⟨r.1.1 + 1, by have := r.1.isLt; omega⟩) ^ 2 * (w r - S r.2), ?_⟩
    ext ⟨k, c⟩; rw [tildeGTPseudoInv_mulVec_apply]
    change ((tildeGT m)ᵀ *ᵥ fun r : RelIdx N d ↦
      (m ⟨r.1.1 + 1, by have := r.1.isLt; omega⟩) ^ 2 * (w r - S r.2)) (k, c) = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hinner : ∀ j : Fin (N - 1), ∑ c' : Fin d, (tildeGT m)ᵀ (k, c) (j, c') *
        ((m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 * (w (j, c') - S c')) =
        (if k.1 = j.1 + 1 then (m k)⁻¹ else if k.1 = 0 then -(m k)⁻¹ else 0) *
          ((m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 * (w (j, c) - S c)) := by
      intro j; rw [Finset.sum_eq_single c]
      · simp [Matrix.transpose_apply, tildeGT_apply]
      · intro c' _ hc'; simp [Matrix.transpose_apply, tildeGT_apply, hc']
      · intro hc; exact False.elim (hc (Finset.mem_univ c))
    simp_rw [hinner]
    by_cases hk : 0 < k.1
    · let j0 : Fin (N - 1) := ⟨k.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j0]
      · have hj0 : k.1 = j0.1 + 1 := by simp [j0]; omega
        have hmk : m k ≠ 0 := (hm k).ne'
        have hidx : (⟨j0.1 + 1, by have := j0.isLt; omega⟩ : Fin N) = k := Fin.ext hj0.symm
        rw [ite_eq_left hj0, hidx]
        have hj0eq : (⟨k.1 - 1, by omega⟩ : Fin (N - 1)) = j0 := rfl
        have hrhs : (if _hk : 0 < k.1 then m k * w (⟨k.1 - 1, by omega⟩, c) else 0) =
            m k * w (j0, c) := by rw [dite_eq_left hk, hj0eq]
        change (m k)⁻¹ * (m k ^ 2 * (w (j0, c) - S c)) =
          (if _hk : 0 < k.1 then m k * w (⟨k.1 - 1, by omega⟩, c) else 0) -
            m k * M₂⁻¹ * ∑ j : Fin (N - 1), m ⟨j.1 + 1, by have := j.isLt; omega⟩ ^ 2 * w (j, c)
        rw [hrhs]; dsimp only [S]; field_simp [hmk]
      · intro j _ hj; simp [show k.1 ≠ j.1 + 1 from fun h ↦ hj (Fin.ext (by simp [j0]; omega)),
          show k.1 ≠ 0 by omega]
      · intro hj0; exact False.elim (hj0 (Finset.mem_univ j0))
    · have hk0 : k.1 = 0 := by omega
      have hkeq : k = ⟨0, hN⟩ := Fin.ext hk0
      subst hkeq
      have hm0 : m ⟨0, hN⟩ ≠ 0 := (hm ⟨0, hN⟩).ne'
      have hzero_term : ∀ j : Fin (N - 1),
          (if (0 : ℕ) = j.1 + 1 then (m ⟨0, hN⟩)⁻¹ else if (0 : ℕ) = 0 then -(m ⟨0, hN⟩)⁻¹ else 0) *
            ((m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 * (w (j, c) - S c)) =
          -(m ⟨0, hN⟩)⁻¹ * ((m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 * (w (j, c) - S c)) :=
        fun j ↦ by simp
      have hsum_m : ∑ j : Fin (N - 1), (m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 =
          M₂ - (m ⟨0, hN⟩) ^ 2 := by linarith [fin_sum_succ_add_zero hN (fun a ↦ (m a) ^ 2)]
      change ∑ j : Fin (N - 1),
          (if (0 : ℕ) = j.1 + 1 then (m ⟨0, hN⟩)⁻¹ else if (0 : ℕ) = 0 then -(m ⟨0, hN⟩)⁻¹ else 0) *
            ((m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 * (w (j, c) - S c)) =
          (if _hk : 0 < (0 : ℕ) then m ⟨0, hN⟩ * w (⟨0 - 1, by omega⟩, c) else 0) -
            m ⟨0, hN⟩ * M₂⁻¹ *
              ∑ j : Fin (N - 1), (m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 * w (j, c)
      rw [Finset.sum_congr rfl fun j _ ↦ hzero_term j, ← Finset.mul_sum,
        dite_eq_right (Nat.lt_irrefl 0), zero_sub]
      have hsubsum : (∑ j : Fin (N - 1),
          (m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 * (w (j, c) - S c)) =
          (∑ j : Fin (N - 1), (m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 * w (j, c)) -
            (M₂ - (m ⟨0, hN⟩) ^ 2) * S c := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_m]
      rw [hsubsum]
      let A : ℝ := ∑ j : Fin (N - 1), (m ⟨j.1 + 1, by have := j.isLt; omega⟩) ^ 2 * w (j, c)
      change -(m ⟨0, hN⟩)⁻¹ * (A - (M₂ - m ⟨0, hN⟩ ^ 2) * (M₂⁻¹ * A)) = -(m ⟨0, hN⟩ * M₂⁻¹ * A)
      field_simp [hm0, hM₂.ne']; ring
  · refine ⟨0, ?_⟩; ext ⟨k, c⟩
    have hempty : IsEmpty (Fin (N - 1)) := ⟨fun j ↦ by have := j.isLt; omega⟩
    rw [Matrix.mulVec_zero, Pi.zero_apply, Matrix.mulVec, dotProduct]
    exact (Finset.sum_eq_zero fun r _ ↦ False.elim (hempty.false r.1)).symm

/-- Minimum-norm optimality of $\tilde{g}_T^\dagger w$ among all thrusts solving
$\tilde{g}_T T = w$. -/
theorem norm_tildeGTPseudoInv_mulVec_le {N d : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (w : RelVec N d) (T : ThrustVec N d) (hT : tildeGT m *ᵥ T.ofLp = w.ofLp) :
    ‖WithLp.toLp 2 (tildeGTPseudoInv m *ᵥ w.ofLp)‖ ≤ ‖T‖ := by
  let T_star : ThrustVec N d := WithLp.toLp 2 (tildeGTPseudoInv m *ᵥ w.ofLp)
  change ‖T_star‖ ≤ ‖T‖
  obtain ⟨y, hy⟩ := exists_transpose_mulVec_tildeGTPseudoInv hm w
  have horth : dotProduct (T - T_star).ofLp T_star.ofLp = 0 := by
    change dotProduct (T.ofLp - tildeGTPseudoInv m *ᵥ w.ofLp) (tildeGTPseudoInv m *ᵥ w.ofLp) = 0
    conv_lhs => rhs; rw [← hy]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_sub]
    have hdiff : tildeGT m *ᵥ T.ofLp - tildeGT m *ᵥ (tildeGTPseudoInv m *ᵥ w.ofLp) = 0 := by
      rw [hT, tildeGT_mulVec_tildeGTPseudoInv hm, sub_self]
    rw [hdiff, zero_dotProduct]
  have hpyth : ‖T_star‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    rw [← dotProduct_ofLp_self T_star, ← dotProduct_ofLp_self T]
    have hdecomp : T.ofLp = (T - T_star).ofLp + T_star.ofLp := by ext p; simp
    rw [hdecomp, add_dotProduct, dotProduct_add, dotProduct_add, horth,
      dotProduct_comm T_star.ofLp (T - T_star).ofLp, horth, dotProduct_ofLp_self]
    have hnn : 0 ≤ dotProduct (T - T_star).ofLp (T - T_star).ofLp := by
      rw [dotProduct_ofLp_self]; exact sq_nonneg _
    linarith
  nlinarith [norm_nonneg T_star, norm_nonneg T]

/-- Thrust over-actuation: any desired relative acceleration can be realized by thrust given any
configuration $\tilde{\xi}$ and charge $q^\star$. -/
theorem exists_thrust_of_desired_accel {N d : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (κ_c : ℝ) (u_des ξ_tilde : RelVec N d) (q_star : ChargeVec N) :
    ∃ T_star : ThrustVec N d,
      u_des = WithLp.toLp 2 (tildeGC m κ_c ξ_tilde *ᵥ (vecMat (outerProd q_star)).ofLp +
        tildeGT m *ᵥ T_star.ofLp) := by
  let w : RelVec N d :=
    u_des - WithLp.toLp 2 (tildeGC m κ_c ξ_tilde *ᵥ (vecMat (outerProd q_star)).ofLp)
  refine ⟨WithLp.toLp 2 (tildeGTPseudoInv m *ᵥ w.ofLp), ?_⟩
  ext r
  have hw := congrFun (tildeGT_mulVec_tildeGTPseudoInv hm w) r
  change u_des r = (tildeGC m κ_c ξ_tilde *ᵥ (vecMat (outerProd q_star)).ofLp) r +
    (tildeGT m *ᵥ (tildeGTPseudoInv m *ᵥ w.ofLp)) r
  rw [hw]; simp [w]

/-! ## 3. Error State-Space Dynamics -/

/-- Double-integrator drift matrix $A = \begin{bmatrix} 0 & I \\ 0 & 0 \end{bmatrix}$. -/
def stateMatA (N d : ℕ) : Matrix (StateIdx N d) (StateIdx N d) ℝ := Matrix.fromBlocks 0 1 0 0
/-- Definitional expansion of `stateMatA`. -/
theorem stateMatA_def (N d : ℕ) : stateMatA N d = Matrix.fromBlocks 0 1 0 0 := rfl
/-- Acceleration input matrix $B = \begin{bmatrix} 0 \\ I \end{bmatrix}$. -/
def stateMatB (N d : ℕ) : Matrix (StateIdx N d) (RelIdx N d) ℝ := Matrix.fromRows 0 1
/-- Definitional expansion of `stateMatB`. -/
theorem stateMatB_def (N d : ℕ) : stateMatB N d = Matrix.fromRows 0 1 := rfl
/-- Top-block entry of `stateMatB` is zero. -/
@[simp, grind =] theorem stateMatB_inl (N d : ℕ) (r s : RelIdx N d) :
    stateMatB N d (Sum.inl r) s = 0 := rfl
/-- Bottom-block entry of `stateMatB` is the identity matrix entry. -/
@[simp, grind =] theorem stateMatB_inr (N d : ℕ) (r s : RelIdx N d) :
    stateMatB N d (Sum.inr r) s = (1 : Matrix (RelIdx N d) (RelIdx N d) ℝ) r s := rfl
/-- Action of `stateMatB N d` embeds `u` into `stateStack 0 u`. -/
@[simp, grind =] theorem stateMatB_mulVec (N d : ℕ) (u : RelVec N d) :
    WithLp.toLp 2 (stateMatB N d *ᵥ u.ofLp) = stateStack 0 u := by
  ext (r | r) <;> simp [stateMatB_def, Matrix.fromRows_mulVec]

/-- Linear drift vector field $f(\Xi) = A \Xi$ on the relative error state space. -/
def driftField (N d : ℕ) (Ξ : StateVec N d) : StateVec N d :=
  WithLp.toLp 2 (stateMatA N d *ᵥ Ξ.ofLp)
/-- Definitional expansion of `driftField`. -/
theorem driftField_def (N d : ℕ) (Ξ : StateVec N d) :
    driftField N d Ξ = WithLp.toLp 2 (stateMatA N d *ᵥ Ξ.ofLp) := rfl
/-- `driftField N d Ξ` equals `stateStack (stateVel Ξ) 0`. -/
@[simp, grind =] theorem driftField_eq {N d : ℕ} (Ξ : StateVec N d) :
    driftField N d Ξ = stateStack (stateVel Ξ) 0 := by
  rw [← stateStack_statePos_stateVel Ξ]
  ext (r | r) <;> simp [driftField_def, stateMatA_def, stateStack_def, Matrix.fromBlocks_mulVec]

/-- State-space Coulomb input matrix $g_C(\xi) = B \tilde{g}_C(\xi + \xi^{\mathrm{des}})$. -/
noncomputable def stateGC {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des ξ : RelVec N d) :
    Matrix (StateIdx N d) (ChargePairIdx N) ℝ := stateMatB N d * tildeGC m κ_c (ξ + ξ_des)
/-- Definitional expansion of `stateGC`. -/
theorem stateGC_def {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des ξ : RelVec N d) :
    stateGC m κ_c ξ_des ξ = stateMatB N d * tildeGC m κ_c (ξ + ξ_des) := rfl
/-- State-space thrust input matrix $g_T = B \tilde{g}_T$. -/
noncomputable def stateGT {N d : ℕ} (m : Fin N → ℝ) : Matrix (StateIdx N d) (ThrustIdx N d) ℝ :=
  stateMatB N d * tildeGT m
/-- Definitional expansion of `stateGT`. -/
theorem stateGT_def {N d : ℕ} (m : Fin N → ℝ) :
    stateGT (d := d) m = stateMatB N d * tildeGT m := rfl

/-- Complete right-hand side $f(\Xi) + g_C(\xi)\mathrm{vec}(q q^\top) + g_T T$ of the HCSF
relative error dynamics. -/
noncomputable def hcsfRhs {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d)
    (Ξ : StateVec N d) (q : ChargeVec N) (T : ThrustVec N d) : StateVec N d :=
  driftField N d Ξ +
    WithLp.toLp 2 (stateGC m κ_c ξ_des (statePos Ξ) *ᵥ (vecMat (outerProd q)).ofLp) +
    WithLp.toLp 2 (stateGT m *ᵥ T.ofLp)
/-- Definitional expansion of `hcsfRhs`. -/
theorem hcsfRhs_def {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d)
    (Ξ : StateVec N d) (q : ChargeVec N) (T : ThrustVec N d) :
    hcsfRhs m κ_c ξ_des Ξ q T = driftField N d Ξ +
      WithLp.toLp 2 (stateGC m κ_c ξ_des (statePos Ξ) *ᵥ (vecMat (outerProd q)).ofLp) +
      WithLp.toLp 2 (stateGT m *ᵥ T.ofLp) := rfl
/-- Block-stacked representation of `hcsfRhs`. -/
theorem hcsfRhs_eq_stateStack {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d)
    (Ξ : StateVec N d) (q : ChargeVec N) (T : ThrustVec N d) :
    hcsfRhs m κ_c ξ_des Ξ q T = stateStack (stateVel Ξ)
      (WithLp.toLp 2 (tildeGC m κ_c (statePos Ξ + ξ_des) *ᵥ (vecMat (outerProd q)).ofLp +
        tildeGT m *ᵥ T.ofLp)) := by
  ext (r | r) <;>
    simp [hcsfRhs_def, stateGC_def, stateGT_def, stateMatB_def, Matrix.fromRows_mulVec, add_assoc]

/-- Trajectory ODE bridge connecting inertial spacecraft ODEs to the error state ODE. -/
theorem hasDerivAt_errorState {N d : ℕ} (m : Fin N → ℝ) (κ_c : ℝ) (ξ_des : RelVec N d)
    {x v : ℝ → Fin N → SpaceVec d} {q : ℝ → ChargeVec N} {T : ℝ → Fin N → SpaceVec d} {t : ℝ}
    (hx : ∀ i : Fin N, HasDerivAt (fun s ↦ x s i) (v t i) t)
    (hv : ∀ i : Fin N, HasDerivAt (fun s ↦ v s i)
      (spacecraftAccel m κ_c (x t) (q t) (T t) i) t) :
    HasDerivAt (fun s ↦ stateStack (relativeCoords (x s) - ξ_des) (relativeCoords (v s)))
      (hcsfRhs m κ_c ξ_des
        (stateStack (relativeCoords (x t) - ξ_des) (relativeCoords (v t)))
        (q t) (colStack (T t))) t := by
  have hξ : HasDerivAt (fun s ↦ relativeCoords (x s) - ξ_des) (relativeCoords (v t)) t := by
    simpa using (hasDerivAt_relativeCoords hx).sub_const ξ_des
  have hν : HasDerivAt (fun s ↦ relativeCoords (v s))
      (WithLp.toLp 2 (tildeGC m κ_c (relativeCoords (x t)) *ᵥ (vecMat (outerProd (q t))).ofLp +
        tildeGT m *ᵥ (colStack (T t)).ofLp)) t := by
    rw [← relativeAccel_eq_tildeGC_add_tildeGT m κ_c (x t) (q t) (T t)]
    exact hasDerivAt_colStack fun i ↦
      (hv ⟨i.1 + 1, by have := i.isLt; omega⟩).sub (hv ⟨0, by have := i.isLt; omega⟩)
  have hstack := hasDerivAt_stateStack hξ hν
  have hrhs : hcsfRhs m κ_c ξ_des
      (stateStack (relativeCoords (x t) - ξ_des) (relativeCoords (v t))) (q t) (colStack (T t)) =
      stateStack (relativeCoords (v t)) (WithLp.toLp 2 (tildeGC m κ_c (relativeCoords (x t)) *ᵥ
        (vecMat (outerProd (q t))).ofLp + tildeGT m *ᵥ (colStack (T t)).ofLp)) := by
    rw [hcsfRhs_eq_stateStack]; simp [sub_add_cancel]
  rwa [hrhs]

end Papers.arxiv_2502_10564
