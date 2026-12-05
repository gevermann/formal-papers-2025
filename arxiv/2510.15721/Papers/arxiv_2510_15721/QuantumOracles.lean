module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Dexter Kwan, "Quantum
   Worst-Case to Average-Case Reduction for Matrix-Vector Multiplication", arXiv:2510.15721,
   https://arxiv.org/abs/2510.15721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Quantum Unitary Oracles, Average-Case Quantum Algorithms, and Section 4 Circuits

This module formalizes Section 3.2, Section 3.3, and Section 4 of
Aggarwal and Kwan, *Quantum Worst-Case to Average-Case Reduction for Matrix-Vector Multiplication*
(`arXiv:2510.15721`):

* Section 3.2 (`matrixOracle`, `vectorOracle`): unitary oracles `U_M` and `U_v` built directly
  from `Cslib.Quantum.valueOracle` and `Cslib.Quantum.addStep`.
* Section 3.3 (`QuantumQueryAlg`, `QuantumMvMAlg`, `outputProj`, `outputProb`, `outputPMF`,
  `successProb`, `avgSuccessProb`, `NoisyQuantumOracle`): quantum oracle query algorithms for
  matrix-vector multiplication, orthogonal output projections `Π_y`, average-case success
  probability (Definition 3.2), and noisy quantum oracles.
* Section 4:
  * Lemma 4.1 (`concat_lemma`): row-wise matrix oracle concatenation via `U_q`, `U_r`,
    multiplexor, and clean ancilla uncomputation (`U_r†`, `U_q†`).
  * Corollary 4.2 (`concat_lemma_col`): column-wise matrix oracle concatenation.
  * Lemma 4.3 (`extraction_lemma`, `block_extraction_lemma`): submatrix extraction via
    index-shift circuits `ADD_p` and `ADD_p†`.
  * Corollary 4.4 (`extraction_lemma_vector`): subvector extraction via `ADD_p` and `ADD_p†`.
-/

namespace Papers.arxiv_2510_15721

open Finset BigOperators Cslib.Quantum Matrix

/-! ### Section 3.2: Quantum Unitary Oracles for Matrices and Vectors -/

section BasicOracles

variable {m n : ℕ} {F W : Type*} [AddGroup F] [Fintype F] [Fintype W]

/-- **Matrix unitary oracle `U_M`** (Section 3.2): acts on `|i, j, z, w⟩ ↦ |i, j, z + M i j, w⟩`,
constructed directly from `Cslib.Quantum.valueOracle` and `Cslib.Quantum.addStep`. -/
public noncomputable def matrixOracle (M : Matrix (Fin m) (Fin n) F) :
    ValueState (Fin m × Fin n) F W ≃ₗᵢ[ℂ] ValueState (Fin m × Fin n) F W :=
  valueOracle (addStep (V := F)) (fun p : Fin m × Fin n => M p.1 p.2)

/-- **Vector unitary oracle `U_v`** (Section 3.2): acts on `|j, z, w⟩ ↦ |j, z + v j, w⟩`,
constructed directly from `Cslib.Quantum.valueOracle` and `Cslib.Quantum.addStep`. -/
public noncomputable def vectorOracle (v : Fin n → F) :
    ValueState (Fin n) F W ≃ₗᵢ[ℂ] ValueState (Fin n) F W :=
  valueOracle (addStep (V := F)) v

/-- Action of `matrixOracle M` on a computational basis state `|i, j, z, w⟩`. -/
public theorem matrixOracle_ket [DecidableEq F] [DecidableEq W] (M : Matrix (Fin m) (Fin n) F)
    (i : Fin m) (j : Fin n) (z : F) (w : W) :
    matrixOracle M (ket ((i, j), z, w)) = ket ((i, j), z + M i j, w) := by
  ext ⟨⟨i', j'⟩, z', w'⟩
  simp only [matrixOracle, valueOracle_apply, addStep_apply, ket_apply]
  by_cases h : (i', j') = (i, j) ∧ w' = w
  · rcases h with ⟨hij, hw⟩
    subst hw
    have hi : i' = i := congrArg Prod.fst hij
    have hj : j' = j := congrArg Prod.snd hij
    subst hi; subst hj
    simp only [Prod.mk.injEq, and_true, true_and, sub_eq_iff_eq_add]
  · have hne1 : ((i', j'), z' - M i' j', w') ≠ ((i, j), z, w) := by
      intro heq
      exact h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
    have hne2 : ((i', j'), z', w') ≠ ((i, j), z + M i j, w) := by
      intro heq
      exact h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
    simp [hne1, hne2]

/-- Action of `(matrixOracle M).symm` (`U_M†`) on a computational basis state `|i, j, z, w⟩`. -/
public theorem matrixOracle_symm_ket [DecidableEq F] [DecidableEq W] (M : Matrix (Fin m) (Fin n) F)
    (i : Fin m) (j : Fin n) (z : F) (w : W) :
    (matrixOracle M).symm (ket ((i, j), z, w)) = ket ((i, j), z - M i j, w) := by
  apply (matrixOracle M).injective
  rw [LinearIsometryEquiv.apply_symm_apply, matrixOracle_ket, sub_add_cancel]

/-- Action of `vectorOracle v` on a computational basis state `|j, z, w⟩`. -/
public theorem vectorOracle_ket [DecidableEq F] [DecidableEq W] (v : Fin n → F)
    (j : Fin n) (z : F) (w : W) :
    vectorOracle v (ket (j, z, w)) = ket (j, z + v j, w) := by
  ext ⟨j', z', w'⟩
  simp only [vectorOracle, valueOracle_apply, addStep_apply, ket_apply]
  by_cases h : j' = j ∧ w' = w
  · rcases h with ⟨hj, hw⟩
    subst hj; subst hw
    simp only [Prod.mk.injEq, and_true, true_and, sub_eq_iff_eq_add]
  · have hne1 : (j', z' - v j', w') ≠ (j, z, w) := by
      intro heq
      exact h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
    have hne2 : (j', z', w') ≠ (j, z + v j, w) := by
      intro heq
      exact h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
    simp [hne1, hne2]

/-- Action of `(vectorOracle v).symm` (`U_v†`) on a computational basis state `|j, z, w⟩`. -/
public theorem vectorOracle_symm_ket [DecidableEq F] [DecidableEq W] (v : Fin n → F)
    (j : Fin n) (z : F) (w : W) :
    (vectorOracle v).symm (ket (j, z, w)) = ket (j, z - v j, w) := by
  apply (vectorOracle v).injective
  rw [LinearIsometryEquiv.apply_symm_apply, vectorOracle_ket, sub_add_cancel]

end BasicOracles

/-! ### Helper: Permutation Unitaries on `EuclideanSpace ℂ` -/

/-- Unitary operator on `EuclideanSpace ℂ α` induced by a bijection `e : α ≃ α`,
acting on basis states as `|x⟩ ↦ |e x⟩`. -/
public noncomputable def permUnitary {α : Type*} [Fintype α] (e : Equiv.Perm α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

@[simp] public theorem permUnitary_apply {α : Type*} [Fintype α] (e : Equiv.Perm α)
    (ψ : EuclideanSpace ℂ α) (a : α) :
    (permUnitary e ψ).ofLp a = ψ.ofLp (e.symm a) := by
  unfold permUnitary
  rfl

public theorem permUnitary_ket {α : Type*} [Fintype α] [DecidableEq α] (e : Equiv.Perm α)
    (a : α) : permUnitary e (ket a) = ket (e a) := by
  ext b
  simp only [permUnitary_apply, ket_apply, Equiv.symm_apply_eq]

public theorem permUnitary_symm_ket {α : Type*} [Fintype α] [DecidableEq α] (e : Equiv.Perm α)
    (a : α) : (permUnitary e).symm (ket a) = ket (e.symm a) := by
  apply (permUnitary e).injective
  rw [LinearIsometryEquiv.apply_symm_apply, permUnitary_ket, Equiv.apply_symm_apply]

private theorem piLpCongrLeft_ket {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (a : α) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (ket a) = ket (e a) := by
  ext b
  simp [ket_apply, Equiv.symm_apply_eq]

private theorem piLpCongrLeft_symm_ket {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (b : β) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).symm (ket b) = ket (e.symm b) := by
  apply (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).injective
  rw [LinearIsometryEquiv.apply_symm_apply, piLpCongrLeft_ket, Equiv.apply_symm_apply]

/-! ### Section 3.3: Quantum Query Algorithms for Matrix-Vector Multiplication -/

/-- The four primitive unitary oracle operations accessible to a quantum MvM algorithm:
forward and inverse matrix oracles (`U_M`, `U_M†`) and forward and inverse vector oracles
(`U_v`, `U_v†`). -/
public inductive MvMOracleOp : Type
  | matFwd
  | matInv
  | vecFwd
  | vecInv
  deriving DecidableEq, Repr

/-- Whether an oracle operation queries `U_M` or `U_M†`. -/
@[expose] public def MvMOracleOp.isMatrix : MvMOracleOp → Bool
  | .matFwd => true
  | .matInv => true
  | .vecFwd => false
  | .vecInv => false

@[simp] public theorem MvMOracleOp.isMatrix_matFwd : MvMOracleOp.matFwd.isMatrix = true := rfl
@[simp] public theorem MvMOracleOp.isMatrix_matInv : MvMOracleOp.matInv.isMatrix = true := rfl
@[simp] public theorem MvMOracleOp.isMatrix_vecFwd : MvMOracleOp.vecFwd.isMatrix = false := rfl
@[simp] public theorem MvMOracleOp.isMatrix_vecInv : MvMOracleOp.vecInv.isMatrix = false := rfl

/-- Whether an oracle operation queries `U_v` or `U_v†`. -/
@[expose] public def MvMOracleOp.isVector : MvMOracleOp → Bool
  | .matFwd => false
  | .matInv => false
  | .vecFwd => true
  | .vecInv => true

@[simp] public theorem MvMOracleOp.isVector_matFwd : MvMOracleOp.matFwd.isVector = false := rfl
@[simp] public theorem MvMOracleOp.isVector_matInv : MvMOracleOp.matInv.isVector = false := rfl
@[simp] public theorem MvMOracleOp.isVector_vecFwd : MvMOracleOp.vecFwd.isVector = true := rfl
@[simp] public theorem MvMOracleOp.isVector_vecInv : MvMOracleOp.vecInv.isVector = true := rfl

/-- Computational basis of a quantum query algorithm with matrix oracle register
`(Fin m × Fin n) × F`, vector oracle register `Fin n × F`, output register `Out`, and workspace
`W`. -/
public abbrev MvMBasis (m n : ℕ) (F Out W : Type*) :=
  (Fin m × Fin n) × F × Fin n × F × Out × W

/-- Hilbert space `ℂ^{MvMBasis m n F Out W}` of a quantum query algorithm. -/
public abbrev MvMState (m n : ℕ) (F Out W : Type*) :=
  EuclideanSpace ℂ (MvMBasis m n F Out W)

/-- Permutation on `MvMBasis` corresponding to a single oracle operation on `(M, v)`. -/
@[expose] public def mvmOraclePerm {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (op : MvMOracleOp) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    Equiv.Perm (MvMBasis m n F Out W) :=
  match op with
  | .matFwd =>
      { toFun := fun ⟨⟨i, j⟩, zm, k, zv, out, w⟩ => ⟨⟨i, j⟩, zm + M i j, k, zv, out, w⟩
        invFun := fun ⟨⟨i, j⟩, zm, k, zv, out, w⟩ => ⟨⟨i, j⟩, zm - M i j, k, zv, out, w⟩
        left_inv := fun ⟨⟨i, j⟩, zm, k, zv, out, w⟩ => by simp
        right_inv := fun ⟨⟨i, j⟩, zm, k, zv, out, w⟩ => by simp }
  | .matInv =>
      { toFun := fun ⟨⟨i, j⟩, zm, k, zv, out, w⟩ => ⟨⟨i, j⟩, zm - M i j, k, zv, out, w⟩
        invFun := fun ⟨⟨i, j⟩, zm, k, zv, out, w⟩ => ⟨⟨i, j⟩, zm + M i j, k, zv, out, w⟩
        left_inv := fun ⟨⟨i, j⟩, zm, k, zv, out, w⟩ => by simp
        right_inv := fun ⟨⟨i, j⟩, zm, k, zv, out, w⟩ => by simp }
  | .vecFwd =>
      { toFun := fun ⟨ij, zm, k, zv, out, w⟩ => ⟨ij, zm, k, zv + v k, out, w⟩
        invFun := fun ⟨ij, zm, k, zv, out, w⟩ => ⟨ij, zm, k, zv - v k, out, w⟩
        left_inv := fun ⟨ij, zm, k, zv, out, w⟩ => by simp
        right_inv := fun ⟨ij, zm, k, zv, out, w⟩ => by simp }
  | .vecInv =>
      { toFun := fun ⟨ij, zm, k, zv, out, w⟩ => ⟨ij, zm, k, zv - v k, out, w⟩
        invFun := fun ⟨ij, zm, k, zv, out, w⟩ => ⟨ij, zm, k, zv + v k, out, w⟩
        left_inv := fun ⟨ij, zm, k, zv, out, w⟩ => by simp
        right_inv := fun ⟨ij, zm, k, zv, out, w⟩ => by simp }

@[simp] public theorem mvmOraclePerm_matFwd {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (i : Fin m) (j : Fin n) (zm : F)
    (k : Fin n) (zv : F) (out : Out) (w : W) :
    mvmOraclePerm .matFwd M v ((i, j), zm, k, zv, out, w) =
      ((i, j), zm + M i j, k, zv, out, w) := rfl

@[simp] public theorem mvmOraclePerm_matInv {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (i : Fin m) (j : Fin n) (zm : F)
    (k : Fin n) (zv : F) (out : Out) (w : W) :
    mvmOraclePerm .matInv M v ((i, j), zm, k, zv, out, w) =
      ((i, j), zm - M i j, k, zv, out, w) := rfl

@[simp] public theorem mvmOraclePerm_vecFwd {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (ij : Fin m × Fin n) (zm : F)
    (k : Fin n) (zv : F) (out : Out) (w : W) :
    mvmOraclePerm .vecFwd M v (ij, zm, k, zv, out, w) =
      (ij, zm, k, zv + v k, out, w) := rfl

@[simp] public theorem mvmOraclePerm_vecInv {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (ij : Fin m × Fin n) (zm : F)
    (k : Fin n) (zv : F) (out : Out) (w : W) :
    mvmOraclePerm .vecInv M v (ij, zm, k, zv, out, w) =
      (ij, zm, k, zv - v k, out, w) := rfl

@[simp] public theorem mvmOraclePerm_symm_matFwd {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (i : Fin m) (j : Fin n) (zm : F)
    (k : Fin n) (zv : F) (out : Out) (w : W) :
    (mvmOraclePerm .matFwd M v).symm ((i, j), zm, k, zv, out, w) =
      ((i, j), zm - M i j, k, zv, out, w) := rfl

@[simp] public theorem mvmOraclePerm_symm_matInv {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (i : Fin m) (j : Fin n) (zm : F)
    (k : Fin n) (zv : F) (out : Out) (w : W) :
    (mvmOraclePerm .matInv M v).symm ((i, j), zm, k, zv, out, w) =
      ((i, j), zm + M i j, k, zv, out, w) := rfl

@[simp] public theorem mvmOraclePerm_symm_vecFwd {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (ij : Fin m × Fin n) (zm : F)
    (k : Fin n) (zv : F) (out : Out) (w : W) :
    (mvmOraclePerm .vecFwd M v).symm (ij, zm, k, zv, out, w) =
      (ij, zm, k, zv - v k, out, w) := rfl

@[simp] public theorem mvmOraclePerm_symm_vecInv {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (ij : Fin m × Fin n) (zm : F)
    (k : Fin n) (zv : F) (out : Out) (w : W) :
    (mvmOraclePerm .vecInv M v).symm (ij, zm, k, zv, out, w) =
      (ij, zm, k, zv + v k, out, w) := rfl

/-- Unitary oracle operator on `MvMState` for a single operation `op ∈ {U_M, U_M†, U_v, U_v†}`. -/
public noncomputable def mvmOracleUnitary {m n : ℕ} {F Out W : Type*}
    [AddGroup F] [Fintype F] [Fintype Out] [Fintype W]
    (op : MvMOracleOp) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    MvMState m n F Out W ≃ₗᵢ[ℂ] MvMState m n F Out W :=
  permUnitary (mvmOraclePerm op M v)

@[simp] public theorem mvmOracleUnitary_apply {m n : ℕ} {F Out W : Type*}
    [AddGroup F] [Fintype F] [Fintype Out] [Fintype W]
    (op : MvMOracleOp) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (ψ : MvMState m n F Out W) (b : MvMBasis m n F Out W) :
    (mvmOracleUnitary op M v ψ).ofLp b = ψ.ofLp ((mvmOraclePerm op M v).symm b) := by
  unfold mvmOracleUnitary
  exact permUnitary_apply _ _ _

/-- A quantum query algorithm with oracle access to `M ∈ F^{m × n}` (via `U_M`, `U_M†`) and
`v ∈ F^n` (via `U_v`, `U_v†`), producing an outcome in `Out` measured in the standard basis. -/
public structure QuantumQueryAlg (m n : ℕ) (F : Type) [AddGroup F] [Fintype F]
    (Out : Type) [Fintype Out] where
  /-- Finite workspace register type. -/
  W : Type
  /-- Finiteness of the workspace register. -/
  fintypeW : Fintype W
  /-- Decidable equality on the workspace register. -/
  decEqW : DecidableEq W
  /-- Exact sequence of oracle calls made by the algorithm. -/
  ops : List MvMOracleOp
  /-- Normalized initial quantum state `|ψ₀⟩`. -/
  init : MvMState m n F Out W
  /-- The initial state has unit norm. -/
  norm_init : ‖init‖ = 1
  /-- Input-independent unitaries applied before, between, and after oracle calls. -/
  steps : Fin (ops.length + 1) → (MvMState m n F Out W ≃ₗᵢ[ℂ] MvMState m n F Out W)

attribute [instance] QuantumQueryAlg.fintypeW QuantumQueryAlg.decEqW

/-- A quantum query algorithm for Matrix-Vector Multiplication (`Out = Fin m → F`). -/
public abbrev QuantumMvMAlg (m n : ℕ) (F : Type) [AddGroup F] [Fintype F] :=
  QuantumQueryAlg m n F (Fin m → F)

namespace QuantumQueryAlg

variable {m n : ℕ} {F Out : Type} [AddGroup F] [Fintype F] [Fintype Out]

/-- Total number of oracle queries (`U_M`, `U_M†`, `U_v`, `U_v†`). -/
public def totalQueries (A : QuantumQueryAlg m n F Out) : ℕ :=
  A.ops.length

/-- Number of queries to the matrix oracles `U_M` and `U_M†`. -/
public def matrixQueries (A : QuantumQueryAlg m n F Out) : ℕ :=
  A.ops.countP MvMOracleOp.isMatrix

/-- Number of queries to the vector oracles `U_v` and `U_v†`. -/
public def vectorQueries (A : QuantumQueryAlg m n F Out) : ℕ :=
  A.ops.countP MvMOracleOp.isVector

public theorem totalQueries_eq (A : QuantumQueryAlg m n F Out) :
    A.totalQueries = A.ops.length := by unfold totalQueries; rfl

public theorem matrixQueries_eq (A : QuantumQueryAlg m n F Out) :
    A.matrixQueries = A.ops.countP MvMOracleOp.isMatrix := by unfold matrixQueries; rfl

public theorem vectorQueries_eq (A : QuantumQueryAlg m n F Out) :
    A.vectorQueries = A.ops.countP MvMOracleOp.isVector := by unfold vectorQueries; rfl

public theorem matrixQueries_add_vectorQueries (A : QuantumQueryAlg m n F Out) :
    A.matrixQueries + A.vectorQueries = A.totalQueries := by
  simp only [matrixQueries, vectorQueries, totalQueries]
  induction A.ops with
  | nil => rfl
  | cons op tl ih =>
    cases op <;> simp [MvMOracleOp.isMatrix, MvMOracleOp.isVector, List.countP_cons] <;> omega

/-- State after executing the first `t` oracle calls (`0 ≤ t ≤ ops.length`). -/
public noncomputable def evalPrefix (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (t : ℕ) → t ≤ A.ops.length → MvMState m n F Out A.W
  | 0, _ => A.steps ⟨0, Nat.zero_lt_succ _⟩ A.init
  | t + 1, ht =>
      let prev := evalPrefix A M v t (Nat.le_of_succ_le ht)
      let op := A.ops.get ⟨t, ht⟩
      A.steps ⟨t + 1, Nat.succ_lt_succ ht⟩ (mvmOracleUnitary op M v prev)

@[simp] public theorem evalPrefix_zero (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (h0 : 0 ≤ A.ops.length) :
    A.evalPrefix M v 0 h0 = A.steps ⟨0, Nat.zero_lt_succ _⟩ A.init := by
  unfold evalPrefix; rfl

@[simp] public theorem evalPrefix_succ (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (t : ℕ) (ht : t + 1 ≤ A.ops.length) :
    A.evalPrefix M v (t + 1) ht =
      A.steps ⟨t + 1, Nat.succ_lt_succ ht⟩
        (mvmOracleUnitary (A.ops.get ⟨t, ht⟩) M v
          (A.evalPrefix M v t (Nat.le_of_succ_le ht))) := by
  rfl

/-- Final quantum state `ALG^{M, v} |ψ₀⟩`. -/
public noncomputable def eval (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) : MvMState m n F Out A.W :=
  A.evalPrefix M v A.ops.length le_rfl

public theorem eval_eq (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    A.eval M v = A.evalPrefix M v A.ops.length le_rfl := by
  unfold eval; rfl

public theorem norm_evalPrefix (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (t : ℕ) (ht : t ≤ A.ops.length) :
    ‖A.evalPrefix M v t ht‖ = 1 := by
  induction t with
  | zero =>
    simp only [evalPrefix, LinearIsometryEquiv.norm_map, A.norm_init]
  | succ t ih =>
    simp only [evalPrefix, LinearIsometryEquiv.norm_map]
    exact ih (Nat.le_of_succ_le ht)

/-- The final state of a quantum query algorithm always has unit norm. -/
public theorem norm_eval (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) : ‖A.eval M v‖ = 1 :=
  A.norm_evalPrefix M v A.ops.length le_rfl

/-- Orthogonal projection `Π_y` onto basis states with output register equal to `y`. -/
public noncomputable def outputProj [DecidableEq Out] {W : Type*}
    (y : Out) (ψ : MvMState m n F Out W) : MvMState m n F Out W :=
  WithLp.toLp 2 fun b => if b.2.2.2.2.1 = y then ψ.ofLp b else 0

/-- Measurement probability `‖Π_y (ALG^{M, v} |ψ₀⟩)‖²` of obtaining outcome `y` in the
standard basis (Definition 3.2). -/
public noncomputable def outputProb [DecidableEq Out] (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) : ℝ :=
  ‖outputProj y (A.eval M v)‖ ^ 2

public theorem outputProb_nonneg [DecidableEq Out] (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    0 ≤ A.outputProb M v y :=
  sq_nonneg _

public theorem outputProb_eq_sum [DecidableEq Out] (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    A.outputProb M v y =
      ∑ b : MvMBasis m n F Out A.W, if b.2.2.2.2.1 = y then ‖(A.eval M v).ofLp b‖ ^ 2 else 0 := by
  simp only [outputProb, EuclideanSpace.norm_sq_eq, outputProj]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

public theorem sum_outputProb [DecidableEq Out] (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    ∑ y : Out, A.outputProb M v y = 1 := by
  simp_rw [outputProb_eq_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ b : MvMBasis m n F Out A.W,
      (∑ y : Out, if b.2.2.2.2.1 = y then ‖(A.eval M v).ofLp b‖ ^ 2 else 0) =
        ‖(A.eval M v).ofLp b‖ ^ 2 := by
    intro b
    simp
  simp_rw [hinner]
  rw [← EuclideanSpace.norm_sq_eq, A.norm_eval M v, one_pow]

public theorem outputProb_le_one [DecidableEq Out] (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    A.outputProb M v y ≤ 1 := by
  rw [← A.sum_outputProb M v]
  exact Finset.single_le_sum (fun y' _ => A.outputProb_nonneg M v y') (mem_univ y)

/-- Output probability distribution (`PMF Out`) obtained by measuring the output register of
`A.eval M v` in the standard basis. -/
public noncomputable def outputPMF [DecidableEq Out] (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) : PMF Out :=
  PMF.ofFintype (fun y => ENNReal.ofReal (A.outputProb M v y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => A.outputProb_nonneg M v y),
      A.sum_outputProb M v, ENNReal.ofReal_one])

@[simp] public theorem outputPMF_apply [DecidableEq Out] (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    A.outputPMF M v y = ENNReal.ofReal (A.outputProb M v y) := by
  simp [outputPMF]

public theorem outputPMF_toReal [DecidableEq Out] (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    (A.outputPMF M v y).toReal = A.outputProb M v y := by
  simp [outputPMF, ENNReal.toReal_ofReal (A.outputProb_nonneg M v y)]

end QuantumQueryAlg

section MvMSuccess

variable {m n : ℕ} {F : Type} [Ring F] [Fintype F] [DecidableEq F]

/-- Worst-case success probability `‖Π_{Mv} (ALG^{M, v} |ψ₀⟩)‖²` on input `(M, v)`. -/
public noncomputable def successProb (A : QuantumMvMAlg m n F)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) : ℝ :=
  A.outputProb M v (M *ᵥ v)

public theorem successProb_eq (A : QuantumMvMAlg m n F)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    successProb A M v = A.outputProb M v (M *ᵥ v) := by
  unfold successProb; rfl

/-- **Definition 3.2 (Average-case success probability)**:
`E_{M ∈ F^{m × n}, v ∈ F^n}[‖Π_{Mv} (ALG^{M, v} |ψ₀⟩)‖²]`. -/
public noncomputable def avgSuccessProb (A : QuantumMvMAlg m n F) : ℝ :=
  (∑ M : Matrix (Fin m) (Fin n) F, ∑ v : Fin n → F, successProb A M v) /
    ((Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ) * (Fintype.card (Fin n → F) : ℝ))

public theorem avgSuccessProb_eq (A : QuantumMvMAlg m n F) :
    avgSuccessProb A =
      (∑ M : Matrix (Fin m) (Fin n) F, ∑ v : Fin n → F, successProb A M v) /
        ((Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ) * (Fintype.card (Fin n → F) : ℝ)) := by
  unfold avgSuccessProb; rfl

end MvMSuccess

/-- **Section 3.3 (Noisy quantum oracle)** for a function `f : F^n → F^m`:
a unitary `U` on `ℂ^{F^n × F^m}` satisfying
`U |x, z⟩ = β_succ x • |x, z + f x⟩ + β_fail x • |x, ψ x z⟩` with
`‖β_succ x‖² + ‖β_fail x‖² = 1` and `ψ x z` orthogonal to `|z + f x⟩`. -/
public structure NoisyQuantumOracle (n m : ℕ) (F : Type) [AddGroup F] [Fintype F]
    [DecidableEq F] (f : (Fin n → F) → (Fin m → F)) where
  /-- The underlying unitary operator on `ℂ^{(Fin n → F) × (Fin m → F)}`. -/
  unitary : EuclideanSpace ℂ ((Fin n → F) × (Fin m → F)) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ ((Fin n → F) × (Fin m → F))
  /-- Success amplitude `β_succ^x`. -/
  βSucc : (Fin n → F) → ℂ
  /-- Failure amplitude `β_fail^x`. -/
  βFail : (Fin n → F) → ℂ
  /-- Normalized error superposition `|ψ(x, z)⟩`. -/
  errState : (Fin n → F) → (Fin m → F) → EuclideanSpace ℂ (Fin m → F)
  /-- Amplitude normalization `‖β_succ^x‖² + ‖β_fail^x‖² = 1`. -/
  norm_sq_add : ∀ x, ‖βSucc x‖ ^ 2 + ‖βFail x‖ ^ 2 = 1
  /-- Error state is normalized. -/
  norm_err : ∀ x z, ‖errState x z‖ = 1
  /-- Error state has zero amplitude on the correct value `z + f(x)`. -/
  err_ortho : ∀ x z, (errState x z).ofLp (z + f x) = 0
  /-- Action of `unitary` on computational basis states `|x, z⟩`. -/
  apply_ket : ∀ x z x' y',
    (unitary (ket (x, z))).ofLp (x', y') =
      if x' = x then
        (if y' = z + f x then βSucc x else βFail x * (errState x z).ofLp y')
      else 0

/-- Measuring the second register of `NoisyQuantumOracle.unitary |x, z⟩` yields `z + f(x)`
with probability `‖β_succ^x‖²`. -/
public theorem NoisyQuantumOracle.prob_correct {n m : ℕ} {F : Type}
    [AddGroup F] [Fintype F] [DecidableEq F] {f : (Fin n → F) → (Fin m → F)}
    (U : NoisyQuantumOracle n m F f) (x : Fin n → F) (z : Fin m → F) :
    ‖(U.unitary (ket (x, z))).ofLp (x, z + f x)‖ ^ 2 = ‖U.βSucc x‖ ^ 2 := by
  simp [U.apply_ket]

/-! ### Section 4: Concatenation and Extraction of Matrices and Vectors -/

section Section4

variable {N d n : ℕ} {F : Type*} [AddGroup F] [Fintype F] [DecidableEq F]

/-- Row-wise concatenation of `N` matrices `M₀, …, M_{N-1} ∈ F^{d × n}` into `F^{(N*d) × n}`:
`M_{i, j} = (M_{⌊i / d⌋})_{i mod d, j}`. -/
public def rowConcatMat (hd : 0 < d) (Ms : Fin N → Matrix (Fin d) (Fin n) F) :
    Matrix (Fin (N * d)) (Fin n) F :=
  fun i j =>
    Ms ⟨i.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (Nat.mul_comm N d))⟩
      ⟨i.val % d, Nat.mod_lt i.val hd⟩ j

/-- Column-wise concatenation of `N` matrices `M₀, …, M_{N-1} ∈ F^{n × d}` into `F^{n × (N*d)}`:
`M_{i, j} = (M_{⌊j / d⌋})_{i, j mod d}`. -/
public def colConcatMat (hd : 0 < d) (Ms : Fin N → Matrix (Fin n) (Fin d) F) :
    Matrix (Fin n) (Fin (N * d)) F :=
  fun i j =>
    Ms ⟨j.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm N d))⟩
      i ⟨j.val % d, Nat.mod_lt j.val hd⟩

/-- Quotient gate `U_q` (Section 4.1): adds `⌊i / d⌋` (mod `N`) into the control register
`c : Fin N`. -/
public noncomputable def quotUnitary (hN : 0 < N) :
    EuclideanSpace ℂ (Fin (N * d) × Fin N × Fin d × Fin n × F) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (N * d) × Fin N × Fin d × Fin n × F) :=
  have : NeZero N := ⟨hN.ne'⟩
  permUnitary
    { toFun := fun ⟨i, c, r, j, z⟩ =>
        ⟨i, c + ⟨i.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (Nat.mul_comm N d))⟩,
          r, j, z⟩
      invFun := fun ⟨i, c, r, j, z⟩ =>
        ⟨i, c - ⟨i.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (Nat.mul_comm N d))⟩,
          r, j, z⟩
      left_inv := fun ⟨i, c, r, j, z⟩ => by simp
      right_inv := fun ⟨i, c, r, j, z⟩ => by simp }

/-- Remainder gate `U_r` (Section 4.1): adds `i mod d` (mod `d`) into the row-offset register
`r : Fin d`. -/
public noncomputable def remUnitary (hd : 0 < d) :
    EuclideanSpace ℂ (Fin (N * d) × Fin N × Fin d × Fin n × F) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (N * d) × Fin N × Fin d × Fin n × F) :=
  have : NeZero d := ⟨hd.ne'⟩
  permUnitary
    { toFun := fun ⟨i, c, r, j, z⟩ => ⟨i, c, r + ⟨i.val % d, Nat.mod_lt i.val hd⟩, j, z⟩
      invFun := fun ⟨i, c, r, j, z⟩ => ⟨i, c, r - ⟨i.val % d, Nat.mod_lt i.val hd⟩, j, z⟩
      left_inv := fun ⟨i, c, r, j, z⟩ => by simp
      right_inv := fun ⟨i, c, r, j, z⟩ => by simp }

/-- Multiplexor unitary `M` (Section 4.1) built from `N` matrix oracles `U₀, …, U_{N-1}`:
controlled on `c : Fin N`, applies `U_c` to `(r, j, z)`. This makes `1` controlled call to each
`U_c`. -/
public noncomputable def rowMultiplexor
    (Us : Fin N → ValueState (Fin d × Fin n) F Unit ≃ₗᵢ[ℂ] ValueState (Fin d × Fin n) F Unit) :
    EuclideanSpace ℂ (Fin (N * d) × Fin N × Fin d × Fin n × F) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (N * d) × Fin N × Fin d × Fin n × F) :=
  { toFun := fun ψ => WithLp.toLp 2 fun ⟨i, c, r, j, z⟩ =>
      (Us c (WithLp.toLp 2 fun p => ψ.ofLp (i, c, p.1.1, p.1.2, p.2.1))).ofLp ((r, j), z, ())
    invFun := fun ψ => WithLp.toLp 2 fun ⟨i, c, r, j, z⟩ =>
      ((Us c).symm (WithLp.toLp 2 fun p => ψ.ofLp (i, c, p.1.1, p.1.2, p.2.1))).ofLp
        ((r, j), z, ())
    map_add' := fun ψ₁ ψ₂ => by
      ext ⟨i, c, r, j, z⟩
      have hadd : (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
          (ψ₁ + ψ₂).ofLp (i, c, p.1.1, p.1.2, p.2.1)) =
          (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
            ψ₁.ofLp (i, c, p.1.1, p.1.2, p.2.1)) +
          (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
            ψ₂.ofLp (i, c, p.1.1, p.1.2, p.2.1)) := by ext p; rfl
      change (Us c _).ofLp ((r, j), z, ()) =
        (Us c _).ofLp ((r, j), z, ()) + (Us c _).ofLp ((r, j), z, ())
      rw [hadd, map_add]
      rfl
    map_smul' := fun a ψ => by
      ext ⟨i, c, r, j, z⟩
      have hsm : (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
          (a • ψ).ofLp (i, c, p.1.1, p.1.2, p.2.1)) =
          a • (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
            ψ.ofLp (i, c, p.1.1, p.1.2, p.2.1)) := by ext p; rfl
      change (Us c _).ofLp ((r, j), z, ()) = a * (Us c _).ofLp ((r, j), z, ())
      rw [hsm, map_smul]
      rfl
    left_inv := fun ψ => by
      ext ⟨i, c, r, j, z⟩
      have hslice : (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
          (Us c (WithLp.toLp 2 fun q : (Fin d × Fin n) × F × Unit =>
            ψ.ofLp (i, c, q.1.1, q.1.2, q.2.1))).ofLp ((p.1.1, p.1.2), p.2.1, ())) =
          Us c (WithLp.toLp 2 fun q : (Fin d × Fin n) × F × Unit =>
            ψ.ofLp (i, c, q.1.1, q.1.2, q.2.1)) := by
        ext ⟨⟨r', j'⟩, z', u'⟩; cases u'; rfl
      change ((Us c).symm _).ofLp ((r, j), z, ()) = ψ.ofLp (i, c, r, j, z)
      rw [hslice, LinearIsometryEquiv.symm_apply_apply]
    right_inv := fun ψ => by
      ext ⟨i, c, r, j, z⟩
      have hslice : (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
          ((Us c).symm (WithLp.toLp 2 fun q : (Fin d × Fin n) × F × Unit =>
            ψ.ofLp (i, c, q.1.1, q.1.2, q.2.1))).ofLp ((p.1.1, p.1.2), p.2.1, ())) =
          (Us c).symm (WithLp.toLp 2 fun q : (Fin d × Fin n) × F × Unit =>
            ψ.ofLp (i, c, q.1.1, q.1.2, q.2.1)) := by
        ext ⟨⟨r', j'⟩, z', u'⟩; cases u'; rfl
      change (Us c _).ofLp ((r, j), z, ()) = ψ.ofLp (i, c, r, j, z)
      rw [hslice, LinearIsometryEquiv.apply_symm_apply]
    norm_map' := fun ψ => by
      let e : (Fin (N * d) × Fin N × Fin d × Fin n × F) ≃
          ((Fin (N * d) × Fin N) × ((Fin d × Fin n) × F × Unit)) :=
        { toFun := fun ⟨i, c, r, j, z⟩ => ⟨⟨i, c⟩, ⟨⟨r, j⟩, z, ()⟩⟩
          invFun := fun ⟨⟨i, c⟩, ⟨⟨r, j⟩, z, ()⟩⟩ => ⟨i, c, r, j, z⟩
          left_inv := fun ⟨_, _, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, ()⟩⟩ => rfl }
      have hsq : ‖(WithLp.toLp 2 fun ⟨i, c, r, j, z⟩ =>
          (Us c (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
            ψ.ofLp (i, c, p.1.1, p.1.2, p.2.1))).ofLp ((r, j), z, ()) :
          EuclideanSpace ℂ (Fin (N * d) × Fin N × Fin d × Fin n × F))‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        conv_lhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        conv_rhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ⟨i, c⟩ _ => ?_
        have h2 := congrArg (fun t => t ^ 2)
          ((Us c).norm_map (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
            ψ.ofLp (i, c, p.1.1, p.1.2, p.2.1)))
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
        simpa [e] using h2
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- **Lemma 4.1 (Row-wise Matrix Concatenation)**: given `N` unitaries `U₀, …, U_{N-1}` providing
oracle access to `M₀, …, M_{N-1} ∈ F^{d × n}`, the circuit `U_q† ∘ U_r† ∘ M ∘ U_r ∘ U_q` makes
1 controlled query to each `U_k`, cleanly uncomputes its ancillas back to `|0, 0⟩`, and provides
oracle access to the row-wise concatenation `M ∈ F^{(N*d) × n}`:
`U |i, 0, 0, j, z⟩ = |i, 0, 0, j, z + (M_{⌊i/d⌋})_{i mod d, j}⟩`. -/
public theorem concat_lemma (hN : 0 < N) (hd : 0 < d)
    (Ms : Fin N → Matrix (Fin d) (Fin n) F)
    (Us : Fin N → ValueState (Fin d × Fin n) F Unit ≃ₗᵢ[ℂ] ValueState (Fin d × Fin n) F Unit)
    (hUs : ∀ k r j z, Us k (ket ((r, j), z, ())) = ket ((r, j), z + Ms k r j, ())) :
    let U := (quotUnitary (d := d) (F := F) (n := n) hN).trans
      ((remUnitary (N := N) (F := F) (n := n) hd).trans
      ((rowMultiplexor Us).trans
      ((remUnitary (N := N) (F := F) (n := n) hd).symm.trans
      (quotUnitary (d := d) (F := F) (n := n) hN).symm)))
    ∀ (i : Fin (N * d)) (j : Fin n) (z : F),
      U (ket (i, ⟨0, hN⟩, ⟨0, hd⟩, j, z)) =
        ket (i, ⟨0, hN⟩, ⟨0, hd⟩, j, z + rowConcatMat hd Ms i j) := by
  intro U i j z
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  let q : Fin N :=
    ⟨i.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (Nat.mul_comm N d))⟩
  let r : Fin d := ⟨i.val % d, Nat.mod_lt i.val hd⟩
  have h1 : quotUnitary (d := d) (F := F) (n := n) hN (ket (i, ⟨0, hN⟩, ⟨0, hd⟩, j, z)) =
      ket (i, q, ⟨0, hd⟩, j, z) := by
    rw [quotUnitary, permUnitary_ket]
    congr 1; simp [q, zero_add]
  have h2 : remUnitary (N := N) (F := F) (n := n) hd (ket (i, q, ⟨0, hd⟩, j, z)) =
      ket (i, q, r, j, z) := by
    rw [remUnitary, permUnitary_ket]
    congr 1; simp [r, zero_add]
  have h3 : rowMultiplexor Us (ket (i, q, r, j, z)) =
      ket (i, q, r, j, z + Ms q r j) := by
    ext ⟨i', c', r', j', z'⟩
    change (Us c' (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
        (ket (i, q, r, j, z) : EuclideanSpace ℂ _).ofLp (i', c', p.1.1, p.1.2, p.2.1))).ofLp
        ((r', j'), z', ()) =
      (ket (i, q, r, j, z + Ms q r j) : EuclideanSpace ℂ _).ofLp (i', c', r', j', z')
    by_cases hic : i' = i ∧ c' = q
    · rcases hic with ⟨hi', hc'⟩
      rw [hi', hc']
      have hslice : (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
          (ket (i, q, r, j, z) : EuclideanSpace ℂ _).ofLp (i, q, p.1.1, p.1.2, p.2.1)) =
          ket ((r, j), z, ()) := by
        ext ⟨⟨r'', j''⟩, z'', u''⟩
        cases u''
        simp [ket_apply, and_assoc]
      rw [hslice, hUs q r j z]
      simp [ket_apply, and_assoc]
    · have hzero : (WithLp.toLp 2 fun p : (Fin d × Fin n) × F × Unit =>
          (ket (i, q, r, j, z) : EuclideanSpace ℂ _).ofLp (i', c', p.1.1, p.1.2, p.2.1)) = 0 := by
        ext ⟨⟨r'', j''⟩, z'', u''⟩
        have hne : (i', c', r'', j'', z'') ≠ (i, q, r, j, z) := by
          intro h
          exact hic ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩
        simp [ket_apply, hne]
      have hne2 : (i', c', r', j', z') ≠ (i, q, r, j, z + Ms q r j) := by
        intro h
        exact hic ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩
      rw [hzero, map_zero]
      simp [ket_apply, hne2]
  have h4 : (remUnitary (N := N) (F := F) (n := n) hd).symm
      (ket (i, q, r, j, z + Ms q r j)) = ket (i, q, ⟨0, hd⟩, j, z + Ms q r j) := by
    rw [remUnitary, permUnitary_symm_ket]
    congr 1; simp [r, sub_self]
  have h5 : (quotUnitary (d := d) (F := F) (n := n) hN).symm
      (ket (i, q, ⟨0, hd⟩, j, z + Ms q r j)) =
      ket (i, ⟨0, hN⟩, ⟨0, hd⟩, j, z + Ms q r j) := by
    rw [quotUnitary, permUnitary_symm_ket]
    congr 1; simp [q, sub_self]
  simp only [U, LinearIsometryEquiv.trans_apply, h1, h2, h3, h4, h5, rowConcatMat, q, r]

/-- **Corollary 4.2 (Column-wise Matrix Concatenation)**: given `N` unitaries `U₀, …, U_{N-1}`
providing oracle access to `M₀, …, M_{N-1} ∈ F^{n × d}`, there is a unitary `U` making 1
controlled query to each `U_k` that provides oracle access to the column-wise concatenation
`M ∈ F^{n × (N*d)}`:
`U |i, j, 0, 0, z⟩ = |i, j, 0, 0, z + (M_{⌊j/d⌋})_{i, j mod d}⟩`. -/
public theorem concat_lemma_col (hN : 0 < N) (hd : 0 < d)
    (Ms : Fin N → Matrix (Fin n) (Fin d) F)
    (Us : Fin N → ValueState (Fin n × Fin d) F Unit ≃ₗᵢ[ℂ] ValueState (Fin n × Fin d) F Unit)
    (hUs : ∀ k i r z, Us k (ket ((i, r), z, ())) = ket ((i, r), z + Ms k i r, ())) :
    ∃ U : EuclideanSpace ℂ (Fin n × Fin (N * d) × Fin N × Fin d × F) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin n × Fin (N * d) × Fin N × Fin d × F),
      ∀ (i : Fin n) (j : Fin (N * d)) (z : F),
        U (ket (i, j, ⟨0, hN⟩, ⟨0, hd⟩, z)) =
          ket (i, j, ⟨0, hN⟩, ⟨0, hd⟩, z + colConcatMat hd Ms i j) := by
  let swapSmall : ((Fin d × Fin n) × F × Unit) ≃ ((Fin n × Fin d) × F × Unit) :=
    { toFun := fun ⟨⟨r, i⟩, z, u⟩ => ⟨⟨i, r⟩, z, u⟩
      invFun := fun ⟨⟨i, r⟩, z, u⟩ => ⟨⟨r, i⟩, z, u⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
  let UsT : Fin N → ValueState (Fin d × Fin n) F Unit ≃ₗᵢ[ℂ] ValueState (Fin d × Fin n) F Unit :=
    fun k => (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapSmall).trans
      ((Us k).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapSmall).symm)
  have hUsT : ∀ k r i z,
      UsT k (ket ((r, i), z, ())) = ket ((r, i), z + (Ms k).transpose r i, ()) := by
    intro k r i z
    simp only [UsT, LinearIsometryEquiv.trans_apply, piLpCongrLeft_ket, swapSmall,
      Equiv.coe_fn_mk, hUs k i r z, piLpCongrLeft_symm_ket, Equiv.coe_fn_symm_mk,
      Matrix.transpose_apply]
  have hrow := concat_lemma hN hd (fun k => (Ms k).transpose) UsT hUsT
  let Urow := (quotUnitary (d := d) (F := F) (n := n) hN).trans
    ((remUnitary (N := N) (F := F) (n := n) hd).trans
    ((rowMultiplexor UsT).trans
    ((remUnitary (N := N) (F := F) (n := n) hd).symm.trans
    (quotUnitary (d := d) (F := F) (n := n) hN).symm)))
  let swapBig : (Fin n × Fin (N * d) × Fin N × Fin d × F) ≃
      (Fin (N * d) × Fin N × Fin d × Fin n × F) :=
    { toFun := fun ⟨i, j, c, r, z⟩ => ⟨j, c, r, i, z⟩
      invFun := fun ⟨j, c, r, i, z⟩ => ⟨i, j, c, r, z⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  refine ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapBig).trans
    (Urow.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapBig).symm), ?_⟩
  intro i j z
  simp only [LinearIsometryEquiv.trans_apply, piLpCongrLeft_ket, swapBig, Equiv.coe_fn_mk]
  rw [hrow j i z, piLpCongrLeft_symm_ket]
  rfl

/-! ### Section 4.2: Extraction of Submatrices and Subvectors -/

/-- Adder unitary `ADD_p` shifting a `Fin n` index register cyclically by `p` (mod `n`). -/
public noncomputable def shiftIndexUnitary {α : Type*} [Fintype α]
    (hn : 0 < n) (p : ℕ) :
    EuclideanSpace ℂ (Fin n × α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × α) :=
  have : NeZero n := ⟨hn.ne'⟩
  permUnitary
    { toFun := fun ⟨i, a⟩ => ⟨i + Fin.ofNat n p, a⟩
      invFun := fun ⟨i, a⟩ => ⟨i - Fin.ofNat n p, a⟩
      left_inv := fun ⟨i, a⟩ => by simp
      right_inv := fun ⟨i, a⟩ => by simp }

/-- Submatrix `M' ∈ F^{d × n}` formed by rows `p, p + 1, …, p + d - 1` of `M ∈ F^{n × n}`. -/
public def submatrixRows {m n d : ℕ} (p : ℕ) (hpd : p + d ≤ m)
    (M : Matrix (Fin m) (Fin n) F) : Matrix (Fin d) (Fin n) F :=
  fun i j => M ⟨p + i.val, by omega⟩ j

/-- 2D block submatrix `M' ∈ F^{d₁ × d₂}` of `M ∈ F^{m × n}` starting at `(p₁, p₂)`. -/
public def submatrixBlock {m n d₁ d₂ : ℕ} (p₁ p₂ : ℕ) (h₁ : p₁ + d₁ ≤ m) (h₂ : p₂ + d₂ ≤ n)
    (M : Matrix (Fin m) (Fin n) F) : Matrix (Fin d₁) (Fin d₂) F :=
  fun i j => M ⟨p₁ + i.val, by omega⟩ ⟨p₂ + j.val, by omega⟩

/-- Subvector `v' ∈ F^d` formed by entries `p, p + 1, …, p + d - 1` of `v ∈ F^n`. -/
public def subvectorSlice {n d : ℕ} (p : ℕ) (hpd : p + d ≤ n)
    (v : Fin n → F) : Fin d → F :=
  fun i => v ⟨p + i.val, by omega⟩

/-- **Lemma 4.3 (Row-Block Matrix Extraction)**: given oracle `U_M` for `M ∈ F^{n × n}` and
`0 < d ≤ n`, `0 ≤ p ≤ n - d`, the unitary `(ADD_p† ⊗ I) ∘ U_M ∘ (ADD_p ⊗ I)` makes `1` query to
`U_M` and implements oracle access to the `d × n` submatrix `M'_{i, j} = M_{p + i, j}` on
`i < d`. -/
public theorem extraction_lemma (hn : 0 < n) (d p : ℕ) (hpd : p + d ≤ n)
    (M : Matrix (Fin n) (Fin n) F) :
    let addRow : EuclideanSpace ℂ (Fin n × Fin n × F) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin n × Fin n × F) :=
      shiftIndexUnitary hn p
    let toVal : (Fin n × Fin n × F) ≃ ((Fin n × Fin n) × F × Unit) :=
      { toFun := fun ⟨i, j, z⟩ => ⟨⟨i, j⟩, z, ()⟩
        invFun := fun ⟨⟨i, j⟩, z, ()⟩ => ⟨i, j, z⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _, ()⟩ => rfl }
    let liftUM : EuclideanSpace ℂ (Fin n × Fin n × F) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin n × Fin n × F) :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ toVal).trans
        ((matrixOracle (W := Unit) M).trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ toVal).symm)
    let U' := addRow.trans (liftUM.trans addRow.symm)
    ∀ (i : Fin d) (j : Fin n) (z : F),
      U' (ket (⟨i.val, by omega⟩, j, z)) =
        ket (⟨i.val, by omega⟩, j, z + submatrixRows p hpd M i j) := by
  intro addRow toVal liftUM U' i j z
  have : NeZero n := ⟨hn.ne'⟩
  have hadd_idx : (⟨i.val, by omega⟩ : Fin n) + Fin.ofNat n p = ⟨p + i.val, by omega⟩ := by
    ext
    simp only [Fin.val_add, Fin.val_ofNat]
    have hi : i.val < d := i.isLt
    have hpeq : p % n = p := Nat.mod_eq_of_lt (by omega)
    rw [hpeq, Nat.mod_eq_of_lt (by omega), add_comm]
  have h1 : addRow (ket (⟨i.val, by omega⟩, j, z)) = ket (⟨p + i.val, by omega⟩, j, z) := by
    simp only [addRow, shiftIndexUnitary, permUnitary_ket, Equiv.coe_fn_mk, hadd_idx]
  have h2 : liftUM (ket (⟨p + i.val, by omega⟩, j, z)) =
      ket (⟨p + i.val, by omega⟩, j, z + M ⟨p + i.val, by omega⟩ j) := by
    have ht1 : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ toVal
        (ket (⟨p + i.val, by omega⟩, j, z)) = ket ((⟨p + i.val, by omega⟩, j), z, ()) := by
      ext ⟨⟨i', j'⟩, z', u'⟩; cases u'; simp [toVal, ket_apply, and_assoc]
    have ht2 : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ toVal).symm
        (ket ((⟨p + i.val, by omega⟩, j), z + M ⟨p + i.val, by omega⟩ j, ())) =
        ket (⟨p + i.val, by omega⟩, j, z + M ⟨p + i.val, by omega⟩ j) := by
      ext ⟨i', j', z'⟩; simp [toVal, ket_apply, and_assoc]
    simp only [liftUM, LinearIsometryEquiv.trans_apply, ht1, matrixOracle_ket, ht2]
  have h3 : addRow.symm (ket (⟨p + i.val, by omega⟩, j, z + M ⟨p + i.val, by omega⟩ j)) =
      ket (⟨i.val, by omega⟩, j, z + M ⟨p + i.val, by omega⟩ j) := by
    apply addRow.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [addRow, shiftIndexUnitary, permUnitary_ket, Equiv.coe_fn_mk, hadd_idx]
  simp only [U', LinearIsometryEquiv.trans_apply, h1, h2, h3, submatrixRows]

/-- **Corollary 4.4 (Subvector Extraction)**: given oracle `U_v` for `v ∈ F^n` and `0 < d ≤ n`,
`0 ≤ p ≤ n - d`, the unitary `(ADD_p† ⊗ I) ∘ U_v ∘ (ADD_p ⊗ I)` makes `1` query to `U_v` and
implements oracle access to the subvector `v'_i = v_{p + i}` on `i < d`. -/
public theorem extraction_lemma_vector (hn : 0 < n) (d p : ℕ) (hpd : p + d ≤ n)
    (v : Fin n → F) :
    let addIdx : EuclideanSpace ℂ (Fin n × F) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × F) :=
      shiftIndexUnitary hn p
    let toVal : (Fin n × F) ≃ (Fin n × F × Unit) :=
      { toFun := fun ⟨i, z⟩ => ⟨i, z, ()⟩
        invFun := fun ⟨i, z, ()⟩ => ⟨i, z⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _, ()⟩ => rfl }
    let liftUv : EuclideanSpace ℂ (Fin n × F) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × F) :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ toVal).trans
        ((vectorOracle (W := Unit) v).trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ toVal).symm)
    let U' := addIdx.trans (liftUv.trans addIdx.symm)
    ∀ (i : Fin d) (z : F),
      U' (ket (⟨i.val, by omega⟩, z)) =
        ket (⟨i.val, by omega⟩, z + subvectorSlice p hpd v i) := by
  intro addIdx toVal liftUv U' i z
  have : NeZero n := ⟨hn.ne'⟩
  have hadd_idx : (⟨i.val, by omega⟩ : Fin n) + Fin.ofNat n p = ⟨p + i.val, by omega⟩ := by
    ext
    simp only [Fin.val_add, Fin.val_ofNat]
    have hi : i.val < d := i.isLt
    have hpeq : p % n = p := Nat.mod_eq_of_lt (by omega)
    rw [hpeq, Nat.mod_eq_of_lt (by omega), add_comm]
  have h1 : addIdx (ket (⟨i.val, by omega⟩, z)) = ket (⟨p + i.val, by omega⟩, z) := by
    simp only [addIdx, shiftIndexUnitary, permUnitary_ket, Equiv.coe_fn_mk, hadd_idx]
  have h2 : liftUv (ket (⟨p + i.val, by omega⟩, z)) =
      ket (⟨p + i.val, by omega⟩, z + v ⟨p + i.val, by omega⟩) := by
    have ht1 : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ toVal
        (ket (⟨p + i.val, by omega⟩, z)) = ket (⟨p + i.val, by omega⟩, z, ()) := by
      ext ⟨i', z', u'⟩; cases u'; simp [toVal, ket_apply]
    have ht2 : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ toVal).symm
        (ket (⟨p + i.val, by omega⟩, z + v ⟨p + i.val, by omega⟩, ())) =
        ket (⟨p + i.val, by omega⟩, z + v ⟨p + i.val, by omega⟩) := by
      ext ⟨i', z'⟩; simp [toVal, ket_apply]
    simp only [liftUv, LinearIsometryEquiv.trans_apply, ht1, vectorOracle_ket, ht2]
  have h3 : addIdx.symm (ket (⟨p + i.val, by omega⟩, z + v ⟨p + i.val, by omega⟩)) =
      ket (⟨i.val, by omega⟩, z + v ⟨p + i.val, by omega⟩) := by
    apply addIdx.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [addIdx, shiftIndexUnitary, permUnitary_ket, Equiv.coe_fn_mk, hadd_idx]
  simp only [U', LinearIsometryEquiv.trans_apply, h1, h2, h3, subvectorSlice]

end Section4

end Papers.arxiv_2510_15721
