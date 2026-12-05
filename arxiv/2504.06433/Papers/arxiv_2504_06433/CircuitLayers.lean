module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Padé, Stephen Fenner, Daniel Grier,
   Thomas Thierauf, "Tight bounds on depth-2 QAC-circuits computing parity", arXiv:2504.06433
   (v1), https://arxiv.org/abs/2504.06433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06433.QubitRegisters
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Quantum Circuits, Single-Qubit Gates, C-SIGN Layers, and QAC Computation
Formalizes single-qubit unitary gates (`SingleQubitGate`, `gateId`, `gatePauliX`, `gatePauliY`,
`gatePauliZ`, `gateHadamard`, `gateComp`, `gateAdjoint`, `IsSemiclassical`), single-qubit operators
and layers
(`singleQubitOp`, `subSingleQubitOp`, `czGate_singleton`, `exists_basis_of_isSemiclassical`,
`SingleQubitLayer`, `singleQubitLayerSubsetOp`, `singleQubitLayerOp`, `subSingleQubitLayerOp`,
`singleQubitLayerSubsetOp_union`), standard multi-qubit gates (`fanoutGate`, `parityGate`,
`toffoliGate`, `toffoliGate_two_eq_fanoutGate_one`, `parityGate_eq_hadamard_fanoutGate`,
`czGate_univ_eq_hadamard_toffoliGate`), controlled-phase and C-SIGN layers (`CPhaseLayer`,
`CZLayer`, `CZLayer.incidentGate`, `CZLayer.gateAt`,
`CPhaseLayer.op_ketTensorUniv_of_subset_or_subset`, `CZLayer.op_ketTensorUniv_of_subset_or_subset`,
`CZLayer.op_eq_erase_of_czGate_eq_self`, `CZLayer.restrict`).
## Source correspondence
- `main.tex` (`arXiv:2504.06433v1`): Section 2.2, Section 4, and Section 6
  (`IsSemiclassical`).
## Formalization Notes
None.
-/

@[expose] public section
open scoped InnerProductSpace
namespace Papers.arxiv_2504_06433
private lemma sum_bool {α : Type*} [AddCommMonoid α] (f : Bool → α) :
    (∑ b : Bool, f b) = f false + f true := by rw [Fintype.sum_bool, add_comm]
private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
private lemma inv_sq_sqrt2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
private lemma inv_sqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by rw [inv_pow, inv_sq_sqrt2]
private lemma inv_sqrt2_mul_self : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  simpa [sq] using inv_sqrt2_sq
private lemma half_add_half : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num

/-! ### Section 1: Single-Qubit Unitary Gates and Semiclassicality -/

section SingleQubitGates
/-- A $1$-qubit unitary gate represented by its $2 \times 2$ unitary matrix in the computational
basis indexed by `Bool` (`false` for $|0\rangle$, `true` for $|1\rangle$). -/
@[ext] structure SingleQubitGate where
  /-- The $2 \times 2$ complex unitary matrix representing the gate in the computational basis. -/
  mat : Matrix Bool Bool ℂ
  unitary : mat ∈ Matrix.unitaryGroup Bool ℂ

namespace SingleQubitGate
/-- Extensionality for `SingleQubitGate` by matrix entries. -/
lemma ext_entries {U V : SingleQubitGate} (h : ∀ a b : Bool, U.mat a b = V.mat a b) : U = V :=
  SingleQubitGate.ext (Matrix.ext fun a b ↦ h a b)
/-- Left unitary identity $U^* U = I_2$. -/
lemma star_mul_self (U : SingleQubitGate) : star U.mat * U.mat = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.unitary
/-- Right unitary identity $U U^* = I_2$. -/
lemma mul_star_self (U : SingleQubitGate) : U.mat * star U.mat = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.unitary
/-- Column inner-product orthonormality for `SingleQubitGate`. -/
lemma sum_star_mul (U : SingleQubitGate) (a b : Bool) :
    (∑ c : Bool, star (U.mat c a) * U.mat c b) = if a = b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun U.star_mul_self a) b
/-- Row inner-product orthonormality for `SingleQubitGate`. -/
lemma sum_mul_star (U : SingleQubitGate) (a b : Bool) :
    (∑ c : Bool, U.mat a c * star (U.mat b c)) = if a = b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun U.mul_star_self a) b
/-- Squared Euclidean norm of any column of `SingleQubitGate` equals $1$. -/
lemma sum_norm_sq_col (U : SingleQubitGate) (b : Bool) : (∑ a : Bool, ‖U.mat a b‖ ^ 2) = 1 := by
  have h := congrArg Complex.re (U.sum_star_mul b b)
  simp only [↓reduceIte, Complex.one_re, Complex.re_sum, re_star_mul_self] at h; exact h
/-- Squared Euclidean norm of any row of `SingleQubitGate` equals $1$. -/
lemma sum_norm_sq_row (U : SingleQubitGate) (a : Bool) : (∑ b : Bool, ‖U.mat a b‖ ^ 2) = 1 := by
  have h := congrArg Complex.re (U.sum_mul_star a a)
  simp only [↓reduceIte, Complex.one_re, Complex.re_sum] at h
  exact Eq.trans (Finset.sum_congr rfl fun b _ ↦ by rw [mul_comm, re_star_mul_self]) h
/-- Two-dimensional unitary norm preservation for a `SingleQubitGate`. -/
lemma norm_sq_two_add (U : SingleQubitGate) (u₀ u₁ : ℂ) :
    ‖U.mat false false * u₀ + U.mat false true * u₁‖ ^ 2 +
      ‖U.mat true false * u₀ + U.mat true true * u₁‖ ^ 2 = ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 := by
  have h00 := U.sum_star_mul false false; have h01 := U.sum_star_mul false true
  have h10 := U.sum_star_mul true false; have h11 := U.sum_star_mul true true
  simp only [sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at h00 h01 h10 h11
  have hc : star (U.mat false false * u₀ + U.mat false true * u₁) *
      (U.mat false false * u₀ + U.mat false true * u₁) +
      star (U.mat true false * u₀ + U.mat true true * u₁) *
      (U.mat true false * u₀ + U.mat true true * u₁) = star u₀ * u₀ + star u₁ * u₁ := by
    simp only [star_add, star_mul]
    linear_combination (star u₀ * u₀) * h00 + (star u₀ * u₁) * h01 +
      (star u₁ * u₀) * h10 + (star u₁ * u₁) * h11
  have hr := congrArg Complex.re hc
  simp only [Complex.add_re, re_star_mul_self] at hr; exact hr
/-- The $1$-qubit identity gate $I$. -/
def gateId : SingleQubitGate where mat := 1; unitary := one_mem _
@[simp, grind =] lemma gateId_mat (a b : Bool) :
    gateId.mat a b = if a = b then 1 else 0 := Matrix.one_apply
/-- The $1$-qubit Pauli-$Z$ gate $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def gatePauliZ : SingleQubitGate where
  mat := Matrix.of fun a b ↦
    match a, b with | false, false => 1 | false, true => 0 | true, false => 0 | true, true => -1
  unitary := by
    rw [Matrix.mem_unitaryGroup_iff']; ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
@[simp, grind =] lemma gatePauliZ_mat (a b : Bool) : gatePauliZ.mat a b =
    match a, b with | false, false => 1 | false, true => 0 | true, false => 0 | true, true => -1 :=
  rfl
/-- The $1$-qubit Pauli-$X$ gate $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def gatePauliX : SingleQubitGate where
  mat := Matrix.of fun a b ↦ if a = b then 0 else 1
  unitary := by
    rw [Matrix.mem_unitaryGroup_iff']; ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
@[simp, grind =] lemma gatePauliX_mat (a b : Bool) :
    gatePauliX.mat a b = if a = b then 0 else 1 := rfl
/-- The $1$-qubit Pauli-$Y$ gate $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
def gatePauliY : SingleQubitGate where
  mat := Matrix.of fun a b ↦
    match a, b with
    | false, false => 0
    | false, true => -Complex.I
    | true, false => Complex.I
    | true, true => 0
  unitary := by
    rw [Matrix.mem_unitaryGroup_iff']; ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
@[simp, grind =] lemma gatePauliY_mat (a b : Bool) : gatePauliY.mat a b =
    match a, b with
    | false, false => 0
    | false, true => -Complex.I
    | true, false => Complex.I
    | true, true => 0 :=
  rfl

/-- The $1$-qubit Hadamard gate $H = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1
\end{pmatrix}$. -/
noncomputable def gateHadamard : SingleQubitGate where
  mat := Matrix.of fun a b ↦
    if a = true ∧ b = true then -(Real.sqrt 2 : ℂ)⁻¹ else (Real.sqrt 2 : ℂ)⁻¹
  unitary := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, inv_sqrt2_mul_self, half_add_half]
@[simp, grind =] lemma gateHadamard_mat (a b : Bool) : gateHadamard.mat a b =
    if a = true ∧ b = true then -(Real.sqrt 2 : ℂ)⁻¹ else (Real.sqrt 2 : ℂ)⁻¹ := rfl
lemma gateHadamard_mat_eq_bitSpin (a b : Bool) : gateHadamard.mat a b =
    (Real.sqrt 2 : ℂ)⁻¹ * (QuantumInformation.bitSpin (a && b) : ℂ) := by
  cases a <;> cases b <;> simp
/-- Composition $U \cdot V$ of two single-qubit unitary gates. -/
def gateComp (U V : SingleQubitGate) : SingleQubitGate where
  mat := U.mat * V.mat; unitary := mul_mem U.unitary V.unitary
@[simp, grind =] lemma gateComp_mat (U V : SingleQubitGate) (a b : Bool) :
    (U.gateComp V).mat a b = ∑ c : Bool, U.mat a c * V.mat c b := Matrix.mul_apply
/-- Adjoint (Hermitian conjugate) $U^*$ of a single-qubit unitary gate. -/
def gateAdjoint (U : SingleQubitGate) : SingleQubitGate where
  mat := star U.mat; unitary := by rw [Matrix.mem_unitaryGroup_iff', star_star]; exact
    U.mul_star_self
@[simp, grind =] lemma gateAdjoint_mat (U : SingleQubitGate) (a b : Bool) :
    U.gateAdjoint.mat a b = star (U.mat b a) := rfl
@[simp] lemma gateComp_gateAdjoint (U : SingleQubitGate) :
    U.gateComp U.gateAdjoint = gateId := SingleQubitGate.ext U.mul_star_self
@[simp] lemma gateAdjoint_gateComp (U : SingleQubitGate) :
    U.gateAdjoint.gateComp U = gateId := SingleQubitGate.ext U.star_mul_self
@[simp] lemma gateAdjoint_gateAdjoint (U : SingleQubitGate) :
    U.gateAdjoint.gateAdjoint = U := SingleQubitGate.ext (star_star U.mat)
@[simp] lemma gateId_gateComp (U : SingleQubitGate) :
    gateId.gateComp U = U := SingleQubitGate.ext (one_mul U.mat)
@[simp] lemma gateComp_gateId (U : SingleQubitGate) :
    U.gateComp gateId = U := SingleQubitGate.ext (mul_one U.mat)
lemma gateComp_assoc (U V W : SingleQubitGate) :
    (U.gateComp V).gateComp W = U.gateComp (V.gateComp W) :=
  SingleQubitGate.ext (mul_assoc U.mat V.mat W.mat)
@[simp] lemma gatePauliZ_gateComp_self : gatePauliZ.gateComp gatePauliZ = gateId := by
  ext a b; cases a <;> cases b <;> simp
@[simp] lemma gatePauliX_gateComp_self : gatePauliX.gateComp gatePauliX = gateId := by
  ext a b; cases a <;> cases b <;> simp
@[simp] lemma gatePauliY_gateComp_self : gatePauliY.gateComp gatePauliY = gateId := by
  ext a b; cases a <;> cases b <;> simp
@[simp] lemma gateHadamard_gateComp_self : gateHadamard.gateComp gateHadamard = gateId := by
  ext a b; cases a <;> cases b <;> simp [inv_sqrt2_mul_self, half_add_half]
@[simp] lemma gateHadamard_gateComp_gatePauliZ_gateComp_gateHadamard :
    gateHadamard.gateComp (gatePauliZ.gateComp gateHadamard) = gatePauliX := by
  ext a b; cases a <;> cases b <;> simp [inv_sqrt2_mul_self, half_add_half]
end SingleQubitGate

/-- A $1$-qubit unitary gate $U$ is *semiclassical* if its computational-basis matrix has two zero
entries (either anti-diagonal or diagonal). -/
def IsSemiclassical (U : SingleQubitGate) : Prop :=
  (U.mat false false = 0 ∧ U.mat true true = 0) ∨ (U.mat false true = 0 ∧ U.mat true false = 0)
/-- Definitional unfolding of `IsSemiclassical`. -/
lemma isSemiclassical_iff (U : SingleQubitGate) : IsSemiclassical U ↔
    (U.mat false false = 0 ∧ U.mat true true = 0) ∨ (U.mat false true = 0 ∧ U.mat true false = 0) :=
  Iff.rfl

/-- A $1$-qubit unitary gate $U$ is semiclassical if and only if its adjoint $U^*$ is semiclassical.
-/
theorem isSemiclassical_adjoint_iff (U : SingleQubitGate) :
    IsSemiclassical U.gateAdjoint ↔ IsSemiclassical U := by
  simp only [isSemiclassical_iff, SingleQubitGate.gateAdjoint_mat, star_eq_zero]
  exact or_congr Iff.rfl and_comm
end SingleQubitGates

/-! ### Section 2: Single-Qubit Operators and Operator Layers -/

section SingleQubitOperators
private lemma norm_sq_sum_eq_of_unitary_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (U : SingleQubitGate) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    (∑ y : ι → Bool, ‖∑ b : Bool, U.mat (y j) b * ψ.ofLp (Function.update y j b)‖ ^ 2) =
      ∑ y : ι → Bool, ‖ψ.ofLp y‖ ^ 2 := by
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun y ↦ Function.update y j (!y j), invFun := fun y ↦ Function.update y j (!y j)
      left_inv := fun y ↦ by simp, right_inv := fun y ↦ by simp }
  have hdouble : ∀ g : (ι → Bool) → ℝ, 2 * (∑ y : ι → Bool, g y) =
      ∑ y : ι → Bool, (g (Function.update y j false) + g (Function.update y j true)) := fun g ↦ by
    have hflip : (∑ y : ι → Bool, g (flip y)) = ∑ y : ι → Bool, g y :=
      Fintype.sum_equiv flip (fun y ↦ g (flip y)) g fun _ ↦ rfl
    conv_lhs => rw [two_mul]; arg 2; rw [← hflip]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_; cases hy : y j
    · have h0 : Function.update y j false = y := by rw [← hy, Function.update_eq_self]
      simp [flip, hy, h0]
    · have h1 : Function.update y j true = y := by rw [← hy, Function.update_eq_self]
      simp [flip, hy, h1, add_comm]
  have h2 := hdouble (fun y ↦ ‖∑ b : Bool, U.mat (y j) b * ψ.ofLp (Function.update y j b)‖ ^ 2)
  have h1 := hdouble (fun y ↦ ‖ψ.ofLp y‖ ^ 2)
  have heq : (∑ y : ι → Bool, (‖∑ b : Bool, U.mat (Function.update y j false j) b *
      ψ.ofLp (Function.update (Function.update y j false) j b)‖ ^ 2 + ‖∑ b : Bool,
      U.mat (Function.update y j true j) b *
      ψ.ofLp (Function.update (Function.update y j true) j b)‖ ^ 2)) = ∑ y : ι → Bool,
      (‖ψ.ofLp (Function.update y j false)‖ ^ 2 + ‖ψ.ofLp (Function.update y j true)‖ ^ 2) :=
    Finset.sum_congr rfl fun y _ ↦ by
      simp only [Function.update_self, Function.update_idem, sum_bool]
      exact U.norm_sq_two_add _ _
  linarith
/-- Lift a single-qubit $2 \times 2$ unitary matrix acting on coordinate `j : ι` to
`EuclideanSpace ℂ (ι → Bool)`. -/
def qubitUpdateOp {ι : Type*} [DecidableEq ι] (j : ι) (U : SingleQubitGate) :
    EuclideanSpace ℂ (ι → Bool) →ₗ[ℂ] EuclideanSpace ℂ (ι → Bool) where
  toFun ψ := WithLp.toLp 2 (fun y ↦ ∑ b : Bool, U.mat (y j) b * ψ.ofLp (Function.update y j b))
  map_add' _ _ := by ext y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext y; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma qubitUpdateOp_gateId {ι : Type*} [DecidableEq ι] (j : ι) :
    qubitUpdateOp j SingleQubitGate.gateId = LinearMap.id := by ext ψ y; simp [qubitUpdateOp]
private lemma qubitUpdateOp_comp {ι : Type*} [DecidableEq ι]
    (j : ι) (U V : SingleQubitGate) :
    qubitUpdateOp j U ∘ₗ qubitUpdateOp j V = qubitUpdateOp j (U.gateComp V) := by
  ext ψ y; simp only [LinearMap.comp_apply, qubitUpdateOp, LinearMap.coe_mk, AddHom.coe_mk,
    SingleQubitGate.gateComp_mat, Finset.mul_sum, Finset.sum_mul,
    Function.update_self, Function.update_idem]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma norm_qubitUpdateOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (U : SingleQubitGate) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    ‖qubitUpdateOp j U ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (norm_sq_sum_eq_of_unitary_action j U ψ)
lemma qubitUpdateOp_comm {ι : Type*} [DecidableEq ι]
    {i k : ι} (hik : i ≠ k) (U V : SingleQubitGate) :
    qubitUpdateOp i U ∘ₗ qubitUpdateOp k V = qubitUpdateOp k V ∘ₗ qubitUpdateOp i U := by
  ext ψ y
  simp only [LinearMap.comp_apply, qubitUpdateOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Function.update_of_ne hik.symm, Function.update_of_ne hik, Function.update_comm hik]; ring

/-- Linear operator on `QuantumInformation.QubitSpace r` applying a `SingleQubitGate` $U$ to qubit
$j \in \mathrm{Fin}\,r$ and the identity to all other qubits. -/
def singleQubitOp {r : ℕ} (j : Fin r) (U : SingleQubitGate) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r := qubitUpdateOp j U
/-- Coordinate evaluation of `singleQubitOp`. -/
@[simp, grind =] lemma singleQubitOp_apply {r : ℕ} (j : Fin r) (U : SingleQubitGate)
    (ψ : QuantumInformation.QubitSpace r) (y : Fin r → Bool) :
    (singleQubitOp j U ψ).ofLp y = ∑ b : Bool, U.mat (y j) b * ψ.ofLp (Function.update y j b) := rfl

/-- Subsystem linear operator on `SubQubitSpace A` applying a `SingleQubitGate` $U$ to qubit $j \in
A$ and the identity to all other qubits in $A$. -/
def subSingleQubitOp {r : ℕ} {A : Finset (Fin r)} (j : A) (U : SingleQubitGate) :
    SubQubitSpace A →ₗ[ℂ] SubQubitSpace A := qubitUpdateOp j U
/-- Coordinate evaluation of `subSingleQubitOp`. -/
@[simp, grind =] lemma subSingleQubitOp_apply {r : ℕ} {A : Finset (Fin r)} (j : A)
    (U : SingleQubitGate) (ψ : SubQubitSpace A) (y : A → Bool) :
    (subSingleQubitOp j U ψ).ofLp y =
      ∑ b : Bool, U.mat (y j) b * ψ.ofLp (Function.update y j b) := rfl
@[simp] lemma singleQubitOp_gateId {r : ℕ} (j : Fin r) :
    singleQubitOp j SingleQubitGate.gateId = LinearMap.id := qubitUpdateOp_gateId j
@[simp] lemma subSingleQubitOp_gateId {r : ℕ} {A : Finset (Fin r)} (j : A) :
    subSingleQubitOp j SingleQubitGate.gateId = LinearMap.id := qubitUpdateOp_gateId j
lemma singleQubitOp_comp {r : ℕ} (j : Fin r) (U V : SingleQubitGate) :
    singleQubitOp j U ∘ₗ singleQubitOp j V = singleQubitOp j (U.gateComp V) :=
  qubitUpdateOp_comp j U V
lemma subSingleQubitOp_comp {r : ℕ} {A : Finset (Fin r)} (j : A) (U V : SingleQubitGate) :
    subSingleQubitOp j U ∘ₗ subSingleQubitOp j V = subSingleQubitOp j (U.gateComp V) :=
  qubitUpdateOp_comp j U V
@[simp] lemma singleQubitOp_gateAdjoint_comp {r : ℕ} (j : Fin r) (U : SingleQubitGate) :
    singleQubitOp j U.gateAdjoint ∘ₗ singleQubitOp j U = LinearMap.id := by
  rw [singleQubitOp_comp, SingleQubitGate.gateAdjoint_gateComp, singleQubitOp_gateId]
@[simp] lemma singleQubitOp_comp_gateAdjoint {r : ℕ} (j : Fin r) (U : SingleQubitGate) :
    singleQubitOp j U ∘ₗ singleQubitOp j U.gateAdjoint = LinearMap.id := by
  rw [singleQubitOp_comp, SingleQubitGate.gateComp_gateAdjoint, singleQubitOp_gateId]
@[simp] lemma subSingleQubitOp_gateAdjoint_comp {r : ℕ} {A : Finset (Fin r)} (j : A)
    (U : SingleQubitGate) : subSingleQubitOp j U.gateAdjoint ∘ₗ subSingleQubitOp j U = LinearMap.id
      := by
  rw [subSingleQubitOp_comp, SingleQubitGate.gateAdjoint_gateComp, subSingleQubitOp_gateId]
@[simp] lemma subSingleQubitOp_comp_gateAdjoint {r : ℕ} {A : Finset (Fin r)} (j : A)
    (U : SingleQubitGate) : subSingleQubitOp j U ∘ₗ subSingleQubitOp j U.gateAdjoint = LinearMap.id
      := by
  rw [subSingleQubitOp_comp, SingleQubitGate.gateComp_gateAdjoint, subSingleQubitOp_gateId]
/-- Every `singleQubitOp` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_singleQubitOp {r : ℕ} (j : Fin r) (U : SingleQubitGate)
    (ψ : QuantumInformation.QubitSpace r) : ‖singleQubitOp j U ψ‖ = ‖ψ‖ := norm_qubitUpdateOp j U ψ
/-- Every `subSingleQubitOp` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_subSingleQubitOp {r : ℕ} {A : Finset (Fin r)} (j : A) (U : SingleQubitGate)
    (ψ : SubQubitSpace A) : ‖subSingleQubitOp j U ψ‖ = ‖ψ‖ := norm_qubitUpdateOp j U ψ
/-- Single-qubit operators acting on distinct qubits commute. -/
lemma singleQubitOp_comm {r : ℕ} {i j : Fin r} (hij : i ≠ j) (U V : SingleQubitGate) :
    singleQubitOp i U ∘ₗ singleQubitOp j V = singleQubitOp j V ∘ₗ singleQubitOp i U :=
  qubitUpdateOp_comm hij U V
/-- Subsystem single-qubit operators acting on distinct qubits commute. -/
lemma subSingleQubitOp_comm {r : ℕ} {A : Finset (Fin r)} {i j : A} (hij : i ≠ j)
    (U V : SingleQubitGate) :
    subSingleQubitOp i U ∘ₗ subSingleQubitOp j V = subSingleQubitOp j V ∘ₗ subSingleQubitOp i U :=
  qubitUpdateOp_comm hij U V
/-- A $1$-qubit C-SIGN gate on `{j}` coincides with `singleQubitOp j SingleQubitGate.gatePauliZ`. -/
lemma czGate_singleton {r : ℕ} (j : Fin r) :
    czGate {j} = singleQubitOp j SingleQubitGate.gatePauliZ := by
  ext ψ y; rw [czGate_apply, singleQubitOp_apply, sum_bool]
  simp only [Finset.mem_singleton, forall_eq, SingleQubitGate.gatePauliZ_mat]; cases hy : y j
  · have hup : Function.update y j false = y := by rw [← hy, Function.update_eq_self]
    simp [hup]
  · have hup : Function.update y j true = y := by rw [← hy, Function.update_eq_self]
    simp [hup]
private lemma fin_one_fun_eq {a b : Bool} : ((fun _ : Fin 1 ↦ a) = (fun _ : Fin 1 ↦ b)) ↔ a = b :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ h ▸ rfl⟩
private lemma fin_one_update (a b : Bool) :
    Function.update (fun _ : Fin 1 ↦ a) 0 b = (fun _ : Fin 1 ↦ b) :=
  funext fun i ↦ by rw [Subsingleton.elim i 0]; simp
private lemma unit_norm_of_col_zero (U : SingleQubitGate) (a c : Bool)
    (hzero : U.mat (!c) a = 0) : ‖U.mat c a‖ = 1 := by
  have hcol := U.sum_norm_sq_col a; rw [sum_bool] at hcol
  cases c <;> simp only [Bool.not_false, Bool.not_true] at hzero
  · have h0 : ‖U.mat true a‖ ^ 2 = 0 := by simp [hzero]
    have hsq : ‖U.mat false a‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (U.mat false a)]
  · have h0 : ‖U.mat false a‖ ^ 2 = 0 := by simp [hzero]
    have hsq : ‖U.mat true a‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (U.mat true a)]
private lemma exists_basis_of_col_zero (U : SingleQubitGate) (b : Bool) (hzero : U.mat (!b) false =
    0) :
    ∃ (c : ℂ) (b' : Bool), ‖c‖ = 1 ∧
      singleQubitOp (0 : Fin 1) U (QuantumInformation.ket (fun _ : Fin 1 ↦ false)) =
        c • QuantumInformation.ket (fun _ : Fin 1 ↦ b') := by
  refine ⟨U.mat b false, b, unit_norm_of_col_zero U false b hzero, ?_⟩; ext y
  have hy : y = (fun _ : Fin 1 ↦ y 0) := funext fun i ↦ by rw [Subsingleton.elim i 0]
  conv_lhs => rw [hy]
  conv_rhs => rw [hy]
  rw [singleQubitOp_apply]; simp only [QuantumInformation.ket_apply, PiLp.smul_apply, smul_eq_mul,
      sum_bool, fin_one_update, fin_one_fun_eq]
  cases b <;> simp only [Bool.not_false,
      Bool.not_true] at hzero <;> cases hy0 : y 0 <;> simp [hzero]

/-- A semiclassical $1$-qubit gate maps $|0\rangle$ to a phase multiple of a computational basis
state. -/
theorem exists_basis_of_isSemiclassical {U : SingleQubitGate} (hU : IsSemiclassical U) :
    ∃ (c : ℂ) (b : Bool), ‖c‖ = 1 ∧
      singleQubitOp (0 : Fin 1) U (QuantumInformation.ket (fun _ : Fin 1 ↦ false)) =
        c • QuantumInformation.ket (fun _ : Fin 1 ↦ b) := by
  rcases hU with ⟨hff, _⟩ | ⟨_, htf⟩
  · exact exists_basis_of_col_zero U true hff
  · exact exists_basis_of_col_zero U false htf
private lemma subSingleQubitOp_singleton_of_zero {r : ℕ} (j : Fin r)
    {U : SingleQubitGate} (a c : Bool) (hzero : U.mat (!c) a = 0) :
    ‖U.mat c a‖ = 1 ∧ subSingleQubitOp ⟨j, Finset.mem_singleton_self j⟩ U (subKet {j} (fun _ ↦ a)) =
        U.mat c a • subKet {j} (fun _ ↦ c) := by
  refine ⟨unit_norm_of_col_zero U a c hzero, ?_⟩; ext y
  have hsub : ∀ u v : ({j} : Finset (Fin r)) → Bool,
      u = v ↔ u ⟨j, Finset.mem_singleton_self j⟩ = v ⟨j, Finset.mem_singleton_self j⟩ :=
    fun u v ↦ ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun ⟨k, hk⟩ ↦ (Finset.mem_singleton.mp hk) ▸ h⟩
  rw [subSingleQubitOp_apply, sum_bool, PiLp.smul_apply, smul_eq_mul, subKet_apply, subKet_apply,
      subKet_apply]
  simp only [hsub, Function.update_self]
  cases a <;> cases c <;> cases hy : y ⟨j, Finset.mem_singleton_self j⟩ <;> simp_all

/-- A semiclassical $1$-qubit gate maps any singleton-subsystem basis ket $|a\rangle_{\{j\}}$ to a
phase multiple of a singleton-subsystem basis ket $|b\rangle_{\{j\}}$. -/
lemma exists_subKet_of_isSemiclassical {r : ℕ} (j : Fin r) {U : SingleQubitGate}
    (hU : IsSemiclassical U) (a : Bool) :
    ∃ (c : ℂ) (b : Bool), ‖c‖ = 1 ∧
      subSingleQubitOp ⟨j, Finset.mem_singleton_self j⟩ U (subKet {j} (fun _ ↦ a)) =
        c • subKet {j} (fun _ ↦ b) := by
  cases a
  · rcases hU with ⟨hff, _⟩ | ⟨_, htf⟩
    · exact ⟨U.mat true false, true, subSingleQubitOp_singleton_of_zero j false true hff⟩
    · exact ⟨U.mat false false, false, subSingleQubitOp_singleton_of_zero j false false htf⟩
  · rcases hU with ⟨_, htt⟩ | ⟨hft, _⟩
    · exact ⟨U.mat false true, false, subSingleQubitOp_singleton_of_zero j true false htt⟩
    · exact ⟨U.mat true true, true, subSingleQubitOp_singleton_of_zero j true true hft⟩
/-- Left tensor-factor compatibility for `singleQubitOp` across a bipartition `{A, B}`. -/
lemma singleQubitOp_ketTensorUniv_left {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (j : A) (U : SingleQubitGate) (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    singleQubitOp j.1 U (ketTensorUniv hAB hcov ψA ψB) =
      ketTensorUniv hAB hcov (subSingleQubitOp j U ψA) ψB := by
  ext y; rw [singleQubitOp_apply, ketTensorUniv_apply, subSingleQubitOp_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : (fun i : A ↦ Function.update y j.1 b i.1) = Function.update (fun i : A ↦ y i.1) j b :=
    funext fun i ↦ by
      by_cases hi : i = j
      · subst hi; simp
      · simp [Function.update_of_ne hi, Function.update_of_ne (fun h ↦ hi (Subtype.ext h))]
  have h2 : (fun k : B ↦ Function.update y j.1 b k.1) = fun k : B ↦ y k.1 :=
    funext fun k ↦
      Function.update_of_ne (fun h : k.1 = j.1 ↦ Finset.disjoint_left.mp hAB j.2 (h ▸ k.2)) b y
  rw [ketTensorUniv_apply, h1, h2]; ring
/-- Right tensor-factor compatibility for `singleQubitOp` across a bipartition `{A, B}`. -/
lemma singleQubitOp_ketTensorUniv_right {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (j : B) (U : SingleQubitGate) (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    singleQubitOp j.1 U (ketTensorUniv hAB hcov ψA ψB) =
      ketTensorUniv hAB hcov ψA (subSingleQubitOp j U ψB) := by
  ext y; rw [singleQubitOp_apply, ketTensorUniv_apply, subSingleQubitOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : (fun i : A ↦ Function.update y j.1 b i.1) = fun i : A ↦ y i.1 :=
    funext fun i ↦
      Function.update_of_ne (fun h : i.1 = j.1 ↦ Finset.disjoint_left.mp hAB i.2 (h ▸ j.2)) b y
  have h2 : (fun k : B ↦ Function.update y j.1 b k.1) = Function.update (fun k : B ↦ y k.1) j b :=
    funext fun k ↦ by
      by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk, Function.update_of_ne (fun h ↦ hk (Subtype.ext h))]
  rw [ketTensorUniv_apply, h1, h2]; ring
/-- A layer of $1$-qubit gates assigning a `SingleQubitGate` to each qubit in `Fin r`. -/
abbrev SingleQubitLayer (r : ℕ) : Type := Fin r → SingleQubitGate
/-- Sequential composition of single-qubit operators from `L` over the qubit subset `S`. -/
def layerSubsetOp {ι : Type*} [DecidableEq ι] (L : ι → SingleQubitGate) (S : Finset ι) :
    EuclideanSpace ℂ (ι → Bool) →ₗ[ℂ] EuclideanSpace ℂ (ι → Bool) :=
  S.noncommProd (fun j ↦ qubitUpdateOp j (L j))
    (fun i _ k _ hik ↦ qubitUpdateOp_comm hik (L i) (L k))
private lemma layerSubsetOp_empty {ι : Type*} [DecidableEq ι]
    (L : ι → SingleQubitGate) : layerSubsetOp L ∅ = LinearMap.id := Finset.noncommProd_empty _ _
private lemma layerSubsetOp_insert {ι : Type*} [DecidableEq ι]
    (L : ι → SingleQubitGate) {j : ι} {S : Finset ι} (hj : j ∉ S) :
    layerSubsetOp L (insert j S) = qubitUpdateOp j (L j) ∘ₗ layerSubsetOp L S :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hj
private lemma norm_layerSubsetOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ι → SingleQubitGate) (S : Finset ι) (ψ : EuclideanSpace ℂ (ι → Bool)) :
    ‖layerSubsetOp L S ψ‖ = ‖ψ‖ := by
  induction S using Finset.induction with
  | empty => simp [layerSubsetOp_empty]
  | insert j S hj ih =>
      rw [layerSubsetOp_insert L hj, LinearMap.comp_apply, norm_qubitUpdateOp, ih]
private lemma layerSubsetOp_adjoint_comp {ι : Type*} [DecidableEq ι]
    (L : ι → SingleQubitGate) (S : Finset ι) :
    layerSubsetOp (fun j ↦ (L j).gateAdjoint) S ∘ₗ layerSubsetOp L S = LinearMap.id := by
  induction S using Finset.induction with
  | empty => simp [layerSubsetOp_empty]
  | insert j S hj ih =>
      have hcomm : layerSubsetOp (fun k ↦ (L k).gateAdjoint) S ∘ₗ qubitUpdateOp j (L j) =
          qubitUpdateOp j (L j) ∘ₗ layerSubsetOp (fun k ↦ (L k).gateAdjoint) S :=
        (Finset.noncommProd_commute S (fun k ↦
            qubitUpdateOp k (L k).gateAdjoint) _ (qubitUpdateOp j (L j))
          fun k hk ↦ qubitUpdateOp_comm (fun h ↦
              hj (by subst h; exact hk)) (L j) (L k).gateAdjoint).symm
      ext ψ y; rw [layerSubsetOp_insert _ hj,
          layerSubsetOp_insert _ hj]; simp only [LinearMap.comp_apply]
      have hcomm_app := congrFun (congrArg DFunLike.coe hcomm) (layerSubsetOp L S ψ)
      simp only [LinearMap.comp_apply] at hcomm_app
      rw [hcomm_app, ← LinearMap.comp_apply (qubitUpdateOp j (L j).gateAdjoint), qubitUpdateOp_comp,
        SingleQubitGate.gateAdjoint_gateComp, qubitUpdateOp_gateId, LinearMap.id_apply]
      exact congrArg (·.ofLp y) (congrFun (congrArg DFunLike.coe ih) ψ)

/-- Tensor product $\bigotimes_{j \in S} L_j$ of single-qubit gates in layer $L$ over a qubit subset
$S \subseteq \mathrm{Fin}\,r$. -/
def singleQubitLayerSubsetOp {r : ℕ} (L : SingleQubitLayer r) (S : Finset (Fin r)) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r := layerSubsetOp L S

/-- Full-register tensor product $\bigotimes_{j \in \mathrm{Fin}\,r} L_j$ of a single-qubit layer
$L$. -/
def singleQubitLayerOp {r : ℕ} (L : SingleQubitLayer r) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r :=
  singleQubitLayerSubsetOp L Finset.univ

/-- Subsystem tensor product $\bigotimes_{j \in S} L_j$ of single-qubit gates on a subset $S
\subseteq A$. -/
def subSingleQubitLayerSubsetOp {r : ℕ} {A : Finset (Fin r)}
    (L : A → SingleQubitGate) (S : Finset A) :
    SubQubitSpace A →ₗ[ℂ] SubQubitSpace A := layerSubsetOp L S

/-- Full-subsystem tensor product $\bigotimes_{j \in A} L_j$ of single-qubit gates on `SubQubitSpace
A`. -/
def subSingleQubitLayerOp {r : ℕ} {A : Finset (Fin r)} (L : A → SingleQubitGate) :
    SubQubitSpace A →ₗ[ℂ] SubQubitSpace A := subSingleQubitLayerSubsetOp L Finset.univ
@[simp] lemma singleQubitLayerSubsetOp_empty {r : ℕ} (L : SingleQubitLayer r) :
    singleQubitLayerSubsetOp L ∅ = LinearMap.id := layerSubsetOp_empty L
lemma singleQubitLayerSubsetOp_insert {r : ℕ} (L : SingleQubitLayer r)
    {j : Fin r} {S : Finset (Fin r)} (hj : j ∉ S) :
    singleQubitLayerSubsetOp L (insert j S) =
      singleQubitOp j (L j) ∘ₗ singleQubitLayerSubsetOp L S := layerSubsetOp_insert L hj

/-- Disjoint-union factorization for `singleQubitLayerSubsetOp`: for disjoint $S, T$, $L_{S \cup T}
= L_S \circ L_T$. -/
lemma singleQubitLayerSubsetOp_union {r : ℕ} (L : SingleQubitLayer r)
    {S T : Finset (Fin r)} (hST : Disjoint S T) :
    singleQubitLayerSubsetOp L (S ∪ T) =
      singleQubitLayerSubsetOp L S ∘ₗ singleQubitLayerSubsetOp L T :=
  Finset.noncommProd_union_of_disjoint hST (fun j ↦ qubitUpdateOp j (L j))
    (fun i _ k _ hik ↦ qubitUpdateOp_comm hik (L i) (L k))
@[simp] lemma subSingleQubitLayerSubsetOp_empty {r : ℕ} {A : Finset (Fin r)}
    (L : A → SingleQubitGate) :
    subSingleQubitLayerSubsetOp L ∅ = LinearMap.id := layerSubsetOp_empty L
lemma subSingleQubitLayerSubsetOp_insert {r : ℕ} {A : Finset (Fin r)}
    (L : A → SingleQubitGate) {j : A} {S : Finset A} (hj : j ∉ S) :
    subSingleQubitLayerSubsetOp L (insert j S) =
      subSingleQubitOp j (L j) ∘ₗ subSingleQubitLayerSubsetOp L S := layerSubsetOp_insert L hj
/-- Every `singleQubitLayerSubsetOp` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_singleQubitLayerSubsetOp {r : ℕ} (L : SingleQubitLayer r)
    (S : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) :
    ‖singleQubitLayerSubsetOp L S ψ‖ = ‖ψ‖ := norm_layerSubsetOp L S ψ
/-- Every `singleQubitLayerOp` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_singleQubitLayerOp {r : ℕ} (L : SingleQubitLayer r)
    (ψ : QuantumInformation.QubitSpace r) :
    ‖singleQubitLayerOp L ψ‖ = ‖ψ‖ := norm_singleQubitLayerSubsetOp L Finset.univ ψ
/-- Every `subSingleQubitLayerSubsetOp` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_subSingleQubitLayerSubsetOp {r : ℕ} {A : Finset (Fin r)}
    (L : A → SingleQubitGate) (S : Finset A) (ψ : SubQubitSpace A) :
    ‖subSingleQubitLayerSubsetOp L S ψ‖ = ‖ψ‖ := norm_layerSubsetOp L S ψ
/-- Every `subSingleQubitLayerOp` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_subSingleQubitLayerOp {r : ℕ} {A : Finset (Fin r)}
    (L : A → SingleQubitGate) (ψ : SubQubitSpace A) :
    ‖subSingleQubitLayerOp L ψ‖ = ‖ψ‖ := norm_subSingleQubitLayerSubsetOp L Finset.univ ψ
/-- Adjoint inverse law for `singleQubitLayerSubsetOp` (left). -/
@[simp] lemma singleQubitLayerSubsetOp_adjoint_comp {r : ℕ} (L : SingleQubitLayer r)
    (S : Finset (Fin r)) : singleQubitLayerSubsetOp (fun j ↦ (L j).gateAdjoint) S ∘ₗ
      singleQubitLayerSubsetOp L S = LinearMap.id := layerSubsetOp_adjoint_comp L S
/-- Adjoint inverse law for `singleQubitLayerSubsetOp` (right). -/
@[simp] lemma singleQubitLayerSubsetOp_comp_adjoint {r : ℕ} (L : SingleQubitLayer r)
    (S : Finset (Fin r)) : singleQubitLayerSubsetOp L S ∘ₗ
      singleQubitLayerSubsetOp (fun j ↦ (L j).gateAdjoint) S = LinearMap.id := by
  simpa using singleQubitLayerSubsetOp_adjoint_comp (fun j ↦ (L j).gateAdjoint) S
/-- Adjoint inverse law for `singleQubitLayerOp` (left). -/
@[simp] lemma singleQubitLayerOp_adjoint_comp {r : ℕ} (L : SingleQubitLayer r) :
    singleQubitLayerOp (fun j ↦ (L j).gateAdjoint) ∘ₗ singleQubitLayerOp L = LinearMap.id :=
  singleQubitLayerSubsetOp_adjoint_comp L Finset.univ
/-- Adjoint inverse law for `singleQubitLayerOp` (right). -/
@[simp] lemma singleQubitLayerOp_comp_adjoint {r : ℕ} (L : SingleQubitLayer r) :
    singleQubitLayerOp L ∘ₗ singleQubitLayerOp (fun j ↦ (L j).gateAdjoint) = LinearMap.id :=
  singleQubitLayerSubsetOp_comp_adjoint L Finset.univ
private lemma singleQubitLayerSubsetOp_map_ketTensorUniv_left {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (L : SingleQubitLayer r) (S : Finset A) (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    singleQubitLayerSubsetOp L (S.map (Function.Embedding.subtype (· ∈ A)))
        (ketTensorUniv hAB hcov ψA ψB) =
      ketTensorUniv hAB hcov (subSingleQubitLayerSubsetOp (fun i : A ↦ L i.1) S ψA) ψB := by
  induction S using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
      rw [Finset.map_insert, Function.Embedding.coe_subtype, singleQubitLayerSubsetOp_insert L
        (by simpa [Finset.mem_map] using hj), subSingleQubitLayerSubsetOp_insert _ hj,
        LinearMap.comp_apply, LinearMap.comp_apply, ih, singleQubitOp_ketTensorUniv_left]
private lemma singleQubitLayerSubsetOp_map_ketTensorUniv_right {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (L : SingleQubitLayer r) (S : Finset B) (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    singleQubitLayerSubsetOp L (S.map (Function.Embedding.subtype (· ∈ B)))
        (ketTensorUniv hAB hcov ψA ψB) =
      ketTensorUniv hAB hcov ψA (subSingleQubitLayerSubsetOp (fun j : B ↦ L j.1) S ψB) := by
  induction S using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
      rw [Finset.map_insert, Function.Embedding.coe_subtype, singleQubitLayerSubsetOp_insert L
        (by simpa [Finset.mem_map] using hj), subSingleQubitLayerSubsetOp_insert _ hj,
        LinearMap.comp_apply, LinearMap.comp_apply, ih, singleQubitOp_ketTensorUniv_right]

/-- Compatibility of `singleQubitLayerOp` with `ketTensorUniv` across any bipartition `{A, B}` of
`Finset.univ`. -/
theorem singleQubitLayerOp_ketTensorUniv {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (L : SingleQubitLayer r) (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    singleQubitLayerOp L (ketTensorUniv hAB hcov ψA ψB) = ketTensorUniv hAB hcov
        (subSingleQubitLayerOp (fun i : A ↦ L i.1) ψA) (subSingleQubitLayerOp (fun j : B ↦
            L j.1) ψB) := by
  have hA : (Finset.univ : Finset A).map (Function.Embedding.subtype (· ∈ A)) = A := by ext x; simp
  have hB : (Finset.univ : Finset B).map (Function.Embedding.subtype (· ∈ B)) = B := by ext x; simp
  have hR := singleQubitLayerSubsetOp_map_ketTensorUniv_right hAB hcov L Finset.univ ψA ψB; rw [hB]
      at hR
  have hL := singleQubitLayerSubsetOp_map_ketTensorUniv_left hAB hcov L Finset.univ ψA
    (subSingleQubitLayerSubsetOp (fun j : B ↦ L j.1) Finset.univ ψB); rw [hA] at hL
  rw [singleQubitLayerOp, ← hcov, singleQubitLayerSubsetOp_union L hAB, LinearMap.comp_apply, hR,
      hL]; rfl
private lemma singleQubitLayerSubsetOp_eq_id {r : ℕ} (L : SingleQubitLayer r)
    (S : Finset (Fin r)) (hS : ∀ j ∈ S, L j = SingleQubitGate.gateId) :
    singleQubitLayerSubsetOp L S = LinearMap.id := by
  induction S using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
      rw [singleQubitLayerSubsetOp_insert L hj,
        hS j (Finset.mem_insert_self j S), singleQubitOp_gateId, LinearMap.id_comp,
        ih (fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))]
private lemma singleQubitLayerOp_single {r : ℕ} (j : Fin r) (U : SingleQubitGate) :
    singleQubitLayerOp (fun i ↦ if i = j then U else SingleQubitGate.gateId) =
      singleQubitOp j U := by
  let L : SingleQubitLayer r := fun i ↦ if i = j then U else SingleQubitGate.gateId
  rw [singleQubitLayerOp, ← Finset.insert_erase (Finset.mem_univ j),
    singleQubitLayerSubsetOp_insert L (Finset.notMem_erase j Finset.univ),
    singleQubitLayerSubsetOp_eq_id L _ fun k hk ↦ by simp [L, Finset.ne_of_mem_erase hk],
    LinearMap.comp_id]
  simp [L]
private lemma singleQubitLayerOp_pair {r : ℕ} {j k : Fin r} (hjk : j ≠ k)
    (U V : SingleQubitGate) : singleQubitLayerOp
        (fun i ↦ if i = j then U else if i = k then V else SingleQubitGate.gateId) =
      singleQubitOp j U ∘ₗ singleQubitOp k V := by
  let L : SingleQubitLayer r :=
    fun i ↦ if i = j then U else if i = k then V else SingleQubitGate.gateId
  have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [singleQubitLayerOp, ← Finset.insert_erase (Finset.mem_univ j),
    singleQubitLayerSubsetOp_insert L (Finset.notMem_erase j Finset.univ),
    ← Finset.insert_erase hk, singleQubitLayerSubsetOp_insert L (Finset.notMem_erase k _),
    singleQubitLayerSubsetOp_eq_id L _ fun m hm ↦ by
      simp [L, Finset.ne_of_mem_erase hm, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)],
    LinearMap.comp_id]
  simp [L, hjk.symm]
/-- A single-qubit operator on qubit $j \notin S$ commutes with $\mathrm{C}_S Z$. -/
lemma singleQubitOp_comm_czGate {r : ℕ} {j : Fin r} {S : Finset (Fin r)} (hj : j ∉ S)
    (U : SingleQubitGate) : singleQubitOp j U ∘ₗ czGate S = czGate S ∘ₗ singleQubitOp j U := by
  ext ψ y; simp only [LinearMap.comp_apply, singleQubitOp_apply, czGate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hiff : (∀ i ∈ S, Function.update y j b i = true) ↔ ∀ i ∈ S, y i = true :=
    forall₂_congr fun i hi ↦ by rw [Function.update_of_ne (fun h : i = j ↦ hj (h ▸ hi))]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring
end SingleQubitOperators

/-! ### Section 3: Standard Multi-Qubit Gates -/

section StandardMultiQubitGates
/-- Coordinate permutation for the $k$-target fanout gate $F_k$ on $k + 1$ qubits. -/
def fanoutBitMap (k : ℕ) (x : Fin (k + 1) → Bool) : Fin (k + 1) → Bool :=
  fun j ↦ if j = 0 then x 0 else xor (x 0) (x j)
lemma fanoutBitMap_involutive (k : ℕ) : Function.Involutive (fanoutBitMap k) := by
  intro x; ext j; by_cases hj : j = 0 <;> simp [fanoutBitMap, hj]

/-- The $k$-target fanout gate $F_k$ on $k + 1$ qubits, mapping $|c, x_1, \dots, x_k\rangle \mapsto
|c, c \oplus x_1, \dots, c \oplus x_k\rangle$. -/
def fanoutGate (k : ℕ) :
    QuantumInformation.QubitSpace (k + 1) →ₗ[ℂ] QuantumInformation.QubitSpace (k + 1) where
  toFun ψ := WithLp.toLp 2 (fun y ↦ ψ.ofLp (fanoutBitMap k y))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] lemma fanoutGate_apply (k : ℕ) (ψ : QuantumInformation.QubitSpace (k + 1))
    (y : Fin (k + 1) → Bool) :
    (fanoutGate k ψ).ofLp y = ψ.ofLp (fun j ↦ if j = 0 then y 0 else xor (y 0) (y j)) := rfl
lemma fanoutGate_ket (k : ℕ) (x : Fin (k + 1) → Bool) : fanoutGate k (QuantumInformation.ket x) =
      QuantumInformation.ket (fun j ↦ if j = 0 then x 0 else xor (x 0) (x j)) := by
  ext y; rw [fanoutGate_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  have hiff : fanoutBitMap k y = x ↔ y = fanoutBitMap k x :=
    (fanoutBitMap_involutive k).eq_iff (x := y) (y := x)
  change (if fanoutBitMap k y = x then (1 : ℂ) else 0) = if y = fanoutBitMap k x then 1 else 0
  exact if_congr hiff rfl rfl
private lemma bitParity_update_zero {k : ℕ} (x : Fin (k + 1) → Bool) (b : Bool) :
    bitParity (Function.update x 0 b) = xor b (xor (x 0) (bitParity x)) := by
  have hflip : Function.update x 0 (!(x 0)) = QuantumInformation.bitFlip 0 x := rfl
  cases hb : b <;> cases hx : x 0
  · rw [← hx, Function.update_eq_self]; simp [hx]
  · simp [show Function.update x 0 false = QuantumInformation.bitFlip 0 x by simpa [hx] using hflip]
  · simp [show Function.update x 0 true = QuantumInformation.bitFlip 0 x by simpa [hx] using hflip]
  · rw [← hx, Function.update_eq_self]; simp [hx]
/-- Coordinate permutation for the $k$-input parity gate $\oplus_k$ on $k + 1$ qubits. -/
def parityBitMap (k : ℕ) (x : Fin (k + 1) → Bool) : Fin (k + 1) → Bool :=
  fun j ↦ if j = 0 then bitParity x else x j
lemma parityBitMap_involutive (k : ℕ) : Function.Involutive (parityBitMap k) := by
  intro x
  rw [show parityBitMap k x = Function.update x 0 (bitParity x) from
    funext fun j ↦ by by_cases hj : j = 0 <;> simp [parityBitMap, hj]]
  ext j; by_cases hj : j = 0
  · subst hj; simp only [parityBitMap, ↓reduceIte, bitParity_update_zero]
    cases bitParity x <;> cases x 0 <;> rfl
  · simp [parityBitMap, hj]

/-- The $k$-input parity gate $\oplus_k$ on $k + 1$ qubits, mapping $|t, x_1, \dots, x_k\rangle
\mapsto |t \oplus x_1 \oplus \cdots \oplus x_k, x_1, \dots, x_k\rangle$. -/
def parityGate (k : ℕ) :
    QuantumInformation.QubitSpace (k + 1) →ₗ[ℂ] QuantumInformation.QubitSpace (k + 1) where
  toFun ψ := WithLp.toLp 2 (fun y ↦ ψ.ofLp (parityBitMap k y))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] lemma parityGate_apply (k : ℕ) (ψ : QuantumInformation.QubitSpace (k + 1))
    (y : Fin (k + 1) → Bool) :
    (parityGate k ψ).ofLp y = ψ.ofLp (fun j ↦ if j = 0 then bitParity y else y j) := rfl
lemma parityGate_ket (k : ℕ) (x : Fin (k + 1) → Bool) : parityGate k (QuantumInformation.ket x) =
      QuantumInformation.ket (fun j ↦ if j = 0 then bitParity x else x j) := by
  ext y; rw [parityGate_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  have hiff : parityBitMap k y = x ↔ y = parityBitMap k x :=
    (parityBitMap_involutive k).eq_iff (x := y) (y := x)
  change (if parityBitMap k y = x then (1 : ℂ) else 0) = if y = parityBitMap k x then 1 else 0
  exact if_congr hiff rfl rfl

/-- Coordinate permutation for the $k$-qubit generalized Toffoli gate $\mathrm{C}_k X$ (with
controls on $0, \dots, k - 2$ and target on $k - 1$). -/
def toffoliBitMap (k : ℕ) (x : Fin k → Bool) : Fin k → Bool :=
  fun j ↦ if j.1 + 1 = k then xor (x j) (decide (∀ i : Fin k, i.1 + 1 ≠ k → x i = true)) else x j
lemma toffoliBitMap_involutive (k : ℕ) : Function.Involutive (toffoliBitMap k) := by
  intro x
  have hcond : (∀ i : Fin k, i.1 + 1 ≠ k → toffoliBitMap k x i = true) ↔
      (∀ i : Fin k, i.1 + 1 ≠ k → x i = true) :=
    forall₂_congr fun i hi ↦ by simp [toffoliBitMap, hi]
  ext j; by_cases hj : j.1 + 1 = k
  · conv_lhs => rw [toffoliBitMap]; rw [decide_eq_decide.mpr hcond]
    simp only [hj, ↓reduceIte, toffoliBitMap]
    cases x j <;> cases decide (∀ i : Fin k, i.1 + 1 ≠ k → x i = true) <;> rfl
  · simp [toffoliBitMap, hj]

/-- The $k$-qubit generalized Toffoli gate $\mathrm{C}_k X$ flipping target qubit $k - 1$ when all
control qubits $0, \dots, k - 2$ are $1$. -/
def toffoliGate (k : ℕ) :
    QuantumInformation.QubitSpace k →ₗ[ℂ] QuantumInformation.QubitSpace k where
  toFun ψ := WithLp.toLp 2 (fun y ↦ ψ.ofLp (toffoliBitMap k y))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] lemma toffoliGate_apply (k : ℕ) (ψ : QuantumInformation.QubitSpace k)
    (y : Fin k → Bool) : (toffoliGate k ψ).ofLp y = ψ.ofLp (toffoliBitMap k y) := rfl
lemma toffoliGate_ket (k : ℕ) (x : Fin k → Bool) :
    toffoliGate k (QuantumInformation.ket x) = QuantumInformation.ket (toffoliBitMap k x) := by
  ext y; rw [toffoliGate_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  have hiff : toffoliBitMap k y = x ↔ y = toffoliBitMap k x :=
    (toffoliBitMap_involutive k).eq_iff (x := y) (y := x)
  exact if_congr hiff rfl rfl

/-- The $2$-qubit Toffoli gate $\mathrm{C}_2 X$ coincides with the $1$-target fanout gate $F_1 =
\mathrm{CNOT}$. -/
theorem toffoliGate_two_eq_fanoutGate_one : toffoliGate 2 = fanoutGate 1 := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y; rw [toffoliGate_apply, fanoutGate_apply]
  refine congrArg ψ.ofLp (funext fun j ↦ ?_); fin_cases j
  · rfl
  · simp only [toffoliBitMap, Fin.isValue, Nat.reduceAdd, ↓reduceIte, ne_eq]
    have hforall : decide (∀ i : Fin 2, i.1 + 1 ≠ 2 → y i = true) = y 0 := by
      cases h0 : y 0
      · rw [decide_eq_false (fun h ↦ by simpa [h0] using h 0 (by decide))]
      · rw [decide_eq_true (fun i hi ↦ (Fin.ext (by omega) : i = 0) ▸ h0)]
    have h10 : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
    rw [hforall]; simp only [h10, ↓reduceIte]; cases y 0 <;> cases y ⟨1, by omega⟩ <;> rfl

/-- Two-qubit $\mathrm{CNOT}$ operator on `QuantumInformation.QubitSpace r` with control `c` and
target `t`. -/
def cnotOp {r : ℕ} (c t : Fin r) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r where
  toFun ψ := WithLp.toLp 2 (fun y ↦ ψ.ofLp (Function.update y t (xor (y c) (y t))))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] lemma cnotOp_apply {r : ℕ} (c t : Fin r) (ψ : QuantumInformation.QubitSpace r)
    (y : Fin r → Bool) :
    (cnotOp c t ψ).ofLp y = ψ.ofLp (Function.update y t (xor (y c) (y t))) := rfl
lemma cnotOp_ket {r : ℕ} {c t : Fin r} (hct : c ≠ t) (x : Fin r → Bool) :
    cnotOp c t (QuantumInformation.ket x) =
      QuantumInformation.ket (Function.update x t (xor (x c) (x t))) := by
  ext y; rw [cnotOp_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  have hiff : Function.update y t (xor (y c) (y t)) = x ↔
      y = Function.update x t (xor (x c) (x t)) := by
    constructor <;> rintro rfl <;> ext j <;> by_cases hj : j = t
    · subst hj; rw [Function.update_of_ne hct]; cases y c <;> cases y j <;> simp
    · simp [Function.update_of_ne hj]
    · subst hj; rw [Function.update_of_ne hct]; cases x c <;> cases x j <;> simp
    · simp [Function.update_of_ne hj]
  exact if_congr hiff rfl rfl
private lemma hadamard_conj_cz_eval (yt yc : Bool) (u₀ u₁ : ℂ) :
    SingleQubitGate.gateHadamard.mat yt false * (SingleQubitGate.gateHadamard.mat false false * u₀ +
          SingleQubitGate.gateHadamard.mat false true * u₁) +
      SingleQubitGate.gateHadamard.mat yt true * ((if yc = true then (-1 : ℂ) else 1) *
          (SingleQubitGate.gateHadamard.mat true false * u₀ +
            SingleQubitGate.gateHadamard.mat true true * u₁)) =
      if xor yc yt then u₁ else u₀ := by
  cases yt <;> cases yc <;> simp only [SingleQubitGate.gateHadamard_mat, Bool.false_eq_true,
    Bool.not_false, Bool.not_true, and_self, and_true, and_false, ↓reduceIte, Bool.xor_false,
    Bool.xor_true] <;> ring_nf <;> rw [inv_sqrt2_sq] <;> ring
private lemma hadamard_conj_x_eval (yt P : Bool) (u₀ u₁ : ℂ) :
    SingleQubitGate.gateHadamard.mat yt false *
        (SingleQubitGate.gateHadamard.mat (xor false P) false * u₀ +
          SingleQubitGate.gateHadamard.mat (xor false P) true * u₁) +
      SingleQubitGate.gateHadamard.mat yt true *
        (SingleQubitGate.gateHadamard.mat (xor true P) false * u₀ +
          SingleQubitGate.gateHadamard.mat (xor true P) true * u₁) =
      (if P = true ∧ yt = true then (-1 : ℂ) else 1) * (if yt = true then u₁ else u₀) := by
  cases yt <;> cases P <;> simp only [SingleQubitGate.gateHadamard_mat, Bool.false_eq_true,
    Bool.not_false, Bool.not_true, and_self, and_true, and_false, ↓reduceIte, Bool.xor_false,
    Bool.xor_true] <;> ring_nf <;> rw [inv_sqrt2_sq] <;> ring

/-- Conjugating $\mathrm{CZ}_{\{c, t\}}$ by Hadamard on target $t$ yields $\mathrm{CNOT}_{c \to t}$.
-/
lemma hadamard_cz_hadamard_eq_cnotOp {r : ℕ} {c t : Fin r} (hct : c ≠ t) :
    singleQubitOp t SingleQubitGate.gateHadamard ∘ₗ czGate {c, t} ∘ₗ
      singleQubitOp t SingleQubitGate.gateHadamard = cnotOp c t := by
  ext ψ y
  simp only [LinearMap.comp_apply, singleQubitOp_apply, czGate_apply, cnotOp_apply,
    sum_bool, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    Function.update_self, Function.update_of_ne hct, Function.update_idem,
    Bool.false_eq_true, and_false, and_true, ↓reduceIte, one_mul]
  rw [hadamard_conj_cz_eval]; cases hxy : xor (y c) (y t) <;> simp
private def finSuccBoolEquiv (k : ℕ) : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2; invFun x := (x 0, fun i ↦ x i.succ)
  left_inv p := by ext <;> simp
  right_inv x := by ext j; cases j using Fin.cases <;> rfl
private lemma bitSpin_xor (a b : Bool) : (QuantumInformation.bitSpin (xor a b) : ℂ) =
    QuantumInformation.bitSpin a * QuantumInformation.bitSpin b := by
  cases a <;> cases b <;> norm_num
private lemma sum_prod_bitSpin_and : ∀ (k : ℕ) (c : Fin k → Bool),
    (∑ x : Fin k → Bool, ∏ i : Fin k, (QuantumInformation.bitSpin (x i && c i) : ℂ)) =
      if ∀ i : Fin k, c i = false then (2 : ℂ) ^ k else 0
  | 0, _ => by simp
  | k + 1, c => by
      have hsum : (∑ x : Fin (k + 1) → Bool, ∏ i : Fin (k + 1),
          (QuantumInformation.bitSpin (x i && c i) : ℂ)) = ∑ p : Bool × (Fin k → Bool),
          ∏ i : Fin (k + 1), (QuantumInformation.bitSpin (finSuccBoolEquiv k p i && c i) : ℂ) :=
        Fintype.sum_equiv (finSuccBoolEquiv k).symm _ _ fun x ↦ by
          simp [(finSuccBoolEquiv k).apply_symm_apply x]
      rw [hsum, Fintype.sum_prod_type]
      simp_rw [finSuccBoolEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        ← Finset.mul_sum, sum_prod_bitSpin_and k (fun i ↦ c i.succ)]; rw [sum_bool]
      have hiff : (∀ i : Fin (k + 1), c i = false) ↔
          (c 0 = false ∧ ∀ i : Fin k, c i.succ = false) := Fin.forall_fin_succ
      by_cases h0 : c 0 = false <;> by_cases hrest : ∀ i : Fin k, c i.succ = false
      · simp [hiff, h0, hrest, pow_succ]; ring
      · simp [hiff, h0, hrest]
      · simp [hiff, h0, hrest]
      · simp [hiff, h0, hrest]
private lemma prod_bitSpin_and_succ (k : ℕ) (x₀ : Bool) (y : Fin (k + 1) → Bool) (z₀ : Bool) :
    (QuantumInformation.bitSpin (x₀ && xor (y 0) z₀) : ℂ) *
        (∏ i : Fin k, (QuantumInformation.bitSpin (x₀ && y i.succ) : ℂ)) =
      (QuantumInformation.bitSpin (x₀ && xor (bitParity y) z₀) : ℂ) := by
  have hpar : ∀ (m : ℕ) (u : Fin (m + 1) → Bool),
      bitParity u = xor (u 0) (bitParity (fun i : Fin m ↦ u i.succ)) := fun m u ↦ by
    have hu : u = Fin.cons (u 0) (fun i ↦ u i.succ) :=
      funext fun j ↦ by cases j using Fin.cases <;> rfl
    conv_lhs => rw [hu]
    exact bitParity_cons (u 0) (fun i ↦ u i.succ)
  have hprod : ∀ (m : ℕ) (u : Fin m → Bool),
      (∏ i : Fin m, (QuantumInformation.bitSpin (x₀ && u i) : ℂ)) =
        (QuantumInformation.bitSpin (x₀ && bitParity u) : ℂ) := fun m ↦ by
    induction m with
    | zero => intro u; rw [Subsingleton.elim u (fun _ ↦ false)]; simp
    | succ m ih =>
        intro u; rw [Fin.prod_univ_succ, ih (fun i ↦ u i.succ), ← bitSpin_xor, hpar m u]
        cases x₀ <;> cases u 0 <;> cases bitParity (fun i : Fin m ↦ u i.succ) <;> rfl
  rw [hprod k (fun i ↦ y i.succ), ← bitSpin_xor, hpar k y]
  cases x₀ <;> cases y 0 <;> cases bitParity (fun i : Fin k ↦ y i.succ) <;> cases z₀ <;> rfl
private lemma singleQubitLayerSubsetOp_hadamard_apply {r : ℕ} (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) (y : Fin r → Bool) :
    (singleQubitLayerSubsetOp (fun _ ↦ SingleQubitGate.gateHadamard) S ψ).ofLp y =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ S.card * ∑ x : Fin r → Bool,
        (if ∀ j ∉ S, x j = y j then
          ∏ j ∈ S, (QuantumInformation.bitSpin (y j && x j) : ℂ) else 0) * ψ.ofLp x := by
  induction S using Finset.induction generalizing y with
  | empty =>
      simp only [singleQubitLayerSubsetOp_empty, LinearMap.id_apply, Finset.card_empty, pow_zero,
        one_mul, Finset.notMem_empty, not_false_eq_true, Finset.prod_empty]
      rw [Finset.sum_eq_single y (fun x _ hxy ↦ by
        simp [show ¬ ∀ j : Fin r, x j = y j from fun h ↦ hxy (funext h)])
        (fun hy ↦ absurd (Finset.mem_univ y) hy)]; simp
  | insert i S hi ih =>
      rw [singleQubitLayerSubsetOp_insert _ hi, LinearMap.comp_apply, singleQubitOp_apply,
        Finset.card_insert_of_notMem hi, pow_succ']
      simp_rw [ih, SingleQubitGate.gateHadamard_mat_eq_bitSpin, mul_assoc, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hiff : ∀ b : Bool, (∀ j ∉ S, x j = Function.update y i b j) ↔
          (∀ j ∉ insert i S, x j = y j) ∧ x i = b := fun b ↦
        ⟨fun h ↦ ⟨fun j hj ↦ by
          have hji : j ≠ i := fun h' ↦ hj (h' ▸ Finset.mem_insert_self i S)
          have hxj := h j (fun h' ↦ hj (Finset.mem_insert_of_mem h'))
          rwa [Function.update_of_ne hji] at hxj, by simpa using h i hi⟩,
         fun ⟨h1, h2⟩ j hj ↦ by
          by_cases hji : j = i
          · subst hji; simpa using h2
          · simpa [Function.update_of_ne hji] using
              h1 j (fun h ↦ (Finset.mem_insert.mp h).elim hji hj)⟩
      have hprod : ∀ b : Bool,
          (∏ j ∈ S, (QuantumInformation.bitSpin (Function.update y i b j && x j) : ℂ)) =
            ∏ j ∈ S, (QuantumInformation.bitSpin (y j && x j) : ℂ) := fun b ↦
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (fun h' : j = i ↦ hi (h' ▸ hj))]
      rw [sum_bool]; cases hxi : x i
      · simp only [hiff, hxi, Bool.and_false, Bool.false_eq_true, and_false, and_true, ↓reduceIte,
          hprod false, Finset.prod_insert hi]; split_ifs <;> simp
      · simp only [hiff, hxi, Bool.and_true, Bool.true_eq_false, and_false, and_true, ↓reduceIte,
          hprod true, Finset.prod_insert hi]; split_ifs
        · simp; ring
        · simp
private lemma hadamard_fanout_hadamard_inner (k : ℕ) (y z : Fin (k + 1) → Bool) :
    (∑ x : Fin (k + 1) → Bool, ∏ j : Fin (k + 1),
      (QuantumInformation.bitSpin (xor (y j && x j) (fanoutBitMap k x j && z j)) : ℂ)) =
      if z = parityBitMap k y then (2 : ℂ) ^ (k + 1) else 0 := by
  have hsum : (∑ x : Fin (k + 1) → Bool, ∏ j : Fin (k + 1),
      (QuantumInformation.bitSpin (xor (y j && x j) (fanoutBitMap k x j && z j)) : ℂ)) =
      ∑ p : Bool × (Fin k → Bool), ∏ j : Fin (k + 1), (QuantumInformation.bitSpin (xor
        (y j && finSuccBoolEquiv k p j) (fanoutBitMap k (finSuccBoolEquiv k p) j && z j)) : ℂ) :=
    Fintype.sum_equiv (finSuccBoolEquiv k).symm _ _ fun x ↦ by
      simp [(finSuccBoolEquiv k).apply_symm_apply x]
  rw [hsum, Fintype.sum_prod_type]
  have hrew : ∀ (x₀ : Bool) (x' : Fin k → Bool), (∏ j : Fin (k + 1), (QuantumInformation.bitSpin
      (xor (y j && finSuccBoolEquiv k (x₀, x') j)
        (fanoutBitMap k (finSuccBoolEquiv k (x₀, x')) j && z j)) : ℂ)) =
      ((QuantumInformation.bitSpin (x₀ && xor (y 0) (z 0)) : ℂ) *
        (∏ i : Fin k, (QuantumInformation.bitSpin (x₀ && z i.succ) : ℂ))) *
      (∏ i : Fin k, (QuantumInformation.bitSpin (x' i && xor (y i.succ) (z i.succ)) : ℂ)) := by
    intro x₀ x'; rw [Fin.prod_univ_succ]
    have h0 : xor (y 0 && finSuccBoolEquiv k (x₀, x') 0)
        (fanoutBitMap k (finSuccBoolEquiv k (x₀, x')) 0 && z 0) = (x₀ && xor (y 0) (z 0)) := by
      simp only [finSuccBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, fanoutBitMap, ↓reduceIte]
      cases y 0 <;> cases x₀ <;> cases z 0 <;> rfl
    have hrest : (∏ i : Fin k, (QuantumInformation.bitSpin
        (xor (y i.succ && finSuccBoolEquiv k (x₀, x') i.succ)
          (fanoutBitMap k (finSuccBoolEquiv k (x₀, x')) i.succ && z i.succ)) : ℂ)) =
        (∏ i : Fin k, (QuantumInformation.bitSpin (x₀ && z i.succ) : ℂ)) *
        (∏ i : Fin k, (QuantumInformation.bitSpin (x' i && xor (y i.succ) (z i.succ)) : ℂ)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← bitSpin_xor]; congr 2; simp only [finSuccBoolEquiv, Equiv.coe_fn_mk, fanoutBitMap,
        Fin.succ_ne_zero, ↓reduceIte, Fin.cons_zero, Fin.cons_succ]
      cases y i.succ <;> cases x₀ <;> cases x' i <;> cases z i.succ <;> rfl
    rw [h0, hrest, mul_assoc]
  simp_rw [hrew, ← Finset.mul_sum, sum_prod_bitSpin_and k (fun i ↦ xor (y i.succ) (z i.succ))]
  by_cases htail : ∀ i : Fin k, xor (y i.succ) (z i.succ) = false
  · have hz_tail : ∀ i : Fin k, z i.succ = y i.succ := fun i ↦ by
      have := htail i; cases hyi : y i.succ <;> cases hzi : z i.succ <;> simp_all
    have hzero : ∀ x₀ : Bool, ((QuantumInformation.bitSpin (x₀ && xor (y 0) (z 0)) : ℂ) *
        (∏ i : Fin k, (QuantumInformation.bitSpin (x₀ && z i.succ) : ℂ))) =
        (QuantumInformation.bitSpin (x₀ && xor (bitParity y) (z 0)) : ℂ) := fun x₀ ↦ by
      rw [Finset.prod_congr rfl fun i _ ↦ by rw [hz_tail i]]
      exact prod_bitSpin_and_succ k x₀ y (z 0)
    simp_rw [ite_eq_left_of_eq_true (h := eq_true htail), hzero, ← Finset.sum_mul, sum_bool]
    have hiff_z : z = parityBitMap k y ↔ z 0 = bitParity y :=
      ⟨fun h ↦ by simpa [parityBitMap] using congrFun h 0,
       fun h0 ↦ by ext j; cases j using Fin.cases <;> simp [parityBitMap, h0, hz_tail]⟩
    by_cases hz0 : z 0 = bitParity y
    · rw [ite_eq_left_of_eq_true (h := eq_true (hiff_z.mpr hz0)), hz0]; simp [pow_succ]; ring
    · have hx0 : xor (bitParity y) (z 0) = true := by
        cases hbp : bitParity y <;> cases hz : z 0 <;> simp_all
      have hzne : z ≠ parityBitMap k y := fun h ↦ hz0 (hiff_z.mp h)
      rw [ite_eq_right_of_eq_false (h := eq_false hzne), hx0]; simp
  · have hnz : z ≠ parityBitMap k y := fun h ↦ htail fun i ↦ by
      have hi : z i.succ = y i.succ := by simpa [parityBitMap] using congrFun h i.succ
      rw [hi]; simp
    simp_rw [ite_eq_right_of_eq_false (h := eq_false htail),
      ite_eq_right_of_eq_false (h := eq_false hnz)]; simp

/-- Conjugating the $k$-target fanout gate $F_k$ by Hadamard gates on all $k + 1$ qubits yields the
$k$-input parity gate $\oplus_k$. -/
theorem parityGate_eq_hadamard_fanoutGate (k : ℕ) :
    parityGate k = singleQubitLayerOp (fun _ ↦ SingleQubitGate.gateHadamard) ∘ₗ
      fanoutGate k ∘ₗ singleQubitLayerOp (fun _ ↦ SingleQubitGate.gateHadamard) := by
  have hlayer : ∀ (φ : QuantumInformation.QubitSpace (k + 1)) (u : Fin (k + 1) → Bool),
      (singleQubitLayerOp (fun _ ↦ SingleQubitGate.gateHadamard) φ).ofLp u =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ (k + 1) * ∑ v : Fin (k + 1) → Bool,
          (∏ j : Fin (k + 1), (QuantumInformation.bitSpin (u j && v j) : ℂ)) * φ.ofLp v :=
    fun φ u ↦ by
      simpa [singleQubitLayerOp] using singleQubitLayerSubsetOp_hadamard_apply Finset.univ φ u
  ext ψ y; symm; rw [LinearMap.comp_apply, LinearMap.comp_apply, hlayer]
  simp_rw [fanoutGate_apply, hlayer, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ z : Fin (k + 1) → Bool, (∑ x : Fin (k + 1) → Bool,
      ((Real.sqrt 2 : ℂ)⁻¹) ^ (k + 1) * ((∏ j : Fin (k + 1),
        (QuantumInformation.bitSpin (y j && x j) : ℂ)) * (((Real.sqrt 2 : ℂ)⁻¹) ^ (k + 1) *
          ((∏ j : Fin (k + 1), (QuantumInformation.bitSpin (fanoutBitMap k x j && z j)) : ℂ) *
            ψ.ofLp z)))) = if z = parityBitMap k y then ψ.ofLp z else 0 := by
    intro z
    have hfactor : (∑ x : Fin (k + 1) → Bool, ((Real.sqrt 2 : ℂ)⁻¹) ^ (k + 1) *
        ((∏ j : Fin (k + 1), (QuantumInformation.bitSpin (y j && x j) : ℂ)) *
          (((Real.sqrt 2 : ℂ)⁻¹) ^ (k + 1) * ((∏ j : Fin (k + 1),
            (QuantumInformation.bitSpin (fanoutBitMap k x j && z j)) : ℂ) * ψ.ofLp z)))) =
        (((Real.sqrt 2 : ℂ)⁻¹) ^ (2 * (k + 1)) * ∑ x : Fin (k + 1) → Bool, ∏ j : Fin (k + 1),
          (QuantumInformation.bitSpin (xor (y j && x j) (fanoutBitMap k x j && z j)) : ℂ)) *
          ψ.ofLp z := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.prod_congr rfl fun j _ ↦ bitSpin_xor _ _, Finset.prod_mul_distrib,
        two_mul, pow_add]; ring
    rw [hfactor, hadamard_fanout_hadamard_inner k y z]; split_ifs with hz
    · rw [show ((Real.sqrt 2 : ℂ)⁻¹) ^ (2 * (k + 1)) * (2 : ℂ) ^ (k + 1) = 1 by
        rw [pow_mul, inv_sqrt2_sq, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow], one_mul]
    · simp
  change (∑ z : Fin (k + 1) → Bool, ∑ x : Fin (k + 1) → Bool, ((Real.sqrt 2 : ℂ)⁻¹) ^ (k + 1) *
      ((∏ j : Fin (k + 1), (QuantumInformation.bitSpin (y j && x j) : ℂ)) *
        (((Real.sqrt 2 : ℂ)⁻¹) ^ (k + 1) * ((∏ j : Fin (k + 1),
          (QuantumInformation.bitSpin (fanoutBitMap k x j && z j)) : ℂ) * ψ.ofLp z)))) = _
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z,
    Finset.sum_eq_single (parityBitMap k y) (fun z _ hz ↦ by simp [hz])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    ite_eq_left rfl, parityGate_apply]
  exact congrArg ψ.ofLp (funext fun j ↦ rfl)

/-- Conjugating the $k$-qubit generalized Toffoli gate $\mathrm{C}_k X$ by Hadamard on its target
qubit $k - 1$ yields the $k$-qubit C-SIGN gate $\mathrm{C}_{[k]} Z$. -/
theorem czGate_univ_eq_hadamard_toffoliGate {k : ℕ} (hk : 1 ≤ k) :
    czGate (Finset.univ : Finset (Fin k)) =
      singleQubitOp ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ SingleQubitGate.gateHadamard ∘ₗ
        toffoliGate k ∘ₗ
        singleQubitOp ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ SingleQubitGate.gateHadamard := by
  let t : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have ht_eq : t.1 + 1 = k := Nat.sub_add_cancel hk
  ext ψ y; change (czGate (Finset.univ : Finset (Fin k)) ψ).ofLp y =
    (singleQubitOp t SingleQubitGate.gateHadamard
      (toffoliGate k (singleQubitOp t SingleQubitGate.gateHadamard ψ))).ofLp y
  let P : Bool := decide (∀ i : Fin k, i.1 + 1 ≠ k → y i = true)
  have htof : ∀ b : Bool,
      toffoliBitMap k (Function.update y t b) = Function.update y t (xor b P) := fun b ↦ by
    ext j; by_cases hj : j.1 + 1 = k
    · obtain rfl : j = t := Fin.ext (by omega)
      have hcond : (∀ i : Fin k, i.1 + 1 ≠ k → Function.update y t b i = true) ↔
          (∀ i : Fin k, i.1 + 1 ≠ k → y i = true) := forall₂_congr fun i hi ↦ by
        rw [Function.update_of_ne (fun h' : i = t ↦ hi (congrArg Fin.val h' ▸ ht_eq))]
      simp [toffoliBitMap, ht_eq, P, hcond]
    · simp [toffoliBitMap, hj,
        Function.update_of_ne (fun h : j = t ↦ hj (congrArg Fin.val h ▸ ht_eq))]
  have hup : ∀ b : Bool, b = y t → Function.update y t b = y := by
    rintro b rfl; exact Function.update_eq_self t y
  simp only [singleQubitOp_apply, toffoliGate_apply,
    Function.update_self, Function.update_idem, htof, sum_bool]
  rw [czGate_apply, hadamard_conj_x_eval]
  have hiff : (∀ j ∈ (Finset.univ : Finset (Fin k)), y j = true) ↔ (P = true ∧ y t = true) := by
    simp only [P, decide_eq_true_eq]
    refine ⟨fun h ↦ ⟨fun i _ ↦ h i (Finset.mem_univ i), h t (Finset.mem_univ t)⟩,
      fun ⟨h1, h2⟩ j _ ↦ ?_⟩
    by_cases hj : j.1 + 1 = k
    · exact (Fin.ext (by omega) : j = t) ▸ h2
    · exact h1 j hj
  simp only [hiff]; cases hyt : y t <;> simp [hup _ hyt.symm]
end StandardMultiQubitGates

/-! ### Section 4: Controlled-Phase & C-SIGN Layers and QAC-Circuits -/

section LayersAndCircuits
lemma subCPhaseGate_comm {r : ℕ} {A : Finset (Fin r)} (η₁ η₂ : ℂ) (S₁ S₂ : Finset A) :
    Commute (subCPhaseGate η₁ S₁) (subCPhaseGate η₂ S₂) := by
  ext ψ x
  change (subCPhaseGate η₁ S₁ (subCPhaseGate η₂ S₂ ψ)).ofLp x =
    (subCPhaseGate η₂ S₂ (subCPhaseGate η₁ S₁ ψ)).ofLp x
  simp only [subCPhaseGate_apply]; split_ifs <;> ring

/-- A layer of pairwise disjoint nonempty controlled-phase gates on $r$ qubits. -/
structure CPhaseLayer (r : ℕ) where
  /-- Pairwise-disjoint nonempty control subsets active in this layer. -/
  gates : Finset (Finset (Fin r))
  /-- Unit-modulus complex phase factor assigned to each active control subset. -/
  phase : Finset (Fin r) → ℂ
  unitary : ∀ S ∈ gates, ‖phase S‖ = 1
  disjoint : (gates : Set (Finset (Fin r))).Pairwise Disjoint
  nonempty : ∀ S ∈ gates, S.Nonempty

/-- A layer of pairwise disjoint nonempty C-SIGN gates ($\mathrm{C}_S Z$) on $r$ qubits. -/
@[ext] structure CZLayer (r : ℕ) where
  /-- Pairwise-disjoint nonempty control subsets active in this $\mathrm{CZ}$ layer. -/
  gates : Finset (Finset (Fin r))
  disjoint : (gates : Set (Finset (Fin r))).Pairwise Disjoint
  nonempty : ∀ S ∈ gates, S.Nonempty
/-- Coercion of a `CZLayer` to a `CPhaseLayer` with phase factor $-1$ on every gate. -/
def CZLayer.toCPhaseLayer {r : ℕ} (L : CZLayer r) : CPhaseLayer r where
  gates := L.gates; phase := fun _ ↦ -1; unitary := fun _ _ ↦ by simp
  disjoint := L.disjoint; nonempty := L.nonempty
/-- Linear operator on `QuantumInformation.QubitSpace r` implemented by a `CPhaseLayer`. -/
def CPhaseLayer.op {r : ℕ} (L : CPhaseLayer r) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r :=
  L.gates.noncommProd (fun S ↦ cPhaseGate (L.phase S) S)
    (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (L.phase S₁) (L.phase S₂) S₁ S₂)
/-- Linear operator on `QuantumInformation.QubitSpace r` implemented by a `CZLayer`. -/
def CZLayer.op {r : ℕ} (L : CZLayer r) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r := L.toCPhaseLayer.op
lemma CZLayer.op_singleton {r : ℕ} (S : Finset (Fin r))
    (hdisj : (({S} : Finset (Finset (Fin r))) : Set (Finset (Fin r))).Pairwise Disjoint)
    (hne : ∀ T ∈ ({S} : Finset (Finset (Fin r))), T.Nonempty) :
    ({ gates := {S}, disjoint := hdisj, nonempty := hne } : CZLayer r).op = czGate S :=
  rfl
lemma CZLayer.op_pair {r : ℕ} {S T : Finset (Fin r)} (hST : S ≠ T)
    (hdisj : (({S, T} : Finset (Finset (Fin r))) : Set (Finset (Fin r))).Pairwise Disjoint)
    (hne : ∀ U ∈ ({S, T} : Finset (Finset (Fin r))), U.Nonempty) :
    ({ gates := {S, T}, disjoint := hdisj, nonempty := hne } : CZLayer r).op =
      czGate S ∘ₗ czGate T := by
  simp only [CZLayer.op, CPhaseLayer.op, CZLayer.toCPhaseLayer]
  rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_singleton.mpr hST),
    Finset.noncommProd_singleton]; rfl
/-- Subsystem restriction of a `CPhaseLayer` to gates contained in `A`. -/
def CPhaseLayer.restrict {r : ℕ} (L : CPhaseLayer r) (A : Finset (Fin r)) :
    SubQubitSpace A →ₗ[ℂ] SubQubitSpace A :=
  (L.gates.filter (· ⊆ A)).noncommProd (fun S ↦ subCPhaseGate (L.phase S) (S.subtype (· ∈ A)))
    (fun S₁ _ S₂ _ _ ↦ subCPhaseGate_comm (L.phase S₁) (L.phase S₂) _ _)
/-- Subsystem restriction of a `CZLayer` to gates contained in `A`. -/
def CZLayer.restrict {r : ℕ} (L : CZLayer r) (A : Finset (Fin r)) :
    SubQubitSpace A →ₗ[ℂ] SubQubitSpace A := L.toCPhaseLayer.restrict A
private lemma norm_noncommProd_cPhaseGate {r : ℕ} (G : Finset (Finset (Fin r)))
    (phase : Finset (Fin r) → ℂ)
    (hcomm : (G : Set (Finset (Fin r))).Pairwise
      (Function.onFun Commute (fun S ↦ cPhaseGate (phase S) S)))
    (hη : ∀ S ∈ G, ‖phase S‖ = 1) (ψ : QuantumInformation.QubitSpace r) :
    ‖G.noncommProd (fun S ↦ cPhaseGate (phase S) S) hcomm ψ‖ = ‖ψ‖ := by
  induction G using Finset.induction with
  | empty => simp
  | insert S G hS ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hS]
      change ‖cPhaseGate (phase S) S (G.noncommProd (fun S ↦ cPhaseGate (phase S) S) _ ψ)‖ = ‖ψ‖
      rw [norm_cPhaseGate (hη S (Finset.mem_insert_self S G)),
        ih _ (fun T hT ↦ hη T (Finset.mem_insert_of_mem hT))]
/-- Every `CPhaseLayer.op` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_cPhaseLayer_op {r : ℕ} (L : CPhaseLayer r)
    (ψ : QuantumInformation.QubitSpace r) : ‖L.op ψ‖ = ‖ψ‖ :=
  norm_noncommProd_cPhaseGate L.gates L.phase _ L.unitary ψ
/-- Every `CZLayer.op` preserves the $\ell^2$ norm. -/
@[simp] lemma norm_czLayer_op {r : ℕ} (L : CZLayer r)
    (ψ : QuantumInformation.QubitSpace r) : ‖L.op ψ‖ = ‖ψ‖ := norm_cPhaseLayer_op L.toCPhaseLayer ψ
private lemma noncommProd_filter_insert_pos {ι M : Type*} [Monoid M] [DecidableEq ι]
    (s : Finset ι) (a : ι) (p : ι → Prop) [DecidablePred p] (ha : a ∉ s) (hpa : p a)
    (f : ι → M) (h1 h2) :
    ((insert a s).filter p).noncommProd f h1 = f a * (s.filter p).noncommProd f h2 := by
  have hfilt : (insert a s).filter p = insert a (s.filter p) := by
    ext x; by_cases hx : x = a <;> simp [hx, hpa]
  have ha' : a ∉ s.filter p := fun h ↦ ha (Finset.mem_filter.mp h).1
  generalize ht : (insert a s).filter p = t at h1 ⊢
  rw [hfilt] at ht; subst ht; exact Finset.noncommProd_insert_of_notMem _ _ _ _ ha'
private lemma noncommProd_filter_insert_neg {ι M : Type*} [Monoid M] [DecidableEq ι]
    (s : Finset ι) (a : ι) (p : ι → Prop) [DecidablePred p] (hnpa : ¬ p a)
    (f : ι → M) (h1 h2) :
    ((insert a s).filter p).noncommProd f h1 = (s.filter p).noncommProd f h2 := by
  have hfilt : (insert a s).filter p = s.filter p := by
    ext x; by_cases hx : x = a <;> simp [hx, hnpa]
  generalize ht : (insert a s).filter p = t at h1 ⊢
  rw [hfilt] at ht; subst ht; rfl
private lemma noncommProd_cPhaseGate_ketTensorUniv
    {r : ℕ} {A B : Finset (Fin r)} (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (G : Finset (Finset (Fin r))) (phase : Finset (Fin r) → ℂ)
    (hcomm : (G : Set (Finset (Fin r))).Pairwise
      (Function.onFun Commute (fun S ↦ cPhaseGate (phase S) S)))
    (hcommA : ((G.filter (· ⊆ A) : Finset (Finset (Fin r))) : Set (Finset (Fin r))).Pairwise
      (Function.onFun Commute (fun S ↦ subCPhaseGate (phase S) (S.subtype (· ∈ A)))))
    (hcommB : ((G.filter (· ⊆ B) : Finset (Finset (Fin r))) : Set (Finset (Fin r))).Pairwise
      (Function.onFun Commute (fun S ↦ subCPhaseGate (phase S) (S.subtype (· ∈ B)))))
    (hsplit : ∀ S ∈ G, S ⊆ A ∨ S ⊆ B) (hne : ∀ S ∈ G, S.Nonempty)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    G.noncommProd (fun S ↦ cPhaseGate (phase S) S) hcomm (ketTensorUniv hAB hcov ψA ψB) =
      ketTensorUniv hAB hcov
        ((G.filter (· ⊆ A)).noncommProd
          (fun S ↦ subCPhaseGate (phase S) (S.subtype (· ∈ A))) hcommA ψA)
        ((G.filter (· ⊆ B)).noncommProd
          (fun S ↦ subCPhaseGate (phase S) (S.subtype (· ∈ B))) hcommB ψB) := by
  induction G using Finset.induction with
  | empty => simp only [Finset.filter_empty, Finset.noncommProd_empty]; rfl
  | insert S G hS ih =>
      have hcommA' : ((G.filter (· ⊆ A) : Finset (Finset (Fin r))) : Set (Finset (Fin r))).Pairwise
          (Function.onFun Commute (fun T ↦ subCPhaseGate (phase T) (T.subtype (· ∈ A)))) :=
        fun S₁ _ S₂ _ _ ↦ subCPhaseGate_comm (phase S₁) (phase S₂) _ _
      have hcommB' : ((G.filter (· ⊆ B) : Finset (Finset (Fin r))) : Set (Finset (Fin r))).Pairwise
          (Function.onFun Commute (fun T ↦ subCPhaseGate (phase T) (T.subtype (· ∈ B)))) :=
        fun S₁ _ S₂ _ _ ↦ subCPhaseGate_comm (phase S₁) (phase S₂) _ _
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hS]
      change cPhaseGate (phase S) S
        (G.noncommProd (fun T ↦ cPhaseGate (phase T) T) _ (ketTensorUniv hAB hcov ψA ψB)) = _
      rw [ih _ hcommA' hcommB' (fun T hT ↦ hsplit T (Finset.mem_insert_of_mem hT))
        (fun T hT ↦ hne T (Finset.mem_insert_of_mem hT))]
      rcases hsplit S (Finset.mem_insert_self S G) with hSA | hSB
      · have hnSB : ¬ (S ⊆ B) := fun h ↦ by
          obtain ⟨x, hx⟩ := hne S (Finset.mem_insert_self S G)
          exact Finset.disjoint_left.mp hAB (hSA hx) (h hx)
        rw [noncommProd_filter_insert_pos G S (· ⊆ A) hS hSA _ _ hcommA',
          noncommProd_filter_insert_neg G S (· ⊆ B) hnSB _ _ hcommB']
        exact cPhaseGate_ketTensorUniv_left hAB hcov (phase S) hSA _ _
      · have hnSA : ¬ (S ⊆ A) := fun h ↦ by
          obtain ⟨x, hx⟩ := hne S (Finset.mem_insert_self S G)
          exact Finset.disjoint_right.mp hAB (hSB hx) (h hx)
        rw [noncommProd_filter_insert_neg G S (· ⊆ A) hnSA _ _ hcommA',
          noncommProd_filter_insert_pos G S (· ⊆ B) hS hSB _ _ hcommB']
        exact cPhaseGate_ketTensorUniv_right hAB hcov (phase S) hSB _ _

/-- If every gate of a `CPhaseLayer` lies entirely within $A$ or entirely within $B$ for a
bipartition `{A, B}`, then `L.op` preserves tensor product factorization across `{A, B}`. -/
theorem CPhaseLayer.op_ketTensorUniv_of_subset_or_subset
    {r : ℕ} {A B : Finset (Fin r)} (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (L : CPhaseLayer r) (hsplit : ∀ S ∈ L.gates, S ⊆ A ∨ S ⊆ B)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    L.op (ketTensorUniv hAB hcov ψA ψB) =
      ketTensorUniv hAB hcov (L.restrict A ψA) (L.restrict B ψB) :=
  noncommProd_cPhaseGate_ketTensorUniv hAB hcov L.gates L.phase _ _ _ hsplit L.nonempty ψA ψB

/-- If every gate of a `CZLayer` lies entirely within $A$ or entirely within $B$ for a bipartition
`{A, B}`, then `L.op` preserves tensor product factorization across `{A, B}`. -/
theorem CZLayer.op_ketTensorUniv_of_subset_or_subset
    {r : ℕ} {A B : Finset (Fin r)} (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (L : CZLayer r) (hsplit : ∀ S ∈ L.gates, S ⊆ A ∨ S ⊆ B)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    L.op (ketTensorUniv hAB hcov ψA ψB) =
      ketTensorUniv hAB hcov (L.restrict A ψA) (L.restrict B ψB) :=
  L.toCPhaseLayer.op_ketTensorUniv_of_subset_or_subset hAB hcov hsplit ψA ψB
/-- The unique gate in `L.gates` incident to qubit $j$, if any. -/
noncomputable def CZLayer.incidentGate {r : ℕ} (L : CZLayer r) (j : Fin r) :
    Option (Finset (Fin r)) := if h : ∃ S ∈ L.gates, j ∈ S then some (Classical.choose h) else none
lemma CZLayer.incidentGate_eq_some_iff {r : ℕ} {L : CZLayer r} {j : Fin r}
    {S : Finset (Fin r)} : L.incidentGate j = some S ↔ S ∈ L.gates ∧ j ∈ S := by
  rw [CZLayer.incidentGate]; split_ifs with h
  · constructor
    · intro heq; obtain rfl := Option.some.inj heq; exact Classical.choose_spec h
    · rintro ⟨hS, hjS⟩; congr 1
      obtain ⟨hT, hjT⟩ := Classical.choose_spec h
      exact L.disjoint.eq hT hS (Finset.not_disjoint_iff.mpr ⟨j, hjT, hjS⟩)
  · exact ⟨fun heq ↦ absurd heq (by simp), fun ⟨hS, hjS⟩ ↦ absurd ⟨S, hS, hjS⟩ h⟩
lemma CZLayer.incidentGate_eq_none_iff {r : ℕ} {L : CZLayer r} {j : Fin r} :
    L.incidentGate j = none ↔ ∀ S ∈ L.gates, j ∉ S := by
  rw [CZLayer.incidentGate]; split_ifs with h
  · exact ⟨fun heq ↦ absurd heq (by simp), fun hall ↦ by
      obtain ⟨S, hS, hjS⟩ := h; exact absurd hjS (hall S hS)⟩
  · exact ⟨fun _ S hS hjS ↦ h ⟨S, hS, hjS⟩, fun _ ↦ rfl⟩

/-- The gate $G_j^{(\ell)}$ on a C-SIGN layer $L$ incident to qubit $j$: either $\mathrm{C}_S Z$ if
$j \in S \in L.\mathrm{gates}$, or the identity $\mathrm{id}$ if no gate touches $j$. -/
noncomputable def CZLayer.gateAt {r : ℕ} (L : CZLayer r) (j : Fin r) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r :=
  match L.incidentGate j with | none => LinearMap.id | some S => czGate S
lemma CZLayer.gateAt_eq_czGate {r : ℕ} {L : CZLayer r} {j : Fin r} {S : Finset (Fin r)}
    (hS : S ∈ L.gates) (hj : j ∈ S) : L.gateAt j = czGate S := by
  rw [CZLayer.gateAt, CZLayer.incidentGate_eq_some_iff.mpr ⟨hS, hj⟩]
lemma CZLayer.gateAt_eq_id {r : ℕ} {L : CZLayer r} {j : Fin r}
    (hj : ∀ S ∈ L.gates, j ∉ S) : L.gateAt j = LinearMap.id := by
  rw [CZLayer.gateAt, CZLayer.incidentGate_eq_none_iff.mpr hj]
/-- Remove gate $S$ from a `CZLayer`. -/
def CZLayer.erase {r : ℕ} (L : CZLayer r) (S : Finset (Fin r)) : CZLayer r where
  gates := L.gates.erase S
  disjoint := L.disjoint.mono (Finset.coe_erase S L.gates ▸ Set.sdiff_subset)
  nonempty := fun T hT ↦ L.nonempty T (Finset.erase_subset S L.gates hT)
private lemma czProd_erase_insert {r : ℕ} (G : Finset (Finset (Fin r))) {S : Finset (Fin r)}
    (hS : S ∈ G) (h1 h2) : G.noncommProd (fun T ↦ cPhaseGate (-1) T) h1 =
      czGate S ∘ₗ (G.erase S).noncommProd (fun T ↦ cPhaseGate (-1) T) h2 := by
  have hcongr : G.noncommProd (fun T ↦ cPhaseGate (-1) T) h1 =
      (insert S (G.erase S)).noncommProd (fun T ↦ cPhaseGate (-1) T)
        (fun x _ y _ _ ↦ cPhaseGate_comm (-1) (-1) x y) :=
    @Finset.noncommProd_congr _ _ _ G (insert S (G.erase S))
      (fun T ↦ cPhaseGate (-1) T) (fun T ↦ cPhaseGate (-1) T)
      (Finset.insert_erase hS).symm (fun _ _ ↦ rfl) h1
  rw [hcongr]; exact Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase S G)

/-- If $\mathrm{C}_S Z$ acts as the identity on $\psi$ ($\mathrm{C}_S Z \psi = \psi$), then erasing
$S$ from a `CZLayer` leaves its action on $\psi$ unchanged. -/
theorem CZLayer.op_eq_erase_of_czGate_eq_self {r : ℕ} (L : CZLayer r)
    {S : Finset (Fin r)} {ψ : QuantumInformation.QubitSpace r} (hψ : czGate S ψ = ψ) :
    L.op ψ = (L.erase S).op ψ := by
  by_cases hS : S ∈ L.gates
  · have hcomm : czGate S ∘ₗ (L.gates.erase S).noncommProd (fun T ↦ cPhaseGate (-1) T)
          (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (-1) (-1) S₁ S₂) =
        (L.gates.erase S).noncommProd (fun T ↦ cPhaseGate (-1) T)
          (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (-1) (-1) S₁ S₂) ∘ₗ czGate S :=
      Finset.noncommProd_commute _ _ _ _ fun T _ ↦
        show Commute (cPhaseGate (-1) S) (cPhaseGate (-1) T) from cPhaseGate_comm (-1) (-1) S T
    have hprod := czProd_erase_insert L.gates hS
      (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (-1) (-1) S₁ S₂)
      (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (-1) (-1) S₁ S₂)
    have hcomm_app : czGate S (((L.gates.erase S).noncommProd (fun T ↦ cPhaseGate (-1) T)
          (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (-1) (-1) S₁ S₂)) ψ) =
        ((L.gates.erase S).noncommProd (fun T ↦ cPhaseGate (-1) T)
          (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (-1) (-1) S₁ S₂)) (czGate S ψ) :=
      congrFun (congrArg DFunLike.coe hcomm) ψ
    change (L.gates.noncommProd (fun T ↦ cPhaseGate (-1) T)
      (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (-1) (-1) S₁ S₂)) ψ =
      ((L.gates.erase S).noncommProd (fun T ↦ cPhaseGate (-1) T)
        (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (-1) (-1) S₁ S₂)) ψ
    rw [hprod, LinearMap.comp_apply, hcomm_app, hψ]
  · rw [show L.erase S = L by ext T; simp [CZLayer.erase, Finset.erase_eq_self.mpr hS]]

end LayersAndCircuits

end Papers.arxiv_2504_06433
