module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Constant Commutative Depth Clifford Circuits

This module formalizes Section 2.1 (Definition 1, `def:commutative-depth`) and the Clifford
generating sets of Cleve, Ding, and Schaeffer, *"Improved Clifford operations in constant
commutative depth"* (`arXiv:2510.04921`), built on `Cslib.Quantum` circuits and unitaries.

## Main definitions

* `Papers.arxiv_2510_04921.boolToZMod2`, `vecToZMod2`:
  canonical ring isomorphism `Bool ≃+* ZMod 2` and vector equivalence.
* `Papers.arxiv_2510_04921.phaseS`, `pauliYGate`, `czGate`, `cyGate`,
  `PauliAxis`, `generalizedCnot`, `singleQubitCliffordGroup`,
  `cliffordGateSet`, `cnotGateSet`, `generalizedCliffordGateSet`:
  elementary Clifford gates and generating sets on `Cslib.Quantum.Gate`.
* `Papers.arxiv_2510_04921.IsCommutingLayer`, `LayeredCircuit`:
  Definition 1 (`def:commutative-depth`) — commuting layers, in-place layered circuits,
  commutative depth, and circuit size.
* `Papers.arxiv_2510_04921.placeOne`, `placeTwo`, `cnotPlaced`, `czPlaced`:
  1- and 2-qubit placed gates.
* `Papers.arxiv_2510_04921.UpToPhase`, `IsCliffordUnitary`, `cliffordSubgroup`:
  global-phase equivalence and the `n`-qubit Clifford group.

## Main results

* `Papers.arxiv_2510_04921.PlacedGate.commute_of_disjoint`:
  gates on disjoint wires commute.
* `Papers.arxiv_2510_04921.cnotPlaced_commute_of_disjoint_ctrl_targ`,
  `czPlaced_commute`: commutation rules for CNOT and CZ gates.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker

/-! ### Bit-string to `ZMod 2` conversion -/

/-- The canonical ring isomorphism `Bool ≃+* ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToZMod2 : Bool ≃+* ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := z == 1
  left_inv b := by cases b <;> decide
  right_inv z := by fin_cases z <;> rfl
  map_mul' a b := by cases a <;> cases b <;> decide
  map_add' a b := by cases a <;> cases b <;> decide

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl

@[simp] theorem boolToZMod2_zero : boolToZMod2 (0 : Bool) = 0 := by rfl

@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl

theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] theorem boolToZMod2_symm_zero : boolToZMod2.symm 0 = false := by rfl

@[simp] theorem boolToZMod2_symm_one : boolToZMod2.symm 1 = true := by rfl

theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- Coordinatewise equivalence `(Fin n → Bool) ≃ (Fin n → ZMod 2)`. -/
def vecToZMod2 (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolToZMod2.toEquiv

@[simp] theorem vecToZMod2_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    vecToZMod2 n x i = boolToZMod2 (x i) := by rfl

@[simp] theorem vecToZMod2_symm_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    (vecToZMod2 n).symm v i = boolToZMod2.symm (v i) := by rfl

theorem vecToZMod2_add {n : ℕ} (x y : Fin n → Bool) :
    vecToZMod2 n (x + y) = vecToZMod2 n x + vecToZMod2 n y := by
  funext i
  exact boolToZMod2.map_add (x i) (y i)

theorem vecToZMod2_dotProduct {n : ℕ} (x y : Fin n → Bool) :
    boolToZMod2 (x ⬝ᵥ y) = vecToZMod2 n x ⬝ᵥ vecToZMod2 n y := by
  simp only [dotProduct, map_sum, map_mul, vecToZMod2_apply]

theorem dotProduct_vecToZMod2_symm {n : ℕ} (u v : Fin n → ZMod 2) :
    boolToZMod2 ((vecToZMod2 n).symm u ⬝ᵥ (vecToZMod2 n).symm v) = u ⬝ᵥ v := by
  rw [vecToZMod2_dotProduct]
  simp

/-! ### Elementary Clifford gates and generating sets -/

/-- The single-qubit phase matrix `S = diag(1, i)` indexed by `Bool`. -/
noncomputable def phaseSMatrix : Matrix Bool Bool ℂ :=
  fun b c => if b = c then (if b then Complex.I else 1) else 0

theorem phaseSMatrix_mem_unitaryGroup : phaseSMatrix ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;> simp [phaseSMatrix, Matrix.mul_apply, star_eq_conjTranspose]

/-- The single-qubit phase gate `S = diag(1, i)` as a `Gate 1`. -/
noncomputable def phaseS : Gate 1 :=
  ⟨phaseSMatrix.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr phaseSMatrix_mem_unitaryGroup⟩

theorem phaseS_apply (y x : Fin 1 → Bool) :
    (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if y 0 then Complex.I else 1) else 0 := by rfl

/-- The single-qubit Pauli `Y` gate as a `Gate 1`. -/
noncomputable def pauliYGate : Gate 1 :=
  ⟨pauliY.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr pauliY_mem_unitaryGroup⟩

theorem pauliYGate_apply (y x : Fin 1 → Bool) :
    (pauliYGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then 0 else if y 0 then Complex.I else -Complex.I := by rfl

/-- The two-qubit controlled-`Z` gate `CZ`. -/
noncomputable def czGate : Gate 2 := Gate.controlled Gate.pauliZ

/-- The two-qubit controlled-`Y` gate `CY`. -/
noncomputable def cyGate : Gate 2 := Gate.controlled pauliYGate

theorem czGate_apply (y x : Fin 2 → Bool) :
    (czGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then -1 else 1) else 0 := by
  rw [czGate, Gate.controlled_apply]
  by_cases h0 : y 0 = x 0
  · by_cases h1 : y 1 = x 1
    · have hyx : y = x := by funext i; fin_cases i <;> assumption
      subst hyx
      cases y 0 <;> cases y 1 <;> simp [Gate.pauliZ_apply]
    · have hyx : y ≠ x := fun h => h1 (congrFun h 1)
      cases hx0 : x 0 <;> simp [h0, hx0, h1, hyx, Gate.pauliZ_apply]
  · have hyx : y ≠ x := fun h => h0 (congrFun h 0)
    simp [h0, hyx]

theorem czGate_mul_self : czGate * czGate = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, czGate_apply, OneMemClass.coe_one,
    Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hyx : y = x
    · subst hyx
      cases y 0 <;> cases y 1 <;> simp
    · simp [hyx]
  · intro z _ hzx
    simp [hzx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

theorem cyGate_apply (y x : Fin 2 → Bool) :
    (cyGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then
          (if y 1 = x 1 then 0 else if y 1 then Complex.I else -Complex.I)
        else if y 1 = x 1 then 1 else 0
      else 0 := by
  rw [cyGate, Gate.controlled_apply, pauliYGate_apply]

/-- The three non-identity single-qubit Pauli axes `X`, `Y`, `Z`. -/
inductive PauliAxis : Type where
  | X | Y | Z
  deriving DecidableEq

/-- Equivalence `PauliAxis ≃ Fin 3`. -/
def PauliAxis.equivFin3 : PauliAxis ≃ Fin 3 where
  toFun
    | .X => 0
    | .Y => 1
    | .Z => 2
  invFun i := match i with
    | ⟨0, _⟩ => .X
    | ⟨1, _⟩ => .Y
    | ⟨2, _⟩ => .Z
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype PauliAxis := Fintype.ofEquiv (Fin 3) PauliAxis.equivFin3.symm

/-- The single-qubit Pauli matrix `X`, `Y`, or `Z` on `Bool`. -/
noncomputable def PauliAxis.matrix : PauliAxis → Matrix Bool Bool ℂ
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

@[simp] theorem PauliAxis.matrix_X : PauliAxis.matrix .X = pauliX := by rfl

@[simp] theorem PauliAxis.matrix_Y : PauliAxis.matrix .Y = pauliY := by rfl

@[simp] theorem PauliAxis.matrix_Z : PauliAxis.matrix .Z = pauliZ := by rfl

theorem PauliAxis.isHermitian (p : PauliAxis) : p.matrix.IsHermitian := by
  cases p
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

theorem PauliAxis.mul_self (p : PauliAxis) : p.matrix * p.matrix = 1 := by
  cases p
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

theorem PauliAxis.anticommute {p q : PauliAxis} (h : p ≠ q) :
    p.matrix * q.matrix = -(q.matrix * p.matrix) := by
  cases p <;> cases q <;> first | exact absurd rfl h | dsimp only [PauliAxis.matrix]
  · exact pauliX_mul_pauliY
  · rw [pauliZ_mul_pauliX, neg_neg]
  · rw [pauliX_mul_pauliY, neg_neg]
  · rw [pauliZ_mul_pauliY, neg_neg]
  · exact pauliZ_mul_pauliX
  · exact pauliZ_mul_pauliY

/-- A two-qubit generalized CNOT matrix `C(P, Q) = (I⊗I + P⊗I + I⊗Q - P⊗Q)/2` on `Bool × Bool`. -/
noncomputable def generalizedCnotMatrix (p q : PauliAxis) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ((1 / 2 : ℂ) •
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ) +
      p.matrix ⊗ₖ (1 : Matrix Bool Bool ℂ) +
      (1 : Matrix Bool Bool ℂ) ⊗ₖ q.matrix -
      p.matrix ⊗ₖ q.matrix))

theorem generalizedCnotMatrix_isHermitian (p q : PauliAxis) :
    (generalizedCnotMatrix p q).IsHermitian := by
  rw [generalizedCnotMatrix, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_add, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    p.isHermitian.eq, q.isHermitian.eq]
  simp

theorem generalizedCnotMatrix_mul_self (p q : PauliAxis) :
    generalizedCnotMatrix p q * generalizedCnotMatrix p q = 1 := by
  set I1 : Matrix Bool Bool ℂ := 1
  set P := p.matrix
  set Q := q.matrix
  have hP : P * P = I1 := p.mul_self
  have hQ : Q * Q = I1 := q.mul_self
  have hkr (A B C D : Matrix Bool Bool ℂ) : (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) :=
    (mul_kronecker_mul A C B D).symm
  rw [generalizedCnotMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h14 : ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = (1 / 4 : ℂ) := by norm_num
  rw [h14]
  have hexp :
      (I1 ⊗ₖ I1 + P ⊗ₖ I1 + I1 ⊗ₖ Q - P ⊗ₖ Q) *
        (I1 ⊗ₖ I1 + P ⊗ₖ I1 + I1 ⊗ₖ Q - P ⊗ₖ Q) =
      (4 : ℂ) • (I1 ⊗ₖ I1) := by
    simp only [sub_mul, add_mul, mul_sub, mul_add, hkr, hP, hQ]
    have hI1L : ∀ M : Matrix Bool Bool ℂ, I1 * M = M := Matrix.one_mul
    have hI1R : ∀ M : Matrix Bool Bool ℂ, M * I1 = M := Matrix.mul_one
    simp only [hI1L, hI1R]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, smul_smul]
  norm_num [one_kronecker_one, I1]

theorem generalizedCnotMatrix_mem_unitaryGroup (p q : PauliAxis) :
    generalizedCnotMatrix p q ∈ unitaryGroup (Bool × Bool) ℂ :=
  (generalizedCnotMatrix_isHermitian p q).mem_unitaryGroup_of_mul_self
    (generalizedCnotMatrix_mul_self p q)

/-- The two-qubit generalized CNOT gate `C(P, Q)` as a `Gate 2`. -/
noncomputable def generalizedCnot (p q : PauliAxis) : Gate 2 :=
  ⟨(generalizedCnotMatrix p q).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool),
    submatrix_equiv_mem_unitary.mpr (generalizedCnotMatrix_mem_unitaryGroup p q)⟩

theorem generalizedCnot_apply (p q : PauliAxis) (y x : Fin 2 → Bool) :
    (generalizedCnot p q : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      (1 / 2 : ℂ) *
        ((if y 0 = x 0 then 1 else 0) * (if y 1 = x 1 then 1 else 0) +
          p.matrix (y 0) (x 0) * (if y 1 = x 1 then 1 else 0) +
          (if y 0 = x 0 then 1 else 0) * q.matrix (y 1) (x 1) -
          p.matrix (y 0) (x 0) * q.matrix (y 1) (x 1)) := by
  change (generalizedCnotMatrix p q) (y 0, y 1) (x 0, x 1) = _
  simp only [generalizedCnotMatrix, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]

theorem generalizedCnot_mul_self (p q : PauliAxis) :
    generalizedCnot p q * generalizedCnot p q = 1 := by
  apply Subtype.ext
  change (generalizedCnotMatrix p q).submatrix _ _ *
    (generalizedCnotMatrix p q).submatrix _ _ = 1
  rw [submatrix_mul_equiv, generalizedCnotMatrix_mul_self, submatrix_one_equiv]

theorem generalizedCnot_Z_X : generalizedCnot .Z .X = Gate.cnot := by
  apply Subtype.ext
  ext y x
  rw [Gate.cnot_apply]
  change ((1 / 2 : ℂ) •
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ) +
      pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ) +
      (1 : Matrix Bool Bool ℂ) ⊗ₖ pauliX -
      pauliZ ⊗ₖ pauliX)) (y 0, y 1) (x 0, x 1) = _
  have hfun : y = Function.update x 1 (x 1 ^^ x 0) ↔ y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0) := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
  simp only [hfun, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply,
    smul_eq_mul]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [pauliX_apply, pauliZ_apply] <;> norm_num

theorem generalizedCnot_Z_Z : generalizedCnot .Z .Z = czGate := by
  apply Subtype.ext
  ext y x
  rw [czGate_apply]
  change ((1 / 2 : ℂ) •
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ) +
      pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ) +
      (1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ -
      pauliZ ⊗ₖ pauliZ)) (y 0, y 1) (x 0, x 1) = _
  have hfun : y = x ↔ y 0 = x 0 ∧ y 1 = x 1 := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
  simp only [hfun, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply,
    smul_eq_mul]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [pauliZ_apply] <;> norm_num

theorem generalizedCnot_Z_Y : generalizedCnot .Z .Y = cyGate := by
  apply Subtype.ext
  ext y x
  rw [cyGate_apply]
  change ((1 / 2 : ℂ) •
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ) +
      pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ) +
      (1 : Matrix Bool Bool ℂ) ⊗ₖ pauliY -
      pauliZ ⊗ₖ pauliY)) (y 0, y 1) (x 0, x 1) = _
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply, smul_eq_mul]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [pauliZ_apply, pauliY_apply] <;> ring

/-- The single-qubit Clifford group `⟨H, S⟩` as a subgroup of `Gate 1`. -/
noncomputable def singleQubitCliffordGroup : Subgroup (Gate 1) :=
  Subgroup.closure {Gate.hadamard, phaseS}

theorem singleQubitCliffordGroup_eq_closure :
    singleQubitCliffordGroup = Subgroup.closure {Gate.hadamard, phaseS} := by rfl

theorem hadamard_mem_singleQubitCliffordGroup :
    Gate.hadamard ∈ singleQubitCliffordGroup :=
  Subgroup.subset_closure (by simp)

theorem phaseS_mem_singleQubitCliffordGroup :
    phaseS ∈ singleQubitCliffordGroup :=
  Subgroup.subset_closure (by simp)

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℂ) :
    (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  congr 1

theorem phaseS_sq_eq_pauliZ : phaseS * phaseS = Gate.pauliZ := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, phaseS_apply, Gate.pauliZ_apply, sum_fin1_bool]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

theorem pauliZ_mem_singleQubitCliffordGroup :
    Gate.pauliZ ∈ singleQubitCliffordGroup := by
  rw [← phaseS_sq_eq_pauliZ]
  exact mul_mem phaseS_mem_singleQubitCliffordGroup phaseS_mem_singleQubitCliffordGroup

theorem hadamard_mul_pauliZ_mul_hadamard :
    Gate.hadamard * Gate.pauliZ * Gate.hadamard = Gate.not := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Gate.hadamard_apply, Gate.pauliZ_apply,
    Gate.not_apply]
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 * 2 = 1 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hyx : y = (fun _ => !x 0) ↔ y 0 = !x 0 := by
    constructor
    · intro h; subst h; rfl
    · intro h; funext i; fin_cases i; exact h
  simp only [hyx, sum_fin1_bool]
  cases hy : y 0 <;> cases hx : x 0 <;> simp
  · linear_combination h2
  · linear_combination h2

theorem not_mem_singleQubitCliffordGroup :
    Gate.not ∈ singleQubitCliffordGroup := by
  rw [← hadamard_mul_pauliZ_mul_hadamard]
  exact mul_mem (mul_mem hadamard_mem_singleQubitCliffordGroup pauliZ_mem_singleQubitCliffordGroup)
    hadamard_mem_singleQubitCliffordGroup

/-- The standard Clifford generating set `{CNOT, CZ, CY} ∪ ⟨H, S⟩` from Section 2.1. -/
noncomputable def cliffordGateSet : Set (Σ k, Gate k) :=
  {⟨2, Gate.cnot⟩, ⟨2, czGate⟩, ⟨2, cyGate⟩} ∪
    {p | ∃ U ∈ singleQubitCliffordGroup, p = ⟨1, U⟩}

/-- The CNOT-only generating set `{CNOT}` used in Section 4.1 and
Theorem `thm:lower_bound_linear`. -/
noncomputable def cnotGateSet : Set (Σ k, Gate k) :=
  {⟨2, Gate.cnot⟩}

/-- The extended Clifford generating set `{C(P, Q) | P, Q ∈ {X,Y,Z}} ∪ ⟨H, S⟩`
used in Section 4.3. -/
noncomputable def generalizedCliffordGateSet : Set (Σ k, Gate k) :=
  {p | ∃ a b : PauliAxis, p = ⟨2, generalizedCnot a b⟩} ∪
    {p | ∃ U ∈ singleQubitCliffordGroup, p = ⟨1, U⟩}

theorem mem_cnotGateSet_iff (p : Σ k, Gate k) :
    p ∈ cnotGateSet ↔ p = ⟨2, Gate.cnot⟩ :=
  Set.mem_singleton_iff

theorem mem_cliffordGateSet_iff (p : Σ k, Gate k) :
    p ∈ cliffordGateSet ↔
      p = ⟨2, Gate.cnot⟩ ∨ p = ⟨2, czGate⟩ ∨ p = ⟨2, cyGate⟩ ∨
        ∃ U ∈ singleQubitCliffordGroup, p = ⟨1, U⟩ := by
  simp [cliffordGateSet, or_assoc]

theorem mem_generalizedCliffordGateSet_iff (p : Σ k, Gate k) :
    p ∈ generalizedCliffordGateSet ↔
      (∃ a b : PauliAxis, p = ⟨2, generalizedCnot a b⟩) ∨
        (∃ U ∈ singleQubitCliffordGroup, p = ⟨1, U⟩) :=
  Iff.rfl

theorem cnotGateSet_subset_cliffordGateSet : cnotGateSet ⊆ cliffordGateSet := by
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  exact Or.inl (by simp)

theorem cliffordGateSet_subset_generalizedCliffordGateSet :
    cliffordGateSet ⊆ generalizedCliffordGateSet := by
  intro p hp
  rcases hp with (h2 | h1)
  · left
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    rcases h2 with rfl | rfl | rfl
    · exact ⟨.Z, .X, by rw [generalizedCnot_Z_X]⟩
    · exact ⟨.Z, .Z, by rw [generalizedCnot_Z_Z]⟩
    · exact ⟨.Z, .Y, by rw [generalizedCnot_Z_Y]⟩
  · exact Or.inr h1

/-! ### Definition 1: Commuting layers and commutative depth -/

/-- Definition 1 (`def:commutative-depth`): a commuting layer over gate set `B` is a circuit
whose gates belong to `B` and pairwise commute as `n`-qubit unitaries. -/
structure IsCommutingLayer (B : Set (Σ k, Gate k)) {n : ℕ} (L : Circuit n) : Prop where
  /-- Every gate in the layer belongs to the generating set `B`. -/
  isOver : L.IsOver B
  /-- Any two gates in the layer commute as `n`-qubit unitaries. -/
  commute : ∀ g₁ ∈ L, ∀ g₂ ∈ L, Commute g₁.matrix g₂.matrix

theorem isCommutingLayer_nil (B : Set (Σ k, Gate k)) (n : ℕ) :
    IsCommutingLayer B ([] : Circuit n) :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem IsCommutingLayer.mono {B₁ B₂ : Set (Σ k, Gate k)} (hB : B₁ ⊆ B₂)
    {n : ℕ} {L : Circuit n} (hL : IsCommutingLayer B₁ L) :
    IsCommutingLayer B₂ L :=
  ⟨fun g hg => hB (hL.isOver g hg), hL.commute⟩

/-- Definition 1 (`def:commutative-depth`): an in-place layered quantum circuit on `n` qubits
is a sequence of commuting layers over a fixed generating set `B`. -/
@[ext]
structure LayeredCircuit (B : Set (Σ k, Gate k)) (n : ℕ) where
  /-- The sequence of commuting layers, applied first to last. -/
  layers : List (Circuit n)
  /-- Every layer is a valid commuting layer over `B`. -/
  isCommuting : ∀ L ∈ layers, IsCommutingLayer B L

namespace LayeredCircuit

variable {B B₁ B₂ : Set (Σ k, Gate k)} {n : ℕ}

/-- The commutative depth of a layered circuit is its number of commuting layers. -/
def depth (C : LayeredCircuit B n) : ℕ := C.layers.length

/-- The size of a layered circuit is the total number of gates it contains. -/
def size (C : LayeredCircuit B n) : ℕ := (C.layers.map List.length).sum

/-- The number of two-qubit gates in a layered circuit. -/
def twoQubitSize (C : LayeredCircuit B n) : ℕ :=
  (C.layers.map (fun L => (L.filter (fun g => decide (g.arity = 2))).length)).sum

/-- Flattening a layered circuit into a plain `Cslib.Quantum.Circuit`. -/
def toCircuit (C : LayeredCircuit B n) : Circuit n := C.layers.flatten

/-- The unitary matrix realized by a layered circuit. -/
noncomputable def matrix (C : LayeredCircuit B n) : unitaryGroup (Fin n → Bool) ℂ :=
  C.toCircuit.matrix

/-- The action of a layered circuit on `n`-qubit states. -/
noncomputable def eval (C : LayeredCircuit B n) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  C.toCircuit.eval

theorem depth_eq_layers_length (C : LayeredCircuit B n) : C.depth = C.layers.length := by rfl

theorem size_eq_layers_sum (C : LayeredCircuit B n) :
    C.size = (C.layers.map List.length).sum := by rfl

theorem twoQubitSize_eq_layers_sum (C : LayeredCircuit B n) :
    C.twoQubitSize =
      (C.layers.map (fun L => (L.filter (fun g => decide (g.arity = 2))).length)).sum := by rfl

theorem matrix_eq_flatten (C : LayeredCircuit B n) :
    C.matrix = Circuit.matrix C.layers.flatten := by rfl

/-- The empty layered circuit (depth 0, size 0, identity unitary). -/
def empty (B : Set (Σ k, Gate k)) (n : ℕ) : LayeredCircuit B n where
  layers := []
  isCommuting _ h := nomatch h

@[simp] theorem depth_empty : (empty B n).depth = 0 := by rfl
@[simp] theorem size_empty : (empty B n).size = 0 := by rfl
@[simp] theorem matrix_empty : (empty B n).matrix = 1 := by rfl

/-- A single commuting layer as a depth-1 layered circuit. -/
def single (L : Circuit n) (hL : IsCommutingLayer B L) : LayeredCircuit B n where
  layers := [L]
  isCommuting L' h := by simp only [List.mem_singleton] at h; subst h; exact hL

@[simp] theorem depth_single (L : Circuit n) (hL : IsCommutingLayer B L) :
    (single L hL).depth = 1 := by rfl

@[simp] theorem size_single (L : Circuit n) (hL : IsCommutingLayer B L) :
    (single L hL).size = L.length := by simp [size, single]

@[simp] theorem matrix_single (L : Circuit n) (hL : IsCommutingLayer B L) :
    (single L hL).matrix = L.matrix := by simp [matrix, toCircuit, single]

/-- Sequential composition of layered circuits: `C₁` followed by `C₂`. -/
def append (C₁ C₂ : LayeredCircuit B n) : LayeredCircuit B n where
  layers := C₁.layers ++ C₂.layers
  isCommuting L h := by
    rcases List.mem_append.mp h with h1 | h2
    · exact C₁.isCommuting L h1
    · exact C₂.isCommuting L h2

@[simp] theorem depth_append (C₁ C₂ : LayeredCircuit B n) :
    (C₁.append C₂).depth = C₁.depth + C₂.depth := by
  simp [depth, append]

@[simp] theorem size_append (C₁ C₂ : LayeredCircuit B n) :
    (C₁.append C₂).size = C₁.size + C₂.size := by
  simp [size, append]

@[simp] theorem matrix_append (C₁ C₂ : LayeredCircuit B n) :
    (C₁.append C₂).matrix = C₂.matrix * C₁.matrix := by
  simp [matrix, toCircuit, append]

/-- Enlarging the gate set preserves a layered circuit, its depth, size, and unitary. -/
def mono (hB : B₁ ⊆ B₂) (C : LayeredCircuit B₁ n) : LayeredCircuit B₂ n where
  layers := C.layers
  isCommuting L hL := (C.isCommuting L hL).mono hB

@[simp] theorem depth_mono (hB : B₁ ⊆ B₂) (C : LayeredCircuit B₁ n) :
    (C.mono hB).depth = C.depth := by rfl

@[simp] theorem size_mono (hB : B₁ ⊆ B₂) (C : LayeredCircuit B₁ n) :
    (C.mono hB).size = C.size := by rfl

@[simp] theorem matrix_mono (hB : B₁ ⊆ B₂) (C : LayeredCircuit B₁ n) :
    (C.mono hB).matrix = C.matrix := by rfl

/-- Padding a layered circuit with `k` empty layers adds `k` to depth without changing size
or the implemented unitary. -/
def padEmpty (k : ℕ) (C : LayeredCircuit B n) : LayeredCircuit B n where
  layers := C.layers ++ List.replicate k ([] : Circuit n)
  isCommuting L h := by
    rcases List.mem_append.mp h with h1 | h2
    · exact C.isCommuting L h1
    · rw [List.eq_of_mem_replicate h2]
      exact isCommutingLayer_nil B n

@[simp] theorem depth_padEmpty (k : ℕ) (C : LayeredCircuit B n) :
    (C.padEmpty k).depth = C.depth + k := by
  simp [depth, padEmpty]

@[simp] theorem size_padEmpty (k : ℕ) (C : LayeredCircuit B n) :
    (C.padEmpty k).size = C.size := by
  simp [size, padEmpty]

@[simp] theorem matrix_padEmpty (k : ℕ) (C : LayeredCircuit B n) :
    (C.padEmpty k).matrix = C.matrix := by
  have hflat : (List.replicate k ([] : Circuit n)).flatten = [] := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp [matrix, toCircuit, padEmpty, hflat]

theorem twoQubitSize_le_size (C : LayeredCircuit B n) :
    C.twoQubitSize ≤ C.size := by
  simp only [twoQubitSize, size]
  induction C.layers with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (List.length_filter_le _ _) ih

end LayeredCircuit

/-! ### Disjoint-wire commutation and basic placed gates -/

/-- Placing two gates on disjoint wires yields commuting unitaries. -/
theorem PlacedGate.commute_of_disjoint {n : ℕ} (g₁ g₂ : PlacedGate n)
    (hdisj : ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) :
    Commute g₁.matrix g₂.matrix := by
  rw [Commute, SemiconjBy]
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply]
  classical
  let zL : Fin n → Bool := fun j => if ∃ i, g₂.wires i = j then y j else x j
  let zR : Fin n → Bool := fun j => if ∃ i, g₁.wires i = j then y j else x j
  by_cases hxy : ∀ j, (∀ i₁, g₁.wires i₁ ≠ j) → (∀ i₂, g₂.wires i₂ ≠ j) → y j = x j
  · have hzL_off1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = zL j := by
      intro j hj
      dsimp only [zL]
      split_ifs with h2j
      · rfl
      · exact hxy j (fun i hi => hj ⟨i, hi⟩) (fun i hi => h2j ⟨i, hi⟩)
    have hzL_off2 : ∀ j, (¬∃ i, g₂.wires i = j) → zL j = x j := by
      intro j hj
      dsimp only [zL]
      simp only [hj, ↓reduceIte]
    have hzR_off2 : ∀ j, (¬∃ i, g₂.wires i = j) → y j = zR j := by
      intro j hj
      dsimp only [zR]
      split_ifs with h1j
      · rfl
      · exact hxy j (fun i hi => h1j ⟨i, hi⟩) (fun i hi => hj ⟨i, hi⟩)
    have hzR_off1 : ∀ j, (¬∃ i, g₁.wires i = j) → zR j = x j := by
      intro j hj
      dsimp only [zR]
      simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single zL, Finset.sum_eq_single zR]
    · rw [ite_eq_left hzL_off1, ite_eq_left hzL_off2,
          ite_eq_left hzR_off2, ite_eq_left hzR_off1]
      have h1L : zL ∘ g₁.wires = x ∘ g₁.wires := by
        funext i
        dsimp only [Function.comp_apply, zL]
        have hnot : ¬∃ i₂, g₂.wires i₂ = g₁.wires i := by
          rintro ⟨i₂, hi₂⟩; exact hdisj i i₂ hi₂.symm
        simp only [hnot, ↓reduceIte]
      have h2L : zL ∘ g₂.wires = y ∘ g₂.wires := by
        funext i
        dsimp only [Function.comp_apply, zL]
        have hex : ∃ i₂, g₂.wires i₂ = g₂.wires i := ⟨i, rfl⟩
        simp only [hex, ↓reduceIte]
      have h1R : zR ∘ g₁.wires = y ∘ g₁.wires := by
        funext i
        dsimp only [Function.comp_apply, zR]
        have hex : ∃ i₁, g₁.wires i₁ = g₁.wires i := ⟨i, rfl⟩
        simp only [hex, ↓reduceIte]
      have h2R : zR ∘ g₂.wires = x ∘ g₂.wires := by
        funext i
        dsimp only [Function.comp_apply, zR]
        have hnot : ¬∃ i₁, g₁.wires i₁ = g₂.wires i := by
          rintro ⟨i₁, hi₁⟩; exact hdisj i₁ i hi₁
        simp only [hnot, ↓reduceIte]
      rw [h1L, h2L, h1R, h2R, mul_comm]
    · intro z _ hz
      by_cases hA : ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j
      · by_cases hB : ∀ j, (¬∃ i, g₁.wires i = j) → z j = x j
        · exfalso; apply hz; funext j
          dsimp only [zR]
          split_ifs with h1j
          · rcases h1j with ⟨i₁, rfl⟩
            exact (hA _ (by rintro ⟨i₂, hi₂⟩; exact hdisj i₁ i₂ hi₂.symm)).symm
          · exact hB j h1j
        · rw [ite_eq_right hB, mul_zero]
      · rw [ite_eq_right hA, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      by_cases hA : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j
      · by_cases hB : ∀ j, (¬∃ i, g₂.wires i = j) → z j = x j
        · exfalso; apply hz; funext j
          dsimp only [zL]
          split_ifs with h2j
          · rcases h2j with ⟨i₂, rfl⟩
            exact (hA _ (by rintro ⟨i₁, hi₁⟩; exact hdisj i₁ i₂ hi₁)).symm
          · exact hB j h2j
        · rw [ite_eq_right hB, mul_zero]
      · rw [ite_eq_right hA, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hxy
    rcases hxy with ⟨j₀, hj1, hj2, hne⟩
    have hL : ∀ z : Fin n → Bool,
        (if ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j then
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (z ∘ g₁.wires) else 0) *
        (if ∀ j, (¬∃ i, g₂.wires i = j) → z j = x j then
          (g₂.gate : Matrix _ _ ℂ) (z ∘ g₂.wires) (x ∘ g₂.wires) else 0) = 0 := by
      intro z
      by_cases hA : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j
      · have hB : ¬∀ j, (¬∃ i, g₂.wires i = j) → z j = x j := by
          intro hB
          have h1' : y j₀ = z j₀ := hA j₀ (by rintro ⟨i, hi⟩; exact hj1 i hi)
          have h2' : z j₀ = x j₀ := hB j₀ (by rintro ⟨i, hi⟩; exact hj2 i hi)
          exact hne (h1'.trans h2')
        rw [ite_eq_right hB, mul_zero]
      · rw [ite_eq_right hA, zero_mul]
    have hR : ∀ z : Fin n → Bool,
        (if ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j then
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (z ∘ g₂.wires) else 0) *
        (if ∀ j, (¬∃ i, g₁.wires i = j) → z j = x j then
          (g₁.gate : Matrix _ _ ℂ) (z ∘ g₁.wires) (x ∘ g₁.wires) else 0) = 0 := by
      intro z
      by_cases hA : ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j
      · have hB : ¬∀ j, (¬∃ i, g₁.wires i = j) → z j = x j := by
          intro hB
          have h1' : y j₀ = z j₀ := hA j₀ (by rintro ⟨i, hi⟩; exact hj2 i hi)
          have h2' : z j₀ = x j₀ := hB j₀ (by rintro ⟨i, hi⟩; exact hj1 i hi)
          exact hne (h1'.trans h2')
        rw [ite_eq_right hB, mul_zero]
      · rw [ite_eq_right hA, zero_mul]
    rw [Finset.sum_eq_zero (fun z _ => hL z), Finset.sum_eq_zero (fun z _ => hR z)]

/-- A 1-qubit placed gate on wire `q`. -/
def placeOne {n : ℕ} (U : Gate 1) (q : Fin n) : PlacedGate n where
  arity := 1
  gate := U
  wires := ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

@[simp] theorem placeOne_arity {n : ℕ} (U : Gate 1) (q : Fin n) :
    (placeOne U q).arity = 1 := by rfl

@[simp] theorem placeOne_wires {n : ℕ} (U : Gate 1) (q : Fin n)
    (i : Fin (placeOne U q).arity) : (placeOne U q).wires i = q := by rfl

theorem placeOne_matrix_mul {n : ℕ} (U V : Gate 1) (q : Fin n) :
    (placeOne U q).matrix * (placeOne V q).matrix = (placeOne (U * V) q).matrix := by
  change place (placeOne U q).wires U * place (placeOne V q).wires V =
    place (placeOne (U * V) q).wires (U * V)
  exact (map_mul (place (placeOne U q).wires) U V).symm

theorem placeOne_matrix_one {n : ℕ} (q : Fin n) :
    (placeOne (1 : Gate 1) q).matrix = 1 := by
  change place (placeOne (1 : Gate 1) q).wires 1 = 1
  exact map_one _

theorem placeOne_matrix_apply {n : ℕ} (U : Gate 1) (q : Fin n) (y x : Fin n → Bool) :
    ((placeOne U q).matrix : Matrix _ _ ℂ) y x =
      if ∀ j, j ≠ q → y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q)
      else 0 := by
  rw [PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ _ : Fin 1, q = j) → y j = x j then
    (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q) else 0) = _
  have hiff : (∀ j, (¬∃ _ : Fin 1, q = j) → y j = x j) ↔ (∀ j, j ≠ q → y j = x j) := by
    constructor
    · intro h j hj; exact h j (by rintro ⟨_, rfl⟩; exact hj rfl)
    · intro h j hj; exact h j (fun hjq => hj ⟨0, hjq.symm⟩)
  simp only [hiff]

theorem placeOne_mem_cliffordGateSet {n : ℕ} {U : Gate 1}
    (hU : U ∈ singleQubitCliffordGroup) (q : Fin n) :
    (⟨(placeOne U q).arity, (placeOne U q).gate⟩ : Σ k, Gate k) ∈ cliffordGateSet :=
  Or.inr ⟨U, hU, rfl⟩

/-- A 2-qubit placed gate on distinct wires `a` and `b`. -/
def placeTwo {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b) : PlacedGate n where
  arity := 2
  gate := U
  wires := ⟨fun i => if i = 0 then a else b, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem placeTwo_arity {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b) :
    (placeTwo U a b hab).arity = 2 := by rfl

theorem placeTwo_wires_zero {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b) :
    (placeTwo U a b hab).wires ⟨0, by simp⟩ = a := by rfl

theorem placeTwo_wires_one {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b) :
    (placeTwo U a b hab).wires ⟨1, by simp⟩ = b := by rfl

theorem placeTwo_matrix_apply {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b)
    (y x : Fin n → Bool) :
    ((placeTwo U a b hab).matrix : Matrix _ _ ℂ) y x =
      if ∀ j, j ≠ a → j ≠ b → y j = x j then
        (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          (fun i => y (if i = 0 then a else b)) (fun i => x (if i = 0 then a else b))
      else 0 := by
  rw [PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 2, (if i = 0 then a else b) = j) → y j = x j then
    (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (fun i => y (if i = 0 then a else b)) (fun i => x (if i = 0 then a else b))
    else 0) = _
  have hiff : (∀ j, (¬∃ i : Fin 2, (if i = 0 then a else b) = j) → y j = x j) ↔
      (∀ j, j ≠ a → j ≠ b → y j = x j) := by
    constructor
    · intro h j hja hjb
      apply h j; rintro ⟨i, hi⟩; fin_cases i <;> simp_all
    · intro h j hj
      exact h j (fun hja => hj ⟨0, by simp [hja]⟩) (fun hjb => hj ⟨1, by simp [hjb]⟩)
  simp only [hiff]

/-- A placed CNOT gate with control `c` and target `t` (`c ≠ t`). -/
noncomputable def cnotPlaced {n : ℕ} (c t : Fin n) (hct : c ≠ t) : PlacedGate n :=
  placeTwo Gate.cnot c t hct

@[simp] theorem cnotPlaced_arity {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (cnotPlaced c t hct).arity = 2 := by rfl

theorem cnotPlaced_mem_cnotGateSet {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (⟨(cnotPlaced c t hct).arity, (cnotPlaced c t hct).gate⟩ : Σ k, Gate k) ∈ cnotGateSet :=
  Set.mem_singleton _

theorem cnotPlaced_mem_cliffordGateSet {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (⟨(cnotPlaced c t hct).arity, (cnotPlaced c t hct).gate⟩ : Σ k, Gate k) ∈ cliffordGateSet :=
  cnotGateSet_subset_cliffordGateSet (cnotPlaced_mem_cnotGateSet c t hct)

/-- A placed CZ gate on distinct qubits `a` and `b`. -/
noncomputable def czPlaced {n : ℕ} (a b : Fin n) (hab : a ≠ b) : PlacedGate n :=
  placeTwo czGate a b hab

@[simp] theorem czPlaced_arity {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (czPlaced a b hab).arity = 2 := by rfl

theorem czPlaced_mem_cliffordGateSet {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (⟨(czPlaced a b hab).arity, (czPlaced a b hab).gate⟩ : Σ k, Gate k) ∈ cliffordGateSet :=
  Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem cnotPlaced_matrix_apply {n : ℕ} (c t : Fin n) (hct : c ≠ t) (y x : Fin n → Bool) :
    ((cnotPlaced c t hct).matrix : Matrix _ _ ℂ) y x =
      if y = Function.update x t (x t ^^ x c) then 1 else 0 := by
  rw [PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 2, (if i = 0 then c else t) = j) → y j = x j then
    (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (fun i => y (if i = 0 then c else t)) (fun i => x (if i = 0 then c else t))
    else 0) = _
  rw [Gate.cnot_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte]
  have hiff : ((∀ j, (¬∃ i : Fin 2, (if i = 0 then c else t) = j) → y j = x j) ∧
      (fun i : Fin 2 => y (if i = 0 then c else t)) =
        Function.update (fun i : Fin 2 => x (if i = 0 then c else t)) 1 (x t ^^ x c)) ↔
      y = Function.update x t (x t ^^ x c) := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjt : j = t
      · subst hjt
        have h1 := congrFun hon 1
        simpa using h1
      · by_cases hjc : j = c
        · subst hjc
          have h0 := congrFun hon 0
          simpa [Function.update, hjt] using h0
        · rw [Function.update_of_ne hjt]
          apply hoff
          rintro ⟨i, hi⟩
          fin_cases i <;> simp_all
    · intro hy
      subst hy
      refine ⟨?_, ?_⟩
      · intro j hj
        have hjt : j ≠ t := fun h => hj ⟨1, by simp [h]⟩
        simp [hjt]
      · funext i
        fin_cases i
        · simp [Function.update_of_ne hct]
        · simp
  by_cases h1 : ∀ j, (¬∃ i : Fin 2, (if i = 0 then c else t) = j) → y j = x j
  · rw [ite_eq_left h1]
    by_cases h2 : (fun i : Fin 2 => y (if i = 0 then c else t)) =
        Function.update (fun i : Fin 2 => x (if i = 0 then c else t)) 1 (x t ^^ x c)
    · rw [ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mpr h).2)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h).1)]

theorem cnotPlaced_commute_of_disjoint_ctrl_targ {n : ℕ}
    {c₁ t₁ c₂ t₂ : Fin n} (h₁ : c₁ ≠ t₁) (h₂ : c₂ ≠ t₂)
    (hct : c₁ ≠ t₂) (htc : t₁ ≠ c₂) :
    Commute (cnotPlaced c₁ t₁ h₁).matrix (cnotPlaced c₂ t₂ h₂).matrix := by
  rw [Commute, SemiconjBy]
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, cnotPlaced_matrix_apply]
  let z₁ := Function.update x t₂ (x t₂ ^^ x c₂)
  let z₂ := Function.update x t₁ (x t₁ ^^ x c₁)
  rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
  · simp only [z₁, z₂, ↓reduceIte, mul_one]
    have heq : Function.update (Function.update x t₂ (x t₂ ^^ x c₂)) t₁
        (Function.update x t₂ (x t₂ ^^ x c₂) t₁ ^^ Function.update x t₂ (x t₂ ^^ x c₂) c₁) =
        Function.update (Function.update x t₁ (x t₁ ^^ x c₁)) t₂
        (Function.update x t₁ (x t₁ ^^ x c₁) t₂ ^^ Function.update x t₁ (x t₁ ^^ x c₁) c₂) := by
      funext j
      by_cases ht : t₁ = t₂
      · subst ht
        by_cases hj : j = t₁
        · subst hj
          simp only [Function.update_self, Function.update_of_ne h₁, Function.update_of_ne h₂]
          cases x j <;> cases x c₁ <;> cases x c₂ <;> rfl
        · simp [Function.update_of_ne hj]
      · by_cases hj1 : j = t₁
        · subst hj1
          simp [Function.update_of_ne ht, Function.update_of_ne hct,
            Function.update_of_ne (Ne.symm ht)]
        · by_cases hj2 : j = t₂
          · subst hj2
            simp [Function.update_of_ne hj1, Function.update_of_ne htc.symm]
          · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
    rw [heq]
  · intro z _ hz; simp [z₂, hz]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [z₁, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem czPlaced_matrix_apply {n : ℕ} (a b : Fin n) (hab : a ≠ b) (y x : Fin n → Bool) :
    ((czPlaced a b hab).matrix : Matrix _ _ ℂ) y x =
      if y = x then (if x a && x b then -1 else 1) else 0 := by
  rw [PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 2, (if i = 0 then a else b) = j) → y j = x j then
    (czGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (fun i => y (if i = 0 then a else b)) (fun i => x (if i = 0 then a else b))
    else 0) = _
  rw [czGate_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte]
  by_cases hyx : y = x
  · subst hyx; simp
  · have hnot : ¬((∀ j, (¬∃ i : Fin 2, (if i = 0 then a else b) = j) → y j = x j) ∧
        (fun i : Fin 2 => y (if i = 0 then a else b)) =
          (fun i : Fin 2 => x (if i = 0 then a else b))) := by
      rintro ⟨hoff, hon⟩
      apply hyx; funext j
      by_cases hja : j = a
      · subst hja; simpa using congrFun hon 0
      · by_cases hjb : j = b
        · subst hjb; simpa using congrFun hon 1
        · apply hoff; rintro ⟨i, hi⟩; fin_cases i <;> simp_all
    rw [ite_eq_right hyx]
    by_cases h1 : ∀ j, (¬∃ i : Fin 2, (if i = 0 then a else b) = j) → y j = x j
    · have h2 : (fun i : Fin 2 => y (if i = 0 then a else b)) ≠
          (fun i : Fin 2 => x (if i = 0 then a else b)) := fun h => hnot ⟨h1, h⟩
      rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

theorem czPlaced_commute {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    Commute (czPlaced a₁ b₁ h₁).matrix (czPlaced a₂ b₂ h₂).matrix := by
  rw [Commute, SemiconjBy]
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, czPlaced_matrix_apply]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
  · by_cases hyx : y = x
    · subst hyx; simp [mul_comm]
    · simp [hyx]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Global-phase equivalence and the `n`-qubit Clifford group -/

/-- Equality of `n`-qubit unitaries up to a global phase `c ∈ ℂ` with `‖c‖ = 1`. -/
def UpToPhase {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      c • (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

theorem upToPhase_iff {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ} :
    UpToPhase U V ↔ ∃ c : ℂ, ‖c‖ = 1 ∧
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        c • (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Iff.rfl

theorem UpToPhase.refl {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) : UpToPhase U U :=
  ⟨1, by simp, by simp⟩

theorem UpToPhase.symm {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ} (h : UpToPhase U V) :
    UpToPhase V U := by
  rcases h with ⟨c, hc, hUV⟩
  have hc0 : c ≠ 0 := by intro h0; simp [h0] at hc
  refine ⟨c⁻¹, by simp [hc], ?_⟩
  rw [hUV, smul_smul, inv_mul_cancel₀ hc0, one_smul]

theorem UpToPhase.trans {n : ℕ} {U V W : unitaryGroup (Fin n → Bool) ℂ}
    (h1 : UpToPhase U V) (h2 : UpToPhase V W) : UpToPhase U W := by
  rcases h1 with ⟨c1, hc1, h1⟩
  rcases h2 with ⟨c2, hc2, h2⟩
  exact ⟨c1 * c2, by rw [norm_mul, hc1, hc2, mul_one], by rw [h1, h2, smul_smul]⟩

theorem UpToPhase.mul {n : ℕ} {U₁ U₂ V₁ V₂ : unitaryGroup (Fin n → Bool) ℂ}
    (h1 : UpToPhase U₁ V₁) (h2 : UpToPhase U₂ V₂) : UpToPhase (U₁ * U₂) (V₁ * V₂) := by
  rcases h1 with ⟨c1, hc1, h1⟩
  rcases h2 with ⟨c2, hc2, h2⟩
  refine ⟨c1 * c2, by rw [norm_mul, hc1, hc2, mul_one], ?_⟩
  simp only [Submonoid.coe_mul, h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

theorem UpToPhase.inv {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ} (h : UpToPhase U V) :
    UpToPhase U⁻¹ V⁻¹ := by
  rcases h with ⟨c, hc, hUV⟩
  refine ⟨star c, by simp [hc], ?_⟩
  have hstar : ∀ W : unitaryGroup (Fin n → Bool) ℂ,
      ((W⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ :=
    fun _ => rfl
  rw [hstar, hstar, hUV, conjTranspose_smul]

/-- An `n`-qubit unitary `U` is a **Clifford unitary** if conjugation by `U` normalizes the
`n`-qubit Pauli group (maps every Pauli string `X^a Z^b` to a phase `ζ ∈ {±1, ±i}` times
another Pauli string). -/
def IsCliffordUnitary {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∀ a b : Fin n → Bool, ∃ (ζ : ℂ) (a' b' : Fin n → Bool),
    ζ ^ 4 = 1 ∧
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliString a b *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = ζ • pauliString a' b'

theorem isCliffordUnitary_iff {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ} :
    IsCliffordUnitary U ↔
      ∀ a b : Fin n → Bool, ∃ (ζ : ℂ) (a' b' : Fin n → Bool),
        ζ ^ 4 = 1 ∧
          (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliString a b *
            (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = ζ • pauliString a' b' :=
  Iff.rfl

/-- The concrete `n`-qubit Clifford subgroup generated by placed `H`, `S`, and `CNOT` gates. -/
noncomputable def cliffordSubgroup (n : ℕ) : Subgroup (unitaryGroup (Fin n → Bool) ℂ) :=
  Subgroup.closure
    ({U | ∃ q : Fin n, U = (placeOne Gate.hadamard q).matrix} ∪
     {U | ∃ q : Fin n, U = (placeOne phaseS q).matrix} ∪
     {U | ∃ (c t : Fin n) (h : c ≠ t), U = (cnotPlaced c t h).matrix})

theorem isCliffordUnitary_one (n : ℕ) :
    IsCliffordUnitary (1 : unitaryGroup (Fin n → Bool) ℂ) := by
  intro a b
  exact ⟨1, a, b, by norm_num, by simp⟩

theorem isCliffordUnitary_mul {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) :
    IsCliffordUnitary (U * V) := by
  intro a b
  rcases hV a b with ⟨ζ₁, a₁, b₁, hζ₁, h1⟩
  rcases hU a₁ b₁ with ⟨ζ₂, a₂, b₂, hζ₂, h2⟩
  refine ⟨ζ₁ * ζ₂, a₂, b₂, by rw [mul_pow, hζ₁, hζ₂, mul_one], ?_⟩
  let Um : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U
  let Vm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := V
  have hstar : ((U * V : unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = Vmᴴ * Umᴴ := by
    simp [Um, Vm, Submonoid.coe_mul, conjTranspose_mul]
  rw [hstar, Submonoid.coe_mul]
  change Um * Vm * pauliString a b * (Vmᴴ * Umᴴ) = (ζ₁ * ζ₂) • pauliString a₂ b₂
  calc Um * Vm * pauliString a b * (Vmᴴ * Umᴴ)
      = Um * (Vm * pauliString a b * Vmᴴ) * Umᴴ := by simp only [Matrix.mul_assoc]
    _ = ζ₁ • (Um * pauliString a₁ b₁ * Umᴴ) := by
          rw [h1, Matrix.mul_smul, Matrix.smul_mul]
    _ = (ζ₁ * ζ₂) • pauliString a₂ b₂ := by rw [h2, smul_smul]

theorem isCliffordUnitary_of_upToPhase {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ}
    (h : UpToPhase U V) (hV : IsCliffordUnitary V) : IsCliffordUnitary U := by
  rcases h with ⟨c, hc, hUV⟩
  intro a b
  rcases hV a b with ⟨ζ, a', b', hζ, hconj⟩
  refine ⟨ζ, a', b', hζ, ?_⟩
  have hcc : c * star c = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', hc]
    norm_num
  rw [hUV, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hcc, one_smul, hconj]

end Papers.arxiv_2510_04921
