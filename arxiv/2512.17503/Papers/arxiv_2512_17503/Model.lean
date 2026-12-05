module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Bias-Class Discrimination
   of Universal QRAM Boolean Memories", arXiv:2512.17503, https://arxiv.org/abs/2512.17503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Universal QRAM Model and Phase-Oracle Reduction

Formalization of Section 2 of *Bias-Class Discrimination of Universal QRAM Boolean Memories*
(`arXiv:2512.17503` by Leonardo Bohac).

## Main definitions

* `Papers.arxiv_2512_17503.plusState`: uniform superposition `|+⟩ = N^{-1/2} ∑_a |a⟩` on the
  address register `EuclideanSpace ℂ α`.
* `Papers.arxiv_2512_17503.minusState`: data probe state `|-⟩ = 2^{-1/2}(|0⟩ - |1⟩)` on
  `EuclideanSpace ℂ Bool`.
* `Papers.arxiv_2512_17503.phaseOracle`: diagonal phase oracle `P_f = ∑_a (-1)^{f(a)} |a⟩⟨a|`.
* `Papers.arxiv_2512_17503.addressState`: phase-encoded address state `|ψ_f⟩ = P_f |+⟩`.
* `Papers.arxiv_2512_17503.truthTableState`: truth-table basis memory state `|M_f⟩_M`.
* `Papers.arxiv_2512_17503.uqramPerm`, `Papers.arxiv_2512_17503.uqramMatrix`,
  `Papers.arxiv_2512_17503.uqramOp`: fixed data-independent Universal QRAM unitary `U_UQRAM`
  acting on `A ⊗ D ⊗ M` (Definition in Section 2.2, Eq. `eq:uqram-general`).
* `Papers.arxiv_2512_17503.tensorPowState`, `Papers.arxiv_2512_17503.repeatedUqramMatrix`:
  `t`-copy tensor-power state and repeated persistent-memory U-QRAM queries.

## Main results

* `Papers.arxiv_2512_17503.uqramMatrix_mul_self` and
  `Papers.arxiv_2512_17503.uqramMatrix_mem_unitaryGroup`: involution and unitarity of `U_UQRAM`
  (Remark on Unitarity, Section 2.2).
* `Papers.arxiv_2512_17503.uqram_phase_oracle_reduction`: `U_UQRAM (|+⟩ ⊗ |-⟩ ⊗ |M_f⟩) =
  |ψ_f⟩ ⊗ |-⟩ ⊗ |M_f⟩` (Lemma `lem:reduction`, Section 2.3).
* `Papers.arxiv_2512_17503.repeated_uqram_conditionally_iid` and
  `Papers.arxiv_2512_17503.partialTraceRight_repeated_uqram_output`: conditionally i.i.d.
  repeated queries under persistent basis memory yielding `|ψ_f⟩^{⊗ t}` on `t` fresh address
  registers (Corollary `cor:iid`, Section 2.3).
-/

public section

namespace Papers.arxiv_2512_17503

open Matrix Cslib.Quantum
open scoped ComplexOrder

section ProbeStates

variable {α : Type*}

/-- Phase sign `(-1)^{b} ∈ {1, -1}` associated to a Boolean value `b` (`false ↦ 1`, `true ↦ -1`). -/
def boolSign (b : Bool) : ℂ :=
  if b then -1 else 1

@[simp]
theorem boolSign_false : boolSign false = 1 := by rfl

@[simp]
theorem boolSign_true : boolSign true = -1 := by rfl

@[simp]
theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp [boolSign]

@[simp]
theorem star_boolSign (b : Bool) : star (boolSign b) = boolSign b := by
  cases b <;> simp [boolSign]

@[simp]
theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

@[simp]
theorem norm_boolSign (b : Bool) : ‖boolSign b‖ = 1 := by
  cases b <;> simp [boolSign]

/-- Uniform superposition address probe state `|+⟩ = (1 / √N) ∑_a |a⟩` on `EuclideanSpace ℂ α`. -/
noncomputable def plusState (α : Type*) [Fintype α] : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun _ : α ↦ ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹

theorem plusState_apply [Fintype α] (a : α) :
    (plusState α).ofLp a = ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ := by rfl

/-- Expansion of `|+⟩` in the computational basis `{|a⟩}`. -/
theorem plusState_eq_sum_ket [Fintype α] [DecidableEq α] :
    plusState α = ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ • ∑ a : α, ket a := by
  ext a
  simp only [plusState_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
    smul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]

/-- The uniform superposition state `|+⟩` has unit norm whenever `α` is nonempty. -/
theorem norm_plusState [Fintype α] [Nonempty α] : ‖plusState α‖ = 1 := by
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖plusState α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [plusState_apply, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hN.le, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  nlinarith [norm_nonneg (plusState α)]

/-- Data register probe state `|-⟩ = (1 / √2) (|0⟩ - |1⟩)` on `EuclideanSpace ℂ Bool`. -/
noncomputable def minusState : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b : Bool ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * boolSign b

theorem minusState_apply (b : Bool) :
    minusState.ofLp b = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * boolSign b := by rfl

/-- Expansion `|-⟩ = (1 / √2) (|0⟩ - |1⟩)` in the computational basis of `Bool`. -/
theorem minusState_eq_sub_ket :
    minusState = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket false - ket true) := by
  ext b
  cases b <;> simp [minusState_apply, ket_apply]

/-- The data probe state `|-⟩` has unit norm. -/
theorem norm_minusState : ‖minusState‖ = 1 := by
  have hsq : ‖minusState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [minusState_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_boolSign, mul_one, inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    ring
  nlinarith [norm_nonneg minusState]

/-- Diagonal phase oracle `P_f = ∑_a (-1)^{f(a)} |a⟩⟨a|` associated to `f : α → Bool`. -/
def phaseOracle [DecidableEq α] (f : α → Bool) : Matrix α α ℂ :=
  Matrix.diagonal fun a ↦ boolSign (f a)

theorem phaseOracle_apply [DecidableEq α] (f : α → Bool) (a b : α) :
    phaseOracle f a b = if a = b then boolSign (f a) else 0 :=
  Matrix.diagonal_apply _ a b

/-- `P_f` is Hermitian and involutive, hence unitary. -/
theorem phaseOracle_isHermitian [DecidableEq α] (f : α → Bool) :
    (phaseOracle f).IsHermitian := by
  rw [IsHermitian, phaseOracle, diagonal_conjTranspose]
  congr 1
  funext a
  exact star_boolSign (f a)

theorem phaseOracle_mul_self [Fintype α] [DecidableEq α] (f : α → Bool) :
    phaseOracle f * phaseOracle f = 1 := by
  rw [phaseOracle, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  exact boolSign_mul_self (f a)

theorem phaseOracle_mem_unitaryGroup [Fintype α] [DecidableEq α] (f : α → Bool) :
    phaseOracle f ∈ unitaryGroup α ℂ :=
  (phaseOracle_isHermitian f).mem_unitaryGroup_of_mul_self (phaseOracle_mul_self f)

/-- Phase-encoded address state `|ψ_f⟩ = P_f |+⟩ = (1 / √N) ∑_a (-1)^{f(a)} |a⟩`
(Eq. `eq:address-state`, Section 2.3). -/
noncomputable def addressState [Fintype α] (f : α → Bool) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun a : α ↦ ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ * boolSign (f a)

theorem addressState_apply [Fintype α] (f : α → Bool) (a : α) :
    (addressState f).ofLp a = ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ * boolSign (f a) := by rfl

/-- `|ψ_f⟩ = P_f |+⟩`. -/
theorem addressState_eq_phaseOracle_mulVec [Fintype α] [DecidableEq α] (f : α → Bool) :
    (addressState f).ofLp = phaseOracle f *ᵥ (plusState α).ofLp := by
  funext a
  simp only [addressState_apply, phaseOracle, mulVec_diagonal, plusState_apply, mul_comm]

/-- Expansion `|ψ_f⟩ = (1 / √N) ∑_a (-1)^{f(a)} |a⟩` in the computational basis. -/
theorem addressState_eq_sum_ket [Fintype α] [DecidableEq α] (f : α → Bool) :
    addressState f =
      ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ • ∑ a : α, boolSign (f a) • ket a := by
  ext a
  simp only [addressState_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The address state `|ψ_f⟩` has unit norm whenever `α` is nonempty. -/
theorem norm_addressState [Fintype α] [Nonempty α] (f : α → Bool) : ‖addressState f‖ = 1 := by
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖addressState f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [addressState_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_boolSign, mul_one, inv_pow,
      Real.sq_sqrt hN.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  nlinarith [norm_nonneg (addressState f)]

/-- Complementing `f` changes `|ψ_f⟩` only by a global minus sign: `|ψ_{1-f}⟩ = -|ψ_f⟩`
(Remark on Complement symmetry, Section 3.1). -/
theorem addressState_compl [Fintype α] (f : α → Bool) :
    addressState (fun a ↦ !f a) = -addressState f := by
  ext a
  simp only [addressState_apply, PiLp.neg_apply, boolSign_not, mul_neg]

/-- Gram-matrix overlap `⟨ψ_f | ψ_g⟩ = (1 / N) ∑_a (-1)^{f(a) ⊕ g(a)}` (Remark `rem:gram`). -/
theorem inner_addressState [Fintype α] (f g : α → Bool) :
    inner ℂ (addressState f) (addressState g) =
      ((Fintype.card α : ℝ) : ℂ)⁻¹ * ∑ a : α, boolSign (xor (f a) (g a)) := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [addressState_apply, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]
  have hsb : (starRingEnd ℂ) (boolSign (f a)) = boolSign (f a) := star_boolSign (f a)
  rw [hsb]
  have hsq : (((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹) = ((Fintype.card α : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hxor : boolSign (g a) * boolSign (f a) = boolSign (xor (f a) (g a)) := by
    cases f a <;> cases g a <;> simp [boolSign]
  calc
    (((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ * boolSign (g a)) *
        (((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ * boolSign (f a))
      = (((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹) *
          (boolSign (g a) * boolSign (f a)) := by ring
    _ = ((Fintype.card α : ℝ) : ℂ)⁻¹ * boolSign (xor (f a) (g a)) := by rw [hsq, hxor]

/-- Truth-table computational-basis memory state `|M_f⟩_M = ⨂_a |f(a)⟩_M` storing `f : α → Bool`
in the `N`-qubit memory register `EuclideanSpace ℂ (α → Bool)` (Section 2.1). -/
noncomputable def truthTableState [Fintype α] (f : α → Bool) :
    EuclideanSpace ℂ (α → Bool) :=
  ket f

theorem norm_truthTableState [Fintype α] [DecidableEq α] (f : α → Bool) :
    ‖truthTableState f‖ = 1 :=
  norm_ket f

end ProbeStates

section UQRAMUnitary

variable (α : Type*)

/-- Computational-basis permutation underlying the Universal QRAM unitary:
`(a, y, m) ↦ (a, y ⊕ m(a), m)` (Definition in Section 2.2, Eq. `eq:uqram-general`). -/
def uqramPerm : Equiv.Perm (α × Bool × (α → Bool)) where
  toFun p := (p.1, xor p.2.1 (p.2.2 p.1), p.2.2)
  invFun p := (p.1, xor p.2.1 (p.2.2 p.1), p.2.2)
  left_inv p := by
    rcases p with ⟨a, y, m⟩
    ext <;> simp
  right_inv p := by
    rcases p with ⟨a, y, m⟩
    ext <;> simp

@[simp]
theorem uqramPerm_apply (a : α) (y : Bool) (m : α → Bool) :
    uqramPerm α (a, y, m) = (a, xor y (m a), m) := by rfl

@[simp]
theorem uqramPerm_symm : (uqramPerm α).symm = uqramPerm α := by rfl

@[simp]
theorem uqramPerm_inv : (uqramPerm α)⁻¹ = uqramPerm α := by rfl

theorem uqramPerm_mul_self : uqramPerm α * uqramPerm α = 1 := by
  ext ⟨a, y, m⟩ <;> simp

/-- Matrix representation of the fixed Universal QRAM unitary `U_UQRAM` on `A ⊗ D ⊗ M`
(Definition in Section 2.2, Eq. `eq:uqram-general`). -/
def uqramMatrix [Fintype α] [DecidableEq α] :
    Matrix (α × Bool × (α → Bool)) (α × Bool × (α → Bool)) ℂ :=
  (uqramPerm α).permMatrix ℂ

/-- Remark (Unitarity, Section 2.2): `U_UQRAM` is Hermitian (`U_UQRAM† = U_UQRAM`). -/
theorem uqramMatrix_isHermitian [Fintype α] [DecidableEq α] :
    (uqramMatrix α).IsHermitian := by
  rw [IsHermitian, uqramMatrix, Matrix.conjTranspose_permMatrix, uqramPerm_inv]

/-- Remark (Unitarity, Section 2.2): `U_UQRAM^2 = I_{A ⊗ D ⊗ M}`. -/
theorem uqramMatrix_mul_self [Fintype α] [DecidableEq α] :
    uqramMatrix α * uqramMatrix α = 1 := by
  rw [uqramMatrix, ← Matrix.permMatrix_mul, uqramPerm_mul_self, Matrix.permMatrix_one]

/-- Remark (Unitarity, Section 2.2): `U_UQRAM` is a unitary matrix on `A ⊗ D ⊗ M`. -/
theorem uqramMatrix_mem_unitaryGroup [Fintype α] [DecidableEq α] :
    uqramMatrix α ∈ unitaryGroup (α × Bool × (α → Bool)) ℂ :=
  (uqramMatrix_isHermitian α).mem_unitaryGroup_of_mul_self (uqramMatrix_mul_self α)

/-- Action of `U_UQRAM` on a state vector `ψ ∈ A ⊗ D ⊗ M`. -/
noncomputable def uqramApply [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ (α × Bool × (α → Bool))) :
    EuclideanSpace ℂ (α × Bool × (α → Bool)) :=
  WithLp.toLp 2 (uqramMatrix α *ᵥ ψ.ofLp)

theorem uqramApply_ofLp [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ (α × Bool × (α → Bool))) (p : α × Bool × (α → Bool)) :
    (uqramApply α ψ).ofLp p = ψ.ofLp (uqramPerm α p) := by
  simp [uqramApply, uqramMatrix, Matrix.permMatrix_mulVec]

/-- Norm preservation (unitarity on Hilbert space) of `U_UQRAM`. -/
theorem norm_uqramApply [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ (α × Bool × (α → Bool))) :
    ‖uqramApply α ψ‖ = ‖ψ‖ := by
  have hU : (uqramMatrix α)ᴴ * uqramMatrix α = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (uqramMatrix_mem_unitaryGroup α)
  exact Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hU ψ

/-- Definition (U-QRAM query on basis memories, Eq. `eq:uqram-general`):
`U_UQRAM (|a⟩_A ⊗ |y⟩_D ⊗ |m⟩_M) = |a⟩_A ⊗ |y ⊕ m_a⟩_D ⊗ |m⟩_M`. -/
theorem uqramApply_basis [Fintype α] [DecidableEq α]
    (a : α) (y : Bool) (m : α → Bool) :
    uqramApply α (prodState (ket a) (prodState (ket y) (ket m))) =
      prodState (ket a) (prodState (ket (xor y (m a))) (ket m)) := by
  ext ⟨a', y', m'⟩
  rw [uqramApply_ofLp, prodState_ket, prodState_ket, prodState_ket, prodState_ket,
    ket_apply, ket_apply, uqramPerm_apply]
  congr 1
  simp only [Prod.mk.injEq, eq_iff_iff]
  constructor
  · rintro ⟨rfl, hy, rfl⟩
    refine ⟨rfl, ?_, rfl⟩
    rw [← hy]
    simp
  · rintro ⟨rfl, hy, rfl⟩
    refine ⟨rfl, ?_, rfl⟩
    rw [hy]
    simp

/-- Remark (Key properties (b) Memory preservation): for any address-data state `φ` and
computational-basis memory `|m⟩_M`, `U_UQRAM` preserves `|m⟩_M` as a tensor factor. -/
theorem uqramApply_preserves_basis_memory [Fintype α] [DecidableEq α]
    (φ : EuclideanSpace ℂ (α × Bool)) (m : α → Bool) :
    uqramApply α (WithLp.toLp 2 fun p : α × Bool × (α → Bool) ↦
        φ.ofLp (p.1, p.2.1) * (ket m).ofLp p.2.2) =
      WithLp.toLp 2 fun p : α × Bool × (α → Bool) ↦
        φ.ofLp (p.1, xor p.2.1 (m p.1)) * (ket m).ofLp p.2.2 := by
  ext ⟨a, y, m'⟩
  rw [uqramApply_ofLp]
  simp only [uqramPerm_apply, ket_apply]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Remark (Key properties (c) Address locality): on basis states `(a, y, m)` and `(a, y, m')`
agreeing at address `a`, the output data-qubit basis labels coincide. -/
theorem uqramPerm_address_local (a : α) (y : Bool) (m m' : α → Bool) (h : m a = m' a) :
    (uqramPerm α (a, y, m)).2.1 = (uqramPerm α (a, y, m')).2.1 := by
  simp [uqramPerm_apply, h]

/-- **Lemma 2.3 (U-QRAM--Phase-Oracle Reduction, `lem:reduction`)**:
applying `U_UQRAM` to `|+⟩_A ⊗ |-⟩_D ⊗ |M_f⟩_M` produces `|ψ_f⟩_A ⊗ |-⟩_D ⊗ |M_f⟩_M`. -/
theorem uqram_phase_oracle_reduction [Fintype α] [DecidableEq α] (f : α → Bool) :
    uqramApply α (prodState (plusState α) (prodState minusState (truthTableState f))) =
      prodState (addressState f) (prodState minusState (truthTableState f)) := by
  ext ⟨a, y, m⟩
  rw [uqramApply_ofLp, prodState_apply, prodState_apply, prodState_apply, prodState_apply,
    uqramPerm_apply, plusState_apply, addressState_apply, minusState_apply, minusState_apply,
    truthTableState, ket_apply]
  split_ifs with hm
  · dsimp only at hm ⊢
    rw [hm]
    have hsign : boolSign (xor y (f a)) = boolSign (f a) * boolSign y := by
      cases y <;> cases f a <;> simp [boolSign]
    rw [hsign]
    ring
  · simp

end UQRAMUnitary

section RepeatedQueries

variable {ι : Type*}

/-- `t`-fold tensor power `|ψ⟩^{⊗ t}` in `EuclideanSpace ℂ (Fin t → ι)`. -/
noncomputable def tensorPowState (t : ℕ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin t → ι) :=
  WithLp.toLp 2 fun x : Fin t → ι ↦ ∏ j : Fin t, ψ.ofLp (x j)

theorem tensorPowState_apply (t : ℕ) (ψ : EuclideanSpace ℂ ι) (x : Fin t → ι) :
    (tensorPowState t ψ).ofLp x = ∏ j : Fin t, ψ.ofLp (x j) := by rfl

/-- The density matrix of `|ψ⟩^{⊗ t}` equals the `t`-fold Kronecker power `(|ψ⟩⟨ψ|)^{⊗ t}`. -/
theorem pureState_tensorPowState (t : ℕ) (ψ : EuclideanSpace ℂ ι) :
    pureState (tensorPowState t ψ) = Matrix.kroneckerPow (pureState ψ) t := by
  ext x y
  simp only [pureState_apply, tensorPowState_apply, Matrix.kroneckerPow_apply, star_prod,
    Finset.prod_mul_distrib]

/-- Norm of `|ψ⟩^{⊗ t}` is `‖ψ‖ ^ t`. -/
theorem norm_tensorPowState [Fintype ι] (t : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖tensorPowState t ψ‖ = ‖ψ‖ ^ t := by
  have hsq : ‖tensorPowState t ψ‖ ^ 2 = (‖ψ‖ ^ t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ x : Fin t → ι, ‖(tensorPowState t ψ).ofLp x‖ ^ 2 =
        ∏ j : Fin t, ‖ψ.ofLp (x j)‖ ^ 2 := fun x ↦ by
      rw [tensorPowState_apply, norm_prod, Finset.prod_pow]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin t) (a : ι) ↦ ‖ψ.ofLp a‖ ^ 2)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← EuclideanSpace.norm_sq_eq]
    ring
  nlinarith [norm_nonneg (tensorPowState t ψ), pow_nonneg (norm_nonneg ψ) t]

/-- Single U-QRAM query acting on the `j`-th address/data register pair `(A_j, D_j)` and the
shared persistent memory register `M`, leaving all other registers untouched. -/
def singleRegisterUqramPerm (α : Type*) (t : ℕ) (j : Fin t) :
    Equiv.Perm ((Fin t → α) × (Fin t → Bool) × (α → Bool)) where
  toFun p := (p.1, Function.update p.2.1 j (xor (p.2.1 j) (p.2.2 (p.1 j))), p.2.2)
  invFun p := (p.1, Function.update p.2.1 j (xor (p.2.1 j) (p.2.2 (p.1 j))), p.2.2)
  left_inv p := by
    rcases p with ⟨a, y, m⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update, hi]
  right_inv p := by
    rcases p with ⟨a, y, m⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update, hi]

/-- The `t`-query persistent-memory U-QRAM permutation, applying `U_UQRAM` once to each of the `t`
fresh address/data register pairs `(A_j, D_j)` against the same persistent memory register `M`. -/
def repeatedUqramPerm (α : Type*) (t : ℕ) :
    Equiv.Perm ((Fin t → α) × (Fin t → Bool) × (α → Bool)) where
  toFun p := (p.1, fun j ↦ xor (p.2.1 j) (p.2.2 (p.1 j)), p.2.2)
  invFun p := (p.1, fun j ↦ xor (p.2.1 j) (p.2.2 (p.1 j)), p.2.2)
  left_inv p := by
    rcases p with ⟨a, y, m⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    simp
  right_inv p := by
    rcases p with ⟨a, y, m⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    simp

@[simp]
theorem repeatedUqramPerm_inv (α : Type*) (t : ℕ) :
    (repeatedUqramPerm α t)⁻¹ = repeatedUqramPerm α t := by rfl

/-- The `t`-query persistent-memory permutation equals the composition of the `t` single-register
U-QRAM queries (in any order, as they pairwise commute on distinct `(A_j, D_j)` pairs). -/
theorem repeatedUqramPerm_eq_list_prod (α : Type*) (t : ℕ) :
    repeatedUqramPerm α t =
      ((List.finRange t).map (singleRegisterUqramPerm α t)).prod := by
  have hgen : ∀ (l : List (Fin t)), l.Nodup →
      ∀ (a : Fin t → α) (y : Fin t → Bool) (m : α → Bool),
        (l.map (singleRegisterUqramPerm α t)).prod (a, y, m) =
          (a, fun j ↦ if j ∈ l then xor (y j) (m (a j)) else y j, m) := by
    intro l
    induction l with
    | nil =>
      intro _ a y m
      simp
    | cons k rest ih =>
      intro hnd a y m
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih hnd.2]
      simp only [singleRegisterUqramPerm, Equiv.coe_fn_mk]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      funext j
      by_cases hjk : j = k
      · subst hjk
        simp [Function.update, hnd.1]
      · simp [Function.update, hjk]
  refine Equiv.ext fun ⟨a, y, m⟩ ↦ ?_
  rw [hgen (List.finRange t) (List.nodup_finRange t) a y m]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  simp [repeatedUqramPerm]

/-- Matrix of the `t`-query persistent-memory U-QRAM unitary on `A^{⊗ t} ⊗ D^{⊗ t} ⊗ M`. -/
def repeatedUqramMatrix (α : Type*) (t : ℕ) [Fintype α] [DecidableEq α] :
    Matrix ((Fin t → α) × (Fin t → Bool) × (α → Bool))
      ((Fin t → α) × (Fin t → Bool) × (α → Bool)) ℂ :=
  (repeatedUqramPerm α t).permMatrix ℂ

/-- Action of `t` persistent-memory U-QRAM queries on a state vector. -/
noncomputable def repeatedUqramApply (α : Type*) (t : ℕ) [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ ((Fin t → α) × (Fin t → Bool) × (α → Bool))) :
    EuclideanSpace ℂ ((Fin t → α) × (Fin t → Bool) × (α → Bool)) :=
  WithLp.toLp 2 (repeatedUqramMatrix α t *ᵥ ψ.ofLp)

theorem repeatedUqramMatrix_mem_unitaryGroup (α : Type*) (t : ℕ) [Fintype α] [DecidableEq α] :
    repeatedUqramMatrix α t ∈ unitaryGroup ((Fin t → α) × (Fin t → Bool) × (α → Bool)) ℂ := by
  have hH : (repeatedUqramMatrix α t).IsHermitian := by
    rw [IsHermitian, repeatedUqramMatrix, Matrix.conjTranspose_permMatrix, repeatedUqramPerm_inv]
  have hsq : repeatedUqramMatrix α t * repeatedUqramMatrix α t = 1 := by
    rw [repeatedUqramMatrix, ← Matrix.permMatrix_mul]
    have hmul : repeatedUqramPerm α t * repeatedUqramPerm α t = 1 := by
      ext ⟨a, y, m⟩ <;> simp [repeatedUqramPerm]
    rw [hmul, Matrix.permMatrix_one]
  exact hH.mem_unitaryGroup_of_mul_self hsq

/-- **Corollary 2.4 (Conditionally i.i.d. repeated queries, `cor:iid`)**:
with persistent truth-table memory `|M_f⟩_M` and `t` fresh probe pairs `|+⟩^{⊗ t} ⊗ |-⟩^{⊗ t}`,
`t` applications of `U_UQRAM` produce `|ψ_f⟩^{⊗ t} ⊗ |-⟩^{⊗ t} ⊗ |M_f⟩_M`. -/
theorem repeated_uqram_conditionally_iid {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℕ) (f : α → Bool) :
    repeatedUqramApply α t
      (prodState (tensorPowState t (plusState α))
        (prodState (tensorPowState t minusState) (truthTableState f))) =
      prodState (tensorPowState t (addressState f))
        (prodState (tensorPowState t minusState) (truthTableState f)) := by
  ext ⟨a, y, m⟩
  simp only [repeatedUqramApply, repeatedUqramMatrix, Matrix.permMatrix_mulVec, WithLp.ofLp_toLp,
    Function.comp_apply, repeatedUqramPerm, Equiv.coe_fn_mk, prodState_apply,
    tensorPowState_apply, truthTableState, ket_apply]
  split_ifs with hm
  · rw [hm]
    have hprod :
        (∏ j : Fin t, (plusState α).ofLp (a j)) *
          (∏ j : Fin t, minusState.ofLp (xor (y j) (f (a j)))) =
        (∏ j : Fin t, (addressState f).ofLp (a j)) *
          (∏ j : Fin t, minusState.ofLp (y j)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [plusState_apply, addressState_apply, minusState_apply]
      have hsign : boolSign (xor (y j) (f (a j))) = boolSign (f (a j)) * boolSign (y j) := by
        cases y j <;> cases f (a j) <;> simp [boolSign]
      rw [hsign]
      ring
    simp [hprod]
  · simp

/-- Tracing out the `t` data registers and persistent memory register `D^{⊗ t} ⊗ M` after `t`
U-QRAM queries leaves the pure product state `(|ψ_f⟩⟨ψ_f|)^{⊗ t}` on the `t` address registers. -/
theorem partialTraceRight_repeated_uqram_output {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℕ) (f : α → Bool) :
    partialTraceRight
      (pureState (repeatedUqramApply α t
        (prodState (tensorPowState t (plusState α))
          (prodState (tensorPowState t minusState) (truthTableState f))))) =
      Matrix.kroneckerPow (pureState (addressState f)) t := by
  rw [repeated_uqram_conditionally_iid, ← pureState_tensorPowState]
  ext x y
  simp only [partialTraceRight_apply, pureState_apply, prodState_apply, star_mul']
  have hpull :
      ∑ k : (Fin t → Bool) × (α → Bool),
        ((tensorPowState t (addressState f)).ofLp x *
          ((tensorPowState t minusState).ofLp k.1 * (truthTableState f).ofLp k.2)) *
        (star ((tensorPowState t (addressState f)).ofLp y) *
          (star ((tensorPowState t minusState).ofLp k.1) *
            star ((truthTableState f).ofLp k.2))) =
      ((tensorPowState t (addressState f)).ofLp x *
        star ((tensorPowState t (addressState f)).ofLp y)) *
      ∑ k : (Fin t → Bool) × (α → Bool),
        ((tensorPowState t minusState).ofLp k.1 * (truthTableState f).ofLp k.2) *
        (star ((tensorPowState t minusState).ofLp k.1) *
          star ((truthTableState f).ofLp k.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hpull]
  have hnorm :
      ∑ k : (Fin t → Bool) × (α → Bool),
        ((tensorPowState t minusState).ofLp k.1 * (truthTableState f).ofLp k.2) *
        (star ((tensorPowState t minusState).ofLp k.1) *
          star ((truthTableState f).ofLp k.2)) = 1 := by
    have htr := trace_pureState (prodState (tensorPowState t minusState) (truthTableState f))
    rw [norm_prodState, norm_tensorPowState, norm_minusState, one_pow, norm_truthTableState,
      mul_one, one_pow, Complex.ofReal_one] at htr
    simpa [Matrix.trace, Matrix.diag, pureState_apply, prodState_apply, star_mul'] using htr
  rw [hnorm, mul_one]

end RepeatedQueries

end Papers.arxiv_2512_17503
