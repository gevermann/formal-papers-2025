module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic J. Williamson, "Partial
   Self-Correction in Layer Codes", arXiv:2510.09218, https://arxiv.org/abs/2510.09218. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09218.Decoder
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# CSS Stabilizer Hamiltonian, Syndrome Projectors, and Appendix A Thermal Tail Bounds

This module constructs the canonical CSS stabilizer Hamiltonian (`arXiv:2510.09218`, Appendix A,
L405–412) on the full `2^|Q|`-dimensional Hilbert space `Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ`,
together with its complete family of commuting orthogonal syndrome projectors `syndromeProj C s`,
exact spectral decomposition of `exp (-β H_C)`, exact `2^k` syndrome-subspace degeneracy, and the
Appendix A binomial and Chernoff thermal tail bounds (`arXiv:2510.09218`, Eqs. (456)–(467)).

## Main definitions

* `Papers.arxiv_2510_09218.xCheckOp`, `Papers.arxiv_2510_09218.zCheckOp`: matrix
  representations of the $X$- and $Z$-type stabilizer checks of a CSS code `C`.
* `Papers.arxiv_2510_09218.cssHamiltonian`: CSS stabilizer Hamiltonian
  `H_C = ∑_i (1/2)(1 - c_i^X) + ∑_j (1/2)(1 - c_j^Z)` with zero-energy code space and unit
  excitation energy per violated check.
* `Papers.arxiv_2510_09218.syndromeProj`: orthogonal projector `Π_s` onto the syndrome subspace
  `s = (s_Z, s_X)`.
* `Papers.arxiv_2510_09218.highEnergyProj`: projector `Q_m` onto syndrome eigenspaces of energy
  at least `m`.

## Main results

* `syndromeProj_mul`, `sum_syndromeProj`, `pauli_conj_syndromeProj`,
  `stabilizer_mul_syndromeProj_zero`: exact algebraic calculus of syndrome projectors and Pauli
  conjugation.
* `cssHamiltonian_eq_sum_syndromeProj`, `exp_neg_beta_cssHamiltonian`: exact spectral
  decomposition of `H_C` and `exp (-β H_C)`.
* `trace_syndromeProj_zero`, `trace_syndromeProj_of_valid`, `syndromeProj_eq_zero_of_invalid`:
  exact `2^k` degeneracy of every valid syndrome subspace and vanishing on invalid syndromes.
* `thermal_tail_binomial_bound`, `thermal_tail_chernoff_bound`, `thermal_entropy_factor_le_exp`:
  exact formalization of `arXiv:2510.09218`, Eqs. (456)–(467).
-/

public section

namespace Papers.arxiv_2510_09218

open Finset Matrix InformationTheory.Coding
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

private lemma zmod2_add_self₅ (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_eq_zero_or_one₅ (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Binary character `(-1)^a ∈ {1, -1} ⊂ ℂ` for `a : ZMod 2`. -/
def zmod2Sign (a : ZMod 2) : ℂ :=
  if a = 0 then 1 else -1

@[simp] theorem zmod2Sign_zero : zmod2Sign 0 = 1 := by
  simp [zmod2Sign]

@[simp] theorem zmod2Sign_one : zmod2Sign 1 = -1 := by
  simp [zmod2Sign]

theorem zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one₅ a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one₅ b with rfl | rfl <;>
    simp [zmod2Sign, h11]

@[simp] theorem star_zmod2Sign (a : ZMod 2) : star (zmod2Sign a) = zmod2Sign a := by
  rcases zmod2_eq_zero_or_one₅ a with rfl | rfl <;> simp [zmod2Sign]

@[simp] theorem zmod2Sign_mul_self (a : ZMod 2) : zmod2Sign a * zmod2Sign a = 1 := by
  rcases zmod2_eq_zero_or_one₅ a with rfl | rfl <;> norm_num [zmod2Sign]

/-- Character orthogonality over `(ι → ZMod 2)`. -/
theorem sum_zmod2Sign_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    (∑ u : ι → ZMod 2, zmod2Sign (u ⬝ᵥ v)) = if v = 0 then ((2 : ℂ) ^ Fintype.card ι) else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte, dotProduct_zero, zmod2Sign_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one]
    norm_cast
  · simp only [hv, ↓reduceIte]
    have hex : ∃ i₀ : ι, v i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    have hv1 : v i₀ = 1 := by
      rcases zmod2_eq_zero_or_one₅ (v i₀) with h0 | h1
      · exact (hi₀ h0).elim
      · exact h1
    let S := ∑ u : ι → ZMod 2, zmod2Sign (u ⬝ᵥ v)
    have hshift : S = -S := by
      let d : ι → ZMod 2 := Pi.single i₀ (1 : ZMod 2)
      let e : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
        { toFun := fun u ↦ u + d
          invFun := fun u ↦ u + d
          left_inv := fun u ↦ funext fun i ↦ by
            simp only [Pi.add_apply, add_assoc, zmod2_add_self₅, add_zero]
          right_inv := fun u ↦ funext fun i ↦ by
            simp only [Pi.add_apply, add_assoc, zmod2_add_self₅, add_zero] }
      have h1 : S = ∑ u : ι → ZMod 2, zmod2Sign ((u + d) ⬝ᵥ v) :=
        (Fintype.sum_equiv e (fun u ↦ zmod2Sign ((u + d) ⬝ᵥ v))
          (fun u ↦ zmod2Sign (u ⬝ᵥ v)) fun _ ↦ rfl).symm
      have h2 : (∑ u : ι → ZMod 2, zmod2Sign ((u + d) ⬝ᵥ v)) =
          ∑ u : ι → ZMod 2, -zmod2Sign (u ⬝ᵥ v) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hd : (u + d) ⬝ᵥ v = u ⬝ᵥ v + 1 := by
          rw [add_dotProduct]
          simp [d, dotProduct, Pi.single_apply, hv1]
        rw [hd, zmod2Sign_add, zmod2Sign_one, mul_neg_one]
      exact h1.trans (h2.trans (Finset.sum_neg_distrib (f := fun u ↦ zmod2Sign (u ⬝ᵥ v))))
    have h2 : (2 : ℂ) * S = 0 := by
      have : S + S = 0 := by
        calc
          S + S = S + (-S) := by nth_rw 2 [hshift]
          _ = 0 := add_neg_cancel S
      linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### 1. CSS Check Matrices and Pauli Conjugation -/

section CheckMatrices

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- Any involutive Pauli operator (`P * P = 1`) has Hermitian matrix `P.toMatrixᴴ = P.toMatrix`. -/
theorem pauliOp_toMatrix_conjTranspose_of_mul_self {P : PauliOp Q} (hP : P * P = 1) :
    P.toMatrixᴴ = P.toMatrix := by
  classical
  have h1 : P.toMatrix * P.toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, hP, PauliOp.toMatrix_one]
  calc
    P.toMatrixᴴ = P.toMatrixᴴ * 1 := (Matrix.mul_one _).symm
    _ = P.toMatrixᴴ * (P.toMatrix * P.toMatrix) := by rw [h1]
    _ = (P.toMatrixᴴ * P.toMatrix) * P.toMatrix := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * P.toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self]
    _ = P.toMatrix := Matrix.one_mul _

/-- Matrix of the $X$-type check `i` of `C`. -/
def xCheckOp (C : CSSCode rowX rowZ Q) (i : rowX) : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  (PauliOp.pauliX (C.hX i)).toMatrix

/-- Matrix of the $Z$-type check `j` of `C`. -/
def zCheckOp (C : CSSCode rowX rowZ Q) (j : rowZ) : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  (PauliOp.pauliZ (C.hZ j)).toMatrix

omit [DecidableEq Q] in
theorem pauliX_toMatrix_isHermitian (x : Q → ZMod 2) :
    (PauliOp.pauliX x).toMatrix.IsHermitian := by
  refine pauliOp_toMatrix_conjTranspose_of_mul_self ?_
  rw [PauliOp.pauliX_mul_pauliX]
  have hx : x + x = 0 := funext fun q ↦ zmod2_add_self₅ (x q)
  rw [hx, PauliOp.pauliX_zero]

omit [DecidableEq Q] in
theorem pauliZ_toMatrix_isHermitian (z : Q → ZMod 2) :
    (PauliOp.pauliZ z).toMatrix.IsHermitian := by
  refine pauliOp_toMatrix_conjTranspose_of_mul_self ?_
  rw [PauliOp.pauliZ_mul_pauliZ]
  have hz : z + z = 0 := funext fun q ↦ zmod2_add_self₅ (z q)
  rw [hz, PauliOp.pauliZ_zero]

theorem xCheckOp_isHermitian (C : CSSCode rowX rowZ Q) (i : rowX) :
    (xCheckOp C i).IsHermitian :=
  pauliX_toMatrix_isHermitian (C.hX i)

theorem zCheckOp_isHermitian (C : CSSCode rowX rowZ Q) (j : rowZ) :
    (zCheckOp C j).IsHermitian :=
  pauliZ_toMatrix_isHermitian (C.hZ j)

theorem xCheckOp_mul_self (C : CSSCode rowX rowZ Q) (i : rowX) :
    xCheckOp C i * xCheckOp C i = 1 := by
  rw [xCheckOp, ← PauliOp.toMatrix_mul, PauliOp.pauliX_mul_pauliX]
  have hx : C.hX i + C.hX i = 0 := funext fun q ↦ zmod2_add_self₅ _
  rw [hx, PauliOp.pauliX_zero, PauliOp.toMatrix_one]

theorem zCheckOp_mul_self (C : CSSCode rowX rowZ Q) (j : rowZ) :
    zCheckOp C j * zCheckOp C j = 1 := by
  rw [zCheckOp, ← PauliOp.toMatrix_mul, PauliOp.pauliZ_mul_pauliZ]
  have hz : C.hZ j + C.hZ j = 0 := funext fun q ↦ zmod2_add_self₅ _
  rw [hz, PauliOp.pauliZ_zero, PauliOp.toMatrix_one]

omit [DecidableEq Q] in
private lemma phase_two_toMatrix (a : ZMod 2) :
    (PauliOp.mk (2 * (a.val : ZMod 4)) (0 : Q → ZMod 2) 0).toMatrix =
      zmod2Sign a • (1 : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) := by
  classical
  rcases zmod2_eq_zero_or_one₅ a with rfl | rfl
  · ext u v
    simp only [PauliOp.toMatrix_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, pow_zero,
      Pi.zero_apply, zero_mul, prod_const_one, mul_one, add_zero, zmod2Sign_zero, one_smul,
      Matrix.one_apply]
  · ext u v
    have hval : ((2 * ((1 : ZMod 2).val : ZMod 4) : ZMod 4)).val = 2 := by decide
    simp only [PauliOp.toMatrix_apply, hval, Complex.I_sq, Pi.zero_apply, zero_mul, ZMod.val_zero,
      pow_zero, prod_const_one, mul_one, add_zero, zmod2Sign_one, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero]

/-- Conjugating a Pauli-$X$ matrix by any Pauli `P` multiplies it by `zmod2Sign (x ⬝ᵥ P.zVec)`. -/
theorem pauli_conj_pauliX (P : PauliOp Q) (x : Q → ZMod 2) :
    P.toMatrix * (PauliOp.pauliX x).toMatrix * P.toMatrixᴴ =
      zmod2Sign (x ⬝ᵥ P.zVec) • (PauliOp.pauliX x).toMatrix := by
  have hmul : P * PauliOp.pauliX x =
      PauliOp.mk (2 * ((x ⬝ᵥ P.zVec).val : ZMod 4)) 0 0 * (PauliOp.pauliX x * P) := by
    ext
    · simp only [PauliOp.phase_mul, PauliOp.phase_pauliX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero,
        add_zero, zero_add]
      have hd : (∑ q : Q, P.zVec q * x q) = x ⬝ᵥ P.zVec := by
        simp only [dotProduct]; refine Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
      rw [hd]; ring
    · simp only [PauliOp.xVec_mul, PauliOp.xVec_pauliX, zero_add]; exact add_comm _ _
    · simp only [PauliOp.zVec_mul, PauliOp.zVec_pauliX, add_zero, zero_add]
  have hmat := congrArg PauliOp.toMatrix hmul
  rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, phase_two_toMatrix] at hmat
  calc
    P.toMatrix * (PauliOp.pauliX x).toMatrix * P.toMatrixᴴ
      = (zmod2Sign (x ⬝ᵥ P.zVec) • (1 : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) *
          ((PauliOp.pauliX x).toMatrix * P.toMatrix)) * P.toMatrixᴴ := by rw [hmat]
    _ = zmod2Sign (x ⬝ᵥ P.zVec) •
          ((PauliOp.pauliX x).toMatrix * (P.toMatrix * P.toMatrixᴴ)) := by
        simp [Matrix.mul_assoc]
    _ = zmod2Sign (x ⬝ᵥ P.zVec) • (PauliOp.pauliX x).toMatrix := by
        rw [PauliOp.toMatrix_mul_conjTranspose, Matrix.mul_one]

/-- Conjugating a Pauli-$Z$ matrix by any Pauli `P` multiplies it by `zmod2Sign (z ⬝ᵥ P.xVec)`. -/
theorem pauli_conj_pauliZ (P : PauliOp Q) (z : Q → ZMod 2) :
    P.toMatrix * (PauliOp.pauliZ z).toMatrix * P.toMatrixᴴ =
      zmod2Sign (z ⬝ᵥ P.xVec) • (PauliOp.pauliZ z).toMatrix := by
  have hmul : P * PauliOp.pauliZ z =
      PauliOp.mk (2 * ((z ⬝ᵥ P.xVec).val : ZMod 4)) 0 0 * (PauliOp.pauliZ z * P) := by
    ext
    · simp only [PauliOp.phase_mul, PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
        Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero,
        add_zero, zero_add]
      have h2 : (2 * ((z ⬝ᵥ P.xVec).val : ZMod 4) : ZMod 4) +
          (2 * ((z ⬝ᵥ P.xVec).val : ZMod 4) : ZMod 4) = 0 := by
        rcases zmod2_eq_zero_or_one₅ (z ⬝ᵥ P.xVec) with h | h <;> rw [h] <;> decide
      have hd : (∑ q : Q, z q * P.xVec q) = z ⬝ᵥ P.xVec := rfl
      rw [hd]
      calc
        P.phase = P.phase + (2 * ((z ⬝ᵥ P.xVec).val : ZMod 4) +
            2 * ((z ⬝ᵥ P.xVec).val : ZMod 4)) := by rw [h2, add_zero]
        _ = 2 * ((z ⬝ᵥ P.xVec).val : ZMod 4) +
            (P.phase + 2 * ((z ⬝ᵥ P.xVec).val : ZMod 4)) := by ring
    · simp only [PauliOp.xVec_mul, PauliOp.xVec_pauliZ, add_zero, zero_add]
    · simp only [PauliOp.zVec_mul, PauliOp.zVec_pauliZ, zero_add]; exact add_comm _ _
  have hmat := congrArg PauliOp.toMatrix hmul
  rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, phase_two_toMatrix] at hmat
  calc
    P.toMatrix * (PauliOp.pauliZ z).toMatrix * P.toMatrixᴴ
      = (zmod2Sign (z ⬝ᵥ P.xVec) • (1 : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) *
          ((PauliOp.pauliZ z).toMatrix * P.toMatrix)) * P.toMatrixᴴ := by rw [hmat]
    _ = zmod2Sign (z ⬝ᵥ P.xVec) •
          ((PauliOp.pauliZ z).toMatrix * (P.toMatrix * P.toMatrixᴴ)) := by
        simp [Matrix.mul_assoc]
    _ = zmod2Sign (z ⬝ᵥ P.xVec) • (PauliOp.pauliZ z).toMatrix := by
        rw [PauliOp.toMatrix_mul_conjTranspose, Matrix.mul_one]

/-- Any $X$-stabilizer `pauliX (u ᵥ* C.hX)` commutes with any $Z$-stabilizer
`pauliZ (v ᵥ* C.hZ)`. -/
theorem commute_pauliX_pauliZ_rowSpan (C : CSSCode rowX rowZ Q)
    (u : rowX → ZMod 2) (v : rowZ → ZMod 2) :
    Commute (PauliOp.pauliX (u ᵥ* C.hX)).toMatrix (PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix := by
  have horth : (u ᵥ* C.hX) ⬝ᵥ (v ᵥ* C.hZ) = 0 := by
    have h1 : (u ᵥ* C.hX) ⬝ᵥ (v ᵥ* C.hZ) = u ⬝ᵥ ((C.hX * C.hZᵀ) *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [h1, C.orth, Matrix.zero_mulVec, dotProduct_zero]
  have hcomm : Commute (PauliOp.pauliX (u ᵥ* C.hX)) (PauliOp.pauliZ (v ᵥ* C.hZ)) := by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    simp only [PauliOp.symplecticVec_apply, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
      PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, mul_zero, add_zero]
    exact horth
  change (PauliOp.pauliX (u ᵥ* C.hX)).toMatrix * (PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix =
    (PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix * (PauliOp.pauliX (u ᵥ* C.hX)).toMatrix
  rw [← PauliOp.toMatrix_mul, ← PauliOp.toMatrix_mul, hcomm.eq]

/-- CSS stabilizer Hamiltonian (`arXiv:2510.09218`, Appendix A, L405–412):
`H_C = ∑_i (1/2)(1 - c_i^X) + ∑_j (1/2)(1 - c_j^Z)`. -/
noncomputable def cssHamiltonian (C : CSSCode rowX rowZ Q) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  (∑ i : rowX, ((1 / 2 : ℂ) • (1 - xCheckOp C i))) +
    (∑ j : rowZ, ((1 / 2 : ℂ) • (1 - zCheckOp C j)))

/-- Total energy (number of violated checks) of a CSS syndrome `s = (s_Z, s_X)`. -/
@[expose] def syndromeEnergy (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) : ℕ :=
  hammingNorm s.1 + hammingNorm s.2

/-- Syndrome energy of a pair `(sZ, sX)`. -/
@[simp] theorem syndromeEnergy_mk (sZ : rowZ → ZMod 2) (sX : rowX → ZMod 2) :
    syndromeEnergy (sZ, sX) = hammingNorm sZ + hammingNorm sX := rfl

end CheckMatrices

/-! ### 2. Orthogonal Syndrome Projectors and Spectral Decomposition -/

section SyndromeProjectors

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q]
  [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]

/-- $X$-check sector syndrome projector `∏_i (1/2)(1 + (-1)^{s_X i} c_i^X)`, written in its
character-expanded form. -/
noncomputable def xSyndromeProj (C : CSSCode rowX rowZ Q) (sX : rowX → ZMod 2) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  ((2 : ℂ) ^ Fintype.card rowX)⁻¹ •
    ∑ u : rowX → ZMod 2, zmod2Sign (u ⬝ᵥ sX) • (PauliOp.pauliX (u ᵥ* C.hX)).toMatrix

/-- $Z$-check sector syndrome projector `∏_j (1/2)(1 + (-1)^{s_Z j} c_j^Z)`, written in its
character-expanded form. -/
noncomputable def zSyndromeProj (C : CSSCode rowX rowZ Q) (sZ : rowZ → ZMod 2) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  ((2 : ℂ) ^ Fintype.card rowZ)⁻¹ •
    ∑ v : rowZ → ZMod 2, zmod2Sign (v ⬝ᵥ sZ) • (PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix

/-- Orthogonal projector `Π_s` onto the syndrome subspace `s = (s_Z, s_X)` of `C`. -/
noncomputable def syndromeProj (C : CSSCode rowX rowZ Q)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  xSyndromeProj C s.2 * zSyndromeProj C s.1

theorem commute_xSyndromeProj_zSyndromeProj (C : CSSCode rowX rowZ Q)
    (sX : rowX → ZMod 2) (sZ : rowZ → ZMod 2) :
    Commute (xSyndromeProj C sX) (zSyndromeProj C sZ) := by
  change xSyndromeProj C sX * zSyndromeProj C sZ = zSyndromeProj C sZ * xSyndromeProj C sX
  have hL : xSyndromeProj C sX * zSyndromeProj C sZ =
      (((2 : ℂ) ^ Fintype.card rowX)⁻¹ * ((2 : ℂ) ^ Fintype.card rowZ)⁻¹) •
        ∑ u : rowX → ZMod 2, ∑ v : rowZ → ZMod 2,
          (zmod2Sign (u ⬝ᵥ sX) * zmod2Sign (v ⬝ᵥ sZ)) •
            ((PauliOp.pauliX (u ᵥ* C.hX)).toMatrix * (PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix) := by
    simp only [xSyndromeProj, zSyndromeProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · exact mul_comm _ _
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hR : zSyndromeProj C sZ * xSyndromeProj C sX =
      (((2 : ℂ) ^ Fintype.card rowX)⁻¹ * ((2 : ℂ) ^ Fintype.card rowZ)⁻¹) •
        ∑ u : rowX → ZMod 2, ∑ v : rowZ → ZMod 2,
          (zmod2Sign (u ⬝ᵥ sX) * zmod2Sign (v ⬝ᵥ sZ)) •
            ((PauliOp.pauliX (u ᵥ* C.hX)).toMatrix * (PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix) := by
    simp only [xSyndromeProj, zSyndromeProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (zmod2Sign (v ⬝ᵥ sZ)),
      (commute_pauliX_pauliZ_rowSpan C u v).eq]
  rw [hL, hR]

omit [DecidableEq rowZ] in
theorem xSyndromeProj_isHermitian (C : CSSCode rowX rowZ Q) (sX : rowX → ZMod 2) :
    (xSyndromeProj C sX).IsHermitian := by
  change (xSyndromeProj C sX)ᴴ = xSyndromeProj C sX
  simp only [xSyndromeProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_inv₀,
    star_pow, Complex.star_def, map_ofNat, star_zmod2Sign]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [pauliX_toMatrix_isHermitian]

omit [DecidableEq rowX] in
theorem zSyndromeProj_isHermitian (C : CSSCode rowX rowZ Q) (sZ : rowZ → ZMod 2) :
    (zSyndromeProj C sZ).IsHermitian := by
  change (zSyndromeProj C sZ)ᴴ = zSyndromeProj C sZ
  simp only [zSyndromeProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_inv₀,
    star_pow, Complex.star_def, map_ofNat, star_zmod2Sign]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [pauliZ_toMatrix_isHermitian]

theorem syndromeProj_isHermitian (C : CSSCode rowX rowZ Q)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) : (syndromeProj C s).IsHermitian := by
  change (xSyndromeProj C s.2 * zSyndromeProj C s.1)ᴴ = xSyndromeProj C s.2 * zSyndromeProj C s.1
  rw [Matrix.conjTranspose_mul, zSyndromeProj_isHermitian, xSyndromeProj_isHermitian,
    (commute_xSyndromeProj_zSyndromeProj C s.2 s.1).eq]

omit [DecidableEq rowZ] in
theorem pauliX_rowSpan_mul_xSyndromeProj (C : CSSCode rowX rowZ Q)
    (u₀ : rowX → ZMod 2) (sX : rowX → ZMod 2) :
    (PauliOp.pauliX (u₀ ᵥ* C.hX)).toMatrix * xSyndromeProj C sX =
      zmod2Sign (u₀ ⬝ᵥ sX) • xSyndromeProj C sX := by
  simp only [xSyndromeProj, Matrix.mul_smul, Finset.mul_sum]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  calc
    (∑ u : rowX → ZMod 2, zmod2Sign (u ⬝ᵥ sX) •
        ((PauliOp.pauliX (u₀ ᵥ* C.hX)).toMatrix * (PauliOp.pauliX (u ᵥ* C.hX)).toMatrix))
      = ∑ u : rowX → ZMod 2, zmod2Sign (u ⬝ᵥ sX) •
          (PauliOp.pauliX ((u₀ + u) ᵥ* C.hX)).toMatrix := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← PauliOp.toMatrix_mul, PauliOp.pauliX_mul_pauliX, Matrix.add_vecMul]
    _ = ∑ u : rowX → ZMod 2, zmod2Sign ((u₀ + u) ⬝ᵥ sX) •
          (PauliOp.pauliX ((u₀ + (u₀ + u)) ᵥ* C.hX)).toMatrix :=
          (Fintype.sum_equiv (Equiv.addLeft u₀)
            (fun u ↦ zmod2Sign ((u₀ + u) ⬝ᵥ sX) •
              (PauliOp.pauliX ((u₀ + (u₀ + u)) ᵥ* C.hX)).toMatrix)
            (fun u ↦ zmod2Sign (u ⬝ᵥ sX) • (PauliOp.pauliX ((u₀ + u) ᵥ* C.hX)).toMatrix)
            fun _ ↦ rfl).symm
    _ = ∑ u : rowX → ZMod 2, zmod2Sign (u₀ ⬝ᵥ sX) •
          (zmod2Sign (u ⬝ᵥ sX) • (PauliOp.pauliX (u ᵥ* C.hX)).toMatrix) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hu : u₀ + (u₀ + u) = u := funext fun i ↦ by
            simp only [Pi.add_apply, ← add_assoc, zmod2_add_self₅, zero_add]
          rw [hu, add_dotProduct, zmod2Sign_add, smul_smul]

omit [DecidableEq rowX] in
theorem pauliZ_rowSpan_mul_zSyndromeProj (C : CSSCode rowX rowZ Q)
    (v₀ : rowZ → ZMod 2) (sZ : rowZ → ZMod 2) :
    (PauliOp.pauliZ (v₀ ᵥ* C.hZ)).toMatrix * zSyndromeProj C sZ =
      zmod2Sign (v₀ ⬝ᵥ sZ) • zSyndromeProj C sZ := by
  simp only [zSyndromeProj, Matrix.mul_smul, Finset.mul_sum]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  calc
    (∑ v : rowZ → ZMod 2, zmod2Sign (v ⬝ᵥ sZ) •
        ((PauliOp.pauliZ (v₀ ᵥ* C.hZ)).toMatrix * (PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix))
      = ∑ v : rowZ → ZMod 2, zmod2Sign (v ⬝ᵥ sZ) •
          (PauliOp.pauliZ ((v₀ + v) ᵥ* C.hZ)).toMatrix := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← PauliOp.toMatrix_mul, PauliOp.pauliZ_mul_pauliZ, Matrix.add_vecMul]
    _ = ∑ v : rowZ → ZMod 2, zmod2Sign ((v₀ + v) ⬝ᵥ sZ) •
          (PauliOp.pauliZ ((v₀ + (v₀ + v)) ᵥ* C.hZ)).toMatrix :=
          (Fintype.sum_equiv (Equiv.addLeft v₀)
            (fun v ↦ zmod2Sign ((v₀ + v) ⬝ᵥ sZ) •
              (PauliOp.pauliZ ((v₀ + (v₀ + v)) ᵥ* C.hZ)).toMatrix)
            (fun v ↦ zmod2Sign (v ⬝ᵥ sZ) • (PauliOp.pauliZ ((v₀ + v) ᵥ* C.hZ)).toMatrix)
            fun _ ↦ rfl).symm
    _ = ∑ v : rowZ → ZMod 2, zmod2Sign (v₀ ⬝ᵥ sZ) •
          (zmod2Sign (v ⬝ᵥ sZ) • (PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hv : v₀ + (v₀ + v) = v := funext fun j ↦ by
            simp only [Pi.add_apply, ← add_assoc, zmod2_add_self₅, zero_add]
          rw [hv, add_dotProduct, zmod2Sign_add, smul_smul]

theorem xCheckOp_mul_syndromeProj (C : CSSCode rowX rowZ Q)
    (i : rowX) (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    xCheckOp C i * syndromeProj C s = zmod2Sign (s.2 i) • syndromeProj C s := by
  have hrow : Pi.single i (1 : ZMod 2) ᵥ* C.hX = C.hX i := by
    funext q; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hdot : Pi.single i (1 : ZMod 2) ⬝ᵥ s.2 = s.2 i := by simp
  rw [syndromeProj, ← Matrix.mul_assoc, xCheckOp, ← hrow, pauliX_rowSpan_mul_xSyndromeProj, hdot,
    Matrix.smul_mul]

theorem zCheckOp_mul_syndromeProj (C : CSSCode rowX rowZ Q)
    (j : rowZ) (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    zCheckOp C j * syndromeProj C s = zmod2Sign (s.1 j) • syndromeProj C s := by
  have hrow : Pi.single j (1 : ZMod 2) ᵥ* C.hZ = C.hZ j := by
    funext q; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hdot : Pi.single j (1 : ZMod 2) ⬝ᵥ s.1 = s.1 j := by simp
  rw [syndromeProj, (commute_xSyndromeProj_zSyndromeProj C s.2 s.1).eq, ← Matrix.mul_assoc,
    zCheckOp, ← hrow, pauliZ_rowSpan_mul_zSyndromeProj, hdot, Matrix.smul_mul,
    ← (commute_xSyndromeProj_zSyndromeProj C s.2 s.1).eq]

omit [DecidableEq rowZ] in
theorem xSyndromeProj_mul (C : CSSCode rowX rowZ Q) (sX sX' : rowX → ZMod 2) :
    xSyndromeProj C sX * xSyndromeProj C sX' =
      if sX = sX' then xSyndromeProj C sX else 0 := by
  classical
  calc
    xSyndromeProj C sX * xSyndromeProj C sX'
      = ((2 : ℂ) ^ Fintype.card rowX)⁻¹ •
          ∑ u : rowX → ZMod 2, zmod2Sign (u ⬝ᵥ sX) •
            ((PauliOp.pauliX (u ᵥ* C.hX)).toMatrix * xSyndromeProj C sX') := by
          simp only [xSyndromeProj, Matrix.smul_mul, Finset.sum_mul]
    _ = ((2 : ℂ) ^ Fintype.card rowX)⁻¹ •
          ((∑ u : rowX → ZMod 2, zmod2Sign (u ⬝ᵥ (sX + sX'))) • xSyndromeProj C sX') := by
          rw [Finset.sum_smul]
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [pauliX_rowSpan_mul_xSyndromeProj, smul_smul, dotProduct_add, zmod2Sign_add]
    _ = if sX = sX' then xSyndromeProj C sX else 0 := by
          rw [sum_zmod2Sign_dotProduct]
          by_cases h : sX = sX'
          · subst h
            have h0 : sX + sX = 0 := funext fun i ↦ zmod2_add_self₅ _
            simp [h0, smul_smul]
          · have hne : sX + sX' ≠ 0 := fun h0 ↦ h (funext fun i ↦ by
              have hi := congrFun h0 i
              simp only [Pi.add_apply, Pi.zero_apply] at hi
              have hadd := congrArg (sX i + ·) hi
              rw [← add_assoc, zmod2_add_self₅, zero_add, add_zero] at hadd
              exact hadd.symm)
            simp [h, hne]

omit [DecidableEq rowX] in
theorem zSyndromeProj_mul (C : CSSCode rowX rowZ Q) (sZ sZ' : rowZ → ZMod 2) :
    zSyndromeProj C sZ * zSyndromeProj C sZ' =
      if sZ = sZ' then zSyndromeProj C sZ else 0 := by
  classical
  calc
    zSyndromeProj C sZ * zSyndromeProj C sZ'
      = ((2 : ℂ) ^ Fintype.card rowZ)⁻¹ •
          ∑ v : rowZ → ZMod 2, zmod2Sign (v ⬝ᵥ sZ) •
            ((PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix * zSyndromeProj C sZ') := by
          simp only [zSyndromeProj, Matrix.smul_mul, Finset.sum_mul]
    _ = ((2 : ℂ) ^ Fintype.card rowZ)⁻¹ •
          ((∑ v : rowZ → ZMod 2, zmod2Sign (v ⬝ᵥ (sZ + sZ'))) • zSyndromeProj C sZ') := by
          rw [Finset.sum_smul]
          congr 1
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [pauliZ_rowSpan_mul_zSyndromeProj, smul_smul, dotProduct_add, zmod2Sign_add]
    _ = if sZ = sZ' then zSyndromeProj C sZ else 0 := by
          rw [sum_zmod2Sign_dotProduct]
          by_cases h : sZ = sZ'
          · subst h
            have h0 : sZ + sZ = 0 := funext fun j ↦ zmod2_add_self₅ _
            simp [h0, smul_smul]
          · have hne : sZ + sZ' ≠ 0 := fun h0 ↦ h (funext fun j ↦ by
              have hj := congrFun h0 j
              simp only [Pi.add_apply, Pi.zero_apply] at hj
              have hadd := congrArg (sZ j + ·) hj
              rw [← add_assoc, zmod2_add_self₅, zero_add, add_zero] at hadd
              exact hadd.symm)
            simp [h, hne]

/-- Orthogonality and idempotence of the syndrome projectors `Π_s Π_{s'} = δ_{s,s'} Π_s`. -/
theorem syndromeProj_mul (C : CSSCode rowX rowZ Q)
    (s s' : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    syndromeProj C s * syndromeProj C s' = if s = s' then syndromeProj C s else 0 := by
  classical
  calc
    syndromeProj C s * syndromeProj C s'
      = xSyndromeProj C s.2 * (zSyndromeProj C s.1 * xSyndromeProj C s'.2) *
          zSyndromeProj C s'.1 := by simp only [syndromeProj, Matrix.mul_assoc]
    _ = (xSyndromeProj C s.2 * xSyndromeProj C s'.2) *
          (zSyndromeProj C s.1 * zSyndromeProj C s'.1) := by
        rw [(commute_xSyndromeProj_zSyndromeProj C s'.2 s.1).eq.symm]
        simp only [Matrix.mul_assoc]
    _ = (if s.2 = s'.2 then xSyndromeProj C s.2 else 0) *
          (if s.1 = s'.1 then zSyndromeProj C s.1 else 0) := by
        rw [xSyndromeProj_mul, zSyndromeProj_mul]
    _ = if s = s' then syndromeProj C s else 0 := by
        rcases s with ⟨s1, s2⟩; rcases s' with ⟨s1', s2'⟩
        by_cases h1 : s1 = s1' <;> by_cases h2 : s2 = s2' <;> simp [h1, h2, syndromeProj]

/-- Each syndrome projector `syndromeProj C s` is positive semidefinite. -/
theorem syndromeProj_posSemidef (C : CSSCode rowX rowZ Q)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) : (syndromeProj C s).PosSemidef := by
  have hsq : (syndromeProj C s)ᴴ * syndromeProj C s = syndromeProj C s := by
    rw [syndromeProj_isHermitian, syndromeProj_mul]; simp
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Completeness of the syndrome projectors: `∑ s, syndromeProj C s = 1`. -/
theorem sum_syndromeProj (C : CSSCode rowX rowZ Q) :
    (∑ s : (rowZ → ZMod 2) × (rowX → ZMod 2), syndromeProj C s) = 1 := by
  classical
  have hX : (∑ sX : rowX → ZMod 2, xSyndromeProj C sX) = 1 := by
    have h2ne : ((2 : ℂ) ^ Fintype.card rowX) ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [xSyndromeProj, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ u : rowX → ZMod 2,
        (∑ sX : rowX → ZMod 2, zmod2Sign (u ⬝ᵥ sX) • (PauliOp.pauliX (u ᵥ* C.hX)).toMatrix) =
        if u = 0 then ((2 : ℂ) ^ Fintype.card rowX) • (1 : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)
        else 0 := by
      intro u
      rw [← Finset.sum_smul]
      have hcomm : (∑ sX : rowX → ZMod 2, zmod2Sign (u ⬝ᵥ sX)) =
          ∑ sX : rowX → ZMod 2, zmod2Sign (sX ⬝ᵥ u) :=
        Finset.sum_congr rfl fun sX _ ↦ by rw [dotProduct_comm]
      rw [hcomm, sum_zmod2Sign_dotProduct]
      by_cases hu : u = 0
      · subst hu; simp [PauliOp.pauliX_zero, PauliOp.toMatrix_one]
      · simp [hu]
    simp_rw [hinner]
    simp [smul_smul]
  have hZ : (∑ sZ : rowZ → ZMod 2, zSyndromeProj C sZ) = 1 := by
    simp only [zSyndromeProj, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ v : rowZ → ZMod 2,
        (∑ sZ : rowZ → ZMod 2, zmod2Sign (v ⬝ᵥ sZ) • (PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix) =
        if v = 0 then ((2 : ℂ) ^ Fintype.card rowZ) • (1 : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)
        else 0 := by
      intro v
      rw [← Finset.sum_smul]
      have hcomm : (∑ sZ : rowZ → ZMod 2, zmod2Sign (v ⬝ᵥ sZ)) =
          ∑ sZ : rowZ → ZMod 2, zmod2Sign (sZ ⬝ᵥ v) :=
        Finset.sum_congr rfl fun sZ _ ↦ by rw [dotProduct_comm]
      rw [hcomm, sum_zmod2Sign_dotProduct]
      by_cases hv : v = 0
      · subst hv; simp [PauliOp.pauliZ_zero, PauliOp.toMatrix_one]
      · simp [hv]
    simp_rw [hinner]
    simp [smul_smul]
  rw [Fintype.sum_prod_type]
  simp only [syndromeProj, ← Finset.sum_mul, hX, hZ, Matrix.one_mul]

/-- Pauli conjugation shifts syndrome projectors by `pauliSyndrome C P`:
`P Π_s Pᴴ = Π_{s + pauliSyndrome C P}`. -/
theorem pauli_conj_syndromeProj (C : CSSCode rowX rowZ Q) (P : PauliOp Q)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    P.toMatrix * syndromeProj C s * P.toMatrixᴴ =
      syndromeProj C (s + pauliSyndrome C P) := by
  have hX : P.toMatrix * xSyndromeProj C s.2 * P.toMatrixᴴ =
      xSyndromeProj C (s.2 + C.hX *ᵥ P.zVec) := by
    simp only [xSyndromeProj, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.toMatrix, pauli_conj_pauliX, smul_smul]
    have hd : (u ᵥ* C.hX) ⬝ᵥ P.zVec = u ⬝ᵥ (C.hX *ᵥ P.zVec) :=
      (Matrix.dotProduct_mulVec u C.hX P.zVec).symm
    rw [hd, ← zmod2Sign_add, ← dotProduct_add]
  have hZ : P.toMatrix * zSyndromeProj C s.1 * P.toMatrixᴴ =
      zSyndromeProj C (s.1 + C.hZ *ᵥ P.xVec) := by
    simp only [zSyndromeProj, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.toMatrix, pauli_conj_pauliZ, smul_smul]
    have hd : (v ᵥ* C.hZ) ⬝ᵥ P.xVec = v ⬝ᵥ (C.hZ *ᵥ P.xVec) :=
      (Matrix.dotProduct_mulVec v C.hZ P.xVec).symm
    rw [hd, ← zmod2Sign_add, ← dotProduct_add]
  calc
    P.toMatrix * syndromeProj C s * P.toMatrixᴴ
      = P.toMatrix * xSyndromeProj C s.2 * (P.toMatrixᴴ * P.toMatrix) *
          zSyndromeProj C s.1 * P.toMatrixᴴ := by
          rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.mul_one, syndromeProj]
          simp only [Matrix.mul_assoc]
    _ = (P.toMatrix * xSyndromeProj C s.2 * P.toMatrixᴴ) *
          (P.toMatrix * zSyndromeProj C s.1 * P.toMatrixᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = syndromeProj C (s + pauliSyndrome C P) := by
          rw [hX, hZ]; rfl

/-- Left-right intertwining form of Pauli conjugation on syndrome projectors. -/
theorem pauli_mul_syndromeProj (C : CSSCode rowX rowZ Q) (P : PauliOp Q)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    P.toMatrix * syndromeProj C s =
      syndromeProj C (s + pauliSyndrome C P) * P.toMatrix := by
  calc
    P.toMatrix * syndromeProj C s
      = (P.toMatrix * syndromeProj C s * P.toMatrixᴴ) * P.toMatrix := by
          rw [Matrix.mul_assoc, PauliOp.toMatrix_conjTranspose_mul_self, Matrix.mul_one]
    _ = syndromeProj C (s + pauliSyndrome C P) * P.toMatrix := by
          rw [pauli_conj_syndromeProj]

/-- Every CSS stabilizer `g ∈ C.toStabilizerCode.stabilizer` fixes the ground-space projector
`syndromeProj C (0, 0)`. -/
theorem stabilizer_mul_syndromeProj_zero (C : CSSCode rowX rowZ Q) {g : PauliOp Q}
    (hg : g ∈ C.toStabilizerCode.stabilizer) :
    g.toMatrix * syndromeProj C (0, 0) = syndromeProj C (0, 0) := by
  rw [CSSCode.mem_stabilizer_toStabilizerCode_iff] at hg
  obtain ⟨hph, hxMem, hzMem⟩ := hg
  obtain ⟨u, hu⟩ := Matrix.mem_generatedBy_iff.mp hxMem
  obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp hzMem
  have hg_eq : g = PauliOp.pauliX (u ᵥ* C.hX) * PauliOp.pauliZ (v ᵥ* C.hZ) := by
    rw [PauliOp.pauliX_mul_pauliZ]
    ext
    · exact hph
    · exact congrFun hu.symm _
    · exact congrFun hv.symm _
  have hZ0 : (PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix * zSyndromeProj C 0 = zSyndromeProj C 0 := by
    rw [pauliZ_rowSpan_mul_zSyndromeProj, dotProduct_zero, zmod2Sign_zero, one_smul]
  have hX0 : (PauliOp.pauliX (u ᵥ* C.hX)).toMatrix * xSyndromeProj C 0 = xSyndromeProj C 0 := by
    rw [pauliX_rowSpan_mul_xSyndromeProj, dotProduct_zero, zmod2Sign_zero, one_smul]
  calc
    g.toMatrix * syndromeProj C (0, 0)
      = (PauliOp.pauliX (u ᵥ* C.hX)).toMatrix *
          ((PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix * (zSyndromeProj C 0 * xSyndromeProj C 0)) := by
          rw [hg_eq, PauliOp.toMatrix_mul, syndromeProj,
            (commute_xSyndromeProj_zSyndromeProj C 0 0).eq, Matrix.mul_assoc]
    _ = (PauliOp.pauliX (u ᵥ* C.hX)).toMatrix * (zSyndromeProj C 0 * xSyndromeProj C 0) := by
          rw [← Matrix.mul_assoc (PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix, hZ0]
    _ = ((PauliOp.pauliX (u ᵥ* C.hX)).toMatrix * xSyndromeProj C 0) * zSyndromeProj C 0 := by
          rw [← (commute_xSyndromeProj_zSyndromeProj C 0 0).eq, ← Matrix.mul_assoc]
    _ = syndromeProj C (0, 0) := by rw [hX0]; rfl

/-- Eigenvalue equation `H_C Π_s = (syndromeEnergy s) • Π_s`. -/
theorem cssHamiltonian_mul_syndromeProj (C : CSSCode rowX rowZ Q)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    cssHamiltonian C * syndromeProj C s = (syndromeEnergy s : ℂ) • syndromeProj C s := by
  classical
  have hX : (∑ i : rowX, ((1 / 2 : ℂ) • (1 - xCheckOp C i))) * syndromeProj C s =
      (hammingNorm s.2 : ℂ) • syndromeProj C s := by
    rw [Finset.sum_mul, hammingNorm, Finset.card_filter, Nat.cast_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, xCheckOp_mul_syndromeProj]
    rcases zmod2_eq_zero_or_one₅ (s.2 i) with h0 | h1
    · simp [h0]
    · simp only [h1, zmod2Sign_one, neg_smul, one_smul, sub_neg_eq_add, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, Nat.cast_one]
      rw [← two_smul ℂ (syndromeProj C s), smul_smul]; norm_num
  have hZ : (∑ j : rowZ, ((1 / 2 : ℂ) • (1 - zCheckOp C j))) * syndromeProj C s =
      (hammingNorm s.1 : ℂ) • syndromeProj C s := by
    rw [Finset.sum_mul, hammingNorm, Finset.card_filter, Nat.cast_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, zCheckOp_mul_syndromeProj]
    rcases zmod2_eq_zero_or_one₅ (s.1 j) with h0 | h1
    · simp [h0]
    · simp only [h1, zmod2Sign_one, neg_smul, one_smul, sub_neg_eq_add, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, Nat.cast_one]
      rw [← two_smul ℂ (syndromeProj C s), smul_smul]; norm_num
  rw [cssHamiltonian, Matrix.add_mul, hX, hZ, ← add_smul, syndromeEnergy, Nat.cast_add, add_comm]

/-- Spectral decomposition of the CSS stabilizer Hamiltonian `H_C = ∑ s, E(s) • Π_s`. -/
theorem cssHamiltonian_eq_sum_syndromeProj (C : CSSCode rowX rowZ Q) :
    cssHamiltonian C =
      ∑ s : (rowZ → ZMod 2) × (rowX → ZMod 2), (syndromeEnergy s : ℂ) • syndromeProj C s := by
  calc
    cssHamiltonian C = cssHamiltonian C * 1 := (Matrix.mul_one _).symm
    _ = cssHamiltonian C * ∑ s, syndromeProj C s := by rw [sum_syndromeProj]
    _ = ∑ s, cssHamiltonian C * syndromeProj C s := Finset.mul_sum _ _ _
    _ = ∑ s, (syndromeEnergy s : ℂ) • syndromeProj C s :=
        Finset.sum_congr rfl fun s _ ↦ cssHamiltonian_mul_syndromeProj C s

omit [DecidableEq rowX] [DecidableEq rowZ] in
theorem cssHamiltonian_isHermitian (C : CSSCode rowX rowZ Q) :
    (cssHamiltonian C).IsHermitian := by
  classical
  rw [cssHamiltonian_eq_sum_syndromeProj]
  change (∑ s, (syndromeEnergy s : ℂ) • syndromeProj C s)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.conjTranspose_smul, syndromeProj_isHermitian, Complex.star_def, Complex.conj_natCast]

/-- Exact spectral expansion of the unnormalized Gibbs operator `exp (-β H_C)`. -/
theorem exp_neg_beta_cssHamiltonian (C : CSSCode rowX rowZ Q) (β : ℝ) :
    NormedSpace.exp (-(β • cssHamiltonian C)) =
      ∑ s : (rowZ → ZMod 2) × (rowX → ZMod 2),
        (Real.exp (-β * (syndromeEnergy s : ℝ)) : ℂ) • syndromeProj C s := by
  have hpow : ∀ n : ℕ, (-(β • cssHamiltonian C)) ^ n =
      ∑ s : (rowZ → ZMod 2) × (rowX → ZMod 2),
        ((-β * (syndromeEnergy s : ℝ) : ℂ) ^ n) • syndromeProj C s := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, one_smul]
      exact (sum_syndromeProj C).symm
    | succ k ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hH : syndromeProj C s * (-(β • cssHamiltonian C)) =
          ((-β * (syndromeEnergy s : ℝ) : ℂ)) • syndromeProj C s := by
        have hL : (-(β • cssHamiltonian C)) * syndromeProj C s =
            ((-β * (syndromeEnergy s : ℝ) : ℂ)) • syndromeProj C s := by
          rw [Matrix.neg_mul, Matrix.smul_mul, cssHamiltonian_mul_syndromeProj,
            ← neg_smul, ← algebraMap_smul ℂ (-β), smul_smul]
          congr 1; simp only [Complex.coe_algebraMap]; push_cast; ring
        have hcomm : Commute (-(β • cssHamiltonian C)) (syndromeProj C s) := by
          have := congrArg Matrix.conjTranspose hL
          rw [Matrix.conjTranspose_mul, syndromeProj_isHermitian, Matrix.conjTranspose_neg,
            Matrix.conjTranspose_smul, cssHamiltonian_isHermitian, star_trivial,
            Matrix.conjTranspose_smul, syndromeProj_isHermitian] at this
          rw [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal] at this
          exact hL.trans this.symm
        rw [← hcomm.eq, hL]
      rw [Matrix.smul_mul, hH, smul_smul, pow_succ]
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) (-(β • cssHamiltonian C))]
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (-(β • cssHamiltonian C)) ^ n)
      (∑ s : (rowZ → ZMod 2) × (rowX → ZMod 2),
        (Real.exp (-β * (syndromeEnergy s : ℝ)) : ℂ) • syndromeProj C s) := by
    have hterm : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹) • (-(β • cssHamiltonian C)) ^ n =
        ∑ s : (rowZ → ZMod 2) × (rowX → ZMod 2),
          (((n.factorial : ℂ)⁻¹ * ((-β * (syndromeEnergy s : ℝ) : ℂ) ^ n)) • syndromeProj C s) := by
      intro n
      rw [hpow n, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]
    simp_rw [hterm]
    refine hasSum_sum fun s _ ↦ ?_
    have hexpC : HasSum (fun n : ℕ ↦ ((-β * (syndromeEnergy s : ℝ) : ℂ) ^ n) / (n.factorial : ℂ))
        (Complex.exp ((-β * (syndromeEnergy s : ℝ) : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have hEq : Complex.exp ((-β * (syndromeEnergy s : ℝ) : ℂ)) =
        (Real.exp (-β * (syndromeEnergy s : ℝ)) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [hEq] at hexpC
    have hsmul := hexpC.smul_const (syndromeProj C s)
    refine hsmul.congr_fun fun n ↦ ?_
    rw [div_eq_inv_mul]
  exact hsum.tsum_eq

/-! ### 3. Exact `2^k` Degeneracy and Appendix A Thermal Tail Bounds -/

private lemma card_ker_vecMul {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r]
    (M : Matrix r c (ZMod 2)) :
    (Finset.univ.filter fun u : r → ZMod 2 ↦ u ᵥ* M = 0).card =
      2 ^ (Fintype.card r - M.rank) := by
  classical
  let L : (r → ZMod 2) →ₗ[ZMod 2] (c → ZMod 2) := Mᵀ.mulVecLin
  have hker_eq : (Finset.univ.filter fun u : r → ZMod 2 ↦ u ᵥ* M = 0).card =
      Nat.card (LinearMap.ker L) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, L,
      Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  rw [hker_eq]
  have hcard_ker : Nat.card (LinearMap.ker L) = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
    simpa [Nat.card_zmod] using h
  rw [hcard_ker]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hrk : Module.finrank (ZMod 2) (LinearMap.range L) = M.rank := by
    simpa [L, Matrix.rank] using Matrix.rank_transpose M
  congr 1; omega

/-- Exact `2^k` degeneracy of the code-space projector `syndromeProj C (0, 0)`
(`arXiv:2510.09218`, L412). -/
theorem trace_syndromeProj_zero (C : CSSCode rowX rowZ Q) :
    (syndromeProj C (0, 0)).trace = ((2 : ℂ) ^ C.toStabilizerCode.numLogicalQubits) := by
  classical
  have htr : (syndromeProj C (0, 0)).trace =
      ((2 : ℂ) ^ Fintype.card rowX)⁻¹ * ((2 : ℂ) ^ Fintype.card rowZ)⁻¹ *
      (∑ u : rowX → ZMod 2, ∑ v : rowZ → ZMod 2,
        ((PauliOp.pauliX (u ᵥ* C.hX) * PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix).trace) := by
    have hmul : syndromeProj C (0, 0) =
        (((2 : ℂ) ^ Fintype.card rowX)⁻¹ * ((2 : ℂ) ^ Fintype.card rowZ)⁻¹) •
        (∑ u : rowX → ZMod 2, ∑ v : rowZ → ZMod 2,
          (PauliOp.pauliX (u ᵥ* C.hX) * PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix) := by
      simp only [syndromeProj, xSyndromeProj, zSyndromeProj, dotProduct_zero, zmod2Sign_zero,
        one_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (((2 : ℂ) ^ Fintype.card rowZ)⁻¹)]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ (PauliOp.toMatrix_mul _ _).symm
    rw [hmul, Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace_sum]
  have hterm : ∀ u : rowX → ZMod 2, ∀ v : rowZ → ZMod 2,
      ((PauliOp.pauliX (u ᵥ* C.hX) * PauliOp.pauliZ (v ᵥ* C.hZ)).toMatrix).trace =
      if u ᵥ* C.hX = 0 ∧ v ᵥ* C.hZ = 0 then (2 : ℂ) ^ Fintype.card Q else 0 := by
    intro u v
    rw [PauliOp.pauliX_mul_pauliZ, PauliOp.trace_toMatrix]
    simp
  simp_rw [hterm] at htr
  have hdouble :
      (∑ u : rowX → ZMod 2, ∑ v : rowZ → ZMod 2,
        if u ᵥ* C.hX = 0 ∧ v ᵥ* C.hZ = 0 then (2 : ℂ) ^ Fintype.card Q else 0) =
      ((2 : ℂ) ^ (Fintype.card rowX - C.hX.rank)) * ((2 : ℂ) ^ (Fintype.card rowZ - C.hZ.rank)) *
        ((2 : ℂ) ^ Fintype.card Q) := by
    have hsplit : ∀ u : rowX → ZMod 2,
        (∑ v : rowZ → ZMod 2,
          if u ᵥ* C.hX = 0 ∧ v ᵥ* C.hZ = 0 then (2 : ℂ) ^ Fintype.card Q else 0) =
        (if u ᵥ* C.hX = 0 then (1 : ℂ) else 0) *
          (((Finset.univ.filter fun v : rowZ → ZMod 2 ↦ v ᵥ* C.hZ = 0).card : ℂ) *
            ((2 : ℂ) ^ Fintype.card Q)) := by
      intro u
      by_cases hu : u ᵥ* C.hX = 0
      · simp [hu, Finset.sum_ite]
      · simp [hu]
    simp_rw [hsplit, ← Finset.sum_mul]
    have hu_sum : (∑ u : rowX → ZMod 2, if u ᵥ* C.hX = 0 then (1 : ℂ) else 0) =
        ((Finset.univ.filter fun u : rowX → ZMod 2 ↦ u ᵥ* C.hX = 0).card : ℂ) := by
      simp
    rw [hu_sum, card_ker_vecMul C.hX, card_ker_vecMul C.hZ]
    push_cast; ring
  rw [htr, hdouble, C.numLogicalQubits_toStabilizerCode]
  have hXle : C.hX.rank ≤ Fintype.card rowX := Matrix.rank_le_card_height C.hX
  have hZle : C.hZ.rank ≤ Fintype.card rowZ := Matrix.rank_le_card_height C.hZ
  have hsum_le : C.hX.rank + C.hZ.rank ≤ Fintype.card Q := by
    have h := C.toStabilizerCode.finrank_symplecticSubspace_le_card
    rwa [C.finrank_symplecticSubspace_toStabilizerCode] at h
  have h2neX : ((2 : ℂ) ^ Fintype.card rowX) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2neZ : ((2 : ℂ) ^ Fintype.card rowZ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hexp : Fintype.card rowX - C.hX.rank + (Fintype.card rowZ - C.hZ.rank) + Fintype.card Q =
      Fintype.card rowX + Fintype.card rowZ + (Fintype.card Q - C.hX.rank - C.hZ.rank) := by omega
  have hmul : ((2 : ℂ) ^ (Fintype.card rowX - C.hX.rank)) *
      ((2 : ℂ) ^ (Fintype.card rowZ - C.hZ.rank)) * ((2 : ℂ) ^ Fintype.card Q) =
      ((2 : ℂ) ^ Fintype.card rowX) * ((2 : ℂ) ^ Fintype.card rowZ) *
        ((2 : ℂ) ^ (Fintype.card Q - C.hX.rank - C.hZ.rank)) := by
    rw [← pow_add, ← pow_add, hexp, pow_add, pow_add]
  rw [hmul]
  field_simp [h2neX, h2neZ]

/-- Every valid syndrome subspace `s = pauliSyndrome C P` has exact degeneracy `2^k`
(`arXiv:2510.09218`, L412). -/
theorem trace_syndromeProj_of_valid (C : CSSCode rowX rowZ Q)
    {s : (rowZ → ZMod 2) × (rowX → ZMod 2)} (hval : ∃ P : PauliOp Q, pauliSyndrome C P = s) :
    (syndromeProj C s).trace = ((2 : ℂ) ^ C.toStabilizerCode.numLogicalQubits) := by
  obtain ⟨P, rfl⟩ := hval
  have hconj : syndromeProj C (pauliSyndrome C P) =
      P.toMatrix * syndromeProj C (0, 0) * P.toMatrixᴴ := by
    have h := (pauli_conj_syndromeProj C P (0, 0)).symm
    have h0 : ((0 : rowZ → ZMod 2), (0 : rowX → ZMod 2)) + pauliSyndrome C P =
        pauliSyndrome C P := Prod.ext (zero_add _) (zero_add _)
    rwa [h0] at h
  rw [hconj, Matrix.trace_mul_cycle, PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul,
    trace_syndromeProj_zero]

private lemma exists_ortho_of_notMem_range {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c (ZMod 2)) {s : r → ZMod 2} (hnot : ¬ ∃ x : c → ZMod 2, M *ᵥ x = s) :
    ∃ u : r → ZMod 2, u ᵥ* M = 0 ∧ u ⬝ᵥ s = 1 := by
  classical
  let R : Submodule (ZMod 2) (r → ZMod 2) := LinearMap.range M.mulVecLin
  have hs : s ∉ R := fun h ↦ hnot (by simpa [R, LinearMap.mem_range] using h)
  obtain ⟨f, hfs, hfR⟩ := Submodule.exists_le_ker_of_notMem hs
  let u : r → ZMod 2 := fun i ↦ f (Pi.single i 1)
  have hf_eq : ∀ v : r → ZMod 2, f v = u ⬝ᵥ v := fun v ↦ by
    have hv : v = ∑ i : r, v i • Pi.single i (1 : ZMod 2) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, u]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨u, ?_, ?_⟩
  · funext j
    have hmem : M.col j ∈ R := ⟨Pi.single j 1, by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    have h0 : f (M.col j) = 0 := hfR hmem
    rw [hf_eq] at h0
    simpa [Matrix.vecMul, dotProduct, Matrix.col_apply] using h0
  · rw [← hf_eq s]
    rcases zmod2_eq_zero_or_one₅ (f s) with h0 | h1
    · exact (hfs h0).elim
    · exact h1

/-- On any invalid syndrome `s` (violating a meta-check), the projector `syndromeProj C s`
vanishes identically (`arXiv:2510.09218`, L412). -/
theorem syndromeProj_eq_zero_of_invalid (C : CSSCode rowX rowZ Q)
    {s : (rowZ → ZMod 2) × (rowX → ZMod 2)} (hinv : ¬ ∃ P : PauliOp Q, pauliSyndrome C P = s) :
    syndromeProj C s = 0 := by
  have hor : (¬ ∃ x : Q → ZMod 2, C.hZ *ᵥ x = s.1) ∨ (¬ ∃ z : Q → ZMod 2, C.hX *ᵥ z = s.2) := by
    by_contra h
    push Not at h
    rcases h with ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
    exact hinv ⟨PauliOp.mk 0 x z, Prod.ext hx hz⟩
  rcases hor with hZ | hX
  · obtain ⟨v, hvM, hvs⟩ := exists_ortho_of_notMem_range C.hZ hZ
    have hmul := pauliZ_rowSpan_mul_zSyndromeProj C v s.1
    rw [hvM, PauliOp.pauliZ_zero, PauliOp.toMatrix_one, Matrix.one_mul, hvs, zmod2Sign_one,
      neg_one_smul] at hmul
    have h2 : (2 : ℂ) • zSyndromeProj C s.1 = 0 := by
      have : zSyndromeProj C s.1 + zSyndromeProj C s.1 = 0 := by
        calc
          zSyndromeProj C s.1 + zSyndromeProj C s.1
            = zSyndromeProj C s.1 + (-zSyndromeProj C s.1) := by nth_rw 2 [hmul]
          _ = 0 := add_neg_cancel _
      rw [two_smul]; exact this
    have hz0 : zSyndromeProj C s.1 = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [syndromeProj, hz0]
  · obtain ⟨u, huM, hus⟩ := exists_ortho_of_notMem_range C.hX hX
    have hmul := pauliX_rowSpan_mul_xSyndromeProj C u s.2
    rw [huM, PauliOp.pauliX_zero, PauliOp.toMatrix_one, Matrix.one_mul, hus, zmod2Sign_one,
      neg_one_smul] at hmul
    have h2 : (2 : ℂ) • xSyndromeProj C s.2 = 0 := by
      have : xSyndromeProj C s.2 + xSyndromeProj C s.2 = 0 := by
        calc
          xSyndromeProj C s.2 + xSyndromeProj C s.2
            = xSyndromeProj C s.2 + (-xSyndromeProj C s.2) := by nth_rw 2 [hmul]
          _ = 0 := add_neg_cancel _
      rw [two_smul]; exact this
    have hx0 : xSyndromeProj C s.2 = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [syndromeProj, hx0]

/-- Every syndrome projector has real trace at most `2^k`. -/
theorem trace_re_syndromeProj_le (C : CSSCode rowX rowZ Q)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    (syndromeProj C s).trace.re ≤ (2 : ℝ) ^ C.toStabilizerCode.numLogicalQubits := by
  by_cases hval : ∃ P : PauliOp Q, pauliSyndrome C P = s
  · rw [trace_syndromeProj_of_valid C hval]
    norm_cast
  · rw [syndromeProj_eq_zero_of_invalid C hval, Matrix.trace_zero, Complex.zero_re]
    positivity

/-- High-energy projector `Q_m = ∑_{E(s) ≥ m} Π_s` (`arXiv:2510.09218`, Eq. (455)). -/
@[expose] noncomputable def highEnergyProj (C : CSSCode rowX rowZ Q) (m : ℕ) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  ∑ s ∈ Finset.univ.filter fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦ m ≤ syndromeEnergy s,
    syndromeProj C s

/-- Expansion of `highEnergyProj C m` as a sum over syndrome projectors with `m ≤ E(s)`. -/
theorem highEnergyProj_eq_sum (C : CSSCode rowX rowZ Q) (m : ℕ) :
    highEnergyProj C m =
      ∑ s ∈ Finset.univ.filter fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦ m ≤ syndromeEnergy s,
        syndromeProj C s := rfl

theorem highEnergyProj_isHermitian (C : CSSCode rowX rowZ Q) (m : ℕ) :
    (highEnergyProj C m).IsHermitian := by
  change (highEnergyProj C m)ᴴ = highEnergyProj C m
  simp only [highEnergyProj, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ ↦ syndromeProj_isHermitian C s

theorem highEnergyProj_mul_self (C : CSSCode rowX rowZ Q) (m : ℕ) :
    highEnergyProj C m * highEnergyProj C m = highEnergyProj C m := by
  classical
  simp only [highEnergyProj, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.sum_eq_single s]
  · rw [syndromeProj_mul]; simp
  · intro s' _ hne; rw [syndromeProj_mul]; simp [hne]
  · intro hnot; exact (hnot hs).elim

private lemma card_syndrome_energy_eq (n : ℕ) :
    (Finset.univ.filter fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦
      syndromeEnergy s = n).card =
    Nat.choose (Fintype.card rowZ + Fintype.card rowX) n := by
  classical
  let eSum : (rowZ ⊕ rowX → ZMod 2) ≃ (rowZ → ZMod 2) × (rowX → ZMod 2) :=
    Equiv.sumArrowEquivProdArrow rowZ rowX (ZMod 2)
  let eSet : (Finset (rowZ ⊕ rowX)) ≃ (rowZ ⊕ rowX → ZMod 2) :=
    { toFun := fun A x ↦ if x ∈ A then 1 else 0
      invFun := fun f ↦ Finset.univ.filter fun x ↦ f x ≠ 0
      left_inv := fun A ↦ by ext x; simp
      right_inv := fun f ↦ by
        funext x
        rcases zmod2_eq_zero_or_one₅ (f x) with h0 | h1
        · simp [h0]
        · simp [h1] }
  let e := eSet.trans eSum
  have hwt : ∀ A : Finset (rowZ ⊕ rowX), syndromeEnergy (e A) = A.card := by
    intro A
    have h1 : hammingNorm (e A).1 + hammingNorm (e A).2 =
        (Finset.univ.filter fun x : rowZ ⊕ rowX ↦ eSet A x ≠ 0).card := by
      simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type]
      rfl
    have h2 : (Finset.univ.filter fun x : rowZ ⊕ rowX ↦ eSet A x ≠ 0) = A := eSet.left_inv A
    rw [syndromeEnergy, h1, h2]
  have hcard : (Finset.univ.filter fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦
      syndromeEnergy s = n).card =
      (Finset.univ.filter fun A : Finset (rowZ ⊕ rowX) ↦ A.card = n).card := by
    refine Finset.card_bij (fun s _ ↦ e.symm s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [← hwt (e.symm s), Equiv.apply_symm_apply]; exact hs
    · intro s₁ _ s₂ _ h; exact e.symm.injective h
    · intro A hA
      refine ⟨e A, ?_, e.symm_apply_apply A⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      rw [hwt A]; exact hA
  rw [hcard]
  have hpow : (Finset.univ.filter fun A : Finset (rowZ ⊕ rowX) ↦ A.card = n) =
      Finset.powersetCard n (Finset.univ : Finset (rowZ ⊕ rowX)) := by
    ext A; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum]

/-- **Appendix A Binomial Thermal Tail Bound** (`arXiv:2510.09218`, Eq. (456)):
`Re Tr(Q_m e^{-β H_C}) ≤ 2^k ∑_{n=m}^N (N choose n) e^{-β n}`. -/
theorem thermal_tail_binomial_bound (C : CSSCode rowX rowZ Q) (β : ℝ) (m : ℕ) :
    (highEnergyProj C m * NormedSpace.exp (-(β • cssHamiltonian C))).trace.re ≤
      (2 : ℝ) ^ C.toStabilizerCode.numLogicalQubits *
        ∑ n ∈ Finset.Icc m (Fintype.card rowZ + Fintype.card rowX),
          (Nat.choose (Fintype.card rowZ + Fintype.card rowX) n : ℝ) *
            Real.exp (-β * (n : ℝ)) := by
  classical
  let N := Fintype.card rowZ + Fintype.card rowX
  have hprod : highEnergyProj C m * NormedSpace.exp (-(β • cssHamiltonian C)) =
      ∑ s ∈ Finset.univ.filter (fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦ m ≤ syndromeEnergy s),
        (Real.exp (-β * (syndromeEnergy s : ℝ)) : ℂ) • syndromeProj C s := by
    rw [highEnergyProj, exp_neg_beta_cssHamiltonian, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single s]
    · rw [Matrix.mul_smul, syndromeProj_mul]; simp
    · intro s' _ hne; rw [Matrix.mul_smul, syndromeProj_mul]; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ s)).elim
  rw [hprod, Matrix.trace_sum, Complex.re_sum]
  have hle_sum :
      (∑ s ∈ Finset.univ.filter (fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦ m ≤ syndromeEnergy s),
        ((Real.exp (-β * (syndromeEnergy s : ℝ)) : ℂ) • syndromeProj C s).trace.re) ≤
      (2 : ℝ) ^ C.toStabilizerCode.numLogicalQubits *
        ∑ s ∈ Finset.univ.filter (fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦ m ≤ syndromeEnergy s),
          Real.exp (-β * (syndromeEnergy s : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (trace_re_syndromeProj_le C s) (Real.exp_pos _).le
  refine le_trans hle_sum (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hfiber :
      (∑ s ∈ Finset.univ.filter (fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦ m ≤ syndromeEnergy s),
        Real.exp (-β * (syndromeEnergy s : ℝ))) =
      ∑ n ∈ Finset.Icc m N,
        ∑ s ∈ Finset.univ.filter (fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦
          syndromeEnergy s = n), Real.exp (-β * (n : ℝ)) := by
    have hleN : ∀ s : (rowZ → ZMod 2) × (rowX → ZMod 2), syndromeEnergy s ≤ N := fun s ↦
      Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
    rw [← Finset.sum_fiberwise_of_maps_to (g := syndromeEnergy)
      (t := Finset.Icc m N)
      (fun s hs ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hs).2, hleN s⟩)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hflt : (Finset.univ.filter (fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦
          m ≤ syndromeEnergy s)).filter (fun s ↦ syndromeEnergy s = n) =
        Finset.univ.filter (fun s ↦ syndromeEnergy s = n) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmn := (Finset.mem_Icc.mp hn).1
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmn, h⟩⟩
    rw [hflt]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2]
  rw [hfiber]
  refine le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_syndrome_energy_eq]

/-- **Appendix A Chernoff Thermal Tail Bound** (`arXiv:2510.09218`, Eqs. (457)–(467)):
for any `0 ≤ β` and `0 ≤ a ≤ 1`,
`Re Tr(Q_m e^{-β H_C}) ≤ 2^k e^{-a β m} (1 + e^{-(1-a) β})^N`. -/
theorem thermal_tail_chernoff_bound (C : CSSCode rowX rowZ Q) {β a : ℝ}
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (m : ℕ) :
    (highEnergyProj C m * NormedSpace.exp (-(β • cssHamiltonian C))).trace.re ≤
      (2 : ℝ) ^ C.toStabilizerCode.numLogicalQubits *
        Real.exp (-a * β * (m : ℝ)) *
        (1 + Real.exp (-(1 - a) * β)) ^ (Fintype.card rowZ + Fintype.card rowX) := by
  let N := Fintype.card rowZ + Fintype.card rowX
  refine le_trans (thermal_tail_binomial_bound C β m) ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hstep1 :
      (∑ n ∈ Finset.Icc m N, (Nat.choose N n : ℝ) * Real.exp (-β * (n : ℝ))) ≤
      Real.exp (-a * β * (m : ℝ)) *
        ∑ n ∈ Finset.Icc m N, (Nat.choose N n : ℝ) * Real.exp (-(1 - a) * β * (n : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
    have hexp_le : Real.exp (-β * (n : ℝ)) ≤
        Real.exp (-a * β * (m : ℝ)) * Real.exp (-(1 - a) * β * (n : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have haβ : 0 ≤ a * β := mul_nonneg ha0 hβ
      nlinarith
    have hch : (0 : ℝ) ≤ (Nat.choose N n : ℝ) := Nat.cast_nonneg _
    calc
      (Nat.choose N n : ℝ) * Real.exp (-β * (n : ℝ))
        ≤ (Nat.choose N n : ℝ) *
            (Real.exp (-a * β * (m : ℝ)) * Real.exp (-(1 - a) * β * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le hch
      _ = Real.exp (-a * β * (m : ℝ)) *
            ((Nat.choose N n : ℝ) * Real.exp (-(1 - a) * β * (n : ℝ))) := by ring
  refine le_trans hstep1 (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have hsub : Finset.Icc m N ⊆ Finset.range (N + 1) := by
    intro n hn
    rw [Finset.mem_range]
    have := (Finset.mem_Icc.mp hn).2; omega
  have hle_full :
      (∑ n ∈ Finset.Icc m N, (Nat.choose N n : ℝ) * Real.exp (-(1 - a) * β * (n : ℝ))) ≤
      ∑ n ∈ Finset.range (N + 1), (Nat.choose N n : ℝ) * Real.exp (-(1 - a) * β * (n : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  refine le_trans hle_full (le_of_eq ?_)
  have hbinom := add_pow (Real.exp (-(1 - a) * β)) (1 : ℝ) N
  rw [add_comm] at hbinom
  rw [hbinom]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [one_pow, mul_one, ← Real.exp_nat_mul]
  ring_nf

/-- Entropy-suppression bound: `(1 + e^{-(1-a) β})^N ≤ e` whenever `N ≤ e^{(1-a) β}`
(`arXiv:2510.09218`, L157 & L177). -/
theorem thermal_entropy_factor_le_exp {β a : ℝ} {N : ℕ}
    (hN : (N : ℝ) ≤ Real.exp ((1 - a) * β)) :
    (1 + Real.exp (-(1 - a) * β)) ^ N ≤ Real.exp 1 := by
  have h1 : 1 + Real.exp (-(1 - a) * β) ≤ Real.exp (Real.exp (-(1 - a) * β)) := by
    simpa [add_comm] using Real.add_one_le_exp (Real.exp (-(1 - a) * β))
  have hpos : 0 ≤ 1 + Real.exp (-(1 - a) * β) := by positivity
  calc
    (1 + Real.exp (-(1 - a) * β)) ^ N
      ≤ (Real.exp (Real.exp (-(1 - a) * β))) ^ N := pow_le_pow_left₀ hpos h1 N
    _ = Real.exp ((N : ℝ) * Real.exp (-(1 - a) * β)) := (Real.exp_nat_mul _ N).symm
    _ ≤ Real.exp 1 := by
        refine Real.exp_le_exp.mpr ?_
        have hinv : Real.exp (-(1 - a) * β) = (Real.exp ((1 - a) * β))⁻¹ := by
          rw [neg_mul, Real.exp_neg]
        rw [hinv]
        have hposE : 0 < Real.exp ((1 - a) * β) := Real.exp_pos _
        calc
          (N : ℝ) * (Real.exp ((1 - a) * β))⁻¹
            ≤ Real.exp ((1 - a) * β) * (Real.exp ((1 - a) * β))⁻¹ :=
              mul_le_mul_of_nonneg_right hN (inv_nonneg.mpr hposE.le)
          _ = 1 := mul_inv_cancel₀ hposE.ne'

end SyndromeProjectors

end Papers.arxiv_2510_09218
