module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barizien, Hugo Jacinto, Nicolas
   Sangouard, "Accessible Quantum Gates on Classical Stabilizer Codes", arXiv:2507.05408,
   https://arxiv.org/abs/2507.05408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Hermitian Pauli Basis, Operator Support, and Circuit Support-Spreading Bounds

This module develops the multi-qubit Hermitian Pauli basis, exact operator support via Pauli
coefficients and single-qubit Pauli commutation, and the support-spreading bounds of Barizien,
Jacinto, and Sangouard (*Accessible Quantum Gates on Classical Stabilizer Codes*,
`arXiv:2507.05408`, main text Definitions 1–2 and Eqs. (2)–(4)).

## Main definitions

* `Papers.arxiv_2507_05408.hermPauli`: phase-zero Hermitian Pauli string indexed by
  `ι → ZMod 2 × ZMod 2`.
* `Papers.arxiv_2507_05408.pauliCoeff`: normalized Hilbert–Schmidt coordinate of a matrix in the
  Hermitian Pauli basis.
* `Papers.arxiv_2507_05408.opSupport`: support `Finset ι` of an operator on `QubitHilbert ι`.
* `Papers.arxiv_2507_05408.RTransversalPartition` (Definition 1) and
  `Papers.arxiv_2507_05408.IsRTransversal` (Definition 2).
* `Papers.arxiv_2507_05408.IsTransversalCircuit` and
  `Papers.arxiv_2507_05408.IsConsecutiveCircuit`.

## Main results

* `Papers.arxiv_2507_05408.eq_sum_pauliCoeff`: exact Pauli basis expansion for arbitrary
  operators, with real coefficients for Hermitian operators (`pauliCoeff_im_eq_zero`).
* `Papers.arxiv_2507_05408.notMem_opSupport_iff_commute`: equivalence between non-membership in
  `opSupport` and commuting with single-qubit `X` and `Z`.
* `Papers.arxiv_2507_05408.card_opSupport_conj_rTransversal_le`: Eq. (2) support bound for one
  $r$-transversal layer.
* `Papers.arxiv_2507_05408.card_opSupport_conj_transversalCircuit_le`: Eq. (3) support bound
  $c^{h-1} r^h$ (and general weight-$w$ bound $w c^{h-1} r^h$) for $h$ $r$-transversal layers.
* `Papers.arxiv_2507_05408.card_opSupport_conj_consecutiveCircuit_le`: Eq. (4) support bound
  $h r$ (and general weight-$w$ bound $(w - 1) + h r$) for $h$ consecutive gates.
-/

public section

noncomputable section

open Complex Finset Matrix InformationTheory.Coding
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2507_05408

/-! ### 1. Single-qubit Paulis and Hermitian Pauli basis -/

section SinglePauli

variable {ι : Type*} [DecidableEq ι]

/-- Single-qubit Pauli `X` operator acting on physical qubit `q`. -/
def singlePauliX (q : ι) : PauliOp ι :=
  PauliOp.pauliX (Pi.single q 1)

/-- Single-qubit Pauli `Z` operator acting on physical qubit `q`. -/
def singlePauliZ (q : ι) : PauliOp ι :=
  PauliOp.pauliZ (Pi.single q 1)

@[simp] theorem singlePauliX_xVec (q : ι) : (singlePauliX q).xVec = Pi.single q 1 :=
  PauliOp.xVec_pauliX _

@[simp] theorem singlePauliX_zVec (q : ι) : (singlePauliX q).zVec = 0 :=
  PauliOp.zVec_pauliX _

@[simp] theorem singlePauliX_phase (q : ι) : (singlePauliX q).phase = 0 :=
  PauliOp.phase_pauliX _

@[simp] theorem singlePauliZ_xVec (q : ι) : (singlePauliZ q).xVec = 0 :=
  PauliOp.xVec_pauliZ _

@[simp] theorem singlePauliZ_zVec (q : ι) : (singlePauliZ q).zVec = Pi.single q 1 :=
  PauliOp.zVec_pauliZ _

@[simp] theorem singlePauliZ_phase (q : ι) : (singlePauliZ q).phase = 0 :=
  PauliOp.phase_pauliZ _

end SinglePauli

section HermPauliFintype

variable {ι : Type*} [Fintype ι]

/-- Phase-zero Hermitian Pauli operator `⨂_q σ_{f q}` where `f q = (0,0), (1,0), (0,1), (1,1)`
corresponds to local `I, X, Z, Y = i X Z`. -/
def hermPauli (f : ι → ZMod 2 × ZMod 2) : PauliOp ι :=
  PauliOp.ofLocalFactors 0 f

@[simp] theorem hermPauli_mul_self (f : ι → ZMod 2 × ZMod 2) :
    hermPauli f * hermPauli f = 1 :=
  PauliOp.ofLocalFactors_zero_mul_self f

@[simp] theorem symplecticVec_hermPauli (f : ι → ZMod 2 × ZMod 2) :
    (hermPauli f).symplecticVec = f :=
  PauliOp.symplecticVec_ofLocalFactors 0 f

@[simp] theorem xVec_hermPauli (f : ι → ZMod 2 × ZMod 2) (q : ι) :
    (hermPauli f).xVec q = (f q).1 := by
  have h := congrFun (symplecticVec_hermPauli f) q
  rw [PauliOp.symplecticVec_apply] at h
  exact congrArg Prod.fst h

@[simp] theorem zVec_hermPauli (f : ι → ZMod 2 × ZMod 2) (q : ι) :
    (hermPauli f).zVec q = (f q).2 := by
  have h := congrFun (symplecticVec_hermPauli f) q
  rw [PauliOp.symplecticVec_apply] at h
  exact congrArg Prod.snd h

theorem phase_hermPauli (f : ι → ZMod 2 × ZMod 2) :
    (hermPauli f).phase = ∑ q : ι, (((f q).1 * (f q).2).val : ZMod 4) := by
  rw [hermPauli, PauliOp.ofLocalFactors_def, zero_add]

@[simp] theorem hermPauli_zero : hermPauli (0 : ι → ZMod 2 × ZMod 2) = 1 := by
  ext q
  · rw [phase_hermPauli, PauliOp.phase_one]; simp
  · rw [xVec_hermPauli, PauliOp.xVec_one]; rfl
  · rw [zVec_hermPauli, PauliOp.zVec_one]; rfl

/-- Matrix representation of the Hermitian Pauli string `hermPauli f`. -/
def hermPauliMat (f : ι → ZMod 2 × ZMod 2) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  (hermPauli f).toMatrix

theorem hermPauliMat_eq (f : ι → ZMod 2 × ZMod 2) :
    hermPauliMat f = (hermPauli f).toMatrix := by rfl

/-- Every `hermPauliMat f` is Hermitian. -/
theorem hermPauliMat_isHermitian (f : ι → ZMod 2 × ZMod 2) :
    (hermPauliMat f).IsHermitian := by
  classical
  change (hermPauliMat f)ᴴ = hermPauliMat f
  have hsq : hermPauliMat f * hermPauliMat f = 1 := by
    rw [hermPauliMat, ← PauliOp.toMatrix_mul, hermPauli_mul_self, PauliOp.toMatrix_one]
  calc (hermPauliMat f)ᴴ
      = (hermPauliMat f)ᴴ * (hermPauliMat f * hermPauliMat f) := by
          rw [hsq, Matrix.mul_one]
    _ = ((hermPauliMat f)ᴴ * hermPauliMat f) * hermPauliMat f := by rw [Matrix.mul_assoc]
    _ = hermPauliMat f := by
          rw [hermPauliMat, PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]

@[simp] theorem hermPauliMat_conjTranspose (f : ι → ZMod 2 × ZMod 2) :
    (hermPauliMat f)ᴴ = hermPauliMat f :=
  hermPauliMat_isHermitian f

private lemma scalarPauli_toMatrix (α : ZMod 4) :
    (PauliOp.mk α (0 : ι → ZMod 2) 0).toMatrix =
      (Complex.I ^ α.val) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [PauliOp.toMatrix_apply]
  · simp [PauliOp.toMatrix_apply, huv]

end HermPauliFintype

section PauliExpansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem hermPauliMat_mul_self (f : ι → ZMod 2 × ZMod 2) :
    hermPauliMat f * hermPauliMat f = 1 := by
  rw [hermPauliMat, ← PauliOp.toMatrix_mul, hermPauli_mul_self, PauliOp.toMatrix_one]

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

/-- Trace orthogonality of the Hermitian Pauli basis. -/
theorem trace_hermPauliMat_mul (f g : ι → ZMod 2 × ZMod 2) :
    (hermPauliMat f * hermPauliMat g).trace =
      if f = g then (2 ^ Fintype.card ι : ℂ) else 0 := by
  by_cases hfg : f = g
  · subst hfg
    simp only [↓reduceIte, hermPauliMat_mul_self]
    simp [Matrix.trace]
  · simp only [hfg, ↓reduceIte]
    rw [hermPauliMat, hermPauliMat, ← PauliOp.toMatrix_mul, PauliOp.trace_toMatrix]
    have hne : ¬ ((hermPauli f * hermPauli g).xVec = 0 ∧ (hermPauli f * hermPauli g).zVec = 0) := by
      rintro ⟨hx, hz⟩
      apply hfg
      funext q
      have hxq := congrFun hx q
      have hzq := congrFun hz q
      simp only [PauliOp.xVec_mul, PauliOp.zVec_mul, Pi.add_apply, Pi.zero_apply,
        xVec_hermPauli, zVec_hermPauli, zmod2_add_eq_zero_iff] at hxq hzq
      exact Prod.ext hxq hzq
    simp only [hne, ↓reduceIte]

/-- Normalized Hilbert–Schmidt coefficient `2^(-|ι|) Tr(σ_f A)` of a matrix `A` along
`hermPauliMat f`. -/
def pauliCoeff (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (f : ι → ZMod 2 × ZMod 2) : ℂ :=
  ((2 ^ Fintype.card ι : ℂ)⁻¹) * (hermPauliMat f * A).trace

theorem pauliCoeff_eq_zero_of_trace_eq_zero {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    {f : ι → ZMod 2 × ZMod 2} (h : (hermPauliMat f * A).trace = 0) :
    pauliCoeff A f = 0 := by
  simp [pauliCoeff, h]

theorem pauliCoeff_add (A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (f : ι → ZMod 2 × ZMod 2) :
    pauliCoeff (A + B) f = pauliCoeff A f + pauliCoeff B f := by
  simp [pauliCoeff, mul_add, Matrix.trace_add]

theorem pauliCoeff_smul (c : ℂ) (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (f : ι → ZMod 2 × ZMod 2) :
    pauliCoeff (c • A) f = c * pauliCoeff A f := by
  simp only [pauliCoeff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem pauliCoeff_sum {α : Type*} (s : Finset α)
    (F : α → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (f : ι → ZMod 2 × ZMod 2) :
    pauliCoeff (∑ a ∈ s, F a) f = ∑ a ∈ s, pauliCoeff (F a) f := by
  simp only [pauliCoeff, Finset.mul_sum, Matrix.trace_sum]

@[simp] theorem pauliCoeff_hermPauliMat (f g : ι → ZMod 2 × ZMod 2) :
    pauliCoeff (hermPauliMat g) f = if f = g then 1 else 0 := by
  rw [pauliCoeff, trace_hermPauliMat_mul]
  by_cases hfg : f = g
  · subst hfg
    have h2 : (2 ^ Fintype.card ι : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    simp [h2]
  · simp [hfg]

/-- Exact Pauli basis expansion of any matrix on `QubitHilbert ι`. -/
theorem eq_sum_pauliCoeff (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    A = ∑ f : ι → ZMod 2 × ZMod 2, pauliCoeff A f • hermPauliMat f := by
  let L : ((ι → ZMod 2 × ZMod 2) → ℂ) →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
    { toFun := fun c ↦ ∑ f, c f • hermPauliMat f
      map_add' := fun c d ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hcoeff : ∀ c f, pauliCoeff (L c) f = c f := fun c f ↦ by
    change pauliCoeff (∑ g, c g • hermPauliMat g) f = c f
    rw [pauliCoeff_sum]
    simp only [pauliCoeff_smul, pauliCoeff_hermPauliMat, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  have hinj : Function.Injective L := by
    intro c₁ c₂ h
    funext f
    rw [← hcoeff c₁ f, ← hcoeff c₂ f, h]
  have hfin : Module.finrank ℂ ((ι → ZMod 2 × ZMod 2) → ℂ) =
      Module.finrank ℂ (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_matrix,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, ZMod.card, ← mul_pow]
    norm_num
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  obtain ⟨c, rfl⟩ := hsurj A
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [hcoeff c f]

/-- Every Hermitian matrix has purely real Pauli coefficients. -/
theorem pauliCoeff_conj_eq_self {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) (f : ι → ZMod 2 × ZMod 2) :
    star (pauliCoeff A f) = pauliCoeff A f := by
  have h2real : star ((2 ^ Fintype.card ι : ℂ)⁻¹) = ((2 ^ Fintype.card ι : ℂ)⁻¹) := by
    simp
  have htr : star (hermPauliMat f * A).trace = (hermPauliMat f * A).trace := by
    calc star (hermPauliMat f * A).trace
        = (hermPauliMat f * A)ᴴ.trace := by rw [Matrix.trace_conjTranspose]
      _ = (Aᴴ * (hermPauliMat f)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (A * hermPauliMat f).trace := by rw [hA.eq, hermPauliMat_conjTranspose]
      _ = (hermPauliMat f * A).trace := Matrix.trace_mul_comm A (hermPauliMat f)
  simp only [pauliCoeff, star_mul', h2real, htr]

theorem pauliCoeff_im_eq_zero {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) (f : ι → ZMod 2 × ZMod 2) :
    (pauliCoeff A f).im = 0 := by
  have h := congrArg Complex.im (pauliCoeff_conj_eq_self hA f)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

theorem pauliCoeff_eq_ofReal_re {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) (f : ι → ZMod 2 × ZMod 2) :
    pauliCoeff A f = ((pauliCoeff A f).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [pauliCoeff_im_eq_zero hA f]

/-- Support of an operator `A` on `QubitHilbert ι`: the set of qubits appearing nontrivially in at
least one Pauli term of `A`'s Hermitian Pauli expansion. -/
def opSupport (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Finset ι := by
  classical
  exact Finset.univ.filter fun q ↦ ∃ f, pauliCoeff A f ≠ 0 ∧ f q ≠ 0

theorem mem_opSupport_iff {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} {q : ι} :
    q ∈ opSupport A ↔ ∃ f, pauliCoeff A f ≠ 0 ∧ f q ≠ 0 := by
  classical
  simp [opSupport]

theorem hermPauli_support_subset_opSupport {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    {f : ι → ZMod 2 × ZMod 2} (hf : pauliCoeff A f ≠ 0) :
    (hermPauli f).support ⊆ opSupport A := by
  intro q hq
  rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, symplecticVec_hermPauli] at hq
  exact mem_opSupport_iff.mpr ⟨f, hf, hq⟩

end PauliExpansion

/-! ### 2. Operator support and single-qubit Pauli commutation -/

section PauliSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem singlePauliX_support (q : ι) : (singlePauliX q).support = {q} := by
  ext i
  simp only [PauliOp.mem_support_iff, singlePauliX_xVec, singlePauliX_zVec, Pi.zero_apply,
    ne_eq, not_true_eq_false, or_false, mem_singleton]
  by_cases hi : i = q
  · subst hi; simp
  · simp [hi]

@[simp] theorem singlePauliZ_support (q : ι) : (singlePauliZ q).support = {q} := by
  ext i
  simp only [PauliOp.mem_support_iff, singlePauliZ_xVec, singlePauliZ_zVec, Pi.zero_apply,
    ne_eq, not_true_eq_false, false_or, mem_singleton]
  by_cases hi : i = q
  · subst hi; simp
  · simp [hi]

@[simp] theorem singlePauliX_mul_self (q : ι) : singlePauliX q * singlePauliX q = 1 := by
  ext i
  · simp [singlePauliX]
  · simp only [PauliOp.xVec_mul, singlePauliX_xVec, Pi.add_apply, PauliOp.xVec_one, Pi.zero_apply]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  · simp [singlePauliX]

@[simp] theorem singlePauliZ_mul_self (q : ι) : singlePauliZ q * singlePauliZ q = 1 := by
  ext i
  · simp [singlePauliZ]
  · simp [singlePauliZ]
  · simp only [PauliOp.zVec_mul, singlePauliZ_zVec, Pi.add_apply, PauliOp.zVec_one, Pi.zero_apply]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _

theorem singlePauliX_toMatrix_isHermitian (q : ι) :
    (singlePauliX q).toMatrix.IsHermitian := by
  change (singlePauliX q).toMatrixᴴ = (singlePauliX q).toMatrix
  have hsq : (singlePauliX q).toMatrix * (singlePauliX q).toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, singlePauliX_mul_self, PauliOp.toMatrix_one]
  calc (singlePauliX q).toMatrixᴴ
      = (singlePauliX q).toMatrixᴴ * ((singlePauliX q).toMatrix * (singlePauliX q).toMatrix) := by
          rw [hsq, Matrix.mul_one]
    _ = ((singlePauliX q).toMatrixᴴ * (singlePauliX q).toMatrix) * (singlePauliX q).toMatrix := by
          rw [Matrix.mul_assoc]
    _ = (singlePauliX q).toMatrix := by
          rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]

theorem singlePauliZ_toMatrix_isHermitian (q : ι) :
    (singlePauliZ q).toMatrix.IsHermitian := by
  change (singlePauliZ q).toMatrixᴴ = (singlePauliZ q).toMatrix
  have hsq : (singlePauliZ q).toMatrix * (singlePauliZ q).toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, singlePauliZ_mul_self, PauliOp.toMatrix_one]
  calc (singlePauliZ q).toMatrixᴴ
      = (singlePauliZ q).toMatrixᴴ * ((singlePauliZ q).toMatrix * (singlePauliZ q).toMatrix) := by
          rw [hsq, Matrix.mul_one]
    _ = ((singlePauliZ q).toMatrixᴴ * (singlePauliZ q).toMatrix) * (singlePauliZ q).toMatrix := by
          rw [Matrix.mul_assoc]
    _ = (singlePauliZ q).toMatrix := by
          rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]

private lemma zmod2_val_mul_two_zmod4 (a : ZMod 2) :
    (Complex.I : ℂ) ^ (2 * (a.val : ZMod 4)).val = (-1 : ℂ) ^ a.val := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl
  · simp
  · have h2 : (2 * ((1 : ZMod 2).val : ZMod 4)).val = 2 := by decide
    rw [h2, ZMod.val_one, pow_one, Complex.I_sq]

private lemma neg_one_pow_zmod2_eq_one_iff (a : ZMod 2) :
    ((-1 : ℂ) ^ a.val = 1) ↔ a = 0 := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl
  · simp
  · simp only [ZMod.val_one, pow_one, one_ne_zero, iff_false]
    norm_num

private lemma singlePauliX_conj_hermPauli (q : ι) (f : ι → ZMod 2 × ZMod 2) :
    (singlePauliX q).toMatrix * hermPauliMat f * (singlePauliX q).toMatrix =
      ((-1 : ℂ) ^ (f q).2.val) • hermPauliMat f := by
  have hprod : singlePauliX q * hermPauli f * singlePauliX q =
      PauliOp.mk (2 * (((f q).2).val : ZMod 4)) 0 0 * hermPauli f := by
    ext i
    · simp only [PauliOp.phase_mul, singlePauliX_phase, singlePauliX_zVec, singlePauliX_xVec,
        PauliOp.zVec_mul, Pi.add_apply, Pi.zero_apply, zero_mul, zero_add, add_zero,
        Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zVec_hermPauli]
      have hsum : (∑ x : ι, (f x).2 * Pi.single (M := fun _ : ι ↦ ZMod 2) q 1 x) = (f q).2 := by
        rw [Finset.sum_eq_single q]
        · simp
        · intro x _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (mem_univ q)).elim
      rw [hsum]; ring
    · simp only [PauliOp.xVec_mul, singlePauliX_xVec, Pi.add_apply, Pi.zero_apply, zero_add]
      rw [add_right_comm]
      have h0 : Pi.single (M := fun _ : ι ↦ ZMod 2) q 1 i +
          Pi.single (M := fun _ : ι ↦ ZMod 2) q 1 i = 0 :=
        (by decide : ∀ a : ZMod 2, a + a = 0) _
      rw [h0, zero_add]
    · simp [singlePauliX]
  calc (singlePauliX q).toMatrix * hermPauliMat f * (singlePauliX q).toMatrix
      = (singlePauliX q * hermPauli f * singlePauliX q).toMatrix := by
          simp [hermPauliMat, PauliOp.toMatrix_mul]
    _ = (PauliOp.mk (2 * (((f q).2).val : ZMod 4)) 0 0).toMatrix * hermPauliMat f := by
          rw [hprod, PauliOp.toMatrix_mul, hermPauliMat]
    _ = ((Complex.I : ℂ) ^ (2 * (((f q).2).val : ZMod 4)).val) • hermPauliMat f := by
          rw [scalarPauli_toMatrix, Matrix.smul_mul, Matrix.one_mul]
    _ = ((-1 : ℂ) ^ (f q).2.val) • hermPauliMat f := by rw [zmod2_val_mul_two_zmod4]

private lemma singlePauliZ_conj_hermPauli (q : ι) (f : ι → ZMod 2 × ZMod 2) :
    (singlePauliZ q).toMatrix * hermPauliMat f * (singlePauliZ q).toMatrix =
      ((-1 : ℂ) ^ (f q).1.val) • hermPauliMat f := by
  have hprod : singlePauliZ q * hermPauli f * singlePauliZ q =
      PauliOp.mk (2 * (((f q).1).val : ZMod 4)) 0 0 * hermPauli f := by
    ext i
    · simp only [PauliOp.phase_mul, singlePauliZ_phase, singlePauliZ_zVec, singlePauliZ_xVec,
        PauliOp.zVec_mul, Pi.add_apply, Pi.zero_apply, mul_zero, zero_add, add_zero,
        Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, xVec_hermPauli]
      have hsum : (∑ x : ι, Pi.single (M := fun _ : ι ↦ ZMod 2) q 1 x * (f x).1) = (f q).1 := by
        rw [Finset.sum_eq_single q]
        · simp
        · intro x _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (mem_univ q)).elim
      simp only [hsum, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero,
        add_zero]
      ring
    · simp [singlePauliZ]
    · simp only [PauliOp.zVec_mul, singlePauliZ_zVec, Pi.add_apply, Pi.zero_apply, zero_add]
      rw [add_right_comm]
      have h0 : Pi.single (M := fun _ : ι ↦ ZMod 2) q 1 i +
          Pi.single (M := fun _ : ι ↦ ZMod 2) q 1 i = 0 :=
        (by decide : ∀ a : ZMod 2, a + a = 0) _
      rw [h0, zero_add]
  calc (singlePauliZ q).toMatrix * hermPauliMat f * (singlePauliZ q).toMatrix
      = (singlePauliZ q * hermPauli f * singlePauliZ q).toMatrix := by
          simp [hermPauliMat, PauliOp.toMatrix_mul]
    _ = (PauliOp.mk (2 * (((f q).1).val : ZMod 4)) 0 0).toMatrix * hermPauliMat f := by
          rw [hprod, PauliOp.toMatrix_mul, hermPauliMat]
    _ = ((Complex.I : ℂ) ^ (2 * (((f q).1).val : ZMod 4)).val) • hermPauliMat f := by
          rw [scalarPauli_toMatrix, Matrix.smul_mul, Matrix.one_mul]
    _ = ((-1 : ℂ) ^ (f q).1.val) • hermPauliMat f := by rw [zmod2_val_mul_two_zmod4]

theorem pauliCoeff_conj_singlePauliX (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (q : ι) (f : ι → ZMod 2 × ZMod 2) :
    pauliCoeff ((singlePauliX q).toMatrix * A * (singlePauliX q).toMatrix) f =
      ((-1 : ℂ) ^ (f q).2.val) * pauliCoeff A f := by
  have h1 : (hermPauliMat f * ((singlePauliX q).toMatrix * A * (singlePauliX q).toMatrix)).trace =
      ((singlePauliX q).toMatrix * hermPauliMat f * (singlePauliX q).toMatrix * A).trace := by
    calc (hermPauliMat f * ((singlePauliX q).toMatrix * A * (singlePauliX q).toMatrix)).trace
        = ((hermPauliMat f * (singlePauliX q).toMatrix * A) * (singlePauliX q).toMatrix).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((singlePauliX q).toMatrix * (hermPauliMat f * (singlePauliX q).toMatrix * A)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((singlePauliX q).toMatrix * hermPauliMat f * (singlePauliX q).toMatrix * A).trace := by
            simp only [Matrix.mul_assoc]
  rw [pauliCoeff, h1, singlePauliX_conj_hermPauli, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, pauliCoeff]
  ring

theorem pauliCoeff_conj_singlePauliZ (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (q : ι) (f : ι → ZMod 2 × ZMod 2) :
    pauliCoeff ((singlePauliZ q).toMatrix * A * (singlePauliZ q).toMatrix) f =
      ((-1 : ℂ) ^ (f q).1.val) * pauliCoeff A f := by
  have h1 : (hermPauliMat f * ((singlePauliZ q).toMatrix * A * (singlePauliZ q).toMatrix)).trace =
      ((singlePauliZ q).toMatrix * hermPauliMat f * (singlePauliZ q).toMatrix * A).trace := by
    calc (hermPauliMat f * ((singlePauliZ q).toMatrix * A * (singlePauliZ q).toMatrix)).trace
        = ((hermPauliMat f * (singlePauliZ q).toMatrix * A) * (singlePauliZ q).toMatrix).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((singlePauliZ q).toMatrix * (hermPauliMat f * (singlePauliZ q).toMatrix * A)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((singlePauliZ q).toMatrix * hermPauliMat f * (singlePauliZ q).toMatrix * A).trace := by
            simp only [Matrix.mul_assoc]
  rw [pauliCoeff, h1, singlePauliZ_conj_hermPauli, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, pauliCoeff]
  ring

theorem commute_singlePauliX_iff {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} {q : ι} :
    Commute A (singlePauliX q).toMatrix ↔ ∀ f, pauliCoeff A f ≠ 0 → (f q).2 = 0 := by
  have hsq : (singlePauliX q).toMatrix * (singlePauliX q).toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, singlePauliX_mul_self, PauliOp.toMatrix_one]
  have hconj : Commute A (singlePauliX q).toMatrix ↔
      (singlePauliX q).toMatrix * A * (singlePauliX q).toMatrix = A := by
    constructor
    · intro h
      calc (singlePauliX q).toMatrix * A * (singlePauliX q).toMatrix
          = (singlePauliX q).toMatrix * (A * (singlePauliX q).toMatrix) := Matrix.mul_assoc _ _ _
        _ = (singlePauliX q).toMatrix * ((singlePauliX q).toMatrix * A) := by rw [h.eq]
        _ = ((singlePauliX q).toMatrix * (singlePauliX q).toMatrix) * A :=
              (Matrix.mul_assoc _ _ _).symm
        _ = A := by rw [hsq, Matrix.one_mul]
    · intro h
      change A * (singlePauliX q).toMatrix = (singlePauliX q).toMatrix * A
      calc A * (singlePauliX q).toMatrix
          = ((singlePauliX q).toMatrix * A * (singlePauliX q).toMatrix) *
              (singlePauliX q).toMatrix := by rw [h]
        _ = (singlePauliX q).toMatrix * A *
              ((singlePauliX q).toMatrix * (singlePauliX q).toMatrix) := by
                simp only [Matrix.mul_assoc]
        _ = (singlePauliX q).toMatrix * A := by rw [hsq, Matrix.mul_one]
  rw [hconj]
  constructor
  · intro h f hf
    have hc := congrArg (fun M ↦ pauliCoeff M f) h
    rw [pauliCoeff_conj_singlePauliX] at hc
    have hone : (-1 : ℂ) ^ (f q).2.val = 1 :=
      mul_right_cancel₀ hf (hc.trans (one_mul _).symm)
    exact (neg_one_pow_zmod2_eq_one_iff (f q).2).mp hone
  · intro h
    conv_lhs => rw [eq_sum_pauliCoeff ((singlePauliX q).toMatrix * A * (singlePauliX q).toMatrix)]
    conv_rhs => rw [eq_sum_pauliCoeff A]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [pauliCoeff_conj_singlePauliX]
    by_cases hf : pauliCoeff A f = 0
    · simp [hf]
    · simp [h f hf]

theorem commute_singlePauliZ_iff {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} {q : ι} :
    Commute A (singlePauliZ q).toMatrix ↔ ∀ f, pauliCoeff A f ≠ 0 → (f q).1 = 0 := by
  have hsq : (singlePauliZ q).toMatrix * (singlePauliZ q).toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, singlePauliZ_mul_self, PauliOp.toMatrix_one]
  have hconj : Commute A (singlePauliZ q).toMatrix ↔
      (singlePauliZ q).toMatrix * A * (singlePauliZ q).toMatrix = A := by
    constructor
    · intro h
      calc (singlePauliZ q).toMatrix * A * (singlePauliZ q).toMatrix
          = (singlePauliZ q).toMatrix * (A * (singlePauliZ q).toMatrix) := Matrix.mul_assoc _ _ _
        _ = (singlePauliZ q).toMatrix * ((singlePauliZ q).toMatrix * A) := by rw [h.eq]
        _ = ((singlePauliZ q).toMatrix * (singlePauliZ q).toMatrix) * A :=
              (Matrix.mul_assoc _ _ _).symm
        _ = A := by rw [hsq, Matrix.one_mul]
    · intro h
      change A * (singlePauliZ q).toMatrix = (singlePauliZ q).toMatrix * A
      calc A * (singlePauliZ q).toMatrix
          = ((singlePauliZ q).toMatrix * A * (singlePauliZ q).toMatrix) *
              (singlePauliZ q).toMatrix := by rw [h]
        _ = (singlePauliZ q).toMatrix * A *
              ((singlePauliZ q).toMatrix * (singlePauliZ q).toMatrix) := by
                simp only [Matrix.mul_assoc]
        _ = (singlePauliZ q).toMatrix * A := by rw [hsq, Matrix.mul_one]
  rw [hconj]
  constructor
  · intro h f hf
    have hc := congrArg (fun M ↦ pauliCoeff M f) h
    rw [pauliCoeff_conj_singlePauliZ] at hc
    have hone : (-1 : ℂ) ^ (f q).1.val = 1 :=
      mul_right_cancel₀ hf (hc.trans (one_mul _).symm)
    exact (neg_one_pow_zmod2_eq_one_iff (f q).1).mp hone
  · intro h
    conv_lhs => rw [eq_sum_pauliCoeff ((singlePauliZ q).toMatrix * A * (singlePauliZ q).toMatrix)]
    conv_rhs => rw [eq_sum_pauliCoeff A]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [pauliCoeff_conj_singlePauliZ]
    by_cases hf : pauliCoeff A f = 0
    · simp [hf]
    · simp [h f hf]

/-- A qubit `q` lies outside `opSupport A` if and only if `A` commutes with both `X_q` and `Z_q`
(i.e. `A` acts as the identity tensor factor on qubit `q`). -/
theorem notMem_opSupport_iff_commute {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} {q : ι} :
    q ∉ opSupport A ↔
      Commute A (singlePauliX q).toMatrix ∧ Commute A (singlePauliZ q).toMatrix := by
  rw [mem_opSupport_iff, commute_singlePauliX_iff, commute_singlePauliZ_iff]
  push Not
  constructor
  · intro h
    exact ⟨fun f hf ↦ congrArg Prod.snd (h f hf), fun f hf ↦ congrArg Prod.fst (h f hf)⟩
  · rintro ⟨hX, hZ⟩ f hf
    exact Prod.ext (hZ f hf) (hX f hf)

@[simp] theorem opSupport_one :
    opSupport (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = ∅ := by
  ext q
  simp only [notMem_empty, iff_false]
  rw [notMem_opSupport_iff_commute]
  exact ⟨Commute.one_left _, Commute.one_left _⟩

@[simp] theorem opSupport_conjTranspose (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    opSupport Aᴴ = opSupport A := by
  ext q
  rw [← not_iff_not, notMem_opSupport_iff_commute, notMem_opSupport_iff_commute]
  have hcomm : ∀ P : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ, P.IsHermitian →
      (Commute Aᴴ P ↔ Commute A P) := fun P hP ↦ by
    constructor
    · intro h
      have := congrArg Matrix.conjTranspose h.eq
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.eq] at this
      exact this.symm
    · intro h
      have := congrArg Matrix.conjTranspose h.eq
      simp only [Matrix.conjTranspose_mul, hP.eq] at this
      exact this.symm
  exact and_congr (hcomm _ (singlePauliX_toMatrix_isHermitian q))
    (hcomm _ (singlePauliZ_toMatrix_isHermitian q))

theorem opSupport_mul_subset (A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    opSupport (A * B) ⊆ opSupport A ∪ opSupport B := by
  intro q hq
  by_contra hnot
  rw [mem_union, not_or] at hnot
  have hA := notMem_opSupport_iff_commute.mp hnot.1
  have hB := notMem_opSupport_iff_commute.mp hnot.2
  exact (notMem_opSupport_iff_commute.mpr ⟨hA.1.mul_left hB.1, hA.2.mul_left hB.2⟩) hq

theorem opSupport_pauliOp (P : PauliOp ι) : opSupport P.toMatrix = P.support := by
  let α : ZMod 4 := P.phase - ∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4)
  have hP : P = PauliOp.mk α 0 0 * hermPauli P.symplecticVec := by
    ext q
    · rw [PauliOp.phase_mul, phase_hermPauli]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero,
        mul_zero, add_zero, PauliOp.symplecticVec_apply, α]
      ring
    · simp only [PauliOp.xVec_mul, Pi.add_apply, Pi.zero_apply, zero_add, xVec_hermPauli,
        PauliOp.symplecticVec_apply]
    · simp only [PauliOp.zVec_mul, Pi.add_apply, Pi.zero_apply, zero_add, zVec_hermPauli,
        PauliOp.symplecticVec_apply]
  have hmat : P.toMatrix = (Complex.I ^ α.val) • hermPauliMat P.symplecticVec := by
    conv_lhs => rw [hP]
    rw [PauliOp.toMatrix_mul, scalarPauli_toMatrix, Matrix.smul_mul, Matrix.one_mul, hermPauliMat]
  have hI : (Complex.I : ℂ) ^ α.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  ext q
  rw [mem_opSupport_iff, PauliOp.mem_support_iff_symplecticVec_ne_zero]
  constructor
  · rintro ⟨f, hf, hfq⟩
    rw [hmat, pauliCoeff_smul, pauliCoeff_hermPauliMat] at hf
    by_cases hfeq : f = P.symplecticVec
    · rwa [← hfeq]
    · simp [hfeq] at hf
  · intro hq
    refine ⟨P.symplecticVec, ?_, hq⟩
    rw [hmat, pauliCoeff_smul, pauliCoeff_hermPauliMat]
    simp [hI]

/-- Operators with disjoint supports commute. -/
theorem commute_of_disjoint_opSupport {A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (h : Disjoint (opSupport A) (opSupport B)) : Commute A B := by
  change A * B = B * A
  conv_lhs => rw [eq_sum_pauliCoeff A, eq_sum_pauliCoeff B]
  conv_rhs => rw [eq_sum_pauliCoeff A, eq_sum_pauliCoeff B]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hg : pauliCoeff A g = 0
  · rw [hg, mul_zero, zero_mul, zero_smul, zero_smul]
  by_cases hf : pauliCoeff B f = 0
  · rw [hf, zero_mul, mul_zero, zero_smul, zero_smul]
  have hdisj : Disjoint (hermPauli g).support (hermPauli f).support :=
    h.mono (hermPauli_support_subset_opSupport hg) (hermPauli_support_subset_opSupport hf)
  have hcomm : Commute (hermPauliMat g) (hermPauliMat f) := by
    change (hermPauli g).toMatrix * (hermPauli f).toMatrix =
      (hermPauli f).toMatrix * (hermPauli g).toMatrix
    rw [← PauliOp.toMatrix_mul, ← PauliOp.toMatrix_mul,
      (PauliOp.commute_of_disjoint_support hdisj).eq]
  rw [hcomm.eq, mul_comm]

/-- Conjugating an operator `A` by a unitary `U` with disjoint support leaves `A` invariant. -/
theorem conj_eq_self_of_disjoint_opSupport {U A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (h : Disjoint (opSupport U) (opSupport A)) :
    U * A * Uᴴ = A := by
  rw [(commute_of_disjoint_opSupport h).eq, Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mul_one]

/-- Support of a unitary conjugate `U * A * Uᴴ` is contained in `opSupport U ∪ opSupport A`. -/
theorem opSupport_conj_subset (U A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    opSupport (U * A * Uᴴ) ⊆ opSupport U ∪ opSupport A := by
  refine (opSupport_mul_subset (U * A) Uᴴ).trans ?_
  rw [opSupport_conjTranspose]
  exact Finset.union_subset ((opSupport_mul_subset U A).trans Subset.rfl) Finset.subset_union_left

end PauliSupport

/-! ### 3. Block decompositions, $r$-transversal partitions, and circuits -/

section Blocks

variable {Q β : Type*} [Fintype Q] [DecidableEq β]

/-- The finite set of physical qubits belonging to codeblock `m : β`. -/
def blockFinset (block : Q → β) (m : β) : Finset Q :=
  Finset.univ.filter fun q ↦ block q = m

@[simp] theorem mem_blockFinset_iff {block : Q → β} {m : β} {q : Q} :
    q ∈ blockFinset block m ↔ block q = m := by
  simp [blockFinset]

theorem card_eq_sum_card_inter_blockFinset [DecidableEq Q] [Fintype β]
    (block : Q → β) (S : Finset Q) :
    S.card = ∑ m : β, (S ∩ blockFinset block m).card := by
  have hbi : Finset.univ.biUnion (fun m : β ↦ S ∩ blockFinset block m) = S := by
    ext q
    simp
  have hdisj : ((Finset.univ : Finset β) : Set β).PairwiseDisjoint
      (fun m ↦ S ∩ blockFinset block m) := by
    intro m₁ _ m₂ _ hne
    change Disjoint (S ∩ blockFinset block m₁) (S ∩ blockFinset block m₂)
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [mem_inter, mem_blockFinset_iff] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  conv_lhs => rw [← hbi]
  exact Finset.card_biUnion (fun m₁ hm₁ m₂ hm₂ hne ↦ hdisj hm₁ hm₂ hne)

end Blocks

section CircuitsNoFintypeBeta

variable {Q β : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq β]

/-- **Definition 1** (`main.tex` lines 151–153): an $r$-transversal partition of the physical
qubits with respect to a block assignment `block : Q → β` is a partition of `Q` into nonempty
pairwise-disjoint sets each containing at most `r` qubits of every codeblock `m : β`. -/
@[ext]
structure RTransversalPartition (block : Q → β) (r : ℕ) where
  /-- Underlying finite partition of all physical qubits `Finset.univ : Finset Q`. -/
  parts : Finpartition (Finset.univ : Finset Q)
  /-- Each part intersects each codeblock in at most `r` qubits. -/
  card_inter_block_le : ∀ p ∈ parts.parts, ∀ m : β, (p ∩ blockFinset block m).card ≤ r

/-- Pairwise commutativity of gates supported on distinct parts of a `Finpartition`. -/
theorem pairwise_commute_of_finpartition_opSupport
    (P : Finpartition (Finset.univ : Finset Q))
    {gate : Finset Q → Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hsupp : ∀ p ∈ P.parts, opSupport (gate p) ⊆ p) :
    (P.parts : Set (Finset Q)).Pairwise (Function.onFun Commute gate) := by
  intro p₁ hp₁ p₂ hp₂ hne
  exact commute_of_disjoint_opSupport
    ((P.supIndep.pairwiseDisjoint hp₁ hp₂ hne).mono (hsupp p₁ hp₁) (hsupp p₂ hp₂))

/-- **Definition 2** (`main.tex` lines 154–156): a physical unitary `U` is $r$-transversal if there
exists an $r$-transversal partition `P` and unitary local gates `gate p` with support inside `p`
such that `U = ∏ p ∈ P.parts.parts, gate p`. -/
def IsRTransversal (block : Q → β) (r : ℕ) (U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) : Prop :=
  ∃ (P : RTransversalPartition block r)
    (gate : Finset Q → Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)
    (_ : ∀ p ∈ P.parts.parts, gate p ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ)
    (hsupp : ∀ p ∈ P.parts.parts, opSupport (gate p) ⊆ p),
    U = P.parts.parts.noncommProd gate (pairwise_commute_of_finpartition_opSupport P.parts hsupp)

theorem IsRTransversal.mem_unitaryGroup {block : Q → β} {r : ℕ}
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (hU : IsRTransversal block r U) :
    U ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ := by
  obtain ⟨P, gate, hunit, hsupp, rfl⟩ := hU
  exact Submonoid.noncommProd_mem (Matrix.unitaryGroup (Q → ZMod 2) ℂ) _ _ _ hunit

theorem isRTransversal_of_noncommProd {block : Q → β} {r : ℕ}
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (P : RTransversalPartition block r)
    (gate : Finset Q → Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)
    (hunit : ∀ p ∈ P.parts.parts, gate p ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ)
    (hsupp : ∀ p ∈ P.parts.parts, opSupport (gate p) ⊆ p)
    (hU : U = P.parts.parts.noncommProd gate
      (pairwise_commute_of_finpartition_opSupport P.parts hsupp)) :
    IsRTransversal block r U :=
  ⟨P, gate, hunit, hsupp, hU⟩

private lemma conj_noncommProd_subset {s : Finset (Finset Q)}
    {gate : Finset Q → Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hunit : ∀ p ∈ s, gate p ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ)
    (hsupp : ∀ p ∈ s, opSupport (gate p) ⊆ p)
    (hdisj : (s : Set (Finset Q)).Pairwise Disjoint)
    (hcomm : (s : Set (Finset Q)).Pairwise (Function.onFun Commute gate))
    (A : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) :
    opSupport ((s.noncommProd gate hcomm) * A * (s.noncommProd gate hcomm)ᴴ) ⊆
      opSupport A ∪ (s.filter fun p ↦ (p ∩ opSupport A).Nonempty).biUnion id := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.noncommProd_empty, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one, Finset.filter_empty, Finset.biUnion_empty, Finset.union_empty]
    exact Subset.rfl
  | insert p t hpt ih =>
    have hunit_t : ∀ q ∈ t, gate q ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ :=
      fun q hq ↦ hunit q (mem_insert_of_mem hq)
    have hsupp_t : ∀ q ∈ t, opSupport (gate q) ⊆ q :=
      fun q hq ↦ hsupp q (mem_insert_of_mem hq)
    have hdisj_t : (t : Set (Finset Q)).Pairwise Disjoint :=
      hdisj.mono (by intro x hx; exact mem_insert_of_mem hx)
    have hcomm_t : (t : Set (Finset Q)).Pairwise (Function.onFun Commute gate) :=
      fun p₁ hp₁ p₂ hp₂ hne ↦
        commute_of_disjoint_opSupport ((hdisj_t hp₁ hp₂ hne).mono (hsupp_t p₁ hp₁) (hsupp_t p₂ hp₂))
    let T := t.noncommProd gate hcomm_t
    have hprod_eq : (insert p t).noncommProd gate hcomm = gate p * T := by
      simpa [T] using Finset.noncommProd_insert_of_notMem t p gate hcomm hpt
    rw [hprod_eq, Matrix.conjTranspose_mul]
    have hassoc : (gate p * T) * A * (Tᴴ * (gate p)ᴴ) = gate p * (T * A * Tᴴ) * (gate p)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    have hih := ih hunit_t hsupp_t hdisj_t hcomm_t
    have hdisj_p_t : ∀ q ∈ t, Disjoint p q := fun q hq ↦
      hdisj (mem_insert_self p t) (mem_insert_of_mem hq) (fun h ↦ hpt (h ▸ hq))
    have hdisj_p_bi : Disjoint p ((t.filter fun q ↦ (q ∩ opSupport A).Nonempty).biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro q hq
      exact hdisj_p_t q (mem_filter.mp hq).1
    by_cases hpA : (p ∩ opSupport A).Nonempty
    · refine (opSupport_conj_subset (gate p) (T * A * Tᴴ)).trans ?_
      refine Finset.union_subset ?_ ?_
      · refine (hsupp p (mem_insert_self p t)).trans ?_
        refine Subset.trans ?_ Finset.subset_union_right
        exact Finset.subset_biUnion_of_mem id (mem_filter.mpr ⟨mem_insert_self p t, hpA⟩)
      · refine hih.trans (Finset.union_subset Finset.subset_union_left ?_)
        refine Subset.trans ?_ Finset.subset_union_right
        refine Finset.biUnion_subset_biUnion_of_subset_left id ?_
        intro q hq
        rw [mem_filter] at hq ⊢
        exact ⟨mem_insert_of_mem hq.1, hq.2⟩
    · have hpA_disj : Disjoint p (opSupport A) := by
        rwa [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      have hdisj_p_conj : Disjoint (opSupport (gate p)) (opSupport (T * A * Tᴴ)) :=
        (Finset.disjoint_union_right.mpr ⟨hpA_disj, hdisj_p_bi⟩).mono
          (hsupp p (mem_insert_self p t)) hih
      rw [conj_eq_self_of_disjoint_opSupport (hunit p (mem_insert_self p t)) hdisj_p_conj]
      refine hih.trans (Finset.union_subset Finset.subset_union_left ?_)
      refine Subset.trans ?_ Finset.subset_union_right
      refine Finset.biUnion_subset_biUnion_of_subset_left id ?_
      intro q hq
      rw [mem_filter] at hq ⊢
      exact ⟨mem_insert_of_mem hq.1, hq.2⟩

/-- One $r$-transversal layer maps any operator `A` to an operator supported inside the union of
parts of `P` intersecting `opSupport A`. -/
theorem opSupport_conj_rTransversal_subset {block : Q → β} {r : ℕ}
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (P : RTransversalPartition block r)
    (gate : Finset Q → Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)
    (hunit : ∀ p ∈ P.parts.parts, gate p ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ)
    (hsupp : ∀ p ∈ P.parts.parts, opSupport (gate p) ⊆ p)
    (hU : U = P.parts.parts.noncommProd gate
      (pairwise_commute_of_finpartition_opSupport P.parts hsupp))
    (A : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) :
    opSupport (U * A * Uᴴ) ⊆
      (P.parts.parts.filter fun p ↦ (p ∩ opSupport A).Nonempty).biUnion id := by
  classical
  have hbase := conj_noncommProd_subset hunit hsupp P.parts.supIndep.pairwiseDisjoint
    (pairwise_commute_of_finpartition_opSupport P.parts hsupp) A
  rw [← hU] at hbase
  refine hbase.trans (Finset.union_subset ?_ Subset.rfl)
  intro q hq
  obtain ⟨p, hp, hqp⟩ := P.parts.exists_mem (mem_univ q)
  exact Finset.mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, ⟨q, mem_inter.mpr ⟨hqp, hq⟩⟩⟩, hqp⟩

/-- Step support-spreading bound for one $r$-transversal layer: on every codeblock `m`,
`|opSupport (U A Uᴴ) ∩ H_m| ≤ (opSupport A).card * r`. -/
theorem card_opSupport_conj_rTransversal_step {block : Q → β} {r : ℕ}
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hU : IsRTransversal block r U)
    (A : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) (m : β) :
    (opSupport (U * A * Uᴴ) ∩ blockFinset block m).card ≤ (opSupport A).card * r := by
  classical
  obtain ⟨P, gate, hunit, hsupp, hUeq⟩ := hU
  let Q_A := P.parts.parts.filter fun p ↦ (p ∩ opSupport A).Nonempty
  have hsub : opSupport (U * A * Uᴴ) ∩ blockFinset block m ⊆
      Q_A.biUnion (fun p ↦ p ∩ blockFinset block m) := by
    intro q hq
    rw [mem_inter] at hq
    have hmem := opSupport_conj_rTransversal_subset P gate hunit hsupp hUeq A hq.1
    rw [Finset.mem_biUnion] at hmem ⊢
    obtain ⟨p, hp, hqp⟩ := hmem
    exact ⟨p, hp, mem_inter.mpr ⟨hqp, hq.2⟩⟩
  have hcard_le : (opSupport (U * A * Uᴴ) ∩ blockFinset block m).card ≤ Q_A.card * r := by
    calc (opSupport (U * A * Uᴴ) ∩ blockFinset block m).card
        ≤ (Q_A.biUnion (fun p ↦ p ∩ blockFinset block m)).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Q_A, (p ∩ blockFinset block m).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Q_A, r :=
            Finset.sum_le_sum fun p hp ↦ P.card_inter_block_le p (mem_filter.mp hp).1 m
      _ = Q_A.card * r := by simp
  have hQA_le : Q_A.card ≤ (opSupport A).card := by
    have hchoose : ∀ p : Q_A, ∃ q ∈ opSupport A, q ∈ p.1 := fun ⟨p, hp⟩ ↦ by
      obtain ⟨q, hq⟩ := (mem_filter.mp hp).2
      rw [mem_inter] at hq
      exact ⟨q, hq.2, hq.1⟩
    choose f hfA hfp using hchoose
    have hinj : Function.Injective (fun p : Q_A ↦ (⟨f p, hfA p⟩ : opSupport A)) := by
      intro p₁ p₂ heq
      have hf_eq : f p₁ = f p₂ := congrArg Subtype.val heq
      apply Subtype.ext
      by_contra hne
      have hdisj := P.parts.supIndep.pairwiseDisjoint
        (mem_filter.mp p₁.2).1 (mem_filter.mp p₂.2).1 hne
      exact Finset.disjoint_left.mp hdisj (hfp p₁) (hf_eq ▸ hfp p₂)
    simpa using Fintype.card_le_of_injective _ hinj
  exact hcard_le.trans (Nat.mul_le_mul_right r hQA_le)

/-- **Eq. (2)** (`bound_rtransverse`, `main.tex` lines 163–166): for a single-qubit `Z` operator `P`
and an $r$-transversal operation `U`, the support of `U P Uᴴ` in every codeblock `m` has size at
most `r`. -/
theorem card_opSupport_conj_rTransversal_le {block : Q → β} {r : ℕ}
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hU : IsRTransversal block r U) (j : Q) (m : β) :
    (opSupport (U * (singlePauliZ j).toMatrix * Uᴴ) ∩ blockFinset block m).card ≤ r := by
  have h := card_opSupport_conj_rTransversal_step hU (singlePauliZ j).toMatrix m
  rw [opSupport_pauliOp, singlePauliZ_support, Finset.card_singleton, one_mul] at h
  exact h

/-- A circuit of `h` layers of $r$-transversal operations (`main.tex` lines 171–180). -/
def IsTransversalCircuit (block : Q → β) (h r : ℕ)
    (U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) : Prop :=
  ∃ layers : Fin h → Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ,
    (∀ ℓ, IsRTransversal block r (layers ℓ)) ∧ U = (List.ofFn layers).prod

theorem IsTransversalCircuit.mem_unitaryGroup {block : Q → β} {h r : ℕ}
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (hU : IsTransversalCircuit block h r U) :
    U ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ := by
  obtain ⟨layers, hlayers, rfl⟩ := hU
  refine Submonoid.list_prod_mem _ ?_
  intro M hM
  rw [List.mem_ofFn] at hM
  obtain ⟨ℓ, rfl⟩ := hM
  exact (hlayers ℓ).mem_unitaryGroup

theorem isTransversalCircuit_zero_eq_one {block : Q → β} {r : ℕ}
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (hU : IsTransversalCircuit block 0 r U) :
    U = 1 := by
  obtain ⟨layers, -, rfl⟩ := hU
  simp

theorem isTransversalCircuit_one_iff {block : Q → β} {r : ℕ}
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} :
    IsTransversalCircuit block 1 r U ↔ IsRTransversal block r U := by
  constructor
  · rintro ⟨layers, hlayers, rfl⟩
    simpa [List.ofFn_succ] using hlayers 0
  · intro hU
    exact ⟨fun _ ↦ U, fun _ ↦ hU, by simp [List.ofFn_succ]⟩

/-- A circuit of `h` consecutive gates, each unitary and supported on at most `r` qubits of every
codeblock (`main.tex` lines 185–190). -/
def IsConsecutiveCircuit (block : Q → β) (h r : ℕ)
    (U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) : Prop :=
  ∃ gates : Fin h → Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ,
    (∀ ℓ, gates ℓ ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ) ∧
    (∀ ℓ m, (opSupport (gates ℓ) ∩ blockFinset block m).card ≤ r) ∧
    U = (List.ofFn gates).prod

theorem IsConsecutiveCircuit.mem_unitaryGroup {block : Q → β} {h r : ℕ}
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (hU : IsConsecutiveCircuit block h r U) :
    U ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ := by
  obtain ⟨gates, hunit, -, rfl⟩ := hU
  refine Submonoid.list_prod_mem _ ?_
  intro M hM
  rw [List.mem_ofFn] at hM
  obtain ⟨ℓ, rfl⟩ := hM
  exact hunit ℓ

/-- Support of the full product of `h` consecutive gates in each codeblock is at most `h * r`
(used for the direct support bound of `main.tex` line 210). -/
theorem card_opSupport_consecutiveCircuit_le {block : Q → β} {h r : ℕ}
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hU : IsConsecutiveCircuit block h r U) (m : β) :
    (opSupport U ∩ blockFinset block m).card ≤ h * r := by
  obtain ⟨gates, -, hsupp, rfl⟩ := hU
  suffices ∀ (l : List (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)),
      (∀ G ∈ l, (opSupport G ∩ blockFinset block m).card ≤ r) →
      (opSupport l.prod ∩ blockFinset block m).card ≤ l.length * r by
    have hres := this (List.ofFn gates) (fun G hG ↦ by
      rw [List.mem_ofFn] at hG
      obtain ⟨ℓ, rfl⟩ := hG
      exact hsupp ℓ m)
    rwa [List.length_ofFn] at hres
  intro l hl
  induction l with
  | nil => simp
  | cons G rest ih =>
    rw [List.prod_cons, List.length_cons, Nat.add_mul, one_mul]
    have hsub : opSupport (G * rest.prod) ∩ blockFinset block m ⊆
        (opSupport G ∩ blockFinset block m) ∪ (opSupport rest.prod ∩ blockFinset block m) := by
      intro q hq
      rw [mem_inter] at hq
      rcases mem_union.mp (opSupport_mul_subset G rest.prod hq.1) with h1 | h2
      · exact mem_union_left _ (mem_inter.mpr ⟨h1, hq.2⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨h2, hq.2⟩)
    calc (opSupport (G * rest.prod) ∩ blockFinset block m).card
        ≤ ((opSupport G ∩ blockFinset block m) ∪
            (opSupport rest.prod ∩ blockFinset block m)).card := Finset.card_le_card hsub
      _ ≤ (opSupport G ∩ blockFinset block m).card +
            (opSupport rest.prod ∩ blockFinset block m).card := Finset.card_union_le _ _
      _ ≤ r + rest.length * r :=
            Nat.add_le_add (hl G (by simp)) (ih fun K hK ↦ hl K (List.mem_cons_of_mem G hK))
      _ = rest.length * r + r := Nat.add_comm _ _

private lemma card_opSupport_conj_list_consecutive_step {block : Q → β} {r : ℕ}
    (A : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)
    (l : List (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ))
    (hsupp : ∀ G ∈ l, ∀ m, (opSupport G ∩ blockFinset block m).card ≤ r) (m : β) :
    (opSupport (l.prod * A * l.prodᴴ) ∩ blockFinset block m).card ≤
      (opSupport A ∩ blockFinset block m).card + l.length * r := by
  induction l with
  | nil => simp
  | cons G rest ih =>
    have hih := ih (fun K hK ↦ hsupp K (List.mem_cons_of_mem G hK))
    have heq : (G :: rest).prod * A * (G :: rest).prodᴴ =
        G * (rest.prod * A * rest.prodᴴ) * Gᴴ := by
      simp only [List.prod_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq, List.length_cons]
    have hsub : opSupport (G * (rest.prod * A * rest.prodᴴ) * Gᴴ) ∩ blockFinset block m ⊆
        (opSupport G ∩ blockFinset block m) ∪
          (opSupport (rest.prod * A * rest.prodᴴ) ∩ blockFinset block m) := by
      intro q hq
      rw [mem_inter] at hq
      rcases mem_union.mp (opSupport_conj_subset G _ hq.1) with h1 | h2
      · exact mem_union_left _ (mem_inter.mpr ⟨h1, hq.2⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨h2, hq.2⟩)
    calc (opSupport (G * (rest.prod * A * rest.prodᴴ) * Gᴴ) ∩ blockFinset block m).card
        ≤ ((opSupport G ∩ blockFinset block m) ∪
            (opSupport (rest.prod * A * rest.prodᴴ) ∩ blockFinset block m)).card :=
              Finset.card_le_card hsub
      _ ≤ (opSupport G ∩ blockFinset block m).card +
            (opSupport (rest.prod * A * rest.prodᴴ) ∩ blockFinset block m).card :=
              Finset.card_union_le _ _
      _ ≤ r + ((opSupport A ∩ blockFinset block m).card + rest.length * r) :=
            Nat.add_le_add (hsupp G (by simp) m) hih
      _ = (opSupport A ∩ blockFinset block m).card + (rest.length + 1) * r := by ring

/-- Key dichotomy for `l.prod * A * l.prodᴴ` with consecutive gates `l`: either every gate in `l`
commutes with `A` (so `l.prod * A * l.prodᴴ = A`), or the first gate interacting with `A` shares at
least one qubit with `opSupport A`, yielding `|δ_m| ≤ (w - 1) + l.length * r` on every block `m`
whenever `opSupport A` lies inside a single codeblock `m₀` and has size `≤ w` (`1 ≤ w`). -/
theorem eq_self_or_card_opSupport_conj_list_consecutive_le {block : Q → β} {r w : ℕ}
    {m₀ : β} {A : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hAblock : opSupport A ⊆ blockFinset block m₀)
    (hAcard : (opSupport A).card ≤ w) (hw : 1 ≤ w)
    (l : List (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ))
    (hunit : ∀ G ∈ l, G ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ)
    (hsupp : ∀ G ∈ l, ∀ m, (opSupport G ∩ blockFinset block m).card ≤ r) :
    l.prod * A * l.prodᴴ = A ∨
      ∀ m : β, (opSupport (l.prod * A * l.prodᴴ) ∩ blockFinset block m).card ≤
        (w - 1) + l.length * r := by
  induction l with
  | nil => exact .inl (by simp)
  | cons G rest ih =>
    have hGunit : G ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ := hunit G (by simp)
    have hGsupp : ∀ m, (opSupport G ∩ blockFinset block m).card ≤ r := hsupp G (by simp)
    have hrest_unit : ∀ K ∈ rest, K ∈ Matrix.unitaryGroup (Q → ZMod 2) ℂ :=
      fun K hK ↦ hunit K (List.mem_cons_of_mem G hK)
    have hrest_supp : ∀ K ∈ rest, ∀ m, (opSupport K ∩ blockFinset block m).card ≤ r :=
      fun K hK ↦ hsupp K (List.mem_cons_of_mem G hK)
    have heq : (G :: rest).prod * A * (G :: rest).prodᴴ =
        G * (rest.prod * A * rest.prodᴴ) * Gᴴ := by
      simp only [List.prod_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rcases ih hrest_unit hrest_supp with hcomm | hbound
    · rw [heq, hcomm]
      by_cases hdisj : Disjoint (opSupport G) (opSupport A)
      · exact .inl (conj_eq_self_of_disjoint_opSupport hGunit hdisj)
      · right
        rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨q₀, hq₀G, hq₀A⟩ := hdisj
        intro m
        have hsub : opSupport (G * A * Gᴴ) ∩ blockFinset block m ⊆
            (opSupport G ∩ blockFinset block m) ∪ (opSupport A ∩ blockFinset block m) := by
          intro q hq
          rw [mem_inter] at hq
          rcases mem_union.mp (opSupport_conj_subset G A hq.1) with h1 | h2
          · exact mem_union_left _ (mem_inter.mpr ⟨h1, hq.2⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨h2, hq.2⟩)
        have hlen : r ≤ (G :: rest).length * r := by
          rw [List.length_cons, Nat.add_mul, one_mul]; omega
        by_cases hm : m = m₀
        · subst hm
          have hq₀m : q₀ ∈ blockFinset block m := hAblock hq₀A
          have hinter : 1 ≤ ((opSupport G ∩ blockFinset block m) ∩
              (opSupport A ∩ blockFinset block m)).card :=
            Finset.card_pos.mpr ⟨q₀, mem_inter.mpr ⟨mem_inter.mpr ⟨hq₀G, hq₀m⟩,
              mem_inter.mpr ⟨hq₀A, hq₀m⟩⟩⟩
          have hunion := Finset.card_union_add_card_inter
            (opSupport G ∩ blockFinset block m) (opSupport A ∩ blockFinset block m)
          have hA_le : (opSupport A ∩ blockFinset block m).card ≤ w :=
            (Finset.card_le_card Finset.inter_subset_left).trans hAcard
          have hG_le : (opSupport G ∩ blockFinset block m).card ≤ r := hGsupp m
          have hle1 := Finset.card_le_card hsub
          omega
        · have hAm_empty : opSupport A ∩ blockFinset block m = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro q hq
            rw [mem_inter, mem_blockFinset_iff] at hq
            have hqm₀ := mem_blockFinset_iff.mp (hAblock hq.1)
            exact hm (hq.2.symm.trans hqm₀)
          rw [hAm_empty, Finset.union_empty] at hsub
          calc (opSupport (G * A * Gᴴ) ∩ blockFinset block m).card
              ≤ (opSupport G ∩ blockFinset block m).card := Finset.card_le_card hsub
            _ ≤ r := hGsupp m
            _ ≤ (w - 1) + (G :: rest).length * r := by omega
    · right
      intro m
      rw [heq, List.length_cons]
      have hsub : opSupport (G * (rest.prod * A * rest.prodᴴ) * Gᴴ) ∩ blockFinset block m ⊆
          (opSupport G ∩ blockFinset block m) ∪
            (opSupport (rest.prod * A * rest.prodᴴ) ∩ blockFinset block m) := by
        intro q hq
        rw [mem_inter] at hq
        rcases mem_union.mp (opSupport_conj_subset G _ hq.1) with h1 | h2
        · exact mem_union_left _ (mem_inter.mpr ⟨h1, hq.2⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨h2, hq.2⟩)
      calc (opSupport (G * (rest.prod * A * rest.prodᴴ) * Gᴴ) ∩ blockFinset block m).card
          ≤ ((opSupport G ∩ blockFinset block m) ∪
              (opSupport (rest.prod * A * rest.prodᴴ) ∩ blockFinset block m)).card :=
                Finset.card_le_card hsub
        _ ≤ (opSupport G ∩ blockFinset block m).card +
              (opSupport (rest.prod * A * rest.prodᴴ) ∩ blockFinset block m).card :=
                Finset.card_union_le _ _
        _ ≤ r + ((w - 1) + rest.length * r) := Nat.add_le_add (hGsupp m) (hbound m)
        _ = (w - 1) + (rest.length + 1) * r := by ring

/-- General weight-`w` bound for `h` consecutive gates (`main.tex` line 219): if `opSupport A`
lies inside a single codeblock `m₀` with `|opSupport A| ≤ w` (`1 ≤ w`), then either
`U * A * Uᴴ = A`, or `|opSupport (U A Uᴴ) ∩ H_m| ≤ (w - 1) + h * r` for every codeblock `m`. -/
theorem eq_self_or_card_opSupport_conj_consecutiveCircuit_le {block : Q → β} {h r w : ℕ}
    {m₀ : β} {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hU : IsConsecutiveCircuit block h r U)
    {A : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hAblock : opSupport A ⊆ blockFinset block m₀)
    (hAcard : (opSupport A).card ≤ w) (hw : 1 ≤ w) :
    U * A * Uᴴ = A ∨
      ∀ m : β, (opSupport (U * A * Uᴴ) ∩ blockFinset block m).card ≤ (w - 1) + h * r := by
  obtain ⟨gates, hunit, hsupp, rfl⟩ := hU
  have hres := eq_self_or_card_opSupport_conj_list_consecutive_le
    hAblock hAcard hw (List.ofFn gates)
    (fun G hG ↦ by rw [List.mem_ofFn] at hG; obtain ⟨ℓ, rfl⟩ := hG; exact hunit ℓ)
    (fun G hG m ↦ by rw [List.mem_ofFn] at hG; obtain ⟨ℓ, rfl⟩ := hG; exact hsupp ℓ m)
  rwa [List.length_ofFn] at hres

/-- **Eq. (4)** (`conseutive gate constraint`, `main.tex` lines 186–190): for `h ≥ 1` consecutive
gates each acting on at most `r ≥ 1` qubits per codeblock and any single-qubit `Z` operator `P`,
the support of `U P Uᴴ` in every codeblock `m` has size at most `h * r`. -/
theorem card_opSupport_conj_consecutiveCircuit_le {block : Q → β} {h r : ℕ}
    (hh : 1 ≤ h) (hr : 1 ≤ r)
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hU : IsConsecutiveCircuit block h r U) (j : Q) (m : β) :
    (opSupport (U * (singlePauliZ j).toMatrix * Uᴴ) ∩ blockFinset block m).card ≤ h * r := by
  have hAblock : opSupport (singlePauliZ j).toMatrix ⊆ blockFinset block (block j) := by
    rw [opSupport_pauliOp, singlePauliZ_support]
    intro q hq
    rw [mem_singleton.mp hq, mem_blockFinset_iff]
  have hAcard : (opSupport (singlePauliZ j).toMatrix).card ≤ 1 := by
    rw [opSupport_pauliOp, singlePauliZ_support, Finset.card_singleton]
  rcases eq_self_or_card_opSupport_conj_consecutiveCircuit_le hU hAblock hAcard le_rfl with
    heq | hbound
  · rw [heq, opSupport_pauliOp, singlePauliZ_support]
    have h1 : ({j} ∩ blockFinset block m).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
    have hhr : 1 ≤ h * r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact h1.trans hhr
  · simpa only [Nat.sub_self, zero_add] using hbound m

/-- Refinement noted in `main.tex` line 190: when the first applied gate `U₁` is an $r$-transversal
operation and the subsequent `h` gates each act on at most `r` qubits per codeblock, the
support of `U P Uᴴ` for a single-qubit `Z` operator `P` still satisfies `|δ_m| ≤ (h + 1) * r`. -/
theorem card_opSupport_conj_firstTransversal_consecutive_le {block : Q → β} {h r : ℕ}
    {U₁ U_rest : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hU₁ : IsRTransversal block r U₁)
    (hU_rest : IsConsecutiveCircuit block h r U_rest) (j : Q) (m : β) :
    (opSupport ((U_rest * U₁) * (singlePauliZ j).toMatrix * (U_rest * U₁)ᴴ) ∩
      blockFinset block m).card ≤ (h + 1) * r := by
  obtain ⟨gates, -, hsupp, rfl⟩ := hU_rest
  have heq : ((List.ofFn gates).prod * U₁) * (singlePauliZ j).toMatrix *
      ((List.ofFn gates).prod * U₁)ᴴ =
      (List.ofFn gates).prod * (U₁ * (singlePauliZ j).toMatrix * U₁ᴴ) *
        (List.ofFn gates).prodᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq]
  have h1 := card_opSupport_conj_list_consecutive_step (U₁ * (singlePauliZ j).toMatrix * U₁ᴴ)
    (List.ofFn gates)
    (fun G hG m' ↦ by rw [List.mem_ofFn] at hG; obtain ⟨ℓ, rfl⟩ := hG; exact hsupp ℓ m') m
  rw [List.length_ofFn] at h1
  have h2 := card_opSupport_conj_rTransversal_le hU₁ j m
  calc (opSupport ((List.ofFn gates).prod * (U₁ * (singlePauliZ j).toMatrix * U₁ᴴ) *
          (List.ofFn gates).prodᴴ) ∩ blockFinset block m).card
      ≤ (opSupport (U₁ * (singlePauliZ j).toMatrix * U₁ᴴ) ∩ blockFinset block m).card + h * r := h1
    _ ≤ r + h * r := Nat.add_le_add_right h2 (h * r)
    _ = (h + 1) * r := by ring

end CircuitsNoFintypeBeta

section TransversalLayers

variable {Q β : Type*} [Fintype Q] [DecidableEq Q] [Fintype β] [DecidableEq β]

private lemma card_opSupport_conj_list_rTransversal_le {block : Q → β} {r : ℕ}
    (A : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) :
    ∀ (l : List (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)),
      (∀ M ∈ l, IsRTransversal block r M) → l ≠ [] →
      ∀ m : β,
        (opSupport (l.prod * A * l.prodᴴ) ∩ blockFinset block m).card ≤
          (opSupport A).card * (Fintype.card β) ^ (l.length - 1) * r ^ l.length
  | [], _, hne, _ => (hne rfl).elim
  | [M], hM, _, m => by
    simp only [List.prod_cons, List.prod_nil, List.length_singleton,
      Nat.sub_self, pow_zero, mul_one, pow_one]
    exact card_opSupport_conj_rTransversal_step (hM M (by simp)) A m
  | M :: N :: rest, hM, _, m => by
    have hM0 : IsRTransversal block r M := hM M (by simp)
    have htail : ∀ K ∈ (N :: rest), IsRTransversal block r K :=
      fun K hK ↦ hM K (List.mem_cons_of_mem M hK)
    have ih := card_opSupport_conj_list_rTransversal_le A (N :: rest) htail (List.cons_ne_nil _ _)
    let B := (N :: rest).prod * A * (N :: rest).prodᴴ
    have heq : (M :: N :: rest).prod * A * (M :: N :: rest).prodᴴ = M * B * Mᴴ := by
      simp only [List.prod_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc, B]
    rw [heq]
    have hstep := card_opSupport_conj_rTransversal_step hM0 B m
    have hsum : (opSupport B).card ≤
        Fintype.card β * ((opSupport A).card * (Fintype.card β) ^ ((N :: rest).length - 1) *
          r ^ (N :: rest).length) := by
      rw [card_eq_sum_card_inter_blockFinset block (opSupport B)]
      calc ∑ m' : β, (opSupport B ∩ blockFinset block m').card
          ≤ ∑ _m' : β, ((opSupport A).card * (Fintype.card β) ^ ((N :: rest).length - 1) *
              r ^ (N :: rest).length) := Finset.sum_le_sum fun m' _ ↦ ih m'
        _ = Fintype.card β * _ := by simp
    have hlen : (M :: N :: rest).length = (N :: rest).length + 1 := rfl
    have hlen_pos : 1 ≤ (N :: rest).length := by simp
    calc (opSupport (M * B * Mᴴ) ∩ blockFinset block m).card
        ≤ (opSupport B).card * r := hstep
      _ ≤ (Fintype.card β * ((opSupport A).card * (Fintype.card β) ^ ((N :: rest).length - 1) *
            r ^ (N :: rest).length)) * r := Nat.mul_le_mul_right r hsum
      _ = (opSupport A).card * (Fintype.card β) ^ ((M :: N :: rest).length - 1) *
            r ^ (M :: N :: rest).length := by
          rw [hlen, Nat.add_sub_cancel, pow_succ (a := r)]
          have hpow : (Fintype.card β) ^ (N :: rest).length =
              Fintype.card β * (Fintype.card β) ^ ((N :: rest).length - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hlen_pos, pow_succ, mul_comm]
          rw [hpow]; ring

/-- General weight-`w` support bound for `h ≥ 1` layers of $r$-transversal operations
(`main.tex` line 219): if `|(opSupport A)| ≤ w`, then in every codeblock `m`,
`|opSupport (U A Uᴴ) ∩ H_m| ≤ w * c^(h-1) * r^h`. -/
theorem card_opSupport_conj_transversalCircuit_le_of_card_le {block : Q → β} {h r w : ℕ}
    (hh : 1 ≤ h) {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hU : IsTransversalCircuit block h r U)
    {A : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (hA : (opSupport A).card ≤ w) (m : β) :
    (opSupport (U * A * Uᴴ) ∩ blockFinset block m).card ≤
      w * (Fintype.card β) ^ (h - 1) * r ^ h := by
  obtain ⟨layers, hlayers, rfl⟩ := hU
  have hne : List.ofFn layers ≠ [] := by
    intro hemp
    have hlen := congrArg List.length hemp
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  have hmem : ∀ M ∈ List.ofFn layers, IsRTransversal block r M := by
    intro M hM
    rw [List.mem_ofFn] at hM
    obtain ⟨ℓ, rfl⟩ := hM
    exact hlayers ℓ
  have hbound := card_opSupport_conj_list_rTransversal_le A (List.ofFn layers) hmem hne m
  rw [List.length_ofFn] at hbound
  exact hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA))

/-- **Eq. (3)** (`main.tex` lines 173–180): for `h` layers of $r$-transversal operations on `c`
codeblocks and any single-qubit `Z` operator `P`, the support of `U P Uᴴ` in each codeblock `m`
satisfies `|δ_m| ≤ c^(h-1) * r^h`. -/
theorem card_opSupport_conj_transversalCircuit_le {block : Q → β} {h r : ℕ}
    {U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hU : IsTransversalCircuit block h r U) (j : Q) (m : β) :
    (opSupport (U * (singlePauliZ j).toMatrix * Uᴴ) ∩ blockFinset block m).card ≤
      (Fintype.card β) ^ (h - 1) * r ^ h := by
  by_cases hh : h = 0
  · subst hh
    obtain ⟨layers, -, rfl⟩ := hU
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mul, Matrix.conjTranspose_one,
      opSupport_pauliOp, singlePauliZ_support, Nat.zero_sub, pow_zero, mul_one]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
  · have h1 := card_opSupport_conj_transversalCircuit_le_of_card_le (Nat.one_le_iff_ne_zero.mpr hh)
      hU (A := (singlePauliZ j).toMatrix)
      (by rw [opSupport_pauliOp, singlePauliZ_support, Finset.card_singleton]) m
    simpa only [one_mul] using h1

end TransversalLayers

end Papers.arxiv_2507_05408
