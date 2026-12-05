module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Nelson, Joel Rajakumar, Michael J.
   Gullans, "Non-Clifford Gates are Required for Long-Term Memory", arXiv:2510.08451,
   https://arxiv.org/abs/2510.08451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pauli Group, Phaseless Pauli Basis, and Clifford Group

This file formalizes Section 2.1 of Nelson–Rajakumar–Gullans, *Non-Clifford Gates are Required for
Long-Term Memory* (`arXiv:2510.08451`), building directly on `Cslib.Quantum.pauliString`,
`Cslib.Quantum.pauliX`, and `Cslib.Quantum.pauliZ`.

## Main definitions

* `Papers.arxiv_2510_08451.QubitBasis`: computational basis `Fin n → Bool` of `n` qubits.
* `Papers.arxiv_2510_08451.PhaselessPauli`: elements of the phaseless Pauli set
  $\hat{\mathsf{P}}_n = \{I, X, Y, Z\}^{\otimes n}$, represented by `x` and `z` bitstrings,
  together with `support`, `weight`, `clearQubit`, and Hermitian matrix representation `toMatrix`.
* `Papers.arxiv_2510_08451.PauliGroupElement` and `pauliGroupSet`: the $n$-qubit Pauli group
  $\mathsf{P}_n = \{1, i, -1, -i\} \times \hat{\mathsf{P}}_n$.
* `Papers.arxiv_2510_08451.IsClifford`: the $n$-qubit Clifford group
  $\mathsf{C}_n = \{U \in \mathsf{U}(2^n) : \forall P \in \mathsf{P}_n, U P U^\dagger \in
  \mathsf{P}_n\}$.

## Main results

* `PhaselessPauli.toMatrix_apply_eq_prod`: tensor-product factorization of `s.toMatrix`.
* `PhaselessPauli.isHermitian_toMatrix`, `PhaselessPauli.toMatrix_mul_self`,
  `PhaselessPauli.trace_toMatrix_mul`: Hermiticity, involution, and Hilbert–Schmidt orthogonality.
* `pauli_expansion` and `eq_iff_forall_trace_mul_pauli`: completeness and uniqueness of the
  Pauli basis expansion.
* `IsClifford.conjTranspose` and `IsClifford.exists_conj_pauli`: the adjoint of a Clifford gate is
  a Clifford gate, and Clifford conjugation acts bijectively on phaseless Paulis up to phase.
* `two_mul_card_filter_weight_lt_two_mul_le`: counting bound on phaseless Paulis of weight
  `< 2 w`.
-/

public section

namespace Papers.arxiv_2510_08451

open Matrix Finset Cslib.Quantum Cslib.BitString

/-- Computational basis of `n` qubits (`Fin n → Bool`). -/
abbrev QubitBasis (n : ℕ) : Type := Fin n → Bool

private theorem bool_zero_eq_false : (0 : Bool) = false := rfl

private theorem bool_add_eq_xor (a b : Bool) : a + b = xor a b := rfl

private theorem bool_mul_eq_and (a b : Bool) : a * b = (a && b) := rfl

/-! ### Single-qubit Pauli matrices -/

/-- The single-qubit Pauli-Y matrix `Y = i X Z`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Complex.I • (pauliX * pauliZ)

/-- Single-qubit Pauli matrix indexed by `(a, b) : Bool × Bool`:
`(false, false) ↦ I`, `(true, false) ↦ X`, `(false, true) ↦ Z`, `(true, true) ↦ Y`. -/
noncomputable def pauli1 (a b : Bool) : Matrix Bool Bool ℂ :=
  match a, b with
  | false, false => 1
  | true, false => pauliX
  | false, true => pauliZ
  | true, true => pauliY

/-- `pauli1 false false = 1`. -/
@[simp] theorem pauli1_false_false : pauli1 false false = 1 := by rfl

/-- `pauli1 true false = pauliX`. -/
@[simp] theorem pauli1_true_false : pauli1 true false = pauliX := by rfl

/-- `pauli1 false true = pauliZ`. -/
@[simp] theorem pauli1_false_true : pauli1 false true = pauliZ := by rfl

/-- `pauli1 true true = pauliY`. -/
@[simp] theorem pauli1_true_true : pauli1 true true = pauliY := by rfl

/-- Entrywise formula for `pauliY`. -/
theorem pauliY_apply (u v : Bool) :
    pauliY u v = if v = !u then (if v then -Complex.I else Complex.I) else 0 := by
  rw [pauliY, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_bool]
  cases u <;> cases v <;> simp [pauliX_apply, pauliZ_apply]

/-- Entrywise formula for `pauli1`. -/
theorem pauli1_apply (a b u v : Bool) :
    pauli1 a b u v =
      if v = u + a then
        (if a && b then Complex.I else 1) * (if b then (signVal v : ℂ) else 1)
      else 0 := by
  cases a <;> cases b <;> cases u <;> cases v <;>
    simp [pauli1, pauliX_apply, pauliZ_apply, pauliY_apply, signVal_false, signVal_true,
      bool_add_eq_xor]

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext u v
  cases u <;> cases v <;> simp [Matrix.conjTranspose_apply, pauliY_apply]

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauli1_isHermitian (a b : Bool) : (pauli1 a b).IsHermitian := by
  cases a <;> cases b
  · exact Matrix.isHermitian_one
  · exact pauliZ_isHermitian
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian

/-- `pauliY * pauliY = 1`. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases u <;> cases v <;> simp [pauliY_apply]

/-- Every single-qubit Pauli matrix squares to `1`. -/
theorem pauli1_mul_self (a b : Bool) : pauli1 a b * pauli1 a b = 1 := by
  cases a <;> cases b
  · simp [pauli1]
  · exact pauliZ_mul_self
  · exact pauliX_mul_self
  · exact pauliY_mul_self

/-- Trace of `pauli1 a b`: equals `2` for `I` and `0` for `X, Y, Z`. -/
theorem trace_pauli1 (a b : Bool) :
    (pauli1 a b).trace = if a = false ∧ b = false then 2 else 0 := by
  rw [Matrix.trace, Fintype.sum_bool]
  cases a <;> cases b <;>
    simp [pauli1, Matrix.diag_apply, pauliX_apply, pauliZ_apply, pauliY_apply]
  norm_num

/-- Trace of `pauliX` is `0`. -/
@[simp] theorem trace_pauliX : pauliX.trace = 0 := by
  simpa [pauli1] using trace_pauli1 true false

/-- Trace of `pauliY` is `0`. -/
@[simp] theorem trace_pauliY : pauliY.trace = 0 := by
  simpa [pauli1] using trace_pauli1 true true

/-- Trace of `pauliZ` is `0`. -/
@[simp] theorem trace_pauliZ : pauliZ.trace = 0 := by
  simpa [pauli1] using trace_pauli1 false true

/-- Product of `pauliX` and `pauliY` is `i Z`. -/
theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  rw [pauliY, Matrix.mul_smul, ← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul]

/-- Product of `pauliY` and `pauliZ` is `i X`. -/
theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  rw [pauliY, Matrix.smul_mul, Matrix.mul_assoc, pauliZ_mul_self, Matrix.mul_one]

/-- Product of `pauliZ` and `pauliY` is `-i X`. -/
theorem pauliZ_mul_pauliY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  rw [pauliY, Matrix.mul_smul, ← Matrix.mul_assoc, pauliZ_mul_pauliX, Matrix.neg_mul,
    Matrix.mul_assoc, pauliZ_mul_self, Matrix.mul_one, smul_neg, neg_smul]

/-- Product of `pauliY` and `pauliX` is `-i Z`. -/
theorem pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  rw [pauliY, Matrix.smul_mul, Matrix.mul_assoc, pauliZ_mul_pauliX, Matrix.mul_neg,
    ← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul, smul_neg, neg_smul]

/-- Product of `pauliX` and `pauliZ` is `-i Y`. -/
theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  rw [pauliY, smul_smul]
  simp

/-- Orthogonality of single-qubit Pauli matrices: `Tr(P_{a,b} P_{a',b'}) = 2 δ_{(a,b),(a',b')}`. -/
theorem trace_pauli1_mul (a b a' b' : Bool) :
    (pauli1 a b * pauli1 a' b').trace = if a = a' ∧ b = b' then 2 else 0 := by
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [pauli1, pauliX_mul_self, pauliY_mul_self, pauliZ_mul_self,
      pauliX_mul_pauliY, pauliY_mul_pauliX, pauliY_mul_pauliZ, pauliZ_mul_pauliY,
      pauliX_mul_pauliZ, pauliZ_mul_pauliX, Matrix.trace_one]

/-! ### Phaseless n-qubit Pauli operators -/

/-- A phaseless $n$-qubit Pauli operator in $\hat{\mathsf{P}}_n = \{I, X, Y, Z\}^{\otimes n}$,
represented by its `X`-support bitstring `x` and `Z`-support bitstring `z`. -/
@[ext] structure PhaselessPauli (n : ℕ) where
  /-- Qubits carrying an `X` (or `Y`) factor. -/
  x : Fin n → Bool
  /-- Qubits carrying a `Z` (or `Y`) factor. -/
  z : Fin n → Bool
deriving DecidableEq

namespace PhaselessPauli

variable {n : ℕ}

/-- The identity Pauli operator `I^{\otimes n}`. -/
instance instOne : One (PhaselessPauli n) where
  one := ⟨0, 0⟩

@[simp] theorem one_x : (1 : PhaselessPauli n).x = 0 := rfl

@[simp] theorem one_z : (1 : PhaselessPauli n).z = 0 := rfl

/-- Equivalence between `PhaselessPauli n` and `(Fin n → Bool) × (Fin n → Bool)`. -/
def equivProd : PhaselessPauli n ≃ (Fin n → Bool) × (Fin n → Bool) where
  toFun s := (s.x, s.z)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype (PhaselessPauli n) :=
  Fintype.ofEquiv _ equivProd.symm

/-- Number of phaseless $n$-qubit Pauli operators is `4^n`. -/
theorem card : Fintype.card (PhaselessPauli n) = 4 ^ n := by
  rw [Fintype.card_congr (equivProd (n := n)), Fintype.card_prod, Fintype.card_pi]
  simp only [Fintype.card_bool, prod_const, card_univ, Fintype.card_fin]
  rw [← mul_pow]
  norm_num

/-- Number of qubits on which `s` acts as `Y` (both `x` and `z` bits set). -/
def yCount (s : PhaselessPauli n) : ℕ :=
  (Finset.univ.filter fun q : Fin n ↦ s.x q && s.z q).card

/-- Set of non-identity qubits of `s`. -/
def support (s : PhaselessPauli n) : Finset (Fin n) :=
  Finset.univ.filter fun q : Fin n ↦ s.x q || s.z q

/-- Pauli weight $|s|$: the number of non-identity qubits of `s`. -/
def weight (s : PhaselessPauli n) : ℕ :=
  s.support.card

/-- `s.weight` equals `s.support.card`. -/
theorem weight_eq_card_support (s : PhaselessPauli n) : s.weight = s.support.card := by rfl

/-- Membership in `s.support`. -/
theorem mem_support_iff (s : PhaselessPauli n) (q : Fin n) :
    q ∈ s.support ↔ s.x q = true ∨ s.z q = true := by
  simp [support]

/-- `s.weight = 0` if and only if `s = 1`. -/
theorem weight_eq_zero_iff (s : PhaselessPauli n) : s.weight = 0 ↔ s = 1 := by
  rw [weight, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    ext q
    · have hq := h q
      rw [mem_support_iff, not_or] at hq
      exact Bool.eq_false_iff.mpr hq.1
    · have hq := h q
      rw [mem_support_iff, not_or] at hq
      exact Bool.eq_false_iff.mpr hq.2
  · rintro rfl q
    rw [mem_support_iff]
    simp [bool_zero_eq_false]

/-- Weight of the identity Pauli is `0`. -/
@[simp] theorem weight_one : (1 : PhaselessPauli n).weight = 0 :=
  (weight_eq_zero_iff 1).mpr rfl

/-- Support of the identity Pauli is empty. -/
@[simp] theorem support_one : (1 : PhaselessPauli n).support = ∅ := by
  rw [← Finset.card_eq_zero]
  exact weight_one

/-- Weight of any $n$-qubit Pauli is at most `n`. -/
theorem weight_le (s : PhaselessPauli n) : s.weight ≤ n := by
  simpa [weight] using Finset.card_le_univ s.support

/-- Replace the Pauli factor at qubit `q` by the identity `I`. -/
def clearQubit (s : PhaselessPauli n) (q : Fin n) : PhaselessPauli n where
  x := Function.update s.x q false
  z := Function.update s.z q false

@[simp] theorem clearQubit_x (s : PhaselessPauli n) (q j : Fin n) :
    (s.clearQubit q).x j = if j = q then false else s.x j := by
  simp [clearQubit, Function.update_apply]

@[simp] theorem clearQubit_z (s : PhaselessPauli n) (q j : Fin n) :
    (s.clearQubit q).z j = if j = q then false else s.z j := by
  simp [clearQubit, Function.update_apply]

/-- Clearing a qubit on `1` yields `1`. -/
@[simp] theorem clearQubit_one (q : Fin n) : (1 : PhaselessPauli n).clearQubit q = 1 := by
  ext j <;> simp [bool_zero_eq_false]

/-- Clearing a qubit outside `s.support` leaves `s` unchanged. -/
theorem clearQubit_of_notMem_support {s : PhaselessPauli n} {q : Fin n} (hq : q ∉ s.support) :
    s.clearQubit q = s := by
  rw [mem_support_iff, not_or] at hq
  ext j
  · by_cases h : j = q
    · subst h
      simp [Bool.eq_false_iff.mpr hq.1]
    · simp [h]
  · by_cases h : j = q
    · subst h
      simp [Bool.eq_false_iff.mpr hq.2]
    · simp [h]

/-- The Hermitian $2^n \times 2^n$ matrix representation of `s ∈ P̂_n`, built on
`Cslib.Quantum.pauliString` with the `Y = i X Z` phase correction. -/
noncomputable def toMatrix (s : PhaselessPauli n) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  (Complex.I ^ s.yCount) • Cslib.Quantum.pauliString s.x s.z

private theorem signVal_dotProduct_eq_prod (b z : Fin n → Bool) :
    (signVal (b ⬝ᵥ z) : ℂ) = ∏ j : Fin n, if b j then (signVal (z j) : ℂ) else 1 := by
  have h1 : ∀ (S : Finset (Fin n)),
      (signVal (∑ j ∈ S, b j * z j) : ℂ) =
        ∏ j ∈ S, if b j then (signVal (z j) : ℂ) else 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp [bool_zero_eq_false, signVal_false]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hadd : ∀ u v : Bool, signVal (u + v) = signVal u * signVal v := fun u v ↦ by
        cases u <;> cases v <;> simp [bool_add_eq_xor, signVal_false, signVal_true]
      rw [hadd, Complex.ofReal_mul, ih]
      congr 1
      cases hb : b a <;> cases hz : z a <;>
        simp [bool_mul_eq_and, signVal_false, signVal_true]
  simpa [dotProduct] using h1 Finset.univ

private theorem signVal_dotProduct_eq_neg_one_pow (a b : Fin n → Bool) :
    (signVal (a ⬝ᵥ b) : ℂ) =
      (-1 : ℂ) ^ (Finset.univ.filter fun q : Fin n ↦ a q && b q).card := by
  rw [signVal_dotProduct_eq_prod]
  have hterm : ∀ j : Fin n,
      (if a j then (signVal (b j) : ℂ) else 1) =
        if a j && b j then (-1 : ℂ) else 1 := by
    intro j
    cases a j <;> cases b j <;> simp [signVal_false, signVal_true]
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- Entrywise tensor-product factorization of `s.toMatrix`. -/
theorem toMatrix_apply_eq_prod (s : PhaselessPauli n) (u v : QubitBasis n) :
    s.toMatrix u v = ∏ j : Fin n, pauli1 (s.x j) (s.z j) (u j) (v j) := by
  rw [toMatrix, Matrix.smul_apply, pauliString_apply, smul_eq_mul]
  by_cases h : v = u + s.x
  · simp only [h, ite_true]
    have hterm : ∀ j : Fin n,
        pauli1 (s.x j) (s.z j) (u j) ((u + s.x) j) =
          (if s.x j && s.z j then Complex.I else 1) *
            (if s.z j then (signVal ((u + s.x) j) : ℂ) else 1) := by
      intro j
      rw [pauli1_apply]
      simp only [Pi.add_apply, ite_true]
    simp_rw [hterm, Finset.prod_mul_distrib]
    rw [signVal_dotProduct_eq_prod]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, yCount]
  · simp only [h, ite_false, mul_zero]
    have hex : ∃ j : Fin n, v j ≠ u j + s.x j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [pauli1_apply]
    simp only [hj₀, ite_false]

/-- `1.toMatrix = 1`. -/
@[simp] theorem toMatrix_one : (1 : PhaselessPauli n).toMatrix = 1 := by
  ext u v
  rw [toMatrix_apply_eq_prod, Matrix.one_apply]
  by_cases h : u = v
  · subst h
    simp [pauli1]
  · simp only [h, ite_false]
    have hex : ∃ j : Fin n, u j ≠ v j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [pauli1, hj₀])

/-- Every phaseless Pauli matrix is Hermitian. -/
theorem isHermitian_toMatrix (s : PhaselessPauli n) : s.toMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, toMatrix, conjTranspose_smul, pauliString, conjTranspose_mul,
    (pauliXPow_isHermitian s.x).eq, (pauliZPow_isHermitian s.z).eq, pauliZPow_mul_pauliXPow,
    smul_smul, star_pow, Complex.star_def, Complex.conj_I, neg_pow,
    signVal_dotProduct_eq_neg_one_pow, yCount]
  have hmul : (-1 : ℂ) ^ (Finset.univ.filter fun q : Fin n ↦ s.x q && s.z q).card *
      Complex.I ^ (Finset.univ.filter fun q : Fin n ↦ s.x q && s.z q).card *
      (-1 : ℂ) ^ (Finset.univ.filter fun q : Fin n ↦ s.x q && s.z q).card =
      Complex.I ^ (Finset.univ.filter fun q : Fin n ↦ s.x q && s.z q).card := by
    rw [mul_right_comm, ← mul_pow]
    simp
  rw [hmul]

/-- Every phaseless Pauli matrix is unitary. -/
theorem toMatrix_mem_unitaryGroup (s : PhaselessPauli n) :
    s.toMatrix ∈ Matrix.unitaryGroup (QubitBasis n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, toMatrix, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hphase : star (Complex.I ^ s.yCount) * Complex.I ^ s.yCount = 1 := by
    rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
    simp
  rw [hphase, one_smul]
  simpa only [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff').mp (pauliString_mem_unitaryGroup s.x s.z)

/-- Every phaseless Pauli matrix squares to `1`. -/
theorem toMatrix_mul_self (s : PhaselessPauli n) : s.toMatrix * s.toMatrix = 1 := by
  have hU := (Matrix.mem_unitaryGroup_iff').mp s.toMatrix_mem_unitaryGroup
  rw [Matrix.star_eq_conjTranspose, s.isHermitian_toMatrix.eq] at hU
  exact hU

/-- Every phaseless Pauli matrix is nonzero. -/
theorem toMatrix_ne_zero (s : PhaselessPauli n) : s.toMatrix ≠ 0 := by
  intro h0
  have h1 := s.toMatrix_mul_self
  rw [h0, Matrix.zero_mul] at h1
  exact zero_ne_one h1

private theorem I_pow_mod_four (r : ℕ) : (Complex.I : ℂ) ^ (r % 4) = Complex.I ^ r := by
  have hdiv : r = 4 * (r / 4) + r % 4 := (Nat.div_add_mod r 4).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul]
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  rw [h4, one_pow, one_mul]

/-- Product of two phaseless Pauli matrices is a phase multiple of `⟨s.x + t.x, s.z + t.z⟩`. -/
theorem exists_phase_mul_toMatrix (s t : PhaselessPauli n) :
    ∃ k : ZMod 4, s.toMatrix * t.toMatrix =
      (Complex.I ^ k.val) • (⟨s.x + t.x, s.z + t.z⟩ : PhaselessPauli n).toMatrix := by
  have hprod : s.toMatrix * t.toMatrix =
      ((Complex.I ^ s.yCount * Complex.I ^ t.yCount * (signVal (s.z ⬝ᵥ t.x) : ℂ)) *
        (Complex.I ^ (⟨s.x + t.x, s.z + t.z⟩ : PhaselessPauli n).yCount)⁻¹) •
        (⟨s.x + t.x, s.z + t.z⟩ : PhaselessPauli n).toMatrix := by
    rw [toMatrix, toMatrix, toMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    have hps : pauliString s.x s.z * pauliString t.x t.z =
        (signVal (s.z ⬝ᵥ t.x) : ℂ) • pauliString (s.x + t.x) (s.z + t.z) := by
      simp only [pauliString]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow s.z), pauliZPow_mul_pauliXPow,
        Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc (pauliXPow s.x),
        ← Matrix.mul_assoc (pauliXPow s.x), pauliXPow_mul, Matrix.mul_assoc, pauliZPow_mul,
        dotProduct_comm]
    rw [hps, smul_smul]
    have hI : Complex.I ^ (⟨s.x + t.x, s.z + t.z⟩ : PhaselessPauli n).yCount ≠ 0 :=
      pow_ne_zero _ Complex.I_ne_zero
    congr 1
    field_simp [hI]
  set m : ℕ := s.yCount + t.yCount + 2 * (s.z ⬝ᵥ t.x).toNat +
    3 * (⟨s.x + t.x, s.z + t.z⟩ : PhaselessPauli n).yCount
  refine ⟨(m : ZMod 4), ?_⟩
  rw [hprod]
  congr 1
  rw [ZMod.val_natCast, I_pow_mod_four]
  have hsign : (signVal (s.z ⬝ᵥ t.x) : ℂ) = Complex.I ^ (2 * (s.z ⬝ᵥ t.x).toNat) := by
    rw [signVal_eq_neg_one_pow, pow_mul, Complex.I_sq]
    simp
  have hI3 : (Complex.I : ℂ)⁻¹ = Complex.I ^ 3 :=
    inv_eq_of_mul_eq_one_right (by
      calc (Complex.I : ℂ) * Complex.I ^ 3 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num)
  have hinv : (Complex.I ^ (⟨s.x + t.x, s.z + t.z⟩ : PhaselessPauli n).yCount)⁻¹ =
      Complex.I ^ (3 * (⟨s.x + t.x, s.z + t.z⟩ : PhaselessPauli n).yCount) := by
    rw [← inv_pow, hI3, ← pow_mul]
  rw [hsign, hinv]
  simp only [m, pow_add]

private theorem sum_signVal_dotProduct (b : Fin n → Bool) :
    (∑ y : Fin n → Bool, (signVal (b ⬝ᵥ y) : ℂ)) = if b = 0 then (2 ^ n : ℂ) else 0 := by
  by_cases hb : b = 0
  · subst hb
    simp [bool_zero_eq_false, signVal_false]
  · rw [ite_eq_right (fun hc ↦ absurd hc hb)]
    have hex : ∃ j : Fin n, b j = true := by
      by_contra hall
      push Not at hall
      exact hb (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))
    obtain ⟨j₀, hj₀⟩ := hex
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun y ↦ Function.update y j₀ (!y j₀)
    have hflip_inv : ∀ y, flip (flip y) = y := fun y ↦ by
      ext j
      by_cases h : j = j₀
      · subst h; simp [flip]
      · simp [flip, h]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) := ⟨flip, flip, hflip_inv, hflip_inv⟩
    have hneg : ∀ y : Fin n → Bool, (signVal (b ⬝ᵥ e y) : ℂ) = -(signVal (b ⬝ᵥ y) : ℂ) := by
      intro y
      rw [signVal_dotProduct_eq_prod, signVal_dotProduct_eq_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hrest :
          ∏ j ∈ Finset.univ.erase j₀, (if b j then (signVal (e y j) : ℂ) else 1) =
            ∏ j ∈ Finset.univ.erase j₀, (if b j then (signVal (y j) : ℂ) else 1) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        simp [e, flip, hne]
      rw [hrest]
      simp only [hj₀, ite_true]
      have hej : e y j₀ = !y j₀ := by simp [e, flip]
      rw [hej, signVal_not, Complex.ofReal_neg, neg_mul]
    have hsum : (∑ y : Fin n → Bool, (signVal (b ⬝ᵥ y) : ℂ)) =
        -(∑ y : Fin n → Bool, (signVal (b ⬝ᵥ y) : ℂ)) := by
      calc ∑ y, (signVal (b ⬝ᵥ y) : ℂ)
          = ∑ y, (signVal (b ⬝ᵥ e y) : ℂ) := (Equiv.sum_comp e _).symm
        _ = ∑ y, -(signVal (b ⬝ᵥ y) : ℂ) := Finset.sum_congr rfl fun y _ ↦ hneg y
        _ = -(∑ y, (signVal (b ⬝ᵥ y) : ℂ)) :=
            Finset.sum_neg_distrib (f := fun y ↦ (signVal (b ⬝ᵥ y) : ℂ))
    have h2 : (2 : ℂ) * (∑ y : Fin n → Bool, (signVal (b ⬝ᵥ y) : ℂ)) = 0 := by
      linear_combination hsum
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Trace of a phaseless Pauli matrix: `2^n` for `I^{\otimes n}` and `0` otherwise. -/
theorem trace_toMatrix (s : PhaselessPauli n) :
    s.toMatrix.trace = if s = 1 then (2 ^ n : ℂ) else 0 := by
  by_cases hs : s = 1
  · subst hs
    simp only [ite_true, toMatrix_one, Matrix.trace_one, Fintype.card_pi]
    simp
  · simp only [hs, ite_false]
    rw [toMatrix, trace_smul, smul_eq_mul, Matrix.trace]
    have htr : (∑ y : QubitBasis n, Matrix.diag (pauliString s.x s.z) y) = 0 := by
      by_cases hx : s.x = 0
      · have hz : s.z ≠ 0 := fun hz ↦ hs (PhaselessPauli.ext hx hz)
        simp only [Matrix.diag_apply, pauliString_apply, hx, add_zero, ite_true]
        rw [sum_signVal_dotProduct]
        simp only [hz, ite_false]
      · refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp only [Matrix.diag_apply, pauliString_apply]
        rw [ite_eq_right]
        intro h
        have h0 : s.x = 0 := by
          have := congrArg (fun v ↦ y + v) h
          simp [Cslib.BitString.add_self, Cslib.BitString.add_cancel_left] at this
          exact this.symm
        exact absurd h0 hx
    rw [htr, mul_zero]

/-- Hilbert–Schmidt orthogonality of phaseless Pauli matrices. -/
theorem trace_toMatrix_mul (s t : PhaselessPauli n) :
    (s.toMatrix * t.toMatrix).trace = if s = t then (2 ^ n : ℂ) else 0 := by
  by_cases hst : s = t
  · subst hst
    simp only [ite_true, toMatrix_mul_self, Matrix.trace_one, Fintype.card_pi]
    simp
  · simp only [hst, ite_false]
    obtain ⟨k, hk⟩ := exists_phase_mul_toMatrix s t
    rw [hk, trace_smul, smul_eq_mul, trace_toMatrix]
    have hne : (⟨s.x + t.x, s.z + t.z⟩ : PhaselessPauli n) ≠ 1 := by
      intro h1
      apply hst
      ext q
      · have hx := congrFun (congrArg PhaselessPauli.x h1) q
        simp only [one_x, Pi.zero_apply, Pi.add_apply, bool_zero_eq_false, bool_add_eq_xor] at hx
        cases h1x : s.x q <;> cases h2x : t.x q <;> simp_all
      · have hz := congrFun (congrArg PhaselessPauli.z h1) q
        simp only [one_z, Pi.zero_apply, Pi.add_apply, bool_zero_eq_false, bool_add_eq_xor] at hz
        cases h1z : s.z q <;> cases h2z : t.z q <;> simp_all
    simp only [hne, ite_false, mul_zero]

/-- `PhaselessPauli.toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (n := n)) := by
  intro s t h
  by_contra hne
  have h1 : (s.toMatrix * s.toMatrix).trace = (t.toMatrix * s.toMatrix).trace := by rw [h]
  rw [trace_toMatrix_mul, trace_toMatrix_mul] at h1
  simp only [ite_true, Ne.symm hne, ite_false] at h1
  exact pow_ne_zero n (by norm_num) h1

end PhaselessPauli

/-- **Pauli basis expansion**: every `2^n × 2^n` complex matrix decomposes uniquely in the
phaseless Pauli basis as `M = 2⁻ⁿ ∑_s Tr(M P_s) P_s`. -/
theorem pauli_expansion {n : ℕ} (M : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    M = ((2 ^ n : ℂ)⁻¹) •
      ∑ s : PhaselessPauli n, (M * s.toMatrix).trace • s.toMatrix := by
  ext u v
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hsum :
      (∑ s : PhaselessPauli n, ((M * s.toMatrix).trace • s.toMatrix) u v) =
        (2 ^ n : ℂ) * M u v := by
    have h1 : ∀ s : PhaselessPauli n,
        ((M * s.toMatrix).trace • s.toMatrix) u v =
          ∑ x : QubitBasis n, ∑ y : QubitBasis n,
            M x y * (s.toMatrix y x * s.toMatrix u v) := by
      intro s
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.trace]
      simp_rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : ∀ x : QubitBasis n,
        (∑ s : PhaselessPauli n, ∑ y : QubitBasis n,
          M x y * (s.toMatrix y x * s.toMatrix u v)) =
        ∑ y : QubitBasis n, ∑ s : PhaselessPauli n,
          M x y * (s.toMatrix y x * s.toMatrix u v) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    have hkernel : ∀ x y : QubitBasis n,
        (∑ s : PhaselessPauli n, M x y * (s.toMatrix y x * s.toMatrix u v)) =
          if x = u ∧ y = v then (2 ^ n : ℂ) * M u v else 0 := by
      intro x y
      rw [← Finset.mul_sum]
      have hinner :
          (∑ s : PhaselessPauli n, s.toMatrix y x * s.toMatrix u v) =
            if x = u ∧ y = v then (2 ^ n : ℂ) else 0 := by
        have hstep : ∀ s : PhaselessPauli n,
            s.toMatrix y x * s.toMatrix u v =
              star (pauliString s.x s.z x y) * pauliString s.x s.z u v := by
          intro s
          have hh : s.toMatrix y x =
              star (Complex.I ^ s.yCount) * star (pauliString s.x s.z x y) := by
            have h0 := congrFun (congrFun s.isHermitian_toMatrix.eq y) x
            rw [← h0, Matrix.conjTranspose_apply, PhaselessPauli.toMatrix, Matrix.smul_apply,
              smul_eq_mul, star_mul']
          rw [hh, PhaselessPauli.toMatrix, Matrix.smul_apply, smul_eq_mul]
          have hphase : star (Complex.I ^ s.yCount) * Complex.I ^ s.yCount = 1 := by
            rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
            simp
          calc star (Complex.I ^ s.yCount) * star (pauliString s.x s.z x y) *
                (Complex.I ^ s.yCount * pauliString s.x s.z u v)
              = (star (Complex.I ^ s.yCount) * Complex.I ^ s.yCount) *
                (star (pauliString s.x s.z x y) * pauliString s.x s.z u v) := by ring
            _ = star (pauliString s.x s.z x y) * pauliString s.x s.z u v := by
                rw [hphase, one_mul]
        simp_rw [hstep]
        rw [Fintype.sum_equiv (PhaselessPauli.equivProd (n := n))
          (fun s ↦ star (pauliString s.x s.z x y) * pauliString s.x s.z u v)
          (fun p ↦ star (pauliString p.1 p.2 x y) * pauliString p.1 p.2 u v) (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type]
        have hpair : ∀ a : Fin n → Bool,
            (∑ b : Fin n → Bool,
              star (pauliString a b x y) * pauliString a b u v) =
              if y = x + a ∧ v = u + a then
                if y + v = 0 then (2 ^ n : ℂ) else 0
              else 0 := by
          intro a
          by_cases h1 : y = x + a ∧ v = u + a
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
            have hterm : ∀ b : Fin n → Bool,
                star (pauliString a b x y) * pauliString a b u v =
                  (signVal ((y + v) ⬝ᵥ b) : ℂ) := by
              intro b
              rw [pauliString_apply, pauliString_apply,
                ite_eq_left_of_eq_true _ _ (eq_true h1.1),
                ite_eq_left_of_eq_true _ _ (eq_true h1.2),
                Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
              have hdot : signVal (b ⬝ᵥ y) * signVal (b ⬝ᵥ v) = signVal ((y + v) ⬝ᵥ b) := by
                rw [dotProduct_comm b y, dotProduct_comm b v, add_dotProduct]
                cases (y ⬝ᵥ b) <;> cases (v ⬝ᵥ b) <;>
                  simp [bool_add_eq_xor, signVal_false, signVal_true]
              rw [hdot]
            simp_rw [hterm]
            exact PhaselessPauli.sum_signVal_dotProduct (y + v)
          · simp only [h1, ite_false]
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            rw [pauliString_apply, pauliString_apply]
            by_cases hy : y = x + a
            · have hv : v ≠ u + a := fun hv ↦ h1 ⟨hy, hv⟩
              simp [hv]
            · simp [hy]
        simp_rw [hpair]
        rw [Finset.sum_eq_single (x + y)]
        · by_cases hcond : x = u ∧ y = v
          · rcases hcond with ⟨rfl, rfl⟩
            have hxy : x + (x + y) = y := Cslib.BitString.add_cancel_left x y
            simp only [hxy, Cslib.BitString.add_self, and_self, ite_true]
          · simp only [hcond, ite_false]
            split_ifs with h1 h2
            · exfalso
              have hy_eq_v : y = v := by
                have := congrArg (fun w ↦ y + w) h2
                simpa [Cslib.BitString.add_self, Cslib.BitString.add_cancel_left] using this.symm
              subst hy_eq_v
              have hx_eq_u : x = u := by
                have h2' : y = u + x + y := by simpa [add_assoc] using h1.2
                have h3 : 0 = u + x := by
                  have := congrArg (fun w ↦ w + y) h2'
                  simpa [Cslib.BitString.add_self, Cslib.BitString.add_cancel_right] using this
                have h4 := congrArg (fun w ↦ u + w) h3
                simpa [Cslib.BitString.add_cancel_left] using h4.symm
              exact hcond ⟨hx_eq_u, rfl⟩
            · rfl
            · rfl
        · intro a _ hne
          rw [ite_eq_right]
          intro h1
          apply hne
          have := congrArg (fun w ↦ x + w) h1.1
          simpa [Cslib.BitString.add_cancel_left] using this.symm
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hinner]
      split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl⟩
        ring
      · simp
    simp_rw [hkernel]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ by simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]

/-- Two `2^n × 2^n` matrices are equal if and only if they have the same Hilbert–Schmidt inner
products with all phaseless Pauli operators (`main.tex:409-410`). -/
theorem eq_iff_forall_trace_mul_pauli {n : ℕ}
    (A B : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    A = B ↔ ∀ s : PhaselessPauli n, (A * s.toMatrix).trace = (B * s.toMatrix).trace := by
  constructor
  · rintro rfl _; rfl
  · intro h
    rw [pauli_expansion A, pauli_expansion B]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by rw [h s]

/-! ### Full Pauli group $\mathsf{P}_n$ and Clifford group $\mathsf{C}_n$ -/

/-- An element of the $n$-qubit Pauli group
$\mathsf{P}_n = \{1, i, -1, -i\} \times \{\mathbb{I}, X, Y, Z\}^{\otimes n}$. -/
@[ext] structure PauliGroupElement (n : ℕ) where
  /-- Phase exponent `k ∈ ZMod 4`, representing `i^k ∈ {1, i, -1, -i}`. -/
  phase : ZMod 4
  /-- Underlying phaseless Pauli operator in $\hat{\mathsf{P}}_n$. -/
  pauli : PhaselessPauli n
deriving DecidableEq

namespace PauliGroupElement

variable {n : ℕ}

/-- Equivalence `PauliGroupElement n ≃ ZMod 4 × PhaselessPauli n`. -/
def equivProd : PauliGroupElement n ≃ ZMod 4 × PhaselessPauli n where
  toFun p := (p.phase, p.pauli)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype (PauliGroupElement n) :=
  Fintype.ofEquiv _ equivProd.symm

/-- Matrix representation of an element of $\mathsf{P}_n$. -/
noncomputable def toMatrix (p : PauliGroupElement n) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  (Complex.I ^ p.phase.val) • p.pauli.toMatrix

private theorem i_pow_zmod4_injective :
    Function.Injective (fun k : ZMod 4 ↦ (Complex.I : ℂ) ^ k.val) := by
  intro a b h
  apply ZMod.val_injective 4
  have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by
    have := a.val_lt; omega
  have hb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by
    have := b.val_lt; omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
  all_goals simp only [ha, hb] at h ⊢
  all_goals
    rw [Complex.ext_iff] at h
    norm_num [pow_succ, pow_zero] at h

/-- Matrix representation of $\mathsf{P}_n$ is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (n := n)) := by
  intro p q h
  have htr : ((p.toMatrix) * p.pauli.toMatrix).trace =
      ((q.toMatrix) * p.pauli.toMatrix).trace := by rw [h]
  simp only [toMatrix, Matrix.smul_mul, trace_smul, smul_eq_mul,
    PhaselessPauli.trace_toMatrix_mul, ite_true] at htr
  have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  have hpauli : q.pauli = p.pauli := by
    by_contra hne
    simp only [hne, ite_false, mul_zero] at htr
    exact pow_ne_zero _ Complex.I_ne_zero ((mul_eq_zero.mp htr).resolve_right h2)
  simp only [hpauli, ite_true] at htr
  have hphase : p.phase = q.phase :=
    i_pow_zmod4_injective (mul_right_cancel₀ h2 htr)
  exact PauliGroupElement.ext hphase hpauli.symm

end PauliGroupElement

/-- The $n$-qubit Pauli group $\mathsf{P}_n$ as a subset of $2^n \times 2^n$ complex matrices. -/
noncomputable def pauliGroupSet (n : ℕ) : Set (Matrix (QubitBasis n) (QubitBasis n) ℂ) :=
  Set.range (PauliGroupElement.toMatrix (n := n))

/-- Every phaseless Pauli matrix belongs to $\mathsf{P}_n$. -/
theorem PhaselessPauli.toMatrix_mem_pauliGroupSet {n : ℕ} (s : PhaselessPauli n) :
    s.toMatrix ∈ pauliGroupSet n :=
  ⟨⟨0, s⟩, by simp [PauliGroupElement.toMatrix]⟩

/-- The $n$-qubit Clifford group (`main.tex:333`):
$\mathsf{C}_n = \{U \in \mathsf{U}(2^n) : \forall P \in \mathsf{P}_n, U P U^\dagger \in
\mathsf{P}_n\}$. -/
def IsClifford (n : ℕ) (U : Matrix (QubitBasis n) (QubitBasis n) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (QubitBasis n) ℂ ∧
    ∀ P ∈ pauliGroupSet n, U * P * Uᴴ ∈ pauliGroupSet n

namespace IsClifford

variable {n : ℕ}

/-- A unitary matrix `U` is Clifford if conjugating every phaseless Pauli `s.toMatrix` yields a
phase multiple `(Complex.I ^ k.val) • s'.toMatrix`. -/
theorem of_conj_phaseless {U : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (QubitBasis n) ℂ)
    (hconj : ∀ s : PhaselessPauli n, ∃ (k : ZMod 4) (s' : PhaselessPauli n),
      U * s.toMatrix * Uᴴ = (Complex.I ^ k.val) • s'.toMatrix) :
    IsClifford n U := by
  refine ⟨hU, fun P hP ↦ ?_⟩
  rcases hP with ⟨⟨k₀, s⟩, rfl⟩
  obtain ⟨k₁, s', hs'⟩ := hconj s
  refine ⟨⟨k₀ + k₁, s'⟩, ?_⟩
  simp only [PauliGroupElement.toMatrix, Matrix.mul_smul, Matrix.smul_mul, hs', smul_smul]
  congr 1
  have hval : (k₀ + k₁).val = (k₀.val + k₁.val) % 4 := by simp [ZMod.val_add]
  rw [hval, PhaselessPauli.I_pow_mod_four, pow_add]

/-- Every Clifford gate is unitary. -/
theorem mem_unitaryGroup {U : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hU : IsClifford n U) : U ∈ Matrix.unitaryGroup (QubitBasis n) ℂ :=
  hU.1

/-- The identity matrix is a Clifford gate. -/
theorem one : IsClifford n (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) := by
  refine ⟨one_mem _, fun P hP ↦ ?_⟩
  simpa using hP

/-- Product of two Clifford gates is a Clifford gate. -/
theorem mul {U V : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hU : IsClifford n U) (hV : IsClifford n V) : IsClifford n (U * V) := by
  refine ⟨mul_mem hU.1 hV.1, fun P hP ↦ ?_⟩
  have h1 : U * V * P * (U * V)ᴴ = U * (V * P * Vᴴ) * Uᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1]
  exact hU.2 _ (hV.2 P hP)

/-- Every Pauli matrix is a Clifford gate. -/
theorem of_pauli {s : PhaselessPauli n} : IsClifford n s.toMatrix := by
  refine ⟨s.toMatrix_mem_unitaryGroup, fun P hP ↦ ?_⟩
  rcases hP with ⟨⟨k, t⟩, rfl⟩
  rw [PauliGroupElement.toMatrix, Matrix.mul_smul, Matrix.smul_mul, s.isHermitian_toMatrix.eq]
  obtain ⟨k₁, hk₁⟩ := PhaselessPauli.exists_phase_mul_toMatrix s t
  obtain ⟨k₂, hk₂⟩ :=
    PhaselessPauli.exists_phase_mul_toMatrix ⟨s.x + t.x, s.z + t.z⟩ s
  rw [hk₁, Matrix.smul_mul, hk₂, smul_smul, smul_smul]
  have hx : s.x + t.x + s.x = t.x := by
    rw [add_comm s.x t.x, Cslib.BitString.add_cancel_right]
  have hz : s.z + t.z + s.z = t.z := by
    rw [add_comm s.z t.z, Cslib.BitString.add_cancel_right]
  refine ⟨⟨k + k₁ + k₂, t⟩, ?_⟩
  simp only [PauliGroupElement.toMatrix]
  have ht : (⟨s.x + t.x + s.x, s.z + t.z + s.z⟩ : PhaselessPauli n) = t :=
    PhaselessPauli.ext hx hz
  rw [ht]
  congr 1
  have hval : (k + k₁ + k₂).val = (k.val + k₁.val + k₂.val) % 4 := by
    simp [ZMod.val_add]
  rw [hval, PhaselessPauli.I_pow_mod_four, pow_add, pow_add]

/-- The adjoint $U^\dagger$ of a Clifford gate is a Clifford gate (`main.tex:390`). -/
theorem conjTranspose {U : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hU : IsClifford n U) : IsClifford n Uᴴ := by
  classical
  have hU_left : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU.1
  have hU_right : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU.1
  have hUdag_mem : Uᴴ ∈ Matrix.unitaryGroup (QubitBasis n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact hU_right
  refine ⟨hUdag_mem, fun Q hQ ↦ ?_⟩
  let f : PauliGroupElement n → PauliGroupElement n := fun p ↦
    (hU.2 p.toMatrix ⟨p, rfl⟩).choose
  have hf_spec : ∀ p : PauliGroupElement n, (f p).toMatrix = U * p.toMatrix * Uᴴ :=
    fun p ↦ (hU.2 p.toMatrix ⟨p, rfl⟩).choose_spec
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ h
    have heq : U * p₁.toMatrix * Uᴴ = U * p₂.toMatrix * Uᴴ := by
      rw [← hf_spec p₁, ← hf_spec p₂, h]
    have hmat : p₁.toMatrix = p₂.toMatrix := by
      calc p₁.toMatrix = (Uᴴ * U) * p₁.toMatrix * (Uᴴ * U) := by
            rw [hU_left, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * p₁.toMatrix * Uᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (U * p₂.toMatrix * Uᴴ) * U := by rw [heq]
        _ = (Uᴴ * U) * p₂.toMatrix * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = p₂.toMatrix := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
    exact PauliGroupElement.toMatrix_injective hmat
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  rcases hQ with ⟨q, rfl⟩
  obtain ⟨p, hp⟩ := hf_surj q
  refine ⟨p, ?_⟩
  rw [conjTranspose_conjTranspose]
  calc p.toMatrix = (Uᴴ * U) * p.toMatrix * (Uᴴ * U) := by
        rw [hU_left, Matrix.one_mul, Matrix.mul_one]
    _ = Uᴴ * (U * p.toMatrix * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * (f p).toMatrix * U := by rw [hf_spec p]
    _ = Uᴴ * q.toMatrix * U := by rw [hp]

/-- For a Clifford gate $U$ and any phaseless Pauli $s$, $U^\dagger P_s U = i^k P_{s'}$ for a
unique phase $k \in \mathrm{ZMod}\,4$ and phaseless Pauli $s' \in \hat{\mathsf{P}}_n$. -/
theorem exists_conj_pauli {U : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hU : IsClifford n U) (s : PhaselessPauli n) :
    ∃ (k : ZMod 4) (s' : PhaselessPauli n),
      Uᴴ * s.toMatrix * U = (Complex.I ^ k.val) • s'.toMatrix := by
  have hUdag := hU.conjTranspose
  have hmem := hUdag.2 s.toMatrix s.toMatrix_mem_pauliGroupSet
  rw [conjTranspose_conjTranspose] at hmem
  rcases hmem with ⟨⟨k, s'⟩, hk⟩
  exact ⟨k, s', hk.symm⟩

end IsClifford

/-! ### Low-weight Pauli counting bounds -/

/-- Exact number of phaseless $n$-qubit Paulis with a given support `S : Finset (Fin n)` is
`3 ^ S.card`. -/
theorem card_filter_support_eq {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun s : PhaselessPauli n ↦ s.support = S).card = 3 ^ S.card := by
  classical
  let nonId : Type := { p : Bool × Bool // p.1 || p.2 }
  have hcard_nonId : Fintype.card nonId = 3 := by decide
  let sub := Finset.univ.filter fun s : PhaselessPauli n ↦ s.support = S
  let toFun : sub → (S → nonId) := fun s q ↦
    ⟨(s.1.x q.1, s.1.z q.1), by
      have hs : s.1.support = S := (Finset.mem_filter.mp s.2).2
      have hq : q.1 ∈ s.1.support := by rw [hs]; exact q.2
      simpa [PhaselessPauli.support] using hq⟩
  let invFun : (S → nonId) → sub := fun f ↦
    ⟨⟨fun j ↦ if hj : j ∈ S then (f ⟨j, hj⟩).1.1 else false,
      fun j ↦ if hj : j ∈ S then (f ⟨j, hj⟩).1.2 else false⟩, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext j
      simp only [PhaselessPauli.support, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j ∈ S
      · simp [hj, (f ⟨j, hj⟩).2]
      · simp [hj]⟩
  have heq : sub ≃ (S → nonId) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun s ↦ by
        have hs : s.1.support = S := (Finset.mem_filter.mp s.2).2
        apply Subtype.ext
        ext j
        · by_cases hj : j ∈ S
          · simp [toFun, invFun, hj]
          · have hnot : j ∉ s.1.support := by rwa [hs]
            rw [PhaselessPauli.mem_support_iff, not_or] at hnot
            simp [invFun, hj, Bool.eq_false_iff.mpr hnot.1]
        · by_cases hj : j ∈ S
          · simp [toFun, invFun, hj]
          · have hnot : j ∉ s.1.support := by rwa [hs]
            rw [PhaselessPauli.mem_support_iff, not_or] at hnot
            simp [invFun, hj, Bool.eq_false_iff.mpr hnot.2]
      right_inv := fun f ↦ by
        funext q
        ext <;> simp [toFun, invFun, q.2] }
  change sub.card = 3 ^ S.card
  rw [← Fintype.card_coe, Fintype.card_congr heq, Fintype.card_fun, hcard_nonId,
    Fintype.card_coe]

/-- Exact number of phaseless $n$-qubit Paulis of weight `k` is `n.choose k * 3 ^ k`. -/
theorem card_filter_weight_eq {n : ℕ} (k : ℕ) :
    (Finset.univ.filter fun s : PhaselessPauli n ↦ s.weight = k).card = n.choose k * 3 ^ k := by
  classical
  have hpart :
      (Finset.univ.filter fun s : PhaselessPauli n ↦ s.weight = k) =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion
          fun S ↦ Finset.univ.filter fun s : PhaselessPauli n ↦ s.support = S := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨s.support, h, rfl⟩, fun ⟨_, hS, hs⟩ ↦ by rw [PhaselessPauli.weight, hs, hS]⟩
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_filter_support_eq]
    have hconst : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        3 ^ S.card = 3 ^ k := fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro S₁ _ S₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    exact hne (hs₁.symm.trans hs₂)

private theorem nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n k)

/-- Counting bound on phaseless Paulis of weight strictly less than `m`:
for `1 ≤ n`, `2 * #{s : PhaselessPauli n | s.weight < m} ≤ (3 * n) ^ m`. -/
theorem two_mul_card_filter_weight_lt_le {n m : ℕ} (hn : 1 ≤ n) :
    2 * (Finset.univ.filter fun s : PhaselessPauli n ↦ s.weight < m).card ≤ (3 * n) ^ m := by
  classical
  have hpart :
      (Finset.univ.filter fun s : PhaselessPauli n ↦ s.weight < m) =
        (Finset.range m).biUnion
          fun k ↦ Finset.univ.filter fun s : PhaselessPauli n ↦ s.weight = k := by
    ext s
    simp
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_filter_weight_eq]
    have hsum_le : (∑ k ∈ Finset.range m, n.choose k * 3 ^ k) ≤
        ∑ k ∈ Finset.range m, (3 * n) ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_pow, mul_comm (3 ^ k)]
      exact Nat.mul_le_mul_right (3 ^ k) (nat_choose_le_pow n k)
    have hgeom : ∀ r : ℕ, 2 * (∑ k ∈ Finset.range r, (3 * n) ^ k) ≤ (3 * n) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, mul_add, pow_succ]
        have h3n : 3 ≤ 3 * n := by omega
        nlinarith [Nat.one_le_pow r (3 * n) (by omega)]
    exact (Nat.mul_le_mul_left 2 hsum_le).trans (hgeom m)
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    exact hne (hs₁.symm.trans hs₂)

/-- Counting bound used in the batched inductive argument:
`2 * #{s : PhaselessPauli n | s.weight < 2 * w} ≤ (9 * n ^ 2) ^ w` for `1 ≤ n`. -/
theorem two_mul_card_filter_weight_lt_two_mul_le {n w : ℕ} (hn : 1 ≤ n) :
    2 * (Finset.univ.filter fun s : PhaselessPauli n ↦ s.weight < 2 * w).card ≤
      (9 * n ^ 2) ^ w := by
  have h := two_mul_card_filter_weight_lt_le (m := 2 * w) hn
  have hpow : (3 * n) ^ (2 * w) = (9 * n ^ 2) ^ w := by
    rw [pow_mul]
    congr 1
    ring
  rwa [hpow] at h

end Papers.arxiv_2510_08451
