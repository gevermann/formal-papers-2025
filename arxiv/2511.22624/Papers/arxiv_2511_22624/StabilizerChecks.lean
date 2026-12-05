module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aharon Brodutch, Gregory Baimetov, Edwin
   Tham, Nicolas Delfosse, "Recursive Clifford noise reduction", arXiv:2511.22624,
   https://arxiv.org/abs/2511.22624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clifford Circuits and Random Stabilizer Check Detection Probability

Formalization of the Clifford-circuit carrier (Section 2.1) and Lemma 1 (`lemma:checks`,
`main.tex:354-361`) of Brodutch, Baimetov, Tham, and Delfosse, *Recursive Clifford noise
reduction* (`arXiv:2511.22624`).

## Main definitions

- `Papers.arxiv_2511_22624.boolToZMod2Equiv`: equivalence `Bool ≃ ZMod 2` bridging
  `Cslib.Quantum.Circuit` bitstring basis indices with `InformationTheory.Coding.PauliOp`.
- `Papers.arxiv_2511_22624.pauliMatrixOnBool`: Pauli matrix reindexed on `Fin n → Bool`.
- `Papers.arxiv_2511_22624.IsCliffordUnitary` and
  `Papers.arxiv_2511_22624.IsCliffordCircuit`: unitaries and quantum circuits preserving the
  multi-qubit Pauli group under conjugation.
- `Papers.arxiv_2511_22624.bellPairStabilizerCode`: two-qubit Bell-state stabilizer code
  `⟨X ⊗ X, Z ⊗ Z⟩` witnessing resource-state stabilizer groups on `Fin 2`.

## Main results

- `Papers.arxiv_2511_22624.natCard_commuting_mul_two_eq`: exactly half of any stabilizer
  subgroup commutes with any Pauli operator that does not commute with the subgroup.
- `Papers.arxiv_2511_22624.prob_commute_random_stabilizers` and
  `Papers.arxiv_2511_22624.pmf_commute_random_stabilizers`: Lemma 1 (`lemma:checks`), proving
  that `r` independent uniformly random checks from a stabilizer subgroup all commute with a
  non-commuting Pauli error with exact probability `2 ^ (-r)`.
-/

public section

namespace Papers.arxiv_2511_22624

open InformationTheory.Coding
open Cslib.Quantum
open Cslib.Probability

/-! ### 1. Clifford unitaries and Clifford circuits on `Cslib.Quantum.Circuit` -/

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := a.val_lt
  have h01 : a.val = 0 ∨ a.val = 1 := by omega
  rcases h01 with h | h
  · left
    exact ZMod.val_injective 2 (by simpa using h)
  · right
    exact ZMod.val_injective 2 (by simpa [ZMod.val_one] using h)

/-- Canonical equivalence between `Bool` and `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2Equiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by
    rcases zmod2_cases x with rfl | rfl <;> decide

/-- Bitstring-basis equivalence `(Fin n → Bool) ≃ (Fin n → ZMod 2)`. -/
def bitstringEquivZMod2 (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolToZMod2Equiv

/-- The matrix of a multi-qubit Pauli operator `P : PauliOp (Fin n)` in the computational basis
`Fin n → Bool` used by `Cslib.Quantum.Circuit`. -/
noncomputable def pauliMatrixOnBool {n : ℕ} (P : PauliOp (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  P.toMatrix.submatrix (bitstringEquivZMod2 n) (bitstringEquivZMod2 n)

@[simp]
theorem pauliMatrixOnBool_one (n : ℕ) :
    pauliMatrixOnBool (1 : PauliOp (Fin n)) = (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  simp [pauliMatrixOnBool, Matrix.submatrix_apply, Matrix.one_apply]

@[simp]
theorem pauliMatrixOnBool_mul {n : ℕ} (P Q : PauliOp (Fin n)) :
    pauliMatrixOnBool (P * Q) = pauliMatrixOnBool P * pauliMatrixOnBool Q := by
  simp [pauliMatrixOnBool, PauliOp.toMatrix_mul, Matrix.submatrix_mul_equiv]

/-- Every multi-qubit Pauli matrix in the `Fin n → Bool` basis is unitary. -/
theorem pauliMatrixOnBool_mem_unitaryGroup {n : ℕ} (P : PauliOp (Fin n)) :
    pauliMatrixOnBool P ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hct : (pauliMatrixOnBool P).conjTranspose =
      P.toMatrix.conjTranspose.submatrix (bitstringEquivZMod2 n) (bitstringEquivZMod2 n) := by
    ext y x
    rfl
  rw [Matrix.star_eq_conjTranspose, hct, pauliMatrixOnBool, Matrix.submatrix_mul_equiv,
    PauliOp.toMatrix_mul_conjTranspose]
  ext y x
  simp [Matrix.submatrix_apply, Matrix.one_apply]

/-- Multi-qubit Pauli operator viewed as an element of `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliUnitary {n : ℕ} (P : PauliOp (Fin n)) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliMatrixOnBool P, pauliMatrixOnBool_mem_unitaryGroup P⟩

/-- An `n`-qubit unitary `U` is a **Clifford unitary** if conjugation `P ↦ U P U†` preserves the
multi-qubit Pauli group (`main.tex` §2.1, line 110). -/
def IsCliffordUnitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∀ P : PauliOp (Fin n), ∃ Q : PauliOp (Fin n),
    (U : Matrix _ _ ℂ) * pauliMatrixOnBool P * star (U : Matrix _ _ ℂ) = pauliMatrixOnBool Q

/-- An `n`-qubit quantum circuit `C : Cslib.Quantum.Circuit n` is a **Clifford circuit** if its
realized unitary `C.matrix` is a Clifford unitary (`main.tex` §2.1, line 110). -/
def IsCliffordCircuit {n : ℕ} (C : Cslib.Quantum.Circuit n) : Prop :=
  IsCliffordUnitary C.matrix

/-- The identity unitary is a Clifford unitary. -/
theorem isCliffordUnitary_one (n : ℕ) :
    IsCliffordUnitary (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) := by
  intro P
  exact ⟨P, by simp⟩

/-- Clifford unitaries are closed under composition (matrix multiplication). -/
theorem isCliffordUnitary_mul {n : ℕ} {U V : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) :
    IsCliffordUnitary (U * V) := by
  intro P
  obtain ⟨Q, hQ⟩ := hV P
  obtain ⟨R, hR⟩ := hU Q
  refine ⟨R, ?_⟩
  calc
    ((U * V : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) * pauliMatrixOnBool P *
        star ((U * V : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ)
      = (U : Matrix _ _ ℂ) * ((V : Matrix _ _ ℂ) * pauliMatrixOnBool P * star (V : Matrix _ _ ℂ)) *
          star (U : Matrix _ _ ℂ) := by
        simp [star_mul, Matrix.mul_assoc]
    _ = (U : Matrix _ _ ℂ) * pauliMatrixOnBool Q * star (U : Matrix _ _ ℂ) := by rw [hQ]
    _ = pauliMatrixOnBool R := hR

/-- Every Pauli unitary is a Clifford unitary. -/
theorem isCliffordUnitary_pauli {n : ℕ} (P : PauliOp (Fin n)) :
    IsCliffordUnitary (pauliUnitary P) := by
  intro Q
  refine ⟨P * Q * P⁻¹, ?_⟩
  have hstar : star (pauliMatrixOnBool P) = pauliMatrixOnBool P⁻¹ := by
    have hmul : pauliMatrixOnBool P * star (pauliMatrixOnBool P) = 1 :=
      (pauliUnitary P).2.2
    calc
      star (pauliMatrixOnBool P)
        = pauliMatrixOnBool P⁻¹ * (pauliMatrixOnBool P * star (pauliMatrixOnBool P)) := by
          rw [← Matrix.mul_assoc, ← pauliMatrixOnBool_mul, inv_mul_cancel, pauliMatrixOnBool_one,
            Matrix.one_mul]
      _ = pauliMatrixOnBool P⁻¹ := by rw [hmul, Matrix.mul_one]
  simp only [pauliUnitary, hstar, pauliMatrixOnBool_mul]

/-- The empty quantum circuit is a Clifford circuit. -/
theorem isCliffordCircuit_nil (n : ℕ) : IsCliffordCircuit ([] : Cslib.Quantum.Circuit n) := by
  simpa [IsCliffordCircuit] using isCliffordUnitary_one n

/-- Concatenation of two Clifford circuits is a Clifford circuit. -/
theorem isCliffordCircuit_append {n : ℕ} {C D : Cslib.Quantum.Circuit n}
    (hC : IsCliffordCircuit C) (hD : IsCliffordCircuit D) :
    IsCliffordCircuit (C ++ D) := by
  simpa [IsCliffordCircuit, Circuit.matrix_append] using isCliffordUnitary_mul hD hC

/-- Prepending a Clifford placed gate to a Clifford circuit yields a Clifford circuit. -/
theorem isCliffordCircuit_cons {n : ℕ} {g : Cslib.Quantum.PlacedGate n}
    {C : Cslib.Quantum.Circuit n} (hg : IsCliffordUnitary g.matrix)
    (hC : IsCliffordCircuit C) : IsCliffordCircuit (g :: C) := by
  simpa [IsCliffordCircuit, Circuit.matrix_cons] using isCliffordUnitary_mul hC hg

/-- Explicit 2×2 matrix entry of `pauliMatrixOnBool` on `Fin 1`. -/
private theorem pauliMatrixOnBool_fin1_apply (ph : ZMod 4) (x0 z0 : ZMod 2) (yb xb : Bool) :
    pauliMatrixOnBool (⟨ph, fun _ ↦ x0, fun _ ↦ z0⟩ : PauliOp (Fin 1))
        (fun _ ↦ yb) (fun _ ↦ xb) =
      if boolToZMod2Equiv yb = boolToZMod2Equiv xb + x0 then
        Complex.I ^ ph.val * (-1 : ℂ) ^ (z0 * boolToZMod2Equiv xb).val
      else 0 := by
  have heq :
      (bitstringEquivZMod2 1 (fun _ ↦ yb) = bitstringEquivZMod2 1 (fun _ ↦ xb) + fun _ ↦ x0) ↔
        boolToZMod2Equiv yb = boolToZMod2Equiv xb + x0 := by
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      ext i
      exact h
  simp only [pauliMatrixOnBool, Matrix.submatrix_apply, PauliOp.toMatrix_apply,
    Fin.prod_univ_one, heq]
  rfl

private def pauli1Entry (ph : ZMod 4) (x0 z0 : ZMod 2) (yb xb : Bool) : ℂ :=
  if boolToZMod2Equiv yb = boolToZMod2Equiv xb + x0 then
    Complex.I ^ ph.val * (-1 : ℂ) ^ (z0 * boolToZMod2Equiv xb).val
  else 0

private theorem pauli1Entry_00 (yb xb : Bool) :
    pauli1Entry 0 0 0 yb xb = if yb = xb then 1 else 0 := by
  cases yb <;> cases xb <;> simp [pauli1Entry, boolToZMod2Equiv]

private theorem pauli1Entry_01 (yb xb : Bool) :
    pauli1Entry 0 0 1 yb xb = if yb = xb then (if xb then -1 else 1) else 0 := by
  cases yb <;> cases xb <;> simp [pauli1Entry, boolToZMod2Equiv, ZMod.val_one]

private theorem pauli1Entry_10 (yb xb : Bool) :
    pauli1Entry 0 1 0 yb xb = if yb ≠ xb then 1 else 0 := by
  cases yb <;> cases xb <;>
    simp [pauli1Entry, boolToZMod2Equiv, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem pauli1Entry_11 (yb xb : Bool) :
    pauli1Entry 0 1 1 yb xb = if yb ≠ xb then (if xb then -1 else 1) else 0 := by
  cases yb <;> cases xb <;>
    simp [pauli1Entry, boolToZMod2Equiv, ZMod.val_one, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem pauli1Entry_211 (yb xb : Bool) :
    pauli1Entry (2 * ((1 * 1 : ZMod 2).val : ZMod 4)) 1 1 yb xb =
      if yb ≠ xb then (if xb then 1 else -1) else 0 := by
  have h2 : (2 : ZMod 4).val = 2 := by decide
  cases yb <;> cases xb <;>
    simp [pauli1Entry, boolToZMod2Equiv, ZMod.val_one, h2, Complex.I_sq,
      show (1 : ZMod 2) + 1 = 0 by decide]

private theorem hadamard_pauli1_entry_eq (x0 z0 : ZMod 2) (yb xb : Bool) :
    let h : Bool → Bool → ℂ := fun a b ↦
      (if a && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ((h yb false * pauli1Entry 0 x0 z0 false false +
        h yb true * pauli1Entry 0 x0 z0 true false) * h false xb +
      (h yb false * pauli1Entry 0 x0 z0 false true +
        h yb true * pauli1Entry 0 x0 z0 true true) * h true xb) =
      pauli1Entry (2 * ((x0 * z0).val : ZMod 4)) z0 x0 yb xb := by
  have hsqrt : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  rcases zmod2_cases x0 with rfl | rfl <;> rcases zmod2_cases z0 with rfl | rfl
  · simp only [mul_zero, ZMod.val_zero, Nat.cast_zero, pauli1Entry_00]
    cases yb <;> cases xb <;> norm_num <;> ring_nf <;> rw [hsqrt] <;> norm_num
  · simp only [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, pauli1Entry_01, pauli1Entry_10]
    cases yb <;> cases xb <;> norm_num <;> ring_nf <;> rw [hsqrt] <;> norm_num
  · simp only [mul_zero, ZMod.val_zero, Nat.cast_zero, pauli1Entry_10, pauli1Entry_01]
    cases yb <;> cases xb <;> norm_num <;> ring_nf <;> rw [hsqrt] <;> norm_num
  · simp only [pauli1Entry_11, pauli1Entry_211]
    cases yb <;> cases xb <;> norm_num <;> ring_nf <;> rw [hsqrt] <;> norm_num

/-- Helper computing `H * P * H†` for a phase-free single-qubit Pauli operator. -/
private theorem hadamard_conj_pauli_phaseZero (x0 z0 : ZMod 2) :
    (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        pauliMatrixOnBool (⟨0, fun _ ↦ x0, fun _ ↦ z0⟩ : PauliOp (Fin 1)) *
        star (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      pauliMatrixOnBool
        (⟨2 * ((x0 * z0).val : ZMod 4), fun _ ↦ z0, fun _ ↦ x0⟩ : PauliOp (Fin 1)) := by
  have hstarH :
      star (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    ext y x
    simp only [Matrix.star_apply, Cslib.Quantum.Gate.hadamard_apply, Bool.and_comm]
    split_ifs <;> simp
  rw [hstarH]
  have hf : ∀ f : (Fin 1 → Bool) → ℂ,
      (∑ u : Fin 1 → Bool, f u) = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    have hcard : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ ↦ false, fun _ ↦ true} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : u 0
      · left; ext i; fin_cases i; exact h0
      · right; ext i; fin_cases i; exact h0
    rw [hcard, Finset.sum_pair]
    intro h
    have := congrFun h 0
    simp at this
  ext y x
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  have hy0 : y = (fun _ ↦ y 0) := by ext i; fin_cases i; rfl
  have hx0 : x = (fun _ ↦ x 0) := by ext i; fin_cases i; rfl
  rw [hy0, hx0, hf]
  simp_rw [hf, pauliMatrixOnBool_fin1_apply, Cslib.Quantum.Gate.hadamard_apply]
  exact hadamard_pauli1_entry_eq x0 z0 (y 0) (x 0)

/-- The single-qubit Hadamard gate (`Cslib.Quantum.Gate.hadamard`) is a Clifford unitary. -/
theorem isCliffordUnitary_hadamard : IsCliffordUnitary Cslib.Quantum.Gate.hadamard := by
  intro P
  let Q : PauliOp (Fin 1) :=
    ⟨P.phase + 2 * ((P.xVec 0 * P.zVec 0).val : ZMod 4), fun _ ↦ P.zVec 0, fun _ ↦ P.xVec 0⟩
  refine ⟨Q, ?_⟩
  let P0 : PauliOp (Fin 1) := ⟨0, fun _ ↦ P.xVec 0, fun _ ↦ P.zVec 0⟩
  let Q0 : PauliOp (Fin 1) :=
    ⟨2 * ((P.xVec 0 * P.zVec 0).val : ZMod 4), fun _ ↦ P.zVec 0, fun _ ↦ P.xVec 0⟩
  have hP : P = (⟨P.phase, 0, 0⟩ : PauliOp (Fin 1)) * P0 := by
    ext i
    · simp [P0, PauliOp.phase_mul]
    · fin_cases i; simp [P0, PauliOp.xVec_mul]
    · fin_cases i; simp [P0, PauliOp.zVec_mul]
  have hQ : Q = (⟨P.phase, 0, 0⟩ : PauliOp (Fin 1)) * Q0 := by
    ext i
    · simp [Q, Q0, PauliOp.phase_mul]
    · fin_cases i; simp [Q, Q0, PauliOp.xVec_mul]
    · fin_cases i; simp [Q, Q0, PauliOp.zVec_mul]
  have hscalar : pauliMatrixOnBool (⟨P.phase, 0, 0⟩ : PauliOp (Fin 1)) =
      (Complex.I ^ P.phase.val) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    ext y x
    simp only [pauliMatrixOnBool, Matrix.submatrix_apply, PauliOp.toMatrix_apply, Pi.zero_apply,
      add_zero, zero_mul, ZMod.val_zero, pow_zero, Finset.prod_const_one, mul_one,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : bitstringEquivZMod2 1 y ≠ bitstringEquivZMod2 1 x :=
        fun h ↦ hyx ((bitstringEquivZMod2 1).injective h)
      simp [hyx, hne]
  rw [hP, hQ, pauliMatrixOnBool_mul, pauliMatrixOnBool_mul, hscalar]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
  congr 1
  exact hadamard_conj_pauli_phaseZero (P.xVec 0) (P.zVec 0)

/-! ### 2. Lemma 1 (`lemma:checks`): Random stabilizer checks -/

section StabilizerChecks

variable {ι : Type*} [Fintype ι]

private theorem symplecticInner_add_right (u v w : ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner u (v + w) =
      PauliOp.symplecticInner u v + PauliOp.symplecticInner u w := by
  simp only [PauliOp.symplecticInner_def, Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (ha rfl).elim
  · rfl

private theorem zmod2_add_one_eq_zero_iff (a : ZMod 2) : a + 1 = 0 ↔ a ≠ 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

private theorem commute_mul_iff_not_commute {E s s₀ : PauliOp ι} (hs₀ : ¬ Commute E s₀) :
    Commute E (s * s₀) ↔ ¬ Commute E s := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.commute_iff_symplecticInner_eq_zero,
    PauliOp.symplecticVec_mul, symplecticInner_add_right]
  have h1 : PauliOp.symplecticInner E.symplecticVec s₀.symplecticVec = 1 :=
    zmod2_eq_one_of_ne_zero ((PauliOp.commute_iff_symplecticInner_eq_zero E s₀).not.mp hs₀)
  rw [h1]
  exact zmod2_add_one_eq_zero_iff (PauliOp.symplecticInner E.symplecticVec s.symplecticVec)

private theorem commute_mul_inv_iff_not_commute {E s s₀ : PauliOp ι} (hs₀ : ¬ Commute E s₀) :
    Commute E (s * s₀⁻¹) ↔ ¬ Commute E s := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.commute_iff_symplecticInner_eq_zero,
    PauliOp.symplecticVec_mul, PauliOp.symplecticVec_inv, symplecticInner_add_right]
  have h1 : PauliOp.symplecticInner E.symplecticVec s₀.symplecticVec = 1 :=
    zmod2_eq_one_of_ne_zero ((PauliOp.commute_iff_symplecticInner_eq_zero E s₀).not.mp hs₀)
  rw [h1]
  exact zmod2_add_one_eq_zero_iff (PauliOp.symplecticInner E.symplecticVec s.symplecticVec)

/-- **Half-subgroup commutation property**: if a Pauli operator `E` does not commute with a
subgroup `S ≤ PauliOp ι`, then exact multiplication by an anticommuting element pairs the
commuting and anticommuting subsets of `S`, so `2 * |{s ∈ S | Commute E s}| = |S|`. -/
theorem natCard_commuting_mul_two_eq (S : Subgroup (PauliOp ι)) {E : PauliOp ι}
    (hE : ∃ s ∈ S, ¬ Commute E s) :
    2 * Nat.card {s : S // Commute E s.1} = Nat.card S := by
  classical
  obtain ⟨s₀, hs₀_mem, hs₀_nc⟩ := hE
  let g₀ : S := ⟨s₀, hs₀_mem⟩
  let e : {s : S // Commute E s.1} ≃ {s : S // ¬ Commute E s.1} :=
    { toFun := fun ⟨s, hs⟩ ↦
        ⟨s * g₀, by
          change ¬ Commute E (s.1 * s₀)
          rw [commute_mul_iff_not_commute hs₀_nc, not_not]
          exact hs⟩
      invFun := fun ⟨s, hs⟩ ↦
        ⟨s * g₀⁻¹, by
          change Commute E (s.1 * s₀⁻¹)
          exact (commute_mul_inv_iff_not_commute hs₀_nc).mpr hs⟩
      left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (mul_inv_cancel_right s g₀)
      right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (inv_mul_cancel_right s g₀) }
  have hcard_eq : Nat.card {s : S // Commute E s.1} = Nat.card {s : S // ¬ Commute E s.1} :=
    Nat.card_congr e
  have hsum :
      Nat.card S = Nat.card {s : S // Commute E s.1} + Nat.card {s : S // ¬ Commute E s.1} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun s : S ↦ Commute E s.1)).symm
  omega

/-- **Lemma 1 (`lemma:checks`, `main.tex:354-361`) — exact real probability**:
if `E : PauliOp ι` does not commute with a subgroup `S ≤ PauliOp ι` and `r` stabilizers are
selected independently and uniformly at random from `S`, the probability that `E` commutes with
all `r` selected stabilizers is `2 ^ (-r)`. -/
theorem prob_commute_random_stabilizers (S : Subgroup (PauliOp ι)) {E : PauliOp ι}
    (hE : ∃ s ∈ S, ¬ Commute E s) (r : ℕ) :
    (Nat.card {f : Fin r → S // ∀ i : Fin r, Commute E (f i).1} : ℝ) /
        (Nat.card (Fin r → S) : ℝ) = (2 : ℝ) ^ (-(r : ℤ)) := by
  classical
  have : Finite (PauliOp ι) := Finite.of_equiv _ PauliOp.equivTuple.symm
  let eTuples :
      {f : Fin r → S // ∀ i : Fin r, Commute E (f i).1} ≃
        (Fin r → {s : S // Commute E s.1}) :=
    { toFun := fun ⟨f, hf⟩ i ↦ ⟨f i, hf i⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i).1, fun i ↦ (g i).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnum :
      Nat.card {f : Fin r → S // ∀ i : Fin r, Commute E (f i).1} =
        (Nat.card {s : S // Commute E s.1}) ^ r := by
    rw [Nat.card_congr eTuples, Nat.card_fun, Nat.card_fin]
  have hden : Nat.card (Fin r → S) = (Nat.card S) ^ r := by
    rw [Nat.card_fun, Nat.card_fin]
  have hhalf := natCard_commuting_mul_two_eq S hE
  have hSpos : (0 : ℝ) < (Nat.card S : ℝ) := by
    have hpos : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩
    exact_mod_cast hpos
  have hS_ne : (Nat.card S : ℝ) ≠ 0 := ne_of_gt hSpos
  have hhalf_r : (Nat.card {s : S // Commute E s.1} : ℝ) = (Nat.card S : ℝ) / 2 := by
    have : (2 : ℝ) * (Nat.card {s : S // Commute E s.1} : ℝ) = (Nat.card S : ℝ) := by
      exact_mod_cast hhalf
    linarith
  rw [hnum, hden]
  push_cast
  rw [hhalf_r, div_pow, div_div, mul_comm ((2 : ℝ) ^ r), ← div_div,
    div_self (pow_ne_zero r hS_ne), one_div, zpow_neg, zpow_natCast]

/-- **Lemma 1 (`lemma:checks`, `main.tex:354-361`) — `PMF.uniformOfFintype` form**:
under the uniform `PMF` over `r`-tuples `Fin r → S` of independent stabilizers from `S`, the
event that `E` commutes with all `r` chosen stabilizers has exact probability `(2⁻¹ : ℝ≥0∞) ^ r`. -/
theorem pmf_commute_random_stabilizers (S : Subgroup (PauliOp ι)) [Fintype S] {E : PauliOp ι}
    (hE : ∃ s ∈ S, ¬ Commute E s) (r : ℕ) :
    (PMF.uniformOfFintype (Fin r → S)).toOuterMeasure
        {f : Fin r → S | ∀ i : Fin r, Commute E (f i).1} =
      ((2 : ENNReal)⁻¹) ^ r := by
  classical
  let A : Finset (Fin r → S) := Finset.univ.filter fun f ↦ ∀ i : Fin r, Commute E (f i).1
  have hmeas :
      (PMF.uniformOfFintype (Fin r → S)).toOuterMeasure
          {f : Fin r → S | ∀ i : Fin r, Commute E (f i).1} =
        ∑ f ∈ A, PMF.uniformOfFintype (Fin r → S) f := by
    rw [PMF.toOuterMeasure_apply]
    rw [tsum_eq_sum (s := A)]
    · refine Finset.sum_congr rfl fun f hf ↦ ?_
      have hmem : f ∈ {f : Fin r → S | ∀ i : Fin r, Commute E (f i).1} := by
        simpa [A] using hf
      simp [Set.indicator_of_mem hmem]
    · intro f hf
      have hnot : f ∉ {f : Fin r → S | ∀ i : Fin r, Commute E (f i).1} := by
        simpa [A] using hf
      simp [Set.indicator_of_notMem hnot]
  rw [hmeas]
  simp_rw [PMF.uniformOfFintype_apply]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hAcard : A.card = Nat.card {f : Fin r → S // ∀ i : Fin r, Commute E (f i).1} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hFcard : Fintype.card (Fin r → S) = Nat.card (Fin r → S) :=
    (Nat.card_eq_fintype_card).symm
  have hreal := prob_commute_random_stabilizers S hE r
  have hAeq : 2 ^ r * A.card = Fintype.card (Fin r → S) := by
    rw [hAcard, hFcard]
    have hden_pos : (0 : ℝ) < (Nat.card (Fin r → S) : ℝ) := by
      have : 0 < Nat.card (Fin r → S) := Nat.card_pos_iff.mpr ⟨⟨fun _ ↦ 1⟩, inferInstance⟩
      exact_mod_cast this
    have hmul : (2 : ℝ) ^ r *
        (Nat.card {f : Fin r → S // ∀ i : Fin r, Commute E (f i).1} : ℝ) =
        (Nat.card (Fin r → S) : ℝ) := by
      have h1 : (Nat.card {f : Fin r → S // ∀ i : Fin r, Commute E (f i).1} : ℝ) =
          (2 : ℝ) ^ (-(r : ℤ)) * (Nat.card (Fin r → S) : ℝ) := by
        exact (div_eq_iff (ne_of_gt hden_pos)).mp hreal
      rw [h1, ← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero r two_ne_zero),
        one_mul]
    exact_mod_cast hmul
  have hden_ne0 : (Fintype.card (Fin r → S) : ENNReal) ≠ 0 := by
    have : 0 < Fintype.card (Fin r → S) := Fintype.card_pos
    exact_mod_cast ne_of_gt this
  have h2ne0 : ((2 : ENNReal) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
  have h2top : ((2 : ENNReal) ^ r) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hAeqE : ((2 : ENNReal) ^ r) * (A.card : ENNReal) =
      (Fintype.card (Fin r → S) : ENNReal) := by
    exact_mod_cast hAeq
  rw [← hAeqE, ENNReal.mul_inv (Or.inl h2ne0) (Or.inl h2top)]
  have hAtop : (A.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hAne0 : (A.card : ENNReal) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hAeqE
    exact hden_ne0 hAeqE.symm
  rw [mul_left_comm, ENNReal.mul_inv_cancel hAne0 hAtop, mul_one, ENNReal.inv_pow]

/-- **Lemma 1 (`lemma:checks`) specialized to a `StabilizerCode ι`**:
for any stabilizer code `C` and any Pauli error `E` not commuting with `C.stabilizer`, `r`
independent uniformly random checks from `C.stabilizer` all commute with `E` with probability
`2 ^ (-r)`. -/
theorem lemma_checks_stabilizerCode [DecidableEq ι] (C : StabilizerCode ι) {E : PauliOp ι}
    (hE : ∃ s ∈ C.stabilizer, ¬ Commute E s) (r : ℕ) :
    (Nat.card {f : Fin r → C.stabilizer // ∀ i : Fin r, Commute E (f i).1} : ℝ) /
        (Nat.card (Fin r → C.stabilizer) : ℝ) = (2 : ℝ) ^ (-(r : ℤ)) :=
  prob_commute_random_stabilizers C.stabilizer hE r

end StabilizerChecks

/-! ### 3. Concrete Bell-pair stabilizer state witness (`n = 1` resource state) -/

/-- Single-qubit `X ⊗ I` Pauli error on the first qubit of `Fin 2`. -/
def pauliXI : PauliOp (Fin 2) := PauliOp.pauliX (fun i ↦ if i = 0 then 1 else 0)

private def bellPairSymplecticSubspace :
    Submodule (ZMod 2) (Fin 2 → ZMod 2 × ZMod 2) where
  carrier := {v | v 0 = v 1}
  add_mem' {u v} hu hv := by
    change u 0 + v 0 = u 1 + v 1
    rw [Set.mem_ofPred_eq.mp hu, Set.mem_ofPred_eq.mp hv]
  zero_mem' := rfl
  smul_mem' c {v} hv := by
    change c • v 0 = c • v 1
    rw [Set.mem_ofPred_eq.mp hv]

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

private theorem bellPairSymplecticSubspace_isotropic :
    ∀ u ∈ bellPairSymplecticSubspace, ∀ v ∈ bellPairSymplecticSubspace,
      PauliOp.symplecticInner u v = 0 := by
  intro u hu v hv
  rw [PauliOp.symplecticInner_def, Fin.sum_univ_two, hu, hv]
  exact zmod2_add_self ((u 1).1 * (v 1).2 + (u 1).2 * (v 1).1)

/-- The Bell-pair stabilizer group `⟨X ⊗ X, Z ⊗ Z⟩ ≤ PauliOp (Fin 2)` stabilizing the 2-qubit
Bell resource state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` (`main.tex` §2.2, line 138). -/
noncomputable def bellPairStabilizerCode : StabilizerCode (Fin 2) :=
  StabilizerCode.ofIsotropicSubspace bellPairSymplecticSubspace
    bellPairSymplecticSubspace_isotropic

/-- The single-qubit error `X ⊗ I` does not commute with the Bell-pair stabilizer group
(it anticommutes with `Z ⊗ Z`). -/
theorem pauliXI_not_commute_bellPair :
    ∃ s ∈ bellPairStabilizerCode.stabilizer, ¬ Commute pauliXI s := by
  let vZ : Fin 2 → ZMod 2 × ZMod 2 := fun _ ↦ (0, 1)
  have hvZ : vZ ∈ bellPairStabilizerCode.symplecticSubspace := by
    rw [bellPairStabilizerCode, StabilizerCode.symplecticSubspace_ofIsotropicSubspace]
    rfl
  rw [StabilizerCode.mem_symplecticSubspace_iff] at hvZ
  obtain ⟨S, hS_mem, hS_symp⟩ := hvZ
  refine ⟨S, hS_mem, ?_⟩
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, hS_symp, PauliOp.symplecticInner_def,
    Fin.sum_univ_two]
  simp [pauliXI, vZ, PauliOp.symplecticVec_apply, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX]

/-- Non-degenerate intended-domain witness of Lemma 1 (`lemma:checks`): on the 2-qubit Bell-state
stabilizer group `⟨X ⊗ X, Z ⊗ Z⟩`, the single-qubit error `X ⊗ I` commutes with `r` independent
uniformly random stabilizer checks with exact probability `2 ^ (-r)`. -/
theorem bellPair_lemma_checks_witness (r : ℕ) :
    (Nat.card {f : Fin r → bellPairStabilizerCode.stabilizer //
        ∀ i : Fin r, Commute pauliXI (f i).1} : ℝ) /
        (Nat.card (Fin r → bellPairStabilizerCode.stabilizer) : ℝ) = (2 : ℝ) ^ (-(r : ℤ)) :=
  lemma_checks_stabilizerCode bellPairStabilizerCode pauliXI_not_commute_bellPair r

end Papers.arxiv_2511_22624
