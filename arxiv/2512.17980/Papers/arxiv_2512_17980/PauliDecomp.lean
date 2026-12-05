module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar Singh, Ashish Kumar Patra,
   Anurag K. S. V., Sai Shankar P., Ruchika Bhat, Jaiganesh G, "A Polylogarithmic-Time Quantum
   Algorithm for the Laplace Transform", arXiv:2512.17980, https://arxiv.org/abs/2512.17980.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2512_17980.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli Decomposition of Arithmetic-Progression Diagonals (Lemma 2) and Single-Step Trotterization

This module formalizes Section 4.4 (Lemma 2, `main.tex:554-874`) and the single-step
Trotterization Corollary of Section 4.5 (`main.tex:881-904`) of Singh et al. (`arXiv:2512.17980`).

## Main definitions

* `PauliLetter`, `singlePauli`, `pauliTensor`: the `4^n` Hermitian `n`-qubit Pauli strings
  built directly from `1`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and
  `Cslib.Quantum.pauliZ`.
* `pauliCoeff`: the Pauli expansion coefficient `α_P(M) = 2^{-n} Tr(P M)`.
* `pauliId`, `singleZ`, `zSupport`: the identity string `I^{⊗ n}`, the single-qubit `Z` string
  `Z_k`, and the set of `Z`-positions `Z_P`.
* `unifExpect`, `zSign`: the uniform expectation on `{0, 1}^n` and the diagonal character
  `s_x = (-1)^{∑_{j ∈ Z_P} x_j}` used in the proof of Lemma 2.

## Main results

* `trace_pauliTensor_mul`, `eq_sum_pauliCoeff_smul_pauliTensor`: Hilbert-Schmidt orthogonality
  and completeness of the `n`-qubit Pauli basis.
* `pauliTensor_diag_eq_zero_of_xy`, `pauliCoeff_diagonal_eq_zero_of_xy`, `unifExpect_zSign`,
  `unifExpect_bit_mul_zSign`: intermediate steps matching `main.tex:589-781`.
* `pauliCoeff_apDiag_id`, `pauliCoeff_apDiag_singleZ`, `pauliCoeff_apDiag_eq_zero_of_card_ge_two`,
  `lemma2_pauli_support`, `apDiagMatrix_eq_pauli_sum`: Lemma 2 (`main.tex:554-874`).
* `apDiagMatrix_one_qubit`, `apDiagMatrix_one_qubit_unit`: the `n = 1` specialization
  (`main.tex:881-902`).
* `commute_pauliTensor_singleZ`, `exp_apDiagMatrix_eq_single_step_trotter`,
  `exp_singleZ_eq_place_gateRZ`: pairwise commutativity, exact single-step Trotterization
  (Corollary, `main.tex:899-901`), and identification of each exponential factor with a
  single-qubit `R_Z` gate.
-/

public section

namespace Papers.arxiv_2512_17980

open Matrix Complex
open Cslib (BitString)
open Cslib.Quantum (Gate)
open scoped Finset

/-! ### The `n`-Qubit Hermitian Pauli Basis -/

/-- The four single-qubit Hermitian Pauli symbols `I, X, Y, Z`. -/
inductive PauliLetter : Type
  | I : PauliLetter
  | X : PauliLetter
  | Y : PauliLetter
  | Z : PauliLetter
  deriving DecidableEq

/-- Equivalence between `PauliLetter` and `Fin 4`. -/
def pauliLetterEquivFin4 : PauliLetter ≃ Fin 4 where
  toFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  invFun
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
    | ⟨3, _⟩ => .Z
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypePauliLetter : Fintype PauliLetter :=
  Fintype.ofEquiv (Fin 4) pauliLetterEquivFin4.symm

/-- The single-qubit Hermitian Pauli matrix associated with a `PauliLetter`, reusing
`Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and `Cslib.Quantum.pauliZ`. -/
noncomputable def singlePauli : PauliLetter → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => Cslib.Quantum.pauliY
  | .Z => Cslib.Quantum.pauliZ

private theorem singlePauli_isHermitian (P : PauliLetter) : (singlePauli P).IsHermitian := by
  cases P
  · exact Matrix.isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact Cslib.Quantum.pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

private theorem singlePauli_mul_self (P : PauliLetter) : singlePauli P * singlePauli P = 1 := by
  cases P
  · exact Matrix.mul_one 1
  · exact Cslib.Quantum.pauliX_mul_self
  · exact Cslib.Quantum.pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

private theorem trace_singlePauli_mul (P Q : PauliLetter) :
    (singlePauli P * singlePauli Q).trace = if P = Q then 2 else 0 := by
  cases P <;> cases Q <;>
    simp [singlePauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply,
      Matrix.one_apply] <;> norm_num

private theorem sum_singlePauli_mul (a b c d : Bool) :
    ∑ P : PauliLetter, singlePauli P a b * singlePauli P c d =
      if a = d ∧ b = c then 2 else 0 := by
  have hsum : (∑ P : PauliLetter, singlePauli P a b * singlePauli P c d) =
      singlePauli .I a b * singlePauli .I c d +
      singlePauli .X a b * singlePauli .X c d +
      singlePauli .Y a b * singlePauli .Y c d +
      singlePauli .Z a b * singlePauli .Z c d := by
    rw [← Fintype.sum_equiv pauliLetterEquivFin4.symm
      (fun i : Fin 4 => singlePauli (pauliLetterEquivFin4.symm i) a b *
        singlePauli (pauliLetterEquivFin4.symm i) c d)
      (fun P => singlePauli P a b * singlePauli P c d) (fun _ => rfl)]
    simp [Fin.sum_univ_four, pauliLetterEquivFin4, add_assoc]
  rw [hsum]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [singlePauli, Cslib.Quantum.pauliX_apply,
      Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply] <;> ring

/-- The `n`-qubit Pauli string matrix `P = ⨂_{j=0}^{n-1} P_j` acting on `BitString n`
(`main.tex:569`). -/
noncomputable def pauliTensor {n : ℕ} (p : Fin n → PauliLetter) :
    Matrix (BitString n) (BitString n) ℂ :=
  fun y x => ∏ j : Fin n, singlePauli (p j) (y j) (x j)

/-- Entry formula for `pauliTensor`. -/
theorem pauliTensor_apply {n : ℕ} (p : Fin n → PauliLetter) (y x : BitString n) :
    pauliTensor p y x = ∏ j : Fin n, singlePauli (p j) (y j) (x j) := by
  rfl

/-- Every `n`-qubit Pauli string matrix is Hermitian. -/
theorem pauliTensor_isHermitian {n : ℕ} (p : Fin n → PauliLetter) :
    (pauliTensor p).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliTensor_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hH := congrFun (congrFun (singlePauli_isHermitian (p j)).eq (y j)) (x j)
  simpa [Matrix.conjTranspose_apply] using hH

/-- Product of two `n`-qubit Pauli string matrices factors coordinatewise. -/
theorem pauliTensor_mul_apply {n : ℕ} (p q : Fin n → PauliLetter) (y x : BitString n) :
    (pauliTensor p * pauliTensor q) y x =
      ∏ j : Fin n, (singlePauli (p j) * singlePauli (q j)) (y j) (x j) := by
  rw [Matrix.mul_apply]
  let f : Fin n → Bool → ℂ := fun j b => singlePauli (p j) (y j) b * singlePauli (q j) b (x j)
  have h1 : (∑ z : BitString n, pauliTensor p y z * pauliTensor q z x) =
      ∑ z : Fin n → Bool, ∏ j : Fin n, f j (z j) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [pauliTensor_apply, Finset.prod_mul_distrib, f]
  rw [h1, ← Fintype.prod_sum f]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]

/-- Every `n`-qubit Pauli string squares to the identity. -/
theorem pauliTensor_mul_self {n : ℕ} (p : Fin n → PauliLetter) :
    pauliTensor p * pauliTensor p = 1 := by
  ext y x
  rw [pauliTensor_mul_apply, Matrix.one_apply]
  simp only [singlePauli_mul_self, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · rw [ite_eq_right (fun h' => absurd h' h)]
    have hex : ∃ j : Fin n, y j ≠ x j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Every `n`-qubit Pauli string is unitary. -/
theorem pauliTensor_mem_unitaryGroup {n : ℕ} (p : Fin n → PauliLetter) :
    pauliTensor p ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, (pauliTensor_isHermitian p).eq]
  exact pauliTensor_mul_self p

/-- Hilbert-Schmidt orthogonality of the `4^n` Pauli strings:
`Tr(P Q) = 2^n` if `P = Q` and `0` otherwise. -/
theorem trace_pauliTensor_mul {n : ℕ} (p q : Fin n → PauliLetter) :
    (pauliTensor p * pauliTensor q).trace = if p = q then (2 : ℂ) ^ n else 0 := by
  rw [Matrix.trace]
  let f : Fin n → Bool → ℂ := fun j b => (singlePauli (p j) * singlePauli (q j)) b b
  have h1 : (∑ x : BitString n, (pauliTensor p * pauliTensor q).diag x) =
      ∑ x : Fin n → Bool, ∏ j : Fin n, f j (x j) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact pauliTensor_mul_apply p q x x
  rw [h1, ← Fintype.prod_sum f]
  have hcoord : ∀ j : Fin n, (∑ b : Bool, f j b) = if p j = q j then (2 : ℂ) else 0 :=
    fun j => trace_singlePauli_mul (p j) (q j)
  simp only [hcoord]
  by_cases h : p = q
  · subst h
    simp
  · rw [ite_eq_right (fun h' => absurd h' h)]
    have hex : ∃ j : Fin n, p j ≠ q j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- The Pauli expansion coefficient `α_P(M) = 2^{-n} Tr(P M)` (`main.tex:574-575`,
`eq:alpha-def`). -/
noncomputable def pauliCoeff {n : ℕ} (M : Matrix (BitString n) (BitString n) ℂ)
    (p : Fin n → PauliLetter) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * (pauliTensor p * M).trace

/-- Completeness of the `n`-qubit Pauli basis: every `2^n × 2^n` complex matrix `M` satisfies
`M = ∑_{P ∈ 𝒫_n} α_P(M) P` (`main.tex:569`, `eq:Pauli-expansion`). -/
theorem eq_sum_pauliCoeff_smul_pauliTensor {n : ℕ}
    (M : Matrix (BitString n) (BitString n) ℂ) :
    M = ∑ p : Fin n → PauliLetter, pauliCoeff M p • pauliTensor p := by
  ext y x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliCoeff, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply]
  have hswap : (∑ p : Fin n → PauliLetter,
      ((2 : ℂ) ^ n)⁻¹ * (∑ z : BitString n, ∑ w : BitString n,
        pauliTensor p z w * M w z) * pauliTensor p y x) =
      ((2 : ℂ) ^ n)⁻¹ * ∑ z : BitString n, ∑ w : BitString n,
        M w z * ∑ p : Fin n → PauliLetter, pauliTensor p z w * pauliTensor p y x := by
    rw [Finset.mul_sum]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hswap]
  have hinner (z w : BitString n) :
      (∑ p : Fin n → PauliLetter, pauliTensor p z w * pauliTensor p y x) =
        if z = x ∧ w = y then (2 : ℂ) ^ n else 0 := by
    let f : Fin n → PauliLetter → ℂ := fun j P =>
      singlePauli P (z j) (w j) * singlePauli P (y j) (x j)
    have hprod : (∑ p : Fin n → PauliLetter, pauliTensor p z w * pauliTensor p y x) =
        ∑ p : Fin n → PauliLetter, ∏ j : Fin n, f j (p j) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [pauliTensor_apply, Finset.prod_mul_distrib, f]
    rw [hprod, ← Fintype.prod_sum f]
    have hcoord : ∀ j : Fin n, (∑ P : PauliLetter, f j P) =
        if z j = x j ∧ w j = y j then (2 : ℂ) else 0 := fun j =>
      sum_singlePauli_mul (z j) (w j) (y j) (x j)
    simp only [hcoord]
    by_cases h : z = x ∧ w = y
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right (fun h' => absurd h' h)]
      have hex : ∃ j : Fin n, ¬(z j = x j ∧ w j = y j) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun j => (hall j).1, funext fun j => (hall j).2⟩
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  simp_rw [hinner]
  rw [Finset.sum_eq_single x
    (fun z _ hz => Finset.sum_eq_zero fun w _ => by simp [hz]) (by simp)]
  rw [Finset.sum_eq_single y
    (fun w _ hw => by simp [hw]) (by simp)]
  simp only [and_self, ↓reduceIte]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2]

/-- The identity Pauli string `I^{⊗ n}` (`main.tex:578`). -/
def pauliId (n : ℕ) : Fin n → PauliLetter :=
  fun _ => .I

/-- The single-qubit `Z` string `Z_k = I^{⊗ k} ⊗ Z ⊗ I^{⊗ (n - 1 - k)}` (`main.tex:581`,
`eq:Zj-def`, 0-indexed). -/
def singleZ {n : ℕ} (k : Fin n) : Fin n → PauliLetter :=
  fun j => if j = k then .Z else .I

/-- The set `Z_P ⊆ Fin n` of positions where `p` has a `Z` factor (`main.tex:603`). -/
def zSupport {n : ℕ} (p : Fin n → PauliLetter) : Finset (Fin n) :=
  Finset.univ.filter fun j => p j = .Z

/-- `pauliTensor (pauliId n)` is the `2^n × 2^n` identity matrix. -/
theorem pauliTensor_pauliId (n : ℕ) :
    pauliTensor (pauliId n) = (1 : Matrix (BitString n) (BitString n) ℂ) := by
  ext y x
  rw [pauliTensor_apply, Matrix.one_apply]
  simp only [pauliId, singlePauli, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right (fun h' => absurd h' h)]
    have hex : ∃ j : Fin n, y j ≠ x j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Diagonal entries of a `Z`-only Pauli string agree with `Cslib.Quantum.pauliZPow`. -/
theorem pauliTensor_eq_pauliZPow {n : ℕ} {p : Fin n → PauliLetter}
    (hp : ∀ j, p j = .I ∨ p j = .Z) :
    pauliTensor p = Cslib.Quantum.pauliZPow (fun j => decide (p j = .Z)) := by
  ext y x
  rw [pauliTensor_apply, Cslib.Quantum.pauliZPow_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    have hdot : (Cslib.BitString.signVal ((fun j => decide (p j = .Z)) ⬝ᵥ y) : ℂ) =
        ∏ j : Fin n, (if p j = .Z then (if y j then (-1 : ℂ) else 1) else 1) := by
      have hreal : Cslib.BitString.signVal ((fun j => decide (p j = .Z)) ⬝ᵥ y) =
          ∏ j : Fin n, Cslib.BitString.signVal (decide (p j = .Z) && y j) := by
        rw [dotProduct]
        change Cslib.BitString.signVal (∑ j : Fin n, (decide (p j = .Z) && y j)) = _
        have hxor : ∀ s : Finset (Fin n),
            Cslib.BitString.signVal (∑ j ∈ s, (decide (p j = .Z) && y j)) =
              ∏ j ∈ s, Cslib.BitString.signVal (decide (p j = .Z) && y j) := by
          intro s
          induction s using Finset.cons_induction with
          | empty =>
            rw [Finset.sum_empty, Finset.prod_empty]
            exact Cslib.BitString.signVal_false
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.prod_cons, ← ih]
            exact Cslib.BitString.signVal_xor _ _
        exact hxor Finset.univ
      rw [hreal, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rcases hp j with hI | hZ
      · simp [hI, Cslib.BitString.signVal_false]
      · cases hy : y j <;> simp [hZ, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
    rw [hdot]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases hp j with hI | hZ
    · simp [hI, singlePauli]
    · cases hy : y j <;> simp [hZ, singlePauli, Cslib.Quantum.pauliZ_apply]
  · rw [ite_eq_right (fun h' => absurd h' hyx)]
    have hex : ∃ j : Fin n, y j ≠ x j := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rcases hp j with hI | hZ
    · simp [hI, singlePauli, hj]
    · simp [hZ, singlePauli, Cslib.Quantum.pauliZ_apply, hj]

/-! ### Lemma 2: Pauli Expansion of Arithmetic-Progression Diagonal Matrices -/

/-- For a diagonal matrix `D = diag(d)`, the Pauli coefficient simplifies to
`α_P = 2^{-n} ∑_x d(x) ⟨x|P|x⟩` (`main.tex:574-575`, `eq:alpha-def`). -/
theorem pauliCoeff_diagonal {n : ℕ} (d : BitString n → ℂ) (p : Fin n → PauliLetter) :
    pauliCoeff (Matrix.diagonal d) p =
      ((2 : ℂ) ^ n)⁻¹ * ∑ x : BitString n, d x * pauliTensor p x x := by
  rw [pauliCoeff, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
  simp [mul_comm]

/-- If a Pauli string `P` contains any `X` or `Y` factor, all its diagonal entries vanish
(`main.tex:589-592`, `eq:XY-diagonal-zero`). -/
theorem pauliTensor_diag_eq_zero_of_xy {n : ℕ} {p : Fin n → PauliLetter}
    (hxy : ∃ j : Fin n, p j = .X ∨ p j = .Y) (x : BitString n) :
    pauliTensor p x x = 0 := by
  obtain ⟨j, hj⟩ := hxy
  rw [pauliTensor_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rcases hj with hX | hY
  · simp [hX, singlePauli, Cslib.Quantum.pauliX_apply]
  · simp [hY, singlePauli, Cslib.Quantum.pauliY_apply]

/-- Any Pauli string containing an `X` or `Y` factor has coefficient `0` in the Pauli expansion of
any diagonal matrix (`main.tex:596-599`, `eq:alpha-zero-XY`). -/
theorem pauliCoeff_diagonal_eq_zero_of_xy {n : ℕ} (d : BitString n → ℂ)
    {p : Fin n → PauliLetter} (hxy : ∃ j : Fin n, p j = .X ∨ p j = .Y) :
    pauliCoeff (Matrix.diagonal d) p = 0 := by
  rw [pauliCoeff_diagonal]
  simp [pauliTensor_diag_eq_zero_of_xy hxy]

/-- The uniform expectation `𝔼[f]` over `{0, 1}^n` (`main.tex:625-643`). -/
noncomputable def unifExpect {n : ℕ} (f : BitString n → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, f x

/-- The parity character `s_x = ∏_{j ∈ S} (-1)^{x_j}` (`main.tex:613-615`, `eq:sx-def`,
`eq:sx-product`). -/
def zSign {n : ℕ} (S : Finset (Fin n)) (x : BitString n) : ℝ :=
  ∏ j ∈ S, if x j then (-1 : ℝ) else 1

/-- For an `I`/`Z`-only Pauli string `P`, its diagonal entry `⟨x|P|x⟩` equals `zSign (zSupport p) x`
(`main.tex:613-615`, `eq:sx-def`). -/
theorem pauliTensor_diag_eq_zSign {n : ℕ} {p : Fin n → PauliLetter}
    (hp : ∀ j, p j = .I ∨ p j = .Z) (x : BitString n) :
    pauliTensor p x x = (zSign (zSupport p) x : ℂ) := by
  rw [pauliTensor_apply, zSign, Complex.ofReal_prod, zSupport, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases hp j with hI | hZ
  · simp [hI, singlePauli]
  · cases hx : x j <;> simp [hZ, singlePauli, Cslib.Quantum.pauliZ_apply]

private theorem sum_prod_bitString {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ x : BitString n, ∏ j : Fin n, g j (x j) = ∏ j : Fin n, (g j false + g j true) := by
  rw [← Fintype.prod_sum g]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, add_comm]

/-- Computation of `𝔼[s_x]`: equals `1` if `S = ∅` and `0` if `S ≠ ∅`
(`main.tex:672-680`, `eq:Esx-cases`). -/
theorem unifExpect_zSign {n : ℕ} (S : Finset (Fin n)) :
    unifExpect (zSign S) = if S = ∅ then 1 else 0 := by
  rw [unifExpect]
  let g : Fin n → Bool → ℝ := fun j b =>
    if j ∈ S then (if b then (-1 : ℝ) else 1) else 1
  have hprod : (∑ x : BitString n, zSign S x) =
      ∑ x : BitString n, ∏ j : Fin n, g j (x j) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [zSign, g, Finset.prod_ite_mem, Finset.univ_inter]
  rw [hprod, sum_prod_bitString g]
  have hcoord : ∀ j : Fin n, g j false + g j true = if j ∈ S then (0 : ℝ) else 2 := by
    intro j
    by_cases hj : j ∈ S <;> simp [g, hj]; norm_num
  simp only [hcoord]
  by_cases hS : S = ∅
  · subst hS
    simp
  · rw [ite_eq_right (fun h' => absurd h' hS)]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]

/-- Computation of `𝔼[x_k s_x]` in all regimes (`main.tex:772-780`, `eq:Exksx-summary`):
`1/2` if `S = ∅`, `-1/2` if `S = {k}`, and `0` otherwise. -/
theorem unifExpect_bit_mul_zSign {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    unifExpect (fun x => ((x k).toNat : ℝ) * zSign S x) =
      if S = ∅ then (1 / 2 : ℝ)
      else if S = {k} then -(1 / 2 : ℝ)
      else 0 := by
  rw [unifExpect]
  let g : Fin n → Bool → ℝ := fun j b =>
    (if j = k then (b.toNat : ℝ) else 1) *
      (if j ∈ S then (if b then (-1 : ℝ) else 1) else 1)
  have hprod : (∑ x : BitString n, ((x k).toNat : ℝ) * zSign S x) =
      ∑ x : BitString n, ∏ j : Fin n, g j (x j) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k (fun j => ((x j).toNat : ℝ))]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    simp only [zSign, Finset.prod_ite_mem, Finset.univ_inter]
  rw [hprod, sum_prod_bitString g]
  have hg : ∀ j : Fin n, g j false + g j true =
      if j = k then (if j ∈ S then (-1 : ℝ) else 1)
      else (if j ∈ S then 0 else 2) := by
    intro j
    by_cases hjk : j = k <;> by_cases hjS : j ∈ S <;> simp [g, hjk, hjS]; norm_num
  simp only [hg]
  have hsplit : (∏ j : Fin n,
      if j = k then (if j ∈ S then (-1 : ℝ) else 1) else (if j ∈ S then 0 else 2)) =
      (if k ∈ S then (-1 : ℝ) else 1) *
        ∏ j ∈ Finset.univ.erase k, (if j ∈ S then (0 : ℝ) else 2) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  rw [hsplit]
  have h2pow : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) := by
    have hklt := k.isLt
    have hn : 1 ≤ n := by omega
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow, mul_inv]
    have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne]
  have hcard : (Finset.univ.erase k).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.notMem_empty, ↓reduceIte, one_mul, Finset.prod_const, hcard]
    exact h2pow
  · rw [ite_eq_right (fun h' => absurd h' hS)]
    by_cases hSk : S = {k}
    · subst hSk
      simp only [Finset.mem_singleton, ↓reduceIte]
      have hprod2 : (∏ j ∈ Finset.univ.erase k, if j = k then (0 : ℝ) else (2 : ℝ)) =
          (2 : ℝ) ^ (n - 1) := by
        calc (∏ j ∈ Finset.univ.erase k, if j = k then (0 : ℝ) else (2 : ℝ))
            = ∏ _j ∈ Finset.univ.erase k, (2 : ℝ) :=
              Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
          _ = (2 : ℝ) ^ (n - 1) := by rw [Finset.prod_const, hcard]
      rw [hprod2]
      linarith [h2pow]
    · rw [ite_eq_right (fun h' => absurd h' hSk)]
      have hex : ∃ j ∈ Finset.univ.erase k, j ∈ S := by
        by_contra hall
        push Not at hall
        have hsub : S ⊆ {k} := by
          intro j hj
          rw [Finset.mem_singleton]
          by_contra hne
          exact hall j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩) hj
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hjk : j = k := Finset.mem_singleton.mp (hsub hj)
        exact hSk (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (hjk ▸ hj)))
      obtain ⟨j, hj_erase, hjS⟩ := hex
      have hzero : (∏ i ∈ Finset.univ.erase k, if i ∈ S then (0 : ℝ) else 2) = 0 :=
        Finset.prod_eq_zero hj_erase (by simp [hjS])
      rw [hzero, mul_zero, mul_zero]

private theorem sum_pow_two_fin (n : ℕ) :
    ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    ring

/-- Expansion of `α_P` for an `I`/`Z`-only Pauli string `P` on `apDiagMatrix a₀ δ` in terms of
uniform expectations (`main.tex:648-651`, `eq:alpha-expanded`). -/
theorem pauliCoeff_apDiag_eq_expect {n : ℕ} (a₀ δ : ℝ) {p : Fin n → PauliLetter}
    (hp : ∀ j, p j = .I ∨ p j = .Z) :
    pauliCoeff (apDiagMatrix a₀ δ) p =
      ((a₀ * unifExpect (zSign (zSupport p)) +
        δ * ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) *
          unifExpect (fun x => ((x k).toNat : ℝ) * zSign (zSupport p) x) : ℝ) : ℂ) := by
  rw [apDiagMatrix_eq_diagonal, pauliCoeff_diagonal]
  have hreal : ((2 : ℂ) ^ n)⁻¹ * ∑ x : BitString n, (apSeq a₀ δ x : ℂ) * pauliTensor p x x =
      ((unifExpect (fun x => apSeq a₀ δ x * zSign (zSupport p) x) : ℝ) : ℂ) := by
    rw [unifExpect]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pauliTensor_diag_eq_zSign hp x]
  rw [hreal]
  congr 1
  rw [unifExpect]
  have hexpand : (∑ x : BitString n, apSeq a₀ δ x * zSign (zSupport p) x) =
      a₀ * (∑ x : BitString n, zSign (zSupport p) x) +
        δ * ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) *
          ∑ x : BitString n, ((x k).toNat : ℝ) * zSign (zSupport p) x := by
    have hx : ∀ x : BitString n,
        apSeq a₀ δ x * zSign (zSupport p) x =
          a₀ * zSign (zSupport p) x +
            δ * ∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) *
              (((x k).toNat : ℝ) * zSign (zSupport p) x) := by
      intro x
      rw [apSeq_apply, Cslib.BitString.val_equivFin_eq_sum]
      push_cast
      rw [add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
  rw [hexpand, mul_add]
  congr 1
  · rw [unifExpect]; ring
  · rw [← mul_assoc, mul_comm ((2 : ℝ) ^ n)⁻¹ δ, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [unifExpect]
    ring

/-- Case A of Lemma 2 (`main.tex:809-812`, `eq:alpha-identity-final`):
`α_{I^{⊗ n}} = a₀ + δ (2^n - 1) / 2`. -/
theorem pauliCoeff_apDiag_id (n : ℕ) (a₀ δ : ℝ) :
    pauliCoeff (apDiagMatrix (n := n) a₀ δ) (pauliId n) =
      ((a₀ + δ * (((2 : ℝ) ^ n - 1) / 2) : ℝ) : ℂ) := by
  have hp : ∀ j : Fin n, pauliId n j = .I ∨ pauliId n j = .Z := fun _ => Or.inl rfl
  have hsupp : zSupport (pauliId n) = ∅ := by
    ext j; simp [zSupport, pauliId]
  rw [pauliCoeff_apDiag_eq_expect a₀ δ hp, hsupp, unifExpect_zSign]
  simp only [↓reduceIte, mul_one, unifExpect_bit_mul_zSign]
  congr 1
  have hsum : (∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) * (1 / 2 : ℝ)) = ((2 : ℝ) ^ n - 1) / 2 := by
    rw [← Finset.sum_mul, sum_pow_two_fin]
    ring
  rw [hsum]

/-- Case B of Lemma 2 (`main.tex:838-841`, `eq:alpha-Zj-final`):
`α_{Z_k} = -δ · 2^k / 2` (matching `-d · 2^{j - 2}` for 1-indexed `j = k + 1`). -/
theorem pauliCoeff_apDiag_singleZ {n : ℕ} (a₀ δ : ℝ) (k : Fin n) :
    pauliCoeff (apDiagMatrix (n := n) a₀ δ) (singleZ k) =
      ((-(δ * (2 : ℝ) ^ (k : ℕ) / 2) : ℝ) : ℂ) := by
  have hp : ∀ j : Fin n, singleZ k j = .I ∨ singleZ k j = .Z := by
    intro j
    by_cases h : j = k
    · exact Or.inr (by simp [singleZ, h])
    · exact Or.inl (by simp [singleZ, h])
  have hsupp : zSupport (singleZ k) = {k} := by
    ext j
    by_cases h : j = k <;> simp [zSupport, singleZ, h]
  rw [pauliCoeff_apDiag_eq_expect a₀ δ hp, hsupp, unifExpect_zSign]
  have hne : ({k} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty k
  simp only [hne, ↓reduceIte, mul_zero, zero_add, unifExpect_bit_mul_zSign]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]; ring
  · intro j _ hjk
    have hsing : ({k} : Finset (Fin n)) ≠ {j} := fun h =>
      hjk (Finset.singleton_injective h).symm
    simp [hsing]
  · simp

/-- Case C of Lemma 2 (`main.tex:850-854`, `eq:alpha-rge2`):
if `P` is an `I`/`Z` Pauli string with `|Z_P| ≥ 2`, then `α_P = 0`. -/
theorem pauliCoeff_apDiag_eq_zero_of_card_ge_two {n : ℕ} (a₀ δ : ℝ)
    {p : Fin n → PauliLetter} (hp : ∀ j, p j = .I ∨ p j = .Z)
    (hcard : 2 ≤ (zSupport p).card) :
    pauliCoeff (apDiagMatrix (n := n) a₀ δ) p = 0 := by
  rw [pauliCoeff_apDiag_eq_expect a₀ δ hp, unifExpect_zSign]
  have hne : zSupport p ≠ ∅ := by
    intro h; rw [h, Finset.card_empty] at hcard; omega
  have hnsing : ∀ k : Fin n, zSupport p ≠ {k} := by
    intro k h; rw [h, Finset.card_singleton] at hcard; omega
  simp only [hne, ↓reduceIte, mul_zero, zero_add, unifExpect_bit_mul_zSign]
  have hsum0 : (∑ k : Fin n, (2 : ℝ) ^ (k : ℕ) *
      if zSupport p = {k} then -(1 / 2 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ => by simp [hnsing k]
  rw [hsum0, mul_zero, Complex.ofReal_zero]

/-- **Lemma 2 (`main.tex:554-584`, `lemma: 2`)**: In the Pauli expansion of an
arithmetic-progression diagonal matrix `D = ∑_x (a₀ + δ x) |x⟩⟨x|`, the only Pauli strings with
nonzero coefficient `α_P` are the identity `I^{⊗ n}` and the single-qubit `Z` strings `Z_k`
(`k : Fin n`). -/
theorem lemma2_pauli_support {n : ℕ} (a₀ δ : ℝ) {p : Fin n → PauliLetter}
    (h : pauliCoeff (apDiagMatrix (n := n) a₀ δ) p ≠ 0) :
    p = pauliId n ∨ ∃ k : Fin n, p = singleZ k := by
  have hpIZ : ∀ j : Fin n, p j = .I ∨ p j = .Z := by
    intro j
    cases hjp : p j
    · exact Or.inl rfl
    · exfalso
      rw [apDiagMatrix_eq_diagonal] at h
      exact h (pauliCoeff_diagonal_eq_zero_of_xy _ ⟨j, Or.inl hjp⟩)
    · exfalso
      rw [apDiagMatrix_eq_diagonal] at h
      exact h (pauliCoeff_diagonal_eq_zero_of_xy _ ⟨j, Or.inr hjp⟩)
    · exact Or.inr rfl
  have hcard_lt : (zSupport p).card < 2 := by
    by_contra hge
    push Not at hge
    exact h (pauliCoeff_apDiag_eq_zero_of_card_ge_two a₀ δ hpIZ hge)
  have hle : (zSupport p).card ≤ 1 := Nat.lt_succ_iff.mp hcard_lt
  rcases Nat.eq_zero_or_pos (zSupport p).card with h0 | hpos
  · left
    have hempty : zSupport p = ∅ := Finset.card_eq_zero.mp h0
    funext j
    rcases hpIZ j with hI | hZ
    · exact hI
    · exfalso
      have hj : j ∈ zSupport p := by simp [zSupport, hZ]
      rw [hempty] at hj
      exact Finset.notMem_empty j hj
  · right
    have h1 : (zSupport p).card = 1 := le_antisymm hle hpos
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
    refine ⟨k, funext fun j => ?_⟩
    by_cases hjk : j = k
    · subst hjk
      have hmem : j ∈ zSupport p := by rw [hk]; exact Finset.mem_singleton_self j
      simpa [zSupport, singleZ] using hmem
    · have hnotmem : j ∉ zSupport p := by
        rw [hk, Finset.mem_singleton]
        exact hjk
      rcases hpIZ j with hI | hZ
      · simp [singleZ, hjk, hI]
      · exact absurd (by simp [zSupport, hZ]) hnotmem

/-- Exact Pauli decomposition of `apDiagMatrix a₀ δ` into `I^{⊗ n}` and the `n` single-qubit
`Z` operators (`main.tex:569`, `main.tex:809-841`). -/
theorem apDiagMatrix_eq_pauli_sum (n : ℕ) (a₀ δ : ℝ) :
    apDiagMatrix (n := n) a₀ δ =
      ((a₀ + δ * (((2 : ℝ) ^ n - 1) / 2) : ℝ) : ℂ) •
        (1 : Matrix (BitString n) (BitString n) ℂ) +
      ∑ k : Fin n, ((-(δ * (2 : ℝ) ^ (k : ℕ) / 2) : ℝ) : ℂ) • pauliTensor (singleZ k) := by
  have hS : (Finset.univ : Finset (Fin n → PauliLetter)) ⊇
      insert (pauliId n) (Finset.univ.image (singleZ (n := n))) := Finset.subset_univ _
  rw [eq_sum_pauliCoeff_smul_pauliTensor (apDiagMatrix (n := n) a₀ δ)]
  rw [← Finset.sum_subset hS]
  · have hnotmem : pauliId n ∉ Finset.univ.image (singleZ (n := n)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro k hk
      have h0 := congrFun hk k
      simp [singleZ, pauliId] at h0
    rw [Finset.sum_insert hnotmem, pauliCoeff_apDiag_id, pauliTensor_pauliId]
    congr 1
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [pauliCoeff_apDiag_singleZ]
    · intro k₁ _ k₂ _ heq
      have h1 := congrFun heq k₁
      simp only [singleZ, ↓reduceIte] at h1
      by_contra hne
      simp [hne] at h1
  · intro p _ hp
    have hcoeff : pauliCoeff (apDiagMatrix (n := n) a₀ δ) p = 0 := by
      by_contra hne
      rcases lemma2_pauli_support a₀ δ hne with rfl | ⟨k, rfl⟩
      · exact hp (Finset.mem_insert_self _ _)
      · exact hp (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    rw [hcoeff, zero_smul]

/-- Single-qubit specialization (`n = 1`, `main.tex:881-897`):
`diag(C, C + D) = ((2C + D) / 2) I + (-D / 2) Z`. -/
theorem apDiagMatrix_one_qubit (C D : ℝ) :
    apDiagMatrix (n := 1) C D =
      (((2 * C + D) / 2 : ℝ) : ℂ) • (1 : Matrix (BitString 1) (BitString 1) ℂ) +
      ((-(D / 2) : ℝ) : ℂ) • pauliTensor (singleZ (0 : Fin 1)) := by
  rw [apDiagMatrix_eq_pauli_sum 1 C D, Fin.sum_univ_one]
  have h1 : C + D * (((2 : ℝ) ^ (1 : ℕ) - 1) / 2) = (2 * C + D) / 2 := by norm_num; ring
  have h2 : -(D * (2 : ℝ) ^ ((0 : Fin 1) : ℕ) / 2) = -(D / 2) := by simp
  rw [h1, h2]

/-- Worked example (`main.tex:902`): for `C = 1, D = 1`, `L = diag(1, 2) = (3/2) I + (-1/2) Z`. -/
theorem apDiagMatrix_one_qubit_unit :
    apDiagMatrix (n := 1) 1 1 =
      ((3 / 2 : ℝ) : ℂ) • (1 : Matrix (BitString 1) (BitString 1) ℂ) +
      ((-(1 / 2) : ℝ) : ℂ) • pauliTensor (singleZ (0 : Fin 1)) := by
  rw [apDiagMatrix_one_qubit 1 1]
  norm_num

/-! ### Corollary: Pairwise Commutativity and Exact Single-Step Trotterization -/

/-- Any two `I`/`Z`-only Pauli strings commute (`main.tex:899-901`). -/
theorem commute_pauliTensor_of_IZ {n : ℕ} {p q : Fin n → PauliLetter}
    (hp : ∀ j, p j = .I ∨ p j = .Z) (hq : ∀ j, q j = .I ∨ q j = .Z) :
    Commute (pauliTensor p) (pauliTensor q) := by
  rw [pauliTensor_eq_pauliZPow hp, pauliTensor_eq_pauliZPow hq, Commute, SemiconjBy,
    Cslib.Quantum.pauliZPow_mul, Cslib.Quantum.pauliZPow_mul, add_comm]

/-- All single-qubit `Z` Pauli strings commute pairwise (`main.tex:899-901`). -/
theorem commute_pauliTensor_singleZ {n : ℕ} (j k : Fin n) :
    Commute (pauliTensor (singleZ j)) (pauliTensor (singleZ k)) := by
  refine commute_pauliTensor_of_IZ (fun i => ?_) (fun i => ?_)
  · by_cases h : i = j <;> simp [singleZ, h]
  · by_cases h : i = k <;> simp [singleZ, h]

/-- Single-wire embedding `Fin 1 ↪ Fin n` selecting qubit `k`. -/
def singleWireEmb {n : ℕ} (k : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := k
  inj' i j _ := Subsingleton.elim i j

/-- Application formula for `singleWireEmb`. -/
theorem singleWireEmb_apply {n : ℕ} (k : Fin n) (i : Fin 1) :
    singleWireEmb k i = k := by
  rfl

/-- Each single-qubit exponential `exp(-i (φ / 2) Z_k)` equals `gateRZ φ` placed on wire `k`
(`main.tex:903`). -/
theorem exp_singleZ_eq_place_gateRZ {n : ℕ} (k : Fin n) (φ : ℝ) :
    NormedSpace.exp ((-Complex.I * ((φ / 2 : ℝ) : ℂ)) • pauliTensor (singleZ k)) =
      (Cslib.Quantum.place (singleWireEmb k) (gateRZ φ) :
        Matrix (BitString n) (BitString n) ℂ) := by
  have hdiag : (-Complex.I * ((φ / 2 : ℝ) : ℂ)) • pauliTensor (singleZ k) =
      Matrix.diagonal fun x : BitString n =>
        Complex.I * ((if x k then φ / 2 else -(φ / 2) : ℝ) : ℂ) := by
    ext y x
    have hp : ∀ j : Fin n, singleZ k j = .I ∨ singleZ k j = .Z := fun j => by
      by_cases h : j = k <;> simp [singleZ, h]
    rw [Matrix.smul_apply, smul_eq_mul, pauliTensor_eq_pauliZPow hp,
      Cslib.Quantum.pauliZPow_apply, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      have hdot : (fun j => decide (singleZ k j = .Z)) ⬝ᵥ y = y k := by
        rw [dotProduct]
        rw [Finset.sum_eq_single k]
        · simp only [singleZ, ↓reduceIte, decide_true]; exact one_mul (y k)
        · intro j _ hjk
          simp only [singleZ, hjk, ↓reduceIte, reduceCtorEq, decide_false]
          exact zero_mul (y j)
        · simp
      rw [hdot]
      cases hyk : y k <;> simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
    · simp [hyx]
  rw [hdiag, exp_diagonal_complex]
  ext y x
  rw [Matrix.diagonal_apply, Cslib.Quantum.place_apply, gateRZ_apply]
  by_cases hyx : y = x
  · subst hyx
    simp [singleWireEmb_apply]
  · rw [ite_eq_right (fun h' => absurd h' hyx)]
    symm
    refine ite_eq_right_iff.mpr fun h1 => ite_eq_right_iff.mpr fun h2 => absurd ?_ hyx
    funext j
    by_cases hjk : j = k
    · subst hjk
      simpa [singleWireEmb_apply] using congrFun h2 0
    · exact h1 j (by rintro ⟨i, hi⟩; rw [singleWireEmb_apply] at hi; exact hjk hi.symm)

private theorem exp_smul_one_complex {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix ι ι ℂ)) = Complex.exp c • (1 : Matrix ι ι ℂ) := by
  have h1 : c • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ => c) := by
    ext y x
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [h1, exp_diagonal_complex]
  ext y x
  simp [Matrix.diagonal_apply, Matrix.one_apply]

private theorem exp_sum_list_of_commute {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (l : List α) (f : α → Matrix ι ι ℂ) (hcomm : ∀ a b, Commute (f a) (f b)) :
    NormedSpace.exp ((l.map f).sum) = (l.map fun a => NormedSpace.exp (f a)).prod := by
  induction l with
  | nil => simp [NormedSpace.exp_zero]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hct : Commute (f a) (t.map f).sum := by
      clear ih
      induction t with
      | nil => exact Commute.zero_right _
      | cons b s ihs =>
        simp only [List.map_cons, List.sum_cons]
        exact (hcomm a b).add_right ihs
    rw [Matrix.exp_add_of_commute _ _ hct, ih]

/-- **Corollary (`main.tex:899-901`) — Exact Single-Step Trotterization**:
Since all Pauli terms in `apDiagMatrix a₀ δ` commute pairwise, the exponential `exp(-i θ D)`
factors with zero Trotter error as a global phase times the product of `n` single-qubit `R_Z`
gates. -/
theorem exp_apDiagMatrix_eq_single_step_trotter (n : ℕ) (a₀ δ θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • apDiagMatrix (n := n) a₀ δ) =
      Complex.exp (-Complex.I * (θ : ℂ) * ((a₀ + δ * (((2 : ℝ) ^ n - 1) / 2) : ℝ) : ℂ)) •
        ((List.finRange n).map fun k : Fin n =>
          (Cslib.Quantum.place (singleWireEmb k)
            (gateRZ (-(θ * δ * (2 : ℝ) ^ (k : ℕ)))) :
              Matrix (BitString n) (BitString n) ℂ)).prod := by
  rw [apDiagMatrix_eq_pauli_sum n a₀ δ, smul_add, smul_smul, Finset.smul_sum]
  set cI : ℂ := -Complex.I * (θ : ℂ) * ((a₀ + δ * (((2 : ℝ) ^ n - 1) / 2) : ℝ) : ℂ)
  let term : Fin n → Matrix (BitString n) (BitString n) ℂ := fun k =>
    (-Complex.I * (θ : ℂ)) •
      (((-(δ * (2 : ℝ) ^ (k : ℕ) / 2) : ℝ) : ℂ) • pauliTensor (singleZ k))
  have hcommI : Commute (cI • (1 : Matrix (BitString n) (BitString n) ℂ))
      (∑ k : Fin n, term k) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.exp_add_of_commute _ _ hcommI, exp_smul_one_complex, Matrix.smul_mul, Matrix.one_mul]
  congr 1
  have hsum_eq : (∑ k : Fin n, term k) = ((List.finRange n).map term).sum := by
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    congr 1
    ext k
    simp
  rw [hsum_eq, exp_sum_list_of_commute]
  · congr 1
    refine List.map_congr_left fun k _ => ?_
    have harg : term k =
        (-Complex.I * (((-(θ * δ * (2 : ℝ) ^ (k : ℕ))) / 2 : ℝ) : ℂ)) •
          pauliTensor (singleZ k) := by
      simp only [term, smul_smul]
      congr 1
      push_cast
      ring
    rw [harg, exp_singleZ_eq_place_gateRZ]
  · intro j k
    simp only [term, smul_smul]
    exact ((commute_pauliTensor_singleZ j k).smul_left _).smul_right _

end Papers.arxiv_2512_17980
