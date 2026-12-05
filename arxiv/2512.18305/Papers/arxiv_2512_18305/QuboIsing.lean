module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remo Marini, Riccardo Arpe, "Cyber Risk
   Scoring with QUBO: A Quantum and Hybrid Benchmark Study", arXiv:2512.18305,
   https://arxiv.org/abs/2512.18305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2512_18305.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# QUBO Quadratic Form, Ising Equivalence, and Exact Binary Encodings

This module establishes the foundational QUBO and Ising mathematical equivalences underlying
Sections 2.2–2.3 of `arXiv:2512.18305` (`main.tex`):

- Exact identification of `quboEnergy Q x` (`main.tex:138`) with Mathlib's `Matrix.toQuadraticForm'`
  applied to the symmetrized QUBO matrix `quboSymMatrix Q` (`quboEnergy_eq_quadraticForm`).
- Bidirectional exact energy-preserving and minimizer-preserving equivalence between QUBO
  (`main.tex:138`) and the Ising spin model (`main.tex:217`) via `quboToIsing` and `isingToQubo`.
- Exact penalty-free 4-bit weighted binary encoding `(1, 2, 4, 2)` of the discrete risk-score
  domain `{1, …, 10}` (`main.tex:91`) and exact reduction of any symmetric quadratic energy
  `fs ⬝ᵥ (A *ᵥ fs) + lin ⬝ᵥ fs + c` on `{1, …, 10}^V` to a pure QUBO on `4 |V|` binary variables
  (`quadEnergy_decodeProfile_eq_quboEnergy`, `isMinOn_encodedQubo_iff_discrete`).
- Exact penalized one-hot encoding theorem (`oneHotPenalty_eq_zero_iff`,
  `isOneHot_of_isMinOn_penalized`, `isMinOn_discrete_of_isMinOn_penalized`).
-/

public section

namespace Papers.arxiv_2512_18305

open Matrix

/-! ### Quadratic Form Representation of QUBO (`main.tex:138`) -/

/-- Upper-triangular part of a QUBO matrix `Q`, zeroing strictly lower-triangular entries. -/
def quboUpperMatrix {V : Type*} [LinearOrder V] (Q : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then Q i j else 0

/-- Symmetrized QUBO matrix having diagonal entries `Q_{ii}` and off-diagonal entries
`Q_{min(i,j), max(i,j)} / 2`. -/
noncomputable def quboSymMatrix {V : Type*} [LinearOrder V] (Q : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then Q i i else if i < j then Q i j / 2 else Q j i / 2

/-- Entrywise formula for `quboUpperMatrix`. -/
theorem quboUpperMatrix_apply {V : Type*} [LinearOrder V] (Q : Matrix V V ℝ) (i j : V) :
    quboUpperMatrix Q i j = if i ≤ j then Q i j else 0 := by
  rfl

/-- Entrywise formula for `quboSymMatrix`. -/
theorem quboSymMatrix_apply {V : Type*} [LinearOrder V] (Q : Matrix V V ℝ) (i j : V) :
    quboSymMatrix Q i j =
      if i = j then Q i i else if i < j then Q i j / 2 else Q j i / 2 := by
  rfl

/-- `quboSymMatrix Q` is symmetric. -/
theorem quboSymMatrix_isSymm {V : Type*} [LinearOrder V] (Q : Matrix V V ℝ) :
    (quboSymMatrix Q).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, quboSymMatrix_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne1 : j ≠ i := ne_of_gt hlt
    have hne2 : i ≠ j := ne_of_lt hlt
    have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
    simp [hne1, hne2, hlt, hnot]
  · simp
  · have hne1 : j ≠ i := ne_of_lt hgt
    have hne2 : i ≠ j := ne_of_gt hgt
    have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
    simp [hne1, hne2, hgt, hnot]

/-- `quboEnergy Q x` equals the bilinear form `x ⬝ᵥ (quboUpperMatrix Q *ᵥ x)` on binary vectors. -/
theorem quboEnergy_eq_dotProduct_upper {V : Type*} [Fintype V] [LinearOrder V]
    (Q : Matrix V V ℝ) (x : V → Bool) :
    quboEnergy Q x = boolVec x ⬝ᵥ (quboUpperMatrix Q *ᵥ boolVec x) := by
  rw [quboEnergy_eq]
  simp only [dotProduct, Matrix.mulVec, boolVec_apply, quboUpperMatrix_apply, Finset.mul_sum]
  have hterm : ∀ i j : V,
      boolToReal (x i) * ((if i ≤ j then Q i j else 0) * boolToReal (x j)) =
        (if i = j then Q i i * boolToReal (x i) else 0) +
          (if i < j then Q i j * boolToReal (x i) * boolToReal (x j) else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hle : i ≤ j := le_of_lt hlt
      have hne : i ≠ j := ne_of_lt hlt
      simp only [hle, ↓reduceIte, hne, hlt, zero_add]
      ring
    · simp only [le_refl, ↓reduceIte, lt_irrefl, add_zero]
      have hsq := boolToReal_mul_self (x i)
      calc
        boolToReal (x i) * (Q i i * boolToReal (x i))
            = Q i i * (boolToReal (x i) * boolToReal (x i)) := by ring
        _ = Q i i * boolToReal (x i) := by rw [hsq]
    · have hnle : ¬ i ≤ j := not_le.mpr hgt
      have hne : i ≠ j := ne_of_gt hgt
      have hnlt : ¬ i < j := not_lt.mpr (le_of_lt hgt)
      simp [hnle, hne, hnlt]
  conv_rhs =>
    arg 2; ext i; arg 2; ext j
    rw [hterm i j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact identification of `quboEnergy Q x` (`main.tex:138`) with Mathlib's
`Matrix.toQuadraticForm'` applied to `quboSymMatrix Q`. -/
theorem quboEnergy_eq_quadraticForm {V : Type*} [Fintype V] [LinearOrder V]
    (Q : Matrix V V ℝ) (x : V → Bool) :
    quboEnergy Q x = Matrix.toQuadraticForm' (quboSymMatrix Q) (boolVec x) := by
  rw [Matrix.toQuadraticForm'_apply, quboEnergy_eq]
  simp only [dotProduct, Matrix.mulVec, boolVec_apply, quboSymMatrix_apply, Finset.mul_sum]
  have hsplit : ∀ i j : V,
      boolToReal (x i) *
          ((if i = j then Q i i else if i < j then Q i j / 2 else Q j i / 2) *
            boolToReal (x j)) =
        (if i = j then Q i i * boolToReal (x i) else 0) +
          ((if i < j then Q i j / 2 * boolToReal (x i) * boolToReal (x j) else 0) +
            (if j < i then Q j i / 2 * boolToReal (x j) * boolToReal (x i) else 0)) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : i ≠ j := ne_of_lt hlt
      have hnlt : ¬ j < i := not_lt.mpr (le_of_lt hlt)
      simp only [hne, ↓reduceIte, hlt, hnlt, zero_add, add_zero]
      ring
    · simp only [↓reduceIte, lt_irrefl, add_zero]
      have hsq := boolToReal_mul_self (x i)
      calc
        boolToReal (x i) * (Q i i * boolToReal (x i))
            = Q i i * (boolToReal (x i) * boolToReal (x i)) := by ring
        _ = Q i i * boolToReal (x i) := by rw [hsq]
    · have hne : i ≠ j := ne_of_gt hgt
      have hnlt : ¬ i < j := not_lt.mpr (le_of_lt hgt)
      simp only [hne, ↓reduceIte, hnlt, hgt, zero_add]
      ring
  conv_rhs =>
    arg 2; ext i; arg 2; ext j
    rw [hsplit i j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  have hswap :
      (∑ i : V, ∑ j : V, if j < i then Q j i / 2 * boolToReal (x j) * boolToReal (x i) else 0) =
        ∑ i : V, ∑ j : V,
          if i < j then Q i j / 2 * boolToReal (x i) * boolToReal (x j) else 0 := by
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-! ### Bidirectional QUBO–Ising Equivalence (`main.tex:138, 217`) -/

/-- Canonical Ising spin Hamiltonian equivalent to a QUBO matrix `Q` under `s_i = 2 x_i - 1`
(`main.tex:217`). -/
noncomputable def quboToIsing {V : Type*} [Fintype V] [LinearOrder V]
    (Q : Matrix V V ℝ) : IsingHamiltonian V where
  field := fun i ↦
    Q i i / 2 + (∑ j : V, if i < j then Q i j / 4 else 0) +
      ∑ j : V, if j < i then Q j i / 4 else 0
  coupling := Matrix.of fun i j ↦ Q i j / 4
  offset := (∑ i : V, Q i i / 2) + ∑ i : V, ∑ j : V, if i < j then Q i j / 4 else 0

/-- Exact energy identity `quboEnergy Q x = isingEnergy (quboToIsing Q) x` for all binary
configurations `x : V → Bool` (`main.tex:217`). -/
theorem quboEnergy_eq_isingEnergy {V : Type*} [Fintype V] [LinearOrder V]
    (Q : Matrix V V ℝ) (x : V → Bool) :
    quboEnergy Q x = isingEnergy (quboToIsing Q) x := by
  rw [quboEnergy_eq, isingEnergy_eq]
  change _ = ((∑ i : V, Q i i / 2) + ∑ i : V, ∑ j : V, if i < j then Q i j / 4 else 0) +
      (∑ i : V,
        (Q i i / 2 + (∑ j : V, if i < j then Q i j / 4 else 0) +
          ∑ j : V, if j < i then Q j i / 4 else 0) * spinVal (x i)) +
      ∑ i : V, ∑ j : V, if i < j then (Q i j / 4) * spinVal (x i) * spinVal (x j) else 0
  have h1 : ∀ i : V, Q i i * boolToReal (x i) = Q i i / 2 + Q i i / 2 * spinVal (x i) := by
    intro i
    rw [boolToReal_eq_spinVal_add_one_div_two]
    ring
  have h2 : ∀ i j : V,
      (if i < j then Q i j * boolToReal (x i) * boolToReal (x j) else 0) =
        (if i < j then Q i j / 4 else 0) +
          (if i < j then (Q i j / 4) * spinVal (x i) else 0) +
          (if i < j then (Q i j / 4) * spinVal (x j) else 0) +
          (if i < j then (Q i j / 4) * spinVal (x i) * spinVal (x j) else 0) := by
    intro i j
    split_ifs
    · rw [boolToReal_eq_spinVal_add_one_div_two, boolToReal_eq_spinVal_add_one_div_two]
      ring
    · ring
  have hswap :
      (∑ i : V, ∑ j : V, if i < j then Q i j / 4 * spinVal (x j) else 0) =
        ∑ i : V, (∑ j : V, if j < i then Q j i / 4 else 0) * spinVal (x i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hleft :
      (∑ i : V, ∑ j : V, if i < j then Q i j / 4 * spinVal (x i) else 0) =
        ∑ i : V, (∑ j : V, if i < j then Q i j / 4 else 0) * spinVal (x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  conv_lhs =>
    arg 1; arg 2; ext i; rw [h1 i]
  conv_lhs =>
    arg 2; arg 2; ext i; arg 2; ext j; rw [h2 i j]
  simp only [Finset.sum_add_distrib, add_mul]
  rw [hleft, hswap]
  ring

/-- QUBO matrix associated with an Ising spin Hamiltonian `H` under `s_i = 2 x_i - 1`. -/
def isingToQubo {V : Type*} [Fintype V] [LinearOrder V]
    (H : IsingHamiltonian V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      2 * H.field i - 2 * (∑ k : V, if i < k then H.coupling i k else 0) -
        2 * (∑ k : V, if k < i then H.coupling k i else 0)
    else
      4 * H.coupling i j

/-- Constant energy offset in the Ising-to-QUBO reduction. -/
def isingToQuboOffset {V : Type*} [Fintype V] [LinearOrder V]
    (H : IsingHamiltonian V) : ℝ :=
  H.offset - ∑ i : V, H.field i + ∑ i : V, ∑ j : V, if i < j then H.coupling i j else 0

/-- Exact reverse energy identity `isingEnergy H s = quboEnergy (isingToQubo H) s + offset`
for all spin configurations `s : V → Bool` (`main.tex:217`). -/
theorem isingEnergy_eq_quboEnergy {V : Type*} [Fintype V] [LinearOrder V]
    (H : IsingHamiltonian V) (s : V → Bool) :
    isingEnergy H s = quboEnergy (isingToQubo H) s + isingToQuboOffset H := by
  rw [isingEnergy_eq, quboEnergy_eq]
  simp only [isingToQubo, isingToQuboOffset, Matrix.of_apply, ↓reduceIte]
  have hdiag_clean :
      (∑ i : V, ∑ j : V,
        if i < j then (if i = j then
          2 * H.field i - 2 * (∑ k : V, if i < k then H.coupling i k else 0) -
            2 * (∑ k : V, if k < i then H.coupling k i else 0)
          else 4 * H.coupling i j) * boolToReal (s i) * boolToReal (s j) else 0) =
      ∑ i : V, ∑ j : V,
        if i < j then 4 * H.coupling i j * boolToReal (s i) * boolToReal (s j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hlt heq
    · exact absurd heq (ne_of_lt hlt)
    · rfl
    · rfl
  rw [hdiag_clean]
  have h1 : ∀ i : V,
      H.field i * spinVal (s i) = 2 * H.field i * boolToReal (s i) - H.field i := by
    intro i
    rw [spinVal_eq_two_mul_boolToReal_sub_one]
    ring
  have h2 : ∀ i j : V,
      (if i < j then H.coupling i j * spinVal (s i) * spinVal (s j) else 0) =
        (if i < j then H.coupling i j else 0) -
          (if i < j then 2 * H.coupling i j * boolToReal (s i) else 0) -
          (if i < j then 2 * H.coupling i j * boolToReal (s j) else 0) +
          (if i < j then 4 * H.coupling i j * boolToReal (s i) * boolToReal (s j) else 0) := by
    intro i j
    split_ifs
    · rw [spinVal_eq_two_mul_boolToReal_sub_one, spinVal_eq_two_mul_boolToReal_sub_one]
      ring
    · ring
  have hleft :
      (∑ i : V, ∑ j : V, if i < j then 2 * H.coupling i j * boolToReal (s i) else 0) =
        ∑ i : V, 2 * (∑ k : V, if i < k then H.coupling i k else 0) * boolToReal (s i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have hswap :
      (∑ i : V, ∑ j : V, if i < j then 2 * H.coupling i j * boolToReal (s j) else 0) =
        ∑ i : V, 2 * (∑ k : V, if k < i then H.coupling k i else 0) * boolToReal (s i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  conv_lhs =>
    arg 1; arg 2; arg 2; ext i; rw [h1 i]
  conv_lhs =>
    arg 2; arg 2; ext i; arg 2; ext j; rw [h2 i j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul]
  rw [hleft, hswap]
  ring

/-- Global minimizers of `quboEnergy Q` coincide identically with global minimizers of
`isingEnergy (quboToIsing Q)` (`main.tex:217`). -/
theorem isMinOn_quboEnergy_iff_isingEnergy {V : Type*} [Fintype V] [LinearOrder V]
    (Q : Matrix V V ℝ) (x : V → Bool) :
    IsMinOn (quboEnergy Q) Set.univ x ↔ IsMinOn (isingEnergy (quboToIsing Q)) Set.univ x := by
  simp only [isMinOn_univ_iff, quboEnergy_eq_isingEnergy]

/-- Global minimizers of `isingEnergy H` coincide identically with global minimizers of
`quboEnergy (isingToQubo H)` (`main.tex:217`). -/
theorem isMinOn_isingEnergy_iff_quboEnergy {V : Type*} [Fintype V] [LinearOrder V]
    (H : IsingHamiltonian V) (s : V → Bool) :
    IsMinOn (isingEnergy H) Set.univ s ↔ IsMinOn (quboEnergy (isingToQubo H)) Set.univ s := by
  simp only [isMinOn_univ_iff, isingEnergy_eq_quboEnergy, add_le_add_iff_right]

/-! ### Exact 4-Bit Weighted Binary Encoding of `{1, …, 10}` and Quadratic-to-QUBO Reduction -/

/-- Natural-number bit weights `(1, 2, 4, 2)` giving an exact penalty-free surjection
`{0, 1}^4 ↠ {1, …, 10}` via `1 + 1·b₀ + 2·b₁ + 4·b₂ + 2·b₃`. -/
def scoreBitWeightNat (k : Fin 4) : ℕ :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 2

/-- Real-valued bit weights `(1, 2, 4, 2)` for exact 4-bit score decoding. -/
def scoreBitWeight (k : Fin 4) : ℝ :=
  (scoreBitWeightNat k : ℝ)

/-- Decoded offset in `{0, …, 9}` from four binary variables. -/
def decodeScoreOffsetNat (b : Fin 4 → Bool) : ℕ :=
  ∑ k : Fin 4, scoreBitWeightNat k * (b k).toNat

/-- Every 4-bit weighted sum `1·b₀ + 2·b₁ + 4·b₂ + 2·b₃` is strictly less than `10`. -/
theorem decodeScoreOffsetNat_lt_ten (b : Fin 4 → Bool) :
    decodeScoreOffsetNat b < 10 := by
  unfold decodeScoreOffsetNat
  rw [Fin.sum_univ_four]
  have hw0 : scoreBitWeightNat 0 = 1 := rfl
  have hw1 : scoreBitWeightNat 1 = 2 := rfl
  have hw2 : scoreBitWeightNat 2 = 4 := rfl
  have hw3 : scoreBitWeightNat 3 = 2 := rfl
  rw [hw0, hw1, hw2, hw3]
  have h0 : (b 0).toNat ≤ 1 := by cases b 0 <;> decide
  have h1 : (b 1).toNat ≤ 1 := by cases b 1 <;> decide
  have h2 : (b 2).toNat ≤ 1 := by cases b 2 <;> decide
  have h3 : (b 3).toNat ≤ 1 := by cases b 3 <;> decide
  omega

/-- Discrete risk score in `Fin 10` decoded from a 4-bit assignment. -/
def decodeScoreFin (b : Fin 4 → Bool) : Fin 10 :=
  ⟨decodeScoreOffsetNat b, decodeScoreOffsetNat_lt_ten b⟩

/-- Real risk score `1 + ∑ k, w_k b_k` decoded from a 4-bit assignment. -/
def decodeScore (b : Fin 4 → Bool) : ℝ :=
  1 + ∑ k : Fin 4, scoreBitWeight k * boolToReal (b k)

/-- `decodeScore b` matches `scoreVal (decodeScoreFin b)` for every 4-bit vector `b`. -/
theorem decodeScore_eq_scoreVal (b : Fin 4 → Bool) :
    decodeScore b = scoreVal (decodeScoreFin b) := by
  rw [scoreVal_eq]
  unfold decodeScore decodeScoreFin decodeScoreOffsetNat scoreBitWeight
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_mul]
  congr 1
  cases b k <;> simp

/-- Every integer risk score `r ∈ {1, …, 10}` admits an exact 4-bit encoding (surjectivity with
zero infeasible binary states). -/
theorem decodeScoreFin_surjective : Function.Surjective decodeScoreFin := by
  intro r
  have hcheck : ∀ b : Fin 4 → Bool,
      (decodeScoreFin b).val =
        (b 0).toNat + 2 * (b 1).toNat + 4 * (b 2).toNat + 2 * (b 3).toNat := by
    intro b
    change decodeScoreOffsetNat b = _
    unfold decodeScoreOffsetNat
    rw [Fin.sum_univ_four]
    have hw0 : scoreBitWeightNat 0 = 1 := rfl
    have hw1 : scoreBitWeightNat 1 = 2 := rfl
    have hw2 : scoreBitWeightNat 2 = 4 := rfl
    have hw3 : scoreBitWeightNat 3 = 2 := rfl
    rw [hw0, hw1, hw2, hw3]
    omega
  fin_cases r
  · refine ⟨![false, false, false, false], Fin.ext ?_⟩; rw [hcheck]; decide
  · refine ⟨![true, false, false, false], Fin.ext ?_⟩; rw [hcheck]; decide
  · refine ⟨![false, true, false, false], Fin.ext ?_⟩; rw [hcheck]; decide
  · refine ⟨![true, true, false, false], Fin.ext ?_⟩; rw [hcheck]; decide
  · refine ⟨![false, false, true, false], Fin.ext ?_⟩; rw [hcheck]; decide
  · refine ⟨![true, false, true, false], Fin.ext ?_⟩; rw [hcheck]; decide
  · refine ⟨![false, true, true, false], Fin.ext ?_⟩; rw [hcheck]; decide
  · refine ⟨![true, true, true, false], Fin.ext ?_⟩; rw [hcheck]; decide
  · refine ⟨![false, true, true, true], Fin.ext ?_⟩; rw [hcheck]; decide
  · refine ⟨![true, true, true, true], Fin.ext ?_⟩; rw [hcheck]; decide

/-- Decoded discrete score profile `V → Fin 10` from a `4 |V|`-bit binary assignment indexed by
`V ×ₗ Fin 4`. -/
def decodeProfileFin {V : Type*} (x : V ×ₗ Fin 4 → Bool) : V → Fin 10 :=
  fun i ↦ decodeScoreFin fun k ↦ x (toLex (i, k))

/-- Decoded real score profile `V → ℝ` from a `4 |V|`-bit binary assignment. -/
def decodeProfile {V : Type*} (x : V ×ₗ Fin 4 → Bool) : V → ℝ :=
  fun i ↦ decodeScore fun k ↦ x (toLex (i, k))

/-- Consistency `decodeProfile x = scoreProfile (decodeProfileFin x)`. -/
theorem decodeProfile_eq_scoreProfile {V : Type*} (x : V ×ₗ Fin 4 → Bool) :
    decodeProfile x = scoreProfile (decodeProfileFin x) := by
  ext i
  rw [scoreProfile_apply]
  exact decodeScore_eq_scoreVal (fun k ↦ x (toLex (i, k)))

/-- Surjectivity of `decodeProfileFin : (V ×ₗ Fin 4 → Bool) → (V → Fin 10)`. -/
theorem decodeProfileFin_surjective {V : Type*} :
    Function.Surjective (@decodeProfileFin V) := by
  intro r
  choose f hf using fun i ↦ decodeScoreFin_surjective (r i)
  refine ⟨fun p ↦ f (ofLex p).1 (ofLex p).2, ?_⟩
  ext i
  exact congrArg Fin.val (hf i)

/-- General real quadratic energy `fs ⬝ᵥ (A *ᵥ fs) + lin ⬝ᵥ fs + c` on `V → ℝ`. -/
def quadEnergy {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (lin : V → ℝ) (c : ℝ) (fs : V → ℝ) : ℝ :=
  fs ⬝ᵥ (A *ᵥ fs) + lin ⬝ᵥ fs + c

/-- Evaluation formula for `quadEnergy`. -/
theorem quadEnergy_eq {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (lin : V → ℝ) (c : ℝ) (fs : V → ℝ) :
    quadEnergy A lin c fs = fs ⬝ᵥ (A *ᵥ fs) + lin ⬝ᵥ fs + c := by
  rfl

/-- Exact QUBO matrix on `V ×ₗ Fin 4` (`4 |V|` binary variables) encoding a symmetric quadratic
energy `fs ⬝ᵥ (A *ᵥ fs) + lin ⬝ᵥ fs + c` on `{1, …, 10}^V` (`main.tex:138, 148-199`). -/
def encodedQuboMatrix {V : Type*} [Fintype V] [LinearOrder V]
    (A : Matrix V V ℝ) (lin : V → ℝ) : Matrix (V ×ₗ Fin 4) (V ×ₗ Fin 4) ℝ :=
  Matrix.of fun p q ↦
    let i := (ofLex p).1
    let k := (ofLex p).2
    let j := (ofLex q).1
    let l := (ofLex q).2
    if p = q then
      A i i * scoreBitWeight k ^ 2 + (lin i + 2 * (A *ᵥ (fun _ ↦ 1)) i) * scoreBitWeight k
    else
      2 * A i j * scoreBitWeight k * scoreBitWeight l

/-- Constant energy offset in the exact 4-bit QUBO reduction. -/
def encodedQuboOffset {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (lin : V → ℝ) (c : ℝ) : ℝ :=
  c + (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (A *ᵥ (fun _ ↦ 1)) + lin ⬝ᵥ (fun _ ↦ 1)

/-- Exact 4-bit QUBO reduction identity: for any symmetric matrix `A`, linear term `lin`, and
constant `c`, evaluating `quadEnergy A lin c` on `decodeProfile x` equals `quboEnergy` of
`encodedQuboMatrix A lin` plus `encodedQuboOffset A lin c`. -/
theorem quadEnergy_decodeProfile_eq_quboEnergy {V : Type*} [Fintype V] [LinearOrder V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (lin : V → ℝ) (c : ℝ) (x : V ×ₗ Fin 4 → Bool) :
    quadEnergy A lin c (decodeProfile x) =
      quboEnergy (encodedQuboMatrix A lin) x + encodedQuboOffset A lin c := by
  let y : V → ℝ := fun i ↦ ∑ k : Fin 4, scoreBitWeight k * boolToReal (x (toLex (i, k)))
  have hdec : decodeProfile x = fun i ↦ 1 + y i := rfl
  have hshift_quad :
      (fun i ↦ 1 + y i) ⬝ᵥ (A *ᵥ fun i ↦ 1 + y i) =
        (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (A *ᵥ fun _ ↦ 1) +
          2 * ((A *ᵥ fun _ ↦ 1) ⬝ᵥ y) + y ⬝ᵥ (A *ᵥ y) := by
    have hsymm : ∀ i j : V, A i j = A j i := fun i j ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA j) i
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hcross :
        (∑ i : V, ∑ j : V, y i * (A i j * 1)) = ∑ i : V, ∑ j : V, 1 * (A i j * y j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm j i]
      ring
    have hexpand : ∀ i j : V,
        (1 + y i) * (A i j * (1 + y j)) =
          1 * (A i j * 1) + 1 * (A i j * y j) + y i * (A i j * 1) + y i * (A i j * y j) := by
      intro i j; ring
    conv_lhs =>
      arg 2; ext i; arg 2; ext j; rw [hexpand i j]
    simp only [Finset.sum_add_distrib]
    rw [hcross]
    have hlin_sum :
        (∑ i : V, ∑ j : V, 1 * (A i j * y j)) = ∑ i : V, (∑ j : V, A i j * 1) * y i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm j i]
      ring
    rw [hlin_sum, ← Finset.mul_sum]
    ring
  have hshift_lin :
      lin ⬝ᵥ (fun i ↦ 1 + y i) = lin ⬝ᵥ (fun _ ↦ 1) + lin ⬝ᵥ y := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  have hquad_lhs :
      quadEnergy A lin c (decodeProfile x) =
        y ⬝ᵥ (A *ᵥ y) + (∑ i : V, (lin i + 2 * (A *ᵥ fun _ ↦ 1) i) * y i) +
          encodedQuboOffset A lin c := by
    rw [quadEnergy_eq, hdec, hshift_quad, hshift_lin]
    unfold encodedQuboOffset
    simp only [dotProduct]
    have h2 :
        2 * ∑ i : V, (A *ᵥ fun _ ↦ 1) i * y i + ∑ i : V, lin i * y i =
          ∑ i : V, (lin i + 2 * (A *ᵥ fun _ ↦ 1) i) * y i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [hquad_lhs]
  congr 1
  rw [quboEnergy_eq]
  -- Split the QUBO sum into diagonal quadratic, off-diagonal quadratic, and linear parts.
  let g : (V ×ₗ Fin 4) → (V ×ₗ Fin 4) → ℝ := fun p q ↦
    if p = q then 0
    else A (ofLex p).1 (ofLex q).1 * scoreBitWeight (ofLex p).2 * scoreBitWeight (ofLex q).2 *
      boolToReal (x p) * boolToReal (x q)
  have hg_symm : ∀ p q, g p q = g q p := by
    intro p q
    have hsymm : A (ofLex p).1 (ofLex q).1 = A (ofLex q).1 (ofLex p).1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA (ofLex q).1) (ofLex p).1
    dsimp only [g]
    by_cases h : p = q
    · subst h; simp
    · have h' : q ≠ p := Ne.symm h
      simp only [h, h', ↓reduceIte]
      rw [hsymm]
      ring
  have hg_diag : ∀ p, g p p = 0 := fun p ↦ by simp [g]
  have hoff :
      (∑ p : V ×ₗ Fin 4, ∑ q : V ×ₗ Fin 4,
          if p < q then encodedQuboMatrix A lin p q * boolToReal (x p) * boolToReal (x q) else 0) =
        ∑ p : V ×ₗ Fin 4, ∑ q : V ×ₗ Fin 4, g p q := by
    rw [← two_mul_sum_lt_eq_sum_sum g hg_symm hg_diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hlt
    · have hne : p ≠ q := ne_of_lt hlt
      simp only [g, encodedQuboMatrix, Matrix.of_apply, hne, ↓reduceIte]
      ring
    · ring
  rw [hoff]
  have hdiag :
      (∑ p : V ×ₗ Fin 4, encodedQuboMatrix A lin p p * boolToReal (x p)) =
        (∑ p : V ×ₗ Fin 4,
            A (ofLex p).1 (ofLex p).1 * scoreBitWeight (ofLex p).2 ^ 2 *
              boolToReal (x p) * boolToReal (x p)) +
          ∑ p : V ×ₗ Fin 4,
            (lin (ofLex p).1 + 2 * (A *ᵥ fun _ ↦ 1) (ofLex p).1) *
              scoreBitWeight (ofLex p).2 * boolToReal (x p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [encodedQuboMatrix, Matrix.of_apply, ↓reduceIte]
    have hsq := boolToReal_mul_self (x p)
    calc
      (A (ofLex p).1 (ofLex p).1 * scoreBitWeight (ofLex p).2 ^ 2 +
            (lin (ofLex p).1 + 2 * (A *ᵥ fun _ ↦ 1) (ofLex p).1) *
              scoreBitWeight (ofLex p).2) * boolToReal (x p)
          = A (ofLex p).1 (ofLex p).1 * scoreBitWeight (ofLex p).2 ^ 2 * boolToReal (x p) +
              (lin (ofLex p).1 + 2 * (A *ᵥ fun _ ↦ 1) (ofLex p).1) *
                scoreBitWeight (ofLex p).2 * boolToReal (x p) := by ring
      _ = A (ofLex p).1 (ofLex p).1 * scoreBitWeight (ofLex p).2 ^ 2 *
              (boolToReal (x p) * boolToReal (x p)) +
            (lin (ofLex p).1 + 2 * (A *ᵥ fun _ ↦ 1) (ofLex p).1) *
              scoreBitWeight (ofLex p).2 * boolToReal (x p) := by rw [hsq]
      _ = _ := by ring
  rw [hdiag]
  -- Combine diagonal and off-diagonal quadratic terms into the full double sum over V ×ₗ Fin 4.
  have hfull_quad :
      (∑ p : V ×ₗ Fin 4,
          A (ofLex p).1 (ofLex p).1 * scoreBitWeight (ofLex p).2 ^ 2 *
            boolToReal (x p) * boolToReal (x p)) +
        (∑ p : V ×ₗ Fin 4, ∑ q : V ×ₗ Fin 4, g p q) =
      ∑ p : V ×ₗ Fin 4, ∑ q : V ×ₗ Fin 4,
        A (ofLex p).1 (ofLex q).1 * scoreBitWeight (ofLex p).2 * scoreBitWeight (ofLex q).2 *
          boolToReal (x p) * boolToReal (x q) := by
    have hdiag_sum :
        (∑ p : V ×ₗ Fin 4,
            A (ofLex p).1 (ofLex p).1 * scoreBitWeight (ofLex p).2 ^ 2 *
              boolToReal (x p) * boolToReal (x p)) =
          ∑ p : V ×ₗ Fin 4, ∑ q : V ×ₗ Fin 4,
            if p = q then
              A (ofLex p).1 (ofLex q).1 * scoreBitWeight (ofLex p).2 * scoreBitWeight (ofLex q).2 *
                boolToReal (x p) * boolToReal (x q)
            else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hdiag_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [g]
    split_ifs <;> ring
  -- Reindex sums over `V ×ₗ Fin 4` back to nested sums over `V` and `Fin 4`.
  have hlex_sum : ∀ f : (V ×ₗ Fin 4) → ℝ,
      (∑ p : V ×ₗ Fin 4, f p) = ∑ i : V, ∑ k : Fin 4, f (toLex (i, k)) := by
    intro f
    rw [Fintype.sum_equiv ofLex f (fun a : V × Fin 4 ↦ f (toLex a)) (fun _ ↦ by simp)]
    exact Fintype.sum_prod_type _
  have hquad_eq :
      y ⬝ᵥ (A *ᵥ y) =
        ∑ p : V ×ₗ Fin 4, ∑ q : V ×ₗ Fin 4,
          A (ofLex p).1 (ofLex q).1 * scoreBitWeight (ofLex p).2 * scoreBitWeight (ofLex q).2 *
            boolToReal (x p) * boolToReal (x q) := by
    rw [hlex_sum]
    conv_rhs =>
      arg 2; ext i; arg 2; ext k; rw [hlex_sum]
    simp only [dotProduct, Matrix.mulVec, y, ofLex_toLex]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hlin_eq :
      (∑ i : V, (lin i + 2 * (A *ᵥ fun _ ↦ 1) i) * y i) =
        ∑ p : V ×ₗ Fin 4,
          (lin (ofLex p).1 + 2 * (A *ᵥ fun _ ↦ 1) (ofLex p).1) *
            scoreBitWeight (ofLex p).2 * boolToReal (x p) := by
    rw [hlex_sum]
    simp only [y, Finset.mul_sum, ofLex_toLex]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Global optimality equivalence for the exact 4-bit QUBO encoding: `x` minimizes the `4 |V|`-bit
QUBO iff `decodeProfileFin x` minimizes the discrete quadratic energy over `{1, …, 10}^V`. -/
theorem isMinOn_encodedQubo_iff_discrete {V : Type*} [Fintype V] [LinearOrder V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (lin : V → ℝ) (c : ℝ) (x : V ×ₗ Fin 4 → Bool) :
    IsMinOn (quboEnergy (encodedQuboMatrix A lin)) Set.univ x ↔
      IsMinOn (fun r : V → Fin 10 ↦ quadEnergy A lin c (scoreProfile r))
        Set.univ (decodeProfileFin x) := by
  simp only [isMinOn_univ_iff]
  constructor
  · intro hmin r
    obtain ⟨x', hx'⟩ := decodeProfileFin_surjective r
    rw [← hx', ← decodeProfile_eq_scoreProfile, ← decodeProfile_eq_scoreProfile,
      quadEnergy_decodeProfile_eq_quboEnergy hA, quadEnergy_decodeProfile_eq_quboEnergy hA]
    linarith [hmin x']
  · intro hmin x'
    have hle := hmin (decodeProfileFin x')
    rw [← decodeProfile_eq_scoreProfile, ← decodeProfile_eq_scoreProfile,
      quadEnergy_decodeProfile_eq_quboEnergy hA, quadEnergy_decodeProfile_eq_quboEnergy hA] at hle
    exact le_of_add_le_add_right hle

/-! ### Exact Penalized One-Hot QUBO Encoding of `{1, …, 10}^V` -/

/-- One-hot feasibility predicate: every node `i : V` has exactly one active score bit in
`Fin 10`. -/
def IsOneHot {V : Type*} (x : V × Fin 10 → Bool) : Prop :=
  ∀ i : V, (Finset.univ.filter fun r : Fin 10 ↦ x (i, r) = true).card = 1

/-- Canonical one-hot encoding of a discrete score profile `r : V → Fin 10`. -/
def oneHotEncode {V : Type*} (r : V → Fin 10) : V × Fin 10 → Bool :=
  fun p ↦ decide (p.2 = r p.1)

/-- Linear score decoding `∑ r : Fin 10, scoreVal r * x_{i, r}` for a one-hot assignment. -/
def oneHotDecode {V : Type*} (x : V × Fin 10 → Bool) : V → ℝ :=
  fun i ↦ ∑ r : Fin 10, scoreVal r * boolToReal (x (i, r))

/-- Quadratic one-hot feasibility penalty `∑ i, (∑ r, x_{i, r} - 1)^2`. -/
def oneHotPenalty {V : Type*} [Fintype V] (x : V × Fin 10 → Bool) : ℝ :=
  ∑ i : V, ((∑ r : Fin 10, boolToReal (x (i, r))) - 1) ^ 2

/-- Sum of binary indicators equals the cast cardinality of the `true` filter. -/
private theorem sum_boolToReal_eq_card {α : Type*} [Fintype α] (f : α → Bool) :
    (∑ a : α, boolToReal (f a)) = ((Finset.univ.filter fun a : α ↦ f a = true).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  cases f a <;> simp

/-- `oneHotEncode r` satisfies `IsOneHot`. -/
theorem isOneHot_oneHotEncode {V : Type*} (r : V → Fin 10) :
    IsOneHot (oneHotEncode r) := by
  intro i
  have hfilt :
      (Finset.univ.filter fun s : Fin 10 ↦ oneHotEncode r (i, s) = true) = {r i} := by
    ext s
    simp [oneHotEncode]
  rw [hfilt, Finset.card_singleton]

/-- Decoding `oneHotEncode r` recovers `scoreProfile r` identically. -/
theorem oneHotDecode_oneHotEncode {V : Type*} (r : V → Fin 10) :
    oneHotDecode (oneHotEncode r) = scoreProfile r := by
  ext i
  unfold oneHotDecode oneHotEncode
  rw [scoreProfile_apply]
  have hterm : ∀ s : Fin 10,
      scoreVal s * boolToReal (decide (s = r i)) = if s = r i then scoreVal s else 0 := by
    intro s
    by_cases h : s = r i <;> simp [h]
  simp_rw [hterm]
  simp

/-- Every feasible one-hot vector decodes to a discrete score profile `scoreProfile r`. -/
theorem exists_scoreProfile_of_isOneHot {V : Type*} {x : V × Fin 10 → Bool}
    (hx : IsOneHot x) : ∃ r : V → Fin 10, oneHotDecode x = scoreProfile r := by
  have hex : ∀ i : V, ∃ r : Fin 10,
      (Finset.univ.filter fun s : Fin 10 ↦ x (i, s) = true) = {r} :=
    fun i ↦ Finset.card_eq_one.mp (hx i)
  choose r hr using hex
  refine ⟨r, ?_⟩
  ext i
  unfold oneHotDecode
  rw [scoreProfile_apply]
  have hterm : ∀ s : Fin 10,
      scoreVal s * boolToReal (x (i, s)) = if s = r i then scoreVal s else 0 := by
    intro s
    have hmem : s ∈ Finset.univ.filter (fun t : Fin 10 ↦ x (i, t) = true) ↔ s = r i := by
      rw [hr i, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases hs : s = r i
    · have ht : x (i, s) = true := hmem.mpr hs
      subst hs
      simp [ht]
    · have hf : x (i, s) = false := Bool.eq_false_iff.mpr fun ht ↦ hs (hmem.mp ht)
      simp [hs, hf]
  simp_rw [hterm]
  simp

/-- Nonnegativity of `oneHotPenalty x`. -/
theorem oneHotPenalty_nonneg {V : Type*} [Fintype V] (x : V × Fin 10 → Bool) :
    0 ≤ oneHotPenalty x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact characterization `oneHotPenalty x = 0 ↔ IsOneHot x`. -/
theorem oneHotPenalty_eq_zero_iff {V : Type*} [Fintype V] (x : V × Fin 10 → Bool) :
    oneHotPenalty x = 0 ↔ IsOneHot x := by
  unfold oneHotPenalty IsOneHot
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h i
    have hi : ((∑ r : Fin 10, boolToReal (x (i, r))) - 1) = 0 :=
      sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    rw [sum_boolToReal_eq_card] at hi
    have hcard : ((Finset.univ.filter fun r : Fin 10 ↦ x (i, r) = true).card : ℝ) = 1 := by
      linarith
    exact_mod_cast hcard
  · intro h i _
    rw [sum_boolToReal_eq_card, h i]
    norm_num

/-- Every infeasible one-hot assignment incurs a penalty of at least `1`. -/
theorem one_le_oneHotPenalty_of_not_isOneHot {V : Type*} [Fintype V]
    {x : V × Fin 10 → Bool} (hx : ¬ IsOneHot x) :
    1 ≤ oneHotPenalty x := by
  unfold IsOneHot at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  have hsingle : 1 ≤ ((∑ r : Fin 10, boolToReal (x (i, r))) - 1) ^ 2 := by
    rw [sum_boolToReal_eq_card]
    set k : ℕ := (Finset.univ.filter fun r : Fin 10 ↦ x (i, r) = true).card
    have hcases : k = 0 ∨ 2 ≤ k := by omega
    rcases hcases with h0 | h2
    · rw [h0]; norm_num
    · have hk : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
      nlinarith
  unfold oneHotPenalty
  exact le_trans hsingle
    (Finset.single_le_sum
      (f := fun j : V ↦ ((∑ r : Fin 10, boolToReal (x (j, r))) - 1) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Exact penalty threshold theorem for one-hot QUBO encoding: whenever `P` strictly exceeds the
objective drop from some feasible profile `r₀` to any binary assignment `x`, every global
minimizer `x*` of `E(oneHotDecode x) + P * oneHotPenalty x` is feasible (`IsOneHot x*`). -/
theorem isOneHot_of_isMinOn_penalized {V : Type*} [Fintype V]
    (E : (V → ℝ) → ℝ) (P : ℝ) (r₀ : V → Fin 10)
    (hP : ∀ x : V × Fin 10 → Bool, E (scoreProfile r₀) - E (oneHotDecode x) < P)
    {xStar : V × Fin 10 → Bool}
    (hmin : IsMinOn (fun x ↦ E (oneHotDecode x) + P * oneHotPenalty x) Set.univ xStar) :
    IsOneHot xStar := by
  by_contra hnot
  have hpen_ge : 1 ≤ oneHotPenalty xStar := one_le_oneHotPenalty_of_not_isOneHot hnot
  have hpen0 : oneHotPenalty (oneHotEncode r₀) = 0 :=
    (oneHotPenalty_eq_zero_iff _).mpr (isOneHot_oneHotEncode r₀)
  have hle : E (oneHotDecode xStar) + P * oneHotPenalty xStar ≤
      E (oneHotDecode (oneHotEncode r₀)) + P * oneHotPenalty (oneHotEncode r₀) :=
    isMinOn_univ_iff.mp hmin (oneHotEncode r₀)
  rw [oneHotDecode_oneHotEncode, hpen0, mul_zero, add_zero] at hle
  have hdrop : E (scoreProfile r₀) - E (oneHotDecode xStar) < P := hP xStar
  have hPpos : 0 < P := by
    have h0 := hP (oneHotEncode r₀)
    rw [oneHotDecode_oneHotEncode, sub_self] at h0
    exact h0
  nlinarith

/-- Any feasible global minimizer of the penalized one-hot objective induces a discrete global
minimizer of `E ∘ scoreProfile` on `{1, …, 10}^V`. -/
theorem isMinOn_discrete_of_isMinOn_penalized {V : Type*} [Fintype V]
    (E : (V → ℝ) → ℝ) (P : ℝ)
    {xStar : V × Fin 10 → Bool} (hoh : IsOneHot xStar)
    (hmin : IsMinOn (fun x ↦ E (oneHotDecode x) + P * oneHotPenalty x) Set.univ xStar) :
    ∃ rStar : V → Fin 10,
      oneHotDecode xStar = scoreProfile rStar ∧
        IsMinOn (fun r : V → Fin 10 ↦ E (scoreProfile r)) Set.univ rStar := by
  obtain ⟨rStar, hrStar⟩ := exists_scoreProfile_of_isOneHot hoh
  refine ⟨rStar, hrStar, ?_⟩
  rw [isMinOn_univ_iff]
  intro r
  have hle := isMinOn_univ_iff.mp hmin (oneHotEncode r)
  rw [hrStar, (oneHotPenalty_eq_zero_iff _).mpr hoh, oneHotDecode_oneHotEncode,
    (oneHotPenalty_eq_zero_iff _).mpr (isOneHot_oneHotEncode r)] at hle
  linarith

end Papers.arxiv_2512_18305

end
