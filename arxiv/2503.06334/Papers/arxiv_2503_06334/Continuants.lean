module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Stephenson, "A discrete Schwarzian
   derivative via circle packing", arXiv:2503.06334, https://arxiv.org/abs/2503.06334. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.Rotate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Minus-Continuants, Flower Continuants, and Rational Completion Functions

Algebraic theory of minus-continuants over commutative rings and fields, together with
Stephenson's flower continuants `\fC_j`, rational completion functions `\fU_n`, shift/cyclic/
reversal invariance, telescoping reciprocal sums, and `ℚ(√3)` rationality (`arXiv:2503.06334`
§4.4.5), verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_06334

/-! ### Part 1: Minus-Continuants and Transfer Matrices over Commutative Rings -/

section CommRing
variable {R : Type*} [CommRing R]

/-- The **minus-continuant** `K⁻(l)` of a list `l` in a commutative ring `R`. -/
def minusCont : List R → R
  | [] => 1 | [a] => a | a :: b :: rest => a * minusCont (b :: rest) - minusCont rest

theorem minusCont_def (l : List R) : minusCont l = match l with
    | [] => 1 | [a] => a | a :: b :: rest => a * minusCont (b :: rest) - minusCont rest := by
  cases l with | nil => rfl | cons _ rest => cases rest <;> rfl
@[simp, grind =] theorem minusCont_nil : minusCont ([] : List R) = 1 := by rfl
@[simp, grind =] theorem minusCont_singleton (a : R) : minusCont [a] = a := by rfl
@[simp, grind =] theorem minusCont_cons_cons (a b : R) (rest : List R) :
    minusCont (a :: b :: rest) = a * minusCont (b :: rest) - minusCont rest := by rfl
@[grind =] theorem minusCont_pair (a b : R) : minusCont [a, b] = a * b - 1 := by simp

/-- Ring homomorphisms commute with `minusCont`. -/
theorem map_minusCont {S : Type*} [CommRing S] (f : R →+* S) :
    ∀ l : List R, minusCont (l.map f) = f (minusCont l)
  | [] => by simp | [a] => by simp
  | a :: b :: rest => by
    have ih1 := map_minusCont f (b :: rest); have ih2 := map_minusCont f rest
    simp only [List.map_cons] at ih1 ⊢; rw [minusCont_cons_cons, ih1, ih2]; simp

/-- The `2 × 2` minus-continuant step matrix `[[a, -1], [1, 0]]` over `R`. -/
def minusStepMat (a : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0

theorem minusStepMat_def (a : R) : minusStepMat a = Matrix.of fun i j ↦
    match i, j with | 0, 0 => a | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0 := by rfl
@[simp, grind =] theorem minusStepMat_zero_zero (a : R) : minusStepMat a 0 0 = a := by rfl
@[simp, grind =] theorem minusStepMat_zero_one (a : R) : minusStepMat a 0 1 = -1 := by rfl
@[simp, grind =] theorem minusStepMat_one_zero (a : R) : minusStepMat a 1 0 = 1 := by rfl
@[simp, grind =] theorem minusStepMat_one_one (a : R) : minusStepMat a 1 1 = 0 := by rfl
@[simp] theorem det_minusStepMat (a : R) : (minusStepMat a).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- The `2 × 2` minus-continuant transfer matrix `(l.map minusStepMat).prod`. -/
def minusTransMat (l : List R) : Matrix (Fin 2) (Fin 2) R := (l.map minusStepMat).prod

theorem minusTransMat_def (l : List R) : minusTransMat l = (l.map minusStepMat).prod := by rfl
@[simp, grind =] theorem minusTransMat_nil : minusTransMat ([] : List R) = 1 := by rfl
theorem minusTransMat_singleton (a : R) : minusTransMat [a] = minusStepMat a := by
  simp [minusTransMat_def]
theorem minusTransMat_cons (a : R) (l : List R) :
    minusTransMat (a :: l) = minusStepMat a * minusTransMat l := by simp [minusTransMat_def]
theorem minusTransMat_append (l₁ l₂ : List R) :
    minusTransMat (l₁ ++ l₂) = minusTransMat l₁ * minusTransMat l₂ := by
  simp [minusTransMat_def, List.prod_append]
@[simp] theorem det_minusTransMat (l : List R) : (minusTransMat l).det = 1 := by
  induction l with | nil => simp | cons _ _ ih =>
    rw [minusTransMat_cons, Matrix.det_mul, det_minusStepMat, ih, one_mul]

private lemma minusTransMat_col_zero_aux : ∀ l : List R, minusTransMat l 0 0 = minusCont l ∧
      ∀ a : R, minusTransMat (a :: l) 1 0 = minusCont l
  | [] => ⟨by simp, fun a ↦ by simp [minusTransMat_singleton]⟩
  | [b] => ⟨by simp [minusTransMat_singleton], fun a ↦ by
      rw [minusTransMat_cons, minusTransMat_singleton, Matrix.mul_apply, Fin.sum_univ_two]; simp⟩
  | b :: c :: rest => by
    obtain ⟨ih0, _⟩ := minusTransMat_col_zero_aux (c :: rest)
    have h10 := (minusTransMat_col_zero_aux rest).2 c
    have h00 : minusTransMat (b :: c :: rest) 0 0 = minusCont (b :: c :: rest) := by
      rw [minusTransMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, minusStepMat_zero_zero, minusStepMat_zero_one, ih0, h10,
        minusCont_cons_cons]; ring
    exact ⟨h00, fun a ↦ by
      rw [minusTransMat_cons, Matrix.mul_apply, Fin.sum_univ_two]; simp [h00]⟩

@[simp, grind =] theorem minusTransMat_zero_zero (l : List R) :
    minusTransMat l 0 0 = minusCont l := (minusTransMat_col_zero_aux l).1
@[simp, grind =] theorem minusTransMat_cons_one_zero (a : R) (rest : List R) :
    minusTransMat (a :: rest) 1 0 = minusCont rest := (minusTransMat_col_zero_aux rest).2 a
theorem minusTransMat_append_singleton_zero_one (l : List R) (z : R) :
    minusTransMat (l ++ [z]) 0 1 = -minusCont l := by
  rw [minusTransMat_append, minusTransMat_singleton, Matrix.mul_apply, Fin.sum_univ_two,
    minusTransMat_zero_zero]; simp
theorem minusCont_append_two (l : List R) (a b : R) :
    minusCont (l ++ [a, b]) = b * minusCont (l ++ [a]) - minusCont l := by
  rw [← minusTransMat_zero_zero, show l ++ [a, b] = (l ++ [a]) ++ [b] by simp,
    minusTransMat_append, minusTransMat_singleton, Matrix.mul_apply, Fin.sum_univ_two,
    minusTransMat_zero_zero, minusTransMat_append_singleton_zero_one]
  simp only [Fin.isValue, minusStepMat_zero_zero, minusStepMat_one_zero]; ring
theorem minusCont_append_singleton {l : List R} (hl : l ≠ []) (z : R) :
    minusCont (l ++ [z]) = z * minusCont l - minusCont l.dropLast := by
  rcases l.eq_nil_or_concat with rfl | ⟨r, a, rfl⟩
  · exact (hl rfl).elim
  · rw [List.concat_eq_append, List.append_assoc, List.singleton_append, minusCont_append_two,
      List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]

private def symmConjMat : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1
private lemma symmConjMat_mul_self : (symmConjMat : Matrix _ _ R) * symmConjMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmConjMat, Matrix.mul_apply, Fin.sum_univ_two]
private lemma symmConjMat_step (a : R) :
    symmConjMat * (minusStepMat a).transpose * symmConjMat = minusStepMat a := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symmConjMat, minusStepMat, Matrix.mul_apply, Fin.sum_univ_two]
private lemma minusTransMat_reverse_eq (l : List R) :
    minusTransMat l.reverse = symmConjMat * (minusTransMat l).transpose * symmConjMat := by
  induction l with | nil => simp [symmConjMat_mul_self] | cons a rest ih =>
    rw [List.reverse_cons, minusTransMat_append, minusTransMat_singleton, ih, minusTransMat_cons,
      Matrix.transpose_mul]; nth_rw 1 [← symmConjMat_step a]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc symmConjMat symmConjMat, symmConjMat_mul_self, Matrix.one_mul]

/-- Reversal symmetry of minus-continuants: `minusCont l.reverse = minusCont l`. -/
@[simp] theorem minusCont_reverse (l : List R) : minusCont l.reverse = minusCont l := by
  rw [← minusTransMat_zero_zero l.reverse, ← minusTransMat_zero_zero l, minusTransMat_reverse_eq]
  simp [symmConjMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Euler–Cassini Wronskian identity**. -/
theorem minusCont_mul_sub_mul (a : R) (l : List R) (z : R) :
    minusCont (a :: l) * minusCont (l ++ [z]) - minusCont (a :: l ++ [z]) * minusCont l = 1 := by
  have hdet := det_minusTransMat (a :: l ++ [z])
  have h11 : minusTransMat (a :: l ++ [z]) 1 1 = -minusCont l := by
    rw [List.cons_append, minusTransMat_cons, Matrix.mul_apply, Fin.sum_univ_two,
      minusTransMat_append_singleton_zero_one]; simp
  rw [Matrix.det_fin_two, minusTransMat_zero_zero, h11,
    minusTransMat_append_singleton_zero_one (a :: l) z,
    show minusTransMat (a :: l ++ [z]) 1 0 = minusCont (l ++ [z]) from by
      rw [List.cons_append]; exact minusTransMat_cons_one_zero a (l ++ [z])] at hdet
  linear_combination hdet

/-- **Euler–Cassini Wronskian identity via `dropLast`** for nonempty `l`. -/
theorem minusCont_dropLast_mul_sub_mul_dropLast {a : R} {l : List R} (hl : l ≠ []) :
    minusCont (a :: l.dropLast) * minusCont l -
      minusCont (a :: l) * minusCont l.dropLast = 1 := by
  rcases l.eq_nil_or_concat with rfl | ⟨r, z, rfl⟩
  · exact (hl rfl).elim
  · rw [List.concat_eq_append, List.dropLast_append_of_ne_nil (by simp),
      List.dropLast_singleton, List.append_nil]; exact minusCont_mul_sub_mul a r z
end CommRing

section Field
/-- **General Wronskian telescoping sum** for `1 ≤ m ≤ xs.length`. -/
theorem sum_inv_minusCont_take {K : Type*} [Field K] (xs : List K) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ xs.length) (hne : ∀ k ≤ m, minusCont (xs.take k) ≠ 0) :
    (∑ j ∈ Finset.range m, 1 / (minusCont (xs.take j) * minusCont (xs.take (j + 1)))) =
      minusCont (xs.tail.take (m - 1)) / minusCont (xs.take m) := by
  induction m with | zero => omega | succ k ih => cases k with
  | zero => simp
  | succ j => cases xs with | nil => simp at hm | cons a tail =>
    have hj : j < tail.length := by simp only [List.length_cons] at hm; omega
    rw [Finset.sum_range_succ, ih (by omega) (Nat.le_of_lt hm) fun i hi ↦ hne i (by omega)]
    have ht : tail.take (j + 1) = tail.take j ++ [tail[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj]; simp
    have hcas := minusCont_mul_sub_mul a (tail.take j) tail[j]
    rw [List.cons_append, ← ht] at hcas
    have h0 := hne (j + 1) (by omega); have h1 := hne (j + 2) le_rfl
    simp only [List.tail_cons, Nat.add_sub_cancel, List.take_succ_cons] at h0 h1 ⊢
    field_simp; linear_combination -hcas

theorem sum_inv_minusCont_take_succ {K : Type*} [Field K] (xs : List K) {m : ℕ}
    (hm : m < xs.length) (hne : ∀ k ≤ m + 1, minusCont (xs.take k) ≠ 0) :
    (∑ j ∈ Finset.range (m + 1), 1 / (minusCont (xs.take j) * minusCont (xs.take (j + 1)))) =
      minusCont (xs.tail.take m) / minusCont (xs.take (m + 1)) := by
  simpa using sum_inv_minusCont_take xs (Nat.succ_pos m) hm hne

/-- Full-length Wronskian telescoping sum for nonempty `xs`. -/
theorem sum_inv_minusCont_range_length {K : Type*} [Field K] {xs : List K}
    (hxs : xs ≠ []) (hne : ∀ k ≤ xs.length, minusCont (xs.take k) ≠ 0) :
    (∑ j ∈ Finset.range xs.length, 1 / (minusCont (xs.take j) * minusCont (xs.take (j + 1)))) =
      minusCont xs.tail / minusCont xs := by
  have h := sum_inv_minusCont_take xs (List.length_pos_of_ne_nil hxs) le_rfl hne
  have hlen : xs.length - 1 = xs.tail.length := by simp
  rwa [List.take_length, hlen, List.take_length] at h
end Field

/-! ### Part 2: Stephenson's Flower Continuants and Completion Functions -/

/-- Stephenson's **flower continuant** `\fC_{m+1}(xs) = K⁻(xs.map (√3 * ·))`. -/
noncomputable def flowerC (xs : List ℝ) : ℝ := minusCont (xs.map (Real.sqrt 3 * ·))

theorem flowerC_def (xs : List ℝ) : flowerC xs = minusCont (xs.map (Real.sqrt 3 * ·)) := by rfl
@[simp, grind =] theorem flowerC_nil : flowerC [] = 1 := by rfl
@[simp, grind =] theorem flowerC_one (x : ℝ) : flowerC [x] = Real.sqrt 3 * x := by rfl
@[simp, grind =] theorem flowerC_cons_cons (a b : ℝ) (rest : List ℝ) :
    flowerC (a :: b :: rest) = Real.sqrt 3 * a * flowerC (b :: rest) - flowerC rest := by
  simp [flowerC_def]

private lemma sqrt_three_mul_sqrt_three : Real.sqrt 3 * Real.sqrt 3 = 3 := by
  rw [← sq, Real.sq_sqrt (by norm_num)]

theorem flowerC_two (x₁ x₂ : ℝ) : flowerC [x₁, x₂] = 3 * x₁ * x₂ - 1 := by
  simp only [flowerC_cons_cons, flowerC_one, flowerC_nil]
  linear_combination (x₁ * x₂) * sqrt_three_mul_sqrt_three
theorem flowerC_three (x₁ x₂ x₃ : ℝ) :
    flowerC [x₁, x₂, x₃] = Real.sqrt 3 * (3 * x₁ * x₂ * x₃ - x₁ - x₃) := by
  rw [flowerC_cons_cons, flowerC_two, flowerC_one]; ring
theorem flowerC_four (x₁ x₂ x₃ x₄ : ℝ) : flowerC [x₁, x₂, x₃, x₄] =
    9 * x₁ * x₂ * x₃ * x₄ - 3 * x₁ * x₄ - 3 * x₃ * x₄ - 3 * x₁ * x₂ + 1 := by
  rw [flowerC_cons_cons, flowerC_three, flowerC_two]
  linear_combination (x₁ * (3 * x₂ * x₃ * x₄ - x₂ - x₄)) * sqrt_three_mul_sqrt_three
theorem flowerC_five (x₁ x₂ x₃ x₄ x₅ : ℝ) : flowerC [x₁, x₂, x₃, x₄, x₅] =
    Real.sqrt 3 * (9 * x₁ * x₂ * x₃ * x₄ * x₅ - 3 * x₁ * x₄ * x₅ - 3 * x₃ * x₄ * x₅ -
      3 * x₁ * x₂ * x₅ - 3 * x₁ * x₂ * x₃ + x₁ + x₃ + x₅) := by
  rw [flowerC_cons_cons, flowerC_four, flowerC_three]; ring
theorem flowerC_append_two (l : List ℝ) (a b : ℝ) :
    flowerC (l ++ [a, b]) = Real.sqrt 3 * b * flowerC (l ++ [a]) - flowerC l := by
  simpa [flowerC_def] using
    minusCont_append_two (l.map (Real.sqrt 3 * ·)) (Real.sqrt 3 * a) (Real.sqrt 3 * b)
theorem flowerC_append_singleton {l : List ℝ} (hl : l ≠ []) (z : ℝ) :
    flowerC (l ++ [z]) = Real.sqrt 3 * z * flowerC l - flowerC l.dropLast := by
  have hmap : l.map (Real.sqrt 3 * ·) ≠ [] := by simpa using hl
  simpa [flowerC_def, List.map_dropLast] using minusCont_append_singleton hmap (Real.sqrt 3 * z)
@[simp] theorem flowerC_reverse (xs : List ℝ) : flowerC xs.reverse = flowerC xs := by
  rw [flowerC_def, List.map_reverse, minusCont_reverse]; rfl
/-- Euler–Cassini identity for `flowerC`. -/
theorem flowerC_mul_sub_mul (a : ℝ) (l : List ℝ) (z : ℝ) :
    flowerC (a :: l) * flowerC (l ++ [z]) - flowerC (a :: l ++ [z]) * flowerC l = 1 := by
  simpa [flowerC_def] using
    minusCont_mul_sub_mul (Real.sqrt 3 * a) (l.map (Real.sqrt 3 * ·)) (Real.sqrt 3 * z)

/-- Stephenson's **flower completion rational function** `\fU_n(xs)`. -/
noncomputable def flowerU (xs : List ℝ) : ℝ :=
  (1 + flowerC xs.dropLast) / (Real.sqrt 3 * flowerC xs)

theorem flowerU_def (xs : List ℝ) :
    flowerU xs = (1 + flowerC xs.dropLast) / (Real.sqrt 3 * flowerC xs) := by rfl
theorem flowerU_one (x₁ : ℝ) : flowerU [x₁] = 2 / (3 * x₁) := by
  rw [flowerU_def]; simp only [List.dropLast_singleton, flowerC_nil, flowerC_one]
  rw [← mul_assoc, sqrt_three_mul_sqrt_three]; norm_num
theorem flowerU_two (x₁ x₂ : ℝ) :
    flowerU [x₁, x₂] = (x₁ + 1 / Real.sqrt 3) / (3 * x₁ * x₂ - 1) := by
  rw [flowerU_def, show ([x₁, x₂] : List ℝ).dropLast = [x₁] by simp, flowerC_one, flowerC_two,
    div_mul_eq_div_div]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  congr 1; field_simp; ring
theorem flowerU_three (x₁ x₂ x₃ : ℝ) :
    flowerU [x₁, x₂, x₃] = (x₁ * x₂) / (3 * x₁ * x₂ * x₃ - x₁ - x₃) := by
  rw [flowerU_def, show ([x₁, x₂, x₃] : List ℝ).dropLast = [x₁, x₂] by simp,
    flowerC_two, flowerC_three, ← mul_assoc, sqrt_three_mul_sqrt_three,
    show 1 + (3 * x₁ * x₂ - 1) = 3 * (x₁ * x₂) by ring, mul_div_mul_left _ _ (by norm_num)]
theorem flowerU_four (x₁ x₂ x₃ x₄ : ℝ) :
    flowerU [x₁, x₂, x₃, x₄] = (3 * x₁ * x₂ * x₃ - x₁ - x₃ + 1 / Real.sqrt 3) /
      (3 * (3 * x₁ * x₂ * x₃ * x₄ - x₁ * x₂ - x₁ * x₄ - x₃ * x₄) + 1) := by
  rw [flowerU_def, show ([x₁, x₂, x₃, x₄] : List ℝ).dropLast = [x₁, x₂, x₃] by simp,
    flowerC_three, flowerC_four, div_mul_eq_div_div]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  congr 1; · field_simp; ring
  · ring
theorem flowerU_five (x₁ x₂ x₃ x₄ x₅ : ℝ) :
    flowerU [x₁, x₂, x₃, x₄, x₅] =
      (3 * (3 * x₁ * x₂ * x₃ * x₄ - x₁ * x₂ - x₁ * x₄ - x₃ * x₄) + 2) /
        (3 * (9 * x₁ * x₂ * x₃ * x₄ * x₅ - 3 * x₁ * x₂ * x₃ - 3 * x₁ * x₂ * x₅ -
          3 * x₁ * x₄ * x₅ - 3 * x₃ * x₄ * x₅ + x₁ + x₃ + x₅)) := by
  rw [flowerU_def, show ([x₁, x₂, x₃, x₄, x₅] : List ℝ).dropLast = [x₁, x₂, x₃, x₄] by simp,
    flowerC_four, flowerC_five, ← mul_assoc, sqrt_three_mul_sqrt_three]
  congr 1 <;> ring

/-! ### Part 3: Positivity, Shift-Completion, and Cyclic-Reversal Theorems -/

/-- Positivity of all prefix flower continuants `flowerC (xs.take k)` for `k ≤ xs.length`. -/
def flowerCTailPos (xs : List ℝ) : Prop := ∀ k ≤ xs.length, 0 < flowerC (xs.take k)

theorem flowerCTailPos_def (xs : List ℝ) :
    flowerCTailPos xs ↔ ∀ k ≤ xs.length, 0 < flowerC (xs.take k) := Iff.rfl
@[simp] theorem flowerCTailPos_nil : flowerCTailPos [] := fun _ hk ↦ by
  rw [Nat.le_zero.mp hk]; simp
theorem flowerCTailPos.pos {xs : List ℝ} (h : flowerCTailPos xs) : 0 < flowerC xs := by
  simpa using h xs.length le_rfl
theorem flowerCTailPos.ne_zero {xs : List ℝ} (h : flowerCTailPos xs) : flowerC xs ≠ 0 := h.pos.ne'
theorem flowerCTailPos.dropLast_pos {xs : List ℝ} (h : flowerCTailPos xs) :
    0 < flowerC xs.dropLast := by
  rw [List.dropLast_eq_take]; exact h (xs.length - 1) (Nat.sub_le _ _)

/-- Counterexample to the literal expansion of `u₅ = \mathfrak{U}_7(u₁, u₂, u₃, u₄)` printed in
`SchwarzSubmission.tex:1464`, whose numerator has a spurious factor of `3` on
`3 * u₁ * u₂ * u₃ - u₁ - u₃`: at `[1, 1, 1, 1]` all prefix flower continuants are strictly
positive (`flowerCTailPos [1, 1, 1, 1]`), yet `flowerU [1, 1, 1, 1] ≠ (3 * (3 - 1 - 1) + 1/√3) /
(3 * (3 - 1 - 1 - 1) + 1)`. -/
theorem flowerU_four_literal_counterexample :
    flowerCTailPos [1, 1, 1, 1] ∧
      flowerU [1, 1, 1, 1] ≠
        (3 * (3 * 1 * 1 * 1 - 1 - 1) + 1 / Real.sqrt 3) /
          (3 * (3 * 1 * 1 * 1 * 1 - 1 * 1 - 1 * 1 - 1 * 1) + 1) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hlen : ([1, 1, 1, 1] : List ℝ).length = 4 := rfl
    rw [hlen] at hk
    interval_cases k
    · simp
    · simp only [List.take_succ_cons, List.take_zero, flowerC_one, mul_one]; positivity
    · norm_num [flowerC_two]
    · norm_num [flowerC_three]
    · change 0 < flowerC [1, 1, 1, 1]; rw [flowerC_four]; norm_num
  · rw [flowerU_four]; norm_num

/-- Every entry `x ∈ xs` is strictly positive when `flowerCTailPos xs`. -/
theorem pos_of_mem_of_flowerCTailPos {xs : List ℝ} (h : flowerCTailPos xs) {x : ℝ}
    (hx : x ∈ xs) : 0 < x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx; have hs : 0 < Real.sqrt 3 := by positivity
  cases i with
  | zero =>
    have h1 := h 1 hi
    rw [show xs.take 1 = [xs[0]] by rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp,
      flowerC_one] at h1
    exact (mul_pos_iff_of_pos_left hs).mp h1
  | succ k =>
    have ht1 : xs.take (k + 1) = xs.take k ++ [xs[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
    have ht2 : xs.take (k + 2) = xs.take (k + 1) ++ [xs[k + 1]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp
    have hstep := flowerC_append_two (xs.take k) xs[k] xs[k + 1]
    rw [show [xs[k], xs[k + 1]] = [xs[k]] ++ [xs[k + 1]] from rfl, ← List.append_assoc,
      ← ht1, ← ht2] at hstep
    have hc := h (k + 1) (by omega); have hn := h (k + 2) hi; have hp := h k (by omega)
    exact (mul_pos_iff_of_pos_left hs).mp ((mul_pos_iff_of_pos_right hc).mp (by linarith))

/-- The tail `xs.tail` inherits `flowerCTailPos` whenever `flowerCTailPos xs`. -/
theorem flowerCTailPos_tail {xs : List ℝ} (h : flowerCTailPos xs) : flowerCTailPos xs.tail := by
  cases xs with | nil => simp | cons a r =>
    intro k hk; induction k with | zero => simp | succ j ih =>
      have hj : j < r.length := hk
      have ht : r.take (j + 1) = r.take j ++ [r[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj]; simp
      have hcas := flowerC_mul_sub_mul a (r.take j) r[j]; rw [List.cons_append, ← ht] at hcas
      have h1 : 0 < flowerC (a :: r.take j) := by
        simpa [List.take_succ_cons] using h (j + 1) (by simp; omega)
      have h2 : 0 < flowerC (a :: r.take (j + 1)) := by
        simpa [List.take_succ_cons] using h (j + 2) (by simp; omega)
      have h0 := ih (Nat.le_of_lt hj)
      simp only [List.tail_cons] at h0 ⊢; exact (mul_pos_iff_of_pos_left h1).mp (by nlinarith)

theorem flowerC_tail_pos_of_flowerCTailPos {xs : List ℝ} (h : flowerCTailPos xs) {k : ℕ}
    (hk : k ≤ xs.tail.length) : 0 < flowerC (xs.tail.take k) := (flowerCTailPos_tail h) k hk
theorem flowerU_pos_of_flowerCTailPos {xs : List ℝ} (h : flowerCTailPos xs) : 0 < flowerU xs :=
  div_pos (by linarith [h.dropLast_pos]) (mul_pos (by positivity) h.pos)

/-- Key Euler–Cassini completion identity for `flowerC`. -/
theorem flowerC_tail_append_flowerU {xs : List ℝ} (hxs : xs ≠ []) (hne : flowerC xs ≠ 0) :
    flowerC (xs.tail ++ [flowerU xs]) = (1 + flowerC xs.tail) / flowerC xs := by
  cases xs with | nil => exact (hxs rfl).elim | cons a r =>
    rcases r.eq_nil_or_concat with rfl | ⟨l, z, rfl⟩
    · have ha : a ≠ 0 := fun ha0 ↦ hne (by rw [ha0, flowerC_one, mul_zero])
      simp only [List.tail_cons, List.nil_append, flowerU_one, flowerC_one, flowerC_nil]
      have hs : Real.sqrt 3 ≠ 0 := by positivity
      field_simp; linarith [sqrt_three_mul_sqrt_three]
    · simp only [List.concat_eq_append, List.tail_cons, List.append_assoc,
        List.singleton_append] at hne ⊢
      rw [flowerC_append_two, flowerU_def, show (a :: (l ++ [z])).dropLast = a :: l by
        rw [← List.cons_append, List.dropLast_concat]]
      have hs : Real.sqrt 3 ≠ 0 := by positivity
      have hcas := flowerC_mul_sub_mul a l z; rw [List.cons_append] at hcas
      field_simp; linear_combination hcas

theorem flowerC_tail_append_flowerU_pos {xs : List ℝ} (hxs : xs ≠ []) (h : flowerCTailPos xs) :
    0 < flowerC (xs.tail ++ [flowerU xs]) := by
  rw [flowerC_tail_append_flowerU hxs h.ne_zero]
  exact div_pos (by linarith [(flowerCTailPos_tail h).pos]) h.pos
/-- First shifted `flowerU` evaluation: `flowerU (xs.tail ++ [flowerU xs]) = flowerC xs / √3`. -/
theorem flowerU_tail_append_flowerU {xs : List ℝ} (hxs : xs ≠ []) (hne : flowerC xs ≠ 0)
    (hne' : 1 + flowerC xs.tail ≠ 0) :
    flowerU (xs.tail ++ [flowerU xs]) = flowerC xs / Real.sqrt 3 := by
  rw [flowerU_def, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
    List.append_nil, flowerC_tail_append_flowerU hxs hne]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
theorem flowerU_tail_append_flowerU_of_pos {xs : List ℝ} (hxs : xs ≠ [])
    (h : flowerCTailPos xs) : flowerU (xs.tail ++ [flowerU xs]) = flowerC xs / Real.sqrt 3 :=
  flowerU_tail_append_flowerU hxs h.ne_zero (by linarith [(flowerCTailPos_tail h).pos])
/-- Second step when `xs.length = 1`. -/
theorem flowerU_singleton_step {x : ℝ} (hx : x ≠ 0) :
    flowerU [flowerU ([x].tail ++ [flowerU [x]])] =
      (1 + flowerC [x].tail) / (Real.sqrt 3 * flowerC [x]) := by
  rw [flowerU_tail_append_flowerU (by simp) (by simp [flowerC_one, hx]) (by simp)]
  simp only [List.tail_cons, flowerC_one, flowerC_nil]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hs, flowerU_one]; field_simp; linarith [sqrt_three_mul_sqrt_three]

private lemma flowerC_tail_tail_append_two {a b : ℝ} {rest : List ℝ}
    (hne : flowerC (a :: b :: rest) ≠ 0) (hne' : 1 + flowerC (b :: rest) ≠ 0) :
    flowerC (rest ++ [flowerU (a :: b :: rest),
        flowerU ((b :: rest) ++ [flowerU (a :: b :: rest)])]) = Real.sqrt 3 * a := by
  have hU2 := flowerU_tail_append_flowerU (xs := a :: b :: rest) (by simp) hne hne'
  simp only [List.tail_cons] at hU2; rw [flowerC_append_two, hU2]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hs]
  rcases rest.eq_nil_or_concat with rfl | ⟨l, z, rfl⟩
  · rw [flowerC_two] at hne; rw [List.nil_append, flowerC_one, flowerU_two, flowerC_two,
      flowerC_nil]; field_simp; linarith [sqrt_three_mul_sqrt_three]
  · simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at hne hU2 ⊢
    rw [flowerC_append_two, flowerU_def, show (a :: b :: (l ++ [z])).dropLast = a :: b :: l by
      rw [← List.cons_append, ← List.cons_append, List.dropLast_concat]]
    have hcas := flowerC_mul_sub_mul b l z; rw [List.cons_append] at hcas
    field_simp; rw [flowerC_cons_cons a b l, flowerC_cons_cons a b (l ++ [z])]
    linear_combination (Real.sqrt 3 * a) * hcas

private lemma one_add_flowerC_tail_tail_append {a b : ℝ} {rest : List ℝ}
    (hne : flowerC (a :: b :: rest) ≠ 0) (hne' : 1 + flowerC (b :: rest) ≠ 0) :
    1 + flowerC (rest ++ [flowerU (a :: b :: rest)]) =
      Real.sqrt 3 * a * (1 + flowerC (b :: rest)) / flowerC (a :: b :: rest) := by
  have h1 := flowerC_append_two rest (flowerU (a :: b :: rest))
    (flowerU ((b :: rest) ++ [flowerU (a :: b :: rest)]))
  have hU2 := flowerU_tail_append_flowerU (xs := a :: b :: rest) (by simp) hne hne'
  simp only [List.tail_cons] at hU2; rw [flowerC_tail_tail_append_two hne hne', hU2] at h1
  rw [mul_div_cancel₀ _ (by positivity)] at h1
  have hcons := flowerC_cons_cons a b rest; field_simp; linear_combination -h1 + hcons

/-- Second step when `2 ≤ xs.length`: recovering `u₀` via `flowerU`. -/
theorem flowerU_tail_tail_append_two {xs : List ℝ} (hlen : 2 ≤ xs.length)
    (h : flowerCTailPos xs) :
    flowerU (xs.tail.tail ++ [flowerU xs, flowerU (xs.tail ++ [flowerU xs])]) =
      (1 + flowerC xs.tail) / (Real.sqrt 3 * flowerC xs) := by
  match xs, hlen with
  | a :: b :: rest, _ =>
    have ha0 : a ≠ 0 := (pos_of_mem_of_flowerCTailPos h List.mem_cons_self).ne'
    have hpos_b : 0 < flowerC (b :: rest) := by simpa using (flowerCTailPos_tail h).pos
    have hne' : 1 + flowerC (b :: rest) ≠ 0 := by linarith
    simp only [List.tail_cons]
    rw [flowerU_def, show (rest ++ [flowerU (a :: b :: rest),
        flowerU ((b :: rest) ++ [flowerU (a :: b :: rest)])]).dropLast =
        rest ++ [flowerU (a :: b :: rest)] by simp,
      flowerC_tail_tail_append_two h.ne_zero hne',
      one_add_flowerC_tail_tail_append h.ne_zero hne']
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    have hne := h.ne_zero; field_simp

/-- Full `n`-tuple completion `[u₀] ++ xs ++ [u_{n-2}, u_{n-1}]` from `n - 3` parameters `xs`. -/
noncomputable def flowerComplete (xs : List ℝ) : List ℝ :=
  [(1 + flowerC xs.tail) / (Real.sqrt 3 * flowerC xs)] ++ xs ++
    [flowerU xs, flowerC xs / Real.sqrt 3]

theorem flowerComplete_def (xs : List ℝ) :
    flowerComplete xs = [(1 + flowerC xs.tail) / (Real.sqrt 3 * flowerC xs)] ++ xs ++
      [flowerU xs, flowerC xs / Real.sqrt 3] := by rfl
@[simp] theorem flowerComplete_length (xs : List ℝ) :
    (flowerComplete xs).length = xs.length + 3 := by simp [flowerComplete_def]
theorem flowerComplete_singleton (x : ℝ) :
    flowerComplete [x] = [2 / (3 * x), x, 2 / (3 * x), x] := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hu0 : (1 + flowerC ([x] : List ℝ).tail) / (Real.sqrt 3 * flowerC [x]) = 2 / (3 * x) := by
    simp only [List.tail_cons, flowerC_nil, flowerC_one]
    rw [← mul_assoc, sqrt_three_mul_sqrt_three]; norm_num
  rw [flowerComplete_def, hu0, flowerU_one, flowerC_one, mul_div_cancel_left₀ _ hs]; simp
@[simp] theorem flowerComplete_tail_take (xs : List ℝ) :
    (flowerComplete xs).tail.take xs.length = xs := by simp [flowerComplete_def]
theorem flowerComplete_getElem_penult (xs : List ℝ) :
    (flowerComplete xs)[xs.length + 1]'(by simp) = flowerU xs := by simp [flowerComplete_def]
theorem flowerComplete_getElem_last {xs : List ℝ} (hxs : xs ≠ []) (h : flowerCTailPos xs) :
    (flowerComplete xs)[xs.length + 2]'(by simp) = flowerU (xs.tail ++ [flowerU xs]) := by
  rw [flowerU_tail_append_flowerU_of_pos hxs h]; simp [flowerComplete_def]
theorem flowerComplete_getElem_zero (xs : List ℝ) : (flowerComplete xs)[0]'(by simp) =
    (1 + flowerC xs.tail) / (Real.sqrt 3 * flowerC xs) := by simp [flowerComplete_def]
theorem flowerComplete_getElem_zero_two_le {xs : List ℝ} (hlen : 2 ≤ xs.length)
    (h : flowerCTailPos xs) : (flowerComplete xs)[0]'(by simp) =
      flowerU (xs.tail.tail ++ [flowerU xs, flowerU (xs.tail ++ [flowerU xs])]) := by
  rw [flowerComplete_getElem_zero, flowerU_tail_tail_append_two hlen h]

/-- Every entry of `flowerComplete xs` is positive under `flowerCTailPos xs`. -/
theorem pos_of_mem_flowerComplete {xs : List ℝ} (h : flowerCTailPos xs) {u : ℝ}
    (hu : u ∈ flowerComplete xs) : 0 < u := by
  simp only [flowerComplete_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with (rfl | hx) | (rfl | rfl)
  · exact div_pos (by linarith [(flowerCTailPos_tail h).pos]) (mul_pos (by positivity) h.pos)
  · exact pos_of_mem_of_flowerCTailPos h hx
  · exact flowerU_pos_of_flowerCTailPos h
  · exact div_pos h.pos (by positivity)

/-- One-step shift on `n - 3` parameters: `(xs ++ [flowerU xs]).tail`. -/
noncomputable def flowerStep (xs : List ℝ) : List ℝ := (xs ++ [flowerU xs]).tail

theorem flowerStep_def (xs : List ℝ) : flowerStep xs = (xs ++ [flowerU xs]).tail := by rfl
@[simp] theorem flowerStep_length {xs : List ℝ} (hxs : xs ≠ []) :
    (flowerStep xs).length = xs.length := by
  cases xs with | nil => exact (hxs rfl).elim | cons _ _ => simp [flowerStep_def]
/-- `flowerStep` preserves `flowerCTailPos` for nonempty `xs`. -/
theorem flowerCTailPos_flowerStep {xs : List ℝ} (hxs : xs ≠ []) (h : flowerCTailPos xs) :
    flowerCTailPos (flowerStep xs) := by
  cases xs with | nil => exact (hxs rfl).elim | cons a r =>
    simp only [flowerStep_def, List.cons_append, List.tail_cons]
    intro k hk; rw [List.length_append, List.length_singleton] at hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hk_lt
    · rw [show r.length + 1 = (r ++ [flowerU (a :: r)]).length by simp, List.take_length]
      exact flowerC_tail_append_flowerU_pos hxs h
    · rw [List.take_append_of_le_length (Nat.le_of_lt_succ hk_lt)]
      exact (flowerCTailPos_tail h) k (Nat.le_of_lt_succ hk_lt)
/-- Rotating `flowerComplete xs` left by `1` yields `flowerComplete (flowerStep xs)`. -/
theorem rotate_one_flowerComplete {xs : List ℝ} (hxs : xs ≠ []) (h : flowerCTailPos xs) :
    (flowerComplete xs).rotate 1 = flowerComplete (flowerStep xs) := by
  rw [show (flowerComplete xs).rotate 1 = xs ++ [flowerU xs, flowerC xs / Real.sqrt 3,
      (1 + flowerC xs.tail) / (Real.sqrt 3 * flowerC xs)] by
    rw [flowerComplete_def, List.singleton_append, List.cons_append, List.rotate_cons_succ,
      List.rotate_zero]; simp]
  cases xs with | nil => exact (hxs rfl).elim | cons a r => cases r with
  | nil =>
    simp only [flowerStep_def, List.cons_append, List.nil_append, List.tail_cons]
    have ha0 : a ≠ 0 := (pos_of_mem_of_flowerCTailPos h List.mem_cons_self).ne'
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    have hu0 : (1 + flowerC ([] : List ℝ)) / (Real.sqrt 3 * flowerC [a]) = 2 / (3 * a) := by
      simp only [flowerC_nil, flowerC_one]; rw [← mul_assoc, sqrt_three_mul_sqrt_three]; norm_num
    rw [flowerComplete_singleton, flowerU_one, hu0, flowerC_one, mul_div_cancel_left₀ _ hs,
      show 2 / (3 * (2 / (3 * a))) = a by field_simp]
  | cons b rest =>
    simp only [flowerStep_def, List.cons_append, List.tail_cons]
    have hpos_b : 0 < flowerC (b :: rest) := by simpa using (flowerCTailPos_tail h).pos
    have hne' : 1 + flowerC (b :: rest) ≠ 0 := by linarith
    have hsc := flowerC_tail_append_flowerU (xs := a :: b :: rest) (by simp) h.ne_zero
    have hsu := flowerU_tail_append_flowerU_of_pos (xs := a :: b :: rest) (by simp) h
    simp only [List.tail_cons] at hsc hsu
    have hu0_step : (1 + flowerC (b :: (rest ++ [flowerU (a :: b :: rest)])).tail) /
          (Real.sqrt 3 * flowerC (b :: (rest ++ [flowerU (a :: b :: rest)]))) = a := by
      rw [List.tail_cons, ← List.cons_append, hsc,
        one_add_flowerC_tail_tail_append h.ne_zero hne']
      have hs : Real.sqrt 3 ≠ 0 := by positivity
      have hfc := h.ne_zero; field_simp
    rw [flowerComplete_def]; simp only [List.cons_append] at hu0_step hsu hsc ⊢
    rw [hu0_step, hsu, hsc, div_div, mul_comm (flowerC _) (Real.sqrt 3)]; simp
/-- Every cyclic rotation of `flowerComplete xs` is `flowerComplete ((flowerStep^[k]) xs)`. -/
theorem rotate_flowerComplete {xs : List ℝ} (hxs : xs ≠ []) (h : flowerCTailPos xs) (k : ℕ) :
    (flowerComplete xs).rotate k = flowerComplete ((flowerStep^[k]) xs) ∧
      ((flowerStep^[k]) xs).length = xs.length ∧ flowerCTailPos ((flowerStep^[k]) xs) := by
  induction k with | zero => simp [h] | succ k ih =>
    obtain ⟨hrot, hlen, hpos⟩ := ih
    have hne : (flowerStep^[k]) xs ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, hlen]; exact List.length_pos_of_ne_nil hxs
    exact ⟨by rw [← List.rotate_rotate, hrot, rotate_one_flowerComplete hne hpos,
        Function.iterate_succ_apply'],
      by rw [Function.iterate_succ_apply', flowerStep_length hne, hlen],
      by rw [Function.iterate_succ_apply']; exact flowerCTailPos_flowerStep hne hpos⟩
/-- Reversal preserves `flowerCTailPos`. -/
theorem flowerCTailPos_reverse {xs : List ℝ} (h : flowerCTailPos xs) :
    flowerCTailPos xs.reverse := by
  have hdrop : ∀ j : ℕ, flowerCTailPos (xs.drop j) := fun j ↦ by
    induction j with | zero => simpa using h | succ _ ih =>
      rw [← List.drop_drop, List.drop_one]; exact flowerCTailPos_tail ih
  intro k hk; rw [List.length_reverse] at hk
  have htake : xs.reverse.take k = (xs.drop (xs.length - k)).reverse := by
    have hrev := congrArg List.reverse (List.take_append_drop (xs.length - k) xs)
    have hlen : (xs.drop (xs.length - k)).reverse.length = k := by simp [Nat.sub_sub_self hk]
    rw [List.reverse_append] at hrev
    rw [← hrev, List.take_append_of_le_length hlen.ge]; nth_rw 1 [← hlen]; rw [List.take_length]
  rw [htake, flowerC_reverse]; exact (hdrop (xs.length - k)).pos
/-- Rotating `(flowerComplete xs).reverse` left by `1` yields `flowerComplete xs.reverse`. -/
theorem rotate_one_reverse_flowerComplete (xs : List ℝ) :
    (flowerComplete xs).reverse.rotate 1 = flowerComplete xs.reverse := by
  have hu0 : (1 + flowerC xs.reverse.tail) / (Real.sqrt 3 * flowerC xs.reverse) = flowerU xs := by
    rw [show xs.reverse.tail = xs.dropLast.reverse by
        rcases xs.eq_nil_or_concat with rfl | ⟨_, _, rfl⟩ <;> simp,
      flowerC_reverse, flowerC_reverse, flowerU_def]
  have hup : flowerU xs.reverse = (1 + flowerC xs.tail) / (Real.sqrt 3 * flowerC xs) := by
    rw [flowerU_def, show xs.reverse.dropLast = xs.tail.reverse by cases xs <;> simp,
      flowerC_reverse, flowerC_reverse]
  simp only [flowerComplete_def, List.append_assoc, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.rotate_cons_succ, List.rotate_zero]
  rw [hu0, hup, flowerC_reverse]
/-- Every cyclic rotation of `(flowerComplete xs).reverse` equals `flowerComplete ys`. -/
theorem rotate_reverse_flowerComplete {xs : List ℝ} (hxs : xs ≠ []) (h : flowerCTailPos xs)
    (k : ℕ) : ∃ ys : List ℝ, ys.length = xs.length ∧ flowerCTailPos ys ∧
      (flowerComplete xs).reverse.rotate k = flowerComplete ys := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (flowerComplete xs).reverse.rotate k =
      ((flowerComplete xs).reverse.rotate 1).rotate m := by cases k with
    | zero => exact ⟨xs.length + 2, by rw [List.rotate_zero, List.rotate_rotate,
        show 1 + (xs.length + 2) = (flowerComplete xs).reverse.length by simp; omega,
        List.rotate_length]⟩
    | succ m => exact ⟨m, by rw [show m + 1 = 1 + m by omega, ← List.rotate_rotate]⟩
  obtain ⟨hrot, hlen', hpos'⟩ := rotate_flowerComplete (xs := xs.reverse)
    (by simpa using hxs) (flowerCTailPos_reverse h) m
  exact ⟨_, by simpa using hlen', hpos', by rw [hm, rotate_one_reverse_flowerComplete, hrot]⟩
theorem flowerCTailPos_slice_of_rotate {xs : List ℝ} (hxs : xs ≠ []) (h : flowerCTailPos xs)
    (k : ℕ) : flowerCTailPos (((flowerComplete xs).rotate k).tail.take xs.length) := by
  obtain ⟨hrot, hlen, _⟩ := rotate_flowerComplete hxs h k
  rwa [hrot, ← hlen, flowerComplete_tail_take]
theorem flowerCTailPos_slice_of_reverse_rotate {xs : List ℝ} (hxs : xs ≠ [])
    (h : flowerCTailPos xs) (k : ℕ) :
    flowerCTailPos (((flowerComplete xs).reverse.rotate k).tail.take xs.length) := by
  obtain ⟨ys, hlen, hpos, hrot⟩ := rotate_reverse_flowerComplete hxs h k
  rwa [hrot, ← hlen, flowerComplete_tail_take]

private lemma rotate_getElem_mod_eq_flowerU {q : List ℝ} {m : ℕ} (hm : q.length = m + 3)
    (hrot_all : ∀ k : ℕ, ∃ ys : List ℝ, ys.length = m ∧ q.rotate k = flowerComplete ys)
    (j : ℕ) : q[j % q.length]'(Nat.mod_lt _ (by omega)) =
      flowerU ((q.rotate (j + 2)).tail.take m) := by
  obtain ⟨ys, hlen, hrot⟩ := hrot_all (j + 2)
  have hlt : m + 1 < (q.rotate (j + 2)).length := by simp [hm]
  have hget := List.getElem_rotate q (j + 2) (m + 1) hlt
  simp only [show (m + 1 + (j + 2)) % q.length = j % q.length by
    rw [hm, show m + 1 + (j + 2) = j + (m + 3) by omega, Nat.add_mod_right]] at hget
  have hpen : (flowerComplete ys)[m + 1]'(by simp only [flowerComplete_length, hlen]; omega) =
      flowerU ys := by simpa [hlen] using flowerComplete_getElem_penult ys
  rw [← hget, show (q.rotate (j + 2))[m + 1]'hlt = flowerU ys by simpa [hrot] using hpen,
    hrot, ← hlen, flowerComplete_tail_take]

/-- Entry `j % n` of `flowerComplete xs` equals `flowerU` of its `n - 3` preceding entries. -/
theorem flowerComplete_getElem_mod_eq_flowerU {xs : List ℝ} (hxs : xs ≠ [])
    (h : flowerCTailPos xs) (j : ℕ) :
    (flowerComplete xs)[j % (flowerComplete xs).length]'(Nat.mod_lt _ (by simp)) =
      flowerU (((flowerComplete xs).rotate (j + 2)).tail.take xs.length) :=
  rotate_getElem_mod_eq_flowerU (flowerComplete_length xs) (fun k ↦ by
    obtain ⟨hr, hl, _⟩ := rotate_flowerComplete hxs h k; exact ⟨_, hl, hr⟩) j
/-- Entry `j % n` of `(flowerComplete xs).reverse` equals `flowerU` of its `n - 3` preceding
entries. -/
theorem flowerComplete_reverse_getElem_mod_eq_flowerU {xs : List ℝ} (hxs : xs ≠ [])
    (h : flowerCTailPos xs) (j : ℕ) :
    (flowerComplete xs).reverse[j % (flowerComplete xs).reverse.length]'(Nat.mod_lt _ (by simp)) =
      flowerU (((flowerComplete xs).reverse.rotate (j + 2)).tail.take xs.length) :=
  rotate_getElem_mod_eq_flowerU (by simp) (fun k ↦ by
    obtain ⟨ys, hl, _, hr⟩ := rotate_reverse_flowerComplete hxs h k; exact ⟨ys, hl, hr⟩) j
/-- Telescoping reciprocal sum for `flowerC`. -/
theorem sum_inv_flowerC_range_length {xs : List ℝ} (hxs : xs ≠ []) (h : flowerCTailPos xs) :
    (∑ j ∈ Finset.range xs.length, 1 / (flowerC (xs.take j) * flowerC (xs.take (j + 1)))) =
      flowerC xs.tail / flowerC xs := by
  have hmap_ne : xs.map (Real.sqrt 3 * ·) ≠ [] := by simpa using hxs
  have hne : ∀ k ≤ (xs.map (Real.sqrt 3 * ·)).length,
      minusCont ((xs.map (Real.sqrt 3 * ·)).take k) ≠ 0 := fun k hk ↦ by
    rw [List.length_map] at hk; simpa [flowerC_def, List.map_take] using (h k hk).ne'
  simpa [flowerC_def, List.map_take, List.map_tail] using
    sum_inv_minusCont_range_length hmap_ne hne

/-! ### Part 4: `ℚ(√3)` Rationality -/

private lemma sqrt_three_mem_adjoin :
    Real.sqrt 3 ∈ Algebra.adjoin ℚ ({Real.sqrt 3} : Set ℝ) := Algebra.subset_adjoin rfl

/-- Explicit `a + b √3` characterization of `Algebra.adjoin ℚ ({Real.sqrt 3} : Set ℝ)`. -/
theorem mem_adjoin_sqrt_three_iff (x : ℝ) :
    x ∈ Algebra.adjoin ℚ ({Real.sqrt 3} : Set ℝ) ↔
      ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 3 := by
  constructor
  · intro hx; induction hx using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.mp hy]; exact ⟨0, 1, by simp⟩
    | algebraMap q => exact ⟨q, 0, by simp⟩
    | add _ _ _ _ ihx ihy =>
      obtain ⟨a₁, b₁, rfl⟩ := ihx; obtain ⟨a₂, b₂, rfl⟩ := ihy
      exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
    | mul _ _ _ _ ihx ihy =>
      obtain ⟨a₁, b₁, rfl⟩ := ihx; obtain ⟨a₂, b₂, rfl⟩ := ihy
      exact ⟨a₁ * a₂ + 3 * b₁ * b₂, a₁ * b₂ + b₁ * a₂,
        by push_cast; linear_combination (b₁ * b₂ : ℝ) * sqrt_three_mul_sqrt_three⟩
  · rintro ⟨a, b, rfl⟩; exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b) sqrt_three_mem_adjoin)
/-- Multiplicative inverses of nonzero elements of `ℚ(√3)` stay in `ℚ(√3)`. -/
theorem inv_mem_adjoin_sqrt_three {x : ℝ}
    (hx : x ∈ Algebra.adjoin ℚ ({Real.sqrt 3} : Set ℝ)) (hne : x ≠ 0) :
    x⁻¹ ∈ Algebra.adjoin ℚ ({Real.sqrt 3} : Set ℝ) := by
  obtain ⟨a, b, rfl⟩ := (mem_adjoin_sqrt_three_iff x).mp hx
  have hconj_ne : (a : ℝ) - (b : ℝ) * Real.sqrt 3 ≠ 0 := by
    intro h0; by_cases hb : b = 0
    · subst hb; simp only [Rat.cast_zero, zero_mul, sub_zero, add_zero] at h0 hne; exact hne h0
    · apply (Nat.Prime.irrational_sqrt Nat.prime_three).ne_rat (a / b)
      have hb' : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb; push_cast; field_simp; linarith
  have hd_ne : a ^ 2 - 3 * b ^ 2 ≠ 0 := by
    intro hd; have hc : ((a ^ 2 - 3 * b ^ 2 : ℚ) : ℝ) = 0 := by simp [hd]
    push_cast at hc
    exact (mul_eq_zero.mp (show ((a : ℝ) + (b : ℝ) * Real.sqrt 3) *
      ((a : ℝ) - (b : ℝ) * Real.sqrt 3) = 0 by
      linear_combination hc - (b : ℝ) ^ 2 * sqrt_three_mul_sqrt_three)).elim hne hconj_ne
  have hinv : ((a : ℝ) + (b : ℝ) * Real.sqrt 3)⁻¹ = ((a / (a ^ 2 - 3 * b ^ 2) : ℚ) : ℝ) +
      ((-b / (a ^ 2 - 3 * b ^ 2) : ℚ) : ℝ) * Real.sqrt 3 := by
    have hd_real : ((a ^ 2 - 3 * b ^ 2 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd_ne
    push_cast at hd_real ⊢; rw [inv_eq_one_div, div_eq_iff hne]; field_simp
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); ring_nf; rw [hsq]
  rw [hinv]; exact (mem_adjoin_sqrt_three_iff _).mpr ⟨_, _, rfl⟩

private lemma minusCont_mem_subalgebra {S : Subalgebra ℚ ℝ} :
    ∀ ys : List ℝ, (∀ y ∈ ys, y ∈ S) → minusCont ys ∈ S
  | [], _ => Subalgebra.one_mem _
  | [a], ha => ha a List.mem_cons_self
  | a :: b :: rest, h => Subalgebra.sub_mem _
      (Subalgebra.mul_mem _ (h a List.mem_cons_self) (minusCont_mem_subalgebra (b :: rest)
        fun z hz ↦ h z (List.mem_cons_of_mem a hz)))
      (minusCont_mem_subalgebra rest fun z hz ↦ h z (List.mem_cons_of_mem a (by simp [hz])))
/-- If all entries of `xs` lie in `ℚ(√3)`, then `flowerC xs ∈ ℚ(√3)`. -/
theorem flowerC_mem_adjoin_sqrt_three {xs : List ℝ}
    (hxs : ∀ x ∈ xs, x ∈ Algebra.adjoin ℚ ({Real.sqrt 3} : Set ℝ)) :
    flowerC xs ∈ Algebra.adjoin ℚ ({Real.sqrt 3} : Set ℝ) := by
  rw [flowerC_def]; refine minusCont_mem_subalgebra _ fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact Subalgebra.mul_mem _ sqrt_three_mem_adjoin (hxs x hx)
/-- If all entries of `xs` lie in `ℚ(√3)` and `flowerC xs ≠ 0`, then `flowerU xs ∈ ℚ(√3)`. -/
theorem flowerU_mem_adjoin_sqrt_three {xs : List ℝ}
    (hxs : ∀ x ∈ xs, x ∈ Algebra.adjoin ℚ ({Real.sqrt 3} : Set ℝ)) (hne : flowerC xs ≠ 0) :
    flowerU xs ∈ Algebra.adjoin ℚ ({Real.sqrt 3} : Set ℝ) := by
  have hdrop := flowerC_mem_adjoin_sqrt_three fun x hx ↦ hxs x (List.mem_of_mem_dropLast hx)
  rw [flowerU_def, div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) hdrop)
    (inv_mem_adjoin_sqrt_three (Subalgebra.mul_mem _ sqrt_three_mem_adjoin
      (flowerC_mem_adjoin_sqrt_three hxs)) (mul_ne_zero (by positivity) hne))

end Papers.arxiv_2503_06334
