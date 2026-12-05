module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Rakesh Kumar, Subhamoy Maitra,
   Uddipto Mandal, "On Construction of Approximate Real Mutually Unbiased Bases for an infinite
   class of dimensions $d \not\equiv 0 \bmod 4$", arXiv:2507.07028,
   https://arxiv.org/abs/2507.07028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07028.Reduction

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hadamard Normalization and Explicit `t = 1, 2` Constructions (`arXiv:2507.07028`, Section 3.2)

This module formalizes Hadamard matrix normalization and the explicit `t = 1` and `t = 2`
constructions of Section 3.2 (`ch6:subsection:cases_for_hadamard`) of Ajeet Kumar, Rakesh Kumar,
Subhamoy Maitra, and Uddipto Mandal, *On Construction of Approximate Real Mutually Unbiased Bases
for an infinite class of dimensions $d \not\equiv 0 \bmod 4$* (`arXiv:2507.07028`).

## Main definitions

- `u2Pos₁`, `u2Pos₂`, `u2Neg₁`, `u2Neg₂`: the four `2 × 2` blocks of Section 3.2.2 satisfying
  `U ^ 2 = ± 2 • U - 2 • 1`.

## Main results

- `isHadamard_signFlip`, `exists_normalized_hadamard`, `exists_hadamard_topLeft_one`,
  `exists_hadamard_topLeft_two`: row/column normalization of any `4n × 4n` (`n ≥ 1`) real
  Hadamard matrix to expose the canonical top-left `1 × 1` or `2 × 2` block.
- `case1_Y₁_formula`, `case1_Y₂_formula`, `case1_entry_sets`, `case1_upper_bound_lt`,
  `case1_Y₁_epsHadamard` (Section 3.2.1, `t = 1`): exact entry sets and `ε < 1 / (2 * √n)`
  (`ε < 1`) for all `n ≥ 1`.
- `u2Pos_sq`, `u2Neg_sq`, `case2_pos_formulas`, `case2_neg_formulas`, `case2_upper_bound_lt`,
  `case2_pos_Y₁_epsHadamard`, `case2_pos_Y₂_epsHadamard`,
  `case2_Y₁_better_than_Y₂_counterexample` (Section 3.2.2, `t = 2`): explicit inverses, `< 2 / √n`
  bounds, and a witness on `H₄` showing `hadamardDeviation Y₁ < hadamardDeviation Y₂`.
-/

public section

namespace Papers.arxiv_2507_07028

open scoped Matrix

/-! ### Helper Arithmetic and Hadamard Matrix Normalization -/

section Normalization

private theorem sq_sqrt_four_mul (n : ℕ) : (Real.sqrt (4 * n : ℕ)) ^ 2 = 4 * (n : ℝ) := by
  rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat]

private theorem sqrt_four_mul_facts {n : ℕ} (hn : 0 < n) :
    Real.sqrt (4 * n : ℕ) = 2 * Real.sqrt n ∧
      (2 : ℝ) ≤ Real.sqrt (4 * n : ℕ) ∧
      0 < Real.sqrt (4 * n : ℕ) ∧
      (Real.sqrt (4 * n : ℕ)) ^ 2 = 4 * (n : ℝ) := by
  have hs_eq : Real.sqrt (4 * n : ℕ) = 2 * Real.sqrt n := sqrt_four_mul n
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast hn
  exact ⟨hs_eq, by linarith, by linarith, sq_sqrt_four_mul n⟩

/-- Row and column sign-flipping preserves `Matrix.IsHadamard` over `ℤ`. -/
theorem isHadamard_signFlip {m : ℕ} {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard)
    (r c : Fin m → ℤ) (hr : ∀ i, r i = 1 ∨ r i = -1) (hc : ∀ j, c j = 1 ∨ c j = -1) :
    (Matrix.of fun i j ↦ r i * H i j * c j).IsHadamard := by
  have hpm : ∀ i j, H i j = 1 ∨ H i j = -1 := fun i j ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j)
  have hr2 : ∀ i, r i * r i = 1 := fun i ↦ by rcases hr i with h | h <;> simp [h]
  have hc2 : ∀ j, c j * c j = 1 := fun j ↦ by rcases hc j with h | h <;> simp [h]
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    simp only [Matrix.of_apply]
    rcases hr i with h1 | h1 <;> rcases hpm i j with h2 | h2 <;> rcases hc j with h3 | h3 <;>
      simp [h1, h2, h3]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin]
    have hsum : ∑ x : Fin m, r i * H i x * c x * (r j * H j x * c x) =
        r i * r j * (H * Hᴴ) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, star_trivial]
      calc r i * H i x * c x * (r j * H j x * c x)
          = r i * r j * (H i x * H j x) * (c x * c x) := by ring
        _ = r i * r j * (H i x * H j x) := by rw [hc2 x, mul_one]
    rw [hsum, hH.mul_conjTranspose]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin]
    split_ifs with hij
    · subst hij; rw [hr2 i, one_mul]
    · simp
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin]
    have hsum : ∑ x : Fin m, r x * H x i * c i * (r x * H x j * c j) =
        c i * c j * (Hᴴ * H) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, star_trivial]
      calc r x * H x i * c i * (r x * H x j * c j)
          = c i * c j * (H x i * H x j) * (r x * r x) := by ring
        _ = c i * c j * (H x i * H x j) := by rw [hr2 x, mul_one]
    rw [hsum, hH.conjTranspose_mul]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin]
    split_ifs with hij
    · subst hij; rw [hc2 i, one_mul]
    · simp

/-- Every `4n × 4n` (`n ≥ 1`) real Hadamard matrix can be normalized via row/column sign flips so
that its first row and first column are all `+1`. -/
theorem exists_normalized_hadamard {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ} (hH : H.IsHadamard) :
    ∃ H' : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ,
      H'.IsHadamard ∧ (∀ j, H' ⟨0, by omega⟩ j = 1) ∧ (∀ i, H' i ⟨0, by omega⟩ = 1) := by
  have hpm : ∀ i j, H i j = 1 ∨ H i j = -1 := fun i j ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j)
  let z0 : Fin (4 * n) := ⟨0, by omega⟩
  let c : Fin (4 * n) → ℤ := fun j ↦ H z0 j
  let r : Fin (4 * n) → ℤ := fun i ↦ H i z0 * H z0 z0
  have hc : ∀ j, c j = 1 ∨ c j = -1 := fun j ↦ hpm z0 j
  have hr : ∀ i, r i = 1 ∨ r i = -1 := fun i ↦ by
    rcases hpm i z0 with h1 | h1 <;> rcases hpm z0 z0 with h2 | h2 <;> simp [r, h1, h2]
  refine ⟨Matrix.of fun i j ↦ r i * H i j * c j, isHadamard_signFlip hH r c hr hc, ?_, ?_⟩
  · intro j
    simp only [Matrix.of_apply, r, c]
    rcases hpm z0 z0 with h1 | h1 <;> rcases hpm z0 j with h2 | h2 <;> simp [z0, h1, h2]
  · intro i
    simp only [Matrix.of_apply, r, c]
    rcases hpm i z0 with h1 | h1 <;> rcases hpm z0 z0 with h2 | h2 <;> simp [z0, h1, h2]

/-- **Case `t = 1` normalization**: every `4n × 4n` (`n ≥ 1`) Hadamard matrix can be normalized so
that `blockU = 1` (i.e. `U = [1]`). -/
theorem exists_hadamard_topLeft_one {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ} (hH : H.IsHadamard) :
    ∃ H' : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ,
      H'.IsHadamard ∧ blockU (by omega : 1 ≤ 4 * n) H' = 1 := by
  obtain ⟨H', hH', hrow0, _⟩ := exists_normalized_hadamard hn hH
  refine ⟨H', hH', ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp only [blockU_apply, Matrix.one_apply, ↓reduceIte]
  have hz : splitBlockEquiv (by omega : 1 ≤ 4 * n) (.inl ⟨0, by omega⟩) = ⟨0, by omega⟩ :=
    Fin.ext (by simp)
  rw [hz, hrow0]
  simp

/-- First canonical `2 × 2` block `U = [[1, -1], [1, 1]]` of Section 3.2.2 (`U ^ 2 = 2U - 2I`). -/
def u2Pos₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else 1

/-- Second `2 × 2` block `U = [[1, 1], [-1, 1]]` of Section 3.2.2 (`U ^ 2 = 2U - 2I`). -/
def u2Pos₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 else 1

/-- Third `2 × 2` block `U = [[-1, -1], [1, -1]]` of Section 3.2.2 (`U ^ 2 = -2U - 2I`). -/
def u2Neg₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else -1

/-- Fourth `2 × 2` block `U = [[-1, 1], [-1, -1]]` of Section 3.2.2 (`U ^ 2 = -2U - 2I`). -/
def u2Neg₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else -1

/-- **Case `t = 2` normalization**: every `4n × 4n` (`n ≥ 1`) Hadamard matrix can be transformed
(via sign flips and a column swap) to have top-left `2 × 2` block `u2Pos₁ = [[1, -1], [1, 1]]`. -/
theorem exists_hadamard_topLeft_two {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ} (hH : H.IsHadamard) :
    ∃ H' : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ,
      H'.IsHadamard ∧ blockU (by omega : 2 ≤ 4 * n) H' = u2Pos₁ := by
  obtain ⟨H₁, hH₁, hrow0, hcol0⟩ := exists_normalized_hadamard hn hH
  let z0 : Fin (4 * n) := ⟨0, by omega⟩
  let z1 : Fin (4 * n) := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := Fin.ne_of_val_ne (by dsimp [z0, z1]; omega)
  have horth01 : ∑ j : Fin (4 * n), H₁ z1 j = 0 := by
    have hmul := congr_fun (congr_fun hH₁.mul_conjTranspose z0) z1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, h01, ↓reduceIte, smul_zero] at hmul
    convert hmul using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrow0 j, one_mul]
  have hex : ∃ j₁ : Fin (4 * n), H₁ z1 j₁ = -1 := by
    by_contra hno
    push Not at hno
    have hall : ∀ j : Fin (4 * n), H₁ z1 j = 1 := fun j ↦ by
      rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH₁.apply_mem z1 j) with h | h
      · exact h
      · exact absurd h (hno j)
    simp only [hall, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at horth01
    omega
  obtain ⟨j₁, hj₁⟩ := hex
  have hj₁0 : j₁ ≠ z0 := by
    intro h; rw [h, hcol0 z1] at hj₁; omega
  let τ : Equiv.Perm (Fin (4 * n)) := Equiv.swap z1 j₁
  let H₂ : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ := H₁.submatrix id τ
  have hH₂ : H₂.IsHadamard :=
    (Matrix.isHadamard_submatrix_equiv_iff (Equiv.refl _) τ).mpr hH₁
  let r : Fin (4 * n) → ℤ := fun _ ↦ 1
  let c : Fin (4 * n) → ℤ := fun j ↦ if j = z1 then -1 else 1
  let H₃ : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ := Matrix.of fun i j ↦ r i * H₂ i j * c j
  have hH₃ : H₃.IsHadamard := isHadamard_signFlip hH₂ r c (fun _ ↦ Or.inl rfl)
    (fun j ↦ by simp only [c]; split_ifs <;> simp)
  have hτ0 : τ z0 = z0 := Equiv.swap_apply_of_ne_of_ne h01 hj₁0.symm
  have hτ1 : τ z1 = j₁ := Equiv.swap_apply_left z1 j₁
  have hsp0 : splitBlockEquiv (by omega : 2 ≤ 4 * n) (.inl 0) = z0 :=
    Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
  have hsp1 : splitBlockEquiv (by omega : 2 ≤ 4 * n) (.inl 1) = z1 :=
    Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
  have hrow0' : ∀ j, H₁ z0 j = 1 := hrow0
  have hcol0' : ∀ i, H₁ i z0 = 1 := hcol0
  refine ⟨H₃, hH₃, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockU_apply, u2Pos₁, hsp0, hsp1, H₃, H₂, r, c, hτ0, hτ1, hrow0', hcol0', hj₁, h01]

end Normalization

/-! ### Section 3.2.1: Explicit Case `t = 1` -/

section Case1

/-- Explicit closed form for `hadamardReductionY₁` (denoted `Y₂` in Section 3.2.1) when `t = 1`
and `U = [1]`. -/
theorem case1_Y₁_formula {n : ℕ} (hn : 0 < n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ}
    (hU : blockU (by omega : 1 ≤ 4 * n) H = 1) :
    let ht : 1 ≤ 4 * n := by omega
    let s : ℝ := Real.sqrt (4 * n : ℕ)
    hadamardReductionY₁ ht H =
      s⁻¹ • (blockD ht H - (s + 1)⁻¹ • (blockW ht H * blockV ht H)) := by
  intro ht s
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : 0 < s := by
    rw [show s = 2 * Real.sqrt n from sqrt_four_mul n]; positivity
  have hs1 : s + 1 ≠ 0 := by linarith
  have hinv : (1 + s⁻¹ • blockU ht H)⁻¹ = (s / (s + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hU]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue, Fin.mk_zero, ↓reduceIte,
      smul_eq_mul, mul_one]
    field_simp [hs_pos.ne', hs1]
  rw [hadamardReductionY₁_eq, show Real.sqrt (4 * n : ℕ) = s from rfl, hinv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one]
  field_simp [hs_pos.ne', hs1]

/-- Explicit closed form for `hadamardReductionY₂` (denoted `Y₁` in Section 3.2.1) when `t = 1`
and `U = [1]`. -/
theorem case1_Y₂_formula {n : ℕ} (hn : 0 < n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ}
    (hU : blockU (by omega : 1 ≤ 4 * n) H = 1) :
    let ht : 1 ≤ 4 * n := by omega
    let s : ℝ := Real.sqrt (4 * n : ℕ)
    hadamardReductionY₂ ht H =
      s⁻¹ • (blockD ht H + (s - 1)⁻¹ • (blockW ht H * blockV ht H)) := by
  intro ht s
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast hn
  have hs_ge2 : (2 : ℝ) ≤ s := by
    rw [show s = 2 * Real.sqrt n from sqrt_four_mul n]; linarith
  have hs_pos : 0 < s := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  have hinv : (1 - s⁻¹ • blockU ht H)⁻¹ = (s / (s - 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hU]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue, Fin.mk_zero, ↓reduceIte,
      smul_eq_mul, mul_one]
    field_simp [hs_pos.ne', hs1]
  rw [hadamardReductionY₂_eq, show Real.sqrt (4 * n : ℕ) = s from rfl, hinv]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one]
  field_simp [hs_pos.ne', hs1]

/-- Exact entry-value membership for `t = 1` (Section 3.2.1, L530–531). -/
theorem case1_entry_sets {n : ℕ} (hn : 0 < n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ}
    (hH : H.IsHadamard) (hU : blockU (by omega : 1 ≤ 4 * n) H = 1) :
    let ht : 1 ≤ 4 * n := by omega
    let s : ℝ := Real.sqrt (4 * n : ℕ)
    (∀ i j, |hadamardReductionY₁ ht H i j| = s⁻¹ * (1 + (s + 1)⁻¹) ∨
            |hadamardReductionY₁ ht H i j| = s⁻¹ * (1 - (s + 1)⁻¹)) ∧
    (∀ i j, |hadamardReductionY₂ ht H i j| = s⁻¹ * (1 + (s - 1)⁻¹) ∨
            |hadamardReductionY₂ ht H i j| = s⁻¹ * (1 - (s - 1)⁻¹)) := by
  intro ht s
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast hn
  have hs_ge2 : (2 : ℝ) ≤ s := by
    rw [show s = 2 * Real.sqrt n from sqrt_four_mul n]; linarith
  have hs_pos : 0 < s := by linarith
  have hpm : ∀ a b, (H a b : ℝ) = 1 ∨ (H a b : ℝ) = -1 := fun a b ↦ by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem a b) with h | h <;> simp [h]
  constructor
  · intro i j
    rw [case1_Y₁_formula hn hU]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique,
      Fin.default_eq_zero, Fin.isValue, smul_eq_mul, blockD_apply, blockW_apply, blockV_apply]
    have hp1 : 0 ≤ 1 + (s + 1)⁻¹ := by positivity
    have hp2 : 0 ≤ 1 - (s + 1)⁻¹ := by
      have : (s + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    rcases hpm (splitBlockEquiv ht (.inr i)) (splitBlockEquiv ht (.inr j)) with hD | hD <;>
    rcases hpm (splitBlockEquiv ht (.inr i)) (splitBlockEquiv ht (.inl 0)) with hW | hW <;>
    rcases hpm (splitBlockEquiv ht (.inl 0)) (splitBlockEquiv ht (.inr j)) with hV | hV
    · right; rw [hD, hW, hV, mul_one, mul_one, abs_mul, abs_of_pos (inv_pos.mpr hs_pos),
        abs_of_nonneg hp2]
    · left; rw [hD, hW, hV, mul_neg_one, mul_neg_one, sub_neg_eq_add, abs_mul,
        abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp1]
    · left; rw [hD, hW, hV, neg_one_mul, mul_neg_one, sub_neg_eq_add, abs_mul,
        abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp1]
    · right; rw [hD, hW, hV, neg_mul_neg, mul_one, mul_one, abs_mul,
        abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp2]
    · left
      have hneg : (-1 : ℝ) - (s + 1)⁻¹ * (1 * 1) = -(1 + (s + 1)⁻¹) := by ring
      rw [hD, hW, hV, hneg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp1]
    · right
      have hneg : (-1 : ℝ) - (s + 1)⁻¹ * (1 * -1) = -(1 - (s + 1)⁻¹) := by ring
      rw [hD, hW, hV, hneg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp2]
    · right
      have hneg : (-1 : ℝ) - (s + 1)⁻¹ * (-1 * 1) = -(1 - (s + 1)⁻¹) := by ring
      rw [hD, hW, hV, hneg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp2]
    · left
      have hneg : (-1 : ℝ) - (s + 1)⁻¹ * (-1 * -1) = -(1 + (s + 1)⁻¹) := by ring
      rw [hD, hW, hV, hneg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp1]
  · intro i j
    rw [case1_Y₂_formula hn hU]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique,
      Fin.default_eq_zero, Fin.isValue, smul_eq_mul, blockD_apply, blockW_apply, blockV_apply]
    have hp1 : 0 ≤ 1 + (s - 1)⁻¹ := by
      have : 0 < s - 1 := by linarith
      positivity
    have hp2 : 0 ≤ 1 - (s - 1)⁻¹ := by
      have : (s - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    rcases hpm (splitBlockEquiv ht (.inr i)) (splitBlockEquiv ht (.inr j)) with hD | hD <;>
    rcases hpm (splitBlockEquiv ht (.inr i)) (splitBlockEquiv ht (.inl 0)) with hW | hW <;>
    rcases hpm (splitBlockEquiv ht (.inl 0)) (splitBlockEquiv ht (.inr j)) with hV | hV
    · left; rw [hD, hW, hV, mul_one, mul_one, abs_mul, abs_of_pos (inv_pos.mpr hs_pos),
        abs_of_nonneg hp1]
    · right
      have heq : (1 : ℝ) + (s - 1)⁻¹ * (1 * -1) = 1 - (s - 1)⁻¹ := by ring
      rw [hD, hW, hV, heq, abs_mul, abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp2]
    · right
      have heq : (1 : ℝ) + (s - 1)⁻¹ * (-1 * 1) = 1 - (s - 1)⁻¹ := by ring
      rw [hD, hW, hV, heq, abs_mul, abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp2]
    · left; rw [hD, hW, hV, neg_mul_neg, mul_one, mul_one, abs_mul,
        abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp1]
    · right
      have hneg : (-1 : ℝ) + (s - 1)⁻¹ * (1 * 1) = -(1 - (s - 1)⁻¹) := by ring
      rw [hD, hW, hV, hneg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp2]
    · left
      have hneg : (-1 : ℝ) + (s - 1)⁻¹ * (1 * -1) = -(1 + (s - 1)⁻¹) := by ring
      rw [hD, hW, hV, hneg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp1]
    · left
      have hneg : (-1 : ℝ) + (s - 1)⁻¹ * (-1 * 1) = -(1 + (s - 1)⁻¹) := by ring
      rw [hD, hW, hV, hneg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp1]
    · right
      have hneg : (-1 : ℝ) + (s - 1)⁻¹ * (-1 * -1) = -(1 - (s - 1)⁻¹) := by ring
      rw [hD, hW, hV, hneg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hs_pos), abs_of_nonneg hp2]

/-- The paper's exact upper-deviation expression for `t = 1` (Section 3.2.1, L535) satisfies
`(√(4n - 1) / √(4n)) * ((√(4n) + 2) / (√(4n) + 1)) - 1 < 1 / (2 * √n)` for all `n ≥ 1`. -/
theorem case1_upper_bound_lt {n : ℕ} (hn : 0 < n) :
    (Real.sqrt (4 * n - 1 : ℕ) / Real.sqrt (4 * n : ℕ)) *
      ((Real.sqrt (4 * n : ℕ) + 2) / (Real.sqrt (4 * n : ℕ) + 1)) - 1 <
      1 / (2 * Real.sqrt n) := by
  set s : ℝ := Real.sqrt (4 * n : ℕ)
  have hs_eq : s = 2 * Real.sqrt n := sqrt_four_mul n
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  have hk_lt : Real.sqrt (4 * n - 1 : ℕ) < s := by
    apply Real.sqrt_lt_sqrt (Nat.cast_nonneg _)
    exact_mod_cast (by omega : 4 * n - 1 < 4 * n)
  have hrat : Real.sqrt (4 * n - 1 : ℕ) / s < 1 := (div_lt_one hs_pos).mpr hk_lt
  have hfac : (s + 2) / (s + 1) < 1 + 1 / s := by
    rw [div_lt_iff₀ (by linarith)]
    have : (1 + 1 / s) * (s + 1) = s + 2 + 1 / s := by field_simp [hs_pos.ne']; ring
    rw [this]
    linarith [one_div_pos.mpr hs_pos]
  have hpos_fac : 0 < (s + 2) / (s + 1) := by positivity
  rw [← hs_eq]
  nlinarith

/-- **Section 3.2.1 (`t = 1`) main result**: for any `4n × 4n` (`n ≥ 1`) Hadamard matrix `H` with
`blockU = 1`, the reduced matrix `Y = hadamardReductionY₁` of order `4n - 1` is orthogonal,
satisfies `IsEpsHadamard Y (hadamardDeviation Y)`, `hadamardDeviation Y < 1 / (2 * √n)`, and
`hadamardDeviation Y < 1`. -/
theorem case1_Y₁_epsHadamard {n : ℕ} (hn : 0 < n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ}
    (hH : H.IsHadamard) (hU : blockU (by omega : 1 ≤ 4 * n) H = 1) :
    let ht : 1 ≤ 4 * n := by omega
    let Y := hadamardReductionY₁ ht H
    Y ∈ Matrix.orthogonalGroup (Fin (4 * n - 1)) ℝ ∧
      IsEpsHadamard Y (hadamardDeviation Y) ∧
      hadamardDeviation Y < 1 / (2 * Real.sqrt n) ∧
      hadamardDeviation Y < 1 := by
  intro ht Y
  set s : ℝ := Real.sqrt (4 * n : ℕ)
  obtain ⟨(hs_eq : s = 2 * Real.sqrt n), (hs_ge2 : (2 : ℝ) ≤ s), (hs_pos : 0 < s), _⟩ :=
    sqrt_four_mul_facts hn
  have hunit : IsUnit (1 + s⁻¹ • blockU ht H) := by
    rw [hU, Matrix.isUnit_iff_isUnit_det]
    have hd : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + s⁻¹ • 1).det = 1 + s⁻¹ := by simp
    rw [hd]
    exact isUnit_iff_ne_zero.mpr (by positivity)
  have horth : Y ∈ Matrix.orthogonalGroup (Fin (4 * n - 1)) ℝ := by
    rw [show Y = hadamardReductionY₁ ht H from rfl, hadamardReductionY₁_eq]
    exact orthogonal_schur_add_of_isUnit (scaled_fromBlocks_mem_orthogonalGroup hn ht hH) hunit
  have hk_pos : 0 < 4 * n - 1 := by omega
  have hdev_lt : hadamardDeviation Y < 1 / (2 * Real.sqrt n) := by
    rw [hadamardDeviation_lt_iff hk_pos]
    intro i j
    have hsk_pos : 0 < Real.sqrt (4 * n - 1 : ℕ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk_pos)
    have hsk_lt_s : Real.sqrt (4 * n - 1 : ℕ) < s := by
      apply Real.sqrt_lt_sqrt (Nat.cast_nonneg _)
      exact_mod_cast (by omega : 4 * n - 1 < 4 * n)
    have hsk_sq : (Real.sqrt (4 * n - 1 : ℕ)) ^ 2 = s ^ 2 - 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        Nat.cast_sub ht, Nat.cast_one]
    have hent := (case1_entry_sets hn hH hU).1 i j
    rcases hent with hhi | hlo
    · rw [hhi]
      have hval : Real.sqrt (4 * n - 1 : ℕ) * (s⁻¹ * (1 + (s + 1)⁻¹)) =
          (Real.sqrt (4 * n - 1 : ℕ) / s) * ((s + 2) / (s + 1)) := by
        field_simp [hs_pos.ne', (show s + 1 ≠ 0 by linarith)]
        ring
      rw [hval]
      have hge1 : 1 ≤ (Real.sqrt (4 * n - 1 : ℕ) / s) * ((s + 2) / (s + 1)) := by
        have hnum_gt : s * (s + 1) < Real.sqrt (4 * n - 1 : ℕ) * (s + 2) := by
          have hsq : (s * (s + 1)) ^ 2 < (Real.sqrt (4 * n - 1 : ℕ) * (s + 2)) ^ 2 := by
            simp only [mul_pow, hsk_sq]
            nlinarith
          nlinarith [mul_pos hsk_pos (show 0 < s + 2 by linarith)]
        have hden_pos : 0 < s * (s + 1) := by positivity
        have hlt : (1 : ℝ) < (Real.sqrt (4 * n - 1 : ℕ) / s) * ((s + 2) / (s + 1)) := by
          calc (1 : ℝ) = s * (s + 1) / (s * (s + 1)) := (div_self hden_pos.ne').symm
            _ < Real.sqrt (4 * n - 1 : ℕ) * (s + 2) / (s * (s + 1)) :=
                div_lt_div_of_pos_right hnum_gt hden_pos
            _ = (Real.sqrt (4 * n - 1 : ℕ) / s) * ((s + 2) / (s + 1)) := by
                rw [mul_div_mul_comm]
        exact hlt.le
      rw [abs_of_nonneg (by linarith)]
      exact case1_upper_bound_lt hn
    · rw [hlo]
      have hval : Real.sqrt (4 * n - 1 : ℕ) * (s⁻¹ * (1 - (s + 1)⁻¹)) =
          Real.sqrt (4 * n - 1 : ℕ) / (s + 1) := by
        field_simp [hs_pos.ne', (show s + 1 ≠ 0 by linarith)]
        ring
      rw [hval]
      have hle1 : Real.sqrt (4 * n - 1 : ℕ) / (s + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      rw [abs_of_nonpos (by linarith), neg_sub]
      rw [← hs_eq]
      have hkey : (s - 1) * (s + 1) < s * Real.sqrt (4 * n - 1 : ℕ) := by
        have hsq : (s - 1) * (s + 1) = (Real.sqrt (4 * n - 1 : ℕ)) ^ 2 := by
          rw [hsk_sq]; ring
        rw [hsq, sq]
        exact mul_lt_mul_of_pos_right hsk_lt_s hsk_pos
      have hdiv : (s - 1) / s < Real.sqrt (4 * n - 1 : ℕ) / (s + 1) := by
        rw [div_lt_div_iff₀ hs_pos (by linarith)]
        linarith
      have h1s : 1 - 1 / s = (s - 1) / s := by field_simp [hs_pos.ne']
      linarith
  have hlt1 : hadamardDeviation Y < 1 := by
    have hbound : 1 / (2 * Real.sqrt n) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  exact ⟨horth, isEpsHadamard_hadamardDeviation horth, hdev_lt, hlt1⟩

end Case1

/-! ### Section 3.2.2: Explicit Case `t = 2` -/

section Case2

/-- Quadratic identity `U ^ 2 = 2 • U - 2 • 1` for `u2Pos₁` and `u2Pos₂` (Section 3.2.2, L551). -/
theorem u2Pos_sq :
    u2Pos₁ ^ 2 = (-2 : ℝ) • 1 + (2 : ℝ) • u2Pos₁ ∧
      u2Pos₂ ^ 2 = (-2 : ℝ) • 1 + (2 : ℝ) • u2Pos₂ := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u2Pos₁, u2Pos₂, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-- Quadratic identity `U ^ 2 = -2 • U - 2 • 1` for `u2Neg₁` and `u2Neg₂`
(Section 3.2.2, L581). -/
theorem u2Neg_sq :
    u2Neg₁ ^ 2 = (-2 : ℝ) • 1 + (-2 : ℝ) • u2Neg₁ ∧
      u2Neg₂ ^ 2 = (-2 : ℝ) • 1 + (-2 : ℝ) • u2Neg₂ := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u2Neg₁, u2Neg₂, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-- Explicit formulas for `Y₁` and `Y₂` when `t = 2` and `U ^ 2 = 2 • U - 2 • 1`
(Section 3.2.2, L563–566). -/
theorem case2_pos_formulas {n : ℕ} (hn : 0 < n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ}
    (hU2 : blockU (by omega : 2 ≤ 4 * n) H ^ 2 =
      (-2 : ℝ) • 1 + (2 : ℝ) • blockU (by omega : 2 ≤ 4 * n) H) :
    let ht : 2 ≤ 4 * n := by omega
    let s : ℝ := Real.sqrt (4 * n : ℕ)
    let U := blockU ht H
    let V := blockV ht H
    let W := blockW ht H
    let D := blockD ht H
    IsUnit (1 + s⁻¹ • U) ∧ IsUnit (1 - s⁻¹ • U) ∧
      hadamardReductionY₁ ht H =
        s⁻¹ • (D - ((s + 2) / (4 * n + 2 * s + 2)) • (W * V) +
          (1 / (4 * n + 2 * s + 2)) • (W * U * V)) ∧
      hadamardReductionY₂ ht H =
        s⁻¹ • (D + ((s - 2) / (4 * n - 2 * s + 2)) • (W * V) +
          (1 / (4 * n - 2 * s + 2)) • (W * U * V)) := by
  intro ht s U V W D
  have hs_eq : s = 2 * Real.sqrt n := sqrt_four_mul n
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  have hs_sq : s ^ 2 = 4 * (n : ℝ) := sq_sqrt_four_mul n
  have hd1_pos : 0 < s ^ 2 + 2 * s + 2 := by nlinarith
  have hd2_pos : 0 < s ^ 2 - 2 * s + 2 := by nlinarith [sq_nonneg (s - 1)]
  have hd1 : s ^ 2 + 2 * s - (-2) ≠ 0 := by linarith
  have hd2 : (-s) ^ 2 + 2 * (-s) - (-2) ≠ 0 := by nlinarith
  have hu1 : IsUnit (1 + s⁻¹ • U) := isUnit_one_add_inv_smul_of_sq hU2 hs_pos.ne' hd1
  have hu2 : IsUnit (1 - s⁻¹ • U) := by
    have h := isUnit_one_add_inv_smul_of_sq hU2 (neg_ne_zero.mpr hs_pos.ne') hd2
    simpa [inv_neg, neg_smul, sub_eq_add_neg] using h
  have hinv1 := inv_one_add_inv_smul_of_sq hU2 hs_pos.ne' hd1
  have hinv2 : (1 - s⁻¹ • U)⁻¹ =
      ((-s) / ((-s) ^ 2 + 2 * (-s) - (-2))) • (((-s) + 2) • 1 - U) := by
    have h := inv_one_add_inv_smul_of_sq hU2 (neg_ne_zero.mpr hs_pos.ne') hd2
    simpa [inv_neg, neg_smul, sub_eq_add_neg] using h
  refine ⟨hu1, hu2, ?_, ?_⟩
  · rw [hadamardReductionY₁_eq, show Real.sqrt (4 * n : ℕ) = s from rfl, hinv1]
    have hden : s ^ 2 + 2 * s - (-2) = 4 * (n : ℝ) + 2 * s + 2 := by linarith
    have hden_ne : (4 * (n : ℝ) + 2 * s + 2) ≠ 0 := by linarith
    rw [hden]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_eq_mul]
    field_simp [hs_pos.ne', hden_ne]
    ring
  · rw [hadamardReductionY₂_eq, show Real.sqrt (4 * n : ℕ) = s from rfl, hinv2]
    have hden : (-s) ^ 2 + 2 * (-s) - (-2) = 4 * (n : ℝ) - 2 * s + 2 := by linarith
    have hden_ne : (4 * (n : ℝ) - 2 * s + 2) ≠ 0 := by linarith
    rw [hden]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_eq_mul]
    field_simp [hs_pos.ne', hden_ne]
    ring

/-- Explicit formulas for `Y₁` and `Y₂` when `t = 2` and `U ^ 2 = -2 • U - 2 • 1`
(Section 3.2.2, L592–595). -/
theorem case2_neg_formulas {n : ℕ} (hn : 0 < n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ}
    (hU2 : blockU (by omega : 2 ≤ 4 * n) H ^ 2 =
      (-2 : ℝ) • 1 + (-2 : ℝ) • blockU (by omega : 2 ≤ 4 * n) H) :
    let ht : 2 ≤ 4 * n := by omega
    let s : ℝ := Real.sqrt (4 * n : ℕ)
    let U := blockU ht H
    let V := blockV ht H
    let W := blockW ht H
    let D := blockD ht H
    IsUnit (1 + s⁻¹ • U) ∧ IsUnit (1 - s⁻¹ • U) ∧
      hadamardReductionY₁ ht H =
        s⁻¹ • (D - ((s - 2) / (4 * n - 2 * s + 2)) • (W * V) +
          (1 / (4 * n - 2 * s + 2)) • (W * U * V)) ∧
      hadamardReductionY₂ ht H =
        s⁻¹ • (D + ((s + 2) / (4 * n + 2 * s + 2)) • (W * V) +
          (1 / (4 * n + 2 * s + 2)) • (W * U * V)) := by
  intro ht s U V W D
  have hs_eq : s = 2 * Real.sqrt n := sqrt_four_mul n
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  have hs_sq : s ^ 2 = 4 * (n : ℝ) := sq_sqrt_four_mul n
  have hd1_pos : 0 < s ^ 2 - 2 * s + 2 := by nlinarith [sq_nonneg (s - 1)]
  have hd2_pos : 0 < s ^ 2 + 2 * s + 2 := by nlinarith
  have hd1 : s ^ 2 + (-2) * s - (-2) ≠ 0 := by linarith
  have hd2 : (-s) ^ 2 + (-2) * (-s) - (-2) ≠ 0 := by nlinarith
  have hu1 : IsUnit (1 + s⁻¹ • U) := isUnit_one_add_inv_smul_of_sq hU2 hs_pos.ne' hd1
  have hu2 : IsUnit (1 - s⁻¹ • U) := by
    have h := isUnit_one_add_inv_smul_of_sq hU2 (neg_ne_zero.mpr hs_pos.ne') hd2
    simpa [inv_neg, neg_smul, sub_eq_add_neg] using h
  have hinv1 := inv_one_add_inv_smul_of_sq hU2 hs_pos.ne' hd1
  have hinv2 : (1 - s⁻¹ • U)⁻¹ =
      ((-s) / ((-s) ^ 2 + (-2) * (-s) - (-2))) • (((-s) + (-2)) • 1 - U) := by
    have h := inv_one_add_inv_smul_of_sq hU2 (neg_ne_zero.mpr hs_pos.ne') hd2
    simpa [inv_neg, neg_smul, sub_eq_add_neg] using h
  refine ⟨hu1, hu2, ?_, ?_⟩
  · rw [hadamardReductionY₁_eq, show Real.sqrt (4 * n : ℕ) = s from rfl, hinv1]
    have hden : s ^ 2 + (-2) * s - (-2) = 4 * (n : ℝ) - 2 * s + 2 := by linarith
    have hden_ne : (4 * (n : ℝ) - 2 * s + 2) ≠ 0 := by linarith
    rw [hden]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_eq_mul]
    field_simp [hs_pos.ne', hden_ne]
    ring
  · rw [hadamardReductionY₂_eq, show Real.sqrt (4 * n : ℕ) = s from rfl, hinv2]
    have hden : (-s) ^ 2 + (-2) * (-s) - (-2) = 4 * (n : ℝ) + 2 * s + 2 := by linarith
    have hden_ne : (4 * (n : ℝ) + 2 * s + 2) ≠ 0 := by linarith
    rw [hden]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_eq_mul]
    field_simp [hs_pos.ne', hden_ne]
    ring

private theorem case2_pm_perturbation_bounds {s : ℝ} (hs : 2 ≤ s)
    {w0 w1 v0 v1 : ℝ} (hw0 : w0 = 1 ∨ w0 = -1) (hw1 : w1 = 1 ∨ w1 = -1)
    (hv0 : v0 = 1 ∨ v0 = -1) (hv1 : v1 = 1 ∨ v1 = -1) :
    let a : ℝ := w0 * v0 + w1 * v1
    let b : ℝ := w0 * (v0 - v1) + w1 * (v0 + v1)
    |-(s + 2) * a + b| ≤ 2 * s + 2 ∧ |(s - 2) * a + b| ≤ 2 * s - 2 := by
  intro a b
  rcases hw0 with rfl | rfl <;> rcases hw1 with rfl | rfl <;>
  rcases hv0 with rfl | rfl <;> rcases hv1 with rfl | rfl <;>
  · simp only [a, b]
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The paper's upper-deviation expression for `t = 2` (Section 3.2.2, L601) satisfies
`(√(4n - 2) / √(4n)) * ((4n + 2) / (4n - 2 * √(4n) + 2)) - 1 < 2 / √n` for all `n ≥ 1`. -/
theorem case2_upper_bound_lt {n : ℕ} (hn : 0 < n) :
    (Real.sqrt (4 * n - 2 : ℕ) / Real.sqrt (4 * n : ℕ)) *
      (((4 * n : ℝ) + 2) / ((4 * n : ℝ) - 2 * Real.sqrt (4 * n : ℕ) + 2)) - 1 <
      2 / Real.sqrt n := by
  set s : ℝ := Real.sqrt (4 * n : ℕ)
  have hs_eq : s = 2 * Real.sqrt n := sqrt_four_mul n
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  have hs_sq : s ^ 2 = 4 * (n : ℝ) := sq_sqrt_four_mul n
  have hden_pos : 0 < s ^ 2 - 2 * s + 2 := by nlinarith [sq_nonneg (s - 1)]
  have hrat : Real.sqrt (4 * n - 2 : ℕ) / s < 1 := by
    rw [div_lt_one hs_pos]
    apply Real.sqrt_lt_sqrt (Nat.cast_nonneg _)
    exact_mod_cast (by omega : 4 * n - 2 < 4 * n)
  have hfrac_le : (s ^ 2 + 2) / (s ^ 2 - 2 * s + 2) - 1 ≤ 4 / s := by
    rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]
    have hmul : (4 / s + 1) * (s ^ 2 - 2 * s + 2) = s ^ 2 + 2 + 2 * (s - 2) ^ 2 / s := by
      field_simp [hs_pos.ne']
      ring
    rw [hmul]
    have hnn : 0 ≤ 2 * (s - 2) ^ 2 / s := by positivity
    linarith
  have hfrac_pos : 0 < (s ^ 2 + 2) / (s ^ 2 - 2 * s + 2) := by positivity
  rw [← hs_sq, show 2 / Real.sqrt n = 4 / s by rw [hs_eq]; field_simp [hs_pos.ne']; ring]
  nlinarith

/-- **Section 3.2.2 (`t = 2`, `Y₁` branch)**: for any `4n × 4n` (`n ≥ 1`) Hadamard matrix `H` with
`blockU = u2Pos₁`, `Y₁ = hadamardReductionY₁` is orthogonal of order `4n - 2` and satisfies
`IsEpsHadamard Y₁ (hadamardDeviation Y₁)`, `hadamardDeviation Y₁ < 2 / √n`, and
`hadamardDeviation Y₁ < 1` for all `n ≥ 1`. -/
theorem case2_pos_Y₁_epsHadamard {n : ℕ} (hn : 0 < n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ}
    (hH : H.IsHadamard) (hU : blockU (by omega : 2 ≤ 4 * n) H = u2Pos₁) :
    let ht : 2 ≤ 4 * n := by omega
    let Y := hadamardReductionY₁ ht H
    Y ∈ Matrix.orthogonalGroup (Fin (4 * n - 2)) ℝ ∧
      IsEpsHadamard Y (hadamardDeviation Y) ∧
      hadamardDeviation Y < 2 / Real.sqrt n ∧
      hadamardDeviation Y < 1 := by
  intro ht Y
  set s : ℝ := Real.sqrt (4 * n : ℕ)
  obtain ⟨(hs_eq : s = 2 * Real.sqrt n), (hs_ge2 : (2 : ℝ) ≤ s), (hs_pos : 0 < s), _⟩ :=
    sqrt_four_mul_facts hn
  have hs_sq : s ^ 2 = 4 * (n : ℝ) := sq_sqrt_four_mul n
  have hU2 : blockU ht H ^ 2 = (-2 : ℝ) • 1 + (2 : ℝ) • blockU ht H := by
    rw [hU]; exact u2Pos_sq.1
  have hform := case2_pos_formulas hn hU2
  have horth : Y ∈ Matrix.orthogonalGroup (Fin (4 * n - 2)) ℝ := by
    rw [show Y = hadamardReductionY₁ ht H from rfl, hadamardReductionY₁_eq]
    exact orthogonal_schur_add_of_isUnit (scaled_fromBlocks_mem_orthogonalGroup hn ht hH) hform.1
  have hpm : ∀ a b, (H a b : ℝ) = 1 ∨ (H a b : ℝ) = -1 := fun a b ↦ by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem a b) with h | h <;> simp [h]
  have hWpm : ∀ i j, blockW ht H i j = 1 ∨ blockW ht H i j = -1 := fun i j ↦ by
    rw [blockW_apply]; exact hpm _ _
  have hVpm : ∀ i j, blockV ht H i j = 1 ∨ blockV ht H i j = -1 := fun i j ↦ by
    rw [blockV_apply]; exact hpm _ _
  have hk_pos : 0 < 4 * n - 2 := by omega
  have hsk_pos : 0 < Real.sqrt (4 * n - 2 : ℕ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk_pos)
  have hsk_lt_s : Real.sqrt (4 * n - 2 : ℕ) < s := by
    apply Real.sqrt_lt_sqrt (Nat.cast_nonneg _)
    exact_mod_cast (by omega : 4 * n - 2 < 4 * n)
  have hsk_sq : (Real.sqrt (4 * n - 2 : ℕ)) ^ 2 = s ^ 2 - 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      Nat.cast_sub ht, Nat.cast_ofNat]
  have hden_pos : 0 < s ^ 2 + 2 * s + 2 := by nlinarith
  have hentry_bound : ∀ i j : Fin (4 * n - 2),
      |Real.sqrt (4 * n - 2 : ℕ) * |Y i j| - 1| < 2 / Real.sqrt n ∧
      |Real.sqrt (4 * n - 2 : ℕ) * |Y i j| - 1| < 1 := by
    intro i j
    have hYij : Y i j = s⁻¹ * (blockD ht H i j +
        ((-(s + 2) * (blockW ht H * blockV ht H) i j +
          (blockW ht H * u2Pos₁ * blockV ht H) i j) / (s ^ 2 + 2 * s + 2))) := by
      have h1' := congr_fun (congr_fun hform.2.2.1 i) j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, hU,
        ← hs_sq] at h1'
      rw [show Y i j = hadamardReductionY₁ ht H i j from rfl, h1']
      field_simp [hs_pos.ne', hden_pos.ne']
      ring
    set w0 := blockW ht H i 0
    set w1 := blockW ht H i 1
    set v0 := blockV ht H 0 j
    set v1 := blockV ht H 1 j
    have hWV : (blockW ht H * blockV ht H) i j = w0 * v0 + w1 * v1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, w0, w1, v0, v1]
    have hWUV : (blockW ht H * u2Pos₁ * blockV ht H) i j =
        w0 * (v0 - v1) + w1 * (v0 + v1) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, u2Pos₁, w0, w1, v0, v1]; ring
    have hnum_le : |-(s + 2) * (blockW ht H * blockV ht H) i j +
        (blockW ht H * u2Pos₁ * blockV ht H) i j| ≤ 2 * s + 2 := by
      rw [hWV, hWUV]
      exact (case2_pm_perturbation_bounds hs_ge2
        (hWpm i 0) (hWpm i 1) (hVpm 0 j) (hVpm 1 j)).1
    set δ : ℝ := (-(s + 2) * (blockW ht H * blockV ht H) i j +
        (blockW ht H * u2Pos₁ * blockV ht H) i j) / (s ^ 2 + 2 * s + 2)
    have hδ_le : |δ| ≤ (2 * s + 2) / (s ^ 2 + 2 * s + 2) := by
      rw [abs_div, abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_right hnum_le hden_pos.le
    have hD_abs : |blockD ht H i j| = 1 := by
      rcases hpm (splitBlockEquiv ht (.inr i)) (splitBlockEquiv ht (.inr j)) with h | h <;>
        simp [blockD_apply, h]
    have hY_hi : |Y i j| ≤ s⁻¹ * (1 + (2 * s + 2) / (s ^ 2 + 2 * s + 2)) := by
      rw [hYij, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (by rw [hD_abs]; linarith)) (inv_nonneg.mpr hs_pos.le)
    have hY_lo : s⁻¹ * (1 - (2 * s + 2) / (s ^ 2 + 2 * s + 2)) ≤ |Y i j| := by
      rw [hYij, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs_pos.le)
      have htri := abs_sub_abs_le_abs_sub (blockD ht H i j) (-δ)
      rw [sub_neg_eq_add, abs_neg, hD_abs] at htri
      linarith
    have hfrac_lt1 : (2 * s + 2) / (s ^ 2 + 2 * s + 2) < 1 := by
      rw [div_lt_one hden_pos]; nlinarith
    have hfrac_lt_4s : (2 * s + 2) / (s ^ 2 + 2 * s + 2) < 4 / s := by
      rw [div_lt_div_iff₀ hden_pos hs_pos]; nlinarith
    have hup_lt : Real.sqrt (4 * n - 2 : ℕ) * |Y i j| - 1 <
        (2 * s + 2) / (s ^ 2 + 2 * s + 2) := by
      have hrat : Real.sqrt (4 * n - 2 : ℕ) * s⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one hs_pos]; exact hsk_lt_s
      have h1' : Real.sqrt (4 * n - 2 : ℕ) * |Y i j| ≤
          (Real.sqrt (4 * n - 2 : ℕ) * s⁻¹) * (1 + (2 * s + 2) / (s ^ 2 + 2 * s + 2)) := by
        calc Real.sqrt (4 * n - 2 : ℕ) * |Y i j|
            ≤ Real.sqrt (4 * n - 2 : ℕ) * (s⁻¹ * (1 + (2 * s + 2) / (s ^ 2 + 2 * s + 2))) :=
              mul_le_mul_of_nonneg_left hY_hi hsk_pos.le
          _ = (Real.sqrt (4 * n - 2 : ℕ) * s⁻¹) * (1 + (2 * s + 2) / (s ^ 2 + 2 * s + 2)) := by
              ring
      have hfac_pos : 0 < 1 + (2 * s + 2) / (s ^ 2 + 2 * s + 2) := by positivity
      have hmul : (Real.sqrt (4 * n - 2 : ℕ) * s⁻¹) *
          (1 + (2 * s + 2) / (s ^ 2 + 2 * s + 2)) <
          1 * (1 + (2 * s + 2) / (s ^ 2 + 2 * s + 2)) :=
        mul_lt_mul_of_pos_right hrat hfac_pos
      linarith
    have hlo_pos : 0 < Real.sqrt (4 * n - 2 : ℕ) * |Y i j| := by
      have hpos1 : 0 < s⁻¹ * (1 - (2 * s + 2) / (s ^ 2 + 2 * s + 2)) :=
        mul_pos (inv_pos.mpr hs_pos) (by linarith)
      exact mul_pos hsk_pos (lt_of_lt_of_le hpos1 hY_lo)
    have hlo_lt_4s : 1 - Real.sqrt (4 * n - 2 : ℕ) * |Y i j| < 4 / s := by
      have hlo_val : 1 - (2 * s + 2) / (s ^ 2 + 2 * s + 2) = s ^ 2 / (s ^ 2 + 2 * s + 2) := by
        field_simp [hden_pos.ne']; ring
      have hsk_ge : s ^ 2 - 2 ≤ s * Real.sqrt (4 * n - 2 : ℕ) := by
        have : s ^ 2 - 2 = (Real.sqrt (4 * n - 2 : ℕ)) ^ 2 := hsk_sq.symm
        rw [this, sq]
        exact mul_le_mul_of_nonneg_right hsk_lt_s.le hsk_pos.le
      have hprod_ge : (s ^ 2 - 2) / (s ^ 2 + 2 * s + 2) ≤
          Real.sqrt (4 * n - 2 : ℕ) * |Y i j| := by
        calc (s ^ 2 - 2) / (s ^ 2 + 2 * s + 2)
            ≤ (s * Real.sqrt (4 * n - 2 : ℕ)) / (s ^ 2 + 2 * s + 2) :=
              div_le_div_of_nonneg_right hsk_ge hden_pos.le
          _ = Real.sqrt (4 * n - 2 : ℕ) * (s⁻¹ * (s ^ 2 / (s ^ 2 + 2 * s + 2))) := by
              field_simp [hs_pos.ne', hden_pos.ne']
          _ = Real.sqrt (4 * n - 2 : ℕ) *
                (s⁻¹ * (1 - (2 * s + 2) / (s ^ 2 + 2 * s + 2))) := by rw [hlo_val]
          _ ≤ Real.sqrt (4 * n - 2 : ℕ) * |Y i j| :=
              mul_le_mul_of_nonneg_left hY_lo hsk_pos.le
      have hgap : 1 - (s ^ 2 - 2) / (s ^ 2 + 2 * s + 2) < 4 / s := by
        have heq : 1 - (s ^ 2 - 2) / (s ^ 2 + 2 * s + 2) =
            (2 * s + 4) / (s ^ 2 + 2 * s + 2) := by
          field_simp [hden_pos.ne']; ring
        rw [heq, div_lt_div_iff₀ hden_pos hs_pos]
        nlinarith
      linarith
    have h4s_eq : 4 / s = 2 / Real.sqrt n := by
      rw [hs_eq]; field_simp [hs_pos.ne']; ring
    constructor
    · rw [abs_lt, ← h4s_eq]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  refine ⟨horth, isEpsHadamard_hadamardDeviation horth, ?_, ?_⟩
  · rw [hadamardDeviation_lt_iff hk_pos]; exact fun i j ↦ (hentry_bound i j).1
  · rw [hadamardDeviation_lt_iff hk_pos]; exact fun i j ↦ (hentry_bound i j).2

/-- **Section 3.2.2 (`t = 2`, `Y₂` branch)**: for any `4n × 4n` (`n ≥ 1`) Hadamard matrix `H` with
`blockU = u2Pos₁`, `Y₂ = hadamardReductionY₂` is orthogonal of order `4n - 2` and satisfies
`hadamardDeviation Y₂ < 2 / √n` (and `hadamardDeviation Y₂ < 1` for all `n ≥ 2`). -/
theorem case2_pos_Y₂_epsHadamard {n : ℕ} (hn : 0 < n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ}
    (hH : H.IsHadamard) (hU : blockU (by omega : 2 ≤ 4 * n) H = u2Pos₁) :
    let ht : 2 ≤ 4 * n := by omega
    let Y := hadamardReductionY₂ ht H
    Y ∈ Matrix.orthogonalGroup (Fin (4 * n - 2)) ℝ ∧
      IsEpsHadamard Y (hadamardDeviation Y) ∧
      hadamardDeviation Y < 2 / Real.sqrt n ∧
      (2 ≤ n → hadamardDeviation Y < 1) := by
  intro ht Y
  set s : ℝ := Real.sqrt (4 * n : ℕ)
  obtain ⟨(hs_eq : s = 2 * Real.sqrt n), (hs_ge2 : (2 : ℝ) ≤ s), (hs_pos : 0 < s), _⟩ :=
    sqrt_four_mul_facts hn
  have hs_sq : s ^ 2 = 4 * (n : ℝ) := sq_sqrt_four_mul n
  have hU2 : blockU ht H ^ 2 = (-2 : ℝ) • 1 + (2 : ℝ) • blockU ht H := by
    rw [hU]; exact u2Pos_sq.1
  have hform := case2_pos_formulas hn hU2
  have horth : Y ∈ Matrix.orthogonalGroup (Fin (4 * n - 2)) ℝ := by
    rw [show Y = hadamardReductionY₂ ht H from rfl, hadamardReductionY₂_eq]
    exact orthogonal_schur_sub_of_isUnit (scaled_fromBlocks_mem_orthogonalGroup hn ht hH) hform.2.1
  have hpm : ∀ a b, (H a b : ℝ) = 1 ∨ (H a b : ℝ) = -1 := fun a b ↦ by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem a b) with h | h <;> simp [h]
  have hWpm : ∀ i j, blockW ht H i j = 1 ∨ blockW ht H i j = -1 := fun i j ↦ by
    rw [blockW_apply]; exact hpm _ _
  have hVpm : ∀ i j, blockV ht H i j = 1 ∨ blockV ht H i j = -1 := fun i j ↦ by
    rw [blockV_apply]; exact hpm _ _
  have hk_pos : 0 < 4 * n - 2 := by omega
  have hsk_pos : 0 < Real.sqrt (4 * n - 2 : ℕ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk_pos)
  have hsk_lt_s : Real.sqrt (4 * n - 2 : ℕ) < s := by
    apply Real.sqrt_lt_sqrt (Nat.cast_nonneg _)
    exact_mod_cast (by omega : 4 * n - 2 < 4 * n)
  have hsk_sq : (Real.sqrt (4 * n - 2 : ℕ)) ^ 2 = s ^ 2 - 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      Nat.cast_sub ht, Nat.cast_ofNat]
  have hden_pos : 0 < s ^ 2 - 2 * s + 2 := by nlinarith [sq_nonneg (s - 1)]
  have hentry_bound : ∀ i j : Fin (4 * n - 2),
      |Real.sqrt (4 * n - 2 : ℕ) * |Y i j| - 1| < 2 / Real.sqrt n ∧
      (2 ≤ n → |Real.sqrt (4 * n - 2 : ℕ) * |Y i j| - 1| < 1) := by
    intro i j
    have hYij : Y i j = s⁻¹ * (blockD ht H i j +
        (((s - 2) * (blockW ht H * blockV ht H) i j +
          (blockW ht H * u2Pos₁ * blockV ht H) i j) / (s ^ 2 - 2 * s + 2))) := by
      have h2' := congr_fun (congr_fun hform.2.2.2 i) j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hU, ← hs_sq] at h2'
      rw [show Real.sqrt (4 * n : ℕ) = s from rfl] at h2'
      rw [show Y i j = hadamardReductionY₂ ht H i j from rfl, h2']
      field_simp [hs_pos.ne', hden_pos.ne']
      ring
    set w0 := blockW ht H i 0
    set w1 := blockW ht H i 1
    set v0 := blockV ht H 0 j
    set v1 := blockV ht H 1 j
    have hWV : (blockW ht H * blockV ht H) i j = w0 * v0 + w1 * v1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, w0, w1, v0, v1]
    have hWUV : (blockW ht H * u2Pos₁ * blockV ht H) i j =
        w0 * (v0 - v1) + w1 * (v0 + v1) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, u2Pos₁, w0, w1, v0, v1]; ring
    have hnum_le : |(s - 2) * (blockW ht H * blockV ht H) i j +
        (blockW ht H * u2Pos₁ * blockV ht H) i j| ≤ 2 * s - 2 := by
      rw [hWV, hWUV]
      exact (case2_pm_perturbation_bounds hs_ge2
        (hWpm i 0) (hWpm i 1) (hVpm 0 j) (hVpm 1 j)).2
    set δ : ℝ := ((s - 2) * (blockW ht H * blockV ht H) i j +
        (blockW ht H * u2Pos₁ * blockV ht H) i j) / (s ^ 2 - 2 * s + 2)
    have hδ_le : |δ| ≤ (2 * s - 2) / (s ^ 2 - 2 * s + 2) := by
      rw [abs_div, abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_right hnum_le hden_pos.le
    have hD_abs : |blockD ht H i j| = 1 := by
      rcases hpm (splitBlockEquiv ht (.inr i)) (splitBlockEquiv ht (.inr j)) with h | h <;>
        simp [blockD_apply, h]
    have hY_hi : |Y i j| ≤ s⁻¹ * (1 + (2 * s - 2) / (s ^ 2 - 2 * s + 2)) := by
      rw [hYij, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (by rw [hD_abs]; linarith)) (inv_nonneg.mpr hs_pos.le)
    have hY_lo : s⁻¹ * (1 - (2 * s - 2) / (s ^ 2 - 2 * s + 2)) ≤ |Y i j| := by
      rw [hYij, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs_pos.le)
      have htri := abs_sub_abs_le_abs_sub (blockD ht H i j) (-δ)
      rw [sub_neg_eq_add, abs_neg, hD_abs] at htri
      linarith
    have hup_lt : Real.sqrt (4 * n - 2 : ℕ) * |Y i j| - 1 <
        (2 * s - 2) / (s ^ 2 - 2 * s + 2) := by
      have hrat : Real.sqrt (4 * n - 2 : ℕ) * s⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one hs_pos]; exact hsk_lt_s
      have h1' : Real.sqrt (4 * n - 2 : ℕ) * |Y i j| ≤
          (Real.sqrt (4 * n - 2 : ℕ) * s⁻¹) * (1 + (2 * s - 2) / (s ^ 2 - 2 * s + 2)) := by
        calc Real.sqrt (4 * n - 2 : ℕ) * |Y i j|
            ≤ Real.sqrt (4 * n - 2 : ℕ) * (s⁻¹ * (1 + (2 * s - 2) / (s ^ 2 - 2 * s + 2))) :=
              mul_le_mul_of_nonneg_left hY_hi hsk_pos.le
          _ = (Real.sqrt (4 * n - 2 : ℕ) * s⁻¹) * (1 + (2 * s - 2) / (s ^ 2 - 2 * s + 2)) := by
              ring
      have hnn : 0 ≤ (2 * s - 2) / (s ^ 2 - 2 * s + 2) :=
        div_nonneg (by linarith) hden_pos.le
      have hmul : (Real.sqrt (4 * n - 2 : ℕ) * s⁻¹) *
          (1 + (2 * s - 2) / (s ^ 2 - 2 * s + 2)) <
          1 * (1 + (2 * s - 2) / (s ^ 2 - 2 * s + 2)) :=
        mul_lt_mul_of_pos_right hrat (by linarith)
      linarith
    have hfrac_lt_4s : (2 * s - 2) / (s ^ 2 - 2 * s + 2) < 4 / s := by
      rw [div_lt_div_iff₀ hden_pos hs_pos]
      have hdiff : 4 * (s ^ 2 - 2 * s + 2) - (2 * s - 2) * s = 2 * (s - 2) ^ 2 + 2 * s := by ring
      linarith [sq_nonneg (s - 2)]
    have hlo_val : 1 - (2 * s - 2) / (s ^ 2 - 2 * s + 2) =
        (s - 2) ^ 2 / (s ^ 2 - 2 * s + 2) := by
      field_simp [hden_pos.ne']; ring
    have hlo_lt_4s : 1 - Real.sqrt (4 * n - 2 : ℕ) * |Y i j| < 4 / s := by
      have hsk_ge : s ^ 2 - 2 ≤ s * Real.sqrt (4 * n - 2 : ℕ) := by
        have : s ^ 2 - 2 = (Real.sqrt (4 * n - 2 : ℕ)) ^ 2 := hsk_sq.symm
        rw [this, sq]
        exact mul_le_mul_of_nonneg_right hsk_lt_s.le hsk_pos.le
      have hprod_ge : ((s ^ 2 - 2) / s ^ 2) * ((s - 2) ^ 2 / (s ^ 2 - 2 * s + 2)) ≤
          Real.sqrt (4 * n - 2 : ℕ) * |Y i j| := by
        have hstep : (s ^ 2 - 2) / s ^ 2 ≤ Real.sqrt (4 * n - 2 : ℕ) * s⁻¹ := by
          rw [div_le_iff₀ (sq_pos_of_pos hs_pos)]
          have : Real.sqrt (4 * n - 2 : ℕ) * s⁻¹ * s ^ 2 = s * Real.sqrt (4 * n - 2 : ℕ) := by
            field_simp [hs_pos.ne']
          linarith
        calc ((s ^ 2 - 2) / s ^ 2) * ((s - 2) ^ 2 / (s ^ 2 - 2 * s + 2))
            ≤ (Real.sqrt (4 * n - 2 : ℕ) * s⁻¹) * ((s - 2) ^ 2 / (s ^ 2 - 2 * s + 2)) :=
              mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = Real.sqrt (4 * n - 2 : ℕ) *
                (s⁻¹ * (1 - (2 * s - 2) / (s ^ 2 - 2 * s + 2))) := by
              rw [hlo_val]; ring
          _ ≤ Real.sqrt (4 * n - 2 : ℕ) * |Y i j| :=
              mul_le_mul_of_nonneg_left hY_lo hsk_pos.le
      have hgap : 1 - ((s ^ 2 - 2) / s ^ 2) * ((s - 2) ^ 2 / (s ^ 2 - 2 * s + 2)) < 4 / s := by
        have h1' : 1 - ((s ^ 2 - 2) / s ^ 2) * ((s - 2) ^ 2 / (s ^ 2 - 2 * s + 2)) =
            (2 * s ^ 3 - 8 * s + 8) / (s ^ 2 * (s ^ 2 - 2 * s + 2)) := by
          field_simp [hs_pos.ne', hden_pos.ne']
          ring
        rw [h1', div_lt_div_iff₀ (mul_pos (sq_pos_of_pos hs_pos) hden_pos) hs_pos]
        have hdiff :
            4 * (s ^ 2 * (s ^ 2 - 2 * s + 2)) - (2 * s ^ 3 - 8 * s + 8) * s =
              2 * s * ((s - 2) ^ 2 * s + 4 * (s - 1)) := by ring
        have hpos : 0 < 2 * s * ((s - 2) ^ 2 * s + 4 * (s - 1)) := by
          apply mul_pos (by linarith)
          have hnn : 0 ≤ (s - 2) ^ 2 * s := by positivity
          linarith
        linarith
      linarith
    have h4s_eq : 4 / s = 2 / Real.sqrt n := by
      rw [hs_eq]; field_simp [hs_pos.ne']; ring
    refine ⟨by rw [abs_lt, ← h4s_eq]; constructor <;> linarith, fun hn2 ↦ ?_⟩
    have hs_gt2 : 2 < s := by
      have : (8 : ℝ) ≤ s ^ 2 := by
        rw [hs_sq]; exact_mod_cast (by omega : 8 ≤ 4 * n)
      nlinarith
    have hfrac_lt1 : (2 * s - 2) / (s ^ 2 - 2 * s + 2) < 1 := by
      rw [div_lt_one hden_pos]
      have hdiff : s ^ 2 - 2 * s + 2 - (2 * s - 2) = (s - 2) ^ 2 := by ring
      have hpos : 0 < (s - 2) ^ 2 := sq_pos_of_pos (by linarith)
      linarith
    have hlo_pos : 0 < Real.sqrt (4 * n - 2 : ℕ) * |Y i j| := by
      have hpos1 : 0 < s⁻¹ * (1 - (2 * s - 2) / (s ^ 2 - 2 * s + 2)) :=
        mul_pos (inv_pos.mpr hs_pos) (by linarith)
      exact mul_pos hsk_pos (lt_of_lt_of_le hpos1 hY_lo)
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨horth, isEpsHadamard_hadamardDeviation horth, ?_, fun hn2 ↦ ?_⟩
  · rw [hadamardDeviation_lt_iff hk_pos]; exact fun i j ↦ (hentry_bound i j).1
  · rw [hadamardDeviation_lt_iff hk_pos]; exact fun i j ↦ (hentry_bound i j).2 hn2

/-- Counterexample clarifying the prose remark in Section 3.2.2 (L568) claiming `Y₂` is closer to
a Hadamard matrix than `Y₁` for `U ^ 2 = 2U - 2I`: for `n = 1` on the `4 × 4` Sylvester Hadamard
matrix with column `1` negated (so `U = u2Pos₁`), `hadamardDeviation Y₁ < 1 ≤ hadamardDeviation Y₂`
(in fact `Y₂` has a zero entry). -/
theorem case2_Y₁_better_than_Y₂_counterexample :
    ∃ H : Matrix (Fin 4) (Fin 4) ℤ,
      H.IsHadamard ∧
      blockU (by omega : 2 ≤ 4 * 1) H = u2Pos₁ ∧
      hadamardDeviation (hadamardReductionY₁ (by omega : 2 ≤ 4 * 1) H) <
        hadamardDeviation (hadamardReductionY₂ (by omega : 2 ≤ 4 * 1) H) := by
  let H0 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.sylvesterHadamard ℤ 2
  have hH0 : H0.IsHadamard := Matrix.isHadamard_sylvesterHadamard ℤ 2
  let c : Fin 4 → ℤ := fun j ↦ if j = 1 then -1 else 1
  let H : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ 1 * H0 i j * c j
  have hH : H.IsHadamard := isHadamard_signFlip hH0 (fun _ ↦ 1) c (fun _ ↦ Or.inl rfl)
    (fun j ↦ by simp only [c]; split_ifs <;> simp)
  have hspL0 : splitBlockEquiv (by omega : 2 ≤ 4 * 1) (.inl 0) = 0 :=
    Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
  have hspL1 : splitBlockEquiv (by omega : 2 ≤ 4 * 1) (.inl 1) = 1 :=
    Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
  have hspR0 : splitBlockEquiv (by omega : 2 ≤ 4 * 1) (.inr 0) = 2 :=
    Fin.ext (by rw [splitBlockEquiv_inr_val]; rfl)
  have hspR1 : splitBlockEquiv (by omega : 2 ≤ 4 * 1) (.inr 1) = 3 :=
    Fin.ext (by rw [splitBlockEquiv_inr_val]; rfl)
  have hH_vals : H 0 0 = 1 ∧ H 0 1 = -1 ∧ H 1 0 = 1 ∧ H 1 1 = 1 ∧
      H 2 0 = 1 ∧ H 2 1 = -1 ∧ H 0 3 = 1 ∧ H 1 3 = -1 ∧ H 2 3 = -1 := by
    simp only [H, H0, c, Matrix.of_apply, Matrix.sylvesterHadamard_apply,
      Finset.prod_range_succ, Finset.prod_range_zero]
    decide
  have hU : blockU (by omega : 2 ≤ 4 * 1) H = u2Pos₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockU_apply, u2Pos₁, hspL0, hspL1, hH_vals]
  refine ⟨H, hH, hU, ?_⟩
  have hlt1 : hadamardDeviation (hadamardReductionY₁ (by omega : 2 ≤ 4 * 1) H) < 1 :=
    (case2_pos_Y₁_epsHadamard (n := 1) (by omega) hH hU).2.2.2
  have hge1 : 1 ≤ hadamardDeviation (hadamardReductionY₂ (by omega : 2 ≤ 4 * 1) H) := by
    have hform := (case2_pos_formulas (n := 1) (by omega) (by rw [hU]; exact u2Pos_sq.1)).2.2.2
    have h01 : hadamardReductionY₂ (by omega : 2 ≤ 4 * 1) H 0 1 = 0 := by
      have hval := congr_fun (congr_fun hform 0) 1
      have hs2 : Real.sqrt (4 * 1 : ℕ) = 2 := by
        rw [mul_one, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hval, hs2]
      simp [blockD_apply, blockW_apply, blockV_apply, blockU_apply, hspL0, hspL1, hspR0, hspR1,
        Matrix.mul_apply, Fin.sum_univ_two, hH_vals]
      norm_num
    have hle := abs_sqrt_mul_abs_sub_one_le_hadamardDeviation
      (hadamardReductionY₂ (by omega : 2 ≤ 4 * 1) H) 0 1
    rw [h01] at hle
    simpa using hle
  linarith

end Case2

end Papers.arxiv_2507_07028
