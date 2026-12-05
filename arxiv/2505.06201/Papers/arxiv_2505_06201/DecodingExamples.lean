module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vidya Sagar, Shikha Patel, and Shayan Srinivasa
Garani, "Decoding Algorithms for Two-dimensional Constacyclic Codes over $\mathbb{F}_q$",
arXiv:2505.06201 (v1), https://arxiv.org/abs/2505.06201. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_06201/README.md.
-/

public import Papers.arxiv_2505_06201.Examples
import PaperLib.InformationTheory.Coding.CyclicEvaluation

/-!
# Worked Examples 4 and 5: Time-Domain Error Location and Unique Decoding

This module formalizes Section 5.5, Examples 4 and 5 of `arXiv:2505.06201v1`: row/column syndrome
error localization, CZ-evaluation matching, augmented-matrix rank verification, and unique
Method II linear-system decoding over $\mathbb{F}_3$ / $\mathbb{F}_{81}$ for single-error and
two-error received arrays, using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06201.example4Received`, `Papers.arxiv_2505_06201.example4Matrix`,
  `Papers.arxiv_2505_06201.example4RHS`,
  `Papers.arxiv_2505_06201.example4_row_col_syndromes`, and
  `Papers.arxiv_2505_06201.example4_rank_and_unique`: Example 4 single-error ($e_{0,1} = 2$)
  syndrome localization and unique rank-$1$ linear-system decoding.
* `Papers.arxiv_2505_06201.example5Received`, `Papers.arxiv_2505_06201.example5Matrix`,
  `Papers.arxiv_2505_06201.example5RHS`,
  `Papers.arxiv_2505_06201.example5_row_col_syndromes`, and
  `Papers.arxiv_2505_06201.example5_rank_and_unique`: Example 5 two-error
  ($(e_{0,1}, e_{1,1}) = (2, 1)$) syndrome localization and unique rank-$2$ linear-system decoding.

## Source correspondence

* Section 5.5, Example 4 (lines 1352–1396): `example4Received`, `example4Matrix`, `example4RHS`,
  `example4_row_col_syndromes`, `example4_rank_and_unique`.
* Section 5.5, Example 5 (lines 1398–1457): `example5Received`, `example5Matrix`, `example5RHS`,
  `example5_row_col_syndromes`, `example5_rank_and_unique`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06201

open Matrix Polynomial
open scoped Papers.arxiv_2505_06201

/-! ### Section 5.5,
  Examples 4 & 5 (Time-Domain Error Location and Unique Linear-System Decoding) -/

section Examples4And5

/-- Received $4 \times 5$ array $r(x, y) = 2y$ in Example 4. -/
def example4Received : Matrix (Fin 4) (Fin 5) (ZMod 3) :=
  Matrix.single 0 1 2

theorem example4Received_def : example4Received = Matrix.single 0 1 2 := by
  rfl

/-- Coefficient matrix $A \in \mathbb{F}_{81}^{8 \times 1}$ of the error-value system in
Example 4. -/
noncomputable def example4Matrix : Matrix (Fin 8) (Fin 1) GF81 :=
  Matrix.of fun k _ ↦
    (![β81, β81 ^ 3, 2 * β81 ^ 4, 2 * β81 ^ 2, β81 ^ 3, 2 * β81 ^ 4, 2 * β81 ^ 2, β81] :
      Fin 8 → GF81) k

theorem example4Matrix_def :
    example4Matrix = Matrix.of fun k _ ↦
      (![β81, β81 ^ 3, 2 * β81 ^ 4, 2 * β81 ^ 2, β81 ^ 3, 2 * β81 ^ 4, 2 * β81 ^ 2, β81] :
        Fin 8 → GF81) k := by
  rfl

/-- Right-hand side syndrome vector $B \in \mathbb{F}_{81}^8$ in Example 4. -/
noncomputable def example4RHS : Fin 8 → GF81 :=
  ![2 * β81, 2 * β81 ^ 3, β81 ^ 4, β81 ^ 2, 2 * β81 ^ 3, β81 ^ 4, β81 ^ 2, 2 * β81]

theorem example4RHS_def :
    example4RHS =
      ![2 * β81, 2 * β81 ^ 3, β81 ^ 4, β81 ^ 2, 2 * β81 ^ 3, β81 ^ 4, β81 ^ 2, 2 * β81] := by
  rfl

/-- Row/column syndrome localization and CZ-evaluation matching for Example 4. -/
theorem example4_row_col_syndromes :
    (rowPoly example4Received 0).eval₂ (algebraMap (ZMod 3) GF81) β81 = 2 * β81 ∧
      2 * β81 ≠ 0 ∧
      (∀ i : Fin 4, i ≠ 0 →
        (rowPoly example4Received i).eval₂ (algebraMap (ZMod 3) GF81) β81 = 0) ∧
      (colPoly example4Received 1).eval₂ (algebraMap (ZMod 3) GF81) γ81 =
        algebraMap (ZMod 3) GF81 2 ∧
      algebraMap (ZMod 3) GF81 2 ≠ 0 ∧
      (∀ j : Fin 5, j ≠ 1 →
        (colPoly example4Received j).eval₂ (algebraMap (ZMod 3) GF81) γ81 = 0) ∧
      (∀ k : Fin 8, example4RHS k =
        evalArray example4Received (exampleVcList k).1 (exampleVcList k).2) := by
  have h2ne : algebraMap (ZMod 3) GF81 2 ≠ 0 := by
    intro h
    exact (by decide : (2 : ZMod 3) ≠ 0)
      ((algebraMap (ZMod 3) GF81).injective (h.trans (map_zero _).symm))
  have h2βne : 2 * β81 ≠ 0 := by
    rw [gf81_two_eq]
    exact mul_ne_zero h2ne β81_ne_zero
  have hrow_eval : ∀ i : Fin 4,
      (rowPoly example4Received i).eval₂ (algebraMap (ZMod 3) GF81) β81 =
        ∑ j : Fin 5, algebraMap (ZMod 3) GF81 (example4Received i j) * β81 ^ (j : ℕ) := by
    intro i
    rw [rowPoly_apply, ← Polynomial.aeval_def, TauCeti.aeval_codewordToPoly]
  have hcol_eval : ∀ j : Fin 5,
      (colPoly example4Received j).eval₂ (algebraMap (ZMod 3) GF81) γ81 =
        ∑ i : Fin 4, algebraMap (ZMod 3) GF81 (example4Received i j) * γ81 ^ (i : ℕ) := by
    intro j
    rw [colPoly_apply, ← Polynomial.aeval_def, TauCeti.aeval_codewordToPoly]
  refine ⟨?_, h2βne, ?_, ?_, h2ne, ?_, ?_⟩
  · rw [hrow_eval 0, Fin.sum_univ_five]
    simp [example4Received_def, map_ofNat]
  · intro i hi
    rw [hrow_eval i]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hij : example4Received i j = 0 := by
      rw [example4Received_def, Matrix.single_apply]
      simp [hi.symm]
    rw [hij, map_zero, zero_mul]
  · rw [hcol_eval 1, Fin.sum_univ_four]
    simp [example4Received_def]
  · intro j hj
    rw [hcol_eval j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hij : example4Received i j = 0 := by
      rw [example4Received_def, Matrix.single_apply]
      simp [hj.symm]
    rw [hij, map_zero, zero_mul]
  · intro k
    have hev : evalArray example4Received (exampleVcList k).1 (exampleVcList k).2 =
        2 * (exampleVcList k).2 := by
      rw [evalArray_def, Fin.sum_univ_four]
      simp [Fin.sum_univ_five, example4Received_def, map_ofNat]
    rw [hev]
    have h4 : (2 : GF81) * (2 * β81 ^ 4) = β81 ^ 4 := by
      have h3 := gf81_char3 (β81 ^ 4)
      calc (2 : GF81) * (2 * β81 ^ 4) = 3 * β81 ^ 4 + β81 ^ 4 := by ring
        _ = β81 ^ 4 := by rw [h3, zero_add]
    have h2 : (2 : GF81) * (2 * β81 ^ 2) = β81 ^ 2 := by
      have h3 := gf81_char3 (β81 ^ 2)
      calc (2 : GF81) * (2 * β81 ^ 2) = 3 * β81 ^ 2 + β81 ^ 2 := by ring
        _ = β81 ^ 2 := by rw [h3, zero_add]
    have htbl := exampleVcList_eq_table
    fin_cases k <;>
      simp [example4RHS_def, htbl.1, htbl.2.1, htbl.2.2.1, htbl.2.2.2.1,
        htbl.2.2.2.2.1, htbl.2.2.2.2.2.1, htbl.2.2.2.2.2.2.1, htbl.2.2.2.2.2.2.2, h4, h2]

/-- In Example 4, $\mathrm{rank}(A) = \mathrm{rank}(A \mid B) = 1$, giving the unique solution
$e_{0,1} = 2$ and decoded codeword $r - e = 0$. -/
theorem example4_rank_and_unique :
    example4Matrix.rank = (augmentedMatrix example4Matrix example4RHS).rank ∧
      example4Matrix.rank = 1 ∧
      (∃! X : Fin 1 → GF81, example4Matrix *ᵥ X = example4RHS) ∧
      example4Matrix *ᵥ ![2] = example4RHS ∧
      example4Received - Matrix.single 0 1 2 = 0 := by
  have hsol : example4Matrix *ᵥ ![2] = example4RHS := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
    have h4 : (2 : GF81) * β81 ^ 4 * 2 = β81 ^ 4 := by
      have h3 := gf81_char3 (β81 ^ 4)
      calc (2 : GF81) * β81 ^ 4 * 2 = 3 * β81 ^ 4 + β81 ^ 4 := by ring
        _ = β81 ^ 4 := by rw [h3, zero_add]
    have h2 : (2 : GF81) * β81 ^ 2 * 2 = β81 ^ 2 := by
      have h3 := gf81_char3 (β81 ^ 2)
      calc (2 : GF81) * β81 ^ 2 * 2 = 3 * β81 ^ 2 + β81 ^ 2 := by ring
        _ = β81 ^ 2 := by rw [h3, zero_add]
    fin_cases k <;> simp [example4Matrix_def, example4RHS_def, h4, h2] <;> ring
  have huniq : ∀ X₁ X₂ : Fin 1 → GF81,
      example4Matrix *ᵥ X₁ = example4RHS → example4Matrix *ᵥ X₂ = example4RHS → X₁ = X₂ := by
    intro X₁ X₂ hX₁ hX₂
    have h0 := (congrFun hX₁ 0).trans (congrFun hX₂ 0).symm
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, example4Matrix_def,
      Matrix.of_apply, Matrix.cons_val_zero] at h0
    ext i
    fin_cases i
    exact mul_left_cancel₀ β81_ne_zero h0
  obtain ⟨hAB, hA, hExUniq⟩ :=
    rank_eq_and_existsUnique_of_exists_of_unique ⟨![2], hsol⟩ huniq
  refine ⟨hAB, by simpa using hA, hExUniq, hsol, ?_⟩
  rw [example4Received_def, sub_self]

/-- Received $4 \times 5$ array $r(x, y) = 2y + xy$ in Example 5. -/
def example5Received : Matrix (Fin 4) (Fin 5) (ZMod 3) :=
  Matrix.single 0 1 2 + Matrix.single 1 1 1

theorem example5Received_def :
    example5Received = Matrix.single 0 1 2 + Matrix.single 1 1 1 := by
  rfl

/-- Coefficient matrix $A \in \mathbb{F}_{81}^{8 \times 2}$ of the error-value system in
Example 5. -/
noncomputable def example5Matrix : Matrix (Fin 8) (Fin 2) GF81 :=
  Matrix.of fun k j ↦
    if j = 0 then
      (![β81, β81 ^ 3, 2 * β81 ^ 4, 2 * β81 ^ 2, β81 ^ 3, 2 * β81 ^ 4, 2 * β81 ^ 2, β81] :
        Fin 8 → GF81) k
    else
      (![γ81 * β81, γ81 ^ 3 * β81 ^ 3, 2 * γ81 * β81 ^ 4, 2 * γ81 ^ 3 * β81 ^ 2,
        γ81 * β81 ^ 3, 2 * γ81 ^ 3 * β81 ^ 4, 2 * γ81 * β81 ^ 2, γ81 ^ 3 * β81] :
        Fin 8 → GF81) k

theorem example5Matrix_def :
    example5Matrix = Matrix.of fun k j ↦
      if j = 0 then
        (![β81, β81 ^ 3, 2 * β81 ^ 4, 2 * β81 ^ 2, β81 ^ 3, 2 * β81 ^ 4, 2 * β81 ^ 2, β81] :
          Fin 8 → GF81) k
      else
        (![γ81 * β81, γ81 ^ 3 * β81 ^ 3, 2 * γ81 * β81 ^ 4, 2 * γ81 ^ 3 * β81 ^ 2,
          γ81 * β81 ^ 3, 2 * γ81 ^ 3 * β81 ^ 4, 2 * γ81 * β81 ^ 2, γ81 ^ 3 * β81] :
          Fin 8 → GF81) k := by
  rfl

/-- Right-hand side syndrome vector $B \in \mathbb{F}_{81}^8$ in Example 5. -/
noncomputable def example5RHS : Fin 8 → GF81 :=
  ![2 * β81 + γ81 * β81,
    2 * β81 ^ 3 + γ81 ^ 3 * β81 ^ 3,
    β81 ^ 4 + 2 * γ81 * β81 ^ 4,
    β81 ^ 2 + 2 * γ81 ^ 3 * β81 ^ 2,
    2 * β81 ^ 3 + γ81 * β81 ^ 3,
    β81 ^ 4 + 2 * γ81 ^ 3 * β81 ^ 4,
    β81 ^ 2 + 2 * γ81 * β81 ^ 2,
    2 * β81 + γ81 ^ 3 * β81]

theorem example5RHS_def :
    example5RHS =
      ![2 * β81 + γ81 * β81,
        2 * β81 ^ 3 + γ81 ^ 3 * β81 ^ 3,
        β81 ^ 4 + 2 * γ81 * β81 ^ 4,
        β81 ^ 2 + 2 * γ81 ^ 3 * β81 ^ 2,
        2 * β81 ^ 3 + γ81 * β81 ^ 3,
        β81 ^ 4 + 2 * γ81 ^ 3 * β81 ^ 4,
        β81 ^ 2 + 2 * γ81 * β81 ^ 2,
        2 * β81 + γ81 ^ 3 * β81] := by
  rfl

/-- Row/column syndrome localization and CZ-evaluation matching for Example 5. -/
theorem example5_row_col_syndromes :
    (rowPoly example5Received 0).eval₂ (algebraMap (ZMod 3) GF81) β81 = 2 * β81 ∧
      (rowPoly example5Received 1).eval₂ (algebraMap (ZMod 3) GF81) β81 = β81 ∧
      2 * β81 ≠ 0 ∧
      β81 ≠ 0 ∧
      (∀ i : Fin 4, i ≠ 0 → i ≠ 1 →
        (rowPoly example5Received i).eval₂ (algebraMap (ZMod 3) GF81) β81 = 0) ∧
      (colPoly example5Received 1).eval₂ (algebraMap (ZMod 3) GF81) γ81 = 2 + γ81 ∧
      (2 + γ81 : GF81) ≠ 0 ∧
      (∀ j : Fin 5, j ≠ 1 →
        (colPoly example5Received j).eval₂ (algebraMap (ZMod 3) GF81) γ81 = 0) ∧
      (∀ k : Fin 8, example5RHS k =
        evalArray example5Received (exampleVcList k).1 (exampleVcList k).2) := by
  have h2ne : algebraMap (ZMod 3) GF81 2 ≠ 0 := by
    intro h
    exact (by decide : (2 : ZMod 3) ≠ 0)
      ((algebraMap (ZMod 3) GF81).injective (h.trans (map_zero _).symm))
  have h2βne : 2 * β81 ≠ 0 := by
    rw [gf81_two_eq]
    exact mul_ne_zero h2ne β81_ne_zero
  have h2g : (2 + γ81 : GF81) ≠ 0 := by
    intro h
    rw [gf81_two_eq, ← vecEval_vecConst α81 2, γ81_def, ← vecEval_vecPow α81_pow_four_vecEval 10,
      ← vecEval_vecAdd, ← vecEval_vecZero α81] at h
    exact absurd (vecEval_α81_inj h) (by decide)
  have hrow_eval : ∀ i : Fin 4,
      (rowPoly example5Received i).eval₂ (algebraMap (ZMod 3) GF81) β81 =
        ∑ j : Fin 5, algebraMap (ZMod 3) GF81 (example5Received i j) * β81 ^ (j : ℕ) := by
    intro i
    rw [rowPoly_apply, ← Polynomial.aeval_def, TauCeti.aeval_codewordToPoly]
  have hcol_eval : ∀ j : Fin 5,
      (colPoly example5Received j).eval₂ (algebraMap (ZMod 3) GF81) γ81 =
        ∑ i : Fin 4, algebraMap (ZMod 3) GF81 (example5Received i j) * γ81 ^ (i : ℕ) := by
    intro j
    rw [colPoly_apply, ← Polynomial.aeval_def, TauCeti.aeval_codewordToPoly]
  refine ⟨?_, ?_, h2βne, β81_ne_zero, ?_, ?_, h2g, ?_, ?_⟩
  · rw [hrow_eval 0, Fin.sum_univ_five]
    simp [example5Received_def, map_ofNat]
  · rw [hrow_eval 1, Fin.sum_univ_five]
    simp [example5Received_def]
  · intro i hi0 hi1
    rw [hrow_eval i]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hij : example5Received i j = 0 := by
      rw [example5Received_def, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
      simp [hi0.symm, hi1.symm]
    rw [hij, map_zero, zero_mul]
  · rw [hcol_eval 1, Fin.sum_univ_four]
    simp [example5Received_def, map_ofNat]
  · intro j hj
    rw [hcol_eval j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hij : example5Received i j = 0 := by
      rw [example5Received_def, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
      simp [hj.symm]
    rw [hij, map_zero, zero_mul]
  · intro k
    have hev : evalArray example5Received (exampleVcList k).1 (exampleVcList k).2 =
        2 * (exampleVcList k).2 + (exampleVcList k).1 * (exampleVcList k).2 := by
      rw [evalArray_def, Fin.sum_univ_four]
      simp [Fin.sum_univ_five, example5Received_def, map_ofNat]
    rw [hev]
    have h4 : (2 : GF81) * (2 * β81 ^ 4) = β81 ^ 4 := by
      have h3 := gf81_char3 (β81 ^ 4)
      calc (2 : GF81) * (2 * β81 ^ 4) = 3 * β81 ^ 4 + β81 ^ 4 := by ring
        _ = β81 ^ 4 := by rw [h3, zero_add]
    have h2 : (2 : GF81) * (2 * β81 ^ 2) = β81 ^ 2 := by
      have h3 := gf81_char3 (β81 ^ 2)
      calc (2 : GF81) * (2 * β81 ^ 2) = 3 * β81 ^ 2 + β81 ^ 2 := by ring
        _ = β81 ^ 2 := by rw [h3, zero_add]
    have htbl := exampleVcList_eq_table
    fin_cases k <;>
      simp [example5RHS_def, htbl.1, htbl.2.1, htbl.2.2.1, htbl.2.2.2.1,
        htbl.2.2.2.2.1, htbl.2.2.2.2.2.1, htbl.2.2.2.2.2.2.1, htbl.2.2.2.2.2.2.2, h4, h2] <;>
      ring

/-- In Example 5, $\mathrm{rank}(A) = \mathrm{rank}(A \mid B) = 2$, giving the unique solution
$(e_{0,1}, e_{1,1}) = (2, 1)$ and decoded codeword $r - e = 0$. -/
theorem example5_rank_and_unique :
    example5Matrix.rank = (augmentedMatrix example5Matrix example5RHS).rank ∧
      example5Matrix.rank = 2 ∧
      (∃! X : Fin 2 → GF81, example5Matrix *ᵥ X = example5RHS) ∧
      example5Matrix *ᵥ ![2, 1] = example5RHS ∧
      example5Received - (Matrix.single 0 1 2 + Matrix.single 1 1 1) = 0 := by
  have hsol : example5Matrix *ᵥ ![2, 1] = example5RHS := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    have h4 : (2 : GF81) * β81 ^ 4 * 2 = β81 ^ 4 := by
      have h3 := gf81_char3 (β81 ^ 4)
      calc (2 : GF81) * β81 ^ 4 * 2 = 3 * β81 ^ 4 + β81 ^ 4 := by ring
        _ = β81 ^ 4 := by rw [h3, zero_add]
    have h2 : (2 : GF81) * β81 ^ 2 * 2 = β81 ^ 2 := by
      have h3 := gf81_char3 (β81 ^ 2)
      calc (2 : GF81) * β81 ^ 2 * 2 = 3 * β81 ^ 2 + β81 ^ 2 := by ring
        _ = β81 ^ 2 := by rw [h3, zero_add]
    fin_cases k <;> simp [example5Matrix_def, example5RHS_def, h4, h2] <;> ring
  have huniq : ∀ X₁ X₂ : Fin 2 → GF81,
      example5Matrix *ᵥ X₁ = example5RHS → example5Matrix *ᵥ X₂ = example5RHS → X₁ = X₂ := by
    intro X₁ X₂ hX₁ hX₂
    have h0 := (congrFun hX₁ 0).trans (congrFun hX₂ 0).symm
    have h7 := (congrFun hX₁ 7).trans (congrFun hX₂ 7).symm
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, example5Matrix_def,
      Matrix.of_apply, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero] at h0 h7
    have hd0 : β81 * (X₁ 0 - X₂ 0) + γ81 * β81 * (X₁ 1 - X₂ 1) = 0 := by
      calc β81 * (X₁ 0 - X₂ 0) + γ81 * β81 * (X₁ 1 - X₂ 1)
          = (β81 * X₁ 0 + γ81 * β81 * X₁ 1) - (β81 * X₂ 0 + γ81 * β81 * X₂ 1) := by ring
        _ = 0 := sub_eq_zero.mpr h0
    have hd7 : β81 * (X₁ 0 - X₂ 0) + γ81 ^ 3 * β81 * (X₁ 1 - X₂ 1) = 0 := by
      calc β81 * (X₁ 0 - X₂ 0) + γ81 ^ 3 * β81 * (X₁ 1 - X₂ 1)
          = (β81 * X₁ 0 + γ81 ^ 3 * β81 * X₁ 1) -
              (β81 * X₂ 0 + γ81 ^ 3 * β81 * X₂ 1) := by ring
        _ = 0 := sub_eq_zero.mpr h7
    have hdiff : β81 * (γ81 - γ81 ^ 3) * (X₁ 1 - X₂ 1) = 0 := by
      calc β81 * (γ81 - γ81 ^ 3) * (X₁ 1 - X₂ 1)
          = (β81 * (X₁ 0 - X₂ 0) + γ81 * β81 * (X₁ 1 - X₂ 1)) -
              (β81 * (X₁ 0 - X₂ 0) + γ81 ^ 3 * β81 * (X₁ 1 - X₂ 1)) := by ring
        _ = 0 := by rw [hd0, hd7, sub_zero]
    have hγ_ne : γ81 - γ81 ^ 3 ≠ 0 := by
      intro h
      have heq := sub_eq_zero.mp h
      rw [γ81_def, ← pow_mul, ← vecEval_vecPow α81_pow_four_vecEval 10,
        ← vecEval_vecPow α81_pow_four_vecEval 30] at heq
      exact absurd (vecEval_α81_inj heq) (by decide)
    have hX1 : X₁ 1 = X₂ 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero β81_ne_zero hγ_ne))
    have hd0' : β81 * (X₁ 0 - X₂ 0) = 0 := by
      simpa [hX1] using hd0
    have hX0 : X₁ 0 = X₂ 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hd0').resolve_left β81_ne_zero)
    ext i
    fin_cases i
    · exact hX0
    · exact hX1
  obtain ⟨hAB, hA, hExUniq⟩ :=
    rank_eq_and_existsUnique_of_exists_of_unique ⟨![2, 1], hsol⟩ huniq
  refine ⟨hAB, by simpa using hA, hExUniq, hsol, ?_⟩
  rw [example5Received_def, sub_self]

end Examples4And5

end Papers.arxiv_2505_06201
end
