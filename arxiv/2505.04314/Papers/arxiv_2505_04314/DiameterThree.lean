module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiping Liu, Heng Zhang, "Monotonic
   normalized heat diffusion for distance-regular graphs with classical parameters of diameter
   $3$", arXiv:2505.04314, https://arxiv.org/abs/2505.04314, DOI:
   https://doi.org/10.1007/s00373-025-02969-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClassicalParameters
public import Papers.arxiv_2505_04314.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Parameters of Diameter Three: Spectrum, Constraints, and Squared-Laplacian Bounds

Formalizes the classical adjacency spectrum for all diameters, diameter-$3$ intersection numbers,
vertex counts, parameter bounds, Laplacian eigenvalue orderings, and squared-Laplacian bounds from
Sections 2.3, 2.4, and 3 of Liu and Zhang (`arXiv:2505.04314`), under standard Lean axioms.

## Main declarations

- `adjSpectrum_eq_classicalAdjEigenvalue`, `classicalDiam3_intersection_numbers`,
  `alpha_nonneg_of_hasClassicalParameters`, `alpha_lt_neg_one_of_hasClassicalParameters`,
  `classicalDiam3_param_bounds`, `card_eq_sum_sphere_ratios`, `card_eq_classicalDiam3`,
  `card_sub_one_mul_one_add_alpha`.
- `classicalTheta0` .. `classicalTheta3`, `classicalGamma1` .. `classicalGamma3`,
  `lapSpectrumFinset_eq_classicalGamma`, `classicalGamma_lt_of_one_le`,
  `classicalGamma_lt_of_le_neg_two`, `eq_classicalGamma_of_ordered_lapSpectrum`.
- `eigenvalue_sum_sub_nonneg_of_hasClassicalParameters_three`,
  `lapMatrix_sq_sub_mul_nonneg_of_adj_of_hasClassicalParameters_three`,
  `lapMatrix_sq_sub_mul_nonneg_of_ne_of_hasClassicalParameters_three`.

## Source correspondence (`main.tex`)

- `\label{prop:eig}` (`L419-423`): `adjSpectrum_eq_classicalAdjEigenvalue`.
- `\label{ia}`, `\label{eq:nalpha}` (`L433-450, 988`):
  `classicalDiam3_intersection_numbers`, `card_eq_sum_sphere_ratios`, `card_eq_classicalDiam3`,
  `card_sub_one_mul_one_add_alpha`.
- `\label{eq:adj_eig}`, `\label{eq:eigen_order}`
  (`L452-460, 701-713`): `classicalTheta0` .. `classicalTheta3`, `classicalGamma1` ..
  `classicalGamma3`, `lapSpectrumFinset_eq_classicalGamma`, `classicalGamma_lt_of_one_le`,
  `classicalGamma_lt_of_le_neg_two`, `eq_classicalGamma_of_ordered_lapSpectrum`.
- `\label{lem1}`, Remark 1 (`L464-477`): `alpha_nonneg_of_hasClassicalParameters`,
  `alpha_lt_neg_one_of_hasClassicalParameters`, `classicalDiam3_param_bounds`.
- `\label{lemma:1+2-3}`, `\label{lemma:L2-L(2+3)}` (`L693-755`):
  `eigenvalue_sum_sub_nonneg_of_hasClassicalParameters_three`,
  `lapMatrix_sq_sub_mul_nonneg_of_adj_of_hasClassicalParameters_three`,
  `lapMatrix_sq_sub_mul_nonneg_of_ne_of_hasClassicalParameters_three`.

## Formalization Notes
None.
-/

public section
open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2505_04314

private lemma charpoly_intersectionTridiag_zero {k : ℕ} {arr : IntersectionArray 0}
    (hb0 : arr.bVal 0 = k) :
    (intersectionTridiag k 0 arr).charpoly = Polynomial.X - Polynomial.C 0 := by
  obtain rfl : k = 0 := by have := arr.bVal_self; omega
  have htri : (intersectionTridiag 0 0 arr).IsUpperTriangular := fun _ _ h ↦ absurd h (by omega)
  rw [Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_one]
  simp [show arr.aVal 0 0 = 0 by rw [IntersectionArray.aVal_def]; omega]

private lemma charpoly_intersectionTridiag_one {k : ℕ} {arr : IntersectionArray 1}
    (hk_pos : 0 < k) (hb0 : arr.bVal 0 = k) (hc1 : arr.cVal 1 = 1) :
    (intersectionTridiag k 1 arr).charpoly =
      (Polynomial.X - Polynomial.C (k : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else (k : ℝ)) else if j = 0 then 1 else -1
  let Winv : Matrix (Fin 2) (Fin 2) ℝ := ((k : ℝ) + 1)⁻¹ • W
  let Dmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (k : ℝ) else 0) else if j = 0 then 0 else -1
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hWW : W * Winv = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [W, Winv] <;> field_simp [hk1] <;> ring
  have hWinvW : Winv * W = 1 := by dsimp only [Winv]; rw [Matrix.smul_mul, ← Matrix.mul_smul, hWW]
  have ha0 : (arr.aVal k 0 : ℝ) = 0 := by
    rw [IntersectionArray.aVal_def, hb0, arr.cVal_zero, Nat.sub_self, Nat.zero_sub, Nat.cast_zero]
  have ha1 : (arr.aVal k 1 : ℝ) = (k : ℝ) - 1 := by
    rw [IntersectionArray.aVal_def, arr.bVal_self, hc1, Nat.sub_zero, Nat.cast_sub hk_pos,
      Nat.cast_one]
  have hsim : intersectionTridiag k 1 arr * W = W * Dmat := by
    ext i j
    change (∑ l : Fin 2, intersectionTridiag k 1 arr i l * W l j) = ∑ l : Fin 2, W i l * Dmat l j
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
      { simp only [intersectionTridiag_apply, Fin.val_zero, Fin.val_one, Nat.reduceAdd,
          ↓reduceIte, one_ne_zero, ha0, ha1, hb0, hc1]; simp [W, Dmat] }
  have hT_eq : intersectionTridiag k 1 arr = W * (Dmat * Winv) := by
    rw [← Matrix.mul_assoc, ← hsim, Matrix.mul_assoc, hWW, Matrix.mul_one]
  have htri : Dmat.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [Dmat] at hij ⊢
  rw [hT_eq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hWinvW, Matrix.mul_one,
    Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_two]; simp [Dmat]

/-- For any distance-regular graph with classical parameters `(D, b, α, β)`, the distinct
eigenvalues of its adjacency matrix are $\theta_i = b_i / b^i - \begin{bmatrix} i \\ 1
\end{bmatrix}_b$ for `i : Fin (D + 1)`, and `i ↦ θ_i` is injective. -/
theorem adjSpectrum_eq_classicalAdjEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} {b α β : ℝ}
    (hG : G.HasClassicalParameters D b α β) :
    ((G.adjMatrix ℝ).charpoly).roots.toFinset =
        Finset.univ.image (fun i : Fin (D + 1) ↦ classicalAdjEigenvalue D b α β i.val) ∧
      Function.Injective (fun i : Fin (D + 1) ↦ classicalAdjEigenvalue D b α β i.val) := by
  by_cases hb : b ≠ 0
  · exact hG.adjSpectrum_eq_image hb
  · push Not at hb; subst hb
    by_cases hD2 : 2 ≤ D
    · exact absurd rfl (hG.b_ne_zero_of_two_le hD2)
    · obtain ⟨k, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
      rcases (by omega : D = 0 ∨ D = 1) with rfl | rfl
      · have hval0 : classicalAdjEigenvalue 0 0 α β 0 = 0 := by
          rw [classicalAdjEigenvalue_def, classicalIntersectionB_self, gaussianBinomOne_zero]
          norm_num
        refine ⟨?_, fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
        rw [hDR.adjSpectrum_eq_roots_intersectionTridiag,
          charpoly_intersectionTridiag_zero hDR.bVal_zero]; ext θ
        simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and,
          Polynomial.mem_roots (Polynomial.monic_X_sub_C (0 : ℝ)).ne_zero, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
        exact ⟨fun h ↦ ⟨0, hval0.trans h.symm⟩,
          fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm.trans hval0⟩
      · have hk_pos : 0 < k := hDR.bVal_zero ▸ hDR.bVal_pos (by omega)
        have hβ : (k : ℝ) = β := by
          have h0 := hCl.bVal_eq (i := 0) (by omega)
          rwa [hDR.bVal_zero, classicalIntersectionB_zero, gaussianBinomOne_one, one_mul] at h0
        have hval0 : classicalAdjEigenvalue 1 0 α β 0 = (k : ℝ) := by
          rw [classicalAdjEigenvalue_def, classicalIntersectionB_zero, gaussianBinomOne_one,
            gaussianBinomOne_zero, hβ]; norm_num
        have hval1 : classicalAdjEigenvalue 1 0 α β 1 = -1 := by
          rw [classicalAdjEigenvalue_def, classicalIntersectionB_self, gaussianBinomOne_one]
          norm_num
        refine ⟨?_, fun i j hij ↦ ?_⟩
        · rw [hDR.adjSpectrum_eq_roots_intersectionTridiag,
            charpoly_intersectionTridiag_one hk_pos hDR.bVal_zero (hDR.cVal_one (by omega))]
          have hmonic : ((Polynomial.X - Polynomial.C (k : ℝ)) *
              (Polynomial.X - Polynomial.C (-1 : ℝ))).Monic :=
            (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
          ext θ
          simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and,
            Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
          exact ⟨by rintro (rfl | rfl); exacts [⟨0, hval0⟩, ⟨1, hval1⟩],
            by rintro ⟨i, rfl⟩; fin_cases i; exacts [Or.inl hval0, Or.inr hval1]⟩
        · fin_cases i <;> fin_cases j <;> try rfl
          all_goals
            dsimp at hij; rw [hval0, hval1] at hij
            linarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk_pos]

/-! ### 2. Intersection Numbers, Parameter Constraints, Vertex Counts, and Eigenvalues -/

/-- Trivial adjacency eigenvalue $\theta_0 = (1 + b + b^2) \beta$ for diameter `3`. -/
def classicalTheta0 (b β : ℝ) : ℝ := (1 + b + b ^ 2) * β
/-- Unapplied definitional expansion of `classicalTheta0`. -/
theorem classicalTheta0_def : classicalTheta0 = fun b β ↦ (1 + b + b ^ 2) * β := by rfl
/-- Pointwise evaluation of `classicalTheta0`. -/
@[simp, grind =]
theorem classicalTheta0_apply (b β : ℝ) : classicalTheta0 b β = (1 + b + b ^ 2) * β := by rfl
/-- First nontrivial adjacency eigenvalue $\theta_1 = (1 + b)(\beta - \alpha) - 1$. -/
def classicalTheta1 (b α β : ℝ) : ℝ := (1 + b) * (β - α) - 1
/-- Unapplied definitional expansion of `classicalTheta1`. -/
theorem classicalTheta1_def : classicalTheta1 = fun b α β ↦ (1 + b) * (β - α) - 1 := by rfl
/-- Pointwise evaluation of `classicalTheta1`. -/
@[simp, grind =] theorem classicalTheta1_apply (b α β : ℝ) :
    classicalTheta1 b α β = (1 + b) * (β - α) - 1 := by rfl
/-- Second nontrivial adjacency eigenvalue $\theta_2 = \beta - (1 + b)(1 + \alpha)$. -/
def classicalTheta2 (b α β : ℝ) : ℝ := β - (1 + b) * (1 + α)
/-- Unapplied definitional expansion of `classicalTheta2`. -/
theorem classicalTheta2_def : classicalTheta2 = fun b α β ↦ β - (1 + b) * (1 + α) := by rfl
/-- Pointwise evaluation of `classicalTheta2`. -/
@[simp, grind =] theorem classicalTheta2_apply (b α β : ℝ) :
    classicalTheta2 b α β = β - (1 + b) * (1 + α) := by rfl
/-- Third nontrivial adjacency eigenvalue $\theta_3 = -(1 + b + b^2)$ for diameter `3`. -/
def classicalTheta3 (b : ℝ) : ℝ := -(1 + b + b ^ 2)
/-- Unapplied definitional expansion of `classicalTheta3`. -/
theorem classicalTheta3_def : classicalTheta3 = fun b ↦ -(1 + b + b ^ 2) := by rfl
/-- Pointwise evaluation of `classicalTheta3`. -/
@[simp, grind =]
theorem classicalTheta3_apply (b : ℝ) : classicalTheta3 b = -(1 + b + b ^ 2) := by rfl
/-- Matching `classicalAdjEigenvalue 3 b α β 0` with `classicalTheta0`. -/
theorem classicalAdjEigenvalue_three_zero (b α β : ℝ) :
    classicalAdjEigenvalue 3 b α β 0 = classicalTheta0 b β := by
  rw [classicalAdjEigenvalue_def, classicalIntersectionB_zero, gaussianBinomOne_three,
    gaussianBinomOne_zero, classicalTheta0_apply]; ring
/-- Matching `classicalAdjEigenvalue 3 b α β 1` with `classicalTheta1` when `b ≠ 0`. -/
theorem classicalAdjEigenvalue_three_one {b : ℝ} (hb : b ≠ 0) (α β : ℝ) :
    classicalAdjEigenvalue 3 b α β 1 = classicalTheta1 b α β := by
  rw [classicalAdjEigenvalue_eq_sub hb (by omega), gaussianBinomOne_two, gaussianBinomOne_one,
    classicalTheta1_apply]; ring
/-- Matching `classicalAdjEigenvalue 3 b α β 2` with `classicalTheta2` when `b ≠ 0`. -/
theorem classicalAdjEigenvalue_three_two {b : ℝ} (hb : b ≠ 0) (α β : ℝ) :
    classicalAdjEigenvalue 3 b α β 2 = classicalTheta2 b α β := by
  rw [classicalAdjEigenvalue_eq_sub hb (by omega), gaussianBinomOne_one, gaussianBinomOne_two,
    classicalTheta2_apply]; ring
/-- Matching `classicalAdjEigenvalue 3 b α β 3` with `classicalTheta3` when `b ≠ 0`. -/
theorem classicalAdjEigenvalue_three_three {b : ℝ} (hb : b ≠ 0) (α β : ℝ) :
    classicalAdjEigenvalue 3 b α β 3 = classicalTheta3 b := by
  rw [classicalAdjEigenvalue_eq_sub hb (by omega), gaussianBinomOne_zero,
    gaussianBinomOne_three, classicalTheta3_apply]; ring
/-- First nonzero Laplacian eigenvalue $\gamma_1 = 1 + \alpha + b\alpha + b^2\beta$. -/
def classicalGamma1 (b α β : ℝ) : ℝ := 1 + α + b * α + b ^ 2 * β
/-- Unapplied definitional expansion of `classicalGamma1`. -/
theorem classicalGamma1_def : classicalGamma1 = fun b α β ↦ 1 + α + b * α + b ^ 2 * β := by rfl
/-- Pointwise evaluation of `classicalGamma1`. -/
@[simp, grind =] theorem classicalGamma1_apply (b α β : ℝ) :
    classicalGamma1 b α β = 1 + α + b * α + b ^ 2 * β := by rfl
/-- Second nonzero Laplacian eigenvalue $\gamma_2 = (1 + b)(1 + \alpha + b\beta)$. -/
def classicalGamma2 (b α β : ℝ) : ℝ := (1 + b) * (1 + α + b * β)
/-- Unapplied definitional expansion of `classicalGamma2`. -/
theorem classicalGamma2_def : classicalGamma2 = fun b α β ↦ (1 + b) * (1 + α + b * β) := by rfl
/-- Pointwise evaluation of `classicalGamma2`. -/
@[simp, grind =] theorem classicalGamma2_apply (b α β : ℝ) :
    classicalGamma2 b α β = (1 + b) * (1 + α + b * β) := by rfl
/-- Third nonzero Laplacian eigenvalue $\gamma_3 = (1 + b + b^2)(1 + \beta)$. -/
def classicalGamma3 (b _α β : ℝ) : ℝ := (1 + b + b ^ 2) * (1 + β)
/-- Unapplied definitional expansion of `classicalGamma3`. -/
theorem classicalGamma3_def : classicalGamma3 = fun b _α β ↦ (1 + b + b ^ 2) * (1 + β) := by rfl
/-- Pointwise evaluation of `classicalGamma3`. -/
@[simp, grind =] theorem classicalGamma3_apply (b α β : ℝ) :
    classicalGamma3 b α β = (1 + b + b ^ 2) * (1 + β) := by rfl

section ParameterConstraints

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private lemma cVal_two_three_of_three_le {D : ℕ} {b α β : ℝ} {arr : IntersectionArray D}
    (hCl : IsClassicalParameterArray D b α β arr) (hD : 3 ≤ D) :
    (arr.cVal 2 : ℝ) = (1 + b) * (1 + α) ∧
      (arr.cVal 3 : ℝ) = (1 + b + b ^ 2) * (1 + α * (1 + b)) :=
  ⟨by rw [hCl.cVal_eq (by omega) (by omega), classicalIntersectionC_def, gaussianBinomOne_two,
        gaussianBinomOne_one]; ring,
   by rw [hCl.cVal_eq (by omega) hD, classicalIntersectionC_def, gaussianBinomOne_three,
        gaussianBinomOne_two]⟩

/-- Explicit classical formulas for $d$, $b_0, \dots, b_3$, $c_0, \dots, c_3$, and
$a_0, \dots, a_3$ when $D = 3$. -/
theorem classicalDiam3_intersection_numbers {d : ℕ} {b α β : ℝ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hCl : IsClassicalParameterArray 3 b α β arr) :
    (d : ℝ) = (1 + b + b ^ 2) * β ∧ (arr.bVal 0 : ℝ) = (1 + b + b ^ 2) * β ∧
      (arr.bVal 1 : ℝ) = (b + b ^ 2) * (β - α) ∧
      (arr.bVal 2 : ℝ) = b ^ 2 * (β - α * (1 + b)) ∧
      arr.bVal 3 = 0 ∧ arr.cVal 0 = 0 ∧ arr.cVal 1 = 1 ∧
      (arr.cVal 2 : ℝ) = (1 + b) * (1 + α) ∧
      (arr.cVal 3 : ℝ) = (1 + b + b ^ 2) * (1 + α * (1 + b)) ∧ arr.aVal d 0 = 0 ∧
      (arr.aVal d 1 : ℝ) = -1 + b * α + b ^ 2 * α + β ∧
      (arr.aVal d 2 : ℝ) = (1 + b) * (-1 - α + b ^ 2 * α + β) ∧
      (arr.aVal d 3 : ℝ) = (1 + b + b ^ 2) * (-1 - α - b * α + β) := by
  have hb0 : (arr.bVal 0 : ℝ) = (1 + b + b ^ 2) * β := by
    rw [hCl.bVal_eq (by omega), classicalIntersectionB_zero, gaussianBinomOne_three]
  have hd : (d : ℝ) = (1 + b + b ^ 2) * β := by rw [← hDR.bVal_zero, hb0]
  have hb1 : (arr.bVal 1 : ℝ) = (b + b ^ 2) * (β - α) := by
    rw [hCl.bVal_eq (by omega), classicalIntersectionB_def, gaussianBinomOne_three,
      gaussianBinomOne_one]; ring
  have hb2 : (arr.bVal 2 : ℝ) = b ^ 2 * (β - α * (1 + b)) := by
    rw [hCl.bVal_eq (by omega), classicalIntersectionB_def, gaussianBinomOne_three,
      gaussianBinomOne_two]; ring
  obtain ⟨hc2, hc3⟩ := cVal_two_three_of_three_le hCl le_rfl
  have hc1 : arr.cVal 1 = 1 := hDR.cVal_one (by omega)
  have hs1 : (arr.bVal 1 : ℝ) + (arr.cVal 1 : ℝ) + (arr.aVal d 1 : ℝ) = (d : ℝ) := by
    exact_mod_cast hDR.bVal_add_cVal_add_aVal 1
  have hs2 : (arr.bVal 2 : ℝ) + (arr.cVal 2 : ℝ) + (arr.aVal d 2 : ℝ) = (d : ℝ) := by
    exact_mod_cast hDR.bVal_add_cVal_add_aVal 2
  have hs3 : (arr.bVal 3 : ℝ) + (arr.cVal 3 : ℝ) + (arr.aVal d 3 : ℝ) = (d : ℝ) := by
    exact_mod_cast hDR.bVal_add_cVal_add_aVal 3
  rw [hb1, hc1, Nat.cast_one, hd] at hs1; rw [hb2, hc2, hd] at hs2
  rw [arr.bVal_self, Nat.cast_zero, hc3, hd] at hs3
  exact ⟨hd, hb0, hb1, hb2, arr.bVal_self, arr.cVal_zero, hc1, hc2, hc3, by
    rw [IntersectionArray.aVal_def, hDR.bVal_zero, arr.cVal_zero, Nat.sub_self, Nat.sub_zero],
    by linarith, by linarith, by linarith⟩
/-- For classical parameters `(D, b, α, β)` with `D ≥ 3` and `b ≥ 1`, `0 ≤ α`. -/
theorem alpha_nonneg_of_hasClassicalParameters {D : ℕ} {b α β : ℝ}
    (hG : G.HasClassicalParameters D b α β) (hD : 3 ≤ D) (hb : 1 ≤ b) : 0 ≤ α := by
  obtain ⟨z, hbz, _, _⟩ := hG.exists_int_b_of_three_le hD
  obtain ⟨_, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  obtain ⟨hc2, hc3⟩ := cVal_two_three_of_three_le hCl hD
  have hc3_pos : (0 : ℝ) < (arr.cVal 3 : ℝ) := Nat.cast_pos.mpr (hDR.cVal_pos (by omega) hD)
  let m : ℤ := (arr.cVal 2 : ℤ) - (1 + z)
  have hm : (m : ℝ) = (1 + b) * α := by
    simp only [m, Int.cast_sub, Int.cast_natCast, Int.cast_add, Int.cast_one, ← hbz, hc2]; ring
  have hm_gt : -1 < (m : ℝ) := by
    rw [hc3, show 1 + α * (1 + b) = 1 + (m : ℝ) by linarith] at hc3_pos
    nlinarith [show 0 < 1 + b + b ^ 2 by positivity]
  have hm_int : -1 < m := by exact_mod_cast hm_gt
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 0 ≤ m)
  rw [hm] at hm_nonneg; nlinarith
/-- For classical parameters `(D, b, α, β)` with `D ≥ 3` and `b ≤ -2`, `α < -1`. -/
theorem alpha_lt_neg_one_of_hasClassicalParameters {D : ℕ} {b α β : ℝ}
    (hG : G.HasClassicalParameters D b α β) (hD : 3 ≤ D) (hb : b ≤ -2) : α < -1 := by
  obtain ⟨_, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hc2_pos : (0 : ℝ) < (arr.cVal 2 : ℝ) :=
    Nat.cast_pos.mpr (hDR.cVal_pos (by omega) (by omega))
  rw [(cVal_two_three_of_three_le hCl hD).1] at hc2_pos; nlinarith
/-- Parameter bounds on `(b, α, β)` for classical parameters of diameter `3`:
`0 ≤ α` when `b ≥ 1`, `α < -1` when `b ≤ -2`, and `1 ≤ 1 + (1 + b) * α ≤ β`. -/
theorem classicalDiam3_param_bounds {b α β : ℝ} (hG : G.HasClassicalParameters 3 b α β) :
    (1 ≤ b → 0 ≤ α) ∧ (b ≤ -2 → α < -1) ∧ 1 ≤ 1 + (1 + b) * α ∧ 1 + (1 + b) * α ≤ β := by
  have h1 := alpha_nonneg_of_hasClassicalParameters hG le_rfl
  have h2 := alpha_lt_neg_one_of_hasClassicalParameters hG le_rfl
  refine ⟨h1, h2, ?_, ?_⟩
  · rcases hG.one_le_or_le_neg_two_of_three_le le_rfl with hb | hb
    · nlinarith [h1 hb]
    · nlinarith [h2 hb]
  · obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
    have ha3_nonneg : (0 : ℝ) ≤ (arr.aVal d 3 : ℝ) := Nat.cast_nonneg _
    rw [(classicalDiam3_intersection_numbers hDR hCl).2.2.2.2.2.2.2.2.2.2.2.2] at ha3_nonneg
    nlinarith [sq_nonneg (b + 1 / 2)]
/-- For classical parameters `(3, b, α, β)`, `1 ≤ β`. -/
theorem one_le_beta_of_hasClassicalParameters_three {b α β : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) : 1 ≤ β := by
  obtain ⟨_, _, hlow, hhigh⟩ := classicalDiam3_param_bounds hG; linarith
/-- For classical parameters `(3, b, α, β)`, `α < β`. -/
theorem alpha_lt_beta_of_hasClassicalParameters_three {b α β : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) : α < β := by
  obtain ⟨hpos, hneg, hlow, hhigh⟩ := classicalDiam3_param_bounds hG
  exact (hG.one_le_or_le_neg_two_of_three_le le_rfl).elim
    (fun hb ↦ by nlinarith [hpos hb]) (fun hb ↦ by linarith [hneg hb])
/-- For classical parameters `(3, b, α, β)`, `0 < 1 + α + b * α`. -/
theorem pos_one_add_alpha_add_b_mul_alpha {b α β : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) : 0 < 1 + α + b * α := by
  obtain ⟨_, _, hlow, _⟩ := classicalDiam3_param_bounds hG; linarith
/-- For classical parameters `(3, b, α, β)`, `1 + α ≠ 0`. -/
theorem one_add_alpha_ne_zero {b α β : ℝ} (hG : G.HasClassicalParameters 3 b α β) :
    1 + α ≠ 0 := by
  obtain ⟨hpos, hneg, _, _⟩ := classicalDiam3_param_bounds hG
  exact (hG.one_le_or_le_neg_two_of_three_le le_rfl).elim
    (fun hb ↦ by linarith [hpos hb]) (fun hb ↦ by linarith [hneg hb])
/-- On a distance-regular graph of valency `d` and diameter `3`, the vertex count equals
$1 + d + \frac{d b_1}{c_2} + \frac{d b_1 b_2}{c_2 c_3}$. -/
theorem card_eq_sum_sphere_ratios {d : ℕ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) :
    (Fintype.card V : ℝ) = 1 + (d : ℝ) + (d : ℝ) * (arr.bVal 1 : ℝ) / (arr.cVal 2 : ℝ) +
      (d : ℝ) * (arr.bVal 1 : ℝ) * (arr.bVal 2 : ℝ) / ((arr.cVal 2 : ℝ) * (arr.cVal 3 : ℝ)) := by
  obtain ⟨u⟩ := hDR.connected.nonempty
  have hsum := hDR.connected.sum_card_distSphereFinset u; rw [hDR.diam_eq] at hsum
  have hk0 : (G.distSphereFinset u 0).card = 1 := by
    rw [G.distSphereFinset_zero, Finset.card_singleton]
  have hk1 : (G.distSphereFinset u 1).card = d := hDR.card_distSphereFinset_one u
  have hc2_ne : (arr.cVal 2 : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (hDR.cVal_pos (by omega) (by omega)))
  have hc3_ne : (arr.cVal 3 : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (hDR.cVal_pos (by omega) (by omega)))
  have hr1 : ((G.distSphereFinset u 2).card : ℝ) * (arr.cVal 2 : ℝ) =
      (d : ℝ) * (arr.bVal 1 : ℝ) := by
    have h := hDR.card_distSphereFinset_mul_bVal u 1; rw [hk1] at h; exact_mod_cast h.symm
  have hr2 : ((G.distSphereFinset u 3).card : ℝ) * (arr.cVal 3 : ℝ) =
      ((G.distSphereFinset u 2).card : ℝ) * (arr.bVal 2 : ℝ) := by
    exact_mod_cast (hDR.card_distSphereFinset_mul_bVal u 2).symm
  have h4 : ∑ i ∈ Finset.range 4, (G.distSphereFinset u i).card =
      (G.distSphereFinset u 0).card + (G.distSphereFinset u 1).card +
        (G.distSphereFinset u 2).card + (G.distSphereFinset u 3).card := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [← hsum, h4, hk0, hk1]; push_cast; field_simp [hc2_ne, hc3_ne]
  linear_combination ((arr.cVal 3 : ℝ) + (arr.bVal 2 : ℝ)) * hr1 + (arr.cVal 2 : ℝ) * hr2
/-- Parametric vertex count formula $n = 1 + d + \frac{d b (\beta - \alpha)}{1 + \alpha} +
\frac{d b (\beta - \alpha) b_2}{(1 + \alpha) c_3}$ for classical parameters of diameter `3`. -/
theorem card_eq_classicalDiam3 {d : ℕ} {b α β : ℝ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hCl : IsClassicalParameterArray 3 b α β arr) :
    (Fintype.card V : ℝ) = 1 + (d : ℝ) + (d : ℝ) * b * (β - α) / (1 + α) +
      (d : ℝ) * b * (β - α) * (arr.bVal 2 : ℝ) / ((1 + α) * (arr.cVal 3 : ℝ)) := by
  have hG := hasClassicalParameters_iff.mpr ⟨d, arr, hDR, hCl⟩
  have hb1_ne : 1 + b ≠ 0 := fun h ↦ hG.b_ne_neg_one_of_two_le (by omega) (by linarith)
  have hc3_ne : (arr.cVal 3 : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (hDR.cVal_pos (by omega) (by omega)))
  have hint := classicalDiam3_intersection_numbers hDR hCl
  rw [card_eq_sum_sphere_ratios hDR, hint.2.2.1, hint.2.2.2.2.2.2.2.1]
  have := one_add_alpha_ne_zero hG; field_simp [hb1_ne, hc3_ne]
/-- Cleared-denominator vertex count identity $(n - 1)(1 + \alpha) = d(1 + \alpha) +
d b (\beta - \alpha) + d b (\beta - \alpha) \frac{b_2}{c_3}$ when $D = 3$. -/
theorem card_sub_one_mul_one_add_alpha {d : ℕ} {b α β : ℝ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hCl : IsClassicalParameterArray 3 b α β arr) :
    ((Fintype.card V : ℝ) - 1) * (1 + α) = (d : ℝ) * (1 + α) + (d : ℝ) * b * (β - α) +
      (d : ℝ) * b * (β - α) * ((arr.bVal 2 : ℝ) / (arr.cVal 3 : ℝ)) := by
  have hG := hasClassicalParameters_iff.mpr ⟨d, arr, hDR, hCl⟩
  have hα1_ne : 1 + α ≠ 0 := one_add_alpha_ne_zero hG
  have hc3_ne : (arr.cVal 3 : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (hDR.cVal_pos (by omega) (by omega)))
  rw [card_eq_classicalDiam3 hDR hCl]; field_simp [hα1_ne, hc3_ne]; ring
/-- When `1 ≤ b` on a graph with classical parameters `(3, b, α, β)`, `0 < γ₁ < γ₂ < γ₃`. -/
theorem classicalGamma_lt_of_one_le {b α β : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : 1 ≤ b) :
    0 < classicalGamma1 b α β ∧ classicalGamma1 b α β < classicalGamma2 b α β ∧
      classicalGamma2 b α β < classicalGamma3 b α β := by
  obtain ⟨hpos, _, hlow, hhigh⟩ := classicalDiam3_param_bounds hG
  have hα : 0 ≤ α := hpos hb; have hβ : 1 ≤ β := hlow.trans hhigh
  simp only [classicalGamma1_apply, classicalGamma2_apply, classicalGamma3_apply]
  refine ⟨by nlinarith, ?_, ?_⟩
  · nlinarith [show (1 + b) * (1 + α + b * β) - (1 + α + b * α + b ^ 2 * β) = b * (β + 1) by ring]
  · nlinarith [show (1 + b + b ^ 2) * (1 + β) - (1 + b) * (1 + α + b * β) =
        (β - (1 + (1 + b) * α)) + 1 + b ^ 2 by ring]
/-- When `b ≤ -2` on a graph with classical parameters `(3, b, α, β)`, `0 < γ₂ < γ₃ < γ₁`. -/
theorem classicalGamma_lt_of_le_neg_two {b α β : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : b ≤ -2) :
    0 < classicalGamma2 b α β ∧ classicalGamma2 b α β < classicalGamma3 b α β ∧
      classicalGamma3 b α β < classicalGamma1 b α β := by
  obtain ⟨_, hneg, hlow, hhigh⟩ := classicalDiam3_param_bounds hG
  have hα : α < -1 := hneg hb; have hβ : 1 ≤ β := hlow.trans hhigh
  simp only [classicalGamma1_apply, classicalGamma2_apply, classicalGamma3_apply]
  refine ⟨mul_pos_of_neg_of_neg (by linarith) (by nlinarith), ?_, ?_⟩
  · nlinarith [show (1 + b + b ^ 2) * (1 + β) - (1 + b) * (1 + α + b * β) =
        (β - (1 + (1 + b) * α)) + 1 + b ^ 2 by ring]
  · have hid : 1 + α + b * α + b ^ 2 * β - (1 + b + b ^ 2) * (1 + β) =
        (-1 - b) * ((β - (1 + (1 + b) * α)) + 1 + b * (1 + α)) := by ring
    have hpos1 : 0 < b * (1 + α) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith [mul_pos (by linarith : 0 < -1 - b)
      (by linarith : 0 < (β - (1 + (1 + b) * α)) + 1 + b * (1 + α))]

end ParameterConstraints

/-! ### 3. Laplacian Spectrum Identification and Eigenvalue / Squared-Laplacian Bounds -/

section LaplacianSpectrumAndBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a distance-regular graph with classical parameters `(3, b, α, β)`, the Laplacian spectrum
finset equals `{0, γ₁, γ₂, γ₃}`. -/
theorem lapSpectrumFinset_eq_classicalGamma {b α β : ℝ} (hG : G.HasClassicalParameters 3 b α β) :
    G.lapSpectrumFinset =
      {0, classicalGamma1 b α β, classicalGamma2 b α β, classicalGamma3 b α β} := by
  have hb : b ≠ 0 := hG.b_ne_zero_of_two_le (by omega)
  have hadj := (hG.adjSpectrum_eq_image_of_two_le (by omega)).1
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hd : (d : ℝ) = (1 + b + b ^ 2) * β := (classicalDiam3_intersection_numbers hDR hCl).1
  have hθ : ∀ i : Fin 4, (d : ℝ) - classicalAdjEigenvalue 3 b α β i.val =
      ![0, classicalGamma1 b α β, classicalGamma2 b α β, classicalGamma3 b α β] i := by
    intro i; fin_cases i <;> dsimp
    · rw [classicalAdjEigenvalue_three_zero, classicalTheta0_apply, hd]; ring
    · rw [classicalAdjEigenvalue_three_one hb, classicalTheta1_apply, classicalGamma1_apply, hd]
      ring
    · rw [classicalAdjEigenvalue_three_two hb, classicalTheta2_apply, classicalGamma2_apply, hd]
      ring
    · rw [classicalAdjEigenvalue_three_three hb, classicalTheta3_apply, classicalGamma3_apply,
        hd]; ring
  ext μ; rw [hDR.isRegularOfDegree.mem_lapSpectrumFinset_iff, hadj]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · rw [show μ = (d : ℝ) - classicalAdjEigenvalue 3 b α β i.val by linarith, hθ i]
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨0, ?_⟩; have h := hθ 0; dsimp at h ⊢; linarith
    · refine ⟨1, ?_⟩; have h := hθ 1; dsimp at h ⊢; linarith
    · refine ⟨2, ?_⟩; have h := hθ 2; dsimp at h ⊢; linarith
    · refine ⟨3, ?_⟩; have h := hθ 3; dsimp at h ⊢; linarith

private lemma eq_of_quad_finset_eq_of_lt {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha0 : 0 < a₁) (ha12 : a₁ < a₂) (ha23 : a₂ < a₃)
    (hb0 : 0 < b₁) (hb12 : b₁ < b₂) (hb23 : b₂ < b₃)
    (hset : ({0, a₁, a₂, a₃} : Finset ℝ) = {0, b₁, b₂, b₃}) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  have hmem := Finset.ext_iff.mp hset
  have ha1_in : a₁ = 0 ∨ a₁ = b₁ ∨ a₁ = b₂ ∨ a₁ = b₃ := by simpa using (hmem a₁).mp (by simp)
  have hb1_in : b₁ = 0 ∨ b₁ = a₁ ∨ b₁ = a₂ ∨ b₁ = a₃ := by simpa using (hmem b₁).mpr (by simp)
  have h1 : a₁ = b₁ := by
    rcases ha1_in with rfl | rfl | rfl | rfl <;> rcases hb1_in with h | h | h | h <;> linarith
  have ha3_in : a₃ = 0 ∨ a₃ = b₁ ∨ a₃ = b₂ ∨ a₃ = b₃ := by simpa using (hmem a₃).mp (by simp)
  have hb3_in : b₃ = 0 ∨ b₃ = a₁ ∨ b₃ = a₂ ∨ b₃ = a₃ := by simpa using (hmem b₃).mpr (by simp)
  have h3 : a₃ = b₃ := by
    rcases ha3_in with rfl | rfl | rfl | rfl <;> rcases hb3_in with h | h | h | h <;> linarith
  have ha2_in : a₂ = 0 ∨ a₂ = b₁ ∨ a₂ = b₂ ∨ a₂ = b₃ := by simpa using (hmem a₂).mp (by simp)
  exact ⟨h1, by rcases ha2_in with rfl | rfl | rfl | rfl <;> linarith, h3⟩

/-- Identification of `0 < μ₁ < μ₂ < μ₃` with `(γ₁, γ₂, γ₃)` (`b ≥ 1`) or `(γ₂, γ₃, γ₁)`
(`b ≤ -2`). -/
theorem eq_classicalGamma_of_ordered_lapSpectrum {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) :
    (1 ≤ b → μ₁ = classicalGamma1 b α β ∧ μ₂ = classicalGamma2 b α β ∧
      μ₃ = classicalGamma3 b α β) ∧
    (b ≤ -2 → μ₁ = classicalGamma2 b α β ∧ μ₂ = classicalGamma3 b α β ∧
      μ₃ = classicalGamma1 b α β) := by
  have hgam := lapSpectrumFinset_eq_classicalGamma hG
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨hg0, hg12, hg23⟩ := classicalGamma_lt_of_one_le hG hb
    exact eq_of_quad_finset_eq_of_lt h01 h12 h23 hg0 hg12 hg23 (hspec.symm.trans hgam)
  · obtain ⟨hg0, hg23, hg31⟩ := classicalGamma_lt_of_le_neg_two hG hb
    have hperm : ({0, classicalGamma1 b α β, classicalGamma2 b α β,
        classicalGamma3 b α β} : Finset ℝ) =
        {0, classicalGamma2 b α β, classicalGamma3 b α β, classicalGamma1 b α β} := by
      ext x; simp; tauto
    exact eq_of_quad_finset_eq_of_lt h01 h12 h23 hg0 hg23 hg31
      (hspec.symm.trans (hgam.trans hperm))

/-- On a graph with classical parameters `(3, b, α, β)` and ordered nonzero Laplacian eigenvalues
`0 < μ₁ < μ₂ < μ₃`, one has `0 ≤ μ₁ + μ₂ - μ₃`. -/
theorem eigenvalue_sum_sub_nonneg_of_hasClassicalParameters_three {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) : 0 ≤ μ₁ + μ₂ - μ₃ := by
  obtain ⟨hpos_b, _, _, _⟩ := classicalDiam3_param_bounds hG
  have hβ : 1 ≤ β := one_le_beta_of_hasClassicalParameters_three hG
  obtain ⟨heq_pos, heq_neg⟩ := eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec
  rcases hG.one_le_or_le_neg_two_of_three_le le_rfl with hb | hb
  · obtain ⟨rfl, rfl, rfl⟩ := heq_pos hb
    rw [show classicalGamma1 b α β + classicalGamma2 b α β - classicalGamma3 b α β =
        2 * α * (1 + b) + (b ^ 2 - 1) * (β - 1) by
      simp only [classicalGamma1_apply, classicalGamma2_apply, classicalGamma3_apply]; ring]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hpos_b hb)) (by linarith))
      (mul_nonneg (by nlinarith [hb]) (by linarith))
  · obtain ⟨rfl, rfl, rfl⟩ := heq_neg hb
    rw [show classicalGamma2 b α β + classicalGamma3 b α β - classicalGamma1 b α β =
        (b + 1) ^ 2 * (β + 1) by
      simp only [classicalGamma1_apply, classicalGamma2_apply, classicalGamma3_apply]; ring]
    exact mul_nonneg (sq_nonneg (b + 1)) (by linarith)

private lemma lapMatrix_sq_of_adj_of_isDistanceRegular {d D : ℕ} {arr : IntersectionArray D}
    (hDR : G.IsDistanceRegular d D arr) {u v : V} (hadj : G.Adj u v) :
    ((G.lapMatrix ℝ) ^ 2) u v = -2 * (d : ℝ) + (arr.aVal d 1 : ℝ) := by
  rw [lapMatrix_sq_offDiag_of_regular hDR.isRegularOfDegree (G.ne_of_adj hadj)]
  have hsub : ∑ w ∈ (Finset.univ.erase u).erase v, G.adjMatrix ℝ u w * G.adjMatrix ℝ w v =
      ∑ w ∈ G.neighborSphereFinset u v 1, (1 : ℝ) := by
    rw [← Finset.sum_subset (s₁ := G.neighborSphereFinset u v 1)
      (s₂ := (Finset.univ.erase u).erase v)]
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [hDR.connected.mem_neighborSphereFinset_iff, dist_eq_one_iff_adj] at hw
      simp [hw.2, hw.1.symm]
    · intro w hw; rw [hDR.connected.mem_neighborSphereFinset_iff, dist_eq_one_iff_adj] at hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm,
        Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, Finset.mem_univ w⟩⟩
    · intro w _ hnot; rw [hDR.connected.mem_neighborSphereFinset_iff, dist_eq_one_iff_adj] at hnot
      by_cases huw : G.Adj u w
      · simp [huw, show ¬ G.Adj w v from fun h ↦ hnot ⟨h.symm, huw⟩]
      · simp [huw]
  rw [show G.adjMatrix ℝ u v = 1 by simp [hadj], hsub, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← G.neighborSphereCount_eq_card_neighborSphereFinset,
    hDR.aVal_spec (dist_eq_one_iff_adj.mpr hadj)]; ring

/-- For adjacent vertices `u` and `v` in a graph with classical parameters `(3, b, α, β)` and
ordered nonzero Laplacian eigenvalues `0 < μ₁ < μ₂ < μ₃`, `0 ≤ L²(u, v) - L(u, v) (μ₂ + μ₃)`. -/
theorem lapMatrix_sq_sub_mul_nonneg_of_adj_of_hasClassicalParameters_three {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (hadj : G.Adj u v) :
    0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μ₂ + μ₃) := by
  obtain ⟨hpos_b, hneg_b, _, hhigh⟩ := classicalDiam3_param_bounds hG
  obtain ⟨heq_pos, heq_neg⟩ := eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hint := classicalDiam3_intersection_numbers hDR hCl
  rw [lapMatrix_sq_of_adj_of_isDistanceRegular hDR hadj,
    lapMatrix_of_adj hDR.isRegularOfDegree hadj, hint.1, hint.2.2.2.2.2.2.2.2.2.2.1]
  rcases hG.one_le_or_le_neg_two_of_three_le le_rfl with hb | hb
  · obtain ⟨_, rfl, rfl⟩ := heq_pos hb
    rw [show -2 * ((1 + b + b ^ 2) * β) + (-1 + b * α + b ^ 2 * α + β) -
        -1 * (classicalGamma2 b α β + classicalGamma3 b α β) = (1 + b) ^ 2 * (1 + α) by
      simp only [classicalGamma2_apply, classicalGamma3_apply]; ring]
    exact mul_nonneg (sq_nonneg (1 + b)) (by linarith [hpos_b hb])
  · obtain ⟨_, rfl, rfl⟩ := heq_neg hb
    have hα : α < -1 := hneg_b hb
    rw [show -2 * ((1 + b + b ^ 2) * β) + (-1 + b * α + b ^ 2 * α + β) -
        -1 * (classicalGamma3 b α β + classicalGamma1 b α β) =
        (-b) * (β - (1 + (1 + b) * α)) + (1 + b) * (α + 1) + (b ^ 2 - b) by
      simp only [classicalGamma1_apply, classicalGamma3_apply]; ring]
    linarith [mul_nonneg (by linarith : 0 ≤ -b) (by linarith : 0 ≤ β - (1 + (1 + b) * α)),
      mul_pos_of_neg_of_neg (by linarith : 1 + b < 0) (by linarith : α + 1 < 0),
      show 0 ≤ b ^ 2 - b by nlinarith [hb]]
/-- For any distinct vertices `u ≠ v` in a graph with classical parameters `(3, b, α, β)` and
ordered nonzero Laplacian eigenvalues `0 < μ₁ < μ₂ < μ₃`, `0 ≤ L²(u, v) - L(u, v) (μ₂ + μ₃)`. -/
theorem lapMatrix_sq_sub_mul_nonneg_of_ne_of_hasClassicalParameters_three {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v) :
    0 ≤ ((G.lapMatrix ℝ) ^ 2) u v - G.lapMatrix ℝ u v * (μ₂ + μ₃) := by
  by_cases hadj : G.Adj u v
  · exact lapMatrix_sq_sub_mul_nonneg_of_adj_of_hasClassicalParameters_three
      hG h01 h12 h23 hspec hadj
  · obtain ⟨d, _, hDR, _⟩ := hasClassicalParameters_iff.mp hG
    exact lapMatrix_sq_sub_mul_nonneg_of_not_adj hDR.isRegularOfDegree huv hadj (μ₂ + μ₃)

end LaplacianSpectrumAndBounds

end Papers.arxiv_2505_04314
