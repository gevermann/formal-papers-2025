module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.FiniteGaussBorel
public import Papers.arxiv_2507_17694.GrlexMonomials
public import Papers.arxiv_2507_17694.JacobiPineiroMeasures
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Bivariate Jacobi–Piñeiro Study-Case Truncations, Factorizations, and Orthogonal Polynomials

This module formalizes the representative Jacobi–Piñeiro multiple, matrix, and mixed-type study
cases on `bivariateTriangle`, their explicit weight densities and moment matrices, nonsymmetric
Gauss–Borel (`LDU`) factorizations, explicit type-II and type-I bivariate polynomial families,
and exact biorthogonality identities over `closure bivariateTriangle` and `bivariateTriangle`,
proved under standard Lean axioms.

## Main declarations

* **Multiple non-mixed case (`q = 1, p = 2`)**: `jacobiPineiro_ex1_admissible`,
  `jacobiPineiro_ex1_density_eq`, `jacobiPineiro_ex1_momentBlock_col0`,
  `jacobiPineiro_ex1_momentBlock_col1`, `jacobiPineiro_ex1_prose_param_swap_erratum`,
  `jacobiPineiroEx1Moment10`, `jacobiPineiroEx1RatM10`, `jacobiPineiroEx1Moment10_eq_ratCast`,
  `isGaussBorel_jacobiPineiroEx1RatM10`, `isGaussBorel_jacobiPineiroEx1Moment10`,
  `jacobiPineiroEx1PolyB10`, `jacobiPineiroEx1PolyA10`, `jacobiPineiroEx1PolyB10_explicit`,
  `jacobiPineiroEx1PolyA10_explicit_row0`, `jacobiPineiroEx1PolyA10_explicit_row1`,
  `jacobiPineiroEx1_biorthogonality_closure`, and `jacobiPineiroEx1_biorthogonality`.
* **Matrix and mixed-type cases (`q = 2, p = 2` and `q = 2, p = 3`)**:
  `jacobiPineiro_mixedType_admissible`, `jacobiPineiro_mixedType_density_eq`,
  `jacobiPineiro_matrixCase_example_admissible`, `jacobiPineiro_matrixCase_density_eq`,
  `jacobiPineiro_matrixCase_momentBlock_zero_zero`,
  `isGaussBorel_jacobiPineiro_matrixCase_momentBlock_zero_zero`, `jacobiPineiroEx2PolyB00`,
  `jacobiPineiroEx2PolyA00`, `jacobiPineiroEx2_biorthogonality_zero_zero_closure`, and
  `jacobiPineiro_param_nonint_diff_erratum`.

## Formalization Notes

* In Section 6 (`arXiv:2507.17694v2`), the `q = 1, p = 2` prose list swaps `β^p` and `γ^p` as
  `β₁^p = 1, β₂^p = 0, γ₁^p = 1/2, γ₂^p = 1`, whereas the displayed measure
  `[y √(1 - x - y), 1 - x - y] dx dy` and all entries of `M^{[10]}`, `(S⁻¹)^{[10]}`,
  `(H S̄⁻ᵀ)^{[10]}`, `(B(x))^{[10]}`, and `(A(x))^{[10]}` use `γp = ![1, 0], βp = ![1/2, 1]`
  (`jacobiPineiro_ex1_prose_param_swap_erratum`).
* In Section 6 (`arXiv:2507.17694v2`), the prose asserts that the study-case parameters satisfy
  `γᵢʳ - γⱼʳ ∉ ℤ` and `βᵢʳ - βⱼʳ ∉ ℤ` for `r ∈ {p, q}`. This fails trivially along the diagonal
  `i = j` (`0 ∈ ℤ`) and also fails for distinct indices `0 ≠ 1` in Example 1 (displayed
  `γp 0 - γp 1 = 1 ∈ ℤ` and prose-swapped `βp 0 - βp 1 = 1 ∈ ℤ`) and Example 2
  (`βq 0 - βq 1 = -1 ∈ ℤ`) (`jacobiPineiro_param_nonint_diff_erratum`).
-/

public section

open MeasureTheory Set
open scoped Matrix Real

namespace Papers.arxiv_2507_17694

/-! ### 1. Finite-Index Prefix Helpers and Study-Case Weight Densities -/

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩; fin_cases i; exacts [h0, h1, h2]

private lemma forall_fin_ten {P : Fin 10 → Prop} :
    (∀ i : Fin 10, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ i ↦ ?_⟩
  fin_cases i; exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private lemma sum_fin_ten {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    (∑ k : Fin 10, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _; abel

private lemma grlexEquiv_symm_fin10 (k : Fin 10) :
    (grlexEquiv.symm k.1).1 =
      ![(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)] k := by
  have h2 : triNum 2 = 3 := by rw [triNum_succ 1, triNum_one]
  have h3 : triNum 3 = 6 := by rw [triNum_succ 2, h2]
  (revert k; rw [forall_fin_ten]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [Matrix.cons_val, Fin.val_zero, Fin.val_one]
     refine (grlexRel_iff_grlexEquiv_symm _ _ _).mp ⟨by omega, ?_⟩
     simp only [triNum_zero, triNum_one, h2, h3])) <;> omega

private lemma grlexEquiv_symm_div2_fin10 (c : Fin 10) :
    (grlexEquiv.symm (c.1 / 2)).1 =
      ![(0, 0), (0, 0), (1, 0), (1, 0), (1, 1), (1, 1), (2, 0), (2, 0), (2, 1), (2, 1)] c := by
  have h2 : triNum 2 = 3 := by rw [triNum_succ 1, triNum_one]
  (revert c; rw [forall_fin_ten]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [Matrix.cons_val, Fin.val_zero, Fin.val_one]
     refine (grlexRel_iff_grlexEquiv_symm _ _ _).mp ⟨by omega, ?_⟩
     simp only [triNum_zero, triNum_one, h2])) <;> omega

private lemma mod2_fin10 (c : Fin 10) :
    (⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1] c := by
  revert c; rw [forall_fin_ten]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma real_gamma_one_half_eq : Real.Gamma (1 / 2) = √Real.pi := by
  simpa using Real.Gamma_nat_add_half_eq_factorial 0

private lemma real_pi_gt_three : (3 : ℝ) < Real.pi := by
  have hlt : Real.sin (Real.pi / 6) < Real.pi / 6 :=
    Real.sin_lt (div_pos Real.pi_pos (by norm_num))
  rw [Real.sin_pi_div_six] at hlt; linarith

/-- Admissibility and strict `(0, 0)` moment positivity for `q = 1, p = 2` (`γp = ![1, 0]`,
`βp = ![1 / 2, 1]`). -/
theorem jacobiPineiro_ex1_admissible :
    (-1 : ℝ) < 0 ∧
      (∀ (b : Fin 1) (a : Fin 2), -1 < (![(0 : ℝ)] b) + (![(1 : ℝ), 0] a)) ∧
      (∀ (b : Fin 1) (a : Fin 2), -1 < (![(0 : ℝ)] b) + (![(1 / 2 : ℝ), 1] a)) ∧
      (∀ (b : Fin 1) (a : Fin 2),
        0 < jacobiPineiroMomentBlock 0 ![0] ![0] ![1, 0] ![1 / 2, 1] 0 0 b a) := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hγ : ∀ (b : Fin 1) (a : Fin 2), -1 < (![(0 : ℝ)] b) + (![(1 : ℝ), 0] a) :=
    Fin.forall_fin_one.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hβ : ∀ (b : Fin 1) (a : Fin 2), -1 < (![(0 : ℝ)] b) + (![(1 / 2 : ℝ), 1] a) :=
    Fin.forall_fin_one.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  exact ⟨hα, hγ, hβ, fun b a ↦ jacobiPineiroMomentBlock_pos hα hγ hβ 0 0 b a⟩

/-- Explicit `1 × 2` Jacobi–Piñeiro density `[y √(1 - x - y), 1 - x - y]` on `bivariateTriangle`
for `α = 0`, `γq = ![0]`, `βq = ![0]`, `γp = ![1, 0]`, and `βp = ![1 / 2, 1]`. -/
theorem jacobiPineiro_ex1_density_eq {x : ℝ × ℝ} (hx : x ∈ bivariateTriangle) :
    jacobiPineiroDensity 0 ![0] ![0] ![1, 0] ![1 / 2, 1] x =
      Matrix.of ![![x.2 * √(1 - x.1 - x.2), 1 - x.1 - x.2]] := by
  refine Matrix.ext (Fin.forall_fin_one.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)) <;>
    (rw [jacobiPineiroDensity_apply_of_mem 0 ![0] ![0] ![1, 0] ![1 / 2, 1] hx, Matrix.of_apply]
     simp [Real.rpow_zero, Real.rpow_one, Real.sqrt_eq_rpow])

/-- Closed-form factorial formula for column `a = 0` of `jacobiPineiroMomentBlock`
(`q = 1, p = 2`). -/
theorem jacobiPineiro_ex1_momentBlock_col0 (i j : ℕ) :
    jacobiPineiroMomentBlock 0 ![0] ![0] ![1, 0] ![1 / 2, 1] i j 0 0 =
      (i.factorial : ℝ) * ((j + 1).factorial : ℝ) * 4 ^ (i + j + 4) *
        ((i + j + 4).factorial : ℝ) / (2 * ((2 * (i + j + 4)).factorial : ℝ)) := by
  have hπ : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [jacobiPineiroMomentBlock_apply_eq_gamma jacobiPineiro_ex1_admissible.1
    jacobiPineiro_ex1_admissible.2.1 jacobiPineiro_ex1_admissible.2.2.1 i j 0 0]
  simp only [Matrix.cons_val_zero]
  rw [show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 0 + 1 + 0 + 1 / 2 + 3 =
      ((i + j + 4 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
    show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
    show (j : ℝ) + 0 + 1 + 1 = ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    show (0 : ℝ) + 1 / 2 + 1 = ((1 : ℕ) : ℝ) + 1 / 2 by norm_num,
    Real.Gamma_nat_eq_factorial i, Real.Gamma_nat_eq_factorial (j + 1),
    Real.Gamma_nat_add_half_eq_factorial 1, Real.Gamma_nat_add_half_eq_factorial (i + j + 4)]
  field_simp [hπ]; norm_num

/-- Closed-form factorial formula for column `a = 1` of `jacobiPineiroMomentBlock`
(`q = 1, p = 2`). -/
theorem jacobiPineiro_ex1_momentBlock_col1 (i j : ℕ) :
    jacobiPineiroMomentBlock 0 ![0] ![0] ![1, 0] ![1 / 2, 1] i j 0 1 =
      (i.factorial : ℝ) * (j.factorial : ℝ) / ((i + j + 3).factorial : ℝ) := by
  rw [jacobiPineiroMomentBlock_apply_eq_gamma jacobiPineiro_ex1_admissible.1
    jacobiPineiro_ex1_admissible.2.1 jacobiPineiro_ex1_admissible.2.2.1 i j 0 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (0 : ℝ) + (i : ℝ) + (j : ℝ) + 0 + 0 + 0 + 1 + 3 =
      ((i + j + 3 : ℕ) : ℝ) + 1 by push_cast; ring,
    show (0 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 1 by ring,
    show (j : ℝ) + 0 + 0 + 1 = (j : ℝ) + 1 by ring,
    show (0 : ℝ) + 1 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial i, Real.Gamma_nat_eq_factorial j,
    Real.Gamma_nat_eq_factorial 1, Real.Gamma_nat_eq_factorial (i + j + 3)]
  norm_num

/-- Parameter-swap erratum verification for `q = 1, p = 2`: under `γp = ![1 / 2, 1]` and
`βp = ![1, 0]`, the density is `[√y (1 - x - y), y]` and the `(0, 1)` (`y`) moment block is
`[8 / 315, 1 / 12] ≠ [32 / 945, 1 / 24]`. -/
theorem jacobiPineiro_ex1_prose_param_swap_erratum :
    (∀ x ∈ bivariateTriangle,
      jacobiPineiroDensity 0 ![0] ![0] ![1 / 2, 1] ![1, 0] x =
        Matrix.of ![![√x.2 * (1 - x.1 - x.2), x.2]]) ∧
      jacobiPineiroMomentBlock 0 ![0] ![0] ![1 / 2, 1] ![1, 0] 0 1 =
        Matrix.of ![![(8 / 315 : ℝ), 1 / 12]] ∧
      jacobiPineiroMomentBlock 0 ![0] ![0] ![1, 0] ![1 / 2, 1] 0 1 =
        Matrix.of ![![(32 / 945 : ℝ), 1 / 24]] ∧
      Matrix.of ![![(8 / 315 : ℝ), 1 / 12]] ≠ Matrix.of ![![(32 / 945 : ℝ), 1 / 24]] := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hγ : ∀ (b : Fin 1) (a : Fin 2), -1 < (![(0 : ℝ)] b) + (![(1 / 2 : ℝ), 1] a) :=
    Fin.forall_fin_one.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hβ : ∀ (b : Fin 1) (a : Fin 2), -1 < (![(0 : ℝ)] b) + (![(1 : ℝ), 0] a) :=
    Fin.forall_fin_one.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hπ : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  refine ⟨fun x hx ↦ ?_, ?_, ?_, fun hEq ↦ ?_⟩
  · refine Matrix.ext (Fin.forall_fin_one.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)) <;>
      (rw [jacobiPineiroDensity_apply_of_mem 0 ![0] ![0] ![1 / 2, 1] ![1, 0] hx,
        Matrix.of_apply]
       simp [Real.rpow_zero, Real.rpow_one, Real.sqrt_eq_rpow])
  · refine Matrix.ext (Fin.forall_fin_one.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
    · rw [jacobiPineiroMomentBlock_apply_eq_gamma hα hγ hβ 0 1 0 0, Matrix.of_apply]
      simp only [Matrix.cons_val_zero, Nat.cast_zero, Nat.cast_one]
      rw [show (0 : ℝ) + 0 + 1 + 0 + 1 / 2 + 0 + 1 + 3 = (5 : ℕ) + 1 / 2 by norm_num,
        show (0 : ℝ) + 0 + 1 = 1 by norm_num,
        show (1 : ℝ) + 0 + 1 / 2 + 1 = (2 : ℕ) + 1 / 2 by norm_num,
        show (0 : ℝ) + 1 + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_one,
        Real.Gamma_nat_eq_factorial 1, Real.Gamma_nat_add_half_eq_factorial 2,
        Real.Gamma_nat_add_half_eq_factorial 5]
      field_simp [hπ]; norm_num
    · rw [jacobiPineiroMomentBlock_apply_eq_gamma hα hγ hβ 0 1 0 1, Matrix.of_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one]
      rw [show (0 : ℝ) + 0 + 1 + 0 + 1 + 0 + 0 + 3 = (4 : ℕ) + 1 by norm_num,
        show (0 : ℝ) + 0 + 1 = 1 by norm_num,
        show (1 : ℝ) + 0 + 1 + 1 = (2 : ℕ) + 1 by norm_num,
        Real.Gamma_one, Real.Gamma_nat_eq_factorial 2, Real.Gamma_nat_eq_factorial 4]
      norm_num
  · refine Matrix.ext (Fin.forall_fin_one.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
    · rw [jacobiPineiro_ex1_momentBlock_col0, Matrix.of_apply]; norm_num
    · rw [jacobiPineiro_ex1_momentBlock_col1, Matrix.of_apply]; norm_num
  · have h00 := congr_fun₂ hEq 0 0
    simp only [Matrix.of_apply, Matrix.cons_val_zero] at h00; norm_num at h00

/-- Admissibility and strict `(0, 0)` moment positivity for the `q = 2, p = 3` mixed-type case. -/
theorem jacobiPineiro_mixedType_admissible :
    (-1 : ℝ) < 0 ∧
      (∀ (b : Fin 2) (a : Fin 3), -1 < (![(1 / 2 : ℝ), 0] b) + (![(0 : ℝ), 1 / 4, 1 / 2] a)) ∧
      (∀ (b : Fin 2) (a : Fin 3), -1 < (![(1 : ℝ), 1 / 2] b) + (![(0 : ℝ), 3 / 2, 1 / 4] a)) ∧
      (∀ (b : Fin 2) (a : Fin 3),
        0 < jacobiPineiroMomentBlock 0 ![1 / 2, 0] ![1, 1 / 2]
          ![0, 1 / 4, 1 / 2] ![0, 3 / 2, 1 / 4] 0 0 b a) := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hγ : ∀ (b : Fin 2) (a : Fin 3),
      -1 < (![(1 / 2 : ℝ), 0] b) + (![(0 : ℝ), 1 / 4, 1 / 2] a) :=
    Fin.forall_fin_two.mpr ⟨forall_fin_three.mpr ⟨by norm_num, by norm_num, by norm_num⟩,
      forall_fin_three.mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
  have hβ : ∀ (b : Fin 2) (a : Fin 3),
      -1 < (![(1 : ℝ), 1 / 2] b) + (![(0 : ℝ), 3 / 2, 1 / 4] a) :=
    Fin.forall_fin_two.mpr ⟨forall_fin_three.mpr ⟨by norm_num, by norm_num, by norm_num⟩,
      forall_fin_three.mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
  exact ⟨hα, hγ, hβ, fun b a ↦ jacobiPineiroMomentBlock_pos hα hγ hβ 0 0 b a⟩

/-- Explicit `2 × 3` Jacobi–Piñeiro density on `bivariateTriangle` for the `q = 2, p = 3`
mixed-type study case. -/
theorem jacobiPineiro_mixedType_density_eq {x : ℝ × ℝ} (hx : x ∈ bivariateTriangle) :
    jacobiPineiroDensity 0 ![1 / 2, 0] ![1, 1 / 2] ![0, 1 / 4, 1 / 2] ![0, 3 / 2, 1 / 4] x =
      Matrix.of
        ![![√x.2 * (1 - x.1 - x.2), x.2 ^ (3 / 4 : ℝ) * (1 - x.1 - x.2) ^ (5 / 2 : ℝ),
            x.2 * (1 - x.1 - x.2) ^ (5 / 4 : ℝ)],
          ![√(1 - x.1 - x.2), x.2 ^ (1 / 4 : ℝ) * (1 - x.1 - x.2) ^ (2 : ℕ),
            √x.2 * (1 - x.1 - x.2) ^ (3 / 4 : ℝ)]] := by
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨forall_fin_three.mpr ⟨?_, ?_, ?_⟩,
    forall_fin_three.mpr ⟨?_, ?_, ?_⟩⟩) <;>
    (rw [jacobiPineiroDensity_apply_of_mem 0 ![1 / 2, 0] ![1, 1 / 2]
        ![0, 1 / 4, 1 / 2] ![0, 3 / 2, 1 / 4] hx, Matrix.of_apply]
     dsimp only [Matrix.cons_val]; rw [Real.rpow_zero, one_mul]
     simp only [Real.sqrt_eq_rpow, ← Real.rpow_natCast]; norm_num)

/-! ### 2. Example 1 (`q = 1, p = 2`) Truncated `10 × 10` Moment Matrix `M^{[10]}` -/

/-- The `10 × 10` truncated Jacobi–Piñeiro moment matrix `M^{[10]}` (`q = 1, p = 2, n = 5`),
defined via Jordan-decomposition integrals over `closure bivariateTriangle`. -/
noncomputable def jacobiPineiroEx1Moment10 : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun r c ↦
    let pr := (grlexEquiv.symm r.1).1
    let pc := (grlexEquiv.symm (c.1 / 2)).1
    let μ := jacobiPineiroSignedMeasureMatrix 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
      jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
      jacobiPineiro_ex1_admissible.2.2.1 0 ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
    (∫ x in closure bivariateTriangle,
        (x.1 ^ (pr.1 - pr.2) * x.2 ^ pr.2) * (x.1 ^ (pc.1 - pc.2) * x.2 ^ pc.2)
        ∂μ.toJordanDecomposition.posPart) -
      (∫ x in closure bivariateTriangle,
        (x.1 ^ (pr.1 - pr.2) * x.2 ^ pr.2) * (x.1 ^ (pc.1 - pc.2) * x.2 ^ pc.2)
        ∂μ.toJordanDecomposition.negPart)

/-- Unfolded matrix definition of `jacobiPineiroEx1Moment10`. -/
theorem jacobiPineiroEx1Moment10_def :
    jacobiPineiroEx1Moment10 = Matrix.of fun r c ↦
      let pr := (grlexEquiv.symm r.1).1
      let pc := (grlexEquiv.symm (c.1 / 2)).1
      let μ := jacobiPineiroSignedMeasureMatrix 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
        jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
        jacobiPineiro_ex1_admissible.2.2.1 0 ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
      (∫ x in closure bivariateTriangle,
          (x.1 ^ (pr.1 - pr.2) * x.2 ^ pr.2) * (x.1 ^ (pc.1 - pc.2) * x.2 ^ pc.2)
          ∂μ.toJordanDecomposition.posPart) -
        (∫ x in closure bivariateTriangle,
          (x.1 ^ (pr.1 - pr.2) * x.2 ^ pr.2) * (x.1 ^ (pc.1 - pc.2) * x.2 ^ pc.2)
          ∂μ.toJordanDecomposition.negPart) := by rfl

/-- Entrywise formula for `jacobiPineiroEx1Moment10`. -/
@[simp, grind =]
theorem jacobiPineiroEx1Moment10_apply (r c : Fin 10) :
    jacobiPineiroEx1Moment10 r c =
      let pr := (grlexEquiv.symm r.1).1
      let pc := (grlexEquiv.symm (c.1 / 2)).1
      let μ := jacobiPineiroSignedMeasureMatrix 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
        jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
        jacobiPineiro_ex1_admissible.2.2.1 0 ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
      (∫ x in closure bivariateTriangle,
          (x.1 ^ (pr.1 - pr.2) * x.2 ^ pr.2) * (x.1 ^ (pc.1 - pc.2) * x.2 ^ pc.2)
          ∂μ.toJordanDecomposition.posPart) -
        (∫ x in closure bivariateTriangle,
          (x.1 ^ (pr.1 - pr.2) * x.2 ^ pr.2) * (x.1 ^ (pc.1 - pc.2) * x.2 ^ pc.2)
          ∂μ.toJordanDecomposition.negPart) := by rfl

/-- Entrywise identification of `jacobiPineiroEx1Moment10` with `jacobiPineiroMomentBlock`. -/
theorem jacobiPineiroEx1Moment10_apply_eq_momentBlock (r c : Fin 10) :
    jacobiPineiroEx1Moment10 r c =
      jacobiPineiroMomentBlock 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
        (((grlexEquiv.symm r.1).1.1 - (grlexEquiv.symm r.1).1.2) +
          ((grlexEquiv.symm (c.1 / 2)).1.1 - (grlexEquiv.symm (c.1 / 2)).1.2))
        ((grlexEquiv.symm r.1).1.2 + (grlexEquiv.symm (c.1 / 2)).1.2)
        0 ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩ := by
  let pr := (grlexEquiv.symm r.1).1
  let pc := (grlexEquiv.symm (c.1 / 2)).1
  have hfun : (fun x : ℝ × ℝ ↦ (x.1 ^ (pr.1 - pr.2) * x.2 ^ pr.2) *
        (x.1 ^ (pc.1 - pc.2) * x.2 ^ pc.2)) =
      fun x : ℝ × ℝ ↦ x.1 ^ ((pr.1 - pr.2) + (pc.1 - pc.2)) * x.2 ^ (pr.2 + pc.2) := by
    ext x; rw [pow_add, pow_add]; ring
  rw [jacobiPineiroEx1Moment10_apply]; dsimp only
  rw [hfun, integral_closure_monomial_jacobiPineiroSignedMeasureMatrix]

/-- Representation of `jacobiPineiroEx1Moment10` via `monomialMatrixEval` over
`closure bivariateTriangle`. -/
theorem jacobiPineiroEx1Moment10_eq_monomialMatrixEval_integral :
    jacobiPineiroEx1Moment10 =
      Matrix.of fun r c : Fin 10 ↦
        ∑ a : Fin 2,
          ((∫ x in closure bivariateTriangle,
              monomialMatrixEval 1 x r.1 0 * monomialMatrixEval 2 x c.1 a
              ∂(jacobiPineiroSignedMeasureMatrix 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
                jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
                jacobiPineiro_ex1_admissible.2.2.1 0 a).toJordanDecomposition.posPart) -
            (∫ x in closure bivariateTriangle,
              monomialMatrixEval 1 x r.1 0 * monomialMatrixEval 2 x c.1 a
              ∂(jacobiPineiroSignedMeasureMatrix 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
                jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
                jacobiPineiro_ex1_admissible.2.2.1 0 a).toJordanDecomposition.negPart)) := by
  refine Matrix.ext fun r c ↦ ?_
  let ac : Fin 2 := ⟨c.1 % 2, Nat.mod_lt _ (by omega)⟩
  rw [Matrix.of_apply, Finset.sum_eq_single ac]
  · rw [jacobiPineiroEx1Moment10_apply]; dsimp only
    have hfun : (fun x : ℝ × ℝ ↦ monomialMatrixEval 1 x r.1 0 * monomialMatrixEval 2 x c.1 ac) =
        fun x : ℝ × ℝ ↦
          (x.1 ^ ((grlexEquiv.symm r.1).1.1 - (grlexEquiv.symm r.1).1.2) *
              x.2 ^ (grlexEquiv.symm r.1).1.2) *
            (x.1 ^ ((grlexEquiv.symm (c.1 / 2)).1.1 - (grlexEquiv.symm (c.1 / 2)).1.2) *
              x.2 ^ (grlexEquiv.symm (c.1 / 2)).1.2) := by
      ext x; rw [monomialMatrixEval_apply, monomialMatrixEval_apply,
        monomialMatrix_apply, monomialMatrix_apply]; simp [Nat.mod_one, ac]
    rw [hfun]
  · intro a _ hne
    have hmod : c.1 % 2 ≠ (a : ℕ) := fun hEq ↦ hne (Fin.ext hEq.symm)
    have hzero (x : ℝ × ℝ) : monomialMatrixEval 1 x r.1 0 * monomialMatrixEval 2 x c.1 a = 0 := by
      rw [monomialMatrixEval_apply 2, monomialMatrix_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hmod h)), map_zero, mul_zero]
    simp_rw [hzero]; simp
  · exact fun hac ↦ False.elim (hac (Finset.mem_univ ac))

/-- Entry table of the `10 × 10` rational moment matrix `M^{[10]}` (`q = 1, p = 2`). -/
abbrev jacobiPineiroEx1RatM10Entries : Fin 10 → Fin 10 → ℚ :=
  ![![8 / 105, 1 / 6, 16 / 945, 1 / 24, 32 / 945,
      1 / 24, 64 / 10395, 1 / 60, 64 / 10395, 1 / 120],
    ![16 / 945, 1 / 24, 64 / 10395, 1 / 60, 64 / 10395,
      1 / 120, 128 / 45045, 1 / 120, 256 / 135135, 1 / 360],
    ![32 / 945, 1 / 24, 64 / 10395, 1 / 120, 64 / 3465,
      1 / 60, 256 / 135135, 1 / 360, 128 / 45045, 1 / 360],
    ![64 / 10395, 1 / 60, 128 / 45045, 1 / 120, 256 / 135135,
      1 / 360, 1024 / 675675, 1 / 210, 512 / 675675, 1 / 840],
    ![64 / 10395, 1 / 120, 256 / 135135, 1 / 360, 128 / 45045,
      1 / 360, 512 / 675675, 1 / 840, 512 / 675675, 1 / 1260],
    ![64 / 3465, 1 / 60, 128 / 45045, 1 / 360, 512 / 45045,
      1 / 120, 512 / 675675, 1 / 1260, 1024 / 675675, 1 / 840],
    ![128 / 45045, 1 / 120, 1024 / 675675, 1 / 210, 512 / 675675,
      1 / 840, 2048 / 2297295, 1 / 336, 4096 / 11486475, 1 / 1680],
    ![256 / 135135, 1 / 360, 512 / 675675, 1 / 840, 512 / 675675,
      1 / 1260, 4096 / 11486475, 1 / 1680, 1024 / 3828825, 1 / 3360],
    ![128 / 45045, 1 / 360, 512 / 675675, 1 / 1260, 1024 / 675675,
      1 / 840, 1024 / 3828825, 1 / 3360, 4096 / 11486475, 1 / 3360],
    ![512 / 45045, 1 / 120, 1024 / 675675, 1 / 840, 1024 / 135135,
      1 / 210, 4096 / 11486475, 1 / 3360, 2048 / 2297295, 1 / 1680]]

/-- Explicit rational `10 × 10` moment matrix `M^{[10]}` (`q = 1, p = 2`). -/
def jacobiPineiroEx1RatM10 : Matrix (Fin 10) (Fin 10) ℚ := Matrix.of jacobiPineiroEx1RatM10Entries

/-- Unfolded matrix definition of `jacobiPineiroEx1RatM10`. -/
theorem jacobiPineiroEx1RatM10_def :
    jacobiPineiroEx1RatM10 = Matrix.of jacobiPineiroEx1RatM10Entries := by rfl

/-- Entrywise lookup formula for `jacobiPineiroEx1RatM10`. -/
@[simp, grind =]
theorem jacobiPineiroEx1RatM10_apply (r c : Fin 10) :
    jacobiPineiroEx1RatM10 r c = jacobiPineiroEx1RatM10Entries r c := by rfl

/-- Exact evaluation of all 100 entries of `jacobiPineiroEx1Moment10` as `jacobiPineiroEx1RatM10`
cast to `ℝ`. -/
theorem jacobiPineiroEx1Moment10_eq_ratCast :
    jacobiPineiroEx1Moment10 = jacobiPineiroEx1RatM10.map Rat.cast := by
  refine Matrix.ext (forall_fin_ten.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
    (rw [forall_fin_ten]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [jacobiPineiroEx1Moment10_apply_eq_momentBlock, grlexEquiv_symm_fin10,
         grlexEquiv_symm_div2_fin10, mod2_fin10, Matrix.map_apply, jacobiPineiroEx1RatM10_apply]
       dsimp only [Matrix.cons_val]
       (first | rw [jacobiPineiro_ex1_momentBlock_col0] | rw [jacobiPineiro_ex1_momentBlock_col1])
       norm_num))

/-! ### 3. Example 1 Gauss–Borel (`LDU`) Factorization of `M^{[10]}` -/

/-- Entry table of `(S⁻¹)^{[10]}` over `ℚ` (`q = 1, p = 2`). -/
abbrev jacobiPineiroEx1RatL10Entries : Fin 10 → Fin 10 → ℚ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2 / 9, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4 / 9, -7, 1, 0, 0, 0, 0, 0, 0, 0],
    ![8 / 99, 38 / 55, -42 / 3575, 1, 0, 0, 0, 0, 0, 0],
    ![8 / 99, -61 / 55, 739 / 3575, -254 / 87, 1, 0, 0, 0, 0, 0],
    ![8 / 33, -282 / 55, 2558 / 3575, 217 / 87, -48 / 5, 1, 0, 0, 0, 0],
    ![16 / 429, 327 / 715, -49 / 3575, 235 / 203, -1 / 175, -1 / 1820, 1, 0, 0, 0],
    ![32 / 1287, -211 / 715, 727 / 10725, -872 / 609, 281 / 525,
      11 / 5460, -1367 / 1011, 1, 0, 0],
    ![16 / 429, -531 / 715, 1327 / 10725, -249 / 203, -389 / 525,
      751 / 5460, 2753 / 1011, 375 / 212, 1, 0],
    ![64 / 429, -2553 / 715, 1751 / 3575, 610 / 203, -2011 / 175,
      317 / 260, 1777 / 337, 11367 / 1060, 451 / 435, 1]]

/-- Explicit unit-lower-triangular factor `(S⁻¹)^{[10]}` of `M^{[10]}` over `ℚ`. -/
def jacobiPineiroEx1RatL10 : Matrix (Fin 10) (Fin 10) ℚ := Matrix.of jacobiPineiroEx1RatL10Entries

/-- Unfolded matrix definition of `jacobiPineiroEx1RatL10`. -/
theorem jacobiPineiroEx1RatL10_def :
    jacobiPineiroEx1RatL10 = Matrix.of jacobiPineiroEx1RatL10Entries := by rfl

/-- Entrywise lookup formula for `jacobiPineiroEx1RatL10`. -/
@[simp, grind =]
theorem jacobiPineiroEx1RatL10_apply (r c : Fin 10) :
    jacobiPineiroEx1RatL10 r c = jacobiPineiroEx1RatL10Entries r c := by rfl

/-- Diagonal pivot vector `H^{[10]}` of `M^{[10]}` over `ℚ`. -/
def jacobiPineiroEx1RatH10 : Fin 10 → ℚ :=
  ![8 / 105, 1 / 216, 32 / 2079, 29 / 85800, -64 / 1306305,
    -1 / 1350, -43136 / 5226346125, -53 / 3566808, 3712 / 338212875, 61 / 2192400]

/-- Unfolded vector definition of `jacobiPineiroEx1RatH10`. -/
theorem jacobiPineiroEx1RatH10_def :
    jacobiPineiroEx1RatH10 =
      ![8 / 105, 1 / 216, 32 / 2079, 29 / 85800, -64 / 1306305,
        -1 / 1350, -43136 / 5226346125, -53 / 3566808, 3712 / 338212875, 61 / 2192400] := by rfl

/-- Component lookup formula for `jacobiPineiroEx1RatH10`. -/
@[simp, grind =]
theorem jacobiPineiroEx1RatH10_apply (k : Fin 10) :
    jacobiPineiroEx1RatH10 k =
      ![8 / 105, 1 / 216, 32 / 2079, 29 / 85800, -64 / 1306305,
        -1 / 1350, -43136 / 5226346125, -53 / 3566808, 3712 / 338212875, 61 / 2192400] k := by rfl

/-- Entry table of `(H S̄⁻ᵀ)^{[10]}` over `ℚ` (`q = 1, p = 2`). -/
abbrev jacobiPineiroEx1RatHS10Entries : Fin 10 → Fin 10 → ℚ :=
  ![![8 / 105, 1 / 6, 16 / 945, 1 / 24, 32 / 945,
      1 / 24, 64 / 10395, 1 / 60, 64 / 10395, 1 / 120],
    ![0, 1 / 216, 32 / 13365, 1 / 135, -128 / 93555,
      -1 / 1080, 256 / 173745, 1 / 216, 128 / 243243, 1 / 1080],
    ![0, 0, 32 / 2079, 1 / 24, -64 / 10395, -1 / 120, 256 / 27027, 1 / 36, 512 / 135135, 1 / 180],
    ![0, 0, 0, 29 / 85800, 128 / 4129125,
      -61 / 1287000, 512 / 4601025, 163 / 300300, -9472 / 161035875, -47 / 819000],
    ![0, 0, 0, 0, -64 / 1306305,
      -1 / 31320, 1024 / 3918915, 1 / 1218, -2176 / 19594575, -37 / 219240],
    ![0, 0, 0, 0, 0, -1 / 1350, 512 / 225225, 1 / 140, -1024 / 1126125, -29 / 18900],
    ![0, 0, 0, 0, 0, 0, -43136 / 5226346125, -1 / 573300, 27136 / 5226346125, 1 / 573300],
    ![0, 0, 0, 0, 0, 0, 0, -53 / 3566808, -420352 / 135482972625, 1 / 1455840],
    ![0, 0, 0, 0, 0, 0, 0, 0, 3712 / 338212875, -1 / 305280],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 61 / 2192400]]

/-- Displayed upper-triangular factor `(H S̄⁻ᵀ)^{[10]}` of `M^{[10]}` over `ℚ`. -/
def jacobiPineiroEx1RatHS10 : Matrix (Fin 10) (Fin 10) ℚ :=
  Matrix.of jacobiPineiroEx1RatHS10Entries

/-- Unfolded matrix definition of `jacobiPineiroEx1RatHS10`. -/
theorem jacobiPineiroEx1RatHS10_def :
    jacobiPineiroEx1RatHS10 = Matrix.of jacobiPineiroEx1RatHS10Entries := by rfl

/-- Entrywise lookup formula for `jacobiPineiroEx1RatHS10`. -/
@[simp, grind =]
theorem jacobiPineiroEx1RatHS10_apply (r c : Fin 10) :
    jacobiPineiroEx1RatHS10 r c = jacobiPineiroEx1RatHS10Entries r c := by rfl

/-- Entry table of `(S̄⁻ᵀ)^{[10]}` over `ℚ` (`q = 1, p = 2`). -/
abbrev jacobiPineiroEx1RatU10Entries : Fin 10 → Fin 10 → ℚ :=
  ![![1, 35 / 16, 2 / 9, 35 / 64, 4 / 9, 35 / 64, 8 / 99, 7 / 32, 8 / 99, 7 / 64],
    ![0, 1, 256 / 495, 8 / 5, -1024 / 3465, -1 / 5, 2048 / 6435, 1, 1024 / 9009, 1 / 5],
    ![0, 0, 1, 693 / 256, -2 / 5, -693 / 1280, 8 / 13, 231 / 128, 16 / 65, 231 / 640],
    ![0, 0, 0, 1, 1024 / 11165, -61 / 435,
      4096 / 12441, 326 / 203, -75776 / 435435, -517 / 3045],
    ![0, 0, 0, 0, 1, 1001 / 1536, -16 / 3, -2145 / 128, 34 / 15, 5291 / 1536],
    ![0, 0, 0, 0, 0, 1, -3072 / 1001, -135 / 14, 6144 / 5005, 29 / 14],
    ![0, 0, 0, 0, 0, 0, 1, 36465 / 172544, -212 / 337, -36465 / 172544],
    ![0, 0, 0, 0, 0, 0, 0, 1, 3362816 / 16105375, -49 / 1060],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -425425 / 1425408],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- Explicit upper-unitriangular Gauss–Borel factor `(S̄⁻ᵀ)^{[10]}` of `M^{[10]}` over `ℚ`. -/
def jacobiPineiroEx1RatU10 : Matrix (Fin 10) (Fin 10) ℚ := Matrix.of jacobiPineiroEx1RatU10Entries

/-- Unfolded matrix definition of `jacobiPineiroEx1RatU10`. -/
theorem jacobiPineiroEx1RatU10_def :
    jacobiPineiroEx1RatU10 = Matrix.of jacobiPineiroEx1RatU10Entries := by rfl

/-- Entrywise lookup formula for `jacobiPineiroEx1RatU10`. -/
@[simp, grind =]
theorem jacobiPineiroEx1RatU10_apply (r c : Fin 10) :
    jacobiPineiroEx1RatU10 r c = jacobiPineiroEx1RatU10Entries r c := by rfl

/-- Scaling the rows of `jacobiPineiroEx1RatU10` by `jacobiPineiroEx1RatH10` recovers
`jacobiPineiroEx1RatHS10` (`(H S̄⁻ᵀ)^{[10]}`). -/
theorem diagonal_jacobiPineiroEx1RatH10_mul_U10 :
    Matrix.diagonal jacobiPineiroEx1RatH10 * jacobiPineiroEx1RatU10 =
      jacobiPineiroEx1RatHS10 := by
  refine Matrix.ext (forall_fin_ten.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
    (rw [forall_fin_ten]; simp only [Matrix.diagonal_mul, jacobiPineiroEx1RatH10_apply,
      jacobiPineiroEx1RatU10_apply, jacobiPineiroEx1RatHS10_apply, Matrix.cons_val]; norm_num)

/-- Exact nonsymmetric Gauss–Borel (`LDU`) factorization of `jacobiPineiroEx1RatM10` over `ℚ`. -/
theorem isGaussBorel_jacobiPineiroEx1RatM10 :
    jacobiPineiroEx1RatM10.IsGaussBorel
      jacobiPineiroEx1RatL10 jacobiPineiroEx1RatH10 jacobiPineiroEx1RatU10 := by
  rw [Matrix.isGaussBorel_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnitLowerTriangular_def]; refine ⟨?_, ?_⟩
    · change ∀ i j : Fin 10, i < j → jacobiPineiroEx1RatL10 i j = 0
      rw [forall_fin_ten]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [forall_fin_ten]; simp only [Fin.lt_def, Fin.val_zero, Fin.val_one,
          jacobiPineiroEx1RatL10_apply, Matrix.cons_val]; norm_num)
    · rw [forall_fin_ten]; simp only [jacobiPineiroEx1RatL10_apply, Matrix.cons_val]; norm_num
  · rw [Matrix.isUpperUnitriangular_def]; refine ⟨?_, ?_⟩
    · change ∀ i j : Fin 10, j < i → jacobiPineiroEx1RatU10 i j = 0
      rw [forall_fin_ten]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [forall_fin_ten]; simp only [Fin.lt_def, Fin.val_zero, Fin.val_one,
          jacobiPineiroEx1RatU10_apply, Matrix.cons_val]; norm_num)
    · rw [forall_fin_ten]; simp only [jacobiPineiroEx1RatU10_apply, Matrix.cons_val]; norm_num
  · rw [forall_fin_ten]
    simp only [isUnit_iff_ne_zero, jacobiPineiroEx1RatH10_apply, Matrix.cons_val]; norm_num
  · rw [Matrix.mul_assoc, diagonal_jacobiPineiroEx1RatH10_mul_U10]
    refine Matrix.ext (forall_fin_ten.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
      (rw [forall_fin_ten]
       simp only [Matrix.mul_apply, sum_fin_ten, jacobiPineiroEx1RatL10_apply,
         jacobiPineiroEx1RatHS10_apply, jacobiPineiroEx1RatM10_apply, Matrix.cons_val]; norm_num)

/-- Exact Gauss–Borel (`LDU`) factorization of `jacobiPineiroEx1Moment10` over `ℝ`. -/
theorem isGaussBorel_jacobiPineiroEx1Moment10 :
    jacobiPineiroEx1Moment10.IsGaussBorel (jacobiPineiroEx1RatL10.map Rat.cast)
      (Rat.cast ∘ jacobiPineiroEx1RatH10) (jacobiPineiroEx1RatU10.map Rat.cast) := by
  rw [jacobiPineiroEx1Moment10_eq_ratCast]
  exact isGaussBorel_jacobiPineiroEx1RatM10.map (Rat.castHom ℝ)

/-- Every leading principal minor of `jacobiPineiroEx1Moment10` of order `k ≤ 10` is nonzero. -/
theorem leadingPrincipalMinor_jacobiPineiroEx1Moment10_ne_zero {k : ℕ} (hk : k ≤ 10) :
    jacobiPineiroEx1Moment10.leadingPrincipalMinor hk ≠ 0 :=
  isGaussBorel_jacobiPineiroEx1Moment10.leadingPrincipalMinor_ne_zero hk

/-! ### 4. Example 1 Type-II (`B^{[10]}`), Type-I (`A^{[10]}`), and `10 × 10` Biorthogonality -/

private abbrev ex1RatS10Entries : Fin 10 → Fin 10 → ℚ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-2 / 9, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-2, 7, 1, 0, 0, 0, 0, 0, 0, 0],
    ![16 / 325, -2176 / 3575, 42 / 3575, 1, 0, 0, 0, 0, 0, 0],
    ![20 / 87, -184 / 87, -5 / 29, 254 / 87, 1, 0, 0, 0, 0, 0],
    ![32 / 15, -56 / 3, -12 / 5, 383 / 15, 48 / 5, 1, 0, 0, 0, 0],
    ![-8 / 455, 146 / 455, -1 / 455, -293 / 260, 1 / 91, 1 / 1820, 1, 0, 0, 0],
    ![-1256 / 35385, 19552 / 35385, 1528 / 35385, -20122 / 11795, -6366 / 11795,
      -3 / 2359, 1367 / 1011, 1, 0, 0],
    ![74 / 795, -456 / 265, 6 / 265, 3161 / 530, 183 / 530,
      -29 / 212, -3253 / 636, -375 / 212, 1, 0],
    ![80 / 261, -784 / 145, -8 / 145, 262 / 15, 748 / 145,
      -16 / 15, -18883 / 1305, -1289 / 145, -451 / 435, 1]]

private abbrev ex1RatSbarTHinv10Entries : Fin 10 → Fin 10 → ℚ :=
  ![![105 / 8, -945 / 2, 945 / 16, 675675 / 464, 63063 / 4, -3465 / 32,
      2599772175 / 5392, 672945273 / 848, 69366297 / 464, 471936465 / 7808],
    ![0, 216, -168 / 5, -17160 / 29, -2184, 240,
      -3712800 / 337, -1120392 / 53, -142288 / 29, -65670 / 61],
    ![0, 0, 2079 / 32, -7432425 / 928, -423423 / 32, 45045 / 128,
      -3832653825 / 10784, -2344997655 / 3392, -183167985 / 928, -1159233075 / 15616],
    ![0, 0, 0, 85800 / 29, 1872, -270, 8353800 / 337, 4176900 / 53, 666400 / 29, 108150 / 61],
    ![0, 0, 0, 0, -1306305 / 64, 225225 / 256,
      -8710576875 / 21568, -4460130675 / 6784, -238363125 / 1856, -1525899375 / 31232],
    ![0, 0, 0, 0, 0, -1350, -125307000 / 337, -32080860 / 53, -3104640 / 29, -2976750 / 61],
    ![0, 0, 0, 0, 0, 0,
      -5226346125 / 43136, 48243195 / 3392, 56921865 / 928, 225900675 / 15616],
    ![0, 0, 0, 0, 0, 0, 0, -3566808 / 53, -551712 / 29, -35280 / 61],
    ![0, 0, 0, 0, 0, 0, 0, 0, 338212875 / 3712, 670044375 / 62464],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2192400 / 61]]

private lemma rat_cast_S10_eq_inv :
    (jacobiPineiroEx1RatL10.map Rat.cast)⁻¹ =
      ((Matrix.of ex1RatS10Entries).map Rat.cast : Matrix (Fin 10) (Fin 10) ℝ) := by
  have hmul : Matrix.of ex1RatS10Entries * jacobiPineiroEx1RatL10 = 1 := by
    refine Matrix.ext (forall_fin_ten.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
      (rw [forall_fin_ten]; simp only [Matrix.mul_apply, sum_fin_ten, Matrix.of_apply,
        Matrix.one_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, jacobiPineiroEx1RatL10_apply,
        Matrix.cons_val]; norm_num)
  refine Matrix.inv_eq_left_inv ?_
  have hcast := congr_arg (RingHom.mapMatrix (Rat.castHom ℝ)) hmul
  rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at hcast
  exact hcast

private lemma rat_cast_SbarTHinv10_eq :
    (jacobiPineiroEx1RatU10.map Rat.cast)⁻¹ *
        Matrix.diagonal (fun k ↦ ((jacobiPineiroEx1RatH10 k : ℝ))⁻¹) =
      ((Matrix.of ex1RatSbarTHinv10Entries).map Rat.cast : Matrix (Fin 10) (Fin 10) ℝ) := by
  have hprod : jacobiPineiroEx1RatHS10 * Matrix.of ex1RatSbarTHinv10Entries = 1 := by
    refine Matrix.ext (forall_fin_ten.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
      (rw [forall_fin_ten]; simp only [Matrix.mul_apply, sum_fin_ten, Matrix.of_apply,
        Matrix.one_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, jacobiPineiroEx1RatHS10_apply,
        Matrix.cons_val]; norm_num)
  rw [← diagonal_jacobiPineiroEx1RatH10_mul_U10] at hprod
  have hdiag_q : Matrix.diagonal (fun k ↦ (jacobiPineiroEx1RatH10 k)⁻¹) *
      Matrix.diagonal jacobiPineiroEx1RatH10 = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin 10) (α := ℚ) using 2
    ext k; exact inv_mul_cancel₀ (isGaussBorel_jacobiPineiroEx1RatM10.diag_ne_zero k)
  have hq : jacobiPineiroEx1RatU10⁻¹ * Matrix.diagonal (fun k ↦ (jacobiPineiroEx1RatH10 k)⁻¹) =
      Matrix.of ex1RatSbarTHinv10Entries := by
    calc
      jacobiPineiroEx1RatU10⁻¹ * Matrix.diagonal (fun k ↦ (jacobiPineiroEx1RatH10 k)⁻¹)
        = jacobiPineiroEx1RatU10⁻¹ * Matrix.diagonal (fun k ↦ (jacobiPineiroEx1RatH10 k)⁻¹) *
            (Matrix.diagonal jacobiPineiroEx1RatH10 * jacobiPineiroEx1RatU10 *
              Matrix.of ex1RatSbarTHinv10Entries) := by rw [hprod, Matrix.mul_one]
      _ = jacobiPineiroEx1RatU10⁻¹ *
            (Matrix.diagonal (fun k ↦ (jacobiPineiroEx1RatH10 k)⁻¹) *
              Matrix.diagonal jacobiPineiroEx1RatH10) *
            jacobiPineiroEx1RatU10 * Matrix.of ex1RatSbarTHinv10Entries := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.of ex1RatSbarTHinv10Entries := by
            rw [hdiag_q, Matrix.mul_one,
              isGaussBorel_jacobiPineiroEx1RatM10.isUpperUnitriangular.inv_mul, Matrix.one_mul]
  have hUinv : (jacobiPineiroEx1RatU10.map Rat.cast : Matrix (Fin 10) (Fin 10) ℝ)⁻¹ =
      jacobiPineiroEx1RatU10⁻¹.map Rat.cast := by
    refine Matrix.inv_eq_left_inv ?_
    have hcast := congr_arg (RingHom.mapMatrix (Rat.castHom ℝ))
      isGaussBorel_jacobiPineiroEx1RatM10.isUpperUnitriangular.inv_mul
    rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at hcast
    exact hcast
  have hdiag_r : Matrix.diagonal (fun k ↦ ((jacobiPineiroEx1RatH10 k : ℝ))⁻¹) =
      (Matrix.diagonal (fun k ↦ (jacobiPineiroEx1RatH10 k)⁻¹)).map Rat.cast := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hUinv, hdiag_r]
  have hcast := congr_arg (RingHom.mapMatrix (Rat.castHom ℝ)) hq
  rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at hcast
  exact hcast

/-- Truncated type-II polynomial column `(B(x))^{[10]} = (S)^{[10]} (X_{[1]}(x))^{[10]}`
(`q = 1, p = 2`). -/
noncomputable def jacobiPineiroEx1PolyB10 : Matrix (Fin 10) (Fin 1) (MvPolynomial (Fin 2) ℝ) :=
  ((jacobiPineiroEx1RatL10.map Rat.cast)⁻¹.map MvPolynomial.C) *
    Matrix.of (fun (r : Fin 10) (b : Fin 1) ↦ monomialMatrix 1 r.1 b)

/-- Unfolded matrix definition of `jacobiPineiroEx1PolyB10`. -/
theorem jacobiPineiroEx1PolyB10_def :
    jacobiPineiroEx1PolyB10 =
      ((jacobiPineiroEx1RatL10.map Rat.cast)⁻¹.map MvPolynomial.C) *
        Matrix.of (fun (r : Fin 10) (b : Fin 1) ↦ monomialMatrix 1 r.1 b) := by rfl

/-- Truncated type-I polynomial matrix `(A(x))^{[10]} = (X_{[2]}(x)ᵀ)^{[10]} (S̄ᵀ H⁻¹)^{[10]}`
(`q = 1, p = 2`). -/
noncomputable def jacobiPineiroEx1PolyA10 : Matrix (Fin 2) (Fin 10) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of (fun (a : Fin 2) (c : Fin 10) ↦ monomialMatrix 2 c.1 a) *
    (((jacobiPineiroEx1RatU10.map Rat.cast)⁻¹ *
      Matrix.diagonal (fun k ↦ ((jacobiPineiroEx1RatH10 k : ℝ))⁻¹)).map MvPolynomial.C)

/-- Unfolded matrix definition of `jacobiPineiroEx1PolyA10`. -/
theorem jacobiPineiroEx1PolyA10_def :
    jacobiPineiroEx1PolyA10 =
      Matrix.of (fun (a : Fin 2) (c : Fin 10) ↦ monomialMatrix 2 c.1 a) *
        (((jacobiPineiroEx1RatU10.map Rat.cast)⁻¹ *
          Matrix.diagonal (fun k ↦ ((jacobiPineiroEx1RatH10 k : ℝ))⁻¹)).map MvPolynomial.C) := by
  rfl

private lemma polyB10_eq_sum (m : Fin 10) (b : Fin 1) :
    jacobiPineiroEx1PolyB10 m b =
      ∑ r : Fin 10, MvPolynomial.C (ex1RatS10Entries m r : ℝ) * monomialMatrix 1 r.1 b := by
  rw [jacobiPineiroEx1PolyB10_def, rat_cast_S10_eq_inv, Matrix.mul_apply]
  simp only [Matrix.map_apply, Matrix.of_apply]

private lemma polyA10_eq_sum (a : Fin 2) (n : Fin 10) :
    jacobiPineiroEx1PolyA10 a n =
      ∑ c : Fin 10,
        monomialMatrix 2 c.1 a * MvPolynomial.C (ex1RatSbarTHinv10Entries c n : ℝ) := by
  rw [jacobiPineiroEx1PolyA10_def, rat_cast_SbarTHinv10_eq, Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.map_apply]

private lemma monomialMatrix_one_zero_fin10 (r : Fin 10) :
    monomialMatrix 1 r.1 0 =
      ![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 ^ 2,
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 ^ 3,
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2,
        MvPolynomial.X 1 ^ 3] r := by
  revert r; rw [forall_fin_ten]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [monomialMatrix_apply]; simp only [Nat.mod_one, Fin.val_zero, ↓reduceIte, Nat.div_one,
      grlexEquiv_symm_fin10, Matrix.cons_val]; norm_num)

private lemma monomialMatrix_two_zero_fin10 (c : Fin 10) :
    monomialMatrix 2 c.1 0 =
      ![1, 0, MvPolynomial.X 0, 0, MvPolynomial.X 1, 0, MvPolynomial.X 0 ^ 2, 0,
        MvPolynomial.X 0 * MvPolynomial.X 1, 0] c := by
  revert c; rw [forall_fin_ten]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [monomialMatrix_apply, grlexEquiv_symm_div2_fin10]
     simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val]; norm_num)

private lemma monomialMatrix_two_one_fin10 (c : Fin 10) :
    monomialMatrix 2 c.1 1 =
      ![0, 1, 0, MvPolynomial.X 0, 0, MvPolynomial.X 1, 0, MvPolynomial.X 0 ^ 2, 0,
        MvPolynomial.X 0 * MvPolynomial.X 1] c := by
  revert c; rw [forall_fin_ten]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [monomialMatrix_apply, grlexEquiv_symm_div2_fin10]
     simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val]; norm_num)

/-- Verification of all ten explicit type-II polynomials `B₀(x), …, B₉(x)` in
`jacobiPineiroEx1PolyB10` (with `X 0 = x` and `X 1 = y`). -/
theorem jacobiPineiroEx1PolyB10_explicit :
    let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
    let x : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    jacobiPineiroEx1PolyB10 0 0 = 1 ∧
    jacobiPineiroEx1PolyB10 1 0 = C (-2 / 9) + x ∧
    jacobiPineiroEx1PolyB10 2 0 = C (-2) + C 7 * x + y ∧
    jacobiPineiroEx1PolyB10 3 0 = C (16 / 325) - C (2176 / 3575) * x + C (42 / 3575) * y + x ^ 2 ∧
    jacobiPineiroEx1PolyB10 4 0 =
      C (20 / 87) - C (184 / 87) * x - C (5 / 29) * y + C (254 / 87) * x ^ 2 + x * y ∧
    jacobiPineiroEx1PolyB10 5 0 =
      C (32 / 15) - C (56 / 3) * x - C (12 / 5) * y + C (383 / 15) * x ^ 2 +
        C (48 / 5) * x * y + y ^ 2 ∧
    jacobiPineiroEx1PolyB10 6 0 =
      C (-8 / 455) + C (146 / 455) * x - C (1 / 455) * y - C (293 / 260) * x ^ 2 +
        C (1 / 91) * x * y + C (1 / 1820) * y ^ 2 + x ^ 3 ∧
    jacobiPineiroEx1PolyB10 7 0 =
      C (-1256 / 35385) + C (19552 / 35385) * x + C (1528 / 35385) * y -
        C (20122 / 11795) * x ^ 2 - C (6366 / 11795) * x * y - C (3 / 2359) * y ^ 2 +
        C (1367 / 1011) * x ^ 3 + x ^ 2 * y ∧
    jacobiPineiroEx1PolyB10 8 0 =
      C (74 / 795) - C (456 / 265) * x + C (6 / 265) * y + C (3161 / 530) * x ^ 2 +
        C (183 / 530) * x * y - C (29 / 212) * y ^ 2 - C (3253 / 636) * x ^ 3 -
        C (375 / 212) * x ^ 2 * y + x * y ^ 2 ∧
    jacobiPineiroEx1PolyB10 9 0 =
      C (80 / 261) - C (784 / 145) * x - C (8 / 145) * y + C (262 / 15) * x ^ 2 +
        C (748 / 145) * x * y - C (16 / 15) * y ^ 2 - C (18883 / 1305) * x ^ 3 -
        C (1289 / 145) * x ^ 2 * y - C (451 / 435) * x * y ^ 2 + y ^ 3 := by
  dsimp only
  (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [polyB10_eq_sum, sum_fin_ten]
     simp only [monomialMatrix_one_zero_fin10, Matrix.cons_val]; norm_num)) <;> ring

/-- Verification of all ten first-row type-I polynomials `A₁^{(1)}(x), …, A₁₀^{(1)}(x)` in
`jacobiPineiroEx1PolyA10 0` (with `X 0 = x` and `X 1 = y`). -/
theorem jacobiPineiroEx1PolyA10_explicit_row0 :
    let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
    let x : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    jacobiPineiroEx1PolyA10 0 0 = C (105 / 8) ∧
    jacobiPineiroEx1PolyA10 0 1 = C (-945 / 2) ∧
    jacobiPineiroEx1PolyA10 0 2 = C (945 / 16) + C (2079 / 32) * x ∧
    jacobiPineiroEx1PolyA10 0 3 = C (675675 / 464) - C (7432425 / 928) * x ∧
    jacobiPineiroEx1PolyA10 0 4 =
      C (63063 / 4) - C (423423 / 32) * x - C (1306305 / 64) * y ∧
    jacobiPineiroEx1PolyA10 0 5 =
      C (-3465 / 32) + C (45045 / 128) * x + C (225225 / 256) * y ∧
    jacobiPineiroEx1PolyA10 0 6 =
      C (2599772175 / 5392) - C (3832653825 / 10784) * x - C (8710576875 / 21568) * y -
        C (5226346125 / 43136) * x ^ 2 ∧
    jacobiPineiroEx1PolyA10 0 7 =
      C (672945273 / 848) - C (2344997655 / 3392) * x - C (4460130675 / 6784) * y +
        C (48243195 / 3392) * x ^ 2 ∧
    jacobiPineiroEx1PolyA10 0 8 =
      C (69366297 / 464) - C (183167985 / 928) * x - C (238363125 / 1856) * y +
        C (56921865 / 928) * x ^ 2 + C (338212875 / 3712) * x * y ∧
    jacobiPineiroEx1PolyA10 0 9 =
      C (471936465 / 7808) - C (1159233075 / 15616) * x - C (1525899375 / 31232) * y +
        C (225900675 / 15616) * x ^ 2 + C (670044375 / 62464) * x * y := by
  dsimp only
  (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [polyA10_eq_sum, sum_fin_ten]
     simp only [monomialMatrix_two_zero_fin10, Matrix.cons_val]; norm_num)) <;> ring

/-- Verification of all ten second-row type-I polynomials `A₁^{(2)}(x), …, A₁₀^{(2)}(x)` in
`jacobiPineiroEx1PolyA10 1` (with `X 0 = x` and `X 1 = y`). -/
theorem jacobiPineiroEx1PolyA10_explicit_row1 :
    let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
    let x : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    jacobiPineiroEx1PolyA10 1 0 = 0 ∧
    jacobiPineiroEx1PolyA10 1 1 = C 216 ∧
    jacobiPineiroEx1PolyA10 1 2 = C (-168 / 5) ∧
    jacobiPineiroEx1PolyA10 1 3 = C (-17160 / 29) + C (85800 / 29) * x ∧
    jacobiPineiroEx1PolyA10 1 4 = C (-2184) + C 1872 * x ∧
    jacobiPineiroEx1PolyA10 1 5 = C 240 - C 270 * x - C 1350 * y ∧
    jacobiPineiroEx1PolyA10 1 6 =
      C (-3712800 / 337) + C (8353800 / 337) * x - C (125307000 / 337) * y ∧
    jacobiPineiroEx1PolyA10 1 7 =
      C (-1120392 / 53) + C (4176900 / 53) * x - C (32080860 / 53) * y -
        C (3566808 / 53) * x ^ 2 ∧
    jacobiPineiroEx1PolyA10 1 8 =
      C (-142288 / 29) + C (666400 / 29) * x - C (3104640 / 29) * y - C (551712 / 29) * x ^ 2 ∧
    jacobiPineiroEx1PolyA10 1 9 =
      C (-65670 / 61) + C (108150 / 61) * x - C (2976750 / 61) * y - C (35280 / 61) * x ^ 2 +
        C (2192400 / 61) * x * y := by
  dsimp only
  (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [polyA10_eq_sum, sum_fin_ten]
     simp only [monomialMatrix_two_one_fin10, Matrix.cons_val]; norm_num)) <;> ring

/-- **Exact `10 × 10` biorthogonality over `closure bivariateTriangle`** (`q = 1, p = 2`):
integrating `(B(x))^{[10]} dμ(x) (A(x))^{[10]}` gives the `10 × 10` identity matrix `I_{10}`. -/
theorem jacobiPineiroEx1_biorthogonality_closure :
    Matrix.of (fun m n : Fin 10 ↦
      ∑ a : Fin 2,
        ((∫ x in closure bivariateTriangle,
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyB10 m 0) *
              MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyA10 a n)
            ∂(jacobiPineiroSignedMeasureMatrix 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
              jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
              jacobiPineiro_ex1_admissible.2.2.1 0 a).toJordanDecomposition.posPart) -
          (∫ x in closure bivariateTriangle,
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyB10 m 0) *
              MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyA10 a n)
            ∂(jacobiPineiroSignedMeasureMatrix 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
              jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
              jacobiPineiro_ex1_admissible.2.2.1 0 a).toJordanDecomposition.negPart))) =
      (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
  let S : Matrix (Fin 10) (Fin 10) ℝ := (Matrix.of ex1RatS10Entries).map Rat.cast
  let V : Matrix (Fin 10) (Fin 10) ℝ := (Matrix.of ex1RatSbarTHinv10Entries).map Rat.cast
  let μ (a : Fin 2) := jacobiPineiroSignedMeasureMatrix 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
    jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
    jacobiPineiro_ex1_admissible.2.2.1 0 a
  have halg : S * (jacobiPineiroEx1Moment10 * V) = 1 := by
    rw [← Matrix.mul_assoc]; dsimp only [S, V]
    rw [← rat_cast_S10_eq_inv, ← rat_cast_SbarTHinv10_eq,
      isGaussBorel_jacobiPineiroEx1Moment10.inv_mul_eq_diagonal_mul]
    calc
      Matrix.diagonal (Rat.cast ∘ jacobiPineiroEx1RatH10) *
          jacobiPineiroEx1RatU10.map Rat.cast *
          ((jacobiPineiroEx1RatU10.map Rat.cast)⁻¹ *
            Matrix.diagonal (fun k ↦ ((jacobiPineiroEx1RatH10 k : ℝ))⁻¹))
        = Matrix.diagonal (Rat.cast ∘ jacobiPineiroEx1RatH10) *
            (jacobiPineiroEx1RatU10.map Rat.cast * (jacobiPineiroEx1RatU10.map Rat.cast)⁻¹) *
            Matrix.diagonal (fun k ↦ ((jacobiPineiroEx1RatH10 k : ℝ))⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (Rat.cast ∘ jacobiPineiroEx1RatH10) *
            Matrix.diagonal (fun k ↦ ((jacobiPineiroEx1RatH10 k : ℝ))⁻¹) := by
          rw [isGaussBorel_jacobiPineiroEx1Moment10.isUpperUnitriangular.mul_inv, Matrix.mul_one]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          convert Matrix.diagonal_one (n := Fin 10) (α := ℝ) using 2
          ext k; exact mul_inv_cancel₀ (isGaussBorel_jacobiPineiroEx1Moment10.diag_ne_zero k)
  refine Matrix.ext fun m n ↦ ?_
  rw [Matrix.of_apply, ← halg]
  have hint (a : Fin 2) (r c : Fin 10) :
      IntegrableOn (fun x : ℝ × ℝ ↦
        (S m r * V c n) * (monomialMatrixEval 1 x r.1 0 * monomialMatrixEval 2 x c.1 a))
        (closure bivariateTriangle)
        (jacobiPineiroMeasure 0 ![0] ![0] ![1, 0] ![1 / 2, 1] 0 a) := by
    have hp := integrableOn_closure_mvPolynomial_jacobiPineiroMeasure
      jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
      jacobiPineiro_ex1_admissible.2.2.1
      (MvPolynomial.C (S m r * V c n) * (monomialMatrix 1 r.1 0 * monomialMatrix 2 c.1 a)) 0 a
    simpa only [map_mul, MvPolynomial.eval_C, monomialMatrixEval_apply] using hp
  have hexpand (a : Fin 2) (x : ℝ × ℝ) :
      MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyB10 m 0) *
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyA10 a n) =
        ∑ r : Fin 10, ∑ c : Fin 10,
          (S m r * V c n) * (monomialMatrixEval 1 x r.1 0 * monomialMatrixEval 2 x c.1 a) := by
    rw [polyB10_eq_sum, polyA10_eq_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [S, V, Matrix.map_apply, Matrix.of_apply, map_mul, MvPolynomial.eval_C,
      monomialMatrixEval_apply]; ring
  have hsum_a (a : Fin 2) :
      (∫ x in closure bivariateTriangle,
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyB10 m 0) *
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyA10 a n)
          ∂(μ a).toJordanDecomposition.posPart) -
        (∫ x in closure bivariateTriangle,
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyB10 m 0) *
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyA10 a n)
          ∂(μ a).toJordanDecomposition.negPart) =
        ∑ r : Fin 10, ∑ c : Fin 10, S m r *
          ((∫ x in closure bivariateTriangle,
              monomialMatrixEval 1 x r.1 0 * monomialMatrixEval 2 x c.1 a
              ∂(μ a).toJordanDecomposition.posPart) -
            (∫ x in closure bivariateTriangle,
              monomialMatrixEval 1 x r.1 0 * monomialMatrixEval 2 x c.1 a
              ∂(μ a).toJordanDecomposition.negPart)) * V c n := by
    simp only [μ, posPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix,
      negPart_toJordanDecomposition_jacobiPineiroSignedMeasureMatrix,
      Measure.restrict_zero, integral_zero_measure, sub_zero, hexpand a]
    rw [integral_finsetSum _ (fun r _ ↦ integrable_finsetSum _ fun c _ ↦ hint a r c)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ (fun c _ ↦ hint a r c)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [integral_const_mul]; ring
  change (∑ a : Fin 2,
      ((∫ x in closure bivariateTriangle,
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyB10 m 0) *
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyA10 a n)
          ∂(μ a).toJordanDecomposition.posPart) -
        (∫ x in closure bivariateTriangle,
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyB10 m 0) *
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyA10 a n)
          ∂(μ a).toJordanDecomposition.negPart))) = _
  simp_rw [hsum_a]; rw [Finset.sum_comm]; simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hrc := congr_fun₂ jacobiPineiroEx1Moment10_eq_monomialMatrixEval_integral r c
  rw [Matrix.of_apply] at hrc; rw [← Finset.sum_mul, ← Finset.mul_sum]
  dsimp only [μ]; rw [← hrc, mul_assoc]

/-- **Exact `10 × 10` biorthogonality over `bivariateTriangle`** (`q = 1, p = 2`). -/
theorem jacobiPineiroEx1_biorthogonality :
    Matrix.of (fun m n : Fin 10 ↦
      ∑ a : Fin 2,
        (∫ x in bivariateTriangle,
          MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyB10 m 0) *
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx1PolyA10 a n) *
            jacobiPineiroDensity 0 ![0] ![0] ![1, 0] ![1 / 2, 1] x 0 a)) =
      (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
  rw [← jacobiPineiroEx1_biorthogonality_closure]
  refine Matrix.ext fun m n ↦ ?_; simp only [Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ ↦
    (integral_closure_bivariateTriangle_jacobiPineiroSignedMeasureMatrix
      jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
      jacobiPineiro_ex1_admissible.2.2.1 _ 0 a).symm

/-! ### 5. Matrix Case (`q = 2, p = 2`): Density, `m^{0, 0}`, `B_{(0, 0)}`, and `A_{(0, 0)}` -/

/-- Admissibility and strict `(0, 0)` moment positivity for the `q = 2, p = 2` matrix case. -/
theorem jacobiPineiro_matrixCase_example_admissible :
    (-1 : ℝ) < 0 ∧
      (∀ (b : Fin 2) (a : Fin 2), -1 < (![(0 : ℝ), 1 / 2] b) + (![(1 : ℝ), 1 / 2] a)) ∧
      (∀ (b : Fin 2) (a : Fin 2), -1 < (![(0 : ℝ), 1] b) + (![(1 : ℝ), 1 / 2] a)) ∧
      (∀ (b : Fin 2) (a : Fin 2),
        0 < jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 0 0 b a) := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hγ : ∀ (b : Fin 2) (a : Fin 2), -1 < (![(0 : ℝ), 1 / 2] b) + (![(1 : ℝ), 1 / 2] a) :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
      Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩
  have hβ : ∀ (b : Fin 2) (a : Fin 2), -1 < (![(0 : ℝ), 1] b) + (![(1 : ℝ), 1 / 2] a) :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
      Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩
  exact ⟨hα, hγ, hβ, fun b a ↦ jacobiPineiroMomentBlock_pos hα hγ hβ 0 0 b a⟩

/-- Explicit `2 × 2` Jacobi–Piñeiro density on `bivariateTriangle` (`q = 2, p = 2`). -/
theorem jacobiPineiro_matrixCase_density_eq {x : ℝ × ℝ} (hx : x ∈ bivariateTriangle) :
    jacobiPineiroDensity 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] x =
      Matrix.of
        ![![x.2 * (1 - x.1 - x.2), √x.2 * √(1 - x.1 - x.2)],
          ![x.2 ^ (3 / 2 : ℝ) * (1 - x.1 - x.2) ^ (2 : ℕ),
            x.2 * (1 - x.1 - x.2) ^ (3 / 2 : ℝ)]] := by
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (rw [jacobiPineiroDensity_apply_of_mem 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] hx,
        Matrix.of_apply]
     dsimp only [Matrix.cons_val]; rw [Real.rpow_zero, one_mul]
     simp only [Real.sqrt_eq_rpow, ← Real.rpow_natCast]; norm_num)

/-- Exact `(0, 0)` `2 × 2` moment block `m^{0, 0} = [[1 / 24, π / 24], [32 / 3465, 8 / 315]]`
(`q = 2, p = 2`). -/
theorem jacobiPineiro_matrixCase_momentBlock_zero_zero :
    jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 0 0 =
      Matrix.of ![![(1 / 24 : ℝ), Real.pi / 24], ![32 / 3465, 8 / 315]] := by
  have hπ : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    rw [jacobiPineiroMomentBlock_apply_eq_gamma jacobiPineiro_matrixCase_example_admissible.1
      jacobiPineiro_matrixCase_example_admissible.2.1
      jacobiPineiro_matrixCase_example_admissible.2.2.1 0 0, Matrix.of_apply] <;>
    dsimp only [Matrix.cons_val]
  · rw [show (0 : ℝ) + (0 : ℕ) + (0 : ℕ) + 0 + 1 + 0 + 1 + 3 = (4 : ℕ) + 1 by norm_num,
      show (0 : ℝ) + (0 : ℕ) + 1 = 1 by norm_num,
      show ((0 : ℕ) : ℝ) + 0 + 1 + 1 = (1 : ℕ) + 1 by norm_num,
      show (0 : ℝ) + 1 + 1 = (1 : ℕ) + 1 by norm_num,
      Real.Gamma_one, Real.Gamma_nat_eq_factorial 1, Real.Gamma_nat_eq_factorial 4]; norm_num
  · rw [show (0 : ℝ) + (0 : ℕ) + (0 : ℕ) + 0 + 1 / 2 + 0 + 1 / 2 + 3 = (3 : ℕ) + 1 by norm_num,
      show (0 : ℝ) + (0 : ℕ) + 1 = 1 by norm_num,
      show ((0 : ℕ) : ℝ) + 0 + 1 / 2 + 1 = 1 / 2 + 1 by norm_num,
      show (0 : ℝ) + 1 / 2 + 1 = 1 / 2 + 1 by norm_num,
      Real.Gamma_one, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
      real_gamma_one_half_eq, Real.Gamma_nat_eq_factorial 3]
    calc
      1 * (1 / 2 * √Real.pi) * (1 / 2 * √Real.pi) / ↑(Nat.factorial 3)
        = (√Real.pi * √Real.pi) / (4 * ↑(Nat.factorial 3)) := by ring
      _ = Real.pi / 24 := by rw [hsq]; norm_num
  · rw [show (0 : ℝ) + (0 : ℕ) + (0 : ℕ) + 1 / 2 + 1 + 1 + 1 + 3 = (6 : ℕ) + 1 / 2 by norm_num,
      show (0 : ℝ) + (0 : ℕ) + 1 = 1 by norm_num,
      show ((0 : ℕ) : ℝ) + 1 / 2 + 1 + 1 = (2 : ℕ) + 1 / 2 by norm_num,
      show (1 : ℝ) + 1 + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_one,
      Real.Gamma_nat_add_half_eq_factorial 2, Real.Gamma_nat_eq_factorial 2,
      Real.Gamma_nat_add_half_eq_factorial 6]
    field_simp [hπ]; norm_num
  · rw [show (0 : ℝ) + (0 : ℕ) + (0 : ℕ) + 1 / 2 + 1 / 2 + 1 + 1 / 2 + 3 =
        (5 : ℕ) + 1 / 2 by norm_num,
      show (0 : ℝ) + (0 : ℕ) + 1 = 1 by norm_num,
      show ((0 : ℕ) : ℝ) + 1 / 2 + 1 / 2 + 1 = (1 : ℕ) + 1 by norm_num,
      show (1 : ℝ) + 1 / 2 + 1 = (2 : ℕ) + 1 / 2 by norm_num, Real.Gamma_one,
      Real.Gamma_nat_eq_factorial 1, Real.Gamma_nat_add_half_eq_factorial 2,
      Real.Gamma_nat_add_half_eq_factorial 5]
    field_simp [hπ]; norm_num

/-- Nonsymmetry of the `(0, 0)` `2 × 2` moment block `m^{0, 0}` (`π / 24 ≠ 32 / 3465`). -/
theorem not_isSymm_jacobiPineiro_matrixCase_momentBlock_zero_zero :
    ¬ (jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 0 0).IsSymm := by
  rw [jacobiPineiro_matrixCase_momentBlock_zero_zero, Matrix.IsSymm]; intro hEq
  have h01 := congr_fun₂ hEq 0 1
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val] at h01
  linarith [real_pi_gt_three]

/-- Normalization constant `𝒞₁ = 1 / (-11 + 4 π)` in the `q = 2, p = 2` matrix polynomials. -/
noncomputable def jacobiPineiroEx2ConstC1 : ℝ := 1 / (-11 + 4 * Real.pi)

/-- Unfolded definition of `jacobiPineiroEx2ConstC1`. -/
theorem jacobiPineiroEx2ConstC1_def : jacobiPineiroEx2ConstC1 = 1 / (-11 + 4 * Real.pi) := by rfl

/-- Strict positivity of `-11 + 4 π` and `jacobiPineiroEx2ConstC1`. -/
theorem jacobiPineiroEx2ConstC1_pos :
    0 < -11 + 4 * Real.pi ∧ 0 < jacobiPineiroEx2ConstC1 := by
  have hd : 0 < -11 + 4 * Real.pi := by linarith [real_pi_gt_three]
  exact ⟨hd, by rw [jacobiPineiroEx2ConstC1_def]; positivity⟩

/-- Exact Gauss–Borel (`LDU`) factorization of the `(0, 0)` `2 × 2` moment block `m^{0, 0}`. -/
theorem isGaussBorel_jacobiPineiro_matrixCase_momentBlock_zero_zero :
    (jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 0 0).IsGaussBorel
      (Matrix.of ![![(1 : ℝ), 0], ![256 / 1155, 1]])
      ![(1 / 24 : ℝ), -8 * (-11 + 4 * Real.pi) / 3465]
      (Matrix.of ![![(1 : ℝ), Real.pi], ![0, 1]]) := by
  rw [jacobiPineiro_matrixCase_momentBlock_zero_zero, Matrix.isGaussBorel_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnitLowerTriangular_def]
    refine ⟨?_, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩
    change ∀ i j : Fin 2, i < j → Matrix.of ![![(1 : ℝ), 0], ![256 / 1155, 1]] i j = 0
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
      (simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Matrix.of_apply, Matrix.cons_val]
       norm_num)
  · rw [Matrix.isUpperUnitriangular_def]
    refine ⟨?_, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩
    change ∀ i j : Fin 2, j < i → Matrix.of ![![(1 : ℝ), Real.pi], ![0, 1]] i j = 0
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
      (simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Matrix.of_apply, Matrix.cons_val]
       norm_num)
  · refine Fin.forall_fin_two.mpr ⟨by norm_num, ?_⟩
    rw [isUnit_iff_ne_zero]; dsimp only [Matrix.cons_val]
    linarith [jacobiPineiroEx2ConstC1_pos.1]
  · (refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val, Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)) <;> ring

/-- Leading `2 × 2` type-II matrix polynomial `B_{(0, 0)}(x) = S_{(0, 0)} (X_{[2]}(x))_{(0, 0)}`
(`q = 2, p = 2`). -/
noncomputable def jacobiPineiroEx2PolyB00 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  ((Matrix.of ![![(1 : ℝ), 0], ![256 / 1155, 1]])⁻¹.map MvPolynomial.C) *
    Matrix.of (fun r b : Fin 2 ↦ monomialMatrix 2 r.1 b)

/-- Unfolded matrix definition of `jacobiPineiroEx2PolyB00`. -/
theorem jacobiPineiroEx2PolyB00_def :
    jacobiPineiroEx2PolyB00 =
      ((Matrix.of ![![(1 : ℝ), 0], ![256 / 1155, 1]])⁻¹.map MvPolynomial.C) *
        Matrix.of (fun r b : Fin 2 ↦ monomialMatrix 2 r.1 b) := by rfl

/-- Explicit verification `B_{(0, 0)}(x) = [[1, 0], [-256 / 1155, 1]]` (`q = 2, p = 2`). -/
@[simp, grind =]
theorem jacobiPineiroEx2PolyB00_eq :
    jacobiPineiroEx2PolyB00 =
      Matrix.of ![![1, 0], ![MvPolynomial.C (-256 / 1155 : ℝ), 1]] := by
  have hinv : (Matrix.of ![![(1 : ℝ), 0], ![256 / 1155, 1]])⁻¹ =
      Matrix.of ![![(1 : ℝ), 0], ![-256 / 1155, 1]] := by
    refine Matrix.inv_eq_left_inv ?_
    refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Matrix.cons_val, Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)
  have hmon : Matrix.of (fun r b : Fin 2 ↦ monomialMatrix 2 r.1 b) = 1 := by
    simpa [triNum_zero] using monomialMatrix_block (r := 2) (grlexRel_triNum_zero 0)
  rw [jacobiPineiroEx2PolyB00_def, hinv, hmon, Matrix.mul_one]
  exact Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩,
    Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩)

/-- Leading `2 × 2` type-I matrix polynomial
`A_{(0, 0)}(x) = (X_{[2]}(x)ᵀ)_{(0, 0)} (S̄ᵀ H⁻¹)_{(0, 0)}` (`q = 2, p = 2`). -/
noncomputable def jacobiPineiroEx2PolyA00 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of (fun a c : Fin 2 ↦ monomialMatrix 2 c.1 a) *
    (((Matrix.of ![![(1 : ℝ), Real.pi], ![0, 1]])⁻¹ *
      Matrix.diagonal ![(1 / 24 : ℝ)⁻¹, (-8 * (-11 + 4 * Real.pi) / 3465)⁻¹]).map MvPolynomial.C)

/-- Unfolded matrix definition of `jacobiPineiroEx2PolyA00`. -/
theorem jacobiPineiroEx2PolyA00_def :
    jacobiPineiroEx2PolyA00 =
      Matrix.of (fun a c : Fin 2 ↦ monomialMatrix 2 c.1 a) *
        (((Matrix.of ![![(1 : ℝ), Real.pi], ![0, 1]])⁻¹ *
          Matrix.diagonal ![(1 / 24 : ℝ)⁻¹, (-8 * (-11 + 4 * Real.pi) / 3465)⁻¹]).map
          MvPolynomial.C) := by rfl

/-- Explicit verification `A_{(0, 0)}(x) = [[24, 𝒞₁ (3465 π / 8)], [0, -𝒞₁ (3465 / 8)]]`
(`q = 2, p = 2`). -/
@[simp, grind =]
theorem jacobiPineiroEx2PolyA00_eq :
    jacobiPineiroEx2PolyA00 =
      Matrix.of
        ![![MvPolynomial.C 24, MvPolynomial.C (jacobiPineiroEx2ConstC1 * (3465 * Real.pi / 8))],
          ![0, MvPolynomial.C (-jacobiPineiroEx2ConstC1 * (3465 / 8))]] := by
  have hinv : (Matrix.of ![![(1 : ℝ), Real.pi], ![0, 1]])⁻¹ =
      Matrix.of ![![(1 : ℝ), -Real.pi], ![0, 1]] := by
    refine Matrix.inv_eq_left_inv ?_
    refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Matrix.cons_val, Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)
  have hmon : Matrix.of (fun a c : Fin 2 ↦ monomialMatrix 2 c.1 a) = 1 := by
    have h0 := monomialMatrix_block (r := 2) (grlexRel_triNum_zero 0)
    refine Matrix.ext fun a c ↦ ?_
    simpa [triNum_zero, Matrix.one_apply, eq_comm] using congr_fun₂ h0 c a
  have hd : -11 + 4 * Real.pi ≠ 0 := jacobiPineiroEx2ConstC1_pos.1.ne'
  rw [jacobiPineiroEx2PolyA00_def, hinv, hmon, Matrix.one_mul, jacobiPineiroEx2ConstC1_def]
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.diagonal_apply, Matrix.cons_val, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  · norm_num
  · norm_num; simp only [← map_mul, ← map_neg]; congr 1; field_simp [hd]
  · norm_num
  · norm_num; simp only [← map_mul, ← map_neg]; congr 1; field_simp [hd]

/-- **Exact `2 × 2` `(0, 0)`-block biorthogonality over `closure bivariateTriangle`**
(`q = 2, p = 2`): integrating `B_{(0, 0)}(x) dμ(x) A_{(0, 0)}(x)` yields `I₂`. -/
theorem jacobiPineiroEx2_biorthogonality_zero_zero_closure :
    Matrix.of (fun r c : Fin 2 ↦
      ∑ b : Fin 2, ∑ a : Fin 2,
        ((∫ x in closure bivariateTriangle,
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyB00 r b) *
              MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyA00 a c)
            ∂(jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
              jacobiPineiro_matrixCase_example_admissible.1
              jacobiPineiro_matrixCase_example_admissible.2.1
              jacobiPineiro_matrixCase_example_admissible.2.2.1
              b a).toJordanDecomposition.posPart) -
          (∫ x in closure bivariateTriangle,
            MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyB00 r b) *
              MvPolynomial.eval ![x.1, x.2] (jacobiPineiroEx2PolyA00 a c)
            ∂(jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
              jacobiPineiro_matrixCase_example_admissible.1
              jacobiPineiro_matrixCase_example_admissible.2.1
              jacobiPineiro_matrixCase_example_admissible.2.2.1
              b a).toJordanDecomposition.negPart))) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hd : -11 + 4 * Real.pi ≠ 0 := jacobiPineiroEx2ConstC1_pos.1.ne'
  have hconst (b a : Fin 2) (k : ℝ) :
      (∫ _x in closure bivariateTriangle, k
          ∂(jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
            jacobiPineiro_matrixCase_example_admissible.1
            jacobiPineiro_matrixCase_example_admissible.2.1
            jacobiPineiro_matrixCase_example_admissible.2.2.1
            b a).toJordanDecomposition.posPart) -
        (∫ _x in closure bivariateTriangle, k
          ∂(jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
            jacobiPineiro_matrixCase_example_admissible.1
            jacobiPineiro_matrixCase_example_admissible.2.1
            jacobiPineiro_matrixCase_example_admissible.2.2.1
            b a).toJordanDecomposition.negPart) =
        k * jacobiPineiroMomentBlock 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] 0 0 b a := by
    rw [integral_closure_bivariateTriangle_jacobiPineiroSignedMeasureMatrix
      jacobiPineiro_matrixCase_example_admissible.1
      jacobiPineiro_matrixCase_example_admissible.2.1
      jacobiPineiro_matrixCase_example_admissible.2.2.1 _ b a,
      integral_const_mul, jacobiPineiroMomentBlock_apply]
    simp only [pow_zero, one_mul]
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    (rw [Matrix.of_apply, jacobiPineiroEx2PolyB00_eq, jacobiPineiroEx2PolyA00_eq]
     simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply, Matrix.cons_val,
       Fin.ext_iff, Fin.val_zero, Fin.val_one, map_zero, map_one, MvPolynomial.eval_C, hconst,
       jacobiPineiro_matrixCase_momentBlock_zero_zero, jacobiPineiroEx2ConstC1_def])
  · norm_num
  · norm_num; field_simp [hd]; ring
  · norm_num
  · norm_num; field_simp [hd]; ring

/-! ### 6. Section 6 Parameter Non-Integer-Difference Erratum -/

/-- Non-integer-difference erratum for Section 6 (`arXiv:2507.17694v2`): the prose claims
`γᵢʳ - γⱼʳ ∉ ℤ` and `βᵢʳ - βⱼʳ ∉ ℤ` for `r ∈ {p, q}` fail trivially along the diagonal `i = j`
(`v i - v i = 0 ∈ ℤ` for any parameter vector `v`) and also fail at distinct indices `0 ≠ 1` in
Example 1 (displayed `γp = ![1, 0]` gives `γp 0 - γp 1 = 1 ∈ ℤ`; prose-swapped `βp = ![1, 0]`
gives `βp 0 - βp 1 = 1 ∈ ℤ`) and Example 2 (`βq = ![0, 1]` gives `βq 0 - βq 1 = -1 ∈ ℤ`). -/
theorem jacobiPineiro_param_nonint_diff_erratum :
    let γpEx1 : Fin 2 → ℝ := ![1, 0]
    let βpEx1Prose : Fin 2 → ℝ := ![1, 0]
    let βqEx2 : Fin 2 → ℝ := ![0, 1]
    (∀ {m : ℕ} (v : Fin m → ℝ) (i : Fin m),
      v i - v i = ((0 : ℤ) : ℝ) ∧ v i - v i ∈ Set.range (Int.cast : ℤ → ℝ)) ∧
      (0 : Fin 2) ≠ 1 ∧
      γpEx1 0 - γpEx1 1 = ((1 : ℤ) : ℝ) ∧
      γpEx1 0 - γpEx1 1 ∈ Set.range (Int.cast : ℤ → ℝ) ∧
      βpEx1Prose 0 - βpEx1Prose 1 = ((1 : ℤ) : ℝ) ∧
      βpEx1Prose 0 - βpEx1Prose 1 ∈ Set.range (Int.cast : ℤ → ℝ) ∧
      βqEx2 0 - βqEx2 1 = ((-1 : ℤ) : ℝ) ∧
      βqEx2 0 - βqEx2 1 ∈ Set.range (Int.cast : ℤ → ℝ) ∧
      (¬ ∀ i j : Fin 2, i ≠ j → γpEx1 i - γpEx1 j ∉ Set.range (Int.cast : ℤ → ℝ)) ∧
      (¬ ∀ i j : Fin 2, i ≠ j → βqEx2 i - βqEx2 j ∉ Set.range (Int.cast : ℤ → ℝ)) := by
  dsimp only
  refine ⟨fun v i ↦ ⟨by simp, ⟨0, by simp⟩⟩, by decide, by norm_num, ⟨1, by norm_num⟩,
    by norm_num, ⟨1, by norm_num⟩, by norm_num, ⟨-1, by norm_num⟩, ?_, ?_⟩
  · intro h; exact h 0 1 (by decide) ⟨1, by norm_num⟩
  · intro h; exact h 0 1 (by decide) ⟨-1, by norm_num⟩

end Papers.arxiv_2507_17694
