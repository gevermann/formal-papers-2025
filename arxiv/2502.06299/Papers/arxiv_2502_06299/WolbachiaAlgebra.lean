module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yolanda Cabrera Casado, Manuel Ladra,
   Andrés Pérez-Rodríguez, "Gonosomal algebras and operators associated to genetic systems with
   a single male genotype", arXiv:2502.06299, https://arxiv.org/abs/2502.06299. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06299.Preliminaries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# *Wolbachia* ZW Gonosomal Algebra, Evolution Operators, and Fixed Points

Algebraic setup, evolution operators, fixed points, and simplex invariance for the *Wolbachia* ZW
feminization system in Section 3 of Cabrera Casado, Ladra, and Pérez-Rodríguez
(`arXiv:2502.06299v1`):

1. ***Wolbachia* ZW algebra**: `wolbachiaGamma`, `wolbachiaGammaT`,
   `isStochasticGonosomalAlgebra_wolbachia`, and Construction 2.1 realization
   `wolbachia_realized_by_construction1` (Varro 2016, Example 15).
2. **Gonosomal operators**: `wolbachiaOp`
   (`V_η`), `normWolbachiaOp` (`\widetilde{V}_η`), identifications with `singleMaleGonosomalOp`
   and `normSingleMaleGonosomalOp`, and cancelled coordinate helpers.
3. **Proposition 3.1**: `wolbachiaOp_fixedPoints_interior`,
   `wolbachiaOp_fixedPoints_half`, and `wolbachiaOp_fixedPoints_one`.
4. **Simplex invariance and simplex fixed points**: `mapsTo_normWolbachiaOp_simplex`,
   `normWolbachiaOp_fixedPoints_simplex`, and trajectory-simplex helper theorems.
-/

public section

namespace Papers.arxiv_2502_06299

open NonAssocAlgebra

section WolbachiaAlgebra

/-- Female-to-female inheritance coefficients `γ` of the *Wolbachia* ZW gonosomal algebra
`\eqref{al_wolbachia}` with transmission rate `η`, indexed by `0 ↔ ZZ+w`, `1 ↔ ZW`, `2 ↔ ZW+w`. -/
@[expose] noncomputable def wolbachiaGamma (η : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![η, 0, 0],
    ![0, 1 / 2, 0],
    ![η / 2, (1 - η) / 2, η / 2]]

/-- Female-to-male inheritance coefficients `γt` of the *Wolbachia* ZW gonosomal algebra
`\eqref{al_wolbachia}` with transmission rate `η`. -/
@[expose] noncomputable def wolbachiaGammaT (η : ℝ) : Fin 3 → ℝ :=
  ![1 - η, 1 / 2, (1 - η) / 2]

@[simp] theorem wolbachiaGamma_zero (η : ℝ) : wolbachiaGamma η 0 = ![η, 0, 0] := rfl
@[simp] theorem wolbachiaGamma_one (η : ℝ) : wolbachiaGamma η 1 = ![0, 1 / 2, 0] := rfl
@[simp] theorem wolbachiaGamma_two (η : ℝ) :
    wolbachiaGamma η 2 = ![η / 2, (1 - η) / 2, η / 2] := rfl

@[simp] theorem wolbachiaGammaT_zero (η : ℝ) : wolbachiaGammaT η 0 = 1 - η := rfl
@[simp] theorem wolbachiaGammaT_one (η : ℝ) : wolbachiaGammaT η 1 = 1 / 2 := rfl
@[simp] theorem wolbachiaGammaT_two (η : ℝ) : wolbachiaGammaT η 2 = (1 - η) / 2 := rfl

/-- Non-negativity of the *Wolbachia* ZW structure constants for `1 / 2 ≤ η ≤ 1`. -/
theorem wolbachia_nonneg {η : ℝ} (hη1 : 1 / 2 ≤ η) (hη2 : η ≤ 1) :
    (∀ i j : Fin 3, 0 ≤ wolbachiaGamma η i j) ∧ (∀ i : Fin 3, 0 ≤ wolbachiaGammaT η i) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp [wolbachiaGamma] <;> linarith
  · fin_cases i <;> dsimp [wolbachiaGammaT] <;> linarith

/-- Unit row-sum condition for the *Wolbachia* ZW structure constants. -/
theorem wolbachia_sum_eq_one (η : ℝ) (i : Fin 3) :
    ∑ j : Fin 3, wolbachiaGamma η i j + wolbachiaGammaT η i = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_three, wolbachiaGamma, wolbachiaGammaT] <;> ring

/-- For `1 / 2 ≤ η ≤ 1`, the *Wolbachia* ZW algebra `\eqref{al_wolbachia}` is a single-male
stochastic gonosomal algebra of type `(3, 1)`. -/
theorem isStochasticGonosomalAlgebra_wolbachia {η : ℝ} (hη1 : 1 / 2 ≤ η) (hη2 : η ≤ 1) :
    IsSingleMaleStochasticGonosomalAlgebra
      (singleMaleModel 3 (wolbachiaGamma η) (wolbachiaGammaT η)) 3 :=
  isSingleMaleStochasticGonosomalAlgebra_singleMaleModel (wolbachiaGamma η) (wolbachiaGammaT η)
    (wolbachia_nonneg hη1 hη2).1 (wolbachia_nonneg hη1 hη2).2 (wolbachia_sum_eq_one η)

/-- Gamete-level 4-dimensional baric structure constants (`0 ↔ Z`, `1 ↔ W`, `2 ↔ Z+w`, `3 ↔ W+w`)
realizing the *Wolbachia* ZW gonosomal algebra via Construction 2.1 (Varro 2016, Example 15). -/
noncomputable def wolbachiaBaricC (η : ℝ) (i j k : Fin 4) : ℝ :=
  match i, j with
  | 0, 1 | 1, 0 => ![1 / 2, 1 / 2, 0, 0] k
  | 0, 2 | 2, 0 => ![1 - η, 0, η, 0] k
  | 0, 3 | 3, 0 => ![(1 - η) / 2, (1 - η) / 2, η / 2, η / 2] k
  | _, _ => ![1, 0, 0, 0] k

/-- Female basis pairs in the commutative duplicate for the *Wolbachia* ZW model:
`f₁ ↔ (Z, Z+w)`, `f₂ ↔ (Z, W)`, `f₃ ↔ (Z, W+w)`. -/
def wolbachiaFemalePairs : Fin 3 → Fin 4 × Fin 4 :=
  ![(0, 2), (0, 1), (0, 3)]

/-- Male basis pair in the commutative duplicate for the *Wolbachia* ZW model: `h ↔ (Z, Z)`. -/
def wolbachiaMalePair : Fin 4 × Fin 4 :=
  (0, 0)

theorem wolbachiaBaricC_comm (η : ℝ) (i j k : Fin 4) :
    wolbachiaBaricC η i j k = wolbachiaBaricC η j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem wolbachiaBaricC_sum_eq_one (η : ℝ) (i j : Fin 4) :
    ∑ k : Fin 4, wolbachiaBaricC η i j k = 1 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, wolbachiaBaricC] <;> ring

theorem wolbachiaBaricC_nonneg {η : ℝ} (hη1 : 1 / 2 ≤ η) (hη2 : η ≤ 1) (i j k : Fin 4) :
    0 ≤ wolbachiaBaricC η i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [wolbachiaBaricC] <;> linarith

/-- Realization of the *Wolbachia* ZW algebra by Construction 2.1 (`\label{const_1}`,
Varro 2016 Example 15): `wolbachiaBaricC η` satisfies all hypotheses of Construction 2.1 and
induces `wolbachiaGamma η` and `wolbachiaGammaT η`. -/
theorem wolbachia_realized_by_construction1 (η : ℝ) :
    (∀ i j : Fin 4, ∑ k : Fin 4, wolbachiaBaricC η i j k = 1) ∧
    Function.Injective (fun a ↦ s((wolbachiaFemalePairs a).1, (wolbachiaFemalePairs a).2)) ∧
    (∀ a : Fin 3,
      s((wolbachiaFemalePairs a).1, (wolbachiaFemalePairs a).2) ≠
        s(wolbachiaMalePair.1, wolbachiaMalePair.2)) ∧
    (∀ (a : Fin 3) (p q : Fin 4),
      wolbachiaBaricC η (wolbachiaFemalePairs a).1 (wolbachiaFemalePairs a).2 p *
        wolbachiaBaricC η wolbachiaMalePair.1 wolbachiaMalePair.2 q ≠ 0 →
      (∃ b : Fin 3,
        s(p, q) = s((wolbachiaFemalePairs b).1, (wolbachiaFemalePairs b).2)) ∨
        s(p, q) = s(wolbachiaMalePair.1, wolbachiaMalePair.2)) ∧
    duplicateGamma (wolbachiaBaricC η) wolbachiaFemalePairs wolbachiaMalePair =
      wolbachiaGamma η ∧
    duplicateGammaT (wolbachiaBaricC η) wolbachiaFemalePairs wolbachiaMalePair =
      wolbachiaGammaT η := by
  refine ⟨wolbachiaBaricC_sum_eq_one η, by decide, by decide, ?_, ?_, ?_⟩
  · intro a p q hpq
    fin_cases a <;> fin_cases p <;> fin_cases q <;>
      simp_all [wolbachiaFemalePairs, wolbachiaMalePair, wolbachiaBaricC, Fin.exists_fin_succ]
  · ext a b
    rw [duplicateGamma_apply]
    dsimp only
    rw [Finset.sum_filter]
    fin_cases a <;> fin_cases b <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_four,
        wolbachiaFemalePairs, wolbachiaMalePair, wolbachiaGamma, wolbachiaBaricC]
  · ext a
    rw [duplicateGammaT_apply]
    dsimp only
    rw [Finset.sum_filter]
    fin_cases a <;>
      simp [wolbachiaFemalePairs, wolbachiaMalePair, wolbachiaGammaT, wolbachiaBaricC]

end WolbachiaAlgebra

section WolbachiaOperators

/-- Quadratic gonosomal evolution operator `V_η` (`\eqref{op_wolbachia}`) associated to the
*Wolbachia* ZW algebra. -/
@[expose] noncomputable def wolbachiaOp (η : ℝ) (z : (Fin 3 → ℝ) × ℝ) : (Fin 3 → ℝ) × ℝ :=
  (![η * z.1 0 * z.2 + (η / 2) * z.1 2 * z.2,
     (1 / 2) * z.1 1 * z.2 + ((1 - η) / 2) * z.1 2 * z.2,
     (η / 2) * z.1 2 * z.2],
   (1 - η) * z.1 0 * z.2 + (1 / 2) * z.1 1 * z.2 + ((1 - η) / 2) * z.1 2 * z.2)

@[simp] theorem wolbachiaOp_fst_zero (η : ℝ) (z : (Fin 3 → ℝ) × ℝ) :
    (wolbachiaOp η z).1 0 = η * z.1 0 * z.2 + (η / 2) * z.1 2 * z.2 := rfl

@[simp] theorem wolbachiaOp_fst_one (η : ℝ) (z : (Fin 3 → ℝ) × ℝ) :
    (wolbachiaOp η z).1 1 = (1 / 2) * z.1 1 * z.2 + ((1 - η) / 2) * z.1 2 * z.2 := rfl

@[simp] theorem wolbachiaOp_fst_two (η : ℝ) (z : (Fin 3 → ℝ) × ℝ) :
    (wolbachiaOp η z).1 2 = (η / 2) * z.1 2 * z.2 := rfl

@[simp] theorem wolbachiaOp_snd (η : ℝ) (z : (Fin 3 → ℝ) × ℝ) :
    (wolbachiaOp η z).2 =
      (1 - η) * z.1 0 * z.2 + (1 / 2) * z.1 1 * z.2 + ((1 - η) / 2) * z.1 2 * z.2 := rfl

/-- `wolbachiaOp η` coincides with `singleMaleGonosomalOp (wolbachiaGamma η) (wolbachiaGammaT η)`.
-/
theorem wolbachiaOp_eq_singleMaleGonosomalOp (η : ℝ) :
    wolbachiaOp η = singleMaleGonosomalOp (wolbachiaGamma η) (wolbachiaGammaT η) := by
  ext ⟨x, u⟩ j
  · fin_cases j <;> simp [Fin.sum_univ_three, wolbachiaOp] <;> ring
  · simp [Fin.sum_univ_three, wolbachiaOp]; ring

/-- Normalized gonosomal evolution operator `\widetilde{V}_η` (`\eqref{op_wolbachia_norm}`)
associated to the *Wolbachia* ZW algebra. -/
@[expose] noncomputable def normWolbachiaOp (η : ℝ) (z : (Fin 3 → ℝ) × ℝ) : (Fin 3 → ℝ) × ℝ :=
  (![(η * z.2 * (2 * z.1 0 + z.1 2)) / (2 * z.2 * (z.1 0 + z.1 1 + z.1 2)),
     (z.2 * (z.1 1 + (1 - η) * z.1 2)) / (2 * z.2 * (z.1 0 + z.1 1 + z.1 2)),
     (η * z.2 * z.1 2) / (2 * z.2 * (z.1 0 + z.1 1 + z.1 2))],
   (z.2 * ((1 - η) * (2 * z.1 0 + z.1 2) + z.1 1)) / (2 * z.2 * (z.1 0 + z.1 1 + z.1 2)))

@[simp] theorem normWolbachiaOp_fst_zero (η : ℝ) (z : (Fin 3 → ℝ) × ℝ) :
    (normWolbachiaOp η z).1 0 =
      (η * z.2 * (2 * z.1 0 + z.1 2)) / (2 * z.2 * (z.1 0 + z.1 1 + z.1 2)) := rfl

@[simp] theorem normWolbachiaOp_fst_one (η : ℝ) (z : (Fin 3 → ℝ) × ℝ) :
    (normWolbachiaOp η z).1 1 =
      (z.2 * (z.1 1 + (1 - η) * z.1 2)) / (2 * z.2 * (z.1 0 + z.1 1 + z.1 2)) := rfl

@[simp] theorem normWolbachiaOp_fst_two (η : ℝ) (z : (Fin 3 → ℝ) × ℝ) :
    (normWolbachiaOp η z).1 2 =
      (η * z.2 * z.1 2) / (2 * z.2 * (z.1 0 + z.1 1 + z.1 2)) := rfl

@[simp] theorem normWolbachiaOp_snd (η : ℝ) (z : (Fin 3 → ℝ) × ℝ) :
    (normWolbachiaOp η z).2 =
      (z.2 * ((1 - η) * (2 * z.1 0 + z.1 2) + z.1 1)) /
        (2 * z.2 * (z.1 0 + z.1 1 + z.1 2)) := rfl

/-- `normWolbachiaOp η` coincides with
`normSingleMaleGonosomalOp (wolbachiaGamma η) (wolbachiaGammaT η)`. -/
theorem normWolbachiaOp_eq_normSingleMaleGonosomalOp (η : ℝ) :
    normWolbachiaOp η = normSingleMaleGonosomalOp (wolbachiaGamma η) (wolbachiaGammaT η) := by
  ext ⟨x, u⟩ j
  · have hinv : (2 * u * (x 0 + x 1 + x 2))⁻¹ = (1 / 2) * (u * (x 0 + x 1 + x 2))⁻¹ := by
      rw [show 2 * u * (x 0 + x 1 + x 2) = 2 * (u * (x 0 + x 1 + x 2)) by ring, mul_inv]
      norm_num
    fin_cases j <;>
      simp [Fin.sum_univ_three, normWolbachiaOp,
        wolbachiaGamma, wolbachiaGammaT, div_eq_mul_inv, hinv] <;>
      ring
  · have hinv : (2 * u * (x 0 + x 1 + x 2))⁻¹ = (1 / 2) * (u * (x 0 + x 1 + x 2))⁻¹ := by
      rw [show 2 * u * (x 0 + x 1 + x 2) = 2 * (u * (x 0 + x 1 + x 2)) by ring, mul_inv]
      norm_num
    simp [Fin.sum_univ_three, normWolbachiaOp,
      wolbachiaGammaT, div_eq_mul_inv, hinv]
    ring

/-- Coordinate-wise equality characterization on `(Fin 3 → ℝ) × ℝ`. -/
theorem prod_fin3_eq_iff (z w : (Fin 3 → ℝ) × ℝ) :
    z = w ↔ z.1 0 = w.1 0 ∧ z.1 1 = w.1 1 ∧ z.1 2 = w.1 2 ∧ z.2 = w.2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, hu⟩
    ext i
    · fin_cases i <;> assumption
    · exact hu

/-- Cancelled first female coordinate of `normWolbachiaOp` when `z.2 ≠ 0`. -/
theorem normWolbachiaOp_fst_zero_of_u_ne_zero (η : ℝ) {z : (Fin 3 → ℝ) × ℝ}
    (hu : z.2 ≠ 0) :
    (normWolbachiaOp η z).1 0 = (η * (2 * z.1 0 + z.1 2)) / (2 * (z.1 0 + z.1 1 + z.1 2)) := by
  simp only [normWolbachiaOp_fst_zero]
  have hnum : η * z.2 * (2 * z.1 0 + z.1 2) = z.2 * (η * (2 * z.1 0 + z.1 2)) := by ring
  have hden : 2 * z.2 * (z.1 0 + z.1 1 + z.1 2) = z.2 * (2 * (z.1 0 + z.1 1 + z.1 2)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hu]

/-- Cancelled second female coordinate of `normWolbachiaOp` when `z.2 ≠ 0`. -/
theorem normWolbachiaOp_fst_one_of_u_ne_zero (η : ℝ) {z : (Fin 3 → ℝ) × ℝ}
    (hu : z.2 ≠ 0) :
    (normWolbachiaOp η z).1 1 =
      (z.1 1 + (1 - η) * z.1 2) / (2 * (z.1 0 + z.1 1 + z.1 2)) := by
  simp only [normWolbachiaOp_fst_one]
  have hden : 2 * z.2 * (z.1 0 + z.1 1 + z.1 2) = z.2 * (2 * (z.1 0 + z.1 1 + z.1 2)) := by ring
  rw [hden, mul_div_mul_left _ _ hu]

/-- Cancelled third female coordinate of `normWolbachiaOp` when `z.2 ≠ 0`. -/
theorem normWolbachiaOp_fst_two_of_u_ne_zero (η : ℝ) {z : (Fin 3 → ℝ) × ℝ}
    (hu : z.2 ≠ 0) :
    (normWolbachiaOp η z).1 2 = (η * z.1 2) / (2 * (z.1 0 + z.1 1 + z.1 2)) := by
  simp only [normWolbachiaOp_fst_two]
  have hnum : η * z.2 * z.1 2 = z.2 * (η * z.1 2) := by ring
  have hden : 2 * z.2 * (z.1 0 + z.1 1 + z.1 2) = z.2 * (2 * (z.1 0 + z.1 1 + z.1 2)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hu]

/-- Cancelled male coordinate of `normWolbachiaOp` when `z.2 ≠ 0`. -/
theorem normWolbachiaOp_snd_of_u_ne_zero (η : ℝ) {z : (Fin 3 → ℝ) × ℝ}
    (hu : z.2 ≠ 0) :
    (normWolbachiaOp η z).2 =
      ((1 - η) * (2 * z.1 0 + z.1 2) + z.1 1) / (2 * (z.1 0 + z.1 1 + z.1 2)) := by
  simp only [normWolbachiaOp_snd]
  have hden : 2 * z.2 * (z.1 0 + z.1 1 + z.1 2) = z.2 * (2 * (z.1 0 + z.1 1 + z.1 2)) := by ring
  rw [hden, mul_div_mul_left _ _ hu]

end WolbachiaOperators

section Proposition3_1

/-- Proposition 3.1 (`\label{prop:fix_points_wolbachia}`, interior case `1 / 2 < η < 1`):
the operator `V_η` has three non-zero fixed points: `(2/(2-η), 2/(2-η), -2/(2-η), 2/η)`,
`(0, 2, 0, 2)`, and `(1/(1-η), 0, 0, 1/η)`. -/
theorem wolbachiaOp_fixedPoints_interior {η : ℝ} (hη1 : 1 / 2 < η) (hη2 : η < 1)
    {z : (Fin 3 → ℝ) × ℝ} (hz : z ≠ 0) :
    Function.IsFixedPt (wolbachiaOp η) z ↔
      z = (![2 / (2 - η), 2 / (2 - η), -2 / (2 - η)], 2 / η) ∨
      z = (![0, 2, 0], 2) ∨
      z = (![1 / (1 - η), 0, 0], 1 / η) := by
  have hη_ne : η ≠ 0 := by linarith
  have h1η_ne : 1 - η ≠ 0 := by linarith
  have h2η_ne : 2 - η ≠ 0 := by linarith
  have h2η1_ne : 1 - 2 * η ≠ 0 := by linarith
  constructor
  · intro hfix
    obtain ⟨e0, e1, e2, eu⟩ := (prod_fin3_eq_iff (wolbachiaOp η z) z).mp hfix
    simp only [wolbachiaOp_fst_zero, wolbachiaOp_fst_one, wolbachiaOp_fst_two,
      wolbachiaOp_snd] at e0 e1 e2 eu
    have hfac2 : z.1 2 * (η * z.2 - 2) = 0 := by linear_combination 2 * e2
    rcases mul_eq_zero.mp hfac2 with hx2 | hu2
    · rw [hx2, mul_zero, zero_mul, add_zero] at e0 e1 eu
      have hfac0 : z.1 0 * (η * z.2 - 1) = 0 := by linear_combination e0
      rcases mul_eq_zero.mp hfac0 with hx0 | hu1
      · rw [hx0, mul_zero, zero_mul, zero_add] at eu
        have hfac1 : z.1 1 * (z.2 - 2) = 0 := by linear_combination 2 * e1
        rcases mul_eq_zero.mp hfac1 with hx1 | hu_eq
        · rw [hx1, mul_zero, zero_mul] at eu
          exfalso; apply hz
          rw [prod_fin3_eq_iff]
          exact ⟨hx0, hx1, hx2, eu.symm⟩
        · right; left
          have hu_val : z.2 = 2 := sub_eq_zero.mp hu_eq
          rw [hu_val] at eu
          have hx1_val : z.1 1 = 2 := by linarith
          rw [prod_fin3_eq_iff]
          exact ⟨hx0, hx1_val, hx2, hu_val⟩
      · right; right
        have hu_val : z.2 = 1 / η := by
          apply eq_div_of_mul_eq hη_ne
          linarith
        rw [hu_val] at e1 eu
        have hx1_val : z.1 1 = 0 := by
          have hmul1 : z.1 1 * (1 - 2 * η) = 0 := by
            have := congr_arg (fun t ↦ 2 * η * t) e1
            field_simp [hη_ne] at this
            linarith
          exact (mul_eq_zero.mp hmul1).resolve_right h2η1_ne
        rw [hx1_val, mul_zero, zero_mul, add_zero] at eu
        have hx0_val : z.1 0 = 1 / (1 - η) := by
          apply eq_div_of_mul_eq h1η_ne
          have := congr_arg (fun t ↦ η * t) eu
          field_simp [hη_ne] at this
          linarith
        rw [prod_fin3_eq_iff]
        exact ⟨hx0_val, hx1_val, hx2, hu_val⟩
    · left
      have hu_val : z.2 = 2 / η := by
        apply eq_div_of_mul_eq hη_ne
        linarith
      rw [hu_val] at e0 e1 eu
      have hx0_rel : z.1 0 = -z.1 2 := by
        have := congr_arg (fun t ↦ η * t) e0
        field_simp [hη_ne] at this
        linarith
      have hx1_rel : z.1 1 = -z.1 2 := by
        have hmul1 : (1 - η) * (z.1 1 + z.1 2) = 0 := by
          have := congr_arg (fun t ↦ η * t) e1
          field_simp [hη_ne] at this
          linarith
        have hsum12 : z.1 1 + z.1 2 = 0 := (mul_eq_zero.mp hmul1).resolve_left h1η_ne
        linarith
      rw [hx0_rel, hx1_rel] at eu
      have hx2_val : z.1 2 = -2 / (2 - η) := by
        apply eq_div_of_mul_eq h2η_ne
        have := congr_arg (fun t ↦ η * t) eu
        field_simp [hη_ne] at this
        linarith
      rw [prod_fin3_eq_iff]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨?_, ?_, hx2_val, hu_val⟩
      · rw [hx0_rel, hx2_val]; ring
      · rw [hx1_rel, hx2_val]; ring
  · rintro (rfl | rfl | rfl)
    · rw [Function.IsFixedPt, prod_fin3_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> field_simp [hη_ne, h2η_ne] <;> ring
    · rw [Function.IsFixedPt, prod_fin3_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    · rw [Function.IsFixedPt, prod_fin3_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> field_simp [hη_ne, h1η_ne]

/-- Proposition 3.1 (`\label{prop:fix_points_wolbachia}`, boundary case `η = 1 / 2`):
the non-zero fixed points of `V_{1/2}` are `(4/3, 4/3, -4/3, 4)` and the family
`(ρ, 2 - ρ, 0, 2)` for `ρ ∈ ℝ`. -/
theorem wolbachiaOp_fixedPoints_half {z : (Fin 3 → ℝ) × ℝ} (hz : z ≠ 0) :
    Function.IsFixedPt (wolbachiaOp (1 / 2)) z ↔
      z = (![4 / 3, 4 / 3, -4 / 3], 4) ∨ ∃ ρ : ℝ, z = (![ρ, 2 - ρ, 0], 2) := by
  constructor
  · intro hfix
    obtain ⟨e0, e1, e2, eu⟩ := (prod_fin3_eq_iff (wolbachiaOp (1 / 2) z) z).mp hfix
    simp only [wolbachiaOp_fst_zero, wolbachiaOp_fst_one, wolbachiaOp_fst_two,
      wolbachiaOp_snd] at e0 e1 e2 eu
    have hfac2 : z.1 2 * (z.2 - 4) = 0 := by linear_combination 4 * e2
    rcases mul_eq_zero.mp hfac2 with hx2 | hu4
    · rw [hx2] at e0 e1 eu
      have hfacu : z.2 * (z.1 0 + z.1 1 - 2) = 0 := by linear_combination 2 * eu
      rcases mul_eq_zero.mp hfacu with hu0 | hsum01
      · rw [hu0] at e0 e1
        exfalso; apply hz
        rw [prod_fin3_eq_iff]
        simp only [Fin.isValue, Prod.fst_zero, Pi.zero_apply, Prod.snd_zero]
        exact ⟨by linarith, by linarith, hx2, hu0⟩
      · right
        refine ⟨z.1 0, ?_⟩
        have hsum_eq : z.1 0 + z.1 1 = 2 := sub_eq_zero.mp hsum01
        have hu_eq : z.2 = 2 := by
          have h01 : (z.1 0 + z.1 1) * (z.2 - 2) = 0 := by linear_combination 2 * e0 + 2 * e1
          rw [hsum_eq] at h01
          linarith
        rw [prod_fin3_eq_iff]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          true_and]
        exact ⟨by linarith, hx2, hu_eq⟩
    · left
      have hu_eq : z.2 = 4 := sub_eq_zero.mp hu4
      rw [hu_eq] at e0 e1 eu
      rw [prod_fin3_eq_iff]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨by linarith, by linarith, by linarith, hu_eq⟩
  · rintro (rfl | ⟨ρ, rfl⟩)
    · rw [Function.IsFixedPt, prod_fin3_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num
    · rw [Function.IsFixedPt, prod_fin3_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- Proposition 3.1 (`\label{prop:fix_points_wolbachia}`, boundary case `η = 1`):
the non-zero fixed points of `V_1` are the family `(β, 2, -β, 2)` for `β ∈ ℝ`. -/
theorem wolbachiaOp_fixedPoints_one {z : (Fin 3 → ℝ) × ℝ} (hz : z ≠ 0) :
    Function.IsFixedPt (wolbachiaOp 1) z ↔ ∃ β : ℝ, z = (![β, 2, -β], 2) := by
  constructor
  · intro hfix
    obtain ⟨e0, e1, e2, eu⟩ := (prod_fin3_eq_iff (wolbachiaOp 1 z) z).mp hfix
    simp only [wolbachiaOp_fst_zero, wolbachiaOp_fst_one, wolbachiaOp_fst_two,
      wolbachiaOp_snd] at e0 e1 e2 eu
    have hx1_eq_u : z.1 1 = z.2 := by linarith
    rw [hx1_eq_u] at eu
    have hfacu : z.2 * (z.2 - 2) = 0 := by linear_combination 2 * eu
    rcases mul_eq_zero.mp hfacu with hu0 | hu2
    · rw [hu0] at e0 e2 hx1_eq_u
      exfalso; apply hz
      rw [prod_fin3_eq_iff]
      simp only [Fin.isValue, Prod.fst_zero, Pi.zero_apply, Prod.snd_zero]
      exact ⟨by linarith, hx1_eq_u, by linarith, hu0⟩
    · have hu_eq : z.2 = 2 := sub_eq_zero.mp hu2
      rw [hu_eq] at e0 hx1_eq_u
      refine ⟨z.1 0, ?_⟩
      rw [prod_fin3_eq_iff]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        true_and]
      exact ⟨hx1_eq_u, by linarith, hu_eq⟩
  · rintro ⟨β, rfl⟩
    rw [Function.IsFixedPt, prod_fin3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

end Proposition3_1

section SimplexInvariance

/-- For `1 / 2 ≤ η < 1`, `\widetilde{V}_η` maps the frequency simplex `S^{3,1}` into itself. -/
theorem mapsTo_normWolbachiaOp_simplex {η : ℝ} (hη1 : 1 / 2 ≤ η) (hη2 : η < 1) :
    Set.MapsTo (normWolbachiaOp η)
      (singleMaleGonosomalSimplex 3) (singleMaleGonosomalSimplex 3) := by
  rw [normWolbachiaOp_eq_normSingleMaleGonosomalOp,
    mapsTo_singleMaleGonosomalSimplex_iff (wolbachiaGamma η) (wolbachiaGammaT η)
      (wolbachia_nonneg hη1 (le_of_lt hη2)).1 (wolbachia_nonneg hη1 (le_of_lt hη2)).2
      (wolbachia_sum_eq_one η)]
  intro i
  rw [mem_singleMaleGonosomalSimplex_iff]
  fin_cases i
  · refine ⟨fun j ↦ by fin_cases j <;> simp; linarith, by dsimp; linarith, ?_, ?_⟩ <;>
      simp [Fin.sum_univ_three]; linarith
  · refine ⟨fun j ↦ by fin_cases j <;> simp, by dsimp; norm_num, ?_, ?_⟩ <;>
      simp [Fin.sum_univ_three]; norm_num
  · refine ⟨fun j ↦ by fin_cases j <;> simp <;> linarith, by dsimp; linarith, ?_, ?_⟩ <;>
      simp [Fin.sum_univ_three] <;> linarith

/-- For `1 / 2 < η < 1`, the fixed points of `\widetilde{V}_η` in `S^{3,1}` are
`(0, 1 / 2, 0, 1 / 2)` and `(η, 0, 0, 1 - η)`. -/
theorem normWolbachiaOp_fixedPoints_simplex {η : ℝ} (hη1 : 1 / 2 < η) (hη2 : η < 1)
    {w : (Fin 3 → ℝ) × ℝ} (hw : w ∈ singleMaleGonosomalSimplex 3) :
    Function.IsFixedPt (normWolbachiaOp η) w ↔
      w = (![0, 1 / 2, 0], 1 / 2) ∨ w = (![η, 0, 0], 1 - η) := by
  have hη_pos : 0 < η := by linarith
  have h1η_pos : 0 < 1 - η := by linarith
  have hη_ne : η ≠ 0 := ne_of_gt hη_pos
  have h1η_ne : 1 - η ≠ 0 := ne_of_gt h1η_pos
  have h2η_ne : 2 - η ≠ 0 := by linarith
  rw [normWolbachiaOp_eq_normSingleMaleGonosomalOp,
    isFixedPt_normSingleMaleGonosomalOp_iff (wolbachiaGamma η) (wolbachiaGammaT η)
      (wolbachia_sum_eq_one η) hw]
  constructor
  · rintro ⟨z, hz_nonneg, _, hz_ne, hz_fix, rfl⟩
    rw [← wolbachiaOp_eq_singleMaleGonosomalOp] at hz_fix
    rcases (wolbachiaOp_fixedPoints_interior hη1 hη2 hz_ne).mp hz_fix with rfl | rfl | rfl
    · exfalso
      have hneg := hz_nonneg 2
      simp only [Fin.isValue, Matrix.cons_val] at hneg
      have hpos : 0 < 2 / (2 - η) := div_pos (by norm_num) (by linarith)
      linarith [show -2 / (2 - η) = -(2 / (2 - η)) by ring]
    · left
      rw [prod_fin3_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three] <;> norm_num
    · right
      have hsum_eq : 1 / (1 - η) + 0 + 0 + 1 / η = 1 / (η * (1 - η)) := by
        field_simp [hη_ne, h1η_ne]
        ring
      rw [prod_fin3_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hsum_eq] <;>
        field_simp [hη_ne, h1η_ne] <;>
        ring
  · rintro (rfl | rfl)
    · refine ⟨(![0, 2, 0], 2), fun i ↦ by fin_cases i <;> simp,
        by norm_num, ?_, ?_, ?_⟩
      · intro h0
        have := congr_arg Prod.snd h0
        norm_num at this
      · rw [← wolbachiaOp_eq_singleMaleGonosomalOp,
          wolbachiaOp_fixedPoints_interior hη1 hη2 (by
            intro h0; have := congr_arg Prod.snd h0; norm_num at this)]
        right; left; rfl
      · rw [prod_fin3_eq_iff]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three] <;> norm_num
    · refine ⟨(![1 / (1 - η), 0, 0], 1 / η),
        fun i ↦ by
          fin_cases i
          · change 0 ≤ 1 / (1 - η); positivity
          · change 0 ≤ (0 : ℝ); exact le_rfl
          · change 0 ≤ (0 : ℝ); exact le_rfl,
        by positivity, ?_, ?_, ?_⟩
      · intro h0
        have h2 : (1 / η : ℝ) = 0 := congr_arg Prod.snd h0
        linarith [show 0 < (1 / η : ℝ) by positivity]
      · rw [← wolbachiaOp_eq_singleMaleGonosomalOp,
          wolbachiaOp_fixedPoints_interior hη1 hη2 (by
            intro h0
            have h2 : (1 / η : ℝ) = 0 := congr_arg Prod.snd h0
            linarith [show 0 < (1 / η : ℝ) by positivity])]
        right; right; rfl
      · have hsum_eq : 1 / (1 - η) + 0 + 0 + 1 / η = 1 / (η * (1 - η)) := by
          field_simp [hη_ne, h1η_ne]
          ring
        rw [prod_fin3_eq_iff]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, hsum_eq] <;>
          field_simp [hη_ne, h1η_ne] <;>
          ring

/-- Every iterate of `s ∈ S^{3,1}` under `\widetilde{V}_η` (`1 / 2 ≤ η < 1`) stays in
`S^{3,1}`. -/
theorem wolbachia_iter_mem_simplex {η : ℝ} (hη1 : 1 / 2 ≤ η) (hη2 : η < 1)
    {s : (Fin 3 → ℝ) × ℝ} (hs : s ∈ singleMaleGonosomalSimplex 3) (k : ℕ) :
    (normWolbachiaOp η)^[k] s ∈ singleMaleGonosomalSimplex 3 :=
  iterate_mem_of_mapsTo (mapsTo_normWolbachiaOp_simplex hη1 hη2) hs k

/-- Total female frequency `x_1 + x_2 + x_3` is strictly positive on `S^{3,1}`. -/
theorem wolbachia_alpha_pos {z : (Fin 3 → ℝ) × ℝ}
    (hz : z ∈ singleMaleGonosomalSimplex 3) :
    0 < z.1 0 + z.1 1 + z.1 2 := by
  have h := (mem_singleMaleGonosomalSimplex_iff.mp hz).2.2.1
  simpa [Fin.sum_univ_three, add_assoc] using h

/-- Total genotype frequency `x_1 + x_2 + x_3 + u` equals `1` on `S^{3,1}`. -/
theorem wolbachia_sum_eq_one_of_mem {z : (Fin 3 → ℝ) × ℝ}
    (hz : z ∈ singleMaleGonosomalSimplex 3) :
    z.1 0 + z.1 1 + z.1 2 + z.2 = 1 := by
  have h := (mem_singleMaleGonosomalSimplex_iff.mp hz).2.2.2
  simpa [Fin.sum_univ_three, add_assoc] using h

end SimplexInvariance

end Papers.arxiv_2502_06299
