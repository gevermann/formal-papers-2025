module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Zahari Abdou, Bouzid Mosbahi,
   "Computational Methods for Biderivations of 4-dimensional nilpotent complex leibniz
   algebras", arXiv:2501.10887, https://arxiv.org/abs/2501.10887. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10887.SystemAlgorithm
public import Papers.arxiv_2501_10887.DerivationsPart1
public import Papers.arxiv_2501_10887.DerivationsPart2
public import Papers.arxiv_2501_10887.DerivationsPart3
public import Papers.arxiv_2501_10887.DerivationsPart4
import Mathlib.Tactic.LinearCombination

/-!
# Derivations of 4-Dimensional Nilpotent Complex Right Leibniz Algebras

Re-exports explicit linear parameterizations and dimensions of `Der(Lₘ)` for all 21 non-Lie
families `L₁`–`L₂₁` from `DerivationsPart1`–`DerivationsPart4`, verifies the `L₁` basis
derivation steps, and proves concrete counterexamples for all 9 Table 1 discrepancies.

## Main declarations

- `L1_deriv_e1_e1`, `L1_deriv_e2_e1`, `L1_deriv_e3_e1`: basis derivation verification steps for
  `L₁`.
- `table1_L1_not_derEq`, `table1_L2_not_derEq`, `table1_L4_one_finrank_ne_three`,
  `table1_L5_not_derEq`, `table1_L7_finrank_ne_five`, `table1_L7_d42_witness`,
  `table1_L8_not_derEq`, `table1_L11_not_derEq`, `table1_L13_one_finrank_ne_five`,
  `table1_L14_not_derEq`, `table1_L14_ne_zero_finrank_ne_four`,
  `table1_L14_zero_finrank_ne_four`: concrete counterexamples for all 9 Table 1 discrepancies.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 329–595): Section 3 algorithm
  for derivations, Table 1 derivation spaces `Der(L₁)`–`Der(L₂₁)` and dimensions, and the explicit
  derivation proof for `L₁`.

## Formalization notes

- Table 1 (`main.tex`, arXiv:2501.10887, lines 364–487) contains
  nine discrepancies against `derEq` (counterexamples proved below; repaired parameterizations in
  `DerivationsPart1`–`DerivationsPart3`):
  1. `L₁` (line 369): `(4, 2) = d₄₁` instead of `d₃₁` (`table1_L1_not_derEq`).
  2. `L₂` (line 376): row 3 `(d₃₁, d₃₁, d₃₁, 0)` instead of `(d₃₁, d₃₁ + d₂₁, d₂₁, 0)`
     (`table1_L2_not_derEq`).
  3. `L₄(α)` (lines 388–394): omits `α`; at `α = 1`, `dim = 4 ≠ 3`
     (`table1_L4_one_finrank_ne_three`).
  4. `L₅` (line 401): `(4, 4) = 2d₁₁` instead of `3d₁₁` (`table1_L5_not_derEq`).
  5. `L₇` (lines 412–418): `(4, 2) = d₄₁` and `dim = 5` instead of `d₄₂` and `dim = 6`
     (`table1_L7_d42_witness`, `table1_L7_finrank_ne_five`).
  6. `L₈` (line 438): `(4, 3) = d₃₁` instead of `d₃₂` (`table1_L8_not_derEq`).
  7. `L₁₁` (line 460): row 2 `(0, 0, d₁₁, 0)` instead of `(0, d₁₁, 0, 0)` (`table1_L11_not_derEq`).
  8. `L₁₃(α)` (lines 473–479): omits `α`; at `α = 1`, `dim = 7 ≠ 5`
     (`table1_L13_one_finrank_ne_five`).
  9. `L₁₄(α)` (lines 481–487): invalid matrix (`table1_L14_not_derEq`) and `dim ∈ {5, 7}` not `4`
     (`table1_L14_ne_zero_finrank_ne_four`, `table1_L14_zero_finrank_ne_four`).
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i <;> assumption

private lemma deriv_basis4_val {γ : Fin 4 → Fin 4 → Fin 4 → ℂ}
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)]
    (D : RightLeibnizDerivation ℂ (Alg4 γ)) (i j : Fin 4) :
    (D (basis4 γ j)).val i =
      LinearMap.toMatrix (basis4 γ) (basis4 γ) (D : Alg4 γ →ₗ[ℂ] Alg4 γ) i j := by
  rw [LinearMap.toMatrix_apply, basis4_repr_apply]
  rfl

private lemma L1_deriv_basis_val (c : Fin 4 → ℂ) (i j : Fin 4) :
    ((derivEquivL1 c) (basis4 gamma1 j)).val i =
      mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (2 * c 0) 0 0) (row4 (c 2) (c 1) (3 * c 0) 0)
        (row4 (c 3) (c 2) (c 1) (4 * c 0)) i j :=
  (deriv_basis4_val (derivEquivL1 c) i j).trans (congrFun (congrFun (derivEquivL1_toMatrix c) i) j)

/-! ### Explicit `L₁` basis derivation verification -/

/-- Explicit `L₁` derivation verification on `⁅e₁, e₁⁆ = e₂` (`main.tex` lines 568–573). -/
theorem L1_deriv_e1_e1 (c : Fin 4 → ℂ) :
    let D := derivEquivL1 c
    D ⁅basis4 gamma1 0, basis4 gamma1 0⁆ =
      (2 * c 0) • basis4 gamma1 1 + c 1 • basis4 gamma1 2 + c 2 • basis4 gamma1 3 ∧
    ⁅D (basis4 gamma1 0), basis4 gamma1 0⁆ + ⁅basis4 gamma1 0, D (basis4 gamma1 0)⁆ =
      (2 * c 0) • basis4 gamma1 1 + c 1 • basis4 gamma1 2 + c 2 • basis4 gamma1 3 := by
  intro D
  have hD0 : D (basis4 gamma1 0) =
      c 0 • basis4 gamma1 0 + c 1 • basis4 gamma1 1 + c 2 • basis4 gamma1 2 +
        c 3 • basis4 gamma1 3 := by
    ext s; fin_cases s <;> (dsimp only [D]; rw [L1_deriv_basis_val]; simp)
  have hD1 : D (basis4 gamma1 1) =
      (2 * c 0) • basis4 gamma1 1 + c 1 • basis4 gamma1 2 + c 2 • basis4 gamma1 3 := by
    ext s; fin_cases s <;> (dsimp only [D]; rw [L1_deriv_basis_val]; simp)
  have he11 : ⁅basis4 gamma1 0, basis4 gamma1 0⁆ = basis4 gamma1 1 := by
    ext s; fin_cases s <;> simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four]
  refine ⟨by rw [he11, hD1], ?_⟩
  rw [hD0]
  ext s
  fin_cases s <;>
    simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply]; ring

/-- Explicit `L₁` derivation verification on `⁅e₂, e₁⁆ = e₃` (`main.tex` lines 577–582). -/
theorem L1_deriv_e2_e1 (c : Fin 4 → ℂ) :
    let D := derivEquivL1 c
    D ⁅basis4 gamma1 1, basis4 gamma1 0⁆ =
      (3 * c 0) • basis4 gamma1 2 + c 1 • basis4 gamma1 3 ∧
    ⁅D (basis4 gamma1 1), basis4 gamma1 0⁆ + ⁅basis4 gamma1 1, D (basis4 gamma1 0)⁆ =
      (3 * c 0) • basis4 gamma1 2 + c 1 • basis4 gamma1 3 := by
  intro D
  have hD0 : D (basis4 gamma1 0) =
      c 0 • basis4 gamma1 0 + c 1 • basis4 gamma1 1 + c 2 • basis4 gamma1 2 +
        c 3 • basis4 gamma1 3 := by
    ext s; fin_cases s <;> (dsimp only [D]; rw [L1_deriv_basis_val]; simp)
  have hD1 : D (basis4 gamma1 1) =
      (2 * c 0) • basis4 gamma1 1 + c 1 • basis4 gamma1 2 + c 2 • basis4 gamma1 3 := by
    ext s; fin_cases s <;> (dsimp only [D]; rw [L1_deriv_basis_val]; simp)
  have hD2 : D (basis4 gamma1 2) = (3 * c 0) • basis4 gamma1 2 + c 1 • basis4 gamma1 3 := by
    ext s; fin_cases s <;> (dsimp only [D]; rw [L1_deriv_basis_val]; simp)
  have he21 : ⁅basis4 gamma1 1, basis4 gamma1 0⁆ = basis4 gamma1 2 := by
    ext s; fin_cases s <;> simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four]
  refine ⟨by rw [he21, hD2], ?_⟩
  rw [hD1, hD0]
  ext s
  fin_cases s <;>
    simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply]; ring

/-- Explicit `L₁` derivation verification on `⁅e₃, e₁⁆ = e₄` (`main.tex` lines 586–591). -/
theorem L1_deriv_e3_e1 (c : Fin 4 → ℂ) :
    let D := derivEquivL1 c
    D ⁅basis4 gamma1 2, basis4 gamma1 0⁆ = (4 * c 0) • basis4 gamma1 3 ∧
    ⁅D (basis4 gamma1 2), basis4 gamma1 0⁆ + ⁅basis4 gamma1 2, D (basis4 gamma1 0)⁆ =
      (4 * c 0) • basis4 gamma1 3 := by
  intro D
  have hD0 : D (basis4 gamma1 0) =
      c 0 • basis4 gamma1 0 + c 1 • basis4 gamma1 1 + c 2 • basis4 gamma1 2 +
        c 3 • basis4 gamma1 3 := by
    ext s; fin_cases s <;> (dsimp only [D]; rw [L1_deriv_basis_val]; simp)
  have hD2 : D (basis4 gamma1 2) = (3 * c 0) • basis4 gamma1 2 + c 1 • basis4 gamma1 3 := by
    ext s; fin_cases s <;> (dsimp only [D]; rw [L1_deriv_basis_val]; simp)
  have hD3 : D (basis4 gamma1 3) = (4 * c 0) • basis4 gamma1 3 := by
    ext s; fin_cases s <;> (dsimp only [D]; rw [L1_deriv_basis_val]; simp)
  have he31 : ⁅basis4 gamma1 2, basis4 gamma1 0⁆ = basis4 gamma1 3 := by
    ext s; fin_cases s <;> simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four]
  refine ⟨by rw [he31, hD3], ?_⟩
  rw [hD2, hD0]
  ext s
  fin_cases s <;>
    simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply]; ring

/-! ### Table 1 discrepancy counterexamples -/

/-- Counterexample for Table 1 (`L₁`, `main.tex` line 369): the printed entry `(4, 2) = d₄₁`
fails `derEq gamma1` at `d₄₁ = 1, d₁₁ = d₂₁ = d₃₁ = 0`. -/
theorem table1_L1_not_derEq :
    ¬ derEq gamma1 (mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0) (row4 1 1 0 0)) := by
  intro h
  have h003 := derEq_eval h 0 0 3
  simp at h003

/-- Counterexample for Table 1 (`L₂`, `main.tex` line 376): the printed row 3
`(d₃₁, d₃₁, d₃₁, 0)` fails `derEq gamma2` at `d₂₁ = 1, d₃₁ = d₄₁ = d₄₂ = 0`. -/
theorem table1_L2_not_derEq :
    ¬ derEq gamma2 (mat4 (row4 0 0 0 0) (row4 1 1 0 0) (row4 0 0 0 0) (row4 0 0 1 1)) := by
  intro h
  have h002 := derEq_eval h 0 0 2
  simp at h002

/-- Counterexample for Table 1 (`L₄(1)`, `main.tex` lines 388–394): at `α = 1` the derivation
algebra has dimension `4`, not `3`. -/
theorem table1_L4_one_finrank_ne_three :
    Module.finrank ℂ (RightLeibnizDerivation ℂ (L4 1)) ≠ 3 := by
  rw [finrank_derivation_L4_one]
  norm_num

/-- Counterexample for Table 1 (`L₅`, `main.tex` line 401): the printed entry `(4, 4) = 2d₁₁`
fails `derEq gamma5` at `d₁₁ = 1, d₂₁ = d₃₁ = d₄₁ = d₄₂ = 0`. -/
theorem table1_L5_not_derEq :
    ¬ derEq gamma5 (mat4 (row4 1 0 0 0) (row4 0 2 0 0) (row4 0 0 2 0) (row4 0 0 0 2)) := by
  intro h
  have h013 := derEq_eval h 0 1 3
  simp at h013

/-- Counterexample for Table 1 (`L₇`, `main.tex` lines 412–418): the derivation algebra has
dimension `6`, not `5`. -/
theorem table1_L7_finrank_ne_five : Module.finrank ℂ (RightLeibnizDerivation ℂ L7) ≠ 5 := by
  rw [finrank_derivation_L7]
  norm_num

/-- Witness for Table 1 (`L₇`, `main.tex` line 417): `(4, 2) = 1` with `(4, 1) = 0` satisfies
`derEq gamma7`, showing `d₄₂` is independent of `d₄₁`. -/
theorem table1_L7_d42_witness :
    derEq gamma7 (mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 1 0 0)) := by
  refine derEq_of_fin4 gamma7 _ ?_
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [Fin.isValue, gamma7_apply, one_ne_zero,
      zero_ne_one, and_self, and_true, and_false, ↓reduceIte, Fin.reduceEq,
      mat4_apply, row4_zero, row4_one, row4_two, row4_three, zero_mul, mul_zero,
      mul_one, add_zero]

/-- Counterexample for Table 1 (`L₈`, `main.tex` line 438): the printed entry `(4, 3) = d₃₁`
fails `derEq gamma8` at `d₃₁ = 1, d₂₁ = d₃₂ = d₄₁ = d₄₂ = 0`. -/
theorem table1_L8_not_derEq :
    ¬ derEq gamma8 (mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 1 0 0 0) (row4 0 0 1 0)) := by
  intro h
  have h103 := derEq_eval h 1 0 3
  simp at h103

/-- Counterexample for Table 1 (`L₁₁`, `main.tex` line 460): the printed row 2 `(0, 0, d₁₁, 0)`
fails `derEq gamma11` at `d₁₁ = 1, d₃₁ = d₃₂ = d₄₁ = d₄₂ = 0`. -/
theorem table1_L11_not_derEq :
    ¬ derEq gamma11 (mat4 (row4 1 0 0 0) (row4 0 0 1 0) (row4 0 0 2 0) (row4 0 0 0 2)) := by
  intro h
  have h012 := derEq_eval h 0 1 2
  simp at h012

/-- Counterexample for Table 1 (`L₁₃(1)`, `main.tex` lines 473–479): at `α = 1` the derivation
algebra has dimension `7`, not `5`. -/
theorem table1_L13_one_finrank_ne_five :
    Module.finrank ℂ (RightLeibnizDerivation ℂ (L13 1)) ≠ 5 := by
  rw [finrank_derivation_L13_one]
  norm_num

/-- Counterexample for Table 1 (`L₁₄(α)`, `main.tex` lines 481–487): the printed matrix at
`d₁₂ = 1` with `(2, 1) = 0` fails `derEq (gamma14 α)` for every `α : ℂ`. -/
theorem table1_L14_not_derEq (α : ℂ) :
    ¬ derEq (gamma14 α) (mat4 (row4 0 1 0 0) (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0)) := by
  intro h
  have h013 := derEq_eval h 0 1 3
  simp at h013

/-- Counterexample for Table 1 (`L₁₄(α)`, `main.tex` lines 481–487): for `α ≠ 0`, the derivation
algebra has dimension `5`, not `4`. -/
theorem table1_L14_ne_zero_finrank_ne_four (α : ℂ) (hα : α ≠ 0) :
    Module.finrank ℂ (RightLeibnizDerivation ℂ (L14 α)) ≠ 4 := by
  rw [finrank_derivation_L14_ne_zero α hα]
  norm_num

/-- Counterexample for Table 1 (`L₁₄(0)`, `main.tex` lines 481–487): at `α = 0`, the derivation
algebra has dimension `7`, not `4`. -/
theorem table1_L14_zero_finrank_ne_four :
    Module.finrank ℂ (RightLeibnizDerivation ℂ (L14 0)) ≠ 4 := by
  rw [finrank_derivation_L14_zero]
  norm_num

end Papers.arxiv_2501_10887
