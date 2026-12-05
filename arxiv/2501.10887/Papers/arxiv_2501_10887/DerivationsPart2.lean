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
import Mathlib.Tactic.LinearCombination

/-!
# Derivations of 4-Dimensional Nilpotent Complex Right Leibniz Algebras (`L₆`–`L₁₁`)

Linear parameterizations and dimensions of `Der(Lₘ)` (`RightLeibnizDerivation ℂ Lₘ`) for `L₆`–`L₁₁`,
including repairs for Table 1 discrepancies in `L₇`, `L₈`, and `L₁₁`.

## Main declarations

- `derivEquivL6`–`derivEquivL11`: explicit linear equivalences
  `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ Lₘ`.
- `derivEquivL6_toMatrix`–`derivEquivL11_toMatrix`: `@[simp]` matrix representations of
  `derivEquivL6`–`derivEquivL11`.
- `finrank_derivation_L6`–`finrank_derivation_L11`: exact complex dimensions of
  `RightLeibnizDerivation ℂ Lₘ`.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 404–464): Section 3 Table 1
  derivation spaces `Der(L₆)`–`Der(L₁₁)` and dimensions.

## Formalization notes

- Table 1 (`main.tex`, arXiv:2501.10887, lines 412–465) misprints
  `L₇` `(4, 2) = d₄₁` and `dim = 5` (should be independent `d₄₂` and `dim = 6`), `L₈` `(4, 3) = d₃₁`
  (should be `d₃₂`), and `L₁₁` row 2 `(0, 0, d₁₁, 0)` (should be `(0, d₁₁, 0, 0)`); counterexamples
  in `Derivations`.
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

/-! ### Derivations of `L₆`–`L₁₁` -/

/-- Explicit 4-parameter linear equivalence for `L₆` (`d₁₁, d₃₁, d₄₁, d₄₂`). -/
noncomputable def derivEquivL6 : (Fin 4 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L6 :=
  derEquiv4 gamma6
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 0 ((3 / 2 : ℂ) * c 0) 0 0)
        (row4 (c 1) 0 (2 * c 0) 0) (row4 (c 2) (c 3) (c 1) (3 * c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 2 0 else if k = 2 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma6 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma6_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h012 := e 0 1 2; have h013 := e 0 1 3; have h103 := e 1 0 3
      have h110 := e 1 1 0; have h111 := e 1 1 1; have h112 := e 1 1 2; have h113 := e 1 1 3
      have h203 := e 2 0 3
      clear e; simp only [gamma6_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h012.symm, h000, h110,
        h013.symm, h001, h111, h112, h003]
      · linear_combination -(1 / 2 : ℂ) * h002 + (1 / 2 : ℂ) * h113 - (1 / 2 : ℂ) * h203
      · linear_combination -h013 + h103
      · linear_combination -h002
      · linear_combination -h002 - h203)

/-- Matrix representation of `derivEquivL6 c` in `basis4 gamma6`. -/
@[simp] theorem derivEquivL6_toMatrix (c : Fin 4 → ℂ) :
    LinearMap.toMatrix (basis4 gamma6) (basis4 gamma6)
      ((derivEquivL6 c : RightLeibnizDerivation ℂ L6) : L6 →ₗ[ℂ] L6) =
        mat4 (row4 (c 0) 0 0 0) (row4 0 ((3 / 2 : ℂ) * c 0) 0 0)
          (row4 (c 1) 0 (2 * c 0) 0) (row4 (c 2) (c 3) (c 1) (3 * c 0)) := by
  simp [derivEquivL6]

/-- The derivation algebra of `L₆` has complex dimension `4`. -/
theorem finrank_derivation_L6 : Module.finrank ℂ (RightLeibnizDerivation ℂ L6) = 4 :=
  finrank_derivation_of_equiv4 gamma6 derivEquivL6

/-- Explicit 6-parameter linear equivalence for `L₇` (`d₁₁, d₂₁, d₃₁, d₃₂, d₄₁, d₄₂`). -/
noncomputable def derivEquivL7 : (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L7 :=
  derEquiv4 gamma7
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 (c 1) 0 0 0) (row4 (c 2) (c 3) (c 0) 0)
        (row4 (c 4) (c 5) (c 3) (2 * c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero]; ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero]; ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 2 0
      else if k = 3 then M 2 1 else if k = 4 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma7 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma7_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h003 := e 0 0 3
      have h100 := e 1 0 0; have h101 := e 1 0 1; have h102 := e 1 0 2; have h103 := e 1 0 3
      have h202 := e 2 0 2; have h203 := e 2 0 3; have h213 := e 2 1 3
      clear e; simp only [gamma7_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h213.symm, h100, h000,
        h101, h001]
      · linear_combination -h003 + h100 + h102 + h203
      · linear_combination -h003 + h100 + h203
      · linear_combination -h101 - h202
      · linear_combination -h103 + h213
      · linear_combination -h003)

/-- Matrix representation of `derivEquivL7 c` in `basis4 gamma7`. -/
@[simp] theorem derivEquivL7_toMatrix (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma7) (basis4 gamma7)
      ((derivEquivL7 c : RightLeibnizDerivation ℂ L7) : L7 →ₗ[ℂ] L7) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) 0 0 0) (row4 (c 2) (c 3) (c 0) 0)
          (row4 (c 4) (c 5) (c 3) (2 * c 0)) := by
  simp [derivEquivL7]

/-- The derivation algebra of `L₇` has complex dimension `6` (rather than `5`). -/
theorem finrank_derivation_L7 : Module.finrank ℂ (RightLeibnizDerivation ℂ L7) = 6 :=
  finrank_derivation_of_equiv4 gamma7 derivEquivL7

/-- 5-parameter linear equivalence for `L₈` (`d₂₁, d₃₁, d₃₂, d₄₁, d₄₂`), repairing `(4, 3)`. -/
noncomputable def derivEquivL8 : (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L8 :=
  derEquiv4 gamma8
    (linMat4
      (fun c ↦ mat4 (row4 0 0 0 0) (row4 (c 0) (c 0) 0 0) (row4 (c 1) (c 2) (c 0) 0)
        (row4 (c 3) (c 4) (c 2) (c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero])
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero]))
    (fun M k ↦ if k = 0 then M 1 0 else if k = 1 then M 2 0 else if k = 2 then M 2 1
      else if k = 3 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma8 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma8_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h003 := e 0 0 3
      have h013 := e 0 1 3; have h100 := e 1 0 0; have h101 := e 1 0 1; have h102 := e 1 0 2
      have h103 := e 1 0 3; have h113 := e 1 1 3; have h202 := e 2 0 2; have h203 := e 2 0 3
      clear e; simp only [gamma8_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h113.symm, h100, h000,
        h101, h001]
      · linear_combination -h013 + h100 + h102 - h103 + 2 * h113 + h203
      · linear_combination -h003 + h100 + h102 + h203
      · linear_combination -h003 - h013 + 2 * h100 + h102 - h103 + 2 * h113 + 2 * h203
      · linear_combination -h101 - h202
      · linear_combination -h103 + h113
      · linear_combination -h003 - 2 * h013 + 2 * h100 + 2 * h102 - 2 * h103 + 4 * h113 + 2 * h203)

/-- Matrix representation of `derivEquivL8 c` in `basis4 gamma8`. -/
@[simp] theorem derivEquivL8_toMatrix (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma8) (basis4 gamma8)
      ((derivEquivL8 c : RightLeibnizDerivation ℂ L8) : L8 →ₗ[ℂ] L8) =
        mat4 (row4 0 0 0 0) (row4 (c 0) (c 0) 0 0) (row4 (c 1) (c 2) (c 0) 0)
          (row4 (c 3) (c 4) (c 2) (c 0)) := by
  simp [derivEquivL8]

/-- The derivation algebra of `L₈` has complex dimension `5`. -/
theorem finrank_derivation_L8 : Module.finrank ℂ (RightLeibnizDerivation ℂ L8) = 5 :=
  finrank_derivation_of_equiv4 gamma8 derivEquivL8

/-- Explicit 5-parameter linear equivalence for `L₉` (`d₁₁, d₃₁, d₃₂, d₄₁, d₄₂`). -/
noncomputable def derivEquivL9 : (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L9 :=
  derEquiv4 gamma9
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 (c 0) (2 * c 0) 0 0)
        (row4 (c 1) (c 2) (3 * c 0) 0) (row4 (c 3) (c 4) (c 0 + c 2) (4 * c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 2 0 else if k = 2 then M 2 1
      else if k = 3 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma9 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma9_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h003 := e 0 0 3
      have h100 := e 1 0 0; have h101 := e 1 0 1; have h102 := e 1 0 2; have h103 := e 1 0 3
      have h113 := e 1 1 3; have h123 := e 1 2 3; have h202 := e 2 0 2; have h203 := e 2 0 3
      clear e; simp only [gamma9_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h100, h000, h101, h001]
      · linear_combination -h101 - h123
      · linear_combination (1 / 2 : ℂ) * h003 - h100 + h101 - h102 + (1 / 2 : ℂ) * h113 + h123 -
          h203
      · linear_combination -h100 + 2 * h101 - h102 + h113 + 2 * h123 - h203
      · linear_combination -h100 + 2 * h101 - 2 * h102 + h113 + 2 * h123 - h203
      · linear_combination -h101 - h202
      · linear_combination (1 / 2 : ℂ) * h003 - h100 - h102 - h103 + (1 / 2 : ℂ) * h113 - h203
      · linear_combination -2 * h100 + 2 * h101 - 2 * h102 + h113 + 2 * h123 - 2 * h203)

/-- Matrix representation of `derivEquivL9 c` in `basis4 gamma9`. -/
@[simp] theorem derivEquivL9_toMatrix (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma9) (basis4 gamma9)
      ((derivEquivL9 c : RightLeibnizDerivation ℂ L9) : L9 →ₗ[ℂ] L9) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 0) (2 * c 0) 0 0)
          (row4 (c 1) (c 2) (3 * c 0) 0) (row4 (c 3) (c 4) (c 0 + c 2) (4 * c 0)) := by
  simp [derivEquivL9]

/-- The derivation algebra of `L₉` has complex dimension `5`. -/
theorem finrank_derivation_L9 : Module.finrank ℂ (RightLeibnizDerivation ℂ L9) = 5 :=
  finrank_derivation_of_equiv4 gamma9 derivEquivL9

/-- Explicit 4-parameter linear equivalence for `L₁₀` (`d₃₁, d₃₂, d₄₁, d₄₂`). -/
noncomputable def derivEquivL10 : (Fin 4 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L10 :=
  derEquiv4 gamma10
    (linMat4
      (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0)
        (row4 (c 2) (c 3) (c 1) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero])
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero]))
    (fun M k ↦ if k = 0 then M 2 0 else if k = 1 then M 2 1 else if k = 2 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma10 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma10_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h003 := e 0 0 3
      have h013 := e 0 1 3; have h100 := e 1 0 0; have h101 := e 1 0 1; have h102 := e 1 0 2
      have h103 := e 1 0 3; have h113 := e 1 1 3; have h123 := e 1 2 3; have h202 := e 2 0 2
      have h203 := e 2 0 3
      clear e; simp only [gamma10_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h100, h000, h101, h001]
      · linear_combination -(1 / 2 : ℂ) * h003 + h100 + h102 - (1 / 2 : ℂ) * h113 + h203
      · linear_combination -h101 - h123
      · linear_combination (1 / 2 : ℂ) * h013 + h101 + (1 / 2 : ℂ) * h103 + h123
      · linear_combination -h003 + h100 + h102 + h203
      · linear_combination -(3 / 2 : ℂ) * h003 + 2 * h100 + h102 - (1 / 2 : ℂ) * h113 + 2 * h203
      · linear_combination -h101 - h202
      · linear_combination (1 / 2 : ℂ) * h013 - (1 / 2 : ℂ) * h103
      · linear_combination -2 * h003 + 2 * h100 + 2 * h102 - h113 + 2 * h203)

/-- Matrix representation of `derivEquivL10 c` in `basis4 gamma10`. -/
@[simp] theorem derivEquivL10_toMatrix (c : Fin 4 → ℂ) :
    LinearMap.toMatrix (basis4 gamma10) (basis4 gamma10)
      ((derivEquivL10 c : RightLeibnizDerivation ℂ L10) : L10 →ₗ[ℂ] L10) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) (c 1) 0) := by
  simp [derivEquivL10]

/-- The derivation algebra of `L₁₀` has complex dimension `4`. -/
theorem finrank_derivation_L10 : Module.finrank ℂ (RightLeibnizDerivation ℂ L10) = 4 :=
  finrank_derivation_of_equiv4 gamma10 derivEquivL10

/-- Explicit 5-parameter linear equivalence for `L₁₁` (`d₁₁, d₃₁, d₃₂, d₄₁, d₄₂`), repairing row 2.
-/
noncomputable def derivEquivL11 : (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L11 :=
  derEquiv4 gamma11
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 0 (c 0) 0 0) (row4 (c 1) (c 2) (2 * c 0) 0)
        (row4 (c 3) (c 4) 0 (2 * c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 2 0 else if k = 2 then M 2 1
      else if k = 3 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma11 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma11_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h010 := e 0 1 0; have h011 := e 0 1 1; have h012 := e 0 1 2
      have h013 := e 0 1 3; have h102 := e 1 0 2; have h103 := e 1 0 3; have h113 := e 1 1 3
      clear e; simp only [gamma11_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h010, h000, h011, h001]
      · linear_combination (1 / 4 : ℂ) * h012 + (1 / 2 : ℂ) * h013 + (1 / 4 : ℂ) * h102 +
          (1 / 2 : ℂ) * h103
      · linear_combination -(1 / 4 : ℂ) * h012 - (1 / 4 : ℂ) * h102
      · linear_combination -(1 / 2 : ℂ) * h003 + (1 / 2 : ℂ) * h013 - (1 / 2 : ℂ) * h103 +
          (1 / 2 : ℂ) * h113
      · linear_combination -(1 / 2 : ℂ) * h003 - (1 / 2 : ℂ) * h012 + (1 / 2 : ℂ) * h013 +
          (1 / 2 : ℂ) * h102 - (1 / 2 : ℂ) * h103 + (1 / 2 : ℂ) * h113
      · linear_combination -h002
      · linear_combination -(1 / 2 : ℂ) * h013 + (1 / 2 : ℂ) * h103
      · linear_combination -h003)

/-- Matrix representation of `derivEquivL11 c` in `basis4 gamma11`. -/
@[simp] theorem derivEquivL11_toMatrix (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma11) (basis4 gamma11)
      ((derivEquivL11 c : RightLeibnizDerivation ℂ L11) : L11 →ₗ[ℂ] L11) =
        mat4 (row4 (c 0) 0 0 0) (row4 0 (c 0) 0 0) (row4 (c 1) (c 2) (2 * c 0) 0)
          (row4 (c 3) (c 4) 0 (2 * c 0)) := by
  simp [derivEquivL11]

/-- The derivation algebra of `L₁₁` has complex dimension `5`. -/
theorem finrank_derivation_L11 : Module.finrank ℂ (RightLeibnizDerivation ℂ L11) = 5 :=
  finrank_derivation_of_equiv4 gamma11 derivEquivL11

end Papers.arxiv_2501_10887
