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
# Derivations of 4-Dimensional Nilpotent Complex Right Leibniz Algebras (`L₁`–`L₅`)

Linear parameterizations and dimensions of `Der(Lₘ)` (`RightLeibnizDerivation ℂ Lₘ`) for `L₁`–`L₅`,
including repairs for Table 1 discrepancies in `L₁`, `L₂`, `L₄(α)`, and `L₅`.

## Main declarations

- `derivEquivL1`–`derivEquivL5` (`derivEquivL4NeOne`, `derivEquivL4One`): explicit linear
  equivalences `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ Lₘ`.
- `derivEquivL1_toMatrix`–`derivEquivL5_toMatrix` (`derivEquivL4NeOne_toMatrix`,
  `derivEquivL4One_toMatrix`): `@[simp]` matrix representations of `derivEquivL1`–`derivEquivL5`.
- `finrank_derivation_L1`–`finrank_derivation_L5` (`finrank_derivation_L4_ne_one`,
  `finrank_derivation_L4_one`): exact complex dimensions of `RightLeibnizDerivation ℂ Lₘ`.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 329–405): Section 3 algorithm
  and Table 1 derivation spaces `Der(L₁)`–`Der(L₅)`.

## Formalization notes

- Table 1 (`main.tex`, arXiv:2501.10887, lines 364–405) misprints
  `L₁` `(4, 2) = d₄₁` (should be `d₃₁`), `L₂` row 3 `(d₃₁, d₃₁, d₃₁, 0)` (should be
  `(d₃₁, d₃₁ + d₂₁, d₂₁, 0)`), omits `α` in `L₄(α)` (`dim = 4` at `α = 1` vs `3` for `α ≠ 1`),
  and misprints `L₅` `(4, 4) = 2d₁₁` (should be `3d₁₁`); counterexamples in `Derivations`.
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

/-! ### Derivations of `L₁`–`L₅` -/

/-- Explicit 4-parameter linear equivalence for `L₁` (`d₁₁, d₂₁, d₃₁, d₄₁`), repairing `(4, 2)`. -/
noncomputable def derivEquivL1 : (Fin 4 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L1 :=
  derEquiv4 gamma1
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (2 * c 0) 0 0)
        (row4 (c 2) (c 1) (3 * c 0) 0) (row4 (c 3) (c 2) (c 1) (4 * c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 2 0 else M 3 0)
    (fun c ↦ derEq_of_fin4 gamma1 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma1_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h100 := e 1 0 0; have h101 := e 1 0 1; have h102 := e 1 0 2
      have h103 := e 1 0 3; have h200 := e 2 0 0; have h201 := e 2 0 1; have h202 := e 2 0 2
      have h203 := e 2 0 3
      clear e; simp only [gamma1_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h000, h100, h200, h002,
        h003]
      · rw [h001, two_mul]
      · rw [h101, h000]
      · rw [h201, h100]
      · rw [h102, h001]; ring
      · rw [h202, h101, h000]
      · rw [h103, h002]
      · rw [h203, h102, h001]; ring)

/-- Matrix representation of `derivEquivL1 c` in `basis4 gamma1`. -/
@[simp] theorem derivEquivL1_toMatrix (c : Fin 4 → ℂ) :
    LinearMap.toMatrix (basis4 gamma1) (basis4 gamma1)
      ((derivEquivL1 c : RightLeibnizDerivation ℂ L1) : L1 →ₗ[ℂ] L1) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (2 * c 0) 0 0) (row4 (c 2) (c 1) (3 * c 0) 0)
          (row4 (c 3) (c 2) (c 1) (4 * c 0)) := by
  simp [derivEquivL1]

/-- The derivation algebra of `L₁` has complex dimension `4`. -/
theorem finrank_derivation_L1 : Module.finrank ℂ (RightLeibnizDerivation ℂ L1) = 4 :=
  finrank_derivation_of_equiv4 gamma1 derivEquivL1

/-- Explicit 4-parameter linear equivalence for `L₂` (`d₂₁, d₃₁, d₄₁, d₄₂`), repairing row 3. -/
noncomputable def derivEquivL2 : (Fin 4 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L2 :=
  derEquiv4 gamma2
    (linMat4
      (fun c ↦ mat4 (row4 0 0 0 0) (row4 (c 0) (c 0) 0 0)
        (row4 (c 1) (c 1 + c 0) (c 0) 0) (row4 (c 2) (c 3) (c 1 + c 0) (c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 1 0 else if k = 1 then M 2 0 else if k = 2 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma2 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma2_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add]; ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h010 := e 0 1 0; have h011 := e 0 1 1; have h012 := e 0 1 2
      have h013 := e 0 1 3; have h102 := e 1 0 2; have h103 := e 1 0 3; have h112 := e 1 1 2
      have h203 := e 2 0 3
      clear e; simp only [gamma2_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h112.symm, h000, h010,
        h001, h011]
      · linear_combination -h013 + h102 - h112 + h203
      · linear_combination -h002 - h013 + 2 * h102 - 2 * h112 + h203
      · linear_combination -h003 + h103
      · linear_combination -h002 - 2 * h013 + 2 * h102 - 2 * h112 + 2 * h203
      · linear_combination -h012 + h112
      · linear_combination -h003
      · linear_combination -h002 - 3 * h013 + 3 * h102 - 3 * h112 + 2 * h203)

/-- Matrix representation of `derivEquivL2 c` in `basis4 gamma2`. -/
@[simp] theorem derivEquivL2_toMatrix (c : Fin 4 → ℂ) :
    LinearMap.toMatrix (basis4 gamma2) (basis4 gamma2)
      ((derivEquivL2 c : RightLeibnizDerivation ℂ L2) : L2 →ₗ[ℂ] L2) =
        mat4 (row4 0 0 0 0) (row4 (c 0) (c 0) 0 0) (row4 (c 1) (c 1 + c 0) (c 0) 0)
          (row4 (c 2) (c 3) (c 1 + c 0) (c 0)) := by
  simp [derivEquivL2]

/-- The derivation algebra of `L₂` has complex dimension `4`. -/
theorem finrank_derivation_L2 : Module.finrank ℂ (RightLeibnizDerivation ℂ L2) = 4 :=
  finrank_derivation_of_equiv4 gamma2 derivEquivL2

/-- Explicit 5-parameter linear equivalence for `L₃` (`d₁₁, d₂₁, d₃₁, d₄₁, d₄₂`). -/
noncomputable def derivEquivL3 : (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L3 :=
  derEquiv4 gamma3
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (c 0 + c 1) 0 0)
        (row4 (c 2) (c 2) (2 * c 0 + c 1) 0) (row4 (c 3) (c 4) (c 2) (3 * c 0 + c 1)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 2 0
      else if k = 3 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma3 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma3_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h012 := e 0 1 2; have h102 := e 1 0 2; have h103 := e 1 0 3
      have h200 := e 2 0 0; have h201 := e 2 0 1; have h202 := e 2 0 2; have h203 := e 2 0 3
      clear e; simp only [gamma3_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h012.symm, h000, h200,
        h001, h201, h003]
      · linear_combination -h002 - h012 + h102
      · linear_combination -h003 + h103
      · linear_combination -h002
      · linear_combination -h000 - h001 - h202
      · linear_combination -h002 - h203)

/-- Matrix representation of `derivEquivL3 c` in `basis4 gamma3`. -/
@[simp] theorem derivEquivL3_toMatrix (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma3) (basis4 gamma3)
      ((derivEquivL3 c : RightLeibnizDerivation ℂ L3) : L3 →ₗ[ℂ] L3) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (c 0 + c 1) 0 0)
          (row4 (c 2) (c 2) (2 * c 0 + c 1) 0) (row4 (c 3) (c 4) (c 2) (3 * c 0 + c 1)) := by
  simp [derivEquivL3]

/-- The derivation algebra of `L₃` has complex dimension `5`. -/
theorem finrank_derivation_L3 : Module.finrank ℂ (RightLeibnizDerivation ℂ L3) = 5 :=
  finrank_derivation_of_equiv4 gamma3 derivEquivL3

/-- Explicit 3-parameter linear equivalence for `L₄(α)` (`α ≠ 1`) with `(d₄₃, d₄₁, d₄₂)`. -/
noncomputable def derivEquivL4NeOne (α : ℂ) (hα : α ≠ 1) :
    (Fin 3 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ (L4 α) :=
  derEquiv4 (gamma4 α)
    (linMat4
      (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 0) 0 0)
        (row4 (c 1) (c 2) (c 0) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero])
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero]))
    (fun M k ↦ if k = 0 then M 3 2 else if k = 1 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 (gamma4 α) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma4_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add]))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h013 := e 0 1 3; have h102 := e 1 0 2; have h103 := e 1 0 3
      have h110 := e 1 1 0; have h111 := e 1 1 1; have h112 := e 1 1 2; have h113 := e 1 1 3
      have h203 := e 2 0 3; have h303 := e 3 0 3
      clear e; simp only [gamma4_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hm23 : M 2 3 = 0 := h303.symm
      have hm01 : M 0 1 = 0 := by linear_combination -h112 + hm23
      have hm10 : M 1 0 = M 0 0 := by
        linear_combination -h113 + h203 + 2 * h102 - h002 + (2 - α) * hm01
      have hm11 : M 1 1 = 2 * M 0 0 := by linear_combination -h102 + h002 + hm10 - hm01
      have hm33 : M 3 3 = 4 * M 0 0 := by linear_combination h113 + 2 * hm11 + α * hm01
      have hm00 : M 0 0 = 0 := by
        have hfac : (α - 1) * M 0 0 = 0 := by
          linear_combination h013 - α * hm33 + α * hm11 + hm10
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hα)
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, hm00, hm01, h000, h110,
        hm10, hm11, mul_zero, h001, h111, hm23]
      · linear_combination h003 + α * hm10 + α * hm00
      · linear_combination h103 + hm10 + hm00
      · linear_combination -h002 - 3 * hm00 - hm10
      · linear_combination -hm33 - 4 * hm00)

/-- Matrix representation of `derivEquivL4NeOne α hα c` in `basis4 (gamma4 α)`. -/
@[simp] theorem derivEquivL4NeOne_toMatrix (α : ℂ) (hα : α ≠ 1) (c : Fin 3 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma4 α)) (basis4 (gamma4 α))
      ((derivEquivL4NeOne α hα c : RightLeibnizDerivation ℂ (L4 α)) : L4 α →ₗ[ℂ] L4 α) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 0) 0 0)
          (row4 (c 1) (c 2) (c 0) 0) := by
  simp [derivEquivL4NeOne]

/-- For `α ≠ 1`, the derivation algebra of `L₄(α)` has complex dimension `3`. -/
theorem finrank_derivation_L4_ne_one (α : ℂ) (hα : α ≠ 1) :
    Module.finrank ℂ (RightLeibnizDerivation ℂ (L4 α)) = 3 :=
  finrank_derivation_of_equiv4 (gamma4 α) (derivEquivL4NeOne α hα)

/-- Explicit 4-parameter linear equivalence for `L₄(1)` (`d₁₁, d₃₁, d₄₁, d₄₂`). -/
noncomputable def derivEquivL4One : (Fin 4 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ (L4 1) :=
  derEquiv4 (gamma4 1)
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 (c 0) (2 * c 0) 0 0)
        (row4 (c 1) (c 1) (3 * c 0) 0) (row4 (c 2) (c 3) (c 1 + c 0) (4 * c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 2 0 else if k = 2 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 (gamma4 1) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma4_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h102 := e 1 0 2; have h103 := e 1 0 3; have h110 := e 1 1 0
      have h111 := e 1 1 1; have h112 := e 1 1 2; have h113 := e 1 1 3; have h203 := e 2 0 3
      have h303 := e 3 0 3
      clear e; simp only [gamma4_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h000, h110, h001, h111,
        h303.symm]
      · linear_combination h112 + h303
      · linear_combination h002 - 2 * h102 + h112 + h113 - h203 + h303
      · linear_combination -h102 + h113 - h203
      · linear_combination -h003 + h103
      · linear_combination -2 * h102 + h112 + h113 - h203 + h303
      · linear_combination h002 - h003 - 2 * h102 + h112 + h113 - h203 + h303
      · linear_combination -2 * h102 + h112 + h113 - 2 * h203 + h303)

/-- Matrix representation of `derivEquivL4One c` in `basis4 (gamma4 1)`. -/
@[simp] theorem derivEquivL4One_toMatrix (c : Fin 4 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma4 1)) (basis4 (gamma4 1))
      ((derivEquivL4One c : RightLeibnizDerivation ℂ (L4 1)) : L4 1 →ₗ[ℂ] L4 1) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 0) (2 * c 0) 0 0)
          (row4 (c 1) (c 1) (3 * c 0) 0) (row4 (c 2) (c 3) (c 1 + c 0) (4 * c 0)) := by
  simp [derivEquivL4One]

/-- At `α = 1`, the derivation algebra of `L₄(1)` has complex dimension `4`. -/
theorem finrank_derivation_L4_one : Module.finrank ℂ (RightLeibnizDerivation ℂ (L4 1)) = 4 :=
  finrank_derivation_of_equiv4 (gamma4 1) derivEquivL4One

/-- 5-parameter linear equivalence for `L₅` (`d₁₁, d₂₁, d₃₁, d₄₁, d₄₂`), repairing `(4, 4)`. -/
noncomputable def derivEquivL5 : (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L5 :=
  derEquiv4 gamma5
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (2 * c 0) 0 0)
        (row4 (c 2) 0 (2 * c 0) 0) (row4 (c 3) (c 4) (c 1 + c 2) (3 * c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 2 0
      else if k = 3 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma5 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma5_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h010 := e 0 1 0; have h011 := e 0 1 1; have h012 := e 0 1 2
      have h013 := e 0 1 3; have h102 := e 1 0 2; have h103 := e 1 0 3; have h203 := e 2 0 3
      clear e; simp only [gamma5_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h102.symm, h000, h010,
        h001, h011, h103.symm, h003]
      · linear_combination -h002 + h013 - h203
      · linear_combination -h002
      · linear_combination -h012 + h102
      · linear_combination -h002 - h203)

/-- Matrix representation of `derivEquivL5 c` in `basis4 gamma5`. -/
@[simp] theorem derivEquivL5_toMatrix (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma5) (basis4 gamma5)
      ((derivEquivL5 c : RightLeibnizDerivation ℂ L5) : L5 →ₗ[ℂ] L5) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (2 * c 0) 0 0) (row4 (c 2) 0 (2 * c 0) 0)
          (row4 (c 3) (c 4) (c 1 + c 2) (3 * c 0)) := by
  simp [derivEquivL5]

/-- The derivation algebra of `L₅` has complex dimension `5`. -/
theorem finrank_derivation_L5 : Module.finrank ℂ (RightLeibnizDerivation ℂ L5) = 5 :=
  finrank_derivation_of_equiv4 gamma5 derivEquivL5

end Papers.arxiv_2501_10887
