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
# Derivations of 4-Dimensional Nilpotent Complex Right Leibniz Algebras (`L₁₂`–`L₁₆`)

Linear parameterizations and dimensions of `Der(Lₘ)` (`RightLeibnizDerivation ℂ Lₘ`) for
`L₁₂`–`L₁₆`, including case splits and repairs for `L₁₃(α)` and `L₁₄(α)`.

## Main declarations

- `derivEquivL12`–`derivEquivL16` (`derivEquivL13NeOne`, `derivEquivL13One`, `derivEquivL14NeZero`,
  `derivEquivL14Zero`): linear equivalences `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ Lₘ`.
- `derivEquivL12_toMatrix`, `derivEquivL13NeOne_toMatrix`, `derivEquivL13One_toMatrix`,
  `derivEquivL14NeZero_toMatrix`, `derivEquivL14Zero_toMatrix`, `derivEquivL15_toMatrix`,
  `derivEquivL16_toMatrix`: `@[simp]` matrix representations of `derivEquivL12`–`derivEquivL16`.
- `finrank_derivation_L12`–`finrank_derivation_L16` (`finrank_derivation_L13_ne_one`,
  `finrank_derivation_L13_one`, `finrank_derivation_L14_ne_zero`, `finrank_derivation_L14_zero`):
  exact complex dimensions of `RightLeibnizDerivation ℂ Lₘ`.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 465–504): Section 3 Table 1
  derivation spaces `Der(L₁₂)`–`Der(L₁₆)` and dimensions.

## Formalization notes

- Table 1 (`arXiv:2501.10887`, lines 473–487) omits `α` in `L₁₃(α)` (`dim = 7` at `α = 1` vs `5`
  for `α ≠ 1`) and prints an invalid `L₁₄(α)` matrix (`dim = 5` for `α ≠ 0`, `7` at `α = 0`).
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

private lemma eq0 {a b : ℂ} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 :=
  (mul_eq_zero.mp hab).resolve_left ha

/-! ### Derivations of `L₁₂`–`L₁₆` -/

/-- 5-parameter linear equivalence for `L₁₂` (`d₁₁, d₃₁, d₃₂, d₄₁, d₄₂`). -/
noncomputable def derivEquivL12 : (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L12 :=
  derEquiv4 gamma12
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
    (fun c ↦ derEq_of_fin4 gamma12 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma12_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h002 := e 0 0 2; have h010 := e 0 1 0; have h011 := e 0 1 1
      have h012 := e 0 1 2; have h013 := e 0 1 3; have h100 := e 1 0 0; have h101 := e 1 0 1
      have h102 := e 1 0 2; have h103 := e 1 0 3; have h112 := e 1 1 2; have h113 := e 1 1 3
      clear e; simp only [gamma12_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h010, h100, h002.symm,
        h011, h101, h013]
      · linear_combination h013 + h113
      · linear_combination -h002 - h012 + h013 - h112 + h113
      · linear_combination -2 * h002 - 2 * h012 + h013 - h112 + h113
      · linear_combination -h002 - h102
      · linear_combination -h002 - h012 + h013 - h103 - h112 + h113)

/-- Matrix representation of `derivEquivL12 c` in `basis4 gamma12`. -/
@[simp] theorem derivEquivL12_toMatrix (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma12) (basis4 gamma12)
      ((derivEquivL12 c : RightLeibnizDerivation ℂ L12) : L12 →ₗ[ℂ] L12) =
        mat4 (row4 (c 0) 0 0 0) (row4 0 (c 0) 0 0) (row4 (c 1) (c 2) (2 * c 0) 0)
          (row4 (c 3) (c 4) 0 (2 * c 0)) := by
  simp [derivEquivL12]

/-- The derivation algebra of `L₁₂` has complex dimension `5`. -/
theorem finrank_derivation_L12 : Module.finrank ℂ (RightLeibnizDerivation ℂ L12) = 5 :=
  finrank_derivation_of_equiv4 gamma12 derivEquivL12

/-- 5-parameter linear equivalence for `L₁₃(α)` (`α ≠ 1`) with `(d₁₁, d₃₁, d₃₂, d₄₁, d₄₂)`. -/
noncomputable def derivEquivL13NeOne (α : ℂ) (hα : α ≠ 1) :
    (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ (L13 α) :=
  derEquiv4 (gamma13 α)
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
    (fun c ↦ derEq_of_fin4 (gamma13 α) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma13_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h010 := e 0 1 0; have h011 := e 0 1 1; have h012 := e 0 1 2
      have h013 := e 0 1 3; have h103 := e 1 0 3; have h112 := e 1 1 2; have h113 := e 1 1 3
      clear e; simp only [gamma13_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hm10 : M 1 0 = 0 := eq0 (sub_ne_zero.mpr hα) (by linear_combination -h103 - α * h003)
      have hm01 : M 0 1 = 0 := eq0 (sub_ne_zero.mpr hα) (by linear_combination h112 + h012)
      have hm11 : M 1 1 = M 0 0 := by linear_combination h013 + h113 + hm01 - hm10
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, hm01, h000, h010, hm10,
        hm11, h001, h011]
      · linear_combination -h002 + α * hm10
      · linear_combination -h012 - hm01
      · linear_combination -h003 - hm10
      · linear_combination -h013 + hm10 - hm11)

/-- Matrix representation of `derivEquivL13NeOne α hα c` in `basis4 (gamma13 α)`. -/
@[simp] theorem derivEquivL13NeOne_toMatrix (α : ℂ) (hα : α ≠ 1) (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma13 α)) (basis4 (gamma13 α))
      ((derivEquivL13NeOne α hα c : RightLeibnizDerivation ℂ (L13 α)) :
        L13 α →ₗ[ℂ] L13 α) =
        mat4 (row4 (c 0) 0 0 0) (row4 0 (c 0) 0 0) (row4 (c 1) (c 2) (2 * c 0) 0)
          (row4 (c 3) (c 4) 0 (2 * c 0)) := by
  simp [derivEquivL13NeOne]

/-- For `α ≠ 1`, the derivation algebra of `L₁₃(α)` has complex dimension `5`. -/
theorem finrank_derivation_L13_ne_one (α : ℂ) (hα : α ≠ 1) :
    Module.finrank ℂ (RightLeibnizDerivation ℂ (L13 α)) = 5 :=
  finrank_derivation_of_equiv4 (gamma13 α) (derivEquivL13NeOne α hα)

/-- Explicit 7-parameter linear equivalence for `L₁₃(1)` (`d₁₁, d₁₂, d₂₁, d₃₁, d₃₂, d₄₁, d₄₂`). -/
noncomputable def derivEquivL13One : (Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ (L13 1) :=
  derEquiv4 (gamma13 1)
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) (c 1) 0 0) (row4 (c 2) (c 0 + c 1 - c 2) 0 0)
        (row4 (c 3) (c 4) (2 * c 0 - c 2) (c 1)) (row4 (c 5) (c 6) (c 2) (2 * c 0 + c 1 - 2 * c 2)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 1 0
      else if k = 3 then M 2 0 else if k = 4 then M 2 1 else if k = 5 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 (gamma13 1) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma13_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h010 := e 0 1 0; have h011 := e 0 1 1; have h012 := e 0 1 2
      have h013 := e 0 1 3; have h102 := e 1 0 2
      clear e; simp only [gamma13_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h000, h010, h001, h011,
        h012, h003]
      · linear_combination -h002 - h102
      · linear_combination -h002
      · linear_combination -h002 - h013 - h102)

/-- Matrix representation of `derivEquivL13One c` in `basis4 (gamma13 1)`. -/
@[simp] theorem derivEquivL13One_toMatrix (c : Fin 7 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma13 1)) (basis4 (gamma13 1))
      ((derivEquivL13One c : RightLeibnizDerivation ℂ (L13 1)) : L13 1 →ₗ[ℂ] L13 1) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 (c 2) (c 0 + c 1 - c 2) 0 0)
          (row4 (c 3) (c 4) (2 * c 0 - c 2) (c 1))
          (row4 (c 5) (c 6) (c 2) (2 * c 0 + c 1 - 2 * c 2)) := by
  simp [derivEquivL13One]

/-- At `α = 1`, the derivation algebra of `L₁₃(1)` has complex dimension `7`. -/
theorem finrank_derivation_L13_one : Module.finrank ℂ (RightLeibnizDerivation ℂ (L13 1)) = 7 :=
  finrank_derivation_of_equiv4 (gamma13 1) derivEquivL13One

/-- 5-parameter linear equivalence for `L₁₄(α)` (`α ≠ 0`) with `(d₁₁, d₁₂, d₄₁, d₄₂, d₄₃)`. -/
noncomputable def derivEquivL14NeZero (α : ℂ) (hα : α ≠ 0) :
    (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ (L14 α) :=
  derEquiv4 (gamma14 α)
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) (c 1) 0 0) (row4 (-c 1) (c 0) 0 0) (row4 0 0 (c 0) 0)
        (row4 (c 2) (c 3) (c 4) (2 * c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 3 0
      else if k = 3 then M 3 1 else M 3 2)
    (fun c ↦ derEq_of_fin4 (gamma14 α) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma14_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h013 := e 0 1 3; have h023 := e 0 2 3; have h113 := e 1 1 3
      have h123 := e 1 2 3; have h203 := e 2 0 3; have h213 := e 2 1 3; have h223 := e 2 2 3
      clear e; simp only [gamma14_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hm11 : M 1 1 = M 0 0 := by linear_combination (1 / 2 : ℂ) * (h003 - h113)
      have hm22 : M 2 2 = M 0 0 := by linear_combination (1 / 2 : ℂ) * (h003 - h223)
      have h2a : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
      have hm12 : M 1 2 = 0 := eq0 h2a (by linear_combination h203 - h023)
      have hm02 : M 0 2 = 0 := eq0 h2a (by linear_combination h123 - h213)
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, hm02, h000, hm11, hm12,
        h001, hm22, h002]
      · linear_combination h013 - α * h003 + α * hm11
      · linear_combination h023 + hm02 + α * hm12
      · linear_combination h213 + α * hm02 + hm12
      · linear_combination -h003)

/-- Matrix representation of `derivEquivL14NeZero α hα c` in `basis4 (gamma14 α)`. -/
@[simp] theorem derivEquivL14NeZero_toMatrix (α : ℂ) (hα : α ≠ 0) (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma14 α)) (basis4 (gamma14 α))
      ((derivEquivL14NeZero α hα c : RightLeibnizDerivation ℂ (L14 α)) :
        L14 α →ₗ[ℂ] L14 α) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 (-c 1) (c 0) 0 0) (row4 0 0 (c 0) 0)
          (row4 (c 2) (c 3) (c 4) (2 * c 0)) := by
  simp [derivEquivL14NeZero]

/-- For `α ≠ 0`, the derivation algebra of `L₁₄(α)` has complex dimension `5`. -/
theorem finrank_derivation_L14_ne_zero (α : ℂ) (hα : α ≠ 0) :
    Module.finrank ℂ (RightLeibnizDerivation ℂ (L14 α)) = 5 :=
  finrank_derivation_of_equiv4 (gamma14 α) (derivEquivL14NeZero α hα)

/-- Explicit 7-parameter linear equivalence for `L₁₄(0)` (`d₁₁, d₁₂, d₁₃, d₂₃, d₄₁, d₄₂, d₄₃`). -/
noncomputable def derivEquivL14Zero : (Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ (L14 0) :=
  derEquiv4 (gamma14 0)
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) (c 1) (c 2) 0) (row4 (-c 1) (c 0) (c 3) 0)
        (row4 (-c 2) (-c 3) (c 0) 0) (row4 (c 4) (c 5) (c 6) (2 * c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 0 2
      else if k = 3 then M 1 2 else if k = 4 then M 3 0 else if k = 5 then M 3 1 else M 3 2)
    (fun c ↦ derEq_of_fin4 (gamma14 0) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma14_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h013 := e 0 1 3; have h023 := e 0 2 3; have h113 := e 1 1 3
      have h123 := e 1 2 3; have h223 := e 2 2 3
      clear e; simp only [gamma14_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h000, h001, h002]
      · linear_combination h013
      · linear_combination -(1 / 2 : ℂ) * h003 + (1 / 2 : ℂ) * h113
      · linear_combination h023
      · linear_combination h123
      · linear_combination -(1 / 2 : ℂ) * h003 + (1 / 2 : ℂ) * h223
      · linear_combination -h003)

/-- Matrix representation of `derivEquivL14Zero c` in `basis4 (gamma14 0)`. -/
@[simp] theorem derivEquivL14Zero_toMatrix (c : Fin 7 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma14 0)) (basis4 (gamma14 0))
      ((derivEquivL14Zero c : RightLeibnizDerivation ℂ (L14 0)) : L14 0 →ₗ[ℂ] L14 0) =
        mat4 (row4 (c 0) (c 1) (c 2) 0) (row4 (-c 1) (c 0) (c 3) 0)
          (row4 (-c 2) (-c 3) (c 0) 0) (row4 (c 4) (c 5) (c 6) (2 * c 0)) := by
  simp [derivEquivL14Zero]

/-- At `α = 0`, the derivation algebra of `L₁₄(0)` has complex dimension `7`. -/
theorem finrank_derivation_L14_zero : Module.finrank ℂ (RightLeibnizDerivation ℂ (L14 0)) = 7 :=
  finrank_derivation_of_equiv4 (gamma14 0) derivEquivL14Zero

/-- Explicit 5-parameter linear equivalence for `L₁₅` (`d₁₁, d₂₁, d₄₁, d₄₂, d₄₃`). -/
noncomputable def derivEquivL15 : (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L15 :=
  derEquiv4 gamma15
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (c 0) 0 0) (row4 0 (-c 1) (c 0) 0)
        (row4 (c 2) (c 3) (c 4) (2 * c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 3 0
      else if k = 3 then M 3 1 else M 3 2)
    (fun c ↦ derEq_of_fin4 gamma15 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma15_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h003 := e 0 0 3; have h010 := e 0 1 0; have h011 := e 0 1 1
      have h012 := e 0 1 2; have h013 := e 0 1 3; have h023 := e 0 2 3; have h103 := e 1 0 3
      have h113 := e 1 1 3; have h123 := e 1 2 3; have h203 := e 2 0 3; have h223 := e 2 2 3
      clear e; simp only [gamma15_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h010, h011, h012]
      · linear_combination -(1 / 2 : ℂ) * h023 + h123 + (1 / 2 : ℂ) * h203 + (1 / 2 : ℂ) * h223
      · linear_combination (1 / 2 : ℂ) * h223
      · linear_combination -(1 / 2 : ℂ) * h013 + (1 / 2 : ℂ) * h103 + h113
      · linear_combination (1 / 2 : ℂ) * h023 - (1 / 2 : ℂ) * h203
      · linear_combination (1 / 2 : ℂ) * h003
      · linear_combination (1 / 2 : ℂ) * h013 + (1 / 2 : ℂ) * h103
      · linear_combination -h013 + (1 / 2 : ℂ) * h023 + h103 + h113 + (1 / 2 : ℂ) * h203
      · linear_combination -h013 + h103 + h113)

/-- Matrix representation of `derivEquivL15 c` in `basis4 gamma15`. -/
@[simp] theorem derivEquivL15_toMatrix (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma15) (basis4 gamma15)
      ((derivEquivL15 c : RightLeibnizDerivation ℂ L15) : L15 →ₗ[ℂ] L15) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (c 0) 0 0) (row4 0 (-c 1) (c 0) 0)
          (row4 (c 2) (c 3) (c 4) (2 * c 0)) := by
  simp [derivEquivL15]

/-- The derivation algebra of `L₁₅` has complex dimension `5`. -/
theorem finrank_derivation_L15 : Module.finrank ℂ (RightLeibnizDerivation ℂ L15) = 5 :=
  finrank_derivation_of_equiv4 gamma15 derivEquivL15

/-- Explicit 5-parameter linear equivalence for `L₁₆` (`d₁₁, d₂₁, d₄₁, d₄₂, d₄₃`). -/
noncomputable def derivEquivL16 : (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L16 :=
  derEquiv4 gamma16
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (c 0) 0 0) (row4 0 0 (c 0) 0)
        (row4 (c 2) (c 3) (c 4) (2 * c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero]; ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero]; ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 3 0
      else if k = 3 then M 3 1 else M 3 2)
    (fun c ↦ derEq_of_fin4 gamma16 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma16_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM; have h000 := e 0 0 0; have h001 := e 0 0 1; have h002 := e 0 0 2
      have h003 := e 0 0 3; have h013 := e 0 1 3; have h023 := e 0 2 3; have h103 := e 1 0 3
      have h123 := e 1 2 3; have h203 := e 2 0 3; have h213 := e 2 1 3; have h223 := e 2 2 3
      clear e; simp only [gamma16_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
        add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, h000, h001, h002]
      · linear_combination (1 / 2 : ℂ) * h013 + (1 / 2 : ℂ) * h103
      · linear_combination -(1 / 2 : ℂ) * h123 + (1 / 2 : ℂ) * h213
      · linear_combination -h003 + (1 / 2 : ℂ) * h013 - (1 / 2 : ℂ) * h103
      · linear_combination (1 / 2 : ℂ) * h023 - (1 / 2 : ℂ) * h203
      · linear_combination (1 / 2 : ℂ) * (h023 + h123 + h203 - h213)
      · linear_combination (1 / 2 : ℂ) * h123 + (1 / 2 : ℂ) * h213
      · linear_combination -(1 / 2 : ℂ) * h003 + (1 / 2 : ℂ) * h223
      · linear_combination -h003)

/-- Matrix representation of `derivEquivL16 c` in `basis4 gamma16`. -/
@[simp] theorem derivEquivL16_toMatrix (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma16) (basis4 gamma16)
      ((derivEquivL16 c : RightLeibnizDerivation ℂ L16) : L16 →ₗ[ℂ] L16) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (c 0) 0 0) (row4 0 0 (c 0) 0)
          (row4 (c 2) (c 3) (c 4) (2 * c 0)) := by
  simp [derivEquivL16]

/-- The derivation algebra of `L₁₆` has complex dimension `5`. -/
theorem finrank_derivation_L16 : Module.finrank ℂ (RightLeibnizDerivation ℂ L16) = 5 :=
  finrank_derivation_of_equiv4 gamma16 derivEquivL16

end Papers.arxiv_2501_10887
