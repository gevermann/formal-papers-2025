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
# Derivations of 4-Dimensional Nilpotent Complex Right Leibniz Algebras (`L₁₇`–`L₂₁`)

Explicit linear parameterizations and dimensions of `Der(Lₘ)` (`RightLeibnizDerivation ℂ Lₘ`)
for families `L₁₇`–`L₂₁` of 4-dimensional nilpotent complex right Leibniz algebras.

## Main declarations

- `derivEquivL17`–`derivEquivL21` (including `derivEquivL20`): explicit linear equivalences
  `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ Lₘ`.
- `derivEquivL17_toMatrix`, `derivEquivL18_toMatrix`, `derivEquivL19_toMatrix`,
  `derivEquivL20_toMatrix`, `derivEquivL21_toMatrix`: `@[simp]` matrix representations of
  `derivEquivL17`–`derivEquivL21`.
- `finrank_derivation_L17`–`finrank_derivation_L21` (including `finrank_derivation_L20`): exact
  complex dimensions of `RightLeibnizDerivation ℂ Lₘ`.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 505–559): Section 3 Table 1
  derivation spaces `Der(L₁₇)`–`Der(L₂₁)` and dimensions.

## Formalization notes

- Families `L₁₇`–`L₂₁` match Table 1 (`main.tex`,
  arXiv:2501.10887, lines 505–559), with `L₂₀(α)` restricted to `α ≠ 1`.
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i <;> assumption

/-! ### Family L₁₇ -/

/-- Explicit 6-parameter linear equivalence `(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L17`
with parameters `(d₁₁, d₂₂, d₃₁, d₃₂, d₄₁, d₄₂)`. -/
noncomputable def derivEquivL17 : (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L17 :=
  derEquiv4 gamma17
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 0 (c 1) 0 0) (row4 (c 2) (c 3) (c 0 + c 1) 0)
        (row4 (c 4) (c 5) 0 (c 0 + c 1)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 1 else if k = 2 then M 2 0
      else if k = 3 then M 2 1 else if k = 4 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma17 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma17_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add]))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM
      have h002 := e 0 0 2; have h010 := e 0 1 0; have h011 := e 0 1 1; have h012 := e 0 1 2
      have h013 := e 0 1 3; have h100 := e 1 0 0; have h101 := e 1 0 1; have h102 := e 1 0 2
      have h103 := e 1 0 3; have h112 := e 1 1 2
      clear e
      simp only [gamma17_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte]
      · exact h112
      · exact h010.symm
      · exact h100.symm
      · exact h002
      · exact h011.symm
      · exact h101.symm
      · exact h012.symm
      · exact h102.symm
      · exact h013.symm
      · exact h103.symm)

/-- Matrix representation of `derivEquivL17 c` in `basis4 gamma17`. -/
@[simp] theorem derivEquivL17_toMatrix (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma17) (basis4 gamma17)
      ((derivEquivL17 c : RightLeibnizDerivation ℂ L17) : L17 →ₗ[ℂ] L17) =
        mat4 (row4 (c 0) 0 0 0) (row4 0 (c 1) 0 0) (row4 (c 2) (c 3) (c 0 + c 1) 0)
          (row4 (c 4) (c 5) 0 (c 0 + c 1)) := by
  simp [derivEquivL17]

/-- The derivation algebra of `L₁₇` has complex dimension `6`. -/
theorem finrank_derivation_L17 : Module.finrank ℂ (RightLeibnizDerivation ℂ L17) = 6 :=
  finrank_derivation_of_equiv4 gamma17 derivEquivL17

/-! ### Family L₁₈ -/

/-- Explicit 7-parameter linear equivalence `(Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L18`
with parameters `(d₁₁, d₁₂, d₂₂, d₃₁, d₃₂, d₄₁, d₄₂)`. -/
noncomputable def derivEquivL18 : (Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L18 :=
  derEquiv4 gamma18
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 3) (c 4) (c 0 + c 2) 0)
        (row4 (c 5) (c 6) 0 (2 * c 2)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 1 1
      else if k = 3 then M 2 0 else if k = 4 then M 2 1 else if k = 5 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma18 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma18_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM
      have h010 := e 0 1 0; have h011 := e 0 1 1; have h012 := e 0 1 2; have h013 := e 0 1 3
      have h103 := e 1 0 3; have h110 := e 1 1 0; have h111 := e 1 1 1; have h112 := e 1 1 2
      have h113 := e 1 1 3
      clear e
      simp only [gamma18_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte]
      · exact h010.symm
      · exact h110.symm
      · linear_combination (1 / 2 : ℂ) * h013 + (1 / 2 : ℂ) * h103
      · exact h011.symm
      · exact h111.symm
      · exact h012.symm
      · linear_combination -h112
      · linear_combination -(1 / 2 : ℂ) * h013 + (1 / 2 : ℂ) * h103
      · linear_combination -h113)

/-- Matrix representation of `derivEquivL18 c` in `basis4 gamma18`. -/
@[simp] theorem derivEquivL18_toMatrix (c : Fin 7 → ℂ) :
    LinearMap.toMatrix (basis4 gamma18) (basis4 gamma18)
      ((derivEquivL18 c : RightLeibnizDerivation ℂ L18) : L18 →ₗ[ℂ] L18) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 3) (c 4) (c 0 + c 2) 0)
          (row4 (c 5) (c 6) 0 (2 * c 2)) := by
  simp [derivEquivL18]

/-- The derivation algebra of `L₁₈` has complex dimension `7`. -/
theorem finrank_derivation_L18 : Module.finrank ℂ (RightLeibnizDerivation ℂ L18) = 7 :=
  finrank_derivation_of_equiv4 gamma18 derivEquivL18

/-! ### Family L₁₉ -/

/-- Explicit 7-parameter linear equivalence `(Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L19`
with parameters `(d₁₁, d₁₂, d₂₂, d₃₁, d₃₂, d₄₁, d₄₂)`. -/
noncomputable def derivEquivL19 : (Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L19 :=
  derEquiv4 gamma19
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 3) (c 4) (2 * c 2) 0)
        (row4 (c 5) (c 6) (c 1) (c 0 + c 2)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 1 1
      else if k = 3 then M 2 0 else if k = 4 then M 2 1 else if k = 5 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 gamma19 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma19_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add]; ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM
      have h003 := e 0 0 3; have h100 := e 1 0 0; have h101 := e 1 0 1; have h102 := e 1 0 2
      have h103 := e 1 0 3; have h110 := e 1 1 0; have h111 := e 1 1 1; have h112 := e 1 1 2
      have h113 := e 1 1 3
      clear e
      simp only [gamma19_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte]
      · exact h110.symm
      · exact h100.symm
      · exact h003
      · exact h111.symm
      · exact h101.symm
      · linear_combination -h112
      · linear_combination h003 - h102
      · exact h113.symm
      · exact h103.symm)

/-- Matrix representation of `derivEquivL19 c` in `basis4 gamma19`. -/
@[simp] theorem derivEquivL19_toMatrix (c : Fin 7 → ℂ) :
    LinearMap.toMatrix (basis4 gamma19) (basis4 gamma19)
      ((derivEquivL19 c : RightLeibnizDerivation ℂ L19) : L19 →ₗ[ℂ] L19) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 3) (c 4) (2 * c 2) 0)
          (row4 (c 5) (c 6) (c 1) (c 0 + c 2)) := by
  simp [derivEquivL19]

/-- The derivation algebra of `L₁₉` has complex dimension `7`. -/
theorem finrank_derivation_L19 : Module.finrank ℂ (RightLeibnizDerivation ℂ L19) = 7 :=
  finrank_derivation_of_equiv4 gamma19 derivEquivL19

/-! ### Family L₂₀(α) -/

/-- Explicit 7-parameter linear equivalence
`(Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ (L20 α hα)` for `α ≠ 1` with parameters
`(d₁₁, d₁₂, d₂₂, d₃₁, d₃₂, d₄₁, d₄₂)`. -/
noncomputable def derivEquivL20 (α : ℂ) (hα : α ≠ 1) :
    (Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ (L20 α hα) :=
  derEquiv4 (gamma20 α hα)
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 3) (c 4) (2 * c 2) 0)
        (row4 (c 5) (c 6) ((2 / (1 - α)) * c 1) (c 0 + c 2)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 1 1
      else if k = 3 then M 2 0 else if k = 4 then M 2 1 else if k = 5 then M 3 0 else M 3 1)
    (fun c ↦ derEq_of_fin4 (gamma20 α hα) _ (by
      have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [Fin.isValue, gamma20_apply, one_ne_zero, zero_ne_one, and_self, and_true,
          and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero, row4_one,
          row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
          div_eq_mul_inv] <;>
        (first | ring1 | linear_combination c 1 * inv_mul_cancel₀ hne)))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
      have hsum : (1 + α) / (1 - α) + 1 = 2 / (1 - α) := by
        calc (1 + α) / (1 - α) + 1 = (1 + α) / (1 - α) + (1 - α) / (1 - α) := by rw [div_self hne]
          _ = 2 / (1 - α) := by rw [← add_div]; ring_nf
      have e := derEq_eval hM
      have h003 := e 0 0 3; have h010 := e 0 1 0; have h011 := e 0 1 1; have h012 := e 0 1 2
      have h013 := e 0 1 3; have h110 := e 1 1 0; have h111 := e 1 1 1; have h112 := e 1 1 2
      have h113 := e 1 1 3
      clear e
      simp only [gamma20_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hm10 : M 1 0 = 0 := by
        have hfac : (2 : ℂ) / (1 - α) * M 1 0 = 0 := by
          calc (2 : ℂ) / (1 - α) * M 1 0 = ((1 + α) / (1 - α) + 1) * M 1 0 := by rw [hsum]
            _ = 0 := by linear_combination -h003
        exact (mul_eq_zero.mp hfac).resolve_left (div_ne_zero two_ne_zero hne)
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte]
      · exact h110.symm
      · exact h010.symm
      · exact hm10.symm
      · exact h111.symm
      · exact h011.symm
      · linear_combination -h112
      · linear_combination -h012 - hm10
      · calc (2 : ℂ) / (1 - α) * M 0 1 = ((1 + α) / (1 - α) + 1) * M 0 1 := by rw [hsum]
          _ = M 3 2 := by linear_combination -h113
      · exact h013.symm)

/-- Matrix representation of `derivEquivL20 α hα c` in `basis4 (gamma20 α hα)`. -/
@[simp] theorem derivEquivL20_toMatrix (α : ℂ) (hα : α ≠ 1) (c : Fin 7 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma20 α hα)) (basis4 (gamma20 α hα))
      ((derivEquivL20 α hα c : RightLeibnizDerivation ℂ (L20 α hα)) :
        L20 α hα →ₗ[ℂ] L20 α hα) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 3) (c 4) (2 * c 2) 0)
          (row4 (c 5) (c 6) ((2 / (1 - α)) * c 1) (c 0 + c 2)) := by
  simp [derivEquivL20]

/-- For `α ≠ 1`, the derivation algebra of `L₂₀(α)` has complex dimension `7`. -/
theorem finrank_derivation_L20 (α : ℂ) (hα : α ≠ 1) :
    Module.finrank ℂ (RightLeibnizDerivation ℂ (L20 α hα)) = 7 :=
  finrank_derivation_of_equiv4 (gamma20 α hα) (derivEquivL20 α hα)

/-! ### Family L₂₁ -/

/-- Explicit 7-parameter linear equivalence `(Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L21`
with parameters `(d₁₁, d₁₂, d₂₁, d₂₂, d₄₁, d₄₂, d₄₃)`. -/
noncomputable def derivEquivL21 : (Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ L21 :=
  derEquiv4 gamma21
    (linMat4
      (fun c ↦ mat4 (row4 (c 0) (c 1) 0 0) (row4 (c 2) (c 3) 0 0)
        (row4 0 0 ((c 0 + c 3) / 2) 0) (row4 (c 4) (c 5) (c 6) (c 0 + c 3)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
          add_zero] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul, mul_zero] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 1 0
      else if k = 3 then M 1 1 else if k = 4 then M 3 0 else if k = 5 then M 3 1 else M 3 2)
    (fun c ↦ derEq_of_fin4 gamma21 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, gamma21_apply, one_ne_zero, zero_ne_one, and_self, and_true,
        and_false, ↓reduceIte, Fin.reduceEq, linMat4_apply, mat4_apply, row4_zero,
        row4_one, row4_two, row4_three, zero_mul, mul_zero, one_mul, mul_one, add_zero,
        zero_add] <;> ring))
    (fun c ↦ by ext k; fin_cases k <;> simp)
    (fun M hM ↦ by
      have e := derEq_eval hM
      have h010 := e 0 1 0; have h011 := e 0 1 1; have h012 := e 0 1 2; have h013 := e 0 1 3
      have h023 := e 0 2 3; have h123 := e 1 2 3; have h203 := e 2 0 3; have h213 := e 2 1 3
      have h223 := e 2 2 3
      clear e
      simp only [gamma21_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      apply matrix4_ext <;> simp only [linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two,
        row4_three, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte]
      · linear_combination -(1 / 2 : ℂ) * h123 + (1 / 2 : ℂ) * h213
      · exact h010.symm
      · linear_combination (1 / 2 : ℂ) * h023 - (1 / 2 : ℂ) * h203
      · exact h011.symm
      · linear_combination (1 / 2 : ℂ) * h023 + (1 / 2 : ℂ) * h203
      · linear_combination (1 / 2 : ℂ) * h123 + (1 / 2 : ℂ) * h213
      · linear_combination -(1 / 2 : ℂ) * h013 + (1 / 2 : ℂ) * h223
      · exact h012.symm
      · exact h013.symm)

/-- Matrix representation of `derivEquivL21 c` in `basis4 gamma21`. -/
@[simp] theorem derivEquivL21_toMatrix (c : Fin 7 → ℂ) :
    LinearMap.toMatrix (basis4 gamma21) (basis4 gamma21)
      ((derivEquivL21 c : RightLeibnizDerivation ℂ L21) : L21 →ₗ[ℂ] L21) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 (c 2) (c 3) 0 0) (row4 0 0 ((c 0 + c 3) / 2) 0)
          (row4 (c 4) (c 5) (c 6) (c 0 + c 3)) := by
  simp [derivEquivL21]

/-- The derivation algebra of `L₂₁` has complex dimension `7`. -/
theorem finrank_derivation_L21 : Module.finrank ℂ (RightLeibnizDerivation ℂ L21) = 7 :=
  finrank_derivation_of_equiv4 gamma21 derivEquivL21

end Papers.arxiv_2501_10887
