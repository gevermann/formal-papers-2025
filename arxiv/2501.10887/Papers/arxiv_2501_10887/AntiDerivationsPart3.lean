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

/-!
# Antiderivations of 4-Dimensional Nilpotent Complex Right Leibniz Algebras (`L₁₇`–`L₂₁`)

Explicit linear parameterizations and dimension formulas for the spaces `AntiDer(L_m)`
(`RightLeibnizRightSlotAntiDerivation ℂ L_m`) across families `L₁₇`–`L₂₁` of 4-dimensional
nilpotent complex right Leibniz algebras.

## Main declarations

- `antiDerivEquivL17`–`antiDerivEquivL21`: linear equivalences
  `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L_m` for `m = 17..21`.
- `antiDerivEquivL17_toMatrix`–`antiDerivEquivL21_toMatrix`: `@[simp]`
  matrix representations of the parameterized antiderivations in `basis4`.
- `finrank_antiDerivation_L17`–`finrank_antiDerivation_L21`: exact
  complex dimensions `Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L_m) = d`.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 774–828): Table 2
  antiderivations for `L₁₇`–`L₂₁`.

## Formalization notes

- Table 2 discrepancies for `L₁₇`–`L₂₁` in `main.tex`
  (arXiv:2501.10887, lines 774–828):
  - `L₂₀(α)` (line 813): writes `(2,2) = ((α + 1)/(α - 1)) * D_{11}` with opposite sign to
    `((1 + α)/(1 - α)) * D_{11}` (`antiDerivEquivL20`).
  - `L₂₁` (lines 819–824): writes `dim AntiDer(L₂₁) = 10` with `(2,3) = D_{23}` and
    `(3,2) = -D_{13}`; the true dimension is `9` (`finrank_antiDerivation_L21`) with
    `(1,3) = -D₃₂`, `(2,3) = D₃₁`, and `(3,2) = D₃₂` (`antiDerivEquivL21`).
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

private lemma eq_of_sub_eq {a b c d : ℂ} (h : c = d) (hd : a - b = c - d) : a = b :=
  sub_eq_zero.mp (hd.trans (sub_eq_zero.mpr h))

/-! ### Antiderivations of `L₁₇`–`L₂₁` -/

/-- Linear isomorphism `(Fin 8 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L17` parameterizing
antiderivations of `L₁₇` by `(D₁₁, D₁₂, D₂₁, D₂₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL17 :
    (Fin 8 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L17 :=
  antiDerEquiv4 gamma17
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) 0 0)
        (row4 (c 2) (c 3) 0 0)
        (row4 (c 4) (c 5) (c 3) (-c 3))
        (row4 (c 6) (c 7) (-c 0) (c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 1 0
      else if k = 3 then M 1 1 else if k = 4 then M 2 0 else if k = 5 then M 2 1
      else if k = 6 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma17 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma17_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have h02 : M 0 2 = 0 := by simpa using antiDerEq_eval h 0 1 0
      have h12 : M 1 2 = 0 := by simpa using antiDerEq_eval h 0 1 1
      have h22 : M 2 2 = M 1 1 := by simpa using antiDerEq_eval h 0 1 2
      have h32 : M 3 2 = -M 0 0 := by simpa using antiDerEq_eval h 0 1 3
      have h03 : M 0 3 = 0 := by simpa using antiDerEq_eval h 1 0 0
      have h13 : M 1 3 = 0 := by simpa using antiDerEq_eval h 1 0 1
      have h23 : M 2 3 = -M 1 1 := by simpa using antiDerEq_eval h 1 0 2
      have h33 : M 3 3 = M 0 0 := by simpa using antiDerEq_eval h 1 0 3
      apply matrix4_ext <;> simp [h02, h12, h22, h32, h03, h13, h23, h33])

@[simp] theorem antiDerivEquivL17_toMatrix (c : Fin 8 → ℂ) :
    LinearMap.toMatrix (basis4 gamma17) (basis4 gamma17)
      ((antiDerivEquivL17 c : RightLeibnizRightSlotAntiDerivation ℂ L17) : L17 →ₗ[ℂ] L17) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 (c 2) (c 3) 0 0)
          (row4 (c 4) (c 5) (c 3) (-c 3)) (row4 (c 6) (c 7) (-c 0) (c 0)) := by
  simp [antiDerivEquivL17]

/-- Complex dimension `dim AntiDer(L₁₇) = 8`. -/
theorem finrank_antiDerivation_L17 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L17) = 8 :=
  finrank_antiDerivation_of_equiv4 gamma17 antiDerivEquivL17

/-- Linear isomorphism `(Fin 8 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L18` parameterizing
antiderivations of `L₁₈` by `(D₁₁, D₁₂, D₂₁, D₂₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL18 :
    (Fin 8 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L18 :=
  antiDerEquiv4 gamma18
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) 0 0)
        (row4 (c 2) (c 3) 0 0)
        (row4 (c 4) (c 5) (c 0 + c 3) 0)
        (row4 (c 6) (c 7) (-c 2) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 1 0
      else if k = 3 then M 1 1 else if k = 4 then M 2 0 else if k = 5 then M 2 1
      else if k = 6 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma18 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma18_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 1 1 t
      have h02 : M 0 2 = 0 := by simpa using antiDerEq_eval h 0 1 0
      have h12 : M 1 2 = 0 := by simpa using antiDerEq_eval h 0 1 1
      have h22 : M 2 2 = M 0 0 + M 1 1 := by simpa using antiDerEq_eval h 0 1 2
      have h32 : M 3 2 = -M 1 0 := by simpa using antiDerEq_eval h 0 1 3
      apply matrix4_ext <;> simp [h02, h12, h22, h32, hcol3])

@[simp] theorem antiDerivEquivL18_toMatrix (c : Fin 8 → ℂ) :
    LinearMap.toMatrix (basis4 gamma18) (basis4 gamma18)
      ((antiDerivEquivL18 c : RightLeibnizRightSlotAntiDerivation ℂ L18) : L18 →ₗ[ℂ] L18) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 (c 2) (c 3) 0 0)
          (row4 (c 4) (c 5) (c 0 + c 3) 0) (row4 (c 6) (c 7) (-c 2) 0) := by
  simp [antiDerivEquivL18]

/-- Complex dimension `dim AntiDer(L₁₈) = 8`. -/
theorem finrank_antiDerivation_L18 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L18) = 8 :=
  finrank_antiDerivation_of_equiv4 gamma18 antiDerivEquivL18

/-- Linear isomorphism `(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L19` parameterizing
antiderivations of `L₁₉` by `(D₁₂, D₂₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL19 :
    (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L19 :=
  antiDerEquiv4 gamma19
    (linMat4
      (fun c ↦ mat4
        (row4 0 (c 0) 0 0)
        (row4 0 (c 1) 0 0)
        (row4 (c 2) (c 3) 0 0)
        (row4 (c 4) (c 5) 0 0))
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp)
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp))
    (fun M k ↦ if k = 0 then M 0 1 else if k = 1 then M 1 1 else if k = 2 then M 2 0
      else if k = 3 then M 2 1 else if k = 4 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma19 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma19_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol2 : ∀ t : Fin 4, M t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval h 1 1 t
      have h10 : M 1 0 = 0 := by simpa using antiDerEq_eval h 0 1 2
      have h00 : M 0 0 = 0 := by simpa using antiDerEq_eval h 0 1 3
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by
        fin_cases t <;> simpa [h00, h10] using antiDerEq_eval h 1 0 _
      apply matrix4_ext <;> simp [h00, h10, hcol2, hcol3])

@[simp] theorem antiDerivEquivL19_toMatrix (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma19) (basis4 gamma19)
      ((antiDerivEquivL19 c : RightLeibnizRightSlotAntiDerivation ℂ L19) : L19 →ₗ[ℂ] L19) =
        mat4 (row4 0 (c 0) 0 0) (row4 0 (c 1) 0 0) (row4 (c 2) (c 3) 0 0)
          (row4 (c 4) (c 5) 0 0) := by
  simp [antiDerivEquivL19]

/-- Complex dimension `dim AntiDer(L₁₉) = 6`. -/
theorem finrank_antiDerivation_L19 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L19) = 6 :=
  finrank_antiDerivation_of_equiv4 gamma19 antiDerivEquivL19

/-- Linear isomorphism `(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ (L20 α hα)` for
`α ≠ 1`, parameterizing antiderivations of `L₂₀(α)` by `(D₁₁, D₁₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL20 (α : ℂ) (hα : α ≠ 1) :
    (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ (L20 α hα) :=
  antiDerEquiv4 (gamma20 α hα)
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) 0 0)
        (row4 0 (((1 + α) / (1 - α)) * c 0) 0 0)
        (row4 (c 2) (c 3) 0 0)
        (row4 (c 4) (c 5) 0 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 2 0
      else if k = 3 then M 2 1 else if k = 4 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 (gamma20 α hα) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma20_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol2 : ∀ t : Fin 4, M t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval h 1 1 t
      have h03 : M 0 3 = 0 := by simpa using antiDerEq_eval h 0 1 0
      have h13 : M 1 3 = 0 := by simpa using antiDerEq_eval h 0 1 1
      have hden : (1 : ℂ) - α ≠ 0 := sub_ne_zero.mpr hα.symm
      have hcoeff : 1 + (1 + α) / (1 - α) ≠ 0 := by
        intro hc
        have hc' : (1 - α) + (1 + α) = 0 := by
          have hmul := congrArg (· * (1 - α)) hc
          simp only [add_mul, one_mul, zero_mul, div_mul_cancel₀ _ hden] at hmul
          exact hmul
        have h2 : (2 : ℂ) = 0 := by rw [← hc']; ring
        norm_num at h2
      have h012 : M 2 3 = -M 1 0 := by simpa using antiDerEq_eval h 0 1 2
      have h10 : M 1 0 = 0 := by
        have h102 : -((1 + α) / (1 - α) * M 1 0) = M 1 0 := by
          simpa [h012] using antiDerEq_eval h 1 0 2
        have hm : (1 + (1 + α) / (1 - α)) * M 1 0 = 0 := eq_of_sub_eq h102.symm (by ring)
        exact (mul_eq_zero.mp hm).resolve_left hcoeff
      have h23 : M 2 3 = 0 := by simp [h012, h10]
      have h013 : M 3 3 = -(M 0 0 * ((1 + α) / (1 - α))) + M 1 1 := by
        simpa using antiDerEq_eval h 0 1 3
      have h33 : M 3 3 = 0 := by
        have h103 : ((1 + α) / (1 - α)) * M 3 3 = M 0 0 * ((1 + α) / (1 - α)) + -M 1 1 := by
          simpa using antiDerEq_eval h 1 0 3
        rw [h013] at h103
        have hm : (1 + (1 + α) / (1 - α)) * M 3 3 = 0 := by
          rw [h013]
          exact eq_of_sub_eq h103 (by ring)
        exact (mul_eq_zero.mp hm).resolve_left hcoeff
      have h11 : ((1 + α) / (1 - α)) * M 0 0 = M 1 1 := by
        rw [h33] at h013
        exact eq_of_sub_eq h013 (by ring)
      apply matrix4_ext <;> simp [h03, h13, h10, h23, h33, h11, hcol2])

@[simp] theorem antiDerivEquivL20_toMatrix (α : ℂ) (hα : α ≠ 1) (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma20 α hα)) (basis4 (gamma20 α hα))
      ((antiDerivEquivL20 α hα c : RightLeibnizRightSlotAntiDerivation ℂ (L20 α hα)) :
        L20 α hα →ₗ[ℂ] L20 α hα) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (((1 + α) / (1 - α)) * c 0) 0 0)
          (row4 (c 2) (c 3) 0 0) (row4 (c 4) (c 5) 0 0) := by
  simp [antiDerivEquivL20]

/-- Complex dimension `dim AntiDer(L₂₀(α)) = 6` for `α ≠ 1`. -/
theorem finrank_antiDerivation_L20 (α : ℂ) (hα : α ≠ 1) :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ (L20 α hα)) = 6 :=
  finrank_antiDerivation_of_equiv4 (gamma20 α hα) (antiDerivEquivL20 α hα)

/-- Linear isomorphism `(Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L21` parameterizing
antiderivations of `L₂₁` by `(D₁₁, D₁₂, D₂₁, D₃₁, D₃₂, D₃₃, D₄₁, D₄₂, D₄₃)`. -/
noncomputable def antiDerivEquivL21 :
    (Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L21 :=
  antiDerEquiv4 gamma21
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) (-c 4) 0)
        (row4 (c 2) (-c 0) (c 3) 0)
        (row4 (c 3) (c 4) (c 5) 0)
        (row4 (c 6) (c 7) (c 8) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 1 0
      else if k = 3 then M 2 0 else if k = 4 then M 2 1 else if k = 5 then M 2 2
      else if k = 6 then M 3 0 else if k = 7 then M 3 1 else M 3 2)
    (fun _ ↦ antiDerEq_of_fin4 gamma21 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma21_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 2 2 t
      have h11 : -M 0 0 = M 1 1 := by
        have h013 : (0 : ℂ) = M 0 0 + M 1 1 := by simpa [hcol3] using antiDerEq_eval h 0 1 3
        exact eq_of_sub_eq h013 (by ring)
      have h02 : -M 2 1 = M 0 2 := by
        have h123 := antiDerEq_eval h 1 2 3
        simp at h123
        exact eq_of_sub_eq h123.symm (by ring)
      have h12 : M 2 0 = M 1 2 := by
        have h023 : (0 : ℂ) = M 1 2 + -M 2 0 := by simpa using antiDerEq_eval h 0 2 3
        exact eq_of_sub_eq h023 (by ring)
      apply matrix4_ext <;> simp [h11, h02, h12, hcol3])

@[simp] theorem antiDerivEquivL21_toMatrix (c : Fin 9 → ℂ) :
    LinearMap.toMatrix (basis4 gamma21) (basis4 gamma21)
      ((antiDerivEquivL21 c : RightLeibnizRightSlotAntiDerivation ℂ L21) : L21 →ₗ[ℂ] L21) =
        mat4 (row4 (c 0) (c 1) (-c 4) 0) (row4 (c 2) (-c 0) (c 3) 0)
          (row4 (c 3) (c 4) (c 5) 0) (row4 (c 6) (c 7) (c 8) 0) := by
  simp [antiDerivEquivL21]

/-- Complex dimension `dim AntiDer(L₂₁) = 9`. -/
theorem finrank_antiDerivation_L21 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L21) = 9 :=
  finrank_antiDerivation_of_equiv4 gamma21 antiDerivEquivL21

end Papers.arxiv_2501_10887
