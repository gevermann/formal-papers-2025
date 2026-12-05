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
# Antiderivations of 4-Dimensional Nilpotent Complex Right Leibniz Algebras (`L₉`–`L₁₆`)

Explicit linear parameterizations and dimension formulas for the spaces `AntiDer(L_m)`
(`RightLeibnizRightSlotAntiDerivation ℂ L_m`) across families `L₉`–`L₁₆` of 4-dimensional
nilpotent complex right Leibniz algebras.

## Main declarations

- `antiDerivEquivL9`–`antiDerivEquivL16`: linear equivalences
  `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L_m` for `m = 9..16`.
- `antiDerivEquivL9_toMatrix`–`antiDerivEquivL16_toMatrix`: `@[simp]`
  matrix representations of the parameterized antiderivations in `basis4`.
- `finrank_antiDerivation_L9`–`finrank_antiDerivation_L16`: exact
  complex dimensions `Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L_m) = d`.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 710–773): Table 2
  antiderivations for `L₉`–`L₁₆`.

## Formalization notes

- Table 2 discrepancies for `L₉`–`L₁₆` in `main.tex`
  (arXiv:2501.10887, lines 710–773):
  - `L₁₁` (lines 727–732): writes a 7-dimensional family with independent `D_{11}, D_{12}`; the
    true family is 6-dimensional (`finrank_antiDerivation_L11`) with `(1,1) = -2 * D₂₁ - D₂₂` and
    `(1,2) = D₂₁` (`antiDerivEquivL11`).
  - `L₁₄(α)` (line 753): writes `(2,2) = D_{11} - (D_{12} + D_{21})/α`, dividing by `α` and
    reversing signs; uniformly for all `α : ℂ`, `(2,1) = D₁₂ + α * (D₁₁ + D₂₂)`
    (`antiDerivEquivL14`).
  - `L₁₆` (line 769): writes `(2,2) = -D_{11} + D_{12}` instead of `-D_{11} - D_{12}`
    (`antiDerivEquivL16`).
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

private lemma eq_of_sub_eq {a b c d : ℂ} (h : c = d) (hd : a - b = c - d) : a = b :=
  sub_eq_zero.mp (hd.trans (sub_eq_zero.mpr h))

/-! ### Antiderivations of `L₉`–`L₁₆` -/

/-- Linear isomorphism `(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L9` parameterizing
antiderivations of `L₉` by `(D₁₁, D₂₁, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL9 :
    (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L9 :=
  antiDerEquiv4 gamma9
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) 0 0 0)
        (row4 (c 1) (-2 * c 0) 0 0)
        (row4 (c 2) (c 3) (-c 0) 0)
        (row4 (c 4) (c 5) (4 * c 0 + c 1 + c 3) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 2 0
      else if k = 3 then M 2 1 else if k = 4 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma9 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma9_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have h02 : M 0 2 = 0 := by simpa using antiDerEq_eval h 1 0 0
      have h12 : M 1 2 = 0 := by simpa using antiDerEq_eval h 1 0 1
      have h01 : M 0 1 = 0 := by simpa [h12] using antiDerEq_eval h 1 2 3
      have h22 : -M 0 0 = M 2 2 := by
        have h023 := antiDerEq_eval h 0 2 3
        simp [h02, h12, hcol3] at h023
        exact eq_of_sub_eq h023.symm (by ring)
      have h11 : -(2 * M 0 0) = M 1 1 := by
        have h102 : -M 0 0 = M 0 0 + M 1 1 := by
          simpa [← h22] using antiDerEq_eval h 1 0 2
        exact eq_of_sub_eq h102 (by ring)
      have h32 : 4 * M 0 0 + M 1 0 + M 2 1 = M 3 2 := by
        have h103 := antiDerEq_eval h 1 0 3
        simp [h01, ← h11] at h103
        exact eq_of_sub_eq h103.symm (by ring)
      apply matrix4_ext <;> simp [h01, h02, h12, h22, h11, h32, hcol3])

@[simp] theorem antiDerivEquivL9_toMatrix (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma9) (basis4 gamma9)
      ((antiDerivEquivL9 c : RightLeibnizRightSlotAntiDerivation ℂ L9) : L9 →ₗ[ℂ] L9) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (-2 * c 0) 0 0) (row4 (c 2) (c 3) (-c 0) 0)
          (row4 (c 4) (c 5) (4 * c 0 + c 1 + c 3) 0) := by
  simp [antiDerivEquivL9]

/-- Complex dimension `dim AntiDer(L₉) = 6`. -/
theorem finrank_antiDerivation_L9 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L9) = 6 :=
  finrank_antiDerivation_of_equiv4 gamma9 antiDerivEquivL9

/-- Linear isomorphism `(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L10` parameterizing
antiderivations of `L₁₀` by `(D₁₁, D₂₁, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL10 :
    (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L10 :=
  antiDerEquiv4 gamma10
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) 0 0 0)
        (row4 (c 1) (-2 * c 0) 0 0)
        (row4 (c 2) (c 3) (-c 0) 0)
        (row4 (c 4) (c 5) (c 1 + c 3) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 2 0
      else if k = 3 then M 2 1 else if k = 4 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma10 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma10_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have h02 : M 0 2 = 0 := by simpa using antiDerEq_eval h 1 0 0
      have h12 : M 1 2 = 0 := by simpa using antiDerEq_eval h 1 0 1
      have h01 : M 0 1 = 0 := by simpa [h12] using antiDerEq_eval h 1 2 3
      have h22 : -M 0 0 = M 2 2 := by
        have h023 := antiDerEq_eval h 0 2 3
        simp [h02, hcol3] at h023
        exact eq_of_sub_eq h023.symm (by ring)
      have h11 : -(2 * M 0 0) = M 1 1 := by
        have h102 : -M 0 0 = M 0 0 + M 1 1 := by
          simpa [← h22] using antiDerEq_eval h 1 0 2
        exact eq_of_sub_eq h102 (by ring)
      have h32 : M 1 0 + M 2 1 = M 3 2 := by
        have h103 := antiDerEq_eval h 1 0 3
        simp [h01] at h103
        exact eq_of_sub_eq h103.symm (by ring)
      apply matrix4_ext <;> simp [h01, h02, h12, h22, h11, h32, hcol3])

@[simp] theorem antiDerivEquivL10_toMatrix (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma10) (basis4 gamma10)
      ((antiDerivEquivL10 c : RightLeibnizRightSlotAntiDerivation ℂ L10) : L10 →ₗ[ℂ] L10) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (-2 * c 0) 0 0) (row4 (c 2) (c 3) (-c 0) 0)
          (row4 (c 4) (c 5) (c 1 + c 3) 0) := by
  simp [antiDerivEquivL10]

/-- Complex dimension `dim AntiDer(L₁₀) = 6`. -/
theorem finrank_antiDerivation_L10 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L10) = 6 :=
  finrank_antiDerivation_of_equiv4 gamma10 antiDerivEquivL10

/-- Linear isomorphism `(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L11` parameterizing
antiderivations of `L₁₁` by `(D₂₁, D₂₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL11 :
    (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L11 :=
  antiDerEquiv4 gamma11
    (linMat4
      (fun c ↦ mat4
        (row4 (-2 * c 0 - c 1) (c 0) 0 0)
        (row4 (c 0) (c 1) 0 0)
        (row4 (c 2) (c 3) 0 0)
        (row4 (c 4) (c 5) 0 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 1 0 else if k = 1 then M 1 1 else if k = 2 then M 2 0
      else if k = 3 then M 2 1 else if k = 4 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma11 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma11_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have hcol2 : ∀ t : Fin 4, M t 2 = 0 := fun t ↦ by
        simpa [hcol3] using antiDerEq_eval h 1 1 t
      have h01 : M 0 1 = M 1 0 := by
        have h013 := antiDerEq_eval h 0 1 3
        simp [hcol2] at h013
        exact eq_of_sub_eq h013.symm (by ring)
      have h00 : -(2 * M 1 0) - M 1 1 = M 0 0 := by
        have h012 : (0 : ℂ) = M 0 0 + (M 1 1 + M 1 0 * 2) := by
          simpa [hcol2] using antiDerEq_eval h 0 1 2
        exact eq_of_sub_eq h012 (by ring)
      apply matrix4_ext <;> simp [h01, h00, hcol2, hcol3])

@[simp] theorem antiDerivEquivL11_toMatrix (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma11) (basis4 gamma11)
      ((antiDerivEquivL11 c : RightLeibnizRightSlotAntiDerivation ℂ L11) : L11 →ₗ[ℂ] L11) =
        mat4 (row4 (-2 * c 0 - c 1) (c 0) 0 0) (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) 0 0) (row4 (c 4) (c 5) 0 0) := by
  simp [antiDerivEquivL11]

/-- Complex dimension `dim AntiDer(L₁₁) = 6`. -/
theorem finrank_antiDerivation_L11 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L11) = 6 :=
  finrank_antiDerivation_of_equiv4 gamma11 antiDerivEquivL11

/-- Linear isomorphism `(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L12` parameterizing
antiderivations of `L₁₂` by `(D₁₂, D₂₁, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL12 :
    (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L12 :=
  antiDerEquiv4 gamma12
    (linMat4
      (fun c ↦ mat4
        (row4 0 (c 0) 0 0)
        (row4 (c 1) (-c 1) 0 0)
        (row4 (c 2) (c 3) 0 0)
        (row4 (c 4) (c 5) 0 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 1 else if k = 1 then M 1 0 else if k = 2 then M 2 0
      else if k = 3 then M 2 1 else if k = 4 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma12 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma12_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol2 : ∀ t : Fin 4, M t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval h 1 1 t
      have h00 : M 0 0 = 0 := by simpa [hcol2] using antiDerEq_eval h 0 1 3
      have h11 : -M 1 0 = M 1 1 := by
        have h012 : (0 : ℂ) = M 1 1 + M 1 0 := by simpa [hcol2] using antiDerEq_eval h 0 1 2
        exact eq_of_sub_eq h012 (by ring)
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by
        fin_cases t <;> simpa [h00, ← h11] using antiDerEq_eval h 1 0 _
      apply matrix4_ext <;> simp [h00, h11, hcol2, hcol3])

@[simp] theorem antiDerivEquivL12_toMatrix (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma12) (basis4 gamma12)
      ((antiDerivEquivL12 c : RightLeibnizRightSlotAntiDerivation ℂ L12) : L12 →ₗ[ℂ] L12) =
        mat4 (row4 0 (c 0) 0 0) (row4 (c 1) (-c 1) 0 0) (row4 (c 2) (c 3) 0 0)
          (row4 (c 4) (c 5) 0 0) := by
  simp [antiDerivEquivL12]

/-- Complex dimension `dim AntiDer(L₁₂) = 6`. -/
theorem finrank_antiDerivation_L12 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L12) = 6 :=
  finrank_antiDerivation_of_equiv4 gamma12 antiDerivEquivL12

/-- Linear isomorphism `(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ (L13 α)` for all
`α : ℂ`,
parameterizing antiderivations of `L₁₃(α)` by `(D₁₁, D₂₁, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL13 (α : ℂ) :
    (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ (L13 α) :=
  antiDerEquiv4 (gamma13 α)
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (-α * c 0) 0 0)
        (row4 (c 1) (-c 1) 0 0)
        (row4 (c 2) (c 3) 0 0)
        (row4 (c 4) (c 5) 0 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 2 0
      else if k = 3 then M 2 1 else if k = 4 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 (gamma13 α) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma13_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol2 : ∀ t : Fin 4, M t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 1 1 t
      have h01 : -(α * M 0 0) = M 0 1 := by
        have h012 : (0 : ℂ) = M 0 1 + M 0 0 * α := by simpa [hcol3] using antiDerEq_eval h 0 1 2
        exact eq_of_sub_eq h012 (by ring)
      have h11 : -M 1 0 = M 1 1 := by
        have h013 : (0 : ℂ) = M 1 1 + M 1 0 := by simpa [hcol3] using antiDerEq_eval h 0 1 3
        exact eq_of_sub_eq h013 (by ring)
      apply matrix4_ext <;> simp [h01, h11, hcol2, hcol3])

@[simp] theorem antiDerivEquivL13_toMatrix (α : ℂ) (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma13 α)) (basis4 (gamma13 α))
      ((antiDerivEquivL13 α c : RightLeibnizRightSlotAntiDerivation ℂ (L13 α)) :
        L13 α →ₗ[ℂ] L13 α) =
        mat4 (row4 (c 0) (-α * c 0) 0 0) (row4 (c 1) (-c 1) 0 0) (row4 (c 2) (c 3) 0 0)
          (row4 (c 4) (c 5) 0 0) := by
  simp [antiDerivEquivL13]

/-- Complex dimension `dim AntiDer(L₁₃(α)) = 6` for every `α : ℂ`. -/
theorem finrank_antiDerivation_L13 (α : ℂ) :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ (L13 α)) = 6 :=
  finrank_antiDerivation_of_equiv4 (gamma13 α) (antiDerivEquivL13 α)

/-- Linear isomorphism `(Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ (L14 α)` uniformly
for all `α : ℂ`, parameterizing antiderivations of `L₁₄(α)` by
`(D₁₁, D₁₂, D₁₃, D₂₂, D₂₃, D₃₃, D₄₁, D₄₂, D₄₃)`. -/
noncomputable def antiDerivEquivL14 (α : ℂ) :
    (Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ (L14 α) :=
  antiDerEquiv4 (gamma14 α)
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) (c 2) 0)
        (row4 (c 1 + α * (c 0 + c 3)) (c 3) (c 4) 0)
        (row4 (c 2 + α * c 4) (-α * c 2 + c 4) (c 5) 0)
        (row4 (c 6) (c 7) (c 8) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 0 2
      else if k = 3 then M 1 1 else if k = 4 then M 1 2 else if k = 5 then M 2 2
      else if k = 6 then M 3 0 else if k = 7 then M 3 1 else M 3 2)
    (fun _ ↦ antiDerEq_of_fin4 (gamma14 α) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma14_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have h10 : M 0 1 + α * (M 0 0 + M 1 1) = M 1 0 := by
        have h013 := antiDerEq_eval h 0 1 3
        simp [hcol3] at h013
        exact eq_of_sub_eq h013.symm (by ring)
      have h20 : M 0 2 + α * M 1 2 = M 2 0 := by
        have h023 := antiDerEq_eval h 0 2 3
        simp at h023
        exact eq_of_sub_eq h023.symm (by ring)
      have h21 : -(α * M 0 2) + M 1 2 = M 2 1 := by
        have h123 := antiDerEq_eval h 1 2 3
        simp at h123
        exact eq_of_sub_eq h123.symm (by ring)
      apply matrix4_ext <;> simp [h10, h20, h21, hcol3])

@[simp] theorem antiDerivEquivL14_toMatrix (α : ℂ) (c : Fin 9 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma14 α)) (basis4 (gamma14 α))
      ((antiDerivEquivL14 α c : RightLeibnizRightSlotAntiDerivation ℂ (L14 α)) :
        L14 α →ₗ[ℂ] L14 α) =
        mat4 (row4 (c 0) (c 1) (c 2) 0)
          (row4 (c 1 + α * (c 0 + c 3)) (c 3) (c 4) 0)
          (row4 (c 2 + α * c 4) (-α * c 2 + c 4) (c 5) 0)
          (row4 (c 6) (c 7) (c 8) 0) := by
  simp [antiDerivEquivL14]

/-- Complex dimension `dim AntiDer(L₁₄(α)) = 9` for every `α : ℂ`. -/
theorem finrank_antiDerivation_L14 (α : ℂ) :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ (L14 α)) = 9 :=
  finrank_antiDerivation_of_equiv4 (gamma14 α) (antiDerivEquivL14 α)

/-- Linear isomorphism `(Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L15` parameterizing
antiderivations of `L₁₅` by `(D₁₁, D₁₂, D₁₃, D₂₁, D₂₂, D₃₁, D₄₁, D₄₂, D₄₃)`. -/
noncomputable def antiDerivEquivL15 :
    (Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L15 :=
  antiDerEquiv4 gamma15
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) (c 2) 0)
        (row4 (c 3) (c 4) (c 1 + c 2) 0)
        (row4 (c 5) (-c 0 + c 3 - c 4) (c 0 - c 1 - c 2) 0)
        (row4 (c 6) (c 7) (c 8) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 0 2
      else if k = 3 then M 1 0 else if k = 4 then M 1 1 else if k = 5 then M 2 0
      else if k = 6 then M 3 0 else if k = 7 then M 3 1 else M 3 2)
    (fun _ ↦ antiDerEq_of_fin4 gamma15 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma15_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 1 1 t
      have h12 : M 0 1 + M 0 2 = M 1 2 := by
        have h123 : (0 : ℂ) = -M 0 2 - M 0 1 + M 1 2 := by simpa using antiDerEq_eval h 1 2 3
        exact eq_of_sub_eq h123 (by ring)
      have h21 : -M 0 0 + M 1 0 - M 1 1 = M 2 1 := by
        have h013 : (0 : ℂ) = M 0 0 + (M 1 1 - M 1 0) + M 2 1 := by
          simpa [hcol3] using antiDerEq_eval h 0 1 3
        exact eq_of_sub_eq h013 (by ring)
      have h22 : M 0 0 - M 0 1 - M 0 2 = M 2 2 := by
        have h023 : (0 : ℂ) = -M 0 0 + (M 0 1 + M 0 2) + M 2 2 := by
          simpa [hcol3, ← h12] using antiDerEq_eval h 0 2 3
        exact eq_of_sub_eq h023 (by ring)
      apply matrix4_ext <;> simp [h12, h21, h22, hcol3])

@[simp] theorem antiDerivEquivL15_toMatrix (c : Fin 9 → ℂ) :
    LinearMap.toMatrix (basis4 gamma15) (basis4 gamma15)
      ((antiDerivEquivL15 c : RightLeibnizRightSlotAntiDerivation ℂ L15) : L15 →ₗ[ℂ] L15) =
        mat4 (row4 (c 0) (c 1) (c 2) 0) (row4 (c 3) (c 4) (c 1 + c 2) 0)
          (row4 (c 5) (-c 0 + c 3 - c 4) (c 0 - c 1 - c 2) 0) (row4 (c 6) (c 7) (c 8) 0) := by
  simp [antiDerivEquivL15]

/-- Complex dimension `dim AntiDer(L₁₅) = 9`. -/
theorem finrank_antiDerivation_L15 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L15) = 9 :=
  finrank_antiDerivation_of_equiv4 gamma15 antiDerivEquivL15

/-- Linear isomorphism `(Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L16` parameterizing
antiderivations of `L₁₆` by `(D₁₁, D₁₂, D₁₃, D₂₁, D₂₃, D₃₃, D₄₁, D₄₂, D₄₃)`. -/
noncomputable def antiDerivEquivL16 :
    (Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L16 :=
  antiDerEquiv4 gamma16
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) (c 2) 0)
        (row4 (c 3) (-c 0 - c 1) (c 4) 0)
        (row4 (c 2 + c 4) (-c 2) (c 5) 0)
        (row4 (c 6) (c 7) (c 8) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 0 1 else if k = 2 then M 0 2
      else if k = 3 then M 1 0 else if k = 4 then M 1 2 else if k = 5 then M 2 2
      else if k = 6 then M 3 0 else if k = 7 then M 3 1 else M 3 2)
    (fun _ ↦ antiDerEq_of_fin4 gamma16 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma16_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have h11 : -M 0 0 - M 0 1 = M 1 1 := by
        have h013 : (0 : ℂ) = M 0 1 + M 0 0 + M 1 1 := by
          simpa [hcol3] using antiDerEq_eval h 0 1 3
        exact eq_of_sub_eq h013 (by ring)
      have h20 : M 0 2 + M 1 2 = M 2 0 := by
        have h023 := antiDerEq_eval h 0 2 3
        simp at h023
        exact eq_of_sub_eq h023.symm (by ring)
      have h21 : -M 0 2 = M 2 1 := by
        have h123 := antiDerEq_eval h 1 2 3
        simp at h123
        exact eq_of_sub_eq h123.symm (by ring)
      apply matrix4_ext <;> simp [h11, h20, h21, hcol3])

@[simp] theorem antiDerivEquivL16_toMatrix (c : Fin 9 → ℂ) :
    LinearMap.toMatrix (basis4 gamma16) (basis4 gamma16)
      ((antiDerivEquivL16 c : RightLeibnizRightSlotAntiDerivation ℂ L16) : L16 →ₗ[ℂ] L16) =
        mat4 (row4 (c 0) (c 1) (c 2) 0) (row4 (c 3) (-c 0 - c 1) (c 4) 0)
          (row4 (c 2 + c 4) (-c 2) (c 5) 0) (row4 (c 6) (c 7) (c 8) 0) := by
  simp [antiDerivEquivL16]

/-- Complex dimension `dim AntiDer(L₁₆) = 9`. -/
theorem finrank_antiDerivation_L16 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L16) = 9 :=
  finrank_antiDerivation_of_equiv4 gamma16 antiDerivEquivL16

end Papers.arxiv_2501_10887
