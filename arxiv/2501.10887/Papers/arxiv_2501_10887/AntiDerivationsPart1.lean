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
# Antiderivations of 4-Dimensional Nilpotent Complex Right Leibniz Algebras (`L₁`–`L₈`)

Explicit linear parameterizations and dimension formulas for the spaces `AntiDer(L_m)`
(`RightLeibnizRightSlotAntiDerivation ℂ L_m`) across families `L₁`–`L₈` of 4-dimensional
nilpotent complex right Leibniz algebras.

## Main declarations

- `antiDerivEquivL1`–`antiDerivEquivL8`: linear equivalences
  `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L_m` for `m = 1..8`.
- `antiDerivEquivL1_toMatrix`–`antiDerivEquivL8_toMatrix`: `@[simp]`
  matrix representations of the parameterized antiderivations in `basis4`.
- `finrank_antiDerivation_L1`–`finrank_antiDerivation_L8`: exact
  complex dimensions `Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L_m) = d`.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 597–709): Table 2
  antiderivations for `L₁`–`L₈`.

## Formalization notes

- Table 2 discrepancies for `L₁`–`L₈` in `main.tex`
  (arXiv:2501.10887, lines 623–708):
  - `L₂` (line 645): row 3 lists `(d_{31}, D_{31}, 0)` coupling `(3,2)` to `(3,1)`; in fact `(3,2)`
    is an independent free parameter (`antiDerivEquivL2`).
  - `L₄(α)` (line 660): writes `(2,2) = D_{21}/α`, failing at `α = 0` where `D_{21} = 0` and
    `D_{22}` is free (`antiDerivEquivL4`); uniformly for all `α : ℂ`, `(2,1) = α * D₂₂`.
  - `L₇` (line 687): lists `dim AntiDer(L₇) = 7` for a 6-parameter matrix; the true dimension is
    `6` (`finrank_antiDerivation_L7`).
  - `L₈` (lines 703–708): writes `(2,2) = -D_{11}` instead of `-2 * D_{11}` (`antiDerivEquivL8`),
    with `(3,2) = -2 * D_{11} + D_{43}` and `(4,3) = D_{43}`.
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

private lemma eq_of_sub_eq {a b c d : ℂ} (h : c = d) (hd : a - b = c - d) : a = b :=
  sub_eq_zero.mp (hd.trans (sub_eq_zero.mpr h))

/-! ### Antiderivations of `L₁`–`L₈` -/

/-- Linear isomorphism `(Fin 3 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L1` parameterizing
antiderivations of `L₁` by `(D₂₁, D₃₁, D₄₁)`. -/
noncomputable def antiDerivEquivL1 :
    (Fin 3 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L1 :=
  antiDerEquiv4 gamma1
    (linMat4
      (fun c ↦ mat4
        (row4 0 0 0 0)
        (row4 (c 0) 0 0 0)
        (row4 (c 1) 0 0 0)
        (row4 (c 2) 0 0 0))
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp)
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp))
    (fun M k ↦ if k = 0 then M 1 0 else if k = 1 then M 2 0 else M 3 0)
    (fun _ ↦ antiDerEq_of_fin4 gamma1 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma1_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol1 : ∀ t : Fin 4, M t 1 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have h00 : M 0 0 = 0 := by simpa using antiDerEq_eval h 0 1 2
      have hcol2 : ∀ t : Fin 4, M t 2 = 0 := fun t ↦ by
        fin_cases t <;> simpa [h00, hcol1] using antiDerEq_eval h 1 0 _
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by
        fin_cases t <;> simpa [h00, hcol2] using antiDerEq_eval h 2 0 _
      apply matrix4_ext <;> simp [h00, hcol1, hcol2, hcol3])

@[simp] theorem antiDerivEquivL1_toMatrix (c : Fin 3 → ℂ) :
    LinearMap.toMatrix (basis4 gamma1) (basis4 gamma1)
      ((antiDerivEquivL1 c : RightLeibnizRightSlotAntiDerivation ℂ L1) : L1 →ₗ[ℂ] L1) =
        mat4 (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 1) 0 0 0) (row4 (c 2) 0 0 0) := by
  simp [antiDerivEquivL1]

/-- Complex dimension `dim AntiDer(L₁) = 3`. -/
theorem finrank_antiDerivation_L1 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L1) = 3 :=
  finrank_antiDerivation_of_equiv4 gamma1 antiDerivEquivL1

/-- Linear isomorphism `(Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L2` parameterizing
antiderivations of `L₂` by `(D₂₁, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL2 :
    (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L2 :=
  antiDerEquiv4 gamma2
    (linMat4
      (fun c ↦ mat4
        (row4 0 0 0 0)
        (row4 (c 0) 0 0 0)
        (row4 (c 1) (c 2) 0 0)
        (row4 (c 3) (c 4) 0 0))
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp)
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp))
    (fun M k ↦ if k = 0 then M 1 0 else if k = 1 then M 2 0 else if k = 2 then M 2 1
      else if k = 3 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma2 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma2_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol2 : ∀ t : Fin 4, M t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have h00 : M 0 0 = 0 := by simpa [hcol2] using antiDerEq_eval h 0 2 3
      have h01 : M 0 1 = 0 := by simpa using antiDerEq_eval h 1 2 3
      have h11 : M 1 1 = 0 := by simpa [hcol2] using antiDerEq_eval h 1 0 3
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by
        fin_cases t <;> simpa [h00, hcol2] using antiDerEq_eval h 2 0 _
      apply matrix4_ext <;> simp [h00, h01, h11, hcol2, hcol3])

@[simp] theorem antiDerivEquivL2_toMatrix (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma2) (basis4 gamma2)
      ((antiDerivEquivL2 c : RightLeibnizRightSlotAntiDerivation ℂ L2) : L2 →ₗ[ℂ] L2) =
        mat4 (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 1) (c 2) 0 0)
          (row4 (c 3) (c 4) 0 0) := by
  simp [antiDerivEquivL2]

/-- Complex dimension `dim AntiDer(L₂) = 5`. -/
theorem finrank_antiDerivation_L2 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L2) = 5 :=
  finrank_antiDerivation_of_equiv4 gamma2 antiDerivEquivL2

/-- Linear isomorphism `(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L3` parameterizing
antiderivations of `L₃` by `(D₂₁, D₂₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL3 :
    (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L3 :=
  antiDerEquiv4 gamma3
    (linMat4
      (fun c ↦ mat4
        (row4 0 0 0 0)
        (row4 (c 0) (c 1) 0 0)
        (row4 (c 2) (c 3) 0 0)
        (row4 (c 4) (c 5) 0 0))
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp)
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp))
    (fun M k ↦ if k = 0 then M 1 0 else if k = 1 then M 1 1 else if k = 2 then M 2 0
      else if k = 3 then M 2 1 else if k = 4 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma3 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma3_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol2 : ∀ t : Fin 4, M t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have h00 : M 0 0 = 0 := by simpa using antiDerEq_eval h 0 2 3
      have h01 : M 0 1 = 0 := by simpa using antiDerEq_eval h 1 2 3
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by
        fin_cases t <;> simpa [h00, hcol2] using antiDerEq_eval h 2 0 _
      apply matrix4_ext <;> simp [h00, h01, hcol2, hcol3])

@[simp] theorem antiDerivEquivL3_toMatrix (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma3) (basis4 gamma3)
      ((antiDerivEquivL3 c : RightLeibnizRightSlotAntiDerivation ℂ L3) : L3 →ₗ[ℂ] L3) =
        mat4 (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0) (row4 (c 2) (c 3) 0 0)
          (row4 (c 4) (c 5) 0 0) := by
  simp [antiDerivEquivL3]

/-- Complex dimension `dim AntiDer(L₃) = 6`. -/
theorem finrank_antiDerivation_L3 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L3) = 6 :=
  finrank_antiDerivation_of_equiv4 gamma3 antiDerivEquivL3

/-- Linear isomorphism `(Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ (L4 α)` uniformly
for all `α : ℂ`, parameterizing antiderivations of `L₄(α)` by `(D₂₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL4 (α : ℂ) :
    (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ (L4 α) :=
  antiDerEquiv4 (gamma4 α)
    (linMat4
      (fun c ↦ mat4
        (row4 0 0 0 0)
        (row4 (α * c 0) (c 0) 0 0)
        (row4 (c 1) (c 2) 0 0)
        (row4 (c 3) (c 4) 0 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 1 1 else if k = 1 then M 2 0 else if k = 2 then M 2 1
      else if k = 3 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 (gamma4 α) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma4_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol2 : ∀ t : Fin 4, M t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 1 1 t
      have h00 : M 0 0 = 0 := by simpa [hcol2] using antiDerEq_eval h 0 2 3
      have h01 : M 0 1 = 0 := by simpa [hcol2] using antiDerEq_eval h 1 2 3
      have h10 : α * M 1 1 = M 1 0 := by
        have h013 := antiDerEq_eval h 0 1 3
        simp [hcol3] at h013
        exact eq_of_sub_eq h013.symm (by ring)
      apply matrix4_ext <;> simp [h00, h01, h10, hcol2, hcol3])

@[simp] theorem antiDerivEquivL4_toMatrix (α : ℂ) (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma4 α)) (basis4 (gamma4 α))
      ((antiDerivEquivL4 α c : RightLeibnizRightSlotAntiDerivation ℂ (L4 α)) : L4 α →ₗ[ℂ] L4 α) =
        mat4 (row4 0 0 0 0) (row4 (α * c 0) (c 0) 0 0) (row4 (c 1) (c 2) 0 0)
          (row4 (c 3) (c 4) 0 0) := by
  simp [antiDerivEquivL4]

/-- Complex dimension `dim AntiDer(L₄(α)) = 5` for every `α : ℂ`. -/
theorem finrank_antiDerivation_L4 (α : ℂ) :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ (L4 α)) = 5 :=
  finrank_antiDerivation_of_equiv4 (gamma4 α) (antiDerivEquivL4 α)

/-- Linear isomorphism `(Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L5` parameterizing
antiderivations of `L₅` by `(D₂₁, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL5 :
    (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L5 :=
  antiDerEquiv4 gamma5
    (linMat4
      (fun c ↦ mat4
        (row4 0 0 0 0)
        (row4 (c 0) 0 0 0)
        (row4 (c 1) (c 2) 0 0)
        (row4 (c 3) (c 4) 0 0))
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp)
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp))
    (fun M k ↦ if k = 0 then M 1 0 else if k = 1 then M 2 0 else if k = 2 then M 2 1
      else if k = 3 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma5 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma5_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol2 : ∀ t : Fin 4, M t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have h00 : M 0 0 = 0 := by simpa [hcol2] using antiDerEq_eval h 0 2 3
      have h01 : M 0 1 = 0 := by simpa using antiDerEq_eval h 1 0 2
      have h11 : M 1 1 = 0 := by simpa using antiDerEq_eval h 1 0 3
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by
        fin_cases t <;> simpa [h00, hcol2] using antiDerEq_eval h 2 0 _
      apply matrix4_ext <;> simp [h00, h01, h11, hcol2, hcol3])

@[simp] theorem antiDerivEquivL5_toMatrix (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma5) (basis4 gamma5)
      ((antiDerivEquivL5 c : RightLeibnizRightSlotAntiDerivation ℂ L5) : L5 →ₗ[ℂ] L5) =
        mat4 (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 1) (c 2) 0 0)
          (row4 (c 3) (c 4) 0 0) := by
  simp [antiDerivEquivL5]

/-- Complex dimension `dim AntiDer(L₅) = 5`. -/
theorem finrank_antiDerivation_L5 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L5) = 5 :=
  finrank_antiDerivation_of_equiv4 gamma5 antiDerivEquivL5

/-- Linear isomorphism `(Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L6` parameterizing
antiderivations of `L₆` by `(D₂₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL6 :
    (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L6 :=
  antiDerEquiv4 gamma6
    (linMat4
      (fun c ↦ mat4
        (row4 0 0 0 0)
        (row4 0 (c 0) 0 0)
        (row4 (c 1) (c 2) 0 0)
        (row4 (c 3) (c 4) 0 0))
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp)
      (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp))
    (fun M k ↦ if k = 0 then M 1 1 else if k = 1 then M 2 0 else if k = 2 then M 2 1
      else if k = 3 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma6 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma6_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol2 : ∀ t : Fin 4, M t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 1 1 t
      have h00 : M 0 0 = 0 := by simpa using antiDerEq_eval h 0 2 3
      have h01 : M 0 1 = 0 := by simpa using (antiDerEq_eval h 0 1 2).symm
      have h10 : M 1 0 = 0 := by simpa using antiDerEq_eval h 0 1 3
      apply matrix4_ext <;> simp [h00, h01, h10, hcol2, hcol3])

@[simp] theorem antiDerivEquivL6_toMatrix (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma6) (basis4 gamma6)
      ((antiDerivEquivL6 c : RightLeibnizRightSlotAntiDerivation ℂ L6) : L6 →ₗ[ℂ] L6) =
        mat4 (row4 0 0 0 0) (row4 0 (c 0) 0 0) (row4 (c 1) (c 2) 0 0)
          (row4 (c 3) (c 4) 0 0) := by
  simp [antiDerivEquivL6]

/-- Complex dimension `dim AntiDer(L₆) = 5`. -/
theorem finrank_antiDerivation_L6 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L6) = 5 :=
  finrank_antiDerivation_of_equiv4 gamma6 antiDerivEquivL6

/-- Linear isomorphism `(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L7` parameterizing
antiderivations of `L₇` by `(D₁₁, D₂₁, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def antiDerivEquivL7 :
    (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L7 :=
  antiDerEquiv4 gamma7
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) 0 0 0)
        (row4 (c 1) (-2 * c 0) 0 0)
        (row4 (c 2) (c 3) (-c 0) 0)
        (row4 (c 4) (c 5) (c 3) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 2 0
      else if k = 3 then M 2 1 else if k = 4 then M 3 0 else M 3 1)
    (fun _ ↦ antiDerEq_of_fin4 gamma7 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma7_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have h01 : M 0 1 = 0 := by simpa using antiDerEq_eval h 1 2 3
      have h02 : M 0 2 = 0 := by simpa using antiDerEq_eval h 1 0 0
      have h12 : M 1 2 = 0 := by simpa using antiDerEq_eval h 1 0 1
      have h22 : -M 0 0 = M 2 2 := by
        have h023 := antiDerEq_eval h 0 2 3
        simp [h02, hcol3] at h023
        exact eq_of_sub_eq h023.symm (by ring)
      have h11 : -(2 * M 0 0) = M 1 1 := by
        have h012 := antiDerEq_eval h 0 1 2
        simp [← h22] at h012
        exact eq_of_sub_eq h012.symm (by ring)
      have h32 : M 2 1 = M 3 2 := by
        have h103 := antiDerEq_eval h 1 0 3
        simp [h01] at h103
        exact h103.symm
      apply matrix4_ext <;> simp [h01, h02, h12, h22, h11, h32, hcol3])

@[simp] theorem antiDerivEquivL7_toMatrix (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma7) (basis4 gamma7)
      ((antiDerivEquivL7 c : RightLeibnizRightSlotAntiDerivation ℂ L7) : L7 →ₗ[ℂ] L7) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (-2 * c 0) 0 0) (row4 (c 2) (c 3) (-c 0) 0)
          (row4 (c 4) (c 5) (c 3) 0) := by
  simp [antiDerivEquivL7]

/-- Complex dimension `dim AntiDer(L₇) = 6`. -/
theorem finrank_antiDerivation_L7 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L7) = 6 :=
  finrank_antiDerivation_of_equiv4 gamma7 antiDerivEquivL7

/-- Linear isomorphism `(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L8` parameterizing
antiderivations of `L₈` by `(D₁₁, D₂₁, D₃₁, D₄₁, D₄₂, D₄₃)`. -/
noncomputable def antiDerivEquivL8 :
    (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ L8 :=
  antiDerEquiv4 gamma8
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) 0 0 0)
        (row4 (c 1) (-2 * c 0) 0 0)
        (row4 (c 2) (-2 * c 0 + c 5) (-c 0) 0)
        (row4 (c 3) (c 4) (c 5) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;> ring)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
          [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring))
    (fun M k ↦ if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 2 0
      else if k = 3 then M 3 0 else if k = 4 then M 3 1 else M 3 2)
    (fun _ ↦ antiDerEq_of_fin4 gamma8 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma8_apply, linMat4_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;> ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun M h ↦ by
      have hcol3 : ∀ t : Fin 4, M t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval h 0 0 t
      have h01 : M 0 1 = 0 := by simpa using antiDerEq_eval h 1 2 3
      have h02 : M 0 2 = 0 := by simpa using antiDerEq_eval h 1 0 0
      have h12 : M 1 2 = 0 := by simpa using antiDerEq_eval h 1 0 1
      have h22 : -M 0 0 = M 2 2 := by
        have h023 := antiDerEq_eval h 0 2 3
        simp [h02, h12, hcol3] at h023
        exact eq_of_sub_eq h023.symm (by ring)
      have h11 : -(2 * M 0 0) = M 1 1 := by
        have h102 : -M 0 0 = M 0 0 + M 1 1 := by
          simpa [← h22] using antiDerEq_eval h 1 0 2
        exact eq_of_sub_eq h102 (by ring)
      have h21 : M 1 1 + M 3 2 = M 2 1 := by
        have h103 : M 3 2 = -M 1 1 + M 2 1 := by simpa [h01] using antiDerEq_eval h 1 0 3
        exact eq_of_sub_eq h103 (by ring)
      apply matrix4_ext <;> simp [h01, h02, h12, h22, h11, h21, hcol3])

@[simp] theorem antiDerivEquivL8_toMatrix (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma8) (basis4 gamma8)
      ((antiDerivEquivL8 c : RightLeibnizRightSlotAntiDerivation ℂ L8) : L8 →ₗ[ℂ] L8) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (-2 * c 0) 0 0)
          (row4 (c 2) (-2 * c 0 + c 5) (-c 0) 0) (row4 (c 3) (c 4) (c 5) 0) := by
  simp [antiDerivEquivL8]

/-- Complex dimension `dim AntiDer(L₈) = 6`. -/
theorem finrank_antiDerivation_L8 :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L8) = 6 :=
  finrank_antiDerivation_of_equiv4 gamma8 antiDerivEquivL8

end Papers.arxiv_2501_10887
