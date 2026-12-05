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
# Biderivations of 4-Dimensional Nilpotent Complex Right Leibniz Algebras (`L₁`–`L₈`)

Explicit linear parameterizations and complex dimensions of the biderivation algebras `BiDer(Lₘ)`
(`RightLeibnizLeftCompatBiderivation ℂ Lₘ`) for families `L₁`–`L₈`, including repairs for the
Table 3
discrepancies on `L₃` (`dim = 6 ≠ 5`) and `L₇` (`(3, 2) = d₃₂`, `dim = 7 ≠ 5`), and uniformity for
`L₄(α)` across all `α : ℂ`.

## Main declarations

- `biderivEquivL1`–`biderivEquivL8`: explicit linear equivalences
  `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ Lₘ`.
- `biderivEquivL1_toMatrix_fst`/`_snd` through `biderivEquivL8_toMatrix_fst`/`_snd`: `@[simp]`
  basis matrix projections of parameterized biderivations.
- `finrank_biderivation_L1`–`finrank_biderivation_L8`: exact complex dimensions of `BiDer(L₁)`–
  `BiDer(L₈)`.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 886–1026): Table 3
  biderivation parameterizations and dimensions for `L₁`–`L₈`.

## Formalization notes

- Table 3 (`main.tex`, arXiv:2501.10887, lines 928–942 and
  992–1006): `L₃` lists `6` free parameters while printing dimension `5`, and `L₇` prints
  `(3, 2) = d₃₁` and dimension `5` instead of `(3, 2) = d₃₂` and dimension `7`.
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i <;> assumption

/-! ### Family L₁ -/

/-- Explicit 3-parameter linear equivalence
`(Fin 3 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L1` with parameters `(d₃₁, d₄₁, D₄₁)`. -/
noncomputable def biderivEquivL1 : (Fin 3 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L1 :=
  biderEquiv4 gamma1
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 1) (c 0) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero]))
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 2) 0 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero])))
    (fun p k ↦ if k = 0 then p.1 2 0 else if k = 1 then p.1 3 0 else p.2 3 0)
    (fun _ ↦ derEq_of_fin4 gamma1 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma1_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          one_mul, mul_one, add_zero, zero_add]))
    (fun _ ↦ antiDerEq_of_fin4 gamma1 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma1_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          mul_one, add_zero, sub_zero]))
    (fun _ ↦ compatEq_of_fin4 gamma1 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma1_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, mul_zero, mul_one, add_zero,
          zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hc001 := compatEq_eval hC 0 0 1; have hc002 := compatEq_eval hC 0 0 2
      have hc003 := compatEq_eval hC 0 0 3; have hc103 := compatEq_eval hC 1 0 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd002 := derEq_eval hM 0 0 2; have hd003 := derEq_eval hM 0 0 3
      have hd100 := derEq_eval hM 1 0 0; have hd101 := derEq_eval hM 1 0 1
      have hd102 := derEq_eval hM 1 0 2; have hd103 := derEq_eval hM 1 0 3
      have hd200 := derEq_eval hM 2 0 0; have hd201 := derEq_eval hM 2 0 1
      have hd202 := derEq_eval hM 2 0 2; have hd203 := derEq_eval hM 2 0 3
      simp only [gamma1_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hn1 : ∀ t : Fin 4, N t 1 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn00 : N 0 0 = 0 := by simpa using antiDerEq_eval hN 0 1 2
      have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by
        fin_cases t <;> simpa [hn00, hn1] using antiDerEq_eval hN 1 0 _
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by
        fin_cases t <;> simpa [hn00, hn2] using antiDerEq_eval hN 2 0 _
      have hm00 : M 0 0 = 0 := by linear_combination hc001 + hn00
      have hm01 : M 0 1 = 0 := hd000
      have hm02 : M 0 2 = 0 := hd100
      have hm03 : M 0 3 = 0 := hd200
      have hm21 : M 2 1 = 0 := by linear_combination hc103 + hn1 2
      have hm10 : M 1 0 = 0 := by linear_combination -hd002 + hm21
      have hm11 : M 1 1 = 0 := by linear_combination hd001 + 2 * hm00
      have hm12 : M 1 2 = 0 := by linear_combination hd101 + hm01
      have hm13 : M 1 3 = 0 := by linear_combination hd201 + hm02
      have hm22 : M 2 2 = 0 := by linear_combination hd102 + hm11 + hm00
      have hm23 : M 2 3 = 0 := by linear_combination hd202 + hm12
      have hm31 : M 3 1 = M 2 0 := hd003
      have hm32 : M 3 2 = 0 := by linear_combination hd103 + hm21
      have hm33 : M 3 3 = 0 := by linear_combination hd203 + hm22 + hm00
      have hn10 : N 1 0 = 0 := by linear_combination -hc002 + hm10
      have hn20 : N 2 0 = M 2 0 := hc003.symm
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;> simp [hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm21, hm22,
          hm23, hm31, hm32, hm33]
      · apply matrix4_ext <;> simp [hn00, hn1, hn2, hn3, hn10, hn20])

@[simp] theorem biderivEquivL1_toMatrix_fst (c : Fin 3 → ℂ) :
    LinearMap.toMatrix (basis4 gamma1) (basis4 gamma1)
      (((biderivEquivL1 c).toDeriv : RightLeibnizDerivation ℂ L1) : L1 →ₗ[ℂ] L1) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 1) (c 0) 0 0) := by
  simp [biderivEquivL1]

@[simp] theorem biderivEquivL1_toMatrix_snd (c : Fin 3 → ℂ) :
    LinearMap.toMatrix (basis4 gamma1) (basis4 gamma1)
      (((biderivEquivL1 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L1) : L1 →ₗ[ℂ] L1) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 2) 0 0 0) := by
  simp [biderivEquivL1]

/-- The biderivation algebra of `L₁` has complex dimension `3`. -/
theorem finrank_biderivation_L1 : Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L1) = 3 :=
  finrank_biderivation_of_equiv4 gamma1 biderivEquivL1

/-! ### Family L₂ -/

/-- Explicit 5-parameter linear equivalence
`(Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L2`
with parameters `(d₃₁, d₄₁, d₄₂, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL2 : (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L2 :=
  biderEquiv4 gamma2
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0)
          (row4 (c 0) (c 0) 0 0) (row4 (c 1) (c 2) (c 0) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero]))
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0)
          (row4 (c 0) (c 0) 0 0) (row4 (c 3) (c 4) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero])))
    (fun p k ↦ if k = 0 then p.1 2 0 else if k = 1 then p.1 3 0 else if k = 2 then p.1 3 1
      else if k = 3 then p.2 3 0 else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 gamma2 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma2_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          one_mul, mul_one, add_zero, zero_add]))
    (fun _ ↦ antiDerEq_of_fin4 gamma2 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma2_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          mul_one, add_zero, sub_zero]))
    (fun _ ↦ compatEq_of_fin4 gamma2 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma2_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, mul_zero, mul_one, add_zero,
          zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hc002 := compatEq_eval hC 0 0 2; have hc003 := compatEq_eval hC 0 0 3
      have hc013 := compatEq_eval hC 0 1 3; have hc102 := compatEq_eval hC 1 0 2
      have hc103 := compatEq_eval hC 1 0 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd002 := derEq_eval hM 0 0 2; have hd003 := derEq_eval hM 0 0 3
      have hd010 := derEq_eval hM 0 1 0; have hd011 := derEq_eval hM 0 1 1
      have hd012 := derEq_eval hM 0 1 2; have hd013 := derEq_eval hM 0 1 3
      have hd102 := derEq_eval hM 1 0 2; have hd103 := derEq_eval hM 1 0 3
      have hd112 := derEq_eval hM 1 1 2
      simp only [gamma2_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn00 : N 0 0 = 0 := by simpa [hn2] using antiDerEq_eval hN 0 2 3
      have hn01 : N 0 1 = 0 := by simpa using antiDerEq_eval hN 1 2 3
      have hn11 : N 1 1 = 0 := by simpa [hn2] using antiDerEq_eval hN 1 0 3
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by
        fin_cases t <;> simpa [hn00, hn2] using antiDerEq_eval hN 2 0 _
      have hm00 : M 0 0 = 0 := by linear_combination hc013 + hn00
      have hm01 : M 0 1 = 0 := hd112.symm
      have hm02 : M 0 2 = 0 := hd000
      have hm03 : M 0 3 = 0 := hd010
      have hm11 : M 1 1 = 0 := by linear_combination hc102 - hm01 + hn01 + hn11
      have hm22 : M 2 2 = 0 := by linear_combination hd102 + hm01 + hm00 + hm11
      have hm10 : M 1 0 = 0 := by linear_combination -hd002 + hm22 - 2 * hm00
      have hm12 : M 1 2 = 0 := hd001
      have hm13 : M 1 3 = 0 := hd011
      have hm21 : M 2 1 = M 2 0 := by linear_combination hd003 - hd103 + hm10
      have hm23 : M 2 3 = 0 := by linear_combination hd012 - hd112
      have hm32 : M 3 2 = M 2 0 := by linear_combination hd003 + hm10
      have hm33 : M 3 3 = 0 := by linear_combination hd013 + hm00 + hm11
      have hn10 : N 1 0 = 0 := by linear_combination -hc002 + hm00 + hm10 - hn00
      have hn20 : N 2 0 = M 2 0 := hc003.symm
      have hn21 : N 2 1 = M 2 0 := by linear_combination -hc103 + hm21
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;> simp [hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm21, hm22,
          hm23, hm32, hm33]
      · apply matrix4_ext <;> simp [hn00, hn01, hn11, hn10, hn2, hn3, hn20, hn21])

@[simp] theorem biderivEquivL2_toMatrix_fst (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma2) (basis4 gamma2)
      (((biderivEquivL2 c).toDeriv : RightLeibnizDerivation ℂ L2) : L2 →ₗ[ℂ] L2) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 0) 0 0)
          (row4 (c 1) (c 2) (c 0) 0) := by
  simp [biderivEquivL2]

@[simp] theorem biderivEquivL2_toMatrix_snd (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma2) (basis4 gamma2)
      (((biderivEquivL2 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L2) : L2 →ₗ[ℂ] L2) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 0) 0 0) (row4 (c 3) (c 4) 0 0) := by
  simp [biderivEquivL2]

/-- The biderivation algebra of `L₂` has complex dimension `5`. -/
theorem finrank_biderivation_L2 : Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L2) = 5 :=
  finrank_biderivation_of_equiv4 gamma2 biderivEquivL2

/-! ### Family L₃ -/

/-- Explicit 6-parameter linear equivalence
`(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L3`
with parameters `(d₁₁, d₃₁, d₄₁, d₄₂, D₄₁, D₄₂)` (repaired from dimension `5` to `6`). -/
noncomputable def biderivEquivL3 : (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L3 :=
  biderEquiv4 gamma3
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4 (row4 (c 0) 0 0 0) (row4 (-2 * c 0) (-c 0) 0 0)
          (row4 (c 1) (c 1) 0 0) (row4 (c 2) (c 3) (c 1) (c 0)))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero] <;>
            ring)
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero] <;> ring))
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 (-c 0) (-c 0) 0 0)
          (row4 (c 1) (c 1) 0 0) (row4 (c 4) (c 5) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero] <;>
            ring)
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero] <;> ring)))
    (fun p k ↦ if k = 0 then p.1 0 0 else if k = 1 then p.1 2 0 else if k = 2 then p.1 3 0
      else if k = 3 then p.1 3 1 else if k = 4 then p.2 3 0 else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 gamma3 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma3_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          one_mul, mul_one, add_zero, zero_add] <;> ring))
    (fun _ ↦ antiDerEq_of_fin4 gamma3 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma3_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          mul_one, add_zero, sub_zero]))
    (fun _ ↦ compatEq_of_fin4 gamma3 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma3_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, mul_zero, mul_one, add_zero,
          zero_add]; ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hc002 := compatEq_eval hC 0 0 2; have hc003 := compatEq_eval hC 0 0 3
      have hc102 := compatEq_eval hC 1 0 2; have hc103 := compatEq_eval hC 1 0 3
      have hc203 := compatEq_eval hC 2 0 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd002 := derEq_eval hM 0 0 2; have hd003 := derEq_eval hM 0 0 3
      have hd012 := derEq_eval hM 0 1 2; have hd102 := derEq_eval hM 1 0 2
      have hd103 := derEq_eval hM 1 0 3; have hd200 := derEq_eval hM 2 0 0
      have hd201 := derEq_eval hM 2 0 1; have hd202 := derEq_eval hM 2 0 2
      have hd203 := derEq_eval hM 2 0 3
      simp only [gamma3_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn00 : N 0 0 = 0 := by simpa using antiDerEq_eval hN 0 2 3
      have hn01 : N 0 1 = 0 := by simpa using antiDerEq_eval hN 1 2 3
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by
        fin_cases t <;> simpa [hn00, hn2] using antiDerEq_eval hN 2 0 _
      have hm01 : M 0 1 = 0 := hd012.symm
      have hm02 : M 0 2 = 0 := hd000
      have hm03 : M 0 3 = 0 := hd200
      have hm12 : M 1 2 = 0 := hd001
      have hm13 : M 1 3 = 0 := hd201
      have hm22 : M 2 2 = 0 := by linear_combination hc203 + hn2 2
      have hm10 : M 1 0 = -2 * M 0 0 := by linear_combination -hd002 + hm22
      have hm11 : M 1 1 = -M 0 0 := by linear_combination hd002 + hd012 - hd102 + hm10
      have hm21 : M 2 1 = M 2 0 := by linear_combination hd003 - hd103
      have hm23 : M 2 3 = 0 := by linear_combination hd000 + hd001 + hd202
      have hm32 : M 3 2 = M 2 0 := hd003
      have hm33 : M 3 3 = M 0 0 := by linear_combination hd002 + hd203 + hm10
      have hn10 : N 1 0 = -M 0 0 := by linear_combination -hc002 + hm10 - hn00
      have hn11 : N 1 1 = -M 0 0 := by linear_combination -hc102 + hm01 + hm11 - hn01
      have hn20 : N 2 0 = M 2 0 := hc003.symm
      have hn21 : N 2 1 = M 2 0 := by linear_combination -hc103 + hm21
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;> simp [hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm21, hm22, hm23,
          hm32, hm33]
      · apply matrix4_ext <;> simp [hn00, hn01, hn10, hn11, hn2, hn3, hn20, hn21])

@[simp] theorem biderivEquivL3_toMatrix_fst (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma3) (basis4 gamma3)
      (((biderivEquivL3 c).toDeriv : RightLeibnizDerivation ℂ L3) : L3 →ₗ[ℂ] L3) =
        mat4 (row4 (c 0) 0 0 0) (row4 (-2 * c 0) (-c 0) 0 0) (row4 (c 1) (c 1) 0 0)
          (row4 (c 2) (c 3) (c 1) (c 0)) := by
  simp [biderivEquivL3]

@[simp] theorem biderivEquivL3_toMatrix_snd (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma3) (basis4 gamma3)
      (((biderivEquivL3 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L3) : L3 →ₗ[ℂ] L3) =
        mat4 (row4 0 0 0 0) (row4 (-c 0) (-c 0) 0 0) (row4 (c 1) (c 1) 0 0)
          (row4 (c 4) (c 5) 0 0) := by
  simp [biderivEquivL3]

/-- The biderivation algebra of `L₃` has complex dimension `6`. -/
theorem finrank_biderivation_L3 : Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L3) = 6 :=
  finrank_biderivation_of_equiv4 gamma3 biderivEquivL3

/-! ### Family L₄(α) -/

/-- Explicit 5-parameter linear equivalence
`(Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (L4 α)` for all `α : ℂ`
with parameters `(d₃₁, d₄₁, d₄₂, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL4 (α : ℂ) :
    (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (L4 α) :=
  biderEquiv4 (gamma4 α)
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0)
          (row4 (c 0) (c 0) 0 0) (row4 (c 1) (c 2) (c 0) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero]))
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0)
          (row4 (c 0) (c 0) 0 0) (row4 (c 3) (c 4) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero])))
    (fun p k ↦ if k = 0 then p.1 2 0 else if k = 1 then p.1 3 0 else if k = 2 then p.1 3 1
      else if k = 3 then p.2 3 0 else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 (gamma4 α) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma4_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          one_mul, mul_one, add_zero, zero_add]))
    (fun _ ↦ antiDerEq_of_fin4 (gamma4 α) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma4_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          mul_one, add_zero, sub_zero]))
    (fun _ ↦ compatEq_of_fin4 (gamma4 α) _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma4_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          mul_one, add_zero, zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hc002 := compatEq_eval hC 0 0 2; have hc003 := compatEq_eval hC 0 0 3
      have hc102 := compatEq_eval hC 1 0 2; have hc103 := compatEq_eval hC 1 0 3
      have hc203 := compatEq_eval hC 2 0 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd002 := derEq_eval hM 0 0 2; have hd003 := derEq_eval hM 0 0 3
      have hd102 := derEq_eval hM 1 0 2; have hd103 := derEq_eval hM 1 0 3
      have hd110 := derEq_eval hM 1 1 0; have hd111 := derEq_eval hM 1 1 1
      have hd112 := derEq_eval hM 1 1 2; have hd113 := derEq_eval hM 1 1 3
      have hd203 := derEq_eval hM 2 0 3; have hd303 := derEq_eval hM 3 0 3
      simp only [gamma4_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 1 1 t
      have hn00 : N 0 0 = 0 := by simpa [hn2] using antiDerEq_eval hN 0 2 3
      have hn01 : N 0 1 = 0 := by simpa [hn2] using antiDerEq_eval hN 1 2 3
      have hm23 : M 2 3 = 0 := hd303.symm
      have hm01 : M 0 1 = 0 := by linear_combination -hd112 + hm23
      have hm02 : M 0 2 = 0 := hd000
      have hm03 : M 0 3 = 0 := hd110
      have hm12 : M 1 2 = 0 := hd001
      have hm13 : M 1 3 = 0 := hd111
      have hm22 : M 2 2 = 0 := by linear_combination hc203 + hn2 2
      have hm00 : M 0 0 = 0 := by
        linear_combination (1 / 3 : ℂ) * (-2 * hd102 + hd113 - hd203 + hm22 - (2 - α) * hm01)
      have hm10 : M 1 0 = 0 := by linear_combination -hd002 + hm22 - 2 * hm00
      have hm11 : M 1 1 = 0 := by linear_combination -hd102 + hm22 - hm01 - hm00
      have hm33 : M 3 3 = 0 := by linear_combination hd203 + hm22 + hm00
      have hm32 : M 3 2 = M 2 0 := by linear_combination hd003 + α * hm10
      have hm21 : M 2 1 = M 2 0 := by linear_combination -hd103 + hm32 - hm10
      have hn10 : N 1 0 = 0 := by linear_combination -hc002 + hm00 + hm10 - hn00
      have hn11 : N 1 1 = 0 := by linear_combination -hc102 + hm01 + hm11 - hn01
      have hn20 : N 2 0 = M 2 0 := hc003.symm
      have hn21 : N 2 1 = M 2 0 := by linear_combination -hc103 + hm21
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;> simp [hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm21, hm22,
          hm23, hm32, hm33]
      · apply matrix4_ext <;> simp [hn00, hn01, hn11, hn10, hn2, hn3, hn20, hn21])

@[simp] theorem biderivEquivL4_toMatrix_fst (α : ℂ) (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma4 α)) (basis4 (gamma4 α))
      (((biderivEquivL4 α c).toDeriv : RightLeibnizDerivation ℂ (L4 α)) : L4 α →ₗ[ℂ] L4 α) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 0) 0 0)
          (row4 (c 1) (c 2) (c 0) 0) := by
  simp [biderivEquivL4]

@[simp] theorem biderivEquivL4_toMatrix_snd (α : ℂ) (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma4 α)) (basis4 (gamma4 α))
      (((biderivEquivL4 α c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ (L4 α)) :
        L4 α →ₗ[ℂ] L4 α) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 0) 0 0) (row4 (c 3) (c 4) 0 0) := by
  simp [biderivEquivL4]

/-- The biderivation algebra of `L₄(α)` has complex dimension `5` for every `α : ℂ`. -/
theorem finrank_biderivation_L4 (α : ℂ) :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ (L4 α)) = 5 :=
  finrank_biderivation_of_equiv4 (gamma4 α) (biderivEquivL4 α)

/-! ### Family L₅ -/

/-- Explicit 7-parameter linear equivalence
`(Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L5`
with parameters `(d₂₁, d₃₁, d₄₁, d₄₂, D₂₁, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL5 : (Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L5 :=
  biderEquiv4 gamma5
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 (c 0) 0 0 0)
          (row4 (c 1) 0 0 0) (row4 (c 2) (c 3) (c 0 + c 1) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero];
            ring)
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero]; ring))
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 (c 4) 0 0 0)
          (row4 (c 1) 0 0 0) (row4 (c 5) (c 6) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero])))
    (fun p k ↦ if k = 0 then p.1 1 0 else if k = 1 then p.1 2 0 else if k = 2 then p.1 3 0
      else if k = 3 then p.1 3 1 else if k = 4 then p.2 1 0 else if k = 5 then p.2 3 0
      else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 gamma5 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma5_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          one_mul, mul_one, add_zero, zero_add]))
    (fun _ ↦ antiDerEq_of_fin4 gamma5 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma5_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          mul_one, add_zero, zero_add, sub_zero]; ring))
    (fun _ ↦ compatEq_of_fin4 gamma5 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma5_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, mul_zero, mul_one, add_zero,
          zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hc003 := compatEq_eval hC 0 0 3; have hc013 := compatEq_eval hC 0 1 3
      have hc103 := compatEq_eval hC 1 0 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd002 := derEq_eval hM 0 0 2; have hd003 := derEq_eval hM 0 0 3
      have hd010 := derEq_eval hM 0 1 0; have hd011 := derEq_eval hM 0 1 1
      have hd012 := derEq_eval hM 0 1 2; have hd013 := derEq_eval hM 0 1 3
      have hd102 := derEq_eval hM 1 0 2; have hd103 := derEq_eval hM 1 0 3
      have hd203 := derEq_eval hM 2 0 3
      simp only [gamma5_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn00 : N 0 0 = 0 := by simpa [hn2] using antiDerEq_eval hN 0 2 3
      have hn01 : N 0 1 = 0 := by simpa using antiDerEq_eval hN 1 0 2
      have hn11 : N 1 1 = 0 := by simpa using antiDerEq_eval hN 1 0 3
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by
        fin_cases t <;> simpa [hn00, hn2] using antiDerEq_eval hN 2 0 _
      have hm00 : M 0 0 = 0 := by linear_combination hc013 + hn00
      have hm01 : M 0 1 = 0 := hd102.symm
      have hm02 : M 0 2 = 0 := hd000
      have hm03 : M 0 3 = 0 := hd010
      have hm11 : M 1 1 = 0 := by linear_combination hd002 - hd013 + hd203 + 2 * hm00
      have hm12 : M 1 2 = 0 := hd001
      have hm13 : M 1 3 = 0 := hd011
      have hm21 : M 2 1 = 0 := hd103.symm
      have hm22 : M 2 2 = 0 := by linear_combination hd002 + 2 * hm00
      have hm23 : M 2 3 = 0 := by linear_combination hd012 - hd102
      have hm32 : M 3 2 = M 1 0 + M 2 0 := hd003
      have hm33 : M 3 3 = 0 := by linear_combination hd002 + hd203 + 3 * hm00
      have hn20 : N 2 0 = M 2 0 := hc003.symm
      have hn21 : N 2 1 = 0 := by linear_combination -hc103 + hm21
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;> simp [hm00, hm01, hm02, hm03, hm11, hm12, hm13, hm21, hm22, hm23,
          hm32, hm33]
      · apply matrix4_ext <;> simp [hn00, hn01, hn11, hn21, hn2, hn3, hn20])

@[simp] theorem biderivEquivL5_toMatrix_fst (c : Fin 7 → ℂ) :
    LinearMap.toMatrix (basis4 gamma5) (basis4 gamma5)
      (((biderivEquivL5 c).toDeriv : RightLeibnizDerivation ℂ L5) : L5 →ₗ[ℂ] L5) =
        mat4 (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 1) 0 0 0)
          (row4 (c 2) (c 3) (c 0 + c 1) 0) := by
  simp [biderivEquivL5]

@[simp] theorem biderivEquivL5_toMatrix_snd (c : Fin 7 → ℂ) :
    LinearMap.toMatrix (basis4 gamma5) (basis4 gamma5)
      (((biderivEquivL5 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L5) : L5 →ₗ[ℂ] L5) =
        mat4 (row4 0 0 0 0) (row4 (c 4) 0 0 0) (row4 (c 1) 0 0 0) (row4 (c 5) (c 6) 0 0) := by
  simp [biderivEquivL5]

/-- The biderivation algebra of `L₅` has complex dimension `7`. -/
theorem finrank_biderivation_L5 : Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L5) = 7 :=
  finrank_biderivation_of_equiv4 gamma5 biderivEquivL5

/-! ### Family L₆ -/

/-- Explicit 5-parameter linear equivalence
`(Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L6`
with parameters `(d₃₁, d₄₁, d₄₂, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL6 : (Fin 5 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L6 :=
  biderEquiv4 gamma6
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 1) (c 2) (c 0) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero]))
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 3) (c 4) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero])))
    (fun p k ↦ if k = 0 then p.1 2 0 else if k = 1 then p.1 3 0 else if k = 2 then p.1 3 1
      else if k = 3 then p.2 3 0 else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 gamma6 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma6_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          one_mul, mul_one, add_zero, zero_add]))
    (fun _ ↦ antiDerEq_of_fin4 gamma6 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma6_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          mul_one, add_zero, sub_zero]))
    (fun _ ↦ compatEq_of_fin4 gamma6 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma6_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, mul_zero, mul_one, add_zero,
          zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hc002 := compatEq_eval hC 0 0 2; have hc003 := compatEq_eval hC 0 0 3
      have hc103 := compatEq_eval hC 1 0 3; have hc113 := compatEq_eval hC 1 1 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd002 := derEq_eval hM 0 0 2; have hd003 := derEq_eval hM 0 0 3
      have hd012 := derEq_eval hM 0 1 2; have hd013 := derEq_eval hM 0 1 3
      have hd103 := derEq_eval hM 1 0 3; have hd110 := derEq_eval hM 1 1 0
      have hd111 := derEq_eval hM 1 1 1; have hd112 := derEq_eval hM 1 1 2
      have hd113 := derEq_eval hM 1 1 3; have hd203 := derEq_eval hM 2 0 3
      simp only [gamma6_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 1 1 t
      have hn00 : N 0 0 = 0 := by simpa using antiDerEq_eval hN 0 2 3
      have hn01 : N 0 1 = 0 := by simpa using (antiDerEq_eval hN 0 1 2).symm
      have hn10 : N 1 0 = 0 := by simpa using antiDerEq_eval hN 0 1 3
      have hm00 : M 0 0 = 0 := by linear_combination hc002 + hn00
      have hm01 : M 0 1 = 0 := hd012.symm
      have hm02 : M 0 2 = 0 := hd000
      have hm03 : M 0 3 = 0 := hd110
      have hm10 : M 1 0 = 0 := hd013.symm
      have hm11 : M 1 1 = 0 := by
        linear_combination (1 / 2 : ℂ) * hd002 - (1 / 2 : ℂ) * hd113 + (1 / 2 : ℂ) * hd203 +
          (3 / 2 : ℂ) * hm00
      have hm12 : M 1 2 = 0 := hd001
      have hm13 : M 1 3 = 0 := hd111
      have hm21 : M 2 1 = 0 := by linear_combination hd013 - hd103
      have hm22 : M 2 2 = 0 := by linear_combination hd002 + 2 * hm00
      have hm23 : M 2 3 = 0 := hd112
      have hm32 : M 3 2 = M 2 0 := hd003
      have hm33 : M 3 3 = 0 := by linear_combination hd002 + hd203 + 3 * hm00
      have hn11 : N 1 1 = 0 := by linear_combination -hc113 + hm11
      have hn20 : N 2 0 = M 2 0 := hc003.symm
      have hn21 : N 2 1 = 0 := by linear_combination -hc103 + hm21
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;> simp [hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm21, hm22,
          hm23, hm32, hm33]
      · apply matrix4_ext <;> simp [hn00, hn01, hn10, hn11, hn2, hn3, hn20, hn21])

@[simp] theorem biderivEquivL6_toMatrix_fst (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma6) (basis4 gamma6)
      (((biderivEquivL6 c).toDeriv : RightLeibnizDerivation ℂ L6) : L6 →ₗ[ℂ] L6) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) 0 0 0)
          (row4 (c 1) (c 2) (c 0) 0) := by
  simp [biderivEquivL6]

@[simp] theorem biderivEquivL6_toMatrix_snd (c : Fin 5 → ℂ) :
    LinearMap.toMatrix (basis4 gamma6) (basis4 gamma6)
      (((biderivEquivL6 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L6) : L6 →ₗ[ℂ] L6) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 3) (c 4) 0 0) := by
  simp [biderivEquivL6]

/-- The biderivation algebra of `L₆` has complex dimension `5`. -/
theorem finrank_biderivation_L6 : Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L6) = 5 :=
  finrank_biderivation_of_equiv4 gamma6 biderivEquivL6

/-! ### Family L₇ -/

/-- Explicit 7-parameter linear equivalence
`(Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L7`
with parameters `(d₂₁, d₃₁, d₃₂, d₄₁, d₄₂, D₄₁, D₄₂)` (repaired `(3, 2) = d₃₂`, `dim = 7`). -/
noncomputable def biderivEquivL7 : (Fin 7 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L7 :=
  biderEquiv4 gamma7
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 (c 0) 0 0 0)
          (row4 (c 1) (c 2) 0 0) (row4 (c 3) (c 4) (c 2) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero]))
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 (c 0) 0 0 0)
          (row4 (c 1) (c 2) 0 0) (row4 (c 5) (c 6) (c 2) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero])))
    (fun p k ↦ if k = 0 then p.1 1 0 else if k = 1 then p.1 2 0 else if k = 2 then p.1 2 1
      else if k = 3 then p.1 3 0 else if k = 4 then p.1 3 1 else if k = 5 then p.2 3 0
      else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 gamma7 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma7_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          one_mul, mul_one, add_zero, zero_add] <;> ring))
    (fun _ ↦ antiDerEq_of_fin4 gamma7 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma7_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          one_mul, mul_one, add_zero, zero_add, sub_zero] <;> ring))
    (fun _ ↦ compatEq_of_fin4 gamma7 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma7_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          mul_one, add_zero, zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hc002 := compatEq_eval hC 0 0 2; have hc003 := compatEq_eval hC 0 0 3
      have hc012 := compatEq_eval hC 0 1 2; have hc102 := compatEq_eval hC 1 0 2
      have hc103 := compatEq_eval hC 1 0 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd003 := derEq_eval hM 0 0 3; have hd100 := derEq_eval hM 1 0 0
      have hd101 := derEq_eval hM 1 0 1; have hd102 := derEq_eval hM 1 0 2
      have hd103 := derEq_eval hM 1 0 3; have hd202 := derEq_eval hM 2 0 2
      have hd203 := derEq_eval hM 2 0 3; have hd213 := derEq_eval hM 2 1 3
      have ha012 := antiDerEq_eval hN 0 1 2; have ha023 := antiDerEq_eval hN 0 2 3
      have ha103 := antiDerEq_eval hN 1 0 3
      simp only [gamma7_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn01 : N 0 1 = 0 := by simpa using antiDerEq_eval hN 1 2 3
      have hn02 : N 0 2 = 0 := by simpa using antiDerEq_eval hN 1 0 0
      have hn12 : N 1 2 = 0 := by simpa using antiDerEq_eval hN 1 0 1
      simp only [hn01, hn02, hn3 3] at hc103 ha012 ha023 ha103
      have hm01 : M 0 1 = 0 := hd213.symm
      have hm02 : M 0 2 = 0 := hd100
      have hm03 : M 0 3 = 0 := hd000
      have hm12 : M 1 2 = 0 := hd101
      have hm13 : M 1 3 = 0 := hd001
      have hm11 : M 1 1 = 0 := by linear_combination hd003 - hd100 - hd102 - hd203
      have hn11 : N 1 1 = 0 := by linear_combination -hc102 + hm11
      have hn22 : N 2 2 = -N 0 0 := by linear_combination ha023
      have hn00 : N 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * (ha012 + hn22 - hn11)
      have hn22' : N 2 2 = 0 := by linear_combination hn22 - hn00
      have hm00 : M 0 0 = 0 := by linear_combination -hc012 + hn00
      have hm22 : M 2 2 = 0 := by linear_combination hd102 + hm00 + hm11
      have hm23 : M 2 3 = 0 := by linear_combination hd101 + hd202
      have hm32 : M 3 2 = M 2 1 := by linear_combination hd103 + hm01
      have hm33 : M 3 3 = 0 := by linear_combination hd003 + 2 * hm00
      have hn10 : N 1 0 = M 1 0 := hc002.symm
      have hn20 : N 2 0 = M 2 0 := by linear_combination -hc003 + hm00 - hn00
      have hn21 : N 2 1 = M 2 1 := by linear_combination -hc103 + hm01
      have hn32 : N 3 2 = M 2 1 := by linear_combination ha103 + hn21
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;> simp [hm00, hm01, hm02, hm03, hm11, hm12, hm13, hm22, hm23, hm32,
          hm33]
      · apply matrix4_ext <;> simp [hn00, hn01, hn02, hn10, hn11, hn12, hn20, hn21, hn22', hn3,
          hn32])

@[simp] theorem biderivEquivL7_toMatrix_fst (c : Fin 7 → ℂ) :
    LinearMap.toMatrix (basis4 gamma7) (basis4 gamma7)
      (((biderivEquivL7 c).toDeriv : RightLeibnizDerivation ℂ L7) : L7 →ₗ[ℂ] L7) =
        mat4 (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 1) (c 2) 0 0)
          (row4 (c 3) (c 4) (c 2) 0) := by
  simp [biderivEquivL7]

@[simp] theorem biderivEquivL7_toMatrix_snd (c : Fin 7 → ℂ) :
    LinearMap.toMatrix (basis4 gamma7) (basis4 gamma7)
      (((biderivEquivL7 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L7) : L7 →ₗ[ℂ] L7) =
        mat4 (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 1) (c 2) 0 0)
          (row4 (c 5) (c 6) (c 2) 0) := by
  simp [biderivEquivL7]

/-- The biderivation algebra of `L₇` has complex dimension `7`. -/
theorem finrank_biderivation_L7 : Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L7) = 7 :=
  finrank_biderivation_of_equiv4 gamma7 biderivEquivL7

/-! ### Family L₈ -/

/-- Explicit 6-parameter linear equivalence
`(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L8`
with parameters `(d₃₁, d₃₂, d₄₁, d₄₂, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL8 : (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L8 :=
  biderEquiv4 gamma8
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0)
          (row4 (c 0) (c 1) 0 0) (row4 (c 2) (c 3) (c 1) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero]))
      (linMat4
        (fun c ↦ mat4 (row4 0 0 0 0) (row4 0 0 0 0)
          (row4 (c 0) (c 1) 0 0) (row4 (c 4) (c 5) (c 1) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply, add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only
            [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply, smul_eq_mul,
              mul_zero])))
    (fun p k ↦ if k = 0 then p.1 2 0 else if k = 1 then p.1 2 1 else if k = 2 then p.1 3 0
      else if k = 3 then p.1 3 1 else if k = 4 then p.2 3 0 else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 gamma8 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma8_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          one_mul, mul_one, add_zero, zero_add] <;> ring))
    (fun _ ↦ antiDerEq_of_fin4 gamma8 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma8_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          one_mul, mul_one, add_zero, zero_add, sub_zero] <;> ring))
    (fun _ ↦ compatEq_of_fin4 gamma8 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [gamma8_apply, linMat4Pair_apply,
          linMat4_apply, mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, zero_mul, mul_zero,
          mul_one, add_zero, zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hc002 := compatEq_eval hC 0 0 2; have hc003 := compatEq_eval hC 0 0 3
      have hc012 := compatEq_eval hC 0 1 2; have hc102 := compatEq_eval hC 1 0 2
      have hc103 := compatEq_eval hC 1 0 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd003 := derEq_eval hM 0 0 3; have hd013 := derEq_eval hM 0 1 3
      have hd100 := derEq_eval hM 1 0 0; have hd101 := derEq_eval hM 1 0 1
      have hd102 := derEq_eval hM 1 0 2; have hd103 := derEq_eval hM 1 0 3
      have hd113 := derEq_eval hM 1 1 3; have hd202 := derEq_eval hM 2 0 2
      have hd203 := derEq_eval hM 2 0 3
      have ha023 := antiDerEq_eval hN 0 2 3; have ha102 := antiDerEq_eval hN 1 0 2
      have ha103 := antiDerEq_eval hN 1 0 3
      simp only [gamma8_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero] at *
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn01 : N 0 1 = 0 := by simpa using antiDerEq_eval hN 1 2 3
      have hn02 : N 0 2 = 0 := by simpa using antiDerEq_eval hN 1 0 0
      have hn12 : N 1 2 = 0 := by simpa using antiDerEq_eval hN 1 0 1
      simp only [hn01, hn02, hn12, hn3 3] at hc103 ha023 ha102 ha103
      have hm01 : M 0 1 = 0 := hd113.symm
      have hm00 : M 0 0 = 0 := by
        linear_combination hd013 - hd100 - hd102 + hd103 - 2 * hd113 - hd203
      have hm02 : M 0 2 = 0 := hd100
      have hm03 : M 0 3 = 0 := hd000
      have hm12 : M 1 2 = 0 := hd101
      have hm13 : M 1 3 = 0 := hd001
      have hm23 : M 2 3 = 0 := by linear_combination hd101 + hd202
      have hm32 : M 3 2 = M 2 1 := by linear_combination hd103 - hd113
      have hn00 : N 0 0 = 0 := by linear_combination hc012 + hm00
      have hn22 : N 2 2 = 0 := by linear_combination ha023 - hn00
      have hn11 : N 1 1 = 0 := by linear_combination -ha102 + hn22 - hn00
      have hm11 : M 1 1 = 0 := by linear_combination hc102 + hn11
      have hm10 : M 1 0 = 0 := by
        linear_combination -hd003 + hd100 + hd102 + hd203 + hm11
      have hm22 : M 2 2 = 0 := by linear_combination hd102 + hm00 + hm11
      have hm33 : M 3 3 = 0 := by linear_combination hd203 + hm02 + hm00 + hm22
      have hn10 : N 1 0 = 0 := by linear_combination -hc002 + hm10
      have hn20 : N 2 0 = M 2 0 := by linear_combination -hc003 + hm00 - hn00
      have hn21 : N 2 1 = M 2 1 := by linear_combination -hc103 + hm01
      have hn32 : N 3 2 = M 2 1 := by linear_combination ha103 - hn11 + hn21
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;> simp [hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm22, hm23,
          hm32, hm33]
      · apply matrix4_ext <;> simp [hn00, hn01, hn02, hn10, hn11, hn12, hn20, hn21, hn22, hn3,
          hn32])

@[simp] theorem biderivEquivL8_toMatrix_fst (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma8) (basis4 gamma8)
      (((biderivEquivL8 c).toDeriv : RightLeibnizDerivation ℂ L8) : L8 →ₗ[ℂ] L8) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) (c 1) 0) := by
  simp [biderivEquivL8]

@[simp] theorem biderivEquivL8_toMatrix_snd (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma8) (basis4 gamma8)
      (((biderivEquivL8 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L8) : L8 →ₗ[ℂ] L8) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0)
          (row4 (c 4) (c 5) (c 1) 0) := by
  simp [biderivEquivL8]

/-- The biderivation algebra of `L₈` has complex dimension `6`. -/
theorem finrank_biderivation_L8 : Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L8) = 6 :=
  finrank_biderivation_of_equiv4 gamma8 biderivEquivL8

end Papers.arxiv_2501_10887
