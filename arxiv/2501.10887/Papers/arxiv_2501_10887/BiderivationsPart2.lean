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
# Biderivations of 4-Dimensional Nilpotent Complex Right Leibniz Algebras (`L₉`–`L₁₃`)

Explicit linear parameterizations and complex dimensions of the biderivation algebras `BiDer(Lₘ)`
(`RightLeibnizLeftCompatBiderivation ℂ Lₘ`) for families `L₉`–`L₁₃(α)`, including repairs for the
Table 3
discrepancies on `L₁₀` (`D` has `(3, 2) = d₃₂`), `L₁₂` (`d` has `(3, 2) = d₃₂`), and `L₁₃(1)`
(`dim = 12 ≠ 8`).

## Main declarations

- `biderivEquivL9`–`biderivEquivL12`,
  `biderivEquivL13NeOne`, `biderivEquivL13One`: explicit linear equivalences
  `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ Lₘ`.
- `biderivEquivL9_toMatrix_fst`/`_snd` through
  `biderivEquivL13One_toMatrix_fst`/`_snd`: `@[simp]` basis matrix projections of parameterized
  biderivations.
- `finrank_biderivation_L9`–`finrank_biderivation_L12`,
  `finrank_biderivation_L13_ne_one`,
  `finrank_biderivation_L13_one`: exact complex dimensions of `BiDer(L₉)`–`BiDer(L₁₃(α))`.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 1031–1116): Table 3
  biderivation parameterizations and dimensions for `L₉`–`L₁₃(α)`.

## Formalization notes

- Table 3 (`main.tex`, arXiv:2501.10887, lines 1053–1116): `L₁₀`
  prints `(3, 2) = d₃₁` in the antiderivation matrix instead of `d₃₂`; `L₁₂` prints `(3, 2) = d₃₁`
  in the derivation matrix instead of `d₃₂`; and `L₁₃(α)` omits the parameter `α ∈ ℂ` and the
  special `12`-dimensional case `L₁₃(1)`.
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i <;> assumption

/-! ### Family L₉ -/

/-- Explicit 6-parameter linear equivalence
`(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L9`
with parameters `(d₃₁, d₃₂, d₄₁, d₄₂, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL9 : (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L9 :=
  biderEquiv4 gamma9
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4
          (row4 0 0 0 0)
          (row4 0 0 0 0)
          (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) (c 1) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
              add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul, mul_zero]))
      (linMat4
        (fun c ↦ mat4
          (row4 0 0 0 0)
          (row4 0 0 0 0)
          (row4 (c 0) (c 1) 0 0)
          (row4 (c 4) (c 5) (c 1) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
              add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul, mul_zero])))
    (fun p k ↦ if k = 0 then p.1 2 0 else if k = 1 then p.1 2 1 else if k = 2 then p.1 3 0
      else if k = 3 then p.1 3 1 else if k = 4 then p.2 3 0 else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 gamma9 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma9_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
        ring))
    (fun _ ↦ antiDerEq_of_fin4 gamma9 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma9_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
          sub_zero] <;>
        ring))
    (fun _ ↦ compatEq_of_fin4 gamma9 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma9_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero, zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn02 : N 0 2 = 0 := by simpa using antiDerEq_eval hN 1 0 0
      have hn12 : N 1 2 = 0 := by simpa using antiDerEq_eval hN 1 0 1
      have hn01 : N 0 1 = 0 := by simpa [hn12] using antiDerEq_eval hN 1 2 3
      have hc002 := compatEq_eval hC 0 0 2; have hc003 := compatEq_eval hC 0 0 3
      have hc012 := compatEq_eval hC 0 1 2; have hc102 := compatEq_eval hC 1 0 2
      have hc103 := compatEq_eval hC 1 0 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd003 := derEq_eval hM 0 0 3; have hd100 := derEq_eval hM 1 0 0
      have hd101 := derEq_eval hM 1 0 1; have hd102 := derEq_eval hM 1 0 2
      have hd103 := derEq_eval hM 1 0 3; have hd113 := derEq_eval hM 1 1 3
      have hd123 := derEq_eval hM 1 2 3; have hd202 := derEq_eval hM 2 0 2
      have hd203 := derEq_eval hM 2 0 3
      have ha023 := antiDerEq_eval hN 0 2 3; have ha102 := antiDerEq_eval hN 1 0 2
      have ha103 := antiDerEq_eval hN 1 0 3
      simp only [gamma9_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero, hn01, hn02, hn12, hn3 2, hn3 3]
        at hc002 hc003 hc012 hc102 hc103 hd000 hd001 hd003 hd100 hd101 hd102 hd103 hd113 hd123
          hd202 hd203 ha023 ha102 ha103
      have hm02 : M 0 2 = 0 := hd100
      have hm03 : M 0 3 = 0 := hd000
      have hm12 : M 1 2 = 0 := hd101
      have hm13 : M 1 3 = 0 := hd001
      have hm01 : M 0 1 = 0 := by linear_combination hd123 + hd101
      have hm23 : M 2 3 = 0 := by linear_combination hd202 + hd101
      have hm11 : M 1 1 = 2 * M 0 0 := by
        linear_combination -hd113 + hd203 + hd102 + hm02 - 2 * hm01
      have hm10 : M 1 0 = M 0 0 := by
        linear_combination (1 / 2 : ℂ) * (-hd003 + hd113) + hm01 + hm11
      have hn00 : N 0 0 = M 0 0 := by linear_combination hc012
      have hn22 : N 2 2 = -N 0 0 := by linear_combination ha023
      have hn11 : N 1 1 = -2 * N 0 0 := by linear_combination -ha102 + hn22
      have hm00 : M 0 0 = 0 := by
        linear_combination (-1 / 4 : ℂ) * (-hc102 + hm11 - hn11 + 2 * hn00)
      have hn00' : N 0 0 = 0 := by linear_combination hn00 + hm00
      have hn11' : N 1 1 = 0 := by linear_combination hn11 - 2 * hn00'
      have hn22' : N 2 2 = 0 := by linear_combination hn22 - hn00'
      have hm10' : M 1 0 = 0 := by linear_combination hm10 + hm00
      have hm11' : M 1 1 = 0 := by linear_combination hm11 + 2 * hm00
      have hm22 : M 2 2 = 0 := by linear_combination hd102 + hm00 + hm11'
      have hm33 : M 3 3 = 0 := by linear_combination hd113 + 2 * hm01 + 2 * hm11'
      have hm32 : M 3 2 = M 2 1 := by linear_combination hd103 + hm01 + hm10'
      have hn10 : N 1 0 = 0 := by linear_combination -hc002 + hm10'
      have hn20 : N 2 0 = M 2 0 := by linear_combination -hc003 + hm00 - hn00'
      have hn21 : N 2 1 = M 2 1 := by linear_combination -hc103 + hm01
      have hn32 : N 3 2 = M 2 1 := by linear_combination ha103 + hn10 - 2 * hn11' + hn21
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;>
          simp [hm00, hm01, hm02, hm03, hm10', hm11', hm12, hm13, hm22, hm23, hm32, hm33]
      · apply matrix4_ext <;>
          simp [hn00', hn01, hn02, hn10, hn11', hn12, hn20, hn21, hn22', hn3, hn32])

@[simp] theorem biderivEquivL9_toMatrix_fst (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma9) (basis4 gamma9)
      (((biderivEquivL9 c).toDeriv : RightLeibnizDerivation ℂ L9) : L9 →ₗ[ℂ] L9) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) (c 1) 0) := by
  simp [biderivEquivL9]

@[simp] theorem biderivEquivL9_toMatrix_snd (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma9) (basis4 gamma9)
      (((biderivEquivL9 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L9) : L9 →ₗ[ℂ] L9) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0)
          (row4 (c 4) (c 5) (c 1) 0) := by
  simp [biderivEquivL9]

/-- The biderivation algebra of `L₉` has complex dimension `6`. -/
theorem finrank_biderivation_L9 : Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L9) = 6 :=
  finrank_biderivation_of_equiv4 gamma9 biderivEquivL9

/-! ### Family L₁₀ -/

/-- Explicit 6-parameter linear equivalence
`(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L10`
with parameters `(d₃₁, d₃₂, d₄₁, d₄₂, D₄₁, D₄₂)` (repaired `D` entry `(3, 2) = d₃₂`). -/
noncomputable def biderivEquivL10 : (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L10 :=
  biderEquiv4 gamma10
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4
          (row4 0 0 0 0)
          (row4 0 0 0 0)
          (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) (c 1) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
              add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul, mul_zero]))
      (linMat4
        (fun c ↦ mat4
          (row4 0 0 0 0)
          (row4 0 0 0 0)
          (row4 (c 0) (c 1) 0 0)
          (row4 (c 4) (c 5) (c 1) 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
              add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul, mul_zero])))
    (fun p k ↦ if k = 0 then p.1 2 0 else if k = 1 then p.1 2 1 else if k = 2 then p.1 3 0
      else if k = 3 then p.1 3 1 else if k = 4 then p.2 3 0 else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 gamma10 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma10_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
        ring))
    (fun _ ↦ antiDerEq_of_fin4 gamma10 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma10_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
          sub_zero] <;>
        ring))
    (fun _ ↦ compatEq_of_fin4 gamma10 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma10_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero, zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn02 : N 0 2 = 0 := by simpa using antiDerEq_eval hN 1 0 0
      have hn12 : N 1 2 = 0 := by simpa using antiDerEq_eval hN 1 0 1
      have hn01 : N 0 1 = 0 := by simpa [hn12] using antiDerEq_eval hN 1 2 3
      have hc002 := compatEq_eval hC 0 0 2; have hc003 := compatEq_eval hC 0 0 3
      have hc012 := compatEq_eval hC 0 1 2; have hc103 := compatEq_eval hC 1 0 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd003 := derEq_eval hM 0 0 3; have hd013 := derEq_eval hM 0 1 3
      have hd100 := derEq_eval hM 1 0 0; have hd101 := derEq_eval hM 1 0 1
      have hd102 := derEq_eval hM 1 0 2; have hd103 := derEq_eval hM 1 0 3
      have hd113 := derEq_eval hM 1 1 3; have hd123 := derEq_eval hM 1 2 3
      have hd202 := derEq_eval hM 2 0 2; have hd203 := derEq_eval hM 2 0 3
      have ha023 := antiDerEq_eval hN 0 2 3; have ha102 := antiDerEq_eval hN 1 0 2
      have ha103 := antiDerEq_eval hN 1 0 3
      simp only [gamma10_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero, hn01, hn02, hn12, hn3 2, hn3 3]
        at hc002 hc003 hc012 hc103 hd000 hd001 hd003 hd013 hd100 hd101 hd102 hd103 hd113 hd123
          hd202 hd203 ha023 ha102 ha103
      have hm02 : M 0 2 = 0 := hd100
      have hm03 : M 0 3 = 0 := hd000
      have hm12 : M 1 2 = 0 := hd101
      have hm13 : M 1 3 = 0 := hd001
      have hm23 : M 2 3 = 0 := by linear_combination hd202 + hm12
      have hm01 : M 0 1 = 0 := by linear_combination hd123 + hm12
      have hm10 : M 1 0 = 0 := by linear_combination -(1 / 2 : ℂ) * (hd013 + hd103) - hm01
      have hm32 : M 3 2 = M 2 1 := by linear_combination (1 / 2 : ℂ) * (hd103 - hd013)
      have hm11 : M 1 1 = 0 := by linear_combination hd003 - hd203 - hd102 - hm02
      have hm33 : M 3 3 = 0 := by linear_combination hd113 + 2 * hm11
      have hm00 : M 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * (-hd003 + hm33)
      have hm22 : M 2 2 = 0 := by linear_combination hd102 + hm00 + hm11
      have hn00 : N 0 0 = 0 := by linear_combination hc012 + hm00
      have hn22 : N 2 2 = 0 := by linear_combination ha023 - hn00
      have hn11 : N 1 1 = 0 := by linear_combination -ha102 - hn00 + hn22
      have hn10 : N 1 0 = 0 := by linear_combination -hc002 + hm10
      have hn20 : N 2 0 = M 2 0 := by linear_combination -hc003 + hm00 - hn00
      have hn21 : N 2 1 = M 2 1 := by linear_combination -hc103 + hm01
      have hn32 : N 3 2 = M 2 1 := by linear_combination ha103 + hn10 + hn21
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;>
          simp [hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm22, hm23, hm32, hm33]
      · apply matrix4_ext <;>
          simp [hn00, hn01, hn02, hn10, hn11, hn12, hn20, hn21, hn22, hn3, hn32])

@[simp] theorem biderivEquivL10_toMatrix_fst (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma10) (basis4 gamma10)
      (((biderivEquivL10 c).toDeriv : RightLeibnizDerivation ℂ L10) : L10 →ₗ[ℂ] L10) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) (c 1) 0) := by
  simp [biderivEquivL10]

@[simp] theorem biderivEquivL10_toMatrix_snd (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gamma10) (basis4 gamma10)
      (((biderivEquivL10 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L10) :
        L10 →ₗ[ℂ] L10) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0)
          (row4 (c 4) (c 5) (c 1) 0) := by
  simp [biderivEquivL10]

/-- The biderivation algebra of `L₁₀` has complex dimension `6`. -/
theorem finrank_biderivation_L10 :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L10) = 6 :=
  finrank_biderivation_of_equiv4 gamma10 biderivEquivL10

/-! ### Family L₁₁ -/

/-- Explicit 8-parameter linear equivalence
`(Fin 8 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L11`
with parameters `(d₃₁, d₃₂, d₄₁, d₄₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL11 : (Fin 8 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L11 :=
  biderEquiv4 gamma11
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4
          (row4 0 0 0 0)
          (row4 0 0 0 0)
          (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
              add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul, mul_zero]))
      (linMat4
        (fun c ↦ mat4
          (row4 0 0 0 0)
          (row4 0 0 0 0)
          (row4 (c 4) (c 5) 0 0)
          (row4 (c 6) (c 7) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
              add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul, mul_zero])))
    (fun p k ↦ if k = 0 then p.1 2 0 else if k = 1 then p.1 2 1 else if k = 2 then p.1 3 0
      else if k = 3 then p.1 3 1 else if k = 4 then p.2 2 0 else if k = 5 then p.2 2 1
      else if k = 6 then p.2 3 0 else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 gamma11 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma11_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero]))
    (fun _ ↦ antiDerEq_of_fin4 gamma11 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma11_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero, sub_zero]))
    (fun _ ↦ compatEq_of_fin4 gamma11 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma11_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by
        have ht := antiDerEq_eval hN 1 1 t
        simp only [gamma11_apply, Fin.reduceEq, and_self, ↓reduceIte, zero_mul, add_zero,
          zero_add, and_false, false_and, mul_zero, sub_self, hn3 t] at ht
        linear_combination -(1 / 2 : ℂ) * ht
      have hc002 := compatEq_eval hC 0 0 2; have hc003 := compatEq_eval hC 0 0 3
      have hc113 := compatEq_eval hC 1 1 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd002 := derEq_eval hM 0 0 2; have hd003 := derEq_eval hM 0 0 3
      have hd010 := derEq_eval hM 0 1 0; have hd011 := derEq_eval hM 0 1 1
      have hd012 := derEq_eval hM 0 1 2; have hd013 := derEq_eval hM 0 1 3
      have hd102 := derEq_eval hM 1 0 2; have hd103 := derEq_eval hM 1 0 3
      have hd113 := derEq_eval hM 1 1 3
      have ha012 := antiDerEq_eval hN 0 1 2; have ha013 := antiDerEq_eval hN 0 1 3
      simp only [gamma11_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero, hn2 2, hn2 3, hn3 2, hn3 3]
        at hc002 hc003 hc113 hd000 hd001 hd002 hd003 hd010 hd011 hd012 hd013 hd102 hd103 hd113
          ha012 ha013
      have hm02 : M 0 2 = 0 := hd010
      have hm03 : M 0 3 = 0 := hd000
      have hm12 : M 1 2 = 0 := hd011
      have hm13 : M 1 3 = 0 := hd001
      have hm23 : M 2 3 = 0 := by linear_combination hd002
      have hm10 : M 1 0 = 0 := by linear_combination (1 / 4 : ℂ) * (hd012 + hd102)
      have hm01 : M 0 1 = 0 := by linear_combination -(1 / 2 : ℂ) * (hd013 + hd103) - hm10
      have hm32 : M 3 2 = 0 := by linear_combination (1 / 2 : ℂ) * (hd013 - hd103)
      have hm11 : M 1 1 = M 0 0 := by
        linear_combination (1 / 2 : ℂ) * (hd003 - hd113) - hm32
      have hn10 : N 1 0 = 0 := by linear_combination hc002 + hm10
      have hn01 : N 0 1 = 0 := by linear_combination -ha013 + hn10
      have hn00 : N 0 0 = -N 1 1 := by linear_combination -ha012 - 2 * hn10
      have hm00 : M 0 0 = 0 := by
        linear_combination (1 / 2 : ℂ) * (hc003 + hc113 - hm11 + hn00)
      have hn00' : N 0 0 = 0 := by linear_combination -hc003 + hm00
      have hn11' : N 1 1 = 0 := by linear_combination hn00 - hn00'
      have hm11' : M 1 1 = 0 := by linear_combination hm11 + hm00
      have hm22 : M 2 2 = 0 := by linear_combination hd012 + hm00 - 2 * hm10 + hm11'
      have hm33 : M 3 3 = 0 := by linear_combination hd003 + 2 * hm00
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;>
          simp [hm00, hm01, hm02, hm03, hm10, hm11', hm12, hm13, hm22, hm23, hm32, hm33]
      · apply matrix4_ext <;> simp [hn00', hn01, hn10, hn11', hn2, hn3])

@[simp] theorem biderivEquivL11_toMatrix_fst (c : Fin 8 → ℂ) :
    LinearMap.toMatrix (basis4 gamma11) (basis4 gamma11)
      (((biderivEquivL11 c).toDeriv : RightLeibnizDerivation ℂ L11) : L11 →ₗ[ℂ] L11) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) 0 0) := by
  simp [biderivEquivL11]

@[simp] theorem biderivEquivL11_toMatrix_snd (c : Fin 8 → ℂ) :
    LinearMap.toMatrix (basis4 gamma11) (basis4 gamma11)
      (((biderivEquivL11 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L11) :
        L11 →ₗ[ℂ] L11) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 4) (c 5) 0 0)
          (row4 (c 6) (c 7) 0 0) := by
  simp [biderivEquivL11]

/-- The biderivation algebra of `L₁₁` has complex dimension `8`. -/
theorem finrank_biderivation_L11 :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L11) = 8 :=
  finrank_biderivation_of_equiv4 gamma11 biderivEquivL11

/-! ### Family L₁₂ -/

/-- Explicit 8-parameter linear equivalence
`(Fin 8 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L12`
with parameters `(d₃₁, d₃₂, d₄₁, d₄₂, D₃₁, D₃₂, D₄₁, D₄₂)` (repaired `d` entry `(3, 2) = d₃₂`). -/
noncomputable def biderivEquivL12 : (Fin 8 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L12 :=
  biderEquiv4 gamma12
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4
          (row4 0 0 0 0)
          (row4 0 0 0 0)
          (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
              add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul, mul_zero]))
      (linMat4
        (fun c ↦ mat4
          (row4 0 0 0 0)
          (row4 0 0 0 0)
          (row4 (c 4) (c 5) 0 0)
          (row4 (c 6) (c 7) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
              add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul, mul_zero])))
    (fun p k ↦ if k = 0 then p.1 2 0 else if k = 1 then p.1 2 1 else if k = 2 then p.1 3 0
      else if k = 3 then p.1 3 1 else if k = 4 then p.2 2 0 else if k = 5 then p.2 2 1
      else if k = 6 then p.2 3 0 else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 gamma12 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma12_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero]))
    (fun _ ↦ antiDerEq_of_fin4 gamma12 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma12_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero, sub_zero]))
    (fun _ ↦ compatEq_of_fin4 gamma12 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma12_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 1 1 t
      have hn00 : N 0 0 = 0 := by simpa [hn2 3] using antiDerEq_eval hN 0 1 3
      have ha012 := antiDerEq_eval hN 0 1 2
      simp only [gamma12_apply, Fin.reduceEq, and_self, ↓reduceIte, zero_mul, add_zero,
        and_false, false_and, mul_one, mul_zero, hn2 2] at ha012
      have hn11 : N 1 1 = -N 1 0 := by linear_combination -ha012
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by
        fin_cases t <;> simpa [hn00, hn11] using antiDerEq_eval hN 1 0 _
      have hc003 := compatEq_eval hC 0 0 3; have hc103 := compatEq_eval hC 1 0 3
      have hc112 := compatEq_eval hC 1 1 2
      have hd002 := derEq_eval hM 0 0 2; have hd010 := derEq_eval hM 0 1 0
      have hd011 := derEq_eval hM 0 1 1; have hd012 := derEq_eval hM 0 1 2
      have hd013 := derEq_eval hM 0 1 3; have hd100 := derEq_eval hM 1 0 0
      have hd101 := derEq_eval hM 1 0 1; have hd102 := derEq_eval hM 1 0 2
      have hd103 := derEq_eval hM 1 0 3; have hd112 := derEq_eval hM 1 1 2
      have hd113 := derEq_eval hM 1 1 3
      simp only [gamma12_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero, hn00]
        at hc003 hc103 hc112 hd002 hd010 hd011 hd012 hd013 hd100 hd101 hd102 hd103 hd112 hd113
      have hm02 : M 0 2 = 0 := hd010
      have hm03 : M 0 3 = 0 := hd100
      have hm10 : M 1 0 = 0 := hd002.symm
      have hm12 : M 1 2 = 0 := hd011
      have hm13 : M 1 3 = 0 := hd101
      have hm32 : M 3 2 = 0 := hd013
      have hm01 : M 0 1 = 0 := by linear_combination -hd113 - hm32
      have hm23 : M 2 3 = 0 := by linear_combination hd102 - hm10
      have hn10 : N 1 0 = 0 := by linear_combination -hc003 + hm10
      have hn11' : N 1 1 = 0 := by linear_combination hn11 - hn10
      have hm11 : M 1 1 = 0 := by linear_combination hc103 + hn11'
      have hm22 : M 2 2 = 0 := by linear_combination -hd112 - hm01 + 2 * hm11
      have hm00 : M 0 0 = 0 := by linear_combination -hd012 + hm22 + hm10 - hm11
      have hm33 : M 3 3 = 0 := by linear_combination hd103 + hm00 + hm11
      have hn01 : N 0 1 = 0 := by linear_combination -hc112 + hm01 - hm11 + hn11'
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;>
          simp [hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm22, hm23, hm32, hm33]
      · apply matrix4_ext <;> simp [hn00, hn01, hn10, hn11', hn2, hn3])

@[simp] theorem biderivEquivL12_toMatrix_fst (c : Fin 8 → ℂ) :
    LinearMap.toMatrix (basis4 gamma12) (basis4 gamma12)
      (((biderivEquivL12 c).toDeriv : RightLeibnizDerivation ℂ L12) : L12 →ₗ[ℂ] L12) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) 0 0) := by
  simp [biderivEquivL12]

@[simp] theorem biderivEquivL12_toMatrix_snd (c : Fin 8 → ℂ) :
    LinearMap.toMatrix (basis4 gamma12) (basis4 gamma12)
      (((biderivEquivL12 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L12) :
        L12 →ₗ[ℂ] L12) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 4) (c 5) 0 0)
          (row4 (c 6) (c 7) 0 0) := by
  simp [biderivEquivL12]

/-- The biderivation algebra of `L₁₂` has complex dimension `8`. -/
theorem finrank_biderivation_L12 :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L12) = 8 :=
  finrank_biderivation_of_equiv4 gamma12 biderivEquivL12

/-! ### Family L₁₃(α) -/

/-- Explicit 8-parameter linear equivalence
`(Fin 8 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (L13 α)` for `α ≠ 1` with parameters
`(d₃₁, d₃₂, d₄₁, d₄₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL13NeOne (α : ℂ) (hα : α ≠ 1) :
    (Fin 8 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (L13 α) :=
  biderEquiv4 (gamma13 α)
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4
          (row4 0 0 0 0)
          (row4 0 0 0 0)
          (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
              add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul, mul_zero]))
      (linMat4
        (fun c ↦ mat4
          (row4 0 0 0 0)
          (row4 0 0 0 0)
          (row4 (c 4) (c 5) 0 0)
          (row4 (c 6) (c 7) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply,
              add_zero])
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul, mul_zero])))
    (fun p k ↦ if k = 0 then p.1 2 0 else if k = 1 then p.1 2 1 else if k = 2 then p.1 3 0
      else if k = 3 then p.1 3 1 else if k = 4 then p.2 2 0 else if k = 5 then p.2 2 1
      else if k = 6 then p.2 3 0 else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 (gamma13 α) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma13_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero]))
    (fun _ ↦ antiDerEq_of_fin4 (gamma13 α) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma13_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero, sub_zero]))
    (fun _ ↦ compatEq_of_fin4 (gamma13 α) _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma13_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα
      have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 1 1 t
      have ha012 := antiDerEq_eval hN 0 1 2; have ha013 := antiDerEq_eval hN 0 1 3
      have hc002 := compatEq_eval hC 0 0 2; have hc013 := compatEq_eval hC 0 1 3
      have hc113 := compatEq_eval hC 1 1 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd002 := derEq_eval hM 0 0 2; have hd003 := derEq_eval hM 0 0 3
      have hd010 := derEq_eval hM 0 1 0; have hd011 := derEq_eval hM 0 1 1
      have hd012 := derEq_eval hM 0 1 2; have hd013 := derEq_eval hM 0 1 3
      have hd103 := derEq_eval hM 1 0 3; have hd112 := derEq_eval hM 1 1 2
      have hd113 := derEq_eval hM 1 1 3
      simp only [gamma13_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero, hn2 2, hn2 3, hn3 2, hn3 3]
        at ha012 ha013 hc002 hc013 hc113 hd000 hd001 hd002 hd003 hd010 hd011 hd012 hd013 hd103
          hd112 hd113
      have hm10 : M 1 0 = 0 := by
        have hfac : (α - 1) * M 1 0 = 0 := by linear_combination -hd103 - α * hd003
        exact (mul_eq_zero.mp hfac).resolve_left hne
      have hm01 : M 0 1 = 0 := by
        have hfac : (α - 1) * M 0 1 = 0 := by linear_combination hd112 + hd012
        exact (mul_eq_zero.mp hfac).resolve_left hne
      have hm11 : M 1 1 = M 0 0 := by linear_combination hd013 + hd113 + hm01 - hm10
      have hn01 : N 0 1 = -α * N 0 0 := by linear_combination -ha012
      have hn11 : N 1 1 = -N 1 0 := by linear_combination -ha013
      have hn10 : N 1 0 = 0 := by
        have hfac : (α - 1) * N 1 0 = 0 := by
          linear_combination hc002 - hc013 + (α - 1) * hm10
        exact (mul_eq_zero.mp hfac).resolve_left hne
      have hn11' : N 1 1 = 0 := by linear_combination hn11 - hn10
      have hn00eq : N 0 0 = M 0 0 := by linear_combination -hc013 - hm10 + hn10
      have hm00 : M 0 0 = 0 := by
        have hfac : (α - 1) * M 0 0 = 0 := by
          linear_combination hc113 - hm01 + hm11 + hn01 - hn11' - α * hn00eq
        exact (mul_eq_zero.mp hfac).resolve_left hne
      have hn00 : N 0 0 = 0 := by linear_combination hn00eq + hm00
      have hn01' : N 0 1 = 0 := by linear_combination hn01 - α * hn00
      have hm11' : M 1 1 = 0 := by linear_combination hm11 + hm00
      have hm02 : M 0 2 = 0 := hd000
      have hm03 : M 0 3 = 0 := hd010
      have hm12 : M 1 2 = 0 := hd001
      have hm13 : M 1 3 = 0 := hd011
      have hm22 : M 2 2 = 0 := by linear_combination hd002 + 2 * hm00 - α * hm10
      have hm23 : M 2 3 = 0 := by linear_combination hd012 + hm01
      have hm32 : M 3 2 = 0 := by linear_combination hd003 + hm10
      have hm33 : M 3 3 = 0 := by linear_combination hd013 + hm00 - hm10 + hm11'
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;>
          simp [hm00, hm01, hm02, hm03, hm10, hm11', hm12, hm13, hm22, hm23, hm32, hm33]
      · apply matrix4_ext <;> simp [hn00, hn01', hn10, hn11', hn2, hn3])

@[simp] theorem biderivEquivL13NeOne_toMatrix_fst (α : ℂ) (hα : α ≠ 1) (c : Fin 8 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma13 α)) (basis4 (gamma13 α))
      (((biderivEquivL13NeOne α hα c).toDeriv : RightLeibnizDerivation ℂ (L13 α)) :
        L13 α →ₗ[ℂ] L13 α) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) (c 1) 0 0)
          (row4 (c 2) (c 3) 0 0) := by
  simp [biderivEquivL13NeOne]

@[simp] theorem biderivEquivL13NeOne_toMatrix_snd (α : ℂ) (hα : α ≠ 1) (c : Fin 8 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma13 α)) (basis4 (gamma13 α))
      (((biderivEquivL13NeOne α hα c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ (L13 α)) :
        L13 α →ₗ[ℂ] L13 α) =
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 4) (c 5) 0 0)
          (row4 (c 6) (c 7) 0 0) := by
  simp [biderivEquivL13NeOne]

/-- For `α ≠ 1`, the biderivation algebra of `L₁₃(α)` has complex dimension `8`. -/
theorem finrank_biderivation_L13_ne_one (α : ℂ) (hα : α ≠ 1) :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ (L13 α)) = 8 :=
  finrank_biderivation_of_equiv4 (gamma13 α) (biderivEquivL13NeOne α hα)

/-- Explicit 12-parameter linear equivalence
`(Fin 12 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (L13 1)` at `α = 1` with parameters
`(d₃₁, d₃₂, d₄₁, d₄₂, d₄₃, d₄₄, D₁₂, D₂₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL13One :
    (Fin 12 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (L13 1) :=
  biderEquiv4 (gamma13 1)
    (linMat4Pair
      (linMat4
        (fun c ↦ mat4
          (row4 (c 4 - c 6 + c 7) (c 5 + 2 * c 6 - 2 * c 7) 0 0)
          (row4 (c 4) (c 5 + c 6 - c 7) 0 0)
          (row4 (c 0) (c 1) (c 4 - 2 * c 6 + 2 * c 7) (c 5 + 2 * c 6 - 2 * c 7))
          (row4 (c 2) (c 3) (c 4) (c 5)))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
            ring)
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul] <;> ring))
      (linMat4
        (fun c ↦ mat4
          (row4 (-c 6) (c 6) 0 0)
          (row4 (-c 7) (c 7) 0 0)
          (row4 (c 8) (c 9) 0 0)
          (row4 (c 10) (c 11) 0 0))
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
            ring)
        (fun _ _ ↦ by
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
              smul_eq_mul] <;> ring)))
    (fun p k ↦ if k = 0 then p.1 2 0 else if k = 1 then p.1 2 1 else if k = 2 then p.1 3 0
      else if k = 3 then p.1 3 1 else if k = 4 then p.1 3 2 else if k = 5 then p.1 3 3
      else if k = 6 then p.2 0 1 else if k = 7 then p.2 1 1 else if k = 8 then p.2 2 0
      else if k = 9 then p.2 2 1 else if k = 10 then p.2 3 0 else p.2 3 1)
    (fun _ ↦ derEq_of_fin4 (gamma13 1) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma13_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
        ring))
    (fun _ ↦ antiDerEq_of_fin4 (gamma13 1) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma13_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero] <;>
        ring))
    (fun _ ↦ compatEq_of_fin4 (gamma13 1) _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma13_apply, linMat4Pair_apply, linMat4_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self,
          and_false, false_and, zero_mul, mul_zero, mul_one, add_zero] <;>
        ring))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)
    (fun ⟨M, N⟩ hM hN hC ↦ by
      have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 0 0 t
      have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 1 1 t
      have ha012 := antiDerEq_eval hN 0 1 2; have ha013 := antiDerEq_eval hN 0 1 3
      have hc002 := compatEq_eval hC 0 0 2; have hc113 := compatEq_eval hC 1 1 3
      have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
      have hd002 := derEq_eval hM 0 0 2; have hd003 := derEq_eval hM 0 0 3
      have hd010 := derEq_eval hM 0 1 0; have hd011 := derEq_eval hM 0 1 1
      have hd012 := derEq_eval hM 0 1 2; have hd113 := derEq_eval hM 1 1 3
      simp only [gamma13_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, and_false, false_and, mul_one, mul_zero, hn2 2, hn2 3, hn3 2, hn3 3]
        at ha012 ha013 hc002 hc113 hd000 hd001 hd002 hd003 hd010 hd011 hd012 hd113
      have hn00 : N 0 0 = -N 0 1 := by linear_combination -ha012
      have hn10 : N 1 0 = -N 1 1 := by linear_combination -ha013
      have hm10 : M 1 0 = M 3 2 := by linear_combination -hd003
      have hm00 : M 0 0 = M 3 2 - N 0 1 + N 1 1 := by
        linear_combination hc002 + hm10 + hn00 - hn10
      have hm11 : M 1 1 = M 3 3 + N 0 1 - N 1 1 := by linear_combination hd113 + hc113
      have hm01 : M 0 1 = M 3 3 + 2 * N 0 1 - 2 * N 1 1 := by
        linear_combination hc113 + hm11
      have hm22 : M 2 2 = M 3 2 - 2 * N 0 1 + 2 * N 1 1 := by
        linear_combination hd002 + 2 * hm00 - hm10
      have hm23 : M 2 3 = M 3 3 + 2 * N 0 1 - 2 * N 1 1 := by
        linear_combination hd012 + hm01
      refine Prod.ext ?_ ?_
      · apply matrix4_ext <;>
          simp [hm00, hm01, hm10, hm11, hm22, hm23, hd000, hd010, hd001, hd011]
      · apply matrix4_ext <;> simp [hn00, hn10, hn2, hn3])

@[simp] theorem biderivEquivL13One_toMatrix_fst (c : Fin 12 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma13 1)) (basis4 (gamma13 1))
      (((biderivEquivL13One c).toDeriv : RightLeibnizDerivation ℂ (L13 1)) :
        L13 1 →ₗ[ℂ] L13 1) =
        mat4
          (row4 (c 4 - c 6 + c 7) (c 5 + 2 * c 6 - 2 * c 7) 0 0)
          (row4 (c 4) (c 5 + c 6 - c 7) 0 0)
          (row4 (c 0) (c 1) (c 4 - 2 * c 6 + 2 * c 7) (c 5 + 2 * c 6 - 2 * c 7))
          (row4 (c 2) (c 3) (c 4) (c 5)) := by
  simp [biderivEquivL13One]

@[simp] theorem biderivEquivL13One_toMatrix_snd (c : Fin 12 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma13 1)) (basis4 (gamma13 1))
      (((biderivEquivL13One c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ (L13 1)) :
        L13 1 →ₗ[ℂ] L13 1) =
        mat4
          (row4 (-c 6) (c 6) 0 0)
          (row4 (-c 7) (c 7) 0 0)
          (row4 (c 8) (c 9) 0 0)
          (row4 (c 10) (c 11) 0 0) := by
  simp [biderivEquivL13One]

/-- At `α = 1`, the biderivation algebra of `L₁₃(1)` has complex dimension `12`. -/
theorem finrank_biderivation_L13_one :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ (L13 1)) = 12 :=
  finrank_biderivation_of_equiv4 (gamma13 1) biderivEquivL13One

end Papers.arxiv_2501_10887
