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
# Biderivations of 4-Dimensional Nilpotent Complex Right Leibniz Algebras (`L₁₈`–`L₂₁`)

Explicit linear parameterizations and complex dimensions of the biderivation algebras `BiDer(Lₘ)`
(`RightLeibnizLeftCompatBiderivation ℂ Lₘ`) for families `L₁₈`–`L₂₁`, including the complete
`L₂₀(α)`
case split between `α ≠ 1 ∧ α ≠ -1` (repairing the sign of `(1, 1) = ((1 - α)/(1 + α)) d₂₂`) and
`α = -1`.

## Main declarations

- `biderivEquivL18`, `biderivEquivL19`,
  `biderivEquivL20NeNegOne`, `biderivEquivL20NegOne`,
  `biderivEquivL21`: explicit linear equivalences
  `(Fin d → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ Lₘ`.
- `biderivEquivL18_toMatrix_fst`/`_snd` through
  `biderivEquivL21_toMatrix_fst`/`_snd`: `@[simp]` basis matrix projections of parameterized
  biderivations.
- `finrank_biderivation_L18`, `finrank_biderivation_L19`,
  `finrank_biderivation_L20_ne_neg_one`,
  `finrank_biderivation_L20_neg_one`, `finrank_biderivation_L21`: exact
  complex dimensions of `BiDer(L₁₈)`–`BiDer(L₂₁)`.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 1179–1257): Table 3
  biderivation parameterizations and dimensions for `L₁₈`–`L₂₁`.

## Formalization notes

- Table 3 (`main.tex`, arXiv:2501.10887, lines 1223–1237):
  `L₂₀(α)` prints `(1, 1) = ((α - 1)/(α + 1)) d₂₂` with opposite numerator sign to
  `((1 - α)/(1 + α)) d₂₂` (making `d₁₁ + d₂₂ ≠ (2/(α + 1)) d₂₂`) and omits the `α = -1` branch
  where `d₂₂ = 0` and `d₁₁ = D₁₁ = d₄₄` is free (`dim = 10`).
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i <;> assumption

/-! ### Family L₁₈ -/

private def paramL18 :
    (Fin 11 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  linMat4Pair
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) 0 0)
        (row4 0 (c 2) 0 0)
        (row4 (c 3) (c 4) (c 0 + c 2) 0)
        (row4 (c 5) (c 6) 0 (2 * c 2)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
          ring1)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring1))
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) 0 0)
        (row4 0 (c 2) 0 0)
        (row4 (c 7) (c 8) (c 0 + c 2) 0)
        (row4 (c 9) (c 10) 0 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
          ring1)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring1))

@[simp] private lemma paramL18_fst (c : Fin 11 → ℂ) :
    (paramL18 c).1 =
      mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 3) (c 4) (c 0 + c 2) 0)
        (row4 (c 5) (c 6) 0 (2 * c 2)) := rfl

@[simp] private lemma paramL18_snd (c : Fin 11 → ℂ) :
    (paramL18 c).2 =
      mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 7) (c 8) (c 0 + c 2) 0)
        (row4 (c 9) (c 10) 0 0) := rfl

private def cOfL18
    (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 11) : ℂ :=
  if k = 0 then p.1 0 0 else if k = 1 then p.1 0 1 else if k = 2 then p.1 1 1
  else if k = 3 then p.1 2 0 else if k = 4 then p.1 2 1 else if k = 5 then p.1 3 0
  else if k = 6 then p.1 3 1 else if k = 7 then p.2 2 0 else if k = 8 then p.2 2 1
  else if k = 9 then p.2 3 0 else p.2 3 1

private lemma hright_L18 (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ)
    (hM : derEq gamma18 p.1) (hN : antiDerEq gamma18 p.2) (hC : compatEq gamma18 p.1 p.2) :
    paramL18 (cOfL18 p) = p := by
  rcases p with ⟨M, N⟩
  have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 1 1 t
  have hn02 : N 0 2 = 0 := by simpa using antiDerEq_eval hN 0 1 0
  have hn12 : N 1 2 = 0 := by simpa using antiDerEq_eval hN 0 1 1
  have hn22 : N 2 2 = N 0 0 + N 1 1 := by simpa using antiDerEq_eval hN 0 1 2
  have hn32 : N 3 2 = -N 1 0 := by simpa using antiDerEq_eval hN 0 1 3
  have hc012 := compatEq_eval hC 0 1 2; have hc013 := compatEq_eval hC 0 1 3
  have hc112 := compatEq_eval hC 1 1 2; have hc113 := compatEq_eval hC 1 1 3
  have hd010 := derEq_eval hM 0 1 0; have hd011 := derEq_eval hM 0 1 1
  have hd012 := derEq_eval hM 0 1 2; have hd013 := derEq_eval hM 0 1 3
  have hd103 := derEq_eval hM 1 0 3; have hd110 := derEq_eval hM 1 1 0
  have hd111 := derEq_eval hM 1 1 1; have hd112 := derEq_eval hM 1 1 2
  have hd113 := derEq_eval hM 1 1 3
  simp only [gamma18_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
    zero_add, and_false, false_and, mul_one, mul_zero] at *
  have hm02 : M 0 2 = 0 := hd010
  have hm03 : M 0 3 = 0 := hd110
  have hm10 : M 1 0 = 0 := by linear_combination -(1 / 2 : ℂ) * hd013 - (1 / 2 : ℂ) * hd103
  have hm12 : M 1 2 = 0 := hd011
  have hm13 : M 1 3 = 0 := hd111
  have hm22 : M 2 2 = M 0 0 + M 1 1 := hd012
  have hm23 : M 2 3 = 0 := by linear_combination hd112
  have hm32 : M 3 2 = 0 := by linear_combination (1 / 2 : ℂ) * hd013 - (1 / 2 : ℂ) * hd103
  have hm33 : M 3 3 = 2 * M 1 1 := by linear_combination hd113
  have hn00 : N 0 0 = M 0 0 := hc012.symm
  have hn01 : N 0 1 = M 0 1 := hc112.symm
  have hn10 : N 1 0 = 0 := by linear_combination -hc013 + hm10
  have hn11 : N 1 1 = M 1 1 := hc113.symm
  have hn22' : N 2 2 = M 0 0 + M 1 1 := by linear_combination hn22 + hn00 + hn11
  have hn32' : N 3 2 = 0 := by linear_combination hn32 - hn10
  refine Prod.ext ?_ ?_
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfL18, hm02, hm03, hm10, hm12, hm13, hm22, hm23, hm32, hm33]
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfL18, hn00, hn01, hn02, hn10, hn11, hn12, hn22', hn3, hn32']

/-- Explicit 11-parameter linear equivalence
`(Fin 11 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L18` with parameters
`(d₁₁, d₁₂, d₂₂, d₃₁, d₃₂, d₄₁, d₄₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL18 : (Fin 11 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L18 :=
  biderEquiv4 gamma18 paramL18 cOfL18
    (fun _ ↦ derEq_of_fin4 gamma18 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma18_apply, paramL18_fst, mat4_apply, row4_zero, row4_one, row4_two,
          row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
        ring1))
    (fun _ ↦ antiDerEq_of_fin4 gamma18 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma18_apply, paramL18_snd, mat4_apply, row4_zero, row4_one, row4_two,
          row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
        ring1))
    (fun _ ↦ compatEq_of_fin4 gamma18 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma18_apply, paramL18_fst, paramL18_snd, mat4_apply, row4_zero, row4_one,
          row4_two, row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
          mul_zero, zero_mul, add_zero, zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp [cOfL18])
    hright_L18

@[simp] theorem biderivEquivL18_toMatrix_fst (c : Fin 11 → ℂ) :
    LinearMap.toMatrix (basis4 gamma18) (basis4 gamma18)
      (((biderivEquivL18 c).toDeriv : RightLeibnizDerivation ℂ L18) : L18 →ₗ[ℂ] L18) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 3) (c 4) (c 0 + c 2) 0)
          (row4 (c 5) (c 6) 0 (2 * c 2)) := by
  simp [biderivEquivL18]

@[simp] theorem biderivEquivL18_toMatrix_snd (c : Fin 11 → ℂ) :
    LinearMap.toMatrix (basis4 gamma18) (basis4 gamma18)
      (((biderivEquivL18 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L18) :
        L18 →ₗ[ℂ] L18) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 7) (c 8) (c 0 + c 2) 0)
          (row4 (c 9) (c 10) 0 0) := by
  simp [biderivEquivL18]

/-- The biderivation algebra of `L₁₈` has complex dimension `11`. -/
theorem finrank_biderivation_L18 :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L18) = 11 :=
  finrank_biderivation_of_equiv4 gamma18 biderivEquivL18

/-! ### Family L₁₉ -/

private def paramL19 :
    (Fin 12 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  linMat4Pair
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) 0 0)
        (row4 0 (c 2) 0 0)
        (row4 (c 3) (c 4) (2 * c 2) 0)
        (row4 (c 5) (c 6) (c 1) (c 0 + c 2)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
          ring1)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring1))
    (linMat4
      (fun c ↦ mat4
        (row4 0 (c 7) 0 0)
        (row4 0 (c 2) 0 0)
        (row4 (c 8) (c 9) 0 0)
        (row4 (c 10) (c 11) 0 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
          ring1)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring1))

@[simp] private lemma paramL19_fst (c : Fin 12 → ℂ) :
    (paramL19 c).1 =
      mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 3) (c 4) (2 * c 2) 0)
        (row4 (c 5) (c 6) (c 1) (c 0 + c 2)) := rfl

@[simp] private lemma paramL19_snd (c : Fin 12 → ℂ) :
    (paramL19 c).2 =
      mat4 (row4 0 (c 7) 0 0) (row4 0 (c 2) 0 0) (row4 (c 8) (c 9) 0 0)
        (row4 (c 10) (c 11) 0 0) := rfl

private def cOfL19
    (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 12) : ℂ :=
  if k = 0 then p.1 0 0 else if k = 1 then p.1 0 1 else if k = 2 then p.1 1 1
  else if k = 3 then p.1 2 0 else if k = 4 then p.1 2 1 else if k = 5 then p.1 3 0
  else if k = 6 then p.1 3 1 else if k = 7 then p.2 0 1 else if k = 8 then p.2 2 0
  else if k = 9 then p.2 2 1 else if k = 10 then p.2 3 0 else p.2 3 1

private lemma hright_L19 (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ)
    (hM : derEq gamma19 p.1) (hN : antiDerEq gamma19 p.2) (hC : compatEq gamma19 p.1 p.2) :
    paramL19 (cOfL19 p) = p := by
  rcases p with ⟨M, N⟩
  have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 1 1 t
  have hn10 : N 1 0 = 0 := by simpa using antiDerEq_eval hN 0 1 2
  have hn00 : N 0 0 = 0 := by simpa using antiDerEq_eval hN 0 1 3
  have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by
    fin_cases t <;> simpa [hn00, hn10] using antiDerEq_eval hN 1 0 _
  have hc112 := compatEq_eval hC 1 1 2
  have hd003 := derEq_eval hM 0 0 3; have hd100 := derEq_eval hM 1 0 0
  have hd101 := derEq_eval hM 1 0 1; have hd102 := derEq_eval hM 1 0 2
  have hd103 := derEq_eval hM 1 0 3; have hd110 := derEq_eval hM 1 1 0
  have hd111 := derEq_eval hM 1 1 1; have hd112 := derEq_eval hM 1 1 2
  have hd113 := derEq_eval hM 1 1 3
  simp only [gamma19_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
    zero_add, and_false, false_and, mul_one, mul_zero] at *
  have hm02 : M 0 2 = 0 := hd110
  have hm03 : M 0 3 = 0 := hd100
  have hm10 : M 1 0 = 0 := hd003.symm
  have hm12 : M 1 2 = 0 := hd111
  have hm13 : M 1 3 = 0 := hd101
  have hm22 : M 2 2 = 2 * M 1 1 := by linear_combination hd112
  have hm23 : M 2 3 = 0 := by linear_combination hd102 - hd003
  have hm32 : M 3 2 = M 0 1 := hd113
  have hm33 : M 3 3 = M 0 0 + M 1 1 := by linear_combination hd103
  have hn11 : N 1 1 = M 1 1 := hc112.symm
  refine Prod.ext ?_ ?_
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfL19, hm02, hm03, hm10, hm12, hm13, hm22, hm23, hm32, hm33]
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfL19, hn00, hn10, hn11, hn2, hn3]

/-- Explicit 12-parameter linear equivalence
`(Fin 12 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L19` with parameters
`(d₁₁, d₁₂, d₂₂, d₃₁, d₃₂, d₄₁, d₄₂, D₁₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL19 : (Fin 12 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L19 :=
  biderEquiv4 gamma19 paramL19 cOfL19
    (fun _ ↦ derEq_of_fin4 gamma19 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma19_apply, paramL19_fst, mat4_apply, row4_zero, row4_one, row4_two,
          row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
        ring1))
    (fun _ ↦ antiDerEq_of_fin4 gamma19 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma19_apply, paramL19_snd, mat4_apply, row4_zero, row4_one, row4_two,
          row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
        ring1))
    (fun _ ↦ compatEq_of_fin4 gamma19 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma19_apply, paramL19_fst, paramL19_snd, mat4_apply, row4_zero, row4_one,
          row4_two, row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
          mul_zero, zero_mul, add_zero, zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp [cOfL19])
    hright_L19

@[simp] theorem biderivEquivL19_toMatrix_fst (c : Fin 12 → ℂ) :
    LinearMap.toMatrix (basis4 gamma19) (basis4 gamma19)
      (((biderivEquivL19 c).toDeriv : RightLeibnizDerivation ℂ L19) : L19 →ₗ[ℂ] L19) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 0 (c 2) 0 0) (row4 (c 3) (c 4) (2 * c 2) 0)
          (row4 (c 5) (c 6) (c 1) (c 0 + c 2)) := by
  simp [biderivEquivL19]

@[simp] theorem biderivEquivL19_toMatrix_snd (c : Fin 12 → ℂ) :
    LinearMap.toMatrix (basis4 gamma19) (basis4 gamma19)
      (((biderivEquivL19 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L19) :
        L19 →ₗ[ℂ] L19) =
        mat4 (row4 0 (c 7) 0 0) (row4 0 (c 2) 0 0) (row4 (c 8) (c 9) 0 0)
          (row4 (c 10) (c 11) 0 0) := by
  simp [biderivEquivL19]

/-- The biderivation algebra of `L₁₉` has complex dimension `12`. -/
theorem finrank_biderivation_L19 :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L19) = 12 :=
  finrank_biderivation_of_equiv4 gamma19 biderivEquivL19

/-! ### Family L₂₀(α) -/

private noncomputable def paramL20NeNegOne (α : ℂ) :
    (Fin 10 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  linMat4Pair
    (linMat4
      (fun c ↦ mat4
        (row4 (((1 - α) / (1 + α)) * c 1) (c 0) 0 0)
        (row4 0 (c 1) 0 0)
        (row4 (c 2) (c 3) (2 * c 1) 0)
        (row4 (c 4) (c 5) ((2 / (1 - α)) * c 0) ((2 / (1 + α)) * c 1)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
          ring1)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring1))
    (linMat4
      (fun c ↦ mat4
        (row4 (((1 - α) / (1 + α)) * c 1) (c 0) 0 0)
        (row4 0 (c 1) 0 0)
        (row4 (c 6) (c 7) 0 0)
        (row4 (c 8) (c 9) 0 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
          ring1)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring1))

@[simp] private lemma paramL20NeNegOne_fst (α : ℂ) (c : Fin 10 → ℂ) :
    (paramL20NeNegOne α c).1 =
      mat4 (row4 (((1 - α) / (1 + α)) * c 1) (c 0) 0 0) (row4 0 (c 1) 0 0)
        (row4 (c 2) (c 3) (2 * c 1) 0)
        (row4 (c 4) (c 5) ((2 / (1 - α)) * c 0) ((2 / (1 + α)) * c 1)) := rfl

@[simp] private lemma paramL20NeNegOne_snd (α : ℂ) (c : Fin 10 → ℂ) :
    (paramL20NeNegOne α c).2 =
      mat4 (row4 (((1 - α) / (1 + α)) * c 1) (c 0) 0 0) (row4 0 (c 1) 0 0)
        (row4 (c 6) (c 7) 0 0) (row4 (c 8) (c 9) 0 0) := rfl

private def cOfL20NeNegOne
    (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 10) : ℂ :=
  if k = 0 then p.1 0 1 else if k = 1 then p.1 1 1 else if k = 2 then p.1 2 0
  else if k = 3 then p.1 2 1 else if k = 4 then p.1 3 0 else if k = 5 then p.1 3 1
  else if k = 6 then p.2 2 0 else if k = 7 then p.2 2 1 else if k = 8 then p.2 3 0
  else p.2 3 1

private lemma hmemDeriv_L20_ne_neg_one (α : ℂ) (hα1 : α ≠ 1) (hαm1 : α ≠ -1)
    (c : Fin 10 → ℂ) : derEq (gamma20 α hα1) (paramL20NeNegOne α c).1 := by
  have hne1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hnep1 : 1 + α ≠ 0 := by intro h; apply hαm1; linear_combination h
  have h1 : 2 / (1 + α) * c 1 = (1 - α) / (1 + α) * c 1 + c 1 := by
    simp only [div_eq_mul_inv]
    linear_combination c 1 * mul_inv_cancel₀ hnep1
  have h2 : (1 + α) / (1 - α) * (2 / (1 + α) * c 1) =
      (1 - α) / (1 + α) * c 1 * ((1 + α) / (1 - α)) + c 1 * ((1 + α) / (1 - α)) := by
    rw [h1]; ring1
  have h3 : 2 / (1 - α) * c 0 = c 0 + c 0 * ((1 + α) / (1 - α)) := by
    simp only [div_eq_mul_inv]
    linear_combination c 0 * mul_inv_cancel₀ hne1
  refine derEq_of_fin4 (gamma20 α hα1) _ ?_
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [gamma20_apply, paramL20NeNegOne_fst, mat4_apply, row4_zero, row4_one, row4_two,
      row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, zero_mul, mul_zero,
      one_mul, mul_one, add_zero, zero_add] <;>
    first | exact h1 | exact h2 | exact h3 | ring1

private lemma hmemAnti_L20_ne_neg_one (α : ℂ) (hα1 : α ≠ 1) (hαm1 : α ≠ -1)
    (c : Fin 10 → ℂ) : antiDerEq (gamma20 α hα1) (paramL20NeNegOne α c).2 := by
  have hne1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hnep1 : 1 + α ≠ 0 := by intro h; apply hαm1; linear_combination h
  have hprod : (1 - α) / (1 + α) * c 1 * ((1 + α) / (1 - α)) = c 1 := by
    simp only [div_eq_mul_inv]
    calc (1 - α) * (1 + α)⁻¹ * c 1 * ((1 + α) * (1 - α)⁻¹)
        = c 1 * ((1 - α) * (1 - α)⁻¹) * ((1 + α) * (1 + α)⁻¹) := by ring1
      _ = c 1 := by rw [mul_inv_cancel₀ hne1, mul_inv_cancel₀ hnep1, mul_one, mul_one]
  refine antiDerEq_of_fin4 (gamma20 α hα1) _ ?_
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [gamma20_apply, paramL20NeNegOne_snd, mat4_apply, row4_zero, row4_one, row4_two,
      row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, zero_mul, mul_zero,
      mul_one, add_zero, zero_add, sub_zero] <;>
    first | linear_combination hprod | linear_combination -hprod | ring1

private lemma hright_L20_ne_neg_one (α : ℂ) (hα1 : α ≠ 1) (hαm1 : α ≠ -1)
    (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ)
    (hM : derEq (gamma20 α hα1) p.1) (hN : antiDerEq (gamma20 α hα1) p.2)
    (hC : compatEq (gamma20 α hα1) p.1 p.2) :
    paramL20NeNegOne α (cOfL20NeNegOne p) = p := by
  rcases p with ⟨M, N⟩
  have hne1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hnep1 : 1 + α ≠ 0 := by intro h; apply hαm1; linear_combination h
  have hsum : (1 + α) / (1 - α) + 1 = 2 / (1 - α) := by
    simp only [div_eq_mul_inv]
    linear_combination -mul_inv_cancel₀ hne1
  have hsum_pos : (1 - α) / (1 + α) + 1 = 2 / (1 + α) := by
    simp only [div_eq_mul_inv]
    linear_combination -mul_inv_cancel₀ hnep1
  have hinv : ((1 - α) / (1 + α)) * ((1 + α) / (1 - α)) = 1 := by
    simp only [div_eq_mul_inv]
    calc (1 - α) * (1 + α)⁻¹ * ((1 + α) * (1 - α)⁻¹)
        = ((1 - α) * (1 - α)⁻¹) * ((1 + α) * (1 + α)⁻¹) := by ring1
      _ = 1 := by rw [mul_inv_cancel₀ hne1, mul_inv_cancel₀ hnep1, mul_one]
  have hcoeff : 1 + (1 + α) / (1 - α) ≠ 0 := by
    rw [add_comm, hsum]
    exact div_ne_zero two_ne_zero hne1
  have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 1 1 t
  have hn03 : N 0 3 = 0 := by simpa using antiDerEq_eval hN 0 1 0
  have hn13 : N 1 3 = 0 := by simpa using antiDerEq_eval hN 0 1 1
  have ha012 := antiDerEq_eval hN 0 1 2; have ha013 := antiDerEq_eval hN 0 1 3
  have ha102 := antiDerEq_eval hN 1 0 2; have ha103 := antiDerEq_eval hN 1 0 3
  have hc013 := compatEq_eval hC 0 1 3; have hc112 := compatEq_eval hC 1 1 2
  have hc113 := compatEq_eval hC 1 1 3
  have hd003 := derEq_eval hM 0 0 3; have hd010 := derEq_eval hM 0 1 0
  have hd011 := derEq_eval hM 0 1 1; have hd012 := derEq_eval hM 0 1 2
  have hd013 := derEq_eval hM 0 1 3; have hd110 := derEq_eval hM 1 1 0
  have hd111 := derEq_eval hM 1 1 1; have hd112 := derEq_eval hM 1 1 2
  have hd113 := derEq_eval hM 1 1 3
  simp only [gamma20_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
    zero_add, and_false, false_and, mul_one, mul_zero, hn2 2, hn2 3] at *
  have hm10 : M 1 0 = 0 := by
    have hfac : (2 / (1 - α)) * M 1 0 = 0 := by
      calc (2 / (1 - α)) * M 1 0 = ((1 + α) / (1 - α) + 1) * M 1 0 := by rw [hsum]
        _ = 0 := by linear_combination -hd003
    exact (mul_eq_zero.mp hfac).resolve_left (div_ne_zero two_ne_zero hne1)
  have hn10 : N 1 0 = 0 := by
    have hfac : (1 + (1 + α) / (1 - α)) * N 1 0 = 0 := by
      linear_combination ((1 + α) / (1 - α)) * ha012 - ha102
    exact (mul_eq_zero.mp hfac).resolve_left hcoeff
  have hn23 : N 2 3 = 0 := by linear_combination ha012 - hn10
  have hn33 : N 3 3 = 0 := by
    have hfac : (1 + (1 + α) / (1 - α)) * N 3 3 = 0 := by
      linear_combination ha013 + ha103
    exact (mul_eq_zero.mp hfac).resolve_left hcoeff
  have hn00 : N 0 0 = ((1 - α) / (1 + α)) * N 1 1 := by
    have heq : ((1 + α) / (1 - α)) * N 0 0 = N 1 1 := by
      linear_combination ha013 - hn33
    linear_combination -N 0 0 * hinv + ((1 - α) / (1 + α)) * heq
  have hn11 : N 1 1 = M 1 1 := hc112.symm
  have hn00' : N 0 0 = ((1 - α) / (1 + α)) * M 1 1 := by rw [hn00, hn11]
  have hm00 : M 0 0 = ((1 - α) / (1 + α)) * M 1 1 := by rw [hc013, hn00']
  have hn01 : N 0 1 = M 0 1 := hc113.symm
  have hm02 : M 0 2 = 0 := hd110
  have hm03 : M 0 3 = 0 := hd010
  have hm12 : M 1 2 = 0 := hd111
  have hm13 : M 1 3 = 0 := hd011
  have hm22 : M 2 2 = 2 * M 1 1 := by linear_combination hd112
  have hm23 : M 2 3 = 0 := by linear_combination hd012 + hm10
  have hm32 : M 3 2 = (2 / (1 - α)) * M 0 1 := by
    calc M 3 2 = ((1 + α) / (1 - α) + 1) * M 0 1 := by linear_combination hd113
      _ = (2 / (1 - α)) * M 0 1 := by rw [hsum]
  have hm33 : M 3 3 = (2 / (1 + α)) * M 1 1 := by
    calc M 3 3 = M 0 0 + M 1 1 := hd013
      _ = ((1 - α) / (1 + α) + 1) * M 1 1 := by rw [hm00]; ring1
      _ = (2 / (1 + α)) * M 1 1 := by rw [hsum_pos]
  refine Prod.ext ?_ ?_
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfL20NeNegOne, hm00, hm02, hm03, hm10, hm12, hm13, hm22, hm23, hm32, hm33]
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfL20NeNegOne, hn00', hn01, hn03, hn10, hn11, hn13, hn2, hn23, hn33]

/-- Explicit 10-parameter linear equivalence
`(Fin 10 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (L20 α hα1)` for `α ≠ 1` and `α ≠ -1`
with parameters `(d₁₂, d₂₂, d₃₁, d₃₂, d₄₁, d₄₂, D₃₁, D₃₂, D₄₁, D₄₂)` and repaired `(1, 1)` entry
`((1 - α) / (1 + α)) d₂₂`. -/
noncomputable def biderivEquivL20NeNegOne (α : ℂ) (hα1 : α ≠ 1) (hαm1 : α ≠ -1) :
    (Fin 10 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (L20 α hα1) :=
  biderEquiv4 (gamma20 α hα1) (paramL20NeNegOne α) cOfL20NeNegOne
    (hmemDeriv_L20_ne_neg_one α hα1 hαm1)
    (hmemAnti_L20_ne_neg_one α hα1 hαm1)
    (fun _ ↦ compatEq_of_fin4 (gamma20 α hα1) _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma20_apply, paramL20NeNegOne_fst, paramL20NeNegOne_snd, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false, false_and,
          ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp [cOfL20NeNegOne])
    (hright_L20_ne_neg_one α hα1 hαm1)

@[simp] theorem biderivEquivL20NeNegOne_toMatrix_fst (α : ℂ) (hα1 : α ≠ 1) (hαm1 : α ≠ -1)
    (c : Fin 10 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma20 α hα1)) (basis4 (gamma20 α hα1))
      (((biderivEquivL20NeNegOne α hα1 hαm1 c).toDeriv :
        RightLeibnizDerivation ℂ (L20 α hα1)) : L20 α hα1 →ₗ[ℂ] L20 α hα1) =
        mat4 (row4 (((1 - α) / (1 + α)) * c 1) (c 0) 0 0) (row4 0 (c 1) 0 0)
          (row4 (c 2) (c 3) (2 * c 1) 0)
          (row4 (c 4) (c 5) ((2 / (1 - α)) * c 0) ((2 / (1 + α)) * c 1)) := by
  simp [biderivEquivL20NeNegOne]

@[simp] theorem biderivEquivL20NeNegOne_toMatrix_snd (α : ℂ) (hα1 : α ≠ 1) (hαm1 : α ≠ -1)
    (c : Fin 10 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma20 α hα1)) (basis4 (gamma20 α hα1))
      (((biderivEquivL20NeNegOne α hα1 hαm1 c).toAntiDeriv :
        RightLeibnizRightSlotAntiDerivation ℂ (L20 α hα1)) :
        L20 α hα1 →ₗ[ℂ] L20 α hα1) =
        mat4 (row4 (((1 - α) / (1 + α)) * c 1) (c 0) 0 0) (row4 0 (c 1) 0 0)
          (row4 (c 6) (c 7) 0 0) (row4 (c 8) (c 9) 0 0) := by
  simp [biderivEquivL20NeNegOne]

/-- For `α ≠ 1` and `α ≠ -1`, the biderivation algebra of `L₂₀(α)` has complex dimension `10`. -/
theorem finrank_biderivation_L20_ne_neg_one (α : ℂ) (hα1 : α ≠ 1) (hαm1 : α ≠ -1) :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ (L20 α hα1)) = 10 :=
  finrank_biderivation_of_equiv4 (gamma20 α hα1) (biderivEquivL20NeNegOne α hα1 hαm1)

private def paramL20NegOne :
    (Fin 10 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  linMat4Pair
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) 0 0)
        (row4 0 0 0 0)
        (row4 (c 2) (c 3) 0 0)
        (row4 (c 4) (c 5) (c 1) (c 0)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
          ring1)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring1))
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) 0 0)
        (row4 0 0 0 0)
        (row4 (c 6) (c 7) 0 0)
        (row4 (c 8) (c 9) 0 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
          ring1)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring1))

@[simp] private lemma paramL20NegOne_fst (c : Fin 10 → ℂ) :
    (paramL20NegOne c).1 =
      mat4 (row4 (c 0) (c 1) 0 0) (row4 0 0 0 0) (row4 (c 2) (c 3) 0 0)
        (row4 (c 4) (c 5) (c 1) (c 0)) := rfl

@[simp] private lemma paramL20NegOne_snd (c : Fin 10 → ℂ) :
    (paramL20NegOne c).2 =
      mat4 (row4 (c 0) (c 1) 0 0) (row4 0 0 0 0) (row4 (c 6) (c 7) 0 0)
        (row4 (c 8) (c 9) 0 0) := rfl

private def cOfL20NegOne
    (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 10) : ℂ :=
  if k = 0 then p.1 0 0 else if k = 1 then p.1 0 1 else if k = 2 then p.1 2 0
  else if k = 3 then p.1 2 1 else if k = 4 then p.1 3 0 else if k = 5 then p.1 3 1
  else if k = 6 then p.2 2 0 else if k = 7 then p.2 2 1 else if k = 8 then p.2 3 0
  else p.2 3 1

private lemma hright_L20_neg_one (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ)
    (hM : derEq (gamma20 (-1) (by norm_num)) p.1)
    (hN : antiDerEq (gamma20 (-1) (by norm_num)) p.2)
    (hC : compatEq (gamma20 (-1) (by norm_num)) p.1 p.2) :
    paramL20NegOne (cOfL20NegOne p) = p := by
  rcases p with ⟨M, N⟩
  have hn2 : ∀ t : Fin 4, N t 2 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 1 1 t
  have hn03 : N 0 3 = 0 := by simpa using antiDerEq_eval hN 0 1 0
  have hn13 : N 1 3 = 0 := by simpa using antiDerEq_eval hN 0 1 1
  have ha012 := antiDerEq_eval hN 0 1 2; have ha013 := antiDerEq_eval hN 0 1 3
  have ha102 := antiDerEq_eval hN 1 0 2; have ha103 := antiDerEq_eval hN 1 0 3
  have hc013 := compatEq_eval hC 0 1 3; have hc112 := compatEq_eval hC 1 1 2
  have hc113 := compatEq_eval hC 1 1 3
  have hd003 := derEq_eval hM 0 0 3; have hd010 := derEq_eval hM 0 1 0
  have hd011 := derEq_eval hM 0 1 1; have hd012 := derEq_eval hM 0 1 2
  have hd013 := derEq_eval hM 0 1 3; have hd110 := derEq_eval hM 1 1 0
  have hd111 := derEq_eval hM 1 1 1; have hd112 := derEq_eval hM 1 1 2
  have hd113 := derEq_eval hM 1 1 3
  simp only [gamma20_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
    zero_add, and_false, false_and, mul_one, mul_zero, hn2 2, hn2 3, add_neg_cancel, zero_div] at *
  have hn10 : N 1 0 = 0 := by linear_combination -ha102
  have hn23 : N 2 3 = 0 := by linear_combination ha012 - hn10
  have hn11 : N 1 1 = 0 := by linear_combination ha103
  have hn33 : N 3 3 = 0 := by linear_combination ha013 + hn11
  have hm11 : M 1 1 = 0 := by linear_combination hc112 + hn11
  have hm10 : M 1 0 = 0 := hd003.symm
  have hm02 : M 0 2 = 0 := hd110
  have hm03 : M 0 3 = 0 := hd010
  have hm12 : M 1 2 = 0 := hd111
  have hm13 : M 1 3 = 0 := hd011
  have hm22 : M 2 2 = 0 := by linear_combination hd112 + 2 * hm11
  have hm23 : M 2 3 = 0 := by linear_combination hd012 + hm10
  have hm32 : M 3 2 = M 0 1 := hd113
  have hm33 : M 3 3 = M 0 0 := by linear_combination hd013 + hm11
  have hn00 : N 0 0 = M 0 0 := hc013.symm
  have hn01 : N 0 1 = M 0 1 := hc113.symm
  refine Prod.ext ?_ ?_
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfL20NegOne, hm02, hm03, hm10, hm11, hm12, hm13, hm22, hm23, hm32, hm33]
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfL20NegOne, hn00, hn01, hn03, hn10, hn11, hn13, hn2, hn23, hn33]

/-- Explicit 10-parameter linear equivalence
`(Fin 10 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (L20 (-1) (by norm_num))` at `α = -1`
with parameters `(d₁₁, d₁₂, d₃₁, d₃₂, d₄₁, d₄₂, D₃₁, D₃₂, D₄₁, D₄₂)`. -/
noncomputable def biderivEquivL20NegOne :
    (Fin 10 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ (L20 (-1) (by norm_num)) :=
  biderEquiv4 (gamma20 (-1) (by norm_num)) paramL20NegOne cOfL20NegOne
    (fun _ ↦ derEq_of_fin4 (gamma20 (-1) (by norm_num)) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma20_apply, paramL20NegOne_fst, mat4_apply, row4_zero, row4_one, row4_two,
          row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, add_neg_cancel,
          zero_div] <;>
        ring1))
    (fun _ ↦ antiDerEq_of_fin4 (gamma20 (-1) (by norm_num)) _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma20_apply, paramL20NegOne_snd, mat4_apply, row4_zero, row4_one, row4_two,
          row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, add_neg_cancel,
          zero_div] <;>
        ring1))
    (fun _ ↦ compatEq_of_fin4 (gamma20 (-1) (by norm_num)) _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma20_apply, paramL20NegOne_fst, paramL20NegOne_snd, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false, false_and,
          ↓reduceIte, add_neg_cancel, zero_div, mul_zero, zero_mul, add_zero]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp [cOfL20NegOne])
    hright_L20_neg_one

@[simp] theorem biderivEquivL20NegOne_toMatrix_fst (c : Fin 10 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma20 (-1) (by norm_num)))
      (basis4 (gamma20 (-1) (by norm_num)))
      (((biderivEquivL20NegOne c).toDeriv :
        RightLeibnizDerivation ℂ (L20 (-1) (by norm_num))) :
        L20 (-1) (by norm_num) →ₗ[ℂ] L20 (-1) (by norm_num)) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 0 0 0 0) (row4 (c 2) (c 3) 0 0)
          (row4 (c 4) (c 5) (c 1) (c 0)) := by
  simp [biderivEquivL20NegOne]

@[simp] theorem biderivEquivL20NegOne_toMatrix_snd (c : Fin 10 → ℂ) :
    LinearMap.toMatrix (basis4 (gamma20 (-1) (by norm_num)))
      (basis4 (gamma20 (-1) (by norm_num)))
      (((biderivEquivL20NegOne c).toAntiDeriv :
        RightLeibnizRightSlotAntiDerivation ℂ (L20 (-1) (by norm_num))) :
        L20 (-1) (by norm_num) →ₗ[ℂ] L20 (-1) (by norm_num)) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 0 0 0 0) (row4 (c 6) (c 7) 0 0)
          (row4 (c 8) (c 9) 0 0) := by
  simp [biderivEquivL20NegOne]

/-- At `α = -1`, the biderivation algebra of `L₂₀(-1)` has complex dimension `10`. -/
theorem finrank_biderivation_L20_neg_one :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ (L20 (-1) (by norm_num))) = 10 :=
  finrank_biderivation_of_equiv4 (gamma20 (-1) (by norm_num)) biderivEquivL20NegOne

/-! ### Family L₂₁ -/

private def paramL21 :
    (Fin 9 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  linMat4Pair
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) 0 0)
        (row4 (c 2) (-c 0) 0 0)
        (row4 0 0 0 0)
        (row4 (c 3) (c 4) (c 5) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
          ring1)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring1))
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) (c 1) 0 0)
        (row4 (c 2) (-c 0) 0 0)
        (row4 0 0 0 0)
        (row4 (c 6) (c 7) (c 8) 0))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
          ring1)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring1))

@[simp] private lemma paramL21_fst (c : Fin 9 → ℂ) :
    (paramL21 c).1 =
      mat4 (row4 (c 0) (c 1) 0 0) (row4 (c 2) (-c 0) 0 0) (row4 0 0 0 0)
        (row4 (c 3) (c 4) (c 5) 0) := rfl

@[simp] private lemma paramL21_snd (c : Fin 9 → ℂ) :
    (paramL21 c).2 =
      mat4 (row4 (c 0) (c 1) 0 0) (row4 (c 2) (-c 0) 0 0) (row4 0 0 0 0)
        (row4 (c 6) (c 7) (c 8) 0) := rfl

private def cOfL21
    (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 9) : ℂ :=
  if k = 0 then p.1 0 0 else if k = 1 then p.1 0 1 else if k = 2 then p.1 1 0
  else if k = 3 then p.1 3 0 else if k = 4 then p.1 3 1 else if k = 5 then p.1 3 2
  else if k = 6 then p.2 3 0 else if k = 7 then p.2 3 1 else p.2 3 2

private lemma hright_L21 (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ)
    (hM : derEq gamma21 p.1) (hN : antiDerEq gamma21 p.2) (hC : compatEq gamma21 p.1 p.2) :
    paramL21 (cOfL21 p) = p := by
  rcases p with ⟨M, N⟩
  have hn3 : ∀ t : Fin 4, N t 3 = 0 := fun t ↦ by simpa using antiDerEq_eval hN 2 2 t
  have ha013 := antiDerEq_eval hN 0 1 3; have ha023 := antiDerEq_eval hN 0 2 3
  have ha123 := antiDerEq_eval hN 1 2 3
  have hc003 := compatEq_eval hC 0 0 3; have hc013 := compatEq_eval hC 0 1 3
  have hc023 := compatEq_eval hC 0 2 3; have hc103 := compatEq_eval hC 1 0 3
  have hc113 := compatEq_eval hC 1 1 3; have hc123 := compatEq_eval hC 1 2 3
  have hc223 := compatEq_eval hC 2 2 3
  have hd010 := derEq_eval hM 0 1 0; have hd011 := derEq_eval hM 0 1 1
  have hd012 := derEq_eval hM 0 1 2; have hd013 := derEq_eval hM 0 1 3
  have hd023 := derEq_eval hM 0 2 3; have hd123 := derEq_eval hM 1 2 3
  have hd203 := derEq_eval hM 2 0 3; have hd213 := derEq_eval hM 2 1 3
  have hd223 := derEq_eval hM 2 2 3
  simp only [gamma21_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
    zero_add, and_false, false_and, mul_one, mul_zero, hn3 3] at *
  have hm02 : M 0 2 = 0 := by linear_combination (1 / 2 : ℂ) * hd123 - (1 / 2 : ℂ) * hd213
  have hm03 : M 0 3 = 0 := hd010
  have hm12 : M 1 2 = 0 := by linear_combination -(1 / 2 : ℂ) * hd023 + (1 / 2 : ℂ) * hd203
  have hm13 : M 1 3 = 0 := hd011
  have hm20 : M 2 0 = 0 := by linear_combination -(1 / 2 : ℂ) * hd023 - (1 / 2 : ℂ) * hd203
  have hm21 : M 2 1 = 0 := by linear_combination -(1 / 2 : ℂ) * hd123 - (1 / 2 : ℂ) * hd213
  have hm22 : M 2 2 = (1 / 2 : ℂ) * (M 0 0 + M 1 1) := by
    linear_combination (1 / 2 : ℂ) * hd013 - (1 / 2 : ℂ) * hd223
  have hm23 : M 2 3 = 0 := hd012
  have hn00 : N 0 0 = M 0 0 := hc013.symm
  have hn01 : N 0 1 = M 0 1 := hc113.symm
  have hn10 : N 1 0 = M 1 0 := by linear_combination hc003
  have hn11 : N 1 1 = M 1 1 := by linear_combination hc103
  have hm11 : M 1 1 = -M 0 0 := by linear_combination -ha013 - hn00 - hn11
  have hn11' : N 1 1 = -M 0 0 := by linear_combination hn11 + hm11
  have hm22' : M 2 2 = 0 := by linear_combination hm22 + (1 / 2 : ℂ) * hm11
  have hm33 : M 3 3 = 0 := by linear_combination hd013 + hm11
  have hn20 : N 2 0 = 0 := by linear_combination -hc023 + hm20
  have hn21 : N 2 1 = 0 := by linear_combination -hc123 + hm21
  have hn22 : N 2 2 = 0 := by linear_combination -hc223 + hm22'
  have hn02 : N 0 2 = 0 := by linear_combination ha123 - hn21
  have hn12 : N 1 2 = 0 := by linear_combination -ha023 + hn20
  refine Prod.ext ?_ ?_
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfL21, hm02, hm03, hm11, hm12, hm13, hm20, hm21, hm22', hm23, hm33]
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfL21, hn00, hn01, hn02, hn10, hn11', hn12, hn20, hn21, hn22, hn3]

/-- Explicit 9-parameter linear equivalence
`(Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L21`
with parameters `(d₁₁, d₁₂, d₂₁, d₄₁, d₄₂, d₄₃, D₄₁, D₄₂, D₄₃)`. -/
noncomputable def biderivEquivL21 : (Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ L21 :=
  biderEquiv4 gamma21 paramL21 cOfL21
    (fun _ ↦ derEq_of_fin4 gamma21 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma21_apply, paramL21_fst, mat4_apply, row4_zero, row4_one, row4_two,
          row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
        ring1))
    (fun _ ↦ antiDerEq_of_fin4 gamma21 _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma21_apply, paramL21_snd, mat4_apply, row4_zero, row4_one, row4_two,
          row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
        ring1))
    (fun _ ↦ compatEq_of_fin4 gamma21 _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gamma21_apply, paramL21_fst, paramL21_snd, mat4_apply, row4_zero, row4_one,
          row4_two, row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
          mul_zero, zero_mul, add_zero, zero_add]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp [cOfL21])
    hright_L21

@[simp] theorem biderivEquivL21_toMatrix_fst (c : Fin 9 → ℂ) :
    LinearMap.toMatrix (basis4 gamma21) (basis4 gamma21)
      (((biderivEquivL21 c).toDeriv : RightLeibnizDerivation ℂ L21) : L21 →ₗ[ℂ] L21) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 (c 2) (-c 0) 0 0) (row4 0 0 0 0)
          (row4 (c 3) (c 4) (c 5) 0) := by
  simp [biderivEquivL21]

@[simp] theorem biderivEquivL21_toMatrix_snd (c : Fin 9 → ℂ) :
    LinearMap.toMatrix (basis4 gamma21) (basis4 gamma21)
      (((biderivEquivL21 c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ L21) :
        L21 →ₗ[ℂ] L21) =
        mat4 (row4 (c 0) (c 1) 0 0) (row4 (c 2) (-c 0) 0 0) (row4 0 0 0 0)
          (row4 (c 6) (c 7) (c 8) 0) := by
  simp [biderivEquivL21]

/-- The biderivation algebra of `L₂₁` has complex dimension `9`. -/
theorem finrank_biderivation_L21 :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L21) = 9 :=
  finrank_biderivation_of_equiv4 gamma21 biderivEquivL21

end Papers.arxiv_2501_10887
