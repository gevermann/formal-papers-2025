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
# Omitted 4-Dimensional Nilpotent Complex Right Leibniz Algebras

Formalizes the three 4-dimensional nilpotent complex right Leibniz algebras omitted from the
source paper's classification list `L₁`–`L₂₁`: the 4-dimensional abelian Lie/Leibniz algebra
`AbelianFour`, the split non-Lie nilpotent algebra `SplitFour` (`⁅e₁, e₁⁆ = e₂`), and the
indecomposable non-Lie nilpotent algebra `IndecompOmittedFour` (`⁅e₁, e₂⁆ = e₄`, `⁅e₂, e₃⁆ = e₄`),
together with their algebraic properties, two-sided ideal indecomposability, and derivation,
antiderivation, and biderivation spaces and dimensions.

## Main declarations

- `finrank_derivation_abelianFour`, `finrank_antiDerivation_abelianFour`,
  `finrank_biderivation_abelianFour`: dimensions `16`, `16`, `32` for `AbelianFour`.
- `gammaSplit`, `SplitFour`, `exists_lie_self_ne_zero_splitFour`, `not_isAbelian_splitFour`,
  `isNilpotent_splitFour`, `nilpotencyClass_splitFour`: split non-Lie class-`2` algebra.
- `derivEquivSplitFour`, `finrank_derivation_splitFour`, `antiDerivEquivSplitFour`,
  `finrank_antiDerivation_splitFour`, `biderivEquivSplitFour`, `finrank_biderivation_splitFour`:
  parameterizations and dimensions `10`, `10`, `19` for `SplitFour`.
- `gammaIndecompOmitted`, `IndecompOmittedFour`, `exists_lie_self_ne_zero_indecompOmittedFour`,
  `not_isAbelian_indecompOmittedFour`, `isNilpotent_indecompOmittedFour`,
  `nilpotencyClass_indecompOmittedFour`, `lowerCentralSeries_one_indecompOmittedFour`,
  `center_le_lowerCentralSeries_one_indecompOmittedFour`, `indecomposable_indecompOmittedFour`:
  indecomposable non-Lie class-`2` algebra and two-sided ideal indecomposability.
- `derivEquivIndecompOmittedFour`, `finrank_derivation_indecompOmittedFour`,
  `antiDerivEquivIndecompOmittedFour`, `finrank_antiDerivation_indecompOmittedFour`:
  parameterizations and dimensions `6` and `9` for `IndecompOmittedFour`.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 211–325): Section 2
  classification statement listing `L₁`–`L₂₁`.

## Formalization notes

- Statement discrepancy in `main.tex` (arXiv:2501.10887, lines
  211–325): the classification theorem lists only the 21 non-Lie families `L₁`–`L₂₁`, omitting
  4-dimensional nilpotent Lie algebras (such as `AbelianFour`), the split non-Lie algebra
  `SplitFour` (`⁅e₁, e₁⁆ = e₂`), and the indecomposable non-Lie algebra `IndecompOmittedFour`
  (`⁅e₁, e₂⁆ = e₄`, `⁅e₂, e₃⁆ = e₄`, proved indecomposable by
  `indecomposable_indecompOmittedFour`).
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i <;> assumption

/-! ### Dimensions of `AbelianFour` -/

private def singleUnitMat (pq : Fin 4 × Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun a b ↦ if (a, b) = pq then 1 else 0

private lemma singleUnitMat_vec (pq : Fin 4 × Fin 4) :
    (fun p : Fin 4 × Fin 4 ↦ singleUnitMat pq p.1 p.2) = Pi.single pq 1 := by
  ext ⟨a, b⟩
  simp [singleUnitMat, Pi.single_apply, eq_comm]

private lemma derivationSystemMatrix_abelianFour :
    RightLeibnizAlgebra.derivationSystemMatrix (basis4 gammaAbelian) = 0 := by
  ext ⟨i, j, t⟩ pq
  have hv := RightLeibnizAlgebra.derivationSystemMatrix_mulVec (basis4 gammaAbelian)
    (singleUnitMat pq) i j t
  rw [singleUnitMat_vec, Matrix.mulVec_single] at hv
  simpa using hv

private lemma antiDerivationSystemMatrix_abelianFour :
    RightLeibnizAlgebra.rightSlotAntiDerivationSystemMatrix (basis4 gammaAbelian) = 0 := by
  ext ⟨i, j, t⟩ pq
  have hv := RightLeibnizAlgebra.rightSlotAntiDerivationSystemMatrix_mulVec
    (basis4 gammaAbelian) (singleUnitMat pq) i j t
  rw [singleUnitMat_vec, Matrix.mulVec_single] at hv
  simpa using hv

private lemma biderivationSystemMatrix_abelianFour :
    RightLeibnizAlgebra.leftCompatBiderivationSystemMatrix (basis4 gammaAbelian) = 0 := by
  ext row pq
  rcases row with ijt | ijt | ijt <;> rcases pq with pq | pq
  · exact congrFun (congrFun derivationSystemMatrix_abelianFour ijt) pq
  · rfl
  · rfl
  · exact congrFun (congrFun antiDerivationSystemMatrix_abelianFour ijt) pq
  · obtain ⟨i, j, t⟩ := ijt
    have hv := RightLeibnizAlgebra.leftCompatBiderivationCompatMatrix_mulVec
      (basis4 gammaAbelian) (singleUnitMat pq) 0 i j t
    have hvec : Sum.elim (fun p : Fin 4 × Fin 4 ↦ singleUnitMat pq p.1 p.2)
        (fun p : Fin 4 × Fin 4 ↦ (0 : Matrix (Fin 4) (Fin 4) ℂ) p.1 p.2) =
        Pi.single (Sum.inl pq) 1 := by
      ext x
      rcases x with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [singleUnitMat, Pi.single_apply, eq_comm]
    rw [hvec, Matrix.mulVec_single] at hv
    simp only [structureConstant_basis4, gammaAbelian_apply, mul_zero, Finset.sum_const_zero,
      sub_self, MulOpposite.op_one, one_smul, Matrix.col_apply] at hv
    exact hv
  · obtain ⟨i, j, t⟩ := ijt
    have hv := RightLeibnizAlgebra.leftCompatBiderivationCompatMatrix_mulVec
      (basis4 gammaAbelian) 0 (singleUnitMat pq) i j t
    have hvec : Sum.elim (fun p : Fin 4 × Fin 4 ↦ (0 : Matrix (Fin 4) (Fin 4) ℂ) p.1 p.2)
        (fun p : Fin 4 × Fin 4 ↦ singleUnitMat pq p.1 p.2) =
        Pi.single (Sum.inr pq) 1 := by
      ext x
      rcases x with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [singleUnitMat, Pi.single_apply, eq_comm]
    rw [hvec, Matrix.mulVec_single] at hv
    simp only [structureConstant_basis4, gammaAbelian_apply, mul_zero, Finset.sum_const_zero,
      sub_self, MulOpposite.op_one, one_smul, Matrix.col_apply] at hv
    exact hv

/-- The derivation algebra of `AbelianFour` has complex dimension `16`. -/
theorem finrank_derivation_abelianFour :
    Module.finrank ℂ (RightLeibnizDerivation ℂ AbelianFour) = 16 := by
  rw [finrank_derivation_alg4 gammaAbelian, derivationSystemMatrix_abelianFour,
    Matrix.rank_zero, Nat.sub_zero]

/-- The antiderivation space of `AbelianFour` has complex dimension `16`. -/
theorem finrank_antiDerivation_abelianFour :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ AbelianFour) = 16 := by
  rw [finrank_antiDerivation_alg4 gammaAbelian, antiDerivationSystemMatrix_abelianFour,
    Matrix.rank_zero, Nat.sub_zero]

/-- The biderivation algebra of `AbelianFour` has complex dimension `32`. -/
theorem finrank_biderivation_abelianFour :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ AbelianFour) = 32 := by
  rw [finrank_biderivation_alg4 gammaAbelian, biderivationSystemMatrix_abelianFour,
    Matrix.rank_zero, Nat.sub_zero]

/-! ### Split non-Lie 4D nilpotent algebra `SplitFour` (`⁅e₁, e₁⁆ = e₂`) -/

/-- Structure-constant tensor for `SplitFour`: `⁅e₁, e₁⁆ = e₂` (all other basis brackets
vanish). -/
def gammaSplit (i j k : Fin 4) : ℂ := if i = 0 ∧ j = 0 then eVec 1 1 k else 0

@[simp] theorem gammaSplit_apply (i j k : Fin 4) :
    gammaSplit i j k = if i = 0 ∧ j = 0 then (if k = 1 then 1 else 0) else 0 := by
  simp [gammaSplit]

/-- Split 4-dimensional nilpotent non-Lie complex right Leibniz algebra with `⁅e₁, e₁⁆ = e₂`. -/
abbrev SplitFour : Type := Alg4 gammaSplit

/-- Right Leibniz identity for `gammaSplit`. -/
scoped instance instIsRightLeibnizBilinGammaSplit :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gammaSplit) := by
  rw [LinearMap.isRightLeibnizBilin_tableBracket_iff]
  intro i j k s
  have h0 : ∀ a b c d m : Fin 4,
      gammaSplit a b m * gammaSplit c m d = 0 ∧
        gammaSplit a b m * gammaSplit m c d = 0 := fun a b c d m ↦ by
    fin_cases m <;> simp
  simp only [h0, Finset.sum_const_zero, sub_self]

/-- `SplitFour` is non-Lie (`⁅e₁, e₁⁆ = e₂ ≠ 0`). -/
theorem exists_lie_self_ne_zero_splitFour : ∃ x : SplitFour, ⁅x, x⁆ ≠ 0 := by
  refine ⟨basis4 gammaSplit 0, fun hx ↦ ?_⟩
  have h1 := congrArg (fun z : SplitFour ↦ z.val 1) hx
  simp at h1

/-- `SplitFour` is not abelian. -/
theorem not_isAbelian_splitFour : ¬ RightLeibnizAlgebra.IsAbelian ℂ SplitFour := by
  intro hab
  obtain ⟨x, hx⟩ := exists_lie_self_ne_zero_splitFour
  exact hx (RightLeibnizAlgebra.isAbelian_iff.mp hab x x)

private lemma lowerCentralSeries_two_splitFour :
    RightLeibnizAlgebra.lowerCentralSeries ℂ SplitFour 2 = ⊥ := by
  rw [RightLeibnizAlgebra.lowerCentralSeries_succ, eq_bot_iff,
    RightLeibnizAlgebra.bracketSubmodule_le_iff]
  intro u hu v _
  have hu0 : u.val 0 = 0 := by
    change u ∈ Submodule.span ℂ _ at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, _, b, _, rfl⟩ := h
      simp [LinearMap.BilinLie.lie_val, LinearMap.rightLeibnizTableBracket_apply]
    | zero => rfl
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ ha => simp [ha]
  rw [Submodule.mem_bot]
  ext s
  simp [LinearMap.BilinLie.lie_val, LinearMap.rightLeibnizTableBracket_apply,
    Fin.sum_univ_four, hu0]

/-- `SplitFour` is nilpotent. -/
theorem isNilpotent_splitFour : RightLeibnizAlgebra.IsNilpotent ℂ SplitFour :=
  ⟨2, lowerCentralSeries_two_splitFour⟩

/-- `SplitFour` has nilpotency class `2`. -/
theorem nilpotencyClass_splitFour : RightLeibnizAlgebra.nilpotencyClass ℂ SplitFour = 2 :=
  (RightLeibnizAlgebra.nilpotencyClass_eq_succ_iff 1).mpr
    ⟨lowerCentralSeries_two_splitFour, not_isAbelian_splitFour⟩

private def paramDerivSplitFour : (Fin 10 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  linMat4
    (fun c ↦ mat4
      (row4 (c 0) 0 0 0)
      (row4 (c 1) (2 * c 0) (c 2) (c 3))
      (row4 (c 4) 0 (c 5) (c 6))
      (row4 (c 7) 0 (c 8) (c 9)))
    (fun _ _ ↦ by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
        ring1)
    (fun _ _ ↦ by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul] <;> ring1)

@[simp] private lemma paramDerivSplitFour_apply (c : Fin 10 → ℂ) :
    paramDerivSplitFour c =
      mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (2 * c 0) (c 2) (c 3)) (row4 (c 4) 0 (c 5) (c 6))
        (row4 (c 7) 0 (c 8) (c 9)) := rfl

private def cOfDerivSplitFour (M : Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 10) : ℂ :=
  if k = 0 then M 0 0 else if k = 1 then M 1 0 else if k = 2 then M 1 2
  else if k = 3 then M 1 3 else if k = 4 then M 2 0 else if k = 5 then M 2 2
  else if k = 6 then M 2 3 else if k = 7 then M 3 0 else if k = 8 then M 3 2 else M 3 3

private lemma hright_deriv_splitFour (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : derEq gammaSplit M) :
    paramDerivSplitFour (cOfDerivSplitFour M) = M := by
  have h000 := derEq_eval hM 0 0 0; have h001 := derEq_eval hM 0 0 1
  have h002 := derEq_eval hM 0 0 2; have h003 := derEq_eval hM 0 0 3
  have h021 := derEq_eval hM 0 2 1; have h031 := derEq_eval hM 0 3 1
  simp only [gammaSplit_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
    zero_add, and_false, false_and, mul_one, mul_zero] at *
  have hm11 : M 1 1 = 2 * M 0 0 := by linear_combination h001
  refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [cOfDerivSplitFour, h000, h021.symm, h031.symm, hm11, h002, h003]

/-- Explicit 10-parameter linear equivalence
`(Fin 10 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ SplitFour`. -/
noncomputable def derivEquivSplitFour :
    (Fin 10 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ SplitFour :=
  derEquiv4 gammaSplit paramDerivSplitFour cOfDerivSplitFour
    (fun _ ↦ derEq_of_fin4 gammaSplit _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gammaSplit_apply, paramDerivSplitFour_apply, mat4_apply, row4_zero, row4_one,
          row4_two, row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
        ring1))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp [cOfDerivSplitFour])
    hright_deriv_splitFour

@[simp] theorem derivEquivSplitFour_toMatrix (c : Fin 10 → ℂ) :
    LinearMap.toMatrix (basis4 gammaSplit) (basis4 gammaSplit)
      ((derivEquivSplitFour c : RightLeibnizDerivation ℂ SplitFour) :
        SplitFour →ₗ[ℂ] SplitFour) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (2 * c 0) (c 2) (c 3))
          (row4 (c 4) 0 (c 5) (c 6)) (row4 (c 7) 0 (c 8) (c 9)) := by
  simp [derivEquivSplitFour]

/-- The derivation algebra of `SplitFour` has complex dimension `10`. -/
theorem finrank_derivation_splitFour :
    Module.finrank ℂ (RightLeibnizDerivation ℂ SplitFour) = 10 :=
  finrank_derivation_of_equiv4 gammaSplit derivEquivSplitFour

private def paramAntiDerivSplitFour : (Fin 10 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  linMat4
    (fun c ↦ mat4
      (row4 (c 0) 0 0 0)
      (row4 (c 1) 0 (c 2) (c 3))
      (row4 (c 4) 0 (c 5) (c 6))
      (row4 (c 7) 0 (c 8) (c 9)))
    (fun _ _ ↦ by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
        ring1)
    (fun _ _ ↦ by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul] <;> ring1)

@[simp] private lemma paramAntiDerivSplitFour_apply (c : Fin 10 → ℂ) :
    paramAntiDerivSplitFour c =
      mat4 (row4 (c 0) 0 0 0) (row4 (c 1) 0 (c 2) (c 3)) (row4 (c 4) 0 (c 5) (c 6))
        (row4 (c 7) 0 (c 8) (c 9)) := rfl

private def cOfAntiDerivSplitFour (N : Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 10) : ℂ :=
  if k = 0 then N 0 0 else if k = 1 then N 1 0 else if k = 2 then N 1 2
  else if k = 3 then N 1 3 else if k = 4 then N 2 0 else if k = 5 then N 2 2
  else if k = 6 then N 2 3 else if k = 7 then N 3 0 else if k = 8 then N 3 2 else N 3 3

private lemma hright_antiDeriv_splitFour (N : Matrix (Fin 4) (Fin 4) ℂ)
    (hN : antiDerEq gammaSplit N) :
    paramAntiDerivSplitFour (cOfAntiDerivSplitFour N) = N := by
  have h000 := antiDerEq_eval hN 0 0 0; have h001 := antiDerEq_eval hN 0 0 1
  have h002 := antiDerEq_eval hN 0 0 2; have h003 := antiDerEq_eval hN 0 0 3
  have h021 := antiDerEq_eval hN 0 2 1; have h031 := antiDerEq_eval hN 0 3 1
  simp only [gammaSplit_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
    zero_add, and_false, false_and, mul_one, mul_zero, sub_self, sub_zero] at *
  refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [cOfAntiDerivSplitFour, h000, h021.symm, h031.symm, h001, h002, h003]

/-- Explicit 10-parameter linear equivalence
`(Fin 10 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ SplitFour`. -/
noncomputable def antiDerivEquivSplitFour :
    (Fin 10 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ SplitFour :=
  antiDerEquiv4 gammaSplit paramAntiDerivSplitFour cOfAntiDerivSplitFour
    (fun _ ↦ antiDerEq_of_fin4 gammaSplit _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gammaSplit_apply, paramAntiDerivSplitFour_apply, mat4_apply, row4_zero,
          row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false, false_and,
          ↓reduceIte] <;>
        ring1))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp [cOfAntiDerivSplitFour])
    hright_antiDeriv_splitFour

@[simp] theorem antiDerivEquivSplitFour_toMatrix (c : Fin 10 → ℂ) :
    LinearMap.toMatrix (basis4 gammaSplit) (basis4 gammaSplit)
      ((antiDerivEquivSplitFour c : RightLeibnizRightSlotAntiDerivation ℂ SplitFour) :
        SplitFour →ₗ[ℂ] SplitFour) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) 0 (c 2) (c 3)) (row4 (c 4) 0 (c 5) (c 6))
          (row4 (c 7) 0 (c 8) (c 9)) := by
  simp [antiDerivEquivSplitFour]

/-- The antiderivation space of `SplitFour` has complex dimension `10`. -/
theorem finrank_antiDerivation_splitFour :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ SplitFour) = 10 :=
  finrank_antiDerivation_of_equiv4 gammaSplit antiDerivEquivSplitFour

private def paramBiderivSplitFour :
    (Fin 19 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  linMat4Pair
    (linMat4
      (fun c ↦ mat4
        (row4 (c 0) 0 0 0)
        (row4 (c 1) (2 * c 0) (c 2) (c 3))
        (row4 (c 4) 0 (c 5) (c 6))
        (row4 (c 7) 0 (c 8) (c 9)))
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
        (row4 (c 0) 0 0 0)
        (row4 (c 10) 0 (c 11) (c 12))
        (row4 (c 13) 0 (c 14) (c 15))
        (row4 (c 16) 0 (c 17) (c 18)))
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
          ring1)
      (fun _ _ ↦ by
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
          simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
            smul_eq_mul] <;> ring1))

@[simp] private lemma paramBiderivSplitFour_fst (c : Fin 19 → ℂ) :
    (paramBiderivSplitFour c).1 =
      mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (2 * c 0) (c 2) (c 3)) (row4 (c 4) 0 (c 5) (c 6))
        (row4 (c 7) 0 (c 8) (c 9)) := rfl

@[simp] private lemma paramBiderivSplitFour_snd (c : Fin 19 → ℂ) :
    (paramBiderivSplitFour c).2 =
      mat4 (row4 (c 0) 0 0 0) (row4 (c 10) 0 (c 11) (c 12)) (row4 (c 13) 0 (c 14) (c 15))
        (row4 (c 16) 0 (c 17) (c 18)) := rfl

private def cOfBiderivSplitFour
    (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 19) : ℂ :=
  if k = 0 then p.1 0 0 else if k = 1 then p.1 1 0 else if k = 2 then p.1 1 2
  else if k = 3 then p.1 1 3 else if k = 4 then p.1 2 0 else if k = 5 then p.1 2 2
  else if k = 6 then p.1 2 3 else if k = 7 then p.1 3 0 else if k = 8 then p.1 3 2
  else if k = 9 then p.1 3 3 else if k = 10 then p.2 1 0 else if k = 11 then p.2 1 2
  else if k = 12 then p.2 1 3 else if k = 13 then p.2 2 0 else if k = 14 then p.2 2 2
  else if k = 15 then p.2 2 3 else if k = 16 then p.2 3 0 else if k = 17 then p.2 3 2
  else p.2 3 3

private lemma hright_bideriv_splitFour
    (p : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ)
    (hM : derEq gammaSplit p.1) (hN : antiDerEq gammaSplit p.2)
    (hC : compatEq gammaSplit p.1 p.2) :
    paramBiderivSplitFour (cOfBiderivSplitFour p) = p := by
  rcases p with ⟨M, N⟩
  have hd000 := derEq_eval hM 0 0 0; have hd001 := derEq_eval hM 0 0 1
  have hd002 := derEq_eval hM 0 0 2; have hd003 := derEq_eval hM 0 0 3
  have hd021 := derEq_eval hM 0 2 1; have hd031 := derEq_eval hM 0 3 1
  have ha000 := antiDerEq_eval hN 0 0 0; have ha001 := antiDerEq_eval hN 0 0 1
  have ha002 := antiDerEq_eval hN 0 0 2; have ha003 := antiDerEq_eval hN 0 0 3
  have ha021 := antiDerEq_eval hN 0 2 1; have ha031 := antiDerEq_eval hN 0 3 1
  have hc001 := compatEq_eval hC 0 0 1
  simp only [gammaSplit_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul, add_zero,
    zero_add, and_false, false_and, mul_one, mul_zero, sub_self, sub_zero] at *
  have hm11 : M 1 1 = 2 * M 0 0 := by linear_combination hd001
  refine Prod.ext ?_ ?_
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfBiderivSplitFour, hd000, hd021.symm, hd031.symm, hm11, hd002, hd003]
  · refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [cOfBiderivSplitFour, hc001.symm, ha000, ha021.symm, ha031.symm, ha001, ha002, ha003]

/-- Explicit 19-parameter linear equivalence
`(Fin 19 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ SplitFour`. -/
noncomputable def biderivEquivSplitFour :
    (Fin 19 → ℂ) ≃ₗ[ℂ] RightLeibnizLeftCompatBiderivation ℂ SplitFour :=
  biderEquiv4 gammaSplit paramBiderivSplitFour cOfBiderivSplitFour
    (fun _ ↦ derEq_of_fin4 gammaSplit _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gammaSplit_apply, paramBiderivSplitFour_fst, mat4_apply, row4_zero, row4_one,
          row4_two, row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
        ring1))
    (fun _ ↦ antiDerEq_of_fin4 gammaSplit _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gammaSplit_apply, paramBiderivSplitFour_snd, mat4_apply, row4_zero, row4_one,
          row4_two, row4_three, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
        ring1))
    (fun _ ↦ compatEq_of_fin4 gammaSplit _ _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gammaSplit_apply, paramBiderivSplitFour_fst, paramBiderivSplitFour_snd,
          mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self,
          and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero]))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp [cOfBiderivSplitFour])
    hright_bideriv_splitFour

@[simp] theorem biderivEquivSplitFour_toMatrix_fst (c : Fin 19 → ℂ) :
    LinearMap.toMatrix (basis4 gammaSplit) (basis4 gammaSplit)
      (((biderivEquivSplitFour c).toDeriv : RightLeibnizDerivation ℂ SplitFour) :
        SplitFour →ₗ[ℂ] SplitFour) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 1) (2 * c 0) (c 2) (c 3))
          (row4 (c 4) 0 (c 5) (c 6)) (row4 (c 7) 0 (c 8) (c 9)) := by
  simp [biderivEquivSplitFour]

@[simp] theorem biderivEquivSplitFour_toMatrix_snd (c : Fin 19 → ℂ) :
    LinearMap.toMatrix (basis4 gammaSplit) (basis4 gammaSplit)
      (((biderivEquivSplitFour c).toAntiDeriv : RightLeibnizRightSlotAntiDerivation ℂ SplitFour) :
        SplitFour →ₗ[ℂ] SplitFour) =
        mat4 (row4 (c 0) 0 0 0) (row4 (c 10) 0 (c 11) (c 12))
          (row4 (c 13) 0 (c 14) (c 15)) (row4 (c 16) 0 (c 17) (c 18)) := by
  simp [biderivEquivSplitFour]

/-- The biderivation algebra of `SplitFour` has complex dimension `19`. -/
theorem finrank_biderivation_splitFour :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ SplitFour) = 19 :=
  finrank_biderivation_of_equiv4 gammaSplit biderivEquivSplitFour

/-! ### Indecomposable non-Lie 4D nilpotent algebra `IndecompOmittedFour` -/

/-- Structure-constant tensor for `IndecompOmittedFour`: `⁅e₁, e₂⁆ = e₄`, `⁅e₂, e₃⁆ = e₄`. -/
def gammaIndecompOmitted (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 1 then eVec 3 1 k
  else if i = 1 ∧ j = 2 then eVec 3 1 k
  else 0

@[simp] theorem gammaIndecompOmitted_apply (i j k : Fin 4) :
    gammaIndecompOmitted i j k =
      if i = 0 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 1 ∧ j = 2 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gammaIndecompOmitted]

/-- Indecomposable 4-dimensional nilpotent non-Lie complex right Leibniz algebra with
`⁅e₁, e₂⁆ = e₄` and `⁅e₂, e₃⁆ = e₄`. -/
abbrev IndecompOmittedFour : Type := Alg4 gammaIndecompOmitted

/-- Right Leibniz identity for `gammaIndecompOmitted`. -/
scoped instance instIsRightLeibnizBilinGammaIndecompOmitted :
    LinearMap.IsRightLeibnizBilin
      (LinearMap.rightLeibnizTableBracket gammaIndecompOmitted) := by
  rw [LinearMap.isRightLeibnizBilin_tableBracket_iff]
  intro i j k s
  have h0 : ∀ a b c d m : Fin 4,
      gammaIndecompOmitted a b m * gammaIndecompOmitted c m d = 0 ∧
        gammaIndecompOmitted a b m * gammaIndecompOmitted m c d = 0 := fun a b c d m ↦ by
    fin_cases m <;> simp
  simp only [h0, Finset.sum_const_zero, sub_self]

/-- `IndecompOmittedFour` is non-Lie (`⁅e₁ + e₂, e₁ + e₂⁆ = e₄ ≠ 0`). -/
theorem exists_lie_self_ne_zero_indecompOmittedFour :
    ∃ x : IndecompOmittedFour, ⁅x, x⁆ ≠ 0 := by
  refine ⟨basis4 gammaIndecompOmitted 0 + basis4 gammaIndecompOmitted 1, fun hx ↦ ?_⟩
  have h3 := congrArg (fun z : IndecompOmittedFour ↦ z.val 3) hx
  simp [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, LinearMap.BilinLie.lie_val,
    LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply] at h3

/-- `IndecompOmittedFour` is not abelian. -/
theorem not_isAbelian_indecompOmittedFour :
    ¬ RightLeibnizAlgebra.IsAbelian ℂ IndecompOmittedFour := by
  intro hab
  obtain ⟨x, hx⟩ := exists_lie_self_ne_zero_indecompOmittedFour
  exact hx (RightLeibnizAlgebra.isAbelian_iff.mp hab x x)

/-- The derived algebra `lowerCentralSeries ℂ IndecompOmittedFour 1` is spanned by `e₄`. -/
theorem lowerCentralSeries_one_indecompOmittedFour :
    RightLeibnizAlgebra.lowerCentralSeries ℂ IndecompOmittedFour 1 =
      Submodule.span ℂ {basis4 gammaIndecompOmitted 3} := by
  refine le_antisymm ?_ ?_
  · rw [RightLeibnizAlgebra.lowerCentralSeries_succ,
      RightLeibnizAlgebra.lowerCentralSeries_zero,
      RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x _ y _
    have hxy : ⁅x, y⁆ =
        (x.val 0 * y.val 1 + x.val 1 * y.val 2) • basis4 gammaIndecompOmitted 3 := by
      ext s
      fin_cases s <;>
        simp [LinearMap.BilinLie.lie_val, LinearMap.rightLeibnizTableBracket_apply,
          Fin.sum_univ_four]
    rw [hxy]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have he3 : basis4 gammaIndecompOmitted 3 =
        ⁅basis4 gammaIndecompOmitted 0, basis4 gammaIndecompOmitted 1⁆ := by
      ext s
      fin_cases s <;>
        simp [LinearMap.BilinLie.lie_val, LinearMap.rightLeibnizTableBracket_apply,
          Fin.sum_univ_four, Pi.single_apply]
    rw [he3, RightLeibnizAlgebra.lowerCentralSeries_succ,
      RightLeibnizAlgebra.lowerCentralSeries_zero]
    exact RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top

private lemma lowerCentralSeries_two_indecompOmittedFour :
    RightLeibnizAlgebra.lowerCentralSeries ℂ IndecompOmittedFour 2 = ⊥ := by
  rw [RightLeibnizAlgebra.lowerCentralSeries_succ, lowerCentralSeries_one_indecompOmittedFour,
    eq_bot_iff, RightLeibnizAlgebra.bracketSubmodule_le_iff]
  intro u hu v _
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [Submodule.mem_bot]
  ext s
  simp [LinearMap.BilinLie.lie_val, LinearMap.rightLeibnizTableBracket_apply,
    Fin.sum_univ_four, Pi.single_apply]

/-- `IndecompOmittedFour` is nilpotent. -/
theorem isNilpotent_indecompOmittedFour :
    RightLeibnizAlgebra.IsNilpotent ℂ IndecompOmittedFour :=
  ⟨2, lowerCentralSeries_two_indecompOmittedFour⟩

/-- `IndecompOmittedFour` has nilpotency class `2`. -/
theorem nilpotencyClass_indecompOmittedFour :
    RightLeibnizAlgebra.nilpotencyClass ℂ IndecompOmittedFour = 2 :=
  (RightLeibnizAlgebra.nilpotencyClass_eq_succ_iff 1).mpr
    ⟨lowerCentralSeries_two_indecompOmittedFour, not_isAbelian_indecompOmittedFour⟩

/-- The two-sided center of `IndecompOmittedFour` is contained in its derived algebra. -/
theorem center_le_lowerCentralSeries_one_indecompOmittedFour :
    RightLeibnizAlgebra.center ℂ IndecompOmittedFour ≤
      RightLeibnizAlgebra.lowerCentralSeries ℂ IndecompOmittedFour 1 := by
  rw [lowerCentralSeries_one_indecompOmittedFour]
  intro x hx
  rw [RightLeibnizAlgebra.mem_center_iff] at hx
  have hx0 : x.val 0 = 0 := by
    have h := congrArg (fun z : IndecompOmittedFour ↦ z.val 3)
      (hx.1 (basis4 gammaIndecompOmitted 1))
    simpa [LinearMap.BilinLie.lie_val, LinearMap.rightLeibnizTableBracket_apply,
      Fin.sum_univ_four, Pi.single_apply] using h
  have hx1 : x.val 1 = 0 := by
    have h := congrArg (fun z : IndecompOmittedFour ↦ z.val 3)
      (hx.1 (basis4 gammaIndecompOmitted 2))
    simpa [LinearMap.BilinLie.lie_val, LinearMap.rightLeibnizTableBracket_apply,
      Fin.sum_univ_four, Pi.single_apply] using h
  have hx2 : x.val 2 = 0 := by
    have h := congrArg (fun z : IndecompOmittedFour ↦ z.val 3)
      (hx.2 (basis4 gammaIndecompOmitted 1))
    simpa [LinearMap.BilinLie.lie_val, LinearMap.rightLeibnizTableBracket_apply,
      Fin.sum_univ_four, Pi.single_apply] using h
  have hxeq : x = x.val 3 • basis4 gammaIndecompOmitted 3 := by
    ext s
    fin_cases s <;> simp [hx0, hx1, hx2]
  rw [hxeq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- `IndecompOmittedFour` admits no nontrivial direct-sum decomposition into two-sided ideals. -/
theorem indecomposable_indecompOmittedFour :
    ∀ {I J : Submodule ℂ IndecompOmittedFour},
      RightLeibnizAlgebra.IsTwoSidedIdeal ℂ IndecompOmittedFour I →
      RightLeibnizAlgebra.IsTwoSidedIdeal ℂ IndecompOmittedFour J →
      I ⊔ J = ⊤ → I ⊓ J = ⊥ → I = ⊥ ∨ I = ⊤ := by
  intro I J hI hJ hsup hinf
  have hne : basis4 gammaIndecompOmitted 3 ≠ 0 := fun h ↦ by
    have h3 := congrArg (fun z : IndecompOmittedFour ↦ z.val 3) h
    simp at h3
  have hdim :
      Module.finrank ℂ
        (RightLeibnizAlgebra.lowerCentralSeries ℂ IndecompOmittedFour 1) = 1 := by
    rw [lowerCentralSeries_one_indecompOmittedFour]
    exact finrank_span_singleton hne
  exact RightLeibnizAlgebra.eq_bot_or_eq_top_of_ideal_decomp_of_finrank_center
    hI hJ hsup hinf hdim center_le_lowerCentralSeries_one_indecompOmittedFour

private def paramDerivIndecompOmittedFour :
    (Fin 6 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  linMat4
    (fun c ↦ mat4
      (row4 (c 1) (-c 0) 0 0)
      (row4 0 (c 5 - c 1) 0 0)
      (row4 0 (c 0) (c 1) 0)
      (row4 (c 2) (c 3) (c 4) (c 5)))
    (fun _ _ ↦ by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
        ring1)
    (fun _ _ ↦ by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul] <;> ring1)

@[simp] private lemma paramDerivIndecompOmittedFour_apply (c : Fin 6 → ℂ) :
    paramDerivIndecompOmittedFour c =
      mat4 (row4 (c 1) (-c 0) 0 0) (row4 0 (c 5 - c 1) 0 0) (row4 0 (c 0) (c 1) 0)
        (row4 (c 2) (c 3) (c 4) (c 5)) := rfl

private def cOfDerivIndecompOmittedFour (M : Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 6) : ℂ :=
  if k = 0 then M 2 1 else if k = 1 then M 2 2 else if k = 2 then M 3 0
  else if k = 3 then M 3 1 else if k = 4 then M 3 2 else M 3 3

private lemma hright_deriv_indecompOmittedFour (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : derEq gammaIndecompOmitted M) :
    paramDerivIndecompOmittedFour (cOfDerivIndecompOmittedFour M) = M := by
  have h010 := derEq_eval hM 0 1 0; have h011 := derEq_eval hM 0 1 1
  have h012 := derEq_eval hM 0 1 2; have h003 := derEq_eval hM 0 0 3
  have h103 := derEq_eval hM 1 0 3; have h113 := derEq_eval hM 1 1 3
  have h213 := derEq_eval hM 2 1 3; have h023 := derEq_eval hM 0 2 3
  have h013 := derEq_eval hM 0 1 3; have h123 := derEq_eval hM 1 2 3
  simp only [gammaIndecompOmitted_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
    add_zero, zero_add, and_false, false_and, mul_one, mul_zero] at *
  have hm00 : M 0 0 = M 2 2 := by linear_combination h123 - h013
  have hm01 : M 0 1 = -M 2 1 := by linear_combination -h113
  have hm11 : M 1 1 = M 3 3 - M 2 2 := by linear_combination -h123
  have hm12 : M 1 2 = 0 := by linear_combination -h023 + h003
  refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [cOfDerivIndecompOmittedFour, hm00, hm01, h213.symm, h010, h003.symm, hm11, hm12,
      h011, h103.symm, h012]

/-- Explicit 6-parameter linear equivalence
`(Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ IndecompOmittedFour`. -/
noncomputable def derivEquivIndecompOmittedFour :
    (Fin 6 → ℂ) ≃ₗ[ℂ] RightLeibnizDerivation ℂ IndecompOmittedFour :=
  derEquiv4 gammaIndecompOmitted paramDerivIndecompOmittedFour cOfDerivIndecompOmittedFour
    (fun _ ↦ derEq_of_fin4 gammaIndecompOmitted _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gammaIndecompOmitted_apply, paramDerivIndecompOmittedFour_apply, mat4_apply,
          row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte] <;>
        ring1))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp [cOfDerivIndecompOmittedFour])
    hright_deriv_indecompOmittedFour

@[simp] theorem derivEquivIndecompOmittedFour_toMatrix (c : Fin 6 → ℂ) :
    LinearMap.toMatrix (basis4 gammaIndecompOmitted) (basis4 gammaIndecompOmitted)
      ((derivEquivIndecompOmittedFour c : RightLeibnizDerivation ℂ IndecompOmittedFour) :
        IndecompOmittedFour →ₗ[ℂ] IndecompOmittedFour) =
        mat4 (row4 (c 1) (-c 0) 0 0) (row4 0 (c 5 - c 1) 0 0) (row4 0 (c 0) (c 1) 0)
          (row4 (c 2) (c 3) (c 4) (c 5)) := by
  simp [derivEquivIndecompOmittedFour]

/-- The derivation algebra of `IndecompOmittedFour` has complex dimension `6`. -/
theorem finrank_derivation_indecompOmittedFour :
    Module.finrank ℂ (RightLeibnizDerivation ℂ IndecompOmittedFour) = 6 :=
  finrank_derivation_of_equiv4 gammaIndecompOmitted derivEquivIndecompOmittedFour

private def paramAntiDerivIndecompOmittedFour :
    (Fin 9 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  linMat4
    (fun c ↦ mat4
      (row4 (c 0) (c 1) (c 2) 0)
      (row4 (c 3) (c 4) 0 0)
      (row4 (c 4) (c 5) 0 0)
      (row4 (c 6) (c 7) (c 8) 0))
    (fun _ _ ↦ by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.add_apply] <;>
        ring1)
    (fun _ _ ↦ by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [mat4_apply, row4_zero, row4_one, row4_two, row4_three, Pi.smul_apply,
          smul_eq_mul] <;> ring1)

@[simp] private lemma paramAntiDerivIndecompOmittedFour_apply (c : Fin 9 → ℂ) :
    paramAntiDerivIndecompOmittedFour c =
      mat4 (row4 (c 0) (c 1) (c 2) 0) (row4 (c 3) (c 4) 0 0) (row4 (c 4) (c 5) 0 0)
        (row4 (c 6) (c 7) (c 8) 0) := rfl

private def cOfAntiDerivIndecompOmittedFour (N : Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 9) : ℂ :=
  if k = 0 then N 0 0 else if k = 1 then N 0 1 else if k = 2 then N 0 2
  else if k = 3 then N 1 0 else if k = 4 then N 2 0 else if k = 5 then N 2 1
  else if k = 6 then N 3 0 else if k = 7 then N 3 1 else N 3 2

private lemma hright_antiDeriv_indecompOmittedFour (N : Matrix (Fin 4) (Fin 4) ℂ)
    (hN : antiDerEq gammaIndecompOmitted N) :
    paramAntiDerivIndecompOmittedFour (cOfAntiDerivIndecompOmittedFour N) = N := by
  have h010 := antiDerEq_eval hN 0 1 0; have h011 := antiDerEq_eval hN 0 1 1
  have h012 := antiDerEq_eval hN 0 1 2; have h023 := antiDerEq_eval hN 0 2 3
  have h103 := antiDerEq_eval hN 1 0 3; have h013 := antiDerEq_eval hN 0 1 3
  have h123 := antiDerEq_eval hN 1 2 3
  simp only [gammaIndecompOmitted_apply, Fin.reduceEq, and_self, ↓reduceIte, one_mul, zero_mul,
    add_zero, zero_add, and_false, false_and, mul_one, mul_zero, sub_zero, zero_sub] at *
  have hn11 : N 1 1 = N 2 0 := by linear_combination h103
  have hn33 : N 3 3 = 0 := by linear_combination h013 + hn11
  have hn22 : N 2 2 = 0 := by linear_combination -h123 + hn33
  refine matrix4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [cOfAntiDerivIndecompOmittedFour, h010, hn11, h023.symm, h011, hn22, h012, hn33]

/-- Explicit 9-parameter linear equivalence
`(Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ IndecompOmittedFour`. -/
noncomputable def antiDerivEquivIndecompOmittedFour :
    (Fin 9 → ℂ) ≃ₗ[ℂ] RightLeibnizRightSlotAntiDerivation ℂ IndecompOmittedFour :=
  antiDerEquiv4 gammaIndecompOmitted paramAntiDerivIndecompOmittedFour
    cOfAntiDerivIndecompOmittedFour
    (fun _ ↦ antiDerEq_of_fin4 gammaIndecompOmitted _ (by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [gammaIndecompOmitted_apply, paramAntiDerivIndecompOmittedFour_apply,
          mat4_apply, row4_zero, row4_one, row4_two, row4_three, Fin.reduceEq, and_self,
          and_false, false_and, ↓reduceIte] <;>
        ring1))
    (fun _ ↦ funext fun k ↦ by fin_cases k <;> simp [cOfAntiDerivIndecompOmittedFour])
    hright_antiDeriv_indecompOmittedFour

@[simp] theorem antiDerivEquivIndecompOmittedFour_toMatrix (c : Fin 9 → ℂ) :
    LinearMap.toMatrix (basis4 gammaIndecompOmitted) (basis4 gammaIndecompOmitted)
      ((antiDerivEquivIndecompOmittedFour c :
        RightLeibnizRightSlotAntiDerivation ℂ IndecompOmittedFour) :
          IndecompOmittedFour →ₗ[ℂ] IndecompOmittedFour) =
        mat4 (row4 (c 0) (c 1) (c 2) 0) (row4 (c 3) (c 4) 0 0) (row4 (c 4) (c 5) 0 0)
          (row4 (c 6) (c 7) (c 8) 0) := by
  simp [antiDerivEquivIndecompOmittedFour]

/-- The antiderivation space of `IndecompOmittedFour` has complex dimension `9`. -/
theorem finrank_antiDerivation_indecompOmittedFour :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ IndecompOmittedFour) = 9 :=
  finrank_antiDerivation_of_equiv4 gammaIndecompOmitted antiDerivEquivIndecompOmittedFour

end Papers.arxiv_2501_10887
