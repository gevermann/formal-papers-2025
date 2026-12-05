module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez,
   "Regular evolution algebras are closed under subalgebras", arXiv:2503.07187v1,
   https://arxiv.org/abs/2503.07187v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Support
public import Papers.arxiv_2503_07187.Basic

import PaperLib.Algebra.EvolutionAlgebra.Idempotent
import PaperLib.Algebra.EvolutionAlgebra.Structure

/-!
# Converse Counterexample and Dimension-Two Subalgebra Classification

Low-dimensional subalgebra classifications, maximal-nilpotency-index basic-ideal theorems, and
converse counterexamples for M. Ladra and A. Pérez-Rodríguez,
*Regular evolution algebras are closed under subalgebras*
(`arXiv:2503.07187v1`, `main.tex`).

## Main declarations

- **Three-dimensional nilpotent path converse counterexample** (`Papers.arxiv_2503_07187`):
  `not_isPerfect_nilpotentPath3`, `nilpotentPath3Subalg1`, `nilpotentPath3Subalg2`,
  `isTwoSidedIdealSubmodule_nilpotentPath3Subalg1`,
  `isTwoSidedIdealSubmodule_nilpotentPath3Subalg2`,
  `nilpotentPath3Subalg1_ne_nilpotentPath3Subalg2`,
  `mem_nontrivialSubalgebras_nilpotentPath3_iff`,
  `isEvolutionAlgebra_subalgebra_nilpotentPath3`.
- **Subalgebras of maximal-index nilpotent evolution algebras** (`Papers.arxiv_2503_07187`):
  `eq_span_submoduleSupport_of_isNilpotentOfIndex_max`,
  `existsUnique_finset_eq_span_of_isNilpotentOfIndex_max`,
  `isTwoSidedIdealSubmodule_of_isNilpotentOfIndex_max`,
  `isEvolutionAlgebra_subalgebra_of_isNilpotentOfIndex_max`.
- **Complete classification of subalgebras in dimension two** (`Papers.arxiv_2503_07187`):
  `fin2SlopedSubalgebra`, `fin2FirstSubalgebra`, `fin2SecondSubalgebra`,
  `mem_nontrivialSubalgebras_fin2_iff`, `subalgebra_fin2_iff`,
  `isEvolutionAlgebra_subalgebra_fin2`, `isPerfect_subalgebra_fin2_of_isPerfect`,
  `mem_nontrivialSubalgebras_and_isPerfect_fin2_iff`,
  `finite_nontrivialSubalgebras_fin2_of_isPerfect`,
  `ncard_nontrivialSubalgebras_fin2_le_three_of_isPerfect`.

## Source correspondence

- `main.tex`:
  - Remark 3 (lines 187–189): `not_isPerfect_nilpotentPath3`, `nilpotentPath3Subalg1`,
    `nilpotentPath3Subalg2`, `isTwoSidedIdealSubmodule_nilpotentPath3Subalg1`,
    `isTwoSidedIdealSubmodule_nilpotentPath3Subalg2`,
    `mem_nontrivialSubalgebras_nilpotentPath3_iff`, `isEvolutionAlgebra_subalgebra_nilpotentPath3`,
    `eq_span_submoduleSupport_of_isNilpotentOfIndex_max`,
    `existsUnique_finset_eq_span_of_isNilpotentOfIndex_max`,
    `isTwoSidedIdealSubmodule_of_isNilpotentOfIndex_max`,
    `isEvolutionAlgebra_subalgebra_of_isNilpotentOfIndex_max`.
  - Remark 6 (lines 248–254): `fin2SlopedSubalgebra`, `fin2FirstSubalgebra`,
    `fin2SecondSubalgebra`, `mem_nontrivialSubalgebras_fin2_iff`, `subalgebra_fin2_iff`,
    `isEvolutionAlgebra_subalgebra_fin2`, `isPerfect_subalgebra_fin2_of_isPerfect`,
    `mem_nontrivialSubalgebras_and_isPerfect_fin2_iff`,
    `finite_nontrivialSubalgebras_fin2_of_isPerfect`,
    `ncard_nontrivialSubalgebras_fin2_le_three_of_isPerfect`.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2503_07187

open EvolutionAlgebra

section TopSubalgebraHelpers
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma top_subalgebra_isEvolutionAlgebra_iff :
    IsEvolutionAlgebra K (⊤ : NonUnitalSubalgebra K A) ↔ IsEvolutionAlgebra K A := by
  let eTop : (⊤ : NonUnitalSubalgebra K A) ≃ₙₐ[K] A :=
    { toFun := fun x ↦ x.1
      invFun := fun a ↦ ⟨a, NonUnitalAlgebra.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact isEvolutionAlgebra_congr eTop

private lemma top_subalgebra_isPerfect_iff :
    NonAssocAlgebra.IsPerfect K (⊤ : NonUnitalSubalgebra K A) ↔ NonAssocAlgebra.IsPerfect K A := by
  let eTop : (⊤ : NonUnitalSubalgebra K A) ≃ₙₐ[K] A :=
    { toFun := fun x ↦ x.1
      invFun := fun a ↦ ⟨a, NonUnitalAlgebra.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact NonAssocAlgebra.isPerfect_congr eTop

end TopSubalgebraHelpers

/-! ### 1. Nilpotent path converse counterexample -/

section NilpotentPath3
variable (K : Type*) [Field K]

private lemma nilpotentPath3_mul_zero (x y : OfMatrix (nilpotentPathMatrix 3 K)) :
    (x * y) 0 = 0 := by
  rw [ofMatrix_mul_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by fin_cases i <;> simp [nilpotentPathMatrix_apply]

private lemma nilpotentPath3_mul_one (x y : OfMatrix (nilpotentPathMatrix 3 K)) :
    (x * y) 1 = x 0 * y 0 := by
  rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [nilpotentPathMatrix_apply]

private lemma nilpotentPath3_mul_two (x y : OfMatrix (nilpotentPathMatrix 3 K)) :
    (x * y) 2 = x 1 * y 1 := by
  rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [nilpotentPathMatrix_apply]

private lemma nilpotentPath3_eq_sum_stdBasis (x : OfMatrix (nilpotentPathMatrix 3 K)) :
    x = x 0 • stdBasis (nilpotentPathMatrix 3 K) 0 +
        x 1 • stdBasis (nilpotentPathMatrix 3 K) 1 +
        x 2 • stdBasis (nilpotentPathMatrix 3 K) 2 := by
  refine funext fun j ↦ ?_
  fin_cases j <;> simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]

/-- The three-dimensional nilpotent path evolution algebra `OfMatrix (nilpotentPathMatrix 3 K)` is
not perfect over any field `K`. -/
theorem not_isPerfect_nilpotentPath3 :
    ¬ NonAssocAlgebra.IsPerfect K (OfMatrix (nilpotentPathMatrix 3 K)) := by
  rw [isPerfect_ofMatrix_iff_det_ne_zero, not_not]
  exact Matrix.det_eq_zero_of_row_eq_zero (2 : Fin 3) fun j ↦ by
    fin_cases j <;> simp [nilpotentPathMatrix_apply]

/-- The one-dimensional ideal subalgebra `span {e₃}` of `OfMatrix (nilpotentPathMatrix 3 K)`. -/
noncomputable def nilpotentPath3Subalg1 :
    NonUnitalSubalgebra K (OfMatrix (nilpotentPathMatrix 3 K)) :=
  spanSingletonSubalgebra (R := K) (stdBasis (nilpotentPathMatrix 3 K) 2) (0 : K) <| by
    rw [zero_smul]
    refine funext fun j ↦ ?_
    rw [stdBasis_mul_self]
    fin_cases j <;> simp [nilpotentPathMatrix_apply, ofMatrix_zero_apply]

@[simp, grind =]
theorem toSubmodule_nilpotentPath3Subalg1 :
    (nilpotentPath3Subalg1 K).toSubmodule =
      Submodule.span K {stdBasis (nilpotentPathMatrix 3 K) 2} := rfl

@[simp, grind =]
theorem mem_nilpotentPath3Subalg1_iff {x : OfMatrix (nilpotentPathMatrix 3 K)} :
    x ∈ nilpotentPath3Subalg1 K ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [← NonUnitalSubalgebra.mem_toSubmodule, toSubmodule_nilpotentPath3Subalg1,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp [ofMatrix_smul_apply, stdBasis_apply]
  · rintro ⟨hx0, hx1⟩
    refine ⟨x 2, funext fun j ↦ ?_⟩
    fin_cases j <;> simp [ofMatrix_smul_apply, stdBasis_apply, hx0, hx1]

/-- The two-dimensional ideal subalgebra `span {e₂, e₃}` of `OfMatrix (nilpotentPathMatrix 3 K)`. -/
noncomputable def nilpotentPath3Subalg2 :
    NonUnitalSubalgebra K (OfMatrix (nilpotentPathMatrix 3 K)) :=
  (Submodule.span K {stdBasis (nilpotentPathMatrix 3 K) 1,
      stdBasis (nilpotentPathMatrix 3 K) 2}).toNonUnitalSubalgebra fun x y _ _ ↦ by
    rw [Submodule.span_insert]
    have hxy : x * y = (x * y) 1 • stdBasis (nilpotentPathMatrix 3 K) 1 +
        (x * y) 2 • stdBasis (nilpotentPathMatrix 3 K) 2 := by
      refine funext fun j ↦ ?_
      fin_cases j
      · have h0 := nilpotentPath3_mul_zero K x y
        simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, h0]
      · simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
      · simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
    rw [hxy]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨(x * y) 1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨(x * y) 2, rfl⟩)

@[simp, grind =]
theorem toSubmodule_nilpotentPath3Subalg2 :
    (nilpotentPath3Subalg2 K).toSubmodule =
      Submodule.span K {stdBasis (nilpotentPathMatrix 3 K) 1,
        stdBasis (nilpotentPathMatrix 3 K) 2} := rfl

@[simp, grind =]
theorem mem_nilpotentPath3Subalg2_iff {x : OfMatrix (nilpotentPathMatrix 3 K)} :
    x ∈ nilpotentPath3Subalg2 K ↔ x 0 = 0 := by
  rw [← NonUnitalSubalgebra.mem_toSubmodule, toSubmodule_nilpotentPath3Subalg2,
    Submodule.span_insert]
  constructor
  · intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
  · intro hx0
    have hx_eq : x = x 1 • stdBasis (nilpotentPathMatrix 3 K) 1 +
        x 2 • stdBasis (nilpotentPathMatrix 3 K) 2 := by
      refine funext fun j ↦ ?_
      fin_cases j <;> simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, hx0]
    rw [hx_eq]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨x 1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨x 2, rfl⟩)

/-- `nilpotentPath3Subalg1 K` is a two-sided ideal of `OfMatrix (nilpotentPathMatrix 3 K)`. -/
theorem isTwoSidedIdealSubmodule_nilpotentPath3Subalg1 :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K (nilpotentPath3Subalg1 K).toSubmodule := by
  refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
  · have hx' := (mem_nilpotentPath3Subalg1_iff K).mp hx
    exact (mem_nilpotentPath3Subalg1_iff K).mpr
      ⟨nilpotentPath3_mul_zero K a x, by rw [nilpotentPath3_mul_one, hx'.1, mul_zero]⟩
  · have hx' := (mem_nilpotentPath3Subalg1_iff K).mp hx
    exact (mem_nilpotentPath3Subalg1_iff K).mpr
      ⟨nilpotentPath3_mul_zero K x a, by rw [nilpotentPath3_mul_one, hx'.1, zero_mul]⟩

/-- `nilpotentPath3Subalg2 K` is a two-sided ideal of `OfMatrix (nilpotentPathMatrix 3 K)`. -/
theorem isTwoSidedIdealSubmodule_nilpotentPath3Subalg2 :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K (nilpotentPath3Subalg2 K).toSubmodule :=
  ⟨fun a x _ ↦ (mem_nilpotentPath3Subalg2_iff K).mpr (nilpotentPath3_mul_zero K a x),
    fun x _ a ↦ (mem_nilpotentPath3Subalg2_iff K).mpr (nilpotentPath3_mul_zero K x a)⟩

/-- `nilpotentPath3Subalg1 K` and `nilpotentPath3Subalg2 K` are distinct subalgebras. -/
theorem nilpotentPath3Subalg1_ne_nilpotentPath3Subalg2 :
    nilpotentPath3Subalg1 K ≠ nilpotentPath3Subalg2 K := by
  intro h
  have hmem : stdBasis (nilpotentPathMatrix 3 K) 1 ∈ nilpotentPath3Subalg2 K :=
    (mem_nilpotentPath3Subalg2_iff K).mpr (by simp [stdBasis_apply])
  rw [← h, mem_nilpotentPath3Subalg1_iff] at hmem
  simpa [stdBasis_apply] using hmem.2

/-- `nilpotentPath3Subalg1 K` is a proper nonzero subalgebra. -/
theorem nilpotentPath3Subalg1_mem_nontrivialSubalgebras :
    nilpotentPath3Subalg1 K ∈
      NonAssocAlgebra.nontrivialSubalgebras K (OfMatrix (nilpotentPathMatrix 3 K)) := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have hmem : stdBasis (nilpotentPathMatrix 3 K) 2 ∈ nilpotentPath3Subalg1 K :=
      (mem_nilpotentPath3Subalg1_iff K).mpr (by simp [stdBasis_apply])
    rw [hbot, NonUnitalAlgebra.mem_bot] at hmem
    exact (stdBasis (nilpotentPathMatrix 3 K)).ne_zero 2 hmem
  · intro htop
    have hmem : stdBasis (nilpotentPathMatrix 3 K) 0 ∈ nilpotentPath3Subalg1 K :=
      htop ▸ NonUnitalAlgebra.mem_top
    rw [mem_nilpotentPath3Subalg1_iff] at hmem; simpa [stdBasis_apply] using hmem.1

/-- `nilpotentPath3Subalg2 K` is a proper nonzero subalgebra. -/
theorem nilpotentPath3Subalg2_mem_nontrivialSubalgebras :
    nilpotentPath3Subalg2 K ∈
      NonAssocAlgebra.nontrivialSubalgebras K (OfMatrix (nilpotentPathMatrix 3 K)) := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have hmem : stdBasis (nilpotentPathMatrix 3 K) 1 ∈ nilpotentPath3Subalg2 K :=
      (mem_nilpotentPath3Subalg2_iff K).mpr (by simp [stdBasis_apply])
    rw [hbot, NonUnitalAlgebra.mem_bot] at hmem
    exact (stdBasis (nilpotentPathMatrix 3 K)).ne_zero 1 hmem
  · intro htop
    have hmem : stdBasis (nilpotentPathMatrix 3 K) 0 ∈ nilpotentPath3Subalg2 K :=
      htop ▸ NonUnitalAlgebra.mem_top
    rw [mem_nilpotentPath3Subalg2_iff] at hmem; simp [stdBasis_apply] at hmem

/-- Complete classification of proper nonzero subalgebras of
`OfMatrix (nilpotentPathMatrix 3 K)`: the only proper nonzero subalgebras are
`nilpotentPath3Subalg1 K` (`span {e₃}`) and `nilpotentPath3Subalg2 K` (`span {e₂, e₃}`). -/
theorem mem_nontrivialSubalgebras_nilpotentPath3_iff
    {U : NonUnitalSubalgebra K (OfMatrix (nilpotentPathMatrix 3 K))} :
    U ∈ NonAssocAlgebra.nontrivialSubalgebras K (OfMatrix (nilpotentPathMatrix 3 K)) ↔
      U = nilpotentPath3Subalg1 K ∨ U = nilpotentPath3Subalg2 K := by
  let b := stdBasis (nilpotentPathMatrix 3 K)
  refine ⟨fun ⟨hne_bot, hne_top⟩ ↦ ?_, fun h ↦ h.elim
    (fun h1 ↦ h1 ▸ nilpotentPath3Subalg1_mem_nontrivialSubalgebras K)
    (fun h2 ↦ h2 ▸ nilpotentPath3Subalg2_mem_nontrivialSubalgebras K)⟩
  have hb2_of_y1 : ∀ {y : OfMatrix (nilpotentPathMatrix 3 K)},
      y ∈ U → y 0 = 0 → y 1 ≠ 0 → b 1 ∈ U ∧ b 2 ∈ U := fun {y} hy hy0 hy1 ↦ by
    have hzU : y * y ∈ U := U.mul_mem hy hy
    have hz0 : (y * y) 0 = 0 := nilpotentPath3_mul_zero K y y
    have hz1 : (y * y) 1 = 0 := by rw [nilpotentPath3_mul_one, hy0, mul_zero]
    have hz2 : (y * y) 2 ≠ 0 := by rw [nilpotentPath3_mul_two]; exact mul_ne_zero hy1 hy1
    have hz_eq : y * y = (y * y) 2 • b 2 := by
      refine funext fun j ↦ ?_
      fin_cases j <;> simp [b, hz0, hz1, ofMatrix_smul_apply, stdBasis_apply]
    have hb2U : b 2 ∈ U := by
      let c : K := (y * y) 2
      have hsmul : c⁻¹ • (y * y) ∈ U := U.toSubmodule.smul_mem c⁻¹ hzU
      have hsmul_eq : c⁻¹ • (y * y) = b 2 := by
        rw [hz_eq, smul_smul, inv_mul_cancel₀ hz2, one_smul]
      exact hsmul_eq ▸ hsmul
    have hy_sub : y - y 2 • b 2 = y 1 • b 1 := by
      refine funext fun j ↦ ?_
      fin_cases j <;> simp [b, hy0, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
    have hy1_mem : y 1 • b 1 ∈ U :=
      hy_sub ▸ U.toSubmodule.sub_mem hy (U.toSubmodule.smul_mem (y 2) hb2U)
    have hb1U : b 1 ∈ U := by
      have hsmul := U.toSubmodule.smul_mem (y 1)⁻¹ hy1_mem
      rwa [smul_smul, inv_mul_cancel₀ hy1, one_smul] at hsmul
    exact ⟨hb1U, hb2U⟩
  by_cases hex0 : ∃ x ∈ U, x 0 ≠ 0
  · obtain ⟨x, hxU, hx0⟩ := hex0
    have hyU : x * x ∈ U := U.mul_mem hxU hxU
    have hy0 : (x * x) 0 = 0 := nilpotentPath3_mul_zero K x x
    have hy1 : (x * x) 1 ≠ 0 := by rw [nilpotentPath3_mul_one]; exact mul_ne_zero hx0 hx0
    obtain ⟨hb1U, hb2U⟩ := hb2_of_y1 hyU hy0 hy1
    have hx_sub : x - x 1 • b 1 - x 2 • b 2 = x 0 • b 0 := by
      refine funext fun j ↦ ?_
      fin_cases j <;> simp [b, ofMatrix_sub_apply, ofMatrix_smul_apply, stdBasis_apply]
    have hx0_mem : x 0 • b 0 ∈ U :=
      hx_sub ▸ U.toSubmodule.sub_mem (U.toSubmodule.sub_mem hxU (U.toSubmodule.smul_mem (x 1) hb1U))
        (U.toSubmodule.smul_mem (x 2) hb2U)
    have hb0U : b 0 ∈ U := by
      have hsmul := U.toSubmodule.smul_mem (x 0)⁻¹ hx0_mem
      rwa [smul_smul, inv_mul_cancel₀ hx0, one_smul] at hsmul
    exfalso; apply hne_top; ext w; simp only [NonUnitalAlgebra.mem_top, iff_true]
    rw [nilpotentPath3_eq_sum_stdBasis K w]
    exact U.toSubmodule.add_mem
      (U.toSubmodule.add_mem (U.toSubmodule.smul_mem _ hb0U) (U.toSubmodule.smul_mem _ hb1U))
      (U.toSubmodule.smul_mem _ hb2U)
  · push Not at hex0
    by_cases hex1 : ∃ y ∈ U, y 1 ≠ 0
    · right; obtain ⟨y, hyU, hy1⟩ := hex1
      obtain ⟨hb1U, hb2U⟩ := hb2_of_y1 hyU (hex0 y hyU) hy1
      ext w; rw [mem_nilpotentPath3Subalg2_iff]
      refine ⟨fun hw ↦ hex0 w hw, fun hw0 ↦ ?_⟩
      have hw_eq : w = w 1 • b 1 + w 2 • b 2 := by
        refine funext fun j ↦ ?_
        fin_cases j <;> simp [b, hw0, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
      rw [hw_eq]
      exact U.toSubmodule.add_mem (U.toSubmodule.smul_mem _ hb1U) (U.toSubmodule.smul_mem _ hb2U)
    · left; push Not at hex1
      have hne : U.toSubmodule ≠ ⊥ := fun h ↦
        hne_bot (NonUnitalSubalgebra.toSubmodule_injective
          (h.trans (NonUnitalAlgebra.toSubmodule_bot (R := K) (A := OfMatrix _)).symm))
      obtain ⟨z, hzU, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hz0 : z 0 = 0 := hex0 z hzU; have hz1 : z 1 = 0 := hex1 z hzU
      have hz_eq : z = z 2 • b 2 := by
        refine funext fun j ↦ ?_
        fin_cases j <;> simp [b, hz0, hz1, ofMatrix_smul_apply, stdBasis_apply]
      have hz2 : z 2 ≠ 0 := fun h2 ↦ hz_ne (by rw [hz_eq, h2, zero_smul])
      have hb2U : b 2 ∈ U := by
        let c : K := z 2
        have hsmul : c⁻¹ • z ∈ U := U.toSubmodule.smul_mem c⁻¹ hzU
        have hsmul_eq : c⁻¹ • z = b 2 := by
          rw [hz_eq, smul_smul, inv_mul_cancel₀ hz2, one_smul]
        exact hsmul_eq ▸ hsmul
      ext w; rw [mem_nilpotentPath3Subalg1_iff]
      refine ⟨fun hw ↦ ⟨hex0 w hw, hex1 w hw⟩, fun ⟨hw0, hw1⟩ ↦ ?_⟩
      have hw_eq : w = w 2 • b 2 := by
        refine funext fun j ↦ ?_
        fin_cases j <;> simp [b, hw0, hw1, ofMatrix_smul_apply, stdBasis_apply]
      exact hw_eq ▸ U.toSubmodule.smul_mem _ hb2U

private lemma isEvolutionAlgebra_of_finrank_le_one {B : Type*} [NonUnitalNonAssocRing B]
    [Module K B] (hdim : Module.finrank K B ≤ 1) (hfin : Module.Finite K B) :
    IsEvolutionAlgebra K B := by
  let b := Module.finBasis K B
  refine IsEvolutionAlgebra.of_basis b fun i j hij ↦ ?_
  exfalso; apply hij; ext; omega

/-- Every non-unital subalgebra of `OfMatrix (nilpotentPathMatrix 3 K)` is an evolution algebra,
refuting the converse of the regularity theorem over every field `K`. -/
theorem isEvolutionAlgebra_subalgebra_nilpotentPath3
    (U : NonUnitalSubalgebra K (OfMatrix (nilpotentPathMatrix 3 K))) :
    IsEvolutionAlgebra K U := by
  have : Module.Finite K (OfMatrix (nilpotentPathMatrix 3 K)) :=
    Module.Finite.of_basis (stdBasis (nilpotentPathMatrix 3 K))
  by_cases hbot : U = ⊥
  · subst hbot
    have hfin : Module.Finite K (⊥ : NonUnitalSubalgebra K (OfMatrix (nilpotentPathMatrix 3 K))) :=
      Module.Finite.equiv (⊥ : NonUnitalSubalgebra K _).toSubmoduleEquiv
    refine isEvolutionAlgebra_of_finrank_le_one K ?_ hfin
    rw [← (⊥ : NonUnitalSubalgebra K _).toSubmoduleEquiv.finrank_eq,
      NonUnitalAlgebra.toSubmodule_bot, finrank_bot]
    omega
  by_cases htop : U = ⊤
  · subst htop
    exact (top_subalgebra_isEvolutionAlgebra_iff (K := K)).mpr (isEvolutionAlgebra_ofMatrix _)
  rcases (mem_nontrivialSubalgebras_nilpotentPath3_iff K).mp ⟨hbot, htop⟩ with rfl | rfl
  · have hfin : Module.Finite K (nilpotentPath3Subalg1 K) :=
      Module.Finite.equiv (nilpotentPath3Subalg1 K).toSubmoduleEquiv
    refine isEvolutionAlgebra_of_finrank_le_one K ?_ hfin
    rw [← (nilpotentPath3Subalg1 K).toSubmoduleEquiv.finrank_eq,
      toSubmodule_nilpotentPath3Subalg1,
      finrank_span_singleton ((stdBasis (nilpotentPathMatrix 3 K)).ne_zero 2)]
  · let e₁ : nilpotentPath3Subalg2 K :=
      ⟨stdBasis (nilpotentPathMatrix 3 K) 1,
        (mem_nilpotentPath3Subalg2_iff K).mpr (by simp [stdBasis_apply])⟩
    let e₂ : nilpotentPath3Subalg2 K :=
      ⟨stdBasis (nilpotentPathMatrix 3 K) 2,
        (mem_nilpotentPath3Subalg2_iff K).mpr (by simp [stdBasis_apply])⟩
    let v : Fin 2 → nilpotentPath3Subalg2 K := fun i ↦ if i = 0 then e₁ else e₂
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hval := congrArg Subtype.val hg
      simp only [Fin.sum_univ_two, v, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
        NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul, ZeroMemClass.coe_zero] at hval
      fin_cases i
      · have h1 := congrFun hval 1
        change (g 0 • e₁.1 + g 1 • e₂.1) 1 = 0 at h1
        simpa [e₁, e₂, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] using h1
      · have h2 := congrFun hval 2
        change (g 0 • e₁.1 + g 1 • e₂.1) 2 = 0 at h2
        simpa [e₁, e₂, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] using h2
    have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
      rintro ⟨w, hw⟩ _
      have hw0 : w 0 = 0 := (mem_nilpotentPath3Subalg2_iff K).mp hw
      have hw_eq : (⟨w, hw⟩ : nilpotentPath3Subalg2 K) = w 1 • v 0 + w 2 • v 1 := by
        apply Subtype.ext
        refine funext fun j ↦ ?_
        fin_cases j <;> simp [v, e₁, e₂, hw0, ofMatrix_add_apply, ofMatrix_smul_apply,
          stdBasis_apply]
      rw [hw_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    refine IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hspan) fun i j hij ↦ ?_
    apply Subtype.ext
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply, NonUnitalSubalgebra.coe_mul,
      ZeroMemClass.coe_zero]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact isNaturalBasis_stdBasis (nilpotentPathMatrix 3 K) 1 2 (by decide)
    · exact isNaturalBasis_stdBasis (nilpotentPathMatrix 3 K) 2 1 (by decide)
    · exact (hij rfl).elim

end NilpotentPath3

/-! ### 2. Subalgebras of maximal-index nilpotent evolution algebras -/

section MaximalNilpotentIndex
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma repr_mul_eq_sum [Fintype ι] (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (x y : A) (j : ι) :
    b.repr (x * y) j = ∑ i : ι, structureMatrix b i j * (b.repr x i * b.repr y i) := by
  have h := congrArg (fun z ↦ ofMatrixEquiv (structureMatrix b) z j)
    (map_mul (equivOfMatrix b hb) x y)
  simp only [ofMatrixEquiv_apply, ofMatrix_mul_apply, equivOfMatrix_apply] at h; exact h

private lemma exists_adj_of_repr_mul_ne_zero [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) {x y : A} {j : ι} (hj : b.repr (x * y) j ≠ 0) :
    ∃ i : ι, b.repr x i ≠ 0 ∧ structureMatrix b i j ≠ 0 := by
  have := Fintype.ofFinite ι
  rw [repr_mul_eq_sum b hb x y j] at hj
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  exact ⟨i, left_ne_zero_of_mul (right_ne_zero_of_mul hi), left_ne_zero_of_mul hi⟩

section WithFintype
variable [Fintype ι]

private lemma superdiagonal_ne_zero (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hnil : NonAssocAlgebra.IsNilpotentOfIndex K A (2 ^ (Fintype.card ι - 1) + 1))
    (e : ι ≃ Fin (Fintype.card ι)) (he : ∀ i j : ι, structureMatrix b i j ≠ 0 → e i < e j)
    {s : ℕ} (hs : s + 1 < Fintype.card ι) :
    structureMatrix b (e.symm ⟨s, by omega⟩) (e.symm ⟨s + 1, hs⟩) ≠ 0 := by
  intro h0; let n := Fintype.card ι
  let f : ι → ℕ := fun i ↦ if (e i).val ≤ s then (e i).val else (e i).val - 1
  have hf_le : ∀ i : ι, f i ≤ n - 2 := fun i ↦ by
    dsimp [f]; split_ifs <;> have := (e i).isLt <;> omega
  have hf_step : ∀ i j : ι, structureMatrix b i j ≠ 0 → f i + 1 ≤ f j := fun i j hij ↦ by
    have hlt : (e i).val < (e j).val := Fin.lt_def.mp (he i j hij)
    by_cases hcase : (e i).val = s ∧ (e j).val = s + 1
    · have hi : i = e.symm ⟨s, by omega⟩ := e.injective (by simp [Fin.ext_iff, hcase.1])
      have hj : j = e.symm ⟨s + 1, hs⟩ := e.injective (by simp [Fin.ext_iff, hcase.2])
      exact (hij (hi ▸ hj ▸ h0)).elim
    · dsimp [f]; split_ifs <;> omega
  let T : ℕ → Submodule K A := fun r ↦ Submodule.span K (b '' {i : ι | r ≤ f i})
  have hmulT : ∀ {r : ℕ} {x y : A}, x ∈ T r → x * y ∈ T (r + 1) := fun {r x y} hx ↦ by
    rw [mem_span_image_iff_support_subset] at hx ⊢
    intro j hj; obtain ⟨i, hxi, hadj⟩ := exists_adj_of_repr_mul_ne_zero b hb (mem_support_iff.mp hj)
    have hri : r ≤ f i := hx (Finset.mem_coe.mpr (mem_support_iff.mpr hxi))
    have hst := hf_step i j hadj; exact show r + 1 ≤ f j by omega
  have hpowT : ∀ r k : ℕ, 2 ^ r < k → NonAssocAlgebra.lowerPower K A k ≤ T (r + 1) := fun r ↦ by
    induction r with
    | zero =>
      intro k hk
      refine le_trans (NonAssocAlgebra.lowerPower_antitone K A (m := 2) (by omega)
        (by simp at hk; omega)) ?_
      rw [NonAssocAlgebra.lowerPower_two, NonAssocAlgebra.squareSubmodule_def,
        NonAssocAlgebra.mulSubmodule_le_iff]
      exact fun x _ y _ ↦
        hmulT ((mem_span_image_iff_support_subset b _ x).mpr fun _ _ ↦ Nat.zero_le _)
    | succ r ih =>
      intro k hk; have hk2 : 2 ≤ k := by have := Nat.one_le_pow (r + 1) 2 (by omega); omega
      rw [NonAssocAlgebra.lowerPower_eq_iSup K A hk2]; refine iSup₂_le fun i hi ↦ ?_
      simp only [Finset.mem_Ico] at hi; rw [NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      rcases lt_or_ge (2 ^ r) i with hgt | hle
      · exact hmulT (ih i hgt hx)
      · rw [hb.comm]; exact hmulT (ih (k - i) (by omega) hy)
  have hnil_bot : NonAssocAlgebra.lowerPower K A (2 ^ (n - 1)) = ⊥ := by
    have hlt_pow : 2 ^ (n - 2) < 2 ^ (n - 1) := by
      have := Nat.one_le_pow (n - 2) 2 (by omega)
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; omega
    have hle := hpowT (n - 2) (2 ^ (n - 1)) hlt_pow; rw [show n - 2 + 1 = n - 1 by omega] at hle
    refine le_bot_iff.mp (le_trans hle fun x hx ↦ (Submodule.mem_bot K).mpr ?_)
    rw [mem_span_image_iff_support_subset] at hx; apply b.repr.injective; ext i
    rw [map_zero, Finsupp.zero_apply]; by_contra hxi
    have h1 : n - 1 ≤ f i := hx (Finset.mem_coe.mpr (mem_support_iff.mpr hxi))
    have h2 := hf_le i; have hs' : s + 1 < n := hs; omega
  have hne := ((NonAssocAlgebra.isNilpotentOfIndex_iff K A _).mp hnil).2.2
  rw [Nat.add_sub_cancel] at hne; exact hne hnil_bot

private lemma basis_mem_of_leading (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hcard : 1 ≤ Fintype.card ι) (e : ι ≃ Fin (Fintype.card ι))
    (he : ∀ i j : ι, structureMatrix b i j ≠ 0 → e i < e j)
    (hsuper : ∀ (s : ℕ) (hs : s + 1 < Fintype.card ι),
      structureMatrix b (e.symm ⟨s, by omega⟩) (e.symm ⟨s + 1, hs⟩) ≠ 0)
    (U : NonUnitalSubalgebra K A) :
    ∀ (d : ℕ) (r : Fin (Fintype.card ι)), Fintype.card ι - 1 - r.val = d →
      (∃ x ∈ U, b.repr x (e.symm r) ≠ 0 ∧
        ∀ t : Fin (Fintype.card ι), t < r → b.repr x (e.symm t) = 0) →
      ∀ t : Fin (Fintype.card ι), r ≤ t → b (e.symm t) ∈ U := by
  classical
  have hstep : ∀ {x : A} {r : Fin (Fintype.card ι)}, x ∈ U → b.repr x (e.symm r) ≠ 0 →
      (∀ t : Fin (Fintype.card ι), t < r → b.repr x (e.symm t) = 0) →
      (∀ t : Fin (Fintype.card ι), r < t → b (e.symm t) ∈ U) → b (e.symm r) ∈ U := by
    intro x r hxU hr hlt hupper
    let s : Finset (Fin (Fintype.card ι)) := Finset.univ.filter (fun t ↦ r < t)
    let tail : A := ∑ t ∈ s, b.repr x (e.symm t) • b (e.symm t)
    have htail : tail ∈ U := U.toSubmodule.sum_mem fun t ht ↦
      U.toSubmodule.smul_mem _ (hupper t (Finset.mem_filter.mp ht).2)
    have hdiff : x - tail = b.repr x (e.symm r) • b (e.symm r) := b.repr.injective <| by
      ext i; change b.coord i (x - tail) = b.coord i (b.repr x (e.symm r) • b (e.symm r))
      dsimp only [tail]; rw [map_sub, map_smul, map_sum]; simp_rw [LinearMap.map_smul]
      simp only [s, b.coord_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, e.symm_apply_eq, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
        true_and, e.symm_apply_apply]
      rcases lt_trichotomy (e i) r with hlt_r | heq_r | hgt_r
      · simp [not_lt.mpr hlt_r.le, hlt_r.ne', show b.repr x i = 0 by simpa using hlt (e i) hlt_r]
      · rw [← heq_r, e.symm_apply_apply]; simp [heq_r]
      · simp [hgt_r, hgt_r.ne]
    have hinv := U.toSubmodule.smul_mem (b.repr x (e.symm r))⁻¹
      (hdiff ▸ U.toSubmodule.sub_mem hxU htail)
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at hinv
  intro d; induction d with
  | zero =>
    intro r hr ⟨x, hxU, hxr, hlt⟩ t hrt
    have hr_le : Fintype.card ι - 1 ≤ r.val := Nat.le_of_sub_eq_zero hr
    have hnot_lt : ∀ u : Fin (Fintype.card ι), ¬ r < u := fun u hu ↦
      Nat.not_lt.mpr (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_eq u.isLt
        (Nat.sub_add_cancel hcard).symm)) (lt_of_le_of_lt hr_le (Fin.lt_def.mp hu))
    rcases le_antisymm (not_lt.mp (hnot_lt t)) hrt with rfl
    exact hstep hxU hxr hlt fun u hu ↦ (hnot_lt u hu).elim
  | succ d ih =>
    intro r hr ⟨x, hxU, hxr, hlt⟩ t hrt; have hr1 : r.val + 1 < Fintype.card ι := by omega
    let r' : Fin (Fintype.card ι) := ⟨r.val + 1, hr1⟩
    have hxx_nz : b.repr (x * x) (e.symm r') ≠ 0 := by
      rw [repr_mul_eq_sum b hb x x (e.symm r'), Finset.sum_eq_single (e.symm r)]
      · exact mul_ne_zero (by simpa only [r', show (⟨r.val, by omega⟩ : Fin (Fintype.card ι)) = r
          from rfl] using hsuper r.val hr1) (mul_ne_zero hxr hxr)
      · intro i _ hir; by_cases hlt_i : e i < r
        · simp [show b.repr x i = 0 by simpa using hlt (e i) hlt_i]
        · have hsm0 : structureMatrix b i (e.symm r') = 0 := by
            by_contra hnz; have hit := he i (e.symm r') hnz; rw [e.apply_symm_apply] at hit
            have hne : (e i).val ≠ r.val := Fin.val_ne_of_ne fun h ↦ hir (e.injective (by simp [h]))
            have := Fin.lt_def.mp hit; have := not_lt.mp hlt_i; dsimp [r'] at *; omega
          simp only [hsm0, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hxx_lt : ∀ u : Fin (Fintype.card ι), u < r' → b.repr (x * x) (e.symm u) = 0 := by
      intro u hu; rw [repr_mul_eq_sum b hb x x (e.symm u)]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hnz : structureMatrix b i (e.symm u) = 0
      · simp only [hnz, zero_mul]
      · have hit := he i (e.symm u) hnz; rw [e.apply_symm_apply] at hit
        simp [show b.repr x i = 0 by simpa using hlt (e i) (Fin.lt_def.mpr (Nat.lt_of_lt_of_le
          (Fin.lt_def.mp hit) (Nat.lt_succ_iff.mp (Fin.lt_def.mp hu))))]
    have hupper : ∀ u : Fin (Fintype.card ι), r < u → b (e.symm u) ∈ U := fun u hu ↦
      ih r' (by dsimp [r']; omega) ⟨x * x, U.mul_mem hxU hxU, hxx_nz, hxx_lt⟩ u
        (Fin.le_def.mpr (by dsimp [r']; exact Fin.lt_def.mp hu))
    rcases eq_or_lt_of_le hrt with rfl | hlt_rt <;>
      [exact hstep hxU hxr hlt hupper; exact hupper t hlt_rt]

private lemma submoduleSupport_props (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hcard : 1 ≤ Fintype.card ι)
    (hnil : NonAssocAlgebra.IsNilpotentOfIndex K A (2 ^ (Fintype.card ι - 1) + 1))
    (U : NonUnitalSubalgebra K A) :
    (∀ i ∈ submoduleSupport b U.toSubmodule, b i ∈ U) ∧
      (∀ i ∈ submoduleSupport b U.toSubmodule, ∀ j : ι,
        structureMatrix b i j ≠ 0 → j ∈ submoduleSupport b U.toSubmodule) := by
  let S := submoduleSupport b U.toSubmodule; by_cases hSne : S.Nonempty
  · have hnilA : NonAssocAlgebra.IsNilpotent K A :=
      (NonAssocAlgebra.isNilpotent_iff K A).mpr ⟨2 ^ (Fintype.card ι - 1) + 1, Nat.le_add_left 1 _,
        ((NonAssocAlgebra.isNilpotentOfIndex_iff K A _).mp hnil).2.1⟩
    obtain ⟨e, he⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular b hb).mp hnilA
    obtain ⟨i₀, hi₀S, hi₀_min⟩ := Finset.exists_min_image S (fun i ↦ (e i).val) hSne
    obtain ⟨x, hxU, hxi₀⟩ := mem_submoduleSupport_iff.mp hi₀S
    have hxr : b.repr x (e.symm (e i₀)) ≠ 0 := by simpa using mem_support_iff.mp hxi₀
    have hlt : ∀ t : Fin (Fintype.card ι), t < e i₀ → b.repr x (e.symm t) = 0 := fun t ht ↦ by
      by_contra hnz
      have hle := hi₀_min (e.symm t) (mem_submoduleSupport_iff.mpr
        ⟨x, hxU, mem_support_iff.mpr hnz⟩)
      simp only [e.apply_symm_apply] at hle
      exact absurd (lt_of_lt_of_le (Fin.lt_def.mp ht) hle) (lt_irrefl _)
    have hmem_up := basis_mem_of_leading b hb hcard e he
      (fun s hs ↦ superdiagonal_ne_zero b hb hnil e he hs) U
      (Fintype.card ι - 1 - (e i₀).val) (e i₀) rfl ⟨x, hxU, hxr, hlt⟩
    refine ⟨fun i hi ↦ by simpa using hmem_up (e i) (Fin.le_def.mpr (hi₀_min i hi)),
      fun i hi j hij ↦ mem_submoduleSupport_iff.mpr ⟨b j, ?_, by simp⟩⟩
    simpa using hmem_up (e j) (le_trans (Fin.le_def.mpr (hi₀_min i hi)) (le_of_lt (he i j hij)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    exact ⟨fun i hi ↦ by simp [S, hSne] at hi, fun i hi ↦ by simp [S, hSne] at hi⟩

/-- In a finite-dimensional evolution algebra of maximal nilpotency index `2^{n - 1} + 1` over a
field, every non-unital subalgebra `U` equals the coordinate span of `submoduleSupport b U`. -/
theorem eq_span_submoduleSupport_of_isNilpotentOfIndex_max (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hcard : 1 ≤ Fintype.card ι)
    (hnil : NonAssocAlgebra.IsNilpotentOfIndex K A (2 ^ (Fintype.card ι - 1) + 1))
    (U : NonUnitalSubalgebra K A) :
    U.toSubmodule = Submodule.span K (b '' (submoduleSupport b U.toSubmodule : Set ι)) := by
  have hmem := (submoduleSupport_props b hb hcard hnil U).1
  refine le_antisymm (fun x hx ↦ (mem_span_coe_finset_iff_support_subset b _ x).mpr fun i hi ↦
    mem_submoduleSupport_iff.mpr ⟨x, hx, hi⟩) (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, hi, rfl⟩; exact hmem i hi

/-- In a finite-dimensional evolution algebra of maximal nilpotency index `2^{n - 1} + 1` over a
field, every non-unital subalgebra `U` is the coordinate span of a unique `S : Finset ι`. -/
theorem existsUnique_finset_eq_span_of_isNilpotentOfIndex_max (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hcard : 1 ≤ Fintype.card ι)
    (hnil : NonAssocAlgebra.IsNilpotentOfIndex K A (2 ^ (Fintype.card ι - 1) + 1))
    (U : NonUnitalSubalgebra K A) :
    ∃! S : Finset ι, U.toSubmodule = Submodule.span K (b '' (S : Set ι)) := by
  have hspan := eq_span_submoduleSupport_of_isNilpotentOfIndex_max b hb hcard hnil U
  refine ⟨submoduleSupport b U.toSubmodule, hspan, fun T hT ↦ Finset.coe_injective <| ?_⟩
  have hEq : Submodule.span K (b '' (T : Set ι)) =
      Submodule.span K (b '' (submoduleSupport b U.toSubmodule : Set ι)) := hT.symm.trans hspan
  ext i; rw [← b.self_mem_span_image, ← b.self_mem_span_image, hEq]

/-- In a finite-dimensional evolution algebra of maximal nilpotency index `2^{n - 1} + 1` over a
field, every non-unital subalgebra is a two-sided ideal (hence a basic ideal). -/
theorem isTwoSidedIdealSubmodule_of_isNilpotentOfIndex_max (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hcard : 1 ≤ Fintype.card ι)
    (hnil : NonAssocAlgebra.IsNilpotentOfIndex K A (2 ^ (Fintype.card ι - 1) + 1))
    (U : NonUnitalSubalgebra K A) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K U.toSubmodule := by
  have hclosed := (submoduleSupport_props b hb hcard hnil U).2
  have hspan := eq_span_submoduleSupport_of_isNilpotentOfIndex_max b hb hcard hnil U
  rw [hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule,
    NonAssocAlgebra.isRightIdealSubmodule_iff]
  intro x hx a; rw [hspan, mem_span_coe_finset_iff_support_subset]; intro j hj
  obtain ⟨i, hxi, hadj⟩ := exists_adj_of_repr_mul_ne_zero b hb (mem_support_iff.mp hj)
  exact hclosed i (mem_submoduleSupport_iff.mpr ⟨x, hx, mem_support_iff.mpr hxi⟩) j hadj

/-- Every non-unital subalgebra of a finite-dimensional evolution algebra of maximal nilpotency
index `2^{n - 1} + 1` over a field is itself an evolution algebra. -/
theorem isEvolutionAlgebra_subalgebra_of_isNilpotentOfIndex_max (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hcard : 1 ≤ Fintype.card ι)
    (hnil : NonAssocAlgebra.IsNilpotentOfIndex K A (2 ^ (Fintype.card ι - 1) + 1))
    (U : NonUnitalSubalgebra K A) :
    IsEvolutionAlgebra K U := by
  have hmem := (submoduleSupport_props b hb hcard hnil U).1
  have hspan := eq_span_submoduleSupport_of_isNilpotentOfIndex_max b hb hcard hnil U
  let v : submoduleSupport b U.toSubmodule → U := fun i ↦ ⟨b i.1, hmem i.1 i.2⟩
  have hli : LinearIndependent K v := LinearIndependent.of_comp
    (U.toSubmodule.subtype.comp U.toSubmoduleEquiv.toLinearMap)
    (b.linearIndependent.comp _ Subtype.val_injective)
  have hspan_U : ⊤ ≤ Submodule.span K (Set.range v) := fun ⟨x, hx⟩ _ ↦ by
    refine Submodule.span_induction
      (p := fun y hy ↦ (⟨y, (hspan.symm ▸ hy : y ∈ U.toSubmodule)⟩ : U) ∈
        Submodule.span K (Set.range v))
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ ih1 ih2 ↦ Submodule.add_mem _ ih1 ih2)
      (fun r _ _ ih ↦ Submodule.smul_mem _ r ih) (hspan ▸ (hx : x ∈ U.toSubmodule))
    rintro _ ⟨i, hi, rfl⟩; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  refine IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hspan_U) fun i j hij ↦ Subtype.ext ?_
  rw [Module.Basis.mk_apply, Module.Basis.mk_apply, NonUnitalSubalgebra.coe_mul,
    ZeroMemClass.coe_zero]
  exact hb i.1 j.1 fun h ↦ hij (Subtype.ext h)

end WithFintype
end MaximalNilpotentIndex

/-! ### 3. Complete classification of subalgebras in dimension two -/

section DimensionTwo
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma fin2_mul_self_sloped (b : Module.Basis (Fin 2) K A) (hb : IsNaturalBasis b)
    (lam : K) :
    (b 0 + lam • b 1) * (b 0 + lam • b 1) =
      (structureMatrix b 0 0 + lam ^ 2 * structureMatrix b 1 0) • b 0 +
        (structureMatrix b 0 1 + lam ^ 2 * structureMatrix b 1 1) • b 1 := by
  have h01 : b 0 * b 1 = 0 := hb 0 1 (by decide)
  have h10 : b 1 * b 0 = 0 := hb 1 0 (by decide)
  have h00 := mul_self_eq_sum_structureMatrix b 0
  rw [Fin.sum_univ_two] at h00
  have h11 := mul_self_eq_sum_structureMatrix b 1
  rw [Fin.sum_univ_two] at h11
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h01, h10, smul_zero, add_zero,
    zero_add, h00, h11, smul_add, smul_smul, sq]
  module

/-- Sloped one-dimensional subalgebra `span {b 0 + (lam : K) • b 1}` of a two-dimensional
evolution algebra attached to a nonzero root `lam : Kˣ` of
`a₁₀ λ³ - a₁₁ λ² + a₀₀ λ - a₀₁ = 0`. -/
noncomputable def fin2SlopedSubalgebra (b : Module.Basis (Fin 2) K A) (hb : IsNaturalBasis b)
    (lam : Kˣ)
    (hlam : structureMatrix b 1 0 * (lam : K) ^ 3 - structureMatrix b 1 1 * (lam : K) ^ 2 +
      structureMatrix b 0 0 * (lam : K) - structureMatrix b 0 1 = 0) :
    NonUnitalSubalgebra K A :=
  spanSingletonSubalgebra (R := K) (b 0 + (lam : K) • b 1)
    (structureMatrix b 0 0 + (lam : K) ^ 2 * structureMatrix b 1 0) <| by
    rw [fin2_mul_self_sloped b hb (lam : K), smul_add, smul_smul]
    congr 2
    linear_combination -hlam

@[simp, grind =]
theorem toSubmodule_fin2SlopedSubalgebra (b : Module.Basis (Fin 2) K A) (hb : IsNaturalBasis b)
    (lam : Kˣ)
    (hlam : structureMatrix b 1 0 * (lam : K) ^ 3 - structureMatrix b 1 1 * (lam : K) ^ 2 +
      structureMatrix b 0 0 * (lam : K) - structureMatrix b 0 1 = 0) :
    (fin2SlopedSubalgebra b hb lam hlam).toSubmodule =
      Submodule.span K {b 0 + (lam : K) • b 1} := rfl

/-- Every `fin2SlopedSubalgebra` is a proper nonzero subalgebra. -/
theorem fin2SlopedSubalgebra_mem_nontrivialSubalgebras (b : Module.Basis (Fin 2) K A)
    (hb : IsNaturalBasis b) (lam : Kˣ)
    (hlam : structureMatrix b 1 0 * (lam : K) ^ 3 - structureMatrix b 1 1 * (lam : K) ^ 2 +
      structureMatrix b 0 0 * (lam : K) - structureMatrix b 0 1 = 0) :
    fin2SlopedSubalgebra b hb lam hlam ∈ NonAssocAlgebra.nontrivialSubalgebras K A := by
  have hv0 : b 0 + (lam : K) • b 1 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z ↦ b.repr z 0) h
    simp [b.repr_self] at h0
  exact mem_nontrivialSubalgebras_of_finrank_eq_one b (by simp)
    (finrank_spanSingletonSubalgebra hv0 _ _)

/-- First natural-basis line subalgebra `span {b 0}` when `structureMatrix b 0 1 = 0`. -/
noncomputable def fin2FirstSubalgebra (b : Module.Basis (Fin 2) K A)
    (h01 : structureMatrix b 0 1 = 0) : NonUnitalSubalgebra K A :=
  spanSingletonSubalgebra (R := K) (b 0) (structureMatrix b 0 0) <| by
    have h := mul_self_eq_sum_structureMatrix b 0
    rw [Fin.sum_univ_two, h01, zero_smul, add_zero] at h
    exact h

@[simp, grind =]
theorem toSubmodule_fin2FirstSubalgebra (b : Module.Basis (Fin 2) K A)
    (h01 : structureMatrix b 0 1 = 0) :
    (fin2FirstSubalgebra b h01).toSubmodule = Submodule.span K {b 0} := rfl

/-- `fin2FirstSubalgebra b h01` is a proper nonzero subalgebra. -/
theorem fin2FirstSubalgebra_mem_nontrivialSubalgebras (b : Module.Basis (Fin 2) K A)
    (h01 : structureMatrix b 0 1 = 0) :
    fin2FirstSubalgebra b h01 ∈ NonAssocAlgebra.nontrivialSubalgebras K A :=
  mem_nontrivialSubalgebras_of_finrank_eq_one b (by simp)
    (finrank_spanSingletonSubalgebra (b.ne_zero 0) _ _)

/-- Second natural-basis line subalgebra `span {b 1}` when `structureMatrix b 1 0 = 0`. -/
noncomputable def fin2SecondSubalgebra (b : Module.Basis (Fin 2) K A)
    (h10 : structureMatrix b 1 0 = 0) : NonUnitalSubalgebra K A :=
  spanSingletonSubalgebra (R := K) (b 1) (structureMatrix b 1 1) <| by
    have h := mul_self_eq_sum_structureMatrix b 1
    rw [Fin.sum_univ_two, h10, zero_smul, zero_add] at h
    exact h

@[simp, grind =]
theorem toSubmodule_fin2SecondSubalgebra (b : Module.Basis (Fin 2) K A)
    (h10 : structureMatrix b 1 0 = 0) :
    (fin2SecondSubalgebra b h10).toSubmodule = Submodule.span K {b 1} := rfl

/-- `fin2SecondSubalgebra b h10` is a proper nonzero subalgebra. -/
theorem fin2SecondSubalgebra_mem_nontrivialSubalgebras (b : Module.Basis (Fin 2) K A)
    (h10 : structureMatrix b 1 0 = 0) :
    fin2SecondSubalgebra b h10 ∈ NonAssocAlgebra.nontrivialSubalgebras K A :=
  mem_nontrivialSubalgebras_of_finrank_eq_one b (by simp)
    (finrank_spanSingletonSubalgebra (b.ne_zero 1) _ _)

private lemma finrank_nontrivial_fin2_eq_one (b : Module.Basis (Fin 2) K A)
    {U : NonUnitalSubalgebra K A} (hU : U ∈ NonAssocAlgebra.nontrivialSubalgebras K A) :
    Module.finrank K U = 1 := by
  have : Module.Finite K A := Module.Finite.of_basis b
  have hdimA : Module.finrank K A = 2 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsub_ne_bot : U.toSubmodule ≠ ⊥ := fun h ↦
    hU.1 (NonUnitalSubalgebra.toSubmodule_injective
      (h.trans (NonUnitalAlgebra.toSubmodule_bot (R := K) (A := A)).symm))
  have hsub_ne_top : U.toSubmodule ≠ ⊤ := fun h ↦
    hU.2 (NonUnitalSubalgebra.toSubmodule_injective
      (h.trans (NonUnitalAlgebra.top_toSubmodule (R := K) (A := A)).symm))
  obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ne_bot
  have hpos : 0 < Module.finrank K U.toSubmodule :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hvU⟩, by simpa using hv0⟩
  have hlt : Module.finrank K U.toSubmodule < 2 := hdimA ▸ Submodule.finrank_lt hsub_ne_top
  rw [← U.toSubmoduleEquiv.finrank_eq]; omega

/-- Complete characterization of proper nonzero subalgebras of any two-dimensional evolution
algebra `A` over a field `K` with natural basis `b : Module.Basis (Fin 2) K A`. -/
theorem mem_nontrivialSubalgebras_fin2_iff (b : Module.Basis (Fin 2) K A) (hb : IsNaturalBasis b)
    {U : NonUnitalSubalgebra K A} :
    U ∈ NonAssocAlgebra.nontrivialSubalgebras K A ↔
      (∃ lam : Kˣ,
          structureMatrix b 1 0 * (lam : K) ^ 3 - structureMatrix b 1 1 * (lam : K) ^ 2 +
              structureMatrix b 0 0 * (lam : K) - structureMatrix b 0 1 = 0 ∧
            U.toSubmodule = Submodule.span K {b 0 + (lam : K) • b 1}) ∨
        (structureMatrix b 0 1 = 0 ∧ U.toSubmodule = Submodule.span K {b 0}) ∨
        (structureMatrix b 1 0 = 0 ∧ U.toSubmodule = Submodule.span K {b 1}) := by
  have : Module.Finite K A := Module.Finite.of_basis b
  constructor
  · intro hU
    have hdimU : Module.finrank K U.toSubmodule = 1 :=
      U.toSubmoduleEquiv.finrank_eq.trans (finrank_nontrivial_fin2_eq_one b hU)
    have hsub_ne_bot : U.toSubmodule ≠ ⊥ := fun h ↦
      hU.1 (NonUnitalSubalgebra.toSubmodule_injective
        (h.trans (NonUnitalAlgebra.toSubmodule_bot (R := K) (A := A)).symm))
    obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ne_bot
    have hspan_v : U.toSubmodule = Submodule.span K {v} :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v _).mpr hvU)
        (by rw [finrank_span_singleton hv0, hdimU])).symm
    have hv_eq : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
      have h := (b.sum_repr v).symm
      rwa [Fin.sum_univ_two] at h
    by_cases hv0_coord : b.repr v 0 = 0
    · right; right
      have hv1_coord : b.repr v 1 ≠ 0 := fun h1 ↦ hv0 (by rw [hv_eq, hv0_coord, h1]; simp)
      have hspan_b1 : U.toSubmodule = Submodule.span K {b 1} := by
        rw [hspan_v, hv_eq, hv0_coord, zero_smul, zero_add]
        exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hv1_coord) (b 1)
      have hb1_mem : b 1 ∈ U := by
        rw [← NonUnitalSubalgebra.mem_toSubmodule, hspan_b1]
        exact Submodule.subset_span (Set.mem_singleton (b 1))
      have hsq : b 1 * b 1 ∈ Submodule.span K {b 1} := hspan_b1 ▸ U.mul_mem hb1_mem hb1_mem
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hsq
      have h10 : structureMatrix b 1 0 = 0 := by
        simpa [structureMatrix_apply, b.repr_self] using (congrArg (fun z ↦ b.repr z 0) hr).symm
      exact ⟨h10, hspan_b1⟩
    · by_cases hv1_coord : b.repr v 1 = 0
      · right; left
        have hspan_b0 : U.toSubmodule = Submodule.span K {b 0} := by
          rw [hspan_v, hv_eq, hv1_coord, zero_smul, add_zero]
          exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hv0_coord) (b 0)
        have hb0_mem : b 0 ∈ U := by
          rw [← NonUnitalSubalgebra.mem_toSubmodule, hspan_b0]
          exact Submodule.subset_span (Set.mem_singleton (b 0))
        have hsq : b 0 * b 0 ∈ Submodule.span K {b 0} := hspan_b0 ▸ U.mul_mem hb0_mem hb0_mem
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hsq
        have h01 : structureMatrix b 0 1 = 0 := by
          simpa [structureMatrix_apply, b.repr_self] using (congrArg (fun z ↦ b.repr z 1) hr).symm
        exact ⟨h01, hspan_b0⟩
      · left
        let lam : Kˣ := Units.mk0 ((b.repr v 0)⁻¹ * b.repr v 1)
          (mul_ne_zero (inv_ne_zero hv0_coord) hv1_coord)
        let w : A := b 0 + (lam : K) • b 1
        have hv_w : v = b.repr v 0 • w := by
          apply b.repr.injective; ext i; fin_cases i
          · simp [w, b.repr_self]
          · simp [w, lam, b.repr_self, mul_inv_cancel_left₀ hv0_coord]
        have hspan_w : U.toSubmodule = Submodule.span K {w} := by
          rw [hspan_v, hv_w]
          exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hv0_coord) w
        have hw_mem : w ∈ U := by
          rw [← NonUnitalSubalgebra.mem_toSubmodule, hspan_w]
          exact Submodule.subset_span (Set.mem_singleton w)
        have hsq : w * w ∈ Submodule.span K {w} := hspan_w ▸ U.mul_mem hw_mem hw_mem
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hsq
        have hr0 : r = structureMatrix b 0 0 + (lam : K) ^ 2 * structureMatrix b 1 0 := by
          simpa [w, fin2_mul_self_sloped b hb (lam : K), b.repr_self] using
            congrArg (fun z ↦ b.repr z 0) hr
        have hr1 : r * (lam : K) =
            structureMatrix b 0 1 + (lam : K) ^ 2 * structureMatrix b 1 1 := by
          simpa [w, fin2_mul_self_sloped b hb (lam : K), b.repr_self] using
            congrArg (fun z ↦ b.repr z 1) hr
        refine ⟨lam, ?_, hspan_w⟩; rw [hr0] at hr1; linear_combination hr1
  · rintro (⟨lam, hlam, hsub⟩ | ⟨h01, hsub⟩ | ⟨h10, hsub⟩)
    · have hEq : U = fin2SlopedSubalgebra b hb lam hlam :=
        NonUnitalSubalgebra.toSubmodule_injective
          (hsub.trans (toSubmodule_fin2SlopedSubalgebra b hb lam hlam).symm)
      exact hEq ▸ fin2SlopedSubalgebra_mem_nontrivialSubalgebras b hb lam hlam
    · have hEq : U = fin2FirstSubalgebra b h01 :=
        NonUnitalSubalgebra.toSubmodule_injective
          (hsub.trans (toSubmodule_fin2FirstSubalgebra b h01).symm)
      exact hEq ▸ fin2FirstSubalgebra_mem_nontrivialSubalgebras b h01
    · have hEq : U = fin2SecondSubalgebra b h10 :=
        NonUnitalSubalgebra.toSubmodule_injective
          (hsub.trans (toSubmodule_fin2SecondSubalgebra b h10).symm)
      exact hEq ▸ fin2SecondSubalgebra_mem_nontrivialSubalgebras b h10

/-- Complete classification of all non-unital subalgebras of any two-dimensional evolution algebra
`A` over a field `K` with natural basis `b : Module.Basis (Fin 2) K A`. -/
theorem subalgebra_fin2_iff (b : Module.Basis (Fin 2) K A) (hb : IsNaturalBasis b)
    (U : NonUnitalSubalgebra K A) :
    U = ⊥ ∨ U = ⊤ ∨
      (∃ lam : Kˣ,
          structureMatrix b 1 0 * (lam : K) ^ 3 - structureMatrix b 1 1 * (lam : K) ^ 2 +
              structureMatrix b 0 0 * (lam : K) - structureMatrix b 0 1 = 0 ∧
            U.toSubmodule = Submodule.span K {b 0 + (lam : K) • b 1}) ∨
        (structureMatrix b 0 1 = 0 ∧ U.toSubmodule = Submodule.span K {b 0}) ∨
        (structureMatrix b 1 0 = 0 ∧ U.toSubmodule = Submodule.span K {b 1}) := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · by_cases htop : U = ⊤
    · exact Or.inr (Or.inl htop)
    · exact Or.inr (Or.inr ((mem_nontrivialSubalgebras_fin2_iff b hb).mp ⟨hbot, htop⟩))

/-- Every non-unital subalgebra of a two-dimensional evolution algebra over a field admits a
natural basis. -/
theorem isEvolutionAlgebra_subalgebra_fin2 (b : Module.Basis (Fin 2) K A)
    (hb : IsNaturalBasis b) (U : NonUnitalSubalgebra K A) :
    IsEvolutionAlgebra K U := by
  have : Module.Finite K A := Module.Finite.of_basis b
  by_cases htop : U = ⊤
  · subst htop
    exact (top_subalgebra_isEvolutionAlgebra_iff (K := K)).mpr (IsEvolutionAlgebra.of_basis b hb)
  · have hsub_ne_top : U.toSubmodule ≠ ⊤ := fun h ↦
      htop (NonUnitalSubalgebra.toSubmodule_injective
        (h.trans (NonUnitalAlgebra.top_toSubmodule (R := K) (A := A)).symm))
    have hlt : Module.finrank K U.toSubmodule < 2 := by
      have := Submodule.finrank_lt hsub_ne_top
      rwa [Module.finrank_eq_card_basis b, Fintype.card_fin] at this
    have hfin : Module.Finite K U := Module.Finite.equiv U.toSubmoduleEquiv
    refine isEvolutionAlgebra_of_finrank_le_one K ?_ hfin
    rw [← U.toSubmoduleEquiv.finrank_eq]; omega

/-- In a two-dimensional perfect evolution algebra over a field, every nonzero subalgebra is
itself perfect. -/
theorem isPerfect_subalgebra_fin2_of_isPerfect (b : Module.Basis (Fin 2) K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    {U : NonUnitalSubalgebra K A} (hU : U ≠ ⊥) :
    NonAssocAlgebra.IsPerfect K U := by
  by_cases htop : U = ⊤
  · subst htop
    exact (top_subalgebra_isPerfect_iff (K := K)).mpr hperf
  · have hdimU : Module.finrank K U = 1 := finrank_nontrivial_fin2_eq_one b ⟨hU, htop⟩
    let u : U := ⟨oneDimIdempotent b hb hperf U hdimU, oneDimIdempotent_mem b hb hperf U hdimU⟩
    have hu_idem : u * u = u :=
      Subtype.ext (isNonzeroIdempotent_oneDimIdempotent b hb hperf U hdimU).2
    rw [NonAssocAlgebra.isPerfect_iff, eq_top_iff]
    rintro ⟨w, hw⟩ _
    have hw_span : w ∈ Submodule.span K {oneDimIdempotent b hb hperf U hdimU} := by
      rw [span_oneDimIdempotent]; exact hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw_span
    change r • u ∈ NonAssocAlgebra.squareSubmodule K U
    rw [← hu_idem, ← smul_mul_assoc]
    exact NonAssocAlgebra.mul_mem_squareSubmodule (r • u) u

/-- Specialization of the two-dimensional subalgebra classification to perfect evolution algebras:
proper nonzero subalgebras are automatically perfect and classified by the three families. -/
theorem mem_nontrivialSubalgebras_and_isPerfect_fin2_iff (b : Module.Basis (Fin 2) K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    {U : NonUnitalSubalgebra K A} :
    (U ∈ NonAssocAlgebra.nontrivialSubalgebras K A ∧ NonAssocAlgebra.IsPerfect K U) ↔
      (∃ lam : Kˣ,
          structureMatrix b 1 0 * (lam : K) ^ 3 - structureMatrix b 1 1 * (lam : K) ^ 2 +
              structureMatrix b 0 0 * (lam : K) - structureMatrix b 0 1 = 0 ∧
            U.toSubmodule = Submodule.span K {b 0 + (lam : K) • b 1}) ∨
        (structureMatrix b 0 1 = 0 ∧ U.toSubmodule = Submodule.span K {b 0}) ∨
        (structureMatrix b 1 0 = 0 ∧ U.toSubmodule = Submodule.span K {b 1}) := by
  rw [← mem_nontrivialSubalgebras_fin2_iff b hb]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, isPerfect_subalgebra_fin2_of_isPerfect b hb hperf h.1⟩⟩

private noncomputable def nontrivialSubalgebrasFin2EquivNonzeroIdempotents
    (b : Module.Basis (Fin 2) K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) :
    NonAssocAlgebra.nontrivialSubalgebras K A ≃ NonAssocAlgebra.nonzeroIdempotents A :=
  let e1 : NonAssocAlgebra.nontrivialSubalgebras K A ≃
      {U : NonUnitalSubalgebra K A //
        U ∈ NonAssocAlgebra.nontrivialSubalgebras K A ∧ Module.finrank K U = 1} :=
    { toFun := fun U ↦ ⟨U.1, U.2, finrank_nontrivial_fin2_eq_one b U.2⟩
      invFun := fun U ↦ ⟨U.1, U.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e3 : {x : Fin 2 → K // IsSistSolution b x} ≃ NonAssocAlgebra.nonzeroIdempotents A :=
    { toFun := fun x ↦ ⟨∑ i, x.1 i • b i,
        (isSistSolution_iff_isNonzeroIdempotent b hb hperf x.1).mp x.2⟩
      invFun := fun u ↦ ⟨fun i ↦ b.repr u.1 i,
        (isSistSolution_iff_isNonzeroIdempotent b hb hperf _).mpr <| by
          rw [b.sum_repr u.1]; exact u.2⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
        fin_cases i <;> simp [b.repr_self]
      right_inv := fun u ↦ Subtype.ext <| b.sum_repr u.1 }
  e1.trans ((sistSolutionsEquivNontrivialOneDimSubalgebras b hb hperf (by simp)).symm.trans e3)

/-- Every two-dimensional perfect evolution algebra over a field has finitely many proper nonzero
subalgebras. -/
theorem finite_nontrivialSubalgebras_fin2_of_isPerfect (b : Module.Basis (Fin 2) K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) :
    (NonAssocAlgebra.nontrivialSubalgebras K A).Finite := by
  have hfin : (NonAssocAlgebra.nonzeroIdempotents A).Finite := by
    refine (finite_idempotents_of_isPerfect b hb hperf).subset fun u hu ↦ ?_
    rw [NonAssocAlgebra.idempotents_eq_insert_zero_nonzeroIdempotents]
    exact Set.mem_insert_of_mem 0 hu
  have : Finite (NonAssocAlgebra.nonzeroIdempotents A) := hfin.to_subtype
  exact Set.finite_coe_iff.mp
    (Finite.of_equiv _ (nontrivialSubalgebrasFin2EquivNonzeroIdempotents b hb hperf).symm)

/-- Every two-dimensional perfect evolution algebra over a field has at most `3` proper nonzero
subalgebras. -/
theorem ncard_nontrivialSubalgebras_fin2_le_three_of_isPerfect (b : Module.Basis (Fin 2) K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) :
    (NonAssocAlgebra.nontrivialSubalgebras K A).ncard ≤ 3 := by
  have hfin := finite_idempotents_of_isPerfect b hb hperf
  have hfin_nz : (NonAssocAlgebra.nonzeroIdempotents A).Finite :=
    hfin.subset fun u hu ↦ by
      rw [NonAssocAlgebra.idempotents_eq_insert_zero_nonzeroIdempotents]
      exact Set.mem_insert_of_mem 0 hu
  have hcard_eq : (NonAssocAlgebra.nontrivialSubalgebras K A).ncard =
      (NonAssocAlgebra.nonzeroIdempotents A).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (nontrivialSubalgebrasFin2EquivNonzeroIdempotents b hb hperf)
  have hbound := ncard_idempotents_le_two_pow b hb hperf
  rw [Fintype.card_fin, NonAssocAlgebra.idempotents_eq_insert_zero_nonzeroIdempotents,
    Set.ncard_insert_of_notMem
      (fun h0 ↦ (NonAssocAlgebra.mem_nonzeroIdempotents_iff 0).mp h0 |>.1 rfl) hfin_nz] at hbound
  omega

end DimensionTwo
end Papers.arxiv_2503_07187
