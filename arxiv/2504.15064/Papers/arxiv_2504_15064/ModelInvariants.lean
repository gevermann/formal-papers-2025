module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Bouzid Mosbahi, "Matrix
   Representations of Derivations for Low-Dimensional Mock-Lie Algebras", arXiv:2504.15064,
   https://arxiv.org/abs/2504.15064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15064.Models

open scoped NonUnitalAlgEquiv

/-!
# Isomorphism Invariants and Distinctness of Table 1 Mock-Lie Algebras

Computes `Module.finrank` of the annihilator submodule `NonAssocAlg.annihilatorSubmodule` and the
product submodule `NonAssocAlg.mulSubmodule F ⊤ ⊤` for the non-abelian Table 1 Mock-Lie algebras,
and proves that all isomorphism types in Table 1 within each dimension `≤ 4` are pairwise
non-isomorphic over any field `F`.

## Main declarations

- `Papers.arxiv_2504_15064.finrank_annihilator_algA12AddA01`, `finrank_annihilator_algA13`,
  `finrank_annihilator_algA12AddA01Sq`, `finrank_annihilator_algA13AddA01`,
  `finrank_annihilator_algA12AddA12`, `finrank_annihilator_algA14`,
  `finrank_annihilator_algA24`: annihilator dimensions.
- `Papers.arxiv_2504_15064.finrank_mulSubmodule_algA13AddA01`,
  `finrank_mulSubmodule_algA12AddA12`, `finrank_mulSubmodule_algA14`: product dimensions.
- `Papers.arxiv_2504_15064.not_equiv_algA12AddA01_algA13`, ...,
  `not_equiv_algA12AddA12_algA14`: pairwise non-isomorphism of all Table 1 types.

## Source correspondence

- `main.tex`: Table 1 (`main.tex:243-263`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15064

section InvariantsAndDistinctness

variable (F : Type*) [Field F]

private lemma mem_ann_a12AddA01_iff {x : AlgA12AddA01 F} :
    x ∈ NonAssocAlg.annihilatorSubmodule F (AlgA12AddA01 F) ↔ x.val 0 = 0 := by
  rw [(isMockLieAlg_algA12AddA01 F).1.mem_annihilatorSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
  · have h0 := congrArg (fun z : AlgA12AddA01 F ↦ z.val 1) (h (stdBasis F (a12AddA01Mul F) 0))
    simpa using h0
  · ext i; fin_cases i <;> simp [h]

/-- `Module.finrank` of the annihilator of `AlgA12AddA01 F` is `2`. -/
theorem finrank_annihilator_algA12AddA01 :
    Module.finrank F (NonAssocAlg.annihilatorSubmodule F (AlgA12AddA01 F)) = 2 := by
  let e : NonAssocAlg.annihilatorSubmodule F (AlgA12AddA01 F) ≃ₗ[F] (Fin 2 → F) :=
    { toFun := fun x i ↦ match i with | 0 => x.1.val 1 | 1 => x.1.val 2
      invFun := fun v ↦ ⟨⟨fun i ↦ match i with | 0 => 0 | 1 => v 0 | 2 => v 1⟩,
        (mem_ann_a12AddA01_iff F).mpr rfl⟩
      left_inv := fun x ↦ Subtype.ext <| LinearMap.BilinAlg.ext <| funext fun i ↦ by
        have hx := (mem_ann_a12AddA01_iff F).mp x.2
        fin_cases i <;> simp [hx]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

private lemma mem_ann_a13_iff {x : AlgA13 F} :
    x ∈ NonAssocAlg.annihilatorSubmodule F (AlgA13 F) ↔ x.val 0 = 0 ∧ x.val 2 = 0 := by
  rw [(isMockLieAlg_algA13 F).1.mem_annihilatorSubmodule_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h2⟩ y ↦ ?_⟩
  · have h0 := congrArg (fun z : AlgA13 F ↦ z.val 1) (h (stdBasis F (a13Mul F) 0))
    simpa using h0
  · have h2 := congrArg (fun z : AlgA13 F ↦ z.val 1) (h (stdBasis F (a13Mul F) 2))
    simpa using h2
  · ext i; fin_cases i <;> simp [h0, h2]

/-- `Module.finrank` of the annihilator of `AlgA13 F` is `1`. -/
theorem finrank_annihilator_algA13 :
    Module.finrank F (NonAssocAlg.annihilatorSubmodule F (AlgA13 F)) = 1 := by
  let e : NonAssocAlg.annihilatorSubmodule F (AlgA13 F) ≃ₗ[F] (Fin 1 → F) :=
    { toFun := fun x _ ↦ x.1.val 1
      invFun := fun v ↦ ⟨⟨fun i ↦ match i with | 0 => 0 | 1 => v 0 | 2 => 0⟩,
        (mem_ann_a13_iff F).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext <| LinearMap.BilinAlg.ext <| funext fun i ↦ by
        have hx := (mem_ann_a13_iff F).mp x.2
        fin_cases i <;> simp [hx.1, hx.2]
      right_inv := fun v ↦ by ext i; fin_cases i; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

private lemma mem_ann_a12AddA01Sq_iff {x : AlgA12AddA01Sq F} :
    x ∈ NonAssocAlg.annihilatorSubmodule F (AlgA12AddA01Sq F) ↔ x.val 0 = 0 := by
  rw [(isMockLieAlg_algA12AddA01Sq F).1.mem_annihilatorSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
  · have h0 := congrArg (fun z : AlgA12AddA01Sq F ↦ z.val 1) (h (stdBasis F (a12AddA01SqMul F) 0))
    simpa using h0
  · ext i; fin_cases i <;> simp [h]

/-- `Module.finrank` of the annihilator of `AlgA12AddA01Sq F` is `3`. -/
theorem finrank_annihilator_algA12AddA01Sq :
    Module.finrank F (NonAssocAlg.annihilatorSubmodule F (AlgA12AddA01Sq F)) = 3 := by
  let e : NonAssocAlg.annihilatorSubmodule F (AlgA12AddA01Sq F) ≃ₗ[F] (Fin 3 → F) :=
    { toFun := fun x i ↦ match i with | 0 => x.1.val 1 | 1 => x.1.val 2 | 2 => x.1.val 3
      invFun := fun v ↦ ⟨⟨fun i ↦ match i with | 0 => 0 | 1 => v 0 | 2 => v 1 | 3 => v 2⟩,
        (mem_ann_a12AddA01Sq_iff F).mpr rfl⟩
      left_inv := fun x ↦ Subtype.ext <| LinearMap.BilinAlg.ext <| funext fun i ↦ by
        have hx := (mem_ann_a12AddA01Sq_iff F).mp x.2
        fin_cases i <;> simp [hx]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

private lemma finrank_annihilator_of_coord_zero_two
    {mul : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] (Fin 4 → F)}
    (hann : ∀ x : LinearMap.BilinAlg mul,
      x ∈ NonAssocAlg.annihilatorSubmodule F (LinearMap.BilinAlg mul) ↔
        x.val 0 = 0 ∧ x.val 2 = 0) :
    Module.finrank F (NonAssocAlg.annihilatorSubmodule F (LinearMap.BilinAlg mul)) = 2 := by
  let e : NonAssocAlg.annihilatorSubmodule F (LinearMap.BilinAlg mul) ≃ₗ[F] (Fin 2 → F) :=
    { toFun := fun x i ↦ match i with | 0 => x.1.val 1 | 1 => x.1.val 3
      invFun := fun v ↦ ⟨⟨fun i ↦ match i with | 0 => 0 | 1 => v 0 | 2 => 0 | 3 => v 1⟩,
        (hann _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext <| LinearMap.BilinAlg.ext <| funext fun i ↦ by
        have hx := (hann x.1).mp x.2
        fin_cases i <;> simp [hx.1, hx.2]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

private lemma mem_ann_a13AddA01_iff {x : AlgA13AddA01 F} :
    x ∈ NonAssocAlg.annihilatorSubmodule F (AlgA13AddA01 F) ↔ x.val 0 = 0 ∧ x.val 2 = 0 := by
  rw [(isMockLieAlg_algA13AddA01 F).1.mem_annihilatorSubmodule_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h2⟩ y ↦ ?_⟩
  · have h0 := congrArg (fun z : AlgA13AddA01 F ↦ z.val 1) (h (stdBasis F (a13AddA01Mul F) 0))
    simpa using h0
  · have h2 := congrArg (fun z : AlgA13AddA01 F ↦ z.val 1) (h (stdBasis F (a13AddA01Mul F) 2))
    simpa using h2
  · ext i; fin_cases i <;> simp [h0, h2]

/-- `Module.finrank` of the annihilator of `AlgA13AddA01 F` is `2`. -/
theorem finrank_annihilator_algA13AddA01 :
    Module.finrank F (NonAssocAlg.annihilatorSubmodule F (AlgA13AddA01 F)) = 2 :=
  finrank_annihilator_of_coord_zero_two F fun _ ↦ mem_ann_a13AddA01_iff F

private lemma mem_ann_a12AddA12_iff {x : AlgA12AddA12 F} :
    x ∈ NonAssocAlg.annihilatorSubmodule F (AlgA12AddA12 F) ↔ x.val 0 = 0 ∧ x.val 2 = 0 := by
  rw [(isMockLieAlg_algA12AddA12 F).1.mem_annihilatorSubmodule_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h2⟩ y ↦ ?_⟩
  · have h0 := congrArg (fun z : AlgA12AddA12 F ↦ z.val 1) (h (stdBasis F (a12AddA12Mul F) 0))
    simpa using h0
  · have h2 := congrArg (fun z : AlgA12AddA12 F ↦ z.val 3) (h (stdBasis F (a12AddA12Mul F) 2))
    simpa using h2
  · ext i; fin_cases i <;> simp [h0, h2]

/-- `Module.finrank` of the annihilator of `AlgA12AddA12 F` is `2`. -/
theorem finrank_annihilator_algA12AddA12 :
    Module.finrank F (NonAssocAlg.annihilatorSubmodule F (AlgA12AddA12 F)) = 2 :=
  finrank_annihilator_of_coord_zero_two F fun _ ↦ mem_ann_a12AddA12_iff F

private lemma mem_ann_a14_iff {x : AlgA14 F} :
    x ∈ NonAssocAlg.annihilatorSubmodule F (AlgA14 F) ↔ x.val 0 = 0 ∧ x.val 2 = 0 := by
  rw [(isMockLieAlg_algA14 F).1.mem_annihilatorSubmodule_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h2⟩ y ↦ ?_⟩
  · have h0 := congrArg (fun z : AlgA14 F ↦ z.val 1) (h (stdBasis F (a14Mul F) 0))
    simpa using h0
  · have h2 := congrArg (fun z : AlgA14 F ↦ z.val 3) (h (stdBasis F (a14Mul F) 0))
    simpa using h2
  · ext i; fin_cases i <;> simp [h0, h2]

/-- `Module.finrank` of the annihilator of `AlgA14 F` is `2`. -/
theorem finrank_annihilator_algA14 :
    Module.finrank F (NonAssocAlg.annihilatorSubmodule F (AlgA14 F)) = 2 :=
  finrank_annihilator_of_coord_zero_two F fun _ ↦ mem_ann_a14_iff F

private lemma mem_ann_a24_iff {x : AlgA24 F} :
    x ∈ NonAssocAlg.annihilatorSubmodule F (AlgA24 F) ↔
      x.val 0 = 0 ∧ x.val 2 = 0 ∧ x.val 3 = 0 := by
  rw [(isMockLieAlg_algA24 F).1.mem_annihilatorSubmodule_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h2, h3⟩ y ↦ ?_⟩
  · have h0 := congrArg (fun z : AlgA24 F ↦ z.val 1) (h (stdBasis F (a24Mul F) 0))
    simpa using h0
  · have h2 := congrArg (fun z : AlgA24 F ↦ z.val 1) (h (stdBasis F (a24Mul F) 3))
    simpa using h2
  · have h3 := congrArg (fun z : AlgA24 F ↦ z.val 1) (h (stdBasis F (a24Mul F) 2))
    simpa using h3
  · ext i; fin_cases i <;> simp [h0, h2, h3]

/-- `Module.finrank` of the annihilator of `AlgA24 F` is `1`. -/
theorem finrank_annihilator_algA24 :
    Module.finrank F (NonAssocAlg.annihilatorSubmodule F (AlgA24 F)) = 1 := by
  let e : NonAssocAlg.annihilatorSubmodule F (AlgA24 F) ≃ₗ[F] (Fin 1 → F) :=
    { toFun := fun x _ ↦ x.1.val 1
      invFun := fun v ↦ ⟨⟨fun i ↦ match i with | 0 => 0 | 1 => v 0 | 2 => 0 | 3 => 0⟩,
        (mem_ann_a24_iff F).mpr ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext <| LinearMap.BilinAlg.ext <| funext fun i ↦ by
        have hx := (mem_ann_a24_iff F).mp x.2
        fin_cases i <;> simp [hx.1, hx.2.1, hx.2.2]
      right_inv := fun v ↦ by ext i; fin_cases i; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

/-- `Module.finrank` of the product submodule `L²` of `AlgA13AddA01 F` is `1`. -/
theorem finrank_mulSubmodule_algA13AddA01 :
    Module.finrank F (NonAssocAlg.mulSubmodule F (⊤ : Submodule F (AlgA13AddA01 F)) ⊤) = 1 := by
  have hsub : NonAssocAlg.mulSubmodule F (⊤ : Submodule F (AlgA13AddA01 F)) ⊤ =
      Submodule.span F {stdBasis F (a13AddA01Mul F) 1} := by
    refine le_antisymm ?_ ?_
    · rw [NonAssocAlg.mulSubmodule_le_iff]
      intro x _ y _
      rw [Submodule.mem_span_singleton]
      refine ⟨x.val 0 * y.val 0 + x.val 2 * y.val 2, ?_⟩
      ext i; fin_cases i <;> simp
    · rw [Submodule.span_singleton_le_iff_mem]
      have he1 : stdBasis F (a13AddA01Mul F) 0 * stdBasis F (a13AddA01Mul F) 0 =
          stdBasis F (a13AddA01Mul F) 1 := by
        ext i; fin_cases i <;> simp
      rw [← he1]
      exact NonAssocAlg.mul_mem_mulSubmodule trivial trivial
  rw [hsub]
  exact finrank_span_singleton (Module.Basis.ne_zero (stdBasis F (a13AddA01Mul F)) 1)

private lemma mulSubmodule_eq_ann_algA12AddA12 :
    NonAssocAlg.mulSubmodule F (⊤ : Submodule F (AlgA12AddA12 F)) ⊤ =
      NonAssocAlg.annihilatorSubmodule F (AlgA12AddA12 F) := by
  refine le_antisymm ?_ ?_
  · rw [NonAssocAlg.mulSubmodule_le_iff]
    intro x _ y _
    rw [mem_ann_a12AddA12_iff]
    exact ⟨by simp, by simp⟩
  · intro x hx
    rw [mem_ann_a12AddA12_iff] at hx
    have hdec : x = x.val 1 • (stdBasis F (a12AddA12Mul F) 0 * stdBasis F (a12AddA12Mul F) 0) +
        x.val 3 • (stdBasis F (a12AddA12Mul F) 2 * stdBasis F (a12AddA12Mul F) 2) := by
      ext i; fin_cases i <;> simp [hx.1, hx.2]
    rw [hdec]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (NonAssocAlg.mul_mem_mulSubmodule trivial trivial))
      (Submodule.smul_mem _ _ (NonAssocAlg.mul_mem_mulSubmodule trivial trivial))

/-- `Module.finrank` of the product submodule `L²` of `AlgA12AddA12 F` is `2`. -/
theorem finrank_mulSubmodule_algA12AddA12 :
    Module.finrank F (NonAssocAlg.mulSubmodule F (⊤ : Submodule F (AlgA12AddA12 F)) ⊤) = 2 := by
  rw [mulSubmodule_eq_ann_algA12AddA12 F, finrank_annihilator_algA12AddA12 F]

private lemma mulSubmodule_eq_ann_algA14 :
    NonAssocAlg.mulSubmodule F (⊤ : Submodule F (AlgA14 F)) ⊤ =
      NonAssocAlg.annihilatorSubmodule F (AlgA14 F) := by
  refine le_antisymm ?_ ?_
  · rw [NonAssocAlg.mulSubmodule_le_iff]
    intro x _ y _
    rw [mem_ann_a14_iff]
    exact ⟨by simp, by simp⟩
  · intro x hx
    rw [mem_ann_a14_iff] at hx
    have hdec : x = x.val 1 • (stdBasis F (a14Mul F) 0 * stdBasis F (a14Mul F) 0) +
        x.val 3 • (stdBasis F (a14Mul F) 0 * stdBasis F (a14Mul F) 2) := by
      ext i; fin_cases i <;> simp [hx.1, hx.2]
    rw [hdec]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (NonAssocAlg.mul_mem_mulSubmodule trivial trivial))
      (Submodule.smul_mem _ _ (NonAssocAlg.mul_mem_mulSubmodule trivial trivial))

/-- `Module.finrank` of the product submodule `L²` of `AlgA14 F` is `2`. -/
theorem finrank_mulSubmodule_algA14 :
    Module.finrank F (NonAssocAlg.mulSubmodule F (⊤ : Submodule F (AlgA14 F)) ⊤) = 2 := by
  rw [mulSubmodule_eq_ann_algA14 F, finrank_annihilator_algA14 F]

private lemma not_equiv_of_ann_finrank_ne {A B : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [NonUnitalNonAssocRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B]
    (h : Module.finrank F (NonAssocAlg.annihilatorSubmodule F A) ≠
      Module.finrank F (NonAssocAlg.annihilatorSubmodule F B)) :
    ¬ Nonempty (A ≃ₙₐ[F] B) := by
  rintro ⟨e⟩
  exact h (NonAssocAlg.finrank_annihilatorSubmodule_congr
    (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := F) e) (map_mul e))

private lemma not_equiv_of_mul_finrank_ne {A B : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [NonUnitalNonAssocRing B] [Module F B]
    (h : Module.finrank F (NonAssocAlg.mulSubmodule F (⊤ : Submodule F A) ⊤) ≠
      Module.finrank F (NonAssocAlg.mulSubmodule F (⊤ : Submodule F B) ⊤)) :
    ¬ Nonempty (A ≃ₙₐ[F] B) := by
  rintro ⟨e⟩
  exact h (NonAssocAlg.finrank_mulSubmodule_top_congr
    (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := F) e) (map_mul e))

/-- Over any field `F`, `AlgA12AddA01 F` and `AlgA13 F` are not isomorphic. -/
theorem not_equiv_algA12AddA01_algA13 : ¬ Nonempty (AlgA12AddA01 F ≃ₙₐ[F] AlgA13 F) :=
  not_equiv_of_ann_finrank_ne F (by
    rw [finrank_annihilator_algA12AddA01 F, finrank_annihilator_algA13 F]; decide)

/-- Over any field `F`, `AlgA12AddA01Sq F` and `AlgA13AddA01 F` are not isomorphic. -/
theorem not_equiv_algA12AddA01Sq_algA13AddA01 :
    ¬ Nonempty (AlgA12AddA01Sq F ≃ₙₐ[F] AlgA13AddA01 F) :=
  not_equiv_of_ann_finrank_ne F (by
    rw [finrank_annihilator_algA12AddA01Sq F, finrank_annihilator_algA13AddA01 F]; decide)

/-- Over any field `F`, `AlgA12AddA01Sq F` and `AlgA12AddA12 F` are not isomorphic. -/
theorem not_equiv_algA12AddA01Sq_algA12AddA12 :
    ¬ Nonempty (AlgA12AddA01Sq F ≃ₙₐ[F] AlgA12AddA12 F) :=
  not_equiv_of_ann_finrank_ne F (by
    rw [finrank_annihilator_algA12AddA01Sq F, finrank_annihilator_algA12AddA12 F]; decide)

/-- Over any field `F`, `AlgA12AddA01Sq F` and `AlgA14 F` are not isomorphic. -/
theorem not_equiv_algA12AddA01Sq_algA14 :
    ¬ Nonempty (AlgA12AddA01Sq F ≃ₙₐ[F] AlgA14 F) :=
  not_equiv_of_ann_finrank_ne F (by
    rw [finrank_annihilator_algA12AddA01Sq F, finrank_annihilator_algA14 F]; decide)

/-- Over any field `F`, `AlgA12AddA01Sq F` and `AlgA24 F` are not isomorphic. -/
theorem not_equiv_algA12AddA01Sq_algA24 :
    ¬ Nonempty (AlgA12AddA01Sq F ≃ₙₐ[F] AlgA24 F) :=
  not_equiv_of_ann_finrank_ne F (by
    rw [finrank_annihilator_algA12AddA01Sq F, finrank_annihilator_algA24 F]; decide)

/-- Over any field `F`, `AlgA13AddA01 F` and `AlgA12AddA12 F` are not isomorphic. -/
theorem not_equiv_algA13AddA01_algA12AddA12 :
    ¬ Nonempty (AlgA13AddA01 F ≃ₙₐ[F] AlgA12AddA12 F) :=
  not_equiv_of_mul_finrank_ne F (by
    rw [finrank_mulSubmodule_algA13AddA01 F, finrank_mulSubmodule_algA12AddA12 F]; decide)

/-- Over any field `F`, `AlgA13AddA01 F` and `AlgA14 F` are not isomorphic. -/
theorem not_equiv_algA13AddA01_algA14 :
    ¬ Nonempty (AlgA13AddA01 F ≃ₙₐ[F] AlgA14 F) :=
  not_equiv_of_mul_finrank_ne F (by
    rw [finrank_mulSubmodule_algA13AddA01 F, finrank_mulSubmodule_algA14 F]; decide)

/-- Over any field `F`, `AlgA13AddA01 F` and `AlgA24 F` are not isomorphic. -/
theorem not_equiv_algA13AddA01_algA24 :
    ¬ Nonempty (AlgA13AddA01 F ≃ₙₐ[F] AlgA24 F) :=
  not_equiv_of_ann_finrank_ne F (by
    rw [finrank_annihilator_algA13AddA01 F, finrank_annihilator_algA24 F]; decide)

/-- Over any field `F`, `AlgA12AddA12 F` and `AlgA24 F` are not isomorphic. -/
theorem not_equiv_algA12AddA12_algA24 :
    ¬ Nonempty (AlgA12AddA12 F ≃ₙₐ[F] AlgA24 F) :=
  not_equiv_of_ann_finrank_ne F (by
    rw [finrank_annihilator_algA12AddA12 F, finrank_annihilator_algA24 F]; decide)

/-- Over any field `F`, `AlgA14 F` and `AlgA24 F` are not isomorphic. -/
theorem not_equiv_algA14_algA24 :
    ¬ Nonempty (AlgA14 F ≃ₙₐ[F] AlgA24 F) :=
  not_equiv_of_ann_finrank_ne F (by
    rw [finrank_annihilator_algA14 F, finrank_annihilator_algA24 F]; decide)

/-- Over any field `F`, `AlgA12AddA12 F` and `AlgA14 F` are not isomorphic (every square-zero
element in `AlgA12AddA12 F` lies in the annihilator, whereas `e₃` in `AlgA14 F` does not). -/
theorem not_equiv_algA12AddA12_algA14 : ¬ Nonempty (AlgA12AddA12 F ≃ₙₐ[F] AlgA14 F) := by
  rintro ⟨e⟩
  let x : AlgA14 F := stdBasis F (a14Mul F) 2
  have hxsq : x * x = 0 := by ext i; fin_cases i <;> simp [x]
  have hy : e.symm x * e.symm x = 0 := by
    apply e.injective
    have hmul : e (e.symm x * e.symm x) = 0 := by
      rw [map_mul, e.apply_symm_apply, hxsq]
    exact hmul.trans (map_zero e).symm
  have h1 : (e.symm x).val 0 = 0 := by
    have hv := congrArg (fun z : AlgA12AddA12 F ↦ z.val 1) hy
    simp only [LinearMap.BilinAlg.mul_val, a12AddA12Mul_apply, LinearMap.BilinAlg.zero_val,
      Pi.zero_apply] at hv
    exact mul_self_eq_zero.mp hv
  have h3 : (e.symm x).val 2 = 0 := by
    have hv := congrArg (fun z : AlgA12AddA12 F ↦ z.val 3) hy
    simp only [LinearMap.BilinAlg.mul_val, a12AddA12Mul_apply, LinearMap.BilinAlg.zero_val,
      Pi.zero_apply] at hv
    exact mul_self_eq_zero.mp hv
  have hann : e.symm x ∈ NonAssocAlg.annihilatorSubmodule F (AlgA12AddA12 F) :=
    (mem_ann_a12AddA12_iff F).mpr ⟨h1, h3⟩
  have hprod : stdBasis F (a14Mul F) 0 * x = 0 := by
    have he := ((isMockLieAlg_algA12AddA12 F).1.mem_annihilatorSubmodule_iff.mp hann)
      (e.symm (stdBasis F (a14Mul F) 0))
    have hmap := congrArg e he
    simp only [map_mul, e.apply_symm_apply, map_zero] at hmap
    rwa [(isMockLieAlg_algA14 F).1.mul_comm] at hmap
  have hbad := congrArg (fun z : AlgA14 F ↦ z.val 3) hprod
  simp [x] at hbad

end InvariantsAndDistinctness

end Papers.arxiv_2504_15064
