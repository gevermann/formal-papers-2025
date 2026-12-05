module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor H. Fernandes, Jörg Koppitz, Tiwadee
   Musunthia, "Presentations for monoids of endomorphisms of a star graph", arXiv:2501.00222,
   https://arxiv.org/abs/2501.00222v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00222.Generators

/-!
# Presentations of `End S_3`, `swEnd S_3`, and `wEnd S_3`

Explicit finite monoid presentations for `(starGraph (0 : Fin 3)).endMonoid`,
`(starGraph (0 : Fin 3)).strongWeakEndMonoid`, and `(starGraph (0 : Fin 3)).weakEndMonoid`,
following V. H. Fernandes, J. Koppitz, and T. Musunthia (`arXiv:2501.00222v1`, Section 3,
lines 657–680).

## Main declarations

- `Papers.arxiv_2501_00222.starEndGenThree`
- `Papers.arxiv_2501_00222.starEndRelThree`
- `Papers.arxiv_2501_00222.isPresentation_starGraph_endMonoid_three`
- `Papers.arxiv_2501_00222.starSWEndGenThree`
- `Papers.arxiv_2501_00222.starSWEndRelThree`
- `Papers.arxiv_2501_00222.isPresentation_starGraph_strongWeakEndMonoid_three`
- `Papers.arxiv_2501_00222.starWEndGenThree`
- `Papers.arxiv_2501_00222.starWEndRelThree`
- `Papers.arxiv_2501_00222.isPresentation_starGraph_weakEndMonoid_three`

## Source correspondence

`main.tex` (`arXiv:2501.00222v1`):
- Section 3 (`\label{presentations}`, lines 657–680): explicit presentations of `End S_3`,
  `swEnd S_3`, and `wEnd S_3`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2501_00222

open scoped Papers.arxiv_2501_00222

/-! ### 1. Presentation of `End S_3` -/

section EndThree

/-- Generating family `(a₀, z)` of `(starGraph (0 : Fin 3)).endMonoid`. -/
def starEndGenThree : Fin 2 → (starGraph (0 : Fin 3)).endMonoid
  | 0 => ⟨starGenA 3 le_rfl, starTZero_le_starGraph_endMonoid (by omega)
            (starGenA_mem_starTZero _)⟩
  | 1 => ⟨starGenZ 3 le_rfl, starGenZ_mem_endMonoid _⟩

@[simp, grind =] theorem starEndGenThree_zero :
    starEndGenThree 0 = ⟨starGenA 3 le_rfl, starTZero_le_starGraph_endMonoid (by omega)
      (starGenA_mem_starTZero _)⟩ := rfl

@[simp, grind =] theorem starEndGenThree_one :
    starEndGenThree 1 = ⟨starGenZ 3 le_rfl, starGenZ_mem_endMonoid _⟩ := rfl

/-- Defining relations `a₀² = 1`, `a₀z = z`, `z³ = z` for `(starGraph (0 : Fin 3)).endMonoid`. -/
def starEndRelThree : FreeMonoid (Fin 2) → FreeMonoid (Fin 2) → Prop :=
  fun u v ↦
    (u = FreeMonoid.of 0 ^ 2 ∧ v = 1) ∨
    (u = FreeMonoid.of 0 * FreeMonoid.of 1 ∧ v = FreeMonoid.of 1) ∨
    (u = FreeMonoid.of 1 ^ 3 ∧ v = FreeMonoid.of 1)

private lemma starEndRelThree_holds {u v : FreeMonoid (Fin 2)} (huv : starEndRelThree u v) :
    FreeMonoid.lift starEndGenThree u = FreeMonoid.lift starEndGenThree v := by
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (refine Subtype.ext (endOp_ext fun x ↦ ?_); fin_cases x <;> decide)

/-- Explicit presentation `⟨a₀, z | a₀² = 1, a₀z = z, z³ = z⟩` of
`(starGraph (0 : Fin 3)).endMonoid` (Section 3, line 660). -/
theorem isPresentation_starGraph_endMonoid_three :
    Monoid.IsPresentation starEndGenThree starEndRelThree := by
  classical
  let a : FreeMonoid (Fin 2) := FreeMonoid.of 0
  let z : FreeMonoid (Fin 2) := FreeMonoid.of 1
  let C := conGen starEndRelThree
  have ha2 : C (a ^ 2) 1 := ConGen.Rel.of _ _ (Or.inl ⟨rfl, rfl⟩)
  have haz : C (a * z) z := ConGen.Rel.of _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hz3 : C (z ^ 3) z := ConGen.Rel.of _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let WList : List (FreeMonoid (Fin 2)) := [1, a, z, z * a, z ^ 2, z ^ 2 * a]
  let W : Finset (FreeMonoid (Fin 2)) := WList.toFinset
  have hmemW : ∀ u ∈ WList, u ∈ W := fun u hu ↦ List.mem_toFinset.mpr hu
  have h1W : (1 : FreeMonoid (Fin 2)) ∈ W := hmemW 1 (by simp [WList])
  have hmul : ∀ w ∈ W, ∀ x : Fin 2, ∃ w' ∈ W, C (w * FreeMonoid.of x) w' := by
    intro w hw x
    have hwL : w ∈ WList := List.mem_toFinset.mp hw
    simp only [WList, List.mem_cons, List.not_mem_nil, or_false] at hwL
    rcases hwL with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact ⟨a, hmemW _ (by simp [WList]), C.refl a⟩
    · exact ⟨z, hmemW _ (by simp [WList]), C.refl z⟩
    · refine ⟨1, hmemW _ (by simp [WList]), ?_⟩
      rw [← sq]; exact ha2
    · exact ⟨z, hmemW _ (by simp [WList]), haz⟩
    · exact ⟨z * a, hmemW _ (by simp [WList]), C.refl _⟩
    · refine ⟨z ^ 2, hmemW _ (by simp [WList]), ?_⟩
      rw [← sq]; exact C.refl (z ^ 2)
    · refine ⟨z, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc, ← sq]; simpa using C.mul (C.refl z) ha2
    · refine ⟨z ^ 2, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]; exact C.mul (C.refl z) haz
    · exact ⟨z ^ 2 * a, hmemW _ (by simp [WList]), C.refl _⟩
    · refine ⟨z, hmemW _ (by simp [WList]), ?_⟩
      rw [← pow_succ]; exact hz3
    · refine ⟨z ^ 2, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc, ← sq]; simpa using C.mul (C.refl (z ^ 2)) ha2
    · refine ⟨z, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]
      refine (C.mul (C.refl (z ^ 2)) haz).trans ?_
      rw [← pow_succ]; exact hz3
  have hgen : Submonoid.closure (Set.range starEndGenThree) = ⊤ := by
    rw [Submonoid.eq_top_iff']; intro α
    have hend_eq : (starGraph (0 : Fin 3)).endMonoid =
        (starGraph (⟨0, by omega⟩ : Fin 3)).endMonoid := rfl
    have hmem : α.1 ∈ Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl,
        starGenE 3 le_rfl, starGenZ 3 le_rfl} : Set (Function.End (Fin 3))ᵐᵒᵖ) := by
      rw [closure_starGraph_endMonoid_gens le_rfl, ← hend_eq]; exact α.2
    have hcl : Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl,
        starGenE 3 le_rfl, starGenZ 3 le_rfl} : Set (Function.End (Fin 3))ᵐᵒᵖ) ≤
        (starGraph (0 : Fin 3)).endMonoid := by
      rw [closure_starGraph_endMonoid_gens le_rfl, ← hend_eq]
    have hrec : ∀ x (hx : x ∈ Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl,
        starGenE 3 le_rfl, starGenZ 3 le_rfl} : Set (Function.End (Fin 3))ᵐᵒᵖ)),
        (⟨x, hcl hx⟩ : (starGraph (0 : Fin 3)).endMonoid) ∈
          Submonoid.closure (Set.range starEndGenThree) := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl | rfl
        · exact Submonoid.subset_closure ⟨0, rfl⟩
        · have hsub : (⟨starGenB 3 le_rfl, hcl (Submonoid.subset_closure (by simp))⟩ :
              (starGraph (0 : Fin 3)).endMonoid) = starEndGenThree 0 :=
            Subtype.ext starGenB_three
          rw [hsub]; exact Submonoid.subset_closure ⟨0, rfl⟩
        · have hsub : (⟨starGenE 3 le_rfl, hcl (Submonoid.subset_closure (by simp))⟩ :
              (starGraph (0 : Fin 3)).endMonoid) = starEndGenThree 1 ^ 2 :=
            Subtype.ext starGenE_three
          have hz_mem : starEndGenThree 1 ∈ Set.range starEndGenThree := ⟨1, rfl⟩
          rw [hsub]; exact Submonoid.pow_mem _ (Submonoid.subset_closure hz_mem) 2
        · exact Submonoid.subset_closure ⟨1, rfl⟩
      | one => exact Submonoid.one_mem _
      | mul u v _ _ ihu ihv => exact Submonoid.mul_mem _ ihu ihv
    exact hrec α.1 hmem
  have hcardW : W.card ≤ Fintype.card (starGraph (0 : Fin 3)).endMonoid := by
    have hcard6 : Fintype.card (starGraph (0 : Fin 3)).endMonoid = 6 :=
      card_starGraph_endMonoid (n := 3) (by omega)
    rw [hcard6]
    exact (List.toFinset_card_le WList).trans (by decide)
  exact (Monoid.isPresentation_of_card_le hgen
    (fun _ _ huv ↦ starEndRelThree_holds huv)
    (Monoid.forall_exists_mem_conGen_of_one_mem_of_mul h1W hmul) hcardW).1

end EndThree

/-! ### 2. Presentation of `swEnd S_3` -/

section SWEndThree

/-- Generating family `(a₀, z, z₀)` of `(starGraph (0 : Fin 3)).strongWeakEndMonoid`. -/
def starSWEndGenThree : Fin 3 → (starGraph (0 : Fin 3)).strongWeakEndMonoid
  | 0 => ⟨starGenA 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
            (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩
  | 1 => ⟨starGenZ 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
            (starGenZ_mem_endMonoid _)⟩
  | 2 => ⟨starGenZ0 3 le_rfl, starGenZ0_mem_strongWeakEndMonoid _⟩

@[simp, grind =] theorem starSWEndGenThree_zero :
    starSWEndGenThree 0 = ⟨starGenA 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
      (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩ := rfl

@[simp, grind =] theorem starSWEndGenThree_one :
    starSWEndGenThree 1 = ⟨starGenZ 3 le_rfl, starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
      (starGenZ_mem_endMonoid _)⟩ := rfl

@[simp, grind =] theorem starSWEndGenThree_two :
    starSWEndGenThree 2 = ⟨starGenZ0 3 le_rfl, starGenZ0_mem_strongWeakEndMonoid _⟩ := rfl

/-- Defining relations for `(starGraph (0 : Fin 3)).strongWeakEndMonoid` on `{a₀, z, z₀}`
(Section 3, line 666). -/
def starSWEndRelThree : FreeMonoid (Fin 3) → FreeMonoid (Fin 3) → Prop :=
  fun u v ↦
    (u = FreeMonoid.of 0 ^ 2 ∧ v = 1) ∨
    (u = FreeMonoid.of 0 * FreeMonoid.of 1 ∧ v = FreeMonoid.of 1) ∨
    (u = FreeMonoid.of 1 ^ 3 ∧ v = FreeMonoid.of 1) ∨
    (u = FreeMonoid.of 0 * FreeMonoid.of 2 ∧ v = FreeMonoid.of 2) ∨
    (u = FreeMonoid.of 1 * FreeMonoid.of 2 ∧ v = FreeMonoid.of 2) ∨
    (u = FreeMonoid.of 2 ^ 2 ∧ v = FreeMonoid.of 2) ∨
    (u = FreeMonoid.of 2 * FreeMonoid.of 0 ∧ v = FreeMonoid.of 2) ∨
    (u = FreeMonoid.of 2 * FreeMonoid.of 1 ^ 2 ∧ v = FreeMonoid.of 2)

private lemma starSWEndRelThree_holds {u v : FreeMonoid (Fin 3)} (huv : starSWEndRelThree u v) :
    FreeMonoid.lift starSWEndGenThree u = FreeMonoid.lift starSWEndGenThree v := by
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (refine Subtype.ext (endOp_ext fun x ↦ ?_); fin_cases x <;> decide)

/-- Explicit presentation
`⟨a₀, z, z₀ | a₀² = 1, a₀z = z, z³ = z, a₀z₀ = zz₀ = z₀² = z₀a₀ = z₀z² = z₀⟩`
of `(starGraph (0 : Fin 3)).strongWeakEndMonoid` (Section 3, line 666). -/
theorem isPresentation_starGraph_strongWeakEndMonoid_three :
    Monoid.IsPresentation starSWEndGenThree starSWEndRelThree := by
  classical
  let a : FreeMonoid (Fin 3) := FreeMonoid.of 0
  let z : FreeMonoid (Fin 3) := FreeMonoid.of 1
  let z₀ : FreeMonoid (Fin 3) := FreeMonoid.of 2
  let C := conGen starSWEndRelThree
  have ha2 : C (a ^ 2) 1 := ConGen.Rel.of _ _ (Or.inl ⟨rfl, rfl⟩)
  have haz : C (a * z) z := ConGen.Rel.of _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hz3 : C (z ^ 3) z := ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have haz0 : C (a * z₀) z₀ := ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hzz0 : C (z * z₀) z₀ :=
    ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have hz02 : C (z₀ ^ 2) z₀ :=
    ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  have hz0a : C (z₀ * a) z₀ :=
    ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  have hz0z2 : C (z₀ * z ^ 2) z₀ :=
    ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))
  let WList : List (FreeMonoid (Fin 3)) :=
    [1, a, z, z * a, z ^ 2, z ^ 2 * a, z₀, z₀ * z, z₀ * z * a]
  let W : Finset (FreeMonoid (Fin 3)) := WList.toFinset
  have hmemW : ∀ u ∈ WList, u ∈ W := fun u hu ↦ List.mem_toFinset.mpr hu
  have h1W : (1 : FreeMonoid (Fin 3)) ∈ W := hmemW 1 (by simp [WList])
  have hmul : ∀ w ∈ W, ∀ x : Fin 3, ∃ w' ∈ W, C (w * FreeMonoid.of x) w' := by
    intro w hw x
    have hwL : w ∈ WList := List.mem_toFinset.mp hw
    simp only [WList, List.mem_cons, List.not_mem_nil, or_false] at hwL
    rcases hwL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨a, hmemW _ (by simp [WList]), C.refl a⟩
    · exact ⟨z, hmemW _ (by simp [WList]), C.refl z⟩
    · exact ⟨z₀, hmemW _ (by simp [WList]), C.refl z₀⟩
    · refine ⟨1, hmemW _ (by simp [WList]), ?_⟩
      rw [← sq]; exact ha2
    · exact ⟨z, hmemW _ (by simp [WList]), haz⟩
    · exact ⟨z₀, hmemW _ (by simp [WList]), haz0⟩
    · exact ⟨z * a, hmemW _ (by simp [WList]), C.refl _⟩
    · refine ⟨z ^ 2, hmemW _ (by simp [WList]), ?_⟩
      rw [← sq]; exact C.refl (z ^ 2)
    · exact ⟨z₀, hmemW _ (by simp [WList]), hzz0⟩
    · refine ⟨z, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc, ← sq]; simpa using C.mul (C.refl z) ha2
    · refine ⟨z ^ 2, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]; exact C.mul (C.refl z) haz
    · refine ⟨z₀, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]; exact (C.mul (C.refl z) haz0).trans hzz0
    · exact ⟨z ^ 2 * a, hmemW _ (by simp [WList]), C.refl _⟩
    · refine ⟨z, hmemW _ (by simp [WList]), ?_⟩
      rw [← pow_succ]; exact hz3
    · refine ⟨z₀, hmemW _ (by simp [WList]), ?_⟩
      rw [sq, mul_assoc]; exact (C.mul (C.refl z) hzz0).trans hzz0
    · refine ⟨z ^ 2, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc, ← sq]; simpa using C.mul (C.refl (z ^ 2)) ha2
    · refine ⟨z, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]
      refine (C.mul (C.refl (z ^ 2)) haz).trans ?_
      rw [← pow_succ]; exact hz3
    · refine ⟨z₀, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]
      exact (C.mul (C.refl (z ^ 2)) haz0).trans
        (by rw [sq, mul_assoc]; exact (C.mul (C.refl z) hzz0).trans hzz0)
    · exact ⟨z₀, hmemW _ (by simp [WList]), hz0a⟩
    · exact ⟨z₀ * z, hmemW _ (by simp [WList]), C.refl _⟩
    · refine ⟨z₀, hmemW _ (by simp [WList]), ?_⟩
      rw [← sq]; exact hz02
    · exact ⟨z₀ * z * a, hmemW _ (by simp [WList]), C.refl _⟩
    · refine ⟨z₀, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc, ← sq]; exact hz0z2
    · refine ⟨z₀, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]
      refine (C.mul (C.refl z₀) hzz0).trans ?_
      rw [← sq]; exact hz02
    · refine ⟨z₀ * z, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc, ← sq]; simpa using C.mul (C.refl (z₀ * z)) ha2
    · refine ⟨z₀, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]
      refine (C.mul (C.refl (z₀ * z)) haz).trans ?_
      rw [mul_assoc, ← sq]; exact hz0z2
    · refine ⟨z₀, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]
      refine (C.mul (C.refl (z₀ * z)) haz0).trans ?_
      rw [mul_assoc]
      refine (C.mul (C.refl z₀) hzz0).trans ?_
      rw [← sq]; exact hz02
  have hgen : Submonoid.closure (Set.range starSWEndGenThree) = ⊤ := by
    rw [Submonoid.eq_top_iff']; intro α
    have hsw_eq : (starGraph (0 : Fin 3)).strongWeakEndMonoid =
        (starGraph (⟨0, by omega⟩ : Fin 3)).strongWeakEndMonoid := rfl
    have hmem : α.1 ∈ Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl,
        starGenE 3 le_rfl, starGenZ 3 le_rfl, starGenZ0 3 le_rfl} :
        Set (Function.End (Fin 3))ᵐᵒᵖ) := by
      rw [closure_starGraph_strongWeakEndMonoid_gens le_rfl, ← hsw_eq]; exact α.2
    have hcl : Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl,
        starGenE 3 le_rfl, starGenZ 3 le_rfl, starGenZ0 3 le_rfl} :
        Set (Function.End (Fin 3))ᵐᵒᵖ) ≤
        (starGraph (0 : Fin 3)).strongWeakEndMonoid := by
      rw [closure_starGraph_strongWeakEndMonoid_gens le_rfl, ← hsw_eq]
    have hrec : ∀ x (hx : x ∈ Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl,
        starGenE 3 le_rfl, starGenZ 3 le_rfl, starGenZ0 3 le_rfl} :
        Set (Function.End (Fin 3))ᵐᵒᵖ)),
        (⟨x, hcl hx⟩ : (starGraph (0 : Fin 3)).strongWeakEndMonoid) ∈
          Submonoid.closure (Set.range starSWEndGenThree) := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact Submonoid.subset_closure ⟨0, rfl⟩
        · have hsub : (⟨starGenB 3 le_rfl, hcl (Submonoid.subset_closure (by simp))⟩ :
              (starGraph (0 : Fin 3)).strongWeakEndMonoid) = starSWEndGenThree 0 :=
            Subtype.ext starGenB_three
          rw [hsub]; exact Submonoid.subset_closure ⟨0, rfl⟩
        · have hsub : (⟨starGenE 3 le_rfl, hcl (Submonoid.subset_closure (by simp))⟩ :
              (starGraph (0 : Fin 3)).strongWeakEndMonoid) = starSWEndGenThree 1 ^ 2 :=
            Subtype.ext starGenE_three
          have hz_mem : starSWEndGenThree 1 ∈ Set.range starSWEndGenThree := ⟨1, rfl⟩
          rw [hsub]; exact Submonoid.pow_mem _ (Submonoid.subset_closure hz_mem) 2
        · exact Submonoid.subset_closure ⟨1, rfl⟩
        · exact Submonoid.subset_closure ⟨2, rfl⟩
      | one => exact Submonoid.one_mem _
      | mul u v _ _ ihu ihv => exact Submonoid.mul_mem _ ihu ihv
    exact hrec α.1 hmem
  have hcardW : W.card ≤ Fintype.card (starGraph (0 : Fin 3)).strongWeakEndMonoid := by
    have hcard9 : Fintype.card (starGraph (0 : Fin 3)).strongWeakEndMonoid = 9 :=
      card_starGraph_strongWeakEndMonoid (n := 3) (by omega)
    rw [hcard9]
    exact (List.toFinset_card_le WList).trans (by decide)
  exact (Monoid.isPresentation_of_card_le hgen
    (fun _ _ huv ↦ starSWEndRelThree_holds huv)
    (Monoid.forall_exists_mem_conGen_of_one_mem_of_mul h1W hmul) hcardW).1

end SWEndThree

/-! ### 3. Presentation of `wEnd S_3` -/

section WEndThree

/-- Generating family `(a₀, c₀, z)` of `(starGraph (0 : Fin 3)).weakEndMonoid`. -/
def starWEndGenThree : Fin 3 → (starGraph (0 : Fin 3)).weakEndMonoid
  | 0 => ⟨starGenA 3 le_rfl, endMonoid_le_weakEndMonoid _
            (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩
  | 1 => ⟨starGenC 3 le_rfl, starPTZero_le_starGraph_weakEndMonoid (by omega)
            (starGenC_mem_starPTZero _)⟩
  | 2 => ⟨starGenZ 3 le_rfl, endMonoid_le_weakEndMonoid _ (starGenZ_mem_endMonoid _)⟩

@[simp, grind =] theorem starWEndGenThree_zero :
    starWEndGenThree 0 = ⟨starGenA 3 le_rfl, endMonoid_le_weakEndMonoid _
      (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero _))⟩ := rfl

@[simp, grind =] theorem starWEndGenThree_one :
    starWEndGenThree 1 = ⟨starGenC 3 le_rfl, starPTZero_le_starGraph_weakEndMonoid (by omega)
      (starGenC_mem_starPTZero _)⟩ := rfl

@[simp, grind =] theorem starWEndGenThree_two :
    starWEndGenThree 2 = ⟨starGenZ 3 le_rfl, endMonoid_le_weakEndMonoid _
      (starGenZ_mem_endMonoid _)⟩ := rfl

/-- Defining relations for `(starGraph (0 : Fin 3)).weakEndMonoid` on `{a₀, c₀, z}`
(Section 3, line 673). -/
def starWEndRelThree : FreeMonoid (Fin 3) → FreeMonoid (Fin 3) → Prop :=
  fun u v ↦
    (u = FreeMonoid.of 0 ^ 2 ∧ v = 1) ∨
    (u = FreeMonoid.of 0 * FreeMonoid.of 2 ∧ v = FreeMonoid.of 2) ∨
    (u = FreeMonoid.of 2 ^ 3 ∧ v = FreeMonoid.of 2) ∨
    (u = FreeMonoid.of 1 ^ 2 ∧ v = FreeMonoid.of 1) ∨
    (u = (FreeMonoid.of 1 * FreeMonoid.of 0) ^ 2 ∧
      v = FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 1) ∨
    (u = (FreeMonoid.of 0 * FreeMonoid.of 1) ^ 2 ∧
      v = FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 1) ∨
    (u = FreeMonoid.of 2 ^ 2 * FreeMonoid.of 1 ∧
      v = FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 1) ∨
    (u = FreeMonoid.of 1 * FreeMonoid.of 2 ^ 2 ∧ v = FreeMonoid.of 1 * FreeMonoid.of 0) ∨
    (u = FreeMonoid.of 2 ^ 2 * FreeMonoid.of 0 * FreeMonoid.of 1 ∧
      v = FreeMonoid.of 2 ^ 2 * FreeMonoid.of 0) ∨
    (u = FreeMonoid.of 2 ^ 2 * FreeMonoid.of 1 ∧ v = FreeMonoid.of 2 * FreeMonoid.of 1)

private lemma starWEndRelThree_holds {u v : FreeMonoid (Fin 3)} (huv : starWEndRelThree u v) :
    FreeMonoid.lift starWEndGenThree u = FreeMonoid.lift starWEndGenThree v := by
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (refine Subtype.ext (endOp_ext fun x ↦ ?_); fin_cases x <;> decide)

/-- Explicit presentation
`⟨a₀, c₀, z | a₀² = 1, a₀z = z, z³ = z, c₀² = c₀, (c₀a₀)² = (a₀c₀)² = c₀a₀c₀,
z²c₀ = c₀a₀c₀, c₀z² = c₀a₀, z²a₀c₀ = z²a₀, z²c₀ = zc₀⟩`
of `(starGraph (0 : Fin 3)).weakEndMonoid` (Section 3, line 673). -/
theorem isPresentation_starGraph_weakEndMonoid_three :
    Monoid.IsPresentation starWEndGenThree starWEndRelThree := by
  classical
  let a : FreeMonoid (Fin 3) := FreeMonoid.of 0
  let c : FreeMonoid (Fin 3) := FreeMonoid.of 1
  let z : FreeMonoid (Fin 3) := FreeMonoid.of 2
  let C := conGen starWEndRelThree
  have ha2 : C (a ^ 2) 1 := ConGen.Rel.of _ _ (Or.inl ⟨rfl, rfl⟩)
  have haz : C (a * z) z := ConGen.Rel.of _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hz3 : C (z ^ 3) z := ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hc2 : C (c ^ 2) c := ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hcaca : C ((c * a) ^ 2) (c * a * c) :=
    ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have hacac : C ((a * c) ^ 2) (c * a * c) :=
    ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  have hz2c_cac : C (z ^ 2 * c) (c * a * c) :=
    ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  have hcz2 : C (c * z ^ 2) (c * a) :=
    ConGen.Rel.of _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  have hz2ac : C (z ^ 2 * a * c) (z ^ 2 * a) :=
    ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl⟩)))))))))
  have hz2c_zc : C (z ^ 2 * c) (z * c) :=
    ConGen.Rel.of _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨rfl, rfl⟩)))))))))
  have hzc_cac : C (z * c) (c * a * c) := hz2c_zc.symm.trans hz2c_cac
  have hzac : C (z * a * c) (z * a) := by
    have h1 : C (z * a * c) (z ^ 3 * a * c) :=
      C.mul (C.mul hz3.symm (C.refl a)) (C.refl c)
    have h2 : z ^ 3 * a * c = z * (z ^ 2 * a * c) := by
      rw [pow_succ', mul_assoc, mul_assoc, mul_assoc]
    have h3 : C (z * (z ^ 2 * a * c)) (z * (z ^ 2 * a)) := C.mul (C.refl z) hz2ac
    have h4 : z * (z ^ 2 * a) = z ^ 3 * a := by
      rw [← mul_assoc, ← pow_succ']
    rw [h2] at h1
    refine (h1.trans h3).trans ?_
    rw [h4]
    exact C.mul hz3 (C.refl a)
  have hczc : C (c * z * c) (c * a * c) := by
    rw [mul_assoc]
    refine (C.mul (C.refl c) hzc_cac).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← sq]
    exact C.mul (C.mul hc2 (C.refl a)) (C.refl c)
  have hmul_a : ∀ u : FreeMonoid (Fin 3), C (u * a * a) u := fun u ↦ by
    rw [mul_assoc, ← sq]; simpa using C.mul (C.refl u) ha2
  let WList : List (FreeMonoid (Fin 3)) :=
    [1, a, c, a * c, c * a, a * c * a, z ^ 2, z ^ 2 * a, c * a * c,
     z, z * a, c * z, c * z * a, a * c * z, a * c * z * a, c * a * c * z, c * a * c * z * a]
  let W : Finset (FreeMonoid (Fin 3)) := WList.toFinset
  have hmemW : ∀ u ∈ WList, u ∈ W := fun u hu ↦ List.mem_toFinset.mpr hu
  have h1W : (1 : FreeMonoid (Fin 3)) ∈ W := hmemW 1 (by simp [WList])
  have hmul : ∀ w ∈ W, ∀ x : Fin 3, ∃ w' ∈ W, C (w * FreeMonoid.of x) w' := by
    intro w hw x
    have hwL : w ∈ WList := List.mem_toFinset.mp hw
    simp only [WList, List.mem_cons, List.not_mem_nil, or_false] at hwL
    rcases hwL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨a, hmemW _ (by simp [WList]), C.refl a⟩
    · exact ⟨c, hmemW _ (by simp [WList]), C.refl c⟩
    · exact ⟨z, hmemW _ (by simp [WList]), C.refl z⟩
    · refine ⟨1, hmemW _ (by simp [WList]), ?_⟩
      rw [← sq]; exact ha2
    · exact ⟨a * c, hmemW _ (by simp [WList]), C.refl _⟩
    · exact ⟨z, hmemW _ (by simp [WList]), haz⟩
    · exact ⟨c * a, hmemW _ (by simp [WList]), C.refl _⟩
    · refine ⟨c, hmemW _ (by simp [WList]), ?_⟩
      rw [← sq]; exact hc2
    · exact ⟨c * z, hmemW _ (by simp [WList]), C.refl _⟩
    · exact ⟨a * c * a, hmemW _ (by simp [WList]), C.refl _⟩
    · refine ⟨a * c, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc, ← sq]; exact C.mul (C.refl a) hc2
    · exact ⟨a * c * z, hmemW _ (by simp [WList]), C.refl _⟩
    · exact ⟨c, hmemW _ (by simp [WList]), hmul_a c⟩
    · exact ⟨c * a * c, hmemW _ (by simp [WList]), C.refl _⟩
    · refine ⟨c * z, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]; exact C.mul (C.refl c) haz
    · exact ⟨a * c, hmemW _ (by simp [WList]), hmul_a (a * c)⟩
    · refine ⟨c * a * c, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc (a * c), ← sq]; exact hacac
    · refine ⟨a * c * z, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]; exact C.mul (C.refl (a * c)) haz
    · exact ⟨z ^ 2 * a, hmemW _ (by simp [WList]), C.refl _⟩
    · exact ⟨c * a * c, hmemW _ (by simp [WList]), hz2c_cac⟩
    · refine ⟨z, hmemW _ (by simp [WList]), ?_⟩
      rw [← pow_succ]; exact hz3
    · exact ⟨z ^ 2, hmemW _ (by simp [WList]), hmul_a (z ^ 2)⟩
    · exact ⟨z ^ 2 * a, hmemW _ (by simp [WList]), hz2ac⟩
    · refine ⟨z, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]
      refine (C.mul (C.refl (z ^ 2)) haz).trans ?_
      rw [← pow_succ]; exact hz3
    · refine ⟨c * a * c, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc (c * a), ← sq]; exact hcaca
    · refine ⟨c * a * c, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc, ← sq]; exact C.mul (C.refl (c * a)) hc2
    · exact ⟨c * a * c * z, hmemW _ (by simp [WList]), C.refl _⟩
    · exact ⟨z * a, hmemW _ (by simp [WList]), C.refl _⟩
    · exact ⟨c * a * c, hmemW _ (by simp [WList]), hzc_cac⟩
    · refine ⟨z ^ 2, hmemW _ (by simp [WList]), ?_⟩
      rw [← sq]; exact C.refl (z ^ 2)
    · exact ⟨z, hmemW _ (by simp [WList]), hmul_a z⟩
    · exact ⟨z * a, hmemW _ (by simp [WList]), hzac⟩
    · refine ⟨z ^ 2, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]; exact C.mul (C.refl z) haz
    · exact ⟨c * z * a, hmemW _ (by simp [WList]), C.refl _⟩
    · exact ⟨c * a * c, hmemW _ (by simp [WList]), hczc⟩
    · refine ⟨c * a, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc, ← sq]; exact hcz2
    · exact ⟨c * z, hmemW _ (by simp [WList]), hmul_a (c * z)⟩
    · refine ⟨c * z * a, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc c z a, mul_assoc c (z * a) c]; exact C.mul (C.refl c) hzac
    · refine ⟨c * a, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc (c * z) a z]
      exact (C.mul (C.refl (c * z)) haz).trans (by rw [mul_assoc, ← sq]; exact hcz2)
    · exact ⟨a * c * z * a, hmemW _ (by simp [WList]), C.refl _⟩
    · refine ⟨c * a * c, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]
      refine (C.mul (C.refl a) hczc).trans ?_
      rw [← mul_assoc a (c * a) c, ← mul_assoc a c a, mul_assoc (a * c), ← sq]; exact hacac
    · refine ⟨a * c * a, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc a c z, mul_assoc a (c * z) z, mul_assoc a c a]
      exact C.mul (C.refl a) (by rw [mul_assoc c z z, ← sq]; exact hcz2)
    · exact ⟨a * c * z, hmemW _ (by simp [WList]), hmul_a (a * c * z)⟩
    · refine ⟨a * c * z * a, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc (a * c) z a, mul_assoc (a * c) (z * a) c]; exact C.mul (C.refl (a * c)) hzac
    · refine ⟨a * c * a, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc (a * c * z) a z]
      refine (C.mul (C.refl (a * c * z)) haz).trans ?_
      rw [mul_assoc a c z, mul_assoc a (c * z) z, mul_assoc a c a]
      exact C.mul (C.refl a) (by rw [mul_assoc c z z, ← sq]; exact hcz2)
    · exact ⟨c * a * c * z * a, hmemW _ (by simp [WList]), C.refl _⟩
    · refine ⟨c * a * c, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc]
      refine (C.mul (C.refl (c * a)) hczc).trans ?_
      rw [← mul_assoc (c * a) (c * a) c, ← sq]
      refine (C.mul hcaca (C.refl c)).trans ?_
      rw [mul_assoc (c * a), ← sq]; exact C.mul (C.refl (c * a)) hc2
    · refine ⟨c * a * c, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc, ← sq]
      refine (C.mul (C.refl (c * a)) hcz2).trans ?_
      rw [← sq]; exact hcaca
    · exact ⟨c * a * c * z, hmemW _ (by simp [WList]), hmul_a (c * a * c * z)⟩
    · refine ⟨c * a * c * z * a, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc (c * a * c) z a, mul_assoc (c * a * c) (z * a) c]
      exact C.mul (C.refl (c * a * c)) hzac
    · refine ⟨c * a * c, hmemW _ (by simp [WList]), ?_⟩
      rw [mul_assoc (c * a * c * z)]
      refine (C.mul (C.refl (c * a * c * z)) haz).trans ?_
      rw [mul_assoc, ← sq]
      refine (C.mul (C.refl (c * a)) hcz2).trans ?_
      rw [← sq]; exact hcaca
  have hgen : Submonoid.closure (Set.range starWEndGenThree) = ⊤ := by
    rw [Submonoid.eq_top_iff']; intro α
    have hw_eq : (starGraph (0 : Fin 3)).weakEndMonoid =
        (starGraph (⟨0, by omega⟩ : Fin 3)).weakEndMonoid := rfl
    have hmem : α.1 ∈ Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl,
        starGenE 3 le_rfl, starGenC 3 le_rfl, starGenZ 3 le_rfl} :
        Set (Function.End (Fin 3))ᵐᵒᵖ) := by
      rw [closure_starGraph_weakEndMonoid_gens le_rfl, ← hw_eq]; exact α.2
    have hcl : Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl,
        starGenE 3 le_rfl, starGenC 3 le_rfl, starGenZ 3 le_rfl} :
        Set (Function.End (Fin 3))ᵐᵒᵖ) ≤
        (starGraph (0 : Fin 3)).weakEndMonoid := by
      rw [closure_starGraph_weakEndMonoid_gens le_rfl, ← hw_eq]
    have hrec : ∀ x (hx : x ∈ Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl,
        starGenE 3 le_rfl, starGenC 3 le_rfl, starGenZ 3 le_rfl} :
        Set (Function.End (Fin 3))ᵐᵒᵖ)),
        (⟨x, hcl hx⟩ : (starGraph (0 : Fin 3)).weakEndMonoid) ∈
          Submonoid.closure (Set.range starWEndGenThree) := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact Submonoid.subset_closure ⟨0, rfl⟩
        · have hsub : (⟨starGenB 3 le_rfl, hcl (Submonoid.subset_closure (by simp))⟩ :
              (starGraph (0 : Fin 3)).weakEndMonoid) = starWEndGenThree 0 :=
            Subtype.ext starGenB_three
          rw [hsub]; exact Submonoid.subset_closure ⟨0, rfl⟩
        · have hsub : (⟨starGenE 3 le_rfl, hcl (Submonoid.subset_closure (by simp))⟩ :
              (starGraph (0 : Fin 3)).weakEndMonoid) = starWEndGenThree 2 ^ 2 :=
            Subtype.ext starGenE_three
          have hz_mem : starWEndGenThree 2 ∈ Set.range starWEndGenThree := ⟨2, rfl⟩
          rw [hsub]; exact Submonoid.pow_mem _ (Submonoid.subset_closure hz_mem) 2
        · exact Submonoid.subset_closure ⟨1, rfl⟩
        · exact Submonoid.subset_closure ⟨2, rfl⟩
      | one => exact Submonoid.one_mem _
      | mul u v _ _ ihu ihv => exact Submonoid.mul_mem _ ihu ihv
    exact hrec α.1 hmem
  have hcardW : W.card ≤ Fintype.card (starGraph (0 : Fin 3)).weakEndMonoid := by
    have hcard17 : Fintype.card (starGraph (0 : Fin 3)).weakEndMonoid = 17 :=
      card_starGraph_weakEndMonoid (n := 3) (by omega)
    rw [hcard17]
    exact (List.toFinset_card_le WList).trans (by decide)
  exact (Monoid.isPresentation_of_card_le hgen
    (fun _ _ huv ↦ starWEndRelThree_holds huv)
    (Monoid.forall_exists_mem_conGen_of_one_mem_of_mul h1W hmul) hcardW).1

end WEndThree

end Papers.arxiv_2501_00222
