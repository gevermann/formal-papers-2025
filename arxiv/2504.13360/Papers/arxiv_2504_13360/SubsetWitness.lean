module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Răzvan Diaconescu, "In between myth and
   reality: AI for math -- a case study in category theory", arXiv:2504.13360 (v1),
   https://arxiv.org/abs/2504.13360v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.MorphismProperty.InclusionSystem
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Non-Skeletal Subset Inclusion-System Witness for Pullbacks

This module constructs a universe-polymorphic non-vacuity and sharpness witness in the concrete
inclusion system of subsets of `ULift.{u} (Fin 4)` for Răzvan Diaconescu's inclusion-system
pullback theorem (`arXiv:2504.13360v1`). Specifically, for the cospan of subset inclusions
`S₁ = {up 0, up 1} ⟶ {up 0, up 1, up 2} ⟵ {up 1, up 2} = S₂`, there exists a limit pullback cone
`c₀` with isomorphic non-equal apex `P₀ = {up 3}` whose projections are not inclusions, alongside
the strictly unique inclusive limit pullback cone `c` whose apex is `P = {up 1}`.

## Main declarations
- `Papers.arxiv_2504_13360.setInclusionProperty`,
  `Papers.arxiv_2504_13360.setSurjectiveProperty`,
  `Papers.arxiv_2504_13360.isInclusionFactorization_setInclusion_setSurjective`: the canonical
  inclusion system of literal subset inclusions and surjective functions on the category of subsets
  of a type `U : Type u`.
- `Papers.arxiv_2504_13360.exists_noninclusive_pullbackCone_and_unique_inclusive`:
  universe-polymorphic witness showing that a pullback of abstract inclusions need not have
  abstract inclusions as projections unless one selects the unique inclusive pullback cone.
-/

public section

universe u

namespace Papers.arxiv_2504_13360

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MorphismProperty

section SubsetInclusionSystem

variable (U : Type u)

/-- Morphisms in the category of subsets of `U` that are literal subset inclusions
`(f.hom x).1 = x.1`. -/
def setInclusionProperty :
    MorphismProperty (InducedCategory (Type u) (fun S : Set U ↦ (S : Type u))) :=
  fun _ _ f ↦ ∀ x, (f.hom x).1 = x.1

/-- Membership characterization for `setInclusionProperty`. -/
@[simp]
theorem setInclusionProperty_iff
    {S T : InducedCategory (Type u) (fun S : Set U ↦ (S : Type u))} (f : S ⟶ T) :
    setInclusionProperty U f ↔ ∀ x, (f.hom x).1 = x.1 :=
  Iff.rfl

/-- Morphisms in the category of subsets of `U` whose underlying function is surjective. -/
def setSurjectiveProperty :
    MorphismProperty (InducedCategory (Type u) (fun S : Set U ↦ (S : Type u))) :=
  fun _ _ f ↦ Function.Surjective f.hom

/-- Membership characterization for `setSurjectiveProperty`. -/
@[simp]
theorem setSurjectiveProperty_iff
    {S T : InducedCategory (Type u) (fun S : Set U ↦ (S : Type u))} (f : S ⟶ T) :
    setSurjectiveProperty U f ↔ Function.Surjective f.hom :=
  Iff.rfl

private lemma induced_eqToHom_coe
    {S T : InducedCategory (Type u) (fun S : Set U ↦ (S : Type u))}
    (h : S = T) (x) : ((eqToHom h).hom x).1 = x.1 := by
  subst h
  rfl

/-- The literal subset inclusions and surjective maps form an inclusion system on the category of
subsets of `U`. -/
theorem isInclusionFactorization_setInclusion_setSurjective :
    IsInclusionFactorization (setInclusionProperty U) (setSurjectiveProperty U) := by
  refine
    { inc_mul :=
        { id_mem := fun _ _ ↦ rfl
          comp_mem := fun f g hf hg x ↦ by
            change (g.hom (f.hom x)).1 = x.1
            rw [hg (f.hom x), hf x] }
      surj_mul :=
        { id_mem := fun _ ↦ Function.surjective_id
          comp_mem := fun f g hf hg y ↦ by
            obtain ⟨z, hz⟩ := hg y
            obtain ⟨x, hx⟩ := hf z
            exact ⟨x, by change g.hom (f.hom x) = y; rw [hx, hz]⟩ }
      inc_subsingleton := fun hf hg ↦ by
        apply InducedCategory.hom_ext
        ext x
        exact (hf x).trans (hg x).symm
      inc_antisymm := fun {S T f g} hf hg ↦ Set.ext fun u ↦
        ⟨fun hu ↦ by
          have hmem : (f.hom ⟨u, hu⟩).1 = u := hf ⟨u, hu⟩
          exact hmem ▸ (f.hom ⟨u, hu⟩).2,
         fun hu ↦ by
          have hmem : (g.hom ⟨u, hu⟩).1 = u := hg ⟨u, hu⟩
          exact hmem ▸ (g.hom ⟨u, hu⟩).2⟩
      nonempty_mapFactorizationData := @fun S T f ↦ ?_
      factor_unique := fun {S T Z₁ Z₂ e₁ i₁ e₂ i₂} he₁ hi₁ he₂ hi₂ w ↦ ?_ }
  · let S' : Set U := S
    let Z : Set U := { u : U | ∃ x : S', (f.hom x).1 = u }
    refine
      ⟨{ Z := (Z : InducedCategory (Type u) (fun S : Set U ↦ (S : Type u)))
         i := InducedCategory.homMk (TypeCat.ofHom fun x ↦ ⟨(f.hom x).1, ⟨x, rfl⟩⟩)
         p := InducedCategory.homMk
           (TypeCat.ofHom fun z ↦ ⟨z.1, z.2.choose_spec ▸ (f.hom z.2.choose).2⟩)
         fac := by
           apply InducedCategory.hom_ext
           ext x
           rfl
         hi := fun ⟨u, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
         hp := fun _ ↦ rfl }⟩
  · have hZ : Z₁ = Z₂ := Set.ext fun u ↦ by
      constructor
      · intro hu
        obtain ⟨x, hx⟩ := he₁ ⟨u, hu⟩
        have hfx : ((e₁ ≫ i₁).hom x).1 = u := by
          change (i₁.hom (e₁.hom x)).1 = u
          rw [hi₁ (e₁.hom x), hx]
        have hcomp : (e₁ ≫ i₁).hom x = (e₂ ≫ i₂).hom x :=
          congrArg (fun k ↦ k.hom x) w
        have hval : ((e₁ ≫ i₁).hom x).1 = (i₂.hom (e₂.hom x)).1 :=
          congrArg Subtype.val hcomp
        rw [hi₂ (e₂.hom x)] at hval
        have hfx₂ : (e₂.hom x).1 = u := hval.symm.trans hfx
        exact hfx₂ ▸ (e₂.hom x).2
      · intro hu
        obtain ⟨x, hx⟩ := he₂ ⟨u, hu⟩
        have hfx : ((e₂ ≫ i₂).hom x).1 = u := by
          change (i₂.hom (e₂.hom x)).1 = u
          rw [hi₂ (e₂.hom x), hx]
        have hcomp : (e₁ ≫ i₁).hom x = (e₂ ≫ i₂).hom x :=
          congrArg (fun k ↦ k.hom x) w
        have hval : (i₁.hom (e₁.hom x)).1 = ((e₂ ≫ i₂).hom x).1 :=
          congrArg Subtype.val hcomp
        rw [hi₁ (e₁.hom x)] at hval
        have hfx₁ : (e₁.hom x).1 = u := hval.trans hfx
        exact hfx₁ ▸ (e₁.hom x).2
    refine ⟨hZ, ?_⟩
    apply InducedCategory.hom_ext
    ext x
    change ((e₁ ≫ eqToHom hZ).hom x).1 = (e₂.hom x).1
    rw [InducedCategory.comp_hom]
    change ((eqToHom hZ).hom (e₁.hom x)).1 = (e₂.hom x).1
    rw [induced_eqToHom_coe U hZ (e₁.hom x), ← hi₁ (e₁.hom x), ← hi₂ (e₂.hom x)]
    exact congrArg (fun k ↦ (k.hom x).1) w

end SubsetInclusionSystem

section NonVacuityWitness

private lemma fin4_up_inj {a b : Fin 4} (h : ULift.up.{u} a = ULift.up.{u} b) : a = b :=
  ULift.up.inj h

/-- Universe-polymorphic non-vacuity and sharpness witness in the subset inclusion system on
`ULift.{u} (Fin 4)`: for the inclusion cospan `S₁ = {up 0, up 1} ⟶ {up 0, up 1, up 2} ⟵
{up 1, up 2} = S₂`, there exists a non-inclusive limit pullback cone `c₀` with isomorphic
non-equal apex `P₀ = {up 3}`, alongside the strictly unique inclusive limit pullback cone `c`
whose apex is `P = {up 1}`. -/
theorem exists_noninclusive_pullbackCone_and_unique_inclusive :
    let U := ULift.{u} (Fin 4)
    let C := InducedCategory (Type u) (fun S : Set U ↦ (S : Type u))
    let I := setInclusionProperty U
    let E := setSurjectiveProperty U
    let S₁ : C := ({ULift.up 0, ULift.up 1} : Set U)
    let S₂ : C := ({ULift.up 1, ULift.up 2} : Set U)
    let R : C := ({ULift.up 0, ULift.up 1, ULift.up 2} : Set U)
    let P₀ : C := ({ULift.up 3} : Set U)
    let P : C := ({ULift.up 1} : Set U)
    IsInclusionFactorization I E ∧
      ∃ (i₁ : S₁ ⟶ R) (i₂ : S₂ ⟶ R),
        I i₁ ∧ I i₂ ∧ Nonempty (P₀ ≅ P) ∧ P₀ ≠ P ∧
        (∃ c₀ : PullbackCone i₁ i₂,
          c₀.pt = P₀ ∧ Nonempty (IsLimit c₀) ∧ ¬ I c₀.fst ∧ ¬ I c₀.snd) ∧
        (∃! c : PullbackCone i₁ i₂,
          Nonempty (IsLimit c) ∧ I c.fst ∧ I c.snd) ∧
        (∃ c : PullbackCone i₁ i₂,
          c.pt = P ∧ Nonempty (IsLimit c) ∧ I c.fst ∧ I c.snd) := by
  intro U C I E S₁ S₂ R P₀ P
  have hinc : IsInclusionFactorization I E :=
    isInclusionFactorization_setInclusion_setSurjective U
  let P' : Set U := {ULift.up 1}
  let i₁ : S₁ ⟶ R := InducedCategory.homMk
    (TypeCat.ofHom fun x ↦ ⟨x.1, by
      rcases x.2 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)⟩)
  let i₂ : S₂ ⟶ R := InducedCategory.homMk
    (TypeCat.ofHom fun x ↦ ⟨x.1, by
      rcases x.2 with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)⟩)
  have hi₁ : I i₁ := (setInclusionProperty_iff U i₁).mpr fun _ ↦ rfl
  have hi₂ : I i₂ := (setInclusionProperty_iff U i₂).mpr fun _ ↦ rfl
  let φ : P₀ ≅ P := InducedCategory.isoMk
    { hom := TypeCat.ofHom fun _ ↦ ⟨ULift.up 1, rfl⟩
      inv := TypeCat.ofHom fun _ ↦ ⟨ULift.up 3, rfl⟩
      hom_inv_id := by
        ext ⟨x, hx⟩
        have hx' : x = ULift.up 3 := hx
        subst hx'
        rfl
      inv_hom_id := by
        ext ⟨x, hx⟩
        have hx' : x = ULift.up 1 := hx
        subst hx'
        rfl }
  have hP_ne : P₀ ≠ P := fun h ↦ by
    have hmem : (ULift.up 3 : U) ∈ P' :=
      (congrArg (fun S : Set U ↦ (ULift.up 3 : U) ∈ S) h).mp rfl
    simp only [P', Set.mem_singleton_iff] at hmem
    have hfin := fin4_up_inj hmem
    cases hfin
  let f₀₁ : P₀ ⟶ S₁ := InducedCategory.homMk
    (TypeCat.ofHom fun _ ↦ ⟨ULift.up 1, Or.inr rfl⟩)
  let f₀₂ : P₀ ⟶ S₂ := InducedCategory.homMk
    (TypeCat.ofHom fun _ ↦ ⟨ULift.up 1, Or.inl rfl⟩)
  have hcomm₀ : f₀₁ ≫ i₁ = f₀₂ ≫ i₂ := by
    apply InducedCategory.hom_ext
    ext _
    rfl
  let c₀ : PullbackCone i₁ i₂ := PullbackCone.mk f₀₁ f₀₂ hcomm₀
  have hc₀_fst_val (s : PullbackCone i₁ i₂) (x : Set.Elem (s.pt : Set U)) :
      (s.fst.hom x).1 = (ULift.up 1 : U) := by
    have hcond : (s.fst ≫ i₁).hom x = (s.snd ≫ i₂).hom x :=
      congrArg (fun k : s.pt ⟶ R ↦ k.hom x) s.condition
    have hval : (s.fst.hom x).1 = (s.snd.hom x).1 := congrArg Subtype.val hcond
    rcases (s.fst.hom x).2 with h0 | h1
    · rcases (s.snd.hom x).2 with h1' | h2'
      · exact h0.trans (h0.symm.trans (hval.trans h1'))
      · exfalso
        have hfin : (0 : Fin 4) = 2 := fin4_up_inj (h0.symm.trans (hval.trans h2'))
        cases hfin
    · exact h1
  have hc₀_snd_val (s : PullbackCone i₁ i₂) (x : Set.Elem (s.pt : Set U)) :
      (s.snd.hom x).1 = (ULift.up 1 : U) := by
    have hcond : (s.fst ≫ i₁).hom x = (s.snd ≫ i₂).hom x :=
      congrArg (fun k : s.pt ⟶ R ↦ k.hom x) s.condition
    have hval : (s.fst.hom x).1 = (s.snd.hom x).1 := congrArg Subtype.val hcond
    exact hval.symm.trans (hc₀_fst_val s x)
  let hc₀ : IsLimit c₀ := PullbackCone.isLimitAux c₀
    (fun _ ↦ InducedCategory.homMk (TypeCat.ofHom fun _ ↦ ⟨ULift.up 3, rfl⟩))
    (fun s ↦ by
      apply InducedCategory.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      exact Subtype.ext (hc₀_fst_val s x).symm)
    (fun s ↦ by
      apply InducedCategory.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      exact Subtype.ext (hc₀_snd_val s x).symm)
    (fun s m _ ↦ by
      apply InducedCategory.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      have hx : (m.hom x).1 = ULift.up 3 := (m.hom x).2
      exact Subtype.ext hx)
  have hc₀_not_fst : ¬ I c₀.fst := fun h ↦ by
    have hval : (ULift.up 1 : U) = ULift.up 3 :=
      (setInclusionProperty_iff U c₀.fst).mp h ⟨ULift.up 3, rfl⟩
    have hfin := fin4_up_inj hval
    cases hfin
  have hc₀_not_snd : ¬ I c₀.snd := fun h ↦ by
    have hval : (ULift.up 1 : U) = ULift.up 3 :=
      (setInclusionProperty_iff U c₀.snd).mp h ⟨ULift.up 3, rfl⟩
    have hfin := fin4_up_inj hval
    cases hfin
  let f₁ : P ⟶ S₁ := InducedCategory.homMk
    (TypeCat.ofHom fun x ↦ ⟨x.1, Or.inr x.2⟩)
  let f₂ : P ⟶ S₂ := InducedCategory.homMk
    (TypeCat.ofHom fun x ↦ ⟨x.1, Or.inl x.2⟩)
  have hcomm : f₁ ≫ i₁ = f₂ ≫ i₂ := by
    apply InducedCategory.hom_ext
    ext _
    rfl
  let c : PullbackCone i₁ i₂ := PullbackCone.mk f₁ f₂ hcomm
  have hc : IsLimit c := PullbackCone.isLimitAux c
    (fun _ ↦ InducedCategory.homMk (TypeCat.ofHom fun _ ↦ ⟨ULift.up 1, rfl⟩))
    (fun s ↦ by
      apply InducedCategory.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      exact Subtype.ext (hc₀_fst_val s x).symm)
    (fun s ↦ by
      apply InducedCategory.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      exact Subtype.ext (hc₀_snd_val s x).symm)
    (fun s m _ ↦ by
      apply InducedCategory.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      have hx : (m.hom x).1 = ULift.up 1 := (m.hom x).2
      exact Subtype.ext hx)
  have hc_fst : I c.fst := (setInclusionProperty_iff U c.fst).mpr fun _ ↦ rfl
  have hc_snd : I c.snd := (setInclusionProperty_iff U c.snd).mpr fun _ ↦ rfl
  exact ⟨hinc, i₁, i₂, hi₁, hi₂, ⟨φ⟩, hP_ne,
    ⟨c₀, rfl, ⟨hc₀⟩, hc₀_not_fst, hc₀_not_snd⟩,
    ⟨c, ⟨⟨hc⟩, hc_fst, hc_snd⟩, fun c' ⟨⟨hc'⟩, hc'_fst, hc'_snd⟩ ↦ by
      let u : c'.pt ⟶ c.pt := PullbackCone.IsLimit.lift hc c'.fst c'.snd c'.condition
      let v : c.pt ⟶ c'.pt := PullbackCone.IsLimit.lift hc' c.fst c.snd c.condition
      have hu_mem : I u :=
        IsInclusionFactorization.inc_of_comp_inc I E hc_fst
          ((PullbackCone.IsLimit.lift_fst hc c'.fst c'.snd c'.condition).symm ▸ hc'_fst)
      have hv_mem : I v :=
        IsInclusionFactorization.inc_of_comp_inc I E hc'_snd
          ((PullbackCone.IsLimit.lift_snd hc' c.fst c.snd c.condition).symm ▸ hc_snd)
      have hpt : c'.pt = c.pt :=
        IsInclusionFactorization.inc_antisymm (inc := I) (surj := E) hu_mem hv_mem
      have hu_eq : u = eqToHom hpt :=
        IsInclusionFactorization.inc_subsingleton (inc := I) (surj := E)
          hu_mem (IsInclusionFactorization.inc_eqToHom I E hpt)
      have hfst : eqToHom hpt ≫ c.fst = c'.fst := by
        rw [← hu_eq]
        exact PullbackCone.IsLimit.lift_fst hc c'.fst c'.snd c'.condition
      have hsnd : eqToHom hpt ≫ c.snd = c'.snd := by
        rw [← hu_eq]
        exact PullbackCone.IsLimit.lift_snd hc c'.fst c'.snd c'.condition
      rcases c' with ⟨P₁, π₁⟩
      rcases c with ⟨P₂, π₂⟩
      dsimp only at hpt
      subst hpt
      simp only [eqToHom_refl, id_comp] at hfst hsnd
      congr 1
      refine NatTrans.ext (funext fun j ↦ ?_)
      rcases j with _ | (_ | _)
      · have hw₁ := ({ pt := P₁, π := π₁ } : PullbackCone i₁ i₂).w WalkingCospan.Hom.inl
        have hw₂ := ({ pt := P₁, π := π₂ } : PullbackCone i₁ i₂).w WalkingCospan.Hom.inl
        simpa [PullbackCone.π_app_left] using
          hw₁.symm.trans ((congrArg (· ≫ i₁) hfst.symm).trans hw₂)
      · exact hfst.symm
      · exact hsnd.symm⟩,
    ⟨c, rfl, ⟨hc⟩, hc_fst, hc_snd⟩⟩

end NonVacuityWitness

end Papers.arxiv_2504_13360
