module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selçuk Kayacan, "Presentations of Racks",
   arXiv:2502.08401 (v1), https://arxiv.org/abs/2502.08401. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.FreeRack
public import PaperLib.Algebra.Quandle.Subrack
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Presentations of Racks, Free Quandles, and Inner Automorphism Groups

Formalization of the group and rack presentation results, the conjugacy-class realization of free
quandles, the counterexamples and repaired theorem for conjugation subracks, and the presentation
of the inner automorphism group as the operator group from Selçuk Kayacan's *Presentations of Racks*
(`arXiv:2502.08401v1`).

## Main declarations

- `Papers.arxiv_2502_08401.groupRelatorsOfPairs`,
  `Papers.arxiv_2502_08401.freeRackToConjFreeGroup`,
  `Papers.arxiv_2502_08401.groupRelatorsOfRackRels`: conversion of relation pairs in free groups
  and free racks into free-group relators.
- `Papers.arxiv_2502_08401.envelGroupPresentedRackEquiv`,
  `Papers.arxiv_2502_08401.thm_env_finitePresentation`: isomorphism between the enveloping group
  of a presented rack and the presented group on the same generators and relators, together with the
  finite-presentation corollary.
- `Papers.arxiv_2502_08401.freeQuandleConjUnion`,
  `Papers.arxiv_2502_08401.freeQuandleEquivConjUnion`: realization of the free quandle on `A` as
  the conjugation subquandle of conjugates of `FreeGroup.of a` in `FreeGroup A`.
- `Papers.arxiv_2502_08401.counterexample_prop_inn_not_normal`,
  `Papers.arxiv_2502_08401.counterexample_prop_inn_kernel_ne_center`,
  `Papers.arxiv_2502_08401.conjToInnerAut`,
  `Papers.arxiv_2502_08401.prop_inn_repaired`: counterexamples to the unguarded statement on
  conjugation subracks in `Equiv.Perm (Fin 3)` and the repaired theorem under `G`-conjugation
  invariance and group generation.
- `Papers.arxiv_2502_08401.operatorRelators`,
  `Papers.arxiv_2502_08401.thm_innerAutSubgroup_iso_operatorGroup`: isomorphism between the
  operator group presentation and `Rack.innerAutSubgroup X` for any rack `X`.

## Axioms

Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_08401

open scoped Quandles

/-! ### Group and Rack Presentations -/

section Presentations

/-- Group relators `u * v⁻¹` associated to a set of word pairs `(u, v)` in `FreeGroup A`. -/
def groupRelatorsOfPairs {A : Type*} (pairs : Set (FreeGroup A × FreeGroup A)) :
    Set (FreeGroup A) :=
  {r | ∃ p ∈ pairs, r = p.1 * p.2⁻¹}

/-- Definitional unfolding of `groupRelatorsOfPairs`. -/
theorem groupRelatorsOfPairs_def {A : Type*} (pairs : Set (FreeGroup A × FreeGroup A)) :
    groupRelatorsOfPairs pairs = {r | ∃ p ∈ pairs, r = p.1 * p.2⁻¹} := by
  unfold groupRelatorsOfPairs
  rfl

/-- Membership characterization for `groupRelatorsOfPairs`. -/
@[simp]
theorem mem_groupRelatorsOfPairs {A : Type*} {pairs : Set (FreeGroup A × FreeGroup A)}
    {r : FreeGroup A} :
    r ∈ groupRelatorsOfPairs pairs ↔ ∃ p ∈ pairs, r = p.1 * p.2⁻¹ :=
  Iff.rfl

/-- Canonical shelf homomorphism `Rack.FreeRack A →◃ Quandle.Conj (FreeGroup A)` sending a
generator `Rack.FreeRack.of a` to `FreeGroup.of a`. -/
noncomputable def freeRackToConjFreeGroup (A : Type*) :
    Rack.FreeRack A →◃ Quandle.Conj (FreeGroup A) :=
  Rack.FreeRack.lift FreeGroup.of

/-- Definitional unfolding of `freeRackToConjFreeGroup`. -/
theorem freeRackToConjFreeGroup_def (A : Type*) :
    freeRackToConjFreeGroup A = Rack.FreeRack.lift FreeGroup.of := by
  unfold freeRackToConjFreeGroup
  rfl

/-- Action of `freeRackToConjFreeGroup A` on a generator `Rack.FreeRack.of a`. -/
theorem freeRackToConjFreeGroup_of {A : Type*} (a : A) :
    freeRackToConjFreeGroup A (Rack.FreeRack.of a) = FreeGroup.of a :=
  Rack.FreeRack.lift_of FreeGroup.of a

/-- Explicit conjugation formula for `freeRackToConjFreeGroup A` on `x : Rack.FreeRack A`. -/
@[simp]
theorem freeRackToConjFreeGroup_apply {A : Type*} (x : Rack.FreeRack A) :
    (freeRackToConjFreeGroup A x : FreeGroup A) = x.word * FreeGroup.of x.gen * x.word⁻¹ := by
  let ψ : Rack.FreeRack A →◃ Quandle.Conj (FreeGroup A) :=
    { toFun := fun z ↦ z.word * FreeGroup.of z.gen * z.word⁻¹
      map_act' := fun {z₁ z₂} ↦ by
        dsimp [Shelf.act, Quandle.Conj.quandle, MulAut.conj_apply]
        group }
  have h : freeRackToConjFreeGroup A = ψ := by
    refine Rack.FreeRack.hom_ext fun a ↦ ?_
    rw [freeRackToConjFreeGroup_of]
    change FreeGroup.of a = (1 : FreeGroup A) * FreeGroup.of a * (1 : FreeGroup A)⁻¹
    group
  exact DFunLike.congr_fun h x

/-- Free-group relators obtained by translating rack relation pairs in `Rack.FreeRack A` into
`FreeGroup A` via `freeRackToConjFreeGroup A`. -/
def groupRelatorsOfRackRels {A : Type*} (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) :
    Set (FreeGroup A) :=
  {r | ∃ p ∈ rels,
    r = (freeRackToConjFreeGroup A p.1 : FreeGroup A) *
      (freeRackToConjFreeGroup A p.2 : FreeGroup A)⁻¹}

/-- Definitional unfolding of `groupRelatorsOfRackRels`. -/
theorem groupRelatorsOfRackRels_def {A : Type*} (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) :
    groupRelatorsOfRackRels rels =
      {r | ∃ p ∈ rels,
        r = (freeRackToConjFreeGroup A p.1 : FreeGroup A) *
          (freeRackToConjFreeGroup A p.2 : FreeGroup A)⁻¹} := by
  unfold groupRelatorsOfRackRels
  rfl

/-- Membership characterization for `groupRelatorsOfRackRels`. -/
@[simp]
theorem mem_groupRelatorsOfRackRels {A : Type*} {rels : Set (Rack.FreeRack A × Rack.FreeRack A)}
    {r : FreeGroup A} :
    r ∈ groupRelatorsOfRackRels rels ↔
      ∃ p ∈ rels,
        r = (freeRackToConjFreeGroup A p.1 : FreeGroup A) *
          (freeRackToConjFreeGroup A p.2 : FreeGroup A)⁻¹ :=
  Iff.rfl

private theorem presentedGroup_lift_freeRack_eq {A : Type*}
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) (x : Rack.FreeRack A) :
    Rack.FreeRack.lift
        (fun a : A ↦
          (PresentedGroup.of a : Quandle.Conj (PresentedGroup (groupRelatorsOfRackRels rels))))
        x =
      PresentedGroup.mk (groupRelatorsOfRackRels rels) (freeRackToConjFreeGroup A x) := by
  let ψ : Rack.FreeRack A →◃ Quandle.Conj (PresentedGroup (groupRelatorsOfRackRels rels)) :=
    (Quandle.Conj.map (PresentedGroup.mk (groupRelatorsOfRackRels rels))).comp
      (freeRackToConjFreeGroup A)
  have h :
      Rack.FreeRack.lift
          (fun a : A ↦
            (PresentedGroup.of a : Quandle.Conj (PresentedGroup (groupRelatorsOfRackRels rels)))) =
        ψ := by
    refine Rack.FreeRack.hom_ext fun a ↦ ?_
    rw [Rack.FreeRack.lift_of]
    change PresentedGroup.of a =
      PresentedGroup.mk (groupRelatorsOfRackRels rels)
        (freeRackToConjFreeGroup A (Rack.FreeRack.of a))
    rw [freeRackToConjFreeGroup_of]
    rfl
  exact DFunLike.congr_fun h x

private theorem presentedGroup_of_respects_rackRels {A : Type*}
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) (p : Rack.FreeRack A × Rack.FreeRack A)
    (hp : p ∈ rels) :
    Rack.FreeRack.lift
        (fun a : A ↦
          (PresentedGroup.of a : Quandle.Conj (PresentedGroup (groupRelatorsOfRackRels rels))))
        p.1 =
      Rack.FreeRack.lift
        (fun a : A ↦
          (PresentedGroup.of a : Quandle.Conj (PresentedGroup (groupRelatorsOfRackRels rels))))
        p.2 := by
  rw [presentedGroup_lift_freeRack_eq, presentedGroup_lift_freeRack_eq]
  have hmem :
      (freeRackToConjFreeGroup A p.1 : FreeGroup A) *
        (freeRackToConjFreeGroup A p.2 : FreeGroup A)⁻¹ ∈ groupRelatorsOfRackRels rels :=
    ⟨p, hp, rfl⟩
  have hone :
      PresentedGroup.mk (groupRelatorsOfRackRels rels)
        ((freeRackToConjFreeGroup A p.1 : FreeGroup A) *
          (freeRackToConjFreeGroup A p.2 : FreeGroup A)⁻¹) = 1 :=
    PresentedGroup.one_of_mem hmem
  rw [map_mul, map_inv, mul_inv_eq_one] at hone
  exact hone

private noncomputable def envelGroupToPresentedGroup {A : Type*}
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) :
    Rack.EnvelGroup (Rack.PresentedRack rels) →* PresentedGroup (groupRelatorsOfRackRels rels) :=
  Rack.toEnvelGroup.map
    (Rack.PresentedRack.lift
      (fun a : A ↦
        (PresentedGroup.of a : Quandle.Conj (PresentedGroup (groupRelatorsOfRackRels rels))))
      (presentedGroup_of_respects_rackRels rels))

private theorem toEnvelGroup_map_apply {X G : Type*} [Rack X] [Group G]
    (f : X →◃ Quandle.Conj G) (x : X) :
    Rack.toEnvelGroup.map f (Rack.toEnvelGroup X x) = f x :=
  rfl

private theorem envelGroup_hom_ext {X G : Type*} [Rack X] [Group G]
    {f g : Rack.EnvelGroup X →* G}
    (h : ∀ x : X, f (Rack.toEnvelGroup X x) = g (Rack.toEnvelGroup X x)) :
    f = g := by
  refine MonoidHom.ext fun z ↦ Quotient.inductionOn z fun w ↦ ?_
  induction w with
  | unit =>
    exact f.map_one.trans g.map_one.symm
  | incl x =>
    exact h x
  | mul a b ha hb =>
    let qa : Rack.EnvelGroup X := Quotient.mk _ a
    let qb : Rack.EnvelGroup X := Quotient.mk _ b
    have hmul : f (qa * qb) = g (qa * qb) := by
      rw [f.map_mul, g.map_mul]
      exact congrArg₂ (· * ·) ha hb
    exact hmul
  | inv a ha =>
    let qa : Rack.EnvelGroup X := Quotient.mk _ a
    have hinv : f qa⁻¹ = g qa⁻¹ := by
      rw [f.map_inv, g.map_inv]
      exact congrArg Inv.inv ha
    exact hinv

private theorem envelGroupToPresentedGroup_toEnvelGroup_mk {A : Type*}
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) (x : Rack.FreeRack A) :
    envelGroupToPresentedGroup rels
        (Rack.toEnvelGroup (Rack.PresentedRack rels) (Rack.PresentedRack.mk rels x)) =
      PresentedGroup.mk (groupRelatorsOfRackRels rels) (freeRackToConjFreeGroup A x) := by
  unfold envelGroupToPresentedGroup
  rw [toEnvelGroup_map_apply, Rack.PresentedRack.lift_mk,
    presentedGroup_lift_freeRack_eq]

private noncomputable def freeGroupToEnvelPresented {A : Type*}
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) :
    FreeGroup A →* Rack.EnvelGroup (Rack.PresentedRack rels) :=
  FreeGroup.lift
    (fun a : A ↦
      Rack.toEnvelGroup (Rack.PresentedRack rels) (Rack.PresentedRack.of rels a))

private theorem freeGroupToEnvelPresented_conj {A : Type*}
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) (x : Rack.FreeRack A) :
    freeGroupToEnvelPresented rels (freeRackToConjFreeGroup A x : FreeGroup A) =
      Rack.toEnvelGroup (Rack.PresentedRack rels) (Rack.PresentedRack.mk rels x) := by
  let lhs : Rack.FreeRack A →◃ Quandle.Conj (Rack.EnvelGroup (Rack.PresentedRack rels)) :=
    (Quandle.Conj.map (freeGroupToEnvelPresented rels)).comp (freeRackToConjFreeGroup A)
  let rhs : Rack.FreeRack A →◃ Quandle.Conj (Rack.EnvelGroup (Rack.PresentedRack rels)) :=
    (Rack.toEnvelGroup (Rack.PresentedRack rels)).comp (Rack.PresentedRack.mk rels)
  have h : lhs = rhs := by
    refine Rack.FreeRack.hom_ext fun a ↦ ?_
    change freeGroupToEnvelPresented rels (freeRackToConjFreeGroup A (Rack.FreeRack.of a)) =
      Rack.toEnvelGroup (Rack.PresentedRack rels) (Rack.PresentedRack.mk rels (Rack.FreeRack.of a))
    rw [freeRackToConjFreeGroup_of]
    unfold freeGroupToEnvelPresented
    rw [FreeGroup.lift_apply_of, Rack.PresentedRack.of_def]
  exact DFunLike.congr_fun h x

private theorem freeGroup_lift_toEnvel_respects_relators {A : Type*}
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) (r : FreeGroup A)
    (hr : r ∈ groupRelatorsOfRackRels rels) :
    FreeGroup.lift
        (fun a : A ↦
          Rack.toEnvelGroup (Rack.PresentedRack rels) (Rack.PresentedRack.of rels a)) r =
      1 := by
  rcases hr with ⟨p, hp, rfl⟩
  change freeGroupToEnvelPresented rels _ = 1
  rw [map_mul, map_inv, freeGroupToEnvelPresented_conj,
    freeGroupToEnvelPresented_conj, Rack.PresentedRack.sound hp, mul_inv_cancel]

private noncomputable def presentedGroupToEnvelGroup {A : Type*}
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) :
    PresentedGroup (groupRelatorsOfRackRels rels) →* Rack.EnvelGroup (Rack.PresentedRack rels) :=
  PresentedGroup.toGroup (freeGroup_lift_toEnvel_respects_relators rels)

/-- Canonical group isomorphism between the universal enveloping group of a presented rack
`Rack.PresentedRack rels` and the presented group `PresentedGroup (groupRelatorsOfRackRels rels)` on
the same generators and relators. -/
noncomputable def envelGroupPresentedRackEquiv {A : Type*}
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) :
    Rack.EnvelGroup (Rack.PresentedRack rels) ≃*
      PresentedGroup (groupRelatorsOfRackRels rels) where
  toFun := envelGroupToPresentedGroup rels
  invFun := presentedGroupToEnvelGroup rels
  map_mul' := (envelGroupToPresentedGroup rels).map_mul
  left_inv z := by
    have hid :
        (presentedGroupToEnvelGroup rels).comp (envelGroupToPresentedGroup rels) =
          MonoidHom.id (Rack.EnvelGroup (Rack.PresentedRack rels)) := by
      refine envelGroup_hom_ext fun q ↦ ?_
      refine Quotient.inductionOn q fun x ↦ ?_
      change presentedGroupToEnvelGroup rels
          (envelGroupToPresentedGroup rels
            (Rack.toEnvelGroup (Rack.PresentedRack rels) (Rack.PresentedRack.mk rels x))) =
        Rack.toEnvelGroup (Rack.PresentedRack rels) (Rack.PresentedRack.mk rels x)
      rw [envelGroupToPresentedGroup_toEnvelGroup_mk]
      unfold presentedGroupToEnvelGroup
      exact freeGroupToEnvelPresented_conj rels x
    exact DFunLike.congr_fun hid z
  right_inv g := by
    have hid :
        (envelGroupToPresentedGroup rels).comp (presentedGroupToEnvelGroup rels) =
          MonoidHom.id (PresentedGroup (groupRelatorsOfRackRels rels)) := by
      refine PresentedGroup.ext fun a ↦ ?_
      change envelGroupToPresentedGroup rels
          (presentedGroupToEnvelGroup rels (PresentedGroup.of a)) =
        PresentedGroup.of a
      unfold presentedGroupToEnvelGroup
      rw [PresentedGroup.toGroup.of, Rack.PresentedRack.of_def,
        envelGroupToPresentedGroup_toEnvelGroup_mk, freeRackToConjFreeGroup_of]
      rfl
    exact DFunLike.congr_fun hid g

/-- Evaluation of `envelGroupPresentedRackEquiv rels` on a generator
`Rack.toEnvelGroup (Rack.PresentedRack rels) (Rack.PresentedRack.of rels a)`. -/
@[simp]
theorem envelGroupPresentedRackEquiv_toEnvelGroup_of {A : Type*}
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) (a : A) :
    envelGroupPresentedRackEquiv rels
        (Rack.toEnvelGroup (Rack.PresentedRack rels) (Rack.PresentedRack.of rels a)) =
      PresentedGroup.of a := by
  change envelGroupToPresentedGroup rels
      (Rack.toEnvelGroup (Rack.PresentedRack rels) (Rack.PresentedRack.of rels a)) =
    PresentedGroup.of a
  rw [Rack.PresentedRack.of_def, envelGroupToPresentedGroup_toEnvelGroup_mk,
    freeRackToConjFreeGroup_of]
  rfl

/-- Evaluation of `(envelGroupPresentedRackEquiv rels).symm` on `PresentedGroup.of a`. -/
@[simp]
theorem envelGroupPresentedRackEquiv_symm_of {A : Type*}
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) (a : A) :
    (envelGroupPresentedRackEquiv rels).symm (PresentedGroup.of a) =
      Rack.toEnvelGroup (Rack.PresentedRack rels) (Rack.PresentedRack.of rels a) := by
  apply (envelGroupPresentedRackEquiv rels).injective
  rw [(envelGroupPresentedRackEquiv rels).apply_symm_apply,
    envelGroupPresentedRackEquiv_toEnvelGroup_of]

/-- If `X = ⟨A | rels⟩_rk` is a finitely presented rack, then `⟨A | groupRelatorsOfRackRels rels⟩`
is a finite group presentation (finite generator set `A` and finite relator set
`groupRelatorsOfRackRels rels`) of `Rack.EnvelGroup (Rack.PresentedRack rels)`. -/
theorem thm_env_finitePresentation {A : Type*} [Finite A]
    (rels : Set (Rack.FreeRack A × Rack.FreeRack A)) (hrels : rels.Finite) :
    Finite A ∧ (groupRelatorsOfRackRels rels).Finite ∧
      Nonempty (Rack.EnvelGroup (Rack.PresentedRack rels) ≃*
        PresentedGroup (groupRelatorsOfRackRels rels)) := by
  have heq :
      groupRelatorsOfRackRels rels =
        (fun p : Rack.FreeRack A × Rack.FreeRack A ↦
          (freeRackToConjFreeGroup A p.1 : FreeGroup A) *
            (freeRackToConjFreeGroup A p.2 : FreeGroup A)⁻¹) '' rels := by
    ext r
    simp [eq_comm]
  exact ⟨‹Finite A›, heq ▸ hrels.image _, ⟨envelGroupPresentedRackEquiv rels⟩⟩

end Presentations

/-! ### Free Quandle Conjugacy Realization -/

section FreeQuandleConj

/-- The conjugation subquandle of `Quandle.Conj (FreeGroup A)` consisting of all conjugates
`w * FreeGroup.of a * w⁻¹` of generators `a : A`. -/
def freeQuandleConjUnion (A : Type*) : Subrack (Quandle.Conj (FreeGroup A)) where
  carrier := {g : Quandle.Conj (FreeGroup A) |
    ∃ (w : FreeGroup A) (a : A), (g : FreeGroup A) = w * FreeGroup.of a * w⁻¹}
  act_mem' := by
    rintro x y _ ⟨v, b, hy⟩
    refine ⟨(x : FreeGroup A) * v, b, ?_⟩
    change (x : FreeGroup A) * (y : FreeGroup A) * (x : FreeGroup A)⁻¹ = _
    rw [hy]
    group
  invAct_mem' := by
    rintro x y _ ⟨v, b, hy⟩
    refine ⟨(x : FreeGroup A)⁻¹ * v, b, ?_⟩
    change (x : FreeGroup A)⁻¹ * (y : FreeGroup A) * (x : FreeGroup A) = _
    rw [hy]
    group

/-- Membership characterization for `freeQuandleConjUnion A`. -/
@[simp]
theorem mem_freeQuandleConjUnion {A : Type*} {g : Quandle.Conj (FreeGroup A)} :
    g ∈ freeQuandleConjUnion A ↔
      ∃ (w : FreeGroup A) (a : A), (g : FreeGroup A) = w * FreeGroup.of a * w⁻¹ :=
  Iff.rfl

private noncomputable def freeQuandleToConjUnionHom (A : Type*) :
    Quandle.FreeQuandle A →◃ freeQuandleConjUnion A where
  toFun q :=
    ⟨Quandle.FreeQuandle.toConjFreeGroup A q, by
      refine Quotient.inductionOn q fun x ↦ ?_
      exact ⟨x.word, x.gen, Quandle.FreeQuandle.toConjFreeGroup_mk x⟩⟩
  map_act' := Subtype.ext (Quandle.FreeQuandle.toConjFreeGroup A).map_act

/-- Canonical quandle isomorphism between `Quandle.FreeQuandle A` and the union of the conjugacy
classes of the generators `FreeGroup.of a` in `FreeGroup A`. -/
noncomputable def freeQuandleEquivConjUnion (A : Type*) :
    Quandle.FreeQuandle A ≃◃ freeQuandleConjUnion A :=
  ShelfEquiv.ofBijective (freeQuandleToConjUnionHom A)
    ⟨fun {_ _} h ↦
        Quandle.FreeQuandle.injective_toConjFreeGroup A (congrArg Subtype.val h),
      fun ⟨_, w, a, hg⟩ ↦
        ⟨Quandle.FreeQuandle.mk A ⟨w, a⟩,
          Subtype.ext ((Quandle.FreeQuandle.toConjFreeGroup_mk ⟨w, a⟩).trans hg.symm)⟩⟩

/-- Underlying element of `freeQuandleEquivConjUnion A q` in `Quandle.Conj (FreeGroup A)`. -/
@[simp]
theorem coe_freeQuandleEquivConjUnion_apply {A : Type*} (q : Quandle.FreeQuandle A) :
    (freeQuandleEquivConjUnion A q : Quandle.Conj (FreeGroup A)) =
      Quandle.FreeQuandle.toConjFreeGroup A q := by
  unfold freeQuandleEquivConjUnion freeQuandleToConjUnionHom
  rfl

end FreeQuandleConj

/-! ### Conjugation Subracks and Inner Automorphisms -/

section ConjugationSubrack

private def singletonConjSubrack {G : Type*} [Group G] (s : G) : Subrack (Quandle.Conj G) where
  carrier := {s}
  act_mem' := by
    rintro x y hx hy
    rw [Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
    change s * s * s⁻¹ = s
    group
  invAct_mem' := by
    rintro x y hx hy
    rw [Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
    change s⁻¹ * s * s = s
    group

/-- Counterexample showing that a conjugation subrack `X : Subrack (Quandle.Conj G)` need not be
closed under conjugation by arbitrary elements `g : G`: on `G := Equiv.Perm (Fin 3)`, the singleton
subrack `{Equiv.swap 0 1}` is not invariant under conjugation by
`Equiv.swap 0 1 * Equiv.swap 1 2`. -/
theorem counterexample_prop_inn_not_normal :
    let G := Equiv.Perm (Fin 3)
    ∃ (X : Subrack (Quandle.Conj G)) (g : G) (x : X),
      g * (x : G) * g⁻¹ ∉ X := by
  intro G
  let s : G := Equiv.swap 0 1
  let X : Subrack (Quandle.Conj G) := singletonConjSubrack s
  let g : G := Equiv.swap 0 1 * Equiv.swap 1 2
  refine ⟨X, g, ⟨s, Set.mem_singleton s⟩, ?_⟩
  change g * s * g⁻¹ ∉ ({s} : Set G)
  rw [Set.mem_singleton_iff]
  decide

/-- Counterexample showing that even when `X : Subrack (Quandle.Conj G)` is closed under
conjugation by all `g : G`, the induced conjugation homomorphism `G →* Rack.innerAutSubgroup X`
need not have kernel `Subgroup.center G`: on `G := Equiv.Perm (Fin 3)`, taking `X = {1}` yields a
surjective conjugation homomorphism with kernel `⊤ ≠ Subgroup.center G`. -/
theorem counterexample_prop_inn_kernel_ne_center :
    let G := Equiv.Perm (Fin 3)
    ∃ (X : Subrack (Quandle.Conj G)) (φ : G →* Rack.innerAutSubgroup X),
      (∀ (g : G) (x : X), g * (x : G) * g⁻¹ ∈ X) ∧
      (∀ (g : G) (x : X), ((φ g : X ≃◃ X) x : G) = g * (x : G) * g⁻¹) ∧
      Function.Surjective φ ∧
      MonoidHom.ker φ = ⊤ ∧
      MonoidHom.ker φ ≠ Subgroup.center G := by
  intro G
  let X : Subrack (Quandle.Conj G) := singletonConjSubrack 1
  have hconj : ∀ (g : G) (x : X), g * (x : G) * g⁻¹ ∈ X := by
    intro g x
    have hx : (x : G) = 1 := x.2
    change g * (x : G) * g⁻¹ ∈ ({(1 : G)} : Set G)
    rw [hx, mul_one, mul_inv_cancel, Set.mem_singleton_iff]
  let conjAut : G →* (X ≃◃ X) :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨g * (x : G) * g⁻¹, hconj g x⟩
          invFun := fun x ↦ ⟨g⁻¹ * (x : G) * g, by simpa using hconj g⁻¹ x⟩
          left_inv := fun x ↦ Subtype.ext (by dsimp; group)
          right_inv := fun x ↦ Subtype.ext (by dsimp; group)
          map_act' := fun {x y} ↦
            Subtype.ext (by dsimp [Shelf.act, Quandle.Conj.quandle, MulAut.conj_apply]; group) }
      map_one' := by
        refine ShelfEquiv.ext fun x ↦ Subtype.ext ?_
        change (1 : G) * (x : G) * (1 : G)⁻¹ = (x : G)
        group
      map_mul' := fun g₁ g₂ ↦ by
        refine ShelfEquiv.ext fun x ↦ Subtype.ext ?_
        change (g₁ * g₂) * (x : G) * (g₁ * g₂)⁻¹ = g₁ * (g₂ * (x : G) * g₂⁻¹) * g₁⁻¹
        group }
  have hsub : Subsingleton X := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : (x : G) = 1 := x.2
    have hy : (y : G) = 1 := y.2
    rw [hx, hy]
  have hsubAut : Subsingleton (X ≃◃ X) :=
    ⟨fun α β ↦ ShelfEquiv.ext fun x ↦ Subsingleton.elim _ _⟩
  have hmem : ∀ g : G, conjAut g ∈ Rack.innerAutSubgroup X := by
    intro g
    have hone : conjAut g = 1 := Subsingleton.elim _ _
    rw [hone]
    exact (Rack.innerAutSubgroup X).one_mem
  let φ : G →* Rack.innerAutSubgroup X :=
    { toFun := fun g ↦ ⟨conjAut g, hmem g⟩
      map_one' := Subtype.ext conjAut.map_one
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (conjAut.map_mul g₁ g₂) }
  have htop : MonoidHom.ker φ = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [MonoidHom.mem_ker]
    exact Subtype.ext (Subsingleton.elim _ _)
  refine ⟨X, φ, hconj, fun g x ↦ rfl, ?_, htop, ?_⟩
  · intro α
    refine ⟨1, Subtype.ext ?_⟩
    exact Subsingleton.elim _ _
  · intro hker
    have hcenter : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.center (Equiv.Perm (Fin 3)) := by
      rw [← hker, htop]
      trivial
    rw [Subgroup.mem_center_iff] at hcenter
    have hcomm := hcenter (Equiv.swap (1 : Fin 3) 2)
    revert hcomm
    decide

private def conjAutOfInvariantSubrack {G : Type*} [Group G] (X : Subrack (Quandle.Conj G))
    (hconj : ∀ (g : G) (x : X), g * (x : G) * g⁻¹ ∈ X) :
    G →* (X ≃◃ X) where
  toFun g :=
    { toFun := fun x ↦ ⟨g * (x : G) * g⁻¹, hconj g x⟩
      invFun := fun x ↦ ⟨g⁻¹ * (x : G) * g, by simpa using hconj g⁻¹ x⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp; group)
      right_inv := fun x ↦ Subtype.ext (by dsimp; group)
      map_act' := fun {x y} ↦
        Subtype.ext (by dsimp [Shelf.act, Quandle.Conj.quandle, MulAut.conj_apply]; group) }
  map_one' := by
    refine ShelfEquiv.ext fun x ↦ Subtype.ext ?_
    change (1 : G) * (x : G) * (1 : G)⁻¹ = (x : G)
    group
  map_mul' g₁ g₂ := by
    refine ShelfEquiv.ext fun x ↦ Subtype.ext ?_
    change (g₁ * g₂) * (x : G) * (g₁ * g₂)⁻¹ = g₁ * (g₂ * (x : G) * g₂⁻¹) * g₁⁻¹
    group

private theorem conjAutOfInvariantSubrack_coe {G : Type*} [Group G] (X : Subrack (Quandle.Conj G))
    (hconj : ∀ (g : G) (x : X), g * (x : G) * g⁻¹ ∈ X) (x : X) :
    conjAutOfInvariantSubrack X hconj (x : G) = Rack.innerAut x := by
  ext y
  rfl

private theorem conjAutOfInvariantSubrack_mem_innerAutSubgroup {G : Type*} [Group G]
    (X : Subrack (Quandle.Conj G)) (hconj : ∀ (g : G) (x : X), g * (x : G) * g⁻¹ ∈ X)
    (hgen : Subgroup.closure (X : Set G) = ⊤) (g : G) :
    conjAutOfInvariantSubrack X hconj g ∈ Rack.innerAutSubgroup X := by
  have hle :
      Subgroup.closure (X : Set G) ≤
        (Rack.innerAutSubgroup X).comap (conjAutOfInvariantSubrack X hconj) := by
    rw [Subgroup.closure_le]
    intro x hx
    change conjAutOfInvariantSubrack X hconj x ∈ Rack.innerAutSubgroup X
    have hinner := conjAutOfInvariantSubrack_coe X hconj (⟨x, hx⟩ : X)
    rw [hinner]
    exact Rack.innerAut_mem_innerAutSubgroup (⟨x, hx⟩ : X)
  rw [hgen] at hle
  exact hle trivial

/-- Group homomorphism `G →* Rack.innerAutSubgroup X` induced by conjugation on a
`G`-conjugation-invariant subrack `X : Subrack (Quandle.Conj G)` that generates `G`. -/
def conjToInnerAut {G : Type*} [Group G] (X : Subrack (Quandle.Conj G))
    (hconj : ∀ (g : G) (x : X), g * (x : G) * g⁻¹ ∈ X)
    (hgen : Subgroup.closure (X : Set G) = ⊤) :
    G →* Rack.innerAutSubgroup X where
  toFun g :=
    ⟨conjAutOfInvariantSubrack X hconj g,
      conjAutOfInvariantSubrack_mem_innerAutSubgroup X hconj hgen g⟩
  map_one' := Subtype.ext (conjAutOfInvariantSubrack X hconj).map_one
  map_mul' g₁ g₂ := Subtype.ext ((conjAutOfInvariantSubrack X hconj).map_mul g₁ g₂)

/-- Evaluation of `conjToInnerAut X hconj hgen` at `g : G` on `x : X`. -/
@[simp]
theorem conjToInnerAut_apply_apply {G : Type*} [Group G] (X : Subrack (Quandle.Conj G))
    (hconj : ∀ (g : G) (x : X), g * (x : G) * g⁻¹ ∈ X)
    (hgen : Subgroup.closure (X : Set G) = ⊤) (g : G) (x : X) :
    (((conjToInnerAut X hconj hgen g : X ≃◃ X) x) : G) = g * (x : G) * g⁻¹ := by
  unfold conjToInnerAut conjAutOfInvariantSubrack
  rfl

/-- Repaired form of Proposition 2: if `X : Subrack (Quandle.Conj G)` is invariant under
conjugation by all of `G` and generates `G`, then conjugation induces a surjective group
homomorphism `conjToInnerAut X hconj hgen : G →* Rack.innerAutSubgroup X` extending `Rack.innerAut`
on `X` with kernel equal to `Subgroup.center G`. -/
theorem prop_inn_repaired {G : Type*} [Group G] (X : Subrack (Quandle.Conj G))
    (hconj : ∀ (g : G) (x : X), g * (x : G) * g⁻¹ ∈ X)
    (hgen : Subgroup.closure (X : Set G) = ⊤) :
    (∀ x : X, (conjToInnerAut X hconj hgen (x : G) : X ≃◃ X) = Rack.innerAut x) ∧
      Function.Surjective (conjToInnerAut X hconj hgen) ∧
      MonoidHom.ker (conjToInnerAut X hconj hgen) = Subgroup.center G := by
  have hext : ∀ x : X, (conjToInnerAut X hconj hgen (x : G) : X ≃◃ X) = Rack.innerAut x :=
    fun x ↦ conjAutOfInvariantSubrack_coe X hconj x
  refine ⟨hext, ?_, ?_⟩
  · intro α
    have hrange :
        Rack.innerAutSubgroup X ≤
          ((conjToInnerAut X hconj hgen).range).map (Rack.innerAutSubgroup X).subtype := by
      conv_lhs => rw [Rack.innerAutSubgroup_def]
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨conjToInnerAut X hconj hgen (x : G), ⟨(x : G), rfl⟩, hext x⟩
    obtain ⟨β, ⟨g, rfl⟩, hβ⟩ := hrange α.2
    exact ⟨g, Subtype.ext hβ⟩
  · ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro hker
      have hcommX :
          (X : Set G) ⊆ {z : G | z * g = g * z} := by
        intro x hx
        have hact :=
          congrArg (fun f : X ≃◃ X ↦ (f ⟨x, hx⟩ : G)) (congrArg Subtype.val hker)
        change g * x * g⁻¹ = x at hact
        calc
          x * g = (g * x * g⁻¹) * g := by rw [hact]
          _ = g * x := by group
      let C : Subgroup G :=
        { carrier := {z : G | z * g = g * z}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb ↦ by
            change (a * b) * g = g * (a * b)
            rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
          inv_mem' := fun {a} ha ↦ by
            change a⁻¹ * g = g * a⁻¹
            calc
              a⁻¹ * g = a⁻¹ * (g * a) * a⁻¹ := by group
              _ = a⁻¹ * (a * g) * a⁻¹ := by rw [ha]
              _ = g * a⁻¹ := by group }
      have htop : Subgroup.closure (X : Set G) ≤ C := (Subgroup.closure_le C).mpr hcommX
      rw [hgen] at htop
      intro z
      exact htop trivial
    · intro hcenter
      apply Subtype.ext
      ext x
      change g * (x : G) * g⁻¹ = (x : G)
      rw [← hcenter (x : G)]
      group

end ConjugationSubrack

/-! ### Operator Group Presentation of the Inner Automorphism Group -/

section OperatorGroup

/-- The set of relators `{w : FreeGroup X | FreeGroup.lift Rack.innerAut w = 1}` defining the
operator group of a rack `X`. -/
def operatorRelators (X : Type*) [Rack X] : Set (FreeGroup X) :=
  {w | FreeGroup.lift Rack.innerAut w = 1}

/-- Definitional unfolding of `operatorRelators`. -/
theorem operatorRelators_def (X : Type*) [Rack X] :
    operatorRelators X = {w | FreeGroup.lift Rack.innerAut w = 1} := by
  unfold operatorRelators
  rfl

/-- Membership characterization for `operatorRelators`. -/
@[simp]
theorem mem_operatorRelators {X : Type*} [Rack X] {w : FreeGroup X} :
    w ∈ operatorRelators X ↔ FreeGroup.lift Rack.innerAut w = 1 :=
  Iff.rfl

private theorem ker_freeGroupLift_innerAut_eq_normalClosure (X : Type*) [Rack X] :
    Subgroup.normalClosure (operatorRelators X) =
      MonoidHom.ker (FreeGroup.lift (Rack.innerAut : X → X ≃◃ X)) := by
  apply le_antisymm
  · exact Subgroup.normalClosure_le_normal fun _ hw ↦ hw
  · intro w hw
    exact Subgroup.subset_normalClosure hw

private theorem range_freeGroupLift_innerAut_eq (X : Type*) [Rack X] :
    (FreeGroup.lift (Rack.innerAut : X → X ≃◃ X)).range = Rack.innerAutSubgroup X := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    have hcomp :
        FreeGroup.lift (Rack.innerAut : X → X ≃◃ X) =
          (Rack.innerAutSubgroup X).subtype.comp
            (FreeGroup.lift (fun x : X ↦
              (⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ :
                Rack.innerAutSubgroup X))) := by
      ext x
      simp
    rw [hcomp]
    exact (FreeGroup.lift (fun x : X ↦
      (⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ :
        Rack.innerAutSubgroup X)) w).2
  · rw [Rack.innerAutSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨FreeGroup.of x, FreeGroup.lift_apply_of⟩

/-- Theorem 3: for any rack `X`, the operator group `PresentedGroup (operatorRelators X)` is
canonically isomorphic to the inner automorphism group `Rack.innerAutSubgroup X`. -/
noncomputable def thm_innerAutSubgroup_iso_operatorGroup (X : Type*) [Rack X] :
    PresentedGroup (operatorRelators X) ≃* Rack.innerAutSubgroup X :=
  (QuotientGroup.quotientMulEquivOfEq (ker_freeGroupLift_innerAut_eq_normalClosure X)).trans
    ((QuotientGroup.quotientKerEquivRange (FreeGroup.lift (Rack.innerAut : X → X ≃◃ X))).trans
      (MulEquiv.subgroupCongr (range_freeGroupLift_innerAut_eq X)))

/-- Action of `thm_innerAutSubgroup_iso_operatorGroup X` on a generator `PresentedGroup.of x`. -/
@[simp]
theorem thm_innerAutSubgroup_iso_operatorGroup_of (X : Type*) [Rack X] (x : X) :
    (thm_innerAutSubgroup_iso_operatorGroup X (PresentedGroup.of x) : X ≃◃ X) =
      Rack.innerAut x := by
  unfold thm_innerAutSubgroup_iso_operatorGroup
  rfl

end OperatorGroup

end Papers.arxiv_2502_08401

end
