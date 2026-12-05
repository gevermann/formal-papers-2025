module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Embedding Higman-Thompson
   groups of unfolding trees into the Leavitt path algebras", arXiv:2504.01363,
   https://arxiv.org/abs/2504.01363. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Papers.arxiv_2504_01363.UnfoldingTree

/-!
# Almost automorphisms and Higman-Thompson groups of unfolding trees

This module formalizes the group-theoretic definitions of Section 2 of Roman Gorazd,
*Embedding Higman-Thompson groups of unfolding trees into the Leavitt path algebras*
(`arXiv:2504.01363`, lines 129–132): almost automorphism representatives between cofinite
subspaces of `T(G, r)`, Higman-Thompson representatives acting by prefix-preserving local shifts on
finite maximal bases, equivalence of representatives on cofinite subspaces, and the group
structures on `AlmostAutGroup V r` and `HigmanThompsonGroup V r`.

## Main declarations

* `AlmostAutRep` and `AlmostAutGroup`: prefix-order isomorphisms between cofinite subspaces of
  `T(G, r)` modulo agreement on a cofinite subspace, equipped with a `Group` instance.
* `HigmanThompsonRep`: a local-shift representative given by a terminus-preserving bijection
  between two finite maximal bases `B` and `B'`.
* `HigmanThompsonRep.simpleExpand` and `HigmanThompsonRep.compRep`: simple expansion and
  composition of Higman-Thompson representatives via common basis refinement.
* `higmanThompsonSubgroup` and `HigmanThompsonGroup`: the Higman-Thompson subgroup
  `HT(T(G, r)) ≤ AlmostAutGroup V r` equipped with its induced `Group` instance.

## Source correspondence

* Section 2 (`arXiv:2504.01363`, lines 129–132): `AlmostAutRep`, `AlmostAutGroup`,
  `HigmanThompsonRep`, `higmanThompsonSubgroup`, `HigmanThompsonGroup`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_01363

universe u v

section AlmostAutomorphisms

variable {V : Type u} [Quiver.{v} V] {r : V}

/-- An almost automorphism representative between two cofinite subspaces of `T(G, r)`. -/
structure AlmostAutRep (V : Type u) [Quiver.{v} V] (r : V) where
  /-- Domain cofinite subspace. -/
  domain : Set (RootedPath V r)
  /-- Codomain cofinite subspace. -/
  codomain : Set (RootedPath V r)
  /-- Cofiniteness of the domain. -/
  domCofinite : IsCofiniteSubspace domain
  /-- Cofiniteness of the codomain. -/
  codCofinite : IsCofiniteSubspace codomain
  /-- Underlying bijection between domain and codomain. -/
  toEquiv : domain ≃ codomain
  /-- Prefix-order isomorphism condition. -/
  orderIso : ∀ p q : domain, (p.1 ≼ₚ q.1) ↔ ((toEquiv p).1 ≼ₚ (toEquiv q).1)

namespace AlmostAutRep

/-- Identity almost automorphism representative on `Set.univ`. -/
def id (r : V) : AlmostAutRep V r where
  domain := Set.univ
  codomain := Set.univ
  domCofinite := IsCofiniteSubspace.intro (by simp) (fun _ _ _ _ => Set.mem_univ _)
  codCofinite := IsCofiniteSubspace.intro (by simp) (fun _ _ _ _ => Set.mem_univ _)
  toEquiv := Equiv.refl _
  orderIso _ _ := Iff.rfl

@[simp]
theorem id_domain (r : V) : (id r).domain = Set.univ := by
  rfl

@[simp]
theorem id_codomain (r : V) : (id r).codomain = Set.univ := by
  rfl

@[simp]
theorem id_toEquiv_apply (r : V) (p : (id r).domain) : ((id r).toEquiv p).1 = p.1 := by
  rfl

/-- Inverse almost automorphism representative. -/
def symm (φ : AlmostAutRep V r) : AlmostAutRep V r where
  domain := φ.codomain
  codomain := φ.domain
  domCofinite := φ.codCofinite
  codCofinite := φ.domCofinite
  toEquiv := φ.toEquiv.symm
  orderIso p q := by
    have h := φ.orderIso (φ.toEquiv.symm p) (φ.toEquiv.symm q)
    simpa only [Equiv.apply_symm_apply] using h.symm

@[simp]
theorem symm_domain (φ : AlmostAutRep V r) : φ.symm.domain = φ.codomain := by
  rfl

@[simp]
theorem symm_codomain (φ : AlmostAutRep V r) : φ.symm.codomain = φ.domain := by
  rfl

/-- Two almost automorphism representatives are equivalent if they agree on a cofinite subspace. -/
def EquivRel (φ ψ : AlmostAutRep V r) : Prop :=
  ∃ S : Set (RootedPath V r), IsCofiniteSubspace S ∧
    ∃ (hφ : S ⊆ φ.domain) (hψ : S ⊆ ψ.domain),
      ∀ p : S, (φ.toEquiv ⟨p.1, hφ p.2⟩).1 = (ψ.toEquiv ⟨p.1, hψ p.2⟩).1

theorem equivRel_iff (φ ψ : AlmostAutRep V r) :
    EquivRel φ ψ ↔
      ∃ S : Set (RootedPath V r), IsCofiniteSubspace S ∧
        ∃ (hφ : S ⊆ φ.domain) (hψ : S ⊆ ψ.domain),
          ∀ p : S, (φ.toEquiv ⟨p.1, hφ p.2⟩).1 = (ψ.toEquiv ⟨p.1, hψ p.2⟩).1 := by
  rfl

theorem equivRel_intro {φ ψ : AlmostAutRep V r}
    (S : Set (RootedPath V r)) (hS : IsCofiniteSubspace S)
    (hφ : S ⊆ φ.domain) (hψ : S ⊆ ψ.domain)
    (hagree : ∀ p : S, (φ.toEquiv ⟨p.1, hφ p.2⟩).1 = (ψ.toEquiv ⟨p.1, hψ p.2⟩).1) :
    EquivRel φ ψ :=
  ⟨S, hS, hφ, hψ, hagree⟩

theorem isCofiniteSubspace_inter {S₁ S₂ : Set (RootedPath V r)}
    (h₁ : IsCofiniteSubspace S₁) (h₂ : IsCofiniteSubspace S₂) :
    IsCofiniteSubspace (S₁ ∩ S₂) := by
  refine IsCofiniteSubspace.intro ?_ (fun _ _ hp hpq => ⟨h₁.upward hp.1 hpq, h₂.upward hp.2 hpq⟩)
  rw [Set.compl_inter]
  exact h₁.compl_finite.union h₂.compl_finite

theorem isCofiniteSubspace_preimage (φ : AlmostAutRep V r) {S : Set (RootedPath V r)}
    (hS : IsCofiniteSubspace S) :
    IsCofiniteSubspace
      { p : RootedPath V r | ∃ hp : p ∈ φ.domain, (φ.toEquiv ⟨p, hp⟩).1 ∈ S } := by
  refine IsCofiniteSubspace.intro ?_ ?_
  · have hsub :
        { p : RootedPath V r | ∃ hp : p ∈ φ.domain, (φ.toEquiv ⟨p, hp⟩).1 ∈ S }ᶜ ⊆
          φ.domainᶜ ∪ Subtype.val '' (φ.toEquiv ⁻¹' { q : φ.codomain | q.1 ∈ Sᶜ }) := by
      intro p hp
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists] at hp
      by_cases hdom : p ∈ φ.domain
      · refine Or.inr ⟨⟨p, hdom⟩, ?_, rfl⟩
        exact hp hdom
      · exact Or.inl hdom
    refine (φ.domCofinite.compl_finite.union (Set.Finite.image Subtype.val ?_)).subset hsub
    exact (hS.compl_finite.preimage Subtype.val_injective.injOn).preimage
      (Equiv.injective φ.toEquiv).injOn
  · rintro p q ⟨hp, hφp⟩ hpq
    have hq : q ∈ φ.domain := φ.domCofinite.upward hp hpq
    refine ⟨hq, hS.upward hφp ?_⟩
    exact (φ.orderIso ⟨p, hp⟩ ⟨q, hq⟩).1 hpq

/-- Composition of two almost automorphism representatives on the pullback of the second domain. -/
def comp (ψ φ : AlmostAutRep V r) : AlmostAutRep V r where
  domain := { p : RootedPath V r | ∃ hp : p ∈ φ.domain, (φ.toEquiv ⟨p, hp⟩).1 ∈ ψ.domain }
  codomain :=
    { q : RootedPath V r | ∃ hq : q ∈ ψ.codomain, (ψ.toEquiv.symm ⟨q, hq⟩).1 ∈ φ.codomain }
  domCofinite := isCofiniteSubspace_preimage φ ψ.domCofinite
  codCofinite := isCofiniteSubspace_preimage ψ.symm φ.codCofinite
  toEquiv :=
    { toFun := fun p =>
        ⟨(ψ.toEquiv ⟨(φ.toEquiv ⟨p.1, p.2.1⟩).1, p.2.2⟩).1,
          ⟨(ψ.toEquiv ⟨(φ.toEquiv ⟨p.1, p.2.1⟩).1, p.2.2⟩).2,
            by
              rw [Subtype.coe_eta, Equiv.symm_apply_apply]
              exact (φ.toEquiv ⟨p.1, p.2.1⟩).2⟩⟩
      invFun := fun q =>
        ⟨(φ.toEquiv.symm ⟨(ψ.toEquiv.symm ⟨q.1, q.2.1⟩).1, q.2.2⟩).1,
          ⟨(φ.toEquiv.symm ⟨(ψ.toEquiv.symm ⟨q.1, q.2.1⟩).1, q.2.2⟩).2,
            by
              rw [Subtype.coe_eta, Equiv.apply_symm_apply]
              exact (ψ.toEquiv.symm ⟨q.1, q.2.1⟩).2⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        dsimp
        have h1 : (ψ.toEquiv.symm ⟨(ψ.toEquiv ⟨(φ.toEquiv ⟨p.1, p.2.1⟩).1, p.2.2⟩).1,
            (ψ.toEquiv ⟨(φ.toEquiv ⟨p.1, p.2.1⟩).1, p.2.2⟩).2⟩).1 =
            (φ.toEquiv ⟨p.1, p.2.1⟩).1 := by
          rw [Subtype.coe_eta, Equiv.symm_apply_apply]
        have h2 : (⟨(ψ.toEquiv.symm ⟨(ψ.toEquiv ⟨(φ.toEquiv ⟨p.1, p.2.1⟩).1, p.2.2⟩).1,
            (ψ.toEquiv ⟨(φ.toEquiv ⟨p.1, p.2.1⟩).1, p.2.2⟩).2⟩).1,
            by rw [h1]; exact (φ.toEquiv ⟨p.1, p.2.1⟩).2⟩ : φ.codomain) =
            φ.toEquiv ⟨p.1, p.2.1⟩ := Subtype.ext h1
        rw [h2, Equiv.symm_apply_apply]
      right_inv := fun q => by
        apply Subtype.ext
        dsimp
        have h1 : (φ.toEquiv ⟨(φ.toEquiv.symm ⟨(ψ.toEquiv.symm ⟨q.1, q.2.1⟩).1, q.2.2⟩).1,
            (φ.toEquiv.symm ⟨(ψ.toEquiv.symm ⟨q.1, q.2.1⟩).1, q.2.2⟩).2⟩).1 =
            (ψ.toEquiv.symm ⟨q.1, q.2.1⟩).1 := by
          rw [Subtype.coe_eta, Equiv.apply_symm_apply]
        have h2 : (⟨(φ.toEquiv ⟨(φ.toEquiv.symm ⟨(ψ.toEquiv.symm ⟨q.1, q.2.1⟩).1, q.2.2⟩).1,
            (φ.toEquiv.symm ⟨(ψ.toEquiv.symm ⟨q.1, q.2.1⟩).1, q.2.2⟩).2⟩).1,
            by rw [h1]; exact (ψ.toEquiv.symm ⟨q.1, q.2.1⟩).2⟩ : ψ.domain) =
            ψ.toEquiv.symm ⟨q.1, q.2.1⟩ := Subtype.ext h1
        rw [h2, Equiv.apply_symm_apply] }
  orderIso := fun p q => by
    have h1 := φ.orderIso ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩
    have h2 := ψ.orderIso ⟨(φ.toEquiv ⟨p.1, p.2.1⟩).1, p.2.2⟩
      ⟨(φ.toEquiv ⟨q.1, q.2.1⟩).1, q.2.2⟩
    exact h1.trans h2

@[simp]
theorem comp_toEquiv_apply (ψ φ : AlmostAutRep V r) {p : RootedPath V r}
    (hp₁ : p ∈ φ.domain) (hp₂ : (φ.toEquiv ⟨p, hp₁⟩).1 ∈ ψ.domain)
    (hp : p ∈ (comp ψ φ).domain) :
    ((comp ψ φ).toEquiv ⟨p, hp⟩).1 = (ψ.toEquiv ⟨(φ.toEquiv ⟨p, hp₁⟩).1, hp₂⟩).1 := by
  rfl

theorem equivRel_refl (φ : AlmostAutRep V r) : EquivRel φ φ :=
  ⟨φ.domain, φ.domCofinite, Set.Subset.rfl, Set.Subset.rfl, fun _ => rfl⟩

theorem equivRel_symm {φ ψ : AlmostAutRep V r} (h : EquivRel φ ψ) : EquivRel ψ φ := by
  rcases h with ⟨S, hS, hφ, hψ, heq⟩
  exact ⟨S, hS, hψ, hφ, fun p => (heq p).symm⟩

theorem equivRel_trans {φ ψ χ : AlmostAutRep V r}
    (h₁ : EquivRel φ ψ) (h₂ : EquivRel ψ χ) : EquivRel φ χ := by
  rcases h₁ with ⟨S₁, hS₁, hφ₁, hψ₁, heq₁⟩
  rcases h₂ with ⟨S₂, hS₂, hψ₂, hχ₂, heq₂⟩
  refine ⟨S₁ ∩ S₂, isCofiniteSubspace_inter hS₁ hS₂,
    fun p hp => hφ₁ hp.1, fun p hp => hχ₂ hp.2, fun p => ?_⟩
  exact (heq₁ ⟨p.1, p.2.1⟩).trans (heq₂ ⟨p.1, p.2.2⟩)

/-- Setoid on `AlmostAutRep V r` given by agreement on a cofinite subspace. -/
@[expose]
def setoid (V : Type u) [Quiver.{v} V] (r : V) : Setoid (AlmostAutRep V r) where
  r := EquivRel
  iseqv := ⟨equivRel_refl, equivRel_symm, equivRel_trans⟩

theorem equivRel_comp {ψ₁ ψ₂ φ₁ φ₂ : AlmostAutRep V r}
    (hψ : EquivRel ψ₁ ψ₂) (hφ : EquivRel φ₁ φ₂) :
    EquivRel (comp ψ₁ φ₁) (comp ψ₂ φ₂) := by
  rcases hψ with ⟨Sψ, hSψ, hψ₁, hψ₂, heqψ⟩
  rcases hφ with ⟨Sφ, hSφ, hφ₁, hφ₂, heqφ⟩
  let S := Sφ ∩ { p : RootedPath V r | ∃ hp : p ∈ φ₁.domain, (φ₁.toEquiv ⟨p, hp⟩).1 ∈ Sψ }
  have hS : IsCofiniteSubspace S :=
    isCofiniteSubspace_inter hSφ (isCofiniteSubspace_preimage φ₁ hSψ)
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only [comp, Set.mem_ofPred_eq]
    exact ⟨hφ₁ hp.1, hψ₁ hp.2.2⟩
  · intro p hp
    dsimp only [comp, Set.mem_ofPred_eq]
    have heq_p := heqφ ⟨p, hp.1⟩
    have hmem : (φ₂.toEquiv ⟨p, hφ₂ hp.1⟩).1 ∈ ψ₂.domain := by
      rw [← heq_p]
      exact hψ₂ hp.2.2
    exact ⟨hφ₂ hp.1, hmem⟩
  · intro p
    dsimp only [comp, Equiv.coe_fn_mk]
    have heq_p := heqφ ⟨p.1, p.2.1⟩
    have hmem : (φ₂.toEquiv ⟨p.1, hφ₂ p.2.1⟩).1 ∈ Sψ := by
      rw [← heq_p]
      exact p.2.2.2
    have harg :
        (⟨(φ₁.toEquiv ⟨p.1, p.2.2.1⟩).1, p.2.2.2⟩ : Sψ) =
        ⟨(φ₂.toEquiv ⟨p.1, hφ₂ p.2.1⟩).1, hmem⟩ := Subtype.ext heq_p
    exact (heqψ ⟨(φ₁.toEquiv ⟨p.1, p.2.2.1⟩).1, p.2.2.2⟩).trans
      (congrArg (fun x : Sψ => (ψ₂.toEquiv ⟨x.1, hψ₂ x.2⟩).1) harg)

theorem equivRel_symm_congr {φ₁ φ₂ : AlmostAutRep V r} (h : EquivRel φ₁ φ₂) :
    EquivRel φ₁.symm φ₂.symm := by
  rcases h with ⟨S, hS, hφ₁, hφ₂, heq⟩
  let S' := { q : RootedPath V r | ∃ hq : q ∈ φ₁.codomain, (φ₁.toEquiv.symm ⟨q, hq⟩).1 ∈ S }
  refine ⟨S', isCofiniteSubspace_preimage φ₁.symm hS, ?_, ?_, ?_⟩
  · intro q hq
    exact hq.1
  · intro q hq
    have h1 := heq ⟨(φ₁.toEquiv.symm ⟨q, hq.1⟩).1, hq.2⟩
    have hq_eq : q = (φ₂.toEquiv ⟨(φ₁.toEquiv.symm ⟨q, hq.1⟩).1, hφ₂ hq.2⟩).1 := by
      simpa using h1
    rw [hq_eq]
    exact (φ₂.toEquiv ⟨(φ₁.toEquiv.symm ⟨q, hq.1⟩).1, hφ₂ hq.2⟩).2
  · intro q
    have h1 := heq ⟨(φ₁.toEquiv.symm ⟨q.1, q.2.1⟩).1, q.2.2⟩
    have hq_val : q.1 = (φ₂.toEquiv ⟨(φ₁.toEquiv.symm ⟨q.1, q.2.1⟩).1, hφ₂ q.2.2⟩).1 := by
      simpa [Subtype.coe_eta] using h1
    have hq_eq :
        (⟨q.1, by
          rw [hq_val]
          exact (φ₂.toEquiv ⟨(φ₁.toEquiv.symm ⟨q.1, q.2.1⟩).1, hφ₂ q.2.2⟩).2⟩ : φ₂.codomain) =
        φ₂.toEquiv ⟨(φ₁.toEquiv.symm ⟨q.1, q.2.1⟩).1, hφ₂ q.2.2⟩ :=
      Subtype.ext hq_val
    change (φ₁.toEquiv.symm ⟨q.1, q.2.1⟩).1 =
      (φ₂.toEquiv.symm ⟨q.1, by
        rw [hq_val]
        exact (φ₂.toEquiv ⟨(φ₁.toEquiv.symm ⟨q.1, q.2.1⟩).1, hφ₂ q.2.2⟩).2⟩).1
    rw [hq_eq, Equiv.symm_apply_apply]

end AlmostAutRep

/-- The group of almost automorphisms of `T(G, r)`. -/
@[expose]
def AlmostAutGroup (V : Type u) [Quiver.{v} V] (r : V) : Type max u v :=
  Quotient (AlmostAutRep.setoid V r)

instance instGroupAlmostAutGroup : Group (AlmostAutGroup V r) where
  mul := Quotient.map₂ AlmostAutRep.comp (fun _ _ h₁ _ _ h₂ => AlmostAutRep.equivRel_comp h₁ h₂)
  one := ⟦AlmostAutRep.id r⟧
  inv := Quotient.map AlmostAutRep.symm (fun _ _ h => AlmostAutRep.equivRel_symm_congr h)
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun ψ φ χ => Quotient.sound ?_
    refine ⟨((ψ.comp φ).comp χ).domain,
      ((ψ.comp φ).comp χ).domCofinite, fun _ hx => hx, ?_, fun _ => rfl⟩
    intro _ hx
    exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
  one_mul a := by
    refine Quotient.inductionOn a fun φ => Quotient.sound ?_
    refine ⟨(AlmostAutRep.comp (AlmostAutRep.id r) φ).domain,
      (AlmostAutRep.comp (AlmostAutRep.id r) φ).domCofinite, Set.Subset.rfl,
      fun _ hp => by dsimp only [AlmostAutRep.comp, Set.mem_ofPred_eq] at hp; exact hp.1,
      fun _ => rfl⟩
  mul_one a := by
    refine Quotient.inductionOn a fun φ => Quotient.sound ?_
    refine ⟨(AlmostAutRep.comp φ (AlmostAutRep.id r)).domain,
      (AlmostAutRep.comp φ (AlmostAutRep.id r)).domCofinite, Set.Subset.rfl,
      fun _ hp => by dsimp only [AlmostAutRep.comp, Set.mem_ofPred_eq] at hp; exact hp.2,
      fun _ => rfl⟩
  inv_mul_cancel a := by
    refine Quotient.inductionOn a fun φ => Quotient.sound ?_
    refine ⟨(AlmostAutRep.comp φ.symm φ).domain,
      (AlmostAutRep.comp φ.symm φ).domCofinite, Set.Subset.rfl,
      fun _ _ => Set.mem_univ _, fun p => ?_⟩
    have h1 : (⟨(φ.toEquiv ⟨p.1, p.2.1⟩).1, p.2.2⟩ : φ.codomain) = φ.toEquiv ⟨p.1, p.2.1⟩ :=
      Subtype.ext rfl
    exact (congrArg (fun x : φ.codomain => (φ.toEquiv.symm x).1) h1).trans
      (congrArg Subtype.val (Equiv.symm_apply_apply φ.toEquiv ⟨p.1, p.2.1⟩))

end AlmostAutomorphisms

section HigmanThompson

variable {V : Type u} [Quiver.{v} V] {r : V}

/-- Transport a quiver path along an equality of start vertices. -/
@[expose]
def transportPath {w₁ w₂ u : V} (h : w₁ = w₂) (s : Quiver.Path w₁ u) : Quiver.Path w₂ u :=
  h ▸ s

@[simp]
theorem transportPath_rfl {w u : V} (s : Quiver.Path w u) :
    transportPath rfl s = s :=
  rfl

@[simp]
theorem transportPath_nil {w : V} (h : w = w) :
    transportPath h (Quiver.Path.nil : Quiver.Path w w) = Quiver.Path.nil :=
  rfl

@[simp]
theorem transportPath_comp {w₁ w₂ u₁ u₂ : V} (h : w₁ = w₂)
    (s₁ : Quiver.Path w₁ u₁) (s₂ : Quiver.Path u₁ u₂) :
    transportPath h (s₁.comp s₂) = (transportPath h s₁).comp s₂ := by
  subst h
  rfl

/-- A Higman-Thompson representative on `T(G, r)`: a bijection between two finite maximal bases
`domBasis` and `codBasis` preserving terminal vertices, acting on `S(domBasis)` via local prefix
replacement `b s ↦ φ(b) s`. -/
structure HigmanThompsonRep (V : Type u) [Quiver.{v} V] (r : V) where
  /-- Domain finite maximal basis. -/
  domBasis : MaximalBasis V r
  /-- Codomain finite maximal basis. -/
  codBasis : MaximalBasis V r
  /-- Bijection between the domain and codomain bases. -/
  bij : domBasis.paths ≃ codBasis.paths
  /-- Preservation of terminal vertices. -/
  terminus_eq : ∀ b : domBasis.paths, b.1.terminus = (bij b).1.terminus

namespace HigmanThompsonRep

/-- The identity Higman-Thompson representative on a basis `B`. -/
@[expose]
def id (B : MaximalBasis V r) : HigmanThompsonRep V r where
  domBasis := B
  codBasis := B
  bij := Equiv.refl _
  terminus_eq _ := rfl

@[simp]
theorem id_domBasis (B : MaximalBasis V r) : (id B).domBasis = B := by
  rfl

@[simp]
theorem id_codBasis (B : MaximalBasis V r) : (id B).codBasis = B := by
  rfl

theorem id_bij (B : MaximalBasis V r) : (id B).bij = Equiv.refl _ := by
  rfl

/-- The inverse Higman-Thompson representative. -/
@[expose]
def symm (φ : HigmanThompsonRep V r) : HigmanThompsonRep V r where
  domBasis := φ.codBasis
  codBasis := φ.domBasis
  bij := φ.bij.symm
  terminus_eq c := by
    have h := φ.terminus_eq (φ.bij.symm c)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

@[simp]
theorem symm_domBasis (φ : HigmanThompsonRep V r) : φ.symm.domBasis = φ.codBasis := by
  rfl

@[simp]
theorem symm_codBasis (φ : HigmanThompsonRep V r) : φ.symm.codBasis = φ.domBasis := by
  rfl

theorem symm_bij (φ : HigmanThompsonRep V r) : φ.symm.bij = φ.bij.symm := by
  rfl

@[simp]
theorem symm_symm (φ : HigmanThompsonRep V r) : φ.symm.symm = φ := by
  cases φ
  rfl

theorem symm_id (B : MaximalBasis V r) : (id B).symm = id B := by
  rfl

/-- Image of a basis path `b ∈ φ.domBasis.paths` as a `RootedPath V r`. -/
@[expose]
def applyBasis (φ : HigmanThompsonRep V r) (b : φ.domBasis.paths) : RootedPath V r :=
  (φ.bij b).1

theorem applyBasis_def (φ : HigmanThompsonRep V r) (b : φ.domBasis.paths) :
    φ.applyBasis b = (φ.bij b).1 := by
  rfl

@[simp]
theorem id_applyBasis (B : MaximalBasis V r) (b : B.paths) : (id B).applyBasis b = b.1 := by
  rfl

@[simp]
theorem terminus_applyBasis (φ : HigmanThompsonRep V r) (b : φ.domBasis.paths) :
    (φ.applyBasis b).terminus = b.1.terminus :=
  (φ.terminus_eq b).symm

theorem symm_applyBasis (φ : HigmanThompsonRep V r) (c : φ.codBasis.paths) :
    φ.symm.applyBasis c = (φ.bij.symm c).1 := by
  rfl

@[simp]
theorem symm_applyBasis_bij (φ : HigmanThompsonRep V r) (b : φ.domBasis.paths) :
    φ.symm.applyBasis (φ.bij b) = b.1 :=
  congrArg Subtype.val (Equiv.symm_apply_apply φ.bij b)

@[simp]
theorem applyBasis_symm_bij (φ : HigmanThompsonRep V r) (c : φ.codBasis.paths) :
    φ.applyBasis (φ.bij.symm c) = c.1 :=
  congrArg Subtype.val (Equiv.apply_symm_apply φ.bij c)

theorem applyBasis_mem (φ : HigmanThompsonRep V r) (b : φ.domBasis.paths) :
    φ.applyBasis b ∈ φ.codBasis.paths :=
  (φ.bij b).2

/-- Action of a Higman-Thompson representative on any path `q ∈ S(domBasis)` by replacing its
unique basis prefix `b ∈ domBasis` with `φ(b) ∈ codBasis`. -/
noncomputable def applyPath (φ : HigmanThompsonRep V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r))) : RootedPath V r :=
  let b := φ.domBasis.prefixOf hq
  let hb : b ∈ φ.domBasis.paths := φ.domBasis.prefixOf_mem hq
  let s : Quiver.Path b.terminus q.terminus := φ.domBasis.suffixOf hq
  (φ.applyBasis ⟨b, hb⟩).append (transportPath (φ.terminus_eq ⟨b, hb⟩) s)

theorem applyPath_congr (φ : HigmanThompsonRep V r) {b₁ b₂ : φ.domBasis.paths}
    (hb : b₁ = b₂) {w : V} (s₁ : Quiver.Path b₁.1.terminus w)
    (s₂ : Quiver.Path b₂.1.terminus w) (hs : b₁.1.append s₁ = b₂.1.append s₂) :
    (φ.applyBasis b₁).append (transportPath (φ.terminus_eq b₁) s₁) =
      (φ.applyBasis b₂).append (transportPath (φ.terminus_eq b₂) s₂) := by
  subst hb
  obtain rfl := (RootedPath.append_inj_right b₁.1).1 hs
  rfl

theorem applyPath_append (φ : HigmanThompsonRep V r) (b : φ.domBasis.paths)
    {w : V} (s : Quiver.Path b.1.terminus w) :
    φ.applyPath (mem_generatedSubspace_append b.2 s) =
      (φ.applyBasis b).append (transportPath (φ.terminus_eq b) s) := by
  dsimp only [applyPath]
  have hq : b.1.append s ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)) :=
    mem_generatedSubspace_append b.2 s
  have hb_eq : φ.domBasis.prefixOf hq = b.1 :=
    (φ.domBasis.prefixOf_unique hq b.2 (IsPrefix.append_right b.1 s)).symm
  exact φ.applyPath_congr (b₁ := ⟨φ.domBasis.prefixOf hq, φ.domBasis.prefixOf_mem hq⟩) (b₂ := b)
    (Subtype.ext hb_eq) (φ.domBasis.suffixOf hq) s
    (φ.domBasis.prefixOf_append_suffixOf hq)

theorem applyPath_append_of_eq (φ : HigmanThompsonRep V r) (b : φ.domBasis.paths)
    {w : V} (s : Quiver.Path b.1.terminus w) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)))
    (heq : q = b.1.append s) :
    φ.applyPath hq = (φ.applyBasis b).append (transportPath (φ.terminus_eq b) s) := by
  subst heq
  exact φ.applyPath_append b s

theorem append_transportPath_nil (x : RootedPath V r) {w : V} (h : w = x.terminus) :
    x.append (transportPath h Quiver.Path.nil) = x := by
  rcases x with ⟨wx, px⟩
  rw [RootedPath.terminus_mk] at h
  subst h
  exact RootedPath.append_nil ⟨_, px⟩

theorem append_congr_left {x₁ x₂ : RootedPath V r} (hx : x₁ = x₂)
    {w : V} (s : Quiver.Path x₁.terminus w) :
    ∃ s' : Quiver.Path x₂.terminus w, x₁.append s = x₂.append s' := by
  subst hx
  exact ⟨s, rfl⟩

theorem append_eq_of_prefix_eq {b₁ b₂ : RootedPath V r} (hb : b₁ = b₂)
    {w : V} (s : Quiver.Path b₁.terminus w) {q : RootedPath V r} (hq : q = b₁.append s) :
    ∃ s' : Quiver.Path b₂.terminus w, q = b₂.append s' := by
  subst hb
  exact ⟨s, hq⟩

private theorem applyBasis_symm_apply_append_aux (φ : HigmanThompsonRep V r)
    (b' b : φ.codBasis.paths) (hb : b' = b)
    {w : V} (s : Quiver.Path (φ.symm.applyBasis b).terminus w)
    (h1 : (φ.symm.applyBasis b).terminus = b'.1.terminus) :
    b'.1.append (transportPath h1 s) =
    b.1.append (transportPath (φ.symm.terminus_eq b).symm s) := by
  subst hb
  rfl

theorem applyBasis_symm_apply_append (φ : HigmanThompsonRep V r) (b : φ.codBasis.paths)
    {w : V} (s : Quiver.Path (φ.symm.applyBasis b).terminus w) :
    (φ.applyBasis (φ.bij.symm b)).append
      (transportPath (φ.terminus_eq (φ.bij.symm b)) s) =
    b.1.append (transportPath (φ.symm.terminus_eq b).symm s) :=
  applyBasis_symm_apply_append_aux φ (φ.bij (φ.bij.symm b)) b
    (Equiv.apply_symm_apply φ.bij b) s (φ.terminus_eq (φ.bij.symm b))

@[simp]
theorem applyPath_basis (φ : HigmanThompsonRep V r) (b : φ.domBasis.paths) :
    φ.applyPath (mem_generatedSubspace_self b.2) = φ.applyBasis b := by
  rw [φ.applyPath_append_of_eq b Quiver.Path.nil (mem_generatedSubspace_self b.2)
    (RootedPath.append_nil b.1).symm]
  exact append_transportPath_nil (φ.applyBasis b) (φ.terminus_eq b)

@[simp]
theorem id_applyPath (B : MaximalBasis V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace ((id B).domBasis.paths : Set (RootedPath V r))) :
    (id B).applyPath hq = q := by
  rw [mem_generatedSubspace_iff] at hq
  obtain ⟨b, hb, hbq⟩ := hq
  obtain ⟨s, hq_eq⟩ := hbq.exists_append
  rw [(id B).applyPath_append_of_eq ⟨b, hb⟩ s (mem_generatedSubspace_iff.2 ⟨b, hb, hbq⟩) hq_eq]
  exact hq_eq.symm

@[simp]
theorem terminus_applyPath (φ : HigmanThompsonRep V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r))) :
    (φ.applyPath hq).terminus = q.terminus := by
  rw [mem_generatedSubspace_iff] at hq
  obtain ⟨b, hb, hbq⟩ := hq
  obtain ⟨s, hs⟩ := hbq.exists_append
  rw [φ.applyPath_append_of_eq ⟨b, hb⟩ s _ hs, RootedPath.terminus_append, hs,
    RootedPath.terminus_append]

theorem applyPath_mem (φ : HigmanThompsonRep V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r))) :
    φ.applyPath hq ∈ generatedSubspace (φ.codBasis.paths : Set (RootedPath V r)) :=
  mem_generatedSubspace_append (φ.applyBasis_mem _) _

private theorem append_transportPath_eq_of_sub_eq {p : RootedPath V r → Prop}
    (d₁ d₂ : Subtype p) (hd : d₁ = d₂) {w : V} (s : Quiver.Path d₂.1.terminus w)
    (h1 : d₂.1.terminus = d₁.1.terminus) :
    d₁.1.append (transportPath h1 s) = d₂.1.append s := by
  subst hd
  rfl

theorem applyPath_symm_left (φ : HigmanThompsonRep V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r))) :
    φ.symm.applyPath (φ.applyPath_mem hq) = q := by
  have hq' := hq
  rw [mem_generatedSubspace_iff] at hq'
  obtain ⟨b, hbB, hbq⟩ := hq'
  obtain ⟨s, hq_eq⟩ := hbq.exists_append
  have h1 := φ.applyPath_append_of_eq ⟨b, hbB⟩ s hq hq_eq
  rw [φ.symm.applyPath_append_of_eq (φ.bij ⟨b, hbB⟩)
    (transportPath (φ.terminus_eq ⟨b, hbB⟩) s) (φ.applyPath_mem hq) h1]
  refine Eq.trans ?_ hq_eq.symm
  have htr : ∀ {w₁ w₂ w₃ u : V} (h₁ : w₂ = w₁) (h₂ : w₃ = w₂) (s' : Quiver.Path w₃ u),
      transportPath h₁ (transportPath h₂ s') = transportPath (h₂.trans h₁) s' := by
    intro _ _ _ _ h₁ h₂ _; subst h₁ h₂; rfl
  exact (congrArg (fun p => (φ.symm.applyBasis (φ.bij ⟨b, hbB⟩)).append p)
    (htr (φ.symm.terminus_eq (φ.bij ⟨b, hbB⟩)) (φ.terminus_eq ⟨b, hbB⟩) s)).trans
    (append_transportPath_eq_of_sub_eq (φ.bij.symm (φ.bij ⟨b, hbB⟩)) ⟨b, hbB⟩
      (Equiv.symm_apply_apply φ.bij ⟨b, hbB⟩) s
      ((φ.terminus_eq ⟨b, hbB⟩).trans (φ.symm.terminus_eq (φ.bij ⟨b, hbB⟩))))

theorem applyPath_symm_right (φ : HigmanThompsonRep V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (φ.codBasis.paths : Set (RootedPath V r))) :
    φ.applyPath (φ.symm.applyPath_mem hq) = q :=
  φ.symm.applyPath_symm_left hq

/-- Bijection between `S(domBasis)` and `S(codBasis)` induced by a Higman-Thompson
representative. -/
noncomputable def toEquiv (φ : HigmanThompsonRep V r) :
    generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)) ≃
      generatedSubspace (φ.codBasis.paths : Set (RootedPath V r)) where
  toFun p := ⟨φ.applyPath p.2, φ.applyPath_mem p.2⟩
  invFun q := ⟨φ.symm.applyPath q.2, φ.symm.applyPath_mem q.2⟩
  left_inv p := Subtype.ext (φ.applyPath_symm_left p.2)
  right_inv q := Subtype.ext (φ.applyPath_symm_right q.2)

private theorem append_transportPath_prefix_aux {wy w₁ w₂ : V} (py : Quiver.Path r wy)
    (s₁ : Quiver.Path wy w₁) (t : Quiver.Path w₁ w₂) :
    RootedPath.append (⟨wy, py⟩ : RootedPath V r) s₁ ≼ₚ
      RootedPath.append (⟨wy, py⟩ : RootedPath V r) (s₁.comp t) := by
  rw [RootedPath.append_mk, RootedPath.append_mk]
  exact (IsPrefix.mk_iff (py.comp s₁) (py.comp (s₁.comp t))).2
    ⟨t, (RootedPath.path_comp_assoc py s₁ t).symm⟩

private theorem append_transportPath_prefix (y : RootedPath V r) {wb w₁ w₂ : V}
    (hteq : wb = y.terminus) (s₁ : Quiver.Path wb w₁) (t : Quiver.Path w₁ w₂) :
    y.append (transportPath hteq s₁) ≼ₚ y.append (transportPath hteq (s₁.comp t)) := by
  subst hteq
  rcases y with ⟨wy, py⟩
  exact append_transportPath_prefix_aux py s₁ t

private theorem isPrefix_append_cancel_aux {wb w₁ w₂ : V} (pb : Quiver.Path r wb)
    {s₁ : Quiver.Path wb w₁} {s₂ : Quiver.Path wb w₂}
    (h : RootedPath.append (⟨wb, pb⟩ : RootedPath V r) s₁ ≼ₚ
      RootedPath.append (⟨wb, pb⟩ : RootedPath V r) s₂) :
    ∃ t : Quiver.Path w₁ w₂, s₂ = s₁.comp t := by
  obtain ⟨t, ht⟩ := (IsPrefix.mk_iff (pb.comp s₁) (pb.comp s₂)).1 h
  rw [RootedPath.path_comp_assoc] at ht
  exact ⟨t, Quiver.Path.comp_inj_right.1 ht⟩

private theorem isPrefix_append_cancel {b : RootedPath V r} {w₁ w₂ : V}
    {s₁ : Quiver.Path b.terminus w₁} {s₂ : Quiver.Path b.terminus w₂}
    (h : b.append s₁ ≼ₚ b.append s₂) :
    ∃ t : Quiver.Path w₁ w₂, s₂ = s₁.comp t :=
  isPrefix_append_cancel_aux b.2 h

theorem applyPath_mono (φ : HigmanThompsonRep V r)
    {p q : RootedPath V r}
    (hp : p ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)))
    (hq : q ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)))
    (hpq : p ≼ₚ q) :
    φ.applyPath hp ≼ₚ φ.applyPath hq := by
  have hp' := hp
  rw [mem_generatedSubspace_iff] at hp'
  obtain ⟨b, hbB, hbp0⟩ := hp'
  obtain ⟨s₁, hp_eq⟩ := hbp0.exists_append
  have hbp : b ≼ₚ q := by
    have h1 : b ≼ₚ p := by
      rw [hp_eq]
      exact IsPrefix.append_right b s₁
    exact h1.trans hpq
  have hb_eq : φ.domBasis.prefixOf hq = b :=
    (φ.domBasis.prefixOf_unique hq hbB hbp).symm
  obtain ⟨s₂, hq_eq⟩ := (φ.domBasis.prefixOf_le hq).exists_append
  obtain ⟨s₂', hq_eq'⟩ := append_eq_of_prefix_eq hb_eq s₂ hq_eq
  rw [φ.applyPath_append_of_eq ⟨b, hbB⟩ s₁ hp hp_eq,
    φ.applyPath_append_of_eq ⟨b, hbB⟩ s₂' hq hq_eq']
  rw [hp_eq, hq_eq'] at hpq
  obtain ⟨t, ht⟩ := isPrefix_append_cancel hpq
  subst ht
  exact append_transportPath_prefix (φ.applyBasis ⟨b, hbB⟩) (φ.terminus_eq ⟨b, hbB⟩) s₁ t

theorem applyPath_prefix_iff (φ : HigmanThompsonRep V r)
    {p q : RootedPath V r}
    (hp : p ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)))
    (hq : q ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r))) :
    p ≼ₚ q ↔ φ.applyPath hp ≼ₚ φ.applyPath hq := by
  refine ⟨φ.applyPath_mono hp hq, fun h => ?_⟩
  have h' := φ.symm.applyPath_mono (φ.applyPath_mem hp) (φ.applyPath_mem hq) h
  rwa [φ.applyPath_symm_left hp, φ.applyPath_symm_left hq] at h'

@[simp]
theorem toEquiv_apply_val (φ : HigmanThompsonRep V r)
    (p : generatedSubspace (φ.domBasis.paths : Set (RootedPath V r))) :
    (φ.toEquiv p).1 = φ.applyPath p.2 := by
  rfl

/-- Convert a Higman-Thompson representative into an `AlmostAutRep`. -/
@[expose]
noncomputable def toAlmostAutRep [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (φ : HigmanThompsonRep V r) : AlmostAutRep V r where
  domain := generatedSubspace (φ.domBasis.paths : Set (RootedPath V r))
  codomain := generatedSubspace (φ.codBasis.paths : Set (RootedPath V r))
  domCofinite := φ.domBasis.isCofiniteSubspace
  codCofinite := φ.codBasis.isCofiniteSubspace
  toEquiv := φ.toEquiv
  orderIso p q := by
    rw [toEquiv_apply_val, toEquiv_apply_val]
    exact φ.applyPath_prefix_iff p.2 q.2

@[simp]
theorem toAlmostAutRep_domain [∀ v : V, Finite (Σ w : V, v ⟶ w)] (φ : HigmanThompsonRep V r) :
    φ.toAlmostAutRep.domain = generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)) := by
  rfl

@[simp]
theorem toAlmostAutRep_codomain [∀ v : V, Finite (Σ w : V, v ⟶ w)] (φ : HigmanThompsonRep V r) :
    φ.toAlmostAutRep.codomain = generatedSubspace (φ.codBasis.paths : Set (RootedPath V r)) := by
  rfl

@[simp]
theorem toAlmostAutRep_toEquiv_apply [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (φ : HigmanThompsonRep V r) (p : φ.toAlmostAutRep.domain) :
    (φ.toAlmostAutRep.toEquiv p).1 = φ.applyPath p.2 := by
  rfl

/-- Two Higman-Thompson representatives are equivalent when they agree on a cofinite subspace. -/
def EquivRel (φ ψ : HigmanThompsonRep V r) : Prop :=
  ∃ S : Set (RootedPath V r), IsCofiniteSubspace S ∧
    ∃ (hφ : S ⊆ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)))
      (hψ : S ⊆ generatedSubspace (ψ.domBasis.paths : Set (RootedPath V r))),
      ∀ p : S, φ.applyPath (hφ p.2) = ψ.applyPath (hψ p.2)

theorem equivRel_iff_almostAutRep [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (φ ψ : HigmanThompsonRep V r) :
    EquivRel φ ψ ↔ AlmostAutRep.EquivRel φ.toAlmostAutRep ψ.toAlmostAutRep :=
  Iff.rfl

theorem subset_generatedSubspace_of_refines {B C : MaximalBasis V r}
    (hBC : ∀ b ∈ B.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    (C.paths : Set (RootedPath V r)) ⊆ generatedSubspace (B.paths : Set (RootedPath V r)) := by
  intro c hc
  obtain ⟨b, hbB, hbc⟩ := B.maximal c
  rcases hbc with hle | hge
  · exact mem_generatedSubspace_iff.2 ⟨b, hbB, hle⟩
  · obtain ⟨c', hc'C, hbc'⟩ := hBC b hbB
    have hc_eq : c = c' := C.independent.eq_of_le hc hc'C (hge.trans hbc')
    subst hc_eq
    obtain rfl := IsPrefix.antisymm hge hbc'
    exact mem_generatedSubspace_self hbB

/-- Pushforward finite maximal basis `φ(C)` of a refining basis `C` of `φ.domBasis`. -/
noncomputable def pushforwardBasis (φ : HigmanThompsonRep V r) (C : MaximalBasis V r)
    (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) : MaximalBasis V r := by
  classical
  have hC_sub := subset_generatedSubspace_of_refines hC
  let pPaths : Finset (RootedPath V r) :=
    C.paths.attach.image (fun c => φ.applyPath (hC_sub c.2))
  have hp_ind : IsIndependent (pPaths : Set (RootedPath V r)) := by
    rw [isIndependent_iff]
    intro x y hx hy hxy
    simp only [pPaths, Finset.coe_image, Finset.coe_attach, Set.mem_image,
      Set.mem_univ, true_and, Subtype.exists] at hx hy
    rcases hx with ⟨c₁, hc₁, rfl⟩
    rcases hy with ⟨c₂, hc₂, rfl⟩
    have hc₁₂ := (φ.applyPath_prefix_iff (hC_sub hc₁) (hC_sub hc₂)).2 hxy
    have heq := C.independent.eq_of_le hc₁ hc₂ hc₁₂
    subst heq
    rfl
  have hp_max : ∀ q : RootedPath V r, ∃ b ∈ pPaths, b ≼ₚ q ∨ q ≼ₚ b := by
    intro q
    obtain ⟨b₁, hb₁B, hcomp₁⟩ := φ.codBasis.maximal q
    rcases hcomp₁ with hb₁q | hqb₁
    · have hq' : q ∈ generatedSubspace (φ.codBasis.paths : Set (RootedPath V r)) :=
        mem_generatedSubspace_iff.2 ⟨b₁, hb₁B, hb₁q⟩
      let q' := φ.symm.applyPath hq'
      obtain ⟨c, hcC, hcomp₂⟩ := C.maximal q'
      refine ⟨φ.applyPath (hC_sub hcC),
        Finset.mem_image.2 ⟨⟨c, hcC⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      rcases hcomp₂ with hcq' | hq'c
      · left
        have h := (φ.applyPath_prefix_iff (hC_sub hcC) (φ.symm.applyPath_mem hq')).1 hcq'
        rwa [φ.applyPath_symm_right hq'] at h
      · right
        have h := (φ.applyPath_prefix_iff (φ.symm.applyPath_mem hq') (hC_sub hcC)).1 hq'c
        rwa [φ.applyPath_symm_right hq'] at h
    · obtain ⟨c, hcC, hφb₁c⟩ :=
        hC (φ.symm.applyBasis ⟨b₁, hb₁B⟩) (φ.symm.applyBasis_mem ⟨b₁, hb₁B⟩)
      refine ⟨φ.applyPath (hC_sub hcC),
        Finset.mem_image.2 ⟨⟨c, hcC⟩, Finset.mem_attach _ _, rfl⟩, Or.inr (hqb₁.trans ?_)⟩
      have hb₁_mem : b₁ ∈ generatedSubspace (φ.codBasis.paths : Set (RootedPath V r)) :=
        mem_generatedSubspace_self hb₁B
      have hb₁_eq : b₁ = φ.applyPath (φ.symm.applyPath_mem hb₁_mem) :=
        (φ.applyPath_symm_right hb₁_mem).symm
      rw [hb₁_eq]
      refine (φ.applyPath_prefix_iff (φ.symm.applyPath_mem hb₁_mem) (hC_sub hcC)).1 ?_
      rw [applyPath_basis φ.symm ⟨b₁, hb₁B⟩]
      exact hφb₁c
  exact ⟨pPaths, hp_ind, hp_max⟩

theorem mem_pushforwardBasis_iff (φ : HigmanThompsonRep V r) (C : MaximalBasis V r)
    (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) (q : RootedPath V r) :
    q ∈ (pushforwardBasis φ C hC).paths ↔
      ∃ (c : RootedPath V r) (hc : c ∈ C.paths),
        φ.applyPath (subset_generatedSubspace_of_refines hC hc) = q := by
  classical
  simp only [pushforwardBasis, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]

/-- Canonical bijection between `C` and `pushforwardBasis φ C hC`. -/
noncomputable def pushforwardEquiv (φ : HigmanThompsonRep V r) (C : MaximalBasis V r)
    (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    C.paths ≃ (pushforwardBasis φ C hC).paths := by
  let hC_sub := subset_generatedSubspace_of_refines hC
  let toFun : C.paths → (pushforwardBasis φ C hC).paths := fun c =>
    ⟨φ.applyPath (hC_sub c.2), (mem_pushforwardBasis_iff φ C hC _).2 ⟨c.1, c.2, rfl⟩⟩
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro c₁ c₂ h
    have hval : φ.applyPath (hC_sub c₁.2) = φ.applyPath (hC_sub c₂.2) := congrArg Subtype.val h
    have hsub :
        (⟨φ.applyPath (hC_sub c₁.2), φ.applyPath_mem (hC_sub c₁.2)⟩ :
          { x // x ∈ generatedSubspace (φ.codBasis.paths : Set (RootedPath V r)) }) =
        ⟨φ.applyPath (hC_sub c₂.2), φ.applyPath_mem (hC_sub c₂.2)⟩ :=
      Subtype.ext hval
    have hc := congrArg
      (fun x : { x // x ∈ generatedSubspace (φ.codBasis.paths : Set (RootedPath V r)) } =>
        φ.symm.applyPath x.2) hsub
    dsimp only at hc
    rw [φ.applyPath_symm_left, φ.applyPath_symm_left] at hc
    exact Subtype.ext hc
  · intro y
    obtain ⟨c, hc, hceq⟩ := (mem_pushforwardBasis_iff φ C hC y.1).1 y.2
    exact ⟨⟨c, hc⟩, Subtype.ext hceq⟩

@[simp]
theorem pushforwardEquiv_apply_val (φ : HigmanThompsonRep V r) (C : MaximalBasis V r)
    (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) (c : C.paths) :
    (pushforwardEquiv φ C hC c).1 =
      φ.applyPath (subset_generatedSubspace_of_refines hC c.2) := by
  rfl

theorem pushforwardEquiv_symm_apply_of_eq (φ : HigmanThompsonRep V r) (C : MaximalBasis V r)
    (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    {x : (pushforwardBasis φ C hC).paths} {c : C.paths}
    (hx : x.1 = φ.applyPath (subset_generatedSubspace_of_refines hC c.2)) :
    (pushforwardEquiv φ C hC).symm x = c :=
  (Equiv.symm_apply_eq _).2 (Subtype.ext hx)

/-- Pullback/pushforward composition of two Higman-Thompson representatives along a common
refinement `C` of `φ.codBasis` and `ψ.domBasis`. -/
noncomputable def compAlongRefinement (ψ φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r)
    (hC₂ : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    (hC₃ : ∀ b ∈ ψ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) : HigmanThompsonRep V r where
  domBasis := pushforwardBasis φ.symm C hC₂
  codBasis := pushforwardBasis ψ C hC₃
  bij := (pushforwardEquiv φ.symm C hC₂).symm.trans (pushforwardEquiv ψ C hC₃)
  terminus_eq x := by
    have hC₂' : ∀ b ∈ φ.symm.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c := hC₂
    obtain ⟨c, rfl⟩ := (pushforwardEquiv φ.symm C hC₂').surjective x
    change (pushforwardEquiv φ.symm C hC₂' c).1.terminus =
      (pushforwardEquiv ψ C hC₃
        ((pushforwardEquiv φ.symm C hC₂').symm (pushforwardEquiv φ.symm C hC₂' c))).1.terminus
    rw [Equiv.symm_apply_apply, pushforwardEquiv_apply_val, pushforwardEquiv_apply_val,
      terminus_applyPath, terminus_applyPath]

/-- Equivalence from `C.paths` onto `(compAlongRefinement ψ φ C hC₂ hC₃).domBasis.paths`. -/
noncomputable def compAlongRefinementDomEquiv (ψ φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r)
    (hC₂ : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    (hC₃ : ∀ b ∈ ψ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    C.paths ≃ (compAlongRefinement ψ φ C hC₂ hC₃).domBasis.paths :=
  pushforwardEquiv φ.symm C hC₂

@[simp]
theorem compAlongRefinementDomEquiv_apply_val (ψ φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r)
    (hC₂ : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    (hC₃ : ∀ b ∈ ψ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) (c : C.paths) :
    (compAlongRefinementDomEquiv ψ φ C hC₂ hC₃ c).1 =
      φ.symm.applyPath (subset_generatedSubspace_of_refines hC₂ c.2) := by
  rfl

theorem compAlongRefinement_domBasis_mem (ψ φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r)
    (hC₂ : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    (hC₃ : ∀ b ∈ ψ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) (c : C.paths) :
    φ.symm.applyPath (subset_generatedSubspace_of_refines hC₂ c.2) ∈
      (compAlongRefinement ψ φ C hC₂ hC₃).domBasis.paths :=
  (compAlongRefinementDomEquiv ψ φ C hC₂ hC₃ c).2

theorem mem_compAlongRefinement_domBasis_iff (ψ φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r)
    (hC₂ : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    (hC₃ : ∀ b ∈ ψ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) (q : RootedPath V r) :
    q ∈ (compAlongRefinement ψ φ C hC₂ hC₃).domBasis.paths ↔
      ∃ (c : RootedPath V r) (hc : c ∈ C.paths),
        φ.symm.applyPath (subset_generatedSubspace_of_refines hC₂ hc) = q :=
  mem_pushforwardBasis_iff φ.symm C hC₂ q

@[simp]
theorem compAlongRefinement_applyBasis_domEquiv (ψ φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r)
    (hC₂ : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    (hC₃ : ∀ b ∈ ψ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) (c : C.paths) :
    (compAlongRefinement ψ φ C hC₂ hC₃).applyBasis
        (compAlongRefinementDomEquiv ψ φ C hC₂ hC₃ c) =
      ψ.applyPath (subset_generatedSubspace_of_refines hC₃ c.2) := by
  have hC₂' : ∀ b ∈ φ.symm.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c := hC₂
  dsimp only [compAlongRefinement, compAlongRefinementDomEquiv, applyBasis]
  rw [Equiv.trans_apply]
  change (pushforwardEquiv ψ C hC₃
    ((pushforwardEquiv φ.symm C hC₂').symm (pushforwardEquiv φ.symm C hC₂' c))).1 = _
  rw [Equiv.symm_apply_apply, pushforwardEquiv_apply_val]

/-- Restricting a Higman-Thompson representative `φ` to a refining finite maximal basis `C` of
`φ.domBasis`. -/
@[expose]
noncomputable def restrictDom (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    HigmanThompsonRep V r where
  domBasis := C
  codBasis := pushforwardBasis φ C hC
  bij := pushforwardEquiv φ C hC
  terminus_eq c := by
    rw [pushforwardEquiv_apply_val, terminus_applyPath]

/-- Restricting a Higman-Thompson representative `φ` to a refining finite maximal basis `C` of
`φ.codBasis`. -/
@[expose]
noncomputable def restrictCod (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    HigmanThompsonRep V r :=
  (φ.symm.restrictDom C hC).symm

@[simp]
theorem restrictDom_domBasis (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    (φ.restrictDom C hC).domBasis = C := by
  rfl

@[simp]
theorem restrictDom_codBasis (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    (φ.restrictDom C hC).codBasis = pushforwardBasis φ C hC := by
  rfl

@[simp]
theorem restrictDom_bij (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    (φ.restrictDom C hC).bij = pushforwardEquiv φ C hC := by
  rfl

@[simp]
theorem restrictDom_applyBasis (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    (c : C.paths) :
    (φ.restrictDom C hC).applyBasis c =
      φ.applyPath (subset_generatedSubspace_of_refines hC c.2) := by
  rfl

@[simp]
theorem restrictCod_symm (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    (φ.restrictCod C hC).symm = φ.symm.restrictDom C hC := by
  rfl

@[simp]
theorem restrictCod_domBasis (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    (φ.restrictCod C hC).domBasis = pushforwardBasis φ.symm C hC := by
  rfl

@[simp]
theorem restrictCod_codBasis (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    (φ.restrictCod C hC).codBasis = C := by
  rfl

@[simp]
theorem restrictCod_bij (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    (φ.restrictCod C hC).bij = (pushforwardEquiv φ.symm C hC).symm := by
  rfl

theorem restrictCod_applyBasis_symm_bij (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    (c : C.paths) :
    (φ.restrictCod C hC).applyBasis ((φ.restrictCod C hC).bij.symm c) = c.1 :=
  applyBasis_symm_bij (φ.restrictCod C hC) c

theorem restrictCod_symm_bij_apply_val (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    (c : C.paths) :
    ((φ.restrictCod C hC).bij.symm c).1 =
      φ.symm.applyPath (subset_generatedSubspace_of_refines hC c.2) := by
  have hC' : ∀ b ∈ φ.symm.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c := hC
  exact pushforwardEquiv_apply_val φ.symm C hC' c

@[simp]
theorem compAlongRefinement_domBasis (ψ φ : HigmanThompsonRep V r) (C : MaximalBasis V r)
    (hC₂ : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    (hC₃ : ∀ b ∈ ψ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    (compAlongRefinement ψ φ C hC₂ hC₃).domBasis = pushforwardBasis φ.symm C hC₂ := by
  rfl

@[simp]
theorem compAlongRefinement_codBasis (ψ φ : HigmanThompsonRep V r) (C : MaximalBasis V r)
    (hC₂ : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    (hC₃ : ∀ b ∈ ψ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    (compAlongRefinement ψ φ C hC₂ hC₃).codBasis = pushforwardBasis ψ C hC₃ := by
  rfl

private theorem append_assoc_of_eq_aux {wb wc wa : V}
    {pb : Quiver.Path r wb} {pc : Quiver.Path r wc} {pa : Quiver.Path r wa}
    {t : Quiver.Path wb wc} (ht : (⟨wc, pc⟩ : RootedPath V r) = RootedPath.append ⟨wb, pb⟩ t)
    {s : Quiver.Path wc wa} (hs : (⟨wa, pa⟩ : RootedPath V r) = RootedPath.append ⟨wc, pc⟩ s) :
    (⟨wa, pa⟩ : RootedPath V r) = RootedPath.append ⟨wb, pb⟩ (t.comp s) := by
  rw [RootedPath.append_mk] at ht hs ⊢
  obtain ⟨_, hpc⟩ := Sigma.mk.inj_iff.1 ht
  obtain rfl := eq_of_heq hpc
  obtain ⟨_, hpa⟩ := Sigma.mk.inj_iff.1 hs
  obtain rfl := eq_of_heq hpa
  exact congrArg (Sigma.mk wa) (RootedPath.path_comp_assoc pb t s)

theorem toAlmostAutRep_restrictDom [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (φ : HigmanThompsonRep V r) (C : MaximalBasis V r)
    (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    AlmostAutRep.EquivRel (φ.restrictDom C hC).toAlmostAutRep φ.toAlmostAutRep := by
  have hC_sub := subset_generatedSubspace_of_refines hC
  refine ⟨generatedSubspace (C.paths : Set (RootedPath V r)),
    C.isCofiniteSubspace, Set.Subset.rfl, fun q hq => ?_, fun p => ?_⟩
  · rw [mem_generatedSubspace_iff] at hq
    obtain ⟨c, hcC, hcq⟩ := hq
    exact generatedSubspace_upward (hC_sub hcC) hcq
  · have hp : p.1 ∈ generatedSubspace (C.paths : Set (RootedPath V r)) := p.2
    rw [mem_generatedSubspace_iff] at hp
    obtain ⟨c, hcC, hcp⟩ := hp
    obtain ⟨s, hs⟩ := hcp.exists_append
    have hcC' : c ∈ C.paths := Finset.mem_coe.1 hcC
    have hq_sub : p.1 ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)) :=
      generatedSubspace_upward (hC_sub hcC) hcp
    rw [toAlmostAutRep_toEquiv_apply, toAlmostAutRep_toEquiv_apply (φ := φ)]
    rw [(φ.restrictDom C hC).applyPath_append_of_eq ⟨c, hcC'⟩ s p.2 hs]
    have h_app : (φ.restrictDom C hC).applyBasis ⟨c, hcC'⟩ =
        φ.applyPath (hC_sub hcC) := restrictDom_applyBasis φ C hC ⟨c, hcC'⟩
    have hc_sub := hC_sub hcC
    rw [mem_generatedSubspace_iff] at hc_sub
    obtain ⟨b, hbB, hbc⟩ := hc_sub
    obtain ⟨t, ht⟩ := hbc.exists_append
    have happ_c := φ.applyPath_append_of_eq ⟨b, hbB⟩ t (hC_sub hcC) ht
    have hs_eq : p.1 = b.append (t.comp s) :=
      append_assoc_of_eq_aux (pb := b.2) (pc := c.2) (pa := p.1.2) ht hs
    rw [φ.applyPath_append_of_eq ⟨b, hbB⟩ (t.comp s) hq_sub hs_eq]
    have htr_eq : ∀ {y₁ y₂ : RootedPath V r} {w₀ w : V}
        (hy : y₁ = y₂) (h₁ : w₀ = y₁.terminus) (h₂ : w₀ = y₂.terminus)
        (s : Quiver.Path w₀ w),
        y₁.append (transportPath h₁ s) = y₂.append (transportPath h₂ s) := by
      intro _ _ _ _ hy _ _ _; subst hy; rfl
    refine (htr_eq h_app ((φ.restrictDom C hC).terminus_eq ⟨c, hcC'⟩)
      (terminus_applyPath φ (hC_sub hcC)).symm s).trans ?_
    refine (htr_eq happ_c (terminus_applyPath φ (hC_sub hcC)).symm
      (congrArg RootedPath.terminus happ_c).symm s).trans ?_
    exact (RootedPath.append_assoc (φ.applyBasis ⟨b, hbB⟩)
      (transportPath (φ.terminus_eq ⟨b, hbB⟩) t) _).trans
      (congrArg (fun p => (φ.applyBasis ⟨b, hbB⟩).append p)
        (transportPath_comp (φ.terminus_eq ⟨b, hbB⟩) t s).symm)

/-- Composition of two Higman-Thompson representatives via common refinement. -/
noncomputable def compRep [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (ψ φ : HigmanThompsonRep V r) : HigmanThompsonRep V r :=
  let h := MaximalBasis.exists_common_refinement φ.codBasis ψ.domBasis
  compAlongRefinement ψ φ h.choose h.choose_spec.1 h.choose_spec.2

theorem compRep_eq_compAlongRefinement [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (ψ φ : HigmanThompsonRep V r) :
    ∃ (C : MaximalBasis V r)
      (hC₂ : ∀ b ∈ φ.codBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c)
      (hC₃ : ∀ b ∈ ψ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c),
      compRep ψ φ = compAlongRefinement ψ φ C hC₂ hC₃ :=
  ⟨_, _, _, rfl⟩

theorem toAlmostAutRep_id [∀ v : V, Finite (Σ w : V, v ⟶ w)] :
    AlmostAutRep.EquivRel (id (MaximalBasis.root r)).toAlmostAutRep (AlmostAutRep.id r) := by
  refine ⟨generatedSubspace ((MaximalBasis.root r).paths : Set (RootedPath V r)),
    (MaximalBasis.root r).isCofiniteSubspace, Set.Subset.rfl, fun _ _ => Set.mem_univ _,
    fun p => ?_⟩
  have hp := p.2
  rw [mem_generatedSubspace_iff] at hp
  obtain ⟨b, hb, hbp⟩ := hp
  obtain ⟨s, hq_eq⟩ := hbp.exists_append
  rw [Finset.mem_coe, MaximalBasis.paths_root, Finset.mem_singleton] at hb
  have hb' : b = RootedPath.nil r := hb
  subst hb'
  have hmem : RootedPath.nil r ∈ (id (MaximalBasis.root r)).domBasis.paths := by
    rw [id_domBasis, MaximalBasis.paths_root]
    exact Finset.mem_singleton_self _
  rw [toAlmostAutRep_toEquiv_apply, AlmostAutRep.id_toEquiv_apply]
  rw [(id (MaximalBasis.root r)).applyPath_append_of_eq ⟨RootedPath.nil r, hmem⟩ s p.2 hq_eq]
  exact hq_eq.symm

theorem toAlmostAutRep_symm [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (φ : HigmanThompsonRep V r) :
    AlmostAutRep.EquivRel φ.symm.toAlmostAutRep φ.toAlmostAutRep.symm :=
  ⟨generatedSubspace (φ.codBasis.paths : Set (RootedPath V r)),
    φ.codBasis.isCofiniteSubspace, Set.Subset.rfl, Set.Subset.rfl, fun _ => rfl⟩

private theorem append_eq_of_eq_append {x a : RootedPath V r} {vc w : V}
    {t : Quiver.Path a.terminus vc} (happ : x = a.append t)
    (s : Quiver.Path vc w) :
    x.append (transportPath (congrArg RootedPath.terminus happ).symm s) = a.append (t.comp s) := by
  subst happ
  exact RootedPath.append_assoc a t s

private theorem applyPath_congr_rep {φ₁ φ₂ : HigmanThompsonRep V r} (h : φ₁ = φ₂)
    {q : RootedPath V r}
    (h₁ : q ∈ generatedSubspace (φ₁.domBasis.paths : Set (RootedPath V r)))
    (h₂ : q ∈ generatedSubspace (φ₂.domBasis.paths : Set (RootedPath V r))) :
    φ₁.applyPath h₁ = φ₂.applyPath h₂ := by
  subst h
  rfl

theorem toAlmostAutRep_comp [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (ψ φ : HigmanThompsonRep V r) :
    AlmostAutRep.EquivRel (compRep ψ φ).toAlmostAutRep
      (AlmostAutRep.comp ψ.toAlmostAutRep φ.toAlmostAutRep) := by
  classical
  obtain ⟨C, hC₂, hC₃, hcomp_eq⟩ := compRep_eq_compAlongRefinement ψ φ
  have hC_sub_cod := subset_generatedSubspace_of_refines hC₂
  have hC_sub_dom := subset_generatedSubspace_of_refines hC₃
  have hstep : ∀ (c : C.paths) {w : V} (s : Quiver.Path c.1.terminus w),
      ∃ (hmem_dom : (φ.symm.applyPath (hC_sub_cod c.2)).append s ∈
          generatedSubspace (φ.domBasis.paths : Set (RootedPath V r))),
        φ.applyPath hmem_dom = c.1.append s := by
    rintro ⟨c, hcC⟩ w s
    have hc_sub := hC_sub_cod hcC
    rw [mem_generatedSubspace_iff] at hc_sub
    obtain ⟨b₂, hb₂B', hbc⟩ := hc_sub
    obtain ⟨t, hct⟩ := hbc.exists_append
    have hb₂B : b₂ ∈ φ.codBasis.paths := Finset.mem_coe.1 hb₂B'
    let b₂' : φ.codBasis.paths := ⟨b₂, hb₂B⟩
    have happ : φ.symm.applyPath (hC_sub_cod hcC) =
        (φ.symm.applyBasis b₂').append (transportPath (φ.symm.terminus_eq b₂') t) :=
      φ.symm.applyPath_append_of_eq b₂' t (hC_sub_cod hcC) hct
    have hconcat : (φ.symm.applyPath (hC_sub_cod hcC)).append s =
        (φ.bij.symm b₂').1.append ((transportPath (φ.symm.terminus_eq b₂') t).comp s) :=
      append_eq_of_eq_append happ s
    have hmem_dom : (φ.symm.applyPath (hC_sub_cod hcC)).append s ∈
        generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)) :=
      hconcat ▸ mem_generatedSubspace_append (φ.symm.applyBasis_mem b₂') _
    refine ⟨hmem_dom, ?_⟩
    refine (φ.applyPath_append_of_eq (φ.bij.symm b₂')
      ((transportPath (φ.symm.terminus_eq b₂') t).comp s) hmem_dom hconcat).trans ?_
    refine (congrArg (fun p => (φ.applyBasis (φ.bij.symm b₂')).append p)
      (transportPath_comp (φ.terminus_eq (φ.bij.symm b₂'))
        (transportPath (φ.symm.terminus_eq b₂') t) s)).trans ?_
    refine (RootedPath.append_assoc (φ.applyBasis (φ.bij.symm b₂'))
      (transportPath (φ.terminus_eq (φ.bij.symm b₂')) (transportPath (φ.symm.terminus_eq b₂') t))
      s).symm.trans ?_
    have htr_eq : ∀ {y₁ y₂ : RootedPath V r} {w₀ w : V}
        (hy : y₁ = y₂) (h₁ : w₀ = y₁.terminus) (h₂ : w₀ = y₂.terminus)
        (s : Quiver.Path w₀ w),
        y₁.append (transportPath h₁ s) = y₂.append (transportPath h₂ s) := by
      intro _ _ _ _ hy _ _ _; subst hy; rfl
    refine (htr_eq
      (applyBasis_symm_apply_append φ b₂' (transportPath (φ.symm.terminus_eq b₂') t))
      rfl (congrArg RootedPath.terminus
        (applyBasis_symm_apply_append φ b₂'
          (transportPath (φ.symm.terminus_eq b₂') t))).symm s).trans ?_
    dsimp only [symm, applyBasis]
    have hss : ∀ {w₁ w₂ u : V} (h : w₁ = w₂) (s' : Quiver.Path w₁ u),
        transportPath h.symm (transportPath h s') = s' := by
      intro _ _ _ h _; subst h; rfl
    exact (congrArg (fun p => (b₂'.1.append p).append s) (hss _ t)).trans
      (htr_eq hct.symm rfl (congrArg RootedPath.terminus hct.symm).symm s)
  refine ⟨generatedSubspace ((compRep ψ φ).domBasis.paths : Set (RootedPath V r)),
    (compRep ψ φ).domBasis.isCofiniteSubspace, Set.Subset.rfl, ?_, ?_⟩
  · intro q hq
    rw [hcomp_eq] at hq
    rw [mem_generatedSubspace_iff] at hq
    obtain ⟨b, hbB, hbq⟩ := hq
    obtain ⟨s, hq_eq⟩ := hbq.exists_append
    obtain ⟨c, hcC, hb_eq⟩ := (mem_compAlongRefinement_domBasis_iff ψ φ C hC₂ hC₃ b).1 hbB
    obtain ⟨s₁, hq_eq₁⟩ := append_eq_of_prefix_eq hb_eq.symm s hq_eq
    obtain ⟨hmem_dom, hφq⟩ := hstep ⟨c, hcC⟩ s₁
    rw [hq_eq₁]
    refine ⟨hmem_dom, ?_⟩
    change φ.applyPath hmem_dom ∈ generatedSubspace (ψ.domBasis.paths : Set (RootedPath V r))
    rw [hφq]
    exact generatedSubspace_upward (hC_sub_dom hcC) (IsPrefix.append_right c s₁)
  · intro p
    have hp_val : p.1 ∈
        generatedSubspace ((compAlongRefinement ψ φ C hC₂ hC₃).domBasis.paths :
          Set (RootedPath V r)) := by
      rw [← hcomp_eq]
      exact p.2
    have hp := hp_val
    rw [mem_generatedSubspace_iff] at hp
    obtain ⟨b, hbB, hbp⟩ := hp
    obtain ⟨s, hq_eq⟩ := hbp.exists_append
    obtain ⟨c, hcC, hb_eq⟩ := (mem_compAlongRefinement_domBasis_iff ψ φ C hC₂ hC₃ b).1 hbB
    obtain ⟨s₁, hq_eq₁⟩ := append_eq_of_prefix_eq hb_eq.symm s hq_eq
    let c' : C.paths := ⟨c, hcC⟩
    let x₀ := compAlongRefinementDomEquiv ψ φ C hC₂ hC₃ c'
    obtain ⟨hmem_dom, hφq⟩ := hstep c' s₁
    have hq_φ : p.1 ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)) :=
      hq_eq₁ ▸ hmem_dom
    have hφq' : φ.applyPath hq_φ = c'.1.append s₁ := by
      have harg_eq : (⟨p.1, hq_φ⟩ :
          { x // x ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)) }) =
          ⟨(φ.symm.applyPath (hC_sub_cod c'.2)).append s₁, hmem_dom⟩ := Subtype.ext hq_eq₁
      exact (congrArg
        (fun y : { x // x ∈ generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)) } =>
          φ.applyPath y.2) harg_eq).trans hφq
    have hψ_mem : (φ.toAlmostAutRep.toEquiv ⟨p.1, hq_φ⟩).1 ∈
        generatedSubspace (ψ.domBasis.paths : Set (RootedPath V r)) := by
      rw [toAlmostAutRep_toEquiv_apply, hφq']
      exact generatedSubspace_upward (hC_sub_dom c'.2) (IsPrefix.append_right c'.1 s₁)
    have hψ_arg :
        (⟨(φ.toAlmostAutRep.toEquiv ⟨p.1, hq_φ⟩).1, hψ_mem⟩ :
          { x // x ∈ generatedSubspace (ψ.domBasis.paths : Set (RootedPath V r)) }) =
        ⟨c'.1.append s₁,
          generatedSubspace_upward (hC_sub_dom c'.2) (IsPrefix.append_right c'.1 s₁)⟩ := by
      apply Subtype.ext
      rw [toAlmostAutRep_toEquiv_apply]
      exact hφq'
    rw [toAlmostAutRep_toEquiv_apply,
      AlmostAutRep.comp_toEquiv_apply ψ.toAlmostAutRep φ.toAlmostAutRep hq_φ hψ_mem,
      toAlmostAutRep_toEquiv_apply (φ := ψ)]
    have hcomp_app := applyPath_congr_rep hcomp_eq p.2 hp_val
    rw [hcomp_app]
    refine Eq.trans ?_ (congrArg
      (fun y : { x // x ∈ generatedSubspace _ } => ψ.applyPath y.2) hψ_arg).symm
    rw [(compAlongRefinement ψ φ C hC₂ hC₃).applyPath_append_of_eq x₀ s₁ hp_val hq_eq₁]
    have hc_dom := hC_sub_dom c'.2
    rw [mem_generatedSubspace_iff] at hc_dom
    obtain ⟨b₃, hb₃B', hbc₃⟩ := hc_dom
    obtain ⟨t₃, hct₃⟩ := hbc₃.exists_append
    have hb₃B : b₃ ∈ ψ.domBasis.paths := Finset.mem_coe.1 hb₃B'
    have happ₃ : ψ.applyPath (hC_sub_dom c'.2) =
        (ψ.applyBasis ⟨b₃, hb₃B⟩).append (transportPath (ψ.terminus_eq ⟨b₃, hb₃B⟩) t₃) :=
      ψ.applyPath_append_of_eq ⟨b₃, hb₃B⟩ t₃ (hC_sub_dom c'.2) hct₃
    have hconcat₃ : c'.1.append s₁ = b₃.append (t₃.comp s₁) :=
      append_eq_of_eq_append hct₃ s₁
    rw [ψ.applyPath_append_of_eq ⟨b₃, hb₃B⟩ (t₃.comp s₁) _ hconcat₃]
    have htr_eq : ∀ {y₁ y₂ : RootedPath V r} {w₀ w : V}
        (hy : y₁ = y₂) (h₁ : w₀ = y₁.terminus) (h₂ : w₀ = y₂.terminus)
        (s : Quiver.Path w₀ w),
        y₁.append (transportPath h₁ s) = y₂.append (transportPath h₂ s) := by
      intro _ _ _ _ hy _ _ _; subst hy; rfl
    refine (htr_eq (compAlongRefinement_applyBasis_domEquiv ψ φ C hC₂ hC₃ c').symm
      (terminus_applyPath ψ (hC_sub_dom c'.2)).symm
      ((compAlongRefinement ψ φ C hC₂ hC₃).terminus_eq x₀) s₁).symm.trans ?_
    refine (htr_eq happ₃ (terminus_applyPath ψ (hC_sub_dom c'.2)).symm
      (congrArg RootedPath.terminus happ₃).symm s₁).trans ?_
    exact (RootedPath.append_assoc (ψ.applyBasis ⟨b₃, hb₃B⟩)
      (transportPath (ψ.terminus_eq ⟨b₃, hb₃B⟩) t₃) _).trans
      (congrArg (fun p => (ψ.applyBasis ⟨b₃, hb₃B⟩).append p)
        (transportPath_comp (ψ.terminus_eq ⟨b₃, hb₃B⟩) t₃ s₁).symm)

end HigmanThompsonRep

/-- The Higman-Thompson group `HT(T(G, r))` realized as the subgroup of `AlmostAutGroup V r`
consisting of classes admitting a Higman-Thompson representative. -/
def higmanThompsonSubgroup (V : Type u) [Quiver.{v} V] (r : V)
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] : Subgroup (AlmostAutGroup V r) where
  carrier := { g : AlmostAutGroup V r | ∃ φ : HigmanThompsonRep V r, ⟦φ.toAlmostAutRep⟧ = g }
  one_mem' := ⟨HigmanThompsonRep.id (MaximalBasis.root r),
    Quotient.sound HigmanThompsonRep.toAlmostAutRep_id⟩
  mul_mem' := by
    rintro _ _ ⟨ψ, rfl⟩ ⟨φ, rfl⟩
    exact ⟨HigmanThompsonRep.compRep ψ φ,
      Quotient.sound (HigmanThompsonRep.toAlmostAutRep_comp ψ φ)⟩
  inv_mem' := by
    rintro _ ⟨φ, rfl⟩
    exact ⟨φ.symm, Quotient.sound (HigmanThompsonRep.toAlmostAutRep_symm φ)⟩

/-- The Higman-Thompson group `HT(T(G, r))` of the unfolding tree `T(G, r)`. -/
abbrev HigmanThompsonGroup (V : Type u) [Quiver.{v} V] (r : V)
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] : Type max u v :=
  higmanThompsonSubgroup V r

/-- Canonical element of `HT(T(G, r))` represented by a Higman-Thompson representative `φ`. -/
noncomputable def HigmanThompsonRep.toGroup [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (φ : HigmanThompsonRep V r) : HigmanThompsonGroup V r :=
  ⟨⟦φ.toAlmostAutRep⟧, ⟨φ, rfl⟩⟩

theorem HigmanThompsonRep.toGroup_val [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (φ : HigmanThompsonRep V r) :
    (φ.toGroup : AlmostAutGroup V r) = ⟦φ.toAlmostAutRep⟧ := by
  rfl

theorem HigmanThompsonGroup.exists_rep [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (g : HigmanThompsonGroup V r) :
    ∃ φ : HigmanThompsonRep V r, φ.toGroup = g :=
  ⟨g.2.choose, Subtype.ext g.2.choose_spec⟩

theorem HigmanThompsonRep.toGroup_eq_iff [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (φ ψ : HigmanThompsonRep V r) :
    φ.toGroup = ψ.toGroup ↔ HigmanThompsonRep.EquivRel φ ψ :=
  ⟨fun h => Quotient.exact (congrArg Subtype.val h), fun h => Subtype.ext (Quotient.sound h)⟩

@[simp]
theorem HigmanThompsonRep.toGroup_id [∀ v : V, Finite (Σ w : V, v ⟶ w)] :
    (HigmanThompsonRep.id (MaximalBasis.root r)).toGroup = 1 :=
  Subtype.ext (Quotient.sound HigmanThompsonRep.toAlmostAutRep_id)

@[simp]
theorem HigmanThompsonRep.toGroup_symm [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (φ : HigmanThompsonRep V r) :
    φ.symm.toGroup = φ.toGroup⁻¹ :=
  Subtype.ext (Quotient.sound (HigmanThompsonRep.toAlmostAutRep_symm φ))

@[simp]
theorem HigmanThompsonRep.toGroup_compRep [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (ψ φ : HigmanThompsonRep V r) :
    (HigmanThompsonRep.compRep ψ φ).toGroup = ψ.toGroup * φ.toGroup :=
  Subtype.ext (Quotient.sound (HigmanThompsonRep.toAlmostAutRep_comp ψ φ))

end HigmanThompson

end Papers.arxiv_2504_01363
