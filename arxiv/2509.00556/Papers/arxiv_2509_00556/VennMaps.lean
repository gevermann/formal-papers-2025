module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kariane Calta, Sarah Covey, Timothy E.
   Goldberg, Lauren L. Rose, Daniel Rose-Levine, "Affine Equivalence of Subsets of
   $\mathbb{F}_2^n$ via Venn Diagrams and Applications to Sidon Sets", arXiv:2509.00556 (v1),
   https://arxiv.org/abs/2509.00556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00556.VennRegions

/-!
# Maps Between Venn Regions and $(\mathcal{V}, \mathcal{W})$-Isomorphisms

This module formalizes $(\mathcal{V}, \mathcal{W})$-isomorphisms between pairs $(S, \mathcal{V})$
and $(T, \mathcal{W})$ of sets equipped with $\mathbb{F}_2$-subspaces of their Boolean power-set
rings, the induced cardinality-preserving $\mathbb{F}_2$-linear bijections on subspaces and on
formal Venn region spaces $\mathrm{Venn}(S, \mathcal{V}) \to \mathrm{Venn}(T, \mathcal{W})$, the
invariant multiset of Venn region cardinalities on finite sets, and the converse theorem showing
that a $(\mathcal{V}, \mathcal{W})$-isomorphism exists if and only if there exists a
cardinality-preserving $\mathbb{F}_2$-linear bijection between formal Venn region spaces.

## Main declarations

* `IsSubspaceIso`, `isSubspaceIso_iff_map_imageLinearMap`, `IsSubspaceIso.refl`,
  `IsSubspaceIso.symm`, `IsSubspaceIso.trans`.
* `IsSubspaceIso.subspaceLinearEquiv`, `IsSubspaceIso.subspaceSetEquiv`,
  `IsSubspaceIso.nonempty_equiv_ofBoolRing_subspaceLinearEquiv`,
  `IsSubspaceIso.ncard_ofBoolRing_subspaceLinearEquiv`.
* `VennRegion.IsCardPreserving`, `VennRegion.isCardPreserving_iff_ncard`,
  `IsSubspaceIso.vennLinearEquiv`, `IsSubspaceIso.carrier_vennLinearEquiv`,
  `IsSubspaceIso.ncard_vennLinearEquiv`, `IsSubspaceIso.isCardPreserving_vennLinearEquiv`,
  `IsSubspaceIso.vennRegionOf_apply_eq`, `IsSubspaceIso.vennLinearEquiv_vennCoord`.
* `vennCardMultiset`, `vennCardMultiset_eq_univ_map`, `vennCardMultiset_eq_map_vennCoord`,
  `card_vennCardMultiset`, `sum_vennCardMultiset`, `vennCardMultiset_eq_of_cardPreserving_equiv`,
  `IsSubspaceIso.vennCardMultiset_eq`, `not_exists_isSubspaceIso_of_vennCardMultiset_ne`.
* `exists_isSubspaceIso_iff_exists_isCardPreserving_linearEquiv`,
  `exists_isSubspaceIso_iff_exists_cardPreserving_linearEquiv`,
  `exists_cardPreserving_linearEquiv_iff_of_bases`.

## Source correspondence

Formalizes Section 4 of `arXiv:2509.00556v1`:
* Unlabelled definition and remark on $(\mathcal{V}, \mathcal{W})$-isomorphisms: `IsSubspaceIso`,
  `isSubspaceIso_iff_map_imageLinearMap`, `IsSubspaceIso.subspaceLinearEquiv`,
  `IsSubspaceIso.subspaceSetEquiv`, `IsSubspaceIso.nonempty_equiv_ofBoolRing_subspaceLinearEquiv`,
  `IsSubspaceIso.ncard_ofBoolRing_subspaceLinearEquiv`.
* `\label{prop:induced-Venn-map}` (noting that `\mathcal{W} \leq \pow{S}` and
  `g_{\ast}|_{\venn(S,T)}` in the statement stand for `\mathcal{W} \leq \pow{T}` and
  `g_{\ast}|_{\venn(S,\mathcal{V})}` as in `\venn(T, \mathcal{W})` and the proof):
  `VennRegion.IsCardPreserving`, `VennRegion.isCardPreserving_iff_ncard`,
  `IsSubspaceIso.vennLinearEquiv`, `IsSubspaceIso.carrier_vennLinearEquiv`,
  `IsSubspaceIso.ncard_vennLinearEquiv`, `IsSubspaceIso.isCardPreserving_vennLinearEquiv`,
  `IsSubspaceIso.vennRegionOf_apply_eq`, `IsSubspaceIso.vennLinearEquiv_vennCoord`.
* Unlabelled corollary on multisets of Venn region cardinalities: `vennCardMultiset`,
  `vennCardMultiset_eq_of_cardPreserving_equiv`, `IsSubspaceIso.vennCardMultiset_eq`,
  `vennCardMultiset_eq_of_exists_isSubspaceIso`,
  `not_exists_isSubspaceIso_of_vennCardMultiset_ne`.
* `\label{big_theorem}`: `exists_isSubspaceIso_iff_exists_isCardPreserving_linearEquiv`,
  `exists_isSubspaceIso_iff_exists_cardPreserving_linearEquiv`,
  `exists_cardPreserving_linearEquiv_iff_of_bases`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_00556

open scoped Papers.arxiv_2509_00556

/-! ### $(\mathcal{V}, \mathcal{W})$-Isomorphisms and Induced Subspace Equivalences -/

/-- A function `g : α → β` is a `(V, W)`-isomorphism between $\mathbb{F}_2$-subspaces
`V : Submodule (ZMod 2) (AsBoolRing (Set α))` and `W : Submodule (ZMod 2) (AsBoolRing (Set β))`
if `g` is bijective and pushforward `Set.image g` maps the underlying subset collection of `V`
onto that of `W`. -/
def IsSubspaceIso {α β : Type*} (V : Submodule (ZMod 2) (AsBoolRing (Set α)))
    (W : Submodule (ZMod 2) (AsBoolRing (Set β))) (g : α → β) : Prop :=
  Function.Bijective g ∧
    (Set.image g) '' (ofBoolRing '' (V : Set (AsBoolRing (Set α)))) =
      ofBoolRing '' (W : Set (AsBoolRing (Set β)))

theorem isSubspaceIso_def {α β : Type*} (V : Submodule (ZMod 2) (AsBoolRing (Set α)))
    (W : Submodule (ZMod 2) (AsBoolRing (Set β))) (g : α → β) :
    IsSubspaceIso V W g ↔
      Function.Bijective g ∧
        (Set.image g) '' (ofBoolRing '' (V : Set (AsBoolRing (Set α)))) =
          ofBoolRing '' (W : Set (AsBoolRing (Set β))) := Iff.rfl

@[simp, grind =] theorem isSubspaceIso_iff {α β : Type*}
    (V : Submodule (ZMod 2) (AsBoolRing (Set α)))
    (W : Submodule (ZMod 2) (AsBoolRing (Set β))) (g : α → β) :
    IsSubspaceIso V W g ↔
      Function.Bijective g ∧
        (Set.image g) '' (ofBoolRing '' (V : Set (AsBoolRing (Set α)))) =
          ofBoolRing '' (W : Set (AsBoolRing (Set β))) := Iff.rfl

/-- For a bijection `g : α → β`, `IsSubspaceIso V W g` holds if and only if
`Submodule.map (BoolSet.imageLinearMap hg.injective) V = W`. -/
theorem isSubspaceIso_iff_map_imageLinearMap {α β : Type*}
    (V : Submodule (ZMod 2) (AsBoolRing (Set α)))
    (W : Submodule (ZMod 2) (AsBoolRing (Set β))) {g : α → β} (hg : Function.Bijective g) :
    IsSubspaceIso V W g ↔ Submodule.map (BoolSet.imageLinearMap hg.injective) V = W := by
  rw [isSubspaceIso_def]
  refine (and_iff_right hg).trans ?_
  symm
  rw [← SetLike.coe_set_eq, Submodule.map_coe, ← Set.image_eq_image ofBoolRing.injective,
    Set.image_image, Set.image_image]
  simp only [BoolSet.imageLinearMap_apply, ofBoolRing_toBoolRing]

/-- For an equivalence `g : α ≃ β`, `IsSubspaceIso V W g` holds if and only if
`Submodule.map (BoolSet.imageLinearEquiv g).toLinearMap V = W`. -/
theorem isSubspaceIso_coe_equiv_iff {α β : Type*}
    (V : Submodule (ZMod 2) (AsBoolRing (Set α)))
    (W : Submodule (ZMod 2) (AsBoolRing (Set β))) (g : α ≃ β) :
    IsSubspaceIso V W g ↔ Submodule.map (BoolSet.imageLinearEquiv g).toLinearMap V = W := by
  rw [isSubspaceIso_iff_map_imageLinearMap V W g.bijective, ← BoolSet.imageLinearEquiv_def]

namespace IsSubspaceIso

section Basic
variable {α β : Type*} {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
  {W : Submodule (ZMod 2) (AsBoolRing (Set β))}

/-- A `(V, W)`-isomorphism is bijective. -/
theorem bijective {g : α → β} (hg : IsSubspaceIso V W g) : Function.Bijective g := hg.1

/-- Pushforward of `V` along a `(V, W)`-isomorphism equals the subset collection of `W`. -/
theorem image_eq {g : α → β} (hg : IsSubspaceIso V W g) :
    (Set.image g) '' (ofBoolRing '' (V : Set (AsBoolRing (Set α)))) =
      ofBoolRing '' (W : Set (AsBoolRing (Set β))) := hg.2

/-- Pushforward of `V` under `BoolSet.imageLinearMap` of a `(V, W)`-isomorphism equals `W`. -/
theorem map_imageLinearMap_eq {g : α → β} (hg : IsSubspaceIso V W g) :
    Submodule.map (BoolSet.imageLinearMap hg.bijective.injective) V = W :=
  (isSubspaceIso_iff_map_imageLinearMap V W hg.bijective).mp hg

/-- The identity map is a `(V, V)`-isomorphism. -/
theorem refl (V : Submodule (ZMod 2) (AsBoolRing (Set α))) : IsSubspaceIso V V id :=
  ⟨Function.bijective_id, by simp⟩

/-- The inverse equivalence of a `(V, W)`-isomorphism is a `(W, V)`-isomorphism. -/
theorem symm {g : α → β} (hg : IsSubspaceIso V W g) :
    IsSubspaceIso W V (Equiv.ofBijective g hg.bijective).symm := by
  let e := Equiv.ofBijective g hg.bijective
  have hge : IsSubspaceIso V W e := by
    have hfun : (e : α → β) = g := funext (Equiv.ofBijective_apply g hg.bijective)
    rwa [hfun]
  rw [isSubspaceIso_coe_equiv_iff] at hge ⊢
  refine (congrArg (Submodule.map (BoolSet.imageLinearEquiv e.symm).toLinearMap) hge.symm).trans
    ?_
  rw [← Submodule.map_comp]
  have hcomp : (BoolSet.imageLinearEquiv e.symm).toLinearMap.comp
      (BoolSet.imageLinearEquiv e).toLinearMap = LinearMap.id := by
    change ((BoolSet.imageLinearEquiv e).trans
      (BoolSet.imageLinearEquiv e.symm)).toLinearMap = LinearMap.id
    rw [BoolSet.imageLinearEquiv_trans, Equiv.self_trans_symm, BoolSet.imageLinearEquiv_refl]
    rfl
  rw [hcomp, Submodule.map_id]

/-- Composition of a `(V, W)`-isomorphism and a `(W, U)`-isomorphism is a `(V, U)`-isomorphism. -/
theorem trans {γ : Type*} {U : Submodule (ZMod 2) (AsBoolRing (Set γ))} {g₁ : α → β} {g₂ : β → γ}
    (hg₁ : IsSubspaceIso V W g₁) (hg₂ : IsSubspaceIso W U g₂) : IsSubspaceIso V U (g₂ ∘ g₁) := by
  refine ⟨hg₂.bijective.comp hg₁.bijective, ?_⟩
  have himg : (Set.image (g₂ ∘ g₁)) '' (ofBoolRing '' (V : Set (AsBoolRing (Set α)))) =
      (Set.image g₂) '' ((Set.image g₁) '' (ofBoolRing '' (V : Set (AsBoolRing (Set α))))) := by
    ext t; simp [Set.image_image]
  rw [himg, hg₁.image_eq, hg₂.image_eq]

/-- Pushforward of `X : V` along `g` belongs to `W`. -/
theorem toBoolRing_image_mem {g : α → β} (hg : IsSubspaceIso V W g) (X : V) :
    toBoolRing (g '' ofBoolRing (X : AsBoolRing (Set α))) ∈ W := by
  rw [← hg.map_imageLinearMap_eq, ← BoolSet.imageLinearMap_apply hg.bijective.injective]
  exact Submodule.mem_map_of_mem X.2

/-- The $\mathbb{F}_2$-linear equivalence `V ≃ₗ[ZMod 2] W` induced by a `(V, W)`-isomorphism `g`. -/
noncomputable def subspaceLinearEquiv {g : α → β} (hg : IsSubspaceIso V W g) :
    V ≃ₗ[ZMod 2] W where
  toFun X := ⟨toBoolRing (g '' ofBoolRing (X : AsBoolRing (Set α))), hg.toBoolRing_image_mem X⟩
  map_add' X₁ X₂ := Subtype.ext <| by
    simp only [Submodule.coe_add, ← BoolSet.imageLinearMap_apply hg.bijective.injective, map_add]
  map_smul' c X := Subtype.ext <| by
    simp only [SetLike.val_smul, RingHom.id_apply,
      ← BoolSet.imageLinearMap_apply hg.bijective.injective, map_smul]
  invFun Y :=
    ⟨toBoolRing ((Equiv.ofBijective g hg.bijective).symm '' ofBoolRing (Y : AsBoolRing (Set β))),
      hg.symm.toBoolRing_image_mem Y⟩
  left_inv X := Subtype.ext <| ofBoolRing.injective <| by
    simp only [ofBoolRing_toBoolRing, Set.image_image]
    have hleft : ∀ x : α, (Equiv.ofBijective g hg.bijective).symm (g x) = x := fun x ↦
      (Equiv.ofBijective g hg.bijective).symm_apply_apply x
    simp [hleft]
  right_inv Y := Subtype.ext <| ofBoolRing.injective <| by
    simp only [ofBoolRing_toBoolRing, Set.image_image]
    have hright : ∀ y : β, g ((Equiv.ofBijective g hg.bijective).symm y) = y := fun y ↦
      (Equiv.ofBijective g hg.bijective).apply_symm_apply y
    simp [hright]

theorem subspaceLinearEquiv_def {g : α → β} (hg : IsSubspaceIso V W g) (X : V) :
    (hg.subspaceLinearEquiv X : AsBoolRing (Set β)) =
      toBoolRing (g '' ofBoolRing (X : AsBoolRing (Set α))) := rfl

@[simp, grind =] theorem ofBoolRing_subspaceLinearEquiv_apply {g : α → β}
    (hg : IsSubspaceIso V W g) (X : V) :
    ofBoolRing (hg.subspaceLinearEquiv X : AsBoolRing (Set β)) =
      g '' ofBoolRing (X : AsBoolRing (Set α)) :=
  ofBoolRing_toBoolRing _

@[simp, grind =] theorem ofBoolRing_subspaceLinearEquiv_symm_apply {g : α → β}
    (hg : IsSubspaceIso V W g) (Y : W) :
    ofBoolRing (hg.subspaceLinearEquiv.symm Y : AsBoolRing (Set α)) =
      (Equiv.ofBijective g hg.bijective).symm '' ofBoolRing (Y : AsBoolRing (Set β)) :=
  ofBoolRing_toBoolRing _

/-- Explicit bijection between `ofBoolRing X` and `ofBoolRing (hg.subspaceLinearEquiv X)` induced
by a `(V, W)`-isomorphism `g`. -/
noncomputable def subspaceSetEquiv {g : α → β} (hg : IsSubspaceIso V W g) (X : V) :
    ↥(ofBoolRing (X : AsBoolRing (Set α))) ≃
      ↥(ofBoolRing (hg.subspaceLinearEquiv X : AsBoolRing (Set β))) :=
  (Equiv.Set.image g (ofBoolRing (X : AsBoolRing (Set α))) hg.bijective.injective).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [hg.ofBoolRing_subspaceLinearEquiv_apply])

/-- For every `X : V`, the underlying subsets of `X` and `hg.subspaceLinearEquiv X` are in
bijection. -/
theorem nonempty_equiv_ofBoolRing_subspaceLinearEquiv {g : α → β} (hg : IsSubspaceIso V W g)
    (X : V) :
    Nonempty (↥(ofBoolRing (X : AsBoolRing (Set α))) ≃
      ↥(ofBoolRing (hg.subspaceLinearEquiv X : AsBoolRing (Set β)))) :=
  ⟨hg.subspaceSetEquiv X⟩

/-- The induced equivalence `hg.subspaceLinearEquiv` preserves `Set.ncard` on every `X : V`. -/
theorem ncard_ofBoolRing_subspaceLinearEquiv {g : α → β} (hg : IsSubspaceIso V W g) (X : V) :
    (ofBoolRing (hg.subspaceLinearEquiv X : AsBoolRing (Set β))).ncard =
      (ofBoolRing (X : AsBoolRing (Set α))).ncard := by
  rw [ofBoolRing_subspaceLinearEquiv_apply, Set.ncard_image_of_injective _ hg.bijective.injective]

/-- `hg.subspaceLinearEquiv` commutes with `zeroSumCoord` with respect to an ordered basis `bX`
and its image basis `bX.map hg.subspaceLinearEquiv`. -/
theorem subspaceLinearEquiv_zeroSumCoord {g : α → β} (hg : IsSubspaceIso V W g) {r : ℕ}
    (bX : Module.Basis (Fin r) (ZMod 2) V) (a : Fin r → ZMod 2) :
    hg.subspaceLinearEquiv (zeroSumCoord bX a) =
      zeroSumCoord (bX.map hg.subspaceLinearEquiv) a := by
  rw [zeroSumCoord_eq_sum, zeroSumCoord_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Module.Basis.map_apply]

end Basic
end IsSubspaceIso

/-! ### Cardinality-Preserving Maps and Induced Venn Region Linear Equivalences -/

namespace VennRegion

/-- A map `h : VennRegion V → VennRegion W` between formal Venn region spaces is
cardinality-preserving if for every formal Venn region `R`, `R.carrier` and `(h R).carrier` are in
bijection. -/
def IsCardPreserving {α β : Type*} {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {W : Submodule (ZMod 2) (AsBoolRing (Set β))} (h : VennRegion V → VennRegion W) : Prop :=
  ∀ R : VennRegion V, Nonempty (R.carrier ≃ (h R).carrier)

theorem isCardPreserving_def {α β : Type*} {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {W : Submodule (ZMod 2) (AsBoolRing (Set β))} (h : VennRegion V → VennRegion W) :
    IsCardPreserving h ↔ ∀ R : VennRegion V, Nonempty (R.carrier ≃ (h R).carrier) := Iff.rfl

/-- Any `VennRegion.IsCardPreserving` map preserves `VennRegion.ncard` on every region. -/
theorem IsCardPreserving.ncard_eq {α β : Type*} {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {W : Submodule (ZMod 2) (AsBoolRing (Set β))} {h : VennRegion V → VennRegion W}
    (hh : IsCardPreserving h) (R : VennRegion V) : (h R).ncard = R.ncard := by
  obtain ⟨e⟩ := hh R
  rw [VennRegion.ncard_def, VennRegion.ncard_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.symm

/-- On finite ambient types `α` and `β`, `VennRegion.IsCardPreserving h` is equivalent to
`∀ R, (h R).ncard = R.ncard`. -/
@[simp] theorem isCardPreserving_iff_ncard {α β : Type*} [Finite α] [Finite β]
    {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {W : Submodule (ZMod 2) (AsBoolRing (Set β))} {h : VennRegion V → VennRegion W} :
    IsCardPreserving h ↔ ∀ R : VennRegion V, (h R).ncard = R.ncard := by
  refine ⟨fun hh R ↦ hh.ncard_eq R, fun hncard R ↦ ?_⟩
  cases nonempty_fintype R.carrier
  cases nonempty_fintype (h R).carrier
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, ← VennRegion.ncard_def,
    ← VennRegion.ncard_def, hncard R]

end VennRegion

namespace IsSubspaceIso

section VennMap
variable {α β : Type*} {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
  {W : Submodule (ZMod 2) (AsBoolRing (Set β))} {g : α → β}

/-- The $\mathbb{F}_2$-linear equivalence `VennRegion V ≃ₗ[ZMod 2] VennRegion W` induced by a
`(V, W)`-isomorphism `g : α → β`. -/
noncomputable def vennLinearEquiv (hg : IsSubspaceIso V W g) :
    VennRegion V ≃ₗ[ZMod 2] VennRegion W :=
  VennRegion.toDualLinearEquiv.trans
    (hg.subspaceLinearEquiv.symm.dualMap.trans VennRegion.toDualLinearEquiv.symm)

theorem vennLinearEquiv_def (hg : IsSubspaceIso V W g) :
    hg.vennLinearEquiv = VennRegion.toDualLinearEquiv.trans
      (hg.subspaceLinearEquiv.symm.dualMap.trans VennRegion.toDualLinearEquiv.symm) := rfl

@[simp, grind =] theorem toDual_vennLinearEquiv_apply (hg : IsSubspaceIso V W g)
    (R : VennRegion V) (Y : W) :
    (hg.vennLinearEquiv R).toDual Y = R.toDual (hg.subspaceLinearEquiv.symm Y) := rfl

@[simp, grind =] theorem toDual_vennLinearEquiv_symm_apply (hg : IsSubspaceIso V W g)
    (S : VennRegion W) (X : V) :
    (hg.vennLinearEquiv.symm S).toDual X = S.toDual (hg.subspaceLinearEquiv X) := rfl

/-- `hg.vennLinearEquiv` maps `vennRegionOf V x` to `vennRegionOf W (g x)` for every `x : α`. -/
theorem vennRegionOf_apply_eq (hg : IsSubspaceIso V W g) (x : α) :
    vennRegionOf W (g x) = hg.vennLinearEquiv (vennRegionOf V x) := by
  ext Y
  rw [toDual_vennLinearEquiv_apply]
  have hmem : g x ∈ ofBoolRing (Y : AsBoolRing (Set β)) ↔
      x ∈ ofBoolRing (hg.subspaceLinearEquiv.symm Y : AsBoolRing (Set α)) := by
    rw [ofBoolRing_subspaceLinearEquiv_symm_apply, Set.mem_image]
    refine ⟨fun hy ↦ ⟨g x, hy, (Equiv.ofBijective g hg.bijective).symm_apply_apply x⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    have hz' : g ((Equiv.ofBijective g hg.bijective).symm z) = z :=
      (Equiv.ofBijective g hg.bijective).apply_symm_apply z
    rwa [hz']
  by_cases hy : g x ∈ ofBoolRing (Y : AsBoolRing (Set β))
  · rw [(toDual_vennRegionOf_eq_one_iff W (g x) Y).mpr hy,
      (toDual_vennRegionOf_eq_one_iff V x _).mpr (hmem.mp hy)]
  · rw [(toDual_vennRegionOf_eq_zero_iff W (g x) Y).mpr hy,
      (toDual_vennRegionOf_eq_zero_iff V x _).mpr (mt hmem.mpr hy)]

/-- The carrier of `hg.vennLinearEquiv R` equals the image `g '' R.carrier`. -/
@[simp] theorem carrier_vennLinearEquiv (hg : IsSubspaceIso V W g) (R : VennRegion V) :
    (hg.vennLinearEquiv R).carrier = g '' R.carrier := by
  ext y
  obtain ⟨x, rfl⟩ := hg.bijective.surjective y
  rw [VennRegion.mem_carrier_iff, hg.vennRegionOf_apply_eq x, hg.vennLinearEquiv.injective.eq_iff,
    ← VennRegion.mem_carrier_iff]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨x', hx', hgx⟩ ↦ hg.bijective.injective hgx ▸ hx'⟩

/-- `hg.vennLinearEquiv` preserves `VennRegion.ncard` on every formal Venn region. -/
@[simp] theorem ncard_vennLinearEquiv (hg : IsSubspaceIso V W g) (R : VennRegion V) :
    (hg.vennLinearEquiv R).ncard = R.ncard := by
  rw [VennRegion.ncard_def, carrier_vennLinearEquiv,
    Set.ncard_image_of_injective _ hg.bijective.injective, ← VennRegion.ncard_def]

/-- The induced $\mathbb{F}_2$-linear equivalence `hg.vennLinearEquiv` is cardinality-preserving. -/
theorem isCardPreserving_vennLinearEquiv (hg : IsSubspaceIso V W g) :
    VennRegion.IsCardPreserving hg.vennLinearEquiv := fun R ↦
  ⟨(Equiv.Set.image g R.carrier hg.bijective.injective).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [hg.carrier_vennLinearEquiv])⟩

/-- `hg.vennLinearEquiv` commutes with `vennCoord` with respect to an ordered basis `bX` of `V` and
its image basis `bX.map hg.subspaceLinearEquiv` of `W`. -/
theorem vennLinearEquiv_vennCoord (hg : IsSubspaceIso V W g) {r : ℕ}
    (bX : Module.Basis (Fin r) (ZMod 2) V) (a : Fin r → ZMod 2) :
    hg.vennLinearEquiv (vennCoord bX a) = vennCoord (bX.map hg.subspaceLinearEquiv) a := by
  ext Y
  rw [toDual_vennLinearEquiv_apply, toDual_vennCoord_apply, toDual_vennCoord_apply,
    bX.map_equivFun, LinearEquiv.trans_apply]

end VennMap
end IsSubspaceIso

/-! ### Multiset of Venn Region Cardinalities -/

private lemma module_finite_of_finite {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Finite M] : Module.Finite (ZMod 2) M := by
  cases nonempty_fintype M
  exact ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩

/-- The multiset of cardinalities of all formal Venn regions in `VennRegion V` on a finite ambient
type `α`. -/
noncomputable def vennCardMultiset {α : Type*} [Finite α]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) : Multiset ℕ :=
  (@Finset.univ (VennRegion V) (Fintype.ofFinite (VennRegion V))).val.map VennRegion.ncard

theorem vennCardMultiset_def {α : Type*} [Finite α]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) :
    vennCardMultiset V =
      (@Finset.univ (VennRegion V) (Fintype.ofFinite (VennRegion V))).val.map
        VennRegion.ncard := rfl

/-- `vennCardMultiset V` agrees with mapping `VennRegion.ncard` over `Finset.univ` for any
`Fintype (VennRegion V)` instance. -/
theorem vennCardMultiset_eq_univ_map {α : Type*} [Finite α]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) [Fintype (VennRegion V)] :
    vennCardMultiset V = (Finset.univ : Finset (VennRegion V)).val.map VennRegion.ncard := by
  rw [vennCardMultiset_def, Subsingleton.elim (Fintype.ofFinite (VennRegion V)) ‹_›]

/-- With respect to an ordered basis `b : Module.Basis (Fin r) (ZMod 2) V`, `vennCardMultiset V`
is obtained by mapping `fun a ↦ (vennCoord b a).ncard` over all `a : Fin r → ZMod 2`. -/
theorem vennCardMultiset_eq_map_vennCoord {α : Type*} [Finite α]
    {V : Submodule (ZMod 2) (AsBoolRing (Set α))} {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) V) :
    vennCardMultiset V =
      (Finset.univ : Finset (Fin r → ZMod 2)).val.map fun a ↦ (vennCoord b a).ncard := by
  cases nonempty_fintype (VennRegion V)
  rw [vennCardMultiset_eq_univ_map]
  have huniv : (Finset.univ : Finset (VennRegion V)) =
      Finset.univ.map (vennCoord b).toEquiv.toEmbedding := by
    ext R; simp
  rw [huniv, Finset.map_val, Multiset.map_map]
  rfl

/-- The number of elements (counting multiplicity) in `vennCardMultiset V` equals
`2 ^ Module.finrank (ZMod 2) V`. -/
@[simp] theorem card_vennCardMultiset {α : Type*} [Finite α]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) :
    (vennCardMultiset V).card = 2 ^ Module.finrank (ZMod 2) V := by
  cases nonempty_fintype (VennRegion V)
  have hModFin : Module.Finite (ZMod 2) (VennRegion V) := module_finite_of_finite
  let b := Module.Basis.ofVectorSpace (ZMod 2) (VennRegion V)
  have hFinIdx : Finite (Module.Basis.ofVectorSpaceIndex (ZMod 2) (VennRegion V)) :=
    Finite.of_injective b b.injective
  cases nonempty_fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) (VennRegion V))
  rw [vennCardMultiset_eq_univ_map, Multiset.card_map, Finset.card_val, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_congr b.equivFun.toEquiv, Nat.card_pi, Nat.card_zmod,
    Finset.prod_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, VennRegion.finrank_eq]

/-- The sum of all Venn region cardinalities in `vennCardMultiset V` equals `Nat.card α`. -/
@[simp] theorem sum_vennCardMultiset {α : Type*} [Finite α]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) :
    (vennCardMultiset V).sum = Nat.card α := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype (VennRegion V)
  rw [vennCardMultiset_eq_univ_map, ← Finset.sum_eq_multiset_sum, Nat.card_eq_fintype_card,
    ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := vennRegionOf V) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [VennRegion.ncard_def, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [VennRegion.mem_carrier_iff]

/-- Any `VennRegion.ncard`-preserving bijection `VennRegion V ≃ VennRegion W` on finite ambient
types induces equality of Venn cardinality multisets. -/
theorem vennCardMultiset_eq_of_cardPreserving_equiv {α β : Type*} [Finite α] [Finite β]
    {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {W : Submodule (ZMod 2) (AsBoolRing (Set β))}
    (h : VennRegion V ≃ VennRegion W) (hcard : ∀ R : VennRegion V, (h R).ncard = R.ncard) :
    vennCardMultiset V = vennCardMultiset W := by
  cases nonempty_fintype (VennRegion V)
  cases nonempty_fintype (VennRegion W)
  rw [vennCardMultiset_eq_univ_map, vennCardMultiset_eq_univ_map]
  have huniv : (Finset.univ : Finset (VennRegion W)) = Finset.univ.map h.toEmbedding := by
    ext S; simp
  rw [huniv, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun R _ ↦ (hcard R).symm

/-- A `(V, W)`-isomorphism between finite sets preserves the multiset of Venn region
cardinalities. -/
theorem IsSubspaceIso.vennCardMultiset_eq {α β : Type*} [Finite α] [Finite β]
    {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {W : Submodule (ZMod 2) (AsBoolRing (Set β))} {g : α → β} (hg : IsSubspaceIso V W g) :
    vennCardMultiset V = vennCardMultiset W :=
  vennCardMultiset_eq_of_cardPreserving_equiv hg.vennLinearEquiv.toEquiv hg.ncard_vennLinearEquiv

/-- If there exists a `(V, W)`-isomorphism between finite sets, then `vennCardMultiset V` and
`vennCardMultiset W` are equal. -/
theorem vennCardMultiset_eq_of_exists_isSubspaceIso {α β : Type*} [Finite α] [Finite β]
    {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {W : Submodule (ZMod 2) (AsBoolRing (Set β))}
    (h : ∃ g : α → β, IsSubspaceIso V W g) :
    vennCardMultiset V = vennCardMultiset W := by
  obtain ⟨g, hg⟩ := h
  exact hg.vennCardMultiset_eq

/-- Contrapositive test: if `vennCardMultiset V ≠ vennCardMultiset W`, then there is no
`(V, W)`-isomorphism `α → β`. -/
theorem not_exists_isSubspaceIso_of_vennCardMultiset_ne {α β : Type*} [Finite α] [Finite β]
    {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {W : Submodule (ZMod 2) (AsBoolRing (Set β))}
    (hne : vennCardMultiset V ≠ vennCardMultiset W) :
    ¬ ∃ g : α → β, IsSubspaceIso V W g :=
  mt vennCardMultiset_eq_of_exists_isSubspaceIso hne

/-! ### Characterization of $(\mathcal{V}, \mathcal{W})$-Isomorphisms via Venn Region Maps -/

/-- Gluing regionwise bijections `e R : R.carrier ≃ (h R).carrier` across the Venn partition yields
a global bijection `g : α ≃ β` sending `R.carrier` onto `(h R).carrier` for every `R`. -/
private lemma exists_equiv_image_carrier_eq_of_isCardPreserving {α β : Type*}
    {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {W : Submodule (ZMod 2) (AsBoolRing (Set β))}
    (h : VennRegion V ≃ VennRegion W) (hcard : VennRegion.IsCardPreserving h) :
    ∃ g : α ≃ β, ∀ R : VennRegion V, g '' R.carrier = (h R).carrier := by
  let e : ∀ R : VennRegion V, R.carrier ≃ (h R).carrier := fun R ↦ (hcard R).some
  let toFun : α → β := fun x ↦
    (e (vennRegionOf V x) ⟨x, VennRegion.self_mem_carrier_vennRegionOf x⟩).1
  let invFun : β → α := fun y ↦
    ((e (h.symm (vennRegionOf W y))).symm
      ⟨y, by rw [h.apply_symm_apply]; exact VennRegion.self_mem_carrier_vennRegionOf y⟩).1
  have hto : ∀ (R : VennRegion V) (x : α) (hx : x ∈ R.carrier), toFun x = (e R ⟨x, hx⟩).1 := by
    intro R x hx
    obtain rfl := (VennRegion.mem_carrier_iff.mp hx).symm
    rfl
  have hinv : ∀ (R : VennRegion V) (y : β) (hy : y ∈ (h R).carrier),
      invFun y = ((e R).symm ⟨y, hy⟩).1 := by
    intro R y hy
    have hR : R = h.symm (vennRegionOf W y) :=
      (h.eq_symm_apply.mpr (VennRegion.mem_carrier_iff.mp hy).symm)
    obtain rfl := hR
    rfl
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      have hx : x ∈ (vennRegionOf V x).carrier := VennRegion.self_mem_carrier_vennRegionOf x
      have hy : toFun x ∈ (h (vennRegionOf V x)).carrier := (e (vennRegionOf V x) ⟨x, hx⟩).2
      rw [hinv (vennRegionOf V x) (toFun x) hy]
      exact congrArg Subtype.val ((e (vennRegionOf V x)).symm_apply_apply ⟨x, hx⟩)
    right_inv := fun y ↦ by
      let R := h.symm (vennRegionOf W y)
      have hy : y ∈ (h R).carrier := by
        rw [h.apply_symm_apply]; exact VennRegion.self_mem_carrier_vennRegionOf y
      have hx : invFun y ∈ R.carrier := by
        rw [hinv R y hy]; exact ((e R).symm ⟨y, hy⟩).2
      have hsub : (⟨invFun y, hx⟩ : R.carrier) = (e R).symm ⟨y, hy⟩ := Subtype.ext (hinv R y hy)
      rw [hto R (invFun y) hx, hsub]
      exact congrArg Subtype.val ((e R).apply_symm_apply ⟨y, hy⟩) }, fun R ↦ ?_⟩
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    change toFun x ∈ (h R).carrier
    rw [hto R x hx]
    exact (e R ⟨x, hx⟩).2
  · have hx : invFun y ∈ R.carrier := by
      rw [hinv R y hy]; exact ((e R).symm ⟨y, hy⟩).2
    have hsub : (⟨invFun y, hx⟩ : R.carrier) = (e R).symm ⟨y, hy⟩ := Subtype.ext (hinv R y hy)
    refine ⟨invFun y, hx, ?_⟩
    change toFun (invFun y) = y
    rw [hto R (invFun y) hx, hsub]
    exact congrArg Subtype.val ((e R).apply_symm_apply ⟨y, hy⟩)

/-- For finite-dimensional `V` over $\mathbb{F}_2$, there exists a `(V, W)`-isomorphism `α → β` if
and only if there exists a cardinality-preserving $\mathbb{F}_2$-linear equivalence
`VennRegion V ≃ₗ[ZMod 2] VennRegion W`. -/
theorem exists_isSubspaceIso_iff_exists_isCardPreserving_linearEquiv {α β : Type*}
    (V : Submodule (ZMod 2) (AsBoolRing (Set α)))
    (W : Submodule (ZMod 2) (AsBoolRing (Set β))) [Module.Finite (ZMod 2) V] :
    (∃ g : α → β, IsSubspaceIso V W g) ↔
      ∃ h : VennRegion V ≃ₗ[ZMod 2] VennRegion W, VennRegion.IsCardPreserving h := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨hg.vennLinearEquiv, hg.isCardPreserving_vennLinearEquiv⟩, ?_⟩
  rintro ⟨h, hcard⟩
  obtain ⟨g, hgR⟩ := exists_equiv_image_carrier_eq_of_isCardPreserving h.toEquiv hcard
  simp only [LinearEquiv.coe_toEquiv] at hgR
  let φ : Module.Dual (ZMod 2) W ≃ₗ[ZMod 2] Module.Dual (ZMod 2) V :=
    VennRegion.toDualLinearEquiv.symm.trans (h.symm.trans VennRegion.toDualLinearEquiv)
  have hDualW : Module.Finite (ZMod 2) (Module.Dual (ZMod 2) W) := Module.Finite.equiv φ.symm
  have hFinW : Module.Finite (ZMod 2) W := (Module.finite_dual_iff (ZMod 2)).mp hDualW
  let γ : V ≃ₗ[ZMod 2] W :=
    (Module.evalEquiv (ZMod 2) V).trans (φ.dualMap.trans (Module.evalEquiv (ZMod 2) W).symm)
  have hpair : ∀ (R : VennRegion V) (X : V), (h R).toDual (γ X) = R.toDual X := fun R X ↦ by
    change (h R).toDual ((Module.evalEquiv (ZMod 2) W).symm
      (φ.dualMap (Module.evalEquiv (ZMod 2) V X))) = R.toDual X
    rw [Module.apply_evalEquiv_symm_apply, LinearEquiv.dualMap_apply, Module.evalEquiv_apply,
      Module.Dual.eval_apply]
    have hφ : φ (h R).toDual = R.toDual := by
      change VennRegion.toDualLinearEquiv (h.symm (VennRegion.toDualLinearEquiv.symm (h R).toDual))
        = R.toDual
      rw [VennRegion.toDualLinearEquiv_symm_apply, h.symm_apply_apply,
        VennRegion.toDualLinearEquiv_apply]
    rw [hφ]
  have himg : ∀ X : V,
      ofBoolRing (γ X : AsBoolRing (Set β)) = g '' ofBoolRing (X : AsBoolRing (Set α)) := fun X ↦ by
    rw [VennRegion.ofBoolRing_eq_biUnion_carrier (γ X), VennRegion.ofBoolRing_eq_biUnion_carrier X,
      Set.image_iUnion₂]
    ext y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨S, hS1, hyS⟩ ↦ ?_, fun ⟨R, hR1, hyR⟩ ↦ ?_⟩
    · refine ⟨h.symm S, ?_, ?_⟩
      · rw [← hpair (h.symm S) X, h.apply_symm_apply]; exact hS1
      · rw [hgR (h.symm S), h.apply_symm_apply]; exact hyS
    · refine ⟨h R, ?_, ?_⟩
      · rw [hpair R X]; exact hR1
      · rw [← hgR R]; exact hyR
  refine ⟨g, g.bijective, ?_⟩
  ext t
  simp only [Set.mem_image, SetLike.mem_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨X, hXV, rfl⟩, rfl⟩
    exact ⟨(γ ⟨X, hXV⟩ : AsBoolRing (Set β)), (γ ⟨X, hXV⟩).2, himg ⟨X, hXV⟩⟩
  · rintro ⟨Y, hYW, rfl⟩
    let X : V := γ.symm ⟨Y, hYW⟩
    refine ⟨ofBoolRing (X : AsBoolRing (Set α)), ⟨X, X.2, rfl⟩, ?_⟩
    rw [← himg X, γ.apply_symm_apply]

/-- On finite ambient types `α` and `β`, there exists a `(V, W)`-isomorphism `α → β` if and only if
there exists an $\mathbb{F}_2$-linear equivalence `h : VennRegion V ≃ₗ[ZMod 2] VennRegion W`
preserving `VennRegion.ncard` on every formal Venn region. -/
theorem exists_isSubspaceIso_iff_exists_cardPreserving_linearEquiv
    {α β : Type*} [Finite α] [Finite β]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α)))
    (W : Submodule (ZMod 2) (AsBoolRing (Set β))) :
    (∃ g : α → β, IsSubspaceIso V W g) ↔
      ∃ h : VennRegion V ≃ₗ[ZMod 2] VennRegion W, ∀ R : VennRegion V, (h R).ncard = R.ncard := by
  have hFinV : Module.Finite (ZMod 2) V := module_finite_of_finite
  rw [exists_isSubspaceIso_iff_exists_isCardPreserving_linearEquiv]
  simp only [VennRegion.isCardPreserving_iff_ncard]

/-- Given ordered bases `bX` of `V` and `bY` of `W` of rank `r`, a cardinality-preserving
$\mathbb{F}_2$-linear bijection `VennRegion V ≃ₗ[ZMod 2] VennRegion W` exists if and only if there
exists an $\mathbb{F}_2$-linear automorphism `e : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2)`
satisfying `(vennCoord bY (e a)).ncard = (vennCoord bX a).ncard` for all `a`. -/
theorem exists_cardPreserving_linearEquiv_iff_of_bases {α β : Type*}
    {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    {W : Submodule (ZMod 2) (AsBoolRing (Set β))} {r : ℕ}
    (bX : Module.Basis (Fin r) (ZMod 2) V) (bY : Module.Basis (Fin r) (ZMod 2) W) :
    (∃ h : VennRegion V ≃ₗ[ZMod 2] VennRegion W, ∀ R : VennRegion V, (h R).ncard = R.ncard) ↔
      ∃ e : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2),
        ∀ a : Fin r → ZMod 2, (vennCoord bY (e a)).ncard = (vennCoord bX a).ncard := by
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨(vennCoord bX).trans (h.trans (vennCoord bY).symm), fun a ↦ ?_⟩,
    fun ⟨e, he⟩ ↦ ⟨(vennCoord bX).symm.trans (e.trans (vennCoord bY)), fun R ↦ ?_⟩⟩
  · simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hh]
  · simp only [LinearEquiv.trans_apply, he, LinearEquiv.apply_symm_apply]

end Papers.arxiv_2509_00556

end
