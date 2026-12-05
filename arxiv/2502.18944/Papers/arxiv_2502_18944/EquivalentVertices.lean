module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Automorphisms and
   quotients of 2-colored quasi best match graphs", arXiv:2502.18944 (v1),
   https://arxiv.org/abs/2502.18944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18944.GammaQuotients

import Mathlib.Tactic.FinCases

/-!
# Automorphism Groups of Digraphs with Twin Vertices and Classical Twin Quotients

This module formalizes the twin-class subgroup theory (`L109-112`, `L139-140`, `L218-256`) of
Annachiara Korchmaros, "Automorphisms and quotients of 2-colored quasi best match graphs"
(`arXiv:2502.18944v1`), placed in `namespace Papers.arxiv_2502_18944` (blow-up constructions and
the realization theorem appear in `BlowUpRealization.lean`):

1. **Twin-class symmetric subgroups and classical quotient (`Lemma lem30102024`,
   `Proposition pro30102024`, `Theorem pro04112024`)**: color preservation of non-isolated twin
   classes (`twinClassAut_le_colorPreservingAut`), normality and direct-product decomposition of
   `D.twinAutSubgroup` (`mem_twinAutSubgroup_iff_forall_twinClass_mem`,
   `twinAutSubgroup_normal_and_prod`), the injective action `Aut_I(D) / Γ ↪ Aut_I(∂D)` when
   isolated vertices do not straddle color classes, and identification of `D.twinQuotient` with
   `D.orbitQuotient D.twinAutSubgroup`.
2. **Bipartiteness, uniqueness of isolated twin class, and idempotence (`L139-140`)**:
   unconditional bipartiteness of `D.twinQuotient` (`isBipartite_twinQuotient_of_isBipartiteWith`),
   uniqueness of its isolated vertex (`eq_of_isIsolated_twinQuotient_paper`), non-color-preserving
   witness when isolated vertices straddle `U` and `W`, thinness (`isTwinFree_twinQuotient_paper`),
   and idempotence `∂(∂D) ≃ ∂D` (`twinQuotient_iso_twinQuotient_twinQuotient`).
3. **Converse symmetry criterion (`Proposition pro05112924` & `Remark`, `L248-256`)**: independent
   color-class blocks carrying transitive pointwise-complement-fixing automorphism subgroups consist
   of pairwise twins, assemble as an internal direct product inside `D.colorPreservingAut U`, and
   lie in `D.twinAutSubgroup`.

## Main declarations

- `Papers.arxiv_2502_18944.twinClassAut_le_colorPreservingAut`,
  `Papers.arxiv_2502_18944.twinAutSubgroup_le_colorPreservingAut`,
  `Papers.arxiv_2502_18944.mem_twinAutSubgroup_iff_forall_twinClass_mem`,
  `Papers.arxiv_2502_18944.twinAutSubgroup_normal_and_prod`,
  `Papers.arxiv_2502_18944.injective_colorPreservingAutTwinQuotientActHom`
- `Papers.arxiv_2502_18944.twinQuotient_iso_orbitQuotient_twinAut`,
  `Papers.arxiv_2502_18944.twinClass_subset_left_or_right_of_not_isIsolated`,
  `Papers.arxiv_2502_18944.eq_of_isIsolated_twinQuotient_paper`,
  `Papers.arxiv_2502_18944.isBipartite_twinQuotient_of_isBipartiteWith`,
  `Papers.arxiv_2502_18944.exists_bipartite_isolated_twinAutSubgroup_not_le_colorPreservingAut`,
  `Papers.arxiv_2502_18944.isTwinFree_twinQuotient_paper`,
  `Papers.arxiv_2502_18944.twinQuotient_iso_twinQuotient_twinQuotient`
- `Papers.arxiv_2502_18944.twinClasses_of_pairwise_transitive_fix_compl`,
  `Papers.arxiv_2502_18944.twinClasses_colorPreserving_and_prod_of_fix_compl`

## Source correspondence (`main_arxiv.tex`)

- `L109-112`: `twinAutSubgroup_le_colorPreservingAut`,
  `injective_colorPreservingAutTwinQuotientActHom`.
- `L139-140`: `twinClass_subset_left_or_right_of_not_isIsolated`,
  `eq_of_isIsolated_twinQuotient_paper`, `isBipartite_twinQuotient_of_isBipartiteWith`,
  `exists_bipartite_isolated_twinAutSubgroup_not_le_colorPreservingAut`,
  `isTwinFree_twinQuotient_paper`, `twinQuotient_iso_twinQuotient_twinQuotient`.
- `L222-233` (`Lemma lem30102024`): `twinClassAut_le_colorPreservingAut`.
- `L236-242` (`Proposition pro30102024`): `mem_twinAutSubgroup_iff_forall_twinClass_mem`,
  `twinAutSubgroup_normal_and_prod`.
- `L244-246` (`Theorem pro04112024`): `twinQuotient_iso_orbitQuotient_twinAut`.
- `L248-256` (`Proposition pro05112924` & `Remark`):
  `twinClasses_of_pairwise_transitive_fix_compl`,
  `twinClasses_colorPreserving_and_prod_of_fix_compl`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_18944

open Digraph Function

/-! ### 1. Twin-Class Subgroups, Normality, and Classical Twin Quotient -/

section TwinSubgroups
variable {V : Type*}

private lemma sameNeighbor_mem_left_iff {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) {x y : V} (hxy : D.SameNeighbor x y)
    (hnotiso : ¬ D.IsIsolated x) : x ∈ U ↔ y ∈ U := by
  suffices ∀ u v : V, D.SameNeighbor u v → ¬ D.IsIsolated u → (u ∈ U ↔ v ∈ U) from
    this x y hxy hnotiso
  intro u v huv hnotiso_u
  by_cases hout : ∃ w : V, D.Adj u w
  · obtain ⟨w, huw⟩ := hout
    have hvw : D.Adj v w := (sameOutNeighbor_iff.mp huv.sameOutNeighbor w).mp huw
    exact ⟨fun huU ↦ hbip.mem_left_of_adj_right' hvw (hbip.mem_right_of_adj_left huw huU),
      fun hvU ↦ hbip.mem_left_of_adj_right' huw (hbip.mem_right_of_adj_left hvw hvU)⟩
  · push Not at hout
    have hin : ∃ w : V, D.Adj w u := by
      by_contra hin; push Not at hin; exact hnotiso_u (isIsolated_iff.mpr ⟨hout, hin⟩)
    obtain ⟨w, hwu⟩ := hin
    have hwv : D.Adj w v := (sameInNeighbor_iff.mp huv.sameInNeighbor w).mp hwu
    exact ⟨fun huU ↦ hbip.mem_left_of_adj_right hwv (hbip.mem_right_of_adj_left' hwu huU),
      fun hvU ↦ hbip.mem_left_of_adj_right hwu (hbip.mem_right_of_adj_left' hwv hvU)⟩

/-- **Lemma 4.1 (`lem30102024`, `L222-233`)**: for any non-isolated twin class `C` of a
bipartite digraph `(D, U, W)`, the twin-class symmetric subgroup `D.twinClassAut C` lies in
`D.colorPreservingAut U` (and in general `D.twinClassAut C ≤ D.Iso D` with
`D.twinClassAutEquiv C : D.twinClassAut C ≃* Equiv.Perm C.carrier`). -/
theorem twinClassAut_le_colorPreservingAut {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) (C : D.TwinClass) (hnotiso : ∃ v ∈ C.carrier, ¬ D.IsIsolated v) :
    D.twinClassAut C ≤ D.colorPreservingAut U := by
  obtain ⟨v₀, hv₀C, hv₀_iso⟩ := hnotiso
  rintro _ ⟨τ, rfl⟩ x
  by_cases hx : x ∈ C.carrier
  · have hτx : (D.twinClassPerm C τ x : V) ∈ C.carrier := by
      rw [twinClassPerm_apply_of_mem _ hx]; exact (τ ⟨x, hx⟩).2
    have hx₀ : D.SameNeighbor v₀ x := TwinClass.sameNeighbor_of_mem_carrier hv₀C hx
    have hτx₀ : D.SameNeighbor v₀ (D.twinClassPerm C τ x) :=
      TwinClass.sameNeighbor_of_mem_carrier hv₀C hτx
    exact (sameNeighbor_mem_left_iff hbip hτx₀ hv₀_iso).symm.trans
      (sameNeighbor_mem_left_iff hbip hx₀ hv₀_iso)
  · rw [twinClassPerm_apply_of_not_mem _ hx]

/-- If isolated vertices of a bipartite digraph `(D, U, W)` do not straddle `U` and `W`, then the
entire twin automorphism subgroup `D.twinAutSubgroup` lies in `D.colorPreservingAut U`. -/
theorem twinAutSubgroup_le_colorPreservingAut {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W)
    (hiso : ∀ ⦃u w : V⦄, D.IsIsolated u → D.IsIsolated w → (u ∈ U ↔ w ∈ U)) :
    D.twinAutSubgroup ≤ D.colorPreservingAut U := by
  intro σ hσ v
  by_cases hv : D.IsIsolated v
  · exact hiso (hv.sameNeighbor_iff.mp (hσ v).symm) hv
  · exact (sameNeighbor_mem_left_iff hbip (hσ v).symm hv).symm

/-- An automorphism `σ : D.Iso D` lies in `D.twinAutSubgroup` if and only if it stabilizes every
twin class `C.carrier` setwise (`L241`). -/
theorem mem_twinAutSubgroup_iff_forall_twinClass_mem {D : Digraph V} {σ : D.Iso D} :
    σ ∈ D.twinAutSubgroup ↔ ∀ (C : D.TwinClass) {x : V}, x ∈ C.carrier → σ x ∈ C.carrier := by
  constructor
  · intro hσ C x hx
    rw [TwinClass.mem_carrier] at hx ⊢
    exact (toTwinClass_eq_iff.mpr (hσ x)).trans hx
  · intro hC x
    exact TwinClass.sameNeighbor_of_mem_carrier
      (hC (D.toTwinClass x) (TwinClass.mem_carrier_self D x)) (TwinClass.mem_carrier_self D x)

/-- **Proposition 4.2 (`pro30102024`, `L236-242`)**: for any digraph `D` with finitely many twin
classes, `D.twinAutSubgroup` is normal in `D.Iso D`, equals `⨆ C : D.TwinClass, D.twinClassAut C`,
and splits as `D.twinAutSubgroup ≃* ∀ C : D.TwinClass, Equiv.Perm C.carrier`. -/
theorem twinAutSubgroup_normal_and_prod (D : Digraph V) [Finite D.TwinClass] :
    D.twinAutSubgroup.Normal ∧
    D.twinAutSubgroup = ⨆ C : D.TwinClass, D.twinClassAut C ∧
    Nonempty (D.twinAutSubgroup ≃* ∀ C : D.TwinClass, Equiv.Perm C.carrier) :=
  ⟨D.normal_twinAutSubgroup, D.twinAutSubgroup_eq_iSup, ⟨D.twinAutSubgroupEquiv⟩⟩

/-- **Theorem 4.3 (`pro04112024`, `L244-246`)**: for any bipartite digraph `(D, U, W)`, its
classical twin quotient `D.twinQuotient` is canonically isomorphic to the `Γ`-quotient
`D.orbitQuotient D.twinAutSubgroup`, and is bipartite when isolated vertices do not straddle `U`
and `W`. -/
theorem twinQuotient_iso_orbitQuotient_twinAut {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W)
    (hiso : ∀ ⦃u w : V⦄, D.IsIsolated u → D.IsIsolated w → (u ∈ U ↔ w ∈ U)) :
    Nonempty ((D.orbitQuotient D.twinAutSubgroup).Iso D.twinQuotient) ∧
    D.twinQuotient.IsBipartiteWith (D.twinQuotientHom '' U) (D.twinQuotientHom '' W) := by
  refine ⟨⟨D.orbitQuotientTwinAutIso⟩, ?_⟩
  have hbipQ := isBipartiteWith_orbitQuotient hbip (twinAutSubgroup_le_colorPreservingAut hbip hiso)
  have hU : D.orbitQuotientTwinAutIso '' (D.orbitQuotientHom D.twinAutSubgroup '' U) =
      D.twinQuotientHom '' U := by
    ext q; obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    simp only [Set.mem_image, orbitQuotientHom_apply]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hEq⟩
      exact ⟨u, hu, hEq⟩
    · rintro ⟨u, hu, hEq⟩
      exact ⟨⟦u⟧, ⟨u, hu, rfl⟩, hEq⟩
  have hW : D.orbitQuotientTwinAutIso '' (D.orbitQuotientHom D.twinAutSubgroup '' W) =
      D.twinQuotientHom '' W := by
    ext q; obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    simp only [Set.mem_image, orbitQuotientHom_apply]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, hEq⟩
      exact ⟨w, hw, hEq⟩
    · rintro ⟨w, hw, hEq⟩
      exact ⟨⟦w⟧, ⟨w, hw, rfl⟩, hEq⟩
  rw [← hU, ← hW]
  exact D.orbitQuotientTwinAutIso.isBipartiteWith_iff.mp hbipQ

/-- **Classical quotient action embedding (`L110-111`)**: when isolated vertices of a bipartite
digraph `(D, U, W)` do not straddle `U` and `W`, `Γ = D.twinAutSubgroup` is normal in
`Aut_I(D) = D.colorPreservingAut U` and `Aut_I(D) / Γ` embeds injectively into
`Aut_I(∂D) = D.twinQuotient.colorPreservingAut (D.twinQuotientHom '' U)`. -/
def colorPreservingAutTwinQuotientActHom {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W)
    (hiso : ∀ ⦃u w : V⦄, D.IsIsolated u → D.IsIsolated w → (u ∈ U ↔ w ∈ U)) :
    (D.colorPreservingAut U ⧸ D.twinAutSubgroup.subgroupOf (D.colorPreservingAut U)) →*
      D.twinQuotient.colorPreservingAut (D.twinQuotientHom '' U) :=
  (D.twinQuotientActHom (D.colorPreservingAut U)).codRestrict
    (D.twinQuotient.colorPreservingAut (D.twinQuotientHom '' U)) (by
      intro q
      refine QuotientGroup.induction_on q fun g a ↦ ?_
      obtain ⟨v, rfl⟩ := Quotient.exists_rep a
      rw [twinQuotientActHom_mk_apply]
      constructor
      · rintro ⟨u, hu, hEq⟩
        change (⟦u⟧ : D.TwinClass) = ⟦(g : D.Iso D) v⟧ at hEq
        rw [Quotient.eq] at hEq
        have hgu : (g : D.Iso D) v ∈ U := by
          by_cases hu_iso : D.IsIsolated u
          · exact (hiso (hu_iso.sameNeighbor_iff.mp hEq) hu_iso).mpr hu
          · exact (sameNeighbor_mem_left_iff hbip hEq hu_iso).mp hu
        exact ⟨v, (g.2 v).mp hgu, rfl⟩
      · rintro ⟨u, hu, hEq⟩
        change (⟦u⟧ : D.TwinClass) = ⟦v⟧ at hEq
        rw [Quotient.eq] at hEq
        have hvU : v ∈ U := by
          by_cases hu_iso : D.IsIsolated u
          · exact (hiso hu_iso (hu_iso.sameNeighbor_iff.mp hEq)).mp hu
          · exact (sameNeighbor_mem_left_iff hbip hEq hu_iso).mp hu
        exact ⟨(g : D.Iso D) v, (g.2 v).mpr hvU, rfl⟩)

theorem injective_colorPreservingAutTwinQuotientActHom {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W)
    (hiso : ∀ ⦃u w : V⦄, D.IsIsolated u → D.IsIsolated w → (u ∈ U ↔ w ∈ U)) :
    Injective (colorPreservingAutTwinQuotientActHom hbip hiso) := by
  intro a b hab
  exact D.injective_twinQuotientActHom (D.colorPreservingAut U) (congrArg Subtype.val hab)

/-- **Proposition 4.4 (`pro05112924` & `Remark`, `L248-256`)**: if the color classes `U, W` of a
bipartite digraph `(D, U, W)` are partitioned into blocks `X₁ i ⊆ U`, `X₂ j ⊆ W` carrying
pointwise-complement-fixing subgroups `H₁ i, H₂ j ≤ D.colorPreservingAut U` acting transitively on
each block, then every block consists of pairwise twins, `Sum.elim H₁ H₂` is supremum-independent,
and `(⨆ i, H₁ i) ⊔ (⨆ j, H₂ j) ≤ D.twinAutSubgroup`. -/
theorem twinClasses_of_pairwise_transitive_fix_compl {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) {ι₁ ι₂ : Type*}
    {X₁ : ι₁ → Set V} {X₂ : ι₂ → Set V}
    (hX₁_sub : ∀ i, X₁ i ⊆ U) (hX₂_sub : ∀ j, X₂ j ⊆ W)
    (hX₁_disj : Pairwise (Disjoint on X₁)) (hX₂_disj : Pairwise (Disjoint on X₂))
    {H₁ : ι₁ → Subgroup (D.Iso D)} {H₂ : ι₂ → Subgroup (D.Iso D)}
    (hfix₁ : ∀ i, ∀ g ∈ H₁ i, ∀ v ∉ X₁ i, g v = v)
    (hfix₂ : ∀ j, ∀ g ∈ H₂ j, ∀ v ∉ X₂ j, g v = v)
    (htrans₁ : ∀ i, ∀ x ∈ X₁ i, ∀ y ∈ X₁ i, ∃ g ∈ H₁ i, g x = y)
    (htrans₂ : ∀ j, ∀ x ∈ X₂ j, ∀ y ∈ X₂ j, ∃ g ∈ H₂ j, g x = y) :
    (∀ i, ∀ x ∈ X₁ i, ∀ y ∈ X₁ i, D.SameNeighbor x y) ∧
    (∀ j, ∀ x ∈ X₂ j, ∀ y ∈ X₂ j, D.SameNeighbor x y) ∧
    iSupIndep (Sum.elim H₁ H₂) ∧
    (⨆ i, H₁ i) ⊔ (⨆ j, H₂ j) ≤ D.twinAutSubgroup := by
  let X : ι₁ ⊕ ι₂ → Set V := Sum.elim X₁ X₂
  let H : ι₁ ⊕ ι₂ → Subgroup (D.Iso D) := Sum.elim H₁ H₂
  have hX_disj : Pairwise (Disjoint on X) := by
    rintro (i₁ | j₁) (i₂ | j₂) hne
    · exact hX₁_disj (fun h ↦ hne (congrArg Sum.inl h))
    · exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hbip.not_mem_right_of_mem_left (hX₁_sub i₁ hv₁) (hX₂_sub j₂ hv₂)
    · exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hbip.not_mem_right_of_mem_left (hX₁_sub i₂ hv₂) (hX₂_sub j₁ hv₁)
    · exact hX₂_disj (fun h ↦ hne (congrArg Sum.inr h))
  have hindep : ∀ k : ι₁ ⊕ ι₂, ∀ ⦃u v : V⦄, u ∈ X k → v ∈ X k → ¬ D.Adj u v := by
    rintro (i | j) u v hu hv
    · exact hbip.not_adj_of_mem_left (hX₁_sub i hu) (hX₁_sub i hv)
    · exact hbip.not_adj_of_mem_right (hX₂_sub j hu) (hX₂_sub j hv)
  have hfix : ∀ k, ∀ g ∈ H k, ∀ v ∉ X k, g v = v := by
    rintro (i | j)
    · exact hfix₁ i
    · exact hfix₂ j
  have htrans : ∀ k, ∀ x ∈ X k, ∀ y ∈ X k, ∃ g ∈ H k, g x = y := by
    rintro (i | j)
    · exact htrans₁ i
    · exact htrans₂ j
  have hsame := D.sameNeighbor_of_pairwise_isTransitive_fix_compl hindep hfix htrans
  have hle := D.le_twinAutSubgroup_of_pairwise_isTransitive_fix_compl hindep hfix htrans
  refine ⟨fun i ↦ hsame (.inl i), fun j ↦ hsame (.inr j),
    D.iSupIndep_of_pairwise_disjoint_fix_compl hX_disj hfix, ?_⟩
  rw [iSup_sum] at hle
  exact hle

/-- In Proposition 4.4 (`L250`), subgroups `H₁ i, H₂ j` acting on `X₁ i ⊆ U` and `X₂ j ⊆ W` and
fixing complements pointwise automatically preserve color classes (`≤ D.colorPreservingAut U`) and,
for finite index families, assemble into `(∀ i, H₁ i) × (∀ j, H₂ j) ≃* ↥(⨆ H₁ ⊔ ⨆ H₂)`. -/
theorem twinClasses_colorPreserving_and_prod_of_fix_compl {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {X₁ : ι₁ → Set V} {X₂ : ι₂ → Set V}
    (hX₁_sub : ∀ i, X₁ i ⊆ U) (hX₂_sub : ∀ j, X₂ j ⊆ W)
    (hX₁_disj : Pairwise (Disjoint on X₁)) (hX₂_disj : Pairwise (Disjoint on X₂))
    {H₁ : ι₁ → Subgroup (D.Iso D)} {H₂ : ι₂ → Subgroup (D.Iso D)}
    (hfix₁ : ∀ i, ∀ g ∈ H₁ i, ∀ v ∉ X₁ i, g v = v)
    (hfix₂ : ∀ j, ∀ g ∈ H₂ j, ∀ v ∉ X₂ j, g v = v) :
    (⨆ i, H₁ i) ⊔ (⨆ j, H₂ j) ≤ D.colorPreservingAut U ∧
    Nonempty (((∀ i, H₁ i) × (∀ j, H₂ j)) ≃* ↥((⨆ i, H₁ i) ⊔ (⨆ j, H₂ j))) := by
  let X : ι₁ ⊕ ι₂ → Set V := Sum.elim X₁ X₂
  let H : ι₁ ⊕ ι₂ → Subgroup (D.Iso D) := Sum.elim H₁ H₂
  have hX_disj : Pairwise (Disjoint on X) := by
    rintro (i₁ | j₁) (i₂ | j₂) hne
    · exact hX₁_disj (fun h ↦ hne (congrArg Sum.inl h))
    · exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hbip.not_mem_right_of_mem_left (hX₁_sub i₁ hv₁) (hX₂_sub j₂ hv₂)
    · exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hbip.not_mem_right_of_mem_left (hX₁_sub i₂ hv₂) (hX₂_sub j₁ hv₁)
    · exact hX₂_disj (fun h ↦ hne (congrArg Sum.inr h))
  have hfix : ∀ k, ∀ g ∈ H k, ∀ v ∉ X k, g v = v := fun k ↦ k.casesOn hfix₁ hfix₂
  have hCP : (⨆ i, H₁ i) ⊔ (⨆ j, H₂ j) ≤ D.colorPreservingAut U := by
    refine sup_le (iSup_le fun i g hg v ↦ ?_) (iSup_le fun j g hg v ↦ ?_)
    · by_cases hv : v ∈ X₁ i
      · have hgv : g v ∈ X₁ i := by
          by_contra hnot
          have hg1 : g⁻¹ ∈ H₁ i := (H₁ i).inv_mem hg
          have hfx := hfix₁ i g⁻¹ hg1 (g v) hnot
          change (g⁻¹ * g) v = g v at hfx
          rw [inv_mul_cancel, RelIso.one_apply] at hfx
          exact hnot (hfx ▸ hv)
        exact iff_of_true (hX₁_sub i hgv) (hX₁_sub i hv)
      · rw [hfix₁ i g hg v hv]
    · by_cases hv : v ∈ X₂ j
      · have hgv : g v ∈ X₂ j := by
          by_contra hnot
          have hg1 : g⁻¹ ∈ H₂ j := (H₂ j).inv_mem hg
          have hfx := hfix₂ j g⁻¹ hg1 (g v) hnot
          change (g⁻¹ * g) v = g v at hfx
          rw [inv_mul_cancel, RelIso.one_apply] at hfx
          exact hnot (hfx ▸ hv)
        exact iff_of_false (hbip.not_mem_left_of_mem_right (hX₂_sub j hgv))
          (hbip.not_mem_left_of_mem_right (hX₂_sub j hv))
      · rw [hfix₂ j g hg v hv]
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  have eSum := D.disjointSuppPiEquiv hX_disj hfix
  have eSup : ↥(⨆ k : ι₁ ⊕ ι₂, H k) ≃* ↥((⨆ i, H₁ i) ⊔ (⨆ j, H₂ j)) :=
    MulEquiv.subgroupCongr (@iSup_sum (Subgroup (D.Iso D)) ι₁ ι₂ _ H)
  let eProd : ((∀ i, H₁ i) × (∀ j, H₂ j)) ≃* (∀ k : ι₁ ⊕ ι₂, H k) :=
    { toFun := fun fg k ↦ Sum.casesOn k fg.1 fg.2
      invFun := fun h ↦ (fun i ↦ h (.inl i), fun j ↦ h (.inr j))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ funext fun k ↦ by rcases k with i | j <;> rfl
      map_mul' := fun _ _ ↦ funext fun k ↦ by rcases k with i | j <;> rfl }
  exact ⟨hCP, ⟨(eProd.trans eSum).trans eSup⟩⟩

/-- Every non-isolated twin class of a bipartite digraph lies inside `U` or `W` (`L139`). -/
theorem twinClass_subset_left_or_right_of_not_isIsolated {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) (C : D.TwinClass) (hnot : ∃ v ∈ C.carrier, ¬ D.IsIsolated v) :
    C.carrier ⊆ U ∨ C.carrier ⊆ W := by
  obtain ⟨v₀, hv₀C, hv₀⟩ := hnot
  rcases hbip.mem_or_mem v₀ with hv₀U | hv₀W
  · left; intro x hx
    exact (sameNeighbor_mem_left_iff hbip (TwinClass.sameNeighbor_of_mem_carrier hv₀C hx)
      hv₀).mp hv₀U
  · right; intro x hx
    rw [← hbip.compl_left_eq_right]
    exact fun hxU ↦ hbip.not_mem_right_of_mem_left
      ((sameNeighbor_mem_left_iff hbip (TwinClass.sameNeighbor_of_mem_carrier hv₀C hx) hv₀).mpr hxU)
      hv₀W

/-- In `D.twinQuotient`, any two isolated vertices coincide (`C₀` is unique, `L139`). -/
theorem eq_of_isIsolated_twinQuotient_paper (D : Digraph V) {C₁ C₂ : D.TwinClass}
    (h₁ : D.twinQuotient.IsIsolated C₁) (h₂ : D.twinQuotient.IsIsolated C₂) : C₁ = C₂ :=
  D.eq_of_isIsolated_twinQuotient h₁ h₂

/-- **Unconditional bipartiteness of `∂D` (`L139`)**: every bipartite digraph `D` (even with
isolated vertices straddling `U` and `W`) has bipartite classical twin quotient `D.twinQuotient`. -/
theorem isBipartite_twinQuotient_of_isBipartiteWith {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) :
    ∃ U' W' : Set D.TwinClass, D.twinQuotient.IsBipartiteWith U' W' := by
  let U' : Set D.TwinClass :=
    {C : D.TwinClass | (∃ v ∈ C.carrier, ¬ D.IsIsolated v) ∧ C.carrier ⊆ U} ∪
      {C : D.TwinClass | ∀ v ∈ C.carrier, D.IsIsolated v}
  let W' : Set D.TwinClass :=
    {C : D.TwinClass | (∃ v ∈ C.carrier, ¬ D.IsIsolated v) ∧ C.carrier ⊆ W}
  refine ⟨U', W', Set.disjoint_left.mpr fun C hU hW ↦ ?_, ?_, fun C₁ C₂ hAdj ↦ ?_⟩
  · rcases hU with ⟨_, hCU⟩ | hIso
    · obtain ⟨v, hv⟩ := C.carrier_nonempty
      exact hbip.not_mem_right_of_mem_left (hCU hv) (hW.2 hv)
    · obtain ⟨v, hv, hvnot⟩ := hW.1
      exact hvnot (hIso v hv)
  · ext C; constructor
    · intro _; trivial
    · intro _
      by_cases hnot : ∃ v ∈ C.carrier, ¬ D.IsIsolated v
      · rcases twinClass_subset_left_or_right_of_not_isIsolated hbip C hnot with hCU | hCW
        · exact .inl (.inl ⟨hnot, hCU⟩)
        · exact .inr ⟨hnot, hCW⟩
      · push Not at hnot
        exact .inl (.inr hnot)
  · rw [twinQuotient_adj] at hAdj
    rcases hAdj with ⟨u, v, rfl, rfl, huv⟩
    have hu_not : ¬ D.IsIsolated u := fun hi ↦ hi.not_adj_left v huv
    have hv_not : ¬ D.IsIsolated v := fun hi ↦ hi.not_adj_right u huv
    have hnot1 : ∃ x ∈ (D.toTwinClass u).carrier, ¬ D.IsIsolated x :=
      ⟨u, TwinClass.mem_carrier_self D u, hu_not⟩
    have hnot2 : ∃ x ∈ (D.toTwinClass v).carrier, ¬ D.IsIsolated x :=
      ⟨v, TwinClass.mem_carrier_self D v, hv_not⟩
    rcases hbip.mem_of_adj huv with ⟨huU, hvW⟩ | ⟨huW, hvU⟩
    · refine .inl ⟨.inl ⟨hnot1, ?_⟩, ⟨hnot2, ?_⟩⟩
      · exact (twinClass_subset_left_or_right_of_not_isIsolated hbip _ hnot1).resolve_right
          fun h ↦ hbip.not_mem_right_of_mem_left huU (h (TwinClass.mem_carrier_self D u))
      · exact (twinClass_subset_left_or_right_of_not_isIsolated hbip _ hnot2).resolve_left
          fun h ↦ hbip.not_mem_right_of_mem_left (h (TwinClass.mem_carrier_self D v)) hvW
    · refine .inr ⟨⟨hnot1, ?_⟩, .inl ⟨hnot2, ?_⟩⟩
      · exact (twinClass_subset_left_or_right_of_not_isIsolated hbip _ hnot1).resolve_left
          fun h ↦ hbip.not_mem_right_of_mem_left (h (TwinClass.mem_carrier_self D u)) huW
      · exact (twinClass_subset_left_or_right_of_not_isIsolated hbip _ hnot2).resolve_right
          fun h ↦ hbip.not_mem_right_of_mem_left hvU (h (TwinClass.mem_carrier_self D v))

/-- Sharpness of the consistent-isolation condition (`hiso`): on `⊥ : Digraph (Fin 2)` with parts
`{0}` and `{1}`, `twinAutSubgroup` swaps `0 ↔ 1` and fails to preserve colors. -/
theorem exists_bipartite_isolated_twinAutSubgroup_not_le_colorPreservingAut :
    ∃ (D : Digraph (Fin 2)) (U W : Set (Fin 2)),
      D.IsBipartiteWith U W ∧ ¬ D.twinAutSubgroup ≤ D.colorPreservingAut U := by
  refine ⟨⊥, {0}, {1}, ⟨Set.disjoint_singleton.mpr (by decide),
    by ext v; fin_cases v <;> simp, fun _ _ h ↦ False.elim h⟩, fun hle ↦ ?_⟩
  let sw : (⊥ : Digraph (Fin 2)).Iso (⊥ : Digraph (Fin 2)) :=
    { toEquiv := Equiv.swap 0 1, map_rel_iff' := .rfl }
  have hmem : sw ∈ (⊥ : Digraph (Fin 2)).twinAutSubgroup := fun v ↦ by
    exact ((isIsolated_bot (sw v)).sameNeighbor (isIsolated_bot v))
  have h0 : sw 0 ∈ ({0} : Set (Fin 2)) := ((hle hmem) 0).mpr rfl
  rw [show sw 0 = 1 from rfl] at h0
  revert h0
  decide

/-- The classical twin quotient `D.twinQuotient` is thin (`L140`). -/
theorem isTwinFree_twinQuotient_paper (D : Digraph V) : D.twinQuotient.IsTwinFree :=
  D.isTwinFree_twinQuotient

/-- **Idempotence of the classical twin quotient (`∂(∂D) ≃ ∂D`, `L140`)**. -/
noncomputable def twinQuotient_iso_twinQuotient_twinQuotient (D : Digraph V) :
    D.twinQuotient.twinQuotient.Iso D.twinQuotient :=
  have hinj : Injective D.twinQuotient.toTwinClass := fun _ _ h ↦
    isTwinFree_iff_sameNeighbor_eq.mp D.isTwinFree_twinQuotient (toTwinClass_eq_iff.mp h)
  let e := Equiv.ofBijective D.twinQuotient.toTwinClass
    ⟨hinj, D.twinQuotient.toTwinClass_surjective⟩
  { toEquiv := e.symm
    map_rel_iff' := fun {A B} ↦ by
      obtain ⟨C₁, rfl⟩ := D.twinQuotient.toTwinClass_surjective A
      obtain ⟨C₂, rfl⟩ := D.twinQuotient.toTwinClass_surjective B
      have h1 : e.symm (D.twinQuotient.toTwinClass C₁) = C₁ := e.symm_apply_apply C₁
      have h2 : e.symm (D.twinQuotient.toTwinClass C₂) = C₂ := e.symm_apply_apply C₂
      rw [h1, h2]
      exact (twinQuotient_adj_mk).symm }

end TwinSubgroups

end Papers.arxiv_2502_18944
