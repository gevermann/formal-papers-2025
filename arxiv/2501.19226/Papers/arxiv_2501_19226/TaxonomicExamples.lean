module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean F. Du Plessis, Zurab Janelidze,
   Bernardus A. Wessels, "What is Connectivity?", arXiv:2501.19226,
   https://arxiv.org/abs/2501.19226, DOI: https://doi.org/10.1007/s10485-025-09840-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.UpperLower.Principal
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Papers.arxiv_2501_19226.PreconnectivityExamples

import Mathlib.Topology.Order.IntermediateValue

/-!
# Taxonomic Examples and Separation Witnesses for Connectivity Lattices

Concrete constructions and separation witnesses across adjoined-top extensions `WithTop L`,
connected subsets of topological spaces, principal lower sets of downward-growing rooted-forest
posets, separated antichain connectivities, well-founded atom antichain connectivities in
`WithTop Lattice.DiamondM3`, and separated connectivities under `WithTop`, formalizing standalone
examples `\label{exaY}`, and
`\label{exaZ}` of Section 3 of *What is connectivity?* by Jean F. Du Plessis, Zurab Janelidze,
and Bernardus A. Wessels (`arXiv:2501.19226`, lines 675–738) inside
`namespace Papers.arxiv_2501_19226` under standard Lean axioms.

## Main declarations

- **Adjoining a new top element (`WithTop L`):** `instCompleteLatticeWithTop`,
  `coe_sSup_withTop`, `sSup_coe_image_withTop`, `withTopLift`, `withTopLiftOrderIso`,
  `isConnectivity_iff_withTopLift`, `not_isCl2_withTopLift`, `connComponents_withTopLift_coe`,
  `isWellFoundedConnectivity_withTopLift_iff_nontrivial`,
  `isWellFoundedConnectivity_and_isTypicalConnectivity_withTopLift`,
  `isWellFoundedConnectivity_and_isSerraConnectivity_empty_unit`,
  `not_isWellFoundedConnectivity_withTopLift_empty_unit`.
- **Connected subsets of topological spaces:** `connectedSets`,
  `isSerraConnectivity_connectedSets`, `isSeparatedConnectivity_connectedSets_iff`,
  `not_isSeparatedConnectivity_connectedSets_real`.
- **Principal lower sets of rooted-forest posets:** `principalLowerSets`,
  `not_isCl0_principalLowerSets`, `isCl2_principalLowerSets`, `isCl3_principalLowerSets`,
  `isSerraConnectivity_principalLowerSets`, `isSeparatedConnectivity_principalLowerSets`,
  `isAbsoluteConnectivity_principalLowerSets`.
- **Separated antichain connectivities:** `connComponents_of_isAntichain`,
  `isSeparatedConnectivity_iff_of_isAntichain`, `isSeparatedConnectivity_of_unique_mem`,
  `finThreePathPair`, `isSeparatedConnectivity_finThreePathPair`, `not_isCl1_finThreePathPair`,
  `not_isTypicalConnectivity_finThreePathPair`.
- **Well-founded antichain connectivities and `WithTop Lattice.DiamondM3`:**
  `isWellFoundedConnectivity_iff_isCl1Half_of_isAntichain`,
  `eq_setOf_isAtom_of_isAntichain_of_isWellFoundedConnectivity`, `diamondM3WithTopAtoms`,
  `diamondM3WithTopAtoms_eq_setOf_isAtom`, `isWellFoundedConnectivity_diamondM3WithTopAtoms`,
  `isTypicalConnectivity_diamondM3WithTopAtoms`,
  `not_isSeparatedConnectivity_diamondM3WithTopAtoms`,
  `not_isSaturatedConnectivity_diamondM3WithTopAtoms`.
- **Separated connectivities under `WithTop`:** `isCl3_iff_withTopLift`,
  `isSeparatedConnectivity_iff_withTopLift`, `withTopLift_wellFounded_separated_not_saturated`,
  `boolSingletons`, `isSeparatedConnectivity_boolSingletons`, `isSerraConnectivity_boolSingletons`,
  `withTopLift_boolSingletons_wellFounded_separated_not_saturated`.

## Source correspondence

From `main.tex` (`arXiv:2501.19226`, Section 3, lines 675–738):
- `\label{exaY}` (lines 675–677): `instCompleteLatticeWithTop`, `withTopLift`,
  `isConnectivity_iff_withTopLift`, `not_isCl2_withTopLift`,
  `isWellFoundedConnectivity_withTopLift_iff_nontrivial`,
  `isWellFoundedConnectivity_and_isTypicalConnectivity_withTopLift`,
  `isWellFoundedConnectivity_and_isSerraConnectivity_empty_unit`,
  `not_isWellFoundedConnectivity_withTopLift_empty_unit`.
- `\label{exaL}` (lines 704–706): `connectedSets`, `isSerraConnectivity_connectedSets`,
  `isSeparatedConnectivity_connectedSets_iff`, `not_isSeparatedConnectivity_connectedSets_real`.
- `\label{exaK}` (lines 708–709): `principalLowerSets`, `isSerraConnectivity_principalLowerSets`,
  `isSeparatedConnectivity_principalLowerSets`, `isAbsoluteConnectivity_principalLowerSets`.
- `\label{exaW}` (lines 711–713): `isSeparatedConnectivity_iff_of_isAntichain`,
  `isSeparatedConnectivity_of_unique_mem`, `isSeparatedConnectivity_finThreePathPair`,
  `not_isTypicalConnectivity_finThreePathPair`.
- `\label{exaX}` (lines 715–734): `isWellFoundedConnectivity_iff_isCl1Half_of_isAntichain`,
  `eq_setOf_isAtom_of_isAntichain_of_isWellFoundedConnectivity`,
  `diamondM3WithTopAtoms_eq_setOf_isAtom`, `isWellFoundedConnectivity_diamondM3WithTopAtoms`,
  `isTypicalConnectivity_diamondM3WithTopAtoms`,
  `not_isSeparatedConnectivity_diamondM3WithTopAtoms`,
  `not_isSaturatedConnectivity_diamondM3WithTopAtoms`.
- `\label{exaZ}` (lines 736–738): `isCl3_iff_withTopLift`,
  `isSeparatedConnectivity_iff_withTopLift`, `withTopLift_wellFounded_separated_not_saturated`,
  `withTopLift_boolSingletons_wellFounded_separated_not_saturated`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

open scoped Papers.arxiv_2501_19226

/-! ### 1. Adjoining a New Top Element (`WithTop L`) -/

section WithTopExtension

/-- Scoped `CompleteLattice` structure on `WithTop L` extending the canonical `Lattice`,
`BoundedOrder`, `SupSet`, and `InfSet` instances on `WithTop L` without diamonds. -/
noncomputable scoped instance instCompleteLatticeWithTop (L : Type*) [CompleteLattice L] :
    CompleteLattice (WithTop L) where
  __ := (inferInstance : Lattice (WithTop L))
  __ := (inferInstance : BoundedOrder (WithTop L))
  __ := (inferInstance : SupSet (WithTop L))
  __ := (inferInstance : InfSet (WithTop L))
  isLUB_sSup s := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [WithTop.sSup_empty]; exact isLUB_empty
    · exact WithTop.isLUB_sSup' hs
  isGLB_sInf s := WithTop.isGLB_sInf' (OrderBot.bddBelow s)

/-- In `WithTop L`, any subset `S` not containing `⊤` has supremum `↑(sSup ((↑) ⁻¹' S))`. -/
theorem coe_sSup_withTop {L : Type*} [CompleteLattice L] {S : Set (WithTop L)}
    (h : ⊤ ∉ S) : sSup S = ((sSup ((↑) ⁻¹' S) : L) : WithTop L) :=
  WithTop.sSup_eq h (OrderTop.bddAbove _)

/-- Coercing a subset `S : Set L` into `WithTop L` commutes with `sSup`. -/
theorem sSup_coe_image_withTop {L : Type*} [CompleteLattice L] (S : Set L) :
    sSup (((↑) : L → WithTop L) '' S) = ((sSup S : L) : WithTop L) :=
  (WithTop.coe_sSup' (OrderTop.bddAbove S)).symm

/-- Embedded image `((↑) : L → WithTop L) '' C` of a subset `C : Set L` in `WithTop L`. -/
def withTopLift {L : Type*} (C : Set L) : Set (WithTop L) :=
  ((↑) : L → WithTop L) '' C
lemma withTopLift_def {L : Type*} (C : Set L) :
    withTopLift C = ((↑) : L → WithTop L) '' C := rfl
@[simp, grind =] lemma coe_mem_withTopLift_iff {L : Type*} {C : Set L} {x : L} :
    (x : WithTop L) ∈ withTopLift C ↔ x ∈ C :=
  ⟨by rintro ⟨y, hy, hyx⟩; exact WithTop.coe_injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
@[simp] lemma top_notMem_withTopLift {L : Type*} (C : Set L) :
    (⊤ : WithTop L) ∉ withTopLift C := by
  rintro ⟨_, -, hx⟩; exact WithTop.coe_ne_top hx

/-- Canonical order isomorphism `↥C ≃o ↥(withTopLift C)`. -/
def withTopLiftOrderIso {L : Type*} [PartialOrder L] (C : Set L) : ↥C ≃o ↥(withTopLift C) where
  toFun c := ⟨(c.1 : WithTop L), c.1, c.2, rfl⟩
  invFun z := ⟨z.1.untop (fun htop ↦ top_notMem_withTopLift C (htop ▸ z.2)), by
    obtain ⟨x, hxC, hxz⟩ := z.2
    have h_eq : z.1.untop (fun htop ↦ top_notMem_withTopLift C (htop ▸ z.2)) = x :=
      WithTop.coe_injective (by simp [← hxz])
    exact h_eq ▸ hxC⟩
  left_inv c := Subtype.ext (WithTop.untop_coe c.1 WithTop.coe_ne_top)
  right_inv z := Subtype.ext (WithTop.coe_untop z.1 _)
  map_rel_iff' := WithTop.coe_le_coe

@[simp] lemma coe_withTopLiftOrderIso {L : Type*} [PartialOrder L] (C : Set L) (c : ↥C) :
    ((withTopLiftOrderIso C c : ↥(withTopLift C)) : WithTop L) = (c.1 : WithTop L) := rfl
@[simp] lemma coe_coe_withTopLiftOrderIso_symm {L : Type*} [PartialOrder L] (C : Set L)
    (z : ↥(withTopLift C)) :
    (((withTopLiftOrderIso C).symm z : ↥C).1 : WithTop L) = (z : WithTop L) :=
  WithTop.coe_untop z.1 _

section WithTopConnectivity
variable {L : Type*} [CompleteLattice L]

/-- `(CL0)` holds for `withTopLift C` in `WithTop L` iff `(CL0)` holds for `C` in `L`. -/
lemma isCl0_withTopLift_iff {C : Set L} :
    IsCl0 (withTopLift C) ↔ IsCl0 C := by
  rw [isCl0_iff, ← WithTop.coe_bot, coe_mem_withTopLift_iff, isCl0_iff]

/-- `withTopLift C` never satisfies `(CL2)` in `WithTop L`, since `⊤` cannot be written as a
supremum of elements from `L`. -/
theorem not_isCl2_withTopLift (C : Set L) : ¬ IsCl2 (withTopLift C) := by
  rw [isCl2_iff]
  intro h2
  obtain ⟨X, hXC, htop⟩ := h2 ⊤
  have hnot_top : (⊤ : WithTop L) ∉ X := fun ht ↦ top_notMem_withTopLift C (hXC ht)
  rw [coe_sSup_withTop hnot_top] at htop
  exact WithTop.top_ne_coe htop

/-- `C` is a connectivity in `L` if and only if `withTopLift C` is a connectivity in
`WithTop L`. -/
theorem isConnectivity_iff_withTopLift {C : Set L} :
    IsConnectivity C ↔ IsConnectivity (withTopLift C) := by
  rw [isConnectivity_iff, isConnectivity_iff, isSubchainmail_iff_forall_isMail_exists,
    isSubchainmail_iff_forall_isMail_exists]
  let e := withTopLiftOrderIso C
  refine ⟨fun h M' hM' ↦ ?_, fun h M hM ↦ ?_⟩
  · obtain ⟨⟨m₀, hm₀⟩, q, hq⟩ := isMail_iff.mp hM'
    have hM_mail : IsMail (e.symm '' M') := isMail_iff.mpr
      ⟨⟨e.symm m₀, m₀, hm₀, rfl⟩, e.symm q, by
        rintro _ ⟨m, hm, rfl⟩; exact e.symm.monotone (hq m hm)⟩
    obtain ⟨a, haC, ha⟩ := h hM_mail
    have himg : ((↑) '' M' : Set (WithTop L)) =
        ((↑) : L → WithTop L) '' ((↑) '' (e.symm '' M') : Set L) := by
      ext z
      simp only [Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨(e.symm m).1, ⟨e.symm m, ⟨m, hm, rfl⟩, rfl⟩,
          coe_coe_withTopLiftOrderIso_symm C m⟩
      · rintro ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩
        exact ⟨m, hm, (coe_coe_withTopLiftOrderIso_symm C m).symm⟩
    have ha_eq : a = sSup ((↑) '' (e.symm '' M') : Set L) := ha.unique (isLUB_sSup _)
    refine ⟨(a : WithTop L), coe_mem_withTopLift_iff.mpr haC, ?_⟩
    rw [ha_eq, ← sSup_coe_image_withTop, ← himg]
    exact isLUB_sSup _
  · obtain ⟨⟨m₀, hm₀⟩, q, hq⟩ := isMail_iff.mp hM
    have hM'_mail : IsMail (e '' M) := isMail_iff.mpr
      ⟨⟨e m₀, m₀, hm₀, rfl⟩, e q, by rintro _ ⟨m, hm, rfl⟩; exact e.monotone (hq m hm)⟩
    obtain ⟨z, hzC, hz_lub⟩ := h hM'_mail
    have himg : ((↑) '' (e '' M) : Set (WithTop L)) =
        ((↑) : L → WithTop L) '' ((↑) '' M : Set L) := by
      ext w
      simp only [Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
        exact ⟨m.1, ⟨m, hm, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
        exact ⟨e m, ⟨m, hm, rfl⟩, rfl⟩
    have hs_eq : sSup (((↑) : L → WithTop L) '' ((↑) '' M : Set L)) =
        ((sSup ((↑) '' M : Set L) : L) : WithTop L) := sSup_coe_image_withTop _
    have hz_eq : z = ((sSup ((↑) '' M : Set L) : L) : WithTop L) :=
      hz_lub.unique (by rw [himg, ← hs_eq]; exact isLUB_sSup _)
    exact ⟨sSup ((↑) '' M : Set L), coe_mem_withTopLift_iff.mp (hz_eq ▸ hzC), isLUB_sSup _⟩

/-- For every `x : L`, the `withTopLift C`-components of `(x : WithTop L)` are the coerced
`C`-components of `x`. -/
theorem connComponents_withTopLift_coe (C : Set L) (x : L) :
    connComponents (withTopLift C) (x : WithTop L) =
      ((↑) : L → WithTop L) '' connComponents C x := by
  ext z
  simp only [mem_connComponents_iff, Set.mem_image]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨⟨c, hcC, rfl⟩, hcx⟩ := hz.prop
    refine ⟨c, ⟨⟨hcC, WithTop.coe_le_coe.mp hcx⟩, fun d ⟨hdC, hdx⟩ hcd ↦ ?_⟩, rfl⟩
    exact WithTop.coe_le_coe.mp
      (hz.le_of_ge ⟨coe_mem_withTopLift_iff.mpr hdC, WithTop.coe_le_coe.mpr hdx⟩
        (WithTop.coe_le_coe.mpr hcd))
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨coe_mem_withTopLift_iff.mpr hc.prop.1, WithTop.coe_le_coe.mpr hc.prop.2⟩, ?_⟩
    rintro w ⟨⟨d, hdC, rfl⟩, hdx⟩ hcd
    exact WithTop.coe_le_coe.mpr
      (hc.le_of_ge ⟨hdC, WithTop.coe_le_coe.mp hdx⟩ (WithTop.coe_le_coe.mp hcd))

/-- For any Serra connectivity `C` in `L`, `withTopLift C` is a well-founded connectivity in
`WithTop L` if and only if `L` is nontrivial. -/
theorem isWellFoundedConnectivity_withTopLift_iff_nontrivial {C : Set L}
    (hS : IsSerraConnectivity C) :
    IsWellFoundedConnectivity (withTopLift C) ↔ Nontrivial L := by
  have h15 : IsCl1Half C := (isSerraConnectivity_iff.mp hS).2.isCl1Half
  have hnot0 : (⊥ : L) ∉ C := isCl0_iff.not.mp (isTypicalConnectivity_iff.mp
    (isSerraConnectivity_iff.mp hS).1).2
  rw [isWellFoundedConnectivity_iff,
    and_iff_right (isConnectivity_iff_withTopLift.mp hS.isConnectivity)]
  refine ⟨fun hwf ↦ ?_, fun _ ↦ isCl1Half_iff.mpr fun z hz ↦ ?_⟩
  · have htop_ne : (⊤ : WithTop L) ≠ ⊥ := by
      rw [← WithTop.coe_bot]; exact WithTop.top_ne_coe
    obtain ⟨w, hwC, -⟩ := isCl1Half_iff.mp hwf htop_ne
    obtain ⟨c, hcC, rfl⟩ := hwC
    exact ⟨⟨c, ⊥, fun hcbot ↦ hnot0 (hcbot ▸ hcC)⟩⟩
  · cases z with
    | top =>
      obtain ⟨c, hcC, -⟩ := isCl1Half_iff.mp h15 (top_ne_bot (α := L))
      exact ⟨(c : WithTop L), coe_mem_withTopLift_iff.mpr hcC, le_top⟩
    | coe x =>
      have hx : x ≠ ⊥ := fun hxbot ↦ hz (hxbot ▸ rfl)
      obtain ⟨c, hcC, hcx⟩ := isCl1Half_iff.mp h15 hx
      exact ⟨(c : WithTop L), coe_mem_withTopLift_iff.mpr hcC, WithTop.coe_le_coe.mpr hcx⟩

/-- For any Serra connectivity `C` in a nontrivial complete lattice `L`, `withTopLift C` is a
well-founded and typical connectivity in `WithTop L` that is no longer a Serra connectivity. -/
theorem isWellFoundedConnectivity_and_isTypicalConnectivity_withTopLift [Nontrivial L] {C : Set L}
    (hS : IsSerraConnectivity C) :
    IsWellFoundedConnectivity (withTopLift C) ∧
      IsTypicalConnectivity (withTopLift C) ∧
      ¬ IsSerraConnectivity (withTopLift C) := by
  have hwf : IsWellFoundedConnectivity (withTopLift C) :=
    (isWellFoundedConnectivity_withTopLift_iff_nontrivial hS).mpr inferInstance
  have hnotK : ¬ IsKernelConnectivity (withTopLift C) := fun hK ↦
    (isTypicalConnectivity_iff.mp (isSerraConnectivity_iff.mp hS).1).2
      (isCl0_withTopLift_iff.mp (isKernelConnectivity_iff.mp hK).2)
  exact ⟨hwf, hwf.isTypicalConnectivity_iff_not_isKernelConnectivity.mpr hnotK,
    fun hserra ↦ not_isCl2_withTopLift C (isSerraConnectivity_iff.mp hserra).2⟩

end WithTopConnectivity

/-- On the trivial one-element lattice `Unit`, `∅` is a well-founded Serra connectivity. -/
theorem isWellFoundedConnectivity_and_isSerraConnectivity_empty_unit :
    IsWellFoundedConnectivity (∅ : Set Unit) ∧ IsSerraConnectivity (∅ : Set Unit) := by
  have h2 : IsCl2 (∅ : Set Unit) := isCl2_iff.mpr fun a ↦
    ⟨∅, Set.Subset.rfl, (Subsingleton.elim a ⊥).trans sSup_empty.symm⟩
  have h1 : IsCl1 (∅ : Set Unit) := isCl1_iff.mpr fun _ hX ⟨x, hx⟩ _ ↦ False.elim (hX hx)
  have hnot0 : ¬ IsCl0 (∅ : Set Unit) := by simp [isCl0_iff]
  have hS : IsSerraConnectivity (∅ : Set Unit) :=
    isSerraConnectivity_iff.mpr ⟨isTypicalConnectivity_iff.mpr ⟨h1, hnot0⟩, h2⟩
  exact ⟨isWellFoundedConnectivity_iff.mpr ⟨hS.isConnectivity, h2.isCl1Half⟩, hS⟩

/-- On `Unit`, `withTopLift (∅ : Set Unit)` fails `IsWellFoundedConnectivity` in `WithTop Unit`
because `⊤ ≠ ⊥` has no connected element below it. -/
theorem not_isWellFoundedConnectivity_withTopLift_empty_unit :
    ¬ IsWellFoundedConnectivity (withTopLift (∅ : Set Unit)) := by
  rw [isWellFoundedConnectivity_withTopLift_iff_nontrivial
    isWellFoundedConnectivity_and_isSerraConnectivity_empty_unit.2]
  exact not_nontrivial Unit

end WithTopExtension

/-! ### 2. Connected Subsets of Topological Spaces -/

section ConnectedSetsTopology

/-- The family `{S : Set X | IsConnected S}` of connected subsets of a topological space `X`. -/
def connectedSets (X : Type*) [TopologicalSpace X] : Set (Set X) := {S : Set X | IsConnected S}
lemma connectedSets_def (X : Type*) [TopologicalSpace X] :
    connectedSets X = {S : Set X | IsConnected S} := rfl
@[simp, grind =] lemma mem_connectedSets_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    S ∈ connectedSets X ↔ IsConnected S := Iff.rfl

/-- For every topological space `X`, `connectedSets X` is a Serra connectivity in `Set X`. -/
theorem isSerraConnectivity_connectedSets (X : Type*) [TopologicalSpace X] :
    IsSerraConnectivity (connectedSets X) :=
  isSerraConnectivity_set_iff.mpr isConnectivitySpace_isConnected

/-- `connectedSets X` is a separated connectivity in `Set X` if and only if `X` is totally
disconnected. -/
theorem isSeparatedConnectivity_connectedSets_iff (X : Type*) [TopologicalSpace X] :
    IsSeparatedConnectivity (connectedSets X) ↔ TotallyDisconnectedSpace X := by
  rw [isSeparatedConnectivity_iff,
    and_iff_right (isSerraConnectivity_connectedSets X).isConnectivity]
  refine ⟨fun h3 ↦ ⟨fun t _ ht_pre x hxt y hyt ↦ ?_⟩, fun htd ↦ isCl3_iff.mpr fun D ↦ ?_⟩
  · have ht_conn : t ∈ connectedSets X := ⟨⟨x, hxt⟩, ht_pre⟩
    let S_sing : Set (Set X) := (fun z : X ↦ ({z} : Set X)) '' t
    have hdisc : IsTotallyMailDisconnectedIn (connectedSets X) S_sing := by
      refine isTotallyMailDisconnectedIn_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨z, -, rfl⟩; exact isConnected_singleton
      · rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ ⟨Q, hQ_conn, hQu, hQv⟩
        obtain ⟨q, hqQ⟩ := hQ_conn.nonempty
        exact congrArg (fun z : X ↦ ({z} : Set X))
          ((Set.mem_singleton_iff.mp (hQu hqQ)).symm.trans (Set.mem_singleton_iff.mp (hQv hqQ)))
    let D : Exterior ↥(connectedSets X) := Exterior.ofTotallyMailDisconnectedIn hdisc
    have hleft : connAdjLeft (connectedSets X) D = t := by
      rw [connAdjLeft_def, Exterior.toAmbientSet_ofTotallyMailDisconnectedIn, Set.sSup_eq_sUnion]
      ext w; simp [S_sing]
    have hcomp := isCl3_iff.mp h3 D
    rw [Exterior.toAmbientSet_ofTotallyMailDisconnectedIn, hleft,
      connComponents_of_mem ht_conn] at hcomp
    have hxt_eq : ({x} : Set X) = t :=
      Set.mem_singleton_iff.mp (hcomp ▸ ⟨x, hxt, rfl⟩)
    exact (Set.mem_singleton_iff.mp (hxt_eq.symm ▸ hyt)).symm
  · have : TotallyDisconnectedSpace X := htd
    have hconn_sing : ∀ {C : Set X}, C ∈ connectedSets X → ∃ x : X, C = {x} := fun {C} hC ↦ by
      obtain ⟨x, hx⟩ := hC.nonempty
      exact ⟨x, Set.Subset.antisymm
        (fun y hy ↦ Set.mem_singleton_iff.mpr (hC.isPreconnected.subsingleton hy hx))
        (Set.singleton_subset_iff.mpr hx)⟩
    ext S
    rw [mem_connComponents_iff]
    refine ⟨fun hS ↦ ⟨⟨D.toAmbientSet_subset hS, le_sSup hS⟩, fun T ⟨hT_conn, _⟩ hST ↦ ?_⟩,
      fun ⟨⟨hS_conn, hS_le⟩, _⟩ ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hconn_sing (D.toAmbientSet_subset hS)
      obtain ⟨y, rfl⟩ := hconn_sing hT_conn
      exact (Set.mem_singleton_iff.mp (hST (Set.mem_singleton x))) ▸ Set.Subset.rfl
    · obtain ⟨x, rfl⟩ := hconn_sing hS_conn
      rw [connAdjLeft_def, Set.sSup_eq_sUnion] at hS_le
      obtain ⟨T, hTD, hxT⟩ := Set.mem_sUnion.mp (hS_le (Set.mem_singleton x))
      obtain ⟨y, rfl⟩ := hconn_sing (D.toAmbientSet_subset hTD)
      exact (Set.mem_singleton_iff.mp hxT) ▸ hTD

/-- On `ℝ`, `connectedSets ℝ` is not a separated connectivity. -/
theorem not_isSeparatedConnectivity_connectedSets_real :
    ¬ IsSeparatedConnectivity (connectedSets ℝ) := by
  rw [isSeparatedConnectivity_connectedSets_iff]
  intro htd
  have : TotallyDisconnectedSpace ℝ := htd
  have hsub : Subsingleton ℝ := subsingleton_of_preconnected_totallyDisconnected
  exact zero_ne_one (hsub.elim (0 : ℝ) 1)

end ConnectedSetsTopology

/-! ### 3. Principal Lower Sets of Rooted-Forest Posets -/

section PrincipalLowerSets

/-- The family `Set.range LowerSet.Iic` of principal lower sets `{x↓ | x : P}` in `LowerSet P`. -/
def principalLowerSets (P : Type*) [Preorder P] : Set (LowerSet P) := Set.range LowerSet.Iic
lemma principalLowerSets_def (P : Type*) [Preorder P] :
    principalLowerSets P = Set.range LowerSet.Iic := rfl
@[simp, grind =] lemma mem_principalLowerSets_iff {P : Type*} [Preorder P] {s : LowerSet P} :
    s ∈ principalLowerSets P ↔ ∃ x : P, LowerSet.Iic x = s := Iff.rfl

/-- `(CL0)` fails for `principalLowerSets P` on any preorder `P`, since `LowerSet.Iic x ≠ ⊥`. -/
theorem not_isCl0_principalLowerSets (P : Type*) [Preorder P] :
    ¬ IsCl0 (principalLowerSets P) := by
  rw [isCl0_iff, mem_principalLowerSets_iff]
  rintro ⟨x, hx⟩
  exact LowerSet.Iic_ne_bot hx

/-- `(CL2)` holds unconditionally for `principalLowerSets P`, since every lower set `s` is the
supremum of `{LowerSet.Iic x | x ∈ s}`. -/
theorem isCl2_principalLowerSets (P : Type*) [Preorder P] :
    IsCl2 (principalLowerSets P) := by
  rw [isCl2_iff]
  intro s
  refine ⟨LowerSet.Iic '' (s : Set P), ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
  · intro x hx
    exact LowerSet.mem_sSup_iff.mpr ⟨LowerSet.Iic x, ⟨x, hx, rfl⟩, LowerSet.mem_Iic_iff.mpr le_rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact LowerSet.Iic_le.mpr hx

/-- `(CL3)` holds unconditionally for `principalLowerSets P` on any poset `P`. -/
theorem isCl3_principalLowerSets (P : Type*) [PartialOrder P] :
    IsCl3 (principalLowerSets P) := by
  rw [isCl3_iff]
  intro D
  let U : LowerSet P := connAdjLeft (principalLowerSets P) D
  have hmemU : ∀ y : P, y ∈ U ↔ ∃ s ∈ D.toAmbientSet, y ∈ s := fun y ↦ by
    rw [show U = sSup D.toAmbientSet from rfl, LowerSet.mem_sSup_iff]
  ext s
  rw [mem_connComponents_iff]
  refine ⟨fun hs ↦ ⟨⟨D.toAmbientSet_subset hs, le_sSup hs⟩, fun t ⟨htP, htU⟩ hst ↦ ?_⟩,
    fun ⟨⟨hsP, hsU⟩, hmax⟩ ↦ ?_⟩
  · obtain ⟨x, hx_eq⟩ := D.toAmbientSet_subset hs
    subst hx_eq
    obtain ⟨y, hy_eq⟩ := htP
    subst hy_eq
    have hxy : x ≤ y := LowerSet.Iic_le.mp hst
    obtain ⟨s', hs'D, hys'⟩ := (hmemU y).mp (LowerSet.Iic_le.mp htU)
    have hxs' : x ∈ s' := s'.lower hxy hys'
    have h_eq : LowerSet.Iic x = s' :=
      (isTotallyMailDisconnectedIn_iff.mp D.isTotallyMailDisconnectedIn_toAmbientSet).2 hs hs'D
        ⟨LowerSet.Iic x, ⟨x, rfl⟩, le_rfl, LowerSet.Iic_le.mpr hxs'⟩
    exact LowerSet.Iic_le.mpr (h_eq ▸ hys')
  · obtain ⟨y, hy_eq⟩ := hsP
    subst hy_eq
    obtain ⟨s', hs'D, hys'⟩ := (hmemU y).mp (LowerSet.Iic_le.mp hsU)
    have hle : LowerSet.Iic y ≤ s' := LowerSet.Iic_le.mpr hys'
    have hge : s' ≤ LowerSet.Iic y := hmax ⟨D.toAmbientSet_subset hs'D, le_sSup hs'D⟩ hle
    exact (le_antisymm hle hge) ▸ hs'D

/-- On any finite poset `P` whose principal upper sets `Set.Ici x` are chains,
`principalLowerSets P` is a Serra connectivity in `LowerSet P`. -/
theorem isSerraConnectivity_principalLowerSets {P : Type*} [PartialOrder P] [Finite P]
    (hch : ∀ x : P, IsChain (· ≤ ·) (Set.Ici x)) :
    IsSerraConnectivity (principalLowerSets P) := by
  refine isSerraConnectivity_iff.mpr ⟨isTypicalConnectivity_iff.mpr
    ⟨isCl1_iff.mpr fun X hX ⟨s₀, hs₀⟩ ⟨b, hb_ne, hbX⟩ ↦ ?_,
      not_isCl0_principalLowerSets P⟩, isCl2_principalLowerSets P⟩
  obtain ⟨z, hzb⟩ := LowerSet.coe_nonempty.mpr hb_ne
  have hcs1 := isCs1_iff.mp (isCs1_principalDownSets_of_forall_ici_isChain hch)
  let Z : Set (Set P) := SetLike.coe '' X
  have hZ_sub : Z ⊆ principalDownSets P := by
    rintro _ ⟨s, hsX, rfl⟩
    obtain ⟨x, hx⟩ := hX hsX
    subst hx
    exact ⟨x, rfl⟩
  have hinter : (⋂₀ Z).Nonempty :=
    ⟨z, Set.mem_sInter.mpr (by rintro _ ⟨s, hsX, rfl⟩; exact hbX s hsX hzb)⟩
  obtain ⟨m, hm⟩ := hcs1 hZ_sub ⟨(s₀ : Set P), s₀, hs₀, rfl⟩ hinter
  refine ⟨m, SetLike.ext fun w ↦ ?_⟩
  rw [LowerSet.mem_Iic_iff, LowerSet.mem_sSup_iff]
  change w ∈ Set.Iic m ↔ ∃ s ∈ X, w ∈ s
  rw [hm]
  simp [Z]

/-- On any finite poset `P` whose principal upper sets `Set.Ici x` are chains,
`principalLowerSets P` is a separated connectivity in `LowerSet P`. -/
theorem isSeparatedConnectivity_principalLowerSets {P : Type*} [PartialOrder P] [Finite P]
    (hch : ∀ x : P, IsChain (· ≤ ·) (Set.Ici x)) :
    IsSeparatedConnectivity (principalLowerSets P) :=
  isSeparatedConnectivity_iff.mpr
    ⟨(isSerraConnectivity_principalLowerSets hch).isConnectivity, isCl3_principalLowerSets P⟩

/-- On any finite poset `P` whose principal upper sets `Set.Ici x` are chains,
`principalLowerSets P` is an absolute connectivity in `LowerSet P`. -/
theorem isAbsoluteConnectivity_principalLowerSets {P : Type*} [PartialOrder P] [Finite P]
    (hch : ∀ x : P, IsChain (· ≤ ·) (Set.Ici x)) :
    IsAbsoluteConnectivity (principalLowerSets P) :=
  isSeparatedConnectivity_and_isSerraConnectivity_iff_isAbsoluteConnectivity.mp
    ⟨isSeparatedConnectivity_principalLowerSets hch, isSerraConnectivity_principalLowerSets hch⟩

end PrincipalLowerSets

/-! ### 4. Separated Antichain Connectivities -/

section SeparatedAntichainConnectivities

/-- When `C` is an antichain in `L`, the `C`-components of `x : L` are `{c ∈ C | c ≤ x}`. -/
theorem connComponents_of_isAntichain {L : Type*} [CompleteLattice L] {C : Set L}
    (hC : IsAntichain (· ≤ ·) C) (x : L) :
    connComponents C x = {c ∈ C | c ≤ x} := by
  ext c
  rw [mem_connComponents_iff]
  exact ⟨fun hc ↦ hc.prop, fun ⟨hcC, hcx⟩ ↦ ⟨⟨hcC, hcx⟩, fun d ⟨hdC, _⟩ hcd ↦
    (hC.eq hcC hdC hcd).ge⟩⟩

/-- An antichain `C` in a complete lattice `L` is a separated connectivity if and only if no element
`x ∈ C` lies below the supremum of a subset `X ⊆ C \ {x}`. -/
theorem isSeparatedConnectivity_iff_of_isAntichain {L : Type*} [CompleteLattice L] {C : Set L}
    (hC : IsAntichain (· ≤ ·) C) :
    IsSeparatedConnectivity C ↔ ¬ ∃ x ∈ C, ∃ X ⊆ C \ {x}, x ≤ sSup X := by
  rw [isSeparatedConnectivity_iff, and_iff_right (isConnectivity_of_isAntichain hC), isCl3_iff]
  refine ⟨fun h3 ⟨x, hxC, X, hX, hx_le⟩ ↦ ?_, fun hno D ↦ ?_⟩
  · have hdisc : IsTotallyMailDisconnectedIn C X := by
      refine isTotallyMailDisconnectedIn_iff.mpr ⟨hX.trans Set.sdiff_subset, ?_⟩
      intro u hu v hv ⟨q, hqC, hqu, hqv⟩
      exact (hC.eq hqC (hX hu).1 hqu).symm.trans (hC.eq hqC (hX hv).1 hqv)
    let D : Exterior ↥C := Exterior.ofTotallyMailDisconnectedIn hdisc
    have hcomp := h3 D
    rw [Exterior.toAmbientSet_ofTotallyMailDisconnectedIn, connAdjLeft_def,
      Exterior.toAmbientSet_ofTotallyMailDisconnectedIn, connComponents_of_isAntichain hC] at hcomp
    have hxX : x ∈ X := hcomp.symm ▸ ⟨hxC, hx_le⟩
    exact (hX hxX).2 rfl
  · rw [connAdjLeft_def, connComponents_of_isAntichain hC]
    refine Set.Subset.antisymm (fun c hc ↦ ⟨D.toAmbientSet_subset hc, le_sSup hc⟩) ?_
    rintro x ⟨hxC, hx_le⟩
    by_contra hxD
    exact hno ⟨x, hxC, D.toAmbientSet,
      fun y hy ↦ ⟨D.toAmbientSet_subset hy, fun hyx ↦ hxD (hyx ▸ hy)⟩, hx_le⟩

/-- Any family `C : Set (Set A)` in which every `S ∈ C` contains a private element belonging to no
other `T ∈ C` is a separated connectivity in `Set A`. -/
theorem isSeparatedConnectivity_of_unique_mem {A : Type*} {C : Set (Set A)}
    (h : ∀ S ∈ C, ∃ a ∈ S, ∀ T ∈ C, T ≠ S → a ∉ T) :
    IsSeparatedConnectivity C := by
  have hanti : IsAntichain (· ≤ ·) C := fun S hS T hT hne hST ↦ by
    obtain ⟨a, haS, ha_priv⟩ := h S hS
    exact ha_priv T hT hne.symm (hST haS)
  rw [isSeparatedConnectivity_iff_of_isAntichain hanti]
  rintro ⟨S, hSC, X, hX, hS_le⟩
  obtain ⟨a, haS, ha_priv⟩ := h S hSC
  rw [Set.sSup_eq_sUnion] at hS_le
  obtain ⟨T, hTX, haT⟩ := Set.mem_sUnion.mp (hS_le haS)
  exact ha_priv T (hX hTX).1 (hX hTX).2 haT

/-- Two-element family `{{0, 1}, {1, 2}}` in `Set (Fin 3)` witnessing a separated connectivity that
is not a typical connectivity. -/
def finThreePathPair : Set (Set (Fin 3)) := {{0, 1}, {1, 2}}
lemma finThreePathPair_def : finThreePathPair = ({{0, 1}, {1, 2}} : Set (Set (Fin 3))) := rfl
@[simp, grind =] lemma mem_finThreePathPair_iff {S : Set (Fin 3)} :
    S ∈ finThreePathPair ↔ S = {0, 1} ∨ S = {1, 2} := by simp [finThreePathPair_def]

/-- `finThreePathPair` is a separated connectivity in `Set (Fin 3)`. -/
theorem isSeparatedConnectivity_finThreePathPair :
    IsSeparatedConnectivity finThreePathPair := by
  refine isSeparatedConnectivity_of_unique_mem fun S hS ↦ ?_
  rcases mem_finThreePathPair_iff.mp hS with rfl | rfl
  · refine ⟨0, by simp, fun T hT hne h0T ↦ ?_⟩
    rcases mem_finThreePathPair_iff.mp hT with rfl | rfl
    · exact hne rfl
    · revert h0T; decide
  · refine ⟨2, by simp, fun T hT hne h2T ↦ ?_⟩
    rcases mem_finThreePathPair_iff.mp hT with rfl | rfl
    · revert h2T; decide
    · exact hne rfl

/-- `finThreePathPair` fails `(CL1)`, since `{0, 1}` and `{1, 2}` contain `{1} ≠ ∅` yet their union
`{0, 1, 2}` is not in `finThreePathPair`. -/
theorem not_isCl1_finThreePathPair : ¬ IsCl1 finThreePathPair := by
  intro hcl1
  have hcs1 := isCl1_set_iff.mp hcl1
  have hinter : (⋂₀ finThreePathPair).Nonempty := by
    refine ⟨1, Set.mem_sInter.mpr fun S hS ↦ ?_⟩
    rcases mem_finThreePathPair_iff.mp hS with rfl | rfl <;> simp
  have hunion := isCs1_iff.mp hcs1 Set.Subset.rfl ⟨{0, 1}, Or.inl rfl⟩ hinter
  have h0 : (0 : Fin 3) ∈ ⋃₀ finThreePathPair :=
    Set.mem_sUnion.mpr ⟨{0, 1}, Or.inl rfl, by simp⟩
  have h2 : (2 : Fin 3) ∈ ⋃₀ finThreePathPair :=
    Set.mem_sUnion.mpr ⟨{1, 2}, Or.inr (Set.mem_singleton _), by simp⟩
  rcases mem_finThreePathPair_iff.mp hunion with h_eq | h_eq
  · rw [h_eq] at h2; revert h2; decide
  · rw [h_eq] at h0; revert h0; decide

/-- `finThreePathPair` is not a typical connectivity in `Set (Fin 3)`. -/
theorem not_isTypicalConnectivity_finThreePathPair :
    ¬ IsTypicalConnectivity finThreePathPair :=
  fun h ↦ not_isCl1_finThreePathPair (isTypicalConnectivity_iff.mp h).1

end SeparatedAntichainConnectivities

/-! ### 5. Well-Founded Antichain Connectivities and Adjoined-Top `M₃` -/

section WellFoundedAntichainConnectivities

/-- An antichain `C` in a complete lattice `L` is a well-founded connectivity if and only if
`(CL1½)` holds (`∀ a ≠ ⊥, ∃ c ∈ C, c ≤ a`). -/
theorem isWellFoundedConnectivity_iff_isCl1Half_of_isAntichain {L : Type*} [CompleteLattice L]
    {C : Set L} (hC : IsAntichain (· ≤ ·) C) :
    IsWellFoundedConnectivity C ↔ IsCl1Half C := by
  rw [isWellFoundedConnectivity_iff, and_iff_right (isConnectivity_of_isAntichain hC)]

/-- Whenever an antichain `C ⊆ {x : L | x ≠ ⊥}` is a well-founded connectivity in `L`, `C` equals
the set `{a : L | IsAtom a}` of atoms of `L`. -/
theorem eq_setOf_isAtom_of_isAntichain_of_isWellFoundedConnectivity {L : Type*} [CompleteLattice L]
    {C : Set L} (hbot : C ⊆ {x : L | x ≠ ⊥}) (hC : IsAntichain (· ≤ ·) C)
    (hwf : IsWellFoundedConnectivity C) :
    C = {a : L | IsAtom a} := by
  have h15 : IsCl1Half C := (isWellFoundedConnectivity_iff_isCl1Half_of_isAntichain hC).mp hwf
  ext a
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun haC ↦ ⟨hbot haC, fun b hba ↦ ?_⟩, fun ha ↦ ?_⟩
  · by_contra hb_ne
    obtain ⟨d, hdC, hdb⟩ := isCl1Half_iff.mp h15 hb_ne
    have hda : d < a := lt_of_le_of_lt hdb hba
    exact hda.ne (hC.eq hdC haC hda.le)
  · obtain ⟨c, hcC, hca⟩ := isCl1Half_iff.mp h15 ha.1
    exact ((ha.le_iff.mp hca).resolve_left (hbot hcC)) ▸ hcC

/-- The three-atom subset `{↑atomA, ↑atomB, ↑atomC}` of the six-element lattice
`WithTop Lattice.DiamondM3`. -/
def diamondM3WithTopAtoms : Set (WithTop Lattice.DiamondM3) :=
  {((.atomA : Lattice.DiamondM3) : WithTop Lattice.DiamondM3),
   ((.atomB : Lattice.DiamondM3) : WithTop Lattice.DiamondM3),
   ((.atomC : Lattice.DiamondM3) : WithTop Lattice.DiamondM3)}
lemma diamondM3WithTopAtoms_def :
    diamondM3WithTopAtoms =
      ({((.atomA : Lattice.DiamondM3) : WithTop Lattice.DiamondM3),
        ((.atomB : Lattice.DiamondM3) : WithTop Lattice.DiamondM3),
        ((.atomC : Lattice.DiamondM3) : WithTop Lattice.DiamondM3)} :
          Set (WithTop Lattice.DiamondM3)) := rfl
@[simp, grind =] lemma mem_diamondM3WithTopAtoms_iff {x : WithTop Lattice.DiamondM3} :
    x ∈ diamondM3WithTopAtoms ↔
      x = ↑Lattice.DiamondM3.atomA ∨
        x = ↑Lattice.DiamondM3.atomB ∨
        x = ↑Lattice.DiamondM3.atomC := by
  simp [diamondM3WithTopAtoms_def]

/-- `diamondM3WithTopAtoms` is an antichain in `WithTop Lattice.DiamondM3`. -/
theorem isAntichain_diamondM3WithTopAtoms :
    IsAntichain (· ≤ ·) diamondM3WithTopAtoms := by
  intro x hx y hy hne hle
  rcases mem_diamondM3WithTopAtoms_iff.mp hx with rfl | rfl | rfl <;>
    rcases mem_diamondM3WithTopAtoms_iff.mp hy with rfl | rfl | rfl
  · exact hne rfl
  · exact absurd (WithTop.coe_le_coe.mp hle) (by decide)
  · exact absurd (WithTop.coe_le_coe.mp hle) (by decide)
  · exact absurd (WithTop.coe_le_coe.mp hle) (by decide)
  · exact hne rfl
  · exact absurd (WithTop.coe_le_coe.mp hle) (by decide)
  · exact absurd (WithTop.coe_le_coe.mp hle) (by decide)
  · exact absurd (WithTop.coe_le_coe.mp hle) (by decide)
  · exact hne rfl

/-- `diamondM3WithTopAtoms` is a well-founded connectivity in `WithTop Lattice.DiamondM3`. -/
theorem isWellFoundedConnectivity_diamondM3WithTopAtoms :
    IsWellFoundedConnectivity diamondM3WithTopAtoms := by
  rw [isWellFoundedConnectivity_iff_isCl1Half_of_isAntichain isAntichain_diamondM3WithTopAtoms,
    isCl1Half_iff]
  intro z hz
  cases z with
  | top => exact ⟨↑Lattice.DiamondM3.atomA, by simp, le_top⟩
  | coe x =>
    cases x with
    | bot => exact absurd rfl hz
    | atomA => exact ⟨↑Lattice.DiamondM3.atomA, by simp, le_rfl⟩
    | atomB => exact ⟨↑Lattice.DiamondM3.atomB, by simp, le_rfl⟩
    | atomC => exact ⟨↑Lattice.DiamondM3.atomC, by simp, le_rfl⟩
    | top => exact ⟨↑Lattice.DiamondM3.atomA, by simp, WithTop.coe_le_coe.mpr (by decide)⟩

/-- `diamondM3WithTopAtoms` coincides with the set of atoms of `WithTop Lattice.DiamondM3`. -/
theorem diamondM3WithTopAtoms_eq_setOf_isAtom :
    diamondM3WithTopAtoms = {x : WithTop Lattice.DiamondM3 | IsAtom x} := by
  refine eq_setOf_isAtom_of_isAntichain_of_isWellFoundedConnectivity ?_
    isAntichain_diamondM3WithTopAtoms isWellFoundedConnectivity_diamondM3WithTopAtoms
  intro z hz hbot
  have hval : z = ((.bot : Lattice.DiamondM3) : WithTop Lattice.DiamondM3) := hbot
  rcases mem_diamondM3WithTopAtoms_iff.mp hz with rfl | rfl | rfl
  · exact absurd (WithTop.coe_injective hval) (by decide)
  · exact absurd (WithTop.coe_injective hval) (by decide)
  · exact absurd (WithTop.coe_injective hval) (by decide)

/-- `diamondM3WithTopAtoms` is not a kernel connectivity in `WithTop Lattice.DiamondM3`. -/
theorem not_isKernelConnectivity_diamondM3WithTopAtoms :
    ¬ IsKernelConnectivity diamondM3WithTopAtoms := by
  rw [isKernelConnectivity_iff]
  rintro ⟨-, h0⟩
  have hmem : ((.bot : Lattice.DiamondM3) : WithTop Lattice.DiamondM3) ∈ diamondM3WithTopAtoms :=
    isCl0_iff.mp h0
  rcases mem_diamondM3WithTopAtoms_iff.mp hmem with h | h | h
  · exact absurd (WithTop.coe_injective h) (by decide)
  · exact absurd (WithTop.coe_injective h) (by decide)
  · exact absurd (WithTop.coe_injective h) (by decide)

/-- `diamondM3WithTopAtoms` is a typical connectivity in `WithTop Lattice.DiamondM3`. -/
theorem isTypicalConnectivity_diamondM3WithTopAtoms :
    IsTypicalConnectivity diamondM3WithTopAtoms := by
  have hwf := isWellFoundedConnectivity_diamondM3WithTopAtoms
  exact hwf.isTypicalConnectivity_iff_not_isKernelConnectivity.mpr
    not_isKernelConnectivity_diamondM3WithTopAtoms

/-- `diamondM3WithTopAtoms` is not a separated connectivity, since `↑atomC ≤ ↑atomA ⊔ ↑atomB`. -/
theorem not_isSeparatedConnectivity_diamondM3WithTopAtoms :
    ¬ IsSeparatedConnectivity diamondM3WithTopAtoms := by
  rw [isSeparatedConnectivity_iff_of_isAntichain isAntichain_diamondM3WithTopAtoms, not_not]
  let aA : WithTop Lattice.DiamondM3 := ↑Lattice.DiamondM3.atomA
  let aB : WithTop Lattice.DiamondM3 := ↑Lattice.DiamondM3.atomB
  let aC : WithTop Lattice.DiamondM3 := ↑Lattice.DiamondM3.atomC
  refine ⟨aC, by simp [aC], {aA, aB}, ?_, ?_⟩
  · rintro z (rfl | hz)
    · exact ⟨by simp [aA], fun h ↦ absurd (WithTop.coe_injective h) (by decide)⟩
    · cases Set.mem_singleton_iff.mp hz
      exact ⟨by simp [aB], fun h ↦ absurd (WithTop.coe_injective h) (by decide)⟩
  · rw [sSup_pair]
    have hsup : aA ⊔ aB = ((.top : Lattice.DiamondM3) : WithTop Lattice.DiamondM3) := by
      rw [← WithTop.coe_sup]; rfl
    rw [hsup]
    exact WithTop.coe_le_coe.mpr (by decide)

/-- `diamondM3WithTopAtoms` is not a saturated connectivity, since `⊤` is not a supremum of
atoms. -/
theorem not_isSaturatedConnectivity_diamondM3WithTopAtoms :
    ¬ IsSaturatedConnectivity diamondM3WithTopAtoms := by
  rw [isSaturatedConnectivity_iff]
  rintro ⟨-, h2⟩
  have heq : diamondM3WithTopAtoms =
      withTopLift ({.atomA, .atomB, .atomC} : Set Lattice.DiamondM3) := by
    ext z; simp [withTopLift_def]
  exact not_isCl2_withTopLift ({.atomA, .atomB, .atomC} : Set Lattice.DiamondM3) (heq ▸ h2)

end WellFoundedAntichainConnectivities

/-! ### 6. Separated Connectivities Under `WithTop` Extension -/

section SeparatedWithTopExtension

section GeneralWithTopSeparated
variable {L : Type*} [CompleteLattice L]

private def exteriorMapWithTopLift {C : Set L} (D : Exterior ↥C) :
    Exterior ↥(withTopLift C) where
  carrier := (withTopLiftOrderIso C).symm ⁻¹' (D : Set ↥C)
  isTotallyMailDisconnected' := fun _ hx _ hy ⟨q, hqx, hqy⟩ ↦
    (withTopLiftOrderIso C).symm.injective (D.isTotallyMailDisconnected hx hy
      ⟨(withTopLiftOrderIso C).symm q, (withTopLiftOrderIso C).symm.monotone hqx,
        (withTopLiftOrderIso C).symm.monotone hqy⟩)

private def exteriorUnmapWithTopLift {C : Set L} (E : Exterior ↥(withTopLift C)) :
    Exterior ↥C where
  carrier := withTopLiftOrderIso C ⁻¹' (E : Set ↥(withTopLift C))
  isTotallyMailDisconnected' := fun _ hx _ hy ⟨q, hqx, hqy⟩ ↦
    (withTopLiftOrderIso C).injective (E.isTotallyMailDisconnected hx hy
      ⟨withTopLiftOrderIso C q, (withTopLiftOrderIso C).monotone hqx,
        (withTopLiftOrderIso C).monotone hqy⟩)

private lemma toAmbientSet_exteriorMapWithTopLift {C : Set L} (D : Exterior ↥C) :
    (exteriorMapWithTopLift D).toAmbientSet = ((↑) : L → WithTop L) '' D.toAmbientSet := by
  ext z
  simp only [Exterior.mem_toAmbientSet_iff, Set.mem_image]
  refine ⟨fun ⟨hzC, hzD⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, hxC, rfl⟩ := hzC
    have hzC' : (x : WithTop L) ∈ withTopLift C := coe_mem_withTopLift_iff.mpr hxC
    refine ⟨x, ⟨hxC, ?_⟩, rfl⟩
    have h_arg : (⟨(x : WithTop L), hzC'⟩ : ↥(withTopLift C)) = withTopLiftOrderIso C ⟨x, hxC⟩ :=
      Subtype.ext rfl
    have h_eq : (withTopLiftOrderIso C).symm ⟨(x : WithTop L), hzC'⟩ = ⟨x, hxC⟩ := by
      rw [h_arg, (withTopLiftOrderIso C).symm_apply_apply]
    exact h_eq ▸ hzD
  · rintro ⟨x, ⟨hxC, hxD⟩, rfl⟩
    have hzC : (x : WithTop L) ∈ withTopLift C := coe_mem_withTopLift_iff.mpr hxC
    refine ⟨hzC, ?_⟩
    change (withTopLiftOrderIso C).symm ⟨(x : WithTop L), hzC⟩ ∈ D
    have h_arg : (⟨(x : WithTop L), hzC⟩ : ↥(withTopLift C)) = withTopLiftOrderIso C ⟨x, hxC⟩ :=
      Subtype.ext rfl
    rw [h_arg, (withTopLiftOrderIso C).symm_apply_apply]
    exact hxD

/-- Condition `(CL3)` holds for `C` in `L` if and only if `(CL3)` holds for `withTopLift C` in
`WithTop L`. -/
theorem isCl3_iff_withTopLift {C : Set L} : IsCl3 C ↔ IsCl3 (withTopLift C) := by
  rw [isCl3_iff, isCl3_iff]
  refine ⟨fun h3 E ↦ ?_, fun h3 D ↦ ?_⟩
  · let D := exteriorUnmapWithTopLift E
    have hED : exteriorMapWithTopLift D = E := SetLike.ext fun z ↦ by
      change (withTopLiftOrderIso C).symm z ∈ withTopLiftOrderIso C ⁻¹' (E : Set _) ↔ z ∈ E
      simp
    rw [← hED, connAdjLeft_def, toAmbientSet_exteriorMapWithTopLift, sSup_coe_image_withTop,
      connComponents_withTopLift_coe, ← connAdjLeft_def, ← h3 D]
  · have hE := h3 (exteriorMapWithTopLift D)
    rw [connAdjLeft_def, toAmbientSet_exteriorMapWithTopLift, sSup_coe_image_withTop,
      connComponents_withTopLift_coe, ← connAdjLeft_def] at hE
    exact Set.image_injective.mpr WithTop.coe_injective hE

/-- `C` is a separated connectivity in `L` if and only if `withTopLift C` is a separated
connectivity in `WithTop L`. -/
theorem isSeparatedConnectivity_iff_withTopLift {C : Set L} :
    IsSeparatedConnectivity C ↔ IsSeparatedConnectivity (withTopLift C) := by
  rw [isSeparatedConnectivity_iff, isSeparatedConnectivity_iff, isConnectivity_iff_withTopLift,
    isCl3_iff_withTopLift]

/-- In a nontrivial complete lattice `L`, any separated Serra connectivity `C` lifts to a
well-founded separated connectivity `withTopLift C` in `WithTop L` that is not saturated. -/
theorem withTopLift_wellFounded_separated_not_saturated [Nontrivial L] {C : Set L}
    (hsep : IsSeparatedConnectivity C) (hS : IsSerraConnectivity C) :
    IsWellFoundedConnectivity (withTopLift C) ∧
      IsSeparatedConnectivity (withTopLift C) ∧
      ¬ IsSaturatedConnectivity (withTopLift C) :=
  ⟨(isWellFoundedConnectivity_and_isTypicalConnectivity_withTopLift hS).1,
   isSeparatedConnectivity_iff_withTopLift.mp hsep,
   fun hsat ↦ not_isCl2_withTopLift C (isSaturatedConnectivity_iff.mp hsat).2⟩

end GeneralWithTopSeparated

/-- Singleton subsets `{{false}, {true}}` of `Bool`. -/
def boolSingletons : Set (Set Bool) := {{false}, {true}}
lemma boolSingletons_def : boolSingletons = ({{false}, {true}} : Set (Set Bool)) := rfl
@[simp, grind =] lemma mem_boolSingletons_iff {S : Set Bool} :
    S ∈ boolSingletons ↔ S = {false} ∨ S = {true} := by simp [boolSingletons_def]

/-- `boolSingletons` is a separated connectivity in `Set Bool`. -/
theorem isSeparatedConnectivity_boolSingletons : IsSeparatedConnectivity boolSingletons := by
  refine isSeparatedConnectivity_of_unique_mem fun S hS ↦ ?_
  rcases mem_boolSingletons_iff.mp hS with rfl | rfl
  · refine ⟨false, by simp, fun T hT hne hfT ↦ ?_⟩
    rcases mem_boolSingletons_iff.mp hT with rfl | rfl
    · exact hne rfl
    · exact Bool.false_ne_true (Set.mem_singleton_iff.mp hfT)
  · refine ⟨true, by simp, fun T hT hne htT ↦ ?_⟩
    rcases mem_boolSingletons_iff.mp hT with rfl | rfl
    · exact Bool.false_ne_true (Set.mem_singleton_iff.mp htT).symm
    · exact hne rfl

/-- `boolSingletons` is a Serra connectivity in `Set Bool`. -/
theorem isSerraConnectivity_boolSingletons : IsSerraConnectivity boolSingletons := by
  have hC := (isSeparatedConnectivity_iff.mp isSeparatedConnectivity_boolSingletons).1
  have hnotK := isSeparatedConnectivity_boolSingletons.not_isKernelConnectivity
  have h2 : IsCl2 boolSingletons := isCl2_set_iff_isCs2.mpr (isCs2_iff.mpr fun b ↦ by
    cases b <;> simp)
  exact hC.isSerraConnectivity_iff.mpr ⟨hnotK, isSaturatedConnectivity_iff.mpr ⟨hC, h2⟩⟩

/-- Concrete witness `withTopLift boolSingletons` in `WithTop (Set Bool)` of a well-founded
separated connectivity that is not saturated. -/
theorem withTopLift_boolSingletons_wellFounded_separated_not_saturated :
    IsWellFoundedConnectivity (withTopLift boolSingletons) ∧
      IsSeparatedConnectivity (withTopLift boolSingletons) ∧
      ¬ IsSaturatedConnectivity (withTopLift boolSingletons) :=
  withTopLift_wellFounded_separated_not_saturated
    isSeparatedConnectivity_boolSingletons isSerraConnectivity_boolSingletons

end SeparatedWithTopExtension

end Papers.arxiv_2501_19226
