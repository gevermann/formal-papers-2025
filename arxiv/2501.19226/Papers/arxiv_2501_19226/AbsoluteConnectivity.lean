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

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2501_19226.ElementConditions
public import Papers.arxiv_2501_19226.GeneralConnectivity
public import Papers.arxiv_2501_19226.TypicalConnectivity

import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order

/-!
# Absolute Connectivity Lattices, Locally Connected Frames, and Chainmail Duality

Theory of absolutely connected elements as a typical connectivity, characterization of absolute
connectivity lattices, locally connected frames and topological spaces, collapse of conditions
`(E1)`–`(E4)` in absolute connectivity lattices, exteriors of chainmails as absolute connectivity
lattices, the isomorphism-class correspondence between absolute connectivity lattices and
chainmails, and the universal Galois characterization of general connectivities, formalizing
Section 4 (lines 841–904) of *What is connectivity?* by Jean F. Du Plessis, Zurab Janelidze, and
Bernardus A. Wessels (`arXiv:2501.19226`) inside `namespace Papers.arxiv_2501_19226` under
standard Lean axioms.

## Main declarations

- **Typical connectivity of absolutely connected elements:**
  `IsTotallyMailDisconnectedIn.mono_right`, `absolutelyConnectedSet_not_isCl0`,
  `absolutelyConnectedSet_isCl1`, `absolutelyConnectedSet_isTypicalConnectivity`,
  `absolutelyConnectedSet_isConnectivity`, `connAdjRight_connAdjLeft_eq_iff`,
  `absolutelyConnectedSet_galoisClosed_iff`,
  `absolutelyConnectedSet_toAmbientSet_eq_connComponents_iff`,
  `IsCl1Half.isTotallyMailDisconnectedIn_ne_bot_toAmbientSet`,
  `absolutelyConnectedSet_isSeparatedConnectivity_of_isWellFoundedConnectivity`.
- **Serra containment and characterization of absolute connectivity:**
  `IsCl2.mem_of_isCompleteSupPrime`, `IsCl2.mem_of_isAtom`,
  `IsSerraConnectivity.absolutelyConnectedSet_subset`,
  `IsSaturatedConnectivity.absolutelyConnectedSet_subset`,
  `IsAbsoluteConnectivity.eq_absolutelyConnectedSet`,
  `IsAbsoluteConnectivity.isCl2_absolutelyConnectedSet`,
  `isAbsoluteConnectivity_absolutelyConnectedSet_iff_isCl2`,
  `isAbsoluteConnectivity_iff_eq_absolutelyConnectedSet_and_isCl2`,
  `isAbsoluteConnectivity_iff_eq_absolutelyConnectedSet_and_forall_sSup`,
  `exists_isAbsoluteConnectivity_iff_isAbsoluteConnectivity_absolutelyConnectedSet`.
- **Locally connected frames and open-set frames:** `IsLocallyConnectedFrame`,
  `frame_setOf_isCondE2_eq_absolutelyConnectedSet`,
  `isLocallyConnectedFrame_iff_isAbsoluteConnectivity`, `opens_isCondE2_iff_isConnected`,
  `opens_setOf_isCondE2_eq_setOf_isConnected`, `opens_isAbsolutelyConnected_iff_isConnected`,
  `isLocallyConnectedFrame_opens_iff_locallyConnectedSpace`,
  `opens_isAbsoluteConnectivity_absolutelyConnectedSet_iff_locallyConnectedSpace`.
- **Collapse of `(E1)`–`(E4)` in absolute connectivity lattices and closed-set lattices:**
  `IsAbsoluteConnectivity.isAbsolutelyConnected_of_isCondE2`, `IsAbsoluteConnectivity.condE_tfae`,
  `IsAbsoluteConnectivity.isAbsolutelyConnected_iff_isCondE1`,
  `IsAbsoluteConnectivity.isAbsolutelyConnected_iff_isCondE2`,
  `IsAbsoluteConnectivity.isAbsolutelyConnected_iff_isCondE3`,
  `closeds_exists_sSup_isCondE3`, `closeds_isCl2_setOf_isCondE3`,
  `closeds_isAbsoluteConnectivity_absolutelyConnectedSet_iff_discreteTopology`,
  `closeds_exists_isAbsoluteConnectivity_iff_discreteTopology`, `closedsOrderIsoSetOfDiscrete`.
- **Exteriors of chainmails, isomorphism-class correspondence, and universal connectivity:**
  `Exterior.isTotallyMailDisconnectedIn_ne_bot_iff`,
  `Exterior.coe_sSup_of_isTotallyMailDisconnectedIn_ne_bot`,
  `Exterior.downSet_sSup_of_isTotallyMailDisconnectedIn_ne_bot`,
  `absolutelyConnectedSet_exterior_eq_range_singleton`, `exterior_isAbsoluteConnectivity`,
  `exterior_isAbsoluteConnectivity_range_singleton`, `exteriorRangeSingletonOrderIso`,
  `exteriorAbsolutelyConnectedOrderIso`, `Exterior.orderIsoOfOrderIso`, `AbsConLat`,
  `AbsConLat.toChm`, `Chm.toAbsConLat`, `AbsConLat.exteriorToChmOrderIso`,
  `Chm.toAbsConLatToChmOrderIso`, `AbsConLat.isoSetoid`, `Chm.isoSetoid`,
  `absConLatIsoEquivChmIso`, `orderIsoOfGaloisClosedImage`,
  `isConnectivity_iff_exists_isAbsoluteConnectivity_galoisConnection`.

## Source correspondence

From `main.tex` (`arXiv:2501.19226`, Section 4, lines 841–904):
- Theorem `\label{thmO}` (lines 841–847): `absolutelyConnectedSet_isTypicalConnectivity`,
  `absolutelyConnectedSet_galoisClosed_iff`,
  `absolutelyConnectedSet_toAmbientSet_eq_connComponents_iff`,
  `absolutelyConnectedSet_isSeparatedConnectivity_of_isWellFoundedConnectivity`.
- Remark on line 851 and Theorem `\label{thmP}` (lines 851–859):
  `IsCl2.mem_of_isCompleteSupPrime`, `IsCl2.mem_of_isAtom`,
  `IsSerraConnectivity.absolutelyConnectedSet_subset`,
  `IsSaturatedConnectivity.absolutelyConnectedSet_subset`,
  `isAbsoluteConnectivity_iff_eq_absolutelyConnectedSet_and_isCl2`,
  `isAbsoluteConnectivity_iff_eq_absolutelyConnectedSet_and_forall_sSup`.
- Example `\label{exaP}` (lines 861–863): `IsLocallyConnectedFrame`,
  `isLocallyConnectedFrame_iff_isAbsoluteConnectivity`,
  `opens_setOf_isCondE2_eq_setOf_isConnected`,
  `isLocallyConnectedFrame_opens_iff_locallyConnectedSpace`.
- Unlabeled `(E1)`–`(E4)` equivalence theorem (lines 865–871):
  `IsAbsoluteConnectivity.isAbsolutelyConnected_of_isCondE2`, `IsAbsoluteConnectivity.condE_tfae`.
- Example `\label{exaR}` (lines 873–875): `closeds_exists_sSup_isCondE3`,
  `closeds_isCl2_setOf_isCondE3`,
  `closeds_exists_isAbsoluteConnectivity_iff_discreteTopology`, `closedsOrderIsoSetOfDiscrete`.
- Theorem `\label{thmZ}` (lines 877–888): `Exterior.isTotallyMailDisconnectedIn_ne_bot_iff`,
  `Exterior.coe_sSup_of_isTotallyMailDisconnectedIn_ne_bot`,
  `absolutelyConnectedSet_exterior_eq_range_singleton`, `exterior_isAbsoluteConnectivity`,
  `exteriorAbsolutelyConnectedOrderIso`.
- Corollary `\label{corA}` (lines 892–893): `AbsConLat`, `AbsConLat.toChm`, `Chm.toAbsConLat`,
  `AbsConLat.exteriorToChmOrderIso`, `Chm.toAbsConLatToChmOrderIso`, `absConLatIsoEquivChmIso`.
- Unlabeled universal-connectivity corollary (lines 897–899):
  `orderIsoOfGaloisClosedImage`,
  `isConnectivity_iff_exists_isAbsoluteConnectivity_galoisConnection`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

open scoped Papers.arxiv_2501_19226

/-! ### 1. Typical Connectivity of Absolutely Connected Elements -/

section AbsolutelyConnectedTypical

/-- Downward subset monotonicity in the second argument of `IsTotallyMailDisconnectedIn`. -/
lemma IsTotallyMailDisconnectedIn.mono_right {P : Type*} [PartialOrder P] {A S T : Set P}
    (hT : IsTotallyMailDisconnectedIn A T) (hST : S ⊆ T) : IsTotallyMailDisconnectedIn A S :=
  let ⟨hTA, hdis⟩ := isTotallyMailDisconnectedIn_iff.mp hT
  isTotallyMailDisconnectedIn_iff.mpr
    ⟨hST.trans hTA, fun _ hx _ hy hq ↦ hdis (hST hx) (hST hy) hq⟩

/-- The set `absolutelyConnectedSet L` never satisfies `(CL0)`. -/
theorem absolutelyConnectedSet_not_isCl0 (L : Type*) [CompleteLattice L] :
    ¬ IsCl0 (absolutelyConnectedSet L) := by
  rw [isCl0_iff]
  exact bot_notMem_absolutelyConnectedSet

/-- The set `absolutelyConnectedSet L` satisfies `(CL1)` in any complete lattice `L`. -/
theorem absolutelyConnectedSet_isCl1 (L : Type*) [CompleteLattice L] :
    IsCl1 (absolutelyConnectedSet L) := by
  rw [isCl1_iff]
  intro X hXC ⟨x₀, hx₀⟩ ⟨b, hb_ne, hbX⟩
  rw [mem_absolutelyConnectedSet_iff, isAbsolutelyConnected_iff]
  intro S hS haS
  have hx₀_abs : IsAbsolutelyConnected x₀ := mem_absolutelyConnectedSet_iff.mp (hXC hx₀)
  obtain ⟨s₀, hs₀S, hx₀s₀⟩ :=
    isAbsolutelyConnected_iff.mp hx₀_abs hS ((le_sSup hx₀).trans haS)
  refine ⟨s₀, hs₀S, sSup_le fun x hx ↦ ?_⟩
  have hx_abs : IsAbsolutelyConnected x := mem_absolutelyConnectedSet_iff.mp (hXC hx)
  obtain ⟨sx, hsxS, hxsx⟩ := isAbsolutelyConnected_iff.mp hx_abs hS ((le_sSup hx).trans haS)
  have hs_eq : sx = s₀ := (isTotallyMailDisconnectedIn_iff.mp hS).2 hsxS hs₀S
    ⟨b, hb_ne, (hbX x hx).trans hxsx, (hbX x₀ hx₀).trans hx₀s₀⟩
  exact hs_eq ▸ hxsx

/-- For every complete lattice `L`, `(L, absolutelyConnectedSet L)` is a typical connectivity
lattice. -/
theorem absolutelyConnectedSet_isTypicalConnectivity (L : Type*) [CompleteLattice L] :
    IsTypicalConnectivity (absolutelyConnectedSet L) :=
  isTypicalConnectivity_iff.mpr
    ⟨absolutelyConnectedSet_isCl1 L, absolutelyConnectedSet_not_isCl0 L⟩

/-- For every complete lattice `L`, `absolutelyConnectedSet L` is a connectivity in `L`. -/
theorem absolutelyConnectedSet_isConnectivity (L : Type*) [CompleteLattice L] :
    IsConnectivity (absolutelyConnectedSet L) :=
  (absolutelyConnectedSet_isTypicalConnectivity L).isConnectivity

variable {L : Type*} [CompleteLattice L]

/-- In any connectivity lattice `(L, C)`, an exterior element `D : Exterior ↥C` is fixed by the
closure operator `connAdjRight hC ∘ connAdjLeft C` if and only if its ambient set coincides with
the `C`-components of `connAdjLeft C D`. -/
theorem connAdjRight_connAdjLeft_eq_iff {C : Set L} (hC : IsConnectivity C) (D : Exterior ↥C) :
    connAdjRight hC (connAdjLeft C D) = D ↔
      D.toAmbientSet = connComponents C (connAdjLeft C D) := by
  rw [← Exterior.toAmbientSet_inj, toAmbientSet_connAdjRight, eq_comm]

/-- In any connectivity lattice `(L, C)`, `D : Exterior ↥C` lies in `Set.range (connAdjRight hC)`
if and only if `connAdjRight hC (connAdjLeft C D) = D`. -/
theorem mem_range_connAdjRight_iff {C : Set L} (hC : IsConnectivity C) (D : Exterior ↥C) :
    D ∈ Set.range (connAdjRight hC) ↔ connAdjRight hC (connAdjLeft C D) = D :=
  ⟨fun ⟨x, hx⟩ ↦ hx ▸ hC.galoisConnection.u_l_u_eq_u x, fun h ↦ ⟨connAdjLeft C D, h⟩⟩

/-- In `(L, absolutelyConnectedSet L)`, an element `D : Exterior ↥(absolutelyConnectedSet L)` is
Galois closed (`connAdjRight _ (connAdjLeft _ D) = D`) if and only if `D.toAmbientSet` is totally
mail-disconnected in `{x : L | x ≠ ⊥}`. -/
theorem absolutelyConnectedSet_galoisClosed_iff (D : Exterior ↥(absolutelyConnectedSet L)) :
    connAdjRight (absolutelyConnectedSet_isConnectivity L)
        (connAdjLeft (absolutelyConnectedSet L) D) = D ↔
      IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} D.toAmbientSet := by
  let htyp := absolutelyConnectedSet_isTypicalConnectivity L
  let hC := absolutelyConnectedSet_isConnectivity L
  refine ⟨fun hD ↦ ?_, fun hdis ↦ ?_⟩
  · rw [connAdjRight_connAdjLeft_eq_iff] at hD
    exact hD ▸ htyp.isTotallyMailDisconnectedIn_ne_bot_connComponents
      (connAdjLeft (absolutelyConnectedSet L) D)
  · refine le_antisymm ?_ (hC.galoisConnection.le_u_l D)
    rw [Exterior.le_iff_toAmbientSet, toAmbientSet_connAdjRight]
    intro x hx
    have hx_abs : IsAbsolutelyConnected x :=
      mem_absolutelyConnectedSet_iff.mp (connComponents_subset _ _ hx)
    have hx_le : x ≤ sSup D.toAmbientSet :=
      (connComponents_le hx).trans_eq (connAdjLeft_def _ D)
    exact isAbsolutelyConnected_iff.mp hx_abs hdis hx_le

/-- Equivalent ambient-set form of Galois closedness in `Exterior ↥(absolutelyConnectedSet L)`:
`D.toAmbientSet = connComponents (absolutelyConnectedSet L) (connAdjLeft _ D)` holds iff
`D.toAmbientSet` is totally mail-disconnected in `{x : L | x ≠ ⊥}`. -/
theorem absolutelyConnectedSet_toAmbientSet_eq_connComponents_iff
    (D : Exterior ↥(absolutelyConnectedSet L)) :
    D.toAmbientSet =
        connComponents (absolutelyConnectedSet L) (connAdjLeft (absolutelyConnectedSet L) D) ↔
      IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} D.toAmbientSet :=
  (connAdjRight_connAdjLeft_eq_iff (absolutelyConnectedSet_isConnectivity L) D).symm.trans
    (absolutelyConnectedSet_galoisClosed_iff D)

/-- Whenever `C` satisfies `(CL1½)` (`IsCl1Half C`) and `(⊥ : L) ∉ C`, every `D : Exterior ↥C` has
ambient set `D.toAmbientSet` totally mail-disconnected in `{x : L | x ≠ ⊥}`. -/
theorem IsCl1Half.isTotallyMailDisconnectedIn_ne_bot_toAmbientSet {C : Set L} (h15 : IsCl1Half C)
    (h0 : (⊥ : L) ∉ C) (D : Exterior ↥C) :
    IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} D.toAmbientSet := by
  refine isTotallyMailDisconnectedIn_iff.mpr
    ⟨fun x hx hbot ↦ h0 (hbot ▸ D.toAmbientSet_subset hx), ?_⟩
  intro x hx y hy ⟨q, hq_ne, hqx, hqy⟩
  obtain ⟨c, hcC, hcq⟩ := isCl1Half_iff.mp h15 hq_ne
  exact (isTotallyMailDisconnectedIn_iff.mp D.isTotallyMailDisconnectedIn_toAmbientSet).2 hx hy
    ⟨c, hcC, hcq.trans hqx, hcq.trans hqy⟩

/-- Whenever `(L, absolutelyConnectedSet L)` is a well-founded connectivity lattice, it is a
separated connectivity lattice. -/
theorem absolutelyConnectedSet_isSeparatedConnectivity_of_isWellFoundedConnectivity
    (hwf : IsWellFoundedConnectivity (absolutelyConnectedSet L)) :
    IsSeparatedConnectivity (absolutelyConnectedSet L) := by
  obtain ⟨hC, h15⟩ := isWellFoundedConnectivity_iff.mp hwf
  refine isSeparatedConnectivity_iff.mpr ⟨hC, isCl3_iff.mpr fun D ↦ ?_⟩
  exact (absolutelyConnectedSet_toAmbientSet_eq_connComponents_iff D).mpr
    (h15.isTotallyMailDisconnectedIn_ne_bot_toAmbientSet bot_notMem_absolutelyConnectedSet D)

end AbsolutelyConnectedTypical

/-! ### 2. Serra Containment and Characterization of Absolute Connectivity -/

section SerraAndAbsoluteCharacterization
variable {L : Type*} [CompleteLattice L]

/-- Once a subset `C : Set L` satisfies `(CL2)` (`IsCl2 C`), every completely join-prime element
of `L` belongs to `C`. -/
theorem IsCl2.mem_of_isCompleteSupPrime {C : Set L} (h2 : IsCl2 C) {a : L}
    (ha : IsCompleteSupPrime a) : a ∈ C := by
  obtain ⟨X, hXC, haX⟩ := isCl2_iff.mp h2 a
  obtain ⟨s, hsX, has⟩ := isCompleteSupPrime_iff.mp ha haX.le
  have hsa : s ≤ a := haX ▸ le_sSup hsX
  exact (le_antisymm has hsa) ▸ hXC hsX

/-- Once a subset `C : Set L` satisfies `(CL2)` (`IsCl2 C`), every atom of `L` belongs to `C`. -/
theorem IsCl2.mem_of_isAtom {C : Set L} (h2 : IsCl2 C) {a : L} (ha : IsAtom a) : a ∈ C := by
  obtain ⟨X, hXC, haX⟩ := isCl2_iff.mp h2 a
  have hex : ∃ s ∈ X, s ≠ ⊥ := by
    by_contra! hall
    exact ha.1 (haX.trans (sSup_eq_bot.mpr hall))
  obtain ⟨s, hsX, hs_ne⟩ := hex
  have hsa : s ≤ a := haX ▸ le_sSup hsX
  rcases ha.le_iff.mp hsa with rfl | rfl
  · exact absurd rfl hs_ne
  · exact hXC hsX

/-- In any Serra connectivity lattice `(L, C)`, `C` contains all absolutely connected elements of
`L`. -/
theorem IsSerraConnectivity.absolutelyConnectedSet_subset {C : Set L}
    (hC : IsSerraConnectivity C) : absolutelyConnectedSet L ⊆ C := by
  obtain ⟨htyp, _⟩ := isSerraConnectivity_iff.mp hC
  have hkern := (isSerraConnectivity_iff_isTypicalConnectivity_and_forall_eq_connKernel.mp hC).2
  intro a ha
  have ha_abs : IsAbsolutelyConnected a := mem_absolutelyConnectedSet_iff.mp ha
  have ha_mem : a ∈ connComponents C a := isCondE3_iff.mp ha_abs.isCondE3
    (htyp.isTotallyMailDisconnectedIn_ne_bot_connComponents a)
    ((hkern a).trans (connKernel_def C a))
  exact connComponents_subset C a ha_mem

/-- In any saturated connectivity lattice `(L, C)`, `C` contains all absolutely connected elements
of `L`. -/
theorem IsSaturatedConnectivity.absolutelyConnectedSet_subset {C : Set L}
    (hC : IsSaturatedConnectivity C) : absolutelyConnectedSet L ⊆ C := by
  classical
  by_cases h0 : IsCl0 C
  · obtain ⟨hconn, h2⟩ := isSaturatedConnectivity_iff.mp hC
    have huniv : C = Set.univ :=
      eq_univ_iff_isConnectivity_and_isCl0_and_isCl2.mpr ⟨hconn, h0, h2⟩
    rw [huniv]
    exact Set.subset_univ _
  · have hnotK : ¬ IsKernelConnectivity C := fun hK ↦ h0 (isKernelConnectivity_iff.mp hK).2
    have hserra : IsSerraConnectivity C :=
      isSerraConnectivity_iff_not_isKernelConnectivity_and_isSaturatedConnectivity.mpr ⟨hnotK, hC⟩
    exact hserra.absolutelyConnectedSet_subset

/-- In an absolute connectivity lattice `(L, C)`, `C` is precisely the set of all absolutely
connected elements of `L`. -/
theorem IsAbsoluteConnectivity.eq_absolutelyConnectedSet {C : Set L}
    (habs : IsAbsoluteConnectivity C) : C = absolutelyConnectedSet L := by
  obtain ⟨hsep, hserra⟩ :=
    isSeparatedConnectivity_and_isSerraConnectivity_iff_isAbsoluteConnectivity.mpr habs
  obtain ⟨hC, h3⟩ := isSeparatedConnectivity_iff.mp hsep
  obtain ⟨htyp, h2⟩ := isSerraConnectivity_iff.mp hserra
  refine Set.Subset.antisymm (fun a haC ↦ mem_absolutelyConnectedSet_iff.mpr ?_)
    hserra.absolutelyConnectedSet_subset
  refine isAbsolutelyConnected_iff.mpr fun S hS hle ↦ ?_
  let T : Set L := ⋃ s ∈ S, connComponents C s
  have hT_dis : IsTotallyMailDisconnectedIn C T := by
    refine isTotallyMailDisconnectedIn_iff.mpr ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨s, _, hts⟩ := Set.mem_iUnion₂.mp ht
      exact connComponents_subset C s hts
    · intro t₁ ht₁ t₂ ht₂ ⟨q, hqC, hqt₁, hqt₂⟩
      obtain ⟨s₁, hs₁S, ht₁s₁⟩ := Set.mem_iUnion₂.mp ht₁
      obtain ⟨s₂, hs₂S, ht₂s₂⟩ := Set.mem_iUnion₂.mp ht₂
      have hq_ne : q ≠ ⊥ := fun hqbot ↦
        (isTypicalConnectivity_iff.mp htyp).2 (isCl0_iff.mpr (hqbot ▸ hqC))
      have hs_eq : s₁ = s₂ := (isTotallyMailDisconnectedIn_iff.mp hS).2 hs₁S hs₂S
        ⟨q, hq_ne, hqt₁.trans (connComponents_le ht₁s₁), hqt₂.trans (connComponents_le ht₂s₂)⟩
      subst hs_eq
      exact (isTotallyMailDisconnectedIn_iff.mp
        (hC.isTotallyMailDisconnectedIn_connComponents s₁)).2 ht₁s₁ ht₂s₂ ⟨q, hqC, hqt₁, hqt₂⟩
  let D : Exterior ↥C := Exterior.ofTotallyMailDisconnectedIn hT_dis
  have hsSup_eq : sSup S = connAdjLeft C D := by
    rw [connAdjLeft_def, Exterior.toAmbientSet_ofTotallyMailDisconnectedIn]
    refine le_antisymm (sSup_le fun s hsS ↦ ?_) (sSup_le fun t ht ↦ ?_)
    · have hs_kern : s = sSup (connComponents C s) :=
        (hC.isCl2_iff_forall_connKernel_eq.mp h2 s).symm.trans (connKernel_def C s)
      rw [hs_kern]
      exact sSup_le fun t hts ↦ le_sSup (Set.mem_iUnion₂.mpr ⟨s, hsS, hts⟩)
    · obtain ⟨s, hsS, hts⟩ := Set.mem_iUnion₂.mp ht
      exact (connComponents_le hts).trans (le_sSup hsS)
  have hT_comp : T = connComponents C (connAdjLeft C D) := by
    have hcl3 := isCl3_iff.mp h3 D
    rwa [Exterior.toAmbientSet_ofTotallyMailDisconnectedIn] at hcl3
  obtain ⟨t, ⟨ht_comp, hat⟩, -⟩ :=
    hC.existsUnique_connComponents haC (hle.trans_eq hsSup_eq)
  obtain ⟨s, hsS, hts⟩ := Set.mem_iUnion₂.mp (hT_comp.symm ▸ ht_comp)
  exact ⟨s, hsS, hat.trans (connComponents_le hts)⟩

/-- In an absolute connectivity lattice `(L, C)`, every element of `L` is a supremum of absolutely
connected elements (`IsCl2 (absolutelyConnectedSet L)`). -/
theorem IsAbsoluteConnectivity.isCl2_absolutelyConnectedSet {C : Set L}
    (habs : IsAbsoluteConnectivity C) : IsCl2 (absolutelyConnectedSet L) := by
  have hserra : IsSerraConnectivity C :=
    (isSeparatedConnectivity_and_isSerraConnectivity_iff_isAbsoluteConnectivity.mpr habs).2
  exact habs.eq_absolutelyConnectedSet ▸ (isSerraConnectivity_iff.mp hserra).2

/-- If every element of `L` is a supremum of absolutely connected elements, then
`absolutelyConnectedSet L` is an absolute connectivity in `L`. -/
theorem isAbsoluteConnectivity_absolutelyConnectedSet_of_isCl2
    (h2 : IsCl2 (absolutelyConnectedSet L)) :
    IsAbsoluteConnectivity (absolutelyConnectedSet L) := by
  have htyp := absolutelyConnectedSet_isTypicalConnectivity L
  have hserra : IsSerraConnectivity (absolutelyConnectedSet L) :=
    isSerraConnectivity_iff.mpr ⟨htyp, h2⟩
  have hwf : IsWellFoundedConnectivity (absolutelyConnectedSet L) :=
    isWellFoundedConnectivity_iff.mpr ⟨htyp.isConnectivity, h2.isCl1Half⟩
  have hsep := absolutelyConnectedSet_isSeparatedConnectivity_of_isWellFoundedConnectivity hwf
  exact
    isSeparatedConnectivity_and_isSerraConnectivity_iff_isAbsoluteConnectivity.mp ⟨hsep, hserra⟩

/-- `absolutelyConnectedSet L` is an absolute connectivity in `L` if and only if every element of
`L` is a supremum of absolutely connected elements (`IsCl2 (absolutelyConnectedSet L)`). -/
theorem isAbsoluteConnectivity_absolutelyConnectedSet_iff_isCl2 :
    IsAbsoluteConnectivity (absolutelyConnectedSet L) ↔ IsCl2 (absolutelyConnectedSet L) :=
  ⟨IsAbsoluteConnectivity.isCl2_absolutelyConnectedSet,
    isAbsoluteConnectivity_absolutelyConnectedSet_of_isCl2⟩

/-- Characterization of absolute connectivity: a subset `C : Set L` is an absolute connectivity in
`L` if and only if `C = absolutelyConnectedSet L` and `IsCl2 (absolutelyConnectedSet L)` holds. -/
theorem isAbsoluteConnectivity_iff_eq_absolutelyConnectedSet_and_isCl2 {C : Set L} :
    IsAbsoluteConnectivity C ↔
      C = absolutelyConnectedSet L ∧ IsCl2 (absolutelyConnectedSet L) :=
  ⟨fun habs ↦ ⟨habs.eq_absolutelyConnectedSet, habs.isCl2_absolutelyConnectedSet⟩,
    fun ⟨hC, h2⟩ ↦ hC ▸ isAbsoluteConnectivity_absolutelyConnectedSet_of_isCl2 h2⟩

/-- Explicit supremum-form characterization of absolute connectivity: `C` is an absolute
connectivity in `L` if and only if `C = absolutelyConnectedSet L` and every element of `L` is a
supremum of absolutely connected elements. -/
theorem isAbsoluteConnectivity_iff_eq_absolutelyConnectedSet_and_forall_sSup {C : Set L} :
    IsAbsoluteConnectivity C ↔
      C = absolutelyConnectedSet L ∧ ∀ x : L, ∃ S ⊆ absolutelyConnectedSet L, x = sSup S := by
  rw [isAbsoluteConnectivity_iff_eq_absolutelyConnectedSet_and_isCl2, isCl2_iff]

/-- A complete lattice `L` admits an absolute connectivity if and only if
`absolutelyConnectedSet L` is an absolute connectivity in `L`. -/
theorem exists_isAbsoluteConnectivity_iff_isAbsoluteConnectivity_absolutelyConnectedSet :
    (∃ C : Set L, IsAbsoluteConnectivity C) ↔
      IsAbsoluteConnectivity (absolutelyConnectedSet L) :=
  ⟨fun ⟨_, hC⟩ ↦ hC.eq_absolutelyConnectedSet ▸ hC,
    fun h ↦ ⟨absolutelyConnectedSet L, h⟩⟩

end SerraAndAbsoluteCharacterization

/-! ### 3. Locally Connected Frames and Open-Set Frames -/

section LocallyConnectedFrames

/-- A frame `L` is a *locally connected frame* when every element of `L` is a supremum of elements
satisfying `(E2)` (`IsCondE2`). -/
def IsLocallyConnectedFrame (L : Type*) [Order.Frame L] : Prop :=
  ∀ a : L, ∃ S ⊆ {x : L | IsCondE2 x}, a = sSup S

/-- Definitional equality for `IsLocallyConnectedFrame`. -/
lemma isLocallyConnectedFrame_def (L : Type*) [Order.Frame L] :
    IsLocallyConnectedFrame L = (∀ a : L, ∃ S ⊆ {x : L | IsCondE2 x}, a = sSup S) := rfl

/-- Definitional equivalence for `IsLocallyConnectedFrame`. -/
@[grind =]
lemma isLocallyConnectedFrame_iff {L : Type*} [Order.Frame L] :
    IsLocallyConnectedFrame L ↔ ∀ a : L, ∃ S ⊆ {x : L | IsCondE2 x}, a = sSup S := Iff.rfl

/-- In any frame `L`, the elements satisfying `(E2)` coincide with `absolutelyConnectedSet L`. -/
@[simp]
theorem frame_setOf_isCondE2_eq_absolutelyConnectedSet (L : Type*) [Order.Frame L] :
    {x : L | IsCondE2 x} = absolutelyConnectedSet L := by
  ext x
  exact frame_isAbsolutelyConnected_iff_isCondE2.symm

/-- A frame `L` is locally connected if and only if `IsCl2 (absolutelyConnectedSet L)` holds. -/
theorem isLocallyConnectedFrame_iff_isCl2_absolutelyConnectedSet {L : Type*} [Order.Frame L] :
    IsLocallyConnectedFrame L ↔ IsCl2 (absolutelyConnectedSet L) := by
  rw [isLocallyConnectedFrame_iff, frame_setOf_isCondE2_eq_absolutelyConnectedSet, isCl2_iff]

/-- A frame `L` is locally connected if and only if `(L, absolutelyConnectedSet L)` is an absolute
connectivity lattice. -/
theorem isLocallyConnectedFrame_iff_isAbsoluteConnectivity {L : Type*} [Order.Frame L] :
    IsLocallyConnectedFrame L ↔ IsAbsoluteConnectivity (absolutelyConnectedSet L) :=
  isLocallyConnectedFrame_iff_isCl2_absolutelyConnectedSet.trans
    isAbsoluteConnectivity_absolutelyConnectedSet_iff_isCl2.symm

/-- In the frame `TopologicalSpace.Opens X` of open sets of a topological space `X`, an open set
`U` satisfies `(E2)` if and only if `(U : Set X)` is connected. -/
theorem opens_isCondE2_iff_isConnected {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} :
    IsCondE2 U ↔ IsConnected (U : Set X) := by
  refine ⟨fun hU ↦ ?_, fun hconn ↦ ?_⟩
  · obtain ⟨hU_ne, hU2⟩ := isCondE2_iff.mp hU
    have hne : (U : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
      hU_ne (SetLike.coe_injective hemp)
    refine ⟨hne, isPreconnected_iff_subset_of_disjoint.mpr fun u v hu hv hcov hdisj ↦ ?_⟩
    let x : TopologicalSpace.Opens X := ⟨(U : Set X) ∩ u, U.isOpen.inter hu⟩
    let y : TopologicalSpace.Opens X := ⟨(U : Set X) ∩ v, U.isOpen.inter hv⟩
    have hinf : x ⊓ y = ⊥ := SetLike.ext fun z ↦ by
      change z ∈ ((U : Set X) ∩ u) ∩ ((U : Set X) ∩ v) ↔ z ∈ (∅ : Set X)
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hzU, hzu⟩, ⟨_, hzv⟩⟩
      exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzU, hzu, hzv⟩
    have hsup : U = x ⊔ y := SetLike.ext' (by
      change (U : Set X) = ((U : Set X) ∩ u) ∪ ((U : Set X) ∩ v)
      rw [← Set.inter_union_distrib_left, Set.left_eq_inter]
      exact hcov)
    rcases hU2 hinf hsup with hxu | hyu
    · exact Or.inl fun z hzU ↦ ((congrArg SetLike.coe hxu).symm ▸ hzU).2
    · exact Or.inr fun z hzU ↦ ((congrArg SetLike.coe hyu).symm ▸ hzU).2
  · have hU_ne : U ≠ ⊥ := by
      rintro rfl
      exact Set.not_nonempty_empty hconn.nonempty
    refine isCondE2_iff.mpr ⟨hU_ne, fun x y hinf hsup ↦ ?_⟩
    have hcov : (U : Set X) ⊆ (x : Set X) ∪ (y : Set X) := by
      rw [hsup]; exact Set.Subset.rfl
    have hdisj : (U : Set X) ∩ ((x : Set X) ∩ (y : Set X)) = ∅ := by
      have hxy : (x : Set X) ∩ (y : Set X) = ∅ := congrArg SetLike.coe hinf
      rw [hxy, Set.inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected x y x.isOpen y.isOpen
        hcov hdisj with hUx | hUy
    · exact Or.inl (le_antisymm (hsup ▸ le_sup_left) hUx)
    · exact Or.inr (le_antisymm (hsup ▸ le_sup_right) hUy)

/-- In `TopologicalSpace.Opens X`, the set of elements satisfying `(E2)` coincides with the set of
connected open subsets of `X`. -/
theorem opens_setOf_isCondE2_eq_setOf_isConnected (X : Type*) [TopologicalSpace X] :
    {U : TopologicalSpace.Opens X | IsCondE2 U} =
      {U : TopologicalSpace.Opens X | IsConnected (U : Set X)} := by
  ext U
  exact opens_isCondE2_iff_isConnected

/-- In `TopologicalSpace.Opens X`, an open set `U` is absolutely connected (`(E4)`) if and only if
`(U : Set X)` is connected. -/
theorem opens_isAbsolutelyConnected_iff_isConnected {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} :
    IsAbsolutelyConnected U ↔ IsConnected (U : Set X) :=
  frame_isAbsolutelyConnected_iff_isCondE2.trans opens_isCondE2_iff_isConnected

/-- In `TopologicalSpace.Opens X`, `absolutelyConnectedSet (TopologicalSpace.Opens X)` coincides
with the set of connected open subsets of `X`. -/
theorem opens_absolutelyConnectedSet_eq_setOf_isConnected (X : Type*) [TopologicalSpace X] :
    absolutelyConnectedSet (TopologicalSpace.Opens X) =
      {U : TopologicalSpace.Opens X | IsConnected (U : Set X)} := by
  ext U
  exact opens_isAbsolutelyConnected_iff_isConnected

/-- The frame `TopologicalSpace.Opens X` of open sets of a topological space `X` is a locally
connected frame if and only if `X` is a locally connected topological space. -/
theorem isLocallyConnectedFrame_opens_iff_locallyConnectedSpace {X : Type*} [TopologicalSpace X] :
    IsLocallyConnectedFrame (TopologicalSpace.Opens X) ↔ LocallyConnectedSpace X := by
  rw [isLocallyConnectedFrame_iff, locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  refine ⟨fun hframe x U hU ↦ ?_, fun hloc U ↦ ?_⟩
  · obtain ⟨U₀, hU₀U, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp hU
    obtain ⟨S, hSE2, hU₀S⟩ := hframe ⟨U₀, hU₀_open⟩
    have hx_sSup : x ∈ (↑(sSup S : TopologicalSpace.Opens X) : Set X) := by
      rwa [← hU₀S]
    rw [TopologicalSpace.Opens.coe_sSup, Set.mem_iUnion₂] at hx_sSup
    obtain ⟨W, hWS, hxW⟩ := hx_sSup
    have hW_le : (W : Set X) ⊆ U₀ := by
      have hle : W ≤ ⟨U₀, hU₀_open⟩ := hU₀S ▸ le_sSup hWS
      exact hle
    exact ⟨W, hW_le.trans hU₀U, W.isOpen, hxW, opens_isCondE2_iff_isConnected.mp (hSE2 hWS)⟩
  · let S : Set (TopologicalSpace.Opens X) := {W : TopologicalSpace.Opens X | W ≤ U ∧ IsCondE2 W}
    refine ⟨S, fun _ hW ↦ hW.2, le_antisymm ?_ (sSup_le fun _ hW ↦ hW.1)⟩
    intro x hxU
    obtain ⟨V, hVU, hV_open, hxV, hV_conn⟩ := hloc x U (U.isOpen.mem_nhds hxU)
    let W : TopologicalSpace.Opens X := ⟨V, hV_open⟩
    have hWS : W ∈ S := ⟨hVU, opens_isCondE2_iff_isConnected.mpr hV_conn⟩
    exact (le_sSup hWS : W ≤ sSup S) hxV

/-- The frame `TopologicalSpace.Opens X` is an absolute connectivity lattice if and only if `X` is
locally connected. -/
theorem opens_isAbsoluteConnectivity_absolutelyConnectedSet_iff_locallyConnectedSpace
    {X : Type*} [TopologicalSpace X] :
    IsAbsoluteConnectivity (absolutelyConnectedSet (TopologicalSpace.Opens X)) ↔
      LocallyConnectedSpace X :=
  isLocallyConnectedFrame_iff_isAbsoluteConnectivity.symm.trans
    isLocallyConnectedFrame_opens_iff_locallyConnectedSpace

end LocallyConnectedFrames

/-! ### 4. Equivalence of `(E1)`–`(E4)` in Absolute Connectivity Lattices (Unlabeled L865) -/

section CondEInAbsoluteConnectivity
variable {L : Type*} [CompleteLattice L]

/-- In an absolute connectivity lattice `(L, C)`, every element satisfying `(E2)` is absolutely
connected (`(E4)`). -/
theorem IsAbsoluteConnectivity.isAbsolutelyConnected_of_isCondE2 {C : Set L}
    (habs : IsAbsoluteConnectivity C) {a : L} (ha : IsCondE2 a) :
    IsAbsolutelyConnected a := by
  have h2 : IsCl2 (absolutelyConnectedSet L) := habs.isCl2_absolutelyConnectedSet
  let A : Set L := absolutelyConnectedSet L
  have htyp : IsTypicalConnectivity A := absolutelyConnectedSet_isTypicalConnectivity L
  have ha_kern : a = sSup (connComponents A a) := by
    have hserra : IsSerraConnectivity A := isSerraConnectivity_iff.mpr ⟨htyp, h2⟩
    exact ((isSerraConnectivity_iff_isTypicalConnectivity_and_forall_eq_connKernel.mp hserra).2
      a).trans (connKernel_def A a)
  have hcomp_dis : IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} (connComponents A a) :=
    htyp.isTotallyMailDisconnectedIn_ne_bot_connComponents a
  have hcomp_ne : (connComponents A a).Nonempty := by
    by_contra hemp
    exact ha.ne_bot (ha_kern.trans ((Set.not_nonempty_iff_eq_empty.mp hemp) ▸ sSup_empty))
  obtain ⟨c, hc_comp⟩ := hcomp_ne
  have hc_abs : IsAbsolutelyConnected c :=
    mem_absolutelyConnectedSet_iff.mp (connComponents_subset A a hc_comp)
  let S : Set L := connComponents A a \ {c}
  have hS_dis : IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} S :=
    hcomp_dis.mono_right Set.sdiff_subset
  have hinf_bot : c ⊓ sSup S = ⊥ := by
    by_contra hne_bot
    obtain ⟨c', hc'A, hc'_le⟩ := isCl1Half_iff.mp h2.isCl1Half hne_bot
    have hc'_abs : IsAbsolutelyConnected c' := mem_absolutelyConnectedSet_iff.mp hc'A
    obtain ⟨s, hsS, hc's⟩ :=
      isAbsolutelyConnected_iff.mp hc'_abs hS_dis (hc'_le.trans inf_le_right)
    have hsc : s = c := (isTotallyMailDisconnectedIn_iff.mp hcomp_dis).2 hsS.1 hc_comp
      ⟨c', hc'_abs.ne_bot, hc's, hc'_le.trans inf_le_left⟩
    exact hsS.2 (Set.mem_singleton_iff.mpr hsc)
  have ha_sup : a = c ⊔ sSup S := by
    have hins : insert c S = connComponents A a := Set.insert_sdiff_self_of_mem hc_comp
    rw [ha_kern, ← hins, sSup_insert]
  rcases (isCondE2_iff.mp ha).2 hinf_bot ha_sup with hca | hsa
  · exact hca ▸ hc_abs
  · exfalso
    have hc_le : c ≤ sSup S := (connComponents_le hc_comp).trans_eq hsa.symm
    obtain ⟨s, hsS, hcs⟩ := isAbsolutelyConnected_iff.mp hc_abs hS_dis hc_le
    have hsc : s = c := (isTotallyMailDisconnectedIn_iff.mp hcomp_dis).2 hsS.1 hc_comp
      ⟨c, hc_abs.ne_bot, hcs, le_rfl⟩
    exact hsS.2 (Set.mem_singleton_iff.mpr hsc)

/-- In an absolute connectivity lattice `(L, C)`, conditions `(E4)`, `(E1)`, `(E2)`, and `(E3)`
are pairwise equivalent for every element `a : L`. -/
theorem IsAbsoluteConnectivity.condE_tfae {C : Set L} (habs : IsAbsoluteConnectivity C) (a : L) :
    List.TFAE [IsAbsolutelyConnected a, IsCondE1 a, IsCondE2 a, IsCondE3 a] := by
  tfae_have 1 → 2 := IsAbsolutelyConnected.isCondE1
  tfae_have 2 → 3 := IsCondE1.isCondE2
  tfae_have 3 → 1 := habs.isAbsolutelyConnected_of_isCondE2
  tfae_have 1 → 4 := IsAbsolutelyConnected.isCondE3
  tfae_have 4 → 3 := IsCondE3.isCondE2
  tfae_finish

/-- In an absolute connectivity lattice `(L, C)`, `IsAbsolutelyConnected a ↔ IsCondE1 a`. -/
theorem IsAbsoluteConnectivity.isAbsolutelyConnected_iff_isCondE1 {C : Set L}
    (habs : IsAbsoluteConnectivity C) {a : L} :
    IsAbsolutelyConnected a ↔ IsCondE1 a :=
  ⟨IsAbsolutelyConnected.isCondE1, fun h ↦ habs.isAbsolutelyConnected_of_isCondE2 h.isCondE2⟩

/-- In an absolute connectivity lattice `(L, C)`, `IsAbsolutelyConnected a ↔ IsCondE2 a`. -/
theorem IsAbsoluteConnectivity.isAbsolutelyConnected_iff_isCondE2 {C : Set L}
    (habs : IsAbsoluteConnectivity C) {a : L} :
    IsAbsolutelyConnected a ↔ IsCondE2 a :=
  ⟨IsAbsolutelyConnected.isCondE2, habs.isAbsolutelyConnected_of_isCondE2⟩

/-- In an absolute connectivity lattice `(L, C)`, `IsAbsolutelyConnected a ↔ IsCondE3 a`. -/
theorem IsAbsoluteConnectivity.isAbsolutelyConnected_iff_isCondE3 {C : Set L}
    (habs : IsAbsoluteConnectivity C) {a : L} :
    IsAbsolutelyConnected a ↔ IsCondE3 a :=
  ⟨IsAbsolutelyConnected.isCondE3, fun h ↦ habs.isAbsolutelyConnected_of_isCondE2 h.isCondE2⟩

end CondEInAbsoluteConnectivity

/-! ### 5. Lattice of Closed Sets of a $T_1$ Space -/

section ClosedsAbsoluteConnectivity

/-- In `TopologicalSpace.Closeds X` for a $T_1$ space `X`, every closed set `F` is a supremum of
elements satisfying `(E3)`. -/
theorem closeds_exists_sSup_isCondE3 {X : Type*} [TopologicalSpace X] [T1Space X]
    (F : TopologicalSpace.Closeds X) :
    ∃ S ⊆ {G : TopologicalSpace.Closeds X | IsCondE3 G}, F = sSup S := by
  let S : Set (TopologicalSpace.Closeds X) :=
    (fun x : X ↦ ({x} : TopologicalSpace.Closeds X)) '' (F : Set X)
  refine ⟨S, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact closeds_isCondE3_iff_singleton.mpr ⟨x, rfl⟩
  · refine le_antisymm ?_ (sSup_le ?_)
    · intro x hxF
      exact (le_sSup ⟨x, hxF, rfl⟩ : ({x} : TopologicalSpace.Closeds X) ≤ sSup S)
        (Set.mem_singleton x)
    · rintro _ ⟨x, hxF, rfl⟩ _ rfl
      exact hxF

/-- In `TopologicalSpace.Closeds X` for a $T_1$ space `X`, `{G | IsCondE3 G}` satisfies
`(CL2)`. -/
theorem closeds_isCl2_setOf_isCondE3 (X : Type*) [TopologicalSpace X] [T1Space X] :
    IsCl2 {G : TopologicalSpace.Closeds X | IsCondE3 G} :=
  isCl2_iff.mpr closeds_exists_sSup_isCondE3

/-- For a $T_1$ topological space `X`, `absolutelyConnectedSet (TopologicalSpace.Closeds X)` is an
absolute connectivity if and only if `X` carries the discrete topology. -/
theorem closeds_isAbsoluteConnectivity_absolutelyConnectedSet_iff_discreteTopology
    {X : Type*} [TopologicalSpace X] [T1Space X] :
    IsAbsoluteConnectivity (absolutelyConnectedSet (TopologicalSpace.Closeds X)) ↔
      DiscreteTopology X := by
  refine ⟨fun habs ↦ discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_, fun hdisc ↦ ?_⟩
  · have he3 : IsCondE3 ({x} : TopologicalSpace.Closeds X) :=
      closeds_isCondE3_iff_singleton.mpr ⟨x, rfl⟩
    have habs_x : IsAbsolutelyConnected ({x} : TopologicalSpace.Closeds X) :=
      habs.isAbsolutelyConnected_iff_isCondE3.mpr he3
    obtain ⟨y, hy_eq, hclopen⟩ := closeds_isAbsolutelyConnected_iff_clopen_singleton.mp habs_x
    have hxy : ({x} : Set X) = {y} := hy_eq
    rw [hxy]
    exact hclopen.isOpen
  · refine isAbsoluteConnectivity_absolutelyConnectedSet_of_isCl2 (isCl2_iff.mpr fun F ↦ ?_)
    obtain ⟨S, hSE3, hFS⟩ := closeds_exists_sSup_isCondE3 F
    refine ⟨S, fun G hGS ↦ mem_absolutelyConnectedSet_iff.mpr ?_, hFS⟩
    obtain ⟨x, hx⟩ := closeds_isCondE3_iff_singleton.mp (hSE3 hGS)
    exact closeds_isAbsolutelyConnected_iff_clopen_singleton.mpr
      ⟨x, hx, isClosed_singleton, isOpen_discrete _⟩

/-- For a $T_1$ topological space `X`, `TopologicalSpace.Closeds X` admits an absolute
connectivity if and only if `X` is discrete. -/
theorem closeds_exists_isAbsoluteConnectivity_iff_discreteTopology
    {X : Type*} [TopologicalSpace X] [T1Space X] :
    (∃ C : Set (TopologicalSpace.Closeds X), IsAbsoluteConnectivity C) ↔ DiscreteTopology X :=
  exists_isAbsoluteConnectivity_iff_isAbsoluteConnectivity_absolutelyConnectedSet.trans
    closeds_isAbsoluteConnectivity_absolutelyConnectedSet_iff_discreteTopology

/-- When `X` carries the discrete topology, `TopologicalSpace.Closeds X` is order-isomorphic to
the powerset lattice `Set X`. -/
def closedsOrderIsoSetOfDiscrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    TopologicalSpace.Closeds X ≃o Set X where
  toFun F := (F : Set X)
  invFun S := ⟨S, isClosed_discrete S⟩
  left_inv _ := SetLike.coe_injective rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] lemma coe_closedsOrderIsoSetOfDiscrete_apply {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (F : TopologicalSpace.Closeds X) :
    closedsOrderIsoSetOfDiscrete X F = (F : Set X) := rfl

@[simp] lemma coe_closedsOrderIsoSetOfDiscrete_symm_apply {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (S : Set X) :
    ((closedsOrderIsoSetOfDiscrete X).symm S : Set X) = S := rfl

end ClosedsAbsoluteConnectivity

/-! ### 6. Absolute Connectivity of Chainmail Exteriors `𝓓(Γ)` -/

section ExteriorAbsoluteConnectivity

namespace Exterior

section AnyPoset
variable {Γ : Type*} [PartialOrder Γ]

/-- A subset `S : Set (Exterior Γ)` is totally mail-disconnected in `{D : Exterior Γ | D ≠ ⊥}` if
and only if `(i)` `⊥ ∉ S`, `(ii)` distinct members of `S` have disjoint underlying sets in `Γ`,
and `(iii)` `⋃₀ ((↑) '' S : Set (Set Γ))` is totally mail-disconnected in `Γ`. -/
theorem isTotallyMailDisconnectedIn_ne_bot_iff {S : Set (Exterior Γ)} :
    IsTotallyMailDisconnectedIn {D : Exterior Γ | D ≠ ⊥} S ↔
      (⊥ : Exterior Γ) ∉ S ∧
        S.Pairwise (fun A B : Exterior Γ ↦ Disjoint (A : Set Γ) (B : Set Γ)) ∧
        IsTotallyMailDisconnected (⋃₀ ((↑) '' S : Set (Set Γ))) := by
  rw [isTotallyMailDisconnectedIn_iff]
  refine ⟨fun ⟨hS_ne, hS_dis⟩ ↦ ⟨fun hbot ↦ hS_ne hbot rfl, ?_, ?_⟩,
    fun ⟨hbot, hpair, htot⟩ ↦ ⟨fun D hD hDbot ↦ hbot (hDbot ▸ hD), ?_⟩⟩
  · intro A hA B hB hne
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hAB : A = B := hS_dis hA hB
      ⟨singleton x, singleton_ne_bot x,
        le_iff.mpr fun z hz ↦ ⟨x, hxA, (mem_singleton_iff.mp hz).le⟩,
        le_iff.mpr fun z hz ↦ ⟨x, hxB, (mem_singleton_iff.mp hz).le⟩⟩
    exact hne hAB
  · rw [isTotallyMailDisconnected_iff]
    intro x hxU y hyU ⟨q, hqx, hqy⟩
    obtain ⟨_, ⟨A, hAS, rfl⟩, hxA⟩ := Set.mem_sUnion.mp hxU
    obtain ⟨_, ⟨B, hBS, rfl⟩, hyB⟩ := Set.mem_sUnion.mp hyU
    have hAB : A = B := hS_dis hAS hBS
      ⟨singleton q, singleton_ne_bot q,
        le_iff.mpr fun z hz ↦ ⟨x, hxA, (mem_singleton_iff.mp hz).le.trans hqx⟩,
        le_iff.mpr fun z hz ↦ ⟨y, hyB, (mem_singleton_iff.mp hz).le.trans hqy⟩⟩
    subst hAB
    exact A.isTotallyMailDisconnected hxA hyB ⟨q, hqx, hqy⟩
  · intro A hA B hB ⟨Q, hQ_ne, hQA, hQB⟩
    have hQ_nonempty : (Q : Set Γ).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hQ_ne (SetLike.coe_injective hemp)
    obtain ⟨q, hqQ⟩ := hQ_nonempty
    obtain ⟨a, haA, hqa⟩ := le_iff.mp hQA q hqQ
    obtain ⟨b, hbB, hqb⟩ := le_iff.mp hQB q hqQ
    have haU : a ∈ ⋃₀ ((↑) '' S : Set (Set Γ)) := Set.mem_sUnion.mpr ⟨A, ⟨A, hA, rfl⟩, haA⟩
    have hbU : b ∈ ⋃₀ ((↑) '' S : Set (Set Γ)) := Set.mem_sUnion.mpr ⟨B, ⟨B, hB, rfl⟩, hbB⟩
    have hab : a = b := isTotallyMailDisconnected_iff.mp htot haU hbU ⟨q, hqa, hqb⟩
    by_contra hne
    exact Set.disjoint_left.mp (hpair hA hB hne) haA (hab ▸ hbB)

/-- When `S : Set (Exterior Γ)` is totally mail-disconnected in `{D : Exterior Γ | D ≠ ⊥}`, its
union `⟨⋃₀ ((↑) '' S), _⟩` is the least upper bound of `S` in `Exterior Γ`. -/
theorem isLUB_of_isTotallyMailDisconnectedIn_ne_bot {S : Set (Exterior Γ)}
    (hS : IsTotallyMailDisconnectedIn {D : Exterior Γ | D ≠ ⊥} S) :
    IsLUB S ⟨⋃₀ ((↑) '' S : Set (Set Γ)),
      (Exterior.isTotallyMailDisconnectedIn_ne_bot_iff.mp hS).2.2⟩ := by
  refine ⟨fun A hA x hxA ↦ ⟨x, Set.mem_sUnion.mpr ⟨A, ⟨A, hA, rfl⟩, hxA⟩, le_rfl⟩,
    fun F hF x hxU ↦ ?_⟩
  obtain ⟨_, ⟨A, hAS, rfl⟩, hxA⟩ := Set.mem_sUnion.mp hxU
  exact le_iff.mp (hF hAS) x hxA

/-- For any `D : Exterior Γ`, the family of singletons `Exterior.singleton '' (D : Set Γ)` is
totally mail-disconnected in `{E : Exterior Γ | E ≠ ⊥}`. -/
theorem isTotallyMailDisconnectedIn_ne_bot_singleton_image (D : Exterior Γ) :
    IsTotallyMailDisconnectedIn {E : Exterior Γ | E ≠ ⊥} (singleton '' (D : Set Γ)) := by
  rw [Exterior.isTotallyMailDisconnectedIn_ne_bot_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, -, hx⟩
    exact singleton_ne_bot x hx
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg singleton h)
    exact Set.disjoint_singleton.mpr hxy
  · have hU : ⋃₀ ((↑) '' (singleton '' (D : Set Γ)) : Set (Set Γ)) = (D : Set Γ) := by
      ext z
      simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, coe_singleton,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hxD, hzx⟩ ↦ hzx ▸ hxD, fun hzD ↦ ⟨z, hzD, rfl⟩⟩
    rw [hU]
    exact D.isTotallyMailDisconnected

/-- Every `D : Exterior Γ` is the least upper bound in `Exterior Γ` of its constituent singletons
`Exterior.singleton '' (D : Set Γ)`. -/
theorem isLUB_singleton_image_coe (D : Exterior Γ) :
    IsLUB (singleton '' (D : Set Γ)) D :=
  ⟨by rintro _ ⟨x, hxD, rfl⟩ y hy; exact ⟨x, hxD, (mem_singleton_iff.mp hy).le⟩,
    fun F hF x hxD ↦ le_iff.mp (hF ⟨x, hxD, rfl⟩) x (mem_singleton_iff.mpr rfl)⟩

end AnyPoset

/-- Any order isomorphism `e : α ≃o β` between posets induces an order isomorphism
`Exterior α ≃o Exterior β` by direct image of underlying sets. -/
def orderIsoOfOrderIso {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β) :
    Exterior α ≃o Exterior β where
  toFun D := ⟨e '' (D : Set α), by
    rw [isTotallyMailDisconnected_iff]
    rintro _ ⟨x, hxD, rfl⟩ _ ⟨y, hyD, rfl⟩ ⟨q, hqx, hqy⟩
    exact congrArg e (D.isTotallyMailDisconnected hxD hyD
      ⟨e.symm q, e.symm_apply_le.mpr hqx, e.symm_apply_le.mpr hqy⟩)⟩
  invFun E := ⟨e.symm '' (E : Set β), by
    rw [isTotallyMailDisconnected_iff]
    rintro _ ⟨x, hxE, rfl⟩ _ ⟨y, hyE, rfl⟩ ⟨q, hqx, hqy⟩
    exact congrArg e.symm (E.isTotallyMailDisconnected hxE hyE
      ⟨e q, e.le_symm_apply.mp hqx, e.le_symm_apply.mp hqy⟩)⟩
  left_inv D := SetLike.coe_injective (by simp)
  right_inv E := SetLike.coe_injective (by simp)
  map_rel_iff' := by
    intro D₁ D₂
    change (∀ y ∈ e '' (D₁ : Set α), ∃ z ∈ e '' (D₂ : Set α), y ≤ z) ↔ D₁ ≤ D₂
    simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      exists_exists_and_eq_and, OrderIso.le_iff_le]
    rfl

@[simp] lemma coe_orderIsoOfOrderIso_apply {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) (D : Exterior α) :
    ((orderIsoOfOrderIso e D : Exterior β) : Set β) = e '' (D : Set α) := rfl

@[simp] lemma orderIsoOfOrderIso_symm {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) : (orderIsoOfOrderIso e).symm = orderIsoOfOrderIso e.symm := rfl

section ChainmailExterior
variable {Γ : Type*} [PartialOrder Γ] [IsChainmail Γ]

/-- In the complete lattice `Exterior Γ` of a chainmail `Γ`, if `S` is totally mail-disconnected
in `{D : Exterior Γ | D ≠ ⊥}`, then the underlying set of `sSup S` is `⋃₀ ((↑) '' S)`. -/
theorem coe_sSup_of_isTotallyMailDisconnectedIn_ne_bot {S : Set (Exterior Γ)}
    (hS : IsTotallyMailDisconnectedIn {D : Exterior Γ | D ≠ ⊥} S) :
    ((sSup S : Exterior Γ) : Set Γ) = ⋃₀ ((↑) '' S : Set (Set Γ)) :=
  congrArg SetLike.coe (Exterior.isLUB_of_isTotallyMailDisconnectedIn_ne_bot hS).sSup_eq

/-- When `S : Set (Exterior Γ)` is totally mail-disconnected in `{D : Exterior Γ | D ≠ ⊥}`, the
downward closure `(sSup S).downSet` equals `⋃ D ∈ S, D.downSet`. -/
theorem downSet_sSup_of_isTotallyMailDisconnectedIn_ne_bot {S : Set (Exterior Γ)}
    (hS : IsTotallyMailDisconnectedIn {D : Exterior Γ | D ≠ ⊥} S) :
    (sSup S).downSet = ⋃ D ∈ S, D.downSet := by
  ext x
  simp only [mem_downSet_iff, ← SetLike.mem_coe,
    coe_sSup_of_isTotallyMailDisconnectedIn_ne_bot hS, Set.mem_sUnion, Set.mem_image,
    exists_exists_and_eq_and, Set.mem_iUnion₂]
  exact ⟨fun ⟨y, ⟨D, hDS, hyD⟩, hxy⟩ ↦ ⟨D, hDS, y, hyD, hxy⟩,
    fun ⟨D, hDS, y, hyD, hxy⟩ ↦ ⟨y, ⟨D, hDS, hyD⟩, hxy⟩⟩

/-- Every `D : Exterior Γ` in a chainmail `Γ` equals
`sSup (Exterior.singleton '' (D : Set Γ))`. -/
@[simp] theorem sSup_singleton_image_coe (D : Exterior Γ) :
    sSup (singleton '' (D : Set Γ)) = D :=
  (isLUB_singleton_image_coe D).sSup_eq

/-- Every singleton `Exterior.singleton x` (`x : Γ`) is absolutely connected in `Exterior Γ`. -/
theorem isAbsolutelyConnected_singleton (x : Γ) :
    IsAbsolutelyConnected (singleton x) := by
  refine isAbsolutelyConnected_iff.mpr fun S hS hle ↦ ?_
  obtain ⟨y, hyU, hxy⟩ := le_iff.mp hle x (mem_singleton_iff.mpr rfl)
  rw [← SetLike.mem_coe, coe_sSup_of_isTotallyMailDisconnectedIn_ne_bot hS, Set.mem_sUnion] at hyU
  obtain ⟨_, ⟨A, hAS, rfl⟩, hyA⟩ := hyU
  exact ⟨A, hAS, le_iff.mpr fun z hz ↦ ⟨y, hyA, (mem_singleton_iff.mp hz).le.trans hxy⟩⟩

/-- An element `D : Exterior Γ` of the exterior of a chainmail `Γ` is absolutely connected if and
only if `D` is a singleton `Exterior.singleton x`. -/
theorem isAbsolutelyConnected_iff_exists_singleton {D : Exterior Γ} :
    IsAbsolutelyConnected D ↔ ∃ x : Γ, D = singleton x := by
  refine ⟨fun hD ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ isAbsolutelyConnected_singleton x⟩
  have hmem : D ∈ singleton '' (D : Set Γ) :=
    isCondE3_iff.mp hD.isCondE3 (isTotallyMailDisconnectedIn_ne_bot_singleton_image D)
      (sSup_singleton_image_coe D).symm
  obtain ⟨x, -, hDx⟩ := hmem
  exact ⟨x, hDx.symm⟩

end ChainmailExterior

end Exterior

/-- For any chainmail `Γ`, the set of absolutely connected elements of `Exterior Γ` is precisely
`Set.range Exterior.singleton`. -/
theorem absolutelyConnectedSet_exterior_eq_range_singleton (Γ : Type*) [PartialOrder Γ]
    [IsChainmail Γ] :
    absolutelyConnectedSet (Exterior Γ) = Set.range (Exterior.singleton : Γ → Exterior Γ) := by
  ext D
  rw [mem_absolutelyConnectedSet_iff, Exterior.isAbsolutelyConnected_iff_exists_singleton,
    Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- For any chainmail `Γ`, every element of `Exterior Γ` is a supremum of absolutely connected
elements (`IsCl2 (absolutelyConnectedSet (Exterior Γ))`). -/
theorem exterior_isCl2_absolutelyConnectedSet (Γ : Type*) [PartialOrder Γ] [IsChainmail Γ] :
    IsCl2 (absolutelyConnectedSet (Exterior Γ)) := by
  rw [isCl2_iff, absolutelyConnectedSet_exterior_eq_range_singleton]
  intro D
  refine ⟨Exterior.singleton '' (D : Set Γ), ?_, (Exterior.sSup_singleton_image_coe D).symm⟩
  rintro _ ⟨x, -, rfl⟩
  exact ⟨x, rfl⟩

/-- For any chainmail `Γ`, `Exterior Γ` is an absolute connectivity lattice with respect to
`absolutelyConnectedSet (Exterior Γ)`. -/
theorem exterior_isAbsoluteConnectivity (Γ : Type*) [PartialOrder Γ] [IsChainmail Γ] :
    IsAbsoluteConnectivity (absolutelyConnectedSet (Exterior Γ)) :=
  isAbsoluteConnectivity_absolutelyConnectedSet_of_isCl2 (exterior_isCl2_absolutelyConnectedSet Γ)

/-- For any chainmail `Γ`, `Set.range Exterior.singleton` is an absolute connectivity in
`Exterior Γ`. -/
theorem exterior_isAbsoluteConnectivity_range_singleton (Γ : Type*) [PartialOrder Γ]
    [IsChainmail Γ] :
    IsAbsoluteConnectivity (Set.range (Exterior.singleton : Γ → Exterior Γ)) :=
  absolutelyConnectedSet_exterior_eq_range_singleton Γ ▸ exterior_isAbsoluteConnectivity Γ

/-- Canonical order isomorphism `↥(Set.range Exterior.singleton) ≃o Γ` for any poset `Γ`. -/
noncomputable def exteriorRangeSingletonOrderIso (Γ : Type*) [PartialOrder Γ] :
    ↥(Set.range (Exterior.singleton : Γ → Exterior Γ)) ≃o Γ where
  toFun D := (Set.mem_range.mp D.2).choose
  invFun x := ⟨Exterior.singleton x, Set.mem_range_self x⟩
  left_inv D := Subtype.ext (Set.mem_range.mp D.2).choose_spec
  right_inv x :=
    Exterior.singleton_injective
      (Set.mem_range.mp (Set.mem_range_self (f := Exterior.singleton) x)).choose_spec
  map_rel_iff' := by
    intro D₁ D₂
    change (Set.mem_range.mp D₁.2).choose ≤ (Set.mem_range.mp D₂.2).choose ↔ D₁ ≤ D₂
    rw [← Exterior.singleton_le_singleton_iff, (Set.mem_range.mp D₁.2).choose_spec,
      (Set.mem_range.mp D₂.2).choose_spec]
    rfl

@[simp] lemma exteriorRangeSingletonOrderIso_symm_apply {Γ : Type*} [PartialOrder Γ] (x : Γ) :
    (exteriorRangeSingletonOrderIso Γ).symm x =
      ⟨Exterior.singleton x, Set.mem_range_self x⟩ := rfl

@[simp] lemma exteriorRangeSingletonOrderIso_singleton {Γ : Type*} [PartialOrder Γ] (x : Γ) :
    exteriorRangeSingletonOrderIso Γ ⟨Exterior.singleton x, Set.mem_range_self x⟩ = x :=
  (exteriorRangeSingletonOrderIso Γ).right_inv x

@[simp] lemma singleton_exteriorRangeSingletonOrderIso {Γ : Type*} [PartialOrder Γ]
    (D : ↥(Set.range (Exterior.singleton : Γ → Exterior Γ))) :
    Exterior.singleton (exteriorRangeSingletonOrderIso Γ D) = (D : Exterior Γ) :=
  (Set.mem_range.mp D.2).choose_spec

/-- Canonical order isomorphism `↥(absolutelyConnectedSet (Exterior Γ)) ≃o Γ` between the
chainmail of absolutely connected elements of `Exterior Γ` and `Γ`. -/
noncomputable def exteriorAbsolutelyConnectedOrderIso (Γ : Type*) [PartialOrder Γ]
    [IsChainmail Γ] :
    ↥(absolutelyConnectedSet (Exterior Γ)) ≃o Γ :=
  (Set.orderIsoOfEq _ _ (absolutelyConnectedSet_exterior_eq_range_singleton Γ)).trans
    (exteriorRangeSingletonOrderIso Γ)

@[simp] lemma exteriorAbsolutelyConnectedOrderIso_symm_apply {Γ : Type*} [PartialOrder Γ]
    [IsChainmail Γ] (x : Γ) :
    (exteriorAbsolutelyConnectedOrderIso Γ).symm x =
      ⟨Exterior.singleton x, Exterior.isAbsolutelyConnected_singleton x⟩ :=
  Subtype.ext rfl

@[simp] lemma singleton_exteriorAbsolutelyConnectedOrderIso {Γ : Type*} [PartialOrder Γ]
    [IsChainmail Γ] (c : ↥(absolutelyConnectedSet (Exterior Γ))) :
    Exterior.singleton (exteriorAbsolutelyConnectedOrderIso Γ c) = (c : Exterior Γ) :=
  singleton_exteriorRangeSingletonOrderIso
    (Set.orderIsoOfEq _ _ (absolutelyConnectedSet_exterior_eq_range_singleton Γ) c)

end ExteriorAbsoluteConnectivity

/-! ### 7. Isomorphism-Class Correspondence `AbsConLat` ↔ `Chm` -/

section IsomorphismCorrespondence
universe u

/-- Any order isomorphism `e : L ≃o M` between complete lattices maps `absolutelyConnectedSet L`
bijectively onto `absolutelyConnectedSet M`. -/
theorem orderIso_image_absolutelyConnectedSet {L M : Type*} [CompleteLattice L]
    [CompleteLattice M] (e : L ≃o M) :
    e '' absolutelyConnectedSet L = absolutelyConnectedSet M := by
  ext y
  simp only [Set.mem_image, mem_absolutelyConnectedSet_iff]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, (orderIso_isAbsolutelyConnected_iff e.symm).mpr hy,
    e.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact (orderIso_isAbsolutelyConnected_iff e).mpr hx

/-- Bundled absolute connectivity lattice `(L, C)` at universe level `u`. -/
structure AbsConLat : Type (u + 1) where
  /-- Underlying complete-lattice carrier type. -/
  carrier : Type u
  /-- Complete-lattice instance on `carrier`. -/
  [instCompleteLattice : CompleteLattice carrier]
  /-- Distinguished absolute connectivity subset of `carrier`. -/
  conn : Set carrier
  /-- Proof that `conn` is an absolute connectivity in `carrier`. -/
  isAbsolute : IsAbsoluteConnectivity conn

attribute [instance] AbsConLat.instCompleteLattice

namespace AbsConLat

/-- Coercion of `AbsConLat` objects to their underlying complete-lattice carrier types. -/
instance instCoeSort : CoeSort AbsConLat.{u} (Type u) := ⟨AbsConLat.carrier⟩

/-- Bundles an absolute connectivity lattice `(L, C)` into `AbsConLat`. -/
def of (L : Type u) [CompleteLattice L] (C : Set L) (hC : IsAbsoluteConnectivity C) :
    AbsConLat.{u} :=
  ⟨L, C, hC⟩

@[simp] lemma coe_of (L : Type u) [CompleteLattice L] (C : Set L)
    (hC : IsAbsoluteConnectivity C) : (of L C hC : Type u) = L := rfl

@[simp] lemma conn_of (L : Type u) [CompleteLattice L] (C : Set L)
    (hC : IsAbsoluteConnectivity C) : (of L C hC).conn = C := rfl

/-- Underlying connectivity lattice `Con` of an `AbsConLat`. -/
def toCon (A : AbsConLat.{u}) : Con.{u} :=
  Con.of A A.conn A.isAbsolute.isConnectivity

@[simp] lemma coe_toCon (A : AbsConLat.{u}) : (A.toCon : Type u) = A := rfl

/-- In any `A : AbsConLat`, `A.conn` equals `absolutelyConnectedSet A`. -/
theorem conn_eq_absolutelyConnectedSet (A : AbsConLat.{u}) :
    A.conn = absolutelyConnectedSet A :=
  A.isAbsolute.eq_absolutelyConnectedSet

/-- Chainmail instance on `↥A.conn` for any `A : AbsConLat`. -/
instance instIsChainmailConn (A : AbsConLat.{u}) : IsChainmail ↥A.conn :=
  A.isAbsolute.isConnectivity.isChainmail

/-- Maps an absolute connectivity lattice `A` to the bundled chainmail `Chm` of its absolutely
connected elements `↥A.conn`. -/
def toChm (A : AbsConLat.{u}) : Chm.{u} :=
  Chm.of ↥A.conn

@[simp] lemma coe_toChm (A : AbsConLat.{u}) : (A.toChm : Type u) = ↥A.conn := rfl

/-- Any order isomorphism `e : A ≃o B` between absolute connectivity lattices preserves and
reflects their distinguished connected sets (`e '' A.conn = B.conn`). -/
theorem orderIso_image_conn {A B : AbsConLat.{u}} (e : A ≃o B) :
    e '' A.conn = B.conn := by
  rw [A.conn_eq_absolutelyConnectedSet, B.conn_eq_absolutelyConnectedSet]
  exact orderIso_image_absolutelyConnectedSet e

/-- Two absolute connectivity lattices admit a connectivity-preserving order isomorphism if and
only if their underlying complete lattices are order-isomorphic. -/
theorem exists_conn_preserving_orderIso_iff {A B : AbsConLat.{u}} :
    (∃ e : A ≃o B, e '' A.conn = B.conn) ↔ Nonempty (A ≃o B) :=
  ⟨fun ⟨e, _⟩ ↦ ⟨e⟩, fun ⟨e⟩ ↦ ⟨e, orderIso_image_conn e⟩⟩

/-- Restricts an order isomorphism `e : A ≃o B` of absolute connectivity lattices to an order
isomorphism `↥A.conn ≃o ↥B.conn` on their chainmails of absolutely connected elements. -/
def orderIsoToChm {A B : AbsConLat.{u}} (e : A ≃o B) : ↥A.conn ≃o ↥B.conn where
  toFun c := ⟨e c.1, by
    rw [B.conn_eq_absolutelyConnectedSet, mem_absolutelyConnectedSet_iff,
      orderIso_isAbsolutelyConnected_iff, ← mem_absolutelyConnectedSet_iff,
      ← A.conn_eq_absolutelyConnectedSet]
    exact c.2⟩
  invFun d := ⟨e.symm d.1, by
    rw [A.conn_eq_absolutelyConnectedSet, mem_absolutelyConnectedSet_iff,
      orderIso_isAbsolutelyConnected_iff, ← mem_absolutelyConnectedSet_iff,
      ← B.conn_eq_absolutelyConnectedSet]
    exact d.2⟩
  left_inv c := Subtype.ext (e.symm_apply_apply c.1)
  right_inv d := Subtype.ext (e.apply_symm_apply d.1)
  map_rel_iff' := e.map_rel_iff

@[simp] lemma coe_orderIsoToChm_apply {A B : AbsConLat.{u}} (e : A ≃o B) (c : ↥A.conn) :
    (orderIsoToChm e c : B) = e (c : A) := rfl

/-- Round-trip order isomorphism `Exterior A.toChm ≃o A` for any absolute connectivity lattice
`A`. -/
def exteriorToChmOrderIso (A : AbsConLat.{u}) : Exterior A.toChm ≃o A :=
  A.isAbsolute.connAdjOrderIso

/-- Order-isomorphism equivalence relation on `AbsConLat.{u}`. -/
def isoSetoid : Setoid AbsConLat.{u} where
  r A B := Nonempty (A ≃o B)
  iseqv :=
    { refl := fun A ↦ ⟨OrderIso.refl A⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

@[simp, grind =] lemma isoSetoid_rel_iff {A B : AbsConLat.{u}} :
    isoSetoid.r A B ↔ Nonempty (A ≃o B) := Iff.rfl

end AbsConLat

namespace Chm

/-- Maps a bundled chainmail `Γ : Chm` to the bundled absolute connectivity lattice of
`Exterior Γ`. -/
noncomputable def toAbsConLat (Γ : Chm.{u}) : AbsConLat.{u} :=
  AbsConLat.of (Exterior Γ) (absolutelyConnectedSet (Exterior Γ))
    (exterior_isAbsoluteConnectivity Γ)

@[simp] lemma coe_toAbsConLat (Γ : Chm.{u}) : (Γ.toAbsConLat : Type u) = Exterior Γ := rfl

@[simp] lemma conn_toAbsConLat (Γ : Chm.{u}) :
    Γ.toAbsConLat.conn = absolutelyConnectedSet (Exterior Γ) := rfl

/-- Round-trip order isomorphism `Γ.toAbsConLat.toChm ≃o Γ` for any bundled chainmail `Γ`. -/
noncomputable def toAbsConLatToChmOrderIso (Γ : Chm.{u}) : Γ.toAbsConLat.toChm ≃o Γ :=
  exteriorAbsolutelyConnectedOrderIso Γ

/-- Order-isomorphism equivalence relation on `Chm.{u}`: recall that two chainmails are isomorphic
in `Chm` if and only if they are order-isomorphic as posets (`Nonempty (Γ₁ ≃o Γ₂)`). -/
def isoSetoid : Setoid Chm.{u} where
  r Γ₁ Γ₂ := Nonempty (Γ₁ ≃o Γ₂)
  iseqv :=
    { refl := fun Γ ↦ ⟨OrderIso.refl Γ⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

@[simp, grind =] lemma isoSetoid_rel_iff {Γ₁ Γ₂ : Chm.{u}} :
    isoSetoid.r Γ₁ Γ₂ ↔ Nonempty (Γ₁ ≃o Γ₂) := Iff.rfl

end Chm

/-- Explicit bijection between isomorphism classes of absolute connectivity lattices and
isomorphism classes of chainmails: forward via `AbsConLat.toChm` (`(L, C) ↦ ↥C`) and backward via
`Chm.toAbsConLat` (`Γ ↦ (Exterior Γ, absolutelyConnectedSet (Exterior Γ))`). -/
noncomputable def absConLatIsoEquivChmIso :
    Quotient AbsConLat.isoSetoid.{u} ≃ Quotient Chm.isoSetoid.{u} where
  toFun := Quotient.map AbsConLat.toChm fun _ _ ⟨e⟩ ↦ ⟨AbsConLat.orderIsoToChm e⟩
  invFun := Quotient.map Chm.toAbsConLat fun _ _ ⟨e⟩ ↦ ⟨Exterior.orderIsoOfOrderIso e⟩
  left_inv := Quotient.ind fun A ↦ Quotient.sound ⟨A.exteriorToChmOrderIso⟩
  right_inv := Quotient.ind fun Γ ↦ Quotient.sound ⟨Γ.toAbsConLatToChmOrderIso⟩

@[simp] lemma absConLatIsoEquivChmIso_mk (A : AbsConLat.{u}) :
    absConLatIsoEquivChmIso (Quotient.mk AbsConLat.isoSetoid A) =
      Quotient.mk Chm.isoSetoid A.toChm := rfl

@[simp] lemma absConLatIsoEquivChmIso_symm_mk (Γ : Chm.{u}) :
    absConLatIsoEquivChmIso.symm (Quotient.mk Chm.isoSetoid Γ) =
      Quotient.mk AbsConLat.isoSetoid Γ.toAbsConLat := rfl

end IsomorphismCorrespondence

/-! ### 8. Universal Connectivity via Absolute Connectivity Lattices (Unlabeled L897) -/

section UniversalConnectivity
universe u

/-- When `f ⊣ g` is a Galois connection between posets `L'` and `L` such that every `a ∈ A` is
Galois closed (`g (f a) = a`) and `C = f '' A`, `f` and `g` restrict to mutually inverse order
isomorphisms `↥A ≃o ↥C`. -/
def orderIsoOfGaloisClosedImage {L' L : Type*} [PartialOrder L'] [PartialOrder L]
    {A : Set L'} {C : Set L} {f : L' → L} {g : L → L'} (hgc : GaloisConnection f g)
    (hclosed : ∀ a ∈ A, g (f a) = a) (hC : C = f '' A) :
    ↥A ≃o ↥C where
  toFun a := ⟨f a.1, hC ▸ Set.mem_image_of_mem f a.2⟩
  invFun c := ⟨g c.1, by
    have hc_mem : c.1 ∈ f '' A := hC ▸ c.2
    obtain ⟨a, haA, hfa⟩ := hc_mem
    rw [← hfa, hclosed a haA]
    exact haA⟩
  left_inv a := Subtype.ext (hclosed a.1 a.2)
  right_inv c := Subtype.ext (by
    dsimp only
    have hc_mem : c.1 ∈ f '' A := hC ▸ c.2
    obtain ⟨a, haA, hfa⟩ := hc_mem
    rw [← hfa, hclosed a haA])
  map_rel_iff' := by
    intro a₁ a₂
    change f a₁.1 ≤ f a₂.1 ↔ a₁.1 ≤ a₂.1
    rw [hgc a₁.1 (f a₂.1), hclosed a₂.1 a₂.2]

@[simp] lemma coe_orderIsoOfGaloisClosedImage_apply {L' L : Type*} [PartialOrder L']
    [PartialOrder L] {A : Set L'} {C : Set L} {f : L' → L} {g : L → L'}
    (hgc : GaloisConnection f g) (hclosed : ∀ a ∈ A, g (f a) = a) (hC : C = f '' A) (a : ↥A) :
    (orderIsoOfGaloisClosedImage hgc hclosed hC a : L) = f (a : L') := rfl

@[simp] lemma coe_orderIsoOfGaloisClosedImage_symm_apply {L' L : Type*} [PartialOrder L']
    [PartialOrder L] {A : Set L'} {C : Set L} {f : L' → L} {g : L → L'}
    (hgc : GaloisConnection f g) (hclosed : ∀ a ∈ A, g (f a) = a) (hC : C = f '' A) (c : ↥C) :
    ((orderIsoOfGaloisClosedImage hgc hclosed hC).symm c : L') = g (c : L) := rfl

/-- Universal characterization of connectivities: a subset `C` of a complete lattice `L`
(`Type u`) is a connectivity in `L` if and only if there exist a complete lattice `L' : Type u`
whose absolutely connected elements form an absolute connectivity in `L'` and a Galois connection
`f ⊣ g` between `L'` and `L` under which every absolutely connected element of `L'` is Galois
closed and `C` is the image under `f` of `absolutelyConnectedSet L'`. -/
theorem isConnectivity_iff_exists_isAbsoluteConnectivity_galoisConnection
    {L : Type u} [CompleteLattice L] {C : Set L} :
    IsConnectivity C ↔
      ∃ (L' : Type u) (_ : CompleteLattice L') (f : L' → L) (g : L → L'),
        IsAbsoluteConnectivity (absolutelyConnectedSet L') ∧
          GaloisConnection f g ∧
          (∀ a ∈ absolutelyConnectedSet L', g (f a) = a) ∧
          C = f '' absolutelyConnectedSet L' := by
  refine ⟨fun hC ↦ ?_, ?_⟩
  · have hchm : IsChainmail ↥C := hC.isChainmail
    refine ⟨Exterior ↥C, instCompleteLatticeExterior, connAdjLeft C, connAdjRight hC,
      exterior_isAbsoluteConnectivity ↥C, hC.galoisConnection, ?_, ?_⟩
    · intro a ha
      rw [absolutelyConnectedSet_exterior_eq_range_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      exact connAdjRight_connAdjLeft_singleton hC c
    · rw [absolutelyConnectedSet_exterior_eq_range_singleton]
      ext x
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, connAdjLeft_singleton]
      exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨c, hc⟩ ↦ hc ▸ c.2⟩
  · rintro ⟨L', instL', f, g, habs, hgc, hclosed, hC_eq⟩
    let e := orderIsoOfGaloisClosedImage hgc hclosed hC_eq
    rw [isConnectivity_iff, isSubchainmail_iff_forall_isMail_exists]
    intro M hM
    obtain ⟨⟨m₀, hm₀⟩, b, hb⟩ := isMail_iff.mp hM
    let M' : Set ↥(absolutelyConnectedSet L') := e.symm '' M
    have hM'_mail : IsMail M' := isMail_iff.mpr
      ⟨⟨e.symm m₀, m₀, hm₀, rfl⟩, e.symm b, by
        rintro _ ⟨m, hm, rfl⟩
        exact e.symm.monotone (hb m hm)⟩
    obtain ⟨a', ha'A, ha'_lub⟩ :=
      isSubchainmail_iff_forall_isMail_exists.mp habs.isConnectivity hM'_mail
    have hfe : ∀ m : ↥C, f (e.symm m : L') = (m : L) := fun m ↦
      congrArg Subtype.val (e.apply_symm_apply m)
    have himg : f '' ((↑) '' M' : Set L') = ((↑) '' M : Set L) := by
      ext y
      simp only [M', Set.mem_image, exists_exists_and_eq_and, hfe]
    refine ⟨f a', hC_eq ▸ ⟨a', ha'A, rfl⟩, ?_⟩
    rw [← himg]
    exact hgc.isLUB_l_image ha'_lub

end UniversalConnectivity

end Papers.arxiv_2501_19226
