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

public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2501_19226.GeneralConnectivity
public import Papers.arxiv_2501_19226.TypicalConnectivity

import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Preconnectivity, Antichain, Open-Set, and Singleton-Complement Examples

Concrete examples and separation witnesses for preconnectivities that are not connectivities,
antichain connectivities, open-set topologies as kernel connectivities, and singleton-complement
connectivities, formalizing standalone examples `\label{exaN}`, and `\label{exaM}` of Section 3
of *What is connectivity?* by Jean F. Du Plessis,
Zurab Janelidze, and Bernardus A. Wessels (`arXiv:2501.19226`, lines 530–643) inside
`namespace Papers.arxiv_2501_19226` under standard Lean axioms.

## Main declarations

- **Hollow-node preconnectivity in `SixElemPreconnLattice`:** `isCl2_hollowSet`,
  `hollowSet_exists_isLUB_of_nonempty`, `instIsChainmailHollowSet`, `isPreconnectivity_hollowSet`,
  `not_isSubchainmail_hollowSet`, `not_isConnectivity_hollowSet`.
- **Rectangular subsets of the unit square `[0, 1] × [0, 1]`:** `UnitSquare`, `unitSquareRect`,
  `unitSquareRectangles`, `unitSquareRectangles_exists_isLUB_of_nonempty`,
  `instIsChainmailUnitSquareRectangles`, `isPreconnectivity_unitSquareRectangles`,
  `not_isSubchainmail_unitSquareRectangles`, `not_isConnectivity_unitSquareRectangles`,
  `isCs2_unitSquareRectangles`, `isCl2_unitSquareRectangles`.
- **Antichain connectivities:** `isSubchainmail_of_isAntichain`, `isConnectivity_of_isAntichain`,
  `not_isCl0_of_subset_ne_bot`, `isConnectivity_of_subset_ne_bot_of_isAntichain`,
  `finThreeSharedZeroPair`, `isConnectivity_finThreeSharedZeroPair`,
  `not_isCl1_finThreeSharedZeroPair`, `not_isTypicalConnectivity_finThreeSharedZeroPair`.
- **Open-set topologies as kernel connectivities:** `openSets`, `isKernelConnectivity_openSets`,
  `isCl0_openSets`, `isCl1_openSets`, `connComponents_openSets`, `connKernel_openSets`,
  `isCl2_openSets_iff_discreteTopology`, `not_isCl2_openSets_real`.
- **Singleton-complement connectivities:** `exaMConn`, `isConnectivity_exaMConn`,
  `not_isCl0_exaMConn`, `not_isCl1_exaMConn_iff`, `connComponents_exaMConn`.

## Source correspondence

From `main.tex` (`arXiv:2501.19226`, Section 3, lines 530–643):
- `\label{exaN}` (lines 530–547): `isCl2_hollowSet`, `instIsChainmailHollowSet`,
  `isPreconnectivity_hollowSet`, `not_isSubchainmail_hollowSet`, `not_isConnectivity_hollowSet`.
- `\label{exaO}` (lines 549–551): `UnitSquare`, `unitSquareRectangles`,
  `unitSquareRectangles_exists_isLUB_of_nonempty`, `isPreconnectivity_unitSquareRectangles`,
  `not_isConnectivity_unitSquareRectangles`, `isCl2_unitSquareRectangles`.
- `\label{exaV}` (lines 556–558): `isConnectivity_of_isAntichain`,
  `isConnectivity_of_subset_ne_bot_of_isAntichain`, `isConnectivity_finThreeSharedZeroPair`,
  `not_isTypicalConnectivity_finThreeSharedZeroPair`.
- `\label{exaI}` (lines 606–608): `openSets`, `isKernelConnectivity_openSets`, `isCl0_openSets`,
  `isCl1_openSets`, `connKernel_openSets`, `isCl2_openSets_iff_discreteTopology`,
  `not_isCl2_openSets_real`.
- `\label{exaM}` (lines 641–643): `exaMConn`, `isConnectivity_exaMConn`, `not_isCl0_exaMConn`,
  `not_isCl1_exaMConn_iff`, `connComponents_exaMConn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

open scoped Papers.arxiv_2501_19226

/-! ### 1. Hollow-Node Preconnectivity in the Six-Element Lattice -/

section HollowNodePreconnectivity

/-- The hollow-node subset `{n2, n3, n4, n6}` of `SixElemPreconnLattice` satisfies `(CL2)`. -/
theorem isCl2_hollowSet : IsCl2 SixElemPreconnLattice.hollowSet := by
  rw [isCl2_iff]
  intro a
  have ha : a ∈ sigmaSpan SixElemPreconnLattice.hollowSet := by
    rw [sigmaSpan_hollowSet]; exact Set.mem_univ a
  exact mem_sigmaSpan_iff.mp ha

/-- Every nonempty subset of `↥SixElemPreconnLattice.hollowSet` admits a least upper bound in
`↥SixElemPreconnLattice.hollowSet`. -/
theorem hollowSet_exists_isLUB_of_nonempty
    {M : Set ↥SixElemPreconnLattice.hollowSet} (hne : M.Nonempty) :
    ∃ a : ↥SixElemPreconnLattice.hollowSet, IsLUB M a := by
  classical
  let e2 : ↥SixElemPreconnLattice.hollowSet := ⟨.n2, by simp⟩
  let e3 : ↥SixElemPreconnLattice.hollowSet := ⟨.n3, by simp⟩
  let e4 : ↥SixElemPreconnLattice.hollowSet := ⟨.n4, by simp⟩
  let e6 : ↥SixElemPreconnLattice.hollowSet := ⟨.n6, by simp⟩
  have hmem_cases : ∀ x : ↥SixElemPreconnLattice.hollowSet,
      x = e2 ∨ x = e3 ∨ x = e4 ∨ x = e6 := fun ⟨x, hx⟩ ↦ by
    rcases SixElemPreconnLattice.mem_hollowSet_iff.mp hx with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]
  by_cases h6 : e6 ∈ M
  · refine ⟨e6, fun x _ ↦ ?_, fun _ hb ↦ hb h6⟩
    rcases hmem_cases x with rfl | rfl | rfl | rfl <;> decide
  by_cases h3 : e3 ∈ M
  · by_cases h4 : e4 ∈ M
    · refine ⟨e6, fun x _ ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hmem_cases x with rfl | rfl | rfl | rfl <;> decide
      · have hb3 : e3 ≤ b := hb h3
        have hb4 : e4 ≤ b := hb h4
        rcases hmem_cases b with rfl | rfl | rfl | rfl <;> revert hb3 hb4 <;> decide
    · refine ⟨e3, fun x hx ↦ ?_, fun _ hb ↦ hb h3⟩
      rcases hmem_cases x with rfl | rfl | rfl | rfl
      exacts [by decide, le_rfl, absurd hx h4, absurd hx h6]
  · by_cases h4 : e4 ∈ M
    · refine ⟨e4, fun x hx ↦ ?_, fun _ hb ↦ hb h4⟩
      rcases hmem_cases x with rfl | rfl | rfl | rfl
      exacts [by decide, absurd hx h3, le_rfl, absurd hx h6]
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀_eq : x₀ = e2 := by
        rcases hmem_cases x₀ with rfl | rfl | rfl | rfl
        exacts [rfl, absurd hx₀ h3, absurd hx₀ h4, absurd hx₀ h6]
      refine ⟨e2, fun x hx ↦ ?_, fun _ hb ↦ hb (hx₀_eq ▸ hx₀)⟩
      rcases hmem_cases x with rfl | rfl | rfl | rfl
      exacts [le_rfl, absurd hx h3, absurd hx h4, absurd hx h6]

/-- Chainmail instance on `↥SixElemPreconnLattice.hollowSet`. -/
scoped instance instIsChainmailHollowSet : IsChainmail ↥SixElemPreconnLattice.hollowSet where
  exists_isLUB_of_isMailConnected _ hM := hollowSet_exists_isLUB_of_nonempty hM.1

/-- `SixElemPreconnLattice.hollowSet` is a preconnectivity in `SixElemPreconnLattice`. -/
theorem isPreconnectivity_hollowSet : IsPreconnectivity SixElemPreconnLattice.hollowSet :=
  isPreconnectivity_iff.mpr instIsChainmailHollowSet

/-- `SixElemPreconnLattice.hollowSet` is not a subchainmail of `SixElemPreconnLattice`, since
`{.n3, .n4}` is bounded below by `.n2` yet its supremum in `SixElemPreconnLattice` is `.n5`. -/
theorem not_isSubchainmail_hollowSet : ¬ IsSubchainmail SixElemPreconnLattice.hollowSet := by
  intro hsub
  let e2 : ↥SixElemPreconnLattice.hollowSet := ⟨.n2, by simp⟩
  let e3 : ↥SixElemPreconnLattice.hollowSet := ⟨.n3, by simp⟩
  let e4 : ↥SixElemPreconnLattice.hollowSet := ⟨.n4, by simp⟩
  have hmail : IsMail ({e3, e4} : Set ↥SixElemPreconnLattice.hollowSet) := by
    refine isMail_pair_iff.mpr ⟨e2, ?_, ?_⟩ <;> decide
  obtain ⟨a, ha_mem, ha_lub⟩ := isSubchainmail_iff_forall_isMail_exists.mp hsub hmail
  have h3a : SixElemPreconnLattice.n3 ≤ a := ha_lub.1 ⟨e3, Or.inl rfl, rfl⟩
  have h4a : SixElemPreconnLattice.n4 ≤ a := ha_lub.1 ⟨e4, Or.inr rfl, rfl⟩
  have ha5 : a ≤ SixElemPreconnLattice.n5 := ha_lub.2 (by
    rintro _ ⟨x, rfl | hx4, rfl⟩
    · decide
    · cases Set.mem_singleton_iff.mp hx4; decide)
  have ha_eq : a = .n5 := by cases a <;> revert h3a h4a ha5 <;> decide
  exact absurd (ha_eq ▸ ha_mem) (by simp)

/-- `SixElemPreconnLattice.hollowSet` is not a connectivity in `SixElemPreconnLattice`. -/
theorem not_isConnectivity_hollowSet : ¬ IsConnectivity SixElemPreconnLattice.hollowSet :=
  fun h ↦ not_isSubchainmail_hollowSet (isConnectivity_iff.mp h)

end HollowNodePreconnectivity

/-! ### 2. Rectangular Subsets of the Unit Square -/

section UnitSquareRectangles

/-- Canonical carrier for the closed unit square `[0, 1] × [0, 1]` in `ℝ × ℝ`. -/
def UnitSquare : Type := ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

/-- Axis-aligned closed rectangle `[a, b] × [c, d]` viewed as a subset of `UnitSquare`. -/
def unitSquareRect (a b c d : ℝ) : Set UnitSquare :=
  Subtype.val ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d)
lemma unitSquareRect_def (a b c d : ℝ) :
    unitSquareRect a b c d = Subtype.val ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) := rfl
@[simp, grind =] lemma mem_unitSquareRect_iff {a b c d : ℝ} {p : UnitSquare} :
    p ∈ unitSquareRect a b c d ↔ a ≤ p.1.1 ∧ p.1.1 ≤ b ∧ c ≤ p.1.2 ∧ p.1.2 ≤ d :=
  ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩

/-- When `0 ≤ a`, `b ≤ 1`, `0 ≤ c`, and `d ≤ 1`, the ambient image of `unitSquareRect a b c d` in
`ℝ × ℝ` is `Set.Icc a b ×ˢ Set.Icc c d`. -/
@[simp] lemma image_val_unitSquareRect {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 1) :
    Subtype.val '' unitSquareRect a b c d = Set.Icc a b ×ˢ Set.Icc c d := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨p, hp, hpeq⟩
    obtain ⟨h1, h2, h3, h4⟩ := mem_unitSquareRect_iff.mp hp
    have hx : p.1.1 = x := congrArg Prod.fst hpeq
    have hy : p.1.2 = y := congrArg Prod.snd hpeq
    exact ⟨⟨hx ▸ h1, hx ▸ h2⟩, ⟨hy ▸ h3, hy ▸ h4⟩⟩
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact ⟨⟨(x, y), ⟨⟨ha.trans hx1, hx2.trans hb⟩, ⟨hc.trans hy1, hy2.trans hd⟩⟩⟩,
      mem_unitSquareRect_iff.mpr ⟨hx1, hx2, hy1, hy2⟩, rfl⟩

/-- The family of all axis-aligned closed rectangles `[a, b] × [c, d]` inside `UnitSquare` with
`0 ≤ a ≤ b ≤ 1` and `0 ≤ c ≤ d ≤ 1`. -/
def unitSquareRectangles : Set (Set UnitSquare) :=
  {R : Set UnitSquare | ∃ a b c d : ℝ,
    0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧ R = unitSquareRect a b c d}
lemma unitSquareRectangles_def :
    unitSquareRectangles = {R : Set UnitSquare | ∃ a b c d : ℝ,
      0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧ R = unitSquareRect a b c d} := rfl
@[simp, grind =] lemma mem_unitSquareRectangles_iff {R : Set UnitSquare} :
    R ∈ unitSquareRectangles ↔ ∃ a b c d : ℝ,
      0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧ R = unitSquareRect a b c d := Iff.rfl

/-- Characterization of `unitSquareRectangles` by ambient images in `ℝ × ℝ`. -/
theorem mem_unitSquareRectangles_iff_image {R : Set UnitSquare} :
    R ∈ unitSquareRectangles ↔ ∃ a b c d : ℝ,
      0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧
        Subtype.val '' R = Set.Icc a b ×ˢ Set.Icc c d := by
  rw [mem_unitSquareRectangles_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, rfl⟩
    exact ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, image_val_unitSquareRect ha hb hc hd⟩
  · rintro ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, himg⟩
    refine ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, ?_⟩
    apply Set.image_injective.mpr Subtype.val_injective
    rw [himg, image_val_unitSquareRect ha hb hc hd]

private lemma nonempty_of_mem_unitSquareRectangles {R : Set UnitSquare}
    (hR : R ∈ unitSquareRectangles) : R.Nonempty := by
  obtain ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, rfl⟩ := hR
  exact ⟨⟨(a, c), ⟨⟨ha, hab.trans hb⟩, ⟨hc, hcd.trans hd⟩⟩⟩,
    mem_unitSquareRect_iff.mpr ⟨le_rfl, hab, le_rfl, hcd⟩⟩

/-- Every nonempty subset of `↥unitSquareRectangles` possesses a least upper bound in
`↥unitSquareRectangles`, given by the bounding rectangle of the union of its members. -/
theorem unitSquareRectangles_exists_isLUB_of_nonempty
    {M : Set ↥unitSquareRectangles} (hne : M.Nonempty) :
    ∃ R : ↥unitSquareRectangles, IsLUB M R := by
  obtain ⟨R₀, hR₀M⟩ := hne
  obtain ⟨p₀, hp₀⟩ := nonempty_of_mem_unitSquareRectangles R₀.2
  let U : Set UnitSquare := ⋃ R ∈ M, (R : Set UnitSquare)
  have hp₀U : p₀ ∈ U := Set.mem_iUnion₂.mpr ⟨R₀, hR₀M, hp₀⟩
  let X₁ : Set ℝ := (fun p : UnitSquare ↦ p.1.1) '' U
  let X₂ : Set ℝ := (fun p : UnitSquare ↦ p.1.2) '' U
  have hX₁_ne : X₁.Nonempty := ⟨p₀.1.1, p₀, hp₀U, rfl⟩
  have hX₂_ne : X₂.Nonempty := ⟨p₀.1.2, p₀, hp₀U, rfl⟩
  have hX₁_low : BddBelow X₁ := ⟨0, by rintro _ ⟨p, -, rfl⟩; exact p.2.1.1⟩
  have hX₁_up : BddAbove X₁ := ⟨1, by rintro _ ⟨p, -, rfl⟩; exact p.2.1.2⟩
  have hX₂_low : BddBelow X₂ := ⟨0, by rintro _ ⟨p, -, rfl⟩; exact p.2.2.1⟩
  have hX₂_up : BddAbove X₂ := ⟨1, by rintro _ ⟨p, -, rfl⟩; exact p.2.2.2⟩
  have ha0 : 0 ≤ sInf X₁ := le_csInf hX₁_ne (by rintro _ ⟨p, -, rfl⟩; exact p.2.1.1)
  have hab : sInf X₁ ≤ sSup X₁ :=
    (csInf_le hX₁_low ⟨p₀, hp₀U, rfl⟩).trans (le_csSup hX₁_up ⟨p₀, hp₀U, rfl⟩)
  have hb1 : sSup X₁ ≤ 1 := csSup_le hX₁_ne (by rintro _ ⟨p, -, rfl⟩; exact p.2.1.2)
  have hc0 : 0 ≤ sInf X₂ := le_csInf hX₂_ne (by rintro _ ⟨p, -, rfl⟩; exact p.2.2.1)
  have hcd : sInf X₂ ≤ sSup X₂ :=
    (csInf_le hX₂_low ⟨p₀, hp₀U, rfl⟩).trans (le_csSup hX₂_up ⟨p₀, hp₀U, rfl⟩)
  have hd1 : sSup X₂ ≤ 1 := csSup_le hX₂_ne (by rintro _ ⟨p, -, rfl⟩; exact p.2.2.2)
  have hB_mem : unitSquareRect (sInf X₁) (sSup X₁) (sInf X₂) (sSup X₂) ∈ unitSquareRectangles :=
    ⟨sInf X₁, sSup X₁, sInf X₂, sSup X₂, ha0, hab, hb1, hc0, hcd, hd1, rfl⟩
  refine ⟨⟨unitSquareRect (sInf X₁) (sSup X₁) (sInf X₂) (sSup X₂), hB_mem⟩,
    fun R hRM p hp ↦ ?_, fun T hT p hp ↦ ?_⟩
  · have hpU : p ∈ U := Set.mem_iUnion₂.mpr ⟨R, hRM, hp⟩
    exact mem_unitSquareRect_iff.mpr
      ⟨csInf_le hX₁_low ⟨p, hpU, rfl⟩, le_csSup hX₁_up ⟨p, hpU, rfl⟩,
       csInf_le hX₂_low ⟨p, hpU, rfl⟩, le_csSup hX₂_up ⟨p, hpU, rfl⟩⟩
  · obtain ⟨a', b', c', d', -, -, -, -, -, -, hTeq⟩ := T.2
    have hUT : ∀ q ∈ U, q ∈ unitSquareRect a' b' c' d' := fun q hq ↦ by
      obtain ⟨R, hRM, hqR⟩ := Set.mem_iUnion₂.mp hq
      exact hTeq ▸ hT hRM hqR
    have ha' : a' ≤ sInf X₁ := le_csInf hX₁_ne (by
      rintro _ ⟨q, hqU, rfl⟩; exact (mem_unitSquareRect_iff.mp (hUT q hqU)).1)
    have hb' : sSup X₁ ≤ b' := csSup_le hX₁_ne (by
      rintro _ ⟨q, hqU, rfl⟩; exact (mem_unitSquareRect_iff.mp (hUT q hqU)).2.1)
    have hc' : c' ≤ sInf X₂ := le_csInf hX₂_ne (by
      rintro _ ⟨q, hqU, rfl⟩; exact (mem_unitSquareRect_iff.mp (hUT q hqU)).2.2.1)
    have hd' : sSup X₂ ≤ d' := csSup_le hX₂_ne (by
      rintro _ ⟨q, hqU, rfl⟩; exact (mem_unitSquareRect_iff.mp (hUT q hqU)).2.2.2)
    obtain ⟨h1, h2, h3, h4⟩ := mem_unitSquareRect_iff.mp hp
    rw [show (T : Set UnitSquare) = unitSquareRect a' b' c' d' from hTeq]
    exact mem_unitSquareRect_iff.mpr ⟨ha'.trans h1, h2.trans hb', hc'.trans h3, h4.trans hd'⟩

/-- Chainmail instance on `↥unitSquareRectangles`. -/
scoped instance instIsChainmailUnitSquareRectangles : IsChainmail ↥unitSquareRectangles where
  exists_isLUB_of_isMailConnected _ hM := unitSquareRectangles_exists_isLUB_of_nonempty hM.1

/-- `unitSquareRectangles` is a preconnectivity in `Set UnitSquare`. -/
theorem isPreconnectivity_unitSquareRectangles : IsPreconnectivity unitSquareRectangles :=
  isPreconnectivity_iff.mpr instIsChainmailUnitSquareRectangles

/-- `unitSquareRectangles` is not a subchainmail of `Set UnitSquare`, witnessed by the two
overlapping squares `[0, 1/2] × [0, 1/2]` and `[1/2, 1] × [1/2, 1]` meeting at `(1/2, 1/2)`. -/
theorem not_isSubchainmail_unitSquareRectangles : ¬ IsSubchainmail unitSquareRectangles := by
  intro hsub
  have h0half : (0 : ℝ) ≤ 1 / 2 := div_nonneg zero_le_one zero_le_two
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := div_le_one_of_le₀ one_le_two zero_le_two
  let r₁ : ↥unitSquareRectangles := ⟨unitSquareRect 0 (1 / 2) 0 (1 / 2),
    0, 1 / 2, 0, 1 / 2, le_rfl, h0half, hhalf1, le_rfl, h0half, hhalf1, rfl⟩
  let r₂ : ↥unitSquareRectangles := ⟨unitSquareRect (1 / 2) 1 (1 / 2) 1,
    1 / 2, 1, 1 / 2, 1, h0half, hhalf1, le_rfl, h0half, hhalf1, le_rfl, rfl⟩
  let r₀ : ↥unitSquareRectangles := ⟨unitSquareRect (1 / 2) (1 / 2) (1 / 2) (1 / 2),
    1 / 2, 1 / 2, 1 / 2, 1 / 2, h0half, le_rfl, hhalf1, h0half, le_rfl, hhalf1, rfl⟩
  have hmail : IsMail ({r₁, r₂} : Set ↥unitSquareRectangles) := by
    refine isMail_pair_iff.mpr ⟨r₀, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := mem_unitSquareRect_iff.mp hp
      exact mem_unitSquareRect_iff.mpr ⟨h0half.trans h1, h2, h0half.trans h3, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := mem_unitSquareRect_iff.mp hp
      exact mem_unitSquareRect_iff.mpr ⟨h1, h2.trans hhalf1, h3, h4.trans hhalf1⟩
  obtain ⟨U, hU_rect, hU_lub⟩ := isSubchainmail_iff_forall_isMail_exists.mp hsub hmail
  have hU_eq : U = (r₁ : Set UnitSquare) ∪ (r₂ : Set UnitSquare) := by
    refine hU_lub.unique ⟨?_, fun B hB ↦ Set.union_subset
      (hB ⟨r₁, Or.inl rfl, rfl⟩) (hB ⟨r₂, Or.inr rfl, rfl⟩)⟩
    rintro _ ⟨r, rfl | hr₂, rfl⟩
    · exact Set.subset_union_left
    · cases Set.mem_singleton_iff.mp hr₂; exact Set.subset_union_right
  obtain ⟨a, b, c, d, -, -, -, -, -, -, hU_form⟩ := hU_rect
  let p00 : UnitSquare := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  let p11 : UnitSquare := ⟨(1, 1), ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩⟩
  let p01 : UnitSquare := ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩⟩
  have hp00 : p00 ∈ unitSquareRect a b c d := by
    rw [← hU_form, hU_eq]
    exact Or.inl (mem_unitSquareRect_iff.mpr ⟨le_rfl, h0half, le_rfl, h0half⟩)
  have hp11 : p11 ∈ unitSquareRect a b c d := by
    rw [← hU_form, hU_eq]
    exact Or.inr (mem_unitSquareRect_iff.mpr ⟨hhalf1, le_rfl, hhalf1, le_rfl⟩)
  have hp01 : p01 ∈ (r₁ : Set UnitSquare) ∪ (r₂ : Set UnitSquare) := by
    rw [← hU_eq, hU_form]
    exact mem_unitSquareRect_iff.mpr
      ⟨(mem_unitSquareRect_iff.mp hp00).1,
       zero_le_one.trans (mem_unitSquareRect_iff.mp hp11).2.1,
       (mem_unitSquareRect_iff.mp hp00).2.2.1.trans zero_le_one,
       (mem_unitSquareRect_iff.mp hp11).2.2.2⟩
  rcases hp01 with hp01_l | hp01_r
  · exact not_le.mpr (half_lt_self zero_lt_one) (mem_unitSquareRect_iff.mp hp01_l).2.2.2
  · exact not_le.mpr (div_pos one_pos two_pos) (mem_unitSquareRect_iff.mp hp01_r).1

/-- `unitSquareRectangles` is not a connectivity in `Set UnitSquare`. -/
theorem not_isConnectivity_unitSquareRectangles : ¬ IsConnectivity unitSquareRectangles :=
  fun h ↦ not_isSubchainmail_unitSquareRectangles (isConnectivity_iff.mp h)

/-- Every singleton `{p}` in `UnitSquare` is the degenerate rectangle
`[p.1.1, p.1.1] × [p.1.2, p.1.2]`, so `(CS2)` holds for `unitSquareRectangles`. -/
theorem isCs2_unitSquareRectangles : IsCs2 unitSquareRectangles := by
  rw [isCs2_iff]
  intro p
  refine ⟨p.1.1, p.1.1, p.1.2, p.1.2, p.2.1.1, le_rfl, p.2.1.2, p.2.2.1, le_rfl, p.2.2.2, ?_⟩
  ext q
  simp only [Set.mem_singleton_iff, mem_unitSquareRect_iff]
  exact ⟨fun h ↦ by subst h; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ Subtype.ext (Prod.ext (le_antisymm h2 h1) (le_antisymm h4 h3))⟩

/-- `unitSquareRectangles` satisfies `(CL2)` in `Set UnitSquare`. -/
theorem isCl2_unitSquareRectangles : IsCl2 unitSquareRectangles :=
  isCl2_set_iff_isCs2.mpr isCs2_unitSquareRectangles

end UnitSquareRectangles

/-! ### 3. Antichain Connectivities -/

section AntichainConnectivities

/-- Every antichain in a poset `P` is a subchainmail of `P`, since every mail in an antichain is a
singleton. -/
theorem isSubchainmail_of_isAntichain {P : Type*} [PartialOrder P] {C : Set P}
    (hC : IsAntichain (· ≤ ·) C) : IsSubchainmail C := by
  rw [isSubchainmail_iff_forall_isMail_exists]
  intro M hM
  obtain ⟨⟨m₀, hm₀⟩, q, hq⟩ := isMail_iff.mp hM
  have hM_eq : ((↑) '' M : Set P) = {(q : P)} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨m, hm, rfl⟩
      exact (hC.eq q.2 m.2 (hq m hm)).symm
    · have hm₀q : m₀ = q := Subtype.ext (hC.eq q.2 m₀.2 (hq m₀ hm₀)).symm
      exact ⟨q, hm₀q ▸ hm₀, hx.symm⟩
  exact ⟨q.1, q.2, hM_eq ▸ isLUB_singleton⟩

/-- Every antichain in a complete lattice `L` is a connectivity in `L`. -/
theorem isConnectivity_of_isAntichain {L : Type*} [CompleteLattice L] {C : Set L}
    (hC : IsAntichain (· ≤ ·) C) : IsConnectivity C :=
  isConnectivity_iff.mpr (isSubchainmail_of_isAntichain hC)

/-- Any subset `C` of non-bottom elements in a complete lattice fails `(CL0)`. -/
theorem not_isCl0_of_subset_ne_bot {L : Type*} [CompleteLattice L] {C : Set L}
    (hbot : C ⊆ {x : L | x ≠ ⊥}) : ¬ IsCl0 C :=
  fun h0 ↦ hbot (isCl0_iff.mp h0) rfl

/-- In any complete lattice `L`, an antichain `C ⊆ {x : L | x ≠ ⊥}` is a connectivity failing
`(CL0)`. -/
theorem isConnectivity_of_subset_ne_bot_of_isAntichain {L : Type*} [CompleteLattice L] {C : Set L}
    (hbot : C ⊆ {x : L | x ≠ ⊥}) (hC : IsAntichain (· ≤ ·) C) :
    IsConnectivity C ∧ ¬ IsCl0 C :=
  ⟨isConnectivity_of_isAntichain hC, not_isCl0_of_subset_ne_bot hbot⟩

/-- Two-element antichain `{{0, 1}, {0, 2}}` in `Set (Fin 3)` witnessing an antichain connectivity
in `{S | S ≠ ⊥}` that is not a typical connectivity. -/
def finThreeSharedZeroPair : Set (Set (Fin 3)) := {{0, 1}, {0, 2}}
lemma finThreeSharedZeroPair_def :
    finThreeSharedZeroPair = ({{0, 1}, {0, 2}} : Set (Set (Fin 3))) := rfl
@[simp, grind =] lemma mem_finThreeSharedZeroPair_iff {S : Set (Fin 3)} :
    S ∈ finThreeSharedZeroPair ↔ S = {0, 1} ∨ S = {0, 2} := by
  simp [finThreeSharedZeroPair_def]

/-- Every member of `finThreeSharedZeroPair` is non-bottom (`≠ ∅`). -/
theorem finThreeSharedZeroPair_subset_ne_bot :
    finThreeSharedZeroPair ⊆ {S : Set (Fin 3) | S ≠ ⊥} := by
  intro S hS
  rcases mem_finThreeSharedZeroPair_iff.mp hS with rfl | rfl <;>
    exact (Set.insert_nonempty _ _).ne_empty

/-- `finThreeSharedZeroPair` is an antichain under subset inclusion. -/
theorem isAntichain_finThreeSharedZeroPair : IsAntichain (· ≤ ·) finThreeSharedZeroPair := by
  intro S hS T hT hne hle
  rcases mem_finThreeSharedZeroPair_iff.mp hS with rfl | rfl <;>
    rcases mem_finThreeSharedZeroPair_iff.mp hT with rfl | rfl
  · exact hne rfl
  · have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := hle (by simp)
    revert h1; decide
  · have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hle (by simp)
    revert h2; decide
  · exact hne rfl

/-- `finThreeSharedZeroPair` is a connectivity in `Set (Fin 3)`. -/
theorem isConnectivity_finThreeSharedZeroPair : IsConnectivity finThreeSharedZeroPair :=
  isConnectivity_of_isAntichain isAntichain_finThreeSharedZeroPair

/-- `finThreeSharedZeroPair` fails `(CL1)`, since `{0, 1}` and `{0, 2}` contain `{0} ≠ ∅` yet
their union is not in `finThreeSharedZeroPair`. -/
theorem not_isCl1_finThreeSharedZeroPair : ¬ IsCl1 finThreeSharedZeroPair := by
  intro hcl1
  have hcs1 : IsCs1 finThreeSharedZeroPair := isCl1_set_iff.mp hcl1
  have hinter : (⋂₀ finThreeSharedZeroPair).Nonempty := by
    refine ⟨0, Set.mem_sInter.mpr fun S hS ↦ ?_⟩
    rcases mem_finThreeSharedZeroPair_iff.mp hS with rfl | rfl <;> simp
  have hunion : ⋃₀ finThreeSharedZeroPair ∈ finThreeSharedZeroPair :=
    isCs1_iff.mp hcs1 Set.Subset.rfl ⟨{0, 1}, Or.inl rfl⟩ hinter
  have h1 : (1 : Fin 3) ∈ ⋃₀ finThreeSharedZeroPair :=
    Set.mem_sUnion.mpr ⟨{0, 1}, Or.inl rfl, by simp⟩
  have h2 : (2 : Fin 3) ∈ ⋃₀ finThreeSharedZeroPair :=
    Set.mem_sUnion.mpr ⟨{0, 2}, Or.inr (Set.mem_singleton _), by simp⟩
  rcases mem_finThreeSharedZeroPair_iff.mp hunion with h_eq | h_eq
  · rw [h_eq] at h2; revert h2; decide
  · rw [h_eq] at h1; revert h1; decide

/-- `finThreeSharedZeroPair` is not a typical connectivity in `Set (Fin 3)`. -/
theorem not_isTypicalConnectivity_finThreeSharedZeroPair :
    ¬ IsTypicalConnectivity finThreeSharedZeroPair :=
  fun h ↦ not_isCl1_finThreeSharedZeroPair (isTypicalConnectivity_iff.mp h).1

end AntichainConnectivities

/-! ### 4. Open-Set Topologies as Kernel Connectivities -/

section OpenSetKernelConnectivity

/-- The family `{U : Set X | IsOpen U}` of open subsets of a topological space `X`. -/
def openSets (X : Type*) [TopologicalSpace X] : Set (Set X) := {U : Set X | IsOpen U}
lemma openSets_def (X : Type*) [TopologicalSpace X] : openSets X = {U : Set X | IsOpen U} := rfl
@[simp, grind =] lemma mem_openSets_iff {X : Type*} [TopologicalSpace X] {U : Set X} :
    U ∈ openSets X ↔ IsOpen U := Iff.rfl

/-- For every topological space `X`, `openSets X` is a kernel connectivity in `Set X`. -/
theorem isKernelConnectivity_openSets (X : Type*) [TopologicalSpace X] :
    IsKernelConnectivity (openSets X) := by
  rw [isKernelConnectivity_iff_forall_sSup_mem]
  intro S hS
  rw [Set.sSup_eq_sUnion, mem_openSets_iff]
  exact isOpen_sUnion fun U hU ↦ hS hU

/-- Condition `(CL0)` holds for `openSets X` (`∅` is open). -/
theorem isCl0_openSets (X : Type*) [TopologicalSpace X] : IsCl0 (openSets X) :=
  (isKernelConnectivity_iff.mp (isKernelConnectivity_openSets X)).2

/-- Condition `(CL1)` holds for `openSets X`. -/
theorem isCl1_openSets (X : Type*) [TopologicalSpace X] : IsCl1 (openSets X) :=
  (isKernelConnectivity_openSets X).isCl1

/-- The `openSets X`-components of `S : Set X` consist solely of `{interior S}`. -/
theorem connComponents_openSets (X : Type*) [TopologicalSpace X] (S : Set X) :
    connComponents (openSets X) S = {interior S} := by
  rw [(isKernelConnectivity_openSets X).connComponents_eq_singleton S]
  have heq : sSup (openSets X ∩ Set.Iic S) = interior S := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [Set.sSup_eq_sUnion]
      exact Set.sUnion_subset fun U ⟨hU_open, hUS⟩ ↦ interior_maximal hUS hU_open
    · exact le_sSup ⟨isOpen_interior, interior_subset⟩
  rw [heq]

/-- For every `S : Set X`, the `openSets X`-kernel of `S` is `interior S`. -/
theorem connKernel_openSets (X : Type*) [TopologicalSpace X] (S : Set X) :
    connKernel (openSets X) S = interior S := by
  rw [connKernel_def, connComponents_openSets, sSup_singleton]

/-- `openSets X` satisfies `(CL2)` if and only if `X` carries the discrete topology. -/
theorem isCl2_openSets_iff_discreteTopology (X : Type*) [TopologicalSpace X] :
    IsCl2 (openSets X) ↔ DiscreteTopology X := by
  rw [isCl2_set_iff_isCs2, isCs2_iff, discreteTopology_iff_forall_isOpen]
  refine ⟨fun h U ↦ ?_, fun h x ↦ h {x}⟩
  have hU : U = ⋃ x ∈ U, ({x} : Set X) := by ext; simp
  rw [hU]
  exact isOpen_biUnion fun x _ ↦ h x

/-- On `ℝ`, `openSets ℝ` fails `(CL2)` because `ℝ` is not discrete. -/
theorem not_isCl2_openSets_real : ¬ IsCl2 (openSets ℝ) := by
  rw [isCl2_openSets_iff_discreteTopology]
  intro hdisc
  have : DiscreteTopology ℝ := hdisc
  have hsub : Subsingleton ℝ := subsingleton_of_preconnected_totallyDisconnected
  exact zero_ne_one (hsub.elim (0 : ℝ) 1)

end OpenSetKernelConnectivity

/-! ### 5. Singleton-Complement Connectivities -/

section SingletonComplementConnectivities
variable {X : Type*}

/-- Given `Y : Set X`, the family `{C : Set X | ∃ a ∈ Yᶜ, C \ Y = {a}}` of subsets whose relative
complement outside `Y` is a singleton. -/
def exaMConn (Y : Set X) : Set (Set X) := {C : Set X | ∃ a ∈ Yᶜ, C \ Y = {a}}
lemma exaMConn_def (Y : Set X) : exaMConn Y = {C : Set X | ∃ a ∈ Yᶜ, C \ Y = {a}} := rfl
@[simp, grind =] lemma mem_exaMConn_iff {Y C : Set X} :
    C ∈ exaMConn Y ↔ ∃ a ∈ Yᶜ, C \ Y = {a} := Iff.rfl

/-- `C ∈ exaMConn Y` iff `C \ Y` is a singleton `{a}` (`a ∈ Yᶜ` is automatic). -/
lemma mem_exaMConn_iff_exists_singleton {Y C : Set X} :
    C ∈ exaMConn Y ↔ ∃ a : X, C \ Y = {a} :=
  ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩,
   fun ⟨a, ha⟩ ↦ ⟨a, (ha ▸ Set.mem_singleton a : a ∈ C \ Y).2, ha⟩⟩

/-- For any `Y : Set X`, `exaMConn Y` is a connectivity in `Set X`. -/
theorem isConnectivity_exaMConn (Y : Set X) : IsConnectivity (exaMConn Y) := by
  rw [isConnectivity_iff, isSubchainmail_iff_forall_isMail_exists]
  intro M hM
  obtain ⟨⟨m₀, hm₀⟩, q, hq⟩ := isMail_iff.mp hM
  obtain ⟨a, haY, hqa⟩ := q.2
  have hm_diff : ∀ m ∈ M, (m : Set X) \ Y = {a} := fun m hm ↦ by
    obtain ⟨b, _, hmb⟩ := m.2
    have hab : a ∈ ({b} : Set X) :=
      hmb ▸ Set.sdiff_subset_sdiff_left (hq m hm) (hqa ▸ Set.mem_singleton a)
    exact (Set.mem_singleton_iff.mp hab) ▸ hmb
  let Z : Set (Set X) := (↑) '' M
  refine ⟨⋃₀ Z, ⟨a, haY, Set.Subset.antisymm ?_ ?_⟩, isLUB_sSup Z⟩
  · rintro x ⟨⟨C, ⟨m, hm, rfl⟩, hxC⟩, hxY⟩
    exact (hm_diff m hm) ▸ ⟨hxC, hxY⟩
  · refine Set.singleton_subset_iff.mpr ?_
    have ha_m₀ : a ∈ (m₀ : Set X) \ Y := (hm_diff m₀ hm₀) ▸ Set.mem_singleton a
    exact ⟨⟨m₀.1, ⟨m₀, hm₀, rfl⟩, ha_m₀.1⟩, ha_m₀.2⟩

/-- Condition `(CL0)` always fails for `exaMConn Y`, since `∅ \ Y = ∅`. -/
theorem not_isCl0_exaMConn (Y : Set X) : ¬ IsCl0 (exaMConn Y) := by
  rw [isCl0_iff, mem_exaMConn_iff]
  rintro ⟨a, _, ha⟩
  exact Set.notMem_empty a (ha.symm ▸ Set.mem_singleton a : a ∈ (∅ : Set X) \ Y).1

/-- Condition `(CL1)` fails for `exaMConn Y` if and only if `Y` is nonempty and `Yᶜ` contains at
least two distinct elements. -/
theorem not_isCl1_exaMConn_iff (Y : Set X) :
    ¬ IsCl1 (exaMConn Y) ↔ Y.Nonempty ∧ ∃ a₁ ∈ Yᶜ, ∃ a₂ ∈ Yᶜ, a₁ ≠ a₂ := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra hcond
    apply hnot
    rw [isCl1_set_iff, isCs1_iff]
    intro Z hZ ⟨C₀, hC₀⟩ ⟨x, hx⟩
    by_cases hY : Y.Nonempty
    · have hsubsing : ∀ a₁ ∈ Yᶜ, ∀ a₂ ∈ Yᶜ, a₁ = a₂ := fun a₁ ha₁ a₂ ha₂ ↦ by
        by_contra hne; exact hcond ⟨hY, a₁, ha₁, a₂, ha₂, hne⟩
      obtain ⟨a₀, ha₀Y, hC₀_diff⟩ := hZ hC₀
      have h_all : ∀ C ∈ Z, C \ Y = {a₀} := fun C hCZ ↦ by
        obtain ⟨a, haY, hC_diff⟩ := hZ hCZ
        exact (hsubsing a haY a₀ ha₀Y) ▸ hC_diff
      refine ⟨a₀, ha₀Y, Set.Subset.antisymm ?_ ?_⟩
      · rintro z ⟨⟨C, hCZ, hzC⟩, hzY⟩
        exact (h_all C hCZ) ▸ ⟨hzC, hzY⟩
      · refine Set.singleton_subset_iff.mpr ?_
        have ha₀_C₀ : a₀ ∈ C₀ \ Y := hC₀_diff ▸ Set.mem_singleton a₀
        exact ⟨⟨C₀, hC₀, ha₀_C₀.1⟩, ha₀_C₀.2⟩
    · have hY_emp : Y = ∅ := Set.not_nonempty_iff_eq_empty.mp hY
      subst hY_emp
      have h_all : ∀ C ∈ Z, C = {x} := fun C hCZ ↦ by
        obtain ⟨a, _, hC_diff⟩ := hZ hCZ
        rw [Set.sdiff_empty] at hC_diff
        have hxa : x = a := Set.mem_singleton_iff.mp (hC_diff ▸ Set.mem_sInter.mp hx C hCZ)
        exact hxa ▸ hC_diff
      refine ⟨x, fun h : x ∈ (∅ : Set X) ↦ h, ?_⟩
      rw [Set.sdiff_empty]
      refine Set.Subset.antisymm ?_
        (Set.singleton_subset_iff.mpr ⟨C₀, hC₀, (h_all C₀ hC₀) ▸ Set.mem_singleton x⟩)
      rintro z ⟨C, hCZ, hzC⟩
      exact (h_all C hCZ) ▸ hzC
  · rintro ⟨⟨y, hyY⟩, a₁, ha₁, a₂, ha₂, hne⟩ hcl1
    have hcs1 := isCl1_set_iff.mp hcl1
    let C₁ : Set X := insert a₁ Y
    let C₂ : Set X := insert a₂ Y
    have hC₁ : C₁ ∈ exaMConn Y := ⟨a₁, ha₁, Set.ext fun z ↦
      ⟨fun ⟨hz, hnotY⟩ ↦ hz.resolve_right hnotY,
       fun hz ↦ by cases Set.mem_singleton_iff.mp hz; exact ⟨Or.inl rfl, ha₁⟩⟩⟩
    have hC₂ : C₂ ∈ exaMConn Y := ⟨a₂, ha₂, Set.ext fun z ↦
      ⟨fun ⟨hz, hnotY⟩ ↦ hz.resolve_right hnotY,
       fun hz ↦ by cases Set.mem_singleton_iff.mp hz; exact ⟨Or.inl rfl, ha₂⟩⟩⟩
    have hsub : ({C₁, C₂} : Set (Set X)) ⊆ exaMConn Y := by
      rintro _ (rfl | h)
      · exact hC₁
      · exact (Set.mem_singleton_iff.mp h) ▸ hC₂
    have hinter : (⋂₀ ({C₁, C₂} : Set (Set X))).Nonempty := by
      rw [Set.sInter_pair]; exact ⟨y, Or.inr hyY, Or.inr hyY⟩
    obtain ⟨b, _, hb⟩ := isCs1_iff.mp hcs1 hsub ⟨C₁, Or.inl rfl⟩ hinter
    rw [Set.sUnion_pair] at hb
    have ha₁_b : a₁ = b := Set.mem_singleton_iff.mp (hb ▸ ⟨Or.inl (Or.inl rfl), ha₁⟩)
    have ha₂_b : a₂ = b := Set.mem_singleton_iff.mp (hb ▸ ⟨Or.inr (Or.inl rfl), ha₂⟩)
    exact hne (ha₁_b.trans ha₂_b.symm)

/-- Explicit formula for the `exaMConn Y`-components of any subset `A : Set X`:
`connComponents (exaMConn Y) A = {insert a (A ∩ Y) | a ∈ A ∩ Yᶜ}`. -/
theorem connComponents_exaMConn (Y A : Set X) :
    connComponents (exaMConn Y) A = (fun a ↦ insert a (A ∩ Y)) '' (A ∩ Yᶜ) := by
  have hmem_insert : ∀ {a : X}, a ∈ A ∩ Yᶜ →
      insert a (A ∩ Y) ∈ exaMConn Y ∧ insert a (A ∩ Y) ⊆ A := fun {a} ⟨haA, haY⟩ ↦ by
    refine ⟨⟨a, haY, Set.ext fun z ↦ ?_⟩, Set.insert_subset haA Set.inter_subset_left⟩
    exact ⟨fun ⟨hz, hzY⟩ ↦ hz.resolve_right fun h ↦ hzY h.2,
      fun hz ↦ by cases Set.mem_singleton_iff.mp hz; exact ⟨Or.inl rfl, haY⟩⟩
  ext C
  simp only [mem_connComponents_iff, Set.mem_image]
  refine ⟨fun hC ↦ ?_, ?_⟩
  · obtain ⟨⟨a, haY, hC_diff⟩, hCA⟩ := hC.prop
    have haC : a ∈ C := (hC_diff ▸ Set.mem_singleton a : a ∈ C \ Y).1
    have haAY : a ∈ A ∩ Yᶜ := ⟨hCA haC, haY⟩
    have hsub : C ⊆ insert a (A ∩ Y) := fun z hzC ↦ by
      by_cases hzY : z ∈ Y
      · exact Or.inr ⟨hCA hzC, hzY⟩
      · exact Or.inl (Set.mem_singleton_iff.mp (hC_diff ▸ ⟨hzC, hzY⟩))
    have hsup : insert a (A ∩ Y) ⊆ C := hC.le_of_ge (hmem_insert haAY) hsub
    exact ⟨a, haAY, (Set.Subset.antisymm hsub hsup).symm⟩
  · rintro ⟨a, haAY, rfl⟩
    refine ⟨hmem_insert haAY, fun D ⟨⟨b, _, hD_diff⟩, hDA⟩ hle z hzD ↦ ?_⟩
    by_cases hzY : z ∈ Y
    · exact Or.inr ⟨hDA hzD, hzY⟩
    · have hab : a = b := Set.mem_singleton_iff.mp
        (hD_diff ▸ ⟨hle (Set.mem_insert a _), haAY.2⟩)
      have hzb : z = b := Set.mem_singleton_iff.mp (hD_diff ▸ ⟨hzD, hzY⟩)
      exact Or.inl (hzb.trans hab.symm)

end SingletonComplementConnectivities

end Papers.arxiv_2501_19226
