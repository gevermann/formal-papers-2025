module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Koutsoutis, Kilian Krause, Chun-Hung
   Liu, Mirza Redzic, Torsten Ueckerdt, "On the Relation Between Treewidth, Tree-Independence
   Number, and Tree-Chromatic Number of Graphs", arXiv:2504.19751,
   https://arxiv.org/abs/2504.19751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.TreeParameters

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

/-!
# Upper Bounds on Treewidth and Tree-Treewidth in Terms of `treeIndepNum` and `treeChromaticNum`

This module formalizes the introductory positive observations, upper bounds, and open question
from Section 1 (Introduction) of *On the Relation Between Treewidth, Tree-Independence Number,
and Tree-Chromatic Number of Graphs* (`arXiv:2504.19751`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_19751.DallardMilanicStorgelQuestion` (with `_def` and `_iff`): the
  universe-polymorphic question of whether every nonempty finite simple graph `G` satisfies
  `G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum`.
* Introductory bounds (`treewidth + 1 ≤ indepNum * treeChromaticNum` and
  `treewidth + 1 ≤ treeIndepNum * chromaticNumber.toNat`, together with `[Nonempty V]`-free `- 1`
  versions, equality specializations `indepNum = treeIndepNum` and
  `chromaticNumber = treeChromaticNum`, and positive instances for finite perfect and chordal
  graphs).
* `Papers.arxiv_2504_19751.treewidth_add_one_le_treeIndepNum_sq_mul_treeChromaticNum` and
  `Papers.arxiv_2504_19751.treewidth_le_treeIndepNum_sq_mul_treeChromaticNum_sub_one`:
  the quadratic upper bound `G.treewidth + 1 ≤ G.treeIndepNum ^ 2 * G.treeChromaticNum`.
* `Papers.arxiv_2504_19751.treeTreewidth_add_one_le_treeIndepNum_mul_treeChromaticNum` and
  `Papers.arxiv_2504_19751.treeTreewidth_le_treeIndepNum_mul_treeChromaticNum_sub_one`:
  the linear tree-treewidth bound `G.treeTreewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum`,
  together with `cliqueNum_le_treeTreewidth_add_one`, `IsChordal.treeIndepNum_eq_one`, and
  tightness for finite chordal graphs.

## Source correspondence

* `\label{que:main-question}` (`main.tex:186-188`) — `DallardMilanicStorgelQuestion`,
  `dallardMilanicStorgelQuestion_def`, `dallardMilanicStorgelQuestion_iff`.
* Introductory remarks (`main.tex:190-192`) —
  `treewidth_add_one_le_indepNum_mul_treeChromaticNum`,
  `treewidth_add_one_le_treeIndepNum_mul_chromaticNum`,
  `IsPerfect.treewidth_add_one_le_treeIndepNum_mul_treeChromaticNum`,
  `IsChordal.treewidth_add_one_le_treeIndepNum_mul_treeChromaticNum`.
* `\label{prop:alpha2chi}` (`main.tex:224-227`) —
  `treewidth_add_one_le_treeIndepNum_sq_mul_treeChromaticNum`,
  `treewidth_le_treeIndepNum_sq_mul_treeChromaticNum_sub_one`.
* `\label{prop:treetw-intro}` (`main.tex:246-256`) —
  `treeTreewidth_add_one_le_treeIndepNum_mul_treeChromaticNum`,
  `treeTreewidth_le_treeIndepNum_mul_treeChromaticNum_sub_one`,
  `IsChordal.treeTreewidth_add_one_eq_treeIndepNum_mul_treeChromaticNum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19751

open SimpleGraph

section Helpers

private lemma indepNum_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).indepNum ≤ G.indepNum := by
  obtain ⟨t, ht⟩ := (G.induce s).exists_isNIndepSet_indepNum
  have hind :
      G.IsIndepSet ((t.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
    rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
    exact ht.isIndepSet ha hb (fun hab ↦ hne (congrArg Subtype.val hab)) hadj
  have hle := hind.card_le_indepNum
  rw [Finset.card_map, ht.card_eq] at hle
  exact hle

end Helpers

/-! ### 1. The Dallard–Milanič–Štorgel Question -/

section MainQuestion

/-- The Dallard–Milanič–Štorgel question asking whether every nonempty finite simple graph `G`
satisfies `G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum`. -/
def DallardMilanicStorgelQuestion.{u} : Prop :=
  ∀ {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V),
    G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum

/-- Definitional expansion of `DallardMilanicStorgelQuestion`. -/
lemma dallardMilanicStorgelQuestion_def.{u} :
    DallardMilanicStorgelQuestion.{u} =
      ∀ {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V),
        G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum := by
  unfold DallardMilanicStorgelQuestion; rfl

/-- Characterization of `DallardMilanicStorgelQuestion`. -/
@[simp, grind =]
lemma dallardMilanicStorgelQuestion_iff.{u} :
    DallardMilanicStorgelQuestion.{u} ↔
      ∀ {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V),
        G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum := by
  rw [dallardMilanicStorgelQuestion_def]

end MainQuestion

/-! ### 2. Introductory Upper Bounds and Positive Cases -/

section IntroRemarks

/-- For every finite simple graph `G`,
`G.treewidth ≤ G.indepNum * G.treeChromaticNum - 1`. -/
theorem treewidth_le_indepNum_mul_treeChromaticNum_sub_one {V : Type*} [Finite V]
    (G : SimpleGraph V) : G.treewidth ≤ G.indepNum * G.treeChromaticNum - 1 := by
  obtain ⟨n, T, X, hTD, hcol⟩ :=
    hasTreeChromaticNumLe_iff.mp G.hasTreeChromaticNumLe_treeChromaticNum
  refine treewidth_le_iff.mpr ⟨n, T, X, hTD, fun t ↦ ⟨Set.toFinite _, ?_⟩⟩
  have hcard : Nat.card (X t) ≤ G.treeChromaticNum * (G.induce (X t)).indepNum :=
    (hcol t).natCard_le_mul_indepNum
  have hind : (G.induce (X t)).indepNum ≤ G.indepNum := indepNum_induce_le G (X t)
  rw [← Nat.card_coe_set_eq]
  have hle : Nat.card (X t) ≤ G.indepNum * G.treeChromaticNum := by
    calc Nat.card (X t)
        ≤ G.treeChromaticNum * (G.induce (X t)).indepNum := hcard
      _ ≤ G.treeChromaticNum * G.indepNum := Nat.mul_le_mul_left _ hind
      _ = G.indepNum * G.treeChromaticNum := Nat.mul_comm _ _
  omega

/-- For every nonempty finite simple graph `G`,
`G.treewidth + 1 ≤ G.indepNum * G.treeChromaticNum`. -/
theorem treewidth_add_one_le_indepNum_mul_treeChromaticNum {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : G.treewidth + 1 ≤ G.indepNum * G.treeChromaticNum := by
  have hα : 1 ≤ G.indepNum := G.treeIndepNum_pos.trans G.treeIndepNum_le_indepNum
  have hχ : 1 ≤ G.treeChromaticNum := G.one_le_treeChromaticNum
  have hpos : 1 ≤ G.indepNum * G.treeChromaticNum := Nat.mul_pos hα hχ
  have hsub := treewidth_le_indepNum_mul_treeChromaticNum_sub_one G
  omega

/-- For every finite simple graph `G`,
`G.treewidth ≤ G.treeIndepNum * G.chromaticNumber.toNat - 1`. -/
theorem treewidth_le_treeIndepNum_mul_chromaticNum_sub_one {V : Type*} [Finite V]
    (G : SimpleGraph V) : G.treewidth ≤ G.treeIndepNum * G.chromaticNumber.toNat - 1 := by
  obtain ⟨n, T, X, hTD, hind⟩ :=
    hasTreeIndepNumLe_iff_indepNum.mp G.hasTreeIndepNumLe_treeIndepNum
  have hcolG : G.Colorable G.chromaticNumber.toNat := G.colorable_chromaticNumber_of_fintype
  refine treewidth_le_iff.mpr ⟨n, T, X, hTD, fun t ↦ ⟨Set.toFinite _, ?_⟩⟩
  have hcol_t : (G.induce (X t)).Colorable G.chromaticNumber.toNat :=
    hcolG.of_hom (Embedding.induce (X t)).toHom
  have hcard : Nat.card (X t) ≤ G.chromaticNumber.toNat * (G.induce (X t)).indepNum :=
    hcol_t.natCard_le_mul_indepNum
  rw [← Nat.card_coe_set_eq]
  have hle : Nat.card (X t) ≤ G.treeIndepNum * G.chromaticNumber.toNat := by
    calc Nat.card (X t)
        ≤ G.chromaticNumber.toNat * (G.induce (X t)).indepNum := hcard
      _ ≤ G.chromaticNumber.toNat * G.treeIndepNum := Nat.mul_le_mul_left _ (hind t)
      _ = G.treeIndepNum * G.chromaticNumber.toNat := Nat.mul_comm _ _
  omega

/-- For every nonempty finite simple graph `G`,
`G.treewidth + 1 ≤ G.treeIndepNum * G.chromaticNumber.toNat`. -/
theorem treewidth_add_one_le_treeIndepNum_mul_chromaticNum {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : G.treewidth + 1 ≤ G.treeIndepNum * G.chromaticNumber.toNat := by
  have hα : 1 ≤ G.treeIndepNum := G.treeIndepNum_pos
  have hχ : 1 ≤ G.chromaticNumber.toNat :=
    G.one_le_treeChromaticNum.trans G.treeChromaticNum_le_chromaticNumber_toNat
  have hpos : 1 ≤ G.treeIndepNum * G.chromaticNumber.toNat := Nat.mul_pos hα hχ
  have hsub := treewidth_le_treeIndepNum_mul_chromaticNum_sub_one G
  omega

/-- Any nonempty finite simple graph satisfying `G.indepNum = G.treeIndepNum` satisfies
`G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum`. -/
theorem treewidth_add_one_le_treeIndepNum_mul_treeChromaticNum_of_indepNum_eq
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (h : G.indepNum = G.treeIndepNum) :
    G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum := by
  rw [← h]
  exact treewidth_add_one_le_indepNum_mul_treeChromaticNum G

/-- Any nonempty finite simple graph satisfying `G.chromaticNumber = G.treeChromaticNum`
satisfies `G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum`. -/
theorem treewidth_add_one_le_treeIndepNum_mul_treeChromaticNum_of_chromaticNumber_eq
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (h : G.chromaticNumber = G.treeChromaticNum) :
    G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum := by
  have htoNat : G.chromaticNumber.toNat = G.treeChromaticNum := by simp [h]
  rw [← htoNat]
  exact treewidth_add_one_le_treeIndepNum_mul_chromaticNum G

/-- Any nonempty finite simple graph satisfying `G.chromaticNumber.toNat = G.treeChromaticNum`
satisfies `G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum`. -/
theorem treewidth_add_one_le_treeIndepNum_mul_treeChromaticNum_of_chromaticNumber_toNat_eq
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (h : G.chromaticNumber.toNat = G.treeChromaticNum) :
    G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum := by
  rw [← h]
  exact treewidth_add_one_le_treeIndepNum_mul_chromaticNum G

/-- Every finite perfect graph satisfies `G.chromaticNumber = G.cliqueNum`. -/
theorem IsPerfect.chromaticNumber_eq_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : G.chromaticNumber = G.cliqueNum := by
  have huniv := hG Set.finite_univ
  rwa [chromaticNumber_congr (induceUnivIso G), cliqueNum_congr (induceUnivIso G)] at huniv

/-- Every finite perfect graph satisfies `G.treeChromaticNum = G.cliqueNum`. -/
theorem IsPerfect.treeChromaticNum_eq_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : G.treeChromaticNum = G.cliqueNum := by
  refine le_antisymm ?_ G.cliqueNum_le_treeChromaticNum
  refine G.treeChromaticNum_le_chromaticNumber_toNat.trans ?_
  rw [IsPerfect.chromaticNumber_eq_cliqueNum hG, ENat.toNat_natCast]

/-- Every finite perfect graph satisfies `G.chromaticNumber = G.treeChromaticNum`. -/
theorem IsPerfect.chromaticNumber_eq_treeChromaticNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : G.chromaticNumber = G.treeChromaticNum :=
  (IsPerfect.chromaticNumber_eq_cliqueNum hG).trans
    (congrArg Nat.cast (IsPerfect.treeChromaticNum_eq_cliqueNum hG).symm)

/-- Every nonempty finite perfect graph satisfies
`G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum`. -/
theorem IsPerfect.treewidth_add_one_le_treeIndepNum_mul_treeChromaticNum
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsPerfect) :
    G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum :=
  treewidth_add_one_le_treeIndepNum_mul_treeChromaticNum_of_chromaticNumber_eq
    (IsPerfect.chromaticNumber_eq_treeChromaticNum hG)

/-- Every nonempty finite chordal graph satisfies
`G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum`. -/
theorem IsChordal.treewidth_add_one_le_treeIndepNum_mul_treeChromaticNum
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsChordal) :
    G.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum :=
  IsPerfect.treewidth_add_one_le_treeIndepNum_mul_treeChromaticNum hG.isPerfect

end IntroRemarks

/-! ### 3. Quadratic Upper Bound on Treewidth -/

section QuadraticBound

/-- Every nonempty finite simple graph `G` satisfies
`G.treewidth + 1 ≤ G.treeIndepNum ^ 2 * G.treeChromaticNum`. -/
theorem treewidth_add_one_le_treeIndepNum_sq_mul_treeChromaticNum
    {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.treewidth + 1 ≤ G.treeIndepNum ^ 2 * G.treeChromaticNum := by
  have hpos : 1 ≤ G.treeIndepNum * G.treeChromaticNum :=
    Nat.mul_pos G.treeIndepNum_pos G.one_le_treeChromaticNum
  have hpos2 : 1 ≤ G.treeIndepNum ^ 2 * G.treeChromaticNum :=
    Nat.mul_pos (Nat.pow_pos G.treeIndepNum_pos) G.one_le_treeChromaticNum
  suffices h : G.treewidth ≤ G.treeIndepNum ^ 2 * G.treeChromaticNum - 1 by omega
  obtain ⟨n, T, X, hTD, hind⟩ :=
    hasTreeIndepNumLe_iff_indepNum.mp G.hasTreeIndepNumLe_treeIndepNum
  refine treewidth_le_iff.mpr
    (hasTreewidthLe_iff.mpr ⟨n, T, X, hTD, fun t ↦ ⟨Set.toFinite _, ?_⟩⟩)
  let Ht := G.induce (X t)
  have hα : Ht.indepNum ≤ G.treeIndepNum := hind t
  have hχ : Ht.treeChromaticNum ≤ G.treeChromaticNum := G.treeChromaticNum_induce_le (X t)
  have htw : Ht.treewidth ≤ G.treeIndepNum * G.treeChromaticNum - 1 := by
    calc Ht.treewidth
        ≤ Ht.indepNum * Ht.treeChromaticNum - 1 :=
          treewidth_le_indepNum_mul_treeChromaticNum_sub_one Ht
      _ ≤ G.treeIndepNum * G.treeChromaticNum - 1 :=
          Nat.sub_le_sub_right (Nat.mul_le_mul hα hχ) 1
  have hcol : Ht.Colorable (G.treeIndepNum * G.treeChromaticNum) := by
    rw [← chromaticNumber_le_iff_colorable]
    have htw_le : Ht.treewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum := by omega
    calc Ht.chromaticNumber
        ≤ Ht.treewidth + 1 := Ht.chromaticNumber_le_treewidth_add_one
      _ ≤ (G.treeIndepNum * G.treeChromaticNum : ℕ) := by exact_mod_cast htw_le
  have hcard : Nat.card (X t) ≤ (G.treeIndepNum * G.treeChromaticNum) * Ht.indepNum :=
    hcol.natCard_le_mul_indepNum
  rw [← Nat.card_coe_set_eq]
  have hle : Nat.card (X t) ≤ G.treeIndepNum ^ 2 * G.treeChromaticNum := by
    calc Nat.card (X t)
        ≤ (G.treeIndepNum * G.treeChromaticNum) * Ht.indepNum := hcard
      _ ≤ (G.treeIndepNum * G.treeChromaticNum) * G.treeIndepNum := Nat.mul_le_mul_left _ hα
      _ = G.treeIndepNum ^ 2 * G.treeChromaticNum := by
        rw [Nat.mul_right_comm, ← sq]
  omega

/-- Every finite simple graph `G` satisfies
`G.treewidth ≤ G.treeIndepNum ^ 2 * G.treeChromaticNum - 1`. -/
theorem treewidth_le_treeIndepNum_sq_mul_treeChromaticNum_sub_one
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.treewidth ≤ G.treeIndepNum ^ 2 * G.treeChromaticNum - 1 := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have hle := G.treewidth_le_natCard_sub_one
    rw [Nat.card_of_isEmpty] at hle
    omega
  | inr _ =>
    have h := treewidth_add_one_le_treeIndepNum_sq_mul_treeChromaticNum G
    omega

end QuadraticBound

/-! ### 4. Tree-Treewidth Upper Bound and Chordal Tightness -/

section TreeTreewidthBound

/-- Every finite simple graph `G` satisfies
`G.treeTreewidth ≤ G.treeIndepNum * G.treeChromaticNum - 1`. -/
theorem treeTreewidth_le_treeIndepNum_mul_treeChromaticNum_sub_one
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.treeTreewidth ≤ G.treeIndepNum * G.treeChromaticNum - 1 := by
  obtain ⟨n, T, X, hTD, hind⟩ :=
    hasTreeIndepNumLe_iff_indepNum.mp G.hasTreeIndepNumLe_treeIndepNum
  refine treeTreewidth_le_iff.mpr (hasTreeTreewidthLe_iff.mpr
    ⟨n, T, X, hTD, fun t ↦ treewidth_le_iff.mp ?_⟩)
  let Ht := G.induce (X t)
  have hα : Ht.indepNum ≤ G.treeIndepNum := hind t
  have hχ : Ht.treeChromaticNum ≤ G.treeChromaticNum := G.treeChromaticNum_induce_le (X t)
  calc Ht.treewidth
      ≤ Ht.indepNum * Ht.treeChromaticNum - 1 :=
        treewidth_le_indepNum_mul_treeChromaticNum_sub_one Ht
    _ ≤ G.treeIndepNum * G.treeChromaticNum - 1 :=
        Nat.sub_le_sub_right (Nat.mul_le_mul hα hχ) 1

/-- Every nonempty finite simple graph `G` satisfies
`G.treeTreewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum`. -/
theorem treeTreewidth_add_one_le_treeIndepNum_mul_treeChromaticNum
    {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.treeTreewidth + 1 ≤ G.treeIndepNum * G.treeChromaticNum := by
  have hpos : 1 ≤ G.treeIndepNum * G.treeChromaticNum :=
    Nat.mul_pos G.treeIndepNum_pos G.one_le_treeChromaticNum
  have hsub := treeTreewidth_le_treeIndepNum_mul_treeChromaticNum_sub_one G
  omega

/-- Every finite simple graph `G` satisfies `G.cliqueNum ≤ G.treeTreewidth + 1`. -/
theorem cliqueNum_le_treeTreewidth_add_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ G.treeTreewidth + 1 := by
  have h := G.cliqueNum_sub_one_le_treeTreewidth
  omega

/-- Every finite chordal graph `G` satisfies `G.treeChromaticNum ≤ G.treeTreewidth + 1`. -/
theorem IsChordal.treeChromaticNum_le_treeTreewidth_add_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) : G.treeChromaticNum ≤ G.treeTreewidth + 1 := by
  rw [hG.treeChromaticNum_eq_cliqueNum]
  exact cliqueNum_le_treeTreewidth_add_one G

/-- Every nonempty finite chordal graph `G` satisfies `G.treeIndepNum = 1`. -/
theorem IsChordal.treeIndepNum_eq_one {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsChordal) : G.treeIndepNum = 1 :=
  le_antisymm hG.treeIndepNum_le_one G.treeIndepNum_pos

/-- Every nonempty finite chordal graph `G` satisfies `G.treeTreewidth + 1 = G.cliqueNum`. -/
theorem IsChordal.treeTreewidth_add_one_eq_cliqueNum {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsChordal) : G.treeTreewidth + 1 = G.cliqueNum := by
  have hlow : G.cliqueNum ≤ G.treeTreewidth + 1 := cliqueNum_le_treeTreewidth_add_one G
  have hup : G.treeTreewidth ≤ G.cliqueNum - 1 :=
    G.treeTreewidth_le_treewidth.trans_eq hG.treewidth_eq_cliqueNum_sub_one
  have hcl : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  omega

/-- Every nonempty finite chordal graph `G` attains equality
`G.treeTreewidth + 1 = G.treeIndepNum * G.treeChromaticNum`. -/
theorem IsChordal.treeTreewidth_add_one_eq_treeIndepNum_mul_treeChromaticNum
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsChordal) :
    G.treeTreewidth + 1 = G.treeIndepNum * G.treeChromaticNum := by
  rw [IsChordal.treeTreewidth_add_one_eq_cliqueNum hG, IsChordal.treeIndepNum_eq_one hG,
    one_mul, hG.treeChromaticNum_eq_cliqueNum]

end TreeTreewidthBound

end Papers.arxiv_2504_19751
