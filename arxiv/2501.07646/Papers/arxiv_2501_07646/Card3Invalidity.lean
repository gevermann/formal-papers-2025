module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2501_07646.SubpartitionModels

/-!
# Invalidity and Orientability of Card-3 Subpartition Candidates

Explicit compatible orientations, middle-link short-cycle girth upper bounds (`halfGirth ≤ 2`,
`halfGirth ≤ 3`, or `halfGirth ≤ 4`), horizontal triangle witnesses, and invalidity proofs
(`¬ P.IsValid`) for all twelve invalid card-`3` subpartition candidates on `Fin 4 × Fin 4` from
Section 4.1 of Manisha Garg and Igor Mineyev,
*"On zero-divisors and units in group rings of torsion-free CAT(0) groups"*,
`arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Three-cell `Fin 4 × Fin 4` orientation builder**: `mkThreeCellOrientationFin4`.
- **Children of `P_{11}`**: `orientationP111`..`orientationP114`, `isOrientable_subpartitionP111`..
  `isOrientable_subpartitionP114`, `halfGirth_middleLink_subpartitionP111`..
  `halfGirth_middleLink_subpartitionP114`, `satisfiesT2_subpartitionP114` (refuting the `main.tex`
  line 1478 claim that `P_{114}` violates $\mathsf{T}_2$), `not_isValid_subpartitionP111`..
  `not_isValid_subpartitionP114`.
- **Invalid children of `P_{12}`**: `orientationP121`, `orientationP122`, `orientationP124`,
  `orientationP126`, `isOrientable_subpartitionP121`, `isOrientable_subpartitionP122`,
  `isOrientable_subpartitionP124`, `isOrientable_subpartitionP126`,
  `not_isValid_subpartitionP121`, `not_isValid_subpartitionP122`, `not_isValid_subpartitionP124`,
  `not_isValid_subpartitionP126`.
- **Invalid children of `P_{13}`**: `orientationP131`..`orientationP134`,
  `isOrientable_subpartitionP131`..`isOrientable_subpartitionP134`,
  `halfGirth_middleLink_subpartitionP131`..`halfGirth_middleLink_subpartitionP134`,
  `not_isValid_subpartitionP131`..`not_isValid_subpartitionP134` (refuting the `tree.tex` line 89
  inclusion of `P_{133}` as valid).
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

section OrientBuilder

/-- Construct an orientation on a `3`-cell product substructure on `Fin 4 × Fin 4` from explicit
`cells` equality and boolean adjacency predicates. -/
def mkThreeCellOrientationFin4 {P : ProductSubstructure (Fin 4) (Fin 4)}
    {p₁ q₁ p₂ q₂ p₃ q₃ : Fin 4 × Fin 4}
    (hcells : P.cells = {{p₁, q₁}, {p₂, q₂}, {p₃, q₃}})
    (adjA adjB : Fin 4 → Fin 4 → Bool)
    (hp : p₁ ≠ q₁) (hq : p₂ ≠ q₂) (hr : p₃ ≠ q₃)
    (hantiA : ∀ x y : Fin 4, ¬ (adjA x y = true ∧ adjA y x = true))
    (hantiB : ∀ x y : Fin 4, ¬ (adjB x y = true ∧ adjB y x = true))
    (hsupA : ∀ x y : Fin 4, adjA x y = true ∨ adjA y x = true ↔
      (x = p₁.1 ∧ y = q₁.1) ∨ (x = q₁.1 ∧ y = p₁.1) ∨
      (x = p₂.1 ∧ y = q₂.1) ∨ (x = q₂.1 ∧ y = p₂.1) ∨
      (x = p₃.1 ∧ y = q₃.1) ∨ (x = q₃.1 ∧ y = p₃.1))
    (hsupB : ∀ x y : Fin 4, adjB x y = true ∨ adjB y x = true ↔
      (x = p₁.2 ∧ y = q₁.2) ∨ (x = q₁.2 ∧ y = p₁.2) ∨
      (x = p₂.2 ∧ y = q₂.2) ∨ (x = q₂.2 ∧ y = p₂.2) ∨
      (x = p₃.2 ∧ y = q₃.2) ∨ (x = q₃.2 ∧ y = p₃.2))
    (hc1 : (adjA p₁.1 q₁.1 = true ∧ adjB p₁.2 q₁.2 = true) ∨
      (adjA q₁.1 p₁.1 = true ∧ adjB q₁.2 p₁.2 = true))
    (hc2 : (adjA p₂.1 q₂.1 = true ∧ adjB p₂.2 q₂.2 = true) ∨
      (adjA q₂.1 p₂.1 = true ∧ adjB q₂.2 p₂.2 = true))
    (hc3 : (adjA p₃.1 q₃.1 = true ∧ adjB p₃.2 q₃.2 = true) ∨
      (adjA q₃.1 p₃.1 = true ∧ adjB q₃.2 p₃.2 = true)) :
    P.Orientation where
  horizA := ⟨fun x y ↦ adjA x y = true⟩
  horizB := ⟨fun x y ↦ adjB x y = true⟩
  isOrientationA := isOrientationOf_of_pairs hantiA fun x y ↦
    (hsupA x y).trans (undirHorizGraphA_threeCells_adj hcells hp hq hr x y).symm
  isOrientationB := isOrientationOf_of_pairs hantiB fun x y ↦
    (hsupB x y).trans (undirHorizGraphB_threeCells_adj hcells hp hq hr x y).symm
  compat C hC _ a a' b b' h1 h2 hne := by
    rw [hcells, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc1
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc1.symm
      · exact (hne (h1.trans h2.symm)).elim
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc2
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc2.symm
      · exact (hne (h1.trans h2.symm)).elim
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc3
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc3.symm
      · exact (hne (h1.trans h2.symm)).elim

@[simp, grind =] theorem horizA_adj_mkThreeCellOrientationFin4
    {P : ProductSubstructure (Fin 4) (Fin 4)} {p₁ q₁ p₂ q₂ p₃ q₃ : Fin 4 × Fin 4}
    (hcells : P.cells = {{p₁, q₁}, {p₂, q₂}, {p₃, q₃}}) (adjA adjB : Fin 4 → Fin 4 → Bool)
    (hp : p₁ ≠ q₁) (hq : p₂ ≠ q₂) (hr : p₃ ≠ q₃)
    (hantiA : ∀ x y : Fin 4, ¬ (adjA x y = true ∧ adjA y x = true))
    (hantiB : ∀ x y : Fin 4, ¬ (adjB x y = true ∧ adjB y x = true))
    (hsupA : ∀ x y : Fin 4, adjA x y = true ∨ adjA y x = true ↔
      (x = p₁.1 ∧ y = q₁.1) ∨ (x = q₁.1 ∧ y = p₁.1) ∨
      (x = p₂.1 ∧ y = q₂.1) ∨ (x = q₂.1 ∧ y = p₂.1) ∨
      (x = p₃.1 ∧ y = q₃.1) ∨ (x = q₃.1 ∧ y = p₃.1))
    (hsupB : ∀ x y : Fin 4, adjB x y = true ∨ adjB y x = true ↔
      (x = p₁.2 ∧ y = q₁.2) ∨ (x = q₁.2 ∧ y = p₁.2) ∨
      (x = p₂.2 ∧ y = q₂.2) ∨ (x = q₂.2 ∧ y = p₂.2) ∨
      (x = p₃.2 ∧ y = q₃.2) ∨ (x = q₃.2 ∧ y = p₃.2))
    (hc1 : (adjA p₁.1 q₁.1 = true ∧ adjB p₁.2 q₁.2 = true) ∨
      (adjA q₁.1 p₁.1 = true ∧ adjB q₁.2 p₁.2 = true))
    (hc2 : (adjA p₂.1 q₂.1 = true ∧ adjB p₂.2 q₂.2 = true) ∨
      (adjA q₂.1 p₂.1 = true ∧ adjB q₂.2 p₂.2 = true))
    (hc3 : (adjA p₃.1 q₃.1 = true ∧ adjB p₃.2 q₃.2 = true) ∨
      (adjA q₃.1 p₃.1 = true ∧ adjB q₃.2 p₃.2 = true)) (x y : Fin 4) :
    (mkThreeCellOrientationFin4 hcells adjA adjB hp hq hr hantiA hantiB hsupA hsupB
      hc1 hc2 hc3).horizA.Adj x y ↔ adjA x y = true := by
  rfl

@[simp, grind =] theorem horizB_adj_mkThreeCellOrientationFin4
    {P : ProductSubstructure (Fin 4) (Fin 4)} {p₁ q₁ p₂ q₂ p₃ q₃ : Fin 4 × Fin 4}
    (hcells : P.cells = {{p₁, q₁}, {p₂, q₂}, {p₃, q₃}}) (adjA adjB : Fin 4 → Fin 4 → Bool)
    (hp : p₁ ≠ q₁) (hq : p₂ ≠ q₂) (hr : p₃ ≠ q₃)
    (hantiA : ∀ x y : Fin 4, ¬ (adjA x y = true ∧ adjA y x = true))
    (hantiB : ∀ x y : Fin 4, ¬ (adjB x y = true ∧ adjB y x = true))
    (hsupA : ∀ x y : Fin 4, adjA x y = true ∨ adjA y x = true ↔
      (x = p₁.1 ∧ y = q₁.1) ∨ (x = q₁.1 ∧ y = p₁.1) ∨
      (x = p₂.1 ∧ y = q₂.1) ∨ (x = q₂.1 ∧ y = p₂.1) ∨
      (x = p₃.1 ∧ y = q₃.1) ∨ (x = q₃.1 ∧ y = p₃.1))
    (hsupB : ∀ x y : Fin 4, adjB x y = true ∨ adjB y x = true ↔
      (x = p₁.2 ∧ y = q₁.2) ∨ (x = q₁.2 ∧ y = p₁.2) ∨
      (x = p₂.2 ∧ y = q₂.2) ∨ (x = q₂.2 ∧ y = p₂.2) ∨
      (x = p₃.2 ∧ y = q₃.2) ∨ (x = q₃.2 ∧ y = p₃.2))
    (hc1 : (adjA p₁.1 q₁.1 = true ∧ adjB p₁.2 q₁.2 = true) ∨
      (adjA q₁.1 p₁.1 = true ∧ adjB q₁.2 p₁.2 = true))
    (hc2 : (adjA p₂.1 q₂.1 = true ∧ adjB p₂.2 q₂.2 = true) ∨
      (adjA q₂.1 p₂.1 = true ∧ adjB q₂.2 p₂.2 = true))
    (hc3 : (adjA p₃.1 q₃.1 = true ∧ adjB p₃.2 q₃.2 = true) ∨
      (adjA q₃.1 p₃.1 = true ∧ adjB q₃.2 p₃.2 = true)) (x y : Fin 4) :
    (mkThreeCellOrientationFin4 hcells adjA adjB hp hq hr hantiA hantiB hsupA hsupB
      hc1 hc2 hc3).horizB.Adj x y ↔ adjB x y = true := by
  rfl

end OrientBuilder

section InvalidP11Children

/-- Compatible orientation on `subpartitionP111` (`A`: `0 → 1`; `B`: `0 → 1, 1 → 2, 2 → 0`). -/
def orientationP111 : subpartitionP111.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP111
    (fun x y ↦ decide (x = 0 ∧ y = 1))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP111 : subpartitionP111.IsOrientable := ⟨orientationP111⟩

/-- Every orientation of `subpartitionP111` has middle-link half-girth at most `2`. -/
theorem halfGirth_middleLink_subpartitionP111 (O : subpartitionP111.Orientation) :
    halfGirth O.middleLink ≤ 2 := by
  rw [O.halfGirth_middleLink_eq orientationP111]
  have ha01 : orientationP111.horizA.Adj 0 1 := by simp [orientationP111]
  obtain ⟨_, hb0o, _, hb1i⟩ := orientationP111.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 0), (1, 1)}) (b := 0) (b' := 1)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  obtain ⟨_, hb1o, _, _⟩ := orientationP111.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 1), (1, 2)}) (b := 1) (b' := 2)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  obtain ⟨_, _, _, hb0i⟩ := orientationP111.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(1, 0), (0, 2)}) (b := 2) (b' := 0)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  refine halfGirth_le_two_of_bipartite_four_cycle (u₁ := Sum.inr 0) (u₂ := Sum.inr 1)
    (by decide) ?_
    ((orientationP111.middleLink_adj_inl_inr _ _).mpr hb0o)
    ((orientationP111.middleLink_adj_inl_inr _ _).mpr hb1o)
    ((orientationP111.middleLink_adj_inl_inr _ _).mpr hb0i)
    ((orientationP111.middleLink_adj_inl_inr _ _).mpr hb1i)
  exact fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2

/-- `subpartitionP111` is invalid (fails via a middle-link `4`-cycle). -/
theorem not_isValid_subpartitionP111 : ¬ subpartitionP111.IsValid :=
  not_isValid_of_halfGirth_le_two halfGirth_middleLink_subpartitionP111

/-- Compatible orientation on `subpartitionP112` (`A`: `0 → 1, 1 → 2`; `B`: `0 → 1, 1 → 2`). -/
def orientationP112 : subpartitionP112.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP112
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP112 : subpartitionP112.IsOrientable := ⟨orientationP112⟩

/-- Every orientation of `subpartitionP112` has middle-link half-girth at most `2`. -/
theorem halfGirth_middleLink_subpartitionP112 (O : subpartitionP112.Orientation) :
    halfGirth O.middleLink ≤ 2 := by
  rw [O.halfGirth_middleLink_eq orientationP112]
  have ha01 : orientationP112.horizA.Adj 0 1 := by simp [orientationP112]
  have hb01 : orientationP112.horizB.Adj 0 1 := by simp [orientationP112]
  have hcol : subpartitionP112.colorMap
      (Sum.inl ⟨s(0, 1), orientationP112.isOrientationA.adj_of_adj ha01⟩) =
      subpartitionP112.colorMap
        (Sum.inr ⟨s(0, 1), orientationP112.isOrientationB.adj_of_adj hb01⟩) :=
    ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP112)
      (C := {(0, 0), (1, 1)}) (by simp) (by decide) (by simp) (by simp) (by decide)
  obtain ⟨_, _, ha1i, hb1i⟩ := orientationP112.middleAdj_of_mem_twoCell_of_horizB_adj
    (C := {(0, 0), (1, 1)}) (a := 0) (a' := 1)
    (by simp) (by decide) (by simp) (by simp) (by decide) hb01
  obtain ⟨_, hb1o, _, _⟩ := orientationP112.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 1), (1, 2)}) (b := 1) (b' := 2)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  obtain ⟨ha1o, _, _, _⟩ := orientationP112.middleAdj_of_mem_twoCell_of_horizB_adj
    (C := {(1, 0), (2, 1)}) (a := 1) (a' := 2)
    (by simp) (by decide) (by simp) (by simp) (by decide) hb01
  rw [hcol] at hb1o
  refine halfGirth_le_two_of_bipartite_four_cycle (u₁ := Sum.inl 1) (u₂ := Sum.inr 1)
    (by decide) ?_
    ((orientationP112.middleLink_adj_inl_inr _ _).mpr ha1o)
    ((orientationP112.middleLink_adj_inl_inr _ _).mpr hb1o)
    ((orientationP112.middleLink_adj_inl_inr _ _).mpr ha1i)
    ((orientationP112.middleLink_adj_inl_inr _ _).mpr hb1i)
  exact fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2

/-- `subpartitionP112` is invalid (fails via a middle-link `4`-cycle). -/
theorem not_isValid_subpartitionP112 : ¬ subpartitionP112.IsValid :=
  not_isValid_of_halfGirth_le_two halfGirth_middleLink_subpartitionP112

/-- Compatible orientation on `subpartitionP113`
(`A`: `0 → 1, 1 → 2`; `B`: `0 → 1, 1 → 2, 0 → 2`). -/
def orientationP113 : subpartitionP113.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP113
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP113 : subpartitionP113.IsOrientable := ⟨orientationP113⟩

/-- Every orientation of `subpartitionP113` has middle-link half-girth at most `3`. -/
theorem halfGirth_middleLink_subpartitionP113 (O : subpartitionP113.Orientation) :
    halfGirth O.middleLink ≤ 3 := by
  rw [O.halfGirth_middleLink_eq orientationP113]
  have ha01 : orientationP113.horizA.Adj 0 1 := by simp [orientationP113]
  have ha12 : orientationP113.horizA.Adj 1 2 := by simp [orientationP113]
  obtain ⟨_, hb0o, ha1i, hb1i⟩ := orientationP113.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 0), (1, 1)}) (b := 0) (b' := 1)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  obtain ⟨_, hb1o, _, _⟩ := orientationP113.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 1), (1, 2)}) (b := 1) (b' := 2)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  obtain ⟨ha1o', hb0o', _, _⟩ := orientationP113.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(1, 0), (2, 2)}) (b := 0) (b' := 2)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha12
  refine halfGirth_le_three_of_bipartite_six_cycle
    (u₁ := Sum.inl 1) (u₂ := Sum.inr 1) (u₃ := Sum.inr 0)
    (by decide) (by decide) (by decide) ?_
    ((orientationP113.middleLink_adj_inl_inr _ _).mpr ha1i)
    ((orientationP113.middleLink_adj_inl_inr _ _).mpr hb1i)
    ((orientationP113.middleLink_adj_inl_inr _ _).mpr hb1o)
    ((orientationP113.middleLink_adj_inl_inr _ _).mpr hb0o)
    ((orientationP113.middleLink_adj_inl_inr _ _).mpr hb0o')
    ((orientationP113.middleLink_adj_inl_inr _ _).mpr ha1o')
  exact fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2

/-- `subpartitionP113` is invalid (triangle `0-1-2` in `undirHorizGraphB` and `halfGirth ≤ 3`). -/
theorem not_isValid_subpartitionP113 : ¬ subpartitionP113.IsValid := by
  have hB := undirHorizGraphB_threeCells_adj cells_subpartitionP113
    (by decide) (by decide) (by decide)
  exact not_isValid_of_triangleB_and_halfGirth_le
    ((hB 0 1).mpr (by decide)) ((hB 1 2).mpr (by decide)) ((hB 2 0).mpr (by decide))
    fun O ↦ (halfGirth_middleLink_subpartitionP113 O).trans (by exact_mod_cast (by decide : 3 ≤ 4))

/-- Compatible orientation on `subpartitionP114` (`A`: `0 → 1`; `B`: `0 → 1, 1 → 2, 3 → 0`). -/
def orientationP114 : subpartitionP114.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP114
    (fun x y ↦ decide (x = 0 ∧ y = 1))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 3 ∧ y = 0)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP114 : subpartitionP114.IsOrientable := ⟨orientationP114⟩

/-- `subpartitionP114` admits a fold-free orientation (`SatisfiesT2`), refuting the statement in
`main.tex` (line 1478) that `P_{114}` fails via an impossible blue edge at `b_1`. -/
theorem satisfiesT2_subpartitionP114 : subpartitionP114.SatisfiesT2 := by
  refine ⟨orientationP114, ?_, ?_, ?_, ?_⟩ <;>
    · intro x x₁ x₂ _ _ h₁ h₂ _
      simp only [orientationP114, horizA_adj_mkThreeCellOrientationFin4,
        horizB_adj_mkThreeCellOrientationFin4] at h₁ h₂
      clear * - h₁ h₂
      decide +revert

/-- Every orientation of `subpartitionP114` has middle-link half-girth at most `2`. -/
theorem halfGirth_middleLink_subpartitionP114 (O : subpartitionP114.Orientation) :
    halfGirth O.middleLink ≤ 2 := by
  rw [O.halfGirth_middleLink_eq orientationP114]
  have ha01 : orientationP114.horizA.Adj 0 1 := by simp [orientationP114]
  obtain ⟨_, hb0o, _, hb1i⟩ := orientationP114.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 0), (1, 1)}) (b := 0) (b' := 1)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  obtain ⟨_, hb1o, _, _⟩ := orientationP114.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 1), (1, 2)}) (b := 1) (b' := 2)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  obtain ⟨_, _, _, hb0i⟩ := orientationP114.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(1, 0), (0, 3)}) (b := 3) (b' := 0)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  refine halfGirth_le_two_of_bipartite_four_cycle (u₁ := Sum.inr 0) (u₂ := Sum.inr 1)
    (by decide) ?_
    ((orientationP114.middleLink_adj_inl_inr _ _).mpr hb0o)
    ((orientationP114.middleLink_adj_inl_inr _ _).mpr hb1o)
    ((orientationP114.middleLink_adj_inl_inr _ _).mpr hb0i)
    ((orientationP114.middleLink_adj_inl_inr _ _).mpr hb1i)
  exact fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2

/-- `subpartitionP114` is invalid (fails via a middle-link `4`-cycle despite satisfying `T_2`). -/
theorem not_isValid_subpartitionP114 : ¬ subpartitionP114.IsValid :=
  not_isValid_of_halfGirth_le_two halfGirth_middleLink_subpartitionP114

end InvalidP11Children

section InvalidP12Children

/-- Compatible orientation on `subpartitionP121`
(`A`: `0 → 1, 0 → 2`; `B`: `0 → 1, 1 → 2, 2 → 0`). -/
def orientationP121 : subpartitionP121.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP121
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2)))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP121 : subpartitionP121.IsOrientable := ⟨orientationP121⟩

/-- Every orientation of `subpartitionP121` has middle-link half-girth at most `3`. -/
theorem halfGirth_middleLink_subpartitionP121 (O : subpartitionP121.Orientation) :
    halfGirth O.middleLink ≤ 3 := by
  rw [O.halfGirth_middleLink_eq orientationP121]
  have ha01 : orientationP121.horizA.Adj 0 1 := by simp [orientationP121]
  have ha02 : orientationP121.horizA.Adj 0 2 := by simp [orientationP121]
  obtain ⟨ha0o, hb0o, _, hb1i⟩ := orientationP121.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 0), (1, 1)}) (b := 0) (b' := 1)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  obtain ⟨ha0o', hb1o', _, _⟩ := orientationP121.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 1), (2, 2)}) (b := 1) (b' := 2)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha02
  obtain ⟨_, _, _, hb0i⟩ := orientationP121.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(1, 0), (0, 2)}) (b := 2) (b' := 0)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  refine halfGirth_le_three_of_bipartite_six_cycle
    (u₁ := Sum.inr 1) (u₂ := Sum.inr 0) (u₃ := Sum.inl 0)
    (by decide) (by decide) (by decide) ?_
    ((orientationP121.middleLink_adj_inl_inr _ _).mpr hb1i)
    ((orientationP121.middleLink_adj_inl_inr _ _).mpr hb0i)
    ((orientationP121.middleLink_adj_inl_inr _ _).mpr hb0o)
    ((orientationP121.middleLink_adj_inl_inr _ _).mpr ha0o)
    ((orientationP121.middleLink_adj_inl_inr _ _).mpr ha0o')
    ((orientationP121.middleLink_adj_inl_inr _ _).mpr hb1o')
  exact fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2

/-- `subpartitionP121` is invalid (triangle `0-1-2` in `undirHorizGraphB` and `halfGirth ≤ 3`). -/
theorem not_isValid_subpartitionP121 : ¬ subpartitionP121.IsValid := by
  have hB := undirHorizGraphB_threeCells_adj cells_subpartitionP121
    (by decide) (by decide) (by decide)
  exact not_isValid_of_triangleB_and_halfGirth_le
    ((hB 0 1).mpr (by decide)) ((hB 1 2).mpr (by decide)) ((hB 2 0).mpr (by decide))
    fun O ↦ (halfGirth_middleLink_subpartitionP121 O).trans (by exact_mod_cast (by decide : 3 ≤ 4))

/-- Compatible orientation on `subpartitionP122` (`A`: `0 → 1, 0 → 2, 1 → 2`; `B`: `0 → 1, 1 → 2`).
-/
def orientationP122 : subpartitionP122.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP122
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP122 : subpartitionP122.IsOrientable := ⟨orientationP122⟩

/-- Every orientation of `subpartitionP122` has middle-link half-girth at most `3`. -/
theorem halfGirth_middleLink_subpartitionP122 (O : subpartitionP122.Orientation) :
    halfGirth O.middleLink ≤ 3 := by
  rw [O.halfGirth_middleLink_eq orientationP122]
  have ha01 : orientationP122.horizA.Adj 0 1 := by simp [orientationP122]
  have ha02 : orientationP122.horizA.Adj 0 2 := by simp [orientationP122]
  have hb01 : orientationP122.horizB.Adj 0 1 := by simp [orientationP122]
  have hcol : subpartitionP122.colorMap
      (Sum.inl ⟨s(0, 1), orientationP122.isOrientationA.adj_of_adj ha01⟩) =
      subpartitionP122.colorMap
        (Sum.inr ⟨s(0, 1), orientationP122.isOrientationB.adj_of_adj hb01⟩) :=
    ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP122)
      (C := {(0, 0), (1, 1)}) (by simp) (by decide) (by simp) (by simp) (by decide)
  obtain ⟨ha0o, _, ha1i, hb1i⟩ := orientationP122.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 0), (1, 1)}) (b := 0) (b' := 1)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  obtain ⟨ha0o', hb1o', _, _⟩ := orientationP122.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 1), (2, 2)}) (b := 1) (b' := 2)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha02
  obtain ⟨ha1o, _, _, _⟩ := orientationP122.middleAdj_of_mem_twoCell_of_horizB_adj
    (C := {(1, 0), (2, 1)}) (a := 1) (a' := 2)
    (by simp) (by decide) (by simp) (by simp) (by decide) hb01
  rw [← hcol] at ha1o
  refine halfGirth_le_three_of_bipartite_six_cycle
    (u₁ := Sum.inl 0) (u₂ := Sum.inl 1) (u₃ := Sum.inr 1)
    (by decide) (by decide) (by decide) ?_
    ((orientationP122.middleLink_adj_inl_inr _ _).mpr ha0o)
    ((orientationP122.middleLink_adj_inl_inr _ _).mpr ha1o)
    ((orientationP122.middleLink_adj_inl_inr _ _).mpr ha1i)
    ((orientationP122.middleLink_adj_inl_inr _ _).mpr hb1i)
    ((orientationP122.middleLink_adj_inl_inr _ _).mpr hb1o')
    ((orientationP122.middleLink_adj_inl_inr _ _).mpr ha0o')
  exact fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2

/-- `subpartitionP122` is invalid (triangle `0-1-2` in `undirHorizGraphA` and `halfGirth ≤ 3`). -/
theorem not_isValid_subpartitionP122 : ¬ subpartitionP122.IsValid := by
  have hA := undirHorizGraphA_threeCells_adj cells_subpartitionP122
    (by decide) (by decide) (by decide)
  exact not_isValid_of_triangleA_and_halfGirth_le
    ((hA 0 1).mpr (by decide)) ((hA 1 2).mpr (by decide)) ((hA 2 0).mpr (by decide))
    fun O ↦ (halfGirth_middleLink_subpartitionP122 O).trans (by exact_mod_cast (by decide : 3 ≤ 4))

/-- Compatible orientation on `subpartitionP124` (`A`: `0 → 1, 0 → 2, 1 → 2`;
`B`: `0 → 1, 1 → 2, 0 → 3`). -/
def orientationP124 : subpartitionP124.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP124
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 3)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP124 : subpartitionP124.IsOrientable := ⟨orientationP124⟩

/-- Every orientation of `subpartitionP124` has middle-link half-girth at most `4`. -/
theorem halfGirth_middleLink_subpartitionP124 (O : subpartitionP124.Orientation) :
    halfGirth O.middleLink ≤ 4 :=
  (halfGirth_le_natCast_iff (n := 4)).mpr
    (O.egirth_middleLink_le_eight_of_mem_twoCells (C₁ := {(0, 0), (1, 1)})
      (C₃ := {(0, 1), (2, 2)}) (C₄ := {(1, 0), (2, 3)}) (a₁ := 0) (a₂ := 1) (b₁ := 0) (b₂ := 1)
      (by simp) (by decide) (by simp) (by decide) (by simp) (by decide)
      (by simp) (by simp) (by decide) (by simp) (by simp))

/-- `subpartitionP124` is invalid (triangle `0-1-2` in `undirHorizGraphA` and `halfGirth ≤ 4`). -/
theorem not_isValid_subpartitionP124 : ¬ subpartitionP124.IsValid := by
  have hA := undirHorizGraphA_threeCells_adj cells_subpartitionP124
    (by decide) (by decide) (by decide)
  exact not_isValid_of_triangleA_and_halfGirth_le
    ((hA 0 1).mpr (by decide)) ((hA 1 2).mpr (by decide)) ((hA 2 0).mpr (by decide))
    halfGirth_middleLink_subpartitionP124

/-- Compatible orientation on `subpartitionP126` (`A`: `0 → 1, 0 → 2, 1 → 3`;
`B`: `0 → 1, 1 → 2, 0 → 2`). -/
def orientationP126 : subpartitionP126.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP126
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP126 : subpartitionP126.IsOrientable := ⟨orientationP126⟩

/-- Every orientation of `subpartitionP126` has middle-link half-girth at most `4`. -/
theorem halfGirth_middleLink_subpartitionP126 (O : subpartitionP126.Orientation) :
    halfGirth O.middleLink ≤ 4 :=
  (halfGirth_le_natCast_iff (n := 4)).mpr
    (O.egirth_middleLink_le_eight_of_mem_twoCells (C₁ := {(0, 0), (1, 1)})
      (C₃ := {(0, 1), (2, 2)}) (C₄ := {(1, 0), (3, 2)}) (a₁ := 0) (a₂ := 1) (b₁ := 0) (b₂ := 1)
      (by simp) (by decide) (by simp) (by decide) (by simp) (by decide)
      (by simp) (by simp) (by decide) (by simp) (by simp))

/-- `subpartitionP126` is invalid (triangle `0-1-2` in `undirHorizGraphB` and `halfGirth ≤ 4`). -/
theorem not_isValid_subpartitionP126 : ¬ subpartitionP126.IsValid := by
  have hB := undirHorizGraphB_threeCells_adj cells_subpartitionP126
    (by decide) (by decide) (by decide)
  exact not_isValid_of_triangleB_and_halfGirth_le
    ((hB 0 1).mpr (by decide)) ((hB 1 2).mpr (by decide)) ((hB 2 0).mpr (by decide))
    halfGirth_middleLink_subpartitionP126

end InvalidP12Children

section InvalidP13Children

/-- Compatible orientation on `subpartitionP131` (`A`: `0 → 1, 2 → 0`; `B`: `0 → 1, 2 → 0`). -/
def orientationP131 : subpartitionP131.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP131
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 0)))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 0)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP131 : subpartitionP131.IsOrientable := ⟨orientationP131⟩

/-- Every orientation of `subpartitionP131` has middle-link half-girth at most `2`. -/
theorem halfGirth_middleLink_subpartitionP131 (O : subpartitionP131.Orientation) :
    halfGirth O.middleLink ≤ 2 := by
  rw [O.halfGirth_middleLink_eq orientationP131]
  have ha01 : orientationP131.horizA.Adj 0 1 := by simp [orientationP131]
  have ha20 : orientationP131.horizA.Adj 2 0 := by simp [orientationP131]
  have hb01 : orientationP131.horizB.Adj 0 1 := by simp [orientationP131]
  have hcol : subpartitionP131.colorMap
      (Sum.inl ⟨s(2, 0), orientationP131.isOrientationA.adj_of_adj ha20⟩) =
      subpartitionP131.colorMap
        (Sum.inl ⟨s(0, 1), orientationP131.isOrientationA.adj_of_adj ha01⟩) := by
    have h1 := ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP131)
      (C := {(0, 1), (2, 0)}) (by simp) (by decide) (a := 2) (b := 0) (a' := 0) (b' := 1)
      (by simp) (by simp) (by decide)
    have h2 := ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP131)
      (C := {(0, 0), (1, 1)}) (by simp) (by decide) (a := 0) (b := 0) (a' := 1) (b' := 1)
      (by simp) (by simp) (by decide)
    have h3 : subpartitionP131.colorMap
        (Sum.inr ⟨s(0, 1), orientationP131.isOrientationB.adj_of_adj hb01⟩) =
        subpartitionP131.colorMap
          (Sum.inl ⟨s(0, 1), orientationP131.isOrientationA.adj_of_adj ha01⟩) := h2.symm
    exact h1.trans h3
  obtain ⟨ha0o, hb0o, _, _⟩ := orientationP131.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 0), (1, 1)}) (b := 0) (b' := 1)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  obtain ⟨_, _, ha0i, _⟩ := orientationP131.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 1), (2, 0)}) (b := 0) (b' := 1)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha20
  obtain ⟨_, _, _, hb0i⟩ := orientationP131.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(1, 0), (0, 2)}) (b := 2) (b' := 0)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  rw [hcol] at ha0i
  refine halfGirth_le_two_of_bipartite_four_cycle (u₁ := Sum.inl 0) (u₂ := Sum.inr 0)
    (by decide) ?_
    ((orientationP131.middleLink_adj_inl_inr _ _).mpr ha0o)
    ((orientationP131.middleLink_adj_inl_inr _ _).mpr hb0o)
    ((orientationP131.middleLink_adj_inl_inr _ _).mpr ha0i)
    ((orientationP131.middleLink_adj_inl_inr _ _).mpr hb0i)
  exact fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2

/-- `subpartitionP131` is invalid (fails via a middle-link `4`-cycle). -/
theorem not_isValid_subpartitionP131 : ¬ subpartitionP131.IsValid :=
  not_isValid_of_halfGirth_le_two halfGirth_middleLink_subpartitionP131

/-- Compatible orientation on `subpartitionP132` (`A`: `0 → 1, 2 → 0, 1 → 2`; `B`: `0 → 1`). -/
def orientationP132 : subpartitionP132.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP132
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 2)))
    (fun x y ↦ decide (x = 0 ∧ y = 1))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP132 : subpartitionP132.IsOrientable := ⟨orientationP132⟩

/-- Every orientation of `subpartitionP132` has middle-link half-girth at most `2`. -/
theorem halfGirth_middleLink_subpartitionP132 (O : subpartitionP132.Orientation) :
    halfGirth O.middleLink ≤ 2 := by
  rw [O.halfGirth_middleLink_eq orientationP132]
  have hb01 : orientationP132.horizB.Adj 0 1 := by simp [orientationP132]
  obtain ⟨ha0o, _, ha1i, _⟩ := orientationP132.middleAdj_of_mem_twoCell_of_horizB_adj
    (C := {(0, 0), (1, 1)}) (a := 0) (a' := 1)
    (by simp) (by decide) (by simp) (by simp) (by decide) hb01
  obtain ⟨_, _, ha0i, _⟩ := orientationP132.middleAdj_of_mem_twoCell_of_horizB_adj
    (C := {(0, 1), (2, 0)}) (a := 2) (a' := 0)
    (by simp) (by decide) (by simp) (by simp) (by decide) hb01
  obtain ⟨ha1o, _, _, _⟩ := orientationP132.middleAdj_of_mem_twoCell_of_horizB_adj
    (C := {(1, 0), (2, 1)}) (a := 1) (a' := 2)
    (by simp) (by decide) (by simp) (by simp) (by decide) hb01
  refine halfGirth_le_two_of_bipartite_four_cycle (u₁ := Sum.inl 0) (u₂ := Sum.inl 1)
    (by decide) ?_
    ((orientationP132.middleLink_adj_inl_inr _ _).mpr ha0o)
    ((orientationP132.middleLink_adj_inl_inr _ _).mpr ha1o)
    ((orientationP132.middleLink_adj_inl_inr _ _).mpr ha0i)
    ((orientationP132.middleLink_adj_inl_inr _ _).mpr ha1i)
  exact fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2

/-- `subpartitionP132` is invalid (fails via a middle-link `4`-cycle). -/
theorem not_isValid_subpartitionP132 : ¬ subpartitionP132.IsValid :=
  not_isValid_of_halfGirth_le_two halfGirth_middleLink_subpartitionP132

/-- Compatible orientation on `subpartitionP133`
(`A`: `0 → 1, 2 → 0, 1 → 2`; `B`: `0 → 1, 0 → 2`). -/
def orientationP133 : subpartitionP133.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP133
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 2)))
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP133 : subpartitionP133.IsOrientable := ⟨orientationP133⟩

/-- `subpartitionP133` admits a fold-free orientation (`SatisfiesT2`), confirming it fails
via $\mathsf{T}_4$ rather than $\mathsf{T}_1$/$\mathsf{T}_2$. -/
theorem satisfiesT2_subpartitionP133 : subpartitionP133.SatisfiesT2 := by
  classical
  refine ⟨orientationP133, ?_⟩
  have hcol_ne (h1 : subpartitionP133.undirHorizGraphB.Adj 0 1)
      (h2 : subpartitionP133.undirHorizGraphB.Adj 0 2) :
      subpartitionP133.colorMap (Sum.inr ⟨s(0, 1), h1⟩) ≠
        subpartitionP133.colorMap (Sum.inr ⟨s(0, 2), h2⟩) := by
    let fA : Sym2 (Fin 4) → Bool := fun e ↦ decide (e = s(1, 2))
    let fB : Sym2 (Fin 4) → Bool := fun e ↦ decide (e = s(0, 2))
    intro heq
    have hinv := colorMap_invariant fA fB (fun C hC _ a a' b b' ha hb hne ↦ by
      rw [cells_subpartitionP133, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb <;>
        rcases pair_adj_A_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases pair_adj_B_mp ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        decide) heq
    simp [fB] at hinv
  refine ⟨fun x x₁ x₂ _ _ h₁ h₂ _ ↦ by
      simp only [orientationP133, horizA_adj_mkThreeCellOrientationFin4] at h₁ h₂
      clear * - h₁ h₂; decide +revert,
    fun x x₁ x₂ _ _ h₁ h₂ _ ↦ by
      simp only [orientationP133, horizA_adj_mkThreeCellOrientationFin4] at h₁ h₂
      clear * - h₁ h₂; decide +revert,
    fun x x₁ x₂ hx₁ hx₂ h₁ h₂ hc ↦ by
      simp only [orientationP133, horizB_adj_mkThreeCellOrientationFin4] at h₁ h₂
      have h012 : (x = 0 ∧ x₁ = 1) ∨ (x = 0 ∧ x₁ = 2) := by
        clear * - h₁; revert x x₁ h₁; decide
      have h012' : (x = 0 ∧ x₂ = 1) ∨ (x = 0 ∧ x₂ = 2) := by
        clear * - h₂; revert x x₂ h₂; decide
      rcases h012 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h012' with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rfl
      · exact (hcol_ne hx₁ hx₂ hc).elim
      · exact (hcol_ne hx₂ hx₁ hc.symm).elim
      · rfl,
    fun x x₁ x₂ _ _ h₁ h₂ _ ↦ by
      simp only [orientationP133, horizB_adj_mkThreeCellOrientationFin4] at h₁ h₂
      clear * - h₁ h₂; decide +revert⟩

/-- Every orientation of `subpartitionP133` has middle-link half-girth at most `3`. -/
theorem halfGirth_middleLink_subpartitionP133 (O : subpartitionP133.Orientation) :
    halfGirth O.middleLink ≤ 3 := by
  rw [O.halfGirth_middleLink_eq orientationP133]
  have ha01 : orientationP133.horizA.Adj 0 1 := by simp [orientationP133]
  have ha12 : orientationP133.horizA.Adj 1 2 := by simp [orientationP133]
  have hb01 : orientationP133.horizB.Adj 0 1 := by simp [orientationP133]
  have hcol : subpartitionP133.colorMap
      (Sum.inl ⟨s(0, 1), orientationP133.isOrientationA.adj_of_adj ha01⟩) =
      subpartitionP133.colorMap
        (Sum.inr ⟨s(0, 1), orientationP133.isOrientationB.adj_of_adj hb01⟩) :=
    ProductSubstructure.colorMap_inl_eq_inr_of_mem_cell (P := subpartitionP133)
      (C := {(0, 0), (1, 1)}) (by simp) (by decide) (by simp) (by simp) (by decide)
  obtain ⟨ha0o, hb0o, ha1i, _⟩ := orientationP133.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(0, 0), (1, 1)}) (b := 0) (b' := 1)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha01
  obtain ⟨_, _, ha0i, _⟩ := orientationP133.middleAdj_of_mem_twoCell_of_horizB_adj
    (C := {(0, 1), (2, 0)}) (a := 2) (a' := 0)
    (by simp) (by decide) (by simp) (by simp) (by decide) hb01
  obtain ⟨ha1o', hb0o', _, _⟩ := orientationP133.middleAdj_of_mem_twoCell_of_horizA_adj
    (C := {(1, 0), (2, 2)}) (b := 0) (b' := 2)
    (by simp) (by decide) (by simp) (by simp) (by decide) ha12
  rw [← hcol] at ha0i
  refine halfGirth_le_three_of_bipartite_six_cycle
    (u₁ := Sum.inl 1) (u₂ := Sum.inl 0) (u₃ := Sum.inr 0)
    (by decide) (by decide) (by decide) ?_
    ((orientationP133.middleLink_adj_inl_inr _ _).mpr ha1i)
    ((orientationP133.middleLink_adj_inl_inr _ _).mpr ha0i)
    ((orientationP133.middleLink_adj_inl_inr _ _).mpr ha0o)
    ((orientationP133.middleLink_adj_inl_inr _ _).mpr hb0o)
    ((orientationP133.middleLink_adj_inl_inr _ _).mpr hb0o')
    ((orientationP133.middleLink_adj_inl_inr _ _).mpr ha1o')
  exact fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2

/-- `subpartitionP133` is invalid (triangle `0-1-2` in `undirHorizGraphA` and `halfGirth ≤ 3`),
refuting the search-tree diagram `tree.tex` (line 89), which displays `P_{133}` as valid. -/
theorem not_isValid_subpartitionP133 : ¬ subpartitionP133.IsValid := by
  have hA := undirHorizGraphA_threeCells_adj cells_subpartitionP133
    (by decide) (by decide) (by decide)
  exact not_isValid_of_triangleA_and_halfGirth_le
    ((hA 0 1).mpr (by decide)) ((hA 1 2).mpr (by decide)) ((hA 2 0).mpr (by decide))
    fun O ↦ (halfGirth_middleLink_subpartitionP133 O).trans (by exact_mod_cast (by decide : 3 ≤ 4))

/-- Compatible orientation on `subpartitionP134` (`A`: `0 → 1, 2 → 0, 1 → 3`; `B`: `0 → 1`). -/
def orientationP134 : subpartitionP134.Orientation :=
  mkThreeCellOrientationFin4 cells_subpartitionP134
    (fun x y ↦ decide ((x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 3)))
    (fun x y ↦ decide (x = 0 ∧ y = 1))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem isOrientable_subpartitionP134 : subpartitionP134.IsOrientable := ⟨orientationP134⟩

/-- Every orientation of `subpartitionP134` has middle-link half-girth at most `2`. -/
theorem halfGirth_middleLink_subpartitionP134 (O : subpartitionP134.Orientation) :
    halfGirth O.middleLink ≤ 2 := by
  rw [O.halfGirth_middleLink_eq orientationP134]
  have hb01 : orientationP134.horizB.Adj 0 1 := by simp [orientationP134]
  obtain ⟨ha0o, _, ha1i, _⟩ := orientationP134.middleAdj_of_mem_twoCell_of_horizB_adj
    (C := {(0, 0), (1, 1)}) (a := 0) (a' := 1)
    (by simp) (by decide) (by simp) (by simp) (by decide) hb01
  obtain ⟨_, _, ha0i, _⟩ := orientationP134.middleAdj_of_mem_twoCell_of_horizB_adj
    (C := {(0, 1), (2, 0)}) (a := 2) (a' := 0)
    (by simp) (by decide) (by simp) (by simp) (by decide) hb01
  obtain ⟨ha1o, _, _, _⟩ := orientationP134.middleAdj_of_mem_twoCell_of_horizB_adj
    (C := {(1, 0), (3, 1)}) (a := 1) (a' := 3)
    (by simp) (by decide) (by simp) (by simp) (by decide) hb01
  refine halfGirth_le_two_of_bipartite_four_cycle (u₁ := Sum.inl 0) (u₂ := Sum.inl 1)
    (by decide) ?_
    ((orientationP134.middleLink_adj_inl_inr _ _).mpr ha0o)
    ((orientationP134.middleLink_adj_inl_inr _ _).mpr ha1o)
    ((orientationP134.middleLink_adj_inl_inr _ _).mpr ha0i)
    ((orientationP134.middleLink_adj_inl_inr _ _).mpr ha1i)
  exact fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2

/-- `subpartitionP134` is invalid (fails via a middle-link `4`-cycle). -/
theorem not_isValid_subpartitionP134 : ¬ subpartitionP134.IsValid :=
  not_isValid_of_halfGirth_le_two halfGirth_middleLink_subpartitionP134

end InvalidP13Children

end Papers.arxiv_2501_07646
